"""Credible external papers (``RESEARCH_PROMPT.md``, Section 2): downloads and citations."""

from __future__ import annotations

import http.client
import ipaddress
import os
import re
import socket
import urllib.error
import urllib.parse
import urllib.request
from typing import TYPE_CHECKING, Any, Dict, List, Optional, Tuple

from ..core.schema import CONSTRUCTION_KINDS
from ..core.util import sha256_bytes, utc_now
from ..core.workspace import is_under
from .errors import AuthorizationError, TransitionError

if TYPE_CHECKING:
    from .engine import Engine

VENUE_KINDS = ("journal", "conference", "textbook")
SOURCE_VERDICTS = ("VERIFIED", "REJECTED")
REFERENCE_FIELDS = ("authors", "title", "venue", "year", "locator")
USER_AGENT = "Ramulus/1.0 (fetches cited papers into a research workspace)"
PROXY_SYNTHETIC_IP_NETWORK = ipaddress.ip_network("198.18.0.0/15")
EXTENSIONS = {
    "application/pdf": ".pdf", "application/x-pdf": ".pdf", "text/html": ".html",
    "application/xhtml+xml": ".html", "text/plain": ".txt", "text/markdown": ".md",
    "application/postscript": ".ps", "application/x-tex": ".tex", "text/x-tex": ".tex",
    "application/gzip": ".gz", "application/x-gzip": ".gz", "application/zip": ".zip",
    "application/x-tar": ".tar", "image/vnd.djvu": ".djvu", "application/epub+zip": ".epub",
}


class DownloadError(Exception):
    pass


def _public_host(host: str, *, allow_proxy_synthetic_ip: bool = False) -> bool:
    try:
        return ipaddress.ip_address(host.split("%")[0]).is_global
    except ValueError:
        pass
    try:
        return ipaddress.ip_address(socket.inet_aton(host)).is_global
    except OSError:
        pass
    try:
        infos = socket.getaddrinfo(host, None)
    except (socket.gaierror, UnicodeError):
        return True
    addresses = [ipaddress.ip_address(info[4][0].split("%")[0]) for info in infos]
    return bool(addresses) and all(
        address.is_global or (allow_proxy_synthetic_ip and address in PROXY_SYNTHETIC_IP_NETWORK)
        for address in addresses)


def _check_url(url: str, allow_private: bool, *, proxies: Optional[Dict[str, str]] = None) -> None:
    parts = urllib.parse.urlsplit(url)
    if parts.scheme not in ("http", "https") or not parts.hostname:
        raise DownloadError(f"only http and https URLs can be fetched: {url}")
    if parts.username or parts.password:
        raise DownloadError("a URL with credentials is not fetched")
    proxies = urllib.request.getproxies() if proxies is None else proxies
    proxy = proxies.get(parts.scheme, "")
    proxy_url = urllib.parse.urlsplit(proxy if "://" in proxy else f"{parts.scheme}://{proxy}")
    proxied = (bool(proxy) and proxy_url.scheme in ("http", "https") and bool(proxy_url.hostname)
               and not urllib.request.proxy_bypass(parts.netloc))
    if not allow_private and not _public_host(parts.hostname, allow_proxy_synthetic_ip=proxied):
        raise DownloadError(f"{parts.hostname} is a local or private address")


class _CheckedRedirects(urllib.request.HTTPRedirectHandler):
    def __init__(self, allow_private: bool, proxies: Dict[str, str]):
        self.allow_private = allow_private
        self.proxies = proxies

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        _check_url(newurl, self.allow_private, proxies=self.proxies)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def _source_proxies(local_proxy_port: Optional[int]) -> Dict[str, str]:
    if local_proxy_port is None:
        return urllib.request.getproxies()
    if type(local_proxy_port) is not int or not 1 <= local_proxy_port <= 65535:
        raise DownloadError("source proxy port must be an integer between 1 and 65535")
    proxy = f"http://127.0.0.1:{local_proxy_port}"
    return {"http": proxy, "https": proxy}


def download(url: str, *, max_bytes: int, timeout: float, allow_private: bool = False,
             local_proxy_port: Optional[int] = None) -> Tuple[bytes, str, str]:
    proxies = _source_proxies(local_proxy_port)
    _check_url(url, allow_private, proxies=proxies)
    opener = urllib.request.build_opener(urllib.request.ProxyHandler(proxies),
                                        _CheckedRedirects(allow_private, proxies))
    request = urllib.request.Request(url, headers={"User-Agent": USER_AGENT,
                                                   "Accept": "application/pdf,text/html;q=0.9,*/*;q=0.8"})
    chunks: List[bytes] = []
    size = 0
    try:
        with opener.open(request, timeout=timeout) as response:
            final, ctype = response.geturl(), response.headers.get_content_type()
            while True:
                chunk = response.read(1 << 20)
                if not chunk:
                    break
                size += len(chunk)
                if size > max_bytes:
                    raise DownloadError(f"{url} is larger than {max_bytes} bytes")
                chunks.append(chunk)
    except DownloadError:
        raise
    except urllib.error.HTTPError as exc:
        raise DownloadError(f"HTTP {exc.code} from {url}: {exc.reason}") from exc
    except (urllib.error.URLError, http.client.HTTPException, OSError, ValueError) as exc:
        raise DownloadError(f"could not fetch {url}: {exc}") from exc
    if not size:
        raise DownloadError(f"{url} returned no content")
    return b"".join(chunks), final, ctype


def copy_name(index: int, url: str, ctype: str, name: Optional[str] = None) -> str:
    base = name or os.path.basename(urllib.parse.unquote(urllib.parse.urlsplit(url).path)) or "source"
    base = re.sub(r"[^A-Za-z0-9._-]+", "_", base).strip("._-")[:80] or "source"
    ext = EXTENSIONS.get(ctype)
    if ext and not base.lower().endswith(ext):
        base += ext
    return f"{index:02d}-{base}"


def citations_file(node_id: str, revision: int) -> str:
    name = "CITATIONS.md" if revision == 1 else f"CITATIONS_R{revision}.md"
    return f"artifacts/{node_id}/sources/{name}"


def reference_line(source: Dict[str, Any]) -> str:
    ref = source["reference"]
    return f"{ref['authors']}, *{ref['title']}*, {ref['venue']} ({ref['year']}), {ref['locator']}"


def render_citations(node_id: str, revision: int, sources: List[Dict[str, Any]]) -> str:
    lines = [f"# External sources cited by revision {revision} of {node_id}", "",
             "Written by the engine from the construction submission (`RESEARCH_PROMPT.md`, Section 2). "
             "Each copy was downloaded by the engine and is frozen with the digest shown.", ""]
    for source in sources:
        lines += [f"## {source['id']}", "",
                  f"- Reference: {reference_line(source)}",
                  f"- Venue kind: {source['venue_kind']}",
                  "- Cited results: " + "; ".join(source["cited_results"]),
                  f"- Downloaded copy: `{source['copy_path']}` from <{source['url']}>, retrieved "
                  f"{source['retrieved_at']}, SHA-256 `{source['sha256']}`",
                  f"- Transcription: `{source['transcription_path']}`", ""]
    return "\n".join(lines)


class Citations:
    def set_source_proxy(self: "Engine", port: Optional[int]) -> None:
        if self.actor != "operator":
            raise AuthorizationError("only the operator may configure the source proxy")
        if port is not None:
            try:
                _source_proxies(port)
            except DownloadError as exc:
                raise TransitionError(str(exc)) from exc
        with self._transition("source_proxy_changed", actor="operator", port=port) as ctx:
            config = self.config
            config["sources"]["local_proxy_port"] = port
            ctx.tx.write_json(self.ws.campaign_json, config)

    def fetch_source(self: "Engine", job_id: str, token: str, *, url: str,
                     name: Optional[str] = None) -> Dict[str, Any]:
        job = self._authorize(job_id, token, kinds=CONSTRUCTION_KINDS)
        if job.submission:
            raise TransitionError("this assignment already submitted")
        if not isinstance(url, str) or not url.strip():
            raise TransitionError("url must name the paper's location (publisher, authors, or an open archive)")
        settings = self.config.get("sources", {})
        try:
            data, final, ctype = download(url.strip(), max_bytes=int(settings.get("max_bytes", 100 << 20)),
                                          timeout=float(settings.get("timeout_seconds", 120)),
                                          local_proxy_port=settings.get("local_proxy_port"),
                                          allow_private=bool(settings.get("allow_private_hosts", False)))
        except DownloadError as exc:
            raise TransitionError([str(exc), "A paper that cannot be downloaded cannot be cited "
                                             "(RESEARCH_PROMPT.md, Section 2)."]) from exc
        node_id, digest = job.target, sha256_bytes(data)
        with self._transition("source_fetched", actor=job.identity, job_id=job_id, node_id=node_id,
                              url=url, sha256=digest) as ctx:
            state = self.node_state()
            downloads = state.setdefault(node_id, {}).setdefault("downloads", [])
            known = next((d for d in downloads if d["sha256"] == digest), None)
            if known:
                ctx.data.update(copy_path=known["path"], duplicate=True)
                record = known
            else:
                rel = f"artifacts/{node_id}/sources/{copy_name(len(downloads) + 1, final, ctype, name)}"
                target = self.ws.root / rel
                if target.exists():
                    raise TransitionError(f"{rel} already exists")
                ctx.tx.mkdir(target.parent)
                ctx.tx.write_bytes(target, data)
                record = {"path": rel, "url": url.strip(), "final_url": final, "content_type": ctype,
                          "bytes": len(data), "sha256": digest, "retrieved_at": utc_now(),
                          "job": job.job_id, "identity": job.identity}
                downloads.append(record)
                ctx.tx.write_json(self.ws.node_state, state)
                ctx.freeze_files.append(rel)
                ctx.data.update(copy_path=rel, bytes=len(data))
        result = dict(record)
        notes = []
        if known:
            notes.append("This file was already downloaded for this node; cite the existing copy.")
        if ctype in ("text/html", "application/xhtml+xml"):
            notes.append("This is an HTML page. Cite it only if it holds the paper's full text, not a landing "
                         "page; otherwise fetch the PDF itself.")
        result["note"] = " ".join(notes + [
            "List the copy in external_sources with a Markdown transcription of each cited statement and the "
            "paper's full reference. The file is frozen; never write under sources/ yourself."])
        return result

    def _external_source_errors(self: "Engine", node_id: str,
                                sources: Any) -> Tuple[List[str], List[Dict[str, Any]]]:
        if sources is None:
            return [], []
        if not isinstance(sources, list):
            return ["external_sources must be a list"], []
        downloads = {d["path"]: d for d in self.node_state().get(node_id, {}).get("downloads", [])}
        errors: List[str] = []
        out: List[Dict[str, Any]] = []
        seen = set()
        for number, item in enumerate(sources, 1):
            label = f"external_sources[{number}]"
            if not isinstance(item, dict):
                errors.append(f"{label} must be an object")
                continue
            problems = []
            ref = item.get("reference")
            missing = [k for k in REFERENCE_FIELDS if not isinstance(ref, dict) or not str(ref.get(k) or "").strip()]
            if missing:
                problems.append(f"the reference needs {', '.join(missing)} (authors, title, venue, year, and DOI "
                                "or stable URL as locator)")
            if item.get("venue_kind") not in VENUE_KINDS:
                problems.append(f"venue_kind must be one of {list(VENUE_KINDS)}; a preprint, an unrefereed note, or "
                                "a thesis is not a credible external paper")
            results = item.get("cited_results")
            if not isinstance(results, list) or not results or \
                    not all(isinstance(r, str) and r.strip() for r in results):
                problems.append("cited_results lists each cited statement (for example \"Theorem 3.2\")")
            copy = item.get("copy_path")
            if not isinstance(copy, str) or copy not in downloads:
                problems.append(f"copy_path must be a paper the engine downloaded for {node_id} with fetch_source "
                                f"(downloaded: {sorted(downloads) or 'none'}); a paper that cannot be downloaded "
                                "cannot be cited")
            elif copy in seen:
                problems.append(f"{copy} is listed twice; give one entry per paper")
            else:
                seen.add(copy)
                path = self.ws.root / copy
                if not path.is_file() or sha256_bytes(path.read_bytes()) != downloads[copy]["sha256"]:
                    problems.append(f"{copy} changed since the engine downloaded it")
            transcription = item.get("transcription_path")
            if not isinstance(transcription, str) or not transcription.endswith(".md"):
                problems.append("transcription_path must name a Markdown (.md) file")
            else:
                try:
                    abs_path = self.ws.abs(transcription)
                except ValueError:
                    abs_path = None
                if abs_path is None or not is_under(transcription, f"artifacts/{node_id}") \
                        or is_under(transcription, f"artifacts/{node_id}/check") \
                        or is_under(transcription, f"artifacts/{node_id}/sources"):
                    problems.append(f"the transcription must lie in artifacts/{node_id}/ outside check/ and sources/")
                elif not abs_path.is_file() or not abs_path.read_text(encoding="utf-8", errors="replace").strip():
                    problems.append(f"write the transcription {transcription} before submitting")
            if problems:
                errors += [f"{label}: {p}" for p in problems]
                continue
            download_record = downloads[copy]
            out.append({"id": f"E{number}", "reference": {k: str(ref[k]).strip() for k in REFERENCE_FIELDS},
                        "venue_kind": item["venue_kind"], "cited_results": [r.strip() for r in results],
                        "copy_path": copy, "transcription_path": transcription, "url": download_record["url"],
                        "retrieved_at": download_record["retrieved_at"], "sha256": download_record["sha256"]})
        return errors, out

    @staticmethod
    def _source_check_errors(rev: Dict[str, Any], recommendation: str,
                             source_checks: Any) -> Tuple[List[str], List[Dict[str, str]]]:
        ids = [s["id"] for s in rev.get("external_sources") or []]
        items = source_checks if source_checks is not None else []
        if not isinstance(items, list):
            return ["source_checks must be a list"], []
        errors: List[str] = []
        recorded: Dict[str, Dict[str, str]] = {}
        for item in items:
            source_id = item.get("source_id") if isinstance(item, dict) else None
            if source_id not in ids:
                errors.append(f"source_checks entries name a cited source of this revision "
                              f"({ids or 'it cites none'}): {item}")
            elif source_id in recorded:
                errors.append(f"{source_id} has two source checks")
            elif item.get("verdict") not in SOURCE_VERDICTS:
                errors.append(f"{source_id}: verdict must be VERIFIED or REJECTED")
            elif not isinstance(item.get("note"), str) or not item["note"].strip():
                errors.append(f"{source_id}: the note states what was verified, or why the citation fails")
            else:
                recorded[source_id] = {"source_id": source_id, "verdict": item["verdict"],
                                       "note": item["note"].strip()}
        missing = [i for i in ids if i not in recorded]
        if missing:
            errors.append(f"record a source check for every cited external source; missing: {missing} "
                          "(RESEARCH_PROMPT.md, Section 2)")
        if recommendation == "CREDIBLE" and any(c["verdict"] == "REJECTED" for c in recorded.values()):
            errors.append("a citation that fails the audit is an objection: the check recommends NOT_CREDIBLE "
                          "(RESEARCH_PROMPT.md, Section 2)")
        return errors, [recorded[i] for i in ids if i in recorded]
