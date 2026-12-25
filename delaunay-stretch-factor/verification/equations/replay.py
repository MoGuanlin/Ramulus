"""Recompute the interval certificates of the five equations and compare them
with the files in results/.

Run python3 -B replay.py. No file is written.
"""
from pathlib import Path
import json,hashlib
import certify_coupled_contact as root
import certify_price_branch as branch
import uniform_core as uniform
import certify_core_cap as cap
ROOT=Path(__file__).resolve().parent

def saved(name):return json.loads((ROOT/'results'/name).read_text())
def exact_compare(got,want,label):
 assert got==want, 'mismatch: '+label
 print('MATCH',label,flush=True)

exact_compare(root.encode(root.produce(256)),saved('coupled_contact_256.json'),'five-equation root')
exact_compare(root.encode(branch.produce()),saved('price_branch_256.json'),'price branch')
c=uniform.Core();out=uniform.support_and_corner(c)
out.update(status='PASS_UNIFORM_SUPPORT_AND_CORNER',ode_cells=c.cells,price_branch_sha256=c.source_certificate_sha256,sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [ROOT/'uniform_core.py',ROOT/'certify_coupled_contact.py',ROOT/'sharp_core_interval.py']})
exact_compare(root.encode(out),saved('uniform_support_256.json'),'support and corner')
exact_compare(root.encode(cap.produce(256)),saved('uniform_cap_256.json'),'complete cap cover')
print('PASS all results agree with the stored files')
