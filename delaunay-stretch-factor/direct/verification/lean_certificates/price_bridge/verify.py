"""Compile and run the C++17 integer-interval price-bridge verifier in a temporary directory."""
from pathlib import Path
import os
import resource
import subprocess
import tempfile

here = Path(__file__).resolve().parent
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
with tempfile.TemporaryDirectory(dir=here) as work:
    binary = Path(work) / "verify_price_bridge"
    subprocess.run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra",
                    "-fsanitize=undefined", "-fno-sanitize-recover=all",
                    "verify.cpp", "-o", binary],
                   env=dict(os.environ, TMPDIR=work), cwd=here, check=True)
    subprocess.run([binary], cwd=here, check=True)
