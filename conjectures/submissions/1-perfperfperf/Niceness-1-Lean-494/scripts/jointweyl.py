"""Run python3 extract.py path/to/Nice3-proof/lean/Middle.lean [output-dir].
Rebuild the 21-line geometric sum estimate in isolation.
"""
from pathlib import Path
from hashlib import sha256
import sys

src = Path(sys.argv[1]).read_bytes()
digest = 'd517078b676abb8df59792da204d55586e432365b91bfdb299db6b08c01f5987'
if sha256(src).hexdigest() != digest:
    raise SystemExit("Expected SHA256 " + digest)
out = Path(sys.argv[2] if len(sys.argv) > 2 else Path(__file__).resolve().parents[1]/'lean')
(out / "WeylLinear.lean").write_text(f"""import LowCurve
import JointHeight

/-!
From Zeolite's Nice3-proof, lean/Middle.lean, lines 50 to 70.
https://github.com/zeolite311/Nice3-proof
SHA256 {digest}
Regenerate with jointweyl/extract.py.
-/

namespace Niceness.Audit.Weyl
open Finset Real Niceness.C3
noncomputable section

""" + "".join(src.decode().splitlines(keepends=True)[49:70]) +
"""
end
end Niceness.Audit.Weyl
""")
