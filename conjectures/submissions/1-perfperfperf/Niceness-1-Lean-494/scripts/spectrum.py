"""Generate Fourier lemmas from the indicated SHA-pinned sources of Zeolite, https://github.com/zeolite311/Nice3-proof ."""
from pathlib import Path
import sys,hashlib
source=Path(sys.argv[1])
out=Path(sys.argv[2])
digests={'Height': '5f7b593bdd88c3c8d5e281817106fd207dcee2ea0ac4928205fa383a87165bf4', 'Sparse': '7bf33c57589542be5a131790c1ab6d1df28b22d4f9a3ec8d794a4854e3963817', 'Projection': 'e8bff0f7be9bf1899901734a335153abd6e743bf948f91c13326963aa8c92dac', 'Windows': '067ce5161d0b8ec9af42a81b39aa8014278ea8f3e79f13984149ba97798bc16c', 'Middle': 'd517078b676abb8df59792da204d55586e432365b91bfdb299db6b08c01f5987'}
def part(name,*spans):
    bs=(source/(name+'.lean')).read_bytes()
    if hashlib.sha256(bs).hexdigest()!=digests[name]:
        raise SystemExit('Unexpected SHA-256 for '+name+'.lean')
    lines=bs.decode().splitlines(True)
    return '\n'.join(''.join(lines[a-1:b]) for a,b in spans)
start="""import LowCurve
import PermAlphabet

/-! Extracted from Zeolite’s Nice3-proof by spectrum/extract.py, with a new
geometric sum proof and a renamed namespace. See that script for hashes. -/
noncomputable section
namespace Niceness.SparseWork
open Finset Real Niceness.C3 Niceness.Audit.Joint
open scoped Classical
variable {b m j k s n a Q J L u v Z A x y : ℕ}
local notation "cj" => starRingEnd ℂ
"""
sep="""
theorem separated {a η : ℝ} (hp : 0 < η) (h : ∀ z : ℤ, η ≤ |a-z|)
    (J : ℕ) (c : ℝ) : ‖∑ i ∈ range J, turnZ (a*i+c)‖ ≤ 5/η := by
  simp only [turn_add, ← sum_mul, norm_mul, turn_norm, mul_one]
  change ‖Perm.alphabet J a‖ ≤ _
  rw [Perm.alphabet_mod J (round a) (show a-(a-round a) = (round a:ℝ) by ring),le_div_iff₀ hp]
  have h1 := Perm.alphabet_geom J (abs_sub_round a)
  linarith [mul_le_mul_of_nonneg_left (h (round a)) (norm_nonneg (Perm.alphabet J (a-round a)))]
"""
def flatten(text):
    return ''.join(line for line in text.splitlines(True) if not line.startswith(('open ','variable ','namespace ','noncomputable section','local notation','end\n','end ')))
top=start+part('Middle',(12,33))+sep+part('Windows',(11,25))+part('Projection',(15,49),(139,139),(442,443))
top+=flatten(part('Sparse',(15,79),(141,141),(159,166),(191,199)))
end='\nend Niceness.SparseWork\n'
(out/'TariffBase.lean').write_text(top+end)
src=flatten(part('Height',(3,715)))
src=src.replace("<m","< m").replace("≤m","≤ m").replace("≤s","≤ s")
(out/'Tariff.lean').write_text(start.replace('import LowCurve\nimport PermAlphabet','import TariffBase')+src+end)
