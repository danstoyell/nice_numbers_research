import TariffBase

/-! The low and high masks and the intervening word for Section 10. -/
namespace Niceness.Audit.Weyl
open Niceness.SparseWork
noncomputable section

def outer (b w m : ℕ) (f : ℕ → ℕ → ℂ) (x : ℕ) : ℂ :=
  digitsAJ b w f x * digitsAJ b w (fun i => f (w+m+i)) (x/b^(w+m))

def middle (b w m x : ℕ) : ℕ := x/b^w%b^m

end
end Niceness.Audit.Weyl
