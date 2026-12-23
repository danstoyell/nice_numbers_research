import CarryRun

/-!
# The word contraction lemma for arbitrary designated digit masks
-/

noncomputable section
namespace Niceness.Audit.Carry
open Finset Real
open scoped BigOperators ComplexConjugate Classical

variable {s b : ℕ} [NeZero b] {q : ℝ} {p a : ℕ} {P : (Fin b → ℂ) → Prop}

theorem many_contract (hq : 0 < q) (hqu : q ≤ 1)
    (h : ∀ f : Masks b, (∀ i, Contour.Bounded (f i)) → P (f a) →
      ∀ v : State s → ℂ, Cap v → ∀ c, legal c → ‖run (p+1) f v c‖ ≤ q^(p+1))
    (m : ℕ) (f : Masks b) (hf : ∀ i, Contour.Bounded (f i)) (c : State s) (hc : legal c) :
    ‖many m f c‖ ≤ q ^ tally (m-p) (fun i => P (f (a+i))) := by
  induction m using Nat.strong_induction_on generalizing f c with
  | ind m ih =>
    rcases le_or_gt m p with hm|hm
    · simp only [Nat.sub_eq_zero_of_le hm, tally, range_zero,sum_empty,pow_zero]
      exact many_cap _ _ hf c hc
    by_cases hp : P (f a)
    · let t := tally (m-(p+1)-p) (fun i => P (dropDigits f (p+1) (a+i)))
      have hh : tally (m-p) (fun i => P (f (a+i))) ≤ p+1 + t := by
        unfold t dropDigits
        rw [show m-(p+1)-p = m-p-(p+1) by omega]
        simp only [add_assoc]
        simpa only [add_assoc] using tally_shift (m-p) (p+1) (fun i => P (f (a+i)))
      refine le_trans ?_ (pow_le_pow_of_le_one hq.le hqu hh)
      have htail : ∀ d : State s, legal d → ‖many (m-(p+1)) (dropDigits f (p+1)) d‖ ≤ q^t :=
        fun d hd => ih (m-(p+1)) (by omega) _ (fun _ => hf _) d hd
      have hb := run_bound (by positivity) htail (h f hf hp) c hc
      rw [← run_many,Nat.sub_add_cancel hm] at hb
      rw [pow_add]
      exact hb
    · obtain ⟨n,rfl⟩ : ∃ n, m=n+1 := ⟨m-1, by omega⟩
      rw [show n+1-p = n-p+1 by omega, tally_miss (by simpa using hp), many_succ]
      refine (op_le (hf _) _ _).trans (expect_le univ_nonempty ?_)
      intro w _
      simpa only [add_assoc] using ih n (by omega) (fun i => f (i+1))
        (fun _ => hf _) _ (next_legal (NeZero.pos b) w hc)

theorem packet_contract (hs : 0 < s) (hq : 0 < q) (hqu : q ≤ 1)
    (h : ∀ f : Masks b, (∀ i, Contour.Bounded (f i)) → P (f a) →
      ∀ v : State s → ℂ, Cap v → ∀ c, legal c → ‖run (p+1) f v c‖ ≤ (q^(2^s))^(p+1))
    (m : ℕ) (f : Masks b) (hf : ∀ i, Contour.Bounded (f i)) :
    Dual.gowersNorm s (packet m f) ≤ q ^ tally (m-p) (fun i => P (f (a+i))) := by
  apply le_of_pow_le_pow_left₀ (by positivity : 2^s ≠ (0:ℕ)) (by positivity)
  rw [Dual.gowersNorm_pow hs, Dual.cubePower, ← many_zero, ← pow_mul, Nat.mul_comm, pow_mul]
  exact (Complex.re_le_norm _).trans
    (many_contract (by positivity) (pow_le_one₀ hq.le hqu) h m f hf 0 legal_zero)

end Niceness.Audit.Carry
