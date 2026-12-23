import ManyFiber

/-! # Elimination at zero in an arbitrary list of centered progression variables -/
noncomputable section
namespace Niceness.Audit.Many
open Finset Weyl
open scoped Classical BigOperators

variable {V : Type} [AddCommMonoid V] {K ε : ℝ} {m : ℕ}

structure Draw (V : Type) where
  length : ℕ
  points : Finset ℕ
  step : V

def Draw.ready (K H : ℝ) (w : Draw V) : Prop :=
  H ≤ w.length ∧ w.points ⊆ range w.length ∧ (w.length:ℝ) ≤ K*w.points.card

def route (f : V → ℝ) : List (Draw V) → V → ℝ
  | [],x => f x
  | w::l,x => 𝔼 n ∈ w.points, route f l (x+n • w.step)

def Along (P : V → ℝ) : Prop :=
  ∀ x u : V, ∃ a c : ℝ, ∀ n : ℕ, P (x+n • u) = quadratic a c (P x) n

def prices (m : ℕ) : ℕ → ℕ
  | 0 => m
  | n+1 => price (2*prices m n)

theorem route_cap {f : V → ℝ} (hf : ∀ x, f x ≤ 1) (l : List (Draw V)) (x : V) :
    route f l x ≤ 1 := by
  induction l generalizing x with
  | nil => exact hf _
  | cons w l ih =>
    rw [route]
    by_cases h : w.points.Nonempty
    · exact expect_le h fun i _ => ih _
    rw [not_nonempty_iff_eq_empty.mp h,expect_empty]
    exact zero_le_one

theorem route_detect {P f : V → ℝ} {l : List (Draw V)} {x : V}
    (hk : 100 ≤ K) (he : 0 ≤ ε) (he' : K^(prices m l.length)*ε ≤ 1)
    (hs : ∀ w ∈ l, w.ready K (K^(prices m l.length)))
    (hp : Along P) (hf : ∀ y, f y ≤ 1)
    (hh : ∀ y, 1 ≤ K^(2^l.length)*f y → Detected ((K^(2^l.length))^m) ε (P y))
    (h : 1 ≤ K * route f l x) : Detected (K^(prices m l.length)) ε (P x) := by
  induction l generalizing K x with
  | nil => simpa [prices] using hh x (by simpa [route] using h)
  | cons w l ih =>
    simp only [List.length_cons,prices] at he' hs ⊢
    obtain ⟨hl,hw,hc⟩ := hs w List.mem_cons_self
    obtain ⟨a,c,heq⟩ := hp x w.step
    have hsub : (K^2)^(prices m l.length) ≤ K^(price (2*prices m l.length)) := by
      rw [←pow_mul]
      exact grow hk (by unfold price; omega)
    have hh' (n : ℕ) (_ : n ∈ w.points) (h₀ : 1 ≤ K^2*route f l (x+n • w.step)) :
        Detected (K^(2*prices m l.length)) ε (quadratic a c (P x) n) := by
      rw [←heq,pow_mul]
      apply ih (bigpower hk (by decide : 1 ≤ 2)) ((mul_le_mul_of_nonneg_right hsub he).trans he')
        _ _ h₀
      · intro v hv
        obtain ⟨hl,hv,hden⟩ := hs v (List.mem_cons_of_mem _ hv)
        exact ⟨hsub.trans hl,hv,hden.trans (mul_le_mul_of_nonneg_right
          (by simpa using grow hk (by decide : 1 ≤ 2)) (by positivity))⟩
      · simpa only [List.length_cons,pow_succ' (2:ℕ),pow_mul K 2] using hh
    obtain ⟨q,hq,hu,h₀,_⟩ := extract_fiber hk hl he he' hw hc
      (fun i _ => route_cap hf l (x+i • w.step)) hh' h
    exact ⟨q,hq,hu,h₀⟩

end Niceness.Audit.Many
