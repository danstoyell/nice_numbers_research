import Decode
noncomputable section
namespace Niceness.Audit.Joint.Perm
open Finset

abbrev Nodes (ℓ : ℕ) := Fin ℓ ⊕ Fin ℓ
def code (b ℓ : ℕ) (q : ℝ) (s : ℕ) (r : FreqPair) : Nodes ℓ → ℤ :=
  Sum.elim (fun i => symAt b q r.1 (s+i.val)) (fun i => symAt b q r.2 (s+i.val))
def cost {ℓ : ℕ} (x : Nodes ℓ → ℤ) := (univ.filter (fun i => x i ≠ 0)).card
def box (b ℓ : ℕ) := Fintype.piFinset fun _ : Nodes ℓ => Icc (-(b:ℤ)) b

theorem generating {z : ℝ} (hz : 0 ≤ z) (b ℓ : ℕ) :
    (∑ x ∈ box b ℓ, z ^ cost x) ≤ (1+(2*b+1)*z)^(ℓ+ℓ) := by
  let f := fun (_ : Nodes ℓ) (a : ℤ) => if a ≠ 0 then z else 1
  have he (x : Nodes ℓ → ℤ) : z^cost x = ∏ i, f i (x i) := by
    unfold f cost
    rw [prod_ite,prod_const,prod_const,one_pow,mul_one]
  rw [sum_congr rfl (fun x _ => he x),box,← prod_univ_sum]
  have hcard : (Icc (-(b:ℤ)) b).card = 2*b+1 := by rw [Int.card_Icc]; omega
  have hbound (i : Nodes ℓ) : (∑ j ∈ Icc (-(b:ℤ)) b, f i j) ≤ 1+(2*b+1)*z := by
    calc
      _ ≤ ∑ j ∈ Icc (-(b:ℤ)) b, ((if j = 0 then 1 else 0) + z) := by
        apply sum_le_sum
        intro j _
        unfold f; split_ifs <;> first | contradiction | linarith
      _ = _ := by
        rw [sum_add_distrib,sum_ite_eq',ite_eq_left (by simp),sum_const,hcard,nsmul_eq_mul]
        push_cast; rfl
  have hprod := prod_le_prod₀ (s := univ) (f := fun i : Nodes ℓ => ∑ j ∈ Icc (-(b:ℤ)) b, f i j)
    (fun i _ => sum_nonneg (fun j _ => show 0 ≤ f i j by unfold f; split <;> positivity))
    (fun i _ => hbound i)
  simpa [Nodes] using hprod

theorem decode_inj {p : Params} {b ℓ : ℕ} {q : ℝ} (hf : b ∈ powTwoFamily)
    (hq : ∃ a : ℤ, ((b:ℝ)-1)*q = a) (s : ℕ) (hℓ : height p b ^ 2 < b^ℓ) :
    Set.InjOn (code b ℓ q s) ↑(allFrequencies p b) := by
  intro r hr t ht he
  obtain ⟨h1,h2⟩ := mem_product.mp hr
  obtain ⟨h3,h4⟩ := mem_product.mp ht
  exact Prod.ext
    (decode hf hq h1 h3 s ℓ hℓ (fun i hi => congrFun he (.inl ⟨i,hi⟩)))
    (decode hf hq h2 h4 s ℓ hℓ (fun i hi => congrFun he (.inr ⟨i,hi⟩)))

theorem ref_integer {b : ℕ} (hb : 2 ≤ b) (a : ℕ) :
    ∃ j : ℤ, ((b:ℝ)-1)*((a:ℝ)/(b-1:ℕ)) = j := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨a,?_⟩
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one,Int.cast_natCast,
    mul_div_cancel₀ _ (by linarith : (b:ℝ)-1 ≠ 0)]

theorem code_ref {b : ℕ} (hb : 2 ≤ b) (ℓ s a : ℕ) :
    cost (code b ℓ ((a:ℝ)/(b-1:ℕ)) s (rep (b-1) a,rep (b-1) a)) = 0 := by
  let q := ((a:ℝ)/(b-1:ℕ))
  have he (i : ℕ) : offset q (q*(b:ℝ)^i) = 0 := by
    induction i with
    | zero => simp [offset]
    | succ i ih => rw [pow_succ,← mul_assoc,recurrence (ref_integer hb a),ih]; simp
  have h (x : Nodes ℓ) : code b ℓ q s (rep (b-1) a,rep (b-1) a) x = 0 := by
    cases x <;> simp [code,symAt,symbol,freq_rep (by omega : 0 < b-1),show (a:ℝ)/(b-1:ℕ) = q from rfl,he]
  change cost (code b ℓ q s _) = 0
  simp [cost,h]

end Niceness.Audit.Joint.Perm
