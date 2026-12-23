import LowInit
import Bands

/-!
# Decoupling by a finite translation average

A shift by (b-1)t preserves the sieve congruence. Within any one pair
of leading words the only losses are at the right boundary. Averaging
over t runs the low residue through all possibilities.
-/

noncomputable section
namespace Niceness.Audit.Low
open Finset C3
variable {b g : ℕ}

def headPair (b g n : ℕ) : ℕ × ℕ :=
  (n^2 / b^(len b (n^2)-g), n^3 / b^(len b (n^3)-g))

def heads (b g n : ℕ) : List ℕ := paired b g (headPair b g n)

theorem actual_digits (hb : 2 ≤ b) (m : ℕ) :
    Nat.digits b m = lowDigits b m (len b m) := by
  apply List.ext_getElem
  · simp [lowDigits,len]
  intro i hi hi'
  rw [← List.getD_eq_getElem _ 0 hi,Nat.getD_digits _ _ hb]
  simp [lowDigits,dig]

private theorem shell_split (p : Joint.Params) (hb : 2 ≤ b) (n j : ℕ)
    (h : 2 * Joint.guard p b ≤ len b (n^j)) :
    Joint.shell p b n j = lowDigits b (n^j) (Joint.guard p b) ++
      lowDigits b (n^j/b^(len b (n^j)-Joint.guard p b)) (Joint.guard p b) := by
  let g := Joint.guard p b
  let L := len b (n^j)
  have h₀ : g ≤ L := by unfold g L; omega
  have hl : ∀ m k : ℕ, (lowDigits b m k).length = k := by simp [lowDigits]
  have ht : (Nat.digits b (n^j)).take g = lowDigits b (n^j) g := by
    rw [actual_digits hb]
    change (lowDigits b _ L).take g = _
    rw [show L = g + (L-g) by omega,low_cat]
    exact List.take_append_of_le_length (by rw [hl])
      |>.trans (List.take_of_length_le (by rw [hl]))
  have hd : (Nat.digits b (n^j)).drop (L-g) =
      lowDigits b (n^j/b^(L-g)) g := by
    rw [actual_digits hb]
    change (lowDigits b _ L).drop _ = _
    conv_lhs => arg 2; rw [show L = (L-g)+g by omega,low_cat]
    rw [List.drop_append_of_le_length (by rw [hl]), List.drop_eq_nil_of_le (by rw [hl]), List.nil_append]
  unfold Joint.shell Joint.width
  dsimp only
  rw [show Joint.guard p b + (len b (n^j)-2*Joint.guard p b) = L-g by unfold g L; omega]
  rw [ht,hd]

/-- The actual exterior count is this word weight even when labels repeat. -/
theorem assignments_eq (p : Joint.Params) (hb : 2 ≤ b) {n : ℕ}
    (h : Joint.Room p b n) (t : Joint.Target b) :
    Joint.assignments p b n t = weight (Joint.inventory b t)
      (heads b (Joint.guard p b) n ++ lowWord b (Joint.guard p b) n) := by
  unfold Joint.assignments Joint.exteriorCount weight counts
  rw [shell_split p hb n 2 h.1,shell_split p hb n 3 h.2]
  congr 2
  funext i
  simp only [heads,headPair,paired,lowWord,List.count_append]
  omega

theorem head_mem (hb : 2 ≤ b) (g n : ℕ) : headPair b g n ∈ lattice (b^g) := by
  have h (m : ℕ) : m / b^(len b m - g) < b^g := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add]
    exact (lt_pow_len hb m).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  exact mem_product.mpr ⟨mem_range.mpr (h _),mem_range.mpr (h _)⟩

private theorem len_bounds (hb : 2 ≤ b) {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) (j : ℕ) :
    len b (x^j) ≤ len b (y^j) := by
  have hy : 0 < y := hx.trans_le hxy
  rw [len_eq_log hb (by positivity),len_eq_log hb (by positivity)]
  exact Nat.succ_le_succ (Nat.log_mono_right (Nat.pow_le_pow_left hxy _))

/-- Each fiber of the leading words is an interval within each residue class. -/
theorem head_between (hb : 2 ≤ b) {n m z : ℕ} (hn : n ∈ A b) (hm : m ∈ A b)
    (hz : n ≤ z) (hz' : z ≤ m) (hc : Nat.ModEq (b-1) n z)
    (hh : headPair b g n = headPair b g m) :
    z ∈ A b ∧ headPair b g z = headPair b g n := by
  have hn0 := Nat.pos_of_ne_zero (Joint.root_size hb hn).1
  have hz0 := hn0.trans_le hz
  have h₂ := len_bounds hb hn0 hz 2
  have h₃ := len_bounds hb hn0 hz 3
  have h₂' := len_bounds hb hz0 hz' 2
  have h₃' := len_bounds hb hz0 hz' 3
  rw [mem_sieveRoots hb (by decide)] at hn hm ⊢
  obtain ⟨hn,hres⟩ := hn
  obtain ⟨hm,_⟩ := hm
  refine ⟨⟨by omega, ((hc.pow 2).add (hc.pow 3)).symm.trans hres⟩,?_⟩
  have h (j : ℕ) (hj : j = 2 ∨ j = 3) :
      z^j / b^(len b (z^j)-g) = n^j / b^(len b (n^j)-g) := by
    have a : len b (m^j) = len b (n^j) := by rcases hj with rfl|rfl <;> omega
    have c : len b (z^j) = len b (n^j) := by rcases hj with rfl|rfl <;> omega
    have e : n^j / b^(len b (n^j)-g) = m^j / b^(len b (m^j)-g) := by
      rcases hj with rfl|rfl
      · exact congrArg Prod.fst hh
      · exact congrArg Prod.snd hh
    rw [a] at e
    rw [c]
    exact le_antisymm ((Nat.div_le_div_right (Nat.pow_le_pow_left hz' _)).trans_eq e.symm)
      (Nat.div_le_div_right (Nat.pow_le_pow_left hz _))
  exact Prod.ext (h 2 (.inl rfl)) (h 3 (.inr rfl))

/-- For a nonnegative function bounded by four on a finite set, any
injective partial translation contained in that set accounts for all
but at most four times the number of removed terms. -/
private theorem shift_compare {S : Finset ℕ} (h : ℕ) (F : ℕ → ℝ)
    (hF : ∀ n, 0 ≤ F n ∧ F n ≤ 4)
    (closed : ∀ n ∈ S, ∀ m ∈ S, n+h ≤ m → n+h ∈ S) :
    |(∑ n ∈ S, F n) - ∑ n ∈ S, F (n+h)| ≤ 4*h := by
  by_cases hs : S.Nonempty
  · let m := S.max' hs
    let G := S.filter (fun n => n+h ≤ m)
    let T := G.image (fun n => n+h)
    have hG : G ⊆ S := filter_subset _ _
    have hT : T ⊆ S := by
      intro y hy
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
      exact closed n (hG hn) m (S.max'_mem hs) (mem_filter.mp hn).2
    have hinj : Function.Injective (fun n : ℕ => n+h) := fun _ _ e => Nat.add_right_cancel e
    have hbad : (S \ G).card ≤ h := by
      have sub : (S \ G).image (fun n => n+h) ⊆ Ioc m (m+h) := by
        intro y hy
        obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
        obtain ⟨hn,hn'⟩ := mem_sdiff.mp hn
        exact mem_Ioc.mpr ⟨lt_of_not_ge (fun h => hn' (mem_filter.mpr ⟨hn,h⟩)),
          Nat.add_le_add_right (S.le_max' _ hn) _⟩
      simpa [card_image_of_injective _ hinj] using card_le_card sub
    have hbad' : (S \ T).card ≤ h := by
      rwa [card_sdiff_of_subset hT, show T.card = G.card from card_image_of_injective _ hinj,
        ← card_sdiff_of_subset hG]
    have hsum : (∑ n ∈ T, F n) = ∑ n ∈ G, F (n+h) := sum_image hinj.injOn
    have bound : ∀ R : Finset ℕ, R.card ≤ h → ∀ j : ℕ,
        0 ≤ ∑ n ∈ R, F (n+j) ∧ (∑ n ∈ R, F (n+j)) ≤ 4*h := by
      intro R hR j
      refine ⟨sum_nonneg (fun _ _ => (hF _).1),?_⟩
      apply (sum_le_sum (s := R) (fun n _ => (hF (n+j)).2)).trans
      rw [sum_const,nsmul_eq_mul,mul_comm]
      gcongr
    have h₁ := bound (S \ T) hbad' 0
    simp only [add_zero] at h₁
    have h₂ := bound (S \ G) hbad h
    rw [← sum_sdiff hT, ← sum_sdiff hG (f := fun n => F (n+h)),hsum,abs_le]
    constructor <;> linarith
  · simp [not_nonempty_iff_eq_empty.mp hs]

theorem shifted_average (hb : 2 ≤ b) (g t : ℕ) (ν : Fin b → ℕ)
    (hν : Completion.D ν ≤ 4) :
    |(∑ n ∈ A b, weight ν (heads b g n ++ lowWord b g n)) -
      ∑ n ∈ A b, weight ν (heads b g n ++ lowWord b g (n+(b-1)*t))| ≤
       ((b:ℝ)^g)^2 * (4 * ((b-1:ℕ):ℝ) * t) := by
  let h := (b-1)*t
  have hm (n : ℕ) (_ : n ∈ A b) := head_mem hb g n
  rw [← sum_fiberwise_of_maps_to hm,← sum_fiberwise_of_maps_to hm
    (f := fun n => weight ν (heads b g n ++ lowWord b g (n+(b-1)*t))),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hcell (p : ℕ × ℕ) (_ : p ∈ lattice (b^g)) :
      |(∑ n ∈ (A b).filter (fun n => headPair b g n = p),
        weight ν (heads b g n ++ lowWord b g n)) -
        ∑ n ∈ (A b).filter (fun n => headPair b g n = p),
          weight ν (heads b g n ++ lowWord b g (n+h))| ≤ 4*(h:ℝ) := by
    let F := fun x => weight ν (paired b g p ++ lowWord b g x)
    let S := (A b).filter (fun n => headPair b g n = p)
    have hs : ∀ n ∈ S, ∀ m ∈ S, n+h ≤ m → n+h ∈ S := by
      intro n hn m hm' hnm
      obtain ⟨hn,hp⟩ := mem_filter.mp hn
      obtain ⟨hm',hp'⟩ := mem_filter.mp hm'
      have hc : Nat.ModEq (b-1) n (n+h) := by unfold h; rw [Nat.ModEq,Nat.add_mul_mod_self_left]
      obtain ⟨hn',he⟩ := head_between hb hn hm' (Nat.le_add_right _ _) hnm hc
        (hp.trans hp'.symm)
      exact mem_filter.mpr ⟨hn',he.trans hp⟩
    have e (j : ℕ → ℕ) : (∑ n ∈ S, weight ν (heads b g n ++ lowWord b g (j n))) =
        ∑ n ∈ S, F (j n) :=
      sum_congr rfl fun n hn => by rw [heads,(mem_filter.mp hn).2]
    rw [e (fun n => n),e (fun n => n+h)]
    exact shift_compare h F (fun _ => weight_bounds hν _) hs
  refine (sum_le_sum hcell).trans_eq ?_
  rw [sum_const, lattice,card_product,card_range,nsmul_eq_mul]
  unfold h
  push_cast
  ring


theorem all_residues (hb : 2 ≤ b) (g n : ℕ) (F : List ℕ → ℝ) :
    (∑ t ∈ range (b^g), F (lowWord b g (n+(b-1)*t))) =
      ∑ x ∈ range (b^g), F (lowWord b g x) := by
  let f := fun t => (n+(b-1)*t) % b^g
  have hcop : Nat.Coprime (b^g) (b-1) := by
    apply Nat.Coprime.pow_left
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ b by omega)]
    rw [Nat.coprime_self_add_left]
    simp
  have hmap : Set.MapsTo f ↑(range (b^g)) ↑(range (b^g)) :=
    fun t _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  have hinj : Set.InjOn f ↑(range (b^g)) := by
    intro i hi j hj h
    have hc : Nat.ModEq (b^g) (n+(b-1)*i) (n+(b-1)*j) := h
    exact short_mod (mem_range.mp hi) (mem_range.mp hj) (dvd_refl _)
      (Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_left_cancel' n hc))
  apply sum_nbij f hmap hinj (surjOn_of_injOn_of_card_le f hmap hinj le_rfl)
  intro t _
  have h := periodic (by omega : 0 < b) g (f t) ((n+(b-1)*t) / b^g)
  unfold f at h
  rw [Nat.div_add_mod] at h
  exact congrArg F h

def independent (ν : Fin b → ℕ) (g d : ℕ) : ℝ :=
  ∑ n ∈ A b, (∑ x ∈ range (b^d), weight ν (heads b g n ++ lowWord b d x)) / (b:ℝ)^d

theorem decouple (p : Joint.Params) (hb : 2 ≤ b)
    (h : ∀ n ∈ A b, Joint.Room p b n) (t : Joint.Target b) :
    |(∑ n ∈ A b, Joint.assignments p b n t) -
      independent (Joint.inventory b t) (Joint.guard p b) (Joint.guard p b)| ≤
      4 * (b:ℝ) * (b:ℝ)^(3*Joint.guard p b) := by
  let g := Joint.guard p b
  let ν := Joint.inventory b t
  let M := ∑ n ∈ A b, Joint.assignments p b n t
  let N := fun j => ∑ n ∈ A b, weight ν (heads b g n ++ lowWord b g (n+(b-1)*j))
  have hsum : (∑ j ∈ range (b^g), N j) / (b:ℝ)^g = independent ν g g := by
    unfold N independent
    rw [sum_comm, sum_div]
    exact sum_congr rfl fun n _ => congrArg (fun u => u / (b:ℝ)^g)
      (all_residues hb g n (fun w => weight ν (heads b g n ++ w)))
  have hM : M = ∑ n ∈ A b, weight ν (heads b g n ++ lowWord b g n) :=
    sum_congr rfl fun n hn => assignments_eq p hb (h n hn) t
  let C := 4 * (b:ℝ) * (b:ℝ)^(3*g)
  have hbound (j : ℕ) (hj : j ∈ range (b^g)) : |M - N j| ≤ C := by
    rw [hM]
    refine (shifted_average hb g j ν (inventory_bound t)).trans ?_
    calc
      _ ≤ ((b:ℝ)^g)^2 * (4 * (b:ℝ) * (b:ℝ)^g) := by
        gcongr
        · omega
        · exact_mod_cast (mem_range.mp hj).le
      _ = C := by unfold C; rw [mul_comm 3 g,pow_mul]; ring
  have hdiff : M - independent ν g g =
      (∑ j ∈ range (b^g), (M-N j)) / (b:ℝ)^g := by
    rw [sum_sub_distrib, sub_div, hsum, sum_const, card_range, nsmul_eq_mul,
      Nat.cast_pow, mul_div_cancel_left₀ _ (by positivity)]
  rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (b:ℝ)^g)]
  apply div_le_iff₀ (by positivity) |>.mpr
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hbound).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow,mul_comm]

end Niceness.Audit.Low
#print axioms Niceness.Audit.Low.decouple
