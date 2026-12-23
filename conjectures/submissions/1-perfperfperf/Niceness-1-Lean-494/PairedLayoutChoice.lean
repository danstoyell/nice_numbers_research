import PairedLayoutScale

/-! Locating a dense target of prescribed width. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset AuxNiceness.C3.Cost.Mid Many Niceness.Audit.Circle
open scoped Classical
set_option maxRecDepth 8000

variable {b L u j t a s c : ℕ}

theorem Scale.locate (l : Scale (rootLen b) u) (i : Fin b)
    (hf : b ∈ powTwoFamily) (hs : (band b s).Nonempty)
    (hi : middle radius b s i ∧ ¬Many.upper UpperLayout.radius b s i) :
    rootLen b ≤ place s i+1+u ∧
      (exponent s i=2 → place s i+1 ≤ rootLen b+u) ∧
      place s i+1+1003*step u ≤ 2*rootLen b := by
  let L := rootLen b
  let x := place s i
  have pos : 0<(L:ℝ) := by exact_mod_cast l.lp
  have a : (10000000000000000000:ℝ)*u ≤ L := by exact_mod_cast l.lower
  have c : (L:ℝ) ≤ 20000000000000000000*u := by exact_mod_cast l.upper
  have h : x ∉ stripOutside L (exponent s i) radius := by
    have hh := hi.1
    simp only [middle,place,exponent,x,L] at hh ⊢
    split_ifs at * <;> tauto
  have e : ¬ (((x:ℝ)+1)/L < radius ∨ (exponent s i:ℝ)-radius < ((x:ℝ)+1)/L) :=
    fun w => h (mem_filter.mpr ⟨mem_range.mpr (place_lt hf hs i),w⟩)
  obtain ⟨low,high⟩ := not_or.mp e
  have lo := (le_div_iff₀ pos).mp (not_lt.mp low)
  have up := (div_le_iff₀ pos).mp (not_lt.mp high)
  unfold radius at lo up
  have ru : 0 ≤ (u:ℝ) := by positivity
  have left : L ≤ x+1+u := by
    exact_mod_cast (show (L:ℝ) ≤ (x:ℝ)+1+u by linarith only [lo,c,ru])
  have square (d : exponent s i=2) : x+1 ≤ L+u := by
    rw [d] at up
    norm_num at up
    exact_mod_cast (show (x:ℝ)+1 ≤ (L:ℝ)+u by linarith only [up,c,ru])
  refine ⟨left,square,?_⟩
  change x+1+1003*step u ≤ 2*L
  unfold step
  rcases exponent_cases s i with d|d
  · have := square d
    have : 10000000000000000000*u ≤ L := l.lower
    omega
  have si : s ≤ i.val := by unfold exponent at d;split at d <;> omega
  have e : UpperLayout.radius < |((x:ℝ)+1)/L-2| :=
    lt_of_not_ge (fun t => hi.2 ⟨si,by simpa only [place,x,ite_eq_right (not_lt.mpr si),L] using t⟩)
  rw [d] at up
  norm_num at up
  unfold UpperLayout.radius at e
  rcases lt_abs.mp e with a'|a'
  · have z := (lt_div_iff₀ pos).mp (show 2+1/500000000 < ((x:ℝ)+1)/L by linarith only [a'])
    linarith only [z,up,pos]
  have z := (div_lt_iff₀ pos).mp (show ((x:ℝ)+1)/L < 2-1/500000000 by linarith only [a'])
  exact_mod_cast (show (x:ℝ)+1+1003*(9000*(u:ℝ)) ≤ 2*L by linarith only [z,a,ru])

theorem Scale.pick (l : Scale L u) (tp : 0<t) (tu : t≤u) (kind : j=2 ∨ j=3)
    {x : ℕ} (lo : L≤x+1+u) (sq : j=2 → x+1≤L+u)
    (hi : x+1+1003*step u ≤ 2*L) (xa : a≤x) (xt : x<a+t) : Pick L u j a t := by
  have := l.room
  unfold step at *
  refine ⟨l,kind,tp,tu,?_,?_,?_,?_,?_⟩
  · unfold low step;omega
  · rcases kind with rfl|rfl
    · rw [l.high₂];unfold step;omega
    rw [l.high₃];unfold base step;omega
  · unfold base step;omega
  · intro e;have := sq e;unfold base step;omega
  unfold base step;omega

def atPower (C : Finset (Fin b)) (s j : ℕ) := C.filter fun i => exponent s i=j
def places (C : Finset (Fin b)) (s j : ℕ) := (atPower C s j).image (place s)
def inside (C : Finset (Fin b)) (s j a t : ℕ) :=
  (range t).filter fun i => a+i ∈ places C s j

theorem choose_power (C : Finset (Fin b)) (s : ℕ) :
    ∃ j, (j=2 ∨ j=3) ∧ C.card ≤ 2*(places C s j).card := by
  have e (j : ℕ) : (places C s j).card = (atPower C s j).card := by
    apply card_image_iff.mpr
    intro i hi k hk h
    exact address_inj s (show (exponent s i,place s i)=(exponent s k,place s k) from
      Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm) h)
  have a : C ⊆ atPower C s 2 ∪ atPower C s 3 := by
    intro i hi
    exact mem_union.mpr ((exponent_cases s i).imp (fun h => mem_filter.mpr ⟨hi,h⟩)
      (fun h => mem_filter.mpr ⟨hi,h⟩))
  have h := (card_le_card a).trans (card_union_le _ _)
  by_cases c : (atPower C s 2).card ≤ (atPower C s 3).card
  · exact ⟨3,Or.inr rfl,by rw [e];omega⟩
  exact ⟨2,Or.inl rfl,by rw [e];omega⟩

theorem Scale.choose (l : Scale (rootLen b) u) (tp : 0<t) (tu : t≤u)
    (cap : rootLen b ≤ c*t)
    (hf : b ∈ powTwoFamily) (hs : (band b s).Nonempty)
    (C : Finset (Fin b)) (cp : C.Nonempty)
    (hc : ∀ i ∈ C, middle radius b s i ∧ ¬Many.upper UpperLayout.radius b s i) :
    ∃ j a, Pick (rootLen b) u j a t ∧ C.card ≤ (4*c+2)*(inside C s j a t).card := by
  obtain ⟨j,k,h⟩ := choose_power C s
  have pos := card_pos.mpr cp
  have sub : places C s j ⊆ range (2*rootLen b) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := (l.locate i hf hs (hc i (mem_filter.mp hi).1)).2.2
    exact mem_range.mpr (by omega)
  obtain ⟨m,_,⟨z,hz⟩,e⟩ := chooseAI tp (places C s j) sub (card_pos.mp (by omega))
  obtain ⟨zl,zh⟩ := mem_filter.mp hz
  rw [mem_range,lenAI] at zl
  obtain ⟨i,hi,eq⟩ := mem_image.mp zh
  obtain ⟨hi,ji⟩ := mem_filter.mp hi
  obtain ⟨lo,sq,hi⟩ := l.locate i hf hs (hc i hi)
  rw [ji] at sq
  have f : (piecesAI (2*rootLen b) t).card ≤ 2*c+1 := by
    rw [piecesAI,card_range,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul tp,Nat.succ_mul (2*c+1),add_mul,mul_assoc]
    omega
  have st : insideAI (places C s j) (2*rootLen b) t m ⊆ inside C s j (m*t) t := by
    intro r hr
    obtain ⟨a,b⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp a).trans_le (min_le_left _ _)),b⟩
  refine ⟨j,m*t,l.pick tp tu k lo sq hi (by omega) (by omega),?_⟩
  have z := e.trans (Nat.mul_le_mul f (card_le_card st))
  rw [show 4*c+2=2*(2*c+1) by omega,mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ z)

end Niceness.Audit.PairedLayout
