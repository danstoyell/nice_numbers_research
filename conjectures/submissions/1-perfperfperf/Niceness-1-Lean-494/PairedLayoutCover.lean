import PairedLayoutBands

/-! Splitting the three remaining intervals at full nuisance width. -/
noncomputable section
namespace Niceness.Audit.PairedLayout
open Finset AuxNiceness.C3.Cost.Mid Many
open scoped Classical
set_option maxRecDepth 8000

variable {b L u j a t m d k r : ℕ}

def value {M : ℕ} (l : List (BandAB M)) (n : ℤ) := (l.map fun D => digitAB D n).prod

structure Cover (b L u j a t : ℕ) (l : List (BandAB (P b L u))) : Prop where
  valid : ∀ D ∈ l, Valid b L u j a t D
  size : l.length ≤ 50000000000000000000

variable [NeZero b]

theorem Pick.cover (p : Pick L u j a t) (hb : 1000 ≤ b) (f : WeightsAI b)
    (hr : r=2 ∨ r=3) (lo : low L u ≤ m) (hi : m+d ≤ high L u r)
    (sep : j=r → m+d ≤ a ∨ a+t ≤ m) :
    ∃ l, Cover b L u j a t l ∧ ∀ n : ℕ, value l n = rawAI b m d r n f := by
  have fit := hi.trans (p.levels _)
  let z := bandAI (show P b L u=b^base L u from rfl) fit hr f u
  let I := piecesAI d u
  refine ⟨I.toList.map z,⟨?_,?_⟩,?_⟩
  · intro D h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    have h₁ : m ≤ placeAI m d u i := Nat.le_add_right _ _
    have h₂ : placeAI m d u i + lenAI d u i ≤ m+d := by unfold placeAI lenAI;omega
    exact p.valid hb (z i) (m:=placeAI m d u i) (d:=lenAI d u i) rfl rfl
      (lo.trans h₁) (h₂.trans hi) (min_le_left _ _) (fun e => (sep e).imp
        (h₂.trans ·) (·.trans h₁))
  · unfold I
    rw [List.length_map,length_toList,piecesAI,card_range]
    have := p.upper
    have up := p.up
    unfold base at fit
    rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul up]
    omega
  intro n
  rw [value,List.map_map]
  have v : (I.toList.map (fun i => digitAB (z i) n)).prod =
      productAB I z n := by rw [← List.prod_toFinset _ I.nodup_toList,toList_toFinset];rfl
  exact v.trans (bands_eqAI rfl fit hr f p.up n)

def readTarget (b j a t : ℕ) (v : ZMod (b^t) → ℂ) (n : ℤ) :=
  v (windowAB (b^a) (b^t) (n^j))

def mid (b j a t : ℕ) (v : ZMod (b^t) → ℂ) {M : ℕ} (l : List (BandAB M)) (n : ℤ) :=
  readTarget b j a t v n * value l n

theorem Pick.selected (p : Pick L u j a t) (hb : 1000 ≤ b) (f : WeightsAI b) :
    ∃ l : List (BandAB (P b L u)), (∀ D ∈ l, Valid b L u j a t D) ∧
      l.length ≤ 100000000000000000000 ∧
      ∀ n : ℕ, mid b j a t (AuxNiceness.C3.Cost.Carry.wordW b t (sliceAI f a)) l n =
        rawAI b (low L u) (span L u j) j n f := by
  have z := p.bottom
  have q := p.top
  obtain ⟨l₁,s₁,e₁⟩ := p.cover hb f p.kind le_rfl
    (by omega : low L u+(a-low L u) ≤ high L u j) (fun _ => Or.inl (by omega))
  obtain ⟨l₂,s₂,e₂⟩ := p.cover hb f p.kind (by omega : low L u ≤ a+t)
    (by omega : a+t+(high L u j-(a+t)) ≤ high L u j) (fun _ => Or.inr le_rfl)
  refine ⟨l₁++l₂,?_,?_,?_⟩
  · exact fun D h => (List.mem_append.mp h).elim (s₁.valid D) (s₂.valid D)
  · rw [List.length_append];have := s₁.size;have := s₂.size;omega
  intro n
  have e : span L u j=(a-low L u)+(t+(high L u j-(a+t))) := by unfold high at *;omega
  rw [mid,show value (l₁++l₂) n = value l₁ n * value l₂ n by simp [value],
    e₁,e₂,e,part_joinAI f _ (a-low L u) _,Nat.add_sub_of_le z,part_joinAI f a t]
  have h : readTarget b j a t (AuxNiceness.C3.Cost.Carry.wordW b t (sliceAI f a)) n =
      rawAI b a t j n f := by rw [readTarget,← Nat.cast_pow];exact evalAI f _ _ _
  rw [h]
  ring

end Niceness.Audit.PairedLayout
