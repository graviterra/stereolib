import TetraStereo.Combinatorics.UniversalNoiseInverseHand
import TetraStereo.Combinatorics.UniversalNoiseBlockRank

/-! # Exact cut rank for repeated observations of one labelled ring

The left and right data concern the same ordered sites. We count
mismatches of measured signs against a single spatial realization.
The numeric chord data here are exact and common to the two sides.
-/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex.Cut
open HexagonStrip UniversalStereo Choice.Orbit.Cut Layers
open scoped symmDiff
noncomputable section

variable {n m t : ℕ} {v : Reading} {s q : ℝ} {i : Fin 3}

def hand (p : Fin 6 → V) (i : Fin 3) := decide (0 < turn p i)

theorem hands (fit : Inverse.FitsRing v s q) (ne : ¬ ∀ j, v j = v 0)
    (top : ∀ j, v j ≤ v i) (b : Bool) :
    ∃ p, Cycle q p ∧ (∀ j, s*obs p j = v j) ∧ hand p i = b := by
  obtain ⟨hs,lo,p,h,e⟩ := fit
  have nc : ¬ ∀ j, obs p j = obs p 0 := fun eq => ne (fun j => by rw [← e,← e,eq])
  have max (j : Fin 3) : obs p j ≤ obs p i :=
    le_of_mul_le_mul_left (by rw [e,e]; exact top j) hs
  by_cases ok : hand p i = b
  · exact ⟨p,h,e,ok⟩
  have g : Cycle q (-p) := fun j => by simp only [Atlas.neg_distance]; exact h j
  have rev : obs (-p) = obs p := by simp only [obs,Atlas.neg_distance]
  refine ⟨-p,g,by rw [rev]; exact e,?_⟩
  have nz := h.turn_nonzero lo nc max
  have neg : turn (-p) i = -turn p i := Atlas.volume_neg _ _ _ _ _
  unfold hand at ok ⊢
  rw [neg]
  rcases lt_or_gt_of_ne nz with l|l <;> cases b <;>
    simp [l,l.not_gt] at ok ⊢

abbrev Word (n : ℕ) := Finset (Fin n)

def errors (b : Bool) (x : Word n) := if b then n - x.card else x.card

def copies (big : 2*t < n) : Layers Bool (Word n) t where
  cost := errors
  unique := by
    intro a b x f g
    cases a <;> cases b <;> simp [errors] at * <;> omega
  hit := by
    intro b j
    have ex (k : ℕ) (hk : k ≤ n) : ∃ x : Word n, x.card = k := by
      obtain ⟨x,_,eq⟩ := Finset.exists_subset_card_eq
        (show k ≤ (Finset.univ : Word n).card by simpa using hk)
      exact ⟨x,eq⟩
    cases b
    · exact ex j.val (by omega)
    obtain ⟨x,h⟩ := ex (n-j.val) (by omega)
    exact ⟨x,by simp [errors,h]; omega⟩

def agrees (v : Reading) (s q : ℝ) (i : Fin 3) (t : ℕ) (x : Word n) (y : Word m) :=
  ∃ p, Cycle q p ∧ (∀ j, s*obs p j = v j) ∧
    errors (hand p i) x + errors (hand p i) y ≤ t

variable (fit : Inverse.FitsRing v s q) (ne : ¬ ∀ j, v j = v 0) (top : ∀ j, v j ≤ v i)
    (a : 2*t < n) (b : 2*t < m)
include fit ne top

theorem agrees_eq : agrees (n:=n) (m:=m) v s q i t = joint (copies a) (copies b) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨p,_,_,h⟩
    exact ⟨hand p i,h⟩
  rintro ⟨sign,h⟩
  obtain ⟨p,f,e,w⟩ := hands fit ne top sign
  exact ⟨p,f,e,by rw [w]; exact h⟩

include a b

theorem exact (K : Type) [Field K] :
    let rel := agrees (n:=n) (m:=m) v s q i t
    Nat.card ↥(support rel) = 2*(t+1) ∧ (incidence rel K).rank = 2*(t+1) ∧
    (∃ A : Index Bool t → Set (Word n), ∃ B : Index Bool t → Set (Word m),
      ∀ x y, rel x y ↔ ∃ k, x ∈ A k ∧ y ∈ B k) ∧
    (∀ {T : Type} (A : T → Set (Word n)) (B : T → Set (Word m)),
      (∀ x y, rel x y ↔ ∃ k, x ∈ A k ∧ y ∈ B k) → Nonempty (Index Bool t ↪ T)) := by
  dsimp only
  rw [agrees_eq fit ne top a b]
  exact ⟨memory _ _,block_rank _ _ _,⟨left _,right _,cover _ _⟩,
    fun A B => optimal_cover _ _ A B⟩

assert_kernel_only hands
assert_kernel_only copies
assert_kernel_only agrees_eq
assert_kernel_only exact
end
end TetraStereo.Combinatorics.Universal.Noise.Hex.Cut
