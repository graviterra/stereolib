import TetraStereo.Combinatorics.UniversalMolFluxDepthRingLifts

/-!
# The four positions in their physical order around the polygon

Cut immediately after the forced block. Visit the last two left edges,
then all right edges backwards, then the first two left edges. The
remaining edges have the common sign. All indices here start at zero.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip

open Counting
variable {n : ℕ}

abbrev width (n : ℕ) := 2*n+5
abbrev Record (n : ℕ) := Bool × {s : Finset (Fin (width n)) // s.card = 4}

def index : Slot n → Fin (width n)
  | .inl i => ⟨if i.val < 2 then 2*n+3+i.val else i.val-2, by unfold width; split <;> omega⟩
  | .inr j => ⟨2*n+2-j.val, by unfold width; omega⟩

def slot (i : Fin (width n)) : Slot n :=
  if h : i.val < 2 then .inl ⟨i.val+2,by omega⟩
  else if h' : i.val < 2*n+3 then .inr ⟨2*n+2-i.val,by unfold top; omega⟩
  else .inl ⟨i.val-(2*n+3),by have := i.isLt; unfold width at this; omega⟩

def path (n : ℕ) : Slot n ≃ Fin (width n) where
  toFun := index
  invFun := slot
  left_inv i := by
    cases i with
    | inl i => fin_cases i <;> simp [index,slot]
    | inr j =>
      have := j.isLt
      unfold top at this
      simp only [index,slot]
      split_ifs <;> try omega
      congr 1
      apply Fin.ext
      simp
      omega
  right_inv i := by
    apply Fin.ext
    have := i.isLt
    unfold width at this
    unfold slot
    split_ifs <;> simp only [index] <;> (try split_ifs) <;> omega

def positions (n : ℕ) :
    {s : Finset (Slot n) // s.card = 4} ≃ {s : Finset (Fin (width n)) // s.card = 4} where
  toFun s := ⟨s.val.map (path n).toEmbedding,by rw [Finset.card_map,s.property]⟩
  invFun s := ⟨s.val.map (path n).symm.toEmbedding,by rw [Finset.card_map,s.property]⟩
  left_inv s := by ext; simp
  right_inv s := by ext; simp

def record (n : ℕ) : {w : PackedSigns n // Balanced w} ≃ Record n :=
  (Counting.equiv n).trans (Equiv.prodCongr (Equiv.refl _) (positions n))

noncomputable def toJoint (hn : 3 ≤ n) : Record n ≃ {w // Joint n w} :=
  (record n).symm.trans (pairEquiv hn)

noncomputable def toShape (hn : 3 ≤ n) : Record n ≃ {x // Attained n x} :=
  (toJoint hn).trans (shapeEquiv n)

theorem occupied (w : {w : PackedSigns n // Balanced w}) (i : Fin (width n)) :
    i ∈ (record n w).2.val ↔ symbol w.val (slot i) = w.val.1 2 := by
  change i ∈ (marks w.val).map (path n).toEmbedding ↔ _
  have e : slot i = (path n).symm i := rfl
  rw [e]
  simp [marks]

assert_kernel_only path
assert_kernel_only positions
assert_kernel_only record
assert_kernel_only toJoint
assert_kernel_only toShape
assert_kernel_only occupied
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip

