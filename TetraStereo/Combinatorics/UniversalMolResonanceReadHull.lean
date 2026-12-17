import TetraStereo.Combinatorics.UniversalMolResonanceReadRing

/-!
# A two-site observable outside the affine hull of matching mixtures

Compare the two possible left partners of a right site. Every matching
has independent fair left bits. On shared strings the partners must agree.
A single bit testing agreement on all common constraints attains the
sharp diagonal gap for the equal positive sum against all mixtures.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin
open Equiv Finset
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {T : Type*} [Fintype T]

/-- Opposite physical spins on the same side are different bits. -/
def differing (j k : I) (z _w : I → Bool) : ℝ := if z j = z k then 0 else 1

theorem baseline (R : Perm I) (j k : I) (hne : j ≠ k) :
    entry R R (differing j k) = 1/2 := by
  have hu := unattached R (R.symm j) k (by simpa)
  have e : entry R R (differing j k) + entry R R (opposite (R.symm j) k) = overlap R R := by
    rw [overlap, entry_eq, entry_eq, entry_eq, ← add_div, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro z _
    simp only [differing, opposite, if_true, Function.comp_apply, Equiv.apply_symm_apply]
    split <;> simp
  rw [overlap_self,hu] at e
  linarith only [e]

theorem cross_zero (P Q : Perm I) (i : I) :
    entry P Q (differing (P i) (Q i)) = 0 := by
  rw [entry_eq]
  have h (z : I → Bool) :
      (if z ∘ P = z ∘ Q then differing (P i) (Q i) z (z ∘ P) else 0) = 0 := by
    split
    · rename_i eq
      exact if_pos (show z (P i) = z (Q i) from congrFun eq i)
    rfl
  simp [h]

theorem same_side (P Q : Perm I) (i : I) (h : P i ≠ Q i) :
    diagonal P Q (differing (P i) (Q i)) = ⟨1/2,0,1/2⟩ := by
  rw [diagonal, baseline _ _ _ h, baseline _ _ _ h, cross_zero]

/-- Even signed weights are allowed. Only the sum-to-one condition matters. -/
theorem outside_hull (P Q : Perm I) (i : I) (h : P i ≠ Q i)
    {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (R : T → Perm I) (weight : T → ℝ) (total : ∑ t, weight t = 1) :
    let g := differing (P i) (Q i)
    read (overlap P Q) (diagonal P Q g) x y ≠
      ∑ t, weight t * entry (R t) (R t) g := by
  obtain ⟨pos,le⟩ := overlap_bounds P Q i h
  have hs : |overlap P Q| < 1 := by rw [abs_of_pos pos]; linarith
  dsimp only
  rw [same_side P Q i h]
  simp_rw [baseline _ _ _ h]
  rw [← sum_mul,total,one_mul]
  dsimp only [read]
  intro he
  rw [div_eq_iff (mass_pos hs (Or.inl hx)).ne',mass] at he
  exact mul_ne_zero (mul_ne_zero pos.ne' hx) hy (by linarith only [he])

theorem ring_reading (n : ℕ) :
    let Q := finRotate (n+2)
    read (overlap 1 Q) (diagonal 1 Q (differing 0 (Q 0))) 1 1 =
      1/2 - 1/(2*(2^(n+1)+1)) := by
  have h : (1 : Perm (Fin (n+2))) 0 ≠ finRotate (n+2) 0 := by
    change (0 : Fin (n+2)) ≠ _
    rw [finRotate_apply_zero]
    exact zero_ne_one
  dsimp only
  have eq := same_side 1 (finRotate (n+2)) 0 h
  rw [Perm.one_apply] at eq
  rw [eq,ring_overlap (n+1)]
  dsimp only [read,mass]
  field_simp
  ring

theorem hexagon_reading :
    let Q := finRotate 3
    read (overlap 1 Q) (diagonal 1 Q (differing 0 (Q 0))) 1 1 = 2/5 :=
  (ring_reading 1).trans (by norm_num)

/-- A one-bit event involving only left spins. -/
def compatible (P Q : Perm I) (z _w : I → Bool) : ℝ := if z ∘ P = z ∘ Q then 1 else 0

theorem compatible_base (P Q R : Perm I) :
    entry R R (compatible P Q) = overlap P Q := by
  simp [entry_eq,overlap,compatible]

theorem minimax_attained (P Q : Perm I)
    (R : T → Perm I) (weight : T → ℝ) (total : ∑ t, weight t = 1) :
    let g := compatible P Q
    let s := overlap P Q
    (∀ z w, 0 ≤ g z w ∧ g z w ≤ 1) ∧
      read s (diagonal P Q g) 1 1 - (∑ t, weight t * entry (R t) (R t) g) =
        s*(1-s)/(1+s) := by
  constructor
  · intro z w
    unfold compatible
    split <;> norm_num
  have cross : entry P Q (compatible P Q) = overlap P Q := by
    rw [overlap,entry_eq,entry_eq]
    congr 1
    apply sum_congr rfl
    intro z _
    unfold compatible
    split <;> simp_all
  have pos : 0 < overlap P Q := by rw [overlap_components]; positivity
  dsimp only [diagonal,read,mass]
  simp_rw [compatible_base,cross]
  rw [← sum_mul,total,one_mul]
  field_simp
  ring

assert_kernel_only baseline
assert_kernel_only cross_zero
assert_kernel_only outside_hull
assert_kernel_only ring_reading
assert_kernel_only hexagon_reading
assert_kernel_only minimax_attained

end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin
