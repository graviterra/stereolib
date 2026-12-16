import TetraStereo.Combinatorics.UniversalTwistSharp

/-! # From raw normal vectors to polynomial angular tests -/
namespace TetraStereo.Combinatorics.Universal.Twist
open HexagonStrip UniversalStereo
open scoped InnerProductSpace

noncomputable def unit (x : V) := ‖x‖⁻¹ • x

theorem normUnit {x : V} (h : x ≠ 0) : ‖unit x‖ = 1 := by
  have p := norm_pos_iff.mpr h
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),inv_mul_cancel₀ p.ne']

theorem orthUnit {a x : V} (h : ⟪a,x⟫_ℝ = 0) : ⟪a,unit x⟫_ℝ = 0 := by
  rw [unit,real_inner_smul_right,h,mul_zero]

theorem dotUnit (x y : V) : ⟪unit x,unit y⟫_ℝ = ⟪x,y⟫_ℝ / (‖x‖ * ‖y‖) := by
  rw [unit,unit,real_inner_smul_left,real_inner_smul_right,div_eq_mul_inv,mul_inv]
  ring

variable {ι : Type} {axis : V} {r : ι → V}

theorem anchorUnit (ne : ∀ i, r i ≠ 0) :
    Anchor axis (fun i => unit (r i)) ↔ Anchor axis r := by
  apply exists_congr
  intro i
  apply forall_congr'
  intro j
  have e : det axis (unit (r i)) (unit (r j)) =
      (‖r i‖⁻¹ * ‖r j‖⁻¹) * det axis (r i) (r j) := by
    simp [unit,det]; ring
  rw [e,mul_nonneg_iff_of_pos_left (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (ne i)))
    (inv_pos.mpr (norm_pos_iff.mpr (ne j))))]

def Good (axis : V) (r : ι → V) (q : ℝ) : Prop :=
  axis ≠ 0 ∧ (∀ i, r i ≠ 0) ∧ Align axis (fun i => unit (r i)) q

def floorBand (q : ℚ) : Band := { lower := some (2*q-1) }

def Meets (q : ℚ) (x y : V) : Prop := Bend (.above (-1)) x y ∧ Bend (floorBand q) x y

theorem meets_iff (q : ℚ) (x y : V) :
    Meets q x y ↔ x ≠ 0 ∧ y ≠ 0 ∧ -1 < ⟪unit x,unit y⟫_ℝ ∧
      2*(q:ℝ)-1 ≤ ⟪unit x,unit y⟫_ℝ := by
  have p : 0 < ‖x‖ * ‖y‖ ↔ x ≠ 0 ∧ y ≠ 0 := by
    rw [mul_pos_iff]
    simp [norm_pos_iff,not_lt.mpr (norm_nonneg x)]
  simp [Meets,Bend,floorBand,Band.above,Band.contains,dotUnit,p]
  tauto

variable [Fintype ι] [Nonempty ι]

theorem raw_iff (orth : ∀ i, ⟪axis,r i⟫_ℝ = 0) (q : ℚ) :
    Good axis r q ↔ axis ≠ 0 ∧ Anchor axis r ∧ ∀ i j, Meets q (r i) (r j) := by
  constructor
  · rintro ⟨a,n,h⟩
    exact ⟨a,(anchorUnit n).mp h.support.anchor,fun i j =>
      (meets_iff ..).mpr ⟨n i,n j,h.pairs (fun k => normUnit (n k)) i j⟩⟩
  rintro ⟨a,k,p⟩
  simp only [meets_iff] at p
  have n (i) := (p i i).1
  exact ⟨a,n,(margin a (fun i => normUnit (n i)) (fun i => orthUnit (orth i))).mpr
    ⟨(anchorUnit n).mpr k,fun i j => (p i j).2.2⟩⟩

theorem raw_strict (orth : ∀ i, ⟪axis,r i⟫_ℝ = 0) :
    (∃ q, 1/2 < q ∧ Good axis r q) ↔ axis ≠ 0 ∧ ∀ i j, 0 < ⟪r i,r j⟫_ℝ := by
  have pos (ne : ∀ i, r i ≠ 0) (i j) :
      0 < ⟪unit (r i),unit (r j)⟫_ℝ ↔ 0 < ⟪r i,r j⟫_ℝ := by
    rw [dotUnit,div_pos_iff_of_pos_right
      (mul_pos (norm_pos_iff.mpr (ne i)) (norm_pos_iff.mpr (ne j)))]
  constructor
  · rintro ⟨q,g,a,n,h⟩
    exact ⟨a,fun i j => (pos n i j).mp ((strict_iff a (fun k => normUnit (n k))
      (fun k => orthUnit (orth k))).mp ⟨q,g,h⟩ i j)⟩
  rintro ⟨a,h⟩
  have n (i) : r i ≠ 0 := by
    intro e
    simpa [e] using h i i
  obtain ⟨q,g,s⟩ := (strict_iff a (fun i => normUnit (n i))
    (fun i => orthUnit (orth i))).mpr (fun i j => (pos n i j).mpr (h i j))
  exact ⟨q,g,a,n,s⟩

assert_kernel_only anchorUnit
assert_kernel_only raw_iff
assert_kernel_only raw_strict
end TetraStereo.Combinatorics.Universal.Twist
