import TetraStereo.Combinatorics.UniversalShapeTopology

/-!
# Deciding ordinary local minima and strict minima up to rigid motion

The distance and signed-volume list supplies a complete local coordinate
test on the quotient. The admissible set is required to be invariant.
The energy need only be invariant there. The requested target selects
the centre, and imposes no restriction on its competitors.
-/

namespace TetraStereo.Combinatorics.UniversalStereo

open Universal Universal.Energy HexagonCage Set Filter Topology

variable {I : Type} (atoms : List I) (full : ∀ i, i ∈ atoms)
  (A T : (Coord I → ℝ) → Prop) (E : (Coord I → ℝ) → ℝ)
  (hA : ∀ y z, Proper (decode y) (decode z) → (A y ↔ A z))
  (hE : ∀ y z, Proper (decode y) (decode z) → A y → E y = E z)

include full hA in
theorem shape_within_iff (x : Coord I → ℝ) {P : (Coord I → ℝ) → Prop}
    (transfer : ∀ y z, Proper (decode y) (decode z) → A y → P y → P z) :
    (∀ᶠ y in 𝓝[{y | A y}] x, P y) ↔
      ∃ r > 0, ∀ y, A y → delta (shape atoms) x y < r → P y := by
  simp only [eventually_nhdsWithin_iff,mem_setOf_eq]
  have stable (y z : Coord I → ℝ) (m : Proper (decode y) (decode z)) :
      (A y → P y) → A z → P z := by
    intro h az
    have ay := (hA y z m).mpr az
    exact transfer y z m ay (h ay)
  rw [shape_nhds_iff atoms full x stable]
  exact exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h y ay lt => h y lt ay,fun h y lt ay => h y ay lt⟩

include full hA hE

theorem shape_local_iff : Criterion A T E (delta (shape atoms)) .localMin ↔
    ∃ x, A x ∧ T x ∧ IsLocalMinOn E {y | A y} x := by
  have equiv (x) : IsLocalMinOn E {y | A y} x ↔
      ∃ r > 0, ∀ y, A y → delta (shape atoms) x y < r → E x ≤ E y :=
    shape_within_iff atoms full A hA x (P := fun y => E x ≤ E y)
      (fun y z m ay le => le.trans_eq (hE y z m ay))
  constructor
  · rintro ⟨x,r,hr,ax,tx,better⟩
    exact ⟨x,ax,tx,(equiv x).mpr ⟨r,hr,better⟩⟩
  rintro ⟨x,ax,tx,low⟩
  obtain ⟨r,hr,better⟩ := (equiv x).mp low
  exact ⟨x,r,hr,ax,tx,better⟩

theorem shape_strict_iff : Criterion A T E (delta (shape atoms)) .strictShapeMin ↔
    ∃ x, A x ∧ T x ∧ IsLocalMinOn E {y | A y} x ∧
      ∀ᶠ y in 𝓝[{y | A y}] x, E x = E y → Proper (decode x) (decode y) := by
  have equiv (x) :
      (IsLocalMinOn E {y | A y} x ∧
        ∀ᶠ y in 𝓝[{y | A y}] x, E x = E y → Proper (decode x) (decode y)) ↔
      ∃ r > 0, ∀ y, A y → delta (shape atoms) x y < r →
        E x ≤ E y ∧ (E x = E y → delta (shape atoms) x y = 0) := by
    simp only [← delta_shape_zero atoms full]
    have move (y z) (m : Proper (decode y) (decode z)) (ay : A y) :
        (E x ≤ E y ∧ (E x = E y → delta (shape atoms) x y = 0)) →
        E x ≤ E z ∧ (E x = E z → delta (shape atoms) x z = 0) := by
      rw [hE y z m ay,delta_shape_motion atoms full x m]
      exact id
    have h := shape_within_iff atoms full A hA x (P := fun y =>
      E x ≤ E y ∧ (E x = E y → delta (shape atoms) x y = 0)) move
    rw [eventually_and] at h
    exact h
  constructor
  · rintro ⟨x,r,hr,ax,tx,better⟩
    exact ⟨x,ax,tx,(equiv x).mpr ⟨r,hr,better⟩⟩
  rintro ⟨x,ax,tx,low⟩
  obtain ⟨r,hr,better⟩ := (equiv x).mp low
  exact ⟨x,r,hr,ax,tx,better⟩

assert_kernel_only shape_within_iff
assert_kernel_only shape_local_iff
assert_kernel_only shape_strict_iff

end TetraStereo.Combinatorics.UniversalStereo
