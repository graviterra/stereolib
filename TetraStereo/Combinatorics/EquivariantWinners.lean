import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.Hom
import TetraStereo.KernelOnly

/-! # Symmetry-compatible choices of local winners

The group acts on sites and candidate winners, and the projection gives
the site of each candidate. A global choice is an equivariant section of
this projection. The existence proof uses classical choice of orbit
representatives and transports; it needs no finiteness assumptions.
-/

namespace TetraStereo.Combinatorics.EquivariantWinners

open MulAction

variable {G X W : Type*} [Group G] [MulAction G X] [MulAction G W]

/-- A stabilizer-fixed winner is carried to the same winner by any two group
elements carrying its site to the same target. -/
theorem transport_independent {x : X} {w : W}
    (fixed : stabilizer G x ≤ stabilizer G w) {g h : G} (same : g • x = h • x) :
    g • w = h • w := by
  have atSite : (h⁻¹ * g) • x = x := by rw [mul_smul, same, inv_smul_smul]
  have atWinner := mem_stabilizer_iff.mp (fixed (mem_stabilizer_iff.mpr atSite))
  calc
    g • w = h • ((h⁻¹ * g) • w) := by rw [mul_smul, smul_inv_smul]
    _ = h • w := by rw [atWinner]

/-- A global equivariant choice from permitted candidates exists exactly
when each site has a permitted lift fixed by every symmetry fixing the site. -/
theorem exists_allowed_section_iff (π : W →[G] X) (allowed : W → Prop)
    (invariant : ∀ (g : G) w, allowed w → allowed (g • w)) :
    (∃ s : X →[G] W, Function.RightInverse s π ∧ ∀ x, allowed (s x)) ↔
      ∀ x : X, ∃ w : W, π w = x ∧ allowed w ∧ stabilizer G x ≤ stabilizer G w := by
  constructor
  · rintro ⟨s, sectionLaw, ok⟩ x
    refine ⟨s x, sectionLaw x, ok x, ?_⟩
    intro g hg
    exact mem_stabilizer_iff.mpr ((s.map_smul g x).symm.trans
      (congrArg s (mem_stabilizer_iff.mp hg)))
  · intro feasible
    classical
    let orbitId : X → orbitRel.Quotient G X := Quotient.mk _
    have reachable (x : X) : ∃ g : G, g • (orbitId x).out = x :=
      Quotient.exact (Quotient.out_eq (orbitId x)).symm
    choose move reaches using reachable
    choose pick projects permitted fixed using feasible
    let s : X →[G] W := ⟨fun x => move x • pick (orbitId x).out, by
      intro g x
      change move (g • x) • pick (orbitId (g • x)).out = g • (move x • pick (orbitId x).out)
      have orbitSame : orbitId (g • x) = orbitId x := Quotient.sound ⟨g, rfl⟩
      have target := reaches (g • x)
      rw [orbitSame] at target
      rw [orbitSame, ← mul_smul]
      apply transport_independent (fixed (orbitId x).out)
      rw [target, mul_smul, reaches]⟩
    refine ⟨s, fun x => ?_, fun x => invariant _ _ (permitted (orbitId x).out)⟩
    change π (move x • pick (orbitId x).out) = x
    rw [π.map_smul, projects, reaches]

/-- With all candidates allowed, an equivariant section exists iff each
fibre has a point fixed by its site's stabilizer. -/
theorem exists_equivariant_section_iff (π : W →[G] X) :
    (∃ s : X →[G] W, Function.RightInverse s π) ↔
      ∀ x : X, ∃ w : W, π w = x ∧ stabilizer G x ≤ stabilizer G w := by
  simpa using exists_allowed_section_iff π (fun _ => True) (fun _ _ _ => trivial)

/-- For prescribed descriptors, the prescription itself must commute with
transport. In each fibre a fixed lift with that specific descriptor must also
exist. A descriptor fixed by the stabilizer can have no fixed lift. -/
theorem exists_prescribed_section_iff {D : Type*} [MulAction G D] (π : W →[G] X)
    (descriptor : W →[G] D) (want : X → D) :
    (∃ s : X →[G] W, Function.RightInverse s π ∧ ∀ x, descriptor (s x) = want x) ↔
      (∀ (g : G) x, want (g • x) = g • want x) ∧
      ∀ x : X, ∃ w : W, π w = x ∧ descriptor w = want x ∧
        stabilizer G x ≤ stabilizer G w := by
  constructor
  · rintro ⟨s, sectionLaw, reports⟩
    constructor
    · intro g x
      rw [← reports, s.map_smul, descriptor.map_smul, reports]
    · intro x
      refine ⟨s x, sectionLaw x, reports x, ?_⟩
      intro g hg
      exact mem_stabilizer_iff.mpr ((s.map_smul g x).symm.trans
        (congrArg s (mem_stabilizer_iff.mp hg)))
  · rintro ⟨equivariant, feasible⟩
    let allowed := fun w => descriptor w = want (π w)
    have invariant (g : G) (w : W) (hw : allowed w) : allowed (g • w) := by
      change descriptor (g • w) = want (π (g • w))
      rw [descriptor.map_smul, π.map_smul, equivariant, hw]
    obtain ⟨s, sectionLaw, ok⟩ := (exists_allowed_section_iff π allowed invariant).mpr (by
      intro x
      obtain ⟨w, site, label, fixed⟩ := feasible x
      exact ⟨w, site, label.trans (congrArg want site.symm), fixed⟩)
    exact ⟨s, sectionLaw, fun x => (ok x).trans (congrArg want (sectionLaw x))⟩

assert_kernel_only TetraStereo.Combinatorics.EquivariantWinners.transport_independent
assert_kernel_only TetraStereo.Combinatorics.EquivariantWinners.exists_allowed_section_iff
assert_kernel_only TetraStereo.Combinatorics.EquivariantWinners.exists_equivariant_section_iff
assert_kernel_only TetraStereo.Combinatorics.EquivariantWinners.exists_prescribed_section_iff

end TetraStereo.Combinatorics.EquivariantWinners
