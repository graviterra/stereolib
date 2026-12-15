import TetraStereo.Combinatorics.UniversalOrbitGeometryClasses

/-!
# Transport of marked classes and paths

A spatial match extends to a continuous action on the ambient
coordinate space. Transporting a whole labelled path by that one
action preserves all of its classes. No assumption on stabilization
of the individual positions or on the rank of the placement is used.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
open HexagonCage UniversalStereo Set

variable {I : Type} {m : Marking I} {x y : XYZ I → ℝ} {D : Set (XYZ I → ℝ)}

theorem orbit_neg (e : orbit m false x = orbit m false y) :
    orbit m false (-x) = orbit m false (-y) := by
  obtain ⟨π,p,R,b,d,h⟩ := orbit_proper_iff.mp e
  refine orbit_proper_iff.mpr ⟨π,p,R,-b,d,fun i => ?_⟩
  change R (-decode x i) + -b = -((decode y ∘ π) i)
  rw [map_neg,← neg_add,h]

theorem transport (e : orbit m false x = orbit m false y) :
    ∃ T : (XYZ I → ℝ) → XYZ I → ℝ, Continuous T ∧ T x = y ∧
      ∀ u, orbit m false u = orbit m false (T u) := by
  obtain ⟨π,p,R,b,d,h⟩ := orbit_proper_iff.mp e
  let T := fun u => encode fun j => R (decode u (π.symm j)) + b
  refine ⟨T,?_,?_,fun u => ?_⟩
  · apply continuous_pi
    rintro ⟨i,k⟩
    have c : Continuous (fun z : XYZ I → ℝ => decode z (π.symm i)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun j => continuous_apply (π.symm i,j))
    exact (PiLp.continuous_apply 2 _ k).comp ((R.continuous.comp c).add continuous_const)
  · funext i
    simp only [T,encode,h,Function.comp_apply,Equiv.apply_symm_apply]
    rfl
  refine orbit_proper_iff.mpr ⟨π,p,R,b,d,fun i => ?_⟩
  simp only [T,decode_encode,Function.comp_apply,Equiv.symm_apply_apply]

/-- Symmetry of the domain, separate from indistinguishability of labels. -/
structure Stable (m : Marking I) (D : Set (XYZ I → ℝ)) : Prop where
  move : ∀ x ∈ D, ∀ y, orbit m false x = orbit m false y → y ∈ D
  invert : ∀ x ∈ D, -x ∈ D

def locus (m : Marking I) (D : Set (XYZ I → ℝ)) := {x | x ∈ D ∧ Chiral m x}

theorem Stable.onLocus (s : Stable m D) : Stable m (locus m D) where
  move x hx y e := ⟨s.move _ hx.1 _ e,fun k => hx.2 (e.trans (k.trans (orbit_neg e).symm))⟩
  invert x hx := ⟨s.invert _ hx.1,fun k => hx.2 (by simpa using k.symm)⟩

theorem Stable.neg (s : Stable m D) (p : JoinedIn D x y) : JoinedIn D (-x) (-y) := by
  apply (p.map continuous_neg).mono
  rintro _ ⟨u,hu,rfl⟩
  exact s.invert _ hu

/-- Marked classes represented within the component of one labelled point. -/
def reached (m : Marking I) (D : Set (XYZ I → ℝ)) (x : XYZ I → ℝ) :=
  orbit m false '' pathComponentIn D x

theorem reached_path (m : Marking I) (p : JoinedIn D x y) : reached m D x = reached m D y := by
  have a : pathComponentIn D x = pathComponentIn D y := Set.ext fun _ =>
    ⟨fun h => p.symm.trans h,fun h => p.trans h⟩
  rw [reached,reached,a]

theorem Stable.reached_subset (s : Stable m D) (e : orbit m false x = orbit m false y) :
    reached m D x ⊆ reached m D y := by
  obtain ⟨T,c,h,ok⟩ := transport e
  rintro _ ⟨z,p,rfl⟩
  refine ⟨T z,?_,(ok z).symm⟩
  rw [← h]
  apply (JoinedIn.map p c).mono
  rintro _ ⟨u,hu,rfl⟩
  exact s.move _ hu _ (ok u)

theorem Stable.reached_eq (s : Stable m D) (e : orbit m false x = orbit m false y) :
    reached m D x = reached m D y := (s.reached_subset e).antisymm (s.reached_subset e.symm)

theorem Stable.bypass_iff (s : Stable m D) (hx : x ∈ locus m D) :
    bypass m D x ↔ reached m (locus m D) x = reached m (locus m D) (-x) := by
  constructor
  · rintro ⟨y,e,p⟩
    exact (reached_path m p).trans (s.onLocus.reached_eq e)
  intro h
  have hit : orbit m false (-x) ∈ reached m (locus m D) x := by
    rw [h]
    exact ⟨_,JoinedIn.refl (s.onLocus.invert x hx),rfl⟩
  obtain ⟨y,p,e⟩ := hit
  exact ⟨y,e,p⟩

assert_kernel_only orbit_neg
assert_kernel_only transport
assert_kernel_only Stable.onLocus
assert_kernel_only Stable.neg
assert_kernel_only reached_path
assert_kernel_only Stable.reached_subset
assert_kernel_only Stable.reached_eq
assert_kernel_only Stable.bypass_iff
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
