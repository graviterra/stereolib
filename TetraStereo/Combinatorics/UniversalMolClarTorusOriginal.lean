import TetraStereo.Combinatorics.UniversalMolClarTorusReindex

/-! # The full physical fibers of the fifty-site example

The reference table is that of Circle.ensemble 1, in the original order
and sign convention, with every total-singlet competitor allowed.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density)
variable {r : ℕ}

def originalPure : Set (Matrix Circle.State Circle.State ℂ) :=
  {M | ∃ f : Circle.State → ℂ, Support.Invariant f ∧ SameZ (Circle.ensemble 1) (vector f) ∧
    M = density (vector f)}

def originalMixed : Set (Matrix Circle.State Circle.State ℂ) :=
  {M | ∃ (r : ℕ) (A : Ens Circle.State r),
    Support.TotalSinglet A ∧ SameZ (Circle.ensemble 1) A ∧ M = density A}

theorem rename_experiment (A : Ens Circle.State r) :
    Support.TotalSinglet (rename A) ∧ SameZ (prepare (vector oneWeight)) (rename A) ↔
      Support.TotalSinglet A ∧ SameZ (Circle.ensemble 1) A := by
  rw [rename_total,← rename_target,rename_same]

theorem unname_experiment (A : Ens (State 1) r) :
    Support.TotalSinglet A ∧ SameZ (prepare (vector oneWeight)) A ↔
      Support.TotalSinglet (unname A) ∧ SameZ (Circle.ensemble 1) (unname A) := by
  rw [← rename_experiment,rename_unname]

theorem pure_original : Set.BijOn toOriginal (pureSet oneWeight) originalPure := by
  refine ⟨?_,toOriginal_injective.injOn,?_⟩
  · rintro _ ⟨f,t,z,rfl⟩
    have k := (unname_experiment (vector f)).mp
      ⟨Support.total_vector.mpr t,by rwa [prepare_pure]⟩
    exact ⟨f ∘ original.symm,Support.total_vector.mp k.1,k.2,rfl⟩
  rintro _ ⟨f,t,z,rfl⟩
  have k := (rename_experiment (vector f)).mpr ⟨Support.total_vector.mpr t,z⟩
  refine ⟨density (rename (vector f)),⟨f ∘ original,Support.total_vector.mp k.1,?_,rfl⟩,?_⟩
  · rw [← prepare_pure]
    exact k.2
  · rw [toOriginal_density,unname_rename]

theorem mixed_original :
    Set.BijOn toOriginal (mixedSet (vector oneWeight)) originalMixed := by
  refine ⟨?_,toOriginal_injective.injOn,?_⟩
  · rintro _ ⟨t,A,p,z,rfl⟩
    obtain ⟨m,n⟩ := (unname_experiment A).mp ⟨p,z⟩
    exact ⟨_,_,m,n,rfl⟩
  rintro _ ⟨t,A,p,z,rfl⟩
  obtain ⟨m,n⟩ := (rename_experiment A).mpr ⟨p,z⟩
  exact ⟨density (rename A),⟨_,_,m,n,rfl⟩,by rw [toOriginal_density,unname_rename]⟩

def originalHomeo {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {S : Set (Matrix (State 1) (State 1) ℂ)}
    {T : Set (Matrix Circle.State Circle.State ℂ)} (v : X ≃ₜ S)
    (e : Set.BijOn toOriginal S T) : X ≃ₜ T := by
  let b := v.toEquiv.trans (Set.BijOn.equiv _ e)
  apply Continuous.homeoOfEquivCompactToT2 (f := b)
  exact (toOriginal_continuous.comp (continuous_subtype_val.comp v.continuous)).subtype_mk _

def originalCircle : Phase ≃ₜ originalPure := by
  letI : CompactSpace Phase := phase_compact
  exact originalHomeo singleCircle pure_original

def originalDisk : Metric.closedBall (0 : ℂ) (Real.sqrt 120 / 23) ≃ₜ originalMixed :=
  originalHomeo singleDisk mixed_original

theorem originalCircle_apply (u : Phase) :
    (originalCircle u).val = density (Circle.ensemble u.val) := by
  change toOriginal (singleCircle u).val = _
  rw [singleCircle_apply]
  change toOriginal (density (rename (Circle.ensemble u.val))) = _
  rw [toOriginal_density,unname_rename]

theorem exact_circle (M : Matrix Circle.State Circle.State ℂ) :
    M ∈ originalPure ↔ ∃! u : Phase, M = density (Circle.ensemble u.val) := by
  constructor
  · intro m
    obtain ⟨u,e⟩ := originalCircle.surjective ⟨M,m⟩
    have s : (originalCircle u).val = M := congrArg Subtype.val e
    refine ⟨u,s.symm.trans (originalCircle_apply u),fun v d => originalCircle.injective ?_⟩
    exact Subtype.ext ((originalCircle_apply v).trans (d.symm.trans s.symm))
  rintro ⟨u,rfl,_⟩
  rw [← originalCircle_apply]
  exact (originalCircle u).property

assert_kernel_only originalCircle
assert_kernel_only originalDisk
assert_kernel_only originalCircle_apply
assert_kernel_only exact_circle
end
end TetraStereo.Clar.Torus
