import TetraStereo.Combinatorics.UniversalMolClarSixTangent
import TetraStereo.Combinatorics.UniversalMolClarParityDecision

/-! # Dimension bounds at one fixed physical mixture

All competing states used for these lower bounds have real
columns and have the center's full Z distribution. Queries may
be arbitrary real-linear scalar functions of the entire matrix.
The additional information supplied for free is a parameter.
-/
namespace TetraStereo.Clar.Patch50.Cell
open Finset Six Quantum Inertia Parity
open scoped Classical
noncomputable section
abbrev Instance := Ens Space width

def Rival (A : Instance) := RealColumns A ∧ Support.Drawn G.edge A ∧
  energy A = 1 ∧ SameZ center A

theorem Inside.rival {x : Param} (h : Inside x) : Rival (state x) :=
  ⟨real _,drawn _,h.energy,h.same⟩

theorem center_rival : Rival center := inside_zero.rival

variable {U T : Type*} {given : Instance → Prop} {L : (U → ℝ) →ₗ[ℝ] Param}

def Preserves (given : Instance → Prop) (L : (U → ℝ) →ₗ[ℝ] Param) :=
  ∀ x, Inside (L x) → given (state (L x))

def Resolves (given : Instance → Prop) (f : T → Reading) :=
  ∀ A, Rival A → given A →
    (∀ i, f i (gram center) = f i (gram A)) → Products center A

theorem restriction_inj (inj : Function.Injective L) (keep : Preserves given L)
    {f : T → Reading} (ok : Resolves given f) :
    Function.Injective ((LinearMap.pi f).comp (perturb.comp L)) := by
  let R := (LinearMap.pi f).comp (perturb.comp L)
  apply (injective_iff_map_eq_zero _).mpr
  intro x z
  obtain ⟨t,ne,k⟩ := shrink (L x)
  have a : Inside (L (t • x)) := by rw [map_smul];exact k
  have hit (i) : f i (gram center) = f i (gram (state (L (t • x)))) := by
    have u : R (t • x) = 0 := by rw [map_smul,z,smul_zero]
    have r : f i (perturb (L (t • x))) = 0 := congrFun u i
    rw [←a.difference,map_sub] at r
    exact (sub_eq_zero.mp r).symm
  have e := identified inside_zero a (ok _ a.rival (keep _ a) hit)
  exact (smul_eq_zero.mp (inj (e.symm.trans (map_zero L).symm))).resolve_left ne

theorem lower [Fintype U] [Fintype T]
    (inj : Function.Injective L) (keep : Preserves given L)
    {f : T → Reading} (ok : Resolves given f) : Fintype.card U ≤ Fintype.card T := by
  let R := (LinearMap.pi f).comp (perturb.comp L)
  have h := restriction_inj inj keep ok
  have k := LinearMap.finrank_le_finrank_of_injective (f := R) h
  rwa [Module.finrank_pi,Module.finrank_pi] at k

def answers (A : Instance) (f : Reading) := f (gram A)

def Distinguishes (given : Instance → Prop) (P : Plan Reading) :=
  ∀ A, Rival A → given A →
    Plan.record (answers center) P = Plan.record (answers A) P → Products center A

theorem adaptive [Fintype U] (inj : Function.Injective L) (keep : Preserves given L)
    {P : Plan Reading} (ok : Distinguishes given P) :
    Fintype.card U ≤ (Plan.visited (answers center) P).card := by
  let S := Plan.visited (answers center) P
  have r : Resolves given (fun i : ↥S => i.val) := by
    intro A h g hit
    apply ok A h g
    exact (Plan.record_iff _ _ _).mpr fun i hi => hit ⟨i,hi⟩
  simpa only [Fintype.card_coe] using lower inj keep r

assert_kernel_only lower
assert_kernel_only adaptive
end
end TetraStereo.Clar.Patch50.Cell
