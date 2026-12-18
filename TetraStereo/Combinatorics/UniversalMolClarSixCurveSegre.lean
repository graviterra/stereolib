import TetraStereo.Combinatorics.UniversalMolClarSixCurveRestore

/-! # An injective rational curve of degree at most dimension minus one
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

universe u
variable {J : Type u} {L : List J}

def emptyDial : Dial := ⟨∅,1,0,1,one_pos,one_pos⟩

theorem build {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {F : V →ₗ[ℂ] Family J} (d : L.Nodup) (p : 0 < Module.finrank ℂ V)
    (h : ∀ x, Multi L (F x)) (e : Function.Injective F) :
    ∃ R : J → Dial, cost L R < Module.finrank ℂ V ∧ Reads R F := by
  induction L generalizing V with
  | nil =>
    refine ⟨fun _ => emptyDial,p,?_⟩
    intro x t
    apply e
    rw [map_zero]
    funext u
    exact ((h x).depends _ _ (by simp)).trans (t 0)
  | cons i L ih =>
    obtain ⟨n,m⟩ := List.nodup_cons.mp d
    obtain ⟨r,s,a,b,g⟩ := compress h e p
    obtain ⟨R,w,v⟩ := ih m b (tail_family h n (pair r s))
      (LinearMap.range (face F i (pair r s))).subtype_injective
    exact restore h e m n a g w v

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem segre {F : V →ₗ[ℂ] Family J} (d : L.Nodup) (p : 0 < Module.finrank ℂ V)
    (h : ∀ x, Multi L (F x)) (e : Function.Injective F) :
    ∃ R : J → Dial, cost L R < Module.finrank ℂ V ∧ Reads R F ∧
      ∀ x, Low (restrict R (F x)) (Module.finrank ℂ V) := by
  have fin : dim F = Module.finrank ℂ V := by
    have y := F.finrank_range_add_finrank_ker
    rw [ker_eq_bot.mpr e,finrank_bot,add_zero] at y
    exact y
  have t : ∀ f : LinearMap.range F, Multi L ((LinearMap.range F).subtype f) := by
    rintro ⟨_,x,rfl⟩
    exact h x
  obtain ⟨R,w,v⟩ := build d (show 0 < dim F by omega) t (LinearMap.range F).subtype_injective
  have m := w.trans_eq fin
  refine ⟨R,m,?_,fun x => low d (h x) m⟩
  intro x y
  exact e ((on_image v (LinearMap.mem_range_self F x) y).trans (map_zero F).symm)

assert_kernel_only segre
end
end TetraStereo.Clar.Six.Curve
