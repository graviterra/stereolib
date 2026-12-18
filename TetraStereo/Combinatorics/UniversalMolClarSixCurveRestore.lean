import TetraStereo.Combinatorics.UniversalMolClarSixCurveRestriction

/-! # Extend an injective curve after a maximal-rank slice
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Function
variable {J V : Type*} [AddCommGroup V] [Module ℂ V]
  {i : J} {L : List J} {R : J → Dial} {F : V →ₗ[ℂ] Family J}

theorem on_image {A : V →ₗ[ℂ] Family J} (h : Reads R (LinearMap.range A).subtype)
    {f : Family J} (m : f ∈ LinearMap.range A) (v : ∀ z, f (settings R z) = 0) : f = 0 :=
  congrArg Subtype.val (h ⟨f,m⟩ v)

theorem tail_family (h : ∀ x, Multi (i::L) (F x)) (n : i ∉ L) (u : Pair) :
    ∀ x : LinearMap.range (face F i u), Multi L ((LinearMap.range (face F i u)).subtype x) := by
  rintro ⟨_,x,rfl⟩
  exact (h x).drop n u

variable [FiniteDimensional ℂ V]

theorem restore (h : ∀ x, Multi (i::L) (F x)) (e : Function.Injective F)
    (d : L.Nodup) (n : i ∉ L) {r s : ℕ} (a : 0 < r)
    (m : ∀ x, face F i (pair r s) x = 0 →
        face F i (pair 0 1) x ∈ LinearMap.range (face F i (pair r s)))
    (w : cost L R < dim (face F i (pair r s)))
    (g : Reads R (LinearMap.range (face F i (pair r s))).subtype) :
    ∃ Q : J → Dial, cost (i::L) Q < Module.finrank ℂ V ∧ Reads Q F := by
  let A := face F i (pair r s)
  let B := face F i (pair 0 1)
  have k (x) (v : ∀ z, restrict R (A x) z = 0) : x ∈ LinearMap.ker A :=
    LinearMap.mem_ker.mpr (on_image g (LinearMap.mem_range_self A x) v)
  have u (x) (b : x ∈ LinearMap.ker A) (v : ∀ z, restrict R (B x) z = 0) : x = 0 :=
    joint h e a (LinearMap.mem_ker.mp b) (on_image g (m x (LinearMap.mem_ker.mp b)) v)
  obtain ⟨T,c,t,p,b⟩ := splice ((restrict R).comp A) ((restrict R).comp B) (LinearMap.ker A)
    (fun x => low d ((h x).drop n _) w) (fun x => low d ((h x).drop n _) w) k u
  let dial : Dial := ⟨T,r,s,t,a,p⟩
  refine ⟨update R i dial,?_,?_⟩
  · rw [cost_step n dial R]
    change T.card + cost L R < _
    have z : dim A + Module.finrank ℂ (LinearMap.ker A) = _ :=
      A.finrank_range_add_finrank_ker
    change cost L R < dim A at w
    omega
  intro x v
  apply b
  intro z
  have l := v z
  rw [eval_step (h x)] at l
  exact l

assert_kernel_only restore
end
end TetraStereo.Clar.Six.Curve
