import TetraStereo.Gaussian.ScalarFrameChart
import TetraStereo.Gaussian.ScalarInvolutive

/-!
# Graviterra — diagonalizing the commutant of all broadcasts

A single injective homomorphism of rational endomorphism rings fixes
every uniform arithmetic operator. Its range consists of precisely the
endomorphisms that commute with broadcasts, even when they have no
arithmetic graph.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Hat.FiniteCopies Shear ScalarTerms ScalarTable Cycle
variable {I J : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} (c : Chart (model I u hu) I)
  [Module ℚ (V I u hu)]

local notation "W" => V I u hu
local notation "R" => Module.End ℚ (V I u hu)

def entry (f : R) : R where
  toFun x := (blocks c).symm (f ∘ blocks c x)
  map_add' x y := by
    rw [map_add,← (blocks c).symm.map_add]
    exact congrArg _ (funext fun _ => map_add f _ _)
  map_smul' a x := by
    rw [map_rat_smul,← map_rat_smul (blocks c).symm]
    exact congrArg _ (funext fun _ => map_smul f _ _)

theorem blocks_entry (f : R) (x : W) :
    blocks c (entry c f x) = f ∘ blocks c x := (blocks c).apply_symm_apply _

def diagonal : R →+* R where
  toFun := entry c
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply (blocks c).injective
    rw [blocks_entry,LinearMap.zero_apply,_root_.map_zero]
    rfl
  map_one' := by
    apply LinearMap.ext
    intro x
    exact (blocks c).injective (blocks_entry c 1 x)
  map_add' f g := by
    apply LinearMap.ext
    intro x
    apply (blocks c).injective
    rw [blocks_entry,LinearMap.add_apply,map_add,blocks_entry,blocks_entry]
    rfl
  map_mul' f g := by
    apply LinearMap.ext
    intro x
    apply (blocks c).injective
    rw [blocks_entry,Module.End.mul_apply,blocks_entry,blocks_entry]
    rfl

theorem eval (f : R) (x : W) (i : I) : blocks c (diagonal c f x) i = f (blocks c x i) :=
  congrFun (blocks_entry c f x) i

def sectionAt (x : W) := (blocks c).symm (fun _ => x)

omit [Module ℚ (V I u hu)] in
theorem section_eval (x : W) (i : I) : blocks c (sectionAt c x) i = x :=
  congrFun ((blocks c).apply_symm_apply _) i

theorem faithful : Injective (diagonal c) := by
  intro f g h
  apply LinearMap.ext
  intro x
  let i := Classical.arbitrary I
  have t := eval c f (sectionAt c x) i
  rw [h,eval,section_eval] at t
  exact t.symm

theorem fixed {f : R} (h : Uniform f) (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph f)) :
    diagonal c f = f := by
  apply LinearMap.ext
  intro x
  exact (blocks c).injective ((blocks_entry c f x).trans (blocks_uniform c h hx x).symm)

theorem uniform (f : R) : Uniform (diagonal c f) := by
  intro i x
  apply (blocks c).injective
  funext j
  rw [blocks_broadcast,eval,eval,blocks_broadcast]

def compression (f : R) (i : I) : R where
  toFun x := blocks c (f (sectionAt c x)) i
  map_add' x y := by
    rw [show sectionAt c (x+y) = sectionAt c x + sectionAt c y from
      (blocks c).symm.map_add (fun _ => x) (fun _ => y),map_add,map_add]
    rfl
  map_smul' a x := by
    rw [show sectionAt c (a • x) = a • sectionAt c x from
      map_rat_smul (blocks c).symm a (fun _ => x),map_smul,map_rat_smul]
    rfl

theorem onto {f : R} (h : Uniform f) (i : I) : diagonal c (compression c f i) = f := by
  apply LinearMap.ext
  intro x
  apply (blocks c).injective
  funext j
  have a : sectionAt c (blocks c x j) = broadcast u hu j x := by
    apply (blocks c).injective
    rw [blocks_broadcast]
    exact (blocks c).apply_symm_apply _
  rw [eval]
  change blocks c (f (sectionAt c _)) i = _
  rw [a,← h,blocks_broadcast]

theorem range_iff (f : R) : f ∈ Set.range (diagonal c) ↔ Uniform f := by
  constructor
  · rintro ⟨g,rfl⟩
    exact uniform c g
  exact fun h => ⟨_,onto c h (Classical.arbitrary I)⟩

#print axioms diagonal
#print axioms faithful
#print axioms fixed
#print axioms uniform
#print axioms onto
#print axioms range_iff

end Graviterra.Gaussian.Fold
end
