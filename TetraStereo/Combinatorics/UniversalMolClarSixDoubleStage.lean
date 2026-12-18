import TetraStereo.Combinatorics.UniversalMolClarSixDoubleLists

/-! # Finite open conditions retained during each of the two displacements
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


abbrev Indicator := Finset ℂ → Bool → Prop

def initial (T : Finset ℂ) : Indicator := fun U _ => U = T
def firstStage (T : Finset ℂ) : Indicator := fun U i =>
  U = T ∨ (T.card = U.card+1 ∧ i = true)
def allCases : Indicator := fun _ _ => True

def Stage (n : ℕ) (a : Bool) (D T : Finset ℂ) (ok : Indicator) (x y : ℂ) :=
  ∀ A : D.powerset, ∀ U : T.powerset, ∀ i j l h : Bool, ok U.val i →
    n+T.card ≤ A.val.card+U.val.card+i.toNat+j.toNat+l.toNat+h.toNat →
    Check n a l h (list A.val U.val i j x y)

variable {n : ℕ} {a : Bool} {D T : Finset ℂ} {ok : Indicator} {x y : ℂ}

theorem Stage.atList (p : Stage n a D T ok x y) {A U : Finset ℂ} {i j l h : Bool}
    (v : A ⊆ D) (w : U ⊆ T) (u : ok U i)
    (e : n+T.card ≤ A.card+U.card+i.toNat+j.toNat+l.toNat+h.toNat) :
    Check n a l h (list A U i j x y) :=
  p ⟨A,mem_powerset.mpr v⟩ ⟨U,mem_powerset.mpr w⟩ i j l h u e

theorem stage_open {X Y : ℂ → ℂ} (o : ∀ A U i j l h,
    IsOpen {z | Check n a l h (list A U i j (X z) (Y z))}) :
    IsOpen {z | Stage n a D T ok (X z) (Y z)} := by
  unfold Stage
  rw [Set.setOf_forall]
  refine isOpen_iInter_of_finite fun A => ?_
  rw [Set.setOf_forall]
  refine isOpen_iInter_of_finite fun U => ?_
  rw [Set.setOf_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  rw [Set.setOf_forall]
  refine isOpen_iInter_of_finite fun j => ?_
  rw [Set.setOf_forall]
  refine isOpen_iInter_of_finite fun l => ?_
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun h =>
    open_if _ _ fun _ => open_if _ _ fun _ => o _ _ _ _ _ _

theorem left_open (n : ℕ) (a : Bool) (D T : Finset ℂ) (ok : Indicator) (y : ℂ) :
    IsOpen {z | Stage n a D T ok z y} :=
  stage_open (X := id) (Y := fun _ => y) fun _ _ _ _ _ _ => list_open _ _ _ _ _ _ _ _ _

theorem right_open (n : ℕ) (a : Bool) (D T : Finset ℂ) (ok : Indicator) (x : ℂ) :
    IsOpen {z | Stage n a D T ok x z} :=
  stage_open (X := fun _ => x) (Y := id) fun _ _ _ _ _ _ => other_open _ _ _ _ _ _ _ _ _

assert_kernel_only stage_open
assert_kernel_only left_open
assert_kernel_only right_open
end
end TetraStereo.Clar.Six.Double
