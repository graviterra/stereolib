import TetraStereo.Combinatorics.UniversalMolClarSixDoubleInsert

/-! # The first displacement provides a small replacement point
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {m n : ℕ} {a : Bool} {T D : Finset ℂ} {x y : ℂ} {d : ℝ}

theorem degree_le (n : ℕ) (a l h : Bool) : degreeAt n a l h ≤ n := by
  cases a <;> simp [degreeAt]
  omega

theorem stage_zero (w : Supply m T d) (b : n ≤ 2*m+1) (z : Line D)
    (v : Spare D x) (u : Spare D y) (e : x ≠ y) :
    Stage n a D T (initial T) x y := by
  intro A U i j l h r p
  change U.val = T at r
  rw [r] at p ⊢
  obtain ⟨g,c⟩ := both_spare z v u e (mem_powerset.mp A.property) i j
  rw [list,add_union,add_union]
  exact fold g (by omega) w.above w.flex ((degree_le _ _ _ _).trans b)

theorem stage_one (w : Supply m T d) (b : n ≤ 2*m+1) (z : Line D)
    (v : Fresh T x) (t : ‖x‖ < d) (u : Spare D y)
    (p : Stage n a D T (initial T) (root x) y) :
    Stage n a D T (firstStage T) (root x) y := by
  intro A U i j l h r e
  rcases r with r|⟨r,rfl⟩
  · exact p A U i j l h r e
  have av := mem_powerset.mp A.property
  have tv := mem_powerset.mp U.property
  have g := u.axis (line_subset z av) j
  have c := u.card av j
  have d : Above (insert x U.val) := insert_above v.above fun _ m => w.above _ (tv m)
  have f := w.single v (Or.inl t) tv r
  have k : list A.val U.val true j (root x) y =
      addIf j y A.val ∪ (insert x U.val).image root := by
    rw [list,add_union,image_insert,union_insert]
    rfl
  rw [k]
  simp only [Bool.toNat_true] at e
  exact fold g (by omega) d f ((degree_le _ _ _ _).trans b)

assert_kernel_only stage_zero
assert_kernel_only stage_one
end
end TetraStereo.Clar.Six.Double
