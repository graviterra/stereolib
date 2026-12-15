import TetraStereo.Combinatorics.UniversalAtlasRecover

/-!
# Rational reconstruction commutes with real interpretation

Rational distance data can describe an irrational Cartesian embedding.
Selecting positive pivots and completing the entire squared table is
nevertheless exact over the rationals, including at all rank drops.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas

variable {I : Type}

def liftQ (B : I → I → ℚ) : I → I → ℝ := fun i j => B i j

theorem liftQ_injective : Function.Injective (liftQ (I := I)) :=
  fun _ _ h => funext fun i => funext fun j =>
    Rat.cast_injective (congrFun (congrFun h i) j)

theorem pivot_cast (xs : List I) (K : I → I → ℚ) :
    pivot xs (liftQ K) = pivot xs K := by
  simp [pivot,liftQ]

theorem reduce_cast (K : I → I → ℚ) (a : I) :
    liftQ (reduce K a) = reduce (liftQ K) a := by
  funext i j
  simp [liftQ,reduce,term]

theorem recover_cast (xs : List I) (K : I → I → ℚ) (k : ℕ) :
    liftQ (recover xs K k) = recover xs (liftQ K) k := by
  induction k generalizing K with
  | zero => funext i j; simp [recover,liftQ]
  | succ k ih =>
    rw [recover,recover,pivot_cast]
    cases pivot xs K with
    | none => funext i j; simp [liftQ]
    | some a =>
      have recEq := ih (reduce K a)
      rw [reduce_cast] at recEq
      simp only [← recEq]
      funext i j
      simp [liftQ,term]

variable [DecidableEq I]

theorem seed_cast (o : I) (B : I → I → ℚ) :
    liftQ (seed B o) = seed (liftQ B) o := by
  funext i j
  by_cases e : i = j <;> simp [liftQ,seed,e]

theorem rebuild_cast (xs : List I) (o : I) (B : I → I → ℚ) :
    liftQ (rebuild xs o B) = rebuild xs o (liftQ B) := by
  rw [rebuild,rebuild,← seed_cast,← recover_cast]
  funext i j
  simp [distances,liftQ]

assert_kernel_only liftQ_injective
assert_kernel_only recover_cast
assert_kernel_only rebuild_cast
end TetraStereo.Combinatorics.UniversalStereo.Atlas
