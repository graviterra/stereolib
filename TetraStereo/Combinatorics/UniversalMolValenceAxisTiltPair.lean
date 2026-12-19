import TetraStereo.Combinatorics.UniversalMolValenceAxisTiltExpr

/-! # One polynomial condition on a marked pair of wings -/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
open HexagonStrip OneCenter Universal.Twist MolDirection UniversalCarbon
open Universal
open MolQuery (PointMap Rows)

variable {α : Type} {n : ℕ}

def visibleTest (q : ℚ) (g : Geometry) (a l r : Vec α) (u v : Option (Vec α)) :=
  fourTest q g a l (u.getD (reverseVec l)) r (v.getD (reverseVec r))

private theorem eval_slot (ρ : α → ℝ) (x : Vec α) (u : Option (Vec α)) :
    Vec.realize ρ (u.getD (reverseVec x)) =
      (u.map (Vec.realize ρ)).getD (-Vec.realize ρ x) := by
  cases u <;> simp [reverse_eval]

theorem visibleTest_iff (ρ : α → ℝ) (q : ℚ) (g : Geometry) (a l r : Vec α)
    (u v : Option (Vec α)) :
    (visibleTest q g a l r u v).Holds ρ ↔
      Possible q g (Vec.realize ρ a) (Vec.realize ρ l) (Vec.realize ρ r)
        (u.map (Vec.realize ρ)) (v.map (Vec.realize ρ)) := by
  rw [visibleTest,fourTest_iff,eval_slot,eval_slot,possible_iff]
  rfl

def Check (q : ℚ) (p : Fin n → V) (a b : Wing n) : Prop :=
  ∀ x y, a.up = some x → b.up = some y →
    Possible q (reading x y) (p b.root-p a.root) (p a.fst-p a.root) (p b.fst-p b.root)
      (a.snd.map fun i => p i-p a.root) (b.snd.map fun i => p i-p b.root)

def test (q : ℚ) (w : Fin n → Vec α) (a b : Wing n) : Formula α :=
  match a.up,b.up with
  | some x,some y =>
    visibleTest q (reading x y)
      (minus (w b.root) (w a.root)) (minus (w a.fst) (w a.root))
      (minus (w b.fst) (w b.root)) (a.snd.map fun i => minus (w i) (w a.root))
      (b.snd.map fun i => minus (w i) (w b.root))
  | _,_ => .top

theorem test_iff (ρ : α → ℝ) (q : ℚ) (w : Fin n → Vec α) (a b : Wing n) :
    (test q w a b).Holds ρ ↔ Check q (fun i => Vec.realize ρ (w i)) a b := by
  cases ha : a.up <;> cases hb : b.up <;>
    simp [test,Check,ha,hb,Formula.Holds,visibleTest_iff,Option.map_map,Function.comp_def]

theorem test_planar (p : Fin n → V) (a b : Wing n) :
    Check 1 p a b ↔ Bears p a b := by
  simp only [Check,Bears,Rat.cast_one,planar_possible]

assert_kernel_only visibleTest_iff
assert_kernel_only test_iff
assert_kernel_only test_planar

end TetraStereo.Combinatorics.UniversalStereo.Valence.Axis.Tilt
