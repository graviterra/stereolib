import TetraStereo.Combinatorics.UniversalModeLiftDegrees

/-! # Counting actual proximity edges by degree and cell -/
namespace TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial

/-- Oriented from degree 192 to degree 183, so there is no double counting.
The diagonal contributes zero because the degrees are different. -/
noncomputable def cross (p : Frame) (i d : Nat) : Nat :=
  total 18 fun a => (degree p i a == 192).toNat *
    total 18 fun b => (degree p ((i+d)%12) b == 183).toNat * edge (observed p i d a b)

noncomputable def graphCount (p : Frame) := total 12 fun i => total 12 (cross p i)

def population (x y z : Bool) := 2*x.toNat + 2*y.toNat + z.toNat
def sizeAt (t : Env) := population (first t) (second t) (thirdTag t)

def leftLoss (s x y z : Bool) := x.toNat + 2*y.toNat + (s && z).toNat
def rightLoss (s x z : Bool) := x.toNat + (s && z).toNat

def skipCount (d : Nat) (s x y z : Bool) :=
  (if d = 5 then leftLoss s x y z else 0) +
  (if d = 6 then population x y z else 0) +
  (if d = 7 then rightLoss s x z else 0)

def absent (w i d : Nat) :=
  let t := env w ((i+d)%12)
  (top (env w i)).toNat * skipCount d (delta w i d) (first t) (second t) (thirdTag t)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

private theorem balance (s x y z : Bool) : (List.range 12).all (fun d =>
    ((total 18 fun b => (lowRole x y z b).toNat * near d 2 b s) + skipCount d s x y z)
      == population x y z) = true := by decide +revert +kernel

attribute [local irreducible] total near degree edge observed
set_option maxHeartbeats 450000

private theorem oneCell {w i d : Nat} {p : Frame} (hp : FitsFrame w p)
    (hi : i < 12) (hd : d < 12) :
    cross p i d + absent w i d =
      (top (env w i)).toNat * sizeAt (env w ((i+d)%12)) := by
  let t := env w ((i+d)%12)
  let s := delta w i d
  let mass := fun a => total 18 fun b => (low t b).toNat * near d a b s
  have E : cross p i d = (top (env w i)).toNat * mass 2 := by
    refine Eq.trans ?_ (single (by decide : 2 < 18)
      (fun a => (top (env w i)).toNat * mass a))
    apply total_congr
    intro a ha
    rw [high_eq hp hi ha]
    by_cases eq : a = 2
    · rw [if_pos eq, beq_iff_eq.mpr eq, Bool.true_and]
      apply congrArg (fun n : Nat => (top (env w i)).toNat * n)
      apply total_congr
      intro b hb
      rw [low_eq hp (Nat.mod_lt _ (by decide)) hb,edge_spec hp hi hd ha hb]
    · simp [eq]
  have b := beq_iff_eq.mp (List.all_eq_true.mp
    (balance s (first t) (second t) (thirdTag t)) d (List.mem_range.mpr hd))
  rw [E]
  unfold absent
  dsimp only
  rw [← Nat.mul_add]
  exact congrArg (fun n => (top (env w i)).toNat * n) b

def loss (w i : Nat) :=
  let t := env w i
  let u := env w ((i+5)%12)
  let v := env w ((i+6)%12)
  let z := env w ((i+7)%12)
  (top t).toNat * (leftLoss t.d5 (first u) (second u) (thirdTag u) +
    sizeAt v + rightLoss t.d7 (first z) (thirdTag z))

private theorem loss_eq (w i : Nat) : total 12 (absent w i) = loss w i := by
  unfold absent skipCount
  dsimp only
  rw [total_mul,total_add,total_add]
  rw [single (by decide : 5 < 12) (fun d =>
    leftLoss (delta w i d) (first (env w ((i+d)%12)))
      (second (env w ((i+d)%12))) (thirdTag (env w ((i+d)%12)))),
    single (by decide : 6 < 12) (fun d => population (first (env w ((i+d)%12)))
      (second (env w ((i+d)%12))) (thirdTag (env w ((i+d)%12)))),
    single (by decide : 7 < 12) (fun d =>
      rightLoss (delta w i d) (first (env w ((i+d)%12))) (thirdTag (env w ((i+d)%12))))]
  rfl

theorem graph_balance {w : Nat} {p : Frame} (hp : FitsFrame w p) :
    graphCount p + total 12 (loss w) =
      total 12 (fun i => (top (env w i)).toNat) * total 12 (fun j => sizeAt (env w j)) := by
  unfold graphCount
  rw [← total_add,← total_mul']
  apply total_congr
  intro i hi
  rw [← loss_eq,← total_add,← cycle i (fun j => sizeAt (env w j)),← total_mul]
  exact total_congr fun d hd => oneCell hp hi hd

assert_kernel_only graph_balance

end TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial
