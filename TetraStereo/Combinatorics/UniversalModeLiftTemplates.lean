import TetraStereo.Combinatorics.UniversalModeLiftDistances

/-! # Six isolated squared-distance windows and a robust proximity threshold -/
namespace TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial

noncomputable section
open Classical

def center : Nat → ℤ
  | 1 => 55345890381787
  | 2 => 199473610371313
  | 3 => 396355737266535
  | 4 => 593237864161757
  | 5 => 737365584151283
  | 6 => 790119991056980
  | _ => 0

/-- One unit of squared distance is 10⁻¹² square angstroms. -/
def hit (k : Nat) (x : ℝ) : Nat :=
  if |x - (center k : ℝ)| ≤ 60000000000 then 1 else 0

def edge (x : ℝ) : Nat := if x < 765885145636900 then 1 else 0

def near (d a b : Nat) (s : Bool) : Nat :=
  if distI d a b s < 765885145636900 then 1 else 0

def wanted (k d a b : Nat) (s : Bool) : Bool :=
  a == 2 && b == 2 && min d (12-d) == k && s

def valid (d a b : Nat) (s : Bool) : Bool :=
  let x := distI d a b s
  decide (40000000000 < |x - 765885145636900|) &&
    [1,2,3,4,5,6].all (fun k =>
      if wanted k d a b s then decide (|x-center k| ≤ 20000000000)
      else decide (100000000000 < |x-center k|))

private def slice (d : Nat) : Bool :=
  (List.range 18).all fun a => (List.range 18).all fun b =>
    valid d a b false && (d == 0 || valid d a b true)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

private theorem t0 : slice 0 = true := by decide +kernel
private theorem t1 : slice 1 = true := by decide +kernel
private theorem t2 : slice 2 = true := by decide +kernel
private theorem t3 : slice 3 = true := by decide +kernel
private theorem t4 : slice 4 = true := by decide +kernel
private theorem t5 : slice 5 = true := by decide +kernel
private theorem t6 : slice 6 = true := by decide +kernel
private theorem t7 : slice 7 = true := by decide +kernel
private theorem t8 : slice 8 = true := by decide +kernel
private theorem t9 : slice 9 = true := by decide +kernel
private theorem t10 : slice 10 = true := by decide +kernel
private theorem t11 : slice 11 = true := by decide +kernel

private theorem slices : (List.range 12).all slice = true := by
  change [0,1,2,3,4,5,6,7,8,9,10,11].all slice = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11]

private theorem margins {w i d a b : Nat} (hi : i < 12) (hd : d < 12)
    (ha : a < 18) (hb : b < 18) : valid d a b (delta w i d) = true := by
  have T := List.all_eq_true.mp slices d (List.mem_range.mpr hd)
  have R := List.all_eq_true.mp (List.all_eq_true.mp T a (List.mem_range.mpr ha)) b
    (List.mem_range.mpr hb)
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at R
  cases e : delta w i d with
  | false => exact R.1
  | true =>
    rcases R.2 with h | h
    · subst d
      simp [delta,Nat.mod_eq_of_lt hi] at e
    · exact h

theorem edge_spec {p : Frame} {w i d a b : Nat} (hp : FitsFrame w p)
    (hi : i < 12) (hd : d < 12) (ha : a < 18) (hb : b < 18) :
    edge (observed p i d a b) = near d a b (delta w i d) := by
  have m := (Bool.and_eq_true_iff.mp (margins (w:=w) hi hd ha hb)).1
  have guard : (40000000000:ℝ) < |(distI d a b (delta w i d) : ℝ) - 765885145636900| := by
    exact_mod_cast (of_decide_eq_true m)
  have h := abs_le.mp (distance_error hp hi hd ha hb)
  have H : observed p i d a b < 765885145636900 ↔
      distI d a b (delta w i d) < 765885145636900 := by
    have z : (distI d a b (delta w i d) : ℝ) < 765885145636900 ↔
        distI d a b (delta w i d) < 765885145636900 := by norm_cast
    rw [← z]
    rcases lt_abs.mp guard with g | g <;> constructor <;> intro <;> linarith
  simp only [edge,near,H]

theorem hit_spec {p : Frame} {w i d a b k : Nat} (hp : FitsFrame w p)
    (hi : i < 12) (hd : d < 12) (ha : a < 18) (hb : b < 18) (hk : k ∈ [1,2,3,4,5,6]) :
    hit k (observed p i d a b) = (wanted k d a b (delta w i d)).toNat := by
  have m := (Bool.and_eq_true_iff.mp (margins (w:=w) hi hd ha hb)).2
  have q := List.all_eq_true.mp m k hk
  have h := abs_le.mp (distance_error hp hi hd ha hb)
  unfold hit
  cases hw : wanted k d a b (delta w i d) with
  | true =>
    simp only [hw,if_true,decide_eq_true_eq] at q
    have q' : |(distI d a b (delta w i d) : ℝ) - center k| ≤ 20000000000 := by
      exact_mod_cast q
    rw [abs_le] at q'
    rw [if_pos (by rw [abs_le];constructor <;> linarith)]
    rfl
  | false =>
    simp only [hw,Bool.false_eq_true,if_false,decide_eq_true_eq] at q
    have q' : (100000000000:ℝ) < |(distI d a b (delta w i d) : ℝ) - center k| := by
      exact_mod_cast q
    rw [if_neg (by
      intro e
      rw [abs_le] at e
      rcases lt_abs.mp q' with g|g <;> linarith)]
    rfl

assert_kernel_only edge_spec
assert_kernel_only hit_spec
end

end TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial
