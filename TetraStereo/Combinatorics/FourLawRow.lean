import TetraStereo.Combinatorics.FourLawZero

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

def row (k : ℕ) (x y : ZMod n → Bool) : ℝ :=
  ∑ r ∈ frames n, corr x (view y r) ^ k

theorem unpack (k : ℕ) (x y : ZMod n → Bool) :
    row k x y = ∑ d : (ZMod n)ˣ, ∑ a : ZMod n,
      (corr x (step a d y) ^ k + corr x (flip (step a d y)) ^ k) := by
  unfold row
  rw [views_sum (fun z => corr x z ^ k)]
  symm
  refine sum_bij (fun d _ => (d : ZMod n)) (fun d _ => (mem_generators _).mpr ⟨d,rfl⟩)
    (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
  intro d hd
  obtain ⟨u,rfl⟩ := (mem_generators d).mp hd
  exact ⟨u,mem_univ _,rfl⟩

theorem simultaneous (x y : ZMod n → Bool) (a : ZMod n) (c : (ZMod n)ˣ) :
    corr (step a c x) (step a c y) = corr x y := by
  unfold corr
  exact congrArg ((n:ℝ) + ·) (Equiv.sum_comp (gridPerm a c) (fun i => spin (x i) * spin (y i)))

theorem reflect (x y : ZMod n → Bool) : corr (flip x) y = corr x (flip y) := by
  unfold corr
  congr 1
  refine sum_congr rfl fun i _ => ?_
  cases h : x i <;> cases g : y i <;> simp [flip,spin,h,g]

theorem fixed (k : ℕ) (y : ZMod n → Bool) : Stable (fun x => row k x y) := by
  constructor
  · intro x
    rw [unpack,unpack]
    have ff (z : ZMod n → Bool) : flip (flip z) = z := by funext i; simp [flip]
    refine sum_congr rfl fun d _ => sum_congr rfl fun a _ => ?_
    rw [reflect,reflect,ff,add_comm]
  intro b c x
  rw [unpack,unpack]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft c)]
  refine sum_congr rfl fun d _ => ?_
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (b*(d:ZMod n)))]
  refine sum_congr rfl fun a _ => ?_
  have e : step (a+b*(d:ZMod n)) (↑(c*d)) y = step b c (step a d y) := by
    funext i; unfold step; rw [Units.val_mul]; congr 1; ring
  change corr (step b c x) (step (a+b*(d:ZMod n)) (↑(c*d)) y)^k +
    corr (step b c x) (flip (step (a+b*(d:ZMod n)) (↑(c*d)) y))^k = _
  rw [e,simultaneous]
  exact congrArg (fun r : ℝ => corr x (step a d y)^k + r^k)
    (simultaneous x (flip (step a d y)) b c)

theorem double_sum :
    energy w v k (fun _ => 1) =
      (frames n).card * ((row k w w + row k v v) - (row k w v + row k v w)) := by
  have e (x : ZMod n → Bool) :
      delta w v (fun y => (1:ℝ) * 1 * corr x y ^ k) = row k x w - row k x v := by
    simp only [one_mul,delta,row]
  rw [energy]
  simp only [e]
  unfold delta
  rw [sum_sub_distrib,sum_sub_distrib,stable_sum (fixed k w),stable_sum (fixed k v),
    stable_sum (fixed k w),stable_sum (fixed k v)]
  ring

assert_kernel_only double_sum

end Law

end
end TetraStereo.Four
