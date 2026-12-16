import TetraStereo.Combinatorics.FourSieve
import TetraStereo.Combinatorics.FourSpin

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

def step (a d : ZMod n) (u : ZMod n → Bool) : ZMod n → Bool :=
  fun i => u (a+i*d)

def flip {S : Type} (u : S → Bool) := fun i => !u i

/-- No origin, no choice of generator and no choice of the positive color. -/
structure Stable {R : Type} (f : (ZMod n → Bool) → R) : Prop where
  blind : ∀ w, f (flip w) = f w
  affine : ∀ a (d : (ZMod n)ˣ) w, f (step a d w) = f w

/-- The measured correlation sums over *all* initial points and *all* steps.
    Only the offsets in the list are chosen. -/
def scan (xs : List (ZMod n)) (w : ZMod n → Bool) : ℝ :=
  ∑ d, ∑ a, product xs (step a d w)

def Offsets (n k : ℕ) := {xs : List (ZMod n) // xs.length ≤ k ∧ Even xs.length}
def scans (k : ℕ) (w : ZMod n → Bool) (xs : Offsets n k) := scan xs.val w

theorem scan_order (xs : List (ZMod n)) : Order raw xs.length (scan xs) := by
  apply Order.sum' (f := fun d w => ∑ a, product xs (step a d w))
  intro d
  apply Order.sum' (f := fun a w => product xs (step a d w))
  intro a
  have eq : (fun w => product xs (step a d w)) = product (xs.map (fun i => a+i*d)) := by
    funext w; rw [prod_map]; rfl
  rw [eq]
  simpa only [List.length_map] using prod_order (xs.map (fun i => a+i*d))

theorem scan_stable (xs : List (ZMod n)) (even : Even xs.length) : Stable (scan xs) := by
  constructor
  · intro w
    unfold scan
    refine sum_congr rfl fun d _ => sum_congr rfl fun a _ => ?_
    change product xs (fun i => !(step a d w i)) = _
    rw [prod_flip,even.neg_one_pow,one_mul]
  intro a d w
  let e := d.mulRight.trans (Equiv.addLeft a)
  unfold scan
  conv_rhs => rw [← Equiv.sum_comp d.mulRight]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun c _ => ?_
  apply congrArg (product xs)
  funext i
  change w (a+(c+i*b)*d.val) = w (a+c*d.val+i*(b*d.val))
  ring_nf

theorem scan_scale (xs : List (ZMod n)) (u : ZMod n → Bool) (r : ZMod n) :
    ∑ d, ∑ a, product xs (step a (r*d) u) = scan (xs.map (· * r)) u := by
  unfold scan
  refine sum_congr rfl fun d _ => sum_congr rfl fun a _ => ?_
  rw [prod_map]
  apply congrArg (product xs)
  funext i
  simp [step,mul_assoc]

assert_kernel_only scan_stable

end
end TetraStereo.Four
