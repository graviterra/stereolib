import TetraStereo.Combinatorics.FourLawCutoff

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law
variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

/-- Translation correlations with a registered generator and named colors. -/
def trans (xs : List (ZMod n)) (w : ZMod n → Bool) : ℝ :=
  ∑ a, product xs (step a 1 w)

theorem trans_order (xs : List (ZMod n)) : Order raw xs.length (trans xs) := by
  apply Order.sum' (f := fun a w => product xs (step a 1 w))
  intro a
  have e : (fun w => product xs (step a 1 w)) = product (xs.map (fun i => a+i*1)) := by
    funext x; rw [prod_map]; rfl
  rw [e]
  simpa only [List.length_map] using prod_order (xs.map (fun i => a+i*1))

def orient (b : Bool) (w : ZMod n → Bool) := if b then flip w else w

def feature (x : ZMod n → Bool) (d : ZMod n) (b : Bool) (xs : List (ZMod n)) :=
  trans xs (orient b (step 0 d x))

theorem roll (xs : List (ZMod n)) (a : ZMod n) (x : ZMod n → Bool) :
    trans xs (step a 1 x) = trans xs x := by
  unfold trans
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft a)]
  refine sum_congr rfl fun i _ => congrArg (product xs) ?_
  funext j
  simp [step,add_assoc]

theorem shift_feature (xs : List (ZMod n)) (d : (ZMod n)ˣ) (b : Bool)
    (a : ZMod n) (x : ZMod n → Bool) :
    trans xs (orient b (step a d x)) = feature x d b xs := by
  obtain ⟨t,ht⟩ := d.mulRight.surjective a
  change t*d.val = a at ht
  have e : orient b (step a d x) = step t 1 (orient b (step 0 d x)) := by
    funext j
    cases b <;> simp [orient,flip,step,add_mul,ht]
  rw [e,roll]
  rfl

/-- Each factor in an outer correlation has an independent unit and color shift. -/
abbrev Query (n : ℕ) := (ZMod n)ˣ × Bool × List (ZMod n)

def inspect (t : Query n) (x : ZMod n → Bool) := feature x t.1 t.2.1 t.2.2

theorem inspect_order (t : Query n) : Order raw t.2.2.length (inspect t) := by
  apply Order.sum' (f := fun a w => product t.2.2 (step a 1
    (orient t.2.1 (step 0 t.1 w))))
  intro a
  let f := fun j : ZMod n => 0 + (a+j*1)*t.1.val
  have e : (fun w => product t.2.2 (step a 1 (orient t.2.1 (step 0 t.1 w)))) =
      fun w => (if t.2.1 then (-1:ℝ)^t.2.2.length else 1) * product (t.2.2.map f) w := by
    funext w
    rw [prod_map]
    by_cases h : t.2.1 = true
    · rw [if_pos h]
      simp only [orient,if_pos h]
      exact prod_flip t.2.2 (w ∘ f)
    simp only [orient,if_neg h,one_mul]
    rfl
  rw [e]
  have b : Order raw t.2.2.length (product (t.2.2.map f)) := by
    simpa only [List.length_map] using prod_order (t.2.2.map f)
  simpa only [zero_add] using (Order.const (if t.2.1 then (-1:ℝ)^t.2.2.length else 1)).mul b

theorem shifted (t : Query n) (x : ZMod n → Bool) (a : ZMod n) (d : (ZMod n)ˣ) (b : Bool) :
    inspect t (orient b (step a d x)) =
      feature x (t.1*d).val (xor t.2.1 b) t.2.2 := by
  have e : orient t.2.1 (step 0 t.1 (orient b (step a d x))) =
      orient (xor t.2.1 b) (step a (t.1*d).val x) := by
    funext i
    cases t.2.1 <;> cases b <;> simp [orient,step,flip,mul_assoc]
  unfold inspect feature
  rw [e,shift_feature]
  rfl

assert_kernel_only inspect_order
assert_kernel_only shifted

end Law

end
end TetraStereo.Four
