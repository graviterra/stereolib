import TetraStereo.Combinatorics.FourLawPBudget

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

namespace Select
variable {x y : ZMod n → Bool} {k l : ℕ}

abbrev Signal (n : ℕ) := (ZMod n)ˣ → Scalar n

/-- A step-indexed observable with a cost and covariance under affine changes. -/
structure Test (k : ℕ) (f : Signal n) : Prop where
  cost : ∀ d, Order raw k (f d)
  move : ∀ d a (u : (ZMod n)ˣ) w, f d (step a u w) = f (d*u) w

variable {f g : Signal n}

omit [NeZero n] in
theorem Test.mul (a : Test k f) (b : Test l g) : Test (k+l) (fun d w => f d w * g d w) :=
  ⟨fun d => (a.cost d).mul (b.cost d),by intros;simp only [a.move,b.move]⟩

omit [NeZero n] in
theorem Test.sub (a : Test k f) (b : Test k g) : Test k (fun d w => f d w - g d w) :=
  ⟨fun d => (a.cost d).sub (b.cost d),by intros;simp only [a.move,b.move]⟩

omit [NeZero n] in
theorem fixed (c : ℝ) : Test (n := n) k (fun _ _ => c) :=
  ⟨fun _ => (Order.const _).raise (Nat.zero_le _),by intros;rfl⟩

def read (L : List (ZMod n)) (d : (ZMod n)ˣ) (w : ZMod n → Bool) :=
  feature w d false L

theorem at_offsets (L : List (ZMod n)) (hl : L.length ≤ k) : Test k (read L) := by
  refine ⟨fun d => (inspect_order (d,false,L)).raise hl,?_⟩
  intro d a u w
  exact shifted (d,false,L) w a u false

/-- An arbitrary linear combination of two-site offsets, with a constant term. -/
def selector (c : ℝ) (b : ZMod n → ℝ) (d : (ZMod n)ˣ) (w : ZMod n → Bool) :=
  c + ∑ j, b j * read [0,j] d w

theorem low_cost (c : ℝ) (b : ZMod n → ℝ) : Test 2 (selector c b) := by
  constructor
  · intro d
    exact ((Order.const _).raise (by decide : 0 ≤ 2)).add
      (Order.sum' _ (f := fun j w => b j * read [0,j] d w)
        (fun j => (Order.const _).mul ((at_offsets [0,j] (by simp : [0,j].length ≤ 2)).cost d)))
  intro d a u w
  unfold selector
  exact congrArg (c + ·) (sum_congr rfl (fun j _ => congrArg (b j * ·)
    ((at_offsets [0,j] (by simp : [0,j].length ≤ 2)).move d a u w)))

structure Tie8 (x y : ZMod n → Bool) : Prop where
  same : wt x = wt y
  ub : wt x ≠ wt (flip x)
  eq : scans 8 x = scans 8 y

theorem total (t : Tie8 x y) (a : Test k f) (h : k ≤ 8) :
    ∑ d, f d x = ∑ d, f d y := by
  apply Spacing.oriented (by decide) t.same t.ub t.eq
    ((Order.sum' _ (f := f) a.cost).raise h)
  intro i u w
  simp_rw [a.move]
  exact Equiv.sum_comp (Equiv.mulRight u) (fun d => f d w)

assert_kernel_only low_cost
assert_kernel_only total

end Select

end Spectral

end Law

end
end TetraStereo.Four
