import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteTensor

/-! # A direct-product theorem for fully adaptive measurement policies -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {T V Z R : Type*} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype Z]
  {pad : Z} {ok : (V → Z → R) → Prop} {L : (T × V → Z) → T × V → Z → R}
  {k : ℕ} {A B : T × V → Bool} {y : T × V → Z} {F G : T × V → Z → R}

/-- For any policy which may interleave the copies, there are independent
single-copy policies attaining no larger product payoff. -/
theorem Policy.tensor (e : Policy k (parallel T ok) L)
    (w : T → (V → Z → R) → (V → Z) → ℝ) (nn : ∀ i a b, 0 ≤ w i a b) :
    ∃ H : T → (V → Z) → V → Z → R, (∀ i, Policy k ok (H i)) ∧
      (∏ i, ∑ z, w i (H i z) z) ≤ ∑ y, joint w (L y) y := by
  obtain ⟨pad,F,f,t⟩ := e
  obtain ⟨H,h,v⟩ := t.tensor w nn
  refine ⟨H,fun i => ⟨pad,lane F i,f i,h i⟩,?_⟩
  have a (i : T) : lane (fun _ : T × V => false) i = fun _ => false := rfl
  have b (i : T) : lane (fun _ : T × V => pad) i = fun _ => pad := rfl
  simpa only [subtotal,a,b,root_segment] using v

theorem Policy.product_bound (e : Policy k (parallel T ok) L)
    (w : T → (V → Z → R) → (V → Z) → ℝ) (nn : ∀ i a b, 0 ≤ w i a b)
    {d : T → ℝ} (p : ∀ i, 0 ≤ d i)
    (low : ∀ i H, Policy k ok H → d i ≤ ∑ z, w i (H z) z) :
    (∏ i, d i) ≤ ∑ y, joint w (L y) y := by
  obtain ⟨H,h,v⟩ := e.tensor w nn
  exact (prod_le_prod (fun i _ => p i) (fun i _ => low i _ (h i))).trans v

theorem Policy.power_bound (e : Policy k (parallel T ok) L)
    (w : (V → Z → R) → (V → Z) → ℝ) (nn : ∀ a b, 0 ≤ w a b)
    {d : ℝ} (p : 0 ≤ d) (low : ∀ H, Policy k ok H → d ≤ ∑ z, w (H z) z) :
    d ^ Fintype.card T ≤ ∑ y, ∏ i, w (lane (L y) i) (lane y i) := by
  simpa only [prod_const,card_univ,joint] using e.product_bound (fun _ => w)
    (fun _ => nn) (d := fun _ => d) (fun _ => p) (fun _ => low)

assert_kernel_only Policy.tensor
assert_kernel_only Policy.product_bound
assert_kernel_only Policy.power_bound

end
end TetraStereo.Clar.Affinity.Route
