import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteMulti

/-! # Prefix-mass conservation for a family of interleaved copies -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {T V Z R : Type*} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype Z]
  {pad : Z} {ok : (V → Z → R) → Prop} {L : (T × V → Z) → T × V → Z → R}
  {k : ℕ} {A B : T × V → Bool} {y : T × V → Z} {F G : T × V → Z → R}

/-- Completing a measurement arbitrarily on as-yet unobserved sites
preserves the mass of the current history. -/
def Stable {V Z R : Type*} [Fintype V] [DecidableEq V] [Fintype Z]
    (ok : (V → Z → R) → Prop) (w : (V → Z → R) → (V → Z) → ℝ) :=
  ∀ pad A y F G, ok F → ok G → (∀ i, A i = true → G i = F i) →
    (∑ z ∈ Batch.segment pad A y, w G z) = ∑ z ∈ Batch.segment pad A y, w F z

theorem Stable.jointly {w : T → (V → Z → R) → (V → Z) → ℝ}
    (h : ∀ i, Stable ok (w i)) : Stable (parallel T ok) (joint w) := by
  intro pad A y F G f g keep
  unfold joint
  rw [product_segment pad A y (fun i => w i (lane G i)),
    product_segment pad A y (fun i => w i (lane F i))]
  exact prod_congr rfl fun i _ =>
    h i _ _ _ _ _ (f i) (g i) (fun j => keep (i,j))

theorem Node.stable {A : V → Bool} {y : V → Z} {F : V → Z → R} {L : (V → Z) → V → Z → R}
    (h : Node pad ok L k A y F) (f : ok F) {w : (V → Z → R) → (V → Z) → ℝ}
    (s : Stable ok w) : subtotal pad A y w L = ∑ z ∈ Batch.segment pad A y, w F z := by
  induction h with
  | done e => rw [subtotal,final_segment,sum_singleton,sum_singleton,e]
  | @step k A y F B G u g m _ _ ih =>
    refine Eq.trans ?_ (s pad A y F G f g m)
    rw [subtotal,segment_refine u,segment_refine u pad y (w G)]
    exact sum_congr rfl fun t e => ih t (mem_filter.mp e).2 g

theorem Policy.conserved (e : Policy k (parallel T ok) L)
    {w : T → (V → Z → R) → (V → Z) → ℝ}
    (h : ∀ i, Stable ok (w i)) (one : ∀ i F, ok F → ∑ z, w i F z = 1) :
    (∑ y, joint w (L y) y) = 1 := by
  obtain ⟨pad,F,f,t⟩ := e
  have d := t.stable f (Stable.jointly h)
  rw [subtotal,root_segment] at d
  rw [d]
  have x := product_segment pad (fun _ : T × V => false) (fun _ => pad) (fun i => w i (lane F i))
  have a (i : T) : lane (fun _ : T × V => false) i = fun _ => false := rfl
  have b (i : T) : lane (fun _ : T × V => pad) i = fun _ => pad := rfl
  simpa only [a,b,root_segment,fun i => one i _ (f i),prod_const_one] using x

assert_kernel_only Stable.jointly
assert_kernel_only Node.stable
assert_kernel_only Policy.conserved

end
end TetraStereo.Clar.Affinity.Route
