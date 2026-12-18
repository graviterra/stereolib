import TetraStereo.Combinatorics.UniversalMolClarAffinityRouteSingle

/-! # Tensorization of nonnegative payoffs under fully joint feedback -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {T V Z R : Type*} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype Z]
  {pad : Z} {ok : (V → Z → R) → Prop} {L : (T × V → Z) → T × V → Z → R}
  {k : ℕ} {A B : T × V → Bool} {y : T × V → Z} {F G : T × V → Z → R}

def joint (w : T → (V → Z → R) → (V → Z) → ℝ) (F : T × V → Z → R) (z : T × V → Z) :=
  ∏ i, w i (lane F i) (lane z i)

theorem Node.tensor (e : Node pad (parallel T ok) L k A y F)
    (w : T → (V → Z → R) → (V → Z) → ℝ) (nn : ∀ i a b, 0 ≤ w i a b) :
    ∃ H : T → (V → Z) → V → Z → R,
      (∀ i, Node pad ok (H i) k (lane A i) (lane y i) (lane F i)) ∧
      (∏ i, subtotal pad (lane A i) (lane y i) (w i) (H i)) ≤ subtotal pad A y (joint w) L := by
  induction e with
  | @done t G eq =>
    refine ⟨fun i _ => lane G i,fun i => .done rfl,?_⟩
    have a (i : T) :
        lane (fun _ : T × V => true) i = fun _ => true := rfl
    simp only [subtotal,a,final_segment,sum_singleton,eq,joint,le_refl]
  | @step k A y F B G u g keep finish _ ih =>
    have choices (z : T × V → Z) :
        ∃ H : T → (V → Z) → V → Z → R,
          (∀ i, Node pad ok (H i) k (lane B i) (lane z i) (lane G i)) ∧
          (report pad A z = y →
            (∏ i, subtotal pad (lane B i) (lane z i) (w i) (H i)) ≤
              subtotal pad B z (joint w) L) := by
      by_cases h : report pad A z = y
      · obtain ⟨H,m,t⟩ := ih z h
        exact ⟨H,m,fun _ => t⟩
      exact ⟨fun i _ => lane G i,fun i => Node.fill k pad _ (g i)
        (fun r => by rw [finish r];rfl),fun a => (h a).elim⟩
    choose H h v using choices
    choose D f node value pos low using fun i =>
      single_step i pad y (w i) (nn i) u g keep finish (H := fun z => H z i)
        (fun z => h z i)
    refine ⟨D,node,?_⟩
    simp_rw [value]
    rw [←product_segment]
    unfold subtotal
    rw [segment_refine u pad y (fun z => joint w (L z) z)]
    refine sum_le_sum fun z hz => le_trans ?_ (v z (mem_filter.mp hz).2)
    exact prod_le_prod (fun i _ => pos i _) (fun i _ => low i z)

assert_kernel_only Node.tensor

end
end TetraStereo.Clar.Affinity.Route
