import TetraStereo.Combinatorics.UniversalPotentialSyntax

/-!
# Exact graph of an algebraic potential

Input coordinates live on the left of a sum type. Every node receives
a different natural number on the right, in a consecutive interval.
The trace lists the gate values in that same order. Matching the trace
is equivalent to satisfying the compiled graph on the expression's
domain. Off the domain the graph has no witnesses.
-/

namespace TetraStereo.Combinatorics.Universal.Potential
variable {α : Type}

noncomputable def trace : Potential α → (α → ℝ) → List ℝ
  | .poly e, ρ => [e.eval ρ]
  | .unary op a, ρ => op.apply (a.val ρ) :: a.trace ρ
  | .bin op a b, ρ => op.apply (a.val ρ) (b.val ρ) :: (a.trace ρ ++ b.trace ρ)

@[simp] theorem length_trace (p : Potential α) (ρ : α → ℝ) :
    (p.trace ρ).length = p.size := by
  induction p <;> simp_all [trace,size]

def Matches (σ : ℕ → ℝ) (k : ℕ) (xs : List ℝ) : Prop :=
  ∀ i, i < xs.length → σ (k+i) = (xs[i]?).getD 0

theorem matches_nil (σ : ℕ → ℝ) (k : ℕ) : Matches σ k [] := by simp [Matches]

theorem matches_cons (σ : ℕ → ℝ) (k : ℕ) (x : ℝ) (xs : List ℝ) :
    Matches σ k (x::xs) ↔ σ k = x ∧ Matches σ (k+1) xs := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp),?_⟩
    intro i hi
    simpa [Nat.add_assoc,Nat.add_comm 1 i] using h (i+1) (by simpa)
  rintro ⟨hk,ht⟩ (_|i) hi
  · simpa using hk
  simpa [Nat.add_assoc,Nat.add_comm 1 i] using ht i (by simpa using hi)

theorem matches_append (σ : ℕ → ℝ) (k : ℕ) (xs ys : List ℝ) :
    Matches σ k (xs ++ ys) ↔ Matches σ k xs ∧ Matches σ (k+xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [matches_nil]
  | cons x xs ih =>
    simp only [List.cons_append,matches_cons,ih,List.length_cons,and_assoc]
    rw [show k+1+xs.length = k+(xs.length+1) by omega]

theorem matches_root (p : Potential α) (ρ : α → ℝ) {σ : ℕ → ℝ} {k : ℕ}
    (h : Matches σ k (p.trace ρ)) : σ k = p.val ρ := by
  cases p <;> exact (matches_cons _ _ _ _ |>.mp h).1

theorem eval_wire (ρ : α → ℝ) (σ : ℕ → ℝ) (k : ℕ) :
    (wire k).eval (Sum.elim ρ σ) = σ k := rfl

theorem graphAt_spec (p : Potential α) (ρ : α → ℝ) (σ : ℕ → ℝ) (k : ℕ) :
    (p.graphAt k).Holds (Sum.elim ρ σ) ↔ p.Defined ρ ∧ Matches σ k (p.trace ρ) := by
  induction p generalizing k with
  | poly e =>
    simp only [graphAt,Formula.Holds,eval_wire,Expr.eval_rename,Defined,trace,
      matches_cons,matches_nil,and_true,true_and]
    rfl
  | unary op a ih =>
    simp only [graphAt,Formula.Holds,Unary.gate_iff,eval_wire,ih,Defined,trace,matches_cons]
    constructor
    · rintro ⟨⟨ha,ma⟩,hg,hz⟩
      rw [a.matches_root ρ ma] at hg hz
      exact ⟨⟨ha,hg⟩,hz,ma⟩
    rintro ⟨⟨ha,hg⟩,hz,ma⟩
    rw [a.matches_root ρ ma]
    exact ⟨⟨ha,ma⟩,hg,hz⟩
  | bin op a b l r =>
    simp only [graphAt,Formula.Holds,Binary.gate_iff,eval_wire,l,r,Defined,trace,matches_cons,
      matches_append,length_trace]
    constructor
    · rintro ⟨⟨ha,ma⟩,⟨hb,mb⟩,hg,hz⟩
      rw [a.matches_root ρ ma,b.matches_root ρ mb] at hz
      rw [b.matches_root ρ mb] at hg
      exact ⟨⟨ha,hb,hg⟩,hz,ma,mb⟩
    rintro ⟨⟨ha,hb,hg⟩,hz,ma,mb⟩
    rw [a.matches_root ρ ma,b.matches_root ρ mb]
    exact ⟨⟨ha,ma⟩,⟨hb,mb⟩,hg,hz⟩

noncomputable def canonical (p : Potential α) (ρ : α → ℝ) (i : ℕ) :=
  ((p.trace ρ)[i]?).getD 0

theorem graph_spec (p : Potential α) (ρ : α → ℝ) (σ : ℕ → ℝ) :
    p.graph.Holds (Sum.elim ρ σ) ↔ p.Defined ρ ∧ ∀ i ∈ p.aux, σ i = p.canonical ρ i := by
  simp [graph,graphAt_spec,Matches,aux,canonical]

theorem sound (p : Potential α) (ρ : α → ℝ) (σ : ℕ → ℝ)
    (h : p.graph.Holds (Sum.elim ρ σ)) :
    p.Value ρ (p.output.eval (Sum.elim ρ σ)) := by
  obtain ⟨hd,hm⟩ := (p.graphAt_spec ρ σ 0).mp h
  exact ⟨hd,(p.matches_root ρ hm).symm⟩

theorem complete (p : Potential α) (ρ : α → ℝ) (h : p.Defined ρ) :
    ∃ σ : ℕ → ℝ, p.graph.Holds (Sum.elim ρ σ) :=
  ⟨p.canonical ρ,(p.graph_spec ρ _).mpr ⟨h,fun _ _ => rfl⟩⟩

theorem graph_iff (p : Potential α) (ρ : α → ℝ) (x : ℝ) :
    (∃ σ : ℕ → ℝ, p.graph.Holds (Sum.elim ρ σ) ∧ p.output.eval (Sum.elim ρ σ) = x) ↔
    p.Value ρ x := by
  constructor
  · rintro ⟨σ,h,rfl⟩
    exact p.sound ρ σ h
  intro v
  obtain ⟨σ,h⟩ := p.complete ρ v.1
  exact ⟨σ,h,(p.sound ρ σ h).unique v⟩

theorem agree (p : Potential α) (ρ : α → ℝ) (σ τ : ℕ → ℝ)
    (h : ∀ i ∈ p.aux, σ i = τ i) :
    (p.graph.Holds (Sum.elim ρ σ) ↔ p.graph.Holds (Sum.elim ρ τ)) ∧
      p.output.eval (Sum.elim ρ σ) = p.output.eval (Sum.elim ρ τ) := by
  refine ⟨?_,h 0 (List.mem_range.mpr p.size_pos)⟩
  simp only [graph_spec]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

theorem unique_aux (p : Potential α) (ρ : α → ℝ) (σ τ : ℕ → ℝ)
    (h : p.graph.Holds (Sum.elim ρ σ)) (g : p.graph.Holds (Sum.elim ρ τ)) :
    ∀ i ∈ p.aux, σ i = τ i := fun i hi =>
  ((p.graph_spec ρ σ).mp h).2 i hi |>.trans (((p.graph_spec ρ τ).mp g).2 i hi).symm

assert_kernel_only graphAt_spec
assert_kernel_only graph_spec
assert_kernel_only sound
assert_kernel_only complete
assert_kernel_only graph_iff
assert_kernel_only agree
assert_kernel_only unique_aux

end TetraStereo.Combinatorics.Universal.Potential
