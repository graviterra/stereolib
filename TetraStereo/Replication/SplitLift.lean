import TetraStereo.Replication.SplitApex
import TetraStereo.Replication.SplitReverse

/-!
# Encoding input demands and output prices by two additional vertices

In the first extension a large price makes the new vertex precede all
its neighbors. In the second extension a large incident weight makes it
extremal in every cheap order, up to reversal.
-/
noncomputable section
namespace Replication.GraphMargin
open Finset
variable {I : Type*} [Fintype I]

/-- Input demand 1 + r at each vertex. -/
def loaded (G : Graph I) (r : I → ℕ) (f : I → ℕ) (i : I) : ℕ :=
  (1 + r i) + ∑ j, if _h : f j < f i then G.q i j * loaded G r f j else 0
termination_by f i

theorem loaded_zero (G : Graph I) (f : I → ℕ) (i : I) :
    loaded G (fun _ => 0) f i = paths G f i := by
  induction i using (measure f).wf.induction with
  | h i ih =>
    rw [loaded,paths,add_zero]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j _
    by_cases e : f j < f i
    · rw [dif_pos e,dif_pos e,ih j e]
    · rw [dif_neg e,dif_neg e]

private theorem positive (G : Graph I) (f : I → ℕ) (i : I) :
    1 ≤ paths G f i := by rw [paths]; omega

private theorem neighbor (G : Graph I) (f : I → ℕ) (i j : I)
    (e : f j < f i) : 1 + G.q i j * paths G f j ≤ paths G f i := by
  conv_rhs => rw [paths]
  apply Nat.add_le_add_left
  have z := single_le_sum (s := univ)
    (f := fun k => if _h : f k < f i then G.q i k * paths G f k else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  simp only [dif_pos e] at z
  exact z

private theorem before (G : Graph I) (r : I → ℕ) (f : Option I → ℕ)
    (i : I) (ok : r i = 0 ∨ f none < f (some i)) :
    r i ≤ (if f none < f (some i) then
      (apex G r).q (some i) none * paths (apex G r) f none else 0) := by
  rcases ok with e|e
  · rw [e]
    exact Nat.zero_le _
  · rw [if_pos e]
    exact Nat.le_mul_of_pos_right _ (positive _ _ _)

theorem load_bound (G : Graph I) (r : I → ℕ) (f : Option I → ℕ)
    (ok : ∀ i, r i = 0 ∨ f none < f (some i)) (i : I) :
    loaded G r (fun i => f (some i)) i ≤ paths (apex G r) f (some i) := by
  induction i using (measure (fun i => f (some i))).wf.induction with
  | h i ih =>
    rw [loaded,paths,Fintype.sum_option,add_assoc]
    apply Nat.add_le_add_left
    apply Nat.add_le_add (before G r f i (ok i))
    apply sum_le_sum
    intro j _
    by_cases e : f (some j) < f (some i)
    · simp only [dif_pos e,apex_old]
      exact Nat.mul_le_mul_left _ (ih j e)
    · simp [e]

theorem restrict_bound (G : Graph I) (r : I → ℕ) (f : Option I → ℕ) (i : I) :
    paths G (fun i => f (some i)) i ≤ paths (apex G r) f (some i) := by
  induction i using (measure (fun i => f (some i))).wf.induction with
  | h i ih =>
    conv_lhs => rw [paths]
    conv_rhs => rw [paths,Fintype.sum_option]
    apply Nat.add_le_add_left
    apply le_trans _ (Nat.le_add_left _ _)
    apply sum_le_sum
    intro j _
    by_cases e : f (some j) < f (some i)
    · simp only [dif_pos e,apex_old]
      exact Nat.mul_le_mul_left _ (ih j e)
    · simp [e]

private theorem final_price (G : Graph I) (c : I → ℕ) (K : ℕ) (f : Option I → ℕ)
    (last : ∀ i, 0 < c i → f (some i) < f none) :
    K * (∑ i, c i * paths G (fun i => f (some i)) i) ≤
      ∑ i, paths (apex G (fun i => K * c i)) f i := by
  let H := apex G (fun i => K * c i)
  apply le_trans _ (single_le_sum (f := paths H f) (fun _ _ => Nat.zero_le _) (mem_univ none))
  conv_rhs => rw [paths,Fintype.sum_option]
  rw [mul_sum]
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (Nat.le_add_left _ _)
  apply sum_le_sum
  intro i _
  by_cases h : 0 < c i
  · rw [← mul_assoc]
    simp only [dif_pos (last i h)]
    exact Nat.mul_le_mul_left (K * c i) (restrict_bound G _ f i)
  · simp [Nat.eq_zero_of_not_pos h]

/-- An interior apex gives a length-two path with weight at least K².
An extremal apex realizes the price functional after reversal if needed. -/
theorem price_floor (G : Graph I) (c : I → ℕ) (K T : ℕ) (hK : T ≤ K)
    (hl : ∀ f : I → ℕ, Function.Injective f → T ≤ ∑ i, c i * paths G f i)
    (f : Option I → ℕ) (hf : Function.Injective f) :
    K*T ≤ ∑ v, paths (apex G (fun i => K * c i)) f v := by
  let H := apex G (fun i => K * c i)
  have endcase (g : Option I → ℕ) (hg : Function.Injective g)
      (last : ∀ i, 0 < c i → g (some i) < g none) :
      K*T ≤ ∑ v, paths H g v :=
    (Nat.mul_le_mul_left K (hl (fun i => g (some i))
      (fun _ _ h => Option.some.inj (hg h)))).trans (final_price G c K g last)
  by_cases last : ∀ i, 0 < c i → f (some i) < f none
  · exact endcase f hf last
  by_cases first : ∀ i, 0 < c i → f none < f (some i)
  · obtain ⟨g,rev,eq⟩ := reverse_cost H f
    have inj : Function.Injective g := by
      intro x y e
      apply hf
      exact le_antisymm (le_of_not_gt fun t => (ne_of_lt ((rev x y).mpr t)) e)
        (le_of_not_gt fun t => (ne_of_lt ((rev y x).mpr t)) e.symm)
    rw [← eq]
    exact endcase g inj fun i hi => (rev _ _).mpr (first i hi)
  push Not at first last
  obtain ⟨a,ha,ea⟩ := first
  obtain ⟨b,hb,eb⟩ := last
  have pa : f (some a) < f none := by
    refine lt_of_le_of_ne ea ?_
    intro e
    cases hf e
  have pb : f none < f (some b) := by
    refine lt_of_le_of_ne eb ?_
    intro e
    cases hf e
  have big : K ≤ paths H f none :=
    (Nat.le_mul_of_pos_right K ha).trans
      ((Nat.le_mul_of_pos_right _ (positive H f (some a))).trans
        ((Nat.le_add_left _ 1).trans (neighbor H f none (some a) pa)))
  have nb := neighbor H f (some b) none pb
  exact (Nat.mul_le_mul (Nat.le_mul_of_pos_right K hb) (hK.trans big)).trans
    (((Nat.le_add_left _ 1).trans nb).trans
      (single_le_sum (f := paths H f) (fun _ _ => Nat.zero_le _) (mem_univ (some b))))

def sourcePrice (c : I → ℕ) (T : ℕ) : Option I → ℕ
  | none => T
  | some i => c i

/-- A source costing T either comes before its neighbors, injecting the
demands in the recursion, or costs at least 2T all by itself. -/
theorem demand_floor (G : Graph I) (r c : I → ℕ) (T : ℕ)
    (hl : ∀ f : I → ℕ, Function.Injective f → T ≤ ∑ i, c i * loaded G r f i)
    (f : Option I → ℕ) (hf : Function.Injective f) :
    T+T ≤ ∑ v, sourcePrice c T v * paths (apex G r) f v := by
  let H := apex G r
  rw [Fintype.sum_option]
  change T+T ≤ T * paths H f none + ∑ i, c i * paths H f (some i)
  by_cases ok : ∀ i, r i = 0 ∨ f none < f (some i)
  · apply Nat.add_le_add (Nat.le_mul_of_pos_right T (positive H f none))
    apply (hl (fun i => f (some i)) (fun _ _ e => Option.some.inj (hf e))).trans
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (load_bound G r f ok i)
  push Not at ok
  obtain ⟨i,hi,ei⟩ := ok
  have lt : f (some i) < f none := by
    refine lt_of_le_of_ne ei ?_
    intro e
    cases hf e
  have big : 2 ≤ paths H f none := by
    apply le_trans _ (neighbor H f none (some i) lt)
    exact Nat.add_le_add_left (Nat.mul_pos (Nat.pos_of_ne_zero hi) (positive _ _ _)) 1
  rw [← Nat.mul_two]
  exact (Nat.mul_le_mul_left _ big).trans (Nat.le_add_right _ _)

#print axioms loaded_zero
#print axioms load_bound
#print axioms restrict_bound
#print axioms price_floor
#print axioms demand_floor
end Replication.GraphMargin
