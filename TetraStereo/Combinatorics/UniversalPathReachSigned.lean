import TetraStereo.Combinatorics.UniversalPathReachLocal

/-!
# Trading one link for a relative sign at each later site

Choose three preceding neighbors and one preceding reference at each
insertion after the initial four sites. The sign rule supplies a fourth
link, so all other distances follow from the four-witness rule. The
plan and the reference order are fixed before seeing the competing pose.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Reach

variable {I : Type} {R : I → I → Prop} {B : I → I → I → I → Prop}
  {S : I → I → I → I → I → Prop} {v : ℕ → I} {n : ℕ} {q : ℕ → Finset ℕ}

structure Brace where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

variable {f : ℕ → Brace}

def Brace.tips (u : Brace) : Finset ℕ := {u.a,u.b,u.c}

def Plan3 (n : ℕ) (q : ℕ → Finset ℕ) (f : ℕ → Brace) :=
  (∀ i < n, q i ⊆ Finset.range i ∧ (q i).card = min i 3) ∧
  ∀ i < n, 4 ≤ i → q i = (f i).tips ∧ (f i).d < i ∧ (f i).d ∉ q i

def Compare (B : I → I → I → I → Prop) (S : I → I → I → I → I → Prop)
    (v : ℕ → I) (n : ℕ) (f : ℕ → Brace) :=
  ∀ i < n, 4 ≤ i →
    B (v (f i).a) (v (f i).b) (v (f i).c) (v (f i).d) ∧
    S (v i) (v (f i).a) (v (f i).b) (v (f i).c) (v (f i).d)

def fourth (q : ℕ → Finset ℕ) (f : ℕ → Brace) (i : ℕ) :=
  if 4 ≤ i then insert (f i).d (q i) else q i

theorem fourth_plan (plan : Plan3 n q f) : Plan n (fourth q f) := by
  intro i hi
  obtain ⟨sub,count⟩ := plan.1 i hi
  unfold fourth
  split
  next big =>
    obtain ⟨_,early,fresh⟩ := plan.2 i hi big
    refine ⟨Finset.insert_subset (Finset.mem_range.mpr early) sub,?_⟩
    rw [Finset.card_insert_of_notMem fresh,count]
    omega
  exact ⟨sub,count.trans (by omega)⟩

theorem fourth_bases (plan : Plan3 n q f) (sign : Compare B S v n f) :
    PlanBases B v n (fourth q f) := by
  intro i hi big
  have eq := (plan.2 i hi big).1
  refine ⟨(f i).a,?_,(f i).b,?_,(f i).c,?_,(f i).d,?_,(sign i hi big).1⟩ <;>
    simp [fourth,big,eq,Brace.tips]

theorem fourth_read (refl : ∀ x, R x x) (sym : ∀ x y, R x y → R y x)
    (step : Rule R B) (step3 : Rule3 R S) (plan : Plan3 n q f)
    (sign : Compare B S v n f) (read : ReadPlan R v n q) :
    ReadPlan R v n (fourth q f) := by
  suffices all : ∀ m ≤ n, ReadPlan R v m (fourth q f) from all n le_rfl
  intro m sm
  induction m with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ m ih =>
    have prev := ih (by omega)
    intro i hi j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact prev i lt j hj
    unfold fourth at hj
    split at hj
    next big =>
      rcases Finset.mem_insert.mp hj with rfl | mem
      · obtain ⟨eq,early,_⟩ := plan.2 i sm big
        have base := fourth_bases plan sign
        have old := ordered_prefix refl sym step (n := i)
          (fun t ht => fourth_plan plan t (by omega))
          (fun t ht => base t (by omega)) prev i le_rfl
        have pick : ∀ x ∈ [v (f i).a,v (f i).b,v (f i).c], ∃ t ∈ q i, v t = x := by
          simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
          exact ⟨⟨(f i).a,by simp [eq,Brace.tips],rfl⟩,⟨(f i).b,by simp [eq,Brace.tips],rfl⟩,
            ⟨(f i).c,by simp [eq,Brace.tips],rfl⟩⟩
        have lt (k) (hk : k ∈ q i) := Finset.mem_range.mp ((plan.1 i sm).1 hk)
        apply step3 _ _ _ _ _ (sign i sm big).2
        · intro x hx y hy
          obtain ⟨a,ha,rfl⟩ := pick _ hx
          obtain ⟨b,hb,rfl⟩ := pick _ hy
          exact old a (lt _ ha) b (lt _ hb)
        · intro x hx
          obtain ⟨a,ha,rfl⟩ := pick _ hx
          exact read i sm a ha
        intro x hx
        obtain ⟨a,ha,rfl⟩ := pick _ hx
        exact old _ early a (lt _ ha)
      exact read i sm j mem
    exact read i sm j hj

theorem by_signed_order (refl : ∀ x, R x x) (sym : ∀ x y, R x y → R y x)
    (step : Rule R B) (step3 : Rule3 R S) (lists : Lists v n) (plan : Plan3 n q f)
    (sign : Compare B S v n f) (read : ReadPlan R v n q) : ∀ i j, R i j :=
  by_order refl sym step lists (fourth_plan plan) (fourth_bases plan sign)
    (fourth_read refl sym step step3 plan sign read)

def comparisonSites (n : ℕ) := Finset.Ico 4 n

theorem signed_count (plan : Plan3 n q f) (size : 4 ≤ n) :
    (selected n q).card = 3*n-6 ∧ (comparisonSites n).card = n-4 := by
  refine ⟨?_,by simp [comparisonSites]⟩
  have dis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => (q i).image (fun j => (i,j))) := by
    intro i _ j _ diff
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,eq⟩ := Finset.mem_image.mp hb
    exact diff (Prod.mk.inj eq).1.symm
  rw [selected,Finset.card_biUnion dis]
  trans ∑ i ∈ Finset.range n, min i 3
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    exact (plan.1 i (Finset.mem_range.mp hi)).2
  clear dis plan
  induction n, size using Nat.le_induction with
  | base => decide
  | succ n le ih =>
    rw [Finset.sum_range_succ,ih,min_eq_right (show 3 ≤ n by omega)]
    omega

assert_kernel_only fourth_plan
assert_kernel_only fourth_bases
assert_kernel_only fourth_read
assert_kernel_only by_signed_order
assert_kernel_only signed_count
end TetraStereo.Combinatorics.UniversalStereo.Path.Reach
