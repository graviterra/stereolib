import TetraStereo.Combinatorics.UniversalPathReachSharp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Sparse local readings from a connected order

Site i requests min(i,4) earlier readings. At most six of the readings
build the initial clique. Thereafter only the four new links need to
be supplied. The six readings among those four witnesses are already
consequences of the preceding steps. A connected prefix guarantees a
choice within four graph steps. Usability of the selected quadruples
is a separate geometric condition.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Reach

variable {I : Type} {E R : I → I → Prop} {B : I → I → I → I → Prop}
  {v : ℕ → I} {n : ℕ} {q : ℕ → Finset ℕ}

def Plan (n : ℕ) (q : ℕ → Finset ℕ) :=
  ∀ i : ℕ, i < n → q i ⊆ Finset.range i ∧ (q i).card = min i 4

def ReadPlan (R : I → I → Prop) (v : ℕ → I) (n : ℕ) (q : ℕ → Finset ℕ) :=
  ∀ i, i < n → ∀ j ∈ q i, R (v i) (v j)

def PlanBases (B : I → I → I → I → Prop) (v : ℕ → I) (n : ℕ) (q : ℕ → Finset ℕ) :=
  ∀ i, i < n → 4 ≤ i →
    ∃ a ∈ q i, ∃ b ∈ q i, ∃ c ∈ q i, ∃ d ∈ q i, B (v a) (v b) (v c) (v d)

def Lists (v : ℕ → I) (n : ℕ) := ∀ x : I, ∃ i < n, v i = x

def Prefix (E : I → I → Prop) (v : ℕ → I) (n : ℕ) :=
  ∀ i, i < n → 0 < i → ∃ j < i, E (v i) (v j)

def Unique (v : ℕ → I) (n : ℕ) := ∀ i j, i < n → j < n → v i = v j → i = j

theorem ordered_prefix (refl : ∀ x, R x x) (sym : ∀ x y, R x y → R y x)
    (step : Rule R B) (plan : Plan n q) (bases : PlanBases B v n q) (read : ReadPlan R v n q)
    (m : ℕ) (small : m ≤ n) : ∀ i < m, ∀ j < m, R (v i) (v j) := by
  induction m with
  | zero => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | succ m ih =>
    have old := ih (by omega)
    have next : ∀ j < m, R (v m) (v j) := by
      intro j hj
      obtain ⟨sub,card⟩ := plan m small
      rcases le_total m 4 with few | enough
      · have eq : q m = Finset.range m :=
          Finset.eq_of_subset_of_card_le sub (by rw [card,min_eq_left few,Finset.card_range])
        exact read m small j (by rw [eq]; exact Finset.mem_range.mpr hj)
      obtain ⟨a,ha,b,hb,c,hc,d,hd,ok⟩ := bases m small enough
      have pick : ∀ x ∈ [v a,v b,v c,v d], ∃ k ∈ q m, v k = x := by
        simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
        exact ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,⟨c,hc,rfl⟩,⟨d,hd,rfl⟩⟩
      have early (k) (hk : k ∈ q m) := Finset.mem_range.mp (sub hk)
      apply step _ _ _ _ _ _ ok
      · intro x hx y hy
        obtain ⟨i,hi,rfl⟩ := pick x hx
        obtain ⟨k,hk,rfl⟩ := pick y hy
        exact old i (early i hi) k (early k hk)
      · intro x hx
        obtain ⟨k,hk,rfl⟩ := pick x hx
        exact read m small k hk
      intro x hx
      obtain ⟨k,hk,rfl⟩ := pick x hx
      exact old j hj k (early k hk)
    intro i hi j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a | rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with b | rfl
    · exact old i a j b
    · exact sym _ _ (next i a)
    · exact next j b
    exact refl _

theorem by_order (refl : ∀ x, R x x) (sym : ∀ x y, R x y → R y x)
    (step : Rule R B) (lists : Lists v n) (plan : Plan n q) (bases : PlanBases B v n q)
    (read : ReadPlan R v n q) : ∀ i j, R i j := by
  intro x y
  obtain ⟨i,hi,rfl⟩ := lists x
  obtain ⟨j,hj,rfl⟩ := lists y
  exact ordered_prefix refl sym step plan bases read n le_rfl i hi j hj

/-- Store unordered pairs with the later index first. -/
def selected (n : ℕ) (q : ℕ → Finset ℕ) :=
  (Finset.range n).biUnion fun i => (q i).image (fun j => (i,j))

theorem selected_iff {i j : ℕ} : (i,j) ∈ selected n q ↔ i < n ∧ j ∈ q i := by
  simp [selected]

theorem selected_order (plan : Plan n q) {i j : ℕ} (h : (i,j) ∈ selected n q) :
    j < i ∧ i < n := by
  obtain ⟨hi,hj⟩ := selected_iff.mp h
  exact ⟨Finset.mem_range.mp ((plan i hi).1 hj),hi⟩

theorem selected_count (plan : Plan n q) (size : 4 ≤ n) :
    (selected n q).card = 4*n-10 := by
  have dis : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint
      (fun i => (q i).image (fun j => (i,j))) := by
    intro i _ j _ diff
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,eq⟩ := Finset.mem_image.mp hb
    exact diff (Prod.mk.inj eq).1.symm
  rw [selected,Finset.card_biUnion dis]
  trans ∑ i ∈ Finset.range n, min i 4
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    exact (plan i (Finset.mem_range.mp hi)).2
  clear dis plan
  induction n, size using Nat.le_induction with
  | base => decide
  | succ n le ih =>
    rw [Finset.sum_range_succ,ih,min_eq_right le]
    omega

assert_kernel_only ordered_prefix
assert_kernel_only by_order
assert_kernel_only selected_iff
assert_kernel_only selected_order
assert_kernel_only selected_count
end TetraStereo.Combinatorics.UniversalStereo.Path.Reach
