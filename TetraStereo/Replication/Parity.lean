import TetraStereo.Replication.Contact
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Powerset

/-!
# A finite-budget Helly bound for additive probes

Every leaf in a minimal premise can be assigned a nonempty subset
of the probes, of cardinality at most the budget. No two receive
the same subset. We use contact words of minimum cost so that at
least one of their multiplicities must be odd.
-/
noncomputable section
namespace Replication.FiniteBudget
open Finset

variable {I J : Type*} [Fintype J] {N : ℕ}

def cost (c : J → ℕ) := ∑ j, c j

def Word (J : Type*) [Fintype J] (N : ℕ) :=
  { c : J → ℕ // 0 < cost c ∧ cost c ≤ N }

instance wordFintype : Fintype (Word J N) := by
  classical
  let f : Word J N → (J → Fin (N+1)) := fun w j =>
    ⟨w.val j, Nat.lt_succ_of_le ((single_le_sum (f := w.val)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans w.property.2)⟩
  refine Fintype.ofInjective f ?_
  intro w u he
  apply Subtype.ext
  funext j
  exact congrArg Fin.val (congrFun he j)

def total (v : J → ℝ) (c : J → ℕ) : ℝ := ∑ j, (c j : ℝ) * v j

def avg (v : I → J → ℝ) (i : I) (w : Word J N) :=
  total (v i) w.val / (cost w.val : ℝ)

def oddSet (c : J → ℕ) : Finset J := univ.filter fun j => c j % 2 = 1

lemma oddSet_card (c : J → ℕ) : (oddSet c).card ≤ cost c := by
  have le : ∑ _j ∈ oddSet c, (1 : ℕ) ≤ ∑ j ∈ oddSet c, c j := by
    refine sum_le_sum fun j hj => ?_
    have := (mem_filter.mp hj).2
    omega
  rw [sum_const, smul_eq_mul, mul_one] at le
  exact le.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))

lemma double_cost {c a b : J → ℕ} (eq : ∀ j, c j + c j = a j + b j) :
    cost c + cost c = cost a + cost b := by
  unfold cost
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => eq j

lemma double_total (v : J → ℝ) {c a b : J → ℕ} (eq : ∀ j, c j + c j = a j + b j) :
    total v c + total v c = total v a + total v b := by
  unfold total
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add, eq]

lemma pos_cost (w : Word J N) : (0 : ℝ) < cost w.val := Nat.cast_pos.mpr w.property.1

lemma midpoint_exists {u w : Word J N} (eq : oddSet u.val = oddSet w.val) :
    ∃ z : Word J N, ∀ j, z.val j + z.val j = u.val j + w.val j := by
  let c : J → ℕ := fun j => (u.val j + w.val j) / 2
  have twice (j : J) : c j + c j = u.val j + w.val j := by
    have h : j ∈ oddSet u.val ↔ j ∈ oddSet w.val := by rw [eq]
    simp only [oddSet, mem_filter, mem_univ, true_and] at h
    dsimp [c]
    omega
  have hc := double_cost twice
  have hu := u.property
  have hw := w.property
  exact ⟨⟨c, by omega⟩, twice⟩

lemma midpoint_win {u w z : Word J N} {v : I → J → ℝ} {i : I} {b : ℝ}
    (eq : ∀ j, z.val j + z.val j = u.val j + w.val j)
    (left : b ≤ avg v i u) (right : b < avg v i w) :
    b < avg v i z := by
  have a := (le_div_iff₀ (pos_cost u)).mp left
  have d := (lt_div_iff₀ (pos_cost w)).mp right
  have h := add_lt_add_of_le_of_lt a d
  rw [← mul_add, ← Nat.cast_add, ← double_cost eq, Nat.cast_add, mul_add,
    ← double_total (v i) eq] at h
  apply (lt_div_iff₀ (pos_cost z)).mpr
  exact lt_of_not_ge fun hn => h.not_ge (add_le_add hn hn)

lemma halve {w : Word J N} (he : oddSet w.val = ∅) :
    ∃ z : Word J N, cost z.val < cost w.val ∧
      ∀ v : I → J → ℝ, ∀ i, avg v i z = avg v i w := by
  let c : J → ℕ := fun j => w.val j / 2
  have twice (j : J) : c j + c j = w.val j + (0 : ℕ) := by
    have h : j ∉ oddSet w.val := by simp [he]
    simp only [oddSet, mem_filter, mem_univ, true_and] at h
    dsimp [c]
    omega
  have hc := double_cost (b := fun _ => 0) twice
  have hz : cost (fun _ : J => 0) = 0 := by simp [cost]
  rw [hz, Nat.add_zero] at hc
  have h := w.property
  let z : Word J N := ⟨c, by omega⟩
  refine ⟨z, show cost c < cost w.val by omega, ?_⟩
  intro v i
  have ht := double_total (v i) (b := fun _ => 0) twice
  have zero : total (v i) (fun _ => 0) = 0 := by simp [total]
  rw [zero, add_zero] at ht
  apply (div_eq_div_iff (pos_cost z).ne' (pos_cost w).ne').mpr
  change total (v i) c * (cost w.val : ℝ) = total (v i) w.val * (cost c : ℝ)
  rw [← hc, ← ht, Nat.cast_add, mul_add, add_mul]

variable {v : I → J → ℝ} {b : I → ℝ}

lemma odd_contact {i : I} (h : ∃ w : Word J N, Contact (avg v) b i w) :
    ∃ w : Word J N, Contact (avg v) b i w ∧ oddSet w.val ≠ ∅ := by
  classical
  let S := (univ : Finset (Word J N)).filter fun w => Contact (avg v) b i w
  obtain ⟨u, hu⟩ := h
  obtain ⟨w, hw, best⟩ := exists_min_image S (fun z => cost z.val)
    ⟨u, mem_filter.mpr ⟨mem_univ u, hu⟩⟩
  obtain ⟨eq, gt⟩ := (mem_filter.mp hw).2
  refine ⟨w, ⟨eq, gt⟩, ?_⟩
  intro even
  obtain ⟨z, lt, same⟩ := halve (I := I) even
  have ok : Contact (avg v) b i z :=
    ⟨(same v i).trans eq, fun j hj => (gt j hj).trans_eq (same v j).symm⟩
  exact lt.not_ge (best z (mem_filter.mpr ⟨mem_univ _, ok⟩))

lemma contact_le {i j : I} {w : Word J N} (h : Contact (avg v) b i w) : b j ≤ avg v j w := by
  by_cases hj : j = i
  · subst j
    exact h.1.symm.le
  · exact (h.2 j hj).le

/-- Each indispensable rival receives a different nonempty set of odd counts,
of size at most the budget. -/
theorem parity_injection [Fintype I] (h : Minimal (avg (N := N) v)) :
    ∃ f : I → Finset J, Function.Injective f ∧ ∀ i, f i ≠ ∅ ∧ (f i).card ≤ N := by
  classical
  obtain ⟨b, _, no, havew⟩ := contacts h
  choose w hw ne using fun i => odd_contact (havew i)
  refine ⟨fun i => oddSet (w i).val, ?_, fun i =>
    ⟨ne i, (oddSet_card _).trans (w i).property.2⟩⟩
  intro i j eq
  by_contra ij
  obtain ⟨z, hz⟩ := midpoint_exists (u := w i) (w := w j) eq
  apply no z
  intro k
  by_cases kj : k = j
  · subst k
    exact midpoint_win (u := w j) (w := w i)
      (fun t => (hz t).trans (Nat.add_comm _ _)) (contact_le (hw j)) ((hw i).2 j (Ne.symm ij))
  · exact midpoint_win hz (contact_le (hw i)) ((hw j).2 k kj)

theorem finite_helly [Fintype I] (h : Minimal (avg (N := N) v)) :
    Fintype.card I ≤ 2 ^ Fintype.card J - 1 := by
  classical
  obtain ⟨f, inj, size⟩ := parity_injection h
  let U := (univ : Finset J).powerset
  have emp : (∅ : Finset J) ∈ U := mem_powerset.mpr (empty_subset _)
  have sub : univ.image f ⊆ U.erase ∅ := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    exact mem_erase.mpr ⟨(size i).1, mem_powerset.mpr (subset_univ _)⟩
  have c := card_le_card sub
  rw [card_image_of_injective _ inj, card_univ, card_erase_of_mem emp,
    show U.card = 2 ^ Fintype.card J by simp [U]] at c
  exact c

/-- Budget-sensitive count, with j+1 running from one to min(N,d). -/
theorem budget_helly [Fintype I] (h : Minimal (avg (N := N) v)) :
    Fintype.card I ≤ ∑ j ∈ range (min N (Fintype.card J)), Nat.choose (Fintype.card J) (j+1) := by
  classical
  obtain ⟨f, inj, size⟩ := parity_injection h
  let U (j : ℕ) := (univ : Finset J).powersetCard (j+1)
  let A := range (min N (Fintype.card J))
  have sub : univ.image f ⊆ A.biUnion U := by
    intro s hs
    obtain ⟨i, _, rfl⟩ := mem_image.mp hs
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr (size i).1)
    have le := (size i).2
    have lim := card_le_univ (f i)
    refine mem_biUnion.mpr ⟨(f i).card - 1, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨subset_univ _, by omega⟩⟩
  have c := (card_le_card sub).trans card_biUnion_le
  rw [card_image_of_injective _ inj, card_univ] at c
  simpa only [U, A, card_powersetCard, card_univ] using c

/-- Direct form in terms of additive totals. The hypotheses say that
all the rivals together hide the root and each deletion exposes it. -/
theorem premise_bound [Fintype I] (root : J → ℝ) (s : I → J → ℝ) (n : ℕ)
    (blocked : ∀ w : Word J n, ∃ i, total root w.val ≤ total (s i) w.val)
    (deletion : ∀ i, ∃ w : Word J n, ∀ j, j ≠ i → total (s j) w.val < total root w.val) :
    Fintype.card I ≤ ∑ k ∈ range (min n (Fintype.card J)), Nat.choose (Fintype.card J) (k+1) ∧
    Fintype.card I ≤ 2 ^ Fintype.card J - 1 := by
  let g : I → J → ℝ := fun i j => root j - s i j
  have sign (i : I) (w : Word J n) :
      0 < avg g i w ↔ total (s i) w.val < total root w.val := by
    rw [avg, lt_div_iff₀ (pos_cost w), zero_mul]
    unfold total
    simp only [g, mul_sub, sum_sub_distrib, sub_pos]
  have h : Minimal (avg (N := n) g) := by
    constructor
    · intro w win
      obtain ⟨i, weak⟩ := blocked w
      exact weak.not_gt ((sign i w).mp (win i))
    · intro i
      obtain ⟨w, win⟩ := deletion i
      exact ⟨w, fun j ne => (sign j w).mpr (win j ne)⟩
  exact ⟨budget_helly h, finite_helly h⟩

#print axioms budget_helly
#print axioms premise_bound
#print axioms parity_injection
#print axioms finite_helly

end Replication.FiniteBudget
