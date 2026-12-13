import TetraStereo.Combinatorics.ContactXor

/-! # Adjustable odd sums for signed XOR gates

Hold every half-difference fixed. Only sites with zero difference
can change their first signs. The weighted sum realizes every integer
of the required parity within one unit per such site of the weighted
difference sum. Disjoint groups can therefore supply independent signs
for XOR gates whenever each group has strict slack.
-/

namespace TetraStereo.Combinatorics.ContactSlack

open Finset ContactXor

variable {I J : Type*} {F : Finset I} {c d s t : I → ℤ} {h : ℤ}

def zeros (F : Finset I) (d : I → ℤ) := F.filter fun i => d i = 0

def total (F : Finset I) (c s : I → ℤ) := ∑ i ∈ F, c i * s i

def Compatible (F : Finset I) (d s t : I → ℤ) : Prop :=
  ∀ i ∈ F, Sign (s i) ∧ Sign (t i) ∧ D s t i = d i

def Slack (F : Finset I) (c d : I → ℤ) : Prop :=
  (F.card : ℤ) % 2 = 1 ∧ |total F c d| < ((zeros F d).card : ℤ)

private theorem sign_mul {a b : ℤ} (ha : Sign a) (hb : Sign b) : Sign (a*b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> unfold Sign <;> decide

/-- The parity of the sum is independent of the chosen first signs. -/
theorem parity (hc : ∀ i ∈ F, Sign (c i)) (hs : ∀ i ∈ F, Sign (s i)) :
    total F c s % 2 = (F.card : ℤ) % 2 := by
  classical
  unfold total
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    have old := ih (fun j hj => hc j (mem_insert_of_mem hj))
      (fun j hj => hs j (mem_insert_of_mem hj))
    have h := sign_mul (hc i (mem_insert_self _ _)) (hs i (mem_insert_self _ _))
    rw [sum_insert hi,card_insert_of_notMem hi]
    rcases h with h | h <;> omega

private theorem residual_parity (hc : ∀ i ∈ F, Sign (c i))
    (hd : ∀ i ∈ F, d i = 0 ∨ Sign (d i)) (par : h % 2 = (F.card : ℤ) % 2) :
    (h - total F c d) % 2 = ((zeros F d).card : ℤ) % 2 := by
  let A := F.filter fun i => d i ≠ 0
  have subset : A ⊆ F := filter_subset _ _
  have hA := parity (fun i hi => hc i (subset hi)) (s := d)
    (fun i hi => (hd i (subset hi)).resolve_left (mem_filter.mp hi).2)
  have sum : total A c d = total F c d := by
    refine sum_subset subset (fun i hi out => ?_)
    have z : d i = 0 := by_contra (fun ne => out (mem_filter.mpr ⟨hi,ne⟩))
    rw [z,mul_zero]
  have card : (zeros F d).card + A.card = F.card :=
    card_filter_add_card_filter_not (s := F) (fun i => d i = 0)
  omega

private theorem indicator (P : Finset I) [DecidableEq I] (sub : P ⊆ F) (k : ℤ) :
    (∑ i ∈ F, if i ∈ P then k else 0) = P.card * k := by
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sub, sum_const, nsmul_eq_mul]

/-- Each zero site contributes one freely chosen unit after weighting.
Choose the subset contributing +1 and let all remaining zeros give -1. -/
theorem balance (hc : ∀ i ∈ F, Sign (c i))
    (hd : ∀ i ∈ F, d i = 0 ∨ Sign (d i)) (par : h % 2 = (F.card : ℤ) % 2)
    (room : |h - total F c d| ≤ ((zeros F d).card : ℤ)) :
    ∃ s t, Compatible F d s t ∧ total F c s = h := by
  classical
  let Z := zeros F d
  have residual := residual_parity hc hd par
  obtain ⟨lo,hi⟩ := abs_le.mp room
  let k := (((Z.card : ℤ) + (h - total F c d)) / 2).toNat
  have nr : k ≤ Z.card := by unfold k Z; omega
  obtain ⟨P,sub,size⟩ := exists_subset_card_eq (s := Z) nr
  have twice : 2 * (P.card : ℤ) = Z.card + (h - total F c d) := by
    rw [size]
    unfold k Z
    omega
  let s := fun i => if i ∈ P then c i else if i ∈ Z then -c i else d i
  let t := fun i => if i ∈ Z then s i else -d i
  have local_step (i) (hi : i ∈ F) :
      (Sign (s i) ∧ Sign (t i) ∧ D s t i = d i) ∧
      c i * s i = c i * d i + (if i ∈ P then 2 else 0) - (if i ∈ Z then 1 else 0) := by
    by_cases hz : i ∈ Z
    · have z : d i = 0 := (mem_filter.mp hz).2
      by_cases hp : i ∈ P <;> rcases hc i hi with eq | eq <;>
        norm_num [Sign,D,s,t,hp,hz,eq,z]
    · have out : i ∉ P := fun h => hz (sub h)
      have ne : d i ≠ 0 := fun eq => hz (mem_filter.mpr ⟨hi,eq⟩)
      rcases (hd i hi).resolve_left ne with eq | eq <;> norm_num [Sign,D,s,t,out,hz,eq]
  have zsub : Z ⊆ F := filter_subset _ _
  refine ⟨s,t,fun i hi => (local_step i hi).1,?_⟩
  unfold total
  rw [sum_congr rfl (fun i hi => (local_step i hi).2),sum_sub_distrib,sum_add_distrib,
    indicator P (sub.trans zsub),indicator Z zsub]
  unfold total at twice
  omega

/-- Exact range of the auxiliary sum at fixed differences. -/
theorem attainable_iff (hc : ∀ i ∈ F, Sign (c i))
    (hd : ∀ i ∈ F, d i = 0 ∨ Sign (d i)) :
    (∃ s t, Compatible F d s t ∧ total F c s = h) ↔
      h % 2 = (F.card : ℤ) % 2 ∧ |h - total F c d| ≤ ((zeros F d).card : ℤ) := by
  classical
  constructor
  · rintro ⟨s,t,ok,rfl⟩
    refine ⟨parity hc (fun i hi => (ok i hi).1),?_⟩
    let Z := zeros F d
    have each (i) (hi : i ∈ F) :
        |c i * s i - c i * d i| ≤ if i ∈ Z then (1 : ℤ) else 0 := by
      obtain ⟨hs,ht,eq⟩ := ok i hi
      rw [← eq]
      simp only [Z,zeros,mem_filter,hi,true_and,← eq,D]
      rcases hs with hs | hs <;> rcases ht with ht | ht <;>
        rcases hc i hi with ha | ha <;> norm_num [hs,ht,ha]
    have upper := sum_le_sum each
    rw [indicator Z (filter_subset _ _),mul_one] at upper
    unfold total
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans upper
  · exact fun ⟨par,room⟩ => balance hc hd par room

theorem either_sign (hc : ∀ i ∈ F, Sign (c i)) (hd : ∀ i ∈ F, d i = 0 ∨ Sign (d i))
    (slack : Slack F c d) (target : Sign h) :
    ∃ s t, Compatible F d s t ∧ total F c s = h := by
  obtain ⟨odd,room⟩ := slack
  obtain ⟨lo,hi⟩ := abs_lt.mp room
  apply balance hc hd
  · rcases target with rfl | rfl <;> omega
  · rw [abs_le]
    rcases target with rfl | rfl <;> omega

def digit (x : Bool) : ℤ := if x then 1 else 0

def demand (x y : Bool) := digit (x ^^ y) + digit x + digit y - 1

theorem demand_sign : ∀ x y : Bool, Sign (demand x y) := by unfold Sign; decide

/-- Gate soundness also holds when the inputs and auxiliary value
are arbitrary integers of the prescribed parity. -/
theorem gate_parity {g x y z : ℤ} (hg : Sign g) (odd : h % 2 = 1)
    (gate : z = g + h - x - y) : z % 2 = (x + y) % 2 := by
  rcases hg with rfl | rfl <;> omega

/-- A single gate accepts precisely the correct XOR bit. -/
theorem gate_iff (hc : ∀ i ∈ F, Sign (c i)) (hd : ∀ i ∈ F, d i = 0 ∨ Sign (d i))
    (slack : Slack F c d) (x y z : Bool) :
    z = (x ^^ y) ↔ ∃ s t, Compatible F d s t ∧
      digit z = 1 + total F c s - digit x - digit y := by
  constructor
  · rintro rfl
    obtain ⟨s,t,ok,eq⟩ := either_sign hc hd slack (demand_sign x y)
    refine ⟨s,t,ok,?_⟩
    rw [eq,demand]
    omega
  · rintro ⟨s,t,ok,eq⟩
    have h := gate_parity (Or.inl rfl : Sign 1)
      ((parity hc (fun i hi => (ok i hi).1)).trans slack.1) eq
    cases x <;> cases y <;> cases z <;> norm_num [digit] at h <;> rfl

/-- Arbitrary XOR inputs can be served simultaneously on disjoint
groups, with the same physical half-differences throughout. -/
theorem simultaneous (F : J → Finset I)
    (apart : ∀ j k, j ≠ k → Disjoint (F j) (F k))
    (hc : ∀ i, Sign (c i)) (hd : ∀ i, d i = 0 ∨ Sign (d i))
    (slack : ∀ j, Slack (F j) c d) (x y : J → Bool) :
    ∃ s t, (∀ i, Sign (s i) ∧ Sign (t i) ∧ D s t i = d i) ∧
      (∀ j, digit (x j ^^ y j) = 1 + total (F j) c s - digit (x j) - digit (y j)) ∧
      ∀ i, (∀ j, i ∉ F j) → d i ≠ -1 → s i = 1 := by
  classical
  choose a b ok eq using fun j =>
    (gate_iff (fun i _ => hc i) (fun i _ => hd i) (slack j) (x j) (y j) _).mp rfl
  let s := fun i => if h : ∃ j, i ∈ F j then a h.choose i else if d i = -1 then -1 else 1
  let t := fun i => if h : ∃ j, i ∈ F j then b h.choose i else if d i = 1 then -1 else 1
  have same (j) (i) (hi : i ∈ F j) : s i = a j i ∧ t i = b j i := by
    have h : ∃ k, i ∈ F k := ⟨j,hi⟩
    have unique : h.choose = j := by
      by_contra ne
      exact disjoint_left.mp (apart _ _ ne) h.choose_spec hi
    simp [s,t,dif_pos h,unique]
  refine ⟨s,t,fun i => ?_,fun j => ?_,?_⟩
  · by_cases h : ∃ j, i ∈ F j
    · obtain ⟨j,hj⟩ := h
      obtain ⟨hs,ht,he⟩ := ok j i hj
      rw [D] at he ⊢
      rw [(same j i hj).1,(same j i hj).2]
      exact ⟨hs,ht,he⟩
    · rcases hd i with e | e | e <;> norm_num [Sign,D,s,t,dif_neg h,e]
  · have sum : total (F j) c s = total (F j) c (a j) :=
      sum_congr rfl (fun i hi => by rw [(same j i hi).1])
    rw [sum]
    exact eq j

  · intro i hi ne
    have out : ¬ ∃ j, i ∈ F j := fun ⟨j,hj⟩ => hi j hj
    simp [s,dif_neg out,ne]

/-- An unused site whose difference is zero or positive can provide
the common positive anchor without changing any prescribed differences. -/
theorem anchored (F : J → Finset I)
    (apart : ∀ j k, j ≠ k → Disjoint (F j) (F k))
    (hc : ∀ i, Sign (c i)) (hd : ∀ i, d i = 0 ∨ Sign (d i))
    (slack : ∀ j, Slack (F j) c d) (x y : J → Bool)
    (k : I) (free : ∀ j, k ∉ F j) (pos : d k ≠ -1) :
    ∃ s t, (∀ i, Sign (s i) ∧ Sign (t i) ∧ D s t i = d i) ∧
      ∀ j, digit (x j ^^ y j) = s k + total (F j) c s - digit (x j) - digit (y j) := by
  obtain ⟨s,t,ok,eq,hs⟩ := simultaneous F apart hc hd slack x y
  exact ⟨s,t,ok,by rw [hs k free pos]; exact eq⟩

assert_kernel_only TetraStereo.Combinatorics.ContactSlack.parity
assert_kernel_only TetraStereo.Combinatorics.ContactSlack.balance
assert_kernel_only TetraStereo.Combinatorics.ContactSlack.attainable_iff
assert_kernel_only TetraStereo.Combinatorics.ContactSlack.either_sign
assert_kernel_only TetraStereo.Combinatorics.ContactSlack.demand_sign
assert_kernel_only TetraStereo.Combinatorics.ContactSlack.gate_parity
assert_kernel_only TetraStereo.Combinatorics.ContactSlack.gate_iff
assert_kernel_only TetraStereo.Combinatorics.ContactSlack.simultaneous
assert_kernel_only TetraStereo.Combinatorics.ContactSlack.anchored

end TetraStereo.Combinatorics.ContactSlack
