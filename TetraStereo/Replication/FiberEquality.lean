import TetraStereo.Replication.FiberPrefix

/-!
# Which directions can attain the sharp prefix loss?

Normalize the direction to total cost N+1. A strictly positive extremal
loss requires an integer vector with at least one coordinate equal to one.
Every such direction occurs. Costs need not be uniform.
-/

noncomputable section
namespace Replication.Fiber
open Finset

variable {I J : Type*} [Fintype J]

private lemma tight {a b y z : J → ℝ} {B : ℝ} (hd : deficit y z ≤ B)
    (ha : value a z + B ≤ value a y) (hb : value b y ≤ value b z)
    (h : ∀ j, b j ≤ a j ∧ a j ≤ b j + 1) :
    ∀ j, (a j - b j) * (y j - z j) = max (y j - z j) 0 := by
  have row (j : J) : (a j - b j) * (y j - z j) ≤ max (y j - z j) 0 := by
    rcases h j with ⟨h1, h2⟩
    rcases le_total (y j - z j) 0 with he|he
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) he).trans (le_max_right _ _)
    · exact (mul_le_of_le_one_left he (by linarith)).trans (le_max_left _ _)
  have eq : ∑ j, (a j - b j) * (y j - z j) = deficit y z := by
    refine le_antisymm (sum_le_sum fun j _ => row j) ?_
    simp only [sub_mul, mul_sub, sum_sub_distrib]
    unfold value at ha hb
    linarith
  exact fun j => (sum_eq_sum_iff_of_le (fun k _ => row k)).mp eq j (mem_univ j)

private lemma positive {a y z : J → ℝ} {B : ℝ} (hB : 0 < B) (ha : 0 ≤ a)
    (h : value a z + B ≤ value a y) : ∃ k, 0 < y k - z k := by
  by_contra! bad
  have hl : value a y ≤ value a z :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sub_nonpos.mp (bad j)) (ha j)
  linarith

/-- Any catalogue attaining the worst loss at a direction forces a
specific arithmetic condition on that direction. -/
theorem necessary {f : I → J → ℝ} {y a : J → ℝ} {t : J → ℕ} {N : ℕ} {B : ℝ}
    (ht : ∀ j, 0 < t j) (ha : 0 ≤ a) (total : ∑ j, (t j : ℝ) * a j = N + 1)
    (hidden : Hidden f y t N) (hB : 0 < B)
    (bound : ∀ i, deficit y (f i) ≤ B) (hit : ∀ i, value a (f i) + B ≤ value a y) :
    ∃ x : J → ℕ, a = (fun j => (x j : ℝ)) ∧ ∃ j, x j = 1 := by
  let x : J → ℕ := fun j => ⌊a j⌋₊
  have integral (j : J) : (x j : ℝ) = a j := by
    by_contra hj
    have hx : ∑ k, (t k : ℝ) * (x k : ℝ) < ∑ k, (t k : ℝ) * a k :=
      sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (Nat.floor_le (ha k))
        (Nat.cast_nonneg _)) ⟨j, mem_univ j, mul_lt_mul_of_pos_left
          (lt_of_le_of_ne (Nat.floor_le (ha j)) hj) (Nat.cast_pos.mpr (ht j))⟩
    rw [total] at hx
    obtain ⟨i, hi⟩ := hidden x (Nat.le_of_lt_succ (by exact_mod_cast hx))
    obtain ⟨k, hk⟩ := positive hB ha (hit i)
    have eq := tight (bound i) (hit i) hi (fun l =>
      ⟨Nat.floor_le (ha l), (Nat.lt_floor_add_one (a l)).le⟩) k
    rw [max_eq_left hk.le] at eq
    exact (mul_lt_of_lt_one_left hk (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (a k)))).ne eq
  refine ⟨x, funext fun j => (integral j).symm, ?_⟩
  let b : J → ℕ := fun j => x j - 1
  have hpos : ∃ j, 0 < x j := by
    by_contra! bad
    have hz (j) : a j = 0 := by rw [← integral, Nat.eq_zero_of_le_zero (bad j), Nat.cast_zero]
    simp [hz] at total
    linarith [Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨l, hl⟩ := hpos
  have hcost : ∑ j, t j * b j < ∑ j, t j * x j :=
    sum_lt_sum (fun _ _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      ⟨l, mem_univ l, Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hl Nat.one_pos) (ht l)⟩
  have hcost' : ∑ j, t j * x j = N + 1 := by
    simp_rw [← integral] at total
    exact_mod_cast total
  rw [hcost'] at hcost
  obtain ⟨i, hi⟩ := hidden b (Nat.le_of_lt_succ hcost)
  have eq := tight (bound i) (hit i) hi (fun j => by
    rw [← integral]; unfold b; exact_mod_cast (show x j - 1 ≤ x j ∧ x j ≤ x j - 1 + 1 by omega))
  obtain ⟨k, hk⟩ := positive hB ha (hit i)
  have nonneg (j : J) : 0 ≤ (b j : ℝ) * (y j - f i j) := by
    by_cases hj : x j = 0
    · simp [b, hj]
    have one : a j - (b j : ℝ) = 1 := by
      rw [← integral]; unfold b; rw [Nat.cast_sub (by omega : 1 ≤ x j)]; simp
    have he := eq j
    rw [one, one_mul] at he
    exact mul_nonneg (Nat.cast_nonneg _) (he.symm ▸ le_max_right _ _)
  refine ⟨k, ?_⟩
  have hk' : 0 < x k := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    have he := eq k
    rw [← integral, max_eq_left hk.le] at he
    simp [b, hz] at he
    linarith
  by_contra hk1
  have hp : 0 < ∑ j, (b j : ℝ) * (y j - f i j) :=
    sum_pos' (fun j _ => nonneg j)
      ⟨k, mem_univ k, mul_pos (Nat.cast_pos.mpr (show 0 < b k by unfold b; omega)) hk⟩
  simp only [mul_sub, sum_sub_distrib] at hp
  exact (not_lt_of_ge hi) (sub_pos.mp hp)

/-- Every occupied coordinate requires a distinct rival attaining its
entire positive deficit at that coordinate. -/
theorem required_rivals {f : I → J → ℝ} {y : J → ℝ} {x t : J → ℕ}
    {N : ℕ} {B : ℝ} (ht : ∀ j, 0 < t j) (total : ∑ j, t j * x j = N + 1)
    (hidden : Hidden f y t N) (hB : 0 < B)
    (bound : ∀ i, deficit y (f i) ≤ B)
    (hit : ∀ i, value (fun j => x j) (f i) + B ≤ value (fun j => x j) y) :
    ∃ g : {j // 0 < x j} → I, Function.Injective g ∧
      ∀ j, y j.val - f (g j) j.val = B ∧ ∀ l, l ≠ j.val → y l ≤ f (g j) l := by
  classical
  have point (j : {j // 0 < x j}) :
      ∃ i, y j.val - f i j.val = B ∧ ∀ l, l ≠ j.val → y l ≤ f i l := by
    let b := fun k => if k = j.val then x k - 1 else x k
    have bcost : ∑ k, t k * b k < ∑ k, t k * x k := by
      apply sum_lt_sum
      · intro k _
        apply Nat.mul_le_mul_left
        unfold b
        split <;> omega
      · refine ⟨j.val, mem_univ _, Nat.mul_lt_mul_of_pos_left ?_ (ht _)⟩
        simp only [b, if_true]
        exact Nat.sub_lt j.property Nat.one_pos
    rw [total] at bcost
    obtain ⟨i, hi⟩ := hidden b (Nat.le_of_lt_succ bcost)
    have delta (k) : (x k : ℝ) - (b k : ℝ) = if k = j.val then 1 else 0 := by
      by_cases e : k = j.val
      · subst k
        simp [b, Nat.cast_sub (show 1 ≤ x j.val from j.property)]
      · simp [b, e]
    have eq := tight (bound i) (hit i) hi (fun k => by
      have hh := delta k
      split at hh <;> constructor <;> linarith)
    have row : y j.val - f i j.val = B := by
      have sum : ∑ k, ((x k : ℝ) - (b k : ℝ)) * (y k - f i k) =
          y j.val - f i j.val := by simp [delta]
      have hu : y j.val - f i j.val ≤ B := by
        rw [← sum]
        exact (sum_le_sum fun k _ => (eq k).le).trans (bound i)
      simp only [sub_mul, mul_sub, sum_sub_distrib] at sum
      have hi' := hit i
      unfold value at hi hi'
      linarith
    refine ⟨i, row, fun k hk => ?_⟩
    have hh := eq k
    rw [delta, if_neg hk, zero_mul] at hh
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hh.symm)
  choose g hg using point
  refine ⟨g, ?_, hg⟩
  intro j l he
  by_contra hn
  have h := (hg l).2 j.val (fun e => hn (Subtype.ext e))
  rw [← he] at h
  linarith [(hg j).1]

/-- A unit coordinate supplies a common reference. There is one rival
per occupied coordinate and each one has deficit at most one. -/
theorem realize {x t : J → ℕ} {N : ℕ} (total : ∑ j, t j * x j = N + 1)
    (unit : ∃ j, x j = 1) :
    ∃ f : {j // 0 < x j} → J → ℝ, Hidden f 0 t N ∧
      (∀ i, deficit 0 (f i) ≤ 1) ∧
      ∀ i, value (fun j => x j) (f i) + 1 = value (fun j => x j) 0 := by
  classical
  obtain ⟨k, hk⟩ := unit
  let f := fun (i : {j // 0 < x j}) (j : J) =>
    (if j = k then (x i.val : ℝ) - 1 else 0) - (if j = i.val then 1 else 0)
  have eval (i) (b : J → ℕ) : value (fun j => b j) (f i) =
      b k * ((x i.val : ℝ) - 1) - b i.val := by
    simp [f, value, mul_sub, sum_sub_distrib, mul_ite]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro b hb
    by_contra! h
    have wins (i : {j // 0 < x j}) : b k * ((x i.val : ℝ) - 1) < b i.val := by
      have hi := h i
      rw [eval] at hi
      simpa [value, sub_neg] using hi
    have pos : 1 ≤ (b k : ℝ) := by
      have hp := wins ⟨k, by omega⟩
      simp [hk] at hp
      exact_mod_cast (show 1 ≤ b k by omega)
    have lower : ∑ j, t j * x j ≤ ∑ j, t j * b j := by
      apply sum_le_sum
      intro j _
      apply Nat.mul_le_mul_left
      by_cases hj : 0 < x j
      · have hx : 1 ≤ (x j : ℝ) := by exact_mod_cast (show 1 ≤ x j by omega)
        have hw : (x j : ℝ) < b j + 1 := by
          have hw' := wins ⟨j, hj⟩
          dsimp only at hw'
          linarith [mul_le_mul_of_nonneg_right pos (sub_nonneg.mpr hx)]
        exact Nat.le_of_lt_succ (by exact_mod_cast hw)
      · omega
    omega
  · intro i
    have hxi : 1 ≤ (x i.val : ℝ) := by exact_mod_cast (show 1 ≤ x i.val from i.property)
    calc
      _ ≤ ∑ j, if j = i.val then (1 : ℝ) else 0 := by
        apply sum_le_sum
        intro j _
        simp only [f, Pi.zero_apply]
        split_ifs <;> apply max_le <;> linarith
      _ = 1 := by simp
  · intro i
    rw [eval]
    simp [value, hk]

/-- A fixed instance has at most one extremal direction once the
cost has been normalized. -/
theorem unique_direction {f : I → J → ℝ} {y : J → ℝ} {t : J → ℕ} {N : ℕ} {B : ℝ}
    (ht : ∀ j, 0 < t j) (hidden : Hidden f y t N) (hB : 0 < B)
    (bound : ∀ i, deficit y (f i) ≤ B) :
    {a : J → ℝ | 0 ≤ a ∧ (∑ j, (t j : ℝ) * a j) = N + 1 ∧
      ∀ i, value a (f i) + B ≤ value a y}.Subsingleton := by
  let P := fun a : J → ℝ => 0 ≤ a ∧ (∑ j, (t j : ℝ) * a j) = N + 1 ∧
    ∀ i, value a (f i) + B ≤ value a y
  have ord (a b : J → ℝ) (ha : P a) (hb : P b) (k : J) : b k ≤ a k := by
    by_contra! less
    let s := 1 / (1 + (b k - a k))
    have hp : 0 < 1 + (b k - a k) := by linarith
    have hs : 0 < s := div_pos one_pos hp
    have hmul : s * (1 + (b k - a k)) = 1 := div_mul_cancel₀ _ hp.ne'
    have hs' : 0 ≤ 1 - s := by
      unfold s
      exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by linarith))
    let c := fun j => (1 - s) * a j + s * b j
    have mix (z : J → ℝ) : value c z =
        (1 - s) * value a z + s * value b z := by
      simp [c, value, add_mul, mul_assoc, sum_add_distrib, mul_sum]
    have hc : P c := by
      refine ⟨fun j => add_nonneg (mul_nonneg hs' (ha.1 j)) (mul_nonneg hs.le (hb.1 j)),
        ?_, fun i => ?_⟩
      · unfold c
        simp only [mul_add, sum_add_distrib]
        simp_rw [mul_left_comm (↑(t _)) (1-s) _, mul_left_comm (↑(t _)) s _,
          ← mul_sum, ha.2.1, hb.2.1]
        ring
      · rw [mix, mix]
        linarith [mul_le_mul_of_nonneg_left (ha.2.2 i) hs',
          mul_le_mul_of_nonneg_left (hb.2.2 i) hs.le]
    obtain ⟨x, hx, _⟩ := necessary ht ha.1 ha.2.1 hidden hB bound ha.2.2
    obtain ⟨z, hz, _⟩ := necessary ht hc.1 hc.2.1 hidden hB bound hc.2.2
    have lo : a k < c k := by
      unfold c
      linarith [mul_pos hs (sub_pos.mpr less)]
    have hi : c k < a k + 1 := by
      unfold c
      linarith
    rw [hz, hx] at lo hi
    dsimp only at lo hi
    have lo' : x k < z k := by exact_mod_cast lo
    have hi' : z k < x k + 1 := by exact_mod_cast hi
    omega
  intro a ha b hb
  exact funext fun k => le_antisymm (ord b a hb ha k) (ord a b ha hb k)

/-- The bound in the normalization used for the equality classification. -/
theorem gap_bound [Fintype I] [Nonempty I] {f : I → J → ℝ}
    {y a : J → ℝ} {t : J → ℕ} {N : ℕ} {B : ℝ}
    (ht : ∀ j, 0 < t j) (ha : 0 ≤ a) (total : ∑ j, (t j : ℝ) * a j = N + 1)
    (hidden : Hidden f y t N) (bound : ∀ i, deficit y (f i) ≤ B) :
    value a y - height f a ≤ B := by
  obtain ⟨b, hb, hround⟩ := round_cost ht ha total
  obtain ⟨i, hi⟩ := hidden b hb
  linarith [residual hround hi, value_le f a i, bound i]

/-- Exact inverse theorem for given real directions and integer test costs.
The witness table in this equivalence uses the test set as its label set.
The smaller construction in 'realize' needs only its occupied coordinates. -/
theorem classification {a : J → ℝ} {t : J → ℕ} {N : ℕ}
    (ht : ∀ j, 0 < t j) (ha : 0 ≤ a) (total : ∑ j, (t j : ℝ) * a j = N + 1) :
    (∃ f : J → J → ℝ, Hidden f 0 t N ∧ (∀ i, deficit 0 (f i) ≤ 1) ∧
      ∀ i, value a (f i) + 1 = value a 0) ↔
      ∃ x : J → ℕ, a = (fun j => (x j : ℝ)) ∧ ∃ j, x j = 1 := by
  classical
  constructor
  · rintro ⟨f, h, hd, he⟩
    exact necessary ht ha total h one_pos hd (fun i => (he i).le)
  · rintro ⟨x, rfl, k, hk⟩
    dsimp only at total
    have sumx : ∑ j, t j * x j = N + 1 := by exact_mod_cast total
    obtain ⟨f, hidden, bound, eq⟩ := realize sumx ⟨k, hk⟩
    let index : J → {j // 0 < x j} := fun j =>
      if h : 0 < x j then ⟨j, h⟩ else ⟨k, by omega⟩
    refine ⟨fun j => f (index j), ?_, fun j => bound _, fun j => eq _⟩
    intro b hb
    obtain ⟨i, hi⟩ := hidden b hb
    refine ⟨i.val, ?_⟩
    have e : index i.val = i := by simp [index, i.property]
    dsimp only
    rw [e]
    exact hi

#print axioms necessary
#print axioms required_rivals
#print axioms realize
#print axioms unique_direction
#print axioms gap_bound
#print axioms classification
end Replication.Fiber
