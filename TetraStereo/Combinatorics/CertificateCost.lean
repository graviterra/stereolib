import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Archimedean
import TetraStereo.Combinatorics.AdaptiveOrbit

/-! # When can adaptation save expected sensor cost?

Assume some finite fixed list determines the target. Every local certificate
can be realized as the path of an exact tree at its reference state. If the
certificate fails globally, make its sensors cheap and all others expensive.
An exact tree first tests the certificate and pays for a cheapest fixed list
only when the readings differ. Under any full-support distribution on finite
states, this yields a strict saving over every fixed list. The converse
follows from global sufficiency of every realized path.
-/

namespace TetraStereo.Combinatorics.CertificateCost

open AdaptiveOrbit

variable {A I Z : Type*} {Y : I → Type*} {O : (i : I) → A → Y i} {T : A → Z}

/-- A finite schedule suffices on every state. -/
def Sufficient (O : (i : I) → A → Y i) (T : A → Z) (s : List I) : Prop :=
  Determines O T {i | i ∈ s}

/-- Ask s, output T x on a match, and ask L after any mismatch. -/
private theorem test_tree (x : A) (s L : List I) (full : Sufficient O T L) :
    ∃ D : Tree Y Z, ∀ y,
      ((∀ i ∈ s, O i x = O i y) ∧ run O y D = T x ∧ path O y D = s) ∨
      (¬(∀ i ∈ s, O i x = O i y) ∧ run O y D = T y ∧ path O y D = s ++ L) := by
  classical
  haveI : Nonempty A := ⟨x⟩
  induction s with
  | nil => exact ⟨.leaf (T x), fun _ => Or.inl ⟨by simp, rfl, rfl⟩⟩
  | cons i s ih =>
    obtain ⟨D, test⟩ := ih
    have det : Determines O T {j | j ∈ s ++ L} := by
      intro a b same
      exact full a b (fun j hj => same j (List.mem_append.mpr (Or.inr hj)))
    obtain ⟨F, correct, fixed⟩ := fixed_tree (s ++ L) det
    refine ⟨.ask i (fun a => if O i x = a then D else F), ?_⟩
    intro y
    by_cases eq : O i x = O i y
    · simpa [run, path, eq] using test y
    · simp [run, path, eq, correct, fixed]

/-- Every local certificate occurs as the exact reference path, including
its order and repetitions. All other paths ask at most the appended fallback. -/
theorem certificate_tree (x : A) (s L : List I)
    (cert : DeterminesAt O T {i | i ∈ s} x) (full : Sufficient O T L) :
    ∃ D : Tree Y Z, (∀ y, run O y D = T y) ∧ path O x D = s ∧
      ∀ y, path O y D = s ∨ path O y D = s ++ L := by
  obtain ⟨D, test⟩ := test_tree x s L full
  refine ⟨D, ?_, ?_, ?_⟩
  · intro y
    rcases test y with ⟨same, out, _⟩ | ⟨_, out, _⟩
    · exact out.trans (cert y same)
    · exact out
  · rcases test x with ⟨_, _, h⟩ | ⟨ne, _, _⟩
    · exact h
    · exact (ne (fun _ _ => rfl)).elim
  · intro y
    exact (test y).imp (fun h => h.2.2) (fun h => h.2.2)

/-- Global sufficiency of all paths is equivalent to global sufficiency of
all local certificates, with no group structure or distribution required. -/
theorem paths_iff_certificates (available : ∃ L, Sufficient O T L) :
    (∀ D : Tree Y Z, (∀ y, run O y D = T y) → ∀ x, Sufficient O T (path O x D)) ↔
    ∀ (x : A) (s : List I), DeterminesAt O T {i | i ∈ s} x → Sufficient O T s := by
  constructor
  · intro paths x s cert
    obtain ⟨L, full⟩ := available
    obtain ⟨D, correct, atX, _⟩ := certificate_tree x s L cert full
    rw [← atX]
    exact paths D correct x
  · intro certs D correct x
    apply certs x
    intro y same
    rw [← correct x, ← correct y]
    exact (path_stable D x y same).2

/-- Charge each query separately. -/
def cost (c : I → ℕ) : List I → ℕ
  | [] => 0
  | i :: s => c i + cost c s

private theorem cost_append (c : I → ℕ) (s L : List I) :
    cost c (s ++ L) = cost c s + cost c L := by
  induction s with
  | nil => simp [cost]
  | cons i s ih => simp [cost, ih, add_assoc]

private theorem cost_member (c : I → ℕ) {i : I} {L : List I} (hi : i ∈ L) :
    c i ≤ cost c L := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    rw [cost]
    rcases List.mem_cons.mp hi with rfl | mem
    · omega
    · exact (ih mem).trans (Nat.le_add_left _ _)

private theorem unit_cost (c : I → ℕ) (s : List I) (unit : ∀ i ∈ s, c i = 1) :
    cost c s = s.length := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [cost, unit i List.mem_cons_self, ih (fun j hj => unit j (List.mem_cons_of_mem i hj))]
    exact Nat.add_comm _ _

/-- Natural costs attain a minimum even for an infinite menu of sensors. -/
theorem cheapest (c : I → ℕ) (available : ∃ L, Sufficient O T L) :
    ∃ L, Sufficient O T L ∧ ∀ s, Sufficient O T s → cost c L ≤ cost c s := by
  classical
  obtain ⟨s, hs⟩ := available
  have ex : ∃ n, ∃ L, Sufficient O T L ∧ cost c L = n := ⟨_, s, hs, rfl⟩
  obtain ⟨L, full, eq⟩ := Nat.find_spec ex
  refine ⟨L, full, fun u hu => ?_⟩
  rw [eq]
  exact Nat.find_min' ex ⟨u, hu, rfl⟩

variable [Fintype A]

noncomputable def expected (O : (i : I) → A → Y i) (p : A → ℝ) (c : I → ℕ)
    (D : Tree Y Z) : ℝ :=
  ∑ y, p y * (cost c (path O y D) : ℝ)

/-- A bound using only the probability of the reference state. Other
matching states can only improve the bound. -/
theorem expected_bound (p : A → ℝ) (pos : ∀ y, 0 < p y) (total : ∑ y, p y = 1)
    (c : I → ℕ) (D : Tree Y Z) (x : A) (s L : List I)
    (atX : path O x D = s) (paths : ∀ y, path O y D = s ∨ path O y D = s ++ L) :
    expected O p c D ≤ (cost c s : ℝ) + cost c L - p x * cost c L := by
  classical
  calc
    _ ≤ ∑ y, (p y * ((cost c s : ℝ) + cost c L) -
        if y = x then p x * (cost c L : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro y _
      by_cases eq : y = x
      · subst y
        rw [atX, if_pos rfl, mul_add, add_sub_cancel_right]
      · rw [if_neg eq, sub_zero]
        apply mul_le_mul_of_nonneg_left _ (pos y).le
        rw [← Nat.cast_add]
        apply Nat.cast_le.mpr
        rcases paths y with h | h
        · rw [h]
          exact Nat.le_add_right _ _
        · rw [h, cost_append]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, total, one_mul]
      simp

/-- Some positive integer pricing and one exact adaptive tree beat every
globally sufficient fixed list in expected cost. -/
def Advantage (O : (i : I) → A → Y i) (T : A → Z) (p : A → ℝ) : Prop :=
  ∃ c : I → ℕ, (∀ i, 0 < c i) ∧ ∃ D : Tree Y Z, (∀ y, run O y D = T y) ∧
    ∀ L, Sufficient O T L → expected O p c D < (cost c L : ℝ)

/-- Price the certificate at one per query and every outside sensor at M,
where M times the reference probability exceeds the certificate length. -/
theorem advantage_of_certificate (available : ∃ L, Sufficient O T L)
    (p : A → ℝ) (pos : ∀ y, 0 < p y) (total : ∑ y, p y = 1) (x : A) (s : List I)
    (cert : DeterminesAt O T {i | i ∈ s} x) (fails : ¬Sufficient O T s) :
    Advantage O T p := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_gt ((s.length : ℝ) / p x)
  have large : (s.length : ℝ) < p x * M := by
    rw [mul_comm]
    exact (div_lt_iff₀ (pos x)).mp hM
  have mpos : 0 < M := by
    by_contra h
    have zero : M = 0 := by omega
    rw [zero, Nat.cast_zero, mul_zero] at large
    exact (Nat.cast_nonneg _).not_gt large
  let c : I → ℕ := fun i => if i ∈ s then 1 else M
  have cheap := unit_cost c s (fun i hi => if_pos hi)
  obtain ⟨L, full, minimal⟩ := cheapest c available
  have expensive : M ≤ cost c L := by
    by_contra low
    apply fails
    intro a b same
    apply full a b
    intro i hi
    apply same i
    change i ∈ s
    by_contra outside
    have le := cost_member c (show i ∈ L from hi)
    rw [show c i = M from if_neg outside] at le
    exact low le
  obtain ⟨D, correct, atX, paths⟩ := certificate_tree x s L cert full
  refine ⟨c, ?_, D, correct, ?_⟩
  · intro i
    dsimp [c]
    split <;> omega
  · intro u hu
    have save : (cost c s : ℝ) < p x * cost c L := by
      rw [cheap]
      exact large.trans_le (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr expensive) (pos x).le)
    refine (expected_bound p pos total c D x s L atX paths).trans_lt ?_
    refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (minimal u hu))
    rw [sub_lt_iff_lt_add, add_comm (cost c L : ℝ)]
    exact add_lt_add_left save _

/-- For any full-support probability on finite states, a strict expected-cost
advantage for some positive integer prices is equivalent to the existence
of a local certificate that does not determine the target globally. -/
theorem advantage_iff (available : ∃ L, Sufficient O T L)
    (p : A → ℝ) (pos : ∀ y, 0 < p y) (total : ∑ y, p y = 1) :
    Advantage O T p ↔
      ∃ (x : A) (s : List I), DeterminesAt O T {i | i ∈ s} x ∧ ¬Sufficient O T s := by
  constructor
  · rintro ⟨c, _, D, correct, better⟩
    by_contra fail
    have paths := (paths_iff_certificates available).mpr
      (fun x s cert => by_contra fun h => fail ⟨x, s, cert, h⟩) D correct
    obtain ⟨L, full, minimal⟩ := cheapest c available
    apply (better L full).not_ge
    calc
      (cost c L : ℝ) = ∑ y, p y * (cost c L : ℝ) := by
        rw [← Finset.sum_mul, total, one_mul]
      _ ≤ expected O p c D := by
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (minimal _ (paths y))) (pos y).le
  · rintro ⟨x, s, cert, fails⟩
    exact advantage_of_certificate available p pos total x s cert fails

assert_kernel_only TetraStereo.Combinatorics.CertificateCost.certificate_tree
assert_kernel_only TetraStereo.Combinatorics.CertificateCost.paths_iff_certificates
assert_kernel_only TetraStereo.Combinatorics.CertificateCost.cheapest
assert_kernel_only TetraStereo.Combinatorics.CertificateCost.expected_bound
assert_kernel_only TetraStereo.Combinatorics.CertificateCost.advantage_of_certificate
assert_kernel_only TetraStereo.Combinatorics.CertificateCost.advantage_iff

end TetraStereo.Combinatorics.CertificateCost
