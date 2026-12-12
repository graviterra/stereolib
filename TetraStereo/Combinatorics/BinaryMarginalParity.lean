import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Dynamics.PeriodicPts.Defs
import TetraStereo.KernelOnly

/-! # The ambiguity left by all one-coordinate deletions of a binary table

A cell is the set of channels having value one. Each table counts sites having
that cell. Deleting channel `i` adds the counts of the two cells extending
the same reading of the remaining channels. The difference of two tables
with identical deletion marginals is determined by their all-zero cell.

The second part treats full cyclic channels. A shift class for each of two
orientations yields a four-channel obstruction via generalized CRT; four are
necessary already on a twelve-site ring.
-/

namespace TetraStereo.Combinatorics.BinaryMarginalParity

variable {ι : Type*} [DecidableEq ι]

/-- Equality of every cell count after deleting any one channel. -/
def SameDeletionMarginals (A B : Finset ι → ℕ) : Prop :=
  ∀ (s : Finset ι) (i : ι), i ∉ s → A s + A (insert i s) = B s + B (insert i s)

/-- At arbitrary finite width the entire integer ambiguity is a scalar times the
parity character. Its scalar is exactly the difference in the all-zero cell. -/
theorem sameDeletionMarginals_iff_parity (A B : Finset ι → ℕ) :
    SameDeletionMarginals A B ↔ ∀ s : Finset ι,
      (A s : ℤ) - B s = (-1 : ℤ) ^ s.card * ((A ∅ : ℤ) - B ∅) := by
  constructor
  · intro h s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have edge := h s i hi
      simp only [Finset.card_insert_of_notMem hi, pow_succ, mul_neg_one, neg_mul]
      omega
  · intro h s i hi
    have before := h s
    have after := h (insert i s)
    simp only [Finset.card_insert_of_notMem hi, pow_succ, mul_neg_one, neg_mul] at after
    omega

private theorem differ_in_every_cell {A B : Finset ι → ℕ}
    (h : SameDeletionMarginals A B) (different : A ≠ B) (s : Finset ι) : A s ≠ B s := by
  have allCells := (sameDeletionMarginals_iff_parity A B).mp h
  have base : (A ∅ : ℤ) - B ∅ ≠ 0 := by
    intro equal
    apply different
    funext t
    have cell := allCells t
    rw [equal, mul_zero] at cell
    omega
  have nz := mul_ne_zero (pow_ne_zero s.card (show (-1 : ℤ) ≠ 0 by decide)) base
  rw [← allCells s] at nz
  omega

/-- Pair every cell with the cell obtained by toggling one specified bit.
Thus each distinct table has at least one observation per pair, on any
nonempty subcube through the all-zero reading. -/
theorem both_masses_ge_half_cube {A B : Finset ι → ℕ}
    (h : SameDeletionMarginals A B) (different : A ≠ B) (s : Finset ι) (i : ι) (hi : i ∉ s) :
    2 ^ s.card ≤ ∑ t ∈ (insert i s).powerset, A t ∧
    2 ^ s.card ≤ ∑ t ∈ (insert i s).powerset, B t := by
  have pairs : ∀ t ∈ s.powerset, 1 ≤ A t + A (insert i t) ∧ 1 ≤ B t + B (insert i t) := by
    intro t ht
    have edge := h t i (fun hit => hi (Finset.mem_powerset.mp ht hit))
    have ne := differ_in_every_cell h different t
    omega
  rw [Finset.sum_powerset_insert hi, Finset.sum_powerset_insert hi,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have count : (∑ _t ∈ s.powerset, (1 : ℕ)) = 2 ^ s.card := by simp
  rw [← count]
  exact ⟨Finset.sum_le_sum (fun t ht => (pairs t ht).1),
    Finset.sum_le_sum (fun t ht => (pairs t ht).2)⟩

/-- In three channels the deletion marginals are precisely the three two-way
tables. Any discrepancy requires at least four sites in each full table. -/
theorem three_channels_need_four_sites {A B : Finset (Fin 3) → ℕ}
    (h : SameDeletionMarginals A B) (different : A ≠ B) :
    4 ≤ ∑ t ∈ (Finset.univ : Finset (Fin 3)).powerset, A t ∧
    4 ≤ ∑ t ∈ (Finset.univ : Finset (Fin 3)).powerset, B t := by
  let s : Finset (Fin 3) := Finset.univ.erase 0
  have hi : (0 : Fin 3) ∉ s := Finset.notMem_erase _ _
  have sz : s.card = 2 := by decide
  have full : insert (0 : Fin 3) s = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  simpa only [sz, full] using both_masses_ge_half_cube h different s 0 hi

end TetraStereo.Combinatorics.BinaryMarginalParity

assert_kernel_only TetraStereo.Combinatorics.BinaryMarginalParity.sameDeletionMarginals_iff_parity
assert_kernel_only TetraStereo.Combinatorics.BinaryMarginalParity.both_masses_ge_half_cube
assert_kernel_only TetraStereo.Combinatorics.BinaryMarginalParity.three_channels_need_four_sites

namespace TetraStereo.Combinatorics.CyclicRegistration

variable {ι : Type*} [DecidableEq ι]

private theorem gcd_distrib_lcm {k a b : ℕ} (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    k.gcd (a.lcm b) = (k.gcd a).lcm (k.gcd b) := by
  have left (x : ℕ) : k.gcd x ≠ 0 := fun h => hk (Nat.gcd_eq_zero_iff.mp h).1
  apply Nat.eq_of_factorization_eq' (left _) (Nat.lcm_ne_zero (left _) (left _))
  rw [Nat.factorization_gcd hk (Nat.lcm_ne_zero ha hb), Nat.factorization_lcm ha hb,
    Nat.factorization_lcm (left _) (left _), Nat.factorization_gcd hk ha,
    Nat.factorization_gcd hk hb]
  ext p
  exact inf_sup_left (k.factorization p) (a.factorization p) (b.factorization p)

private theorem modEq_gcd_lcm (s : Finset ι) (m : ι → ℕ) (hm : ∀ i, m i ≠ 0)
    {k x y : ℕ} (hk : k ≠ 0)
    (h : ∀ i ∈ s, x ≡ y [MOD k.gcd (m i)]) : x ≡ y [MOD k.gcd (s.lcm m)] := by
  induction s using Finset.induction_on with
  | empty => simpa using (Nat.modEq_one : x ≡ y [MOD 1])
  | @insert i s _ ih =>
    rw [Finset.lcm_insert, lcm_eq_nat_lcm,
      gcd_distrib_lcm hk (hm i) (Finset.lcm_ne_zero_iff.mpr (fun j _ => hm j))]
    exact Nat.mod_lcm (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Generalized CRT for any finite number of positive, possibly noncoprime
periods. Pairwise consistency modulo the gcd suffices for a common shift. -/
theorem common_shift_iff_pairwise (s : Finset ι) (m r : ι → ℕ) (hm : ∀ i, m i ≠ 0) :
    (∃ t : ℕ, ∀ i ∈ s, t ≡ r i [MOD m i]) ↔
      ∀ i ∈ s, ∀ j ∈ s, r i ≡ r j [MOD (m i).gcd (m j)] := by
  constructor
  · rintro ⟨t, ht⟩ i hi j hj
    exact ((ht i hi).of_dvd (Nat.gcd_dvd_left _ _)).symm.trans
      ((ht j hj).of_dvd (Nat.gcd_dvd_right _ _))
  · intro pairs
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert i s _ ih =>
      have old {j : ι} (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
      obtain ⟨t, ht⟩ := ih (fun j hj k hk => pairs j (old hj) k (old hk))
      have ready : r i ≡ t [MOD (m i).gcd (s.lcm m)] :=
        modEq_gcd_lcm s m hm (hm i) (fun j hj =>
          (pairs i (Finset.mem_insert_self _ _) j (old hj)).trans
            ((ht j hj).of_dvd (Nat.gcd_dvd_right _ _)).symm)
      obtain ⟨w, wi, ws⟩ := Nat.chineseRemainder' ready
      refine ⟨w, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact wi
      · exact (ws.of_dvd (Finset.dvd_lcm hj)).trans (ht j hj)

/-- In each orientation a channel either admits no shift or admits one residue
class. This predicate requires one orientation and one shift for every channel. -/
def Registers (enabled : Bool → ι → Prop) (period residue : Bool → ι → ℕ)
    (s : Finset ι) : Prop :=
  ∃ (o : Bool) (t : ℕ), ∀ i ∈ s, enabled o i ∧ t ≡ residue o i [MOD period o i]

/-- A failed registration across the two orientations has an inconsistent
subfamily of at most four channels. A cyclic position modulo a ring size is
obtained by reducing the common shift whenever all periods divide that size. -/
theorem four_channels_witness_failure (s : Finset ι) (enabled : Bool → ι → Prop)
    (period residue : Bool → ι → ℕ) (positive : ∀ o i, period o i ≠ 0)
    (fails : ¬ Registers enabled period residue s) :
    ∃ u ⊆ s, u.card ≤ 4 ∧ ¬ Registers enabled period residue u := by
  classical
  have small (o : Bool) : ∃ u ⊆ s, u.card ≤ 2 ∧
      ¬ ∃ t : ℕ, ∀ i ∈ u, enabled o i ∧ t ≡ residue o i [MOD period o i] := by
    by_cases allOn : ∀ i ∈ s, enabled o i
    · have noShift : ¬ ∃ t : ℕ, ∀ i ∈ s, t ≡ residue o i [MOD period o i] := by
        rintro ⟨t, ht⟩
        exact fails ⟨o, t, fun i hi => ⟨allOn i hi, ht i hi⟩⟩
      have bad := mt (common_shift_iff_pairwise s (period o) (residue o) (positive o)).mpr noShift
      push_neg at bad
      obtain ⟨i, hi, j, hj, bad⟩ := bad
      refine ⟨{i,j}, Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj), ?_, ?_⟩
      · rcases (Finset.card_pair_eq_one_or_two (a := i) (b := j)) with h | h <;> omega
      · rintro ⟨t, ht⟩
        apply bad
        exact ((ht i (by simp)).2.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans
          ((ht j (by simp)).2.of_dvd (Nat.gcd_dvd_right _ _))
    · push_neg at allOn
      obtain ⟨i, hi, off⟩ := allOn
      refine ⟨{i}, by simpa, by simp, ?_⟩
      rintro ⟨t, ht⟩
      exact off (ht i (by simp)).1
  obtain ⟨u, hu, cu, noU⟩ := small false
  obtain ⟨v, hv, cv, noV⟩ := small true
  refine ⟨u ∪ v, Finset.union_subset hu hv, (Finset.card_union_le _ _).trans (by omega), ?_⟩
  rintro ⟨o, t, ht⟩
  cases o with
  | false => exact noU ⟨t, fun i hi => ht i (Finset.mem_union_left _ hi)⟩
  | true => exact noV ⟨t, fun i hi => ht i (Finset.mem_union_right _ hi)⟩

/-- A common bounded rotation, after choosing a single orientation. The state
may itself be an entire labelled word. -/
def RegistersByRotation {X : Type*} (n : ℕ) (rotate : X → X)
    (source : Bool → ι → X) (target : ι → X) (s : Finset ι) : Prop :=
  ∃ (o : Bool) (t : ℕ), t < n ∧ ∀ i ∈ s, rotate^[t] (source o i) = target i

/-- For complete channels on a ring of any positive size, an inconsistent
registration across rotations and the two supplied orientations already fails on
at most four channels. The only law on the rotation is that n steps return
each source channel to its start. -/
theorem four_channels_witness_rotation_failure {X : Type*} (s : Finset ι) {n : ℕ}
    (hn : 0 < n) (rotate : X → X) (source : Bool → ι → X) (target : ι → X)
    (periodic : ∀ o i, Function.IsPeriodicPt rotate n (source o i))
    (fails : ¬ RegistersByRotation n rotate source target s) :
    ∃ u ⊆ s, u.card ≤ 4 ∧ ¬ RegistersByRotation n rotate source target u := by
  classical
  let enabled (o : Bool) (i : ι) := ∃ t : ℕ, rotate^[t] (source o i) = target i
  let period (o : Bool) (i : ι) := Function.minimalPeriod rotate (source o i)
  let residue (o : Bool) (i : ι) := if h : enabled o i then h.choose else 0
  have positive (o : Bool) (i : ι) : 0 < period o i := (periodic o i).minimalPeriod_pos hn
  have single (o : Bool) (i : ι) (t : ℕ) :
      rotate^[t] (source o i) = target i ↔
      enabled o i ∧ t ≡ residue o i [MOD period o i] := by
    by_cases e : enabled o i
    · have hit : rotate^[residue o i] (source o i) = target i := by
        simpa only [residue, dif_pos e] using e.choose_spec
      rw [← hit, and_iff_right e]
      change _ ↔ t % period o i = residue o i % period o i
      rw [← Function.iterate_mod_minimalPeriod_eq (f := rotate) (x := source o i) (n := t),
        ← Function.iterate_mod_minimalPeriod_eq (f := rotate) (x := source o i) (n := residue o i)]
      exact Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
        (Nat.mod_lt _ (positive o i)) (Nat.mod_lt _ (positive o i))
    · exact ⟨fun ht => (e ⟨t, ht⟩).elim, fun h => (e h.1).elim⟩
  have equivalent (u : Finset ι) :
      RegistersByRotation n rotate source target u ↔ Registers enabled period residue u := by
    constructor
    · rintro ⟨o, t, _, ht⟩
      exact ⟨o, t, fun i hi => (single o i t).mp (ht i hi)⟩
    · rintro ⟨o, t, ht⟩
      refine ⟨o, t % n, Nat.mod_lt _ hn, fun i hi => ?_⟩
      exact ((periodic o i).iterate_mod_apply t).trans ((single o i t).mpr (ht i hi))
  obtain ⟨u, hu, card, bad⟩ := four_channels_witness_failure s enabled period residue
    (fun o i => (positive o i).ne') (mt (equivalent s).mpr fails)
  exact ⟨u, hu, card, mt (equivalent u).mp bad⟩

/-- Four circular binary readings on twelve positions. The target changes
the residue of channel 1 from one to minus one modulo three. -/
def twelveSiteMark (target : Bool) (channel : Fin 4) (x : Fin 12) : Bool :=
  let period := if channel.val < 2 then 3 else 4
  let residue := if channel.val = 1 then (if target then 2 else 1)
    else if channel.val = 3 then 1 else 0
  decide (x.val % period = residue)

/-- Translate, or reflect and translate, one complete marked channel. -/
def twelveSiteMatch (reflect : Bool) (t : Fin 12) (channel : Fin 4) : Bool :=
  decide (∀ x : Fin 12,
    twelveSiteMark false channel x =
      twelveSiteMark true channel (if reflect then t - x else t + x))

/-- All three-channel projections register; no orientation and shift registers
all four. All 24 dihedral maps are tested by Lean kernel reduction. -/
theorem twelve_sites_need_four_channels :
    (∀ (o : Bool) (t : Fin 12), ∃ i : Fin 4, twelveSiteMatch o t i = false) ∧
      (∀ omitted : Fin 4, ∃ (o : Bool) (t : Fin 12),
        ∀ i : Fin 4, i ≠ omitted → twelveSiteMatch o t i = true) := by
  decide

end TetraStereo.Combinatorics.CyclicRegistration

assert_kernel_only TetraStereo.Combinatorics.CyclicRegistration.common_shift_iff_pairwise
assert_kernel_only TetraStereo.Combinatorics.CyclicRegistration.four_channels_witness_failure
assert_kernel_only TetraStereo.Combinatorics.CyclicRegistration.four_channels_witness_rotation_failure
assert_kernel_only TetraStereo.Combinatorics.CyclicRegistration.twelve_sites_need_four_channels
