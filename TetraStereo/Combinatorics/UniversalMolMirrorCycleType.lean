import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.BigOperators.Ring.Finset
import TetraStereo.KernelOnly

/-!
# A short return trace determines the permutation of the sheets

A cycle of length d newly fixes all d of its points at power k exactly
when d divides k. Subtracting contributions of shorter cycles therefore
recovers the multiplicities in increasing order. Above half the size
there can be at most one further cycle, whose length is the unspent
support. On seven sheets the second and third powers alone suffice.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
open Equiv Equiv.Perm

private def gain (k : ℕ) (s : Multiset ℕ) : ℕ :=
  ∑ d ∈ Finset.range (k+1), if d ∣ k then d * s.count d else 0

private theorem gain_add (k : ℕ) (s t : Multiset ℕ) :
    gain k (s+t) = gain k s + gain k t := by
  unfold gain
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases h : d ∣ k <;> simp [h,Multiset.count_add,mul_add]

private theorem gain_single {k : ℕ} (hk : 0 < k) (n : ℕ) :
    gain k {n} = if n ∣ k then n else 0 := by
  unfold gain
  rw [Finset.sum_eq_single n]
  · simp
  · intro d _ ne
    simp [ne]
  intro hn
  have h : ¬ n ∣ k := fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hk h)))
  simp [h]

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem power_support (p : Perm I) {k : ℕ} (hk : 0 < k) :
    (p^k).support.card + gain k p.cycleType = p.support.card := by
  induction p using cycle_induction_on with
  | base_one => simp [gain]
  | base_cycles p hp =>
    rw [hp.cycleType,gain_single hk,← hp.orderOf]
    by_cases h : orderOf p ∣ k
    · simp [h,orderOf_dvd_iff_pow_eq_one.mp h]
    rw [hp.support_pow_eq_iff.mpr h,if_neg h,add_zero,hp.orderOf]
  | induction_disjoint p q hd _ hp hq =>
    rw [hd.commute.mul_pow,(hd.pow_disjoint_pow k k).card_support_mul,hd.card_support_mul,
      hd.cycleType_mul,gain_add]
    omega

private theorem fixed_support (p : Perm I) :
    (∑ i : I, if p i = i then (1 : ℕ) else 0) + p.support.card = Fintype.card I := by
  have h : (Finset.univ.filter fun i => p i = i) = p.supportᶜ := by
    ext i
    simp
  rw [Finset.sum_boole,Nat.cast_id,h,Finset.card_compl]
  exact Nat.sub_add_cancel (Finset.card_le_univ _)

private theorem large_tail {n : ℕ} (s : Multiset ℕ) (hs : s.sum ≤ n)
    (big : ∀ d ∈ s, ¬ d ≤ n/2) :
    s = if s.sum = 0 then 0 else {s.sum} := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s _ =>
    have ha := big a (by simp)
    induction s using Multiset.induction_on with
    | empty =>
      have ne : a ≠ 0 := by omega
      simp [ne]
    | cons b t _ =>
      have hb := big b (by simp)
      rw [Multiset.sum_cons,Multiset.sum_cons] at hs
      omega

private theorem recover_type (p q : Perm I)
    (sup : p.support.card = q.support.card)
    (h : ∀ k : ℕ, 0 < k → k ≤ Fintype.card I / 2 →
      (p^k).support.card = (q^k).support.card) : p.cycleType = q.cycleType := by
  let short := fun d : ℕ => d ≤ Fintype.card I / 2
  letI : DecidablePred short := fun d => inferInstanceAs (Decidable (d ≤ Fintype.card I / 2))
  have small : ∀ k, short k → p.cycleType.count k = q.cycleType.count k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro sk
      by_cases hk : k = 0
      · subst k
        have no (r : Perm I) : 0 ∉ r.cycleType := fun t => by
          have := two_le_of_mem_cycleType t
          omega
        rw [Multiset.count_eq_zero_of_notMem (no p),Multiset.count_eq_zero_of_notMem (no q)]
      have pos := Nat.pos_of_ne_zero hk
      have ep := power_support p pos
      rw [h k pos sk,sup] at ep
      have eq := Nat.add_left_cancel (ep.trans (power_support q pos).symm)
      unfold gain at eq
      rw [Finset.sum_range_succ,Finset.sum_range_succ,if_pos (dvd_refl k),
        if_pos (dvd_refl k)] at eq
      have pre : (∑ d ∈ Finset.range k, if d ∣ k then d * p.cycleType.count d else 0) =
          ∑ d ∈ Finset.range k, if d ∣ k then d * q.cycleType.count d else 0 := by
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have lt := Finset.mem_range.mp hd
        rw [ih d lt (le_trans lt.le sk)]
      rw [pre] at eq
      exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
  have sm : p.cycleType.filter short = q.cycleType.filter short := by
    apply Multiset.ext.mpr
    intro d
    rw [Multiset.count_filter,Multiset.count_filter]
    split
    · exact small d ‹_›
    rfl
  let tail := fun r : Perm I => r.cycleType.filter fun d => ¬ short d
  have part (r : Perm I) : r.cycleType.filter short + tail r = r.cycleType :=
    Multiset.filter_add_not _ _
  have total (r : Perm I) : (r.cycleType.filter short).sum + (tail r).sum = r.support.card := by
    rw [← Multiset.sum_add,part,sum_cycleType]
  have last (r : Perm I) : tail r = if (tail r).sum = 0 then 0 else {(tail r).sum} := by
    refine large_tail (n := Fintype.card I) _ ?_ (fun d hd => (Multiset.mem_filter.mp hd).2)
    exact (Nat.le_add_left _ _).trans ((total r).le.trans (Finset.card_le_univ _))
  have ep := total p
  rw [sup,sm] at ep
  have eq := Nat.add_left_cancel (ep.trans (total q).symm)
  rw [← part p,← part q,sm,last p,last q,eq]

theorem conjugate_of_half (p q : Perm I)
    (h : ∀ k : ℕ, 0 < k → k ≤ Fintype.card I / 2 →
      (∑ i : I, if (p^k) i = i then (1 : ℕ) else 0) =
        ∑ i : I, if (q^k) i = i then (1 : ℕ) else 0) :
    ∃ u : Perm I, ∀ i, u (p i) = q (u i) := by
  have same (k : ℕ) (hk : 0 < k) (sk : k ≤ Fintype.card I / 2) :
      (p^k).support.card = (q^k).support.card := by
    have ep := fixed_support (p^k)
    rw [h k hk sk] at ep
    exact Nat.add_left_cancel (ep.trans (fixed_support (q^k)).symm)
  have sup : p.support.card = q.support.card := by
    by_cases h1 : 1 ≤ Fintype.card I / 2
    · simpa using same 1 (by decide) h1
    have trivial (r : Perm I) : r = 1 := by
      have small : Fintype.card I ≤ 1 := by omega
      letI : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp small
      exact Subsingleton.elim _ _
    rw [trivial p,trivial q]
  obtain ⟨u,e⟩ := isConj_iff.mp (isConj_of_cycleType_eq (recover_type p q sup same))
  exact ⟨u,fun i => DFunLike.congr_fun (mul_inv_eq_iff_eq_mul.mp e) i⟩

theorem conjugate (p q : Perm (Fin 7))
    (h : ∀ k : ℕ, (∑ i : Fin 7, if (p^k) i = i then (1 : ℕ) else 0) =
      ∑ i : Fin 7, if (q^k) i = i then (1 : ℕ) else 0) :
    ∃ u : Perm (Fin 7), ∀ i, u (p i) = q (u i) :=
  conjugate_of_half p q (fun k _ _ => h k)

/-- On seven sheets the first return count is redundant. A discrepancy
at power one would need both six points on two-cycles and six other
points on three-cycles, in a single permutation. -/
theorem conjugate_two_three (p q : Perm (Fin 7))
    (h : ∀ k : ℕ, k = 2 ∨ k = 3 →
      (∑ i : Fin 7, if (p^k) i = i then (1 : ℕ) else 0) =
        ∑ i : Fin 7, if (q^k) i = i then (1 : ℕ) else 0) :
    ∃ u : Perm (Fin 7), ∀ i, u (p i) = q (u i) := by
  have counts (r : Perm (Fin 7)) :
      (r^2).support.card + 2 * r.cycleType.count 2 = r.support.card ∧
      (r^3).support.card + 3 * r.cycleType.count 3 = r.support.card ∧
      2 * r.cycleType.count 2 + 3 * r.cycleType.count 3 ≤ 7 := by
    have one : 1 ∉ r.cycleType := fun e => by
      have := two_le_of_mem_cycleType e
      omega
    have e2 := power_support r (by decide : 0 < 2)
    have e3 := power_support r (by decide : 0 < 3)
    have e6 := power_support r (by decide : 0 < 6)
    have bound := Finset.card_le_univ r.support
    norm_num [gain,Finset.sum_range_succ,one] at e2 e3 e6 bound
    exact ⟨e2,e3,by omega⟩
  obtain ⟨p2,p3,ph⟩ := counts p
  obtain ⟨q2,q3,qh⟩ := counts q
  have same (k : ℕ) (hk : k = 2 ∨ k = 3) :
      (p^k).support.card = (q^k).support.card := by
    have ep := fixed_support (p^k)
    rw [h k hk] at ep
    exact Nat.add_left_cancel (ep.trans (fixed_support (q^k)).symm)
  have t2 := same 2 (.inl rfl)
  have t3 := same 3 (.inr rfl)
  have sup : p.support.card = q.support.card := by omega
  apply conjugate_of_half
  intro k hk sk
  rw [Fintype.card_fin] at sk
  by_cases e : k = 1
  · subst k
    rw [pow_one,pow_one]
    have ep := fixed_support p
    rw [sup] at ep
    exact Nat.add_right_cancel (ep.trans (fixed_support q).symm)
  exact h k (by omega)

assert_kernel_only conjugate_two_three
assert_kernel_only conjugate_of_half
assert_kernel_only conjugate

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
