import TetraStereo.Combinatorics.UniversalMolClarStripMeeting

/-! # The cost paid on an optimal orbit

Disjointness of moved sites makes the outgoing charges disjoint.
Each is positive by conservation and the strict estimate for a
missed orbit. Their sum exhausts the optimum.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K] {E : I → I → Prop} {P : Perm I}
  {q : K → Perm I} {a : Chart E} {B : Finset Point} {S : K → Finset (Face B)}
  {m : Edge E → ℕ} {i : K}

def rate (m : Edge E → ℕ) (p : Edge E → Prop) (e : Edge E) : ℤ := if p e then m e else 0

def fare (m : Edge E → ℕ) (p : Edge E → Prop) := ∑ e, rate m p e

omit [Fintype I] in
theorem rate_nonneg (m : Edge E → ℕ) (p : Edge E → Prop) (e) : 0 ≤ rate m p e := by
  unfold rate;split <;> omega

theorem fare_balance (D : Net (Edge E) (Face B)) (bal : Balanced D m) (U : Finset (Face B)) :
    fare m (Out D U) = fare m (Into D U) := by
  apply sub_eq_zero.mp
  rw [fare,fare,← sum_sub_distrib,← bal (mark U)]
  apply sum_congr rfl
  intro e _
  by_cases s : D.s e ∈ U <;> by_cases t : D.t e ∈ U <;>
    simp [rate,Out,Into,drop,mark,s,t]

theorem unique_charge {p : Edge E → Prop} (one : fare m p = 1) :
    ∃ e, p e ∧ ∀ x, rate m p x = if x = e then 1 else 0 := by
  obtain ⟨e,h,g⟩ := unit_mass _ (rate_nonneg m p) one
  refine ⟨e,?_,fun x => ?_⟩
  · by_contra n
    simp [rate,n] at h
  · split
    · next y => rwa [y]
    · next y => exact by_contra fun n => y (g x n)

variable (W : Family a P q S)
include W

omit [Fintype I] [Fintype K] in
theorem Family.one_charge (e : Edge E) (U : Finset K) {k : K}
    (hk : Out (net a B) (S k) e) (mem : k ∈ U) :
    ∑ j ∈ U, rate m (Out (net a B) (S j)) e = m e := by
  rw [sum_eq_single_of_mem k mem]
  · exact if_pos hk
  intro j _ ne
  exact if_neg fun g =>
    (((W.reg k).leaves e).mp hk).1 (W.sw.sep j k ne _ (((W.reg j).leaves e).mp g).1)

omit [Fintype I] in
theorem Family.charge_bound (e : Edge E) :
    ∑ j, rate m (Out (net a B) (S j)) e ≤ (m e : ℤ) * price P e := by
  by_cases h : ∃ k, Out (net a B) (S k) e
  · obtain ⟨k,hk⟩ := h
    rw [W.one_charge e univ hk (mem_univ k),price,if_pos (((W.reg k).leaves _).mp hk).2,mul_one]
  push Not at h
  simp only [rate,if_false,h,sum_const_zero]
  exact mul_nonneg (Int.natCast_nonneg _) (nonneg _ _)

variable (G : Solid a B) (M : Optimal a B P K m)
include G M

theorem Family.paid :
    (∀ i, fare m (Out (net a B) (S i)) = 1) ∧
    (∀ e : Edge E, ∑ j, rate m (Out (net a B) (S j)) e = (m e : ℤ) * price P e) := by
  let D := net a B
  let p (i) := Out D (S i)
  have lo (i : K) : 1 ≤ fare m (p i) := by
    obtain ⟨e,g,h⟩ := (W.meets G M i).positive M.bal
    have k : p i e := by
      change mark (S i) (D.t e) < mark (S i) (D.s e) at h
      unfold p Out mark at *
      split_ifs at h <;> first | omega | tauto
    calc
      _ ≤ rate m (p i) e := by rw [rate,if_pos k];omega
      _ ≤ fare m (p i) := single_le_sum (fun e _ => rate_nonneg m _ e) (mem_univ _)
  have hi : ∑ i, fare m (p i) ≤ mass m (price P) := by
    unfold fare
    rw [sum_comm]
    exact sum_le_sum fun e _ => W.charge_bound e
  have eq : ∑ i, fare m (p i) = mass m (price P) :=
    le_antisymm hi (by
      rw [M.cost]
      simpa using sum_le_sum (s := univ) (fun i _ => lo i))
  constructor
  · have z : ∑ i, (fare m (p i) - 1) = 0 := by rw [sum_sub_distrib,eq,M.cost];simp
    exact fun i => sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (lo j))).mp z i (mem_univ _))
  · have z : ∑ e, ((m e : ℤ) * price P e - ∑ j, rate m (p j) e) = 0 := by
      rw [sum_sub_distrib,sum_comm (f := fun e j => rate m (p j) e)]
      exact sub_eq_zero.mpr eq.symm
    exact fun e => (sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (W.charge_bound j))).mp z e (mem_univ _))).symm

theorem Family.internal_cost (i : K) :
    (∑ e, if PairIn (net a B) (S i) e then (m e : ℤ) * price P e else 0) ≤
      (children a S i).card := by
  let D := net a B
  calc
    _ ≤ ∑ e, ∑ j ∈ children a S i, rate m (Out D (S j)) e := by
      apply sum_le_sum
      intro e _
      split
      · next h =>
        rw [← (W.paid G M).2 e]
        apply le_of_eq; symm
        apply sum_subset (subset_univ _)
        intro j _ n
        by_contra ne
        have u : Out D (S j) e := by_contra fun t => ne (if_neg t)
        have neq : j ≠ i := by rintro rfl; exact u.2 h.2
        exact n (child.mpr ⟨neq,e,.inl h.1,by simp [mark,u.1,u.2,D]⟩)
      · exact sum_nonneg fun _ _ => rate_nonneg ..
    _ = _ := by
      rw [sum_comm]
      change ∑ j ∈ children a S i, fare m (Out (net a B) (S j)) = _
      simp [(W.paid G M).1]

assert_kernel_only Family.paid
assert_kernel_only Family.internal_cost
end
end TetraStereo.Clar.Hex.Strip
