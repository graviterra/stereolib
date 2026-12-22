import TetraStereo.Gaussian.PrimaryCharge

/-!
# Graviterra — one shared budget for arbitrary coprime companions

Apply the image-increment inequality first on the smaller domain, then
on the larger domain. Earlier readouts still supply the final rows of all
later pencils. The two nonnegative excesses therefore cost their maximum,
and the discrepancy of a projected kernel costs no more.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open Polynomial LinearMap Finset
variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {A J : V →ₗ[K] W}

structure Sample (K : Type*) [Field K] where
  p : K[X]
  n : ℕ
  monic : p.Monic
  degree : p.natDegree = n+1

namespace Ranks
variable (R : Ranks A J) {U Z B : Submodule K V}
  (f : ι → Sample K) (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p)

def defect (U : Submodule K V) (a : Sample K) := R.excess U a.p a.n

def projected (U Z : Submodule K V) (a : Sample K) :=
  R.inputs a.n (part A J Z a.p a.n) - R.inputs a.n (part A J U a.p a.n)

def discrepancy (U Z : Submodule K V) (a : Sample K) :=
  R.projected U Z a - ((a.n:ℝ)+1) * (R.generic Z - R.generic U)

theorem discrepancy_eq (U Z : Submodule K V) (a : Sample K) :
    R.discrepancy U Z a = R.defect Z a - R.defect U a := by
  unfold discrepancy projected defect excess
  ring

include pair

theorem accumulate (s : Finset ι) (ok : R.good U) (base : R.good B)
    (le : B ≤ U) (inv : Invariant A J B)
    (earlier : ∀ i ∈ s, Supplies A J B (f i).p (f i).n) :
    ∃ Z ≤ U, R.good Z ∧ Invariant A J Z ∧
      R.u (B.map J) + ∑ i ∈ s, R.defect U (f i) ≤ R.u (Z.map J) ∧
      ∀ r : Sample K, (∀ i ∈ s, IsCoprime (f i).p r.p) →
        Supplies A J B r.p r.n → Supplies A J Z r.p r.n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨B,le,base,inv,by simp,fun _ _ h => h⟩
  | @insert a s ha ih =>
    obtain ⟨Z,leZ,okZ,invZ,cost,more⟩ := ih (fun i hi => earlier i (mem_insert_of_mem hi))
    have sp := more (f a) (fun i hi => pair (by rintro rfl; exact ha hi))
      (earlier a (mem_insert_self ..))
    have e := R.charge ok okZ leZ invZ sp
    refine ⟨Z ⊔ first A J U (f a).p (f a).n, sup_le leZ first_le,
      R.sup okZ (R.read ok _ _), invariant_sup invZ closed, ?_, ?_⟩
    · rw [sum_insert ha,add_comm (R.defect U (f a)),← add_assoc]
      exact (add_le_add_left cost _).trans e
    intro r disjoint supplied
    exact supplies_sup (more r (fun i hi => disjoint i (mem_insert_of_mem hi)) supplied)
      (fun _ hx => coprime_last (f a).monic (f a).degree r.monic r.degree
        (disjoint a (mem_insert_self ..)) hx)

theorem mixed (s t : Finset ι) (dis : Disjoint s t) (ok : R.good U) (okZ : R.good Z)
    (le : U ≤ Z) :
    (∑ i ∈ s, R.defect U (f i)) + (∑ i ∈ t, R.defect Z (f i)) ≤ R.u (Z.map J) := by
  obtain ⟨B,leB,okB,invB,firstCost,more⟩ :=
    R.accumulate f pair s ok R.bot bot_le (by simp [Invariant]) (fun _ _ => supplies_bot)
  rw [Submodule.map_bot,R.zero,zero_add] at firstCost
  have supply (j) (hj : j ∈ t) : Supplies A J B (f j).p (f j).n :=
    more (f j) (fun i hi => pair (by rintro rfl; exact Finset.disjoint_left.mp dis hi hj))
      supplies_bot
  obtain ⟨C,leC,_,_,secondCost,_⟩ :=
    R.accumulate f pair t okZ okB (leB.trans le) invB supply
  exact (add_le_add_left firstCost _).trans (secondCost.trans (R.mono_u (Submodule.map_mono leC)))

theorem total_max (s : Finset ι) (ok : R.good U) (okZ : R.good Z) (le : U ≤ Z) :
    ∑ i ∈ s, max (R.defect U (f i)) (R.defect Z (f i)) ≤ R.u (Z.map J) := by
  classical
  let P := fun i => R.defect Z (f i) ≤ R.defect U (f i)
  have d : Disjoint (s.filter P) (s.filter (fun i => ¬P i)) :=
    Finset.disjoint_left.mpr fun _ h h' => (mem_filter.mp h').2 (mem_filter.mp h).2
  rw [← sum_filter_add_sum_filter_not s P]
  apply le_trans _ (R.mixed f pair _ _ d ok okZ le)
  apply add_le_add
  · exact le_of_eq (sum_congr rfl (fun _ h => max_eq_left (mem_filter.mp h).2))
  exact le_of_eq (sum_congr rfl (fun _ h => max_eq_right (le_of_not_ge (mem_filter.mp h).2)))

theorem shared (s : Finset ι) (ok : R.good U) (okZ : R.good Z) (le : U ≤ Z) :
    ∑ i ∈ s, |R.discrepancy U Z (f i)| ≤ R.u (Z.map J) := by
  apply le_trans _ (R.total_max f pair s ok okZ le)
  apply sum_le_sum
  intro i _
  rw [R.discrepancy_eq]
  have a : 0 ≤ R.defect U (f i) := R.excess_nonneg _ _ _
  have b : 0 ≤ R.defect Z (f i) := R.excess_nonneg _ _ _
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ a).trans (le_max_right _ _),
    (sub_le_self _ b).trans (le_max_left _ _)⟩

theorem summable (ok : R.good U) :
    Summable (fun i => R.defect U (f i)) := by
  apply summable_of_sum_le (fun _ => R.excess_nonneg _ _ _) (c := R.u (U.map J))
  intro s
  simpa only [max_self] using R.total_max f pair s ok ok le_rfl

end Ranks
end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.Ranks.accumulate
#print axioms Graviterra.Primary.Chain.Ranks.total_max
#print axioms Graviterra.Primary.Chain.Ranks.shared
