import TetraStereo.Gaussian.PrimaryEvents
import TetraStereo.Gaussian.PrimaryAllocation
import Mathlib.Logic.Equiv.List

/-!
# Graviterra — measurable choice of exact integer schedules

On each point take the first optimal multiset in one enumeration of all
finite multisets. Each choice event is measurable, as are the value and
the optimal agreement from a single comparison. No finite polynomial
cutoff or uniform lower bound on positive prices is required.
-/

noncomputable section
namespace Graviterra.Primary

open MeasureTheory Set
variable {X ι : Type*} [MeasurableSpace X] [Countable ι]

theorem measurable_forall {P : X → ι → Prop}
    (h : ∀ i, MeasurableSet {x | P x i}) : MeasurableSet {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact MeasurableSet.iInter h

def Fibres (f : X → ι) := ∀ i, MeasurableSet {x | f x = i}

theorem Fibres.paste {f : X → ι} (h : Fibres f) {g : ι → X → ℝ}
    (hg : ∀ i, Measurable (g i)) : Measurable fun x => g (f x) x := by
  intro s hs
  have e : (fun x => g (f x) x) ⁻¹' s = ⋃ i, {x | f x = i} ∩ (g i ⁻¹' s) := by
    ext x
    simp
  rw [e]
  exact MeasurableSet.iUnion (fun i => (h i).inter (hg i hs))

theorem choose_measurable [Nonempty ι] (P : X → ι → Prop)
    (meas : ∀ i, MeasurableSet {x | P x i}) (ex : ∀ x, ∃ i, P x i) :
    ∃ f : X → ι, Fibres f ∧ ∀ x, P x (f x) := by
  classical
  obtain ⟨a,ha⟩ := exists_surjective_nat ι
  have e (x : X) : ∃ n, P x (a n) := by
    obtain ⟨i,hi⟩ := ex x
    obtain ⟨n,rfl⟩ := ha i
    exact ⟨n,hi⟩
  let k := fun x => Nat.find (e x)
  have mk (n) : MeasurableSet {x | k x = n} := by
    have eq : {x | k x = n} =
        {x | P x (a n)} ∩ {x | ∀ j : ℕ, j < n → ¬P x (a j)} := by
      ext
      simp only [k, Nat.find_eq_iff, mem_setOf_eq, mem_inter_iff]
    rw [eq]
    apply (meas _).inter
    apply measurable_forall
    intro j
    by_cases b : j < n
    · simpa only [b,true_implies,Set.compl_setOf] using (meas (a j)).compl
    simp [b]
  refine ⟨fun x => a (k x), ?_, fun x => Nat.find_spec (e x)⟩
  intro i
  have e' : {x | a (k x) = i} = ⋃ n, {x | k x = n} ∩ {_x : X | a n = i} := by
    ext x
    simp
  rw [e']
  exact MeasurableSet.iUnion fun n => (mk n).inter (MeasurableSet.const _)

namespace Family
variable (F : Family X ι) (d : ι → ℕ) (hd : ∀ i, 0 < d i) (a : ℕ)

omit [Countable ι] in
theorem price_meas (i : ι) (k : ℕ) :
    Measurable (fun x => ((F.atPoint x).prices d a hd).value i k) :=
  ((F.meas i (k / (a*d i)+1)).sub (F.meas i (k / (a*d i)))).div_const _

variable [DecidableEq ι]

theorem top_meas (m : Multiset ι) :
    MeasurableSet {x | ((F.atPoint x).prices d a hd).Top m} := by
  unfold Prices.Top
  apply measurable_forall
  intro i
  apply measurable_forall
  intro j
  apply measurable_forall
  intro k
  by_cases h : k < m.count i
  · simp only [h,true_implies]
    exact measurableSet_le (F.price_meas d hd a j (m.count j)) (F.price_meas d hd a i k)
  simp [h]

def reward (m : Multiset ι) (x : X) :=
  ∑ i ∈ m.toFinset, ∑ k ∈ Finset.range (m.count i),
    ((F.atPoint x).primary i).step (k/(a*d i)) / (d i:ℝ)

omit [Countable ι] in
theorem reward_meas (m : Multiset ι) : Measurable (F.reward d a m) := by
  unfold reward
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro k _
  exact ((F.meas i (k / (a*d i)+1)).sub (F.meas i (k / (a*d i)))).div_const _

omit [Countable ι] in
include hd in
theorem reward_eq {a : ℕ} (ha : 0 < a) (m : Multiset ι) (x : X) :
    F.reward d a m x = Prices.payoff ((F.atPoint x).gain d a) m :=
  (((F.atPoint x).supports d hd ha).value m).symm

omit [Countable ι] in
theorem reward_nonneg (m : Multiset ι) (x : X) : 0 ≤ F.reward d a m x :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun _ _ =>
    div_nonneg (((F.atPoint x).primary i).step_nonneg _) (by positivity)))

variable [Nonempty ι]

theorem schedule (h : ℕ) :
    ∃ f : X → Multiset ι, Fibres f ∧
      (∀ x, (f x).card = h ∧ ((F.atPoint x).prices d a hd).Top (f x)) ∧
      Measurable (fun x => F.reward d a (f x) x) := by
  obtain ⟨f,hf,ht⟩ := choose_measurable
    (fun x (m : Multiset ι) => m.card = h ∧ ((F.atPoint x).prices d a hd).Top m)
    (fun m => (MeasurableSet.const _).inter (F.top_meas d hd a m))
    (fun x => ((F.atPoint x).prices d a hd).exists_top h)
  exact ⟨f,hf,ht,hf.paste (F.reward_meas d a)⟩

omit [DecidableEq ι] in
include hd in
theorem best : ∃ f : X → ι, Fibres f ∧
    (∀ x j, (F.atPoint x).score d j ≤ (F.atPoint x).score d (f x)) ∧
    Measurable (fun x => (F.atPoint x).score d (f x)) := by
  have m (i : ι) : Measurable (fun x => (F.atPoint x).score d i) :=
    (F.meas i 1).div_const _
  obtain ⟨f,hf,ht⟩ := choose_measurable
    (fun x i => ∀ j, (F.atPoint x).score d j ≤ (F.atPoint x).score d i)
    (fun i => measurable_forall (fun j => measurableSet_le (m j) (m i)))
    (fun x => exists_max_summable ((F.atPoint x).score_nonneg d)
      ((F.atPoint x).score_summable d hd))
  exact ⟨f,hf,ht,hf.paste m⟩

end Family
end Graviterra.Primary

#print axioms Graviterra.Primary.choose_measurable
#print axioms Graviterra.Primary.Family.schedule
#print axioms Graviterra.Primary.Family.best
