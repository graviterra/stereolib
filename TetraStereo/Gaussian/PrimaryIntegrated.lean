import TetraStereo.Gaussian.PrimaryAttainment
import TetraStereo.Gaussian.PrimaryBudget

/-!
# Graviterra — the exact measured optimization problem

Every measured primary mixture satisfying the shared companion budget
is bounded by the integral of the h highest marginal values. The maximum
in this entire class is attained by an explicit measurable allocation,
with generic output zero. The selected output can be expressed using
two consecutive powers per selected polynomial.
-/

noncomputable section
namespace Graviterra.Primary
open MeasureTheory Filter Finset
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

structure Test (F : Family X ι) (μ : Measure X) (d : ι → ℕ) (a h : ℕ) where
  actual : X → ℝ
  generic : X → ℝ
  integrable : Integrable actual μ
  base : Integrable generic μ
  witness : ∀ᵐ x ∂μ, ∃ (f : ι → ℕ → ℝ) (cost : ι → ℝ),
    actual x = (F.atPoint x).mean (generic x) f ∧
    (∀ i, 0 ≤ cost i) ∧
    (∀ s : Finset ι, ∑ i ∈ s, cost i ≤ h) ∧
    ∀ i k, |f i k - generic x| ≤ clipped a (d i) k (cost i)

namespace Test
variable {F : Family X ι} {d : ι → ℕ} {a h : ℕ}

def gap (P : Test F μ d a h) := |(∫ x, P.actual x ∂μ) - ∫ x, P.generic x ∂μ|

variable [Countable ι] [Nonempty ι] [DecidableEq ι]

omit [Countable ι] in
theorem upper (P : Test F μ d a h) (hd : ∀ i, 0 < d i) (ha : 0 < a)
    (w : X → Multiset ι) (top : ∀ x, (w x).card = h ∧
      ((F.atPoint x).prices d a hd).Top (w x))
    (int : Integrable (fun x => F.reward d a (w x) x) μ) :
    P.gap ≤ ∫ x, F.reward d a (w x) x ∂μ := by
  rw [gap,← integral_sub P.integrable P.base]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (P.integrable.sub P.base).abs int
  apply P.witness.mono
  rintro x ⟨f,c,hx,hn,hc,hf⟩
  change |P.actual x - P.generic x| ≤ F.reward d a (w x) x
  rw [hx,F.reward_eq d hd ha]
  exact (F.atPoint x).budget d hd ha _ (top x).2 hn (by rw [(top x).1]; exact hc) hf

omit [Countable ι] [Nonempty ι] in
theorem count_bound (m : Multiset ι) (s : Finset ι) :
    ∑ i ∈ s, (m.count i : ℝ) ≤ m.card := by
  apply (sum_le_sum_of_subset_of_nonneg (show s ⊆ s ∪ m.toFinset from subset_union_left)
    (fun _ _ _ => by positivity)).trans
  rw [← Nat.cast_sum, Multiset.sum_count_eq_card (fun _ h =>
    mem_union_right _ (Multiset.mem_toFinset.mpr h))]

omit [Countable ι] [Nonempty ι] in
theorem realized (F : Family X ι) (hd : ∀ i, 0 < d i) (ha : 0 < a) (x : X)
    (m : Multiset ι) :
    F.reward d a m x = (F.atPoint x).mean 0
      (fun i k => clipped a (d i) k (m.count i)) := by
  rw [F.reward_eq d hd ha, Law.mean,mul_zero,zero_add]
  change _ = ∑' i, (F.atPoint x).gain d a i (m.count i)
  symm
  apply tsum_eq_sum
  intro i hi
  have e : m.count i = 0 :=
    Multiset.count_eq_zero_of_notMem (fun h => hi (Multiset.mem_toFinset.mpr h))
  rw [e,Nat.cast_zero,Law.gain,Profile.response_zero]

omit [Countable ι] [Nonempty ι] in
def winner (F : Family X ι) (hd : ∀ i, 0 < d i) (ha : 0 < a)
    (w : X → Multiset ι) (card : ∀ x, (w x).card = h)
    (int : Integrable (fun x => F.reward d a (w x) x) μ) : Test F μ d a h where
  actual x := F.reward d a (w x) x
  generic _ := 0
  integrable := int
  base := integrable_zero X ℝ μ
  witness := by
    apply Eventually.of_forall
    intro x
    refine ⟨fun i k => clipped a (d i) k ((w x).count i),fun i => ((w x).count i : ℝ),
      realized F hd ha x _,fun _ => by positivity,?_,?_⟩
    · intro s
      exact (count_bound (w x) s).trans_eq (congrArg Nat.cast (card x))
    intro i k
    rw [sub_zero,abs_of_nonneg (clipped_nonneg _ _ _ (by positivity))]

theorem optimum [IsFiniteMeasure μ] (F : Family X ι) (hd : ∀ i, 0 < d i)
    (ha : 0 < a) (h : ℕ) :
    ∃ (w : X → Multiset ι) (P : Test F μ d a h), Fibres w ∧
      (∀ x, (w x).card = h ∧ ((F.atPoint x).prices d a hd).Top (w x)) ∧
      (∀ x, P.generic x = 0 ∧ P.actual x = F.reward d a (w x) x) ∧
      P.gap = (∫ x, F.reward d a (w x) x ∂μ) ∧
      ∀ Q : Test F μ d a h, Q.gap ≤ P.gap := by
  obtain ⟨w,hw,top,int⟩ := F.schedule_int d hd μ a h
  let P := winner F hd ha w (h := h) (fun x => (top x).1) int
  have e : P.gap = ∫ x, F.reward d a (w x) x ∂μ := by
    simp only [P,winner,gap,integral_zero,sub_zero]
    exact abs_of_nonneg (integral_nonneg (fun x => F.reward_nonneg d a (w x) x))
  exact ⟨w,P,hw,top,fun _ => ⟨rfl,rfl⟩,e,fun Q =>
    (Q.upper hd ha w top int).trans_eq e.symm⟩

end Test
end Graviterra.Primary

#print axioms Graviterra.Primary.Test.upper
#print axioms Graviterra.Primary.Test.realized
#print axioms Graviterra.Primary.Test.optimum
