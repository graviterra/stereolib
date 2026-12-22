import TetraStereo.Engine.RingRotorSplitStorageMass

/-! # Success events at the grid and uniform reporting steps -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*} [Fintype ι] {S : Schedule ι} (D : Device ι)

lemma wait_eq {X : Type*} {E : ℕ → Set X} {s : ℕ → ℝ} {B : ℝ} {x y : X} {n : ℕ}
    (he : ∀ j < n, x ∈ E j ↔ y ∈ E j) :
    x ∈ waiting E s B n ↔ y ∈ waiting E s B n := by
  have hh : earned E s n x = earned E s n y := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := he j (Finset.mem_range.mp hj)
    by_cases hy : y ∈ E j
    · simp [hy,h.mpr hy]
    · simp [hy,mt h.mp hy]
  simp only [waiting,mem_setOf,hh]

theorem grid_spending (H : CompactSteps S) {W : ℝ} (hW : ∀ n, D.radius n ≤ W)
    (u : Phase ι) {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) (hw : ∀ n, 0 < s n → 0 < D.radius n)
    {B : ℝ} (hb : 0 ≤ B) (hd : ¬ Summable s) :
    ∀ᵐ x ∂white (ι × ℕ), ∃ n, B < earned (D.gridEvent S u) s n x := by
  classical
  have hm := D.grid_meas H.regular u
  apply spending _ _ _ _ hs hb hm hd
  intro p hp
  refine ⟨(p / (Fintype.card (ι → Bool) : ℝ))^2 /
    Real.exp (Fintype.card ι * (W/(H.lo*H.lo))^2),by positivity,?_⟩
  intro n hn ht
  apply mass hp _ _ ht ((waiting_meas _ _ _ hm n).inter (hm n))
    (D.bump S n) (D.bump_bound H hW n)
  intro x hx
  obtain ⟨b,hb⟩ := D.reach_grid S u n (hw _ hn) x
  refine ⟨b,?_,hb⟩
  refine (wait_eq ?_).mp hx
  intro j hj
  have he : S.positions u x j = S.positions u (D.bump S n b + x) j := by
    have h := Storage.causal S u x (D.bump S n b + x) (j+1)
      (fun _ k hk => by simp [bump,show k ≠ n by omega])
    simp only [Schedule.positions,h]
  simp only [gridEvent,mem_setOf,he]

def cube (ι : Type*) (n : ℕ) := {x : Kicks ι | ∀ i, x (i,n) ∈ Ioo (-(1/4):ℝ) (1/4)}

lemma cube_meas (ι : Type*) [Fintype ι] (n : ℕ) : MeasurableSet (cube ι n) := by
  rw [cube,setOf_forall]
  exact MeasurableSet.iInter fun i => measurable_pi_apply (i,n) measurableSet_Ioo

lemma cube_prob (ι : Type*) [Fintype ι] (n : ℕ) :
    (draws ι).real (cube ι n) = (1/2 : ℝ)^Fintype.card ι := by
  let U := Ioo (-(1/4):ℝ) (1/4)
  let J := (Finset.univ : Finset ι) ×ˢ ({n} : Finset ℕ)
  have hu : unitLaw U = ENNReal.ofReal (1/2) := by
    have he : U ⊆ Ioo (-(1/2):ℝ) (1/2) := Ioo_subset_Ioo (by norm_num) (by norm_num)
    rw [unitLaw,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr he,Real.volume_Ioo]
    norm_num
  have h : cube ι n = Set.pi J (fun _ => U) := by
    ext x
    simp [cube,J,Set.mem_pi,U]
  rw [Measure.real,draws,h,Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ioo)]
  unfold U at hu
  simp only [hu,Finset.prod_const,ENNReal.toReal_pow]
  norm_num [J]


lemma cube_indep (s : ℕ → ℝ) (B : ℝ) (n : ℕ) :
    (draws ι).real (waiting (cube ι) s B n ∩ cube ι n) =
      (draws ι).real (waiting (cube ι) s B n) * (1/2 : ℝ)^Fintype.card ι := by
  let P := fun j : ι × ℕ => j.2 ≠ n
  let W := waiting (cube ι) s B n
  have hE : refresh P ⁻¹' (W ∩ cube ι n) = W ×ˢ cube ι n := by
    ext x
    have he : refresh P x ∈ W ↔ x.1 ∈ W := by
      refine wait_eq fun j hj => ?_
      simp [cube,refresh,P,hj.ne]
    simp only [mem_preimage,mem_inter_iff,he,mem_prod]
    simp [cube,refresh,P]
  have ht : draws ι = ((draws ι).prod (draws ι)).map (refresh P) := (fresh P).symm
  have hm := (waiting_meas (cube ι) s B (cube_meas ι) n).inter (cube_meas ι n)
  rw [← cube_prob ι n,ht,map_measureReal_apply (refresh_meas P) hm,hE]
  rw [← ht]
  simp only [Measure.real,Measure.prod_prod,ENNReal.toReal_mul,W]

theorem cube_spending {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n) {B : ℝ} (hb : 0 ≤ B)
    (hd : ¬ Summable s) :
    ∀ᵐ x ∂draws ι, ∃ n, B < earned (cube ι) s n x := by
  apply spending _ _ _ _ hs hb (cube_meas ι) hd
  intro p hp
  refine ⟨p * (1/2 : ℝ)^Fintype.card ι,by positivity,?_⟩
  intro n _ hw
  rw [cube_indep]
  exact mul_le_mul_of_nonneg_right hw (by positivity)

assert_kernel_only cube_spending
assert_kernel_only grid_spending
assert_kernel_only cube_prob

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
