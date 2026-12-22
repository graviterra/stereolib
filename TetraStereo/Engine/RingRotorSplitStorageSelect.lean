import TetraStereo.Engine.RingRotorSplitStorageInterior

/-! # Finite sets of usable cells with arbitrarily large weighted width -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*} [Fintype ι] {S : Schedule ι} (D : Device ι)

def weight (S : Schedule ι) (n : ℕ) := D.mesh n / |scale S (n+1)|

def portion (S : Schedule ι) (q : Bool) (n : ℕ) :=
  if D.grid n = q then D.weight S n else 0

omit [Fintype ι] in
lemma portion_nonneg (S : Schedule ι) (q : Bool) (n : ℕ) : 0 ≤ D.portion S q n := by
  have h := D.nonneg n
  unfold portion weight mesh
  split <;> positivity

omit [Fintype ι] in
lemma portion_pos (S : Schedule ι) (q : Bool) (n : ℕ) (h : 0 < D.portion S q n) :
    D.grid n = q ∧ 0 < D.radius n := by
  by_cases he : D.grid n = q
  · refine ⟨he,(D.nonneg n).lt_of_ne ?_⟩
    intro hz
    simp [portion,weight,mesh,← hz] at h
  · simp [portion,he] at h

omit [Fintype ι] in
lemma extract {X : Type*} {E : ℕ → Set X} {q : Bool} {x : X} {n : ℕ} {B : ℝ}
    (h : B < earned E (D.portion S q) n x) :
    ∃ J : Finset ℕ, B < ∑ j ∈ J, D.weight S j ∧
      ∀ j ∈ J, D.grid j = q ∧ 0 < D.radius j ∧ x ∈ E j := by
  classical
  let J := (Finset.range n).filter fun j => 0 < D.portion S q j ∧ x ∈ E j
  have hp : ∀ j ∈ J, D.grid j = q ∧ 0 < D.radius j ∧ x ∈ E j := by
    intro j hj
    obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨(D.portion_pos _ _ j h₁).1,(D.portion_pos _ _ j h₁).2,h₂⟩
  refine ⟨J,?_,hp⟩
  have he : earned E (D.portion S q) n x = ∑ j ∈ J, D.weight S j := by
    unfold J
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj => ?_
    by_cases ha : x ∈ E j
    · rcases (D.portion_nonneg S q j).eq_or_lt with h₀|h₀
      · rw [indicator_of_mem ha,← h₀,if_neg (by simp)]
      · rw [indicator_of_mem ha,if_pos ⟨h₀,ha⟩,portion,if_pos (D.portion_pos _ _ _ h₀).1]
    · simp [ha]
  rwa [← he]

def safe (p : Record ι) (z : Kicks ι) (n : ℕ) :=
  if D.grid n then ∀ i, |p n i -
    nearest (D.origin n i) (D.radius n) (p n i)| ≤ D.radius n / 2
  else z ∈ cube ι n

theorem collect (H : CompactSteps S) {W : ℝ} (hW : ∀ n, D.radius n ≤ W)
    (u : Phase ι) {B : ℝ} (hb : 0 ≤ B) (hd : ¬ Summable (D.weight S)) :
    ∀ᵐ x ∂Sensor.bath (draws ι) ι, ∃ J : Finset ℕ, B < ∑ j ∈ J, D.weight S j ∧
      ∀ j ∈ J, 0 < D.radius j ∧ D.safe (S.positions u x.1) x.2 j := by
  unfold Sensor.bath
  by_cases ht : Summable (D.portion S true)
  · have hf : ¬ Summable (D.portion S false) := by
      intro h
      apply hd
      exact (ht.add h).congr (fun n => by cases hg : D.grid n <;> simp [portion,hg])
    have hh := cube_spending (ι := ι) (D.portion_nonneg S false) hb hf
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hh] with x hx
    obtain ⟨n,hn⟩ := hx
    obtain ⟨J,hJ,hc⟩ := D.extract hn
    refine ⟨J,hJ,fun j hj => ?_⟩
    obtain ⟨he,ha,hb⟩ := hc j hj
    exact ⟨ha,by simpa [safe,he] using hb⟩
  · have hh := D.grid_spending H hW u (D.portion_nonneg S true)
      (fun n hn => (D.portion_pos _ _ _ hn).2) hb ht
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh] with x hx
    obtain ⟨n,hn⟩ := hx
    obtain ⟨J,hJ,hc⟩ := D.extract hn
    refine ⟨J,hJ,fun j hj => ?_⟩
    obtain ⟨he,ha,hb⟩ := hc j hj
    exact ⟨ha,by simpa [safe,he,gridEvent] using hb⟩

assert_kernel_only collect

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
