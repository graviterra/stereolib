import TetraStereo.Combinatorics.UniversalRingNetworkSensorOrbit
import TetraStereo.Combinatorics.UniversalRingNetworkSensorSurvival

/-!
# Local error tolerance for a fixed threshold bank

A moved sensor is paired with a distinct sensor by a requested symmetry.
Near the reference, a positive error box contains the original readings.
Varying one moved sensor independently forces its bit to stay fixed.
At a limiting threshold, the near side must move strictly away from
the threshold. The far side may stay put.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open SensorOrbit

variable {I J : Type} {R : J → J → Prop} {D E : J → ℝ} {T : Set ℝ} {r : ℝ}

def moved (R : J → J → Prop) (i : J) := ∃ j, i ≠ j ∧ (R i j ∨ R j i)
def agrees (R : J → J → Prop) (T : Set ℝ) (D : J → ℝ) :=
  ∀ t ∈ T, ∀ i j, R i j → (D i < t ↔ D j < t)
def safe (R : J → J → Prop) (T : Set ℝ) (r : ℝ) (E : J → ℝ) :=
  ∀ F, Within E F r → agrees R T F

def guards (d e r t : ℝ) :=
  (d < t → e+r < t) ∧ (t ≤ d → t ≤ e-r)

private theorem bit {d e t : ℝ} (h : 0 ≤ r) :
    (∀ a, |a-e| ≤ r → (a < t ↔ d < t)) ↔ guards d e r t := by
  constructor
  · intro w
    refine ⟨(w (e+r) (by simp [abs_of_nonneg h])).mpr,?_⟩
    intro a
    exact le_of_not_gt fun b =>
      a.not_gt ((w (e-r) (by simp [abs_of_nonneg h])).mp b)
  rintro ⟨lo,hi⟩ a u
  rw [abs_le] at u
  constructor
  · intro b
    by_contra! v
    linarith [hi v]
  intro b
  linarith [lo b]

theorem moved_iff (base : agrees R T D) (inside : Within E D r) (h : 0 ≤ r) :
    safe R T r E ↔ ∀ t ∈ T, ∀ i, moved R i → guards (D i) (E i) r t := by
  classical
  constructor
  · rintro ok t m i ⟨j,ne,a⟩
    rw [← bit h]
    intro x u
    let F := Function.update D i x
    have valid : Within E F r := by
      intro k
      by_cases e : k = i
      · simpa [F,e] using u
      simpa [F,e] using inside k
    have w : F i < t ↔ D i < t := by
      have eq : F j = D j := Function.update_of_ne ne.symm _ _
      rcases a with y|y
      · exact (ok F valid t m _ _ y).trans (by rw [eq]; exact (base t m _ _ y).symm)
      exact (ok F valid t m _ _ y).symm.trans (by rw [eq]; exact base t m _ _ y)
    simpa [F] using w
  intro all F v t m i j a
  by_cases e : i = j
  · rw [e]
  have l := (bit h).mpr (all t m i ⟨j,e,.inl a⟩) _ (v i)
  have u := (bit h).mpr (all t m j ⟨i,Ne.symm e,.inr a⟩) _ (v j)
  exact l.trans ((base t m _ _ a).trans u.symm)

def inward (d e r t : ℝ) :=
  (d+r = t → e < d) ∧ (d-r = t → d ≤ e)

theorem at_edge (d t : ℝ) (h : 0 < r) :
    ∀ᶠ e in 𝓝 d, guards d e r t ↔ r ≤ |d-t| ∧ inward d e r t := by
  unfold guards inward
  have a : ∀ᶠ e in 𝓝 d, e+r < t ↔ d+r ≤ t ∧ (d+r = t → e < d) := by
    rcases lt_trichotomy (d+r) t with u|u|u
    · filter_upwards [gt_mem_nhds (show d < t-r by linarith)] with e b
      constructor <;> intro <;> first | exact ⟨u.le,fun a => (u.ne a).elim⟩ | linarith
    · exact Eventually.of_forall fun e => by simp only [u,le_refl,true_implies,true_and]; constructor <;> intro <;> linarith
    filter_upwards [lt_mem_nhds (show t-r < d by linarith)] with e b
    exact iff_of_false (by linarith) (fun z => u.not_ge z.1)
  have b : ∀ᶠ e in 𝓝 d, t ≤ e-r ↔ t ≤ d-r ∧ (d-r = t → d ≤ e) := by
    rcases lt_trichotomy t (d-r) with u|u|u
    · filter_upwards [lt_mem_nhds (show t+r < d by linarith)] with e w
      exact iff_of_true (by linarith) ⟨u.le,fun v => (u.ne v.symm).elim⟩
    · exact Eventually.of_forall fun e => by simp only [← u,le_refl,true_implies,true_and]; constructor <;> intro <;> linarith
    filter_upwards [gt_mem_nhds (show d < t+r by linarith)] with e w
    exact iff_of_false (by linarith) (fun z => u.not_ge z.1)
  filter_upwards [a,b] with e u v
  rw [u,v]
  rcases lt_or_ge d t with z|z
  · rw [abs_of_neg (sub_neg.mpr z)]
    have no : d-r ≠ t := by linarith
    simp only [z,z.not_ge,true_implies,false_implies,and_true,no]
    exact and_congr_left' (by constructor <;> intro <;> linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr z)]
  have no : d+r ≠ t := by linarith
  simp only [z,z.not_gt,true_implies,false_implies,true_and,no]
  exact and_congr_left' (by constructor <;> intro <;> linarith)

assert_kernel_only moved_iff
assert_kernel_only at_edge
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor
