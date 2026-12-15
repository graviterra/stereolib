import TetraStereo.Combinatorics.UniversalFlipFlat

/-!
# Scheduling orientation changes with separate flat witnesses

When a common weak sign pattern suffices to connect two states and
changing signs preserves the available zero volumes, a separate
globally admissible zero for each reversing site suffices. These
zeros may belong to entirely different configurations.
-/

namespace TetraStereo.Combinatorics.Universal.Flip
open Set

variable {X J : Type} [TopologicalSpace X]

def Coherent (B : List J) (v : X → J → ℝ) (p q : X) : Prop :=
  ∀ i ∈ B, 0 ≤ v p i * v q i

def Marked (b : Bool) (x : ℝ) : Prop := if b then 0 ≤ x else x ≤ 0

def Remarkable (R : Set X) (B : List J) (v : X → J → ℝ) : Prop :=
  ∀ w ∈ R, ∀ b : J → Bool, ∃ z ∈ R,
    ∀ i ∈ B, Marked (b i) (v z i) ∧ (v w i = 0 → v z i = 0)

private noncomputable def prefer (x y : ℝ) := decide (0 ≤ if x = 0 then y else x)

private theorem prefer_spec {x y z : ℝ} (h : Marked (prefer x y) z) :
    0 ≤ x * z ∧ (z * y < 0 → x * y < 0) := by
  by_cases hx : x = 0
  · subst x
    simp [Marked,prefer] at h
    refine ⟨by simp,fun bad => ?_⟩
    by_cases y0 : 0 ≤ y
    · simp [y0] at h
      exact False.elim ((not_lt.mpr (mul_nonneg h y0)) bad)
    simp [y0] at h
    exact False.elim ((not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos h (le_of_not_ge y0))) bad)
  rcases lt_or_gt_of_ne hx with neg|pos
  · have hz : z ≤ 0 := by simpa [Marked,prefer,hx,not_le.mpr neg] using h
    refine ⟨mul_nonneg_of_nonpos_of_nonpos neg.le hz,fun bad => ?_⟩
    exact mul_neg_of_neg_of_pos neg (lt_of_not_ge fun hy =>
      (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hz hy)) bad)
  have hz : 0 ≤ z := by simpa [Marked,prefer,hx,pos.le] using h
  exact ⟨mul_nonneg pos.le hz,fun bad => mul_neg_of_pos_of_neg pos
    (lt_of_not_ge fun hy => (not_lt.mpr (mul_nonneg hz hy)) bad)⟩

theorem schedule {R : Set X} {B : List J} {v : X → J → ℝ}
    (direct : ∀ p ∈ R, ∀ q ∈ R, Coherent B v p q → JoinedIn R p q)
    (marks : Remarkable R B v) {p q : X} (hp : p ∈ R) (hq : q ∈ R)
    (can : ∀ i ∈ B, v p i * v q i < 0 → ∃ w ∈ R, v w i = 0) : JoinedIn R p q := by
  suffices aux : ∀ todo : List J,
      (∀ i ∈ B, v p i * v q i < 0 → i ∈ todo) → JoinedIn R p q from
    aux B fun _ h _ => h
  intro todo
  induction todo generalizing p with
  | nil =>
    intro cover
    exact direct p hp q hq fun i hi => le_of_not_gt fun bad => by
      simpa using cover i hi bad
  | cons j todo ih =>
    intro cover
    by_cases change : j ∈ B ∧ v p j * v q j < 0
    · obtain ⟨w,hw,zero⟩ := can j change.1 change.2
      obtain ⟨z,hz,h⟩ := marks w hw fun i => prefer (v p i) (v q i)
      have same : Coherent B v p z := fun i hi => (prefer_spec (h i hi).1).1
      have rem (i) (hi : i ∈ B) (bad : v z i * v q i < 0) : v p i * v q i < 0 :=
        (prefer_spec (h i hi).1).2 bad
      refine (direct p hp z hz same).trans (ih hz (fun i hi bad => can i hi (rem i hi bad)) ?_)
      intro i hi bad
      rcases List.mem_cons.mp (cover i hi (rem i hi bad)) with rfl|mem
      · simp [(h _ hi).2 zero] at bad
      exact mem
    apply ih hp can
    intro i hi bad
    rcases List.mem_cons.mp (cover i hi bad) with rfl|mem
    · exact False.elim (change ⟨hi,bad⟩)
    exact mem

assert_kernel_only schedule
end TetraStereo.Combinatorics.Universal.Flip
