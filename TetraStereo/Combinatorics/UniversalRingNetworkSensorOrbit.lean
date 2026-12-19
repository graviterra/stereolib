import TetraStereo.Combinatorics.UniversalRingNetworkFamily

/-!
# Thresholds preserving observation symmetry, with independent readout errors

An observation records whether a real reading is strictly below a threshold.
The index type J is arbitrary. Duplicate uses of a single sensor have a
shared error and must therefore have the same index. This covers unordered
pair measurements as well as directed channels. No perturbation of the
geometry is assumed. Errors occur after taking the readings.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorOrbit
open Equiv Set
noncomputable section

variable {J I : Type} {E : J → ℝ} {x y : J} {r t : ℝ}

def Within (E F : J → ℝ) (r : ℝ) := ∀ i, |F i - E i| ≤ r

def danger (E : J → ℝ) (r : ℝ) (x y : J) :=
  Ioc (min (E x) (E y) - r) (max (E x) (E y) + r)

def forbidden (R : J → J → Prop) (E : J → ℝ) (r : ℝ) : Set ℝ :=
  {t | ∃ x y, R x y ∧ x ≠ y ∧ t ∈ danger E r x y}

private theorem ends (hr : 0 ≤ r) (ne : x ≠ y)
    (h : ∀ F, Within E F r → (F x < t ↔ F y < t)) :
    E x - r < t → E y + r < t := by
  classical
  let F := fun z => if z = x then E z - r else E z + r
  have ok : Within E F r := by
    intro z
    unfold F
    split <;> rw [abs_le] <;> constructor <;> linarith
  simpa only [F,if_pos rfl,if_neg ne.symm] using (h F ok).mp

theorem pair_iff (hr : 0 ≤ r) :
    (∀ F, Within E F r → (F x < t ↔ F y < t)) ↔ x = y ∨ t ∉ danger E r x y := by
  constructor
  · intro h
    by_cases ne : x = y
    · exact .inl ne
    right
    rintro ⟨l,u⟩
    have a := ends hr ne h
    have b := ends hr (Ne.symm ne) (fun F ok => (h F ok).symm)
    rcases le_total (E x) (E y) with e|e
    · rw [min_eq_left e] at l
      rw [max_eq_right e] at u
      exact (a l).not_ge u
    rw [min_eq_right e] at l
    rw [max_eq_left e] at u
    exact (b l).not_ge u
  rintro (rfl|safe) F ok
  · rfl
  have a := abs_le.mp (ok x)
  have b := abs_le.mp (ok y)
  have left := min_le_left (E x) (E y)
  have right := min_le_right (E x) (E y)
  have top := le_max_left (E x) (E y)
  have bot := le_max_right (E x) (E y)
  constructor <;> intro v <;> by_contra! bad <;> apply safe <;> constructor <;> linarith

theorem threshold_iff (hr : 0 ≤ r) (R : J → J → Prop) :
    (∀ F, Within E F r → ∀ x y, R x y → (F x < t ↔ F y < t)) ↔
      t ∉ forbidden R E r := by
  constructor
  · rintro h ⟨x,y,v,ne,b⟩
    exact ((pair_iff hr).mp (fun F ok => h F ok x y v)).elim ne (fun a => a b)
  intro h F ok x y v
  apply (pair_iff hr).mpr _ F ok
  exact or_iff_not_imp_left.mpr fun ne b => h ⟨x,y,v,ne,b⟩

/-- Arbitrarily many thresholds applied to the very same noisy readings. -/
theorem bank_iff (hr : 0 ≤ r) (R : J → J → Prop) (T : Set ℝ) :
    (∀ F, Within E F r → ∀ t ∈ T, ∀ x y, R x y → (F x < t ↔ F y < t)) ↔
      Disjoint T (forbidden R E r) := by
  rw [Set.disjoint_left]
  exact ⟨fun h _ ht => (threshold_iff hr R).mp (fun F ok => h F ok _ ht),
    fun h F ok _ ht => (threshold_iff hr R).mpr (h ht) F ok⟩

theorem within_zero (E F : J → ℝ) : Within E F 0 ↔ F = E := by
  simp [Within,sub_eq_zero,funext_iff]

def cut (D : Table I) (t : ℝ) : Table I := fun x => if D x < t then 1 else 0

def move (g : Perm I) (x : I × I) := (g x.1,g x.2)

def shift (H : Set (Perm I)) (x y : I × I) := ∃ g ∈ H, move g x = y

theorem cut_iff {D : Table I} {g : Perm I} :
    g ∈ mask (cut D t) ↔ ∀ x, D x < t ↔ D (move g x) < t := by
  have bit (u v : ℝ) : (if v < t then (1:ℝ) else 0) = (if u < t then 1 else 0) ↔
      (u < t ↔ v < t) := by
    by_cases a : u < t <;> by_cases b : v < t <;> simp [a,b]
  exact ⟨fun h ⟨i,j⟩ => (bit _ _).mp (h i j),fun h i j => (bit _ _).mpr (h (i,j))⟩

variable {D : Table I} {H : Set (Perm I)}

theorem robust_iff (hr : 0 ≤ r) :
    (∀ F, Within D F r → H ⊆ mask (cut F t)) ↔ t ∉ forbidden (shift H) D r := by
  rw [← threshold_iff hr]
  constructor
  · rintro h F ok x _ ⟨g,hg,rfl⟩
    exact cut_iff.mp (h F ok hg) x
  exact fun h F ok g hg => cut_iff.mpr fun x => h F ok _ _ ⟨g,hg,rfl⟩

theorem mask_iff : H ⊆ mask (cut D t) ↔ t ∉ forbidden (shift H) D 0 := by
  rw [← robust_iff le_rfl]
  simp only [within_zero,forall_eq]

assert_kernel_only pair_iff
assert_kernel_only threshold_iff
assert_kernel_only bank_iff
assert_kernel_only within_zero
assert_kernel_only cut_iff
assert_kernel_only robust_iff
assert_kernel_only mask_iff
end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorOrbit
