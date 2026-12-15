import TetraStereo.Combinatorics.UniversalCellHingeModel

/-!
# Exact clearance versus energy on the moving obstacle

For required distance at least 1+r, the endpoints require
(1+r)² ≤ 13/5. The flat crossing requires total energy at least 4+r².
A single displacement law attains both bounds simultaneously. The
strict-contact problem has exactly the corresponding strict inequalities.
-/

namespace TetraStereo.Combinatorics.Universal.Cell.Obstacle

open Energy Set

noncomputable def displacement (r : ℝ) (p : Hinge.State) :=
  r * |5*p false+3| / 2

theorem continuous_displacement (r : ℝ) : Continuous (displacement r) := by
  unfold displacement
  fun_prop

theorem displacement_ends (r : ℝ) :
    displacement r (realPoint Hinge.start) = 0 ∧
    displacement r (realPoint Hinge.finish) = 0 := by
  norm_num [displacement,Hinge.start,Hinge.finish,realPoint]

theorem displacement_flat (r : ℝ) : displacement r Hinge.flat = r := by
  norm_num [displacement,Hinge.flat]

theorem displacement_sq (r : ℝ) (p : Hinge.State) :
    displacement r p ^ 2 = r^2 * Hinge.strain.val p / 4 := by
  rw [displacement,div_pow,mul_pow,sq_abs,Hinge.strain_eval]
  ring

variable {r a : ℝ}

theorem displacement_nonneg (hr : 0 ≤ r) (p : Hinge.State) : 0 ≤ displacement r p := by
  unfold displacement
  positivity

/-- The endpoint cap controls the loss of clearance at every other point. -/
theorem gap_bound (hr : 0 ≤ r) (cap : (1+r)^2 ≤ 13/5)
    {p : Hinge.State} (hp : p ∈ region Hinge.hard Hinge.strain) :
    (1+r)^2 ≤ gap p (displacement r p) := by
  rw [gap_identity hp]
  let d := displacement r p
  have hd : 0 ≤ d := displacement_nonneg hr p
  have da : 0 ≤ d-r + 5*r*(1+p false)/2 := by
    unfold d displacement
    linarith only [mul_le_mul_of_nonneg_left (neg_le_abs (5*p false+3)) hr]
  have hb : 5*r ≤ 4 := by nlinarith [sq_nonneg r]
  have db : 0 ≤ 4+2*d - 5*r*(2+r+d)/2 := by
    linarith only [cap,mul_le_mul_of_nonneg_right hb hd]
  change (1+r)^2 ≤ (1+d)^2 + (4+2*d)*(1+p false)
  linarith only [mul_nonneg da (show 0 ≤ 2+r+d by linarith),
    mul_nonneg db (offset_nonneg hp)]

theorem energy_bound (r : ℝ) {p : Hinge.State} (hp : Hinge.strain.val p ≤ 4) :
    Hinge.strain.val p + displacement r p ^ 2 ≤ 4 + r^2 := by
  rw [displacement_sq]
  linarith [mul_le_mul_of_nonneg_left hp (sq_nonneg r)]

def weak (r : ℝ) (p : Hinge.State) (d : ℝ) := (1+r)^2 ≤ gap p d
def strict (r : ℝ) (p : Hinge.State) (d : ℝ) := (1+r)^2 < gap p d

theorem weak_iff (hr : 0 ≤ r) :
    Motion (weak r) a ↔ (1+r)^2 ≤ 13/5 ∧ 4+r^2 ≤ a := by
  constructor
  · intro h
    have hs := at_start h
    rw [weak,gap_ends.1] at hs
    obtain ⟨d,hd,hg,he⟩ := at_flat h
    rw [weak,gap_flat,sq_le_sq₀ (by linarith : 0 ≤ 1+r) (by linarith : 0 ≤ 1+d)] at hg
    exact ⟨hs,le_trans (add_le_add_right ((sq_le_sq₀ hr hd).mpr (by linarith)) 4) he⟩
  rintro ⟨cap,en⟩
  refine lift (displacement r) (continuous_displacement r) (displacement_ends r).1
    (displacement_ends r).2 ?_
  exact fun p hp => ⟨displacement_nonneg hr p,gap_bound hr cap hp.1,
    (energy_bound r hp.2).trans en⟩

theorem strict_iff (hr : 0 ≤ r) :
    Motion (strict r) a ↔ (1+r)^2 < 13/5 ∧ 4+r^2 < a := by
  constructor
  · intro h
    have hs := at_start h
    rw [strict,gap_ends.1] at hs
    obtain ⟨d,hd,hg,he⟩ := at_flat h
    rw [strict,gap_flat,sq_lt_sq₀ (by linarith : 0 ≤ 1+r) (by linarith : 0 ≤ 1+d)] at hg
    have hrd := (sq_lt_sq₀ hr hd).mpr (show r < d by linarith)
    exact ⟨hs,by linarith⟩
  rintro ⟨cap,en⟩
  have lt : r < min (Real.sqrt (13/5) - 1) (Real.sqrt (a-4)) := by
    have l := Real.lt_sqrt_of_sq_lt cap
    exact lt_min (by linarith) (Real.lt_sqrt_of_sq_lt (by linarith))
  obtain ⟨s,hrs,h⟩ := exists_between lt
  obtain ⟨hcap,hen⟩ := lt_min_iff.mp h
  have hs := hr.trans hrs.le
  have sCap : (1+s)^2 < 13/5 :=
    (Real.lt_sqrt (by linarith : 0 ≤ 1+s)).mp (by linarith)
  have sEn := (Real.lt_sqrt hs).mp hen
  have motion := (weak_iff hs (a := a)).mpr ⟨sCap.le,by linarith⟩
  have sep : (1+r)^2 < (1+s)^2 :=
    (sq_lt_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  refine JoinedIn.mono motion ?_
  intro q hq
  exact ⟨hq.1,hq.2.1,sep.trans_le hq.2.2.1,hq.2.2.2⟩

theorem pinned_contact :
    Motion (fun p d => d = 0 ∧ 1 ≤ gap p d) a ↔ 4 ≤ a := by
  constructor
  · intro h
    obtain ⟨d,_,⟨e,_⟩,he⟩ := at_flat h
    simpa [e] using he
  intro ha
  refine lift (fun _ => 0) continuous_const rfl rfl ?_
  intro p hp
  exact ⟨le_rfl,⟨rfl,clearance hp.1 le_rfl⟩,by simpa using hp.2.trans ha⟩

theorem pinned_strict : ¬ Motion (fun p d => d = 0 ∧ 1 < gap p d) a := by
  intro h
  obtain ⟨d,_,⟨e,hg⟩,_⟩ := at_flat h
  norm_num [gap_flat,e] at hg

theorem sliding_strict :
    Motion (fun p d => 1 < gap p d) a ↔ 4 < a := by
  have h := (strict_iff (r := 0) le_rfl (a := a))
  unfold strict at h
  norm_num at h
  exact h

assert_kernel_only displacement_sq
assert_kernel_only gap_bound
assert_kernel_only energy_bound
assert_kernel_only weak_iff
assert_kernel_only strict_iff
assert_kernel_only pinned_contact
assert_kernel_only pinned_strict
assert_kernel_only sliding_strict

end TetraStereo.Combinatorics.Universal.Cell.Obstacle
