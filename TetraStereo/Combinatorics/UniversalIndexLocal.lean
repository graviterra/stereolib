import TetraStereo.Combinatorics.UniversalIndexSide

/-!
# Doubled local Cauchy index and invariance under polynomial reduction

Only a pole contributes. Divisibility by the full local denominator factor
means the singularity is removable. This test also gives zero when the
numerator vanishes identically. At a pole the jump in sign of the product
is the doubled contribution. Positive scaling and adding a polynomial
multiple of the denominator preserve both the test and the contribution.
-/

namespace TetraStereo.Combinatorics.UniversalIndex

open Polynomial Universal
open scoped Classical

noncomputable section

def contribution (n d : ℝ[X]) (x : ℝ) : ℤ :=
  if (X - C x)^d.rootMultiplicity x ∣ n then 0 else jump (n*d) x

def index (n d : ℝ[X]) : ℤ :=
  ∑ x ∈ d.roots.toFinset, contribution n d x

@[simp] theorem index_zero_left (d : ℝ[X]) : index 0 d = 0 := by
  simp [index,contribution]

@[simp] theorem index_zero_right (n : ℝ[X]) : index n 0 = 0 := by
  simp [index]

theorem contribution_regular (n d : ℝ[X]) (x : ℝ) (h : d.eval x ≠ 0) :
    contribution n d x = 0 := by
  have he : d.rootMultiplicity x = 0 := rootMultiplicity_eq_zero h
  simp [contribution,he]

private theorem tie (n d : ℝ[X]) (x : ℝ) (hn : n ≠ 0) (hd : d ≠ 0)
    (he : n.rootMultiplicity x = d.rootMultiplicity x) : jump (n*d) x = 0 := by
  obtain ⟨a,ha,hax⟩ := factor n hn x
  obtain ⟨b,hb,hbx⟩ := factor d hd x
  rw [he] at ha
  have hp : n*d = (X-C x)^(2*d.rootMultiplicity x) * (a*b) := by
    calc
      n*d = ((X-C x)^d.rootMultiplicity x * a) * ((X-C x)^d.rootMultiplicity x * b) :=
        congrArg₂ (· * ·) ha hb
      _ = _ := by rw [two_mul,pow_add]; ring
  have hx : (a*b).eval x ≠ 0 := by rw [eval_mul]; exact mul_ne_zero hax hbx
  rw [hp,jump_mul_regular _ _ _ hx,jump_pow,pow_mul]
  norm_num

theorem local_reciprocity (n d : ℝ[X]) (x : ℝ) (hn : n ≠ 0) (hd : d ≠ 0) :
    contribution n d x + contribution d n x = jump (n*d) x := by
  unfold contribution
  rw [← le_rootMultiplicity_iff hn,← le_rootMultiplicity_iff hd,mul_comm d n]
  rcases lt_trichotomy (n.rootMultiplicity x) (d.rootMultiplicity x) with hl|he|hg
  · simp [hl.le,not_le.mpr hl]
  · simp [he,tie n d x hn hd he]
  · simp [hg.le,not_le.mpr hg]

private theorem pole_sign (n d a : ℝ[X]) (x c : ℝ) (hc : 0 < c)
    (h : ¬ (X-C x)^d.rootMultiplicity x ∣ n) :
    jump ((C c * n + a*d)*d) x = jump (n*d) x := by
  have hn : n ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  have hlt := lt_of_not_ge ((le_rootMultiplicity_iff hn).not.mpr h)
  let k := n.rootMultiplicity x
  obtain ⟨q,hq,hx⟩ := factor n hn x
  obtain ⟨r,hr⟩ := (pow_dvd_pow (X-C x) (show k+1 ≤ d.rootMultiplicity x from hlt)).trans
    (d.pow_rootMultiplicity_dvd x)
  let u := (X-C x)^k * d
  let v := C c * q + a * (X-C x) * r
  have h1 : n*d = u*q := by
    change n = (X-C x)^k * q at hq
    rw [hq]
    unfold u
    ring
  have h2 : (C c*n + a*d)*d = u*v := by
    change n = (X-C x)^k * q at hq
    unfold u v
    rw [hq,hr,pow_succ]
    ring
  have hv : v.eval x = c * q.eval x := by simp [v]
  have hv' : v.eval x ≠ 0 := hv.symm ▸ mul_ne_zero hc.ne' hx
  rw [h1,h2,jump_mul_regular _ _ _ hx,jump_mul_regular _ _ _ hv',hv,sign_mul,
    Universal.sign_pos hc,one_mul]

theorem contribution_replace (n d a : ℝ[X]) (x c : ℝ) (hc : 0 < c) :
    contribution (C c*n + a*d) d x = contribution n d x := by
  have hu : IsUnit (C c : ℝ[X]) := (isUnit_iff_ne_zero.mpr hc.ne').map C
  unfold contribution
  rw [dvd_add_left (dvd_mul_of_dvd_right (d.pow_rootMultiplicity_dvd x) a),
    hu.dvd_mul_left]
  split
  · rfl
  exact pole_sign n d a x c hc ‹_›

theorem replace (n d a : ℝ[X]) (c : ℝ) (hc : 0 < c) :
    index (C c*n + a*d) d = index n d := by
  unfold index
  exact Finset.sum_congr rfl (fun x _ => contribution_replace n d a x c hc)

assert_kernel_only local_reciprocity
assert_kernel_only index_zero_left
assert_kernel_only index_zero_right
assert_kernel_only replace

end

end TetraStereo.Combinatorics.UniversalIndex
