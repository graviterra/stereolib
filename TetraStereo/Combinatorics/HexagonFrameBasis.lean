import TetraStereo.Combinatorics.HexagonFrame
import TetraStereo.Combinatorics.HexagonNormal

/-!
# A regular tetrahedron gives a spatial frame

The three inner products against a tetrahedral triple determine any vector
of three-space. A fourth ray is determined by the first three. The three
opposite spans of a ring distinguish its chair and its possible pole pairs.
-/

namespace TetraStereo.Combinatorics.HexagonFrame

open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {a b c : V}

theorem dot_from_span {u v : V} (hu : ‖u‖^2 = 1) (hv : ‖v‖^2 = 1)
    (huv : ‖u-v‖^2 = 8/3) : ⟪u,v⟫_ℝ = -1/3 := by
  rw [norm_sub_sq_real] at huv
  linarith only [huv, hu, hv]

theorem Tetra.of_spans (ha : ‖a‖^2 = 1) (hb : ‖b‖^2 = 1) (hc : ‖c‖^2 = 1)
    (hab : ‖a-b‖^2 = 8/3) (hac : ‖a-c‖^2 = 8/3) (hbc : ‖b-c‖^2 = 8/3) :
    Tetra a b c :=
  ⟨ha,hb,hc,dot_from_span ha hb hab,dot_from_span ha hc hac,dot_from_span hb hc hbc⟩

theorem Tetra.ba (h : Tetra a b c) : ⟪b,a⟫_ℝ = -1/3 := (real_inner_comm _ _).trans h.ab
theorem Tetra.ca (h : Tetra a b c) : ⟪c,a⟫_ℝ = -1/3 := (real_inner_comm _ _).trans h.ac
theorem Tetra.cb (h : Tetra a b c) : ⟪c,b⟫_ℝ = -1/3 := (real_inner_comm _ _).trans h.bc

theorem Tetra.flip (h : Tetra a b c) : Tetra b a c :=
  ⟨h.bb,h.aa,h.cc,h.ba,h.bc,h.ac⟩

theorem Tetra.fourth (h : Tetra a b c) : Tetra a b (fourth a b c) := by
  refine ⟨h.aa,h.bb,?_,h.ab,?_,?_⟩ <;>
    simp only [HexagonFrame.fourth, norm_neg, norm_add_sq_real, inner_neg_right,
      inner_add_right, inner_add_left, real_inner_self_eq_norm_sq, h.ab, h.ac, h.bc,
      h.ba, h.aa, h.bb, h.cc] <;> norm_num

theorem fourth_involutive (a b c : V) : fourth a b (fourth a b c) = c := by
  unfold fourth
  abel

private theorem inner_explicit (u v : V) :
    ⟪u,v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem Tetra.det_sq (h : Tetra a b c) : det a b c ^ 2 = 16/27 := by
  have hd : ⟪c,cp a b⟫_ℝ = det a b c := by
    simp [inner_explicit, cp, det]
    ring
  have ht := cp_norm c (cp a b)
  rw [hd, triple_cp, h.ca, h.cb, h.cc, norm_sub_sq_real,
      real_inner_smul_right, real_inner_smul_left, h.ab] at ht
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, h.aa, h.bb] at ht
  have hu := cp_norm a b
  rw [h.aa,h.bb,h.ab] at hu
  linarith only [ht,hu]

theorem Tetra.det_ne (h : Tetra a b c) : det a b c ≠ 0 := by
  intro e
  have hs := h.det_sq
  rw [e] at hs
  norm_num at hs

set_option maxHeartbeats 600000 in
theorem cofactor_expansion (a b c z : V) :
    det a b c • z = ⟪a,z⟫_ℝ • cp b c + ⟪b,z⟫_ℝ • cp c a + ⟪c,z⟫_ℝ • cp a b := by
  ext i
  fin_cases i <;> simp [det, cp, inner_explicit] <;> ring

theorem Tetra.ext_inner (h : Tetra a b c) {v w : V}
    (ha : ⟪a,v⟫_ℝ = ⟪a,w⟫_ℝ) (hb : ⟪b,v⟫_ℝ = ⟪b,w⟫_ℝ)
    (hc : ⟪c,v⟫_ℝ = ⟪c,w⟫_ℝ) : v = w := by
  have hz : det a b c • (v-w) = 0 := by
    rw [smul_sub, cofactor_expansion, cofactor_expansion, ha, hb, hc, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left h.det_ne)

theorem Tetra.opposites (h : Tetra a b c) (i : Bool) :
    ‖distal a b c i‖^2 = (if i then 25/9 else 11/3) ∧
    ‖a-(b-c)‖^2 = 11/3 ∧ ‖b-(a-c)‖^2 = 11/3 := by
  cases i <;>
    simp only [distal, Bool.false_eq_true, if_false, if_true, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, norm_sub_sq_real, norm_add_sq_real, inner_sub_right,
      inner_add_left, h.ab, h.ba, h.ac, h.bc, h.aa, h.bb, h.cc] <;> norm_num

theorem Tetra.c_fourth (h : Tetra a b c) : ⟪c,HexagonFrame.fourth a b c⟫_ℝ = -1/3 := by
  rw [HexagonFrame.fourth, inner_neg_right, inner_add_right, inner_add_right, h.ca, h.cb,
    real_inner_self_eq_norm_sq, h.cc]
  norm_num

/-- Two specified rays have just two possible tetrahedral neighbours. -/
theorem Tetra.complete {d : V} (h : Tetra a b c) (h' : Tetra a b d) :
    d = c ∨ d = HexagonFrame.fourth a b c := by
  let t : ℝ := (3 * ⟪c,d⟫_ℝ + 1) / 4
  have hd : d = t • c + (1-t) • HexagonFrame.fourth a b c := by
    apply h.ext_inner <;> rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    · rw [h'.ac, h.ac, h.fourth.ac]
      ring
    · rw [h'.bc, h.bc, h.fourth.bc]
      ring
    · rw [real_inner_self_eq_norm_sq, h.cc, h.c_fourth]
      dsimp [t]
      ring
  have he := h'.cc
  rw [hd, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h.c_fourth,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, h.cc, h.fourth.cc] at he
  have ht : t * (1-t) = 0 := by linarith only [he]
  rcases mul_eq_zero.mp ht with h₀|h₁
  · right
    simpa only [h₀, zero_smul, sub_zero, one_smul, zero_add] using hd
  · left
    simpa only [(sub_eq_zero.mp h₁).symm, one_smul, sub_self, zero_smul, add_zero] using hd

assert_kernel_only Tetra.complete
assert_kernel_only Tetra.of_spans
assert_kernel_only Tetra.fourth
assert_kernel_only Tetra.det_sq
assert_kernel_only Tetra.ext_inner
assert_kernel_only Tetra.opposites

end
end TetraStereo.Combinatorics.HexagonFrame
