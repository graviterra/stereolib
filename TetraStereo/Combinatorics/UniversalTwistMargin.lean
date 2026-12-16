import TetraStereo.Combinatorics.UniversalTwistSupport
import TetraStereo.Combinatorics.UniversalTwistCone

/-! # Exact worst-carrier alignment with one common plane

The axis and normalized transverse normals live in three dimensions.
A positive alignment is required even at zero requested squared margin.
-/
namespace TetraStereo.Combinatorics.Universal.Twist
open HexagonStrip
open scoped InnerProductSpace

variable {ι : Type} {axis : V} {U : ι → V} {q : ℝ}

def Align (axis : V) (U : ι → V) (q : ℝ) : Prop :=
  ∃ d : V, ⟪axis,d⟫_ℝ = 0 ∧ ‖d‖ = 1 ∧
    ∀ i, 0 < ⟪d,U i⟫_ℝ ∧ q ≤ ⟪d,U i⟫_ℝ^2

def Pairs (U : ι → V) (q : ℝ) : Prop :=
  ∀ i j, -1 < ⟪U i,U j⟫_ℝ ∧ 2*q-1 ≤ ⟪U i,U j⟫_ℝ

theorem Align.support (h : Align axis U q) : Support axis U := by
  obtain ⟨d,p,_,a⟩ := h
  exact ⟨d,p,fun i => (a i).1⟩

theorem Align.pairs (h : Align axis U q) (norm : ∀ i, ‖U i‖ = 1) :
    Pairs U q := by
  obtain ⟨d,_,dn,k⟩ := h
  intro i j
  have e := real_inner_le_norm d (U i+U j)
  rw [dn,one_mul,inner_add_right] at e
  have p := (k i).1
  have r := (k j).1
  have a := pow_le_pow_left₀ (add_pos p r).le e 2
  rw [norm_add_sq_real,norm,norm] at a
  have b : q ≤ ⟪d,U i⟫_ℝ * ⟪d,U j⟫_ℝ := by
    rcases le_total ⟪d,U i⟫_ℝ ⟪d,U j⟫_ℝ with l|l
    · exact (k i).2.trans (by rw [sq]; gcongr)
    exact (k j).2.trans (by rw [sq]; gcongr)
  constructor
  · linarith only [a,sq_pos_of_pos (add_pos p r)]
  linarith only [a,(k i).2,(k j).2,b]

theorem bisect {x y : ι} (norm : ∀ i, ‖U i‖ = 1)
    (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0)
    (valid : -1 < ⟪U x,U y⟫_ℝ)
    (reach : ∀ i, 1 + ⟪U x,U y⟫_ℝ ≤ ⟪U x+U y,U i⟫_ℝ) :
    Align axis U ((1+⟪U x,U y⟫_ℝ)/2) := by
  have e : ‖U x+U y‖^2 = 2*(1+⟪U x,U y⟫_ℝ) := by
    rw [norm_add_sq_real,norm,norm]; ring
  have p : 0 < 1+⟪U x,U y⟫_ℝ := by linarith
  have pos : 0 < ‖U x+U y‖ := by nlinarith [norm_nonneg (U x+U y)]
  refine ⟨‖U x+U y‖⁻¹ • (U x+U y),?_,?_,fun i => ?_⟩
  · rw [real_inner_smul_right,inner_add_right,orth,orth]; ring
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  rw [real_inner_smul_left,← div_eq_inv_mul,div_pow]
  refine ⟨div_pos (p.trans_le (reach i)) pos,?_⟩
  rw [le_div_iff₀ (sq_pos_of_pos pos),e]
  linarith only [pow_le_pow_left₀ p.le (reach i) 2]

variable [Fintype ι] [Nonempty ι]

theorem Support.optimum (h : Support axis U) (ne : axis ≠ 0)
    (norm : ∀ i, ‖U i‖ = 1) (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0) :
    ∃ x y, Align axis U ((1+⟪U x,U y⟫_ℝ)/2) := by
  have s : Align axis U 0 := by
    obtain ⟨d,hd,p⟩ := h
    have pos : 0 < ‖d‖ := by
      apply norm_pos_iff.mpr
      rintro rfl
      obtain ⟨i⟩ := ‹Nonempty ι›
      simpa using p i
    refine ⟨‖d‖⁻¹ • d,?_,?_,fun i => ⟨?_,sq_nonneg _⟩⟩
    · rw [real_inner_smul_right,hd,mul_zero]
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
    rw [real_inner_smul_left]
    exact mul_pos (inv_pos.mpr pos) (p i)
  obtain ⟨x,y,b,hxy⟩ := h.extremes
  refine ⟨x,y,bisect norm orth (s.pairs norm x y).1 ?_⟩
  rcases hxy with pos|flat
  · exact cone norm orth pos b
  have same := collinear norm orth ne flat (fun i => (s.pairs norm x i).1)
  intro i
  rw [same i,same y,inner_add_left,real_inner_self_eq_norm_sq,norm]
  norm_num

omit [Fintype ι] [Nonempty ι] in
theorem Align.weaken (h : Align axis U q) {a : ℝ} (le : a ≤ q) : Align axis U a := by
  obtain ⟨d,p,n,k⟩ := h
  exact ⟨d,p,n,fun i => ⟨(k i).1,le.trans (k i).2⟩⟩

theorem margin (ne : axis ≠ 0)
    (norm : ∀ i, ‖U i‖ = 1) (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0) :
    Align axis U q ↔ Anchor axis U ∧ Pairs U q := by
  refine ⟨fun a => ⟨a.support.anchor,a.pairs norm⟩,?_⟩
  rintro ⟨k,p⟩
  obtain ⟨x,y,a⟩ := (k.support ne norm orth (fun i j => (p i j).1)).optimum ne norm orth
  exact a.weaken (by linarith [(p x y).2])

theorem best_pair (s : Support axis U) (ne : axis ≠ 0)
    (norm : ∀ i, ‖U i‖ = 1) (orth : ∀ i, ⟪axis,U i⟫_ℝ = 0) :
    ∃ x y, (∀ i j, ⟪U x,U y⟫_ℝ ≤ ⟪U i,U j⟫_ℝ) ∧
      IsGreatest {q | Align axis U q} ((1+⟪U x,U y⟫_ℝ)/2) := by
  obtain ⟨x,y,h⟩ := s.optimum ne norm orth
  refine ⟨x,y,fun i j => by linarith [(h.pairs norm i j).2],h,?_⟩
  intro v hv
  change Align axis U v at hv
  linarith [(hv.pairs norm x y).2]

assert_kernel_only Align.pairs
assert_kernel_only bisect
assert_kernel_only Support.optimum
assert_kernel_only margin
assert_kernel_only best_pair
end TetraStereo.Combinatorics.Universal.Twist
