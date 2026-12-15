import TetraStereo.Combinatorics.UniversalHingeTolerance

/-!
# Every uniform noncollinear bridge angle gives the unit-distance problem

The equivalence uses injective unit-distance drawings with unconstrained
nonedges. Virtual unit edges may cross. Each actual pair of unit bonds
in the lifted drawing has the same specified cosine.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

open UniversalStereo
namespace Tolerance

variable {I : Type}

def UnitDistance (E : List (I × I)) :=
  ∃ p : I → V, Function.Injective p ∧ ∀ e ∈ E, ‖p e.1-p e.2‖ = 1

def fixed (k : ℚ) (e : I × I) : Linkage I := ⟨e.1,e.2,1,.exactly k⟩

theorem fixed_iff (k : ℚ) (e : I × I) (p : I → V) :
    (fixed k e).SpanFits p ↔ 0 < ‖p e.1-p e.2‖ ∧ ‖p e.1-p e.2‖ < 2 ∧
      ‖p e.1-p e.2‖^2 = 2*(1-(k:ℝ)) := by
  simp only [fixed,Linkage.SpanFits,Band.exactly_iff,Linkage.angle,Rat.cast_one,
    one_pow,mul_one]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

variable [Fintype I] [DecidableEq I]

theorem fixed_angle_iff (E : List (I × I)) (k : ℚ) (lo : -1 < k) (hi : k < 1) :
    (∃ p, Linkage.Drawing (E.map (fixed k)) p) ↔ UnitDistance E := by
  let d := Real.sqrt (2*(1-(k:ℝ)))
  have l : (-1:ℝ) < k := by exact_mod_cast lo
  have r : (k:ℝ) < 1 := by exact_mod_cast hi
  have sq : d^2 = 2*(1-(k:ℝ)) := Real.sq_sqrt (by linarith)
  have nz : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have cap : d < 2 := by nlinarith
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨inj,m⟩ := (Linkage.drawing_iff _ _).mp h
    refine ⟨fun i => d⁻¹ • p i,fun _ _ eq => inj (smul_right_injective _ (inv_ne_zero nz.ne') eq),?_⟩
    intro e he
    have t := ((fixed_iff k e p).mp (m _ (List.mem_map.mpr ⟨e,he,rfl⟩))).2.2
    have v : ‖p e.1-p e.2‖ = d := by nlinarith [norm_nonneg (p e.1-p e.2)]
    rw [← smul_sub,norm_smul,v,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr nz),inv_mul_cancel₀ nz.ne']
  rintro ⟨p,inj,m⟩
  refine ⟨fun i => d • p i,(Linkage.drawing_iff _ _).mpr
    ⟨fun _ _ eq => inj (smul_right_injective _ nz.ne' eq),?_⟩⟩
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  rw [fixed_iff,← smul_sub,norm_smul,m e he,mul_one,Real.norm_eq_abs,abs_of_pos nz]
  exact ⟨nz,cap,sq⟩

theorem exact_tetrahedral_iff (E : List (I × I)) :
    (∃ p, Linkage.Drawing (E.map (tol 0)) p) ↔ UnitDistance E := by
  have eq : tol (I:=I) 0 = fixed (-1/3) := by
    funext e
    simp [tol,fixed,Band.closed,Band.exactly]
  rw [eq]
  exact fixed_angle_iff E _ (by norm_num) (by norm_num)

assert_kernel_only fixed_iff
assert_kernel_only fixed_angle_iff
assert_kernel_only exact_tetrahedral_iff
end Tolerance
end
end TetraStereo.Combinatorics.Universal.Hinge
