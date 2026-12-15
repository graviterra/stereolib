import TetraStereo.Combinatorics.UniversalOrbitHingeFour

/-!
# A two-parameter family through a regular tetrahedron

The signed volume stays constant and nonzero on the entire plane.
Central inversion in parameter space corresponds to taking a mirror
and exchanging the two permitted sites. Only the origin is achiral.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

open HexagonCage

variable {p q : Fin 4 → V} {a b : ℝ}


def height : ℝ := Real.sqrt (1/2)

def point (a b : ℝ) : Fin 4 → V :=
  ![!₂[1/2+a,height,1/2+b], !₂[0,0,0], !₂[-1/2+a,height,1/2-b], !₂[0,0,1]]

def chart (u : ℝ × ℝ) : XYZ (Fin 4) → ℝ :=
  encode (point u.1 u.2)

theorem height_pos : 0 < height := by unfold height; positivity

theorem height_sq : height^2 = 1/2 := Real.sq_sqrt (by norm_num)

theorem regular (i j : Fin 4) (n : i ≠ j) :
    ‖point 0 0 i-point 0 0 j‖^2 = 1 := by
  fin_cases i <;> fin_cases j <;> try omega
  all_goals simp [normXYZ,point,height_sq] <;> norm_num

theorem volume (a b : ℝ) : volumeAt 1 (point a b) 0 2 3 = height := by
  simp [volumeAt,point,det]
  ring

theorem defects (a b : ℝ) :
    ‖point a b 0-point a b 1‖^2 - ‖point a b 2-point a b 1‖^2 = 2*(a+b) ∧
    ‖point a b 0-point a b 3‖^2 - ‖point a b 2-point a b 3‖^2 = 2*(a-b) := by
  simp [normXYZ,point]
  constructor <;> ring

theorem chiral_iff : Mirror.Chiral mark (chart (a,b)) ↔ (a,b) ≠ (0,0) := by
  apply not_iff_not.mp
  change ¬ Mirror.Chiral mark (encode (point a b)) ↔ ¬ _
  rw [achiral_iff,volume,or_iff_right height_pos.ne',not_not,Prod.mk.injEq]
  obtain ⟨e,f⟩ := defects a b
  constructor
  · rintro ⟨p,q⟩
    constructor <;> linarith only [e,f,p,q]
  rintro ⟨rfl,rfl⟩
  exact ⟨sub_eq_zero.mp (by simpa using e),sub_eq_zero.mp (by simpa using f)⟩

theorem endpoint (a b : ℝ) :
    orbit mark false (chart (-a,-b)) = orbit mark false (-chart (a,b)) := by
  have reflect (i : Fin 4) :
      point (-a) (-b) i 0 = -point a b (swap i) 0 ∧
      point (-a) (-b) i 1 = point a b (swap i) 1 ∧
      point (-a) (-b) i 2 = point a b (swap i) 2 := by
    fin_cases i <;> simp [point] <;> ring_nf
    simp
  have dd (i j : Fin 4) : ‖point (-a) (-b) i - point (-a) (-b) j‖^2 =
      ‖(point a b ∘ swap) i - (point a b ∘ swap) j‖^2 := by
    simp only [normXYZ,PiLp.sub_apply,Function.comp_apply,
      (reflect i).1,(reflect i).2.1,(reflect i).2.2,(reflect j).1,(reflect j).2.1,(reflect j).2.2]
    ring
  rcases Atlas.proper_or_neg dd with m|m
  · have e := ((sameShape_iff 1 _ _).mpr m).2 0 2 3
    rw [volume,volume_swap,volume] at e
    linarith only [e,height_pos]
  exact orbit_proper_iff.mpr ⟨swap,swap_allowed,m⟩

theorem continuous_chart : Continuous chart := by
  apply continuous_pi
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [chart,encode,point] <;> fun_prop

assert_kernel_only regular
assert_kernel_only volume
assert_kernel_only defects
assert_kernel_only chiral_iff
assert_kernel_only endpoint
assert_kernel_only continuous_chart
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
