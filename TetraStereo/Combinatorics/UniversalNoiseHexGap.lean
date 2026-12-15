import TetraStereo.Combinatorics.UniversalNoiseHexReconstruct
import TetraStereo.Combinatorics.UniversalNoiseHexEnvelope
import TetraStereo.Combinatorics.UniversalNoiseHexCases
import TetraStereo.Combinatorics.UniversalNoiseHexBound

/-! # Separation of the central and noncentral six-ring families -/
namespace TetraStereo.Combinatorics.Universal.Noise.Hex
open HexagonStrip Set
noncomputable section


abbrev Reading := Fin 3 → ℝ
def center (q : ℝ) : Reading := fun _ => q+1
def central (p : Fin 6 → V) := ∀ i j, centers p i = centers p j
def flexible (q : ℝ) := {v : Reading | v ≠ center q ∧ ∃ p, Cycle q p ∧ obs p = v}
def width (q : ℝ) := q*(3-q)
def deficit (q : ℝ) (v : Reading) (i : Fin 3) := q+1-v i

variable {q a b c : ℝ} {p : Fin 6 → V} {v : Reading}

theorem Cycle.central_iff (h : Cycle q p) : central p ↔ obs p = center q := by
  rw [← obs_halves]
  constructor
  · exact fun e => funext (h.frame.central e)
  intro e i j
  by_cases eq : i = j
  · rw [eq]
  have g := h.frame.mid_sq i j eq
  simp only [e,center] at g
  have sq : ‖centers p i-centers p j‖^2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp sq))

theorem of_pattern (m : ∃ x u, Pattern q x u a b c) :
    ∃ p, Cycle q p ∧ obs p = ![a,b,c] := by
  rw [image_iff]
  obtain ⟨x,u,h,i,j,l⟩ := m
  refine ⟨x,u,h,?_⟩
  funext t
  fin_cases t
  · exact i
  · exact j
  exact l

theorem flexible_iff :
    v ∈ flexible q ↔ ∃ p, Cycle q p ∧ ¬ central p ∧ obs p = v := by
  constructor
  · rintro ⟨n,p,h,rfl⟩
    exact ⟨p,h,mt h.central_iff.mp n,rfl⟩
  rintro ⟨p,h,n,rfl⟩
  exact ⟨mt h.central_iff.mpr n,p,h,rfl⟩

theorem gap_rules (lo : 1 < q) (hv : v ∈ flexible q) :
    let a := deficit q v 0
    let b := deficit q v 1
    let c := deficit q v 2
    0 ≤ a+b ∧ 0 ≤ b+c ∧ 0 ≤ c+a ∧ a*b+b*c+c*a=0 ∧
      4*(3-q)*q^2 - 4*q*(a+b+c) - a*b*c=0 := by
  obtain ⟨n,ok⟩ := hv
  obtain ⟨m,u,g,rfl⟩ := (image_iff q v).mp ok
  dsimp only [deficit]
  rcases g.split lo with same | ⟨prod,area⟩
  · exact (n (funext same)).elim
  have line : (q+1-d u 0)*(q+1-d u 1)+(q+1-d u 1)*(q+1-d u 2)+
      (q+1-d u 2)*(q+1-d u 0) = 0 := by
    linear_combination area/4
  refine ⟨by linarith only [g.slack 0 1 (by decide)],
    by linarith only [g.slack 1 2 (by decide)],by linarith only [g.slack 2 0 (by decide)],line,?_⟩
  linear_combination prod - (q+1)*line

variable (lo : 1 < q) (hi : q < 3)
include lo hi

theorem width_pos : 0 < width q :=
  mul_pos (zero_lt_one.trans lo) (sub_pos.mpr hi)

theorem center_mem : ∃ p, Cycle q p ∧ obs p = center q := by
  obtain ⟨p,g,h⟩ := of_pattern (chair lo hi)
  refine ⟨p,g,h.trans ?_⟩
  funext i
  fin_cases i <;> rfl

theorem twist_mem :
    ![q+1+General.k q/2,q+1-General.k q,q+1-General.k q] ∈ flexible q := by
  refine ⟨?_,of_pattern (twist lo hi (General.k_pos lo hi) (General.k_lt lo hi)
    (General.k_sq lo hi))⟩
  intro e
  have h : q+1-General.k q = q+1 := congrFun e 1
  linarith only [h,General.k_pos lo hi]

theorem boat_mem : ![q+1,q+1,q+1-width q] ∈ flexible q := by
  rw [show q+1-width q = (q-1)^2 by unfold width; ring]
  refine ⟨?_,of_pattern (boat lo hi)⟩
  intro e
  have h : (q-1)^2 = q+1 := congrFun e 2
  have w := width_pos lo hi
  unfold width at w
  linarith only [h,w]

theorem short_chord (hv : v ∈ flexible q) : ∃ i, General.k q ≤ q+1-v i := by
  obtain ⟨a,b,c,d,e⟩ := gap_rules lo hv
  rcases General.lower lo hi a b c d e with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  exact ⟨2,h⟩

theorem range_chord (hv : v ∈ flexible q) : ∃ i j, width q ≤ |v i-v j| := by
  obtain ⟨a,b,c,d,e⟩ := gap_rules lo hv
  have g := General.range_gap lo hi a b c d e
  simp only [deficit,sub_sub_sub_cancel_left] at g
  rcases g with h|h|h
  · exact ⟨1,0,h⟩
  · exact ⟨2,1,h⟩
  exact ⟨0,2,h⟩

assert_kernel_only Cycle.central_iff
assert_kernel_only of_pattern
assert_kernel_only flexible_iff
assert_kernel_only gap_rules
assert_kernel_only width_pos
assert_kernel_only center_mem
assert_kernel_only twist_mem
assert_kernel_only boat_mem
assert_kernel_only short_chord
assert_kernel_only range_chord
end
end TetraStereo.Combinatorics.Universal.Noise.Hex
