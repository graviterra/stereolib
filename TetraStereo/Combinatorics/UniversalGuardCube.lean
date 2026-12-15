import TetraStereo.Combinatorics.UniversalGuardCap
import TetraStereo.Combinatorics.UniversalGuardSeries

/-! # A continuous choice of the eight-site drawing through a square -/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open Filter Site HexagonStrip
open scoped Topology

abbrev Input := ℝ × ℝ
def origin : Input := (1,0)
def m (z : Input) := Real.sqrt ((1+z.1^2+2*z.2*z.1)/2)
def rad (z : Input) := (3-m z^2)/2
def s (z : Input) := (m z - Real.sqrt (rad z))/3
def c (z : Input) := m z - 2*s z
def q (z : Input) := (1+z.2*z.1)/m z
def pose (z : Input) := build (m z) (c z) (s z) (q z)
def cube := layout 1 1 0 1 0 1 0 1

@[simp] theorem m0 : m origin = 1 := by norm_num [origin,m]
@[simp] theorem rad0 : rad origin = 1 := by norm_num [rad]
@[simp] theorem s0 : s origin = 0 := by norm_num [s]
@[simp] theorem c0 : c origin = 1 := by norm_num [c]
@[simp] theorem q0 : q origin = 1 := by rw [q,m0]; norm_num [origin]
@[simp] theorem d0 : disc 1 1 1 = 1 := by norm_num [disc]
theorem pose0 : pose origin = cube := by
  norm_num [pose,build,cube,liftK,liftH]

theorem cube_injective : Function.Injective cube := by
  have h : R ≠ 0 := Rpos.ne'
  intro i j e
  have x := congrArg (fun v : V => v 0) e
  have y := congrArg (fun v : V => v 1) e
  have z := congrArg (fun v : V => v 2) e
  have third (a b c : ℝ) : ![a,b,c] (2 : Fin 3) = c := rfl
  have xyz := And.intro x (And.intro y z)
  cases i <;> cases j <;> first | rfl | norm_num [cube,layout,pt,h,third] at xyz <;> linarith [Rpos]

theorem pt_cont {Z : Type} [TopologicalSpace Z] {z : Z} {a b d : Z → ℝ}
    (ha : ContinuousAt a z) (hb : ContinuousAt b z) (hd : ContinuousAt d z) :
    ContinuousAt (fun u => pt (a u) (b u) (d u)) z := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · exact continuousAt_const.mul ha
  · exact hb
  exact continuousAt_const.mul hd

theorem cm : ContinuousAt m origin := by unfold m; fun_prop
theorem cr : ContinuousAt rad origin := by have := cm; unfold rad; fun_prop
theorem cs : ContinuousAt s origin := by
  have a := cm
  have b := cr
  unfold s
  fun_prop
theorem cc : ContinuousAt c origin := cm.sub (continuousAt_const.mul cs)
theorem cq : ContinuousAt q origin :=
  ContinuousAt.div (by fun_prop : ContinuousAt (fun z : Input => 1+z.2*z.1) origin)
    cm (by simp)

theorem pose_cont : ContinuousAt pose origin := by
  have a := cm
  have b := cs
  have d := cc
  have e := cq
  have h : ContinuousAt (fun z => liftH (m z) (c z-s z) (q z)) origin := by
    unfold liftH disc; fun_prop (disch := norm_num)
  have j : ContinuousAt (fun z => liftH (m z) (c z-s z) (m z)) origin := by
    unfold liftH disc; fun_prop (disch := norm_num)
  apply continuousAt_pi.mpr
  rintro (_|_|_|_|_|_|_|_) <;> simp only [pose,build,layout,liftK] <;>
    apply pt_cont <;> fun_prop

theorem data_near : ∀ᶠ z in 𝓝 origin, Data (m z) (c z) (s z) (q z) z.1 z.2 := by
  have a := cm
  have b := cs
  have d := cc
  have e := cq
  have t : ContinuousAt (fun z : Input => (1+z.1^2+2*z.2*z.1)/2) origin := by fun_prop
  have f : ContinuousAt (fun z => disc (m z) (c z-s z) (q z)) origin := by
    unfold disc; fun_prop
  have g : ContinuousAt (fun z => disc (m z) (c z-s z) (m z)) origin := by
    unfold disc; fun_prop
  filter_upwards [t.eventually (Ioi_mem_nhds (by norm_num [origin] :
      (0:ℝ) < (1+origin.1^2+2*origin.2*origin.1)/2)),
    cr.eventually (Ioi_mem_nhds (by simp : 0 < rad origin)),
    f.eventually (Ioi_mem_nhds (by simp : 0 < disc (m origin) (c origin-s origin) (q origin))),
    g.eventually (Ioi_mem_nhds (by simp : 0 < disc (m origin) (c origin-s origin) (m origin)))]
    with z hz hr hf hg
  have hm : 0 < m z := Real.sqrt_pos.mpr hz
  have eq := Real.sq_sqrt (le_of_lt (show 0 < rad z from hr))
  rw [rad] at eq
  refine ⟨?_,?_,?_,?_,le_of_lt hf,le_of_lt hg⟩
  · unfold c s rad
    linarith only [eq]
  · unfold c; ring
  · rw [m,Real.sq_sqrt (le_of_lt hz)]
    ring
  exact mul_div_cancel₀ _ hm.ne'

assert_kernel_only cube_injective
assert_kernel_only pose0
assert_kernel_only pose_cont
assert_kernel_only data_near
end TetraStereo.Combinatorics.Universal.Guard.Bridge
