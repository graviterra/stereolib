import TetraStereo.Engine.RingRotorSplitBiasNewFinitePanel

/-! # Identity of the exact binary log observation with the prefix precision algorithm -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open Resolution
namespace Panel
open SplitExit Extrema
variable {N M : ℕ} {α L c : ℝ} {w : Word N} {f : ℝ → ℝ} {τ : ℕ → ℝ}

def jumps (w : Word N) (j : ℕ) := if h : j < N then signAt ⟨j,h⟩ w else 0

def height (w : Word N) (j : ℕ) := walk (jumps w) j

theorem height_zero (w : Word N) : height w 0 = 0 := by simp [height,walk,word]
theorem height_step (w : Word N) (j : ℕ) :
    height w (j+1) = height w j + jumps w j := walk_step ..

theorem binary_rows (hα : 0 < α) (w : Word N) :
    binaryList α hα w =
      (word (jumps w) N).map (fun x => (⟨exp x,α,exp_pos x,hα⟩ : Inverse.Pair)) := by
  apply List.ext_getElem
  · simp [binaryList,word]
  intro i hi _
  have hi' : i < N := by simpa [binaryList] using hi
  simp [binaryList,binaryRow,word,jumps,hi',signAt]

theorem energy_identity (hα : 0 < α) (L c : ℝ) (w : Word N) :
    single α hα L c w =
      log (Response.Clock.read α (height w) (some N) (exp (2*(c*L)))) / (2*L) := by
  rw [single,Inverse.energyReading,binary_rows,show -(2*L)*c = -(2*(c*L)) by ring]
  unfold height
  rw [Response.Clock.as_record,record,finiteJ]
  congr 2
  generalize word (jumps w) N = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,Inverse.record,Inverse.add,Bridge.info,ih]

assert_kernel_only energy_identity
end Panel
end TetraStereo.Engine.RingSaddle.Wiener
