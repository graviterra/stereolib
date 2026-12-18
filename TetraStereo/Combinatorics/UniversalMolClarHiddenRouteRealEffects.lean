import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteLaboratory

/-! # A four-row real refinement of each real one-spin POVM effect -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {V Z : Type*} [Fintype Z]

def RealPOVM (M : Z → Quantum.Obs Bool) :=
  POVM M ∧ ∀ z x y, (M z x y).im = 0

def RealEffects (M : V → Z → Quantum.Obs Bool) := ∀ i, RealPOVM (M i)

abbrev Component := Fin 2 × Bool

def piece (z : ℂ) (t : Bool) : ℂ := ((if t then z.im else z.re : ℝ) : ℂ)

theorem piece_real (z : ℂ) (t) : conj (piece z t) = piece z t := Complex.conj_ofReal _

theorem piece_sum (x y : ℂ) :
    (∑ b, conj (piece x b) * piece y b) = (((conj x*y).re : ℝ) : ℂ) := by
  rw [Fintype.sum_bool,piece_real,piece_real]
  simp [piece,Complex.mul_re,add_comm]

def realRows (M : Z → Quantum.Obs Bool) (p : Z × Component) (x : Bool) :=
  piece (convertRows M (p.1,p.2.1) x) p.2.2

theorem realRows_sum {M : Z → Quantum.Obs Bool} (h : RealPOVM M) (z x y) :
    M z x y = ∑ t : Component, conj (realRows M (z,t) x) * realRows M (z,t) y := by
  have e := (convertRows_spec h.1).2 z x y
  have p : M z x y = ((M z x y).re : ℂ) := by
    apply Complex.ext <;> simp [h.2]
  calc
    _ = ((M z x y).re : ℂ) := p
    _ = _ := by simp only [e,Complex.re_sum,Complex.ofReal_sum,Fintype.sum_prod_type,
                    realRows,piece_sum]

theorem realRows_frame {M : Z → Quantum.Obs Bool} (h : RealPOVM M) : Frame (realRows M) := by
  intro x y
  rw [Fintype.sum_prod_type]
  simp only [←realRows_sum h]
  have t := congrFun (congrFun h.1.2 x) y
  by_cases xy : x = y <;> simpa only [sum_apply,Quantum.eye,xy,↓reduceIte] using t

def expandRows (M : V → Z → Quantum.Obs Bool) (i : V) := realRows (M i)

theorem expanded_real (M : V → Z → Quantum.Obs Bool) (h : RealEffects M) :
    RealFrames (expandRows M) :=
  ⟨fun i => realRows_frame (h i),fun _ _ _ => piece_real _ _⟩

assert_kernel_only realRows_sum
assert_kernel_only expanded_real

end
end TetraStereo.Clar.Hidden
