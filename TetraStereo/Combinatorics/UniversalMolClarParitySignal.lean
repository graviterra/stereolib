import TetraStereo.Combinatorics.UniversalMolClarParityLower
import TetraStereo.Combinatorics.UniversalMolClarSmallPanel

/-! # Stored amplitudes as a family of real readouts -/
namespace TetraStereo.Clar.Matching
open Finset Frame Comparison Parity Metric Filter MeasureTheory
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}

theorem signal_conj (a : Coeff E) : signal E (fun i => conj (a i)) = fun z => conj (signal E a z) := by
  funext z
  simp only [signal_apply,map_sum]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem aligned_back (c : Chart E) {a b : Coeff E} (e : Aligned (signal E a) (signal E b)) :
    Aligned a b := by
  obtain ⟨u,n,h|h⟩ := e
  · exact ⟨u,n,.inl (signal_inj c (by rw [h,map_smul]))⟩
  exact ⟨u,n,.inr (signal_inj c (by rw [h,map_smul,signal_conj]))⟩

theorem normSq_smooth : ContDiff ℝ 1 Complex.normSq := by
  have a : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have b : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  exact (a.mul a).add (b.mul b)

theorem signal_smooth (E : I → I → Prop) : ContDiff ℝ 1 (signal E) :=
  ((signal E).restrictScalars ℝ).toContinuousLinearMap.contDiff

def intensity (E : I → I → Prop) (z : Bits I) : Readout (Drawing E) where
  read a := Complex.normSq (signal E a z)
  smooth := normSq_smooth.comp ((contDiff_apply ℝ ℂ z).comp (signal_smooth E))
  scale u a := by simp [map_smul]
  real a := by rw [signal_conj,Complex.normSq_conj]

def powerRead (E : I → I → Prop) : Readout (Drawing E) where
  read a := energy (signal E a)
  smooth := ContDiff.sum (s := univ) (f := fun z => (intensity E z).read)
    fun z _ => (intensity E z).smooth
  scale u a := by simp [energy,map_smul,mul_sum]
  real a := by simp [energy,signal_conj]

theorem powerRead_pos (c : Chart E) (a : Coeff E) (h : a ≠ 0) : 0 < (powerRead E).read a := by
  obtain ⟨i,p⟩ := Function.ne_iff.mp h
  obtain ⟨z,v⟩ := isolate_value c i
  exact energy_pos (j := z) (u := signal E a) (by rw [v];exact p)

def panelRead (E : I → I → Prop) (A : Finset (Bits I)) (z : A) := intensity E z.val

assert_kernel_only powerRead_pos
assert_kernel_only aligned_back
end
end TetraStereo.Clar.Matching
