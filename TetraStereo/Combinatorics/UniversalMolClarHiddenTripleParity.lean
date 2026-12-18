import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleParity
import TetraStereo.Combinatorics.UniversalMolClarHiddenTripleBalance

/-! # A real laboratory scheme with maximal phase signal -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Triple
open scoped Classical ComplexConjugate
noncomputable section
variable {I J : Type*} {n m : ℕ} (l : Layout I J n) {q : Scheme Site (m+1)}

theorem swing_exact {x y : ℂ} (a : conj x = x) (b : conj y = y)
    (h : Complex.normSq x = Complex.normSq y) :
    swing x y = (Complex.normSq y : ℂ) := by
  by_cases t : x = 0
  · simp [swing,←h,t]
  rw [swing,mul_pow,Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self,
    a,b,sq,sq]
  apply (div_eq_iff (mul_ne_zero t t)).mpr
  ring

theorem fourth_data : PhaseData realCircuit 1 := by
  refine ⟨realCircuit_valid,parity_equal,parity_total true,?_⟩
  have s (z) : swing (localAmp realCircuit false z) (localAmp realCircuit true z) =
      (Complex.normSq (Triple.parity true z) : ℂ) :=
    swing_exact (parity_real false z) (parity_real true z) (parity_equal z)
  simp only [s,←Complex.ofReal_sum,parity_total]

theorem Layout.run_real (h : q.Reality) : (l.runs q).Reality := by
  intro z i a b
  obtain ⟨⟨k,j⟩|⟨k,j⟩,rfl⟩ := l.sites.surjective i
  · rw [←l.head_eq ((l.runs q).setting z),l.run_setting]
    exact h _ _ _ _
  rw [←l.rest_eq ((l.runs q).setting z),l.run_setting]
  cases b <;> simp [spectator,embed]

theorem Layout.simultaneous_real (h : q.Reality) : (l.simultaneous q).Reality := by
  rintro z (i|i) a b <;> cases b <;>
    simp only [simultaneous,changeGauge,gauge,Sum.elim_inl,Sum.elim_inr,
      Bool.false_eq_true,↓reduceIte,map_neg,l.run_real h _ _ _ _]

assert_kernel_only fourth_data
assert_kernel_only Layout.simultaneous_real

end
end TetraStereo.Clar.Hidden
