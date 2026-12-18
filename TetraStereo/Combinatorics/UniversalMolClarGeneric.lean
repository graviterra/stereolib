import TetraStereo.Combinatorics.UniversalMolClarPanel
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Generic one-axis recovery on the physical sphere

The signal is in stored coordinates (a fixed permutation and
real signs relative to spin amplitudes). Its Euclidean norm is
the physical norm. Probabilities on the unit sphere are just the
coordinate intensities, with no input normalization parameter.
-/
namespace TetraStereo.Clar.Matching
open Finset Comparison Frame MeasureTheory Metric
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}

def realize (E : I → I → Prop) : Coeff E →ₗ[ℂ] EuclideanSpace ℂ (Bits I) :=
  (WithLp.linearEquiv 2 ℂ (Bits I → ℂ)).symm.toLinearMap.comp (signal E)

def carrier (E : I → I → Prop) := LinearMap.range (realize E)

def basis (c : Chart E) : Coeff E ≃ₗ[ℂ] carrier E :=
  LinearEquiv.ofInjective (realize E)
    (fun _ _ h => signal_inj c ((WithLp.linearEquiv 2 ℂ (Bits I → ℂ)).symm.injective h))

def coordinates (c : Chart E) : carrier E ≃L[ℝ] Coeff E :=
  ((basis c).symm.restrictScalars ℝ).toContinuousLinearEquiv

theorem evaluate (c : Chart E) (x : carrier E) : signal E (coordinates c x) = x.val := by
  exact congrArg (fun y : carrier E => (y.val : Bits I → ℂ)) ((basis c).apply_symm_apply x)

theorem unit (x : sphere (0 : carrier E) 1) :
    energy (x.val.val : Bits I → ℂ) = 1 := by
  have e : ‖x.val.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  simp only [energy,Complex.normSq_eq_norm_sq,← EuclideanSpace.norm_sq_eq,e,one_pow]

variable {r : Drawing E} {A : Finset (Bits I)} {T : Finset (Drawing E × Drawing E)}
  {a : Coeff E}

theorem Reads.finite (p : Reads r A T) (f : Full a) :
    ∃ S : Finset (Coeff E), S.card ≤ 2 ^ (Fintype.card (Drawing E) - 1) ∧
      ∀ b, Agrees A a b → ∃ u : ℂ, u ≠ 0 ∧ u • b ∈ S := by
  obtain ⟨S,e,h⟩ := Comparison.count p.tree f
  refine ⟨S,h.trans (Nat.pow_le_pow_right (by decide) p.edges),?_⟩
  intro b g
  obtain ⟨u,n,hb,_⟩ := p.anchor (f r) g
  exact ⟨u,n,by rwa [← mem_coe,e]⟩

abbrev UnitState (E : I → I → Prop) := sphere (0 : carrier E) 1
def amp (x : UnitState E) : Bits I → ℂ := x.val.val

def Observed (A : Finset (Bits I)) (x y : UnitState E) :=
  ∀ z ∈ A, Complex.normSq (amp x z) = Complex.normSq (amp y z)

theorem aligned_signal {a b : Coeff E} (h : Aligned a b) :
    Aligned (signal E a) (signal E b) := by
  obtain ⟨u,hu,h|h⟩ := h
  · exact ⟨u,hu,.inl (by rw [h,map_smul])⟩
  refine ⟨u,hu,.inr ?_⟩
  rw [h,map_smul]
  congr 1
  funext z
  simp only [signal_apply,map_sum]
  exact sum_congr rfl fun _ _ => by split <;> simp

/-- Every two drawings agree on the all-zero stored string. -/
def channels (E : I → I → Prop) : Rows (Drawing E) (Bits I) where
  hit z P := decide (fits P.val z)
  overlap _ _ := ⟨fun _ => false,by simp [fits]⟩

theorem total_eq (a : Coeff E) :
    Comparison.total (channels E) a = energy (signal E a) := by
  simp [Comparison.total,keep,channels,energy,signal_apply]

theorem Reads.sphere_recovery (p : Reads r A T) (c : Chart E)
    (μ : Measure (carrier E)) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ.toSphere, ∀ y : UnitState E, Observed A x y → Aligned (amp x) (amp y) := by
  filter_upwards [regular_sphere (channels E) μ (coordinates c) p.tree] with x h
  intro y e
  have raw : Raw A (coordinates c x.val) (coordinates c y.val) := by
    unfold Raw
    rw [evaluate,evaluate]
    exact e
  have g := p.raw _ _ raw
  have k : Comparison.total (channels E) (coordinates c x.val) =
      Comparison.total (channels E) (coordinates c y.val) := by
    rw [total_eq,total_eq,evaluate,evaluate,unit x,unit y]
  have a := aligned_signal (regular_align (channels E) r h g k)
  rw [evaluate,evaluate] at a
  exact a

/-- A single fixed set of measured entries works for both
conclusions. The second counts candidates modulo global scale.
Neither conclusion allows varying the set with the input. -/
theorem generic {B : Finset Point} {c : Chart E} (h : Hex.Solid c B) (r : Drawing E) :
    ∃ A : Finset (Bits I), A.card ≤ 2 * Fintype.card (Drawing E) - 1 ∧
      (∀ μ : Measure (carrier E), ∀ [μ.IsAddHaarMeasure],
        ∀ᵐ x ∂μ.toSphere, ∀ y : UnitState E, Observed A x y → Aligned (amp x) (amp y)) ∧
      (∀ a : Coeff E, Full a → ∃ S : Finset (Coeff E),
        S.card ≤ 2 ^ (Fintype.card (Drawing E) - 1) ∧
          ∀ b, Agrees A a b → ∃ u : ℂ, u ≠ 0 ∧ u • b ∈ S) := by
  obtain ⟨A,T,p⟩ := panel h r
  exact ⟨A,p.size,fun μ _ => p.sphere_recovery c μ,fun _ => p.finite⟩

assert_kernel_only unit
assert_kernel_only generic
end
end TetraStereo.Clar.Matching
