import TetraStereo.Gaussian.TensorDetectionLower
import TetraStereo.Gaussian.TensorDetectionBalance
import TetraStereo.Gaussian.TensorDetectionLineRelation

/-!
# Graviterra — sharpness for any prescribed set of planar slopes

Any 2m distinct finite slopes in a coordinate plane can be partitioned
into the supports of two distinct positive m-atom laws agreeing at
precisely the orders below m. The proof uses dimension and uniqueness
instead of equal spacing or a Fourier calculation.
-/

noncomputable section
namespace Graviterra.TensorDetection.Law.Projection
open MeasureTheory
universe v w
variable {I : Type v} [Fintype I] [DecidableEq I] {J : Type w} [Fintype J]
  {u v : I} {n : ℕ}

theorem prescribed (h : u ≠ v) (t : J → ℝ) (inj : Function.Injective t)
    (size : Fintype.card J = 2*(n+1)) :
    ∃ (μ ν : Measure (Projection I)) (s r : Finset (Projection I)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
      (∀ᵐ x ∂μ, x ∈ s) ∧ (∀ᵐ x ∂ν, x ∈ r) ∧
      (∀ x ∈ s, 0 < μ.real {x}) ∧ (∀ x ∈ r, 0 < ν.real {x}) ∧
      s.card = n+1 ∧ r.card = n+1 ∧ Disjoint s r ∧
      (∀ x, x ∈ s ∨ x ∈ r ↔ ∃ j, line h (t j) = x) ∧
      (∀ k, moment μ k = moment ν k ↔ k ≤ n) := by
  obtain ⟨w,nz,zero,rel⟩ := relation (n := n) h t (by omega)
  obtain ⟨μ,ν,s,r,pm,pn,hs,hr,dis,ne,bound,cover,int⟩ :=
    balance (fun j => line h (t j)) ((line_injective h).comp inj) w nz zero
  haveI := pm
  haveI := pn
  have eq : moment μ n = moment ν n :=
    Matrix.ext fun a b => int (fun p => ∏ j, p.val (a j) (b j)) (rel a b)
  have a := large_support ne eq hs
  have b := large_support (Ne.symm ne) eq.symm hr
  have es : s.card = n+1 := by omega
  have er : r.card = n+1 := by omega
  refine ⟨μ,ν,s,r,pm,pn,ne,hs,hr,full_mass ne eq hs es,
    full_mass (Ne.symm ne) eq.symm hr er,es,er,dis,cover,?_⟩
  intro k
  refine ⟨?_,lower eq⟩
  intro ek
  have := large_support ne ek hs
  omega

end Graviterra.TensorDetection.Law.Projection

#print axioms Graviterra.TensorDetection.Law.Projection.prescribed
