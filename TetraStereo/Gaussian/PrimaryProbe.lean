import TetraStereo.Gaussian.PrimaryCountable
import TetraStereo.Gaussian.PrimarySpecialize

/-!
# Graviterra — countable recovery by one-occurrence companion comparisons

The reference frame and companion map do not involve the hidden action.
The frame exhibits the action as a repeated operator, and its summands
have the normalized kernel rank of one copy. Rank cannot increase under
the indicated orbit and first-coordinate maps. The resulting observation
uses a single occurrence of the hidden action on the original carrier.
-/

noncomputable section
namespace Graviterra.Primary
open MeasureTheory LinearMap Chain Companion Polynomial
variable {K V W P Q X ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P] [AddCommGroup W] [Module K W]
  [AddCommGroup Q] [Module K Q] [MeasurableSpace X] {μ : Measure X}
  {T : Module.End K P} {U : Module.End K Q} {b : Sample K}

structure Frame (T : Module.End K P) (b : Sample K) (V : Type*) [AddCommGroup V]
    [Module K V] where
  basis : P ≃ₗ[K] Vec b.n V
  one : Module.End K V
  acts : ∀ x, basis (T x) = diagonal one b.n (basis x)

namespace Frame
variable (D : Frame T b V)

def old : Module.End K P :=
  D.basis.symm.toLinearMap.comp ((shift b.p b.n).comp D.basis.toLinearMap)

def list : V →ₗ[K] P := D.basis.symm.toLinearMap.comp (orbit D.one b.n)

def first : P →ₗ[K] V := (LinearMap.proj 0).comp D.basis.toLinearMap

theorem assigned (x : P) :
    x ∈ ker (T - D.old) ↔ D.basis x ∈ ker (diagonal D.one b.n - shift b.p b.n) := by
  rw [mem_ker,mem_ker,sub_apply,sub_apply,sub_eq_zero,sub_eq_zero,← D.basis.injective.eq_iff,
    D.acts]
  change _ = D.basis (D.basis.symm (shift b.p b.n (D.basis x))) ↔ _
  rw [LinearEquiv.apply_symm_apply]

theorem kernel_eq : ker (T - D.old) = (ker (aeval D.one b.p)).map D.list := by
  ext x
  rw [D.assigned,agreement_eq D.one b.monic b.degree]
  constructor
  · rintro ⟨v,hv,e⟩
    refine ⟨v,hv,?_⟩
    change D.basis.symm (orbit D.one b.n v) = x
    rw [e,LinearEquiv.symm_apply_apply]
  rintro ⟨v,hv,rfl⟩
  exact ⟨v,hv,(D.basis.apply_symm_apply _).symm⟩

theorem first_eq : (ker (T - D.old)).map D.first = ker (aeval D.one b.p) := by
  rw [D.kernel_eq,← Submodule.map_comp]
  have e : D.first.comp D.list = LinearMap.id := by
    ext v
    change D.basis (D.basis.symm (orbit D.one b.n v)) 0 = v
    rw [LinearEquiv.apply_symm_apply,orbit_zero]
  rw [e,Submodule.map_id]

end Frame

structure Reading (T : Module.End K P) (b : Sample K) (E : Events μ ι) (i : ι) (k : ℕ)
    (V : Type*) [AddCommGroup V] [Module K V] where
  frame : Frame T b V
  r : Set X → Submodule K P → ℝ
  s : Set X → Submodule K V → ℝ
  copies : ∀ z, MeasurableSet z → (E.kernel i k).real z =
    ((b.n:ℝ)+1) * s z (ker (aeval frame.one b.p))
  forward : ∀ z, MeasurableSet z → ∀ L, r z (L.map frame.list) ≤ s z L
  back : ∀ z, MeasurableSet z → ∀ M, s z (M.map frame.first) ≤ r z M

namespace Reading
variable {E : Events μ ι} {i : ι} {k : ℕ} (D : Reading T b E i k V)

def report (z : Set X) := D.r z (ker (T - D.frame.old))

theorem exact (z : Set X) (hz : MeasurableSet z) :
    (E.kernel i k).real z = ((b.n:ℝ)+1) * D.report z := by
  rw [D.copies z hz]
  apply congrArg (fun x : ℝ => ((b.n:ℝ)+1) * x)
  have h := D.back z hz (ker (T - D.frame.old))
  rw [D.frame.first_eq] at h
  apply le_antisymm h
  rw [D.frame.kernel_eq]
  exact D.forward z hz _

theorem recover [Countable ι] [IsFiniteMeasure μ] (P₀ : Events.Panel μ)
    {E F : Events μ ι} (p : ι → Sample K)
    (A : ∀ i k, Reading T (powSample (p i) k) E i (k+1) V)
    (B : ∀ i k, Reading U (powSample (p i) k) F i (k+1) W)
    (eq : ∀ i k n, (A i k).report (P₀.cell n) = (B i k).report (P₀.cell n)) :
    E.family.atPoint =ᵐ[μ] F.family.atPoint := by
  apply P₀.reconstruct
  intro i k n
  rw [(A i k).exact _ (P₀.meas n),(B i k).exact _ (P₀.meas n),eq]

end Reading
end Graviterra.Primary

#print axioms Graviterra.Primary.Frame.kernel_eq
#print axioms Graviterra.Primary.Frame.first_eq
#print axioms Graviterra.Primary.Reading.exact
#print axioms Graviterra.Primary.Reading.recover
