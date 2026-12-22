import TetraStereo.Gaussian.PrimaryComparison
import TetraStereo.Gaussian.PrimaryPasted

/-!
# Graviterra — exact optimum over old h-wire linear relations

The upper inputs are the two ranked comparisons on the same relation
and bounded measurable local ranks on each fixed output. Each fixed test
may have its own exceptional null set. The lower inputs are compatible
old splittings, equivariant embeddings and old event projections.
The conclusion concerns actual relation outputs. A single old relation
vanishing at the generic action maximizes the absolute difference of
integrated ranks over every old relation. Its value is the integral of
the top h marginal gains.
-/

noncomputable section
namespace Graviterra.Primary.Packing
open MeasureTheory Chain Polynomial Filter
variable {K V ι P X : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P] {T U : Module.End K V}
  {A B : Module.End K P} {f : ι → Sample K} {a h : ℕ}
  [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

def score (μ : Measure X) (a : ℕ) (r : X → Submodule K V → ℝ) (M : Wire.Relation K P V h)
    (C : Module.End K P) := ∫ x, (a:ℝ) * r x (Wire.run M C) ∂μ

/-- These hypotheses concern a single fixed output at a time. -/
structure Observable (μ : Measure X) (r : X → Submodule K V → ℝ) (L : Submodule K V) : Prop where
  meas : AEMeasurable (fun x => r x L) μ
  bounds : ∀ᵐ x ∂μ, 0 ≤ r x L ∧ r x L ≤ 1

omit [Infinite K] in
theorem score_integrable (a : ℕ) (r : X → Submodule K V → ℝ) (L : Submodule K V)
    (ok : Observable μ r L) : Integrable (fun x => (a:ℝ) * r x L) μ := by
  apply (integrable_const (a:ℝ)).mono' (ok.meas.const_mul _).aestronglyMeasurable
  filter_upwards [ok.bounds] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hx.1)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hx.2

def candidate {F : Family X ι} (r : X → Submodule K V → ℝ) (M : Wire.Relation K P V h)
    (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p)
    (ma : Observable μ r (Wire.run M A)) (mb : Observable μ r (Wire.run M B))
    (obs : ∀ᵐ x ∂μ, Nonempty (Wire.Comparison A B M (F.atPoint x) f a
      (fun L => (a:ℝ) * r x L))) : Test F μ (deg f) a h where
  actual x := a * r x (Wire.run M A)
  generic x := a * r x (Wire.run M B)
  integrable := score_integrable a r _ ma
  base := score_integrable a r _ mb
  witness := obs.mono (fun _ e => e.elim (fun c => c.witness pair))

variable [Countable ι] [Nonempty ι] [DecidableEq ι]

theorem optimum (μ : Measure X) [IsFiniteMeasure μ]
    (F : Family X ι) (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p)
    (ha : 0 < a) (h : ℕ) (r : X → Submodule K V → ℝ) (bot : ∀ᵐ x ∂μ, r x ⊥ = 0)
    (free : ∀ i k, level (aeval U (f i).p) k = ⊥)
    {old : Wire.Relation K P V h → Prop}
    (supply : ∀ i : Choices ι h, ∃ D : Apparatus f a i.val T U A B,
      old (D.graph i.property) ∧ ∀ᵐ x ∂μ, D.certifies pair (F.atPoint x) (r x))
    (glue : Pasting ι h A B μ r old)
    (meas : ∀ N, old N → Observable μ r (Wire.run N A) ∧ Observable μ r (Wire.run N B))
    (obs : ∀ N, old N → ∀ᵐ x ∂μ, Nonempty (Wire.Comparison A B N (F.atPoint x) f a
      (fun L => (a:ℝ) * r x L))) :
    ∃ (M : Wire.Relation K P V h) (w : X → Multiset ι), Fibres w ∧
      (∀ x, (w x).card = h ∧ ((F.atPoint x).prices (deg f) a (deg_pos f)).Top (w x)) ∧
      old M ∧ Wire.run M B = ⊥ ∧ score μ a r M B = 0 ∧
      score μ a r M A = (∫ x, F.reward (deg f) a (w x) x ∂μ) ∧
      ∀ N, old N → |score μ a r N A - score μ a r N B| ≤ score μ a r M A := by
  obtain ⟨M,Q,hm,hzero,_,gap,upper⟩ :=
    pasted_optimum (μ := μ) F pair ha h r free supply glue
  obtain ⟨w,C,hw,top,_,val,best⟩ := Test.optimum (μ := μ) F (deg_pos f) ha h
  have g : Q.gap = score μ a r M A := gap
  have max : Q.gap = C.gap := le_antisymm (best Q) (upper C)
  refine ⟨M,w,hw,top,hm,hzero,?_,g.symm.trans (max.trans val),?_⟩
  · rw [score,hzero]
    have z : (fun x => (a:ℝ) * r x ⊥) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [bot] with x hx
      rw [hx,mul_zero]
    rw [integral_congr_ae z,integral_zero]
  intro N hn
  obtain ⟨ma,mb⟩ := meas N hn
  exact (upper (candidate r N pair ma mb (obs N hn))).trans_eq g

end Graviterra.Primary.Packing

#print axioms Graviterra.Primary.Packing.candidate
#print axioms Graviterra.Primary.Packing.optimum
