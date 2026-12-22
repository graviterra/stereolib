import TetraStereo.Gaussian.PrimaryHarness
import TetraStereo.Gaussian.PrimaryIntegrated
import TetraStereo.Gaussian.PrimarySharp

/-!
# Graviterra — exact measurable optimization by packed polynomial tests

An apparatus consists of an old equivariant identification into h copies
and the complementary old subspaces used in an allocation. Its comparison
and readout are fixed across the base. When those subspaces also split
each local profile almost everywhere, the rank of the packed test has the
specified payoff almost everywhere. The optimum uses a countable measurable
partition with one apparatus per schedule. Realization as a single global
operator requires that the old geometry allow pasting on these events.
-/

noncomputable section
namespace Graviterra.Primary.Packing
open MeasureTheory Chain Polynomial
variable {K V ι P X : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P] {T U : Module.End K V}
  {A B : Module.End K P} {f : ι → Sample K} {a : ℕ} [DecidableEq ι]
  {m : Multiset ι} [MeasurableSpace X] {μ : Measure X}

structure Apparatus (f : ι → Sample K) (a : ℕ) (m : Multiset ι)
    (T U : Module.End K V) (A B : Module.End K P) where
  reference : Ranked T
  split : ∀ i, Split reference (f i) a (m.count i)
  sl : ∀ i x, x ∈ (split i).left → U x ∈ (split i).left
  sr : ∀ i x, x ∈ (split i).right → U x ∈ (split i).right
  input : Submodule K (Fin m.card → P)
  e : Wire.domain (stages f m split) ≃ₗ[K] input
  act : Equivariant f m split e A T
  base : Equivariant f m split e B U

namespace Apparatus
variable (D : Apparatus f a m T U A B)

def out (C : Module.End K P) : Submodule K V := Wire.packed (stages f m D.split) D.e C

def calibrates (R : Ranked T) :=
  ∃ L : ∀ i, Split R (f i) a (m.count i),
    ∀ i, (L i).left = (D.split i).left ∧ (L i).right = (D.split i).right

theorem local_rank (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p)
    (ha : 0 < a) {R : Ranked T} (valid : D.calibrates R) :
    a * R.r (D.out A) =
      Prices.payoff ((R.law (fun i => (f i).p) pair).gain (deg f) a) m := by
  obtain ⟨L,hl⟩ := valid
  have eqn : combined f m D.split T = combined f m L T := by
    apply congrArg (fun g => m.toFinset.sup g)
    funext i
    rw [Split.output,Split.output,(hl i).1,(hl i).2]
  rw [out,Wire.packed_eq _ D.e A T
    (stages_closed f m D.split (fun i => (D.split i).stableL) (fun i => (D.split i).stableR))
    (fun x => D.act x _ rfl),stages_eq,eqn]
  exact combined_rank f pair m L ha

theorem free_out (free : ∀ i k, level (aeval U (f i).p) k = ⊥) : D.out B = ⊥ := by
  rw [out,Wire.packed_eq _ D.e B U (stages_closed f m D.split D.sl D.sr)
    (fun x => D.base x _ rfl),stages_eq]
  exact combined_empty f m D.split D.sl D.sr free

/-- Only the observed output needs to match the chosen local representative.
The certificate can be chosen independently for each old apparatus and
almost every point. Local support is allowed to vary. -/
def certifies (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p)
    (law : Law ι) (r : Submodule K V → ℝ) : Prop :=
  ∃ R : Ranked T, D.calibrates R ∧
    law = R.law (fun i => (f i).p) pair ∧ r (D.out A) = R.r (D.out A)

theorem certified_rank (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p)
    (ha : 0 < a) {law : Law ι} {r : Submodule K V → ℝ} (valid : D.certifies pair law r) :
    a * r (D.out A) = Prices.payoff (law.gain (deg f) a) m := by
  obtain ⟨R,ok,e,z⟩ := valid
  rw [z,e,D.local_rank pair ha ok]

end Apparatus

variable [Countable ι] [Nonempty ι]

/-- The same old maps work almost everywhere on the selected fibre.
The upper bound applies to all measured tests satisfying the shared budget. -/
theorem optimal_program [IsFiniteMeasure μ]
    (F : Family X ι) (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p)
    (ha : 0 < a) (h : ℕ) (r : X → Submodule K V → ℝ)
    (free : ∀ i k, level (aeval U (f i).p) k = ⊥)
    (supply : ∀ m : Multiset ι, m.card = h →
      ∃ D : Apparatus f a m T U A B, ∀ᵐ x ∂μ, D.certifies pair (F.atPoint x) (r x)) :
    ∃ (w : X → Multiset ι) (Q : Test F μ (deg f) a h), Fibres w ∧
      (∀ x, (w x).card = h ∧ Q.generic x = 0) ∧
      (∀ m : Multiset ι, m.card = h → ∃ D : Apparatus f a m T U A B,
        D.out B = ⊥ ∧ (∑ j, width D.reference a (stages f m D.split j)) = (h:ℝ) ∧
        ∀ᵐ x ∂μ, w x = m → Q.actual x = a * r x (D.out A)) ∧
      Q.gap = (∫ x, F.reward (deg f) a (w x) x ∂μ) ∧
      ∀ C : Test F μ (deg f) a h, C.gap ≤ Q.gap := by
  obtain ⟨w,Q,hw,top,values,gap,best⟩ := Test.optimum (μ := μ) F (deg_pos f) ha h
  refine ⟨w,Q,hw,fun x => ⟨(top x).1,(values x).1⟩,?_,gap,best⟩
  intro m hm
  obtain ⟨D,valid⟩ := supply m hm
  refine ⟨D,D.free_out free,(stages_width f m D.split ha).trans (congrArg Nat.cast hm),?_⟩
  apply valid.mono
  intro x hx eqn
  rw [(values x).2,eqn,F.reward_eq _ (deg_pos f) ha,D.certified_rank pair ha hx]

end Graviterra.Primary.Packing

#print axioms Graviterra.Primary.Packing.Apparatus.local_rank
#print axioms Graviterra.Primary.Packing.Apparatus.free_out
#print axioms Graviterra.Primary.Packing.Apparatus.certified_rank
#print axioms Graviterra.Primary.Packing.optimal_program
