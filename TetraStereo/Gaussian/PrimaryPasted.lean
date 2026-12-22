import TetraStereo.Gaussian.PrimaryProgram
import TetraStereo.Gaussian.PrimaryPasting

/-!
# Graviterra — one relation attaining the measured h-probe bound

The construction uses old stable splits, old equivariant identifications,
and event projections that commute with the named operators. The remaining
old-language requirement is closure under the displayed meet of inverse
images. Countability of the polynomial alphabet suffices. The rank on the
base must be local for the supplied event projections.
-/

noncomputable section
namespace Graviterra.Primary.Packing
open MeasureTheory Chain Polynomial
variable {K V ι P X : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P] {T U : Module.End K V}
  {A B : Module.End K P} {f : ι → Sample K} {a h : ℕ} [DecidableEq ι]
  {m : Multiset ι} [MeasurableSpace X] {μ : Measure X}

namespace Apparatus
variable (D : Apparatus f a m T U A B)

def graph (eq : m.card = h) : Wire.Relation K P V h :=
  eq ▸ Wire.relation (stages f m D.split) D.e

theorem graph_eq (eq : m.card = h) (C : Module.End K P) :
    Wire.run (D.graph eq) C = D.out C := by
  subst h
  exact Wire.run_relation _ _ _

end Apparatus

abbrev Choices (ι : Type*) (h : ℕ) := {m : Multiset ι // m.card = h}

def selected (w : X → Multiset ι) (card : ∀ x, (w x).card = h) (x : X) : Choices ι h :=
  ⟨w x,card x⟩

omit [DecidableEq ι] in
theorem selected_fibres {w : X → Multiset ι} (hw : Fibres w)
    (card : ∀ x, (w x).card = h) : Fibres (selected w card) := by
  intro m
  simpa only [selected,Subtype.ext_iff] using hw m.val

/-- Locality is required almost everywhere for each *fixed* pair of
old tests on each fixed fibre. No common lifting over the old language
is assumed. Countable meets and inverse images under the old event
projections stay in the old language. -/
structure Pasting (ι : Type*) (h : ℕ) (A B : Module.End K P) (μ : Measure X)
    (r : X → Submodule K V → ℝ) (old : Wire.Relation K P V h → Prop) : Prop where
  meet : ∀ M : Choices ι h → Wire.Relation K P V h, (∀ i, old (M i)) → old (⨅ i, M i)
  events : ∀ (w : X → Choices ι h), Fibres w →
    ∃ E : Wire.Events K P V (Choices ι h) h,
      E.commutes A ∧ E.commutes B ∧
      (∀ i L, old L → ∀ z ∈ L, E.observe i z ∈ L) ∧
      (∀ i L, old L → old (L.comap (E.observe i))) ∧
      (∀ i L M, old L → old M →
        (Wire.run L A).map (E.q i) = (Wire.run M A).map (E.q i) →
        ∀ᵐ x ∂μ, w x = i → r x (Wire.run L A) = r x (Wire.run M A))

variable [Countable ι] [Nonempty ι]

theorem pasted_optimum [IsFiniteMeasure μ]
    (F : Family X ι) (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p)
    (ha : 0 < a) (h : ℕ) (r : X → Submodule K V → ℝ)
    (free : ∀ i k, level (aeval U (f i).p) k = ⊥)
    {old : Wire.Relation K P V h → Prop}
    (supply : ∀ i : Choices ι h, ∃ D : Apparatus f a i.val T U A B,
      old (D.graph i.property) ∧ ∀ᵐ x ∂μ, D.certifies pair (F.atPoint x) (r x))
    (glue : Pasting ι h A B μ r old) :
    ∃ (M : Wire.Relation K P V h) (Q : Test F μ (deg f) a h),
      old M ∧ Wire.run M B = ⊥ ∧
      (∀ᵐ x ∂μ, Q.generic x = 0 ∧ Q.actual x = a * r x (Wire.run M A)) ∧
      Q.gap = (∫ x, a * r x (Wire.run M A) ∂μ) ∧
      ∀ C : Test F μ (deg f) a h, C.gap ≤ Q.gap := by
  obtain ⟨w,Q,hw,top,values,_,upper⟩ := Test.optimum (μ := μ) F (deg_pos f) ha h
  let card : ∀ x, (w x).card = h := fun x => (top x).1
  let s := selected w card
  choose D hd using supply
  obtain ⟨E,he,hb,stable,inverse,loc⟩ := glue.events s (selected_fibres hw card)
  let G := fun i : Choices ι h => (D i).graph i.property
  let M := E.paste G
  have ok : E.stable G := fun i => stable i (G i) (hd i).1
  have hm : old M := glue.meet _ (fun i => inverse i (G i) (hd i).1)
  have zero : Wire.run M B = ⊥ := by
    apply E.vanishes G hb ok
    intro i
    exact ((D i).graph_eq i.property B).trans ((D i).free_out free)
  have each (i : Choices ι h) : ∀ᵐ x ∂μ, s x = i → Q.actual x = a * r x (Wire.run M A) := by
    have local_eq := loc i M (G i) hm (hd i).1 (E.project G he ok i)
    filter_upwards [local_eq,(hd i).2] with x hx vx
    intro hi
    have wi : w x = i.val := congrArg Subtype.val hi
    rw [hx hi,show Wire.run (G i) A = (D i).out A from (D i).graph_eq _ A,
      (values x).2,wi,F.reward_eq _ (deg_pos f) ha,(D i).certified_rank pair ha vx]
  have actual : Q.actual =ᵐ[μ] fun x => a * r x (Wire.run M A) :=
    (ae_all_iff.mpr each).mono fun x hx => hx (s x) rfl
  refine ⟨M,Q,hm,zero,actual.mono (fun x hx => ⟨(values x).1,hx⟩),?_,upper⟩
  rw [← integral_congr_ae actual]
  simp only [Test.gap,show ∀ x, Q.generic x = 0 from fun x => (values x).1,
    integral_zero,sub_zero]
  exact abs_of_nonneg (integral_nonneg fun x =>
    (F.reward_nonneg (deg f) a (w x) x).trans_eq (values x).2.symm)

end Graviterra.Primary.Packing

#print axioms Graviterra.Primary.Packing.Apparatus.graph_eq
#print axioms Graviterra.Primary.Packing.pasted_optimum
