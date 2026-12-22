import TetraStereo.Gaussian.PrimaryKernels
import TetraStereo.Gaussian.PrimaryDensities
import Mathlib.Topology.Ultrafilter

/-!
# Graviterra — simultaneous rank representatives for a countable experiment

Closed rank identities may have separate exceptional sets for every
fixed tuple of distinguished labels. The values of any countable
experiment can still be retained almost everywhere by a genuine ranked
structure on the same carrier. Use an ultrafilter refining the a.e.
filter and converging on just the experiment. This need not give an
order-continuous or strict rank. There is no countability assumption
on the field, subspace lattice, or full collection of identities.
-/

noncomputable section
namespace Graviterra.Primary
open Polynomial LinearMap MeasureTheory Filter Topology TopologicalSpace
variable {X K V : Type*} [MeasurableSpace X] {μ : Measure X}
  [Field K] [AddCommGroup V] [Module K V] {T : Module.End K V}

theorem select_ultra {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    (f : X → Y) : ∀ᵐ x ∂μ, ∃ U : Ultrafilter X, ↑U ≤ ae μ ∧ Tendsto f U (𝓝 (f x)) := by
  have B (s : Set Y) : ∀ᵐ x ∂μ, f x ∈ s → ∃ᵐ y ∂μ, f y ∈ s := by
    by_cases h : ∃ᵐ y ∂μ, f y ∈ s
    · exact Eventually.of_forall fun _ _ => h
    exact (not_frequently.mp h).mono (fun _ hx e => (hx e).elim)
  have all : ∀ᵐ x ∂μ, ∀ i : countableBasis Y, f x ∈ i.val → ∃ᵐ y ∂μ, f y ∈ i.val :=
    ae_all_iff.mpr fun i => B i.val
  filter_upwards [all] with x hx
  apply mapClusterPt_iff_ultrafilter.mp
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  obtain ⟨t,ht,hx',le⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp hs
  exact (hx ⟨t,ht⟩ hx').mono fun _ e => le e

structure AERank (Q : Ranked T) (μ : Measure X) (r : X → Submodule K V → ℝ) : Prop where
  meet : ∀ {L M}, Q.ok L → Q.ok M → Q.ok (L ⊓ M)
  mono : ∀ {L M}, Q.ok L → Q.ok M → L ≤ M → ∀ᵐ x ∂μ, r x L ≤ r x M
  bot : ∀ᵐ x ∂μ, r x ⊥ = 0
  top : ∀ᵐ x ∂μ, r x ⊤ = 1
  modular : ∀ {L M}, Q.ok L → Q.ok M → ∀ᵐ x ∂μ,
    r x (L ⊔ M) + r x (L ⊓ M) = r x L + r x M
  nullity : ∀ p : K[X], ∀ {L}, Q.ok L → ∀ᵐ x ∂μ,
    r x L = r x (L ⊓ ker (aeval T p)) + r x (L.map (aeval T p))

namespace AERank
variable {Q : Ranked T} {r : X → Submodule K V → ℝ} (D : AERank Q μ r)

theorem extend (Q : Ranked T) (a : Submodule K V → ℝ)
    (m : ∀ {L M}, Q.ok L → Q.ok M → L ≤ M → a L ≤ a M) :
    ∃ b : Submodule K V → ℝ, Monotone b ∧ ∀ L, Q.ok L → b L = a L := by
  have bot : Q.ok ⊥ := by simpa using Q.kernel 1
  have top : Q.ok ⊤ := by simpa using Q.kernel 0
  let S := fun L => {x | ∃ M, Q.ok M ∧ M ≤ L ∧ x = a M}
  have ne (L) : (S L).Nonempty := ⟨_,_,bot,bot_le,rfl⟩
  have bound (L) : BddAbove (S L) := by
    refine ⟨a ⊤,?_⟩
    rintro _ ⟨M,h,_,rfl⟩
    exact m h top le_top
  refine ⟨fun L => sSup (S L),?_,?_⟩
  · intro L M le
    apply csSup_le_csSup (bound M) (ne L)
    rintro _ ⟨N,h,u,rfl⟩
    exact ⟨N,h,u.trans le,rfl⟩
  intro L hL
  refine le_antisymm (csSup_le (ne L) ?_) (le_csSup (bound L) ⟨L,hL,le_rfl,rfl⟩)
  rintro _ ⟨N,h,u,rfl⟩
  exact m h hL u

include D

theorem lift {U : Ultrafilter X} (le : ↑U ≤ ae μ) :
    ∃ R : Ranked T, R.ok = Q.ok ∧ ∀ L, Q.ok L → Tendsto (fun x => r x L) U (𝓝 (R.r L)) := by
  have bot : Q.ok ⊥ := by simpa using Q.kernel 1
  have top : Q.ok ⊤ := by simpa using Q.kernel 0
  let a := fun L => limUnder (U : Filter X) (fun x => r x L)
  have lim (L) (h : Q.ok L) : Tendsto (fun x => r x L) U (𝓝 (a L)) := by
    have mem : ∀ᶠ x in (U : Filter X), r x L ∈ Set.Icc (0:ℝ) 1 := by
      apply Eventually.filter_mono le
      filter_upwards [D.mono bot h bot_le,D.mono h top le_top,D.bot,D.top] with x l u b t
      exact ⟨b.ge.trans l,u.trans t.le⟩
    obtain ⟨z,_,lz⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map (fun x => r x L)) mem
    have hz : Tendsto (fun x => r x L) U (𝓝 z) := lz
    unfold a
    rw [hz.limUnder_eq]
    exact hz
  have mono : ∀ {L M}, Q.ok L → Q.ok M → L ≤ M → a L ≤ a M :=
    fun {_ _} h g e => le_of_tendsto_of_tendsto (lim _ h) (lim _ g)
      ((D.mono h g e).filter_mono le)
  obtain ⟨b,mb,hb⟩ := extend Q a mono
  have t (L) (h : Q.ok L) : Tendsto (fun x => r x L) U (𝓝 (b L)) := hb L h ▸ lim L h
  refine ⟨⟨Q.ok,b,mb,?_,?_,Q.sup,?_,Q.kernel,Q.image,?_⟩,rfl,t⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (t _ bot) tendsto_const_nhds (D.bot.filter_mono le)
  · exact tendsto_nhds_unique_of_eventuallyEq (t _ top) tendsto_const_nhds (D.top.filter_mono le)
  · intro L M l m
    exact tendsto_nhds_unique_of_eventuallyEq
      ((t _ (Q.sup l m)).add (t _ (D.meet l m))) ((t _ l).add (t _ m))
      ((D.modular l m).filter_mono le)
  intro p L l
  exact tendsto_nhds_unique_of_eventuallyEq (t _ l)
    ((t _ (D.meet l (Q.kernel p))).add (t _ (Q.image p l))) ((D.nullity p l).filter_mono le)

theorem localize {I : Type*} [Countable I] (L : I → Submodule K V) (ok : ∀ i, Q.ok (L i)) :
    ∀ᵐ x ∂μ, ∃ R : Ranked T, R.ok = Q.ok ∧ ∀ i, R.r (L i) = r x (L i) := by
  filter_upwards [select_ultra (μ := μ) (fun x i => r x (L i))] with x hx
  obtain ⟨U,le,hu⟩ := hx
  obtain ⟨R,h,t⟩ := D.lift le
  exact ⟨R,h,fun i => tendsto_nhds_unique (t _ (ok i)) (tendsto_pi_nhds.mp hu i)⟩

end AERank
end Graviterra.Primary

#print axioms Graviterra.Primary.select_ultra
#print axioms Graviterra.Primary.AERank.lift
#print axioms Graviterra.Primary.AERank.localize
