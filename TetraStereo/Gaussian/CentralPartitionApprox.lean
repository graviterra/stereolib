import TetraStereo.Gaussian.CentralPartitionAgreement
import TetraStereo.Gaussian.CentralPartitionStep

/-!
# Graviterra — exact equivalence with approximation by central partitions

The spectral projections of each central operator truncate to finite
visible-scalar partitions. Their residual rank goes to zero by continuity
of unary meets. Conversely, any sufficiently accurate step approximation
gives a nonzero scalar agreement on a prescribed nonzero invariant label.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms ScalarTable
variable {V E : Type} [AddCommGroup V] [Field E] {D : Old V} {T U : V →+ V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {p : B → V →+ V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

def DenseSteps (S : ScalarMeets.Space V κ) (D : Old V)
    (f : E →+* AddMonoid.End V) (B : Subfield E) :=
  ∀ T : V →+ V, Central D T → ∀ ε : ℝ, 0 < ε →
    ∃ U : V →+ V, Central D U ∧ Step D f B U ∧
      ScalarTable.dist S (ScalarTerms.graph T) (ScalarTerms.graph U) < ε

variable (R : Ranks H) (hd : InAmbient H D)
include R hd

theorem Spectrum.small_tail (sp : Spectrum D f B T p) {ε : ℝ} (pos : 0 < ε) :
    ∃ s : Finset B, S.G.r (tail p s) < ε := by
  by_contra! bad
  have h := S.infBound (fun b => {v | p b v = 0})
    (fun b => (old_ker (sp.central b).old).label hd) ε bad
  have z : {v | ∀ b, p b v = 0} = {0} :=
    Set.ext fun v => ⟨fun h => sp.total v h,fun e b =>
      (congrArg (p b) (show v = 0 from e)).trans (p b).map_zero⟩
  change ε ≤ S.G.r {v | ∀ b, p b v = 0} at h
  rw [z,empty_rank R] at h
  exact pos.not_ge h

theorem DenseSteps.localScalars (h : DenseSteps S D f B)
    (named : ∀ b : B, Central D (f b.val)) : LocalScalars D f B := by
  intro T t A ha inv ne
  have pos := nonzero_rank R (show Unary H.alg A from hd ha) ne
  obtain ⟨U,u,step,small⟩ := h _ t _ (mul_pos two_pos pos)
  obtain ⟨x,hx,nx,eq⟩ := meets_agreement R (show Unary H.alg A from hd ha)
    (hd t.old) (hd u.old) small
  exact step.agrees named inv t hx nx eq

variable [Module ℚ V] (lin : WithLinear D ℚ) (split : Events D)
include lin split

theorem Resolution.truncate (sp : Resolution D f B T p) (t : Central D T) (s : Finset B) :
    ∃ U : V →+ V, Central D U ∧ StepOn D f B U s ∧
      ScalarTable.dist S (ScalarTerms.graph T) (ScalarTerms.graph U) ≤ 2 * S.G.r (tail p s) := by
  obtain ⟨K,k,c⟩ := split _ (sp.tail_unary s) (sp.tail_fixed s)
  let U := T.comp (minus K)
  have u : Central D U := t.comp (c.minus lin)
  refine ⟨U,u,sp.step k,?_⟩
  rw [graph_distance R (hd t.old) (hd u.old)]
  have r : Retract H.alg (tail p s) K := ⟨hd k.old,k.into,k.fixes⟩
  have m : S.G.r {x | K x = 0} ≤ S.G.r {x | T x = U x} := by
    apply ScalarMeets.mono S ((old_ker k.old).label hd) ((old_equal t.old u.old).label hd)
    intro x hx
    change T x = T (minus K x)
    rw [minus_apply,show K x = 0 from hx,sub_zero]
  linarith only [m,retract_rank R r]

variable (meets : Meets D) (named : ∀ b : B, Central D (f b.val))
include meets named

theorem LocalScalars.denseSteps (h : LocalScalars D f B) : DenseSteps S D f B := by
  intro T t ε pos
  obtain ⟨p,sp⟩ := h.spectrum split meets named t
  obtain ⟨s,hsmall⟩ := sp.small_tail R hd (half_pos pos)
  obtain ⟨U,u,step,bound⟩ := sp.toResolution.truncate R hd lin split t s
  exact ⟨U,u,⟨s,step⟩,bound.trans_lt (by linarith only [hsmall])⟩

theorem approximation_iff : LocalScalars D f B ↔ DenseSteps S D f B :=
  ⟨fun h => h.denseSteps R hd lin split meets named,fun h => h.localScalars R hd named⟩

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Spectrum.small_tail
#print axioms Graviterra.CentralPartition.Resolution.truncate
#print axioms Graviterra.CentralPartition.approximation_iff
