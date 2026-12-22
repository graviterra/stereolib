import TetraStereo.Gaussian.CentralPartitionMass
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Graviterra — the residual rank of a central map

The common kernel of all scalar projections is an invariant unary label.
Its rank is the missing mass of the graph intersections. Twice that rank
is the exact infimum distance from finite visible-scalar step operators.
The scalar field may be uncountable.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms ScalarTable
variable {V E : Type} [AddCommGroup V] [Field E] {D : Old V} {T : V →+ V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {p : B → V →+ V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

def residual (p : B → V →+ V) : Set V := {x | ∀ b, p b x = 0}

def FullMass (S : ScalarMeets.Space V κ) (D : Old V)
    (f : E →+* AddMonoid.End V) (B : Subfield E) :=
  ∀ T : V →+ V, Central D T → HasSum (mass (B := B) S f T) 1

theorem Resolution.unary (sp : Resolution D f B T p) (meets : Meets D) :
    Unary D (residual p) := meets (fun b => {x | p b x = 0}) (fun b => old_ker (sp.central b).old)

theorem Resolution.fixed (sp : Resolution D f B T p) : Fixed D (residual p) :=
  fun U hu x hx b => (sp.central b).ker U hu x (hx b)

variable (R : Ranks H) (hd : InAmbient H D) (meets : Meets D)
  (named : ∀ b : B, Central D (f b.val))
include R hd meets named

theorem Resolution.series (sp : Resolution D f B T p) (t : Central D T) :
    HasSum (mass (B := B) S f T) (1 - S.G.r (residual p)) := by
  apply hasSum_of_isLUB_of_nonneg
  · intro b
    exact nonneg R (H.alg.cap (hd t.old) (hd (named b).old))
  constructor
  · rintro _ ⟨s,rfl⟩
    have h := ScalarMeets.mono S ((sp.unary meets).label hd) ((sp.tail_unary s).label hd)
      (fun _ hx b _ => hx b)
    have m := sp.balance R hd named t s
    linarith only [h,m]
  intro b ub
  have h : 1 - b ≤ S.G.r (residual p) := by
    apply S.infBound (fun a => {v | p a v = 0}) (fun a => (old_ker (sp.central a).old).label hd)
    intro s
    change 1 - b ≤ S.G.r (tail p s)
    have k : ∑ a ∈ s, mass S f T a ≤ b := ub ⟨s,rfl⟩
    linarith only [k,sp.balance R hd named t s]
  linarith only [h]

theorem Resolution.full (sp : Resolution D f B T p) (t : Central D T) :
    HasSum (mass (B := B) S f T) 1 ↔ Spectrum D f B T p := by
  have e := sp.series R hd meets named t
  constructor
  · intro h
    refine ⟨sp,?_⟩
    intro x hx
    by_contra nx
    have pos := nonzero_rank R (show Unary H.alg (residual p) from hd (sp.unary meets))
      ⟨x,hx,nx⟩
    linarith only [pos,e.unique h]
  intro s
  have zero : residual p = {0} :=
    Set.ext fun v => ⟨fun h => s.total v h,fun a b =>
      (congrArg (p b) (show v = 0 from a)).trans (p b).map_zero⟩
  rwa [zero,empty_rank R,sub_zero] at e

variable (split : Events D)
include split

theorem full_iff : LocalScalars D f B ↔ FullMass S D f B := by
  constructor
  · intro h T t
    obtain ⟨p,sp⟩ := h.spectrum split meets named t
    exact (sp.toResolution.full R hd meets named t).mpr sp
  intro h T t A _ i a
  obtain ⟨p,sp,_⟩ := resolution split named t
  exact ((sp.full R hd meets named t).mp (h T t)).agreement i a

variable [Module ℚ V] (lin : WithLinear D ℚ)
include lin

theorem Resolution.glb (sp : Resolution D f B T p) (t : Central D T) :
    IsGLB {r : ℝ | ∃ U, Central D U ∧ Step D f B U ∧
      ScalarTable.dist S (ScalarTerms.graph T) (ScalarTerms.graph U) = r}
      (2 * S.G.r (residual p)) := by
  constructor
  · rintro _ ⟨U,u,step,rfl⟩
    by_contra! bad
    obtain ⟨x,hx,nx,e⟩ := meets_agreement R
      (show Unary H.alg (residual p) from hd (sp.unary meets)) (hd t.old) (hd u.old) bad
    obtain ⟨b,y,hy,ny,k⟩ := step.agrees named sp.fixed t hx nx e
    exact ny (((sp.project b).fixes _ k).symm.trans (hy b))
  intro b lb
  have h : b/2 ≤ S.G.r (residual p) := by
    apply S.infBound (fun a => {v | p a v = 0}) (fun a => (old_ker (sp.central a).old).label hd)
    intro s
    change b/2 ≤ S.G.r (tail p s)
    obtain ⟨U,u,step,le⟩ := sp.truncate R hd lin split t s
    have k := lb (show ScalarTable.dist S (ScalarTerms.graph T) (ScalarTerms.graph U) ∈ _
      from ⟨U,u,⟨s,step⟩,rfl⟩)
    linarith only [k,le]
  linarith only [h]

theorem infimum (t : Central D T) :
    IsGLB {r : ℝ | ∃ U, Central D U ∧ Step D f B U ∧
      ScalarTable.dist S (ScalarTerms.graph T) (ScalarTerms.graph U) = r}
      (2 * (1 - ∑' b : B, mass S f T b)) := by
  obtain ⟨p,sp,_⟩ := resolution split named t
  rw [(sp.series R hd meets named t).tsum_eq,sub_sub_cancel]
  exact sp.glb R hd meets named split lin t

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.Resolution.series
#print axioms Graviterra.CentralPartition.full_iff
#print axioms Graviterra.CentralPartition.infimum
