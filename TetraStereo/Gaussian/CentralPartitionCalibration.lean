import TetraStereo.Gaussian.CentralPartitionBlind
import TetraStereo.Gaussian.CentralPartitionDefect

/-!
# Graviterra — measuring all binary obstructions by central graph ranks

With central splittings of invariant unary labels and arbitrary unary
meets, each blind domain in any marked extension has loss at most the
missing scalar mass of a single old central graph. Conversely each
missing mass occurs as an exact loss using only old labels. Thus the
attainable lower bounds on loss do not depend on the extension, even
though its individual unary labels can change.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms ScalarTable
variable {V E : Type} [AddCommGroup V] [Field E] {D L : Old V}
  {f : E →+* AddMonoid.End V} {B : Subfield E}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {R : V → V → Prop} {A : Set V} {T : V →+ V}

variable (r : Ranks H) (hd : InAmbient H D) (hl : InAmbient H L)
  (inc : Extends L D) (split : Events D) (meets : Meets D)
  (named : ∀ b : B, Central D (f b.val))
include r hd inc split meets named

theorem realized (t : Central D T) :
    ∃ R A, Blind D L f B R A ∧ loss S R A = 1 - ∑' b : B, mass S f T b := by
  obtain ⟨p,sp,_⟩ := resolution split named t
  let R := fun x y => T x = y
  have z : residual p ∩ Vertical R = ({0} : Set V) := by
    ext x
    constructor
    · exact fun h => (show T 0 = x from h.2).symm.trans T.map_zero
    intro h
    have e : x = 0 := h
    subst x
    exact ⟨fun b => (p b).map_zero,T.map_zero⟩
  refine ⟨R,residual p,⟨t.old,?_,inc (sp.unary meets),sp.fixed,?_,?_⟩,?_⟩
  · intro U u x y e
    exact (t.comm U u x).trans (congrArg U e)
  · exact fun x _ => ⟨T x,rfl⟩
  · intro b x hx
    have e : x = 0 := ((sp.project b).fixes x hx.2).symm.trans (hx.1 b)
    exact T.map_zero.trans e.symm
  rw [loss,z,empty_rank r,sub_zero,(sp.series r hd meets named t).tsum_eq,sub_sub_cancel]

include hl

theorem Blind.bound (h : Blind D L f B R A) :
    ∃ T : V →+ V, Central D T ∧ loss S R A ≤ 1 - ∑' b : B, mass S f T b := by
  obtain ⟨_,u,c⟩ := split _ h.old.domain h.stable.domain
  obtain ⟨K,k,m⟩ := split _ h.old.vertical h.stable.vertical
  obtain ⟨T,t⟩ := h.old.selector hd u k
  have a := t.central h.stable c m
  obtain ⟨p,sp,_⟩ := resolution split named a
  have sub : A ∩ {x | K x = 0} ⊆ residual p := by
    intro x hx b
    have j := h.fixed _ (sp.central b).old _ hx.1
    have z := ((t.test (p b x) _).mp rfl).1
    have e : T (p b x) = f b.val (p b x) := (sp.project b).into _
    rw [u.fixes _ (h.inside j),e] at z
    have y : p b x ∈ Vertical R := h.blind b ⟨j,z⟩
    exact (k.fixes _ y).symm.trans ((m.comm _ (sp.central b).old x).trans
      ((congrArg (p b) hx.2).trans (p b).map_zero))
  refine ⟨T,a,?_⟩
  rw [loss,remove_vertical r hd hl h.unary h.fixed k,
    (sp.series r hd meets named a).tsum_eq,sub_sub_cancel]
  exact ScalarMeets.mono S ((h.unary.cap (old_ker (inc k.old))).label hl)
    ((sp.unary meets).label hd) sub

theorem calibration (d : ℝ) :
    (∃ R A, Blind D L f B R A ∧ d ≤ loss S R A) ↔
    ∃ T : V →+ V, Central D T ∧ d ≤ 1 - ∑' b : B, mass S f T b := by
  constructor
  · rintro ⟨_,_,h,le⟩
    obtain ⟨T,t,a⟩ := h.bound r hd hl inc split meets named
    exact ⟨T,t,le.trans a⟩
  rintro ⟨_,t,le⟩
  obtain ⟨R,A,h,e⟩ := realized r hd inc split meets named t
  exact ⟨R,A,h,le.trans e.ge⟩

theorem barrier :
    Obstruction S D L f B ↔ ∃ T : V →+ V, Central D T ∧ (∑' b : B, mass S f T b) < 1 := by
  rw [obstruction_positive r hd hl named]
  constructor
  · rintro ⟨_,_,h,pos⟩
    obtain ⟨T,t,a⟩ := h.bound r hd hl inc split meets named
    exact ⟨T,t,sub_pos.mp (pos.trans_le a)⟩
  rintro ⟨_,t,lt⟩
  obtain ⟨R,A,h,e⟩ := realized r hd inc split meets named t
  exact ⟨R,A,h,(sub_pos.mpr lt).trans_le e.ge⟩

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.realized
#print axioms Graviterra.CentralPartition.Blind.bound
#print axioms Graviterra.CentralPartition.calibration
#print axioms Graviterra.CentralPartition.barrier
