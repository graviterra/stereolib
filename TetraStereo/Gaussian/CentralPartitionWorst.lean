import TetraStereo.Gaussian.CentralPartitionGlue
import TetraStereo.Gaussian.CentralPartitionDefect

/-!
# Graviterra — one central map with the largest residual subspace

Cut away the residual of every central map. On the common remaining
summand every central map has visible scalar fragments. Disjointly refine
the removed summands and glue the corresponding central maps. This gives
one old graph whose residual contains the residual of every other graph.
The maximality is by inclusion, before taking ranks.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms ScalarTable
variable {V E : Type} [AddCommGroup V] [Field E] {D : Old V} {K T U : V →+ V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {A : Set V}
  {p q : B → V →+ V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

structure Best (D : Old V) (f : E →+* AddMonoid.End V) (B : Subfield E)
    (A : Set V) (K U : V →+ V) (q : B → V →+ V) : Prop where
  good : Retract D A K
  mask : Central D K
  old : Central D U
  spec : Resolution D f B U q
  bad : residual q = {x | K x = 0}
  greatest : ∀ T, Central D T → ∀ p, Resolution D f B T p → residual p ⊆ residual q

theorem in_residual (s : Resolution D f B U q)
    (k : Retract D A K) (c : Central D K)
    (inside : ∀ b : B, ∀ y, U y = f b.val y → y ∈ A) :
    {x | K x = 0} ⊆ residual q := by
  intro x hx b
  have e := inside b _ ((s.project b).into x)
  exact (k.fixes _ e).symm.trans ((c.comm _ (s.central b).old x).trans
    ((congrArg (q b) hx).trans (q b).map_zero))

variable (hd : InAmbient H D) (split : Events D) (meets : Meets D)
  (named : ∀ b : B, Central D (f b.val))
include hd split meets named in
theorem universal_graph (bm : BinaryMeets D) : ∃ A K U q, Best D f B A K U q := by
  let J := {T : V →+ V // Central D T}
  choose p sp using fun i : J => (resolution split named i.property).exists
  choose d r c using fun i : J => split _ ((sp i).unary meets) (sp i).fixed
  have m (i : J) : Mask D (d i) := ⟨c i,(r i).idem⟩
  obtain ⟨e,h⟩ := disjoint_refinement split meets m
  obtain ⟨K,k,a⟩ := split _ (joint_unary meets h.mask) (joint_fixed h.mask)
  obtain ⟨U,u,g⟩ := glue hd meets h.mask h.orth k a (T := fun i => i.val)
    (fun i => i.property) bm
  obtain ⟨q,s,_⟩ := resolution split named u
  have inside (b : B) (x : V) (hx : U x = f b.val x) : x ∈ jointKernel e := by
    intro i
    have v : i.val (e i x) = f b.val (e i x) :=
      ((g x).2 i).symm.trans ((congrArg (e i) hx).trans
        ((h.mask i).1.comm _ (named b).old x))
    have y : e i x ∈ residual (p i) := (h.sub i x) ▸ (r i).into (e i x)
    exact (((sp i).project b).fixes _ v).symm.trans (y b)
  have le (T : V →+ V) (t : Central D T) (w : B → V →+ V) (z : Resolution D f B T w) :
      residual w ⊆ {x | K x = 0} := by
    let i : J := ⟨T,t⟩
    intro x hx
    have v : x ∈ residual (p i) := z.unique (sp i) ▸ hx
    have j : K x ∈ jointKernel d := h.common ▸ k.into x
    exact (congrArg K ((r i).fixes x v)).symm.trans ((a.comm _ (c i).old x).trans (j i))
  have back := in_residual s k a inside
  exact ⟨_,_,_,_,k,a,u,s,Subset.antisymm (le _ u q s) back,
    fun T t w z => (le T t w z).trans back⟩

include split meets named in
theorem Best.maximum (h : Best D f B A K U q) (r : Ranks H) (hd : InAmbient H D) :
    IsGreatest {d : ℝ | ∃ T : V →+ V, Central D T ∧ d = 1 - ∑' b : B, mass S f T b}
      (S.G.r (residual q)) := by
  refine ⟨⟨U,h.old,?_⟩,?_⟩
  · rw [(h.spec.series r hd meets named h.old).tsum_eq,sub_sub_cancel]
  rintro _ ⟨T,t,rfl⟩
  obtain ⟨p,sp,_⟩ := resolution split named t
  rw [(sp.series r hd meets named t).tsum_eq,sub_sub_cancel]
  exact ScalarMeets.mono S ((sp.unary meets).label hd) ((h.spec.unary meets).label hd)
    (h.greatest T t p sp)

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.in_residual
#print axioms Graviterra.CentralPartition.universal_graph
#print axioms Graviterra.CentralPartition.Best.maximum
