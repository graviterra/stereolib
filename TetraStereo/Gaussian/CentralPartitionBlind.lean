import TetraStereo.Gaussian.CentralPartitionObstruction

/-!
# Graviterra — size of a binary obstruction

A blind domain is an invariant unary label in the marked extension
where every visible direction of the relation lies in its vertical
fibre. Its size is the rank surviving outside the vertical fibre.
The distinction between the old relation and the possibly enlarged
language of the domain is retained throughout.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms ScalarTable
variable {V E : Type} [AddCommGroup V] [Field E] {D L : Old V}
  {f : E →+* AddMonoid.End V} {B : Subfield E}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {R : V → V → Prop} {A W : Set V} {K : V →+ V}

structure Blind (D L : Old V) (f : E →+* AddMonoid.End V)
    (B : Subfield E) (R : V → V → Prop) (A : Set V) : Prop where
  old : Binary D R
  stable : Stable D R
  unary : Unary L A
  fixed : Fixed D A
  inside : A ⊆ Domain R
  blind : ∀ b : B, A ∩ slopes R (f b.val) ⊆ Vertical R

def loss (S : ScalarMeets.Space V κ) (R : V → V → Prop) (A : Set V) : ℝ :=
  S.G.r A - S.G.r (A ∩ Vertical R)

theorem Blind.obstruction (h : Blind D L f B R A) (pos : 0 < loss S R A) :
    Obstruction S D L f B :=
  ⟨R,A,h.old,h.stable,h.unary,h.fixed,h.inside,sub_pos.mp pos,
    fun b => congrArg S.G.r (inter_eq_self_of_subset_left (h.blind b))⟩

variable (r : Ranks H) (hd : InAmbient H D) (hl : InAmbient H L)
include r hd hl

theorem obstruction_positive (named : ∀ b : B, Central D (f b.val)) :
    Obstruction S D L f B ↔ ∃ R A, Blind D L f B R A ∧ 0 < loss S R A := by
  constructor
  · rintro ⟨R,A,o,i,u,a,d,pos,b⟩
    refine ⟨R,A,⟨o,i,u,a,d,?_⟩,sub_pos.mpr pos⟩
    intro c
    have v : Unary H.alg (Vertical R) := hd o.vertical
    have e : Unary H.alg (A ∩ slopes R (f c.val)) :=
      H.alg.cap (hl u) (hd (o.slopes (named c).old))
    by_contra n
    exact ((strict_iff r e v).mpr n).ne (b c)
  rintro ⟨_,_,h,n⟩
  exact h.obstruction n

theorem remove_vertical (u : Unary L A) (inv : Fixed D A) (k : Retract D W K) :
    S.G.r A - S.G.r (A ∩ W) = S.G.r (A ∩ {x | K x = 0}) := by
  have h : H.alg.has (node A) := hl u
  have j : act K Unit '' node A = node (A ∩ W) := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨inv K k.old _ hw,k.into _⟩
    intro hv
    exact ⟨v,hv.1,funext fun _ => k.fixes _ hv.2⟩
  have e : part (act K Unit) (node A) = node (A ∩ {x | K x = 0}) := by
    ext v
    exact ⟨fun a => ⟨a.1,congrFun a.2 ()⟩,fun a => ⟨a.1,funext fun _ => a.2⟩⟩
  have a : Unary H.alg A := h
  have b : Unary H.alg W := hd k.unary
  have z := nullity r (act_has (J := Unit) (hd k.old)) h
  rw [j,e,node_rank r a,node_rank r (a.cap b),node_rank r (a.cap (old_ker (hd k.old)))] at z
  linarith only [z]

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.obstruction_positive
#print axioms Graviterra.CentralPartition.remove_vertical
