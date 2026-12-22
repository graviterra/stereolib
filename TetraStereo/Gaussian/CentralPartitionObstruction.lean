import TetraStereo.Gaussian.CentralPartitionStarts
import TetraStereo.Gaussian.CentralPartitionAgreement

/-!
# Graviterra — binary obstructions detected by unary ranks

The relation is old. The domain of starting vectors may use the marked
language L. The obstruction asks for positive rank outside the vertical
fibre and zero rank there on every visible slope. Neither a realization
by pieces nor a projection onto the vertical fibre is required.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms ScalarTable
variable {V E : Type} [AddCommGroup V] [Field E] {D L : Old V}
  {f : E →+* AddMonoid.End V} {B : Subfield E}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

/-- The only strict inequality in the obstruction is on unary ranks. -/
def Obstruction (S : ScalarMeets.Space V κ) (D L : Old V)
    (f : E →+* AddMonoid.End V) (B : Subfield E) :=
  ∃ (R : V → V → Prop) (A : Set V), Binary D R ∧ Stable D R ∧
    Unary L A ∧ Fixed D A ∧ A ⊆ Domain R ∧
    S.G.r (A ∩ Vertical R) < S.G.r A ∧
    ∀ b : B, S.G.r (A ∩ slopes R (f b.val) ∩ Vertical R) =
      S.G.r (A ∩ slopes R (f b.val))

variable (r : Ranks H) (hd : InAmbient H D) (hl : InAmbient H L)
  (named : ∀ b : B, Central D (f b.val))
include r

theorem strict_iff {A W : Set V} (ha : Unary H.alg A) (hw : Unary H.alg W) :
    S.G.r (A ∩ W) < S.G.r A ↔ ¬ A ⊆ W := by
  constructor
  · intro h i
    rw [inter_eq_self_of_subset_left i] at h
    exact (lt_irrefl _) h
  intro h
  rw [← node_rank r (ha.cap hw),← node_rank r ha]
  refine r.strict (ha.cap hw) ha (fun _ k => k.1) ?_
  intro e
  exact h (fun x hx => (show (fun _ : Unit => x) ∈ node (A ∩ W) from
    e.symm ▸ (show (fun _ : Unit => x) ∈ node A from hx)).2)

include hd hl named

theorem obstruction_iff : Obstruction S D L f B ↔ ¬ Covers D L f B := by
  constructor
  · rintro ⟨R,A,old,inv,u,i,d,pos,z⟩ h
    have v : Unary H.alg (Vertical R) := hd old.vertical
    have a : Unary H.alg A := hl u
    obtain ⟨b,hb⟩ := h R old inv A u i d ((strict_iff r a v).mp pos)
    have s : Unary H.alg (slopes R (f b.val)) := hd (old.slopes (named b).old)
    exact ((strict_iff r (a.cap s) v).mpr hb).ne (z b)
  intro h
  by_contra n
  apply h
  intro R old inv A u i d ne
  by_contra bad
  have all (b : B) : A ∩ slopes R (f b.val) ⊆ Vertical R :=
    Classical.byContradiction fun hn => bad ⟨b,hn⟩
  have a : Unary H.alg A := hl u
  have w : Unary H.alg (Vertical R) := hd old.vertical
  exact n ⟨R,A,old,inv,u,i,d,(strict_iff r a w).mpr ne,
    fun b => congrArg S.G.r (inter_eq_self_of_subset_left (all b))⟩

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.strict_iff
#print axioms Graviterra.CentralPartition.obstruction_iff
