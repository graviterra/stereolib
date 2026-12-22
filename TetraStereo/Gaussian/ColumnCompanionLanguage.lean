import TetraStereo.Gaussian.ColumnCompanionBasis
import TetraStereo.Gaussian.ColumnCompanionSub

/-!
# Graviterra — all finite constructions with extension constants

The syntax allows arbitrary old labels, scalar graphs from the extension,
intersection, zero and coordinate substitution, and arbitrary finite
output projections. Repeated interpretation replaces each old atom by
its independent copies and each scalar atom by its regular matrix.
-/

noncomputable section
namespace Graviterra.ColumnCompanion
open Module ScalarTerms ScalarTable

inductive Term {V : Type} [AddCommGroup V] (D : Old V) (K : Type) : Type → Type 1 where
  | old {J : Type} (P : Set (J → V)) (hp : D.has P) : Term D K J
  | scalar (z : K) : Term D K Bool
  | cap {J : Type} (a b : Term D K J) : Term D K J
  | sub {J L : Type} (fin : Fintype J) (p : J → Option L) (a : Term D K J) : Term D K L
  | project {J L : Type} (fin : Fintype J) (p : L → J) (a : Term D K J) : Term D K L

namespace Term
variable {V E I J : Type} [AddCommGroup V] [Field E] {D : Old V}
  {B : Subfield E} {K : Subalgebra B E}

def actual (f : E →+* AddMonoid.End V) : {J : Type} → Term D K J → Set (J → V)
  | _, .old P _ => P
  | _, .scalar z => ScalarTerms.graph (f z.val)
  | _, .cap a b => actual f a ∩ actual f b
  | _, .sub _ p a => ScalarSyntax.sub p (actual f a)
  | _, .project _ p a => select p '' actual f a

def expanded [Fintype I] (f : E →+* AddMonoid.End V) (b : Basis I B K) :
    {J : Type} → Term D K J → Set (I × J → V)
  | _, .old P _ => copies I P
  | _, .scalar z => matrixGraph (f.comp B.subtype) (regular b z)
  | _, .cap a a' => expanded f b a ∩ expanded f b a'
  | _, .sub _ p a => ScalarSyntax.sub (along I p) (expanded f b a)
  | _, .project _ p a => select (across I p) '' expanded f b a

variable [Fintype I] [Module ℚ V] {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ}
  {H : Ambient S} {f : E →+* AddMonoid.End V} {b : Basis I B K}
  (C : Context H D f (entries b)) (name : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
  (arith : ∀ z : K, H.alg.has (ScalarTerms.graph (f z.val)))

include C name arith

theorem matching [fin : Fintype J] (t : Term D K J) :
    Match H D f (entries b) (actual f t) (expanded f b t) := by
  revert fin
  induction t with
  | old _ hp => intro; exact C.old hp
  | scalar z => intro; exact C.scalar name (arith z) (coordinates b z)
  | cap _ _ ih ih' => intro; exact Match.cap C ih ih'
  | sub fin p _ ih =>
    intro
    letI := fin
    exact Match.sub C ih p
  | project fin p _ ih =>
    intro
    letI := fin
    exact Match.project C ih p

theorem rank_law [Fintype J] (t : Term D K J) :
    S.G.d (actual f t) = S.G.d (expanded f b t) / Fintype.card I := by
  letI : Nonempty I := b.index_nonempty
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card I : ℝ) ≠ 0),mul_comm]
  exact (t.matching C name arith).rank

#print axioms matching
#print axioms rank_law

end Term
end Graviterra.ColumnCompanion
end
