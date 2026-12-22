import TetraStereo.Gaussian.CentralPartitionLocal
import TetraStereo.Gaussian.ScalarArity
import TetraStereo.Gaussian.ScalarFullRank

/-!
# Graviterra — agreement ranks and old unary sets

Rank of an intersection of graphs is the rank of the scalar
equalizer. If two maps are close enough, that equalizer meets a
prescribed old unary set nontrivially.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms ScalarTable
variable {V : Type} [AddCommGroup V] {D : Old V} {T U : V →+ V}
  {A C : Set V} {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}

def node (A : Set V) := {v : Unit → V | v () ∈ A}

theorem Unary.label (ha : Unary D A) (hd : InAmbient H D) : S.G.unary A :=
  read_unary H (hd ha)

variable (R : Ranks H)
include R

theorem node_rank (ha : Unary H.alg A) : S.G.d (node A) = S.G.r A := R.one ha

theorem empty_rank : S.G.r ({0} : Set V) = 0 := by
  have e : read ({0} : Set (Unit → V)) = ({0} : Set V) := by
    ext x
    exact ⟨fun h => congrFun (show (fun _ : Unit => x) = 0 from h) (),
      fun h => funext fun _ => h⟩
  rw [← e,← R.one (bot_has H.alg),R.empty]

theorem whole_rank : S.G.r (univ : Set V) = 1 := by
  have e : S.G.d (univ : Set (Unit → V)) = S.G.r (univ : Set V) := R.one H.alg.full
  rw [← e,R.whole,Fintype.card_unit,Nat.cast_one]

theorem nonzero_rank (ha : Unary H.alg A) (ne : ∃ x ∈ A, x ≠ 0) : 0 < S.G.r A := by
  obtain ⟨x,hx,nx⟩ := ne
  have h : ({0} : Set (Unit → V)) ≠ node A := by
    intro e
    have u : (fun _ : Unit => x) ∈ ({0} : Set (Unit → V)) :=
      e.symm ▸ (show (fun _ : Unit => x) ∈ node A from hx)
    exact nx (congrFun (show (fun _ : Unit => x) = 0 from u) ())
  have a := R.strict (bot_has H.alg) ha (singleton_subset_iff.mpr (H.zero ha)) h
  rw [R.empty,R.one ha] at a
  exact a

theorem retract_rank (k : Retract H.alg A T) :
    S.G.r A + S.G.r {x | T x = 0} = 1 := by
  have s : act T Unit '' univ = node A := by
    ext v
    constructor
    · rintro ⟨x,_,rfl⟩
      exact k.into (x ())
    intro hv
    exact ⟨v,mem_univ _,funext fun _ => k.fixes _ hv⟩
  have e : part (act T Unit) univ = node {x | T x = 0} := by
    ext v
    exact ⟨fun h => congrFun h.2 (), fun hv => ⟨mem_univ _,funext fun _ => hv⟩⟩
  have h := nullity R (act_has (J := Unit) k.old) H.alg.full
  rw [s,e,node_rank R k.unary,node_rank R (old_ker k.old),
    R.whole,Fintype.card_unit,Nat.cast_one] at h
  exact h.symm

theorem graph_agreement (ht : H.alg.has (ScalarTerms.graph T))
    (hu : H.alg.has (ScalarTerms.graph U)) :
    S.G.d (ScalarTerms.graph T ∩ ScalarTerms.graph U) = S.G.r {x | T x = U x} := by
  let i := fun _ : Unit => false
  have e : select i '' (ScalarTerms.graph T ∩ ScalarTerms.graph U) =
      node {x | T x = U x} := by
    ext v
    constructor
    · rintro ⟨w,⟨a,b⟩,rfl⟩
      exact a.trans b.symm
    intro hv
    exact ⟨ScalarLift.pair (v ()) (T (v ())),⟨rfl,(show T (v ()) = U (v ()) from hv).symm⟩,rfl⟩
  rw [select_rank R (H.alg.cap ht hu) i,e,node_rank R (old_equal ht hu)]
  intro v hv hz
  exact funext fun b => by
    cases b
    · exact congrFun hz ()
    exact graph_vertical ht v hv.1 (congrFun hz ())

theorem graph_distance (ht : H.alg.has (ScalarTerms.graph T))
    (hu : H.alg.has (ScalarTerms.graph U)) :
    ScalarTable.dist S (ScalarTerms.graph T) (ScalarTerms.graph U) =
      2 * (1 - S.G.r {x | T x = U x}) := by
  rw [ScalarTable.dist,graph_rank R ht,graph_rank R hu,graph_agreement R ht hu]
  ring

theorem meets_agreement (ha : Unary H.alg A) (ht : H.alg.has (ScalarTerms.graph T))
    (hu : H.alg.has (ScalarTerms.graph U))
    (small : ScalarTable.dist S (ScalarTerms.graph T) (ScalarTerms.graph U) < 2 * S.G.r A) :
    ∃ x ∈ A, x ≠ 0 ∧ T x = U x := by
  rw [graph_distance R ht hu] at small
  let W := {x | T x = U x}
  have hw : H.alg.has (node W) := old_equal ht hu
  have a : H.alg.has (node A) := ha
  have m := modular R a hw
  have b := bound R (plus_has R a hw)
  rw [Fintype.card_unit,Nat.cast_one] at b
  by_contra! bad
  have zero : node A ∩ node W = {0} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨H.zero a,H.zero hw⟩)
    intro v hv
    have e : v () = 0 := by
      by_contra nn
      exact bad _ hv.1 nn hv.2
    exact funext fun _ => e
  rw [zero,R.empty,node_rank R ha,node_rank R (old_equal ht hu)] at m
  dsimp [W] at *
  linarith only [small,m,b]

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.retract_rank
#print axioms Graviterra.CentralPartition.graph_agreement
#print axioms Graviterra.CentralPartition.graph_distance
#print axioms Graviterra.CentralPartition.meets_agreement
