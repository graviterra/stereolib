import TetraStereo.Gaussian.ScalarJointAutomorphism
import TetraStereo.Gaussian.ScalarGenericSwap

/-!
# Graviterra — exact one-variable criterion for a completed exchange

For an orbit and an ordinary comparison, the following are equivalent.
The candidate has the generic one-operator rank profile. All joint unary
tests agree in both orders. There is a rank-preserving involution of the
completed joint diagram fixing every old predicate. The implication to
one-variable agreement uses actual ranks, without assuming that arbitrary
vector-space isomorphisms of the old predicates preserve new ranks.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function ScalarTerms ScalarPairs ScalarTable Hat
section
variable {V I J K : Type} [AddCommGroup V] [Fintype I] [Fintype J] [Fintype K]
  {D : Old V} {P : Set (I → V)} {X : V →+ V}

theorem response_in (hp : D.has P) (hx : D.has (ScalarTerms.graph X))
    (i o : J → I) (k : K → I) : D.has (response P i o k X) := by
  let f (j : J) (b : Bool) := if b then o j else i j
  have h : D.has (part (residual i o X) P) := by
    have t := D.cap hp (D.all (fun j => {v | v ∘ f j ∈ ScalarTerms.graph X})
      (fun j => D.pull (f j) hx))
    convert t using 1
    ext v
    simp only [part,mem_setOf_eq,mem_inter_iff,res_zero]
    apply and_congr_right
    intro _
    exact forall_congr' (fun _ => eq_comm)
  have r := D.project (I := K) (J := I) (D.cap (D.pull Sum.inr h)
    (D.pull Sum.swap (select_has D k)))
  convert r using 1
  ext v
  exact ⟨fun ⟨u,hu,e⟩ => ⟨u,hu,e.symm⟩,fun ⟨u,hu,e⟩ => ⟨u,hu,e.symm⟩⟩
end

variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {X Y : Space S →+ Space S} {g : Space S ≃ₗ[ℚ] Space S}
  {E : Type} {C : E → Space S →+ Space S} {q : ℕ → E} {U : ℕ → Space S →+ Space S}

theorem Motion.agrees (hg : Motion D (pairOp X Y) g) (hd : InAmbient (ambient S) D)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) : Agrees (ranked S) D X Y := by
  intro I J K _ _ _ P hp i o k
  have hr : Full (ambient S) D (pairOp X Y) (response P i o k X) :=
    ⟨response_in (hd hp) hx i o k,ScalarClosed.exact_point _
      (response_in (D := finite D (pairOp X Y)) (includes _ hp)
        (adjoins D (pairOp X Y) false) i o k)⟩
  have eq : translate g (response P i o k X) = response P i o k Y :=
    act_response (L := g.toAddEquiv) (X := X) (Y := Y) (hg.fixed hp) (hg.exchange false) i o k
  have e := hg.rank hr
  rw [eq] at e
  exact e.symm

theorem same_iff_motion (hd : InAmbient (ambient S) D) (lin : WithLinear D ℚ)
    (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) :
    SameRanks (ranked S) D (pairOp X Y) ↔ ∃ g, Motion D (pairOp X Y) g := by
  constructor
  · intro hr
    have ht : Facts (ambient S) D (pairOp X Y) :=
      ⟨hd,fun b => by cases b; exact hx; exact hy,hr⟩
    obtain ⟨j,hj,_⟩ := exists_motion ht lin
    exact ⟨j,hj⟩
  rintro ⟨j,hj⟩ n P hp
  have mem : Full (ambient S) D (pairOp X Y) (see X Y P) :=
    ⟨(ambient S).alg.observe (hd hp) hx hy,ScalarClosed.exact_point _
      ⟨two (pairOp X Y) P,⟨_,_,hp,rfl⟩,rfl⟩⟩
  have eq : translate j (see X Y P) = see Y X P :=
    act_observation (L := j.toAddEquiv) (X := X) (Y := Y) (X' := Y) (Y' := X)
      P (hj.fixed hp) (hj.exchange false) (hj.exchange true)
  have e := hj.rank mem
  rw [eq] at e
  change (ranked S).G.d (see Y X P) = (ranked S).G.d (see X Y P) at e
  rw [(ranks S).one ((ambient S).alg.observe (hd hp) hy hx),
    (ranks S).one ((ambient S).alg.observe (hd hp) hx hy)] at e
  exact e.symm

variable (M : Setup (ambient S) D C q U) (l : WithLinear D ℚ)
  (oldq : ∀ j, D.has (ScalarTerms.graph (C (q j))))

include M l oldq

theorem swap_iff (c : E) :
    Agrees (ranked S) D (U 0) (C c) ↔ ∃ g, Motion D (pairOp (U 0) (C c)) g := by
  constructor
  · intro a
    obtain ⟨g,hg,_⟩ := exists_motion (M.facts_of_agrees oldq a) l
    exact ⟨g,hg⟩
  rintro ⟨_,hg⟩
  exact hg.agrees M.old (M.full.has (.inr 0))

theorem same_iff (c : E) :
    SameRanks (ranked S) D (pairOp (U 0) (C c)) ↔ Agrees (ranked S) D (U 0) (C c) :=
  (same_iff_motion M.old l (M.full.has (.inr 0)) (M.ordinary.has c)).trans
    (swap_iff M l oldq c).symm

theorem small (sep : ScalarTable.Dense (ranked S) D) :
    {c | ¬ Agrees (ranked S) D (U 0) (C c)}.Countable := by
  apply (countable_exceptions M sep).mono
  intro c hc hr
  exact hc ((same_iff M l oldq c).mp hr)

#print axioms response_in
#print axioms Motion.agrees
#print axioms same_iff_motion
#print axioms swap_iff
#print axioms same_iff
#print axioms small

end Graviterra.ScalarJoint
end
