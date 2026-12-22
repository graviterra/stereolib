import TetraStereo.Gaussian.ScalarColumnAtom

/-!
# Graviterra — distance to arbitrary binary labels

The least graph distance over the old binary relations is exactly
one minus the mass at degree one, with no simplicity assumptions.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable

def pairIndex : Bool ≃ Index 1 Unit where
  toFun b := if b then (1,()) else (0,())
  invFun p := decide (p.1 = 1)
  left_inv := by decide
  right_inv := by decide

variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {P : Set (Bool → Space S)} {Q : Set (Index 1 Unit → Space S)}

theorem list_pair :
    list X {v : Index 1 Unit → Space S | v ∘ pairIndex ∈ P} =
      {v | v ∘ pairIndex ∈ P ∩ ScalarTerms.graph X} := by
  ext v
  apply and_congr_right
  intro _
  rw [res_zero]
  constructor
  · intro h; exact (h (0,())).symm
  intro h p
  obtain ⟨i,j⟩ := p
  have e : i = 0 := Subsingleton.elim _ _
  subst i
  exact Eq.symm h

theorem pair_gain (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hp : (ambient S).alg.has P) :
    gain X {v : Index 1 Unit → Space S | v ∘ pairIndex ∈ P} =
      1 - ScalarTable.dist (ranked S) P (ScalarTerms.graph X) := by
  rw [gain,list_pair,ScalarTable.dist,graph_rank (ranks S) hx,reindex_rank (ranks S) hp pairIndex,
    reindex_rank (ranks S) ((ambient S).alg.cap hp hx) pairIndex]
  rw [Nat.cast_one]
  let a := rank {v | v ∘ pairIndex ∈ P}
  let b := rank {v | v ∘ pairIndex ∈ P ∩ ScalarTerms.graph X}
  change (1+1)*b - a = 1 - (a + 1 - 2*b)
  ring

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
include hd cl l hx keep

theorem nearest :
    IsLeast {a : ℝ | ∃ P : Set (Bool → Space S), D.has P ∧
      ScalarTable.dist (ranked S) P (ScalarTerms.graph X) = a}
      (1 - (distribution hd cl l hx keep).mass 0) := by
  rw [DegreeLaw.mass_zero,representation]
  constructor
  · obtain ⟨Q,hq,e,_⟩ := maximizer hd cl l hx 1
    have hp := D.pull pairIndex.symm hq
    refine ⟨_,hp,?_⟩
    have a : {v : Index 1 Unit → Space S | (v ∘ pairIndex) ∘ pairIndex.symm ∈ Q} = Q := by
      ext v
      simp [Function.comp_assoc]
    have h := pair_gain hx (hd hp)
    change gain X {v | (v ∘ pairIndex) ∘ pairIndex.symm ∈ Q} = _ at h
    rw [a,e] at h
    linarith only [h]
  rintro _ ⟨P,hp,rfl⟩
  have h := le_potential hd cl l hx (D.pull pairIndex hp)
  rw [pair_gain hx (hd hp)] at h
  linarith only [h]

theorem named_iff_atom : D.has (ScalarTerms.graph X) ↔
    distribution hd cl l hx keep = DegreeLaw.atom 0 := by
  have h := nearest hd cl l hx keep
  constructor
  · intro g
    have a := h.2 ⟨_,g,ScalarTable.dist_self _ _⟩
    apply DegreeLaw.eq_atom (DegreeLaw.initial _)
    rw [← DegreeLaw.mass_zero]
    exact sub_nonpos.mp a
  intro e
  obtain ⟨P,hp,hq⟩ := h.1
  rw [e] at hq
  change ScalarTable.dist (ranked S) P (ScalarTerms.graph X) = 1 - 1 at hq
  rw [sub_self] at hq
  exact (dist_zero (ranks S) (hd hp) hx hq.le) ▸ hp

#print axioms pair_gain
#print axioms nearest
#print axioms named_iff_atom
end Graviterra.ScalarIteration
end
