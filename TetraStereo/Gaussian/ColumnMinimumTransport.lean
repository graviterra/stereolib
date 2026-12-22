import TetraStereo.Gaussian.ColumnMinimumWeighted

/-!
# Graviterra — greatest minimizers are invariant under nonunits too

Apply rank-nullity to the map on P and on P intersected with the
preimage of P. Their kernels coincide. The exact rank identity so
obtained also applies after intersection with any invariant target.
It forces both new old labels to minimize whenever P does. The greatest
minimizer is therefore stable under the map. No inverse, splitting or
unit decomposition is used.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Hat Set
variable {S : Hat.System} {I J : Type} [Fintype I] [Fintype J]
  {A : Arity S I} {P B : Set (I → Space S)} {t : (I → Space S) → (I → Space S)}

def grow (t : (I → Space S) → (I → Space S)) (P : Set (I → Space S)) := join P (t '' P)
def stay (t : (I → Space S) → (I → Space S)) (P : Set (I → Space S)) := P ∩ t ⁻¹' P

structure Transport (A : Arity S I) (t : (I → Space S) → (I → Space S)) : Prop where
  push : ∀ {P}, A.has P → A.has (t '' P)
  pull : ∀ {P}, A.has P → A.has (t ⁻¹' P)
  image : ∀ {P}, Named P → Named (t '' P)
  preimage : ∀ {P}, Named P → Named (t ⁻¹' P)
  nullity : ∀ {P}, Named P → rank P = rank (t '' P) + rank {v ∈ P | t v = 0}

namespace Transport
variable (H : Transport A t)
include H

omit [Fintype J] in
lemma balance (hp : Named P) :
    rank (grow t P) + rank (stay t P) = rank P + rank P := by
  have h := H.nullity (cap hp (H.preimage hp))
  have e : t '' (P ∩ t ⁻¹' P) = P ∩ t '' P := by
    ext y
    exact ⟨fun ⟨x,hx,eq⟩ => ⟨eq ▸ (show t x ∈ P from hx.2),x,hx.1,eq⟩,
      fun ⟨hy,x,hx,eq⟩ => ⟨x,⟨hx,show t x ∈ P from eq.symm ▸ hy⟩,eq⟩⟩
  have f : {v ∈ P ∩ t ⁻¹' P | t v = 0} = {v ∈ P | t v = 0} := by
    ext v
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,show t v ∈ P from h.2.symm ▸ zero hp⟩,h.2⟩⟩
  rw [e,f] at h
  unfold grow stay
  linarith only [h,H.nullity hp,modular hp (H.image hp)]

omit [Fintype J] in
lemma contact_gain (hp : Named P) (hz : Named B) (keep : MapsTo t B B) :
    rank (P ∩ B) + rank (P ∩ B) ≤ rank (grow t P ∩ B) + rank (stay t P ∩ B) := by
  rw [← H.balance (cap hp hz)]
  apply add_le_add
  · apply mono (sum (cap hp hz) (H.image (cap hp hz))) (cap (sum hp (H.image hp)) hz)
    rintro _ ⟨u,hu,_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨⟨_,hu.1,_,⟨v,hv.1,rfl⟩,rfl⟩,add hz hu.2 (keep hv.2)⟩
  exact mono (cap (cap hp hz) (H.preimage (cap hp hz))) (cap (cap hp (H.preimage hp)) hz)
    (fun _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩)

theorem exchange (u : ℝ) (b : J → ℝ) (W : J → Set (I → Space S)) (hb : ∀ j, 0 ≤ b j)
    (hw : ∀ j, Named (W j)) (keep : ∀ j, MapsTo t (W j) (W j)) (hp : Named P) :
    value u b W (grow t P) + value u b W (stay t P) ≤ value u b W P + value u b W P :=
  compare u b W hb (H.balance hp) (fun j => H.contact_gain hp (hw j) (keep j))

end Transport

theorem invariant (A : Arity S I) (u : ℝ) (b : J → ℝ) (W : J → Set (I → Space S))
    (hb : ∀ j, 0 ≤ b j) (hw : ∀ j, Named (W j)) :
    ∃ P, A.has P ∧ (∀ Q, A.has Q → value u b W P ≤ value u b W Q) ∧
      (∀ Q, A.has Q → value u b W Q ≤ value u b W P → Q ⊆ P) ∧
      ∀ t, Transport A t → (∀ j, MapsTo t (W j) (W j)) → MapsTo t P P := by
  obtain ⟨P,hp,least,greatest⟩ := largest u b W hb hw A
  refine ⟨P,hp,least,greatest,?_⟩
  intro t H keep v hv
  have h := H.exchange u b W hb hw keep (A.named hp)
  have e : value u b W P ≤ value u b W (stay t P) := least _ (A.inf hp (H.pull hp))
  have g : value u b W (grow t P) ≤ value u b W P := by linarith only [h,e]
  exact greatest _ (A.sup hp (H.push hp)) g ⟨0,zero (A.named hp),_,⟨v,hv,rfl⟩,zero_add _⟩

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.Transport.balance
#print axioms Graviterra.ColumnMinimum.Transport.contact_gain
#print axioms Graviterra.ColumnMinimum.Transport.exchange
#print axioms Graviterra.ColumnMinimum.invariant
