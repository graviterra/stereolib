import TetraStereo.Gaussian.ScalarArithmeticRepair

/-!
# Graviterra — an isomorphism of preserver rings fixing the chosen operator

The correcting automorphism can act on every predicate in the
arithmetic closure at once. Conjugating preservers by the corrected
map therefore keeps every central arithmetic parameter as well.
-/

noncomputable section
namespace Graviterra.ArithmeticClosure

open Function Set Hat ScalarTerms ScalarTable Reconstruction
variable {S : Hat.System} {D E : Old (Space S)}
  {T g : Space S ≃+ Space S} {X : Space S →+ Space S}

theorem Match.forwards (h : Match D T X g) (hd : InAmbient (ambient S) D)
    (e : send T D E) : send g D E := by
  intro K _ P hp
  have eq : Retag.pull g.symm P = Retag.pull T.symm P := by
    ext v
    have a := h.predicates (contains hd hp) (g.symm ∘ v)
    rw [show g ∘ (g.symm ∘ v) = v from funext fun _ => g.apply_symm_apply _] at a
    exact a
  rw [eq]
  exact e hp

theorem Match.backwards (h : Match D T X g) (hd : InAmbient (ambient S) D)
    (e : send T.symm E D) : send g.symm E D := by
  intro K _ P hp
  have m : D.has (Retag.pull T P) := e hp
  have eq : Retag.pull g P = Retag.pull T P := by
    ext v
    have a := h.predicates (contains hd m) v
    rw [Retag.undo] at a
    exact a.symm
  exact eq.symm ▸ m

variable [Module ℚ (Space S)]

def asEquiv (g : Space S ≃+ Space S) : Space S ≃ₗ[ℚ] Space S :=
  { g with map_smul' := map_rat_smul g }

def move (g : Space S ≃+ Space S) := (asEquiv g).conjRingEquiv

theorem move_apply (g : Space S ≃+ Space S) (f : End S) (x : Space S) :
    move g f x = g (f (g.symm x)) := rfl

theorem move_fixed (f : End S) (c : ∀ x, g (f x) = f (g x)) : move g f = f := by
  apply LinearMap.ext
  intro x
  rw [move_apply,c,g.apply_symm_apply]

variable (hd : InAmbient (ambient S) D) (he : InAmbient (ambient S) E)
  (a : send g D E) (b : send g.symm E D)

include a b in
theorem image_eq : (endRing hd).map (move g).toRingHom = endRing he := by
  apply SetLike.ext
  intro f
  rw [Subring.mem_map]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact back_preserves b (X := z.toAddMonoidHom) hz
  intro hf
  exact ⟨(move g).symm f,back_preserves a (X := f.toAddMonoidHom) hf,
    (move g).apply_symm_apply f⟩

def iso (a : send g D E) (b : send g.symm E D) : endRing hd ≃+* endRing he :=
  ((endRing hd).equivMapOfInjective (move g).toRingHom (move g).injective).trans
    (RingEquiv.subringCongr (image_eq hd he a b))

theorem iso_apply (z : endRing hd) : (iso hd he a b z).val = move g z.val := rfl

theorem iso_fixed (z : endRing hd) (c : ∀ x, g (z.val x) = z.val (g x)) :
    (iso hd he a b z).val = z.val := move_fixed z.val c

#print axioms Match.forwards
#print axioms Match.backwards
#print axioms move_fixed
#print axioms image_eq
#print axioms iso
#print axioms iso_fixed

end Graviterra.ArithmeticClosure
end
