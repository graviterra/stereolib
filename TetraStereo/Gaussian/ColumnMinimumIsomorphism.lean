import TetraStereo.Gaussian.ColumnMinimumOrder

/-!
# Graviterra — the whole invariant geometry on a simple piece

In each finite arity, the invariant old predicates and the ordinary
subspaces over the old coefficient field form isomorphic partially
ordered sets. The identification sends arithmetic rank to ordinary
dimension. It is canonical for the given scalar action.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Set Hat ScalarTerms ColumnInvariant
variable {S : Hat.System} {D : Old (Space S)} {I E : Type} [Fintype I] [Field E]
  {f : E →+* AddMonoid.End (Space S)} {B : Subfield E}

abbrev Fixed (D : Old (Space S)) (I : Type) :=
  {P : Set (I → Space S) // D.has P ∧ Invariant D P}

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (lin : WithLinear D ℚ)
  (hs : Simple D) (cen : Center D f B)
  (old : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
  (keep : ∀ a : B, ScalarTable.Preserves D (f a.val))

omit [Module ℚ (Space S)] in
include hd hs cen in
theorem fixed_stable (P : Fixed D I) : Stable (f.comp B.subtype) P.val := by
  obtain ⟨_,_,r⟩ := P.property.2.describe hd hs cen P.property.1
  exact r.stable

def invariant_iso (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
    (lin : WithLinear D ℚ) (hs : Simple D) (cen : Center D f B)
    (old : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
    (keep : ∀ a : B, ScalarTable.Preserves D (f a.val)) (I : Type) [Fintype I] :
    Fixed D I ≃o Submodule B (I → B) where
  toFun P := trace (f.comp B.subtype) (hd P.property.1)
  invFun W := ⟨_,model_old (f := f.comp B.subtype) hd cl lin old W,
    (model_stable (f.comp B.subtype) W).invariant keep⟩
  left_inv P := Subtype.ext
    (model_trace (f := f.comp B.subtype) (fun a => hd (old a))
      (hd P.property.1) (fixed_stable hd hs cen P))
  right_inv W := trace_model W
    (hd (model_old (f := f.comp B.subtype) hd cl lin old W))
  map_rel_iff' := fun {P Q} => trace_le (hd P.property.1) (hd Q.property.1)
    (fixed_stable hd hs cen P) (fixed_stable hd hs cen Q)

theorem invariant_iso_rank (P : Fixed D I) :
    rank P.val = (Module.finrank B (invariant_iso hd cl lin hs cen old keep I P) : ℝ) :=
  trace_rank (hd P.property.1) (fixed_stable hd hs cen P)

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.fixed_stable
#print axioms Graviterra.ColumnMinimum.invariant_iso
#print axioms Graviterra.ColumnMinimum.invariant_iso_rank
