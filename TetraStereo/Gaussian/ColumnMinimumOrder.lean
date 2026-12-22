import TetraStereo.Gaussian.ColumnMinimumModel
import TetraStereo.Gaussian.ColumnMinimumExtend

/-!
# Graviterra — inclusion, recovery and scalar extension

For arithmetic labels stable under the full coefficient-linear
endomorphism algebra, their coefficient spaces determine actual
inclusion. In particular, extending scalars does not change the
corresponding subset of the arithmetic space.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Set Hat ColumnInvariant ScalarTerms
variable {S : Hat.System} {I E : Type} [Fintype I] [Field E]
  {P Q : Set (I → Space S)} {f : E →+* AddMonoid.End (Space S)} {B : Subfield E}

omit [Fintype I] in
theorem stable_inf (h : Stable f P) (k : Stable f Q) : Stable f (P ∩ Q) :=
  fun T ht x hx => ⟨h T ht x hx.1,k T ht x hx.2⟩

theorem trace_le (hp : Named P) (hq : Named Q) (p : Stable f P) (q : Stable f Q) :
    trace f hp ≤ trace f hq ↔ P ⊆ Q := by
  constructor
  · intro le
    have e : P ∩ Q = P := by
      by_contra ne
      have r := strict (cap hp hq) hp inter_subset_left ne
      rw [trace_rank (cap hp hq) (stable_inf p q),trace_rank hp p,trace_inf hp hq f,
        inf_eq_left.mpr le] at r
      exact lt_irrefl _ r
    exact fun _ hx => (e.symm.subset hx).2
  exact fun sub _ h v => sub (h v)

theorem trace_eq (hp : Named P) (hq : Named Q) (p : Stable f P) (q : Stable f Q) :
    trace f hp = trace f hq ↔ P = Q :=
  ⟨fun e => Subset.antisymm ((trace_le hp hq p q).mp e.le) ((trace_le hq hp q p).mp e.ge),
   fun e => by subst Q; rfl⟩

variable [Module ℚ (Space S)] (graphs : ∀ a, (ambient S).alg.has (ScalarTerms.graph (f a)))
include graphs

theorem model_trace (hp : Named P) (p : Stable f P) :
    model f (trace f hp) = P := by
  apply (trace_eq (model_named graphs _) hp (model_stable _ _) p).mp
  exact trace_model _ _

theorem model_le {U W : Submodule E (I → E)} :
    model f U ⊆ model f W ↔ U ≤ W := by
  rw [← trace_le (model_named graphs U) (model_named graphs W) (model_stable _ _)
    (model_stable _ _),trace_model,trace_model]

theorem model_extend (W : Submodule B (I → B)) :
    model (f.comp B.subtype) W = model f (enlarge B W) := by
  have hw := model_named (f := f.comp B.subtype) (fun a => graphs a.val) W
  have e := model_trace graphs hw (model_stable _ W).extend_field
  rw [trace_extend hw (model_stable _ W),trace_model] at e
  exact e.symm

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.trace_le
#print axioms Graviterra.ColumnMinimum.model_trace
#print axioms Graviterra.ColumnMinimum.model_le
#print axioms Graviterra.ColumnMinimum.model_extend
