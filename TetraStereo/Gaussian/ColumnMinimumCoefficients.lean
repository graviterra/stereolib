import TetraStereo.Gaussian.ColumnMinimumOrder

/-!
# Graviterra — the exact weighted reduction to ordinary coefficient spaces

This is the finite-arity formula of GAP §3. The local assumptions are
the dichotomy for invariant unary labels and the scalar description of
old central graphs, with the old coefficient field B supplied. The
larger arithmetic coefficient field E may have arbitrary degree over B.

The same optimizer is largest in both orders. In particular the formula
compares minima, not merely infima or a dense subset of the old diagram.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Set Hat ScalarTerms ColumnInvariant
variable {S : Hat.System} {D : Old (Space S)} {I J E : Type} [Fintype I] [Fintype J]
  [Field E] {f : E →+* AddMonoid.End (Space S)} {B : Subfield E} {P : Set (I → Space S)}

def objective (B : Subfield E) (u : ℝ) (b : J → ℝ) (W : J → Submodule E (I → E))
    (Y : Submodule B (I → B)) : ℝ :=
  u * (Module.finrank B Y : ℝ) -
    ∑ j, b j * (Module.finrank E (enlarge B Y ⊓ W j : Submodule E (I → E)) : ℝ)

variable (u : ℝ) (b : J → ℝ) (W : J → Submodule E (I → E))

theorem value_trace (hp : Named P) (st : Stable (f.comp B.subtype) P)
    (hw : ∀ j, Named (model f (W j))) :
    value u b (fun j => model f (W j)) P =
      objective B u b W (trace (f.comp B.subtype) hp) := by
  unfold value objective
  rw [trace_rank hp st]
  have e (j : J) : rank (P ∩ model f (W j)) = (Module.finrank E
      (enlarge B (trace (f.comp B.subtype) hp) ⊓ W j : Submodule E (I → E)) : ℝ) := by
    rw [trace_rank (cap hp (hw j)) (stable_inf st.extend_field (model_stable f (W j))),
      trace_inf hp (hw j) f,trace_extend hp st,trace_model (W j) (hw j)]
  exact congrArg (fun x : ℝ => u * (Module.finrank B (trace (f.comp B.subtype) hp) : ℝ) - x)
    (Finset.sum_congr rfl fun j _ => congrArg (b j * ·) (e j))

theorem value_model (hw : ∀ j, Named (model f (W j))) (Y : Submodule B (I → B))
    (hy : Named (model (f.comp B.subtype) Y)) :
    value u b (fun j => model f (W j)) (model (f.comp B.subtype) Y) =
      objective B u b W Y := by
  rw [value_trace u b W hy (model_stable (f.comp B.subtype) Y) hw,trace_model]

structure Winner (D : Old (Space S)) (f : E →+* AddMonoid.End (Space S)) (B : Subfield E)
    (u : ℝ) (b : J → ℝ) (W : J → Submodule E (I → E)) (Y : Submodule B (I → B)) : Prop where
  old : D.has (model (f.comp B.subtype) Y)
  equal : value u b (fun j => model f (W j)) (model (f.comp B.subtype) Y) = objective B u b W Y
  minimum : ∀ Q, D.has Q → objective B u b W Y ≤ value u b (fun j => model f (W j)) Q
  greatest : ∀ Q, D.has Q → value u b (fun j => model f (W j)) Q ≤ objective B u b W Y →
    Q ⊆ model (f.comp B.subtype) Y
  ordinary : ∀ Z, objective B u b W Y ≤ objective B u b W Z
  largest : ∀ Z, objective B u b W Z ≤ objective B u b W Y → Z ≤ Y

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (lin : WithLinear D ℚ)
  (hs : Simple D) (cen : Center D f B)
  (old : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
  (hb : ∀ j, 0 ≤ b j)

include hd cl lin hs cen old hb

theorem exact_minimum (hw : ∀ j, Named (model f (W j)))
    (inv : ∀ j, Invariant D (model f (W j))) :
    ∃ Y, Winner D f B u b W Y := by
  obtain ⟨P,hp,m,g,k⟩ := weighted hd cl lin u b (fun j => model f (W j)) hb hw
  have h : Invariant D P := fun T ht => k T ht (fun j => inv j T ht)
  obtain ⟨_,_,rows⟩ := h.describe hd hs cen hp
  let Y := trace (f.comp B.subtype) (hd hp)
  have name : ∀ a, (ambient S).alg.has (ScalarTerms.graph (f.comp B.subtype a)) :=
    fun a => hd (old a)
  have hy : model (f.comp B.subtype) Y = P := model_trace name (hd hp) rows.stable
  have eq : value u b (fun j => model f (W j)) P = objective B u b W Y :=
    value_trace u b W (hd hp) rows.stable hw
  have all (Z : Submodule B (I → B)) : D.has (model (f.comp B.subtype) Z) :=
    model_old (f := f.comp B.subtype) hd cl lin old Z
  refine ⟨Y,all Y,by rw [hy,eq],?_,?_,?_,?_⟩
  · exact fun Q hq => eq.ge.trans (m Q hq)
  · intro Q hq e
    rw [hy]
    exact g Q hq (e.trans_eq eq.symm)
  · intro Z
    exact (eq.ge.trans (m _ (all Z))).trans_eq (value_model u b W hw Z (hd (all Z)))
  intro Z e
  apply (model_le name).mp
  rw [hy]
  exact g _ (all Z) ((value_model u b W hw Z (hd (all Z))).le.trans (e.trans_eq eq.symm))

theorem coefficients (graphs : ∀ a, (ambient S).alg.has (ScalarTerms.graph (f a)))
    (keep : ∀ a, ScalarTable.Preserves D (f a)) :
    ∃ Y, Winner D f B u b W Y :=
  exact_minimum u b W hd cl lin hs cen old hb (fun j => model_named graphs (W j))
    (fun j => (model_stable f (W j)).invariant keep)

theorem test_coefficients (graphs : ∀ a, (ambient S).alg.has (ScalarTerms.graph (f a)))
    (keep : ∀ a, ScalarTable.Preserves D (f a)) (c : ℝ) :
    (∀ P, D.has P → c ≤ value u b (fun j => model f (W j)) P) ↔
      ∀ Y, c ≤ objective B u b W Y := by
  obtain ⟨Y,h⟩ := coefficients u b W hd cl lin hs cen old hb graphs keep
  exact ⟨fun t Z => ((t _ h.old).trans_eq h.equal).trans (h.ordinary Z),
    fun t P hp => (t Y).trans (h.minimum P hp)⟩

end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.value_trace
#print axioms Graviterra.ColumnMinimum.value_model
#print axioms Graviterra.ColumnMinimum.exact_minimum
#print axioms Graviterra.ColumnMinimum.coefficients
#print axioms Graviterra.ColumnMinimum.test_coefficients
