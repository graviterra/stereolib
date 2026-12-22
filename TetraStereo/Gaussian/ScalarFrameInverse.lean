import TetraStereo.Gaussian.ScalarFrameDiagram

/-!
# Graviterra — reconstructing each predicate from the shared diagram

An input vector is encoded by broadcasting its components to a tuple.
On every row the encoded tuple reads back as the given vector.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarTerms ScalarTable Cycle
variable {I J : Type} [Fintype I] [Nonempty I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}

def encode (v : J → V I u hu) : J × I → V I u hu := swap J (v ∘ Prod.fst)

theorem encode_apply (v : J → V I u hu) (p : J × I) :
    encode v p = broadcast u hu p.2 (v p.1) := by
  classical
  apply ext_broadcast u hu
  intro d
  exact (inspect (v ∘ Prod.fst) p.2 p.1 d).trans (broadcast_twice u hu _ _ _).symm

theorem row_encode (v : J → V I u hu) (i : I) : row i (encode v) = v := by
  unfold row encode
  rw [swap_twice]
  rfl

theorem encode_row (z : J × I → V I u hu) (i : I) :
    encode (row i z) = broadcast u hu i ∘ z :=
  funext fun p => (encode_apply _ p).trans (inspect z i p.1 p.2)

def decode (Q : Set (J × I → V I u hu)) := encode ⁻¹' Q

theorem decodes (P : Set (J → V I u hu)) : decode (amp P) = P := by
  ext v
  change (∀ i, row i (encode v) ∈ P) ↔ _
  simp only [row_encode,forall_const]

theorem inclusion {P Q : Set (J → V I u hu)} : amp P ⊆ amp Q ↔ P ⊆ Q := by
  refine ⟨fun h => ?_,fun h _ p i => h (p i)⟩
  rw [← decodes P,← decodes Q]
  exact preimage_mono h

variable (u hu) [Module ℚ (V I u hu)] [Fintype J]

theorem encode_graph : (observed I u hu).has (plot (encode (J := J))) := by
  let D := observed I u hu
  let f (p : J × I) (b : Bool) : J ⊕ (J × I) := if b then .inr p else .inl p.1
  have h := D.all (fun p : J × I => {v : J ⊕ (J × I) → V I u hu |
      broadcast u hu p.2 (v (.inl p.1)) = v (.inr p)})
    (fun p => D.pull (f p) (has_frame u hu (codes I) (fun _ => some p.2)))
  convert h using 1
  ext v
  change v ∘ Sum.inr = encode (v ∘ Sum.inl) ↔ _
  rw [eq_comm,funext_iff]
  simp only [encode_apply]
  rfl

theorem recover {Q : Set (J × I → V I u hu)} (hq : (shared u hu I).has Q) :
    (observed I u hu).has (decode Q) :=
  ScalarMatrixRules.map_preimage (encode_graph u hu) (below u hu hq)

theorem observed_iff {P : Set (J → V I u hu)} :
    (observed I u hu).has P ↔ (shared u hu I).has (amp P) :=
  ⟨reduce u hu,fun h => decodes P ▸ recover u hu h⟩

#print axioms decodes
#print axioms inclusion
#print axioms encode_graph
#print axioms recover
#print axioms observed_iff

end Graviterra.Gaussian.Fold
end
