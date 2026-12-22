import TetraStereo.Gaussian.ScalarFrames

/-!
# Graviterra — coordinate identities for simultaneous copies of the Gaussian space

Each partial coordinate selection is an arithmetic endomorphism. A mask
keeps selected coordinates. A broadcast fills every component with the
value of one coordinate. These identities hold on the original vectors.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

def mask (s : Finset I) := frame u hu (fun j => if j ∈ s then some j else none)
def broadcast (i : I) := frame u hu (fun _ : I => some i)

theorem mask_graph (s : Finset I) :
    (ambient (model I u hu)).alg.has (ScalarTerms.graph (mask u hu s)) :=
  has_graph _ (frameStage _ _ _)

omit [DecidableEq I] in
theorem broadcast_graph (i : I) :
    (ambient (model I u hu)).alg.has (ScalarTerms.graph (broadcast u hu i)) :=
  has_graph _ (frameStage _ _ _)

theorem mask_raw (s : Finset I) (f : Raw (model I u hu)) :
    mask u hu s (realize (model I u hu) f) = realize (model I u hu)
      (fun n w j => if j ∈ s then f n w j else 0) := by
  unfold mask frame
  rw [liftEnd_apply]
  apply congrArg
  funext n w j
  change (if j ∈ s then some j else none : Option I).elim 0 (f n w) = _
  split <;> rfl

omit [DecidableEq I] in
theorem broadcast_raw (i : I) (f : Raw (model I u hu)) :
    broadcast u hu i (realize (model I u hu) f) =
      realize (model I u hu) (fun n w _ => f n w i) := rfl

variable {s t : Finset I} {i : I} (x : V I u hu)

theorem empty : mask u hu ∅ x = 0 := by
  obtain ⟨f,rfl⟩ := onto _ x
  rw [mask_raw]
  simp only [Finset.notMem_empty,↓reduceIte]
  exact (realize (model I u hu)).map_zero

theorem full : mask u hu Finset.univ x = x := by
  obtain ⟨f,rfl⟩ := onto _ x
  rw [mask_raw]
  simp

theorem inside (h : s ⊆ t) : mask u hu s (mask u hu t x) = mask u hu s x := by
  obtain ⟨f,rfl⟩ := onto _ x
  rw [mask_raw,mask_raw,mask_raw]
  apply congrArg
  funext n w j
  by_cases a : j ∈ s
  · simp [a,h a]
  simp [a]

theorem disjoint (h : i ∉ s) : mask u hu s (mask u hu {i} x) = 0 := by
  obtain ⟨f,rfl⟩ := onto _ x
  rw [mask_raw,mask_raw,← (realize (model I u hu)).map_zero]
  apply congrArg
  funext n w j
  change (if j ∈ s then (if j ∈ ({i} : Finset I) then f n w j else 0) else 0) = 0
  by_cases a : j = i
  · subst j
    simp [h]
  simp [a]

theorem at_mask (h : i ∈ s) : broadcast u hu i (mask u hu s x) = broadcast u hu i x := by
  obtain ⟨f,rfl⟩ := onto _ x
  rw [mask_raw,broadcast_raw,broadcast_raw]
  simp [h]

omit [DecidableEq I] in
theorem broadcast_twice (i j : I) :
    broadcast u hu i (broadcast u hu j x) = broadcast u hu j x := by
  obtain ⟨f,rfl⟩ := onto _ x
  rfl

theorem split_insert (h : i ∉ s) : mask u hu (insert i s) x =
    mask u hu s x + mask u hu {i} (broadcast u hu i x) := by
  obtain ⟨f,rfl⟩ := onto _ x
  rw [broadcast_raw,mask_raw,mask_raw,mask_raw,← map_add]
  apply congrArg
  funext n w j
  by_cases a : j = i
  · subst j
    simp [h]
  simp [a]

theorem separate (h : ∀ j, broadcast u hu j x = 0) : x = 0 := by
  have p (s : Finset I) : mask u hu s x = 0 := by
    induction s using Finset.induction_on with
    | empty => exact empty u hu x
    | @insert i s hi ih => rw [split_insert u hu x hi,ih,h,(mask u hu {i}).map_zero,add_zero]
  simpa only [full] using p Finset.univ

#print axioms mask_graph
#print axioms broadcast_graph
#print axioms inside
#print axioms disjoint
#print axioms at_mask
#print axioms split_insert
#print axioms separate

end Graviterra.Gaussian.Cycle
end
