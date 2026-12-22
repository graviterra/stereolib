import TetraStereo.Gaussian.ScalarFrameLogic

/-!
# Graviterra — uniform rational prototypes suffice for the transposed tests

After transposition the graph of a frame selector says only that a
tuple has repeated or zero coordinates. A test with different codes
on different components becomes one shared test per tuple coordinate.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarWitness ScalarTerms ScalarTable Cycle
variable {I : Type} [Fintype I] [Nonempty I]
  (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)

theorem frame_at (e : Selector I) (i : I) (x : V I u hu) :
    broadcast u hu i (frame u hu e x) = (e i).elim 0 (fun j => broadcast u hu j x) := by
  obtain ⟨f,rfl⟩ := onto _ x
  unfold frame
  rw [liftEnd_apply,broadcast_raw]
  cases h : e i with
  | none =>
    change realize _ (fun n w _ => (e i).elim 0 (f n w)) = 0
    simp only [h,Option.elim_none]
    exact (realize _).map_zero
  | some j =>
    change realize _ (fun n w _ => (e i).elim 0 (f n w)) = broadcast u hu j (realize _ f)
    rw [broadcast_raw,h]
    rfl

theorem amp_frame (e : Selector I) :
    amp (ScalarTerms.graph (frame u hu e)) =
      {v | ∀ i, (e i).elim 0 (fun j => v (false,j)) = v (true,i)} := by
  classical
  ext v
  change (∀ d, frame u hu e (row d v false) = row d v true) ↔ _
  constructor
  · intro h i
    apply ext_broadcast u hu
    intro d
    have a := congrArg (broadcast u hu i) (h d)
    rw [frame_at,inspect] at a
    cases g : e i with
    | none => rw [g] at a; exact ((broadcast u hu d).map_zero).trans a
    | some j => rw [g,Option.elim_some,inspect] at a; exact a
  intro h d
  apply ext_broadcast u hu
  intro i
  rw [frame_at,inspect,← h i]
  cases e i with
  | none => exact (broadcast u hu d).map_zero.symm
  | some j => exact inspect v d false j

theorem selector (D : Old (V I u hu)) (e : Selector I) :
    D.has (amp (ScalarTerms.graph (frame u hu e))) := by
  rw [amp_frame]
  refine D.all (fun i => {v : Bool × I → V I u hu |
    (e i).elim 0 (fun j => v (false,j)) = v (true,i)}) ?_
  intro i
  change D.has {v : Bool × I → V I u hu | (e i).elim 0 (fun j => v (false,j)) = v (true,i)}
  cases e i with
  | none => exact D.sub (fun b => if b then some (true,i) else none) D.diag
  | some j => exact D.pull (fun b => if b then (true,i) else (false,j)) D.diag

abbrev Prototype := Residue × Params ℚ

def sensorsB (I : Type) (a : Prototype) : Frames I := prototype (fun _ => a.1)
def sensorsP (I : Type) (a : Prototype) : Tests I := fun _ _ => Shear.rational a.2

def raw (I : Type) [Fintype I] [Nonempty I] :=
  selected u hu (sensorsB I) (sensorsP I)

theorem amp_test (c : Code I) :
    amp (hat (frameCut (codes I c) Unit u hu)) =
      {v | ∀ i, slice i v ∈ hat (testLabel (sensorsB I (c.1 i,c.2 i))
        (sensorsP I (c.1 i,c.2 i)) Unit u hu)} := by
  rw [← hat_copy]
  ext v
  constructor
  · rintro ⟨f,hf,rfl⟩ i
    exact ⟨fun n w j d => f n w (j,i) d,fun n w j d => hf n w d j i,rfl⟩
  intro h
  choose f hf e using (show ∀ i, ∃ f, (∀ n w, f n w ∈
    testLabel (sensorsB I (c.1 i,c.2 i)) (sensorsP I (c.1 i,c.2 i)) Unit u hu n) ∧
      vector _ _ f = slice i v from h)
  exact ⟨fun n w p => f p.2 n w p.1,fun n w d j i => hf i n w j d,
    funext fun p => congrFun (e p.2) p.1⟩

variable [Module ℚ (V I u hu)]

theorem tests (c : Code I) :
    (raw u hu I).completed.has (amp (hat (frameCut (codes I c) Unit u hu))) := by
  rw [amp_test]
  apply (raw u hu I).completed.all (fun i => {v | slice i v ∈ hat
    (testLabel (sensorsB I (c.1 i,c.2 i)) (sensorsP I (c.1 i,c.2 i)) Unit u hu)})
  exact fun i => (raw u hu I).completed.pull (fun j => (j,i))
    ((raw u hu I).seen _ ⟨(c.1 i,c.2 i),rfl⟩)

#print axioms amp_frame
#print axioms selector
#print axioms amp_test
#print axioms tests

end Graviterra.Gaussian.Fold
end
