import TetraStereo.Gaussian.ScalarFrameRank

/-!
# Graviterra — transposition commutes with rational observations

Each missing coordinate becomes a full block of missing coordinates.
Transpose a tuple of independent witnesses back to obtain precisely
the required witnesses in the new indexing.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarWitness ScalarTerms ScalarTable Cycle
variable {I J K : Type} [Fintype I] [Nonempty I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}

theorem turn_iff {x y : I → V I u hu} : (∀ i, turn x i = turn y i) ↔ ∀ i, x i = y i :=
  ⟨fun h => congrFun ((twice x).symm.trans ((congrArg turn (funext h)).trans (twice y))),
   fun h => congrFun (congrArg turn (funext h))⟩

theorem amp_graph {X : V I u hu → V I u hu} (h : Uniform X) :
    amp (ScalarTerms.graph X) = {v | ∀ i, X (v (false,i)) = v (true,i)} := by
  ext v
  have e (i : I) : X (row i v false) = turn (fun d => X (v (false,d))) i :=
    congrFun (row_map h v i).symm false
  change (∀ i, X (row i v false) = row i v true) ↔ _
  simp only [e]
  exact turn_iff (x := fun i => X (v (false,i))) (y := fun i => v (true,i))

def index (f : J → Option K) (p : J × I) := (f p.1).map (fun k => (k,p.2))

theorem substitution (P : Set (J → V I u hu)) (f : J → Option K) :
    amp {v | plug v 0 ∘ f ∈ P} = {v | plug v 0 ∘ index f ∈ amp P} := by
  ext v
  refine forall_congr' fun i => ?_
  change plug (row i v) 0 ∘ f ∈ P ↔ row i (plug v 0 ∘ index f) ∈ P
  apply iff_of_eq
  apply congrArg (· ∈ P)
  funext j
  change plug (row i v) 0 (f j) =
    turn (fun d => plug v 0 ((f j).map (fun k => (k,d)))) i
  cases f j with
  | none => exact (congrFun turn_zero i).symm
  | some => rfl

def split (p : Option J × I) : (J × I) ⊕ I := match p.1 with
  | none => .inr p.2
  | some j => .inl (j,p.2)

theorem eliminated (P : Set (Option J → V I u hu)) :
    amp {v | ∃ x, plug v x ∈ P} = {v | ∃ w, Sum.elim v w ∘ split ∈ amp P} := by
  ext v
  have e (w : I → V I u hu) (i : I) :
      row i (Sum.elim v w ∘ split) = plug (row i v) (turn w i) := by
    funext j
    cases j <;> rfl
  constructor
  · intro h
    choose x hx using (show ∀ i, ∃ x, plug (row i v) x ∈ P from h)
    refine ⟨turn x,fun i => ?_⟩
    rw [e,twice]
    exact hx i
  rintro ⟨w,h⟩ i
  exact ⟨turn w i,e w i ▸ h i⟩

variable (D : Old (V I u hu))

def pulled : Old (V I u hu) where
  has := fun P => D.has (amp P)
  full := by
    intro J _
    have e : amp (univ : Set (J → V I u hu)) = univ :=
      eq_univ_of_forall fun _ _ => mem_univ _
    rw [e]
    exact D.full
  cap := by intro J _ P Q h g; rw [amp_cap]; exact D.cap h g
  sub := by intro J K _ _ f P h; rw [substitution]; exact D.sub (index f) h
  drop := by intro J _ P h; rw [eliminated]; exact D.project (D.pull split h)
  diag := by
    change D.has (amp (ScalarTerms.graph id))
    rw [amp_graph (fun _ _ => rfl)]
    exact D.all (fun i => {v : Bool × I → V I u hu | v (false,i) = v (true,i)})
      (fun i => D.pull (fun b => (b,i)) D.diag)

theorem linear [Module ℚ (V I u hu)] (h : WithLinear D ℚ) : WithLinear (pulled D) ℚ := by
  constructor
  · intro q
    change D.has (amp (ScalarTerms.graph (fun x => q • x)))
    rw [amp_graph (fun _ x => map_rat_smul _ _ x)]
    exact D.all (fun i => {v : Bool × I → V I u hu | q • v (false,i) = v (true,i)})
      (fun i => D.pull (fun b => (b,i)) (h.scalar q))
  have e : amp {v : Option Bool → V I u hu | v (some false) + v (some true) = v none} =
      {v | ∀ i, v (some false,i) + v (some true,i) = v (none,i)} := by
    ext v
    let a := fun i => v (some false,i)
    let b := fun i => v (some true,i)
    change (∀ i, turn a i + turn b i = turn (fun d => v (none,d)) i) ↔ _
    have r (i : I) : turn a i + turn b i = turn (a+b) i := (congrFun (turn_add a b) i).symm
    simp only [r]
    exact turn_iff (x := a+b) (y := fun d => v (none,d))
  change D.has (amp _)
  rw [e]
  exact D.all (fun i => {v : Option Bool × I → V I u hu |
    v (some false,i) + v (some true,i) = v (none,i)}) (fun i => D.pull (fun b => (b,i)) h.sum)

#print axioms amp_graph
#print axioms substitution
#print axioms eliminated
#print axioms pulled
#print axioms linear

end Graviterra.Gaussian.Fold
end
