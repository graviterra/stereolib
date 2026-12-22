import TetraStereo.Gaussian.ScalarRealEnvelope

/-!
# Graviterra — histories of a projected experiment

Every time slice is an old witness. Its output is a possible input,
and the next witness uses exactly that value. The readout can be any
finite selection, independent of the width of the equations.
-/

noncomputable section
namespace Graviterra.ScalarIteration.Signal

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {n : ℕ} {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {P : Set (I → Space S)} (i o : J → I) (k : K → I)

def row (t : Fin (n+1)) (j : I) : Index n I := (t,j)

def run (P : Set (I → Space S)) (n : ℕ) : Set (Index n I → Space S) :=
  {v | (∀ t, select (row t) v ∈ P ∧ select o (select (row t) v) ∈ select i '' P) ∧
    ∀ t : Fin n, ∀ j : J, v (t.castSucc,o j) = v (t.succ,i j)}

def read (k : K → I) (p : Index n K) : Index n I := (p.1,k p.2)

def trace (P : Set (I → Space S)) (n : ℕ) := select (read k) '' run i o P n

theorem available (hp : D.has P) (n : ℕ) : D.has (run i o P n) := by
  have h := ScalarMatrixRules.map_image (select_has D i) hp
  have g := D.cap hp (D.pull o h)
  have u := D.all (fun t : Fin (n+1) => {v : Index n I → Space S | v ∘ row t ∈
      P ∩ {x | x ∘ o ∈ select i '' P}}) (fun t => D.pull (row t) g)
  refine D.cap u (D.all (fun t : Fin n => {v | ∀ j, v (t.castSucc,o j) = v (t.succ,i j)}) ?_)
  intro t
  apply D.all (fun j : J => {v | v (t.castSucc,o j) = v (t.succ,i j)})
  exact fun j => D.pull (fun b => if b then (t.succ,i j) else (t.castSucc,o j)) D.diag

theorem observed (hp : D.has P) (n : ℕ) : D.has (trace i o k P n) :=
  ScalarMatrixRules.map_image (select_has D (read k)) (available i o hp n)

omit [Fintype I] [Fintype J] [Fintype K] in
theorem front {v} (h : v ∈ run i o P (n+1)) : select prev v ∈ run i o P n :=
  ⟨fun t => h.1 t.castSucc,fun t => h.2 t.castSucc⟩

omit [Fintype I] [Fintype J] [Fintype K] in
theorem back {v} (h : v ∈ run i o P (n+1)) : select next v ∈ run i o P n :=
  ⟨fun t => h.1 t.succ,fun t => h.2 t.succ⟩

omit [Fintype I] [Fintype J] [Fintype K] in
theorem shorter : select prev '' trace i o k P (n+1) ⊆ trace i o k P n := by
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  exact ⟨_,front i o hv,rfl⟩

omit [Fintype J] in
theorem lift (hp : D.has P) (keep : Preserves D X)
    {v} (h : v ∈ part (residual i o X) P) (n : ℕ) : column X v n ∈ run i o P n := by
  have a (t : ℕ) : X^[t] ∘ v ∈ P := by
    induction t with
    | zero => exact h.1
    | succ t ih => rw [iterate_succ']; exact keep hp _ ih
  have b (j) := (res_zero _ _ _ _).mp h.2 j
  refine ⟨fun t => ⟨a t.val,_,a (t.val+1),?_⟩,?_⟩
  · funext j
    exact (iterate_succ_apply X t.val (v (i j))).trans (congrArg (X^[t.val]) (b j).symm)
  intro t j
  exact (congrArg (X^[t.val]) (b j)).trans (iterate_succ_apply X t.val _).symm

omit [Fintype J] [Fintype K] in
theorem mark (hp : D.has P) (keep : Preserves D X)
    {y} (h : y ∈ response P i o k X) (n : ℕ) : column X y n ∈ trace i o k P n := by
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨_,lift i o hp keep hv n,rfl⟩

#print axioms available
#print axioms observed
#print axioms front
#print axioms back
#print axioms shorter
#print axioms lift
#print axioms mark

end Graviterra.ScalarIteration.Signal
end
