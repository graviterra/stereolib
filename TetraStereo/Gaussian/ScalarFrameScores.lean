import TetraStereo.Gaussian.ScalarFrameEquiv

/-!
# Graviterra — identical normalized experiments with shared frame tests

Write the operator equations in every copy. If the operator commutes
with the broadcasts then transposition distributes through the
equations and the independent witness choices.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarTerms ScalarTable ScalarChain
variable {I J K L : Type} [Fintype I] [Nonempty I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  {X Y : V I u hu →+ V I u hu}

def liftIndex (f : J → K) : J × I → K × I := Prod.map f id

theorem projection (f : J → K) (P : Set (K → V I u hu)) :
    amp (select f '' P) = select (liftIndex f) '' amp P := by
  ext z
  constructor
  · intro h
    choose x hx he using (show ∀ i, ∃ x ∈ P, select f x = row i z from h)
    let v : K × I → V I u hu := swap K (fun p => x p.2 p.1)
    have e (i : I) : row i v = x i := by
      unfold row v
      rw [swap_twice]
      rfl
    exact ⟨v,fun i => by rw [e]; exact hx i,
      by_row fun i => (row_select f v i).trans ((congrArg (select f) (e i)).trans (he i))⟩
  rintro ⟨v,hv,rfl⟩ i
  exact ⟨row i v,hv i,rfl⟩

theorem solve (h : Uniform X) (i o : J → K) (P : Set (K → V I u hu)) :
    amp (part (residual i o X) P) =
      part (residual (liftIndex i) (liftIndex o) X) (amp P) := by
  ext v
  have e (d : I) :
      row d (X ∘ select (liftIndex i) v) = X ∘ select i (row d v) :=
    row_map h _ _
  have a : residual (liftIndex i) (liftIndex o) X v = 0 ↔
      ∀ d, residual i o X (row d v) = 0 := by
    constructor
    · intro b d
      apply (res_zero _ _ _ _).mpr
      have c : select (liftIndex o) v = X ∘ select (liftIndex i) v :=
        funext ((res_zero _ _ _ _).mp b)
      exact congrFun ((congrArg (row d) c).trans (e d))
    intro b
    apply (res_zero _ _ _ _).mpr
    have c : select (liftIndex o) v = X ∘ select (liftIndex i) v := by
      apply by_row
      intro d
      rw [e]
      exact funext ((res_zero _ _ _ _).mp (b d))
    exact congrFun c
  exact forall_and.trans (and_congr_right fun _ => a.symm)

theorem lift_response (h : Uniform X) (i o : J → K) (k : L → K) (P : Set (K → V I u hu)) :
    amp (response P i o k X) = response (amp P) (liftIndex i) (liftIndex o) (liftIndex k) X := by
  rw [response,projection,solve h]
  rfl

variable [Fintype J] [Fintype K] [Fintype L] {P : Set (K → V I u hu)}

theorem amplification (h : Uniform X)
    (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph X))
    (hp : (ambient (model I u hu)).alg.has P) (i o : J → K) (k : L → K) :
    score (ranked (model I u hu)) (amp P) (liftIndex i) (liftIndex o) (liftIndex k) X =
      Fintype.card I * score (ranked (model I u hu)) P i o k X := by
  unfold score
  rw [← lift_response h]
  exact scale (image_has (select_has _ k) (part_has (graph_residual i o hx) hp))

variable (u hu) [Module ℚ (V I u hu)]
theorem agreements (h : Uniform X) (g : Uniform Y)
    (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph X))
    (hy : (ambient (model I u hu)).alg.has (ScalarTerms.graph Y)) :
    Agrees (ranked (model I u hu)) (observed I u hu) X Y ↔
      Agrees (ranked (model I u hu)) (shared u hu I) X Y := by
  refine ⟨fun a {_ _ _} [_] [_] [_] {_} p => a (below u hu p),?_⟩
  intro a K J L _ _ _ P p i o k
  have b := a (reduce u hu p) (liftIndex i) (liftIndex o) (liftIndex k)
  rw [amplification h hx p.1,amplification g hy p.1] at b
  exact mul_left_cancel₀ (by positivity : (Fintype.card I : ℝ) ≠ 0) b

#print axioms projection
#print axioms solve
#print axioms lift_response
#print axioms amplification
#print axioms agreements

end Graviterra.Gaussian.Fold
end
