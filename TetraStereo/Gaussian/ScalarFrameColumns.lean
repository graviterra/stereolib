import TetraStereo.Gaussian.ScalarFrameScores
import TetraStereo.Gaussian.ScalarRealWidth

/-!
# Graviterra — every fractional column test has a shared implementation

A single starting coordinate becomes one per component. The rank of
the constraint, the successful histories and the terminal fibre all
scale by the same factor. Thus the entire fractional gain scales.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarTerms ScalarTable ScalarIteration
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} {n : ℕ}
  {P : Set (Index n Unit → V I u hu)} {X : V I u hu →+ V I u hu}

def flat (I : Type) (n : ℕ) : Index n Unit × I ≃ Index n I where
  toFun p := (p.1.1,p.2)
  invFun p := ((p.1,()),p.2)
  left_inv _ := rfl
  right_inv _ := rfl

def repeatTest (P : Set (Index n Unit → V I u hu)) :=
  {v : Index n I → V I u hu | v ∘ flat I n ∈ amp P}

theorem repeat_rank (h : (ambient (model I u hu)).alg.has P) :
    rank (repeatTest P) = Fintype.card I * rank P :=
  (reindex_rank (ranks _) (arithmetic h) (flat I n)).symm.trans (scale h)

theorem repeat_list (h : Uniform X) :
    repeatTest (list X P) = list X (repeatTest P) := by
  ext v
  change (v ∘ flat I n) ∈ amp (part (residual prev next X) P) ↔ _
  rw [solve h]
  refine and_congr_right fun _ => ?_
  rw [res_zero,res_zero]
  exact ⟨fun e p => e ((p.1,()),p.2),fun e p => e (p.1.1,p.2)⟩

theorem repeat_fibre : repeatTest (fibre P) = fibre (repeatTest P) := by
  ext v
  constructor
  · intro h
    refine ⟨fun i => (h i).1,?_⟩
    have e : select (liftIndex prev) (v ∘ flat I n) = 0 := by
      apply by_row
      intro i
      rw [row_zero]
      exact (h i).2
    exact funext fun p => congrFun e ((p.1,()),p.2)
  intro h i
  refine ⟨h.1 i,?_⟩
  have e : select (liftIndex prev) (v ∘ flat I n) = 0 :=
    funext fun p => congrFun h.2 (p.1.1,p.2)
  exact (congrArg (row i) e).trans (row_zero _)

theorem repeat_old [Module ℚ (V I u hu)] (p : (observed I u hu).has P) :
    (shared u hu I).has (repeatTest P) :=
  (shared u hu I).pull (flat I n) (reduce u hu p)

theorem repeat_profit {P : Set (Index (n+1) Unit → V I u hu)} (h : Uniform X)
    (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph X))
    (hp : (ambient (model I u hu)).alg.has P) (t : ℝ) :
    profit X t (repeatTest P) = Fintype.card I * profit X t P := by
  have a : (ambient (model I u hu)).alg.has (repeatTest P) :=
    (ambient _).alg.pull (flat I (n+1)) (arithmetic hp)
  rw [History.discounted a,History.discounted hp,← repeat_list h,← repeat_fibre,
    repeat_rank (labeled hx hp),repeat_rank (fibre_has hp),repeat_rank hp]
  ring

#print axioms repeat_rank
#print axioms repeat_list
#print axioms repeat_fibre
#print axioms repeat_profit

end Graviterra.Gaussian.Fold
end
