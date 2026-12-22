import TetraStereo.Gaussian.ScalarRealHistory

/-!
# Graviterra — the cost of an additional observation decreases

The rank of the smallest old history is concave in the integer length.
Consequently each affine extension of one step of the net gain is a
lower bound for the gain at every integer.
-/

noncomputable section
namespace Graviterra.ScalarIteration.History

open Set Function Hat ScalarTerms ScalarTable

theorem tangent {b f : ℕ → ℝ} (step : ∀ n, b (n+1) = b n + f (n+1))
    (decr : Antitone f) (n k : ℕ) : b k ≤ b n + ((k:ℝ)-n)*f (n+1) := by
  rcases le_total n k with h|h
  · induction k, h using Nat.le_induction with
    | base => simp
    | succ k h ih =>
      rw [step k,Nat.cast_succ]
      linarith only [ih,decr (Nat.succ_le_succ h)]
  have a (m : ℕ) (lo : k ≤ m) (hi : m ≤ n) : b k ≤ b m + ((k:ℝ)-m)*f (n+1) := by
    induction m, lo using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [step m,Nat.cast_succ]
      linarith only [ih (Nat.le_of_succ_le hi),decr (Nat.le_succ_of_le hi)]
  exact a n h le_rfl

variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {K : Set (J → Space S)}

def cost (D : Old (Space S)) (X : Space S →+ Space S) (K : Set (J → Space S)) (n : ℕ) :=
  rank (envelope D X K n)

def marginal (D : Old (Space S)) (X : Space S →+ Space S) (K : Set (J → Space S)) (n : ℕ) :=
  rank (fibre (envelope D X K n))

def line (D : Old (Space S)) (X : Space S →+ Space S) (K : Set (J → Space S)) (n : ℕ) (q : ℝ) :=
  q * rank K - (cost D X K n + (q-((n:ℝ)+1))*marginal D X K (n+1))

variable (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (keep : Preserves D X) (hk : (ambient S).alg.has K)
include hd cl

theorem step (n : ℕ) :
    cost D X K (n+1) = cost D X K n + marginal D X K (n+1) := by
  have e : rank (envelope D X K (n+1)) = rank (select prev '' envelope D X K (n+1)) +
      rank (fibre (envelope D X K (n+1))) :=
    nullity (ranks S) (select_has (ambient S).alg prev) (hd (old hd cl _ _ _))
  rw [truncate hd cl] at e
  exact e

include hk in
theorem zero_cost : rank K ≤ cost D X K 0 := by
  have i : K ⊆ select first '' envelope D X K 0 :=
    fun x h => ⟨_,contains h,rfl⟩
  have p := hd (old hd cl K X 0)
  have f := select_has (ambient S).alg (first (n := 0) (J := J))
  have e : rank (envelope D X K 0) = rank (select first '' envelope D X K 0) +
      rank (part (select first) (envelope D X K 0)) := nullity (ranks S) f p
  exact (mono (ranks S) hk (image_has f p) i).trans
    ((le_add_of_nonneg_right (nonneg (ranks S) (part_has f p))).trans_eq e.symm)

include keep
theorem upper (n k : ℕ) :
    cost D X K k ≤ cost D X K n + ((k:ℝ)-n)*marginal D X K (n+1) :=
  tangent (step hd cl) (antitone_nat_of_succ_le fun _ => narrower hd cl keep) n k

include hk in
theorem at_one (n : ℕ) : line D X K n 1 ≤ 0 := by
  have a := upper (K := K) hd cl keep n 0
  rw [Nat.cast_zero] at a
  rw [line]
  linarith only [a,zero_cost (X := X) hd cl hk]

omit hd cl keep [Fintype J] in
theorem difference (n : ℕ) (x y : ℝ) :
    line D X K n y - line D X K n x = (y-x)*(rank K-marginal D X K (n+1)) := by
  unfold line
  ring

#print axioms tangent
#print axioms step
#print axioms zero_cost
#print axioms upper
#print axioms at_one
#print axioms difference

end Graviterra.ScalarIteration.History
end
