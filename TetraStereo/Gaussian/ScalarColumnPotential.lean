import TetraStereo.Gaussian.ScalarColumnThreshold
import TetraStereo.Gaussian.ColumnMinimum

/-!
# Graviterra — maximum rank defect of a single power column

Index n corresponds to length n+1. We use the greatest minimizer of
rank minus length times contact rank to attain the opposite objective.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {J : Type} [Fintype J] {n : ℕ}

def gain (X : Space S →+ Space S) (P : Set (Index n J → Space S)) :=
  ((n:ℝ)+1) * rank (list X P) - rank P

def potential (D : Old (Space S)) (X : Space S →+ Space S) (n : ℕ) :=
  sSup {a : ℝ | ∃ P : Set (Index n Unit → Space S), D.has P ∧ gain X P = a}

theorem column_size (hx : (ambient S).alg.has (ScalarTerms.graph X))
    {P : Set (Index n J → Space S)} (hp : (ambient S).alg.has P) :
    rank (list X P) ≤ (Fintype.card J : ℝ) := by
  have a := labeled hx hp
  have eq : rank (list X P) = rank (select first '' list X P) := by
    apply select_rank (ranks S) a
    intro v hv h
    rw [← as_column hv,h]
    funext p
    exact iterate_fixed X.map_zero _
  exact eq.trans_le (bound (ranks S) (image_has (select_has (ambient S).alg _) a))

theorem unit_size (hx : (ambient S).alg.has (ScalarTerms.graph X))
    {P : Set (Index n Unit → Space S)} (hp : (ambient S).alg.has P) :
    rank (list X P) ≤ 1 := by
  simpa using column_size hx hp

variable [Module ℚ (Space S)] (hd : InAmbient (ambient S) D)
  (cl : ScalarGenerated.Closed (ambient S) D) (l : WithLinear D ℚ)
  (hx : (ambient S).alg.has (ScalarTerms.graph X))
include hd cl l hx

theorem maximizer (n : ℕ) :
    ∃ P : Set (Index n Unit → Space S), D.has P ∧ gain X P = potential D X n ∧
      ∀ Q : Set (Index n Unit → Space S), D.has Q → gain X Q ≤ gain X P := by
  obtain ⟨P,hp,b,_,_⟩ := ColumnMinimum.worst hd cl l hx n Unit
  have h (Q : Set (Index n Unit → Space S)) (hq : D.has Q) : gain X Q ≤ gain X P := by
    simpa only [ColumnMinimum.cost,neg_sub,gain] using neg_le_neg (b _ hq)
  refine ⟨P,hp,?_,h⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨P,hp,rfl⟩,by rintro a ⟨Q,hq,rfl⟩; exact h Q hq⟩

theorem le_potential {P : Set (Index n Unit → Space S)} (hp : D.has P) :
    gain X P ≤ potential D X n := by
  obtain ⟨_,_,e,h⟩ := maximizer hd cl l hx n
  exact (h _ hp).trans_eq e

theorem potential_nonneg (n : ℕ) : 0 ≤ potential D X n := by
  have h := le_potential (n := n) hd cl l hx (bot_has D)
  have eq : rank ({0} : Set (Index n Unit → Space S)) = 0 := (ranks S).empty
  rw [gain,eq,sub_zero] at h
  exact le_trans (mul_nonneg (by positivity)
    (nonneg (ranks S) (labeled hx (hd (bot_has D))))) h

theorem potential_bound (n : ℕ) : potential D X n ≤ (n : ℝ) := by
  obtain ⟨P,hp,e,_⟩ := maximizer hd cl l hx n
  have a := unit_size hx (hd hp)
  have b : rank (list X P) ≤ rank P :=
    mono (ranks S) (labeled hx (hd hp)) (hd hp) (fun _ h => h.1)
  rw [← e,gain,add_mul,one_mul]
  linarith only [b,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) n)]

theorem potential_zero : potential D X 0 = 0 :=
  le_antisymm (by simpa using potential_bound hd cl l hx 0)
    (potential_nonneg hd cl l hx _)

#print axioms column_size
#print axioms maximizer
#print axioms le_potential
#print axioms potential_nonneg
#print axioms potential_bound
#print axioms potential_zero

end Graviterra.ScalarIteration
end
