import TetraStereo.Gaussian.ScalarColumnWindow
import TetraStereo.Gaussian.ScalarColumnExact

/-!
# Graviterra — an exact cutoff in the lengths of admissible columns

Failure at one length yields a failing relation with a small last fibre.
Repeating its window gives failures at every longer length. For a closed
diagram the cutoff is infinite precisely for the avoiding actions.
-/

noncomputable section
namespace Graviterra.ScalarIteration

open Set Function Hat ScalarTerms ScalarTable ScalarChain
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {m n : ℕ} (hd : InAmbient (ambient S) D)
  (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)

def Shortfall (D : Old (Space S)) (X : Space S →+ Space S) (n : ℕ) :=
  ∃ (J : Type) (_ : Fintype J) (P : Set (Index n J → Space S)), D.has P ∧
    rank P < ((n : ℝ)+1) * rank (list X P) ∧ rank (fibre P) < rank (list X P)

theorem Shortfall.fails (h : Shortfall D X n) : ¬ Density D X n := by
  obtain ⟨_,_,_,hp,l,_⟩ := h
  exact fun d => l.not_ge (d hp)

include hd hx
theorem one : Density D X 0 := by
  intro J _ P hp
  rw [Nat.cast_zero,zero_add,one_mul]
  exact mono (ranks S) (labeled hx (hd hp)) (hd hp) (fun _ h => h.1)

include keep
theorem propagate (h : Shortfall D X n) : Shortfall D X (n+1) := by
  obtain ⟨J,j,P,hp,f,g⟩ := h
  have a := more_lists hd hx hp keep
  have b := (smaller_fibre (hd hp)).trans_lt g
  refine ⟨J,j,_,old_window hp,?_,b.trans_le a⟩
  have r := (window_budget (hd hp)).trans_lt (add_lt_add f b)
  rw [Nat.cast_succ,add_mul,one_mul]
  exact r.trans_le (add_le_add (mul_le_mul_of_nonneg_left a (by positivity)) a)

theorem shortfall (h : ¬ Density D X n) : Shortfall D X n := by
  induction n with
  | zero => exact (h (one hd hx)).elim
  | succ n ih =>
    by_cases d : Density D X n
    · unfold Density at h
      push Not at h
      obtain ⟨J,j,P,hp,f⟩ := h
      refine ⟨J,j,P,hp,f,?_⟩
      have lo := (mul_le_mul_of_nonneg_left (prefix_rank hx (hd hp))
        (show 0 ≤ (n : ℝ)+1 by positivity)).trans
        (d (ScalarMatrixRules.map_image (select_has D prev) hp))
      have eq : rank P = rank (select prev '' P) + rank (fibre P) :=
        nullity (ranks S) (select_has (ambient S).alg prev) (hd hp)
      rw [Nat.cast_succ,add_mul,one_mul] at f
      by_contra! ne
      exact f.not_ge ((add_le_add lo ne).trans_eq eq.symm)
    exact propagate hd hx keep (ih d)

theorem monotone_failure (h : ¬ Density D X n) (le : n ≤ m) : ¬ Density D X m := by
  induction m, le using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact (propagate hd hx keep (shortfall hd hx keep ih)).fails

theorem downward (d : Density D X m) (le : n ≤ m) : Density D X n := by
  by_contra h
  exact monotone_failure hd hx keep h le d

theorem cutoff (h : ∃ n, ¬ Density D X n) : ∃! d : ℕ, 0 < d ∧
    ∀ n, Density D X n ↔ n < d := by
  classical
  let d := Nat.find h
  have b : ¬ Density D X d := Nat.find_spec h
  have e (n : ℕ) : Density D X n ↔ n < d :=
    ⟨fun a => lt_of_not_ge fun l => b (downward hd hx keep a l),
      fun l => by by_contra hn; exact Nat.find_min h l hn⟩
  refine ⟨d,⟨(e 0).mp (one hd hx),e⟩,?_⟩
  intro m hm
  exact le_antisymm (le_of_not_gt fun l => b ((hm.2 d).mpr l))
    (le_of_not_gt fun l => (lt_irrefl m) ((hm.2 m).mp ((e m).mpr l)))

theorem dichotomy [Module ℚ (Space S)] (l : WithLinear D ℚ)
    (cl : ScalarGenerated.Closed (ambient S) D) :
    Avoids D X ∨ ∃! d : ℕ, 0 < d ∧ ∀ n, Density D X n ↔ n < d := by
  rw [← all_iff hd cl l hx keep]
  exact or_iff_not_imp_left.mpr (fun h => cutoff hd hx keep (not_forall.mp h))

#print axioms propagate
#print axioms shortfall
#print axioms monotone_failure
#print axioms downward
#print axioms cutoff
#print axioms dichotomy

end Graviterra.ScalarIteration
end
