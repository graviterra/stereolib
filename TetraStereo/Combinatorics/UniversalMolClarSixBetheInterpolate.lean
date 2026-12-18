import TetraStereo.Combinatorics.UniversalMolClarSixBetheUnique

/-! # Reconstructing an arbitrary real-rooted polynomial from paired shifts
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Complex
variable {a : ℕ} {y : Fin a → ℝ}

def terms (y b : Fin a → ℝ) := combine b fun i => doublet (part y i)

theorem reflect_terms (y b : Fin a → ℝ) : Reflect (terms y b) :=
  reflect_combine b fun i => (reflect_part y i).doublet

theorem full_degree {m : ℕ} (y : Fin m → ℝ) : (full y).natDegree ≤ m :=
  (nodes_degree y _).trans (by simp)

theorem part_degree (y : Fin a → ℝ) (i : Fin a) : (part y i).natDegree ≤ a :=
  (nodes_degree y _).trans ((card_erase_le ..).trans (by simp))

theorem terms_degree (y b : Fin a → ℝ) : (terms y b).natDegree ≤ 2*a :=
  combine_degree b fun i => doublet_degree (part_degree y i)

theorem terms_at (y b : Fin a → ℝ) (i : Fin a) :
    (terms y b).eval (y i + I) =
      b i * ((part y i).eval (y i + I + I) * (part y i).eval (y i : ℂ)) := by
  rw [terms,combine_eval,sum_eq_single i,doublet_eval,add_sub_cancel_right]
  · intro j _ h
    rw [doublet_eval,add_sub_cancel_right,part,nodes_vanish y
      (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩),mul_zero,mul_zero]
  exact fun h => (h (mem_univ _)).elim

theorem reconstruction (t : Fin (2*a) → ℝ) :
    ∃ y b : Fin a → ℝ, ∃ c : ℝ,
      full t - terms y b = C (c : ℂ) * doublet (full y) := by
  obtain ⟨y,h⟩ := balance t
  have s := distinct h
  choose b e using fun i => residue s (h i)
  have p := (reflect_full t).sub (reflect_terms y b)
  have q := (reflect_full y).doublet
  have z : (doublet (full y)).eval 0 ≠ 0 := by
    rw [doublet_eval,full]
    exact mul_ne_zero (nodes_live _ _ (by simp)) (nodes_live _ _ (by simp))
  obtain ⟨c,u⟩ := origin p q z
  refine ⟨y,b,c,unique s p ((reflect_const c).mul q)
    ((natDegree_sub_le _ _).trans (max_le (full_degree _) (terms_degree y b)))
    (natDegree_mul_le.trans ?_) u ?_⟩
  · simpa using doublet_degree (full_degree y)
  intro i
  rw [eval_sub,terms_at,e,sub_self,eval_mul,doublet_eval,add_sub_cancel_right,full,
    nodes_vanish y (mem_univ _),mul_zero,mul_zero]

assert_kernel_only reconstruction
end
end TetraStereo.Clar.Six.Bethe
