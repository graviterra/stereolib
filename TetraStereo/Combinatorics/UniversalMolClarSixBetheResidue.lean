import TetraStereo.Combinatorics.UniversalMolClarSixBetheNodes

/-! # Real residues from the Bethe equations
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial Real Complex
variable {a : ℕ} {t : Fin (2*a) → ℝ} {y : Fin a → ℝ}

theorem adjusted {i : Fin a} (e : residual t y i = 0) :
    (∑ j, angle (y i - t j)) =
      ↑(i.val+1 : ℕ) * π + ∑ j ∈ univ.erase i, angle ((y i - y j) / 2) := by
  have r := sum_erase_add univ (fun j => angle ((y i - y j)/2)) (mem_univ i)
  simp only [sub_self,zero_div,angle_zero] at r
  rw [residual,field,interaction] at e
  push_cast
  linarith

theorem full_shift (t : Fin (2*a) → ℝ) (x : ℝ) :
    (full t).eval (x + I) = shifted univ (fun j => x - t j) := by
  rw [full,nodes_eval,shifted]
  refine prod_congr rfl fun j _ => ?_
  push_cast
  ring

theorem part_shift (y : Fin a → ℝ) (i : Fin a) :
    shifted (univ.erase i) (fun j => (y i - y j) / 2) =
      (part y i).eval (y i + I + I) / (2:ℂ)^(univ.erase i).card := by
  rw [part,nodes_eval,shifted]
  rw [←prod_const,←prod_div_distrib]
  refine prod_congr rfl fun j _ => ?_
  push_cast
  ring

theorem residue (s : Function.Injective y) {i : Fin a} (e : residual t y i = 0) :
    ∃ b : ℝ, (full t).eval (y i + I) =
      b * ((part y i).eval (y i + I + I) * (part y i).eval (y i : ℂ)) := by
  obtain ⟨c,h⟩ := real_ratio (u := fun j => y i - t j)
    (v := fun j => (y i - y j)/2) (adjusted e)
  refine ⟨c/(2^(univ.erase i).card * separation y i),?_⟩
  rw [full_shift,h,part_shift,at_root]
  have q := Complex.ofReal_ne_zero.mpr (separated s i)
  push_cast
  field_simp

assert_kernel_only residue
end
end TetraStereo.Clar.Six.Bethe
