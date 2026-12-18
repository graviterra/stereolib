import TetraStereo.Combinatorics.UniversalMolClarSixCell

/-! # Identifiability on the common-Z cube -/
namespace TetraStereo.Clar.Patch50.Cell
open Finset Six Quantum Inertia
open scoped Classical
noncomputable section
abbrev Word50 := Quantum.Word (Sites Idx)
variable {x y : Param}

def slope (x : Param) (w : Word50) :=
  ∑ j, (x j : ℂ) * (trade j).delta w

theorem Inside.same (h : Inside x) : SameZ center (state x) := by
  intro z
  have d := congrFun (congrFun h.difference z) z
  have p (j) : gram (trade j).linked z z = gram (trade j).swap.linked z z :=
    (trade_overlap j).same z
  simp only [perturb,LinearMap.coe_mk,AddHom.coe_mk,sum_apply,Pi.smul_apply,Pi.sub_apply,
    p,sub_self,smul_zero,sum_const_zero] at d
  exact (sub_eq_zero.mp d).symm

theorem Inside.read (h : Inside x) (w : Word50) :
    Quantum.read (state x) (matrix w) - Quantum.read center (matrix w) = slope x w := by
  rw [←apply_pairing,←apply_pairing,←map_sub,h.difference]
  simp only [perturb,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,map_sub,apply_pairing]
  simp only [←Complex.coe_smul,smul_eq_mul,slope,Quad.delta]

theorem Inside.low {t : ℕ} (h : Inside x) (van : ∀ w, weight w ≤ t → slope x w = 0) :
    UpTo t center (state x) := by
  apply up_to_iff.mpr
  exact fun w l => (sub_eq_zero.mp ((h.read w).trans (van w l))).symm

theorem Inside.three (h : Inside x) : UpTo 3 center (state x) :=
  h.low fun _ l => sum_eq_zero fun j _ => by rw [(trade_overlap j).small l,mul_zero]

theorem identified (a : Inside x) (b : Inside y) (h : Products (state x) (state y)) : x = y := by
  have v (i : Fin 39) :
      ∑ j, ((x j : ℂ) - (y j : ℂ)) * (trade j).delta (extraWord i) = 0 := by
    simp only [sub_mul,sum_sub_distrib]
    rw [←slope,←slope,←a.read,←b.read,products_iff.mp h _ (extra_real _),sub_self]
  funext j
  exact Complex.ofReal_injective (sub_eq_zero.mp (trade_solve _ v j))

assert_kernel_only Inside.same
assert_kernel_only Inside.three
assert_kernel_only identified
end
end TetraStereo.Clar.Patch50.Cell
