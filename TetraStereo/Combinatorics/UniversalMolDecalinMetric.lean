import TetraStereo.Combinatorics.UniversalMolDecalinData
import TetraStereo.Combinatorics.UniversalMolPairs

/-! # All 378 pair intervals for each explicit-hydrogen decalin record -/
namespace TetraStereo.Combinatorics.UniversalStereo.MolDecalin
open HexagonStrip Universal

private def squared (a b : Point) : ℤ := (a.x-b.x)^2 + (a.y-b.y)^2 + (a.z-b.z)^2

private theorem square_eq (x : List Point) (i j : Atom) :
    (squared (atSite x i) (atSite x j) : ℝ) =
      100000000 * ‖pose x i - pose x j‖^2 := by
  simp [pose,decode,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ,position,
    Expr.eval,Real.norm_eq_abs,sq_abs,q,squared]
  ring

/-- All arithmetic is over the integers scaled by 10⁸ after squaring. -/
def pairTest (x : List Point) (i j : Atom) : Bool :=
  let d := squared (atSite x i) (atSite x j)
  if graph.bondOrder i j = 0 then decide (17200^2 ≤ d)
  else if j.val < 10 then decide (15000^2 ≤ d ∧ d ≤ 15700^2)
  else decide (10900^2 ≤ d ∧ d ≤ 11100^2)

theorem checked (x : List Point) (h : ∀ i j : Atom, i < j → pairTest x i j = true) :
    MolPairs.Holds graph law (pose x) := by
  intro i j lt
  have ok := h i j lt
  have cast : ∀ a : ℤ, a ≤ squared (atSite x i) (atSite x j) →
      (a : ℝ) ≤ 100000000 * ‖pose x i - pose x j‖^2 := by
    intro a ha
    rw [← square_eq]
    exact_mod_cast ha
  have inv : ∀ a : ℤ, squared (atSite x i) (atSite x j) ≤ a →
      100000000 * ‖pose x i - pose x j‖^2 ≤ (a : ℝ) := by
    intro a ha
    rw [← square_eq]
    exact_mod_cast ha
  have hn := norm_nonneg (pose x i - pose x j)
  by_cases e : graph.bondOrder i j = 0
  · simp only [pairTest, e, if_true, decide_eq_true_eq] at ok
    have a := cast _ ok
    norm_num [law,e,Band.contains] at a ⊢
    nlinarith
  by_cases c : j.val < 10 <;>
    simp only [pairTest,e,c,if_true,if_false,decide_eq_true_eq] at ok <;>
    have a := cast _ ok.1 <;> have b := inv _ ok.2 <;>
    norm_num [law,e,c,Band.closed,Band.contains] at a b ⊢ <;>
    constructor <;> nlinarith

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem pairs211 : MolPairs.Holds graph law (pose vs211) :=
  checked _ (by decide +kernel)

theorem pairs212 : MolPairs.Holds graph law (pose vs212) :=
  checked _ (by decide +kernel)

assert_kernel_only checked
assert_kernel_only pairs211
assert_kernel_only pairs212
end TetraStereo.Combinatorics.UniversalStereo.MolDecalin
