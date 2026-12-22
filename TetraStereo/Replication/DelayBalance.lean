import TetraStereo.Replication.FiberDual

/-!
# Balanced lists of forbidden words

Rescale each nonempty word to total mass n. A list admits scores
nonpositive on all its words but strictly positive on the full word
if and only if its convex hull misses the all-ones vector.
-/
noncomputable section
namespace Replication.GraphMargin.DelayCover
open Finset Fiber
variable {n : ℕ}

def rescale (w : Fin n → ℕ) (j : Fin n) : ℝ :=
  (n : ℝ) / (∑ j, (w j : ℝ)) * w j

def Balanced (D : Finset (Fin n → ℕ)) : Prop :=
  ∃ p ∈ stdSimplex ℝ D, mean (fun w : D => rescale w.val) p = fun _ => 1

private theorem scalar (a : Fin n → ℝ) (w : Fin n → ℕ) :
    value a (rescale w) = (n : ℝ) / (∑ j, (w j : ℝ)) * ∑ j, a j * w j := by
  unfold value rescale
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem unit (w : Fin n → ℕ) (hw : 0 < ∑ j, w j) :
    ∑ j, rescale w j = (n : ℝ) := by
  have e : 0 < ∑ j, (w j : ℝ) := by exact_mod_cast hw
  simp only [rescale,← mul_sum,div_mul_cancel₀ _ e.ne']

theorem balance_iff (hn : 0 < n) (D : Finset (Fin n → ℕ))
    (hd : ∀ w ∈ D, 0 < ∑ j, w j) :
    ¬ Balanced D ↔
      ∃ a : Fin n → ℝ, (∀ j, a j ≤ 1) ∧ 0 < ∑ j, a j ∧
        ∀ w ∈ D, (∑ j, a j * (w j : ℝ)) ≤ 0 := by
  classical
  let f := fun w : D => rescale w.val
  let y : Fin n → ℝ := fun _ => 1
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro bad
    have sep : Disjoint (mean f '' stdSimplex ℝ D) ({y} : Set (Fin n → ℝ)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p,hp,rfl⟩ h
      exact bad ⟨p,hp,h⟩
    obtain ⟨L,u,v,hL,hu,hV⟩ := geometric_hahn_banach_compact_closed
      (convex_means f) (compact_means f) (convex_singleton y) isClosed_singleton sep
    let a := fun j => L (Pi.single j (1 : ℝ)) - u/n
    have rep (z : Fin n → ℝ) : value a z = L z - u/n * ∑ j, z j := by
      conv_rhs => lhs; rw [pi_eq_sum_univ' z,map_sum]
      simp only [value,a,sub_mul,sum_sub_distrib,map_smul,smul_eq_mul,mul_sum]
      exact congrArg (· - _) (sum_congr rfl fun j _ => mul_comm _ _)
    have hy : 0 < ∑ j, a j := by
      have z := rep y
      have sy : (∑ j, y j) = n := by simp [y]
      rw [sy,div_mul_cancel₀ _ pos.ne'] at z
      simpa [value,y] using z.trans_gt (sub_pos.mpr (hu.trans (hV y rfl)))
    have ha (w : D) : (∑ j, a j * (w.val j : ℝ)) ≤ 0 := by
      have mem : f w ∈ mean f '' stdSimplex ℝ D := by
        refine ⟨_, single_mem_stdSimplex ℝ w,?_⟩
        ext j
        simp [mean,Pi.single_apply,ite_mul]
      have loss := rep (rescale w.val)
      rw [unit w.val (hd _ w.property), div_mul_cancel₀ _ pos.ne', scalar] at loss
      have hw : 0 < ∑ j, (w.val j : ℝ) := by exact_mod_cast hd w.val w.property
      by_contra! e
      exact (not_lt_of_ge (loss.le.trans (sub_nonpos.mpr (hL _ mem).le)))
        (mul_pos (div_pos pos hw) e)
    let c := 1 + ∑ j, |a j|
    have hc : 0 < c := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
    have sum_div (z : Fin n → ℝ) : (∑ j, z j) / c = ∑ j, z j / c := by
      simp only [div_eq_mul_inv,sum_mul]
    refine ⟨fun j => a j / c,fun j => (div_le_one hc).mpr ?_,?_,?_⟩
    · exact (le_abs_self _).trans ((single_le_sum (f := fun j => |a j|)
        (fun _ _ => abs_nonneg _) (mem_univ j)).trans (le_add_of_nonneg_left one_pos.le))
    · rw [← sum_div]
      exact div_pos hy hc
    · intro w hw
      simp only [div_mul_eq_mul_div, ← sum_div]
      exact div_nonpos_of_nonpos_of_nonneg (ha ⟨w,hw⟩) hc.le
  · rintro ⟨a,_,p,h⟩ ⟨r,hr,e⟩
    have z : value a y ≤ 0 := by
      change mean f r = y at e
      rw [← e,value_mean]
      apply sum_nonpos
      intro w _
      apply mul_nonpos_of_nonneg_of_nonpos (hr.1 w)
      rw [show f w = rescale w.val from rfl,scalar]
      exact mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg pos.le (sum_nonneg fun _ _ => Nat.cast_nonneg _)) (h _ w.property)
    exact p.not_ge (by simpa [value,y] using z)

#print axioms balance_iff
end Replication.GraphMargin.DelayCover
