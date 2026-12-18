import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteStep

/-! # Initial and terminal values for the adaptive product bound -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z] {n k : ℕ} (l : Layout I J n)
  {A B : Sites I → Bool} {F G : Sites I → Z → Bra} {pad : Z} {h : Fin n → List Mask}

omit [Fintype I] in
theorem Layout.capital_start (pad : Z) (f : l.Permitted F) :
    l.capital pad (fun _ => []) (fun _ => false) F (fun _ => pad) ≤ Route.bound ^ n := by
  have t (j) : rear pad ((l.groups (fun _ => false)).2 j)
      ((l.groups F).2 j) ((l.groups (fun _ => pad)).2 j) = 1 :=
    rear_start pad (l.tail_frame f.1 j)
  have a (i) : 0 ≤ Route.score pad [] ((l.groups F).1 i) ((l.groups (fun _ => pad)).1 i) :=
    score_nonnegative pad _ (l.head_frame f.1 i) (f.2 i) trivial 3 rfl (by simp)
  simp only [capital,t,prod_const_one,mul_one]
  have e (i) : Route.score pad [] ((l.groups F).1 i)
      ((l.groups (fun _ => pad)).1 i) ≤ Route.bound :=
    score_root pad (l.head_frame f.1 i)
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod (s := (univ : Finset (Fin n))) (fun i _ => a i) (fun i _ => e i)

theorem Layout.capital_end (pad : Z) (y : Sites I → Z)
    (f : l.Permitted F) (p : l.Paths (fun _ => true) 0 h) :
    ‖observed (gauge F) (l.branch false) y‖ * ‖observed (gauge F) (l.branch true) y‖ ≤
      l.capital pad h (fun _ => true) F y := by
  let U j := ‖residue ((l.groups F).2 j) ((l.groups y).2 j)‖
  have t (j) : rear pad ((l.groups (fun _ => true)).2 j)
      ((l.groups F).2 j) ((l.groups y).2 j) = U j * U j :=
    rear_end pad _ _
  let T (b) (i) := ‖block ((l.groups F).1 i) b ((l.groups y).1 i)‖
  have d (i) : T false i * T true i ≤ Route.score pad (h i)
      ((l.groups F).1 i) ((l.groups y).1 i) :=
    score_end (p.nested i) (p.length i) ((p.curr_eq i).trans (l.part_all i)) (f.2 i) pad _
  simp only [l.factor,norm_mul,norm_prod,capital,t]
  rw [mul_mul_mul_comm,←prod_mul_distrib,prod_mul_distrib (f := U) (g := U)]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun i _ => d i))
    (mul_nonneg (prod_nonneg fun _ _ => norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _))

assert_kernel_only Layout.capital_start
assert_kernel_only Layout.capital_end

end
end TetraStereo.Clar.Hidden
