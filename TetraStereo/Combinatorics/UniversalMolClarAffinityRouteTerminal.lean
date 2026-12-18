import TetraStereo.Combinatorics.UniversalMolClarAffinityRoutePotential

/-! # The local potential dominates the terminal branch affinity -/
namespace TetraStereo.Clar.Affinity.Route
open Finset Cyclic Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z] {F G : Site → Z → Bra} {h : List Mask} {A B T : Mask}

theorem h_bound {a b : ℝ} (u : 0 ≤ a) (v : 0 ≤ b) :
    a*b ≤ (1+2*tilt^2)*((a^2+b^2)/2) - tilt*|a^2-b^2| := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg u v)]
  have e := sq_nonneg (|a-b|-tilt*(a+b))
  rw [sub_sq,sq_abs] at e
  linarith only [e,sq_nonneg (tilt*(a-b))]

theorem final_saved (g : Nested h) (l : h.length = 3) (e : curr h = univ)
    {u : Rays} (n : Narrow u) (s : ∀ i, inner (u i) (u i) = 1) : defect ≤ saved h u := by
  obtain _|⟨C,_|⟨B,_|⟨A,_|⟨D,t⟩⟩⟩⟩ := h <;> simp only [List.length_cons,List.length_nil] at l
  all_goals try omega
  change C = univ at e
  subst C
  have p : A ⊆ B := g.1.2
  have r := uniform.choose_spec.2 A B p u n s
  simpa only [saved,curr,List.headD_nil,List.headD_cons,zero_add,defect,discrepancy] using r

omit [Fintype Z] in
theorem terminal (g : Nested h) (l : h.length = 3) (e : curr h = univ)
    (f : Good F) (z) :
    ‖block F false z‖ * ‖block F true z‖ ≤ potential h F z := by
  have d := sub_nonneg.mpr (final_saved g l e (f z) (fun _ => ray_unit _ _))
  have t := mul_nonneg exchange_pos.le (mul_nonneg (prior_ge F z) d)
  have p : ‖block F false z‖ * ‖block F true z‖ ≤ (1+2*tilt^2)*middle F z -
      tilt*|law F false z-law F true z| := by
    simp only [middle,law,Complex.normSq_eq_norm_sq]
    exact h_bound (norm_nonneg _) (norm_nonneg _)
  apply p.trans
  have k : tilt * |law F false z-law F true z| =
      exchange*(3 * count * masked univ F z) := by
    rw [masked_full,←payment]
    unfold cost; ring
  rw [k,potential,e,l,Nat.cast_ofNat]
  linarith only [t]

theorem score_end (g : Nested h) (l : h.length = 3) (e : curr h = univ)
    (f : Good F) (pad : Z) (z) :
    ‖block F false z‖ * ‖block F true z‖ ≤ score pad h F z := by
  have v : Batch.segment pad (labels univ) z = {z} := by
    have p (t) : report pad (labels univ) t = t := by
      funext i; simp [report,labels]
    ext t; simp [Batch.segment,p]
  rw [score,e,v,sum_singleton]
  exact terminal g l e f z

assert_kernel_only score_end

end
end TetraStereo.Clar.Affinity.Route
