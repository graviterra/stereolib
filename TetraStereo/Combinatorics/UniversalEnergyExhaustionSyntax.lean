import TetraStereo.Combinatorics.UniversalEnergyExhaustion
import TetraStereo.Combinatorics.UniversalEnergyScaleSyntax

/-!
# Formulas for missing limit points, clearance and local closedness

A limit point is tested against every strictly positive radius.
Clearance is required only from points in the closure and outside
the actual sublevel. In particular a closed set has no such points.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Exhaustion

open Set Metric Scale

variable {α σ : Type} [DecidableEq α] [DecidableEq σ]
  (D : Formula α) (p : Potential α) (a : ℚ) (xs : List α)

def nearF (c : α → σ) (r : σ) : Formula σ :=
  someF xs r (.and (memF D p a Sum.inl (.inr r))
    (ltF xs (Sum.inr ∘ c) Sum.inl (.var (.inr r))))

def closureF (c : α → σ) (t : σ) : Formula σ :=
  everyF [()] t ((Formula.lt 0 (.var (.inl ()))).imp
    (nearF D p a xs (Sum.inr ∘ c) (.inl ())))

def gapF (c : α → σ) (t : σ) (r : Expr σ) : Formula σ :=
  everyF xs t (((closureF D p a xs Sum.inl (.inr t)).and
    (memF D p a Sum.inl (.inr t)).not).imp
      (ltF xs (Sum.inr ∘ c) Sum.inl (r.rename Sum.inr)).not)

def insideF (c : α → σ) (t : σ) : Formula σ :=
  someF [()] t (.and (.lt 0 (.var (.inl ())))
    (gapF D p a xs (Sum.inr ∘ c) (.inl ()) (.var (.inl ()))))

def locallyClosedCheck : Bool :=
  (everyF xs () ((memF D p a Sum.inl (.inr ())).imp
    (insideF D p a xs Sum.inl (.inr ())))).check (fun _ => 0)

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem nearF_iff (c : α → σ) (r : σ) (ρ : σ → ℝ) (hr : 0 < ρ r) :
    (nearF D p a xs c r).Holds ρ ↔
      ∃ z ∈ below D p a, dist (ρ ∘ c) z < ρ r := by
  rw [nearF,someF_iff _ full]
  apply exists_congr
  intro z
  rw [Formula.Holds,memF_iff,ltF_iff xs full _ _ (Expr.var (Sum.inr r)) (Sum.elim z ρ) hr]
  rfl

theorem closureF_iff (c : α → σ) (t : σ) (ρ : σ → ℝ) :
    (closureF D p a xs c t).Holds ρ ↔ ρ ∘ c ∈ closure (below D p a) := by
  rw [closureF,everyF_iff [()] (by simp),Metric.mem_closure_iff]
  simp only [Formula.holds_imp,Formula.Holds,Expr.eval,Rat.cast_zero,Nat.cast_zero,Sum.elim_inl]
  constructor
  · intro h r hr
    let u := fun _ : Unit => r
    exact (nearF_iff D p a xs full (Sum.inr ∘ c) (.inl ()) (Sum.elim u ρ) hr).mp (h u hr)
  intro h u hu
  exact (nearF_iff D p a xs full (Sum.inr ∘ c) (.inl ()) (Sum.elim u ρ) hu).mpr (h _ hu)

theorem gapF_iff (c : α → σ) (t : σ) (r : Expr σ) (ρ : σ → ℝ) (hr : 0 < r.eval ρ) :
    (gapF D p a xs c t r).Holds ρ ↔
      ∀ w ∈ closure (below D p a) \ below D p a, r.eval ρ ≤ dist (ρ ∘ c) w := by
  rw [gapF,everyF_iff _ full]
  apply forall_congr'
  intro w
  have hpos : 0 < (r.rename Sum.inr).eval (Sum.elim w ρ) := by
    rw [Expr.eval_rename]
    exact hr
  rw [Formula.holds_imp,Formula.Holds,closureF_iff D p a xs full,Formula.Holds,
    memF_iff,Formula.Holds,ltF_iff xs full _ _ _ _ hpos,not_lt,Expr.eval_rename]
  rfl

theorem insideF_iff (c : α → σ) (t : σ) (ρ : σ → ℝ) :
    (insideF D p a xs c t).Holds ρ ↔
      ∃ r : ℝ, 0 < r ∧ ∀ w ∈ closure (below D p a) \ below D p a, r ≤ dist (ρ ∘ c) w := by
  rw [insideF,someF_iff [()] (by simp)]
  simp only [Formula.Holds,Expr.eval,Rat.cast_zero,Nat.cast_zero,Sum.elim_inl]
  constructor
  · rintro ⟨u,hu,h⟩
    exact ⟨u (),hu,(gapF_iff D p a xs full _ _ (Expr.var (Sum.inl ())) (Sum.elim u ρ) hu).mp h⟩
  rintro ⟨r,hr,h⟩
  let u := fun _ : Unit => r
  exact ⟨u,hr,(gapF_iff D p a xs full _ _ (Expr.var (Sum.inl ())) (Sum.elim u ρ) hr).mpr h⟩

theorem locallyClosedCheck_iff :
    locallyClosedCheck D p a xs = true ↔ IsLocallyClosed (below D p a) := by
  rw [locallyClosedCheck,Formula.check_iff,everyF_iff _ full,← core_eq_iff]
  simp only [Formula.holds_imp,memF_iff,insideF_iff D p a xs full]
  constructor
  · intro h
    exact Set.Subset.antisymm diff_subset fun z hz => core_iff.mpr ⟨hz,h z hz⟩
  intro he z hz
  have h : z ∈ core (below D p a) := he.symm ▸ (show z ∈ below D p a from hz)
  exact (core_iff.mp h).2

assert_kernel_only closureF_iff
assert_kernel_only gapF_iff
assert_kernel_only insideF_iff
assert_kernel_only locallyClosedCheck_iff

end TetraStereo.Combinatorics.Universal.Energy.Exhaustion
