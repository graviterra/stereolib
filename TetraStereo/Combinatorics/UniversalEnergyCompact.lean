import TetraStereo.Combinatorics.UniversalEnergyScale
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Checking compactness of an energy sublevel

In finite coordinates the two checks are a single strict bound on all
coordinates and an excluded open ball at every point of the complement.
The origin is supplied by the scalar assignment used to evaluate the
boundedness formula. Both checks accept the empty set.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Scale

open Set Metric

variable {α : Type} [DecidableEq α] (xs : List α) (D : Formula α) (p : Potential α) (a : ℚ)

def boundedF : Formula Unit :=
  someF [()] () (.and (.lt 0 (.var (.inl ())))
    (everyF xs (.inr ())
      ((memF D p a Sum.inl (.inr (.inr ()))).imp
        (ltF xs Sum.inl (fun _ => .inr (.inr ())) (.var (.inr (.inl ())))))))

def closedF : Formula Unit :=
  everyF xs () ((memF D p a Sum.inl (.inr ())).not.imp
    (someF [()] (.inr ()) (.and (.lt 0 (.var (.inl ())))
      (everyF xs (.inr (.inr ()))
        ((memF D p a Sum.inl (.inr (.inr (.inr ())))).imp
          (ltF xs (Sum.inr ∘ Sum.inr ∘ Sum.inl) Sum.inl (.var (.inr (.inl ())))).not)))))

def compactCheck : Bool :=
  ((closedF xs D p a).and (boundedF xs D p a)).check (fun _ => 0)

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem boundedF_iff :
    (boundedF xs D p a).Holds (fun _ => 0) ↔ Bornology.IsBounded (below D p a) := by
  simp only [boundedF,someF_iff [()] (by simp),Formula.Holds,Expr.eval,Nat.cast_zero,
    Rat.cast_zero,Sum.elim_inl,everyF_iff xs full,Formula.holds_imp,memF_iff]
  have test (t : Unit → ℝ) (ht : 0 < t ()) (z : α → ℝ) :
      (ltF xs Sum.inl (fun _ => .inr (.inr ())) (.var (.inr (.inl ())))).Holds
        (Sum.elim z (Sum.elim t (fun _ => 0))) ↔ z ∈ ball (0 : α → ℝ) (t ()) :=
    ltF_iff xs full _ _ _ _ ht
  constructor
  · rintro ⟨t,ht,h⟩
    exact (isBounded_iff_subset_ball 0).mpr ⟨t (),fun z hz => (test t ht z).mp (h z hz)⟩
  intro h
  obtain ⟨r,hr,hsub⟩ := h.subset_ball_lt 0 0
  exact ⟨fun _ => r,hr,fun z hz => (test (fun _ => r) hr z).mpr (hsub hz)⟩

theorem closedF_iff :
    (closedF xs D p a).Holds (fun _ => 0) ↔ IsClosed (below D p a) := by
  simp only [closedF,someF_iff [()] (by simp),Formula.Holds,Expr.eval,Nat.cast_zero,
    Rat.cast_zero,Sum.elim_inl,everyF_iff xs full,Formula.holds_imp,memF_iff]
  have test (x : α → ℝ) (t : Unit → ℝ) (ht : 0 < t ()) (z : α → ℝ) :
      (ltF xs (Sum.inr ∘ Sum.inr ∘ Sum.inl) Sum.inl (.var (.inr (.inl ())))).Holds
        (Sum.elim z (Sum.elim t (Sum.elim x (fun _ : Unit => (0:ℝ))))) ↔ z ∈ ball x (t ()) :=
    by rw [mem_ball']; exact ltF_iff xs full _ _ _ _ ht
  rw [← isOpen_compl_iff,Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨t,ht,hs⟩ := h x hx
    exact ⟨t (),ht,fun z hz hk => hs z hk ((test x t ht z).mpr hz)⟩
  intro h x hx
  obtain ⟨r,hr,hsub⟩ := h x hx
  exact ⟨fun _ => r,hr,fun z hz htest => hsub ((test x (fun _ => r) hr z).mp htest) hz⟩

theorem compactCheck_iff :
    compactCheck xs D p a = true ↔ IsCompact (below D p a) := by
  rw [compactCheck,Formula.check_iff,Formula.Holds]
  simp only [Rat.cast_zero,closedF_iff xs D p a full,
    boundedF_iff xs D p a full,Metric.isCompact_iff_isClosed_bounded]

assert_kernel_only boundedF_iff
assert_kernel_only closedF_iff
assert_kernel_only compactCheck_iff

end TetraStereo.Combinatorics.Universal.Energy.Scale
