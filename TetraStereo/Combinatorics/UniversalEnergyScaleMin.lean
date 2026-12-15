import TetraStereo.Combinatorics.UniversalEnergyScaleSyntax
import TetraStereo.Combinatorics.UniversalEnergyTame
import TetraStereo.Combinatorics.UniversalEnergyDescent

/-!
# Certifying the absence of small positive local minimum distances

We eliminate every name except the centre and the trial radius.
The resulting formula is eventually constant to the right of zero.
Only countably many local minimum values are possible, so that
constant must be false.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.Scale
open Set

variable {α σ : Type} [DecidableEq α] [DecidableEq σ]
  (xs : List α) (D : Formula α) (p : Potential α) (a : ℚ)

def safeF (c w : α → σ) (r s : σ) : Formula σ :=
  everyF xs r ((memF D p a Sum.inl (.inr r)).imp
    ((ltF xs (Sum.inr ∘ w) Sum.inl (.var (.inr s))).imp
      (ltF xs (Sum.inr ∘ c) Sum.inl (.var (.inr r))).not))

def minimumF (c : α → σ) (r : σ) : Formula σ :=
  someF xs r (.and (memF D p a Sum.inl (.inr r))
    (.and (leF xs (Sum.inr ∘ c) Sum.inl (.var (.inr r)))
      (.and (ltF xs (Sum.inr ∘ c) Sum.inl (.var (.inr r))).not
        (someF [()] (.inr r) (.and (.lt 0 (.var (.inl ())))
          (safeF xs D p a (Sum.inr ∘ Sum.inr ∘ c) (Sum.inr ∘ Sum.inl)
            (.inr (.inr r)) (.inl ())))))))

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem safeF_iff (c w : α → σ) (r s : σ) (ρ : σ → ℝ) (hr : 0 < ρ r) (hs : 0 < ρ s) :
    (safeF xs D p a c w r s).Holds ρ ↔
      ∀ z, z ∈ below D p a → dist (ρ ∘ w) z < ρ s → ρ r ≤ dist (ρ ∘ c) z := by
  rw [safeF,everyF_iff _ full]
  apply forall_congr'
  intro z
  rw [Formula.holds_imp,memF_iff,Formula.holds_imp,
    ltF_iff xs full _ _ (Expr.var (Sum.inr s)) (Sum.elim z ρ) hs,Formula.Holds,ltF_iff xs full _ _ (Expr.var (Sum.inr r)) (Sum.elim z ρ) hr,not_lt]
  rfl

theorem minimumF_iff (c : α → σ) (r : σ) (ρ : σ → ℝ) (hr : 0 < ρ r) :
    (minimumF xs D p a c r).Holds ρ ↔
      ρ r ∈ minValues (below D p a) (dist (ρ ∘ c)) := by
  rw [minimumF,someF_iff _ full]
  apply exists_congr
  intro w
  rw [Formula.Holds,memF_iff,Formula.Holds,leF_iff xs full _ _ (Expr.var (Sum.inr r)) (Sum.elim w ρ) hr,Formula.Holds,
    Formula.Holds,ltF_iff xs full _ _ (Expr.var (Sum.inr r)) (Sum.elim w ρ) hr,not_lt,someF_iff [()] (by simp)]
  have aux (s : Unit → ℝ) (hs : 0 < s ()) :=
    safeF_iff xs D p a full (Sum.inr ∘ Sum.inr ∘ c) (Sum.inr ∘ Sum.inl)
      (.inr (.inr r)) (.inl ()) (Sum.elim s (Sum.elim w ρ)) hr hs
  simp only [Formula.Holds,Expr.eval,Nat.cast_zero,Rat.cast_zero,Sum.elim_inl]
  change (_ ∧ dist (ρ ∘ c) w ≤ ρ r ∧ ρ r ≤ dist (ρ ∘ c) w ∧
    ∃ s : Unit → ℝ, (0:ℝ) < s () ∧ _) ↔ w ∈ below D p a ∧ dist (ρ ∘ c) w = ρ r ∧ IsLocalMinOn (dist (ρ ∘ c)) (below D p a) w
  rw [local_iff]
  constructor
  · rintro ⟨hw,hl,hg,s,hs,h⟩
    have e := le_antisymm hl hg
    exact ⟨hw,e,s (),hs,by rw [e]; exact (aux s hs).mp h⟩
  rintro ⟨hw,e,s,hs,h⟩
  refine ⟨hw,e.le,e.ge,fun _ => s,hs,(aux _ hs).mpr ?_⟩
  rw [e] at h
  exact h

theorem all_good (y : α → ℝ) (hy : y ∈ below D p a) :
    ∃ b, GoodBall (below D p a) y b := by
  let c : α → Unit ⊕ α := Sum.inr
  let r : Unit ⊕ α := .inl ()
  let ρ := Sum.elim (fun _ : Unit => (0:ℝ)) y
  have spec (t : ℝ) (ht : 0 < t) :
      t ∈ minValues (below D p a) (dist y) ↔
        (minimumF xs D p a c r).Holds (Function.update ρ r t) := by
    have hu : Function.update ρ r t ∘ c = y := by
      funext i
      exact Function.update_of_ne (show c i ≠ r from Sum.inr_ne_inl) t ρ
    have hp : 0 < Function.update ρ r t r := by rw [Function.update_self]; exact ht
    rw [minimumF_iff xs D p a full c r _ hp,hu,Function.update_self]
  obtain ⟨b,hb,h⟩ := minValues_gap _ _ _ _ _ spec
  exact ⟨b,hy,hb,fun w hw pos lt hmin => h _ ⟨pos,lt⟩ ⟨w,hw,rfl,hmin⟩⟩

assert_kernel_only minimumF_iff
assert_kernel_only all_good
end TetraStereo.Combinatorics.Universal.Energy.Scale
