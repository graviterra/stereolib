import TetraStereo.Combinatorics.UniversalEnergyComponentCountFibre
import TetraStereo.Combinatorics.UniversalEnergyExact

/-!
# Real energy ceilings in the path existence theorem

A minimax value need not be rational. Keep the energy ceiling as a
free real parameter throughout the local minimum test. This also
gives path connectedness of components at the limiting energy.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.Param
open Scale Set

variable {α σ : Type} [DecidableEq α] [DecidableEq σ]
  (xs : List α) (D : Formula α) (p : Potential α)

/-- r names the free real ceiling. The new coordinates are gate variables. -/
def member (u : α → σ) (r : σ) : Formula σ :=
  let read := Sum.elim (Sum.inr ∘ u) Sum.inl
  someF (List.finRange p.size) r
    (.and (((D.rename Sum.inl).and p.finiteGraph).rename read)
      (.le (p.finiteOutput.rename read) (.var (.inr r))))

omit [DecidableEq α] in
theorem member_iff (u : α → σ) (r : σ) (ρ : σ → ℝ) :
    (member D p u r).Holds ρ ↔ ρ ∘ u ∈ below D p (ρ r) := by
  have e (w : p.Aux → ℝ) : Sum.elim w ρ ∘ Sum.elim (Sum.inr ∘ u) Sum.inl =
      Sum.elim (ρ ∘ u) w := by funext i; cases i <;> rfl
  simp only [member,someF_iff _ List.mem_finRange,Formula.Holds,Formula.holds_rename,
    Expr.eval_rename,Expr.eval,e,Sum.elim_inr]
  constructor
  · rintro ⟨w,⟨hd,hw⟩,hl⟩
    obtain ⟨h,hv⟩ := p.finite_sound _ _ hw
    exact ⟨⟨hd,h⟩,hv.le.trans hl⟩
  rintro ⟨hd,hl⟩
  obtain ⟨w,hw⟩ := p.finite_complete _ hd.2
  exact ⟨w,⟨hd.1,hw⟩,(p.finite_sound _ _ hw).2.ge.trans hl⟩

open ComponentCount

variable {β : Type} (F : Formula (α ⊕ β))

def smallest (c w : α → σ) (a : β → σ) (r s : σ) : Formula σ :=
  everyF xs r ((fibreF F a).imp
    ((ltF xs (Sum.inr ∘ w) Sum.inl (.var (.inr s))).imp
      (ltF xs (Sum.inr ∘ c) Sum.inl (.var (.inr r))).not))

def nearMin (c : α → σ) (a : β → σ) (r : σ) : Formula σ :=
  someF xs r (.and (fibreF F a)
    (.and (leF xs (Sum.inr ∘ c) Sum.inl (.var (.inr r)))
      (.and (ltF xs (Sum.inr ∘ c) Sum.inl (.var (.inr r))).not
        (someF [()] (.inr r) (.and (.lt 0 (.var (.inl ())))
          (smallest xs F (Sum.inr ∘ Sum.inr ∘ c) (Sum.inr ∘ Sum.inl)
            (Sum.inr ∘ Sum.inr ∘ a) (.inr (.inr r)) (.inl ())))))))

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem smallest_iff (c w : α → σ) (a : β → σ) (r s : σ) (ρ : σ → ℝ) (hr : 0 < ρ r) (hs : 0 < ρ s) :
    (smallest xs F c w a r s).Holds ρ ↔
      ∀ z, z ∈ fibre F (ρ ∘ a) → dist (ρ ∘ w) z < ρ s → ρ r ≤ dist (ρ ∘ c) z := by
  rw [smallest,everyF_iff _ full]
  apply forall_congr'
  intro z
  rw [Formula.holds_imp,fibreF_iff,Formula.holds_imp,
    ltF_iff xs full _ _ (Expr.var (Sum.inr s)) (Sum.elim z ρ) hs,Formula.Holds,
    ltF_iff xs full _ _ (Expr.var (Sum.inr r)) (Sum.elim z ρ) hr,not_lt]
  rfl

theorem nearMin_iff (c : α → σ) (a : β → σ) (r : σ) (ρ : σ → ℝ) (hr : 0 < ρ r) :
    (nearMin xs F c a r).Holds ρ ↔
      ρ r ∈ minValues (fibre F (ρ ∘ a)) (dist (ρ ∘ c)) := by
  rw [nearMin,someF_iff _ full]
  apply exists_congr
  intro w
  rw [Formula.Holds,fibreF_iff,Formula.Holds,
    leF_iff xs full _ _ (Expr.var (Sum.inr r)) (Sum.elim w ρ) hr,Formula.Holds,
    Formula.Holds,ltF_iff xs full _ _ (Expr.var (Sum.inr r)) (Sum.elim w ρ) hr,not_lt,
    someF_iff [()] (by simp)]
  have aux (s : Unit → ℝ) (hs : 0 < s ()) :=
    smallest_iff xs F full (Sum.inr ∘ Sum.inr ∘ c) (Sum.inr ∘ Sum.inl)
      (Sum.inr ∘ Sum.inr ∘ a) (.inr (.inr r)) (.inl ()) (Sum.elim s (Sum.elim w ρ)) hr hs
  simp only [Formula.Holds,Expr.eval,Nat.cast_zero,Rat.cast_zero,Sum.elim_inl]
  change (_ ∧ dist (ρ ∘ c) w ≤ ρ r ∧ ρ r ≤ dist (ρ ∘ c) w ∧
    ∃ s : Unit → ℝ, (0:ℝ) < s () ∧ _) ↔ w ∈ fibre F (ρ ∘ a) ∧
    dist (ρ ∘ c) w = ρ r ∧ IsLocalMinOn (dist (ρ ∘ c)) (fibre F (ρ ∘ a)) w
  rw [local_iff]
  constructor
  · rintro ⟨hw,hl,hg,s,hs,h⟩
    have e := le_antisymm hl hg
    exact ⟨hw,e,s (),hs,by rw [e]; exact (aux s hs).mp h⟩
  rintro ⟨hw,e,s,hs,h⟩
  refine ⟨hw,e.le,e.ge,fun _ => s,hs,(aux _ hs).mpr ?_⟩
  rw [e] at h
  exact h

variable [DecidableEq β]

theorem good_fibre (a : β → ℝ) (y : α → ℝ) (hy : y ∈ fibre F a) :
    ∃ b, GoodBall (fibre F a) y b := by
  let c : α → Unit ⊕ (β ⊕ α) := Sum.inr ∘ Sum.inr
  let r : Unit ⊕ (β ⊕ α) := .inl ()
  let u : β → Unit ⊕ (β ⊕ α) := Sum.inr ∘ Sum.inl
  let ρ := Sum.elim (fun _ : Unit => (0:ℝ)) (Sum.elim a y)
  have spec (t : ℝ) (ht : 0 < t) :
      t ∈ minValues (fibre F a) (dist y) ↔
        (nearMin xs F c u r).Holds (Function.update ρ r t) := by
    have hu : Function.update ρ r t ∘ c = y := by
      funext i
      exact Function.update_of_ne (show c i ≠ r from Sum.inr_ne_inl) t ρ
    have ha : Function.update ρ r t ∘ u = a := by
      funext j
      exact Function.update_of_ne (show u j ≠ r from Sum.inr_ne_inl) t ρ
    have hp : 0 < Function.update ρ r t r := by rw [Function.update_self]; exact ht
    rw [nearMin_iff xs F full c u r _ hp,hu,ha,Function.update_self]
  obtain ⟨b,hb,h⟩ := minValues_gap _ _ _ _ _ spec
  exact ⟨b,hy,hb,fun w hw pos lt hmin => h _ ⟨pos,lt⟩ ⟨w,hw,rfl,hmin⟩⟩

omit full [Fintype α] in
theorem level_fibre (a : ℝ) :
    below D p a = fibre (member D p (Sum.inl : α → α ⊕ Unit) (.inr ())) (fun _ => a) := by
  ext y
  exact (member_iff D p Sum.inl (.inr ()) (Sum.elim y (fun _ : Unit => a))).symm

theorem good (a : ℝ) (y : α → ℝ) (hy : y ∈ below D p a) :
    ∃ b, GoodBall (below D p a) y b := by
  rw [level_fibre] at hy ⊢
  exact good_fibre xs _ full _ y hy

assert_kernel_only member_iff
assert_kernel_only nearMin_iff
assert_kernel_only good_fibre
assert_kernel_only good
end TetraStereo.Combinatorics.Universal.Energy.Param
