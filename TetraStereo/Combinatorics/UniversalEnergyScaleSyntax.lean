import TetraStereo.Combinatorics.UniversalEnergySteps

/-!
# Formulas for positive local minimum distances

All distances in this construction are sup distances in a fixed
coordinate frame. The metric used for the connectivity computation
need not coincide with the feature distance used for minima.
-/
namespace TetraStereo.Combinatorics.Universal.Energy.Scale
open Set Quantified Metric

variable {α σ τ : Type}

/-- Eliminate a fresh block, then drop the bound names from the type.
The filler value is irrelevant once the whole block has been bound. -/
def someF [DecidableEq σ] [DecidableEq τ] (ys : List τ) (r : σ)
    (f : Formula (τ ⊕ σ)) : Formula σ :=
  (exList (ys.map Sum.inl) (.atom f)).compile.rename (Sum.elim (fun _ => r) id)

def everyF [DecidableEq σ] [DecidableEq τ] (ys : List τ) (r : σ)
    (f : Formula (τ ⊕ σ)) : Formula σ := (someF ys r f.not).not

theorem someF_iff [DecidableEq σ] [DecidableEq τ] (ys : List τ) (h : ∀ j, j ∈ ys)
    (r : σ) (f : Formula (τ ⊕ σ)) (ρ : σ → ℝ) :
    (someF ys r f).Holds ρ ↔ ∃ u, f.Holds (Sum.elim u ρ) := by
  rw [someF,Formula.holds_rename,compile_iff,exists_left ys h]
  rfl

theorem everyF_iff [DecidableEq σ] [DecidableEq τ] (ys : List τ) (h : ∀ j, j ∈ ys)
    (r : σ) (f : Formula (τ ⊕ σ)) (ρ : σ → ℝ) :
    (everyF ys r f).Holds ρ ↔ ∀ u, f.Holds (Sum.elim u ρ) := by
  simp only [everyF,Formula.Holds,someF_iff ys h,not_exists,not_not]

def ltF (xs : List α) (u v : α → σ) (r : Expr σ) : Formula σ :=
  .all xs fun i =>
    let d : Expr σ := .var (u i) - .var (v i)
    .and (.lt (0-r) d) (.lt d r)

def leF (xs : List α) (u v : α → σ) (r : Expr σ) : Formula σ :=
  .all xs fun i =>
    let d : Expr σ := .var (u i) - .var (v i)
    .and (.le (0-r) d) (.le d r)

variable (xs : List α)

theorem ltF_iff [Fintype α] (full : ∀ i, i ∈ xs) (u v : α → σ) (r : Expr σ)
    (ρ : σ → ℝ) (hr : 0 < r.eval ρ) :
    (ltF xs u v r).Holds ρ ↔ dist (ρ ∘ u) (ρ ∘ v) < r.eval ρ := by
  simp [ltF,full,dist_pi_lt_iff hr,Real.dist_eq,abs_lt,Function.comp_def]

theorem leF_iff [Fintype α] (full : ∀ i, i ∈ xs) (u v : α → σ) (r : Expr σ)
    (ρ : σ → ℝ) (hr : 0 < r.eval ρ) :
    (leF xs u v r).Holds ρ ↔ dist (ρ ∘ u) (ρ ∘ v) ≤ r.eval ρ := by
  simp [leF,full,dist_pi_le_iff hr.le,Real.dist_eq,abs_le,Function.comp_def]

variable [DecidableEq σ] (D : Formula α) (p : Potential α) (a : ℚ)

def memF (u : α → σ) (r : σ) : Formula σ :=
  someF (List.finRange p.size) r
    ((levelF D p a).rename (Sum.elim (Sum.inr ∘ u) Sum.inl))

theorem memF_iff (u : α → σ) (r : σ) (ρ : σ → ℝ) :
    (memF D p a u r).Holds ρ ↔ ρ ∘ u ∈ below D p a := by
  simp only [memF,someF_iff _ List.mem_finRange,Formula.holds_rename]
  have e (w : p.Aux → ℝ) : Sum.elim w ρ ∘ Sum.elim (Sum.inr ∘ u) Sum.inl =
      Sum.elim (ρ ∘ u) w := by funext i; cases i <;> rfl
  simp_rw [e]
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨hd,he⟩ := project D p _ h.1
    exact ⟨hd,he.le.trans h.2⟩
  rintro ⟨hd,hl⟩
  obtain ⟨w,hw⟩ := p.finite_complete _ hd.2
  exact ⟨w,⟨(Formula.holds_rename ..).mpr hd.1,hw⟩,(p.finite_sound _ _ hw).2.ge.trans hl⟩

theorem local_iff {X : Type} [MetricSpace X] {K : Set X} (d : X → ℝ) (w : X) :
    IsLocalMinOn d K w ↔ ∃ s : ℝ, 0 < s ∧ ∀ z, z ∈ K → dist w z < s → d w ≤ d z := by
  change {z | d w ≤ d z} ∈ nhdsWithin w K ↔ _
  rw [Metric.mem_nhdsWithin_iff]
  simp only [subset_def,mem_inter_iff,mem_ball,mem_setOf_eq]
  exact exists_congr fun s => and_congr_right fun _ =>
    ⟨fun h z hk hd => h z ⟨by rwa [dist_comm],hk⟩,fun h z hz => h z hz.2
      (by rw [dist_comm]; exact hz.1)⟩

assert_kernel_only memF_iff
assert_kernel_only local_iff
end TetraStereo.Combinatorics.Universal.Energy.Scale
