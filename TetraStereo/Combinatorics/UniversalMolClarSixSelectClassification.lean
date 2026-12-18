import TetraStereo.Combinatorics.UniversalMolClarSixSelectReal

/-! # Exact zero, one and two reading regimes
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Quantum Inertia Six.Selection
open scoped Classical ComplexConjugate
noncomputable section

open Support

variable {v : State → ℂ}

theorem full_price (h : Drawn G.edge (vector v)) :
    pureCost (data v) true = if Exceptional v then 2 else if RealRay v then 0 else 1 := by
  have e : {D | consistentWith (data v) D} = rays v := Set.ext fun _ => consistentWith_iff
  simp only [pureCost,identifies_free h,e,infinite_iff h]
  by_cases n : Exceptional v <;> simp [n]

theorem need_real (p : Exceptional v) : ¬free (data v) false := by
  obtain ⟨x,y,a,b,rfl⟩ := p
  let u : ℂ := ‖x‖
  let t : ℂ := ‖y‖
  have h : u ≠ 0 := by simp [u,a]
  have k : t ≠ 0 := by simp [t,b]
  have f (w : ℂ) (e : Complex.normSq w = Complex.normSq y) :
      consistentWith (data (state x y)) (gram (vector (state u w))) := by
    have l := (pure_fiber (x := x) (y := y) (g := state u w)).mpr ⟨u,w,rfl,abs_mass _,e⟩
    exact consistentWith_iff.mpr ⟨_,l.1,l.2,rfl⟩
  intro g
  have z := antipodes h k
  have d : Six.Products (vector (state u t)) (vector (state u (-t))) :=
    g _ _ (f t (abs_mass _)) (f (-t) (by rw [Complex.normSq_neg]; exact abs_mass _))
  exact z.2 (one_moment (state_real (by simp [u]) (by simp [t])) (state_drawn _ _)
    (state_drawn _ _) z.1 (Six.products_iff.mp d probe (extra_real _)))

theorem real_price (μ : State → ℝ) : pureCost μ false = if free μ false then 0 else 1 := by
  simp [pureCost]

theorem maximum_at_middle :
    pureCost (data middle) true = 2 ∧ pureCost (data middle) false = 1 := by
  have e : Exceptional middle :=
    ⟨_,_,by exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<1/2)).ne',
      by exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<4/15)).ne',rfl⟩
  rw [full_price orthogonal_blind.1,if_pos e,real_price,if_neg (need_real e)]
  exact ⟨rfl,rfl⟩

theorem worst (b : Bool) (n : ℕ) :
    (∀ v : State → ℂ, Drawn G.edge (vector v) → energy (vector v) = 1 →
      ∃ P, resolves (data v) b P ∧ ∀ D, consistentWith (data v) D →
        (Parity.Plan.record (observe D) P).length ≤ n) ↔ (if b then 2 else 1) ≤ n := by
  constructor
  · intro h
    have m := (optimum (μ := data middle) ⟨middle,orthogonal_blind.1,rfl⟩ b n).mp
      (h middle orthogonal_blind.1 orthogonal_blind.2.1)
    cases b
    · exact maximum_at_middle.2 ▸ m
    exact maximum_at_middle.1 ▸ m
  intro k f h _
  apply (optimum ⟨f,h,rfl⟩ b n).mpr
  cases b
  · rw [real_price]
    split <;> exact le_trans (by decide) k
  rw [full_price h]
  split
  · exact k
  split <;> exact le_trans (by decide) k

assert_kernel_only full_price
assert_kernel_only need_real
assert_kernel_only maximum_at_middle
assert_kernel_only worst
end
end TetraStereo.Clar.Patch50.Rigidity
