import TetraStereo.Combinatorics.UniversalModeGluing

/-!
# A support test without a spatial search

Given a joint orthonormal eigenbasis, keep its columns whose squared
amplitudes can be positive, and set all other columns to zero. The rows
of this one matrix serve as the test placement. For a convex region of
allowed readings, feasibility is exactly nonempty amplitude constraints
plus embedding of the test placement. Its rows need not themselves give
the requested measurements.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip
noncomputable section

open Matrix
variable {I J : Type} [Fintype I]

def Active (w : J → I → ℝ) (S : Set (J → ℝ)) (i : I) : Prop :=
  ∃ x, Fits w S x ∧ 0 < x i

open scoped Classical in
def supportRows (U : Matrix I I ℝ) (w : J → I → ℝ) (S : Set (J → ℝ)) (k : I) :
    EuclideanSpace ℝ I :=
  WithLp.toLp 2 fun i => if Active w S i then U k i else 0

variable {U : Matrix I I ℝ} {w : J → I → ℝ} {S : Set (J → ℝ)}
    {L : J → Matrix I I ℝ}

open scoped Classical in
theorem support_residual (U : Matrix I I ℝ) (w : J → I → ℝ) (S : Set (J → ℝ))
    (j : Quad I) (a b c : ℝ) (i : I) :
    residual (supportRows U w S) j a b c i =
    if Active w S i then a*xdir U j i+b*ydir U j i+c*zdir U j i else 0 := by
  by_cases h : Active w S i <;> simp [residual,xdir,ydir,zdir,supportRows,h]

variable [DecidableEq I]

theorem support_forced {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : I → E} (inv : U * Uᵀ = 1) (eq : ∀ j, L j = U * diagonal (w j) * Uᵀ)
    (hp : readings L p ∈ S) : NoNew p (supportRows U w S) := by
  intro j a b c h
  have fit := fits_of_readings eq hp
  let v := transform U p
  have e : applyRows U v = p := applyRows_inv inv p
  rw [← e,residual_applyRows]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : Active w S i
  · have z := congrArg (fun y : EuclideanSpace ℝ I => y i) h
    simp only [support_residual,if_pos hi,PiLp.zero_apply] at z
    rw [z,zero_smul]
  have d : powers U p i = 0 :=
    le_antisymm (le_of_not_gt fun pos => hi ⟨_,fit,pos⟩) (fit.1 i)
  have vi : v i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp d)
  rw [vi,smul_zero]

theorem realize_support (orth : Uᵀ * U = 1)
    (eq : ∀ j, L j = U * diagonal (w j) * Uᵀ)
    (conv : Convex ℝ S) (base : ∃ x, Fits w S x) :
    ∃ y : I → V, readings L y ∈ S ∧ NoNew (supportRows U w S) y := by
  obtain ⟨x,hx,mx⟩ := maximum_support conv base
  let r := fun i => Real.sqrt (x i)
  have hr : ∀ i, r i ^ 2 = x i := fun i => Real.sq_sqrt (hx.1 i)
  let f := features U r
  obtain ⟨u,unit,g⟩ := generic_projection (xdir f) (ydir f) (zdir f)
  refine ⟨realize U r u,?_,?_⟩
  · have h : readings L (realize U r u) = fun j => ∑ i, w j i * x i := by
      funext j
      simp only [readings,energy_modes (eq j),powers_realize orth _ unit,hr]
    exact h.symm ▸ hx.2
  intro j a b c h
  have k := g j a b c (by
    simp only [residual,xdir,ydir,zdir,realize_apply] at h
    simp only [xdir,ydir,zdir,project_sub]
    exact h)
  ext i
  rw [support_residual,PiLp.zero_apply]
  split
  · rename_i active
    obtain ⟨q,hq,hpos⟩ := active
    have nz : r i ≠ 0 := fun hi => hpos.ne' (mx _ hq i (by rw [← hr i,hi]; norm_num))
    apply (mul_eq_zero.mp (show (a*xdir U j i+b*ydir U j i+c*zdir U j i)*r i = 0 from ?_)).resolve_right nz
    have z := k i
    simp only [f,xdir,ydir,zdir,features,Pi.sub_apply] at z ⊢
    linear_combination z
  rfl

/-- For polyhedral acceptance regions, the only amplitude questions are
linear feasibility and which individual amplitudes can be positive. -/
theorem support_embedding_iff (orth : Uᵀ * U = 1) (inv : U * Uᵀ = 1)
    (eq : ∀ j, L j = U * diagonal (w j) * Uᵀ)
    (conv : Convex ℝ S) (pairs : List (Quad I)) :
    (∃ y : I → V, readings L y ∈ S ∧ Embedded pairs y) ↔
      (∃ x, Fits w S x) ∧ Embedded pairs (supportRows U w S) := by
  constructor
  · rintro ⟨y,hy,inj,sep⟩
    have h := support_forced inv eq hy
    exact ⟨⟨_,fits_of_readings eq hy⟩,h.injective inj,fun j hj => h.segments (sep j hj)⟩
  rintro ⟨base,inj,sep⟩
  obtain ⟨y,hy,h⟩ := realize_support orth eq conv base
  exact ⟨y,hy,h.injective inj,fun j hj => h.segments (sep j hj)⟩

assert_kernel_only support_residual
assert_kernel_only support_forced
assert_kernel_only realize_support
assert_kernel_only support_embedding_iff
end
end TetraStereo.Combinatorics.Universal.Mode
