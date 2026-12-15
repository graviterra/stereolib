import TetraStereo.Combinatorics.UniversalModeReduction
import Mathlib.Analysis.Convex.Basic

/-!
# One placement avoids every avoidable affine dependency

For commuting symmetric observations in a convex acceptance region, the
possible squared mode amplitudes form a convex subset of the nonnegative
orthant. A midpoint keeps the union of two supports, so one feasible support
contains every other. Generic directions on that support simultaneously
avoid all avoidable affine equalities on at most four sites. The requests
themselves need not be finite.
-/
namespace TetraStereo.Combinatorics.Universal.Mode
open HexagonStrip
noncomputable section

open Matrix
universe u
variable {I J : Type} [Fintype I]

def Fits (w : J → I → ℝ) (S : Set (J → ℝ)) (x : I → ℝ) :=
  (∀ i, 0 ≤ x i) ∧ (fun j => ∑ i, w j i * x i) ∈ S

theorem maximum_support {w : J → I → ℝ} {S : Set (J → ℝ)}
    (conv : Convex ℝ S) (base : ∃ x, Fits w S x) :
    ∃ x, Fits w S x ∧ ∀ y, Fits w S y → ∀ i, x i = 0 → y i = 0 := by
  classical
  suffices ∀ t : Finset I, ∃ x, Fits w S x ∧
      ∀ y, Fits w S y → ∀ i ∈ t, x i = 0 → y i = 0 by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := base
    exact ⟨x,hx,by simp⟩
  | @insert k t _ ih =>
    obtain ⟨x,hx,mx⟩ := ih
    by_cases active : ∃ z, Fits w S z ∧ z k ≠ 0
    · obtain ⟨z,hz,hk⟩ := active
      let m := fun i => (x i + z i) / 2
      have hm : Fits w S m := by
        refine ⟨fun i => div_nonneg (add_nonneg (hx.1 i) (hz.1 i)) (by norm_num),?_⟩
        have hc := conv hx.2 hz.2 (show (0:ℝ) ≤ 1 / 2 by norm_num)
          (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
        convert hc using 1
        funext j
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
          ← Finset.sum_add_distrib,m]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      refine ⟨m,hm,fun y hy i hi h => ?_⟩
      unfold m at h
      rcases Finset.mem_insert.mp hi with e|hi
      · subst i
        exact False.elim (hk (by linarith only [h,hx.1 k,hz.1 k]))
      exact mx y hy i hi (by linarith only [h,hx.1 i,hz.1 i])
    refine ⟨x,hx,fun y hy i hi h => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact by_contradiction fun e => active ⟨y,hy,e⟩
    exact mx y hy i hi h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def readings (L : J → Matrix I I ℝ) (p : I → E) := fun j => energy (L j) p

theorem fits_of_readings [DecidableEq I] {U : Matrix I I ℝ} {w : J → I → ℝ}
    {L : J → Matrix I I ℝ} {S : Set (J → ℝ)} {p : I → E}
    (eq : ∀ j, L j = U * diagonal (w j) * Uᵀ) (hp : readings L p ∈ S) :
    Fits w S (powers U p) := by
  refine ⟨fun i => sq_nonneg _,?_⟩
  have h : readings L p = fun j => ∑ i, w j i * powers U p i :=
    funext fun j => energy_modes (eq j) p
  rwa [← h]

theorem support_transfer [DecidableEq I] {U : Matrix I I ℝ}
    (p : I → E) (inv : U * Uᵀ = 1) {u : I → V} {r : I → ℝ}
    (good : Generic (features U r) u) (support : ∀ i, r i = 0 → powers U p i = 0) :
    NoNew p (realize U r u) := by
  intro j a b c h
  let v := transform U p
  have eq : applyRows U v = p := applyRows_inv inv p
  have k := good j a b c (by
    simp only [residual,xdir,ydir,zdir,realize_apply] at h
    simp only [xdir,ydir,zdir,project_sub]
    exact h)
  rw [← eq,residual_applyRows]
  refine Finset.sum_eq_zero fun i _ => ?_
  have zero : (a*xdir U j i+b*ydir U j i+c*zdir U j i) * r i = 0 := by
    have z := k i
    simp only [xdir,ydir,zdir,features,Pi.sub_apply] at z ⊢
    linear_combination z
  rcases mul_eq_zero.mp zero with e|e
  · rw [e,zero_smul]
  have hi : v i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (support i e))
  rw [hi,smul_zero]

assert_kernel_only maximum_support
assert_kernel_only fits_of_readings
assert_kernel_only support_transfer

variable [Fintype J] (L : J → Matrix I I ℝ)
    (sym : ∀ j, (L j).IsHermitian) (comm : ∀ j k, Commute (L j) (L k))
    {S : Set (J → ℝ)} (conv : Convex ℝ S)

include sym comm conv

/-- Even across different source dimensions, every affine equality on a
quadruple that holds in this one placement is forced by the measurements.
Only the directions, not the basis or the amplitudes, use a finite alphabet. -/
theorem bounded_generic_witness (base : ∃ p : I → E, readings L p ∈ S) :
    ∃ (U : Matrix I I ℝ) (r : I → ℝ) (k : I → ℕ),
      (∀ i, k i ≤ 4*Fintype.card (Quad I)) ∧
      let y := realize U r (fun i => curve (k i))
      readings L y ∈ S ∧ ∀ (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        (p : I → F), readings L p ∈ S → NoNew p y := by
  classical
  obtain ⟨U,w,orth,inv,eq⟩ := simultaneous L sym comm
  obtain ⟨p,hp⟩ := base
  obtain ⟨x,hx,mx⟩ := maximum_support conv ⟨_,fits_of_readings eq hp⟩
  let r := fun i => Real.sqrt (x i)
  have hr : ∀ i, r i ^ 2 = x i := fun i => Real.sq_sqrt (hx.1 i)
  let f := features U r
  obtain ⟨k,hk,g⟩ := bounded_projection (xdir f) (ydir f) (zdir f)
  let u := fun i => curve (k i)
  have unit : ∀ i, ‖u i‖ = 1 := fun i => norm_curve _
  refine ⟨U,r,k,hk,?_,?_⟩
  · have h : readings L (realize U r u) = fun j => ∑ i, w j i * x i := by
      funext j
      simp only [readings,energy_modes (eq j),powers_realize orth _ unit,hr]
    exact h.symm ▸ hx.2
  intro F _ _ q hq
  exact support_transfer q inv g fun i hi =>
    mx _ (fits_of_readings eq hq) i (by rw [← hr i,hi]; norm_num)

theorem generic_witness (base : ∃ p : I → V, readings L p ∈ S) :
    ∃ y : I → V, readings L y ∈ S ∧
      ∀ p : I → V, readings L p ∈ S → NoNew p y := by
  obtain ⟨_,_,_,_,h,g⟩ := bounded_generic_witness L sym comm conv base
  exact ⟨_,h,g V⟩

/-- Infeasibility of the conjunction means that one specific equality is
forced. This remains true for infinitely many forbidden coefficient triples. -/
theorem avoidance_iff (bad : Quad I → ℝ → ℝ → ℝ → Prop) :
    (∃ y : I → V, readings L y ∈ S ∧
      ∀ j a b c, bad j a b c → residual y j a b c ≠ 0) ↔
    (∃ p : I → V, readings L p ∈ S) ∧
      ∀ j a b c, bad j a b c → ∃ p : I → V, readings L p ∈ S ∧ residual p j a b c ≠ 0 := by
  constructor
  · rintro ⟨y,hy,sep⟩
    exact ⟨⟨y,hy⟩,fun j a b c h => ⟨y,hy,sep j a b c h⟩⟩
  rintro ⟨base,h⟩
  obtain ⟨y,hy,g⟩ := generic_witness L sym comm conv base
  refine ⟨y,hy,fun j a b c f e => ?_⟩
  obtain ⟨p,hp,d⟩ := h j a b c f
  exact d (g p hp j a b c e)

assert_kernel_only bounded_generic_witness
assert_kernel_only generic_witness
assert_kernel_only avoidance_iff

/-- If the observations are feasible but embedding fails, a specific pair of
labels coincides in every realization, or a single pair of segment parameters
gives a contact in every realization. This includes high-dimensional ones. -/
theorem fixed_obstruction {pairs : List (Quad I)}
    (base : ∃ p : I → E, readings L p ∈ S)
    (failure : ¬ ∃ y : I → V, readings L y ∈ S ∧ Embedded pairs y) :
    (∃ i k : I, i ≠ k ∧ ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      (p : I → F), readings L p ∈ S → p i = p k) ∨
    (∃ j ∈ pairs, ∃ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 ∧ t ∈ Set.Icc (0:ℝ) 1 ∧
      ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        (p : I → F), readings L p ∈ S →
        p j.1 + s • (p j.2.1 - p j.1) = p j.2.2.1 + t • (p j.2.2.2 - p j.2.2.1)) := by
  obtain ⟨U,r,k,_,hy,g⟩ := bounded_generic_witness L sym comm conv base
  let y := realize U r (fun i => curve (k i))
  by_cases inj : Function.Injective y
  · right
    have bad : ¬ ∀ j ∈ pairs, apart y j := fun h => failure ⟨y,hy,inj,h⟩
    unfold apart at bad
    push_neg at bad
    obtain ⟨j,hj,s,t,hs,ht,e⟩ := bad
    refine ⟨j,hj,s,t,hs,ht,fun F _ _ p hp => ?_⟩
    have h : residual y j s (t-1) (-t) = 0 := by rw [collision_eq,e,sub_self]
    rw [← sub_eq_zero,← collision_eq]
    exact g F p hp j s (t-1) (-t) h
  left
  unfold Function.Injective at inj
  push_neg at inj
  obtain ⟨i,l,e,h⟩ := inj
  refine ⟨i,l,h,fun F _ _ p hp => ?_⟩
  have a : residual y (l,i,l,l) 1 0 0 = 0 := by simp [residual,xdir,e]
  simpa [residual,xdir,sub_eq_zero] using g F p hp (l,i,l,l) 1 0 0 a

/-- The placement witnessing separation may vary even with the two
parameters on the same pair of closed segments. -/
theorem embedded_gluing_iff (pairs : List (Quad I)) :
    (∃ y : I → V, readings L y ∈ S ∧ Embedded pairs y) ↔
    (∃ p : I → V, readings L p ∈ S) ∧
    (∀ i k : I, i ≠ k → ∃ p : I → V, readings L p ∈ S ∧ p i ≠ p k) ∧
    (∀ j ∈ pairs, ∀ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
      ∃ p : I → V, readings L p ∈ S ∧
        p j.1 + s • (p j.2.1 - p j.1) ≠ p j.2.2.1 + t • (p j.2.2.2 - p j.2.2.1)) := by
  constructor
  · rintro ⟨y,hy,inj,sep⟩
    exact ⟨⟨y,hy⟩,fun _ _ h => ⟨y,hy,inj.ne h⟩,
      fun j hj s t hs ht => ⟨y,hy,sep j hj s t hs ht⟩⟩
  rintro ⟨base,inj,sep⟩
  by_contra failure
  rcases fixed_obstruction L sym comm conv base failure with h|h
  · obtain ⟨i,k,hik,g⟩ := h
    obtain ⟨p,hp,d⟩ := inj i k hik
    exact d (g V p hp)
  obtain ⟨j,hj,s,t,hs,ht,g⟩ := h
  obtain ⟨p,hp,d⟩ := sep j hj s t hs ht
  exact d (g V p hp)

assert_kernel_only fixed_obstruction
assert_kernel_only embedded_gluing_iff
end
end TetraStereo.Combinatorics.Universal.Mode
