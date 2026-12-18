import TetraStereo.Combinatorics.UniversalMolClarParitySigns
import TetraStereo.Combinatorics.UniversalMolClarParityPadding

/-! # Excluding regular singleton orbits in any open orthant -/
namespace TetraStereo.Clar.Parity
open Finset Metric Filter Comparison
open scoped Classical Topology ComplexConjugate
noncomputable section
variable {D : Type*} {r : D} {s : Drop r} {y z : Space (Axes r)}

theorem separated (p : 0 < y (root r)) (q : 0 ≤ z (root r))
    (k : z (mark s) ≠ -y (mark s)) (e : Aligned (emit r y) (emit r z)) : z = y := by
  obtain ⟨u,n,m|m⟩ := e
  · have b := congrFun m r
    rw [emit_root,Pi.smul_apply,emit_root,smul_eq_mul] at b
    rw [phase_one p q n b,one_smul] at m
    exact emit_inj r m
  have b := congrFun m r
  simp only [Pi.smul_apply,smul_eq_mul,emit_root,Complex.conj_ofReal] at b
  rw [phase_one p q n b,one_smul] at m
  have t := congrArg Complex.im (congrFun m s.val)
  simp only [emit_mark,Complex.conj_im] at t
  contradiction

theorem nearby (p : 0 < y (root r)) (n : y (mark s) ≠ 0) :
    ∀ᶠ z in 𝓝 y, Aligned (emit r y) (emit r z) → z = y := by
  have a : y (mark s) ≠ -y (mark s) := fun h => n (by linarith)
  filter_upwards [((continuous_apply (root r)).tendsto y).eventually (lt_mem_nhds p),
    ((continuous_apply (mark s)).tendsto y).eventually (eventually_ne_nhds a)] with z h q
  exact separated p (le_of_lt h) q

variable [Fintype D] {W : Axes r → Readout D}
  {A : Space (Axes r) ≃L[ℝ] Space (Axes r)}

theorem orthant_obstruction (s : Drop r) (n : 3 ≤ Fintype.card D)
    (d : HasFDerivAt (square W) A.toContinuousLinearMap y)
    (p : 0 < y (root r)) (all : ∀ i, y i ≠ 0)
    (live : ∀ a, a ≠ 0 → 0 < (W (root r)).read a)
    (uniq : ∀ z, square W z = square W y → Aligned (emit r y) (emit r z)) : False := by
  let T := signs y
  let F := square W ∘ T
  let x := T y
  have tx : T x = y := signs_involution _ _
  have fx : F x = square W y := congrArg (square W) tx
  have smooth : ContDiff ℝ 1 F := (square_smooth W).comp T.contDiff
  have k : HasFDerivAt F (T.trans A).toContinuousLinearMap x :=
    HasFDerivAt.comp x (show HasFDerivAt (square W) A.toContinuousLinearMap (T x) by rwa [tx])
      T.toContinuousLinearMap.hasFDerivAt
  have single (z) (c : chamber (root r) (mark s) z) (e : F z = F x) : z = x := by
    have eq := uniq _ (e.trans fx)
    have h : 0 ≤ T z (root r) := by simpa [T,signs_apply,not_lt_of_ge p.le] using c.1
    have g := separated p h (signs_opposite y z _ c.2 (all _)) eq
    exact T.injective (g.trans tx.symm)
  have nz : emit r y ≠ 0 :=
    fun u => p.ne' (congrArg Complex.re (congrFun u r))
  have positiveRoot : 0 < F x (root r) := fx.symm ▸ live _ nz
  obtain ⟨M,b⟩ := (W (root r)).bounded r live (F x (root r))
  have bound (z) (q : F z (root r) ≤ F x (root r)) (i) : |z i| < M := by
    rw [←signs_abs y z i]
    exact b _ q _
  refine no_quadratic smooth k (signs_pos all) single ?_ positiveRoot bound
    Sum.inr_ne_inl (root_clear s) (mark_clear s) (many_mirrors s n) ?_ ?_
  · intro t
    simp only [F,Function.comp_apply,map_smul,square_scale]
  · intro z e
    simp only [F,Function.comp_apply,T,signs_twist]
    exact square_fold W s _ (signs_zero y _ _ e)
  · intro z e
    obtain ⟨w,u,v,h⟩ := square_turn W s (T z) (signs_zero y _ _ e)
    exact ⟨T w,signs_zero y _ _ u,signs_zero y _ _ v,
      (congrArg (square W) (signs_involution y w)).trans h⟩

assert_kernel_only orthant_obstruction
end
end TetraStereo.Clar.Parity
