import TetraStereo.Combinatorics.UniversalMolClarSixFrameMirror

/-! # Recovery from real anchors and a strongly completed list of probes
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {P Q H : ℂ[X]} {S : Finset ℂ} {m : ℕ}

def Agree (P Q : ℂ[X]) (S : Finset ℂ) :=
  ∀ z ∈ S, Complex.normSq (P.eval z) = Complex.normSq (Q.eval z)

theorem Agree.cancel (e : Agree (H*P) (H*Q) S) (u : H ≠ 0) :
    ∃ T ⊆ S, S.card ≤ T.card + H.natDegree ∧ Agree P Q T := by
  let T := S.filter fun z => H.eval z ≠ 0
  let R := S.filter fun z => ¬ H.eval z ≠ 0
  have a : T.card + R.card = S.card := card_filter_add_card_filter_not _
  have b : R.card ≤ H.natDegree := by
    by_contra! m
    exact u (zero_polynomial m fun _ h => not_ne_iff.mp (mem_filter.mp h).2)
  refine ⟨T,filter_subset _ _,by omega,fun z h => ?_⟩
  obtain ⟨d,v⟩ := mem_filter.mp h
  have p := e z d
  rw [eval_mul,eval_mul,map_mul,map_mul] at p
  exact mul_left_cancel₀ (Complex.normSq_eq_zero.not.mpr v) p

theorem Strong.detect (w : Strong m S) (p : P.natDegree ≤ m) (q : Q.natDegree ≤ m)
    (e : axis P = axis Q) (b : Agree P Q S) : ¬Free P Q := by
  intro f
  obtain ⟨H,A,B,rfl,rfl,c,y⟩ := f.factor
  have h := left_ne_zero_of_mul f.nonzero.1
  obtain ⟨T,u,r,a⟩ := b.cancel h
  have d := axis_cancel h e
  by_cases z : H.natDegree = 0
  · rw [y z,one_mul] at p
    rw [y z,one_mul,one_mul] at b
    exact w.plane.detect f.cancel d c p fun i t => secant_zero d (b i t)
  rw [natDegree_mul h (right_ne_zero_of_mul f.nonzero.1)] at p
  rw [natDegree_mul h (right_ne_zero_of_mul f.nonzero.2)] at q
  have g := w.size
  exact w.generic (max A.natDegree B.natDegree) T u (by omega)
    A B (le_max_left _ _) (le_max_right _ _) f.cancel fun i t => secant_zero d (a i t)

theorem Strong.recover (w : Strong m S) (p : P.natDegree ≤ m) (q : Q.natDegree ≤ m)
    (e : axis P = axis Q) (b : Agree P Q S) : ∃ c : ℂ, Complex.normSq c = 1 ∧ P = C c * Q := by
  by_cases u : Q = 0
  · subst Q
    exact ⟨1,map_one _,by rw [axis_zero e,mul_zero]⟩
  obtain ⟨c,t⟩ := proportional_left (w.detect p q e b) u
  obtain ⟨x,g⟩ := vertical u
  have v := common_axis e x
  rw [t,eval_mul,eval_C,map_mul] at v
  exact ⟨c,mul_right_cancel₀ (Complex.normSq_eq_zero.not.mpr (g _ rfl))
    (v.trans (one_mul _).symm),t⟩

assert_kernel_only Strong.recover
end
end TetraStereo.Clar.Six.Frame
