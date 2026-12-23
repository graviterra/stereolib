import TetraStereo.Engine.RingRotorSplitMatrixRotRestart

/-! # Equivalence of actual position suffix laws at a common projected level -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}

namespace Joint
variable {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L)


open MeasureTheory ProbabilityTheory Power GaussianBound


variable {μ : Measure (Bath (Fin 2))} {s : ℕ → ℝ} {κ : ℝ}

theorem Admits.tail (h : Admits μ κ s) (n : ℕ) :
    Admits (μ.map (dropBath n)) κ (fun k => s (n+k)) := by
  intro d hd
  let t : Bath (Fin 2) := fun j => d (j.1, j.2 - n)
  have ht (i) : Summable (fun k => cost κ (s k) (t (i,k))) := by
    rw [← summable_nat_add_iff n]
    simpa only [t,Nat.add_sub_cancel,Nat.add_comm n] using hd i
  have he : (dropBath n) ∘ (fun w => t+w) = (fun w => d+w) ∘ (dropBath n) := by
    funext w j
    simp [dropBath,t]
  have h' := (h t ht).map (measurable_dropBath n)
  rw [Measure.map_map (measurable_dropBath n) (by fun_prop),he] at h'
  rw [Measure.map_map (by fun_prop) (measurable_dropBath n)]
  exact h'

def suffix (S : Model (Fin 2)) (μ : Measure (Bath (Fin 2))) (n : ℕ) (x : Phase (Fin 2)) :=
  (μ.map (dropBath n)).map ((later S n).positions x)

lemma suffix_zero (x : Phase (Fin 2)) : suffix S μ 0 x = μ.map (S.positions x) := by
  simp [suffix,dropBath_zero,later_zero]

variable (hk : 0 < κ) (hu : κ ≤ 2) (hs : ∀ n, 0 ≤ s n) (hμ : Admits μ κ s)
include J hk hu hs hμ

theorem resume (n : ℕ) (x y : Phase (Fin 2))
    (h : level H L n x = level H L n y ∨
      Summable (fun k => cost κ (s (k+1)) (signal S a k))) :
    suffix S μ n x ≪ suffix S μ n y := by
  let U := later S n
  let z := H.inverse n (U.u x - U.u y)
  have hz : L z = 0 ∨ Summable (fun k => cost κ (s (k+1)) (signal S a k)) := by
    refine h.imp_left fun he => ?_
    have he' : L (H.inverse n (U.u x)) = L (H.inverse n (U.u y)) :=
      mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1:ℝ) ≠ 0)) he
    simp only [z,map_sub,he',sub_self]
  have ht (i) : Summable (fun k => cost κ (s (n+k)) (U.shift x y (i,k))) := by
    rw [← summable_nat_add_iff 1]
    have hin : Function.Injective (fun k => n+k) := fun _ _ => Nat.add_left_cancel
    refine ((J.row_cost hk hu hs hz i).comp_injective hin).congr fun k => ?_
    simp only [Function.comp_def,U,shift,row_dot,PiLp.smul_apply,smul_eq_mul,
      restart_T (H:=H),cost,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      mul_pow]
    rw [← pow_mul,mul_comm (k+1) 2,pow_mul,neg_sq,one_pow,one_pow,one_mul]
    rfl
  have he := (hμ.tail n _ ht).map (U.measurable_positions y)
  rw [Measure.map_map (U.measurable_positions y) (by fun_prop)] at he
  have he' : U.positions y ∘ (fun w => U.shift x y+w) = U.positions x :=
    funext fun w => (U.replay x y w).symm
  rw [he'] at he
  exact he

theorem common_suffix (n : ℕ) (x : Phase (Fin 2)) :
    let r := sectionAt S a n (level H L n x)
    suffix S μ n x ≪ suffix S μ n r ∧ suffix S μ n r ≪ suffix S μ n x := by
  intro r
  have he : level H L n r = level H L n x := J.level_section _ _
  exact ⟨J.resume hk hu hs hμ n _ _ (.inl he.symm),J.resume hk hu hs hμ n _ _ (.inl he)⟩

assert_kernel_only Admits.tail
assert_kernel_only resume
assert_kernel_only common_suffix
end Joint
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model
