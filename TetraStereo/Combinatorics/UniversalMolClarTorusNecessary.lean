import TetraStereo.Combinatorics.UniversalMolClarTorusPerturb
import TetraStereo.Combinatorics.UniversalMolClarTorusSufficient

/-! # Extreme mixed states obey the square-rank bound

A Hermitian matrix annihilated by the row test gives a segment through
the current point, so extremality forces its vanishing. Taking the two
Hermitian parts gives injectivity on the whole complex matrix space.
This is the finite correlation-matrix criterion of Li and Tam (1994)
with unused coordinate rows removed.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (amplitude density_mul positive_factor density_rank)
open scoped Matrix ComplexOrder
variable {h r : ℕ} {X : Rows h r} {w : Label h → ℂ}

theorem rigid_hermitian (m : X * Xᴴ ∈ (body w).extremePoints ℝ) (k : X.rank = r)
    {H : Square r} (a : H.IsHermitian) (z : sample X H = 0) : H = 0 := by
  obtain ⟨t,p,u,v⟩ := perturb a
  let Z := X * H * Xᴴ
  have good (q : ℝ) (b : (1 + q • H).PosSemidef) : X * Xᴴ + q • Z ∈ body w := by
    refine ⟨?_,fun s => ?_⟩
    · have g := b.mul_mul_conjTranspose_same X
      rwa [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul] at g
    · have off : Z s s = 0 := congrFun z s
      rw [Matrix.add_apply,Matrix.smul_apply,off,smul_zero,add_zero,m.1.2]
  have e := m.2 (good t u) (good (-t) v) ⟨(1/2:ℝ),1/2,by norm_num,by norm_num,
    by norm_num,by
      rw [← smul_add,neg_smul,add_add_add_comm,add_neg_cancel,add_zero,smul_add,
        ← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]⟩
  have zz := (smul_eq_zero.mp (add_eq_left.mp e)).resolve_left p.ne'
  obtain ⟨Y,y⟩ := left_inverse k
  rw [← recover_square y H]
  unfold Z at zz
  rw [zz,Matrix.mul_zero,Matrix.zero_mul]

theorem injective_of_hermitian
    (zero : ∀ H : Square r, H.IsHermitian → sample X H = 0 → H = 0) :
    Function.Injective (sample X) := by
  have sympart (M : Square r) (e : sample X M = 0) : M + Mᴴ = 0 := by
    apply zero
    · rw [Matrix.IsHermitian,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,
        add_comm]
    · rw [map_add,e,zero_add]
      funext s
      rw [sample_adjoint,e,Pi.zero_apply,map_zero]
  intro A B t
  let M := A-B
  have e : sample X M = 0 := by rw [show M = A-B from rfl,map_sub,t,sub_self]
  have f := sympart (Complex.I • M) (by rw [map_smul,e,smul_zero])
  rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_I,neg_smul,← sub_eq_add_neg,
    ← smul_sub] at f
  have q := sub_eq_zero.mp ((smul_eq_zero.mp f).resolve_left Complex.I_ne_zero)
  have b := sympart M e
  rw [← q,← two_smul ℂ] at b
  exact sub_eq_zero.mp ((smul_eq_zero.mp b).resolve_left two_ne_zero)

theorem sample_of_extreme (m : X * Xᴴ ∈ (body w).extremePoints ℝ) (k : X.rank = r) :
    Function.Injective (sample X) :=
  injective_of_hermitian (fun _ => rigid_hermitian m k)

theorem extreme_sample_iff (m : X * Xᴴ ∈ body w) (k : X.rank = r) :
    X * Xᴴ ∈ (body w).extremePoints ℝ ↔ Function.Injective (sample X) :=
  ⟨fun e => sample_of_extreme e k,extreme_of_sample m k⟩

theorem extreme_bound {M : Coord h} (m : M ∈ (body w).extremePoints ℝ) :
    M.rank^2 ≤ count w := by
  obtain ⟨A,a⟩ := positive_factor m.1.1
  have k : (amplitude A).rank = M.rank := (density_rank A).symm.trans (congrArg Matrix.rank a.symm)
  rw [a,density_mul] at m
  exact sample_bound m.1 (sample_of_extreme m k)

theorem extreme_rank {M : Matrix (State h) (State h) ℂ}
    (m : M ∈ (mixed w).extremePoints ℝ) : M.rank^2 ≤ count w := by
  obtain ⟨X,_,rfl⟩ := (embed_onto _).surjOn m.1
  rw [embed_rank]
  exact extreme_bound ((extreme_iff _).mp m)

assert_kernel_only sample_of_extreme
assert_kernel_only extreme_sample_iff
assert_kernel_only extreme_rank
end
end TetraStereo.Clar.Torus
