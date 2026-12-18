import TetraStereo.Combinatorics.UniversalMolClarSixPureSupport

/-! # The two-by-two Hermitian block on the exceptional plane

The second generator is unnormalized. Its coefficient norm is
kept separate from its physical norm.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Six Six.Pure Quantum Inertia Matching Support
open scoped Classical ComplexConjugate
noncomputable section

variable {r : ℕ}

def mass (u : Fin r → ℂ) := ∑ i, Complex.normSq (u i)
def cross (u v : Fin r → ℂ) := ∑ i, conj (u i) * v i

def block (x y : ℝ) (z : ℂ) : Obs State := fun s t =>
  x * (root s * root t) + y * (branch s * branch t) +
  z * (root s * branch t) + conj z * (branch s * root t)

theorem root_real (s : State) : conj (root s) = root s := Star.bond_real _ _
theorem branch_real (s : State) : conj (branch s) = branch s := by
  simp only [branch,Star.residual,map_sub,Star.bond_real]

theorem layer_gram (u v : Fin r → ℂ) :
    gram (layer u v) = block (mass u) (mass v) (cross u v) := by
  funext s t
  simp only [gram,layer,state_apply,block,mass,cross,Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self,map_sum,map_add,map_mul,root_real,branch_real,
    starRingEnd_self_apply,sum_mul,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem state_gram (x y : ℂ) :
    gram (vector (state x y)) =
      block (Complex.normSq x) (Complex.normSq y) (conj x * y) := by
  have k : vector (state x y) = layer (r := 1) (fun _ => x) (fun _ => y) := rfl
  rw [k,layer_gram,mass,mass,cross,Fintype.sum_unique,Fintype.sum_unique,Fintype.sum_unique]

theorem supports : (∃ s, root s ≠ 0) ∧ ∃ t, branch t ≠ 0 := by
  obtain ⟨s,K,n,e⟩ := Six.Pure.isolate Patch50.chart P
  obtain ⟨t,L,m,f⟩ := Six.Pure.isolate Patch50.chart Q
  refine ⟨⟨s,?_⟩,t,?_⟩
  · have u : state 1 0 s = K * coordinate 1 0 P := e _
    rw [state_apply,left,mul_one,one_mul,zero_mul,add_zero] at u
    exact u ▸ n
  have v : state 0 1 t = L * coordinate 0 1 Q := f _
  rw [state_apply,right,mul_one,zero_mul,one_mul,zero_add] at v
  exact v ▸ m

theorem block_inj (x y : ℝ) : Function.Injective (block x y) := by
  intro z w e
  obtain ⟨⟨s,a⟩,t,b⟩ := supports
  have c := congrFun (congrFun e s) t
  simp only [block,(disjoint s).resolve_left a,zero_mul,mul_zero,add_zero] at c
  exact mul_right_cancel₀ (mul_ne_zero a b) (add_left_cancel c)

theorem block_z (x y : ℝ) (z w : ℂ) (s : State) : block x y z s s = block x y w s s := by
  rcases disjoint s with e|e <;> simp [block,e]

theorem same_layer {x y : ℂ} {u v : Fin r → ℂ}
    (a : mass u = Complex.normSq x) (b : mass v = Complex.normSq y) :
    SameZ (vector (state x y)) (layer u v) := by
  intro s
  rw [layer_gram,state_gram,a,b]
  exact block_z _ _ _ _ _

assert_kernel_only layer_gram
assert_kernel_only state_gram
assert_kernel_only block_inj
assert_kernel_only same_layer
end
end TetraStereo.Clar.Patch50.Rigidity
