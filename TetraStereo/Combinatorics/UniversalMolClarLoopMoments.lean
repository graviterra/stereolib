import TetraStereo.Combinatorics.UniversalMolClarLoopAxes
import TetraStereo.Combinatorics.UniversalMolClarLoopEvents

/-! # What all Pauli words of weight at most three can recover

Only the imaginary coordinate of the phase can affect these
moments. Even at weight three, words built from X and Z alone
are constant. The explicit tests below will give the converse.
-/
namespace TetraStereo.Clar.Circle
open Finset Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section

theorem invariant (u : ℂ) : Invariant (ensemble u) := by
  intro U hu
  have e (p : Row) (hp : Valid p) (x : State) :
      ∑ y, draw p hp y * power Position U y x = draw p hp x :=
    congrFun (rotation (asPerm p hp) hu) x
  funext x j
  change (∑ y, psi u y * power Position U y x) = psi u x
  simp only [psi,unscaled,add_mul,sub_mul,mul_assoc,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,e]

theorem draw_real (p : Row) (h : Valid p) (x : State) : conj (draw p h x) = draw p h x := by
  simp only [draw_eq,map_mul,map_pow,Dimer.d_real,sign_real,atom,term]
  split <;> simp

theorem psi_real (u : ℂ) (x : State) : conj (psi u x) = psi (conj u) x := by
  simp only [psi,unscaled,map_mul,map_add,map_sub,normalize_real,draw_real]

theorem real_rays : (∀ x, conj (psi 1 x) = psi 1 x) ∧
    (∀ x, conj (psi (-1) x) = psi (-1) x) ∧ ¬∃ c : ℂ, ∀ x, psi 1 x = c * psi (-1) x := by
  refine ⟨fun x => by simp [psi_real],fun x => by simp [psi_real],?_⟩
  rintro ⟨c,h⟩
  have := spins_distinct _ _ _ h
  norm_num at this

theorem symmetry {u v : ℂ} (h : u.im = v.im) :
    symmetricDifference (ensemble u) (ensemble v) := by
  have e : conj u = conj v + (u-v) := by
    apply Complex.ext <;> simp [h]
  intro x y
  simp only [ensemble,gram,vector,Fintype.sum_unique,psi_real,e]
  simp only [psi,unscaled]
  ring

theorem same_coordinates {u v : ℂ} (hu : u * conj u = 1) (hv : v * conj v = 1) :
    SameZ (ensemble u) (ensemble v) :=
  fun x => (same_z u hu x).trans (same_z v hv x).symm

def moment (u : ℂ) (w : Quantum.Word Position) := read (ensemble u) (matrix w)

theorem all_two {u v : ℂ} (hu : u * conj u = 1) (hv : v * conj v = 1)
    {w : Quantum.Word Position} (small : Quantum.weight w ≤ 2) : moment u w = moment v w :=
  even_readings (invariant _) (invariant _) (same_coordinates hu hv)
    (le_trans small (by decide)) (.inl small)

theorem real_three {u v : ℂ} (hu : u * conj u = 1) (hv : v * conj v = 1)
    {w : Quantum.Word Position} (small : Quantum.weight w ≤ 3) (real : ∀ j, w j ≠ Y) :
    moment u w = moment v w :=
  even_readings (invariant _) (invariant _) (same_coordinates hu hv) small (.inr real)

theorem all_three {u v : ℂ} (hu : u * conj u = 1) (hv : v * conj v = 1)
    (same : u.im = v.im) {w : Quantum.Word Position} (small : Quantum.weight w ≤ 3) :
    moment u w = moment v w :=
  three_readings (invariant _) (invariant _) (same_coordinates hu hv) (symmetry same) small

theorem real_conj (u : ℂ) {w : Quantum.Word Position} (real : ∀ j, w j ≠ Y) :
    moment u w = moment (conj u) w := by
  have k : occurs Y w = 0 := by simp [occurs,real]
  have h : conj (moment u w) = moment u w := (Complex.conj_eq_iff_re.mpr (moments (ensemble u) w))
  rw [← h,moment,moment,ensemble,ensemble,read_vector,read_vector]
  simp only [form,map_sum,map_mul,psi_real,matrix_conj,k,pow_zero,one_mul]

assert_kernel_only invariant
assert_kernel_only real_rays
assert_kernel_only all_two
assert_kernel_only real_three
assert_kernel_only all_three
assert_kernel_only real_conj
end
end TetraStereo.Clar.Circle
