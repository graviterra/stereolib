import TetraStereo.Combinatorics.HexagonNormal
import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Common coordinate fields for spatial corrections

Each step adjoins one real number whose square belongs to the old field.
A step may leave the field unchanged. The coefficient is shared by all
three coordinates, so a vector update needs only one extension.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

inductive QuadraticTower : ℕ → Subfield ℝ → Prop where
  | base : QuadraticTower 0 ⊥
  | step {n : ℕ} {K : Subfield ℝ} {x : ℝ} :
    QuadraticTower n K → x^2 ∈ K →
    QuadraticTower (n+1) (Subfield.closure (insert x (K : Set ℝ)))

def InField (K : Subfield ℝ) (v : V) := ∀ i, v i ∈ K

variable {n : ℕ} {K L : Subfield ℝ} {x y : V} {d : ℝ}

theorem InField.mono (hx : InField K x) (h : K ≤ L) : InField L x :=
  fun i => h (hx i)

theorem InField.add (hx : InField K x) (hy : InField K y) : InField K (x+y) :=
  fun i => K.add_mem (hx i) (hy i)

theorem InField.sub (hx : InField K x) (hy : InField K y) : InField K (x-y) :=
  fun i => K.sub_mem (hx i) (hy i)

theorem InField.smul (hx : InField K x) (hd : d ∈ K) : InField K (d • x) :=
  fun i => K.mul_mem hd (hx i)

theorem InField.inner (hx : InField K x) (hy : InField K y) : ⟪x,y⟫_ℝ ∈ K := by
  have e : ⟪x,y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    simp [PiLp.inner_apply,Fin.sum_univ_succ]
    ring
  rw [e]
  exact K.add_mem (K.add_mem (K.mul_mem (hx 0) (hy 0)) (K.mul_mem (hx 1) (hy 1)))
    (K.mul_mem (hx 2) (hy 2))

theorem InField.norm_sq (hx : InField K x) : ‖x‖^2 ∈ K := by
  rw [← real_inner_self_eq_norm_sq]
  exact hx.inner hx

theorem InField.cross (hx : InField K x) (hy : InField K y) : InField K (cp x y) := by
  intro i
  have m (i j) := K.sub_mem (K.mul_mem (hx i) (hy j)) (K.mul_mem (hx j) (hy i))
  fin_cases i
  · exact m 1 2
  · exact m 2 0
  exact m 0 1

theorem sqrt_sq_mem (hd : d ∈ K) : Real.sqrt d ^ 2 ∈ K := by
  rw [Real.sq_sqrt']
  rcases le_total d 0 with h | h
  · rw [max_eq_right h]
    exact K.zero_mem
  rw [max_eq_left h]
  exact hd

theorem QuadraticTower.update (h : QuadraticTower n K) (hx : InField K x)
    (hy : InField K y) (hd : d^2 ∈ K) :
    ∃ L, QuadraticTower (n+1) L ∧ K ≤ L ∧ InField L (x + d • y) := by
  let L := Subfield.closure (insert d (K : Set ℝ))
  have sub : K ≤ L := fun _ hz => Subfield.subset_closure (Set.mem_insert_of_mem d hz)
  have mem : d ∈ L := Subfield.subset_closure (Set.mem_insert d _)
  exact ⟨L,h.step hd,sub,(hx.mono sub).add ((hy.mono sub).smul mem)⟩

assert_kernel_only InField.mono
assert_kernel_only InField.add
assert_kernel_only InField.sub
assert_kernel_only InField.smul
assert_kernel_only InField.inner
assert_kernel_only InField.norm_sq
assert_kernel_only InField.cross
assert_kernel_only sqrt_sq_mem
assert_kernel_only QuadraticTower.update

end
end TetraStereo.Combinatorics.Universal.Packing
