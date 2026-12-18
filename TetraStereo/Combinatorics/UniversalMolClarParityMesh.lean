import TetraStereo.Combinatorics.UniversalMolClarParityCubical
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Realizing the grid inside a rectangular box

Half-open tiles make the crossing containing an interior point
unique, including when the point is on one or more grid planes.
-/
namespace TetraStereo.Clar.Parity
open Finset Metric
open scoped Classical
noncomputable section
abbrev Space (ι : Type*) := ι → ℝ
variable {ι : Type*} {a b y : Space ι} {p x : Node ι} {N : ℕ} {S : Finset ι}
  {δ : ℝ} {i : ι}

def Between (a b y : Space ι) := ∀ i, a i < y i ∧ y i < b i

def width (a b : Space ι) (N : ℕ) (i : ι) := (b i - a i) / (N : ℝ)

def atGrid (a b : Space ι) (N : ℕ) (i : ι) (m : ℕ) := a i + width a b N i * m

def sample (a b : Space ι) (N : ℕ) (x : Node ι) : Space ι := fun i => atGrid a b N i (x i)

def reflect (a b : Space ι) (R : Finset ι) (u : Space ι) : Space ι :=
  fun i => if i ∈ R then a i + b i - u i else u i

def Cross (a b y : Space ι) (N : ℕ) (p : Node ι) :=
  ∀ i, atGrid a b N i (p i) ≤ y i ∧ y i < atGrid a b N i (p i + 1)

@[simp] theorem at_zero (a b : Space ι) (N : ℕ) (i : ι) : atGrid a b N i 0 = a i := by
  simp [atGrid]

theorem at_end (a b : Space ι) (pos : 0 < N) (i : ι) : atGrid a b N i N = b i := by
  have nz : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr pos).ne'
  rw [atGrid,width,div_mul_cancel₀ _ nz,add_sub_cancel]

theorem at_next (a b : Space ι) (N : ℕ) (i : ι) (m : ℕ) :
    atGrid a b N i (m + 1) = atGrid a b N i m + width a b N i := by
  simp [atGrid,mul_add,add_assoc]

theorem at_le (h : a ≤ b) (N : ℕ) (i) {k l : ℕ} (u : k ≤ l) :
    atGrid a b N i k ≤ atGrid a b N i l := by
  have nonneg : 0 ≤ width a b N i := div_nonneg (sub_nonneg.mpr (h i)) (Nat.cast_nonneg _)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr u) nonneg) _

theorem sample_mem (h : a ≤ b) (pos : 0 < N) (v : ∀ j, x j ≤ N) :
    sample a b N x ∈ Set.Icc a b := by
  constructor
  · intro j
    exact (at_zero a b N j).symm.trans_le (at_le h N j (Nat.zero_le _))
  intro j
  exact (at_le h N j (v j)).trans_eq (at_end a b pos j)

theorem reflect_sample (a b : Space ι) (R : Finset ι) (pos : 0 < N) (v : ∀ j, x j ≤ N) :
    sample a b N (rev R N x) = reflect a b R (sample a b N x) := by
  funext j
  by_cases m : j ∈ R
  · have h := at_end a b pos j
    simp only [sample,rev,reflect,if_pos m,atGrid,Nat.cast_sub (v j)]
    unfold atGrid at h
    linarith
  simp [sample,rev,reflect,m]

theorem Cross.unique {q : Node ι} (h : a ≤ b) (u : Cross a b y N p) (v : Cross a b y N q) :
    p = q := by
  funext j
  obtain ⟨l,r⟩ := u j
  obtain ⟨s,t⟩ := v j
  rcases lt_trichotomy (p j) (q j) with e|e|e
  · exact (r.not_ge ((at_le h N j e).trans s)).elim
  · exact e
  exact (t.not_ge ((at_le h N j e).trans l)).elim

variable [Fintype ι]

theorem crossing (h : Between a b y) (pos : 0 < N) : ∃ p ∈ roots ι N, Cross a b y N p := by
  have one (j) : ∃ k < N, atGrid a b N j k ≤ y j ∧ y j < atGrid a b N j (k+1) := by
    have bound : y j < atGrid a b N j N := (h j).2.trans_eq (at_end _ _ pos _).symm
    have ex : ∃ k : ℕ, y j < atGrid a b N j k := ⟨N,bound⟩
    have low : 0 < Nat.find ex := by
      by_contra! e
      have t := Nat.find_spec ex
      rw [Nat.eq_zero_of_le_zero e,at_zero] at t
      exact t.not_ge (h j).1.le
    have hi := Nat.find_min' ex bound
    refine ⟨Nat.find ex - 1,by omega,le_of_not_gt (Nat.find_min ex (by omega)),?_⟩
    rw [Nat.sub_add_cancel low]
    exact Nat.find_spec ex
  choose p m k using one
  exact ⟨p,in_roots.mpr m,k⟩

theorem fine (a b : Space ι) (d : 0 < δ) :
    ∃ n : ℕ, 0 < 2*n ∧ ∀ i, width a b (2*n) i < δ := by
  obtain ⟨n,r⟩ := exists_nat_gt (‖b - a‖ / δ)
  have p : 0 < n := Nat.cast_pos.mp ((div_nonneg (norm_nonneg _) d.le).trans_lt r)
  have k : 0 < 2*n := by omega
  refine ⟨n,k,?_⟩
  intro i
  have t := norm_le_pi_norm (b-a) i
  rw [Pi.sub_apply,Real.norm_eq_abs] at t
  have m := (le_abs_self _).trans t
  have u := (div_lt_iff₀ d).mp r
  apply (div_lt_iff₀ (Nat.cast_pos.mpr k : 0 < ((2*n : ℕ) : ℝ))).mpr
  push_cast
  linarith [norm_nonneg (b-a)]

assert_kernel_only crossing
assert_kernel_only fine

omit [Fintype ι] in
def Tile (a b : Space ι) (N : ℕ) (p : Node ι) (z : Space ι) :=
  ∀ i, atGrid a b N i (p i) ≤ z i ∧ z i ≤ atGrid a b N i (p i + 1)

omit [Fintype ι] in
theorem Cross.tile (u : Cross a b y N p) : Tile a b N p y :=
  fun j => ⟨(u j).1,(u j).2.le⟩

omit [Fintype ι] in
theorem Vertex.tile (h : Vertex S p x) (ab : a ≤ b) : Tile a b N p (sample a b N x) := by
  intro j
  have k := h j
  exact ⟨at_le ab N j (by omega),at_le ab N j (by omega)⟩

theorem Tile.close {z : Space ι} (m : Tile a b N p y) (n : Tile a b N p z)
    (d : 0 < δ) (small : ∀ i, width a b N i < δ) : dist y z < δ := by
  rw [dist_eq_norm,pi_norm_lt_iff d]
  intro i
  obtain ⟨l,r⟩ := m i
  obtain ⟨s,t⟩ := n i
  rw [at_next] at r t
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt]
  constructor <;> linarith [small i]

omit [Fintype ι] in
def tint (a b : Space ι) (N : ℕ) (F : Space ι → Space ι) (L : List ι) : Paint ι :=
  fun x => pick L fun i => 0 < F (sample a b N x) i

omit [Fintype ι] in
theorem Cross.tint {F : Space ι → Space ι} (h : Cross a b y N p) (v : Vertex S p x)
    (e : F (sample a b N x) = sample a b N x - y) (L) :
    Parity.tint a b N F L x = pick L (fun i => p i < x i) := by
  unfold Parity.tint
  apply pick_congr
  intro j _
  rw [e,Pi.sub_apply,sub_pos]
  change y j < atGrid a b N j (x j) ↔ p j < x j
  rcases v j with u|⟨_,u⟩
  · rw [u]
    exact iff_of_false (not_lt_of_ge (h j).1) (lt_irrefl _)
  rw [u]
  exact iff_of_true (h j).2 (Nat.lt_succ_self _)

assert_kernel_only Cross.tint
assert_kernel_only Tile.close

end
end TetraStereo.Clar.Parity
