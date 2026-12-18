import TetraStereo.Combinatorics.UniversalMolClarTorCostCheap

/-! # Regrouping the actual fifty-spin blocks

The input word is on the original bipartite site type of the
connected patch. Reindexing keeps the actual bit conventions
and splits both costs as sums over the blocks.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

abbrev Pattern (h : ℕ) := Quantum.Word (Sites (Idx h))
variable {h i : ℕ}

def address (h : ℕ) : Fin h × Circle.Position ≃ Sites (Idx h) where
  toFun p := Sum.elim (fun x => Sum.inl (p.1,x)) (fun x => Sum.inr (p.1,x)) p.2
  invFun := Sum.elim (fun p => (p.1,Sum.inl p.2)) (fun p => (p.1,Sum.inr p.2))
  left_inv := by rintro ⟨j,x|x⟩ <;> rfl
  right_inv := by rintro (x|x) <;> rfl

def block (w : Pattern h) (j : Fin h) : Probe := fun i => w (address h (j,i))

def assemble (v : Fin h → Probe) : Pattern h := fun x =>
  v ((address h).symm x).1 ((address h).symm x).2

theorem block_assemble (v : Fin h → Probe) : block (assemble v) = v := by
  funext j i
  simp [block,assemble]

theorem slice_address (x : Torus.State h) (j : Fin h) (i : Circle.Position) :
    x (address h (j,i)) = slice x j i := by cases i <;> rfl

theorem sum_sites (w : Pattern h) (f : Letter → ℕ) :
    (∑ i, f (w i)) = ∑ j, ∑ i, f (block w j i) := by
  rw [← Equiv.sum_comp (address h),Fintype.sum_prod_type]
  rfl

theorem weight_sum (w : Pattern h) :
    Quantum.weight w = ∑ j, Quantum.weight (block w j) := by
  simp only [Quantum.weight,card_filter]
  exact sum_sites w (fun a => if a ≠ one then 1 else 0)

theorem flips_sum (w : Pattern h) : other Z w = ∑ j, other Z (block w j) := by
  simp only [other,card_filter]
  exact sum_sites w (fun a => if a ≠ one ∧ a ≠ Z then 1 else 0)

theorem permitted_block (r : Bool) (w : Pattern h) :
    permitted r w ↔ ∀ j, permitted r (block w j) := by
  constructor
  · exact fun g j b i => g b (address h (j,i))
  intro g b x
  obtain ⟨⟨j,i⟩,rfl⟩ := (address h).surjective x
  exact g j b i

theorem matrix_split (w : Pattern h) (x y : Torus.State h) :
    matrix w x y = ∏ j, matrix (block w j) (slice x j) (slice y j) := by
  simp only [matrix,tens,Function.comp_apply]
  rw [← Equiv.prod_comp (address h),Fintype.prod_prod_type]
  simp only [slice_address,block]

theorem pull_pattern (w : Pattern h) :
    pull code (matrix w) = tens (fun j => cell (block w j)) := by
  funext s t
  rw [pull,form,← Equiv.sum_comp (separateBlocks h).symm]
  have reindex (x : Torus.State h) (v : Torus.State h → Torus.State h → ℂ) :
      ∑ y, v x y = ∑ a, v x ((separateBlocks h).symm a) :=
    (Equiv.sum_comp (separateBlocks h).symm (v x)).symm
  have y (x : Torus.State h) :
      (∑ y, conj (code s x) * code t y * matrix w x y) =
      ∑ a, conj (code s x) * code t ((separateBlocks h).symm a) *
        matrix w x ((separateBlocks h).symm a) :=
    reindex x (fun x y => conj (code s x) * code t y * matrix w x y)
  have e (a : Fin h → Circle.State) : slice ((separateBlocks h).symm a) = a :=
    (separateBlocks h).apply_symm_apply a
  simp_rw [y]
  simp only [matrix_split,code,e,map_prod,← prod_mul_distrib,cell,pull,form,tens]
  exact Quantum.sum_prod (fun j x y =>
    conj (localKet (s j) x) * localKet (t j) y * matrix (block w j) x y)

theorem read_pattern (A : Ens (Label h) i) (w : Pattern h) :
    read (Torus.prepare A) (matrix w) = read A (tens fun j => cell (block w j)) := by
  rw [Torus.prepare,compress,pull_pattern]

assert_kernel_only weight_sum
assert_kernel_only flips_sum
assert_kernel_only pull_pattern
assert_kernel_only read_pattern
end
end TetraStereo.Clar.TorCost
