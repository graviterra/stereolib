import TetraStereo.Combinatorics.UniversalFlipEdgeDomain
import TetraStereo.Combinatorics.UniversalFlipRuntime

/-!
# Linear arithmetic cost on cyclic lists, including the closing edge

The input is indexed in cyclic order. A successor is one modular
index operation. No initial vertex enumeration is charged, as in the
list-input cost convention. Each edge is read once per endpoint.
-/
namespace TetraStereo.Combinatorics.Universal.Flip.Cone
open HexagonStrip HexagonCage.Runtime

variable {n : ℕ}

noncomputable def embed (p : Fin (n+3) → QVec) : Fin (n+3) → V :=
  fun i => WithLp.toLp 2 fun k => (p i k : ℝ)

private def edgeM (x y : QVec) (a b : ℚ) : Meter Bool :=
  let term := fun i => (unitOp (x i - y i)).localOp (fun t => t*t)
  let gap := ((term 0).both (term 1) (· + ·)).both (term 2) (· + ·)
  gap.next fun z => (unitOp (decide (a ≤ z))).and (unitOp (decide (z ≤ b)))

private theorem edgeM_iff (p : Fin (n+3) → QVec) (i j : Fin (n+3)) (a b : ℚ) :
    (edgeM (p i) (p j) a b).out = true ↔
      ‖embed p i - embed p j‖^2 ∈ Set.Icc (a:ℝ) (b:ℝ) := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [edgeM,embed,Fin.sum_univ_succ,Set.mem_Icc,Meter.next,Meter.localOp,Meter.both,
    Meter.and,unitOp,add_assoc]
  norm_cast
  simp only [pow_two]

variable (xs : List (Fin (n+3))) (l h : Fin (n+3) → ℚ) (p q : Fin (n+3) → QVec)

def boundsM :=
  forAll xs fun i => (unitOp (decide (0 < l i))).and (unitOp (decide (l i ≤ h i)))

def pairM :=
  forAll xs fun i => (unitOp (i+1)).next fun j =>
    (edgeM (p i) (p j) (l i) (h i)).and (edgeM (q i) (q j) (l i) (h i))

def cycleM : Meter (Option Bool) :=
  (boundsM xs l h).both (pairM xs l h p q) fun ok ans => if ok then some ans else none

def Valid : Prop := ∀ i, 0 < l i ∧ l i ≤ h i

theorem cycleM_steps : (cycleM xs l h p q).steps = 32 * xs.length + 3 := by
  have hb : (boundsM xs l h).steps = loop xs.length 3 := cells_const xs 3
  have hp : (pairM xs l h p q).steps = loop xs.length 27 := cells_const xs 27
  simp only [cycleM,Meter.both,hb,hp,loop]
  omega

theorem boundsM_iff (full : ∀ i, i ∈ xs) : (boundsM xs l h).out = true ↔ Valid l h := by
  simp [boundsM,forAll,Meter.and,Meter.both,unitOp,Valid,full]

theorem pairM_iff (full : ∀ i, i ∈ xs) :
    (pairM xs l h p q).out = true ↔
      embed p ∈ polygon (fun i => l i) (fun i => h i) ∧
      embed q ∈ polygon (fun i => l i) (fun i => h i) := by
  simp only [pairM,forAll,List.all_eq_true,Meter.next,unitOp,Meter.and,Meter.both,
    Bool.and_eq_true,edgeM_iff,full,true_implies,forall_and,polygon,Set.mem_setOf_eq]

assert_kernel_only cycleM_steps
assert_kernel_only boundsM_iff
assert_kernel_only pairM_iff
end TetraStereo.Combinatorics.Universal.Flip.Cone
