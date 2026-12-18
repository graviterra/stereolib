import TetraStereo.Combinatorics.UniversalMolResonancePhaseChecks
import TetraStereo.Combinatorics.UniversalMolResonancePhaseOrthogonal
import TetraStereo.Combinatorics.UniversalMolResonancePhaseMatrices
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Exact changes of coordinates on the physical Hamiltonian

All three operators act on arbitrary amplitudes on the 64 configurations.
In the checked basis the exchange term acts by one small matrix in each
magnetic copy. The field adds a scalar and S² is diagonal.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

noncomputable section
open SingletWitness

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def spinSq (v : Config → ℝ) (s : Config) : ℝ :=
  (pairs.map fun e => v (swapAt s e)).sum - 3 * v s

def longitudinal (v : Config → ℝ) (s : Config) : ℝ :=
  (twiceMz s : ℝ) * v s / 2

def quantum (t : Fin 4) : ℝ := (t.val : ℝ) * (t.val + 1 : ℝ)

def inBlocks (A : BlockMatrices) (B : ℝ) (c : Idx → ℝ) (i : Idx) : ℝ :=
  (∑ j, A i.1.1 i.2 j * c ⟨i.1,j⟩) - B * mag i.1 * c i

private theorem single (x y z B : ℝ) (i : Idx) (s : Config) :
    actionR x y z B (vec i) s =
    (∑ j, matrices x y z i.1.1 j i.2 * vec ⟨i.1,j⟩ s) - B * mag i.1 * vec i s := by
  obtain ⟨mz,_,a,b,c⟩ := all_checks i s
  have split : actionR x y z B (vec i) s =
      (x * block strong (col i) s + y * block base (col i) s +
       z * block weak (col i) s) / 4 - B * (twiceMz s * col i s : ℤ) / 2 := by
    simp [actionR,vec,model,strong,base,weak,couplings,block]
    ring
  have e (A : (b : Block) → Fin (dim b) → Fin (dim b) → ℤ) :
      (∑ j, (A i.1.1 j i.2 : ℝ) * vec ⟨i.1,j⟩ s) = (imageZ A i s : ℝ) := by
    simp [vec,imageZ]
  rw [split,mz]
  simp only [matrices,div_mul_eq_mul_div,add_mul,mul_assoc,← Finset.sum_div,
    Finset.sum_add_distrib,← Finset.mul_sum,e,← a,← b,← c]
  unfold vec
  push_cast
  ring

private theorem map_sum (L : List Edge) (f : Idx → Edge → ℝ) :
    (L.map (fun e => ∑ i, f i e)).sum = ∑ i, (L.map (f i)).sum := by
  induction L with
  | nil => simp
  | cons e l ih => simp only [List.map_cons,List.sum_cons,ih,Finset.sum_add_distrib]

private theorem linearAction (x y z B : ℝ) (c : Idx → ℝ) (s : Config) :
    actionR x y z B (synth vec c) s = ∑ i, c i * actionR x y z B (vec i) s := by
  have ex (L : List Edge) :
      (L.map fun e => couplings x y z e *
        (2 * synth vec c (swapAt s e) - synth vec c s)).sum =
      ∑ i, c i * (L.map fun e => couplings x y z e *
        (2 * vec i (swapAt s e) - vec i s)).sum := by
    induction L with
    | nil => simp
    | cons e l ih =>
      simp only [List.map_cons,List.sum_cons,ih,mul_add,Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) ?_ rfl
      simp only [synth,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
  unfold actionR
  rw [ex]
  simp only [mul_sub,← mul_div_assoc,Finset.sum_sub_distrib,← Finset.sum_div]
  refine congrArg₂ (· - ·) rfl (congrArg (· / 2) ?_)
  simp only [synth,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem action_change (x y z B : ℝ) (c : Idx → ℝ) :
    actionR x y z B (synth vec c) = synth vec (inBlocks (matrices x y z) B c) := by
  funext s
  rw [linearAction]
  unfold synth inBlocks
  simp only [single, mul_sub,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_mul]
  refine congrArg₂ (· - ·) ?_ ?_
  · have regroup (f : Idx → ℝ) : (∑ i, f i) = ∑ p : Copy, ∑ j, f ⟨p,j⟩ :=
      Fintype.sum_sigma f
    rw [regroup,regroup]
    apply Finset.sum_congr rfl
    intro p _
    change (∑ j : Fin (dim p.1), ∑ i : Fin (dim p.1),
      c ⟨p,j⟩ * (matrices x y z p.1 i j * vec ⟨p,i⟩ s)) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem mz_change (c : Idx → ℝ) :
    longitudinal (synth vec c) = synth vec (fun i => (mag i.1 : ℝ) * c i) := by
  funext s
  simp only [longitudinal,synth,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (Int.cast : ℤ → ℝ) (all_checks i s).1
  push_cast at h
  unfold vec
  linear_combination (c i / 2) * h

theorem spin_change (c : Idx → ℝ) :
    spinSq (synth vec c) = synth vec (fun i => quantum (spin i.1.1) * c i) := by
  funext s
  have sc (i : Idx) (L : List Edge) :
      (L.map fun e => c i * vec i (swapAt s e)).sum =
        c i * ((L.map fun e => col i (swapAt s e)).sum : ℤ) := by
    induction L with
    | nil => simp
    | cons e l ih => simp only [List.map_cons,List.sum_cons,ih,Int.cast_add,mul_add]; rfl
  unfold spinSq synth
  rw [map_sum pairs (fun i e => c i * vec i (swapAt s e)),Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sc]
  have h := congrArg (Int.cast : ℤ → ℝ) (all_checks i s).2.1
  unfold spinSqZ spinValue at h
  simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,Int.cast_natCast] at h
  unfold vec quantum
  linear_combination c i * h

assert_kernel_only action_change
assert_kernel_only mz_change
assert_kernel_only spin_change
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
