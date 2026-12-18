import TetraStereo.Combinatorics.UniversalMolClarSixResidual
import TetraStereo.Combinatorics.UniversalMolClarSixTensor

/-! # Proportionality of disjoint extensions through order five

The auxiliary matching may differ between bra and ket. A three-site
imaginary transition can occur on either side, but weight five does
not allow it on both sides. Thus only the scalar auxiliary overlap
can affect a low-order difference.
-/
namespace TetraStereo.Clar.Six.Inlay
open Finset Equiv Quantum
open scoped Classical ComplexConjugate
noncomputable section

variable {I J K : Type*} (e : Inlay I J K) {D : Quad I}

def cross (D : Quad I) (u v : Perm J) : Quad K :=
  ⟨e.splice D.p u,e.splice D.q v,e.splice D.r u,e.splice D.s v⟩

theorem cross_self (D : Quad I) (u : Perm J) : e.cross D u u = e.extend D u := rfl

variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {w z : Quantum.Word (Sites K)}

theorem transition_split (p q : Perm I) (u v : Perm J) (w : Quantum.Word (Sites K)) :
    transition (e.splice p u) (e.splice q v) w =
      transition p q (e.parts w).1 * transition u v (e.parts w).2 := by
  refine Eq.trans ?_ (separated_pair e.parts
    (fun x y => conj (Bonds.bond p x) * Bonds.bond q y) (matrix (e.parts w).1)
    (fun x y => conj (Bonds.bond u x) * Bonds.bond v y) (matrix (e.parts w).2))
  unfold transition form
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [splice_bond,splice_bond,e.word_matrix w,map_mul,mul_mul_mul_comm (conj _)]

theorem directed_split (D : Quad I) (u v : Perm J) (w : Quantum.Word (Sites K)) :
    (e.cross D u v).residual w = D.residual (e.parts w).1 * transition u v (e.parts w).2 := by
  rw [cross,Quad.residual,Quad.residual,transition_split,transition_split,sub_mul]

theorem low_split (h : D.Overlap) (u v : Perm J) (l : weight w ≤ 5) :
    (e.cross D u v).delta w = D.delta (e.parts w).1 * transition u v (e.parts w).2 := by
  apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
  rw [Quad.directed,←mul_assoc,Quad.directed,
    show (e.cross D u v).reverse = e.cross D.reverse v u from rfl,
    directed_split,directed_split,add_mul]
  rw [e.word_weight] at l
  by_cases low : weight (e.parts w).2 ≤ 2
  · rw [transition_two v u low]
  rw [(h.two (w := (e.parts w).1) (by omega)).2,zero_mul,zero_mul]

theorem low_formula (h : D.Overlap) (u v : Perm J) (l : weight w ≤ 5) :
    (e.cross D u v).delta w = if weight (e.parts w).2 = 0 then
      D.delta (e.parts w).1 * transition u v (fun _ => Inertia.Letter.one) else 0 := by
  rw [low_split e h u v l]
  rw [e.word_weight] at l
  split
  next hi => rw [zero_weight hi]
  next hi =>
    by_cases one : weight (e.parts w).2 = 1
    · rw [transition_one _ _ one,mul_zero]
    rw [h.small (by omega),zero_mul]

theorem proportional (h : D.Overlap) {u v a b : Perm J} {c : ℂ} (short : weight z ≤ 5)
    (fit : (e.cross D u v).delta z = c * (e.cross D a b).delta z)
    (nz : (e.cross D a b).delta z ≠ 0) (l : weight w ≤ 5) :
    (e.cross D u v).delta w = c * (e.cross D a b).delta w := by
  have eq : (e.cross D u v).delta w * (e.cross D a b).delta z =
      (e.cross D u v).delta z * (e.cross D a b).delta w := by
    rw [low_formula e h _ _ l,low_formula e h _ _ short,low_formula e h _ _ short,
      low_formula e h _ _ l]
    split_ifs <;> ring
  apply mul_right_cancel₀ nz
  rw [eq,fit]
  ring

assert_kernel_only transition_split
assert_kernel_only low_formula
assert_kernel_only proportional
end
end TetraStereo.Clar.Six.Inlay
