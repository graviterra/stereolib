import TetraStereo.KernelOnly
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Fin.Basic

/-!
# Shortest slides of indistinguishable marks along a path

Strict order gives each mark its rank. In one step a single mark moves
by one without crossing any other mark. A path costs at least the sum of
the distances between equal ranks. This bound is attained because among
marks that need to move right, the last one has room to advance. If
necessary apply the same argument from the other endpoint of the walk.

The argument works for every number of marks, including zero. Four marks
are the case used for the reduced sign words of the two rails.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Token

@[ext] structure State (N k : ℕ) where
  mark : Fin k → Fin N
  strict : StrictMono mark

variable {N k : ℕ} (x y : State N k)

def Step : Prop :=
  ∃ i, Nat.dist (x.mark i).val (y.mark i).val = 1 ∧ ∀ j, j ≠ i → x.mark j = y.mark j

inductive Walk : State N k → State N k → ℕ → Prop where
  | nil (x) : Walk x x 0
  | cons {x y z m} : Step x y → Walk y z m → Walk x z (m+1)

def dist : ℕ := ∑ i, Nat.dist (x.mark i).val (y.mark i).val

theorem dist_comm : dist x y = dist y x :=
  Finset.sum_congr rfl fun _ _ => Nat.dist_comm ..

theorem triangle (z : State N k) : dist x z ≤ dist x y + dist y z := by
  unfold dist
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => Nat.dist.triangle_inequality ..

theorem Step.symm {x y : State N k} (h : Step x y) : Step y x := by
  obtain ⟨i,one,rest⟩ := h
  exact ⟨i,(Nat.dist_comm ..).trans one,fun j hj => (rest j hj).symm⟩

theorem Step.unit {x y : State N k} (h : Step x y) : dist x y = 1 := by
  obtain ⟨i,one,rest⟩ := h
  unfold dist
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact one
  intro j _ ne
  rw [rest j ne,Nat.dist_self]

theorem Walk.lower {x y : State N k} {m} (p : Walk x y m) : dist x y ≤ m := by
  induction p with
  | nil => simp [dist]
  | @cons x y z m h _ ih =>
    have tri := triangle x y z
    rw [h.unit] at tri
    omega

theorem Walk.snoc {x y z : State N k} {m} (p : Walk x y m) (h : Step y z) :
    Walk x z (m+1) := by
  induction p with
  | nil => exact .cons h (.nil _)
  | cons e _ ih => exact .cons e (ih h)

theorem Walk.reverse {x y : State N k} {m} (p : Walk x y m) : Walk y x m := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact ih.snoc h.symm

private theorem progress (h : ∃ i, x.mark i < y.mark i) :
    ∃ z, Step x z ∧ dist x y = dist z y + 1 := by
  let s := Finset.univ.filter fun i => x.mark i < y.mark i
  have ne : s.Nonempty := by
    obtain ⟨i,lt⟩ := h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩⟩
  let i := s.max' ne
  have lt : x.mark i < y.mark i := (Finset.mem_filter.mp (s.max'_mem ne)).2
  let b : Fin N := ⟨(x.mark i).val+1,by omega⟩
  have xb : x.mark i < b := by simp [b,Fin.lt_def]
  have by' : b ≤ y.mark i := lt
  have gap (j : Fin k) (hj : i < j) : b < x.mark j := by
    have hj' : y.mark j ≤ x.mark j := le_of_not_gt fun e =>
      (not_le.mpr hj) (s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))
    exact lt_of_lt_of_le (lt_of_le_of_lt by' (y.strict hj)) hj'
  let f := Function.update x.mark i b
  have strict : StrictMono f := by
    intro a c ac
    by_cases ha : a = i
    · subst a
      simpa [f,ac.ne'] using gap c ac
    by_cases hc : c = i
    · subst c
      simpa [f,ha] using (x.strict ac).trans xb
    simpa [f,ha,hc] using x.strict ac
  let z : State N k := ⟨f,strict⟩
  have zi : z.mark i = b := Function.update_self ..
  have rest (j : Fin k) (hj : j ≠ i) : x.mark j = z.mark j :=
    (Function.update_of_ne hj b x.mark).symm
  refine ⟨z,⟨i,?_,rest⟩,?_⟩
  · rw [zi]
    simp [Nat.dist,b]
  unfold dist
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => Nat.dist (z.mark j).val (y.mark j).val)
      (Finset.mem_univ i)]
  have common : (∑ j ∈ Finset.univ.erase i, Nat.dist (x.mark j).val (y.mark j).val) =
      ∑ j ∈ Finset.univ.erase i, Nat.dist (z.mark j).val (y.mark j).val := by
    exact Finset.sum_congr rfl fun j hj => by rw [rest j (Finset.mem_erase.mp hj).1]
  rw [common,zi,Nat.dist_eq_sub_of_le lt.le,Nat.dist_eq_sub_of_le by']
  have val : b.val = (x.mark i).val + 1 := rfl
  omega

theorem shortest : Walk x y (dist x y) := by
  suffices aux : ∀ m, ∀ a b : State N k, dist a b = m → Walk a b m from aux _ x y rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have go (a b : State N k) (len : dist a b = m) (lt : ∃ i, a.mark i < b.mark i) :
        Walk a b m := by
      obtain ⟨z,step,eq⟩ := progress a b lt
      have p := ih (dist z b) (by omega) z b rfl
      rw [← len,eq]
      exact .cons step p
    intro a b len
    by_cases lt : ∃ i, a.mark i < b.mark i
    · exact go a b len lt
    by_cases gt : ∃ i, b.mark i < a.mark i
    · exact (go b a ((dist_comm b a).trans len) gt).reverse
    have eq : a = b := State.ext (funext fun i => le_antisymm
      (le_of_not_gt fun e => gt ⟨i,e⟩) (le_of_not_gt fun e => lt ⟨i,e⟩))
    subst b
    rw [← len]
    simp only [dist,Nat.dist_self,Finset.sum_const_zero]
    exact .nil _

theorem rank_lower (i : Fin k) : i.val ≤ (x.mark i).val := by
  obtain ⟨i,hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h := x.strict (show (⟨i,by omega⟩ : Fin k) < ⟨i+1,hi⟩ by exact Nat.lt_succ_self _)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) h)

theorem rank_upper (i : Fin k) : (x.mark i).val ≤ i.val + (N-k) := by
  let z : State N k := ⟨fun j => (x.mark j.rev).rev,
    fun _ _ lt => Fin.rev_lt_rev.mpr (x.strict (Fin.rev_lt_rev.mpr lt))⟩
  have h := rank_lower z i.rev
  simp only [z,Fin.rev_rev,Fin.val_rev] at h
  omega

theorem dist_bound : dist x y ≤ k * (N-k) := by
  have each (i : Fin k) : Nat.dist (x.mark i).val (y.mark i).val ≤ N-k := by
    have xl := rank_lower x i
    have xu := rank_upper x i
    have yl := rank_lower y i
    have yu := rank_upper y i
    unfold Nat.dist
    omega
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)).trans_eq (by simp)

def left (h : k ≤ N) : State N k :=
  ⟨fun i => ⟨i.val,lt_of_lt_of_le i.isLt h⟩,fun _ _ lt => lt⟩

def right (h : k ≤ N) : State N k :=
  ⟨fun i => ⟨i.val + (N-k),by omega⟩,fun _ _ lt => Nat.add_lt_add_right lt _⟩

theorem extremes (h : k ≤ N) : dist (left h) (right h) = k*(N-k) := by
  simp [dist,left,right,Nat.dist]

theorem diameter_four (h : 4 ≤ N) :
    (∀ a b : State N 4, ∃ m ≤ 4*(N-4), Walk a b m) ∧
    (∀ m, Walk (left h) (right h) m → 4*(N-4) ≤ m) := by
  refine ⟨fun a b => ⟨_,dist_bound a b,shortest a b⟩,fun m p => ?_⟩
  rw [← extremes h]
  exact p.lower

assert_kernel_only dist_comm
assert_kernel_only triangle
assert_kernel_only Step.symm
assert_kernel_only Step.unit
assert_kernel_only Walk.lower
assert_kernel_only Walk.snoc
assert_kernel_only Walk.reverse
assert_kernel_only shortest
assert_kernel_only rank_lower
assert_kernel_only rank_upper
assert_kernel_only dist_bound
assert_kernel_only extremes
assert_kernel_only diameter_four

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Token
