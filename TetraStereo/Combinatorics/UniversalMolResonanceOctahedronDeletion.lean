import TetraStereo.Combinatorics.UniversalMolResonanceExchangeVariance

/-!
# Missing edges and unbalanced exchange

The two edges in each row are exchanged by (03)(14)(25). Signed
ambiguity survives precisely when all missing edges lie in one row.
Changing both weights in such a row has an exact variance cost.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron

def twins : Fin 6 → Edge × Edge :=
  ![((0,1),(3,4)), ((0,2),(3,5)), ((1,2),(4,5)),
    ((0,4),(1,3)), ((0,5),(2,3)), ((1,5),(2,4))]

def perimeter (i : Cycle) := edges (pos i) ++ edges (neg i)
def outside (k : Fin 6) :=
  model.filter fun e => e != (twins k).1 && e != (twins k).2

theorem partition :
    ∀ e : Edge, e ∈ model ↔ ∃ k, e = (twins k).1 ∨ e = (twins k).2 := by decide +kernel

def joint (i j : Cycle) :=
  ((perimeter i ++ perimeter j).dedup).insertionSort
    (fun e f => 6*e.1.val+e.2.val ≤ 6*f.1.val+f.2.val)

def sorted (k : Fin 6) := (outside k).insertionSort
  (fun e f => 6*e.1.val+e.2.val ≤ 6*f.1.val+f.2.val)

set_option maxHeartbeats 3000000 in
theorem table :
    (∀ i j, i ≠ j → ∃ k, joint i j = sorted k) ∧
    (∀ k, ∃ i j, i ≠ j ∧ joint i j = sorted k) ∧
    (∀ k, (outside k).length = 10 ∧ (outside k).Nodup) := by decide +kernel

theorem joint_ok (E : List Edge) (i j : Cycle) (k : Fin 6) (h : joint i j = sorted k) :
    intact E i ∧ intact E j ↔ ∀ e ∈ outside k, e ∈ E := by
  have mem (e : Edge) : e ∈ outside k ↔ e ∈ perimeter i ∨ e ∈ perimeter j := by
    have a : e ∈ sorted k ↔ e ∈ outside k := (List.perm_insertionSort _ _).mem_iff
    have b : e ∈ joint i j ↔ e ∈ (perimeter i ++ perimeter j).dedup :=
      (List.perm_insertionSort _ _).mem_iff
    rw [← a,← h,b,List.mem_dedup,List.mem_append]
  simp only [mem,perimeter,List.mem_append,intact,Bool.and_eq_true,available,
    List.all_eq_true,List.contains_iff_mem]
  grind

theorem survives (E : List Edge) :
    Ambiguous E ↔ ∃ k, ∀ e ∈ outside k, e ∈ E := by
  rw [criterion]
  constructor
  · rintro ⟨i,j,n,ok⟩
    obtain ⟨k,h⟩ := table.1 i j n
    exact ⟨k,(joint_ok E i j k h).mp ok⟩
  rintro ⟨k,ok⟩
  obtain ⟨i,j,n,h⟩ := table.2.1 k
  exact ⟨i,j,n,(joint_ok E i j k h).mpr ok⟩

def signAt (e : Edge) (i : Cycle) : ℤ :=
  (if e ∈ edges (pos i) then 1 else 0) - (if e ∈ edges (neg i) then 1 else 0)

theorem twin_sign (k : Fin 6) :
    (∀ i, signAt (twins k).2 i = -signAt (twins k).1 i) ∧
    let f := signAt (twins k).1
    f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + f 3 ^ 2 = 2 := by
  revert k
  decide +kernel

noncomputable section
def adjust (J : Weight) (e : Edge) (x : ℝ) : Weight :=
  fun p => J p + if p = e then x else 0

theorem cost_adjust (J : Weight) (e : Edge) (x : ℝ) (m : Matching) (nd : (edges m).Nodup) :
    cost (adjust J e x) m = cost J m + if e ∈ edges m then x else 0 := by
  simp only [cost,adjust,edges,List.mem_cons,List.not_mem_nil,or_false]
  simp [edges] at nd
  split_ifs <;> first | ring1 | grind

theorem gap_adjust (J : Weight) (e : Edge) (x : ℝ) (i : Cycle) :
    gap (adjust J e x) i = gap J i + signAt e i * x := by
  have nd : ∀ j, (edges (pos j)).Nodup ∧ (edges (neg j)).Nodup := by decide +kernel
  rw [gap,cost_adjust _ _ _ _ (nd i).1,cost_adjust _ _ _ _ (nd i).2,gap,signAt]
  split_ifs <;> push_cast <;> ring

/-- A matched perturbation preserves the state as an eigenvector.
Any unequal changes, including changing just one edge, give this variance. -/
theorem pair_variance (J : Weight) (E : ℝ) (h : Eigen J E) (k : Fin 6) (x y : ℝ) :
    variance (adjust (adjust J (twins k).1 x) (twins k).2 y) = (x-y)^2/4 := by
  have zero (i : Cycle) : gap J i = 0 := sub_eq_zero.mpr (((eigen_iff J E).mp h).1 i)
  obtain ⟨opposite,sq⟩ := twin_sign k
  let f := signAt (twins k).1
  have coeff : (f 0 : ℝ)^2 + (f 1 : ℝ)^2 + (f 2 : ℝ)^2 + (f 3 : ℝ)^2 = 2 := by
    exact_mod_cast sq
  simp only [variance_eq,gap_adjust,zero,opposite,Int.cast_neg,zero_add]
  unfold f at coeff
  linear_combination (x-y)^2/8 * coeff

assert_kernel_only partition
assert_kernel_only table
assert_kernel_only joint_ok
assert_kernel_only survives
assert_kernel_only twin_sign
assert_kernel_only cost_adjust
assert_kernel_only gap_adjust
assert_kernel_only pair_variance
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
