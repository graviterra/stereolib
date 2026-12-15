import TetraStereo.Combinatorics.UniversalOrbitFingerprintGroupSignature
import TetraStereo.Combinatorics.UniversalOrbitFingerprintPolyGrid

/-!
# A smaller universal polynomial classifier

Only p + (d−1)p(p+1)/2 evaluations are needed. A formula names the
signed difference of each classifier coordinate and its mirror.
No determinant choice, reference conformer, case split on the rank
or generic sample points enter this construction.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
open UniversalStereo Mirror
variable {α I : Type}
open HexagonCage.Runtime Work Cell
variable [DecidableEq I] (atoms : List I) (m : Marking I)

def compact :=
  let rs := rows atoms m
  probes rs (triangle rs.length (shape atoms).length)

def vector := (compact atoms m).map difference

def size (p d : ℕ) := p + (d-1)*p*(p+1)/2

theorem vector_length :
    (vector atoms m).length = size (group atoms m).length (atoms.length^2 + atoms.length^3) := by
  simp only [vector,compact,rows,probes,List.length_map,triangle_length,length_shape,size]

theorem vector_sub : vector atoms m ⊆ signed atoms m := by
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
  obtain ⟨⟨s,t⟩,h,rfl⟩ := List.mem_map.mp hx
  obtain ⟨a,b⟩ := (mem_triangle _ _ _ _).mp h
  exact List.mem_map_of_mem (List.mem_map_of_mem (a := (s,t)) (List.mem_product.mpr
    ⟨List.mem_range.mpr (Nat.lt_succ_of_le a.le),List.mem_range.mpr
      (Nat.lt_succ_of_le (b.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))))⟩))

def compactM :=
  (rowsM atoms m).next fun rs =>
    ((Cover.countM rs).both (dimensionM atoms) Prod.mk).next fun pd =>
      (triangleM pd.1 pd.2).next (probesM rs)

def compactCost :=
  let rs := rows atoms m
  let p := rs.length
  let d := (shape atoms).length
  rowsCost atoms m + (p+1 + (atoms.length+1+1) + 1 +
    (triangleCost p d + loop (size p d) (productCost rs) + 1) + 1) + 1

@[simp] theorem compactM_out : (compactM atoms m).out = compact atoms m := by
  simp only [compactM,Meter.next,Meter.both,rowsM_out,Cover.countM_out,dimensionM_out,
    triangleM_out,probesM_out,compact]

theorem compactM_steps : (compactM atoms m).steps = compactCost atoms m := by
  simp only [compactM,Meter.next,Meter.both,rowsM_out,rowsM_steps,Cover.countM_out,
    Cover.countM_steps,dimensionM_out,dimensionM_steps,triangleM_out,triangleM_steps,
    probesM_steps,triangle_length,compactCost,size]

def vectorM := (compactM atoms m).next fun es => emit es differenceM

def vectorCost := compactCost atoms m + cells (compact atoms m) (fun e => exprNodes e + 1) + 1

@[simp] theorem vectorM_out : (vectorM atoms m).out = vector atoms m := by
  simp only [vectorM,Meter.next,compactM_out,emit,differenceM_out,vector]

theorem vectorM_steps : (vectorM atoms m).steps = vectorCost atoms m := by
  simp only [vectorM,Meter.next,compactM_out,compactM_steps,emit,differenceM_steps,vectorCost]

variable {atoms} (full : ∀ i, i ∈ atoms)
include full

theorem compact_iff (x y : XYZ I → ℝ) :
    readings (compact atoms m) x = readings (compact atoms m) y ↔
    orbit m false x = orbit m false y := by
  rw [compact,readings_probes]
  constructor
  · intro h
    apply table_hit full m x y
    refine match_triangle (row_length atoms m x) (row_length atoms m y)
      (by rw [table_length,table_length]) ?_
    intro s t hs ht
    apply h (s,t)
    exact (mem_triangle _ _ _ _).mpr ⟨by simpa only [table,List.length_map] using hs,
      by simpa only [table,List.length_map] using ht⟩
  exact fun h v _ => invariant m full x y h v.1 v.2

theorem compactM_spec :
    (∀ x y, readings (compactM atoms m).out x = readings (compactM atoms m).out y ↔
      orbit m false x = orbit m false y) ∧
    (compactM atoms m).steps = compactCost atoms m :=
  ⟨by rw [compactM_out]; exact compact_iff m full,compactM_steps ..⟩

theorem vectorM_spec :
    (∀ x, (∀ e ∈ (vectorM atoms m).out, e.eval x = 0) ↔ ¬ Chiral m x) ∧
    (∀ e ∈ (vectorM atoms m).out, Pseudoscalar m Set.univ (fun x => e.eval x)) ∧
    (vectorM atoms m).out.length = size (group atoms m).length (atoms.length^2 + atoms.length^3) ∧
    (vectorM atoms m).steps = vectorCost atoms m := by
  rw [vectorM_out]
  refine ⟨fun x => ?_,fun e he => pseudoscalars m full e (vector_sub atoms m he),
    vector_length ..,vectorM_steps ..⟩
  rw [vector,difference_zero,compact_iff m full,Chiral,not_ne_iff]

assert_kernel_only vector_length
assert_kernel_only vector_sub
assert_kernel_only compactM_out
assert_kernel_only compactM_steps
assert_kernel_only vectorM_out
assert_kernel_only vectorM_steps
assert_kernel_only compact_iff
assert_kernel_only compactM_spec
assert_kernel_only vectorM_spec
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
