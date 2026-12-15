import TetraStereo.Combinatorics.UniversalOrbitFingerprintGroup
import TetraStereo.Combinatorics.UniversalOrbitFingerprintPoly
import TetraStereo.Combinatorics.UniversalOrbitGeometrySign

/-!
# Polynomial coordinates for every marked proper orbit in three dimensions

Encode a labelled row in one indeterminate, use the product over the
permitted permutations in a second indeterminate, and sample at integer
pairs. All expressions have rational coefficients. Subtracting the
mirror samples gives a vector of pseudoscalars. Its simultaneous zero
set is exactly the achiral locus, with no hypothesis on the realization.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
open UniversalStereo Mirror
variable {α I : Type}

def horner (t : ℕ) : List (Expr α) → Expr α
  | [] => 0
  | e :: es => e + Expr.rat t * horner t es

def product (s t : ℕ) : List (List (Expr α)) → Expr α
  | [] => 1
  | row :: rs => (Expr.rat s - horner t row) * product s t rs

def difference (e : Expr α) := e - Join.substE (fun i => -Expr.var i) e

theorem eval_horner (x : α → ℝ) (t : ℕ) (es : List (Expr α)) :
    (horner t es).eval x = (code (readings es x)).eval (t : ℝ) := by
  unfold readings
  induction es with
  | nil => simp [horner,code]
  | cons a es ih => simp [horner,code,ih]

theorem eval_product (x : α → ℝ) (s t : ℕ) (rs : List (List (Expr α))) :
    (product s t rs).eval x = probe (rs.map (fun es => readings es x)) s t := by
  induction rs with
  | nil => simp [product,probe]
  | cons row rs ih =>
    rw [product,Expr.eval_mul,ih]
    simp [eval_horner,probe]

theorem eval_odd (x : α → ℝ) (e : Expr α) :
    (difference e).eval x = e.eval x - e.eval (-x) := by
  simp [difference,Join.eval_substE]
  rfl

def grid (p d : ℕ) :=
  (List.range (p+1)).product (List.range (p*(d-1)+1))

theorem grid_length (p d : ℕ) :
    (grid p d).length = (p+1) * (p*(d-1)+1) := by
  exact (List.length_product (List.range (p+1)) (List.range (p*(d-1)+1))).trans
    (by rw [List.length_range,List.length_range])

def probes (rs : List (List (Expr α))) (g : List (ℕ × ℕ)) :=
  g.map fun v => product v.1 v.2 rs

theorem readings_probes (x y : α → ℝ) (rs : List (List (Expr α))) (g : List (ℕ × ℕ)) :
    readings (probes rs g) x = readings (probes rs g) y ↔
    ∀ v ∈ g, probe (rs.map fun es => readings es x) v.1 v.2 =
      probe (rs.map fun es => readings es y) v.1 v.2 := by
  simp only [probes,readings,List.map_map,List.map_inj_left,Function.comp_apply,eval_product]

theorem difference_zero (x : α → ℝ) (es : List (Expr α)) :
    (∀ e ∈ es.map difference, e.eval x = 0) ↔ readings es x = readings es (-x) := by
  simp only [List.forall_mem_map,eval_odd,sub_eq_zero,readings,List.map_inj_left]

variable [DecidableEq I] (atoms : List I) (m : Marking I)

def signature :=
  let rs := rows atoms m
  probes rs (grid rs.length (shape atoms).length)

def signed := (signature atoms m).map difference

theorem signed_length : (signed atoms m).length =
    ((group atoms m).length+1) * ((group atoms m).length*((shape atoms).length-1)+1) := by
  simp only [signed,signature,probes,List.length_map,grid_length,rows]

variable {atoms} (full : ∀ i, i ∈ atoms)
include full

theorem invariant (x y : XYZ I → ℝ) (h : orbit m false x = orbit m false y)
    (s t : ℕ) : probe (table atoms m x) s t = probe (table atoms m y) s t :=
  ((table_perm full m x y h).map (fun r => (s:ℝ) - (code r).eval (t:ℝ))).prod_eq

theorem separates (x y : XYZ I → ℝ) :
    readings (signature atoms m) x = readings (signature atoms m) y ↔
    orbit m false x = orbit m false y := by
  rw [signature,readings_probes]
  constructor
  · intro h
    apply table_hit full m x y
    refine match_row (row_length atoms m x) (row_length atoms m y)
      (by rw [table_length,table_length]) ?_
    intro s t hs ht
    apply h (s,t)
    exact List.mem_product.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le (by simpa only [table,List.length_map] using hs)),
       List.mem_range.mpr (Nat.lt_succ_of_le (by simpa only [table,List.length_map] using ht))⟩
  exact fun h v _ => invariant m full x y h v.1 v.2

theorem zero_iff (x : XYZ I → ℝ) :
    (∀ e ∈ signed atoms m, e.eval x = 0) ↔ ¬ Chiral m x := by
  rw [signed,difference_zero,separates m full,Chiral,not_ne_iff]

theorem pseudoscalars (e : Expr (XYZ I)) (he : e ∈ signed atoms m) :
    Pseudoscalar m Set.univ (fun x => e.eval x) := by
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp he
  have eq {x y : XYZ I → ℝ} (hxy : orbit m false x = orbit m false y) :
      a.eval x = a.eval y :=
    List.map_inj_left.mp ((separates m full x y).mpr hxy) a h
  refine ⟨(Energy.continuous_eval _).continuousOn,?_,?_⟩
  · intro x _ y _ hxy
    rw [eval_odd,eval_odd,eq hxy,eq (orbit_neg hxy)]
  intro x _ y _ hxy
  rw [eval_odd,eval_odd,eq hxy,eq (orbit_neg hxy),neg_neg,neg_sub]

assert_kernel_only eval_horner
assert_kernel_only eval_product
assert_kernel_only eval_odd
assert_kernel_only grid_length
assert_kernel_only readings_probes
assert_kernel_only difference_zero
assert_kernel_only signed_length
assert_kernel_only invariant
assert_kernel_only separates
assert_kernel_only zero_iff
assert_kernel_only pseudoscalars
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
