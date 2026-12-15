import TetraStereo.Combinatorics.UniversalOrbitFingerprintGroupMeter
import TetraStereo.Combinatorics.UniversalOrbitFingerprint

/-!
# Compiling the rectangular polynomial fingerprint on the arithmetic RAM

A Horner update and a product update each have fixed arity. The
program emits all sample expressions, then traverses their syntax
to invert every variable occurrence. It counts the construction
of the polynomial expressions, with no evaluation of real coordinates
or expansion into a monomial basis.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint

open HexagonCage.Runtime Work UniversalStereo Cell Mirror

variable {α I : Type}

def hornerM (t : ℕ) : List (Expr α) → Meter (Expr α)
  | [] => unitOp 0
  | e::es => (hornerM t es).localOp fun z => e + Expr.rat t * z

theorem hornerM_out (t : ℕ) (es : List (Expr α)) :
    (hornerM t es).out = horner t es := by
  induction es <;> simp_all only [hornerM,horner,unitOp,Meter.localOp]

theorem hornerM_steps (t : ℕ) (es : List (Expr α)) :
    (hornerM t es).steps = es.length + 1 := by
  induction es <;> simp_all only [hornerM,unitOp,Meter.localOp,List.length_cons,List.length_nil]

def productM (s t : ℕ) : List (List (Expr α)) → Meter (Expr α)
  | [] => unitOp 1
  | row::rs => (hornerM t row).both (productM s t rs) fun z p => (Expr.rat s - z) * p

def productCost (rs : List (List (Expr α))) := cells rs fun es => es.length + 1

theorem productM_out (s t : ℕ) (rs : List (List (Expr α))) :
    (productM s t rs).out = product s t rs := by
  induction rs <;> simp_all only [productM,product,unitOp,Meter.both,hornerM_out]

theorem productM_steps (s t : ℕ) (rs : List (List (Expr α))) :
    (productM s t rs).steps = productCost rs := by
  induction rs with
  | nil => rfl
  | cons row rs ih =>
    simp only [productM,Meter.both,hornerM_steps,ih,productCost,cells,List.map_cons,List.sum_cons]
    omega

def probesM (rs : List (List (Expr α))) (g : List (ℕ × ℕ)) :=
  emit g fun v => productM v.1 v.2 rs

theorem probesM_out (rs : List (List (Expr α))) (g : List (ℕ × ℕ)) :
    (probesM rs g).out = probes rs g := by
  simp only [probesM,probes,emit,productM_out]

theorem probesM_steps (rs : List (List (Expr α))) (g : List (ℕ × ℕ)) :
    (probesM rs g).steps = loop g.length (productCost rs) := by
  simp only [probesM,emit,productM_steps,cells_const]

def differenceM (e : Expr α) :=
  (substEM (fun i => unitOp (-Expr.var i)) e).localOp (e - ·)

theorem differenceM_out (e : Expr α) : (differenceM e).out = difference e := by
  simp only [differenceM,Meter.localOp,substEM_out,unitOp,difference]

theorem differenceM_steps (e : Expr α) : (differenceM e).steps = exprNodes e + 1 := by
  simp only [differenceM,Meter.localOp]
  rw [substEM_steps (fee := 0) (fun _ => rfl)]
  simp only [Nat.mul_zero,Nat.add_zero]

def gridM (p d : ℕ) :=
  (unitOp (p+1,p*(d-1)+1)).next fun dims =>
    ((Potential.rangeM 0 dims.1).both (Potential.rangeM 0 dims.2) Prod.mk).next fun axes =>
      concatMap axes.1 fun s => emit axes.2 fun t => unitOp (s,t)

def gridCost (p d : ℕ) :=
  let u := p+1
  let v := p*(d-1)+1
  1 + (u+1 + (v+1) + 1 + loop u (loop v 1 + v) + 1) + 1

theorem gridM_out (p d : ℕ) : (gridM p d).out = grid p d := by
  simp only [gridM,unitOp,Meter.next,Meter.both,Potential.rangeM_out,
    ← List.range_eq_range',concatMap,emit,grid,List.product]

theorem gridM_steps (p d : ℕ) : (gridM p d).steps = gridCost p d := by
  simp only [gridM,unitOp,Meter.next,Meter.both,Potential.rangeM_out,Potential.rangeM_steps,
    ← List.range_eq_range',concatMap,emit,cells_const,List.length_map,List.length_range,gridCost]

def dimensionM (atoms : List I) :=
  (Cover.countM atoms).localOp fun n => n^2 + n^3

theorem dimensionM_out (atoms : List I) :
    (dimensionM atoms).out = (shape atoms).length := by
  simp only [dimensionM,Meter.localOp,Cover.countM_out,length_shape]

theorem dimensionM_steps (atoms : List I) :
    (dimensionM atoms).steps = atoms.length + 1 + 1 := by
  simp only [dimensionM,Meter.localOp,Cover.countM_steps]

variable [DecidableEq I] (atoms : List I) (m : Marking I)

def signatureM :=
  (rowsM atoms m).next fun rs =>
    ((Cover.countM rs).both (dimensionM atoms) Prod.mk).next fun pd =>
      (gridM pd.1 pd.2).next (probesM rs)

def signatureCost :=
  let rs := rows atoms m
  let p := rs.length
  let d := (shape atoms).length
  rowsCost atoms m + (p+1 + (atoms.length+1+1) + 1 +
    (gridCost p d + loop ((p+1)*(p*(d-1)+1)) (productCost rs) + 1) + 1) + 1

@[simp] theorem signatureM_out : (signatureM atoms m).out = signature atoms m := by
  simp only [signatureM,Meter.next,Meter.both,rowsM_out,Cover.countM_out,dimensionM_out,
    gridM_out,probesM_out,signature]

theorem signatureM_steps : (signatureM atoms m).steps = signatureCost atoms m := by
  simp only [signatureM,Meter.next,Meter.both,rowsM_out,rowsM_steps,Cover.countM_out,
    Cover.countM_steps,dimensionM_out,dimensionM_steps,gridM_out,gridM_steps,probesM_steps,
    grid_length,signatureCost]

def signedM := (signatureM atoms m).next fun es => emit es differenceM

def signedCost := signatureCost atoms m + cells (signature atoms m) (fun e => exprNodes e + 1) + 1

@[simp] theorem signedM_out : (signedM atoms m).out = signed atoms m := by
  simp only [signedM,Meter.next,signatureM_out,emit,differenceM_out,signed]

theorem signedM_steps : (signedM atoms m).steps = signedCost atoms m := by
  simp only [signedM,Meter.next,signatureM_out,signatureM_steps,emit,differenceM_steps,signedCost]

variable (full : ∀ i, i ∈ atoms)
include full

theorem signatureM_spec :
    (∀ x y, readings (signatureM atoms m).out x = readings (signatureM atoms m).out y ↔
      orbit m false x = orbit m false y) ∧
    (signatureM atoms m).steps = signatureCost atoms m :=
  ⟨by rw [signatureM_out]; exact separates m full,signatureM_steps ..⟩

theorem signedM_spec :
    (∀ x, (∀ e ∈ (signedM atoms m).out, e.eval x = 0) ↔ ¬ Chiral m x) ∧
    (∀ e ∈ (signedM atoms m).out, Pseudoscalar m Set.univ (fun x => e.eval x)) ∧
    (signedM atoms m).steps = signedCost atoms m := by
  rw [signedM_out]
  exact ⟨zero_iff m full,pseudoscalars m full,signedM_steps ..⟩

assert_kernel_only hornerM_out
assert_kernel_only hornerM_steps
assert_kernel_only productM_out
assert_kernel_only productM_steps
assert_kernel_only probesM_out
assert_kernel_only probesM_steps
assert_kernel_only differenceM_out
assert_kernel_only differenceM_steps
assert_kernel_only gridM_out
assert_kernel_only gridM_steps
assert_kernel_only dimensionM_out
assert_kernel_only dimensionM_steps
assert_kernel_only signatureM_out
assert_kernel_only signatureM_steps
assert_kernel_only signedM_out
assert_kernel_only signedM_steps
assert_kernel_only signatureM_spec
assert_kernel_only signedM_spec

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
