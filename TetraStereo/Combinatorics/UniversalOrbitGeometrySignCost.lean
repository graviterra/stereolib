import TetraStereo.Combinatorics.UniversalOrbitGeometrySignCostEdges

/-!
# Arithmetic cost of the fast marked sign solver

The input is a marked graph, an atom list and a rational polynomial
formula on the coordinates. The eager program computes all k² ordered
pairs of flags and builds a sign formula even if the matrix reports
failure. A fee of one exposes the 2k² calls for the edge tests only.
The census, path formulas and comparison compiler are charged separately.
The negative report is an independent algorithm.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph.Arithmetic
open HexagonCage.Runtime Work UniversalStereo
variable {α I : Type} {n : ℕ}

def finishM (p : Fin n → Packet α) (z : ℕ × Vector Bool n) :=
  ((⟨List.finRange n,loop n 1⟩ : Meter (List (Fin n))).next fun js =>
    Work.foldM .bot Formula.or (fun i =>
      unitOp (if Gauge.bits z.2 i then (p i).base else .bot)) js).localOp fun q =>
    if z.1 = 0 then some q else none

def finishCost (n : ℕ) := loop n 1 + loop n 1 + 1 + 1

theorem finishM_out (P : Panel α n) (z : ℕ × Vector Bool n) :
    (finishM (fun i => pack (P i)) z).out =
      if z.1 = 0 then some (region P (Gauge.bits z.2)) else none := by
  simp only [finishM,Meter.next,Meter.localOp,Work.foldM_out,unitOp,pack,region,Formula.any]

theorem finishM_steps (p : Fin n → Packet α) (z : ℕ × Vector Bool n) :
    (finishM p z).steps = finishCost n := by
  simp only [finishM,Meter.next,Meter.localOp,Work.foldM_steps,unitOp,cells_const,
    List.length_finRange,finishCost]

section Edges

variable [DecidableEq α] (xs : List α) (g : Formula α)
  (d r : Formula (α ⊕ α)) (fee : ℕ) (P : Panel α n)

def selectM (ys : List (α ⊕ α)) (p : Fin n → Packet α) :=
  ((rowsM d r fee ys p).next matrixM).next (finishM p)

def selectCost := rowsCost xs d r P + matrixCost n (n^2) + 1 + finishCost n + 1

theorem selectM_out : (selectM d r fee (copies xs) (fun i => pack (P i))).out =
    selection P (edges xs P d r) := by
  simp only [selectM,Meter.next,rowsM_out,matrixM_out,finishM_out,selection,assign]
  split <;> rfl

theorem selectM_steps : (selectM d r fee (copies xs) (fun i => pack (P i))).steps =
    selectCost xs d r P + 2*n^2*fee := by
  simp only [selectM,Meter.next,rowsM_steps,rowsM_out,matrixM_steps,rows_length,finishM_steps,
    selectCost]
  ring

/-- A length pass supplies the common matrix dimension to all later loops. -/
def assembleM (ys : List (α ⊕ α)) (rs : List (Record α)) :=
  let a := (storeBlocksM xs g rs).next (selectM d r fee ys)
  (⟨a.out,rs.length + 1 + a.steps⟩ : Meter (Option (Formula α)))

def runM :=
  ((copiesM xs).both (censusM xs g) Prod.mk).next fun z =>
    assembleM xs g d r fee z.1 z.2

def runCost :=
  copiesCost xs.length + censusCost xs g + 1 +
    ((census xs g).length + 1 + (storeBlocksCost xs g (census xs g) +
      selectCost xs d r (panel xs g) + 1)) + 1

theorem runM_out :
    (runM xs g d r fee).out = selection (panel xs g) (edges xs (panel xs g) d r) := by
  simp only [runM,Meter.next,Meter.both,copiesM_out,censusM_out]
  simp only [assembleM,Meter.next,storeBlocksM_out,selectM_out]

theorem runM_steps :
    (runM xs g d r fee).steps = runCost xs g d r + 2*(census xs g).length^2*fee := by
  simp only [runM,Meter.next,Meter.both,copiesM_out,censusM_out,copiesM_steps,censusM_steps]
  simp only [assembleM,Meter.next,storeBlocksM_steps,storeBlocksM_out,selectM_steps,runCost]
  ring

assert_kernel_only finishM_out
assert_kernel_only finishM_steps
assert_kernel_only selectM_out
assert_kernel_only selectM_steps
assert_kernel_only runM_out
assert_kernel_only runM_steps
end Edges

variable [DecidableEq I] (atoms : List I) (m : Marking I) (φ : Formula (XYZ I))

def fastM (fee : ℕ) :=
  ((stereoVarsM atoms).both (directAndMirrorM atoms m) Prod.mk).next fun p =>
    (((selfFM p.2.2).localOp Formula.not).localOp φ.and).next fun g =>
      runM p.1 g p.2.1 p.2.2 fee

def fastCost :=
  let r := mirrorF atoms m
  let d := compareF atoms m false
  1 + atoms.length * 11 + (mirrorCost atoms m + 1) + 1 +
    (formulaNodes r + 1 + 1 + runCost (coordinates atoms) (locusF atoms m φ) d r + 1) + 1

@[simp] theorem fastM_out (fee : ℕ) : (fastM atoms m φ fee).out = fast atoms m φ := by
  simp only [fastM,Meter.next,Meter.both,Meter.localOp,stereoVarsM_out,directAndMirrorM_out,
    selfFM_out,runM_out,fast,locusF,graph]

theorem fastM_steps (fee : ℕ) : (fastM atoms m φ fee).steps =
    fastCost atoms m φ + 2*(census (coordinates atoms) (locusF atoms m φ)).length^2*fee := by
  simp only [fastM,Meter.next,Meter.both,Meter.localOp,stereoVarsM_out,stereoVarsM_steps,
    directAndMirrorM_out,directAndMirrorM_steps,selfFM_out,selfFM_steps,runM_steps,
    fastCost,locusF]
  ring

theorem fastM_spec [Fintype I] (full : ∀ i, i ∈ atoms) :
    let k := Nat.card (ZerothHomotopy (locus m (domain φ)))
    let program := fastM atoms m φ 0
    (program.out.isSome = true ↔
      ∃ f, Pseudoscalar m (locus m (domain φ)) f ∧ ∀ x ∈ locus m (domain φ), f x ≠ 0) ∧
    (∀ q, program.out = some q →
      Pseudoscalar m (locus m (domain φ)) (paint q) ∧ ∀ x, paint q x = 1 ∨ paint q x = -1) ∧
    program.steps = fastCost atoms m φ ∧
    (fastM atoms m φ 1).steps = program.steps + 2*k^2 := by
  have h := census_count (covers_coordinates atoms full) (locusF atoms m φ)
  rw [locusF_domain full] at h
  simp only [fastM_out,fastM_steps,h,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  exact ⟨fast_iff full m φ,fun _ ok => fast_some full m φ ok,True.intro,True.intro⟩

assert_kernel_only fastM_out
assert_kernel_only fastM_steps
assert_kernel_only fastM_spec

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph.Arithmetic
