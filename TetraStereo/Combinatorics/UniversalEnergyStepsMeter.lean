import TetraStereo.Combinatorics.UniversalEnergySteps
import TetraStereo.Combinatorics.UniversalEnergyMeter
import TetraStereo.Combinatorics.UniversalEnergyScaleMeterBasic

/-!
# Exact arithmetic RAM work for a packing and a finite chain

Each traversal materializes its finite index list with a counted loop.
Build the sublevel formula once and rename its coordinates and gates for
each placement. The packing filters n candidate partners for each row,
emitting n−1 tests per row. The walk always checks both endpoints, even
when it has no step. Each final decision pays for the actual projected
formula and every intervening elimination stage.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Work HexagonCage.Runtime

private def counters (n k : ℕ) : (m : ℕ) → k+m=n → Meter (List (Fin n))
  | 0,_ => unitOp []
  | m+1,h => (counters n (k+1) m (by omega)).localOp ((⟨k,by omega⟩ : Fin n)::·)

private theorem counters_out (n k m : ℕ) (h : k+m=n) :
    (counters n k m h).out.map Fin.val = List.range' k m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    simp only [counters,Meter.localOp,List.map_cons,List.range',ih]

private theorem counters_steps (n k m : ℕ) (h : k+m=n) :
    (counters n k m h).steps = m + 1 := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp only [counters,Meter.localOp,ih]

private def indicesM (n : ℕ) := counters n 0 n (Nat.zero_add _)

private theorem indicesM_out (n : ℕ) : (indicesM n).out = List.finRange n := by
  apply (List.map_injective_iff.mpr (Fin.val_injective (n := n)))
  rw [indicesM,counters_out,List.map_coe_finRange_eq_range,List.range_eq_range']

private theorem indicesM_steps (n : ℕ) : (indicesM n).steps = n + 1 := counters_steps ..

variable {α : Type} (D : Formula α) (p : Potential α) (a : ℚ) (xs : List α)
  (ε : ℚ) (x y : α → ℚ)

def rowNamesM (n : ℕ) : Meter (List (Row p n)) :=
  ((indicesM n).both (namesM p xs) Prod.mk).next fun t =>
    concatMap t.1 fun i => emit t.2 fun j => unitOp (i,j)

def rowNamesCost (n : ℕ) :=
  n + 1 + (3*xs.length + 6*p.size + 8) + 1 +
    loop n (loop (xs.length + p.size) 1 + (xs.length + p.size)) + 1

@[simp] theorem rowNamesM_out (n : ℕ) : (rowNamesM p xs n).out = rowNames p xs n := by
  simp only [rowNamesM,Meter.next,Meter.both,indicesM_out,namesM_out,concatMap,emit,unitOp]
  rfl

theorem rowNamesM_steps (n : ℕ) : (rowNamesM p xs n).steps = rowNamesCost p xs n := by
  simp only [rowNamesM,Meter.next,Meter.both,indicesM_steps,namesM_steps,indicesM_out,namesM_out,
    concatMap,emit,unitOp,List.length_map,cells_const,List.length_finRange,names_length,rowNamesCost]

def framesM (n : ℕ) : Meter (Formula (Row p n)) :=
  ((indicesM n).both (Scale.levelFM D p a) Prod.mk).next fun t =>
    Work.foldM .top Formula.and (fun i => renameFM (Prod.mk i) t.2) t.1

def framesCost (n : ℕ) :=
  n + 1 + Scale.levelCost D p + 1 + loop n (formulaNodes (levelF D p a)) + 1

@[simp] theorem framesM_out (n : ℕ) : (framesM D p a n).out = frames D p a n := by
  simp only [framesM,Meter.next,Meter.both,indicesM_out,Scale.levelFM_out,Work.foldM_out,
    renameFM_out,frames,Formula.all]

theorem framesM_steps (n : ℕ) : (framesM D p a n).steps = framesCost D p a n := by
  simp only [framesM,Meter.next,Meter.both,indicesM_steps,indicesM_out,Scale.levelFM_out,
    Scale.levelFM_steps,Work.foldM_steps,renameFM_steps,cells_const,List.length_finRange,framesCost]

def closeFM {n : ℕ} (i j : Fin n) : Meter (Formula (Row p n)) :=
  Scale.ltFM xs (fun t => (i,.inl t)) (fun t => (j,.inl t)) (.rat (2*ε))

@[simp] theorem closeFM_out {n : ℕ} (i j : Fin n) :
    (closeFM p xs ε i j).out = closeF p xs ε i j := by
  rw [closeFM,Scale.ltFM_out]
  rfl

theorem closeFM_steps {n : ℕ} (i j : Fin n) :
    (closeFM p xs ε i j).steps = loop xs.length 1 := Scale.ltFM_steps ..

def matchFM {n : ℕ} (i : Fin n) (w : α → ℚ) : Meter (Formula (Row p n)) :=
  Work.foldM .top Formula.and (fun j => unitOp (.eq (.var (i,.inl j)) (.rat (w j)))) xs

@[simp] theorem matchFM_out {n : ℕ} (i : Fin n) (w : α → ℚ) :
    (matchFM p xs i w).out = matchF p xs i w := by
  simp only [matchFM,Work.foldM_out,unitOp,matchF,Formula.all]

theorem matchFM_steps {n : ℕ} (i : Fin n) (w : α → ℚ) :
    (matchFM p xs i w).steps = loop xs.length 1 := by
  simp only [matchFM,Work.foldM_steps,unitOp,cells_const]

def apartM (n : ℕ) : Meter (Formula (Row p n)) :=
  (indicesM n).next fun is => Work.foldM .top Formula.and (fun i =>
    (select is fun j => unitOp (decide (i ≠ j))).next fun js =>
      Work.foldM .top Formula.and (fun j => (closeFM p xs ε i j).localOp Formula.not) js) is

def apartCost (n : ℕ) :=
  n + 1 + loop n (loop n 1 + loop (n-1) (loop xs.length 1 + 1) + 1) + 1

private theorem others {n : ℕ} (i : Fin n) :
    ((List.finRange n).filter fun j => decide (i ≠ j)).length = n-1 := by
  have e : (fun j => decide (i ≠ j)) = (fun j => j != i) := by
    funext j
    by_cases h : i = j <;> simp [h,Ne.symm]
  rw [e,← (List.nodup_finRange n).erase_eq_filter]
  have h := List.length_erase_add_one (List.mem_finRange i)
  rw [List.length_finRange] at h
  omega

@[simp] theorem apartM_out (n : ℕ) : (apartM p xs ε n).out = apart p xs ε n := by
  simp only [apartM,Meter.next,indicesM_out,Work.foldM_out,select,unitOp,Meter.localOp,
    closeFM_out,apart,Formula.all]

theorem apartM_steps (n : ℕ) : (apartM p xs ε n).steps = apartCost xs n := by
  simp only [apartM,Meter.next,indicesM_out,indicesM_steps,Work.foldM_steps,select,unitOp,
    Meter.localOp,closeFM_steps,cells_const,List.length_finRange,others,apartCost]

def walkM (n : ℕ) : Meter (Formula (Row p (n+1))) :=
  let links := (indicesM n).next fun is =>
    Work.foldM .top Formula.and (fun i => closeFM p xs ε i.castSucc i.succ) is
  (matchFM p xs 0 x).both ((matchFM p xs (Fin.last n) y).both links Formula.and) Formula.and

def walkCost (n : ℕ) :=
  loop xs.length 1 + (loop xs.length 1 + (n+1 + loop n (loop xs.length 1) + 1) + 1) + 1

@[simp] theorem walkM_out (n : ℕ) : (walkM p xs ε x y n).out = walk p xs ε x y n := by
  simp only [walkM,Meter.both,Meter.next,indicesM_out,Work.foldM_out,matchFM_out,
    closeFM_out,walk,Formula.all]

theorem walkM_steps (n : ℕ) : (walkM p xs ε x y n).steps = walkCost xs n := by
  simp only [walkM,Meter.both,Meter.next,indicesM_steps,indicesM_out,matchFM_steps,Work.foldM_steps,
    closeFM_steps,cells_const,List.length_finRange,walkCost]

variable [DecidableEq α]

def packM (n : ℕ) :=
  ((rowNamesM p xs n).both ((framesM D p a n).both (apartM p xs ε n) Formula.and) Prod.mk).next
    fun t => decideSatM t.1 t.2

def reachM (n : ℕ) :=
  ((rowNamesM p xs (n+1)).both
    ((framesM D p a (n+1)).both (walkM p xs ε x y n) Formula.and) Prod.mk).next
      fun t => decideSatM t.1 t.2

def packCost (n : ℕ) :=
  rowNamesCost p xs n + (framesCost D p a n + apartCost xs n + 1) + 1 +
    work (rowNames p xs n) ((frames D p a n).and (apart p xs ε n)) + 1

def reachCost (n : ℕ) :=
  rowNamesCost p xs (n+1) + (framesCost D p a (n+1) + walkCost xs n + 1) + 1 +
    work (rowNames p xs (n+1)) ((frames D p a (n+1)).and (walk p xs ε x y n)) + 1

@[simp] theorem packM_out (n : ℕ) : (packM D p a xs ε n).out = pack D p a xs ε n := by
  simp only [packM,Meter.next,Meter.both,rowNamesM_out,framesM_out,apartM_out,decideSatM_out,pack]

@[simp] theorem reachM_out (n : ℕ) : (reachM D p a xs ε x y n).out = reach D p a xs ε x y n := by
  simp only [reachM,Meter.next,Meter.both,rowNamesM_out,framesM_out,walkM_out,decideSatM_out,reach]

theorem packM_steps (n : ℕ) : (packM D p a xs ε n).steps = packCost D p a xs ε n := by
  simp only [packM,Meter.next,Meter.both,rowNamesM_steps,framesM_steps,apartM_steps,
    rowNamesM_out,framesM_out,apartM_out,decideSatM_steps,packCost]

theorem reachM_steps (n : ℕ) : (reachM D p a xs ε x y n).steps = reachCost D p a xs ε x y n := by
  simp only [reachM,Meter.next,Meter.both,rowNamesM_steps,framesM_steps,walkM_steps,
    rowNamesM_out,framesM_out,walkM_out,decideSatM_steps,reachCost]

assert_kernel_only rowNamesM_steps
assert_kernel_only framesM_steps
assert_kernel_only apartM_steps
assert_kernel_only walkM_steps
assert_kernel_only packM_out
assert_kernel_only packM_steps
assert_kernel_only reachM_out
assert_kernel_only reachM_steps

end TetraStereo.Combinatorics.Universal.Energy
