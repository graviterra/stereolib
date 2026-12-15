import TetraStereo.Combinatorics.HexagonRuntimePlace
import TetraStereo.Combinatorics.HexagonRuntimeScreen

/-!
# Cost of the two decision procedures on a given traversal

The bare search checks each generated word in both senses, including
a separate readback scan over the traversal. The saturated search
performs one placement with a fresh third-arm test at each write.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Runtime
variable {I : Type}

def ringsM (t : Plan I) :=
  (emit t.links (fun l => unitOp l.dst)).localOp (t.first.src :: ·)

def ringCost (r : ℕ) := loop r 1 + 1

theorem ringsM_out (t : Plan I) : (ringsM t).out = t.rings := rfl

theorem ringsM_bound (t : Plan I) : (ringsM t).steps ≤ ringCost t.rings.length := by
  simp only [ringsM,Meter.localOp,emit,unitOp,cells_const,ringCost,Plan.rings,List.length_cons,
    List.length_map]
  gcongr
  omega

variable [Fintype I] [DecidableEq I] (G : I → I → Prop) [DecidableRel G]
  (t : Plan I) (hands : List (Hand I))

def checkM (rs : List (Ring I)) (w : Word I) :=
  (placeM t (lookupM w)).next fun q =>
    (forAll rs fun r => (lookupM w r).localOp (fun b => b == readBoat q r)).and
      (acceptsM G hands q)

def solveM :=
  (ringsM t).next fun rs =>
  (wordsM G rs).next fun ws =>
  forAny ws (checkM G t hands rs)

def solveCapM :=
  (placeM t (thirdM G)).next fun q => (acceptsM G hands q).and (capM G q)

theorem checkM_out (w : Word I) :
    (checkM G t hands t.rings w).out = acceptsWord G t hands (bits w) := by
  simp only [checkM,Meter.next,Meter.and,Meter.both,forAll,Meter.localOp,placeM_out,
    acceptsM_out,acceptsWord,bits]
  rfl

theorem solveM_out : (solveM G t hands).out = solve G t hands := by
  simp only [solveM,Meter.next,ringsM_out,forAny,checkM_out,solve,← wordsM_out,List.any_map,
    Function.comp_def]

theorem solveCapM_out : (solveCapM G t hands).out = solveCapped G t hands := by
  simp only [solveCapM,Meter.next,Meter.and,Meter.both,placeM_out,thirdM_out,acceptsM_out,
    capM_out,solveCapped]
  rfl

def checkCost (n h r : ℕ) :=
  placeCost n r (lookupCost r) + (loop r (lookupCost r+1) + acceptCost n h + 1) + 1

def bareWork (n h r W : ℕ) :=
  ringCost r + (wordCost n r W + loop W (checkCost n h r) + 1) + 1

def capWork (n h r : ℕ) :=
  placeCost n r (thirdCost n) + (acceptCost n h + contactCost n + 1) + 1

theorem checkM_steps {w : Word I} (h : w.length = t.rings.length) :
    (checkM G t hands t.rings w).steps =
      checkCost (Fintype.card I) hands.length t.rings.length := by
  simp only [checkM,Meter.next,placeM_cost (lookupM_steps w),acceptsM_steps,Meter.and,Meter.both,
    forAll,Meter.localOp,lookupM_steps,cells_const,h,checkCost]

theorem solveM_bound :
    (solveM G t hands).steps ≤
      bareWork (Fintype.card I) hands.length t.rings.length (2^free G t.rings) := by
  simp only [solveM,Meter.next,ringsM_out,bareWork]
  apply Nat.add_le_add_right
  apply Nat.add_le_add (ringsM_bound t)
  apply Nat.add_le_add_right
  apply Nat.add_le_add (wordsM_bound _ _ le_rfl)
  apply cells_le (wordsM_length G t.rings).le
  exact fun w hw => (checkM_steps G t hands (word_size _ _ w hw)).le

theorem solveCapM_steps :
    (solveCapM G t hands).steps = capWork (Fintype.card I) hands.length t.rings.length := by
  simp only [solveCapM,Meter.next,placeM_cost (thirdM_steps G),Meter.and,Meter.both,
    acceptsM_steps,capM_steps,capWork]

theorem bareWork_mono {n h r s W : ℕ} (he : r ≤ s) :
    bareWork n h r W ≤ bareWork n h s W := by
  unfold bareWork ringCost wordCost checkCost placeCost lookupCost
  gcongr

theorem capWork_mono {n h r s : ℕ} (he : r ≤ s) :
    capWork n h r ≤ capWork n h s := by
  unfold capWork placeCost
  gcongr

/-- All exponential dependence of the decision bound is linear in
the number of generated words. -/
theorem bareWork_affine (n h r W : ℕ) :
    bareWork n h r W = bareWork n h r 0 +
      W * (5*r + checkCost n h r + 1) := by
  unfold bareWork wordCost branchCost loop
  ring

assert_kernel_only checkM_out
assert_kernel_only checkM_steps
assert_kernel_only solveM_out
assert_kernel_only solveM_bound
assert_kernel_only bareWork_affine
assert_kernel_only solveCapM_out
assert_kernel_only solveCapM_steps

end TetraStereo.Combinatorics.HexagonCage.Runtime
