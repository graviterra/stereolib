import TetraStereo.Combinatorics.UniversalOverlapReplay

/-!
# Replay all 256 assignments through the real decision procedure

True means E. Form the possible absolute signed sums of each path,
then eliminate a single shared real variable. Compare the results
against the three pairwise decisions and the predicted word law.
This is a computational regression check, separate from kernel proofs.
-/
namespace TetraStereo.Combinatorics.Universal.Overlap
open Replay

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => [false::w,true::w]

def options (magnitudes : List ℤ) : List Bool → List ℤ
  | w => (w.zip magnitudes).foldl (fun sums j =>
      if j.1 then sums.flatMap fun z => [z+j.2,z-j.2] else sums) [0]

def offsets (magnitudes : List ℤ) (w : List Bool) :=
  ((options magnitudes w).map fun z => (z.natAbs : ℚ)).eraseDups

def bridge (magnitudes : List ℤ) (w : List Bool) := path (offsets magnitudes w)

def permitted (w : List Bool) : Bool :=
  w[0]? == w[1]? && w[2]? == w[3]? && w[7]? == some false &&
    (((w.drop 4).take 3).count true % 2 == 0)

def test (w : List Bool) : Bool × Bool :=
  let p := bridge [128,128] w
  let q := bridge [130,130] (w.drop 2)
  let r := bridge [129,129,129,131] (w.drop 4)
  (solve (p.and (q.and r)),solve (p.and q) && solve (p.and r) && solve (q.and r))

def census :=
  let results := (words 8).map fun w => (w,test w)
  let global := results.filter fun z => z.2.1
  let pairwise := results.filter fun z => z.2.2
  (results.length,global.length,pairwise.length,
    results.all (fun z => z.2.1 == permitted z.1 &&
      z.2.2 == (permitted z.1 || z.1 == List.replicate 8 true)))

#guard census == (256,16,17,true)

end TetraStereo.Combinatorics.Universal.Overlap
