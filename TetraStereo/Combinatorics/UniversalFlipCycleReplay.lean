import TetraStereo.Combinatorics.UniversalFlipCycleRuntime
import TetraStereo.Combinatorics.UniversalNoCover
import TetraStereo.Combinatorics.UniversalStereo

/-!
# The fourteen-carbon control, with the model boundary exposed

Use the existing ring14 coordinates in their original units. Only
the cyclic C–C distances are retained. One mirror reversal and one
deliberate collapse pass this model, while the latter already fails
the injectivity check in the full stereochemical language.
-/
namespace TetraStereo.Combinatorics.Universal.Flip.Cone.Replay
open UniversalStereo

def chain (i : Fin 14) : QVec :=
  let x := NoCover.ring14 i
  ![x.1,x.2.1,x.2.2]

def mirror (i : Fin 14) : QVec := -chain i

def folded (i : Fin 14) : QVec :=
  if i.val % 2 = 0 then ![0,0,0] else ![1,1,1]

def side : Fin 14 → ℚ := fun _ => 3

def replay (q : Fin 14 → QVec) := cycleM (n := 11) (List.finRange 14) side side chain q

theorem sign_change :
    (orientM (chain ∘ ![2,3,4,5])).out = -4 ∧
    (orientM (mirror ∘ ![2,3,4,5])).out = 4 := by
  decide +kernel

set_option maxHeartbeats 2500000 in
theorem accepted : (replay mirror).out = some true ∧ (replay folded).out = some true := by
  decide +kernel

theorem work (q : Fin 14 → QVec) : (replay q).steps = 451 := cycleM_work (n := 11) side side chain q

theorem paths :
    let S := polygon (n := 11) (fun _ => 3) (fun _ => 3)
    JoinedIn S (embed (n := 11) chain) (embed (n := 11) mirror) ∧
    JoinedIn S (embed (n := 11) chain) (embed (n := 11) folded) := by
  have good : Valid (n := 11) side side := by intro i; norm_num [side]
  have h (q) := (cycleM_correct (n := 11) (List.finRange 14) side side chain q
    List.mem_finRange good).mp
  simpa [side] using And.intro (h mirror accepted.1) (h folded accepted.2)

theorem collapsed : ¬ Realizes [] (embed (n := 11) folded) := by
  intro h
  have eq : embed (n := 11) folded 0 = embed (n := 11) folded 2 := rfl
  exact absurd (h.1 eq) (by decide)

set_option maxHeartbeats 2500000 in
theorem last_edge_and_invalid :
    let run := fun b => cycleM (n := 11) (List.finRange 14)
      (fun i => if i = 13 then b else 3) (fun i => if i = 13 then b else 3) chain mirror
    (run 2).out = some false ∧ (run 0).out = none := by
  decide +kernel

assert_kernel_only sign_change
assert_kernel_only accepted
assert_kernel_only work
assert_kernel_only paths
assert_kernel_only collapsed
assert_kernel_only last_edge_and_invalid
end TetraStereo.Combinatorics.Universal.Flip.Cone.Replay
