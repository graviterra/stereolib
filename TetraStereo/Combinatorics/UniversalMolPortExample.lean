import TetraStereo.Combinatorics.UniversalMolPortWitness
import TetraStereo.Combinatorics.UniversalMolPortDoubling

/-!
# End-to-end search on a blocked arrow

Moving from false to true can be reversed. This partial move and
a completely missing move have no one-step returns in either direction.
The distinguishing observation leaves the start and immediately
retraces the only available arrow. Switching the two endpoints of
the original move instead gives an isomorphic system.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port


variable {A I : Type} [Fintype I] [DecidableEq I]

theorem compare_five (letters : List (A × Bool)) (sites : List I) (p q : System A I)
    (full : ∀ a, a ∈ letters) (allSites : ∀ i, i ∈ sites) (nd : sites.Nodup)
    (n : Fintype.card I ≤ 8597) :
    witness letters sites 5 p q = none ↔
      ∃ u : Equiv.Perm I, ∀ a i, (p.step a i).map u = q.step a (u i) :=
  witness_none letters sites p q 5 full allSites nd (five_sufficient n)

namespace Example

def arrow (flipped : Bool) : System Unit Bool where
  step a i := if i == (a.2 ^^ flipped) then some (!i) else none
  back := by
    rintro ⟨⟨⟩,b⟩ i j
    cases flipped <;> cases b <;> cases i <;> cases j <;> decide

def absent : System Unit Bool where
  step _ _ := none
  back := by intros; simp

def letters : List (Unit × Bool) := [((),false),((),true)]
def sites := [false,true]

theorem no_single_step : ∀ b : Bool,
    count sites (arrow false) [[((),b)]] = 0 ∧ count sites absent [[((),b)]] = 0 := by
  decide +kernel

theorem round_trip :
    count sites (arrow false) [letters] = 1 ∧ count sites absent [letters] = 0 := by
  decide +kernel

theorem size : (schedule letters 2 1).length = 256 := by
  rw [schedule_length]
  decide +kernel

set_option maxRecDepth 4000 in
theorem distinguish : witness letters sites 1 (arrow false) absent = some [letters] := by
  decide +kernel

set_option maxRecDepth 4000 in
theorem relabel : witness letters sites 1 (arrow false) (arrow true) = none := by
  decide +kernel

assert_kernel_only no_single_step
assert_kernel_only round_trip
assert_kernel_only size
assert_kernel_only distinguish
assert_kernel_only relabel
end Example

assert_kernel_only compare_five
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port

