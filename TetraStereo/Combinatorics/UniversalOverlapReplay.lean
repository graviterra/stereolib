import TetraStereo.Combinatorics.UniversalOverlap
import TetraStereo.Combinatorics.UniversalReplay

/-!
# Run the general real solver on the shared-depth problem

These lists are the unrounded absolute depth differences, in 0.02 Å.
The one scalar is shared by every bridge. The tests run elimination,
including the negative case, without passing a candidate depth.
-/
namespace TetraStereo.Combinatorics.Universal.Overlap
open Replay

def path (xs : List ℚ) : Formula Unit :=
  .any xs fun n => .eq x (.rat n)

def a := path [0,256]
def b := path [0,260]
def c := path [2,256,260,518]
def abc := a.and (b.and c)

theorem abc_iff : abc.Sat ↔ close 129 1 0 0 0 := by
  have h (ρ : Unit → ℝ) : abc.Holds ρ ↔
      (ρ () = 0 ∨ ρ () = 256) ∧ (ρ () = 0 ∨ ρ () = 260) ∧
      (ρ () = 2 ∨ ρ () = 256 ∨ ρ () = 260 ∨ ρ () = 518) := by
    norm_num [abc,a,b,c,path,x]
  simp only [Formula.Sat,h]
  norm_num [close,A,B,C,abs_nonpos_iff,sub_eq_zero]
  constructor
  · rintro ⟨ρ,ha,hb,hc⟩
    refine ⟨ρ (),?_,ha,hb,hc⟩
    rcases ha with h₁|h₁ <;> rw [h₁]; norm_num
  · rintro ⟨d,_,h₁,h₂,h₃⟩
    exact ⟨fun _ => d,h₁,h₂,h₃⟩

theorem impossible : solve abc = false := by
  rw [solve,← Bool.not_eq_true,decideSat_iff _ _ (by simp),abc_iff,
    close_iff _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

#guard solve (a.and b)
#guard solve (a.and c)
#guard solve (b.and c)
#guard !solve abc

open HexagonCage.Runtime Work

def uncompressed (f : Formula Unit) : Meter Bool :=
  ((unitOp f).next (fun g => (rowsM () g true).next
    (foldM .bot Formula.or witnessM))).next (checkM (fun _ => 0))

theorem uncompressed_eq (f : Formula Unit) :
    (uncompressed f).out = solve f := by
  apply Bool.eq_iff_iff.mpr
  simp only [uncompressed,unitOp,Meter.next,rowsM_out,foldM_out,witnessM_out,checkM_out,
    solve,decideSat,project,eliminate]
  change (Formula.any _ witness).check _ = true ↔ _
  simp only [Formula.check_iff,Formula.holds_any,pivot_witness_iff]

#guard ((uncompressed abc).steps,(decideSatM [()] abc).steps) == (2119799, 13679)

assert_kernel_only impossible
assert_kernel_only uncompressed_eq
end TetraStereo.Combinatorics.Universal.Overlap
