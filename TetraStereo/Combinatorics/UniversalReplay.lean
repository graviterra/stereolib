import TetraStereo.Combinatorics.UniversalDecide

/-!
# Executable regression checks on the real decision procedure

The checks below run the program. Its correctness for *every* input
is separately checked in UniversalDecide, without native_decide.
-/
namespace TetraStereo.Combinatorics.Universal.Replay

def x : Expr Unit := .var ()
def solve (f : Formula Unit) : Bool := decideSat [()] f

#guard solve (.eq (x*x) 2)
#guard !solve (.eq (x*x + 1) 0)
#guard solve (.and (.eq (x*x) 2) (.lt 0 x))
#guard !solve (.and (.eq (x*x) 2) (.lt 2 x))
#guard solve (.eq ((x-2)*(x-2)) 0)
#guard solve (.lt (x*x) 2)
#guard !solve (.not (.le 0 (x*x)))
#guard solve (.and (.eq (x-x) 0) (.lt 0 x))
#guard !solve (.lt (x-x) 0)
#guard solve (.eq (0*x) 0)
#guard !solve (.eq (0*x) 1)

end TetraStereo.Combinatorics.Universal.Replay
