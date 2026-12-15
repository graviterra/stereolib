import TetraStereo.Combinatorics.UniversalHingeBand
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Exact endpoint elimination on two-terminal series-parallel expressions

At a parallel join both subnetworks must accept the very same span.
At a series join an internal vertex must reach both endpoints. The
positive lengths must form a strict triangle, but strictness on the
given witness can be dropped whenever one side has no direct bond.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge

inductive Net where
  | leaf (w : Window)
  | parallel (P Q : Net)
  | series (P Q : Net)
  deriving Repr

namespace Net
open HexagonCage.Runtime

def Fits : Net → ℝ → Prop
  | .leaf w,d => w.Holds d
  | .parallel P Q,d => P.Fits d ∧ Q.Fits d
  | .series P Q,d => ∃ r s : ℝ, P.Fits r ∧ Q.Fits s ∧
      r < s+d ∧ s < r+d ∧ d < r+s

def direct : Net → Bool
  | .leaf _ => true
  | .parallel P Q => P.direct || Q.direct
  | .series .. => false

private def keep (w : Window) : Option Window := if w.valid then some w else none

private def combine (op : Window → Window → Window) : Option Window → Option Window → Option Window
  | some u,some v => some (op u v)
  | _,_ => none

def solve : Net → Option Window
  | .leaf w => keep w
  | .parallel P Q => (combine Window.meet P.solve Q.solve).bind keep
  | .series P Q => (combine Window.series P.solve Q.solve).bind keep

private theorem keep_iff {u w : Window} : keep u = some w ↔ u = w ∧ u.valid = true := by
  unfold keep
  split <;> simp_all

private theorem combine_iff {op : Window → Window → Window} {p q : Option Window} {w : Window} :
    (combine op p q).bind keep = some w ↔
    ∃ u v, p = some u ∧ q = some v ∧ op u v = w ∧ w.valid = true := by
  cases p <;> cases q <;> simp [combine,keep_iff]
  exact congrArg Window.valid

variable {N P Q : Net} {r s d : ℝ} {w : Window}

theorem solve_valid (e : N.solve = some w) : w.valid = true := by
  cases N with
  | leaf u =>
    rw [solve,keep_iff] at e
    exact e.1 ▸ e.2
  | parallel P Q | series P Q =>
    rw [solve,combine_iff] at e
    obtain ⟨_,_,_,_,_,h⟩ := e
    exact h

theorem solve_iff (N : Net) (d : ℝ) :
    (∃ w, N.solve = some w ∧ w.Holds d) ↔ N.Fits d := by
  induction N generalizing d with
  | leaf w =>
    rw [Fits,solve]
    refine ⟨?_,fun h => ⟨w,keep_iff.mpr ⟨rfl,h.valid⟩,h⟩⟩
    rintro ⟨u,e,h⟩
    rwa [(keep_iff.mp e).1]
  | parallel P Q hp hq =>
    rw [Fits,solve]
    constructor
    · rintro ⟨w,e,h⟩
      obtain ⟨u,v,eu,ev,rfl,_⟩ := combine_iff.mp e
      obtain ⟨a,b⟩ := Window.meet_iff.mp h
      exact ⟨(hp _).mp ⟨u,eu,a⟩,(hq _).mp ⟨v,ev,b⟩⟩
    rintro ⟨a,b⟩
    obtain ⟨u,eu,hu⟩ := (hp _).mpr a
    obtain ⟨v,ev,hv⟩ := (hq _).mpr b
    have h := Window.meet_iff.mpr ⟨hu,hv⟩
    exact ⟨_,combine_iff.mpr ⟨u,v,eu,ev,rfl,h.valid⟩,h⟩
  | series P Q hp hq =>
    rw [Fits,solve]
    constructor
    · rintro ⟨w,e,h⟩
      obtain ⟨u,v,eu,ev,rfl,_⟩ := combine_iff.mp e
      obtain ⟨r,s,hr,hs,f⟩ := (Window.series_iff (solve_valid eu) (solve_valid ev)).mp h
      exact ⟨r,s,(hp _).mp ⟨u,eu,hr⟩,(hq _).mp ⟨v,ev,hs⟩,f⟩
    rintro ⟨r,s,hr,hs,a,b,c⟩
    obtain ⟨u,eu,hu⟩ := (hp _).mpr hr
    obtain ⟨v,ev,hv⟩ := (hq _).mpr hs
    have h := Window.series_of_strict hu hv a b c
    exact ⟨_,combine_iff.mpr ⟨u,v,eu,ev,rfl,h.valid⟩,h⟩

theorem fits_pos (h : N.Fits d) : 0 < d := by
  obtain ⟨_,_,g⟩ := (solve_iff _ _).mpr h
  exact g.1

theorem accept_iff (N : Net) : N.solve.isSome = true ↔ ∃ d, N.Fits d := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨d,h⟩ := Window.valid_iff.mp (solve_valid hw)
    exact ⟨d,(solve_iff _ _).mp ⟨w,hw,h⟩⟩
  rintro ⟨d,h⟩
  obtain ⟨w,hw,_⟩ := (solve_iff _ _).mpr h
  exact ⟨w,hw⟩

theorem solve_open (e : N.solve = some w) (g : N.direct = false) :
    w.openLo = true ∧ w.openHi = true := by
  induction N generalizing w with
  | leaf w => simp [direct] at g
  | series P Q =>
    rw [solve,combine_iff] at e
    obtain ⟨_,_,_,_,rfl,_⟩ := e
    exact ⟨rfl,rfl⟩
  | parallel P Q hp hq =>
    rw [solve,combine_iff] at e
    obtain ⟨u,v,eu,ev,rfl,_⟩ := e
    simp only [direct,Bool.or_eq_false_iff] at g
    obtain ⟨a,b⟩ := hp eu g.1
    obtain ⟨c,d⟩ := hq ev g.2
    simp [Window.meet,a,b,c,d]

theorem loose_to_fits (hP : P.Fits r) (hQ : Q.Fits s) (hd : 0 < d)
    (h₁ : r ≤ s+d) (h₂ : s ≤ r+d) (h₃ : d ≤ r+s)
    (op : P.direct = false ∨ Q.direct = false) : (P.series Q).Fits d := by
  obtain ⟨u,eu,hu⟩ := (solve_iff _ _).mpr hP
  obtain ⟨v,ev,hv⟩ := (solve_iff _ _).mpr hQ
  have h := Window.series_of_weak hu hv hd h₁ h₂ h₃ (op.imp (solve_open eu) (solve_open ev))
  exact (solve_iff _ _).mp ⟨_,by rw [solve]; exact combine_iff.mpr ⟨u,v,eu,ev,rfl,h.valid⟩,h⟩

theorem series_intro (hP : P.Fits r) (hQ : Q.Fits s) (hd : 0 < d)
    (h₁ : r ≤ s+d) (h₂ : s ≤ r+d) (h₃ : d ≤ r+s)
    (bent : P.direct = true → Q.direct = true → r < s+d ∧ s < r+d ∧ d < r+s) :
    (P.series Q).Fits d := by
  by_cases hp : P.direct = false
  · exact loose_to_fits hP hQ hd h₁ h₂ h₃ (Or.inl hp)
  by_cases hq : Q.direct = false
  · exact loose_to_fits hP hQ hd h₁ h₂ h₃ (Or.inr hq)
  rw [Fits]
  exact ⟨r,s,hP,hQ,bent (by simpa using hp) (by simpa using hq)⟩

assert_kernel_only solve_valid
assert_kernel_only solve_iff
assert_kernel_only fits_pos
assert_kernel_only accept_iff
assert_kernel_only solve_open
assert_kernel_only loose_to_fits
assert_kernel_only series_intro

/-- Eager fixed-arity arithmetic RAM. Each leaf reads one window and
checks its validity. Internal nodes combine both answers (including
empty children) and check the output window. No geometry is searched. -/
def solveM : Net → Meter (Option Window)
  | .leaf w => (unitOp w).localOp keep
  | .parallel P Q =>
    ((solveM P).both (solveM Q) (combine Window.meet)).localOp (·.bind keep)
  | .series P Q =>
    ((solveM P).both (solveM Q) (combine Window.series)).localOp (·.bind keep)

def leaves : Net → ℕ
  | .leaf _ => 1
  | .parallel P Q | .series P Q => P.leaves + Q.leaves

def acceptM (N : Net) := N.solveM.localOp Option.isSome

theorem solveM_out (N : Net) : N.solveM.out = N.solve := by
  induction N <;> simp_all only [solveM,Meter.both,Meter.localOp,unitOp,solve]

theorem solveM_steps (N : Net) : N.solveM.steps + 2 = 4 * N.leaves := by
  induction N <;> simp only [solveM,Meter.both,Meter.localOp,unitOp,leaves] <;> omega

theorem acceptM_iff (N : Net) : N.acceptM.out = true ↔ ∃ d, N.Fits d := by
  rw [acceptM,Meter.localOp,solveM_out,accept_iff]

theorem acceptM_steps (N : Net) : N.acceptM.steps + 1 = 4 * N.leaves := by
  exact solveM_steps N

assert_kernel_only solveM_out
assert_kernel_only solveM_steps
assert_kernel_only acceptM_iff
assert_kernel_only acceptM_steps

-- A triangle cannot be closed by three collinear bonds.
#guard !(parallel (series (leaf (.exactly 1)) (leaf (.exactly 2))) (leaf (.exactly 3))).acceptM.out
-- Parallel paths are tested at the same span.
#guard (parallel (series (leaf (.exactly 1)) (leaf (.exactly 2))) (leaf (.exactly 2))).acceptM.out
#guard !(series (leaf (.closed 2 1)) (leaf (.exactly 3))).acceptM.out

end Net
end TetraStereo.Combinatorics.Universal.Hinge
