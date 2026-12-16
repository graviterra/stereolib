import TetraStereo.Combinatorics.UniversalMolPortBasic
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Executable common-return counts and their arithmetic RAM cost

The input supplies the site enumeration and a constant-cost transition
lookup. A site label, letter, option, list reference or counter fits one
word. Each letter costs one lookup and one control step. After failure
the same charge covers propagation of the failed state. The eager meter
also charges all tests following a failed word. Building or validating
the input tables and counter bit costs are outside this model.

Each word additionally pays for the empty suffix, the comparison to the
starting site and a list step. Each site pays for the empty test list,
the Boolean conversion, an addition and a site-list step. The final empty
site list costs one step.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
open HexagonCage.Runtime

variable {A I : Type}

/-- Carry failure explicitly so a later prefix cannot restart a path. -/
private def walkM (p : System A I) : Word A → Option I → Meter (Option I)
  | [],i => unitOp i
  | a::w,i => (unitOp (i.bind (p.step a))).next (walkM p w)

private theorem walkM_out (p : System A I) (w : Word A) (i : Option I) :
    (walkM p w i).out = i.bind (run p w) := by
  induction w generalizing i with
  | nil => cases i <;> rfl
  | cons a w ih =>
    rw [walkM,Meter.next,unitOp]
    cases i <;> exact ih _

private theorem walkM_steps (p : System A I) (w : Word A) (i : Option I) :
    (walkM p w i).steps = 2 * w.length + 1 := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    simp only [walkM,Meter.next,unitOp,ih,List.length_cons]
    omega

variable [DecidableEq I]

def accepts (p : System A I) (ws : List (Word A)) (i : I) : Bool :=
  ws.all fun w => decide (run p w i = some i)

theorem accepts_iff (p : System A I) (ws : List (Word A)) (i : I) :
    accepts p ws i = true ↔ ∀ w ∈ ws, run p w i = some i := by
  simp only [accepts,List.all_eq_true,decide_eq_true_eq]

def count (sites : List I) (p : System A I) (ws : List (Word A)) : ℕ :=
  sites.countP (accepts p ws)

/-- The enumeration contains each common returner exactly once. -/
theorem count_eq [Fintype I] (sites : List I) (p : System A I) (ws : List (Word A))
    (full : ∀ i, i ∈ sites) (nd : sites.Nodup) : count sites p ws = trace p ws := by
  rw [count,List.countP_eq_length_filter,← List.toFinset_card_of_nodup (nd.filter _)]
  unfold trace Joint.hits
  congr 1
  ext i
  simp [full,accepts]

private def acceptsM (p : System A I) (ws : List (Word A)) (i : I) : Meter Bool :=
  forAll ws fun w => (walkM p w (some i)).localOp fun j => decide (j = some i)

private theorem acceptsM_out (p : System A I) (ws : List (Word A)) (i : I) :
    (acceptsM p ws i).out = accepts p ws i := by
  simp only [acceptsM,forAll,Meter.localOp,walkM_out,Option.bind_some,accepts]

private theorem acceptsM_steps (p : System A I) (ws : List (Word A)) (i : I) :
    (acceptsM p ws i).steps = 2 * (ws.map List.length).sum + 3 * ws.length + 1 := by
  simp only [acceptsM,forAll,Meter.localOp,walkM_steps,cells]
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

def countM : List I → System A I → List (Word A) → Meter ℕ
  | [],_,_ => unitOp 0
  | i::is,p,ws => (countM is p ws).next fun n =>
      ((acceptsM p ws i).localOp fun b => if b then 1 else 0).localOp (n + ·)

theorem countM_out (sites : List I) (p : System A I) (ws : List (Word A)) :
    (countM sites p ws).out = count sites p ws := by
  induction sites with
  | nil => rfl
  | cons i is ih =>
    simp only [countM,Meter.next,Meter.localOp,ih,acceptsM_out,count,List.countP_cons]

theorem countM_steps (sites : List I) (p : System A I) (ws : List (Word A)) :
    (countM sites p ws).steps =
      1 + sites.length * (2 * (ws.map List.length).sum + 3 * ws.length + 4) := by
  induction sites with
  | nil => simp [countM,unitOp]
  | cons i is ih =>
    simp only [countM,Meter.next,Meter.localOp,ih,acceptsM_steps,List.length_cons,Nat.succ_mul]
    omega

/-- A uniform budget when both arity and individual path length are bounded. -/
theorem countM_bounded (sites : List I) (p : System A I) (ws : List (Word A))
    {k m : ℕ} (arity : ws.length ≤ k) (lengths : ∀ w ∈ ws, w.length ≤ m) :
    (countM sites p ws).steps ≤ 1 + sites.length * (2 * (k * m) + 3 * k + 4) := by
  have total : (ws.map List.length).sum ≤ ws.length * m := by
    clear arity
    induction ws with
    | nil => simp
    | cons w ws ih =>
      have a := lengths w (by simp)
      have b := ih (fun v hv => lengths v (List.mem_cons_of_mem _ hv))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have le := total.trans (Nat.mul_le_mul_right m arity)
  rw [countM_steps]
  gcongr

assert_kernel_only accepts_iff
assert_kernel_only count_eq
assert_kernel_only countM_out
assert_kernel_only countM_steps
assert_kernel_only countM_bounded

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port
