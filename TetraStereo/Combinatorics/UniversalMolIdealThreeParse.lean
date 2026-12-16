import TetraStereo.Combinatorics.UniversalMolIdealThree
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Reading the three cyclic runs in one pass

An E increments the active counter. A Z rotates the three counters.
After the third rotation the active counter is the first one again,
so leading and trailing E sites are counted together across the seam.
The parse is total. Its geometric interpretation requires exactly three Z sites.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
open HexagonCage.Runtime

def step (p : ℕ × ℕ × ℕ) : Geometry → ℕ × ℕ × ℕ
  | .E => (p.1+1,p.2)
  | .Z => (p.2.1,p.2.2,p.1)

def parse (gs : List Geometry) : ℕ × ℕ × ℕ := gs.foldl step (0,0,0)

private theorem prefix_run (n : ℕ) (p : ℕ × ℕ × ℕ) :
    (List.replicate n Geometry.E).foldl step p = (p.1+n,p.2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons,ih]
    simp [step,Nat.add_assoc,Nat.add_comm 1]

theorem parse_word_append (i j k l : ℕ) :
    parse (word i j k ++ List.replicate l .E) = (i+l,j,k) := by
  simp [parse,word,List.foldl_append,prefix_run,step]

theorem parse_word (i j k : ℕ) : parse (word i j k) = (i,j,k) := by
  simpa using parse_word_append i j k 0

private theorem splitZ (gs : List Geometry) (n : ℕ) (h : gs.count .Z = n + 1) :
    ∃ i t, gs = List.replicate i .E ++ .Z :: t ∧ t.count .Z = n := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    cases g with
    | Z => exact ⟨0,gs,rfl,by simpa using h⟩
    | E =>
      obtain ⟨i,t,rfl,c⟩ := ih (by simpa using h)
      exact ⟨i+1,t,by rw [List.replicate_succ,List.cons_append],c⟩

private theorem noZ (gs : List Geometry) (h : gs.count .Z = 0) :
    ∃ i, gs = List.replicate i .E := by
  induction gs with
  | nil => exact ⟨0,rfl⟩
  | cons g gs ih =>
    cases g with
    | Z => simp at h
    | E =>
      obtain ⟨i,rfl⟩ := ih (by simpa using h)
      exact ⟨i+1,by rw [List.replicate_succ]⟩

theorem parse_rotation (gs : List Geometry) (hg : gs.count .Z = 3) :
    ∃ a b, gs = a ++ b ∧ word (parse gs).1 (parse gs).2.1 (parse gs).2.2 = b ++ a := by
  obtain ⟨i,t,rfl,ht⟩ := splitZ gs 2 hg
  obtain ⟨j,u,rfl,hu⟩ := splitZ t 1 ht
  obtain ⟨k,v,rfl,hv⟩ := splitZ u 0 hu
  obtain ⟨l,rfl⟩ := noZ v hv
  refine ⟨word i j k,List.replicate l .E,by simp [word],?_⟩
  have e := parse_word_append i j k l
  simp only [word,List.append_assoc,List.cons_append,List.nil_append] at e
  rw [e]
  simp only [word,Nat.add_comm i l,List.replicate_add,List.append_assoc]

theorem parse_iff (s d : ℝ) (gs : List Geometry) (hg : gs.count .Z = 3) :
    Closes s d gs ↔ Closes s d (word (parse gs).1 (parse gs).2.1 (parse gs).2.2) := by
  obtain ⟨a,b,e,f⟩ := parse_rotation gs hg
  rw [f,e]
  exact cut s d a b

/-- A fused metered evaluator returns both the precondition statistic and the parse. -/
def scanM (n : ℕ) (p : ℕ × ℕ × ℕ) : List Geometry → Meter (ℕ × ℕ × ℕ × ℕ)
  | [] => unitOp (n,p)
  | g::gs =>
    (unitOp (if g = .Z then n+1 else n,step p g)).next fun q => scanM q.1 q.2 gs

def parseM := scanM 0 (0,0,0)

private theorem scanM_spec (gs : List Geometry) (n : ℕ) (p : ℕ × ℕ × ℕ) :
    (scanM n p gs).out = (n + gs.count .Z,gs.foldl step p) ∧
      (scanM n p gs).steps = 2 * gs.length + 1 := by
  induction gs generalizing p n with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    obtain ⟨a,b⟩ := ih (if g = .Z then n+1 else n) (step p g)
    simp only [scanM,unitOp,Meter.next,a,b,List.foldl_cons,List.length_cons,Prod.mk.injEq,
      and_true]
    cases g <;> simp <;> omega

/-- One fixed-size update and one traversal step per symbol, plus the empty test.
The output includes the number of Z sites, so no recounting is needed. -/
theorem parseM_spec (gs : List Geometry) :
    (parseM gs).out = (gs.count .Z,parse gs) ∧ (parseM gs).steps = 2 * gs.length + 1 := by
  simpa only [parseM,parse,Nat.zero_add] using scanM_spec gs 0 (0,0,0)

assert_kernel_only parse_word_append
assert_kernel_only parse_word
assert_kernel_only parse_rotation
assert_kernel_only parse_iff
assert_kernel_only parseM_spec
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
