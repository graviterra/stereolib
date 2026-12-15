import TetraStereo.Combinatorics.UniversalDiamondSearch

/-!
# The surviving fourteen-step words

Retain histories rather than just a Boolean and close the four boundary
comparisons. The enumeration is a superset of the geometric solutions.
The certificate checks both period seven and a single pattern up to
choice of initial edge and the names of the four directions.
-/
namespace TetraStereo.Combinatorics.Universal.Diamond

abbrev Letters := List (Fin 4)

inductive Trace (last : Letters) : ℕ → Grid → Bool → Letters → Prop where
  | done (s : Bool) : Trace last 0 (0,0,0) s last
  | step {m : ℕ} {x : Grid} {s : Bool} {h : Letters} {j : Fin 4}
      (ok : legal h j = true) (rest : Trace last m (advance x s j) (!s) (j::h)) :
      Trace last (m+1) x s h

def paths : ℕ → Grid → Bool → Letters → List Letters
  | 0,x,_,h => if x = (0,0,0) then [h] else []
  | m+1,x,s,h =>
    if Near x (m+1) then [0,1,2,3].flatMap fun j =>
      if legal h j then paths m (advance x s j) (!s) (j::h) else []
    else []

variable {m : ℕ} {x : Grid} {s : Bool} {h last : Letters}

theorem Trace.closes (t : Trace last m x s h) : Closes m x s h := by
  induction t with
  | done => exact .done ..
  | step ok _ ih => exact .step ok ih

theorem trace_iff : Trace last m x s h ↔ last ∈ paths m x s h := by
  constructor
  · intro t
    induction t with
    | done => simp [paths]
    | @step k p b l j ok rest ih =>
      have hu := (Trace.step ok rest).closes.near
      rw [paths,if_pos hu,List.mem_flatMap]
      exact ⟨j,by fin_cases j <;> decide,by rw [if_pos ok]; exact ih⟩
  induction m generalizing x s h with
  | zero =>
    rw [paths]
    split
    next e => subst x; intro ht; obtain rfl := List.mem_singleton.mp ht; exact .done _
    simp
  | succ m ih =>
    rw [paths]
    split
    · intro ht
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ht
      split at hj
      next ok => exact .step ok (ih hj)
      contradiction
    simp

def wrap (l : Letters) : Bool :=
  l[0]? != l[13]? && l[2]? != l[13]? && l[1]? != l[12]? && l[0]? != l[11]?


def seventh (l : Letters) : Bool :=
  (List.finRange 7).all fun j => l[j.val]? == l[j.val+7]?

def canonical : Letters → Bool
  | [a,b,c,d,e,f,g] =>
    a == c && b == d && e == g && a != b && a != e && a != f && b != e && b != f && e != f
  | _ => false

def pattern (l : Letters) : Bool :=
  let half := l.reverse.take 7
  (List.range 7).any fun j => canonical (half.drop j ++ half.take j)

def chunk (i j : Fin 4) : List Letters :=
  (paths 12 (advance (advance (0,0,0) false i) true j) false [j,i]).filter wrap

def Valid (i j : Fin 4) :=
  ((chunk i j).all fun l => seventh l && pattern l) = true ∧ (chunk i j).length = 14

instance (i j : Fin 4) : Decidable (Valid i j) := by unfold Valid; infer_instance

set_option maxHeartbeats 8000000
theorem part01 : Valid 0 1 := by decide +kernel
end TetraStereo.Combinatorics.Universal.Diamond
