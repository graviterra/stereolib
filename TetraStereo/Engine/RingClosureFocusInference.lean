import TetraStereo.Engine.RingClosureOriginBisector

/-! Infer a common Rule 1b focus from partial observations on one fixed
occurrence tree. An inconsistent family contains an inconsistent pair. -/
namespace TetraStereo.Engine.RingClosureFocusInference
open RingClosureOriginBisector (Cut cut)

abbrev Address := List Nat

/-- An observed false comparison is encoded by complementing the cut. -/
def observed (c : Cut) (value : Bool) : Cut :=
  ⟨c.boundary, c.insideWins == value⟩

theorem observed_exact (c : Cut) (value : Bool) (f : Address) :
    (observed c value).wins f = true ↔ c.wins f = value := by
  cases c with
  | mk p b =>
    cases b <;> cases value <;> simp [observed,Cut.wins]

private def required (c : Cut) : Address :=
  if c.insideWins then c.boundary.getD [] else []

private def base : Cut := ⟨some [],true⟩

private def strongest : List Cut → Cut
  | [] => base
  | c :: cs =>
    let prior := strongest cs
    if (required prior).length ≤ (required c).length then c else prior

private theorem maximal {cs : List Cut} {c : Cut} (member : c ∈ cs) :
    (required c).length ≤ (required (strongest cs)).length := by
  induction cs with
  | nil => contradiction
  | cons a cs ih =>
    simp only [strongest]
    split
    · rename_i chosen
      rcases List.mem_cons.mp member with rfl | tail
      · exact Nat.le_refl _
      · exact (ih tail).trans chosen
    · rcases List.mem_cons.mp member with rfl | tail
      · omega
      · exact ih tail

private theorem strongest_mem (c : Cut) (cs : List Cut) : strongest (c :: cs) ∈ c :: cs := by
  induction cs generalizing c with
  | nil => simp [strongest,base,required]
  | cons a cs ih =>
    rw [strongest]
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih a)

private theorem required_prefix {c : Cut} {f : Address} (ok : c.wins f = true) :
    required c <+: f := by
  cases c with
  | mk p flag => cases flag <;> cases p <;> simp_all [Cut.wins,required]

private theorem shrink {c : Cut} {f p : Address} (ok : c.wins f = true)
    (shorter : p <+: f) (long : (required c).length ≤ p.length) : c.wins p = true := by
  cases c with
  | mk bound flag =>
    cases bound with
    | none => simpa [Cut.wins] using ok
    | some b =>
      cases flag with
      | true =>
        simp [Cut.wins] at ok ⊢
        exact List.prefix_of_prefix_length_le ok shorter (by simpa [required] using long)
      | false =>
        simp [Cut.wins] at ok ⊢
        exact fun h => ok (h.trans shorter)

def anchor (cs : List Cut) : Address := required (strongest cs)

def Fits (cs : List Cut) (f : Address) : Prop := ∀ c ∈ cs, c.wins f = true

theorem anchor_prefix {cs : List Cut} {f : Address} (ok : Fits cs f) : anchor cs <+: f := by
  cases cs with
  | nil => simp [anchor,strongest,required,base]
  | cons c cs => exact required_prefix (ok _ (strongest_mem c cs))

theorem anchor_exact (cs : List Cut) : Fits cs (anchor cs) ↔ ∃ f, Fits cs f := by
  constructor
  · exact fun h => ⟨_,h⟩
  · rintro ⟨f,ok⟩ c member
    exact shrink (ok c member) (anchor_prefix ok) (maximal member)

/-- On failure, identify two input observations that cannot be simultaneously
satisfied. A single impossible observation may fill both positions. -/
def diagnose (cs : List Cut) : Sum (Cut × Cut) Address :=
  let best := strongest cs
  let p := required best
  match cs.find? (fun c => !(c.wins p)) with
  | some bad => .inl (best,bad)
  | none => .inr p

theorem solution {cs p} (ok : diagnose cs = .inr p) :
    Fits cs p ∧ ∀ f, Fits cs f → p <+: f := by
  simp only [diagnose] at ok
  split at ok
  · contradiction
  · rename_i noneFound
    cases ok
    exact ⟨by simpa [Fits,List.find?_eq_none] using noneFound, fun _ => anchor_prefix⟩

theorem conflict {cs a b} (failed : diagnose cs = .inl (a,b)) :
    a ∈ cs ∧ b ∈ cs ∧ ¬ ∃ f, a.wins f = true ∧ b.wins f = true := by
  simp only [diagnose] at failed
  split at failed
  · rename_i bad hit
    cases failed
    have mem := List.mem_of_find?_eq_some hit
    have invalid := List.find?_some hit
    have chosen : strongest cs ∈ cs := by
      cases cs with
      | nil => contradiction
      | cons c cs => exact strongest_mem c cs
    refine ⟨chosen,mem,?_⟩
    rintro ⟨f,first,second⟩
    have yes := shrink second (required_prefix first) (maximal mem)
    simp [yes] at invalid
  · contradiction

theorem pairwise_iff (cs : List Cut) : (∃ f, Fits cs f) ↔
    ∀ a ∈ cs, ∀ b ∈ cs, ∃ f, a.wins f = true ∧ b.wins f = true := by
  constructor
  · rintro ⟨f,h⟩ a ha b hb
    exact ⟨f,h a ha,h b hb⟩
  · intro pairs
    cases outcome : diagnose cs with
    | inr p => exact ⟨p,(solution outcome).1⟩
    | inl pair =>
      obtain ⟨a,b⟩ := pair
      obtain ⟨ha,hb,disjoint⟩ := conflict outcome
      exact False.elim (disjoint (pairs a ha b hb))

end TetraStereo.Engine.RingClosureFocusInference
assert_kernel_only TetraStereo.Engine.RingClosureFocusInference.observed_exact
assert_kernel_only TetraStereo.Engine.RingClosureFocusInference.anchor_prefix
assert_kernel_only TetraStereo.Engine.RingClosureFocusInference.anchor_exact
assert_kernel_only TetraStereo.Engine.RingClosureFocusInference.solution
assert_kernel_only TetraStereo.Engine.RingClosureFocusInference.conflict
assert_kernel_only TetraStereo.Engine.RingClosureFocusInference.pairwise_iff
