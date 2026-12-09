import Init

namespace CyclicDirectionalSmiles

/-- One double bond followed by one ring single bond, read in traversal order. -/
structure Site where
  cis : Bool
  leftH : Bool
  rightH : Bool

def advance : List Site → Bool → Bool
  | [], s => s
  | x :: xs, s => advance xs (xor s x.cis)

def available (xs : List Site) : Prop :=
  ∃ x ∈ xs, x.leftH = true ∧ x.rightH = true

/-- Effective slash directions at the two boundaries of the segment.
A marked ring link shares one sign. An omitted link needs two explicit
hydrogen references and permits independent signs on its two sides. -/
inductive Write : List Site → Bool → Bool → Nat → Prop where
  | nil (s) : Write [] s s 0
  | shared {xs s t cost} (x) : Write xs (xor s x.cis) t cost →
      Write (x :: xs) s t cost
  | omitted {xs s t u cost} (x) : x.leftH = true → x.rightH = true →
      Write xs u t cost → Write (x :: xs) s t (cost + 2)

theorem sharedPath (xs) (s) : Write xs s (advance xs s) 0 := by
  induction xs generalizing s with
  | nil => exact .nil s
  | cons x xs ih => exact .shared x (ih _)

theorem zero (h : Write xs s t 0) : t = advance xs s := by
  generalize e : 0 = n at h
  induction h with
  | nil => rfl
  | shared x _ ih => exact ih e
  | omitted => contradiction

theorem oneImpossible (h : Write xs s t 1) : False := by
  generalize e : 1 = n at h
  induction h with
  | nil => contradiction
  | shared x _ ih => exact ih e
  | omitted => omega

theorem noCut (h : Write xs s t n) (none : ¬available xs) : t = advance xs s := by
  induction h with
  | nil => rfl
  | shared x _ ih => exact ih (fun ⟨y, hy, a, b⟩ => none ⟨y, List.mem_cons_of_mem _ hy, a, b⟩)
  | omitted x a b _ _ => exact False.elim (none ⟨x, List.mem_cons_self, a, b⟩)

private theorem advance_not (xs) (s) : advance xs (!s) = !(advance xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [advance]
    rw [show xor (!s) x.cis = !(xor s x.cis) by cases s <;> cases x.cis <;> rfl, ih]

theorem cutPath (h : available xs) (s t : Bool) : Write xs s t 2 := by
  induction xs generalizing s with
  | nil => simp [available] at h
  | cons x xs ih =>
    obtain ⟨y, hy, a, b⟩ := h
    rcases List.mem_cons.mp hy with eq | mem
    · subst y
      by_cases e : t = advance xs false
      · rw [e]; exact .omitted x a b (sharedPath xs false)
      · have e' : t = advance xs true := by
          have hn := advance_not xs false
          cases t <;> cases hx : advance xs false <;> simp_all
        rw [e']; exact .omitted x a b (sharedPath xs true)
    · exact .shared x (ih ⟨y, mem, a, b⟩ _)

def oddCis : List Site → Bool
  | [] => false
  | x :: xs => xor x.cis (oddCis xs)

private theorem advance_eq (xs : List Site) (s : Bool) : advance xs s = xor s (oddCis xs) := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons x xs ih =>
    simp only [advance, oddCis, ih]
    cases s <;> cases x.cis <;> cases oddCis xs <;> rfl

/-- For any initial slash, closure with no explicit hydrogen is equivalent to even cis parity. -/
theorem noHydrogens (xs) (s : Bool) : Write xs s s 0 ↔ oddCis xs = false := by
  constructor
  · intro h
    have hz := zero h
    rw [advance_eq] at hz
    have cancel : ∀ a b : Bool, a = xor a b → b = false := by decide
    exact cancel _ _ hz
  · intro even
    have e : advance xs s = s := by rw [advance_eq, even]; cases s <;> rfl
    simpa only [e] using sharedPath xs s

/-- At odd parity, an admissible cut is necessary at any cost and sufficient at cost two. -/
theorem oddClassification (odd : oddCis xs = true) (s : Bool) :
    ((∃ n, Write xs s s n) ↔ available xs) ∧
    (available xs → Write xs s s 2) ∧ ¬Write xs s s 0 ∧ ¬Write xs s s 1 := by
  have nz : ¬Write xs s s 0 := by
    intro h
    have even := (noHydrogens xs s).mp h
    simp [odd] at even
  refine ⟨⟨?_, fun h => ⟨2, cutPath h s s⟩⟩, fun h => cutPath h s s, nz, oneImpossible⟩
  intro ⟨n, h⟩
  apply Classical.byContradiction
  intro none
  have e := noCut h none
  have hz := sharedPath xs s
  rw [← e] at hz
  exact nz hz

end CyclicDirectionalSmiles
