import TetraStereo.Combinatorics.UniversalOrbitGeometrySignMatrix
import Mathlib.Data.Set.Card

/-!
# A signed obstruction with a finite list of predecessors

The signed graph has two vertices per component. After each round,
the table stores a reversed predecessor list for every reached vertex.
Existing lists survive. A new entry prepends one vertex to an existing
list. Two rounds per component suffice by finite stabilization.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
open UniversalStereo.Gauge Relation Set
variable {n : ℕ}

abbrev Node (n : ℕ) := Lit (Fin n)
abbrev Arcs (n : ℕ) := Node n → Node n → Bool
abbrev Paths (n : ℕ) := Vector (Option (List (Node n))) (2*n)

def state (t : Paths n) (u : Node n) := t[(slot u).val]

def tab (f : Node n → Option (List (Node n))) : Paths n := Vector.ofFn fun i => f (literal i)

@[simp] theorem state_tab (f : Node n → Option (List (Node n))) (u : Node n) :
    state (tab f) u = f u := by simp [state,tab]

def arrive (a : Arcs n) (t : Paths n) (v : Node n) : Option (List (Node n)) :=
  match state t v with
  | some l => some l
  | none =>
    let prev := (literals n).find? (fun u => (state t u).isSome && a u v)
    prev.bind fun u => (state t u).map (u :: ·)

def layers (a : Arcs n) (s : Node n) : ℕ → Paths n
  | 0 => tab fun v => if s = v then some [] else none
  | k+1 => tab (arrive a (layers a s k))

inductive Trace (a : Arcs n) (s : Node n) : Node n → List (Node n) → Prop
  | seed : Trace a s s []
  | step {u v l} (p : Trace a s u l) (e : a u v = true) : Trace a s v (u::l)

variable {a : Arcs n} {s u v : Node n} {l : List (Node n)} {k : ℕ}

theorem Trace.path (p : Trace a s v l) : ReflTransGen (fun i j => a i j = true) s v := by
  induction p with
  | seed => exact .refl
  | step _ e h => exact .tail h e

theorem arrive_spec {t : Paths n} (h : arrive a t v = some l) :
    state t v = some l ∨ ∃ u p, state t u = some p ∧ a u v = true ∧ l = u::p := by
  rw [arrive] at h
  cases e : state t v with
  | some p =>
    rw [e] at h
    exact .inl h
  | none =>
    rw [e] at h
    obtain ⟨i,hit,ok⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp ok
    have both := List.find?_some hit
    rw [Bool.and_eq_true] at both
    exact .inr ⟨i,p,hp,both.2,rfl⟩

theorem trace_sound (h : state (layers a s k) v = some l) :
    Trace a s v l ∧ l.length ≤ k := by
  induction k generalizing v l with
  | zero =>
    rw [layers,state_tab] at h
    split at h
    · rename_i e
      subst v
      cases h
      exact ⟨.seed,le_rfl⟩
    contradiction
  | succ k ih =>
    rw [layers,state_tab] at h
    rcases arrive_spec h with e|⟨u,p,e,r,rfl⟩
    · exact ⟨(ih e).1,(ih e).2.trans (Nat.le_succ k)⟩
    exact ⟨.step (ih e).1 r,Nat.succ_le_succ (ih e).2⟩

def seen (a : Arcs n) (s : Node n) (k : ℕ) := {u | (state (layers a s k) u).isSome = true}

theorem seen_step (a : Arcs n) (s : Node n) (k : ℕ) (v : Node n) :
    v ∈ seen a s (k+1) ↔ v ∈ seen a s k ∨ ∃ u ∈ seen a s k, a u v = true := by
  simp only [seen,mem_setOf,layers,state_tab]
  constructor
  · intro h
    obtain ⟨l,e⟩ := Option.isSome_iff_exists.mp h
    rcases arrive_spec e with r|⟨u,p,r,b,_⟩
    · exact .inl (Option.isSome_iff_exists.mpr ⟨l,r⟩)
    exact .inr ⟨u,Option.isSome_iff_exists.mpr ⟨p,r⟩,b⟩
  intro h
  rw [arrive]
  cases e : state (layers a s k) v with
  | some => rfl
  | none =>
    have hit : ∃ u, (literals n).find? (fun i => (state (layers a s k) i).isSome && a i v) =
        some u := by
      apply Option.isSome_iff_exists.mp
      apply Option.isSome_iff_ne_none.mpr
      intro absent
      obtain ⟨u,hu,b⟩ := h.resolve_left (by simp [e])
      exact List.find?_eq_none.mp absent u (covers u) (by simp [hu,b])
    obtain ⟨u,hf⟩ := hit
    have hs := List.find?_some hf
    rw [Bool.and_eq_true] at hs
    simp [hf,hs.1]

theorem seen_mono (a : Arcs n) (s : Node n) (k : ℕ) :
    seen a s k ⊆ seen a s (k+1) := fun v hv => (seen_step a s k v).mpr (.inl hv)

theorem stabilized (a : Arcs n) (s : Node n) : seen a s (2*n) = seen a s (2*n+1) := by
  have grows (j : ℕ) : seen a s j = seen a s (j+1) ∨ j < (seen a s (j+1)).ncard := by
    induction j with
    | zero =>
      rcases (seen_mono a s 0).eq_or_ssubset with h|h
      · exact .inl h
      exact .inr (lt_of_le_of_lt (Nat.zero_le _) (ncard_lt_ncard h (toFinite _)))
    | succ j ih =>
      rcases ih with h|h
      · left
        ext v
        rw [seen_step a s (j+1),← h,← seen_step]
        rw [h]
      rcases (seen_mono a s (j+1)).eq_or_ssubset with e|e
      · exact .inl e
      exact .inr (lt_of_le_of_lt h (ncard_lt_ncard e (toFinite _)))
  apply (grows (2*n)).resolve_right
  have sub : seen a s (2*n+1) ⊆ (univ : Set (Node n)) := subset_univ _
  have h := ncard_le_ncard sub (toFinite _)
  simpa [Node,Lit,Nat.mul_comm] using h

theorem trace_complete (p : ReflTransGen (fun i j => a i j = true) s v) :
    ∃ l, state (layers a s (2*n)) v = some l := by
  apply Option.isSome_iff_exists.mp
  change v ∈ seen a s (2*n)
  induction p with
  | refl =>
    suffices ∀ k, s ∈ seen a s k from this _
    intro k
    induction k with
    | zero => simp [seen,layers]
    | succ k ih => exact seen_mono a s k ih
  | tail _ e ih =>
    rw [stabilized,seen_step]
    exact .inr ⟨_,ih,e⟩

assert_kernel_only state_tab
assert_kernel_only Trace.path
assert_kernel_only arrive_spec
assert_kernel_only trace_sound
assert_kernel_only seen_step
assert_kernel_only seen_mono
assert_kernel_only stabilized
assert_kernel_only trace_complete

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
