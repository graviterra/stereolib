import TetraStereo.Certificate.CanonicalSphereKey
import TetraStereo.KernelOnly

/-! # Locality of the canonical atomic-number comparison

The existing ring priority reader compares sphere keys of rooted occurrence
trees. Keys sort the children by their *whole* available keys. An edit below
the observed spheres may therefore change the sibling order. Restriction of
keys to a common prefix is monotone, so tied children at that prefix remain
interchangeable. The result allows independent extension depths on both sides.
-/

namespace TetraStereo.Engine.RingRule1aWindow

open Certificate.CanonicalSphereKey

variable {α : Type*} [LinearOrder α]

private theorem take_lt_reflects {β : Type*} [LinearOrder β] (n : Nat) {xs ys : List β}
    (h : xs.take n < ys.take n) : xs < ys := by
  induction n generalizing xs ys with
  | zero => simp at h
  | succ n ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp at h
      | cons b bs => exact List.Lex.nil
    | cons a as =>
      cases ys with
      | nil => cases h
      | cons b bs =>
        change List.Lex (· < ·) (a :: as.take n) (b :: bs.take n) at h
        cases h with
        | rel h => exact List.Lex.rel h
        | cons h => exact List.Lex.cons (ih h)

private theorem take_monotone {β : Type*} [LinearOrder β] (n : Nat) :
    Monotone (fun xs : List β => xs.take n) := fun _ _ le =>
  le_of_not_gt fun h => (not_lt_of_ge le) (take_lt_reflects n h)

private theorem sort_take {β : Type*} [LinearOrder β] (n : Nat) (xs : List (List β)) :
    (sortDesc xs).map (·.take n) = sortDesc (xs.map (·.take n)) := by
  symm
  rw [sortDesc_eq_of_perm ((sortDesc_perm xs).map (·.take n)).symm]
  exact sortDesc_of_pairwise (List.pairwise_map.mpr
    ((sortDesc_pairwise xs).imp fun h => take_monotone n h))

private theorem assemble_take (w d r : Nat) (le : r ≤ d) (z : α) (ks : List (Key α)) :
    (assemble w d z (sortDesc ks)).take (r+1) =
      assemble w r z (sortDesc (ks.map (·.take r))) := by
  rw [← sort_take]
  simp only [assemble, List.take_succ_cons, ← List.map_take, List.take_range, Nat.min_eq_left le,
    List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i hi
  have small := List.mem_range.mp hi
  apply congrArg (List.flatMap · (List.range w))
  funext j
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases hj : (sortDesc ks)[j]? with
  | none => rfl
  | some k => simp [List.getElem?_take_of_lt small]

/-- Rooted occurrence states can include the incoming edge, path history and
duplicate flag. Children are actual occurrences, so parallel copies keep
their multiplicity. A window includes boundary labels and inspects child
lists only strictly inside the radius. -/
def AgreesOn {σ τ : Type*} (label : σ → α) (next : σ → List σ)
    (otherLabel : τ → α) (otherNext : τ → List τ) (f : σ → τ) : Nat → σ → Prop
  | 0, s => label s = otherLabel (f s)
  | r+1, s => label s = otherLabel (f s) ∧
    ((next s).map f).Perm (otherNext (f s)) ∧
    ∀ t ∈ next s, AgreesOn label next otherLabel otherNext f r t

/-- Unfold just the supplied number of generations. Visited-state tests and
ring duplication belong to the choice of occurrence state and child function. -/
def unfoldTree {σ : Type*} (label : σ → α) (next : σ → List σ) : Nat → σ → HTree α
  | 0, s => .node (label s) []
  | d+1, s => .node (label s) ((next s).map (unfoldTree label next d))

/-- Independently extended matched occurrence windows have identical prefixes
of the actual canonical keys, even when deeper data break old sibling ties.
The key budget may differ from the expansion budget as long as both cover
every observed generation. -/
theorem canonical_window {σ τ : Type*} {label : σ → α} {next : σ → List σ}
    {otherLabel : τ → α} {otherNext : τ → List τ} {f : σ → τ}
    (w r : Nat) (s : σ) (matchWindow : AgreesOn label next otherLabel otherNext f r s)
    (d e k l : Nat) (dr : r ≤ d) (er : r ≤ e) (kr : r ≤ k) (lr : r ≤ l) :
    (ckey w k (unfoldTree label next d s)).take (r+1) =
      (ckey w l (unfoldTree otherLabel otherNext e (f s))).take (r+1) := by
  induction r generalizing s d e with
  | zero =>
    change label s = otherLabel (f s) at matchWindow
    cases d <;> cases e <;> simp [unfoldTree, ckey_node, assemble, matchWindow]
  | succ r ih =>
    rcases matchWindow with ⟨root, children, aligned⟩
    cases d with
    | zero => omega
    | succ d =>
      cases e with
      | zero => omega
      | succ e =>
        simp only [unfoldTree, ckey_node, assemble_take _ _ _ kr, assemble_take _ _ _ lr,
          List.map_map, root]
        congr 1
        apply sortDesc_eq_of_perm
        have a := children.map (fun t =>
          (ckey w l (unfoldTree otherLabel otherNext e t)).take (r+1))
        rw [List.map_map] at a
        refine List.Perm.trans (List.Perm.of_eq ?_) a
        apply List.map_congr_left
        intro t ht
        exact ih t (aligned t ht) d e (by omega) (by omega) (by omega) (by omega)

/-- For a single tree, taking a prefix of an independently deeper key gives
exactly the score computed by stopping at the observed sphere. -/
theorem stop_at_sphere {σ : Type*} (label : σ → α) (next : σ → List σ)
    (w r d : Nat) (le : r ≤ d) (s : σ) :
    (ckey w d (unfoldTree label next d s)).take (r+1) =
      ckey w r (unfoldTree label next r s) := by
  have same (n : Nat) (t : σ) : AgreesOn label next label next id n t := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih => exact ⟨rfl, by simp, fun u _ => ih u⟩
  have h := canonical_window w r s (same r s) d r d r le le_rfl le le_rfl
  simpa only [id_eq, List.take_of_length_le (le_of_eq (ckey_wellShaped w r _).1)] using h

/-- A lower and a higher ligand retain a strict priority first resolved within
the preserved window. Each may have a different transport and expansion depth. -/
theorem strict_priority_transport {σ τ : Type*} {label : σ → α} {next : σ → List σ}
    {otherLabel : τ → α} {otherNext : τ → List τ} {f g : σ → τ}
    (w r : Nat) (s t : σ) (hs : AgreesOn label next otherLabel otherNext f r s)
    (ht : AgreesOn label next otherLabel otherNext g r t) (d e : Nat) (hd : r ≤ d) (he : r ≤ e)
    (strict : ckey w r (unfoldTree label next r s) < ckey w r (unfoldTree label next r t)) :
    ckey w d (unfoldTree otherLabel otherNext d (f s)) <
      ckey w e (unfoldTree otherLabel otherNext e (g t)) := by
  apply take_lt_reflects (r+1)
  rw [← canonical_window w r s hs r d r d le_rfl hd le_rfl hd,
      ← canonical_window w r t ht r e r e le_rfl he le_rfl he]
  simpa only [List.take_of_length_le (le_of_eq (ckey_wellShaped w r _).1)] using strict

assert_kernel_only TetraStereo.Engine.RingRule1aWindow.canonical_window
assert_kernel_only TetraStereo.Engine.RingRule1aWindow.stop_at_sphere
assert_kernel_only TetraStereo.Engine.RingRule1aWindow.strict_priority_transport

end TetraStereo.Engine.RingRule1aWindow
