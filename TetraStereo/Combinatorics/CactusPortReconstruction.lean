import Mathlib.Data.Multiset.Bind

/-! At a saturated cactus articulation reached along a cycle, three odd children may
encode an incoming continuation and the two orientations of another cycle. A word
contains its decorated vertices and terminal element. Reversing the vertices while
retaining that element is an involution. The same ownership is unique for any number of cycles
and at most one continuation, including palindromes and repeated children. -/

namespace TetraStereo.Combinatorics.CactusPortReconstruction

variable {Word : Type*}

/-- The two directions of one cycle, with multiplicity even for a palindrome. -/
def orientations (rev : Word → Word) (w : Word) : Multiset Word :=
  {w, rev w}

private theorem orientations_of_mem (rev : Word → Word) (inv : Function.Involutive rev)
    {v w : Word} (h : w ∈ orientations rev v) : orientations rev w = orientations rev v := by
  change w ∈ v ::ₘ ({rev v} : Multiset Word) at h
  rcases (Multiset.mem_cons.mp h) with h | h
  · rw [h]
  · obtain rfl := Multiset.mem_singleton.mp h
    simp only [orientations, inv v]
    exact Multiset.pair_comm _ _

/-- Every decomposition of the same unordered three children into a reverse pair
and one continuation has the same continuation and the same unordered reverse pair.
The constructor of the multiset in each hypothesis can put the continuation anywhere. -/
theorem reverse_pair_continuation_unique (rev : Word → Word) (inv : Function.Involutive rev)
    {x y u v : Word}
    (h : u ::ₘ orientations rev x = v ::ₘ orientations rev y) :
    u = v ∧ orientations rev x = orientations rev y := by
  rcases Multiset.cons_eq_cons.mp h with same | ⟨_, rest, hx, hy⟩
  · exact same
  · have nonempty : rest ≠ 0 := by
      intro empty
      have size := congrArg Multiset.card hx
      simp [orientations, empty] at size
    obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero nonempty
    have left : w ∈ orientations rev x := hx ▸ Multiset.mem_cons_of_mem hw
    have right : w ∈ orientations rev y := hy ▸ Multiset.mem_cons_of_mem hw
    have pair := (orientations_of_mem rev inv left).symm.trans (orientations_of_mem rev inv right)
    exact ⟨(Multiset.cons_inj_left _).mp (pair ▸ h), pair⟩

private theorem doubled_injective {α : Type*} {s t : Multiset α} (h : s + s = t + t) : s = t := by
  classical
  apply Multiset.ext.mpr
  intro k
  have c := congrArg (Multiset.count k) h
  simp only [Multiset.count_add] at c
  omega

private theorem odd_member_unique {α : Type*} {a b : α} {s t : Multiset α}
    (h : a ::ₘ (s + s) = b ::ₘ (t + t)) : a = b ∧ s = t := by
  classical
  have same : a = b := by
    by_contra ne
    have c := congrArg (Multiset.count a) h
    simp only [Multiset.count_cons_self, Multiset.count_cons_of_ne ne, Multiset.count_add] at c
    omega
  subst b
  exact ⟨rfl, doubled_injective ((Multiset.cons_inj_right a).mp h)⟩

/-- Classifying each child by its unordered orientation pair counts every complete cycle twice. -/
private theorem classify_orientations (rev : Word → Word) (inv : Function.Involutive rev)
    (roots : Multiset Word) :
    (roots.map (orientations rev)).join.map (orientations rev) =
      roots.map (orientations rev) + roots.map (orientations rev) := by
  induction roots using Multiset.induction with
  | empty => simp
  | cons w roots ih =>
    have same : orientations rev (rev w) = orientations rev w :=
      orientations_of_mem rev inv (by simp [orientations])
    have doubled : (orientations rev w).map (orientations rev) =
        orientations rev w ::ₘ {orientations rev w} := by
      change (w ::ₘ {rev w}).map _ = _
      rw [Multiset.map_cons, Multiset.map_singleton, same]
    simp only [Multiset.map_cons, Multiset.join_cons, Multiset.map_add, doubled, ih]
    simp only [← Multiset.singleton_add]
    ac_rfl

/-- For arbitrarily many cycles, the raw children recover both the single continuation
and the multiset of cycles up to orientation. Representatives and their input orders are arbitrary. -/
theorem many_reverse_pairs_unique (rev : Word → Word) (inv : Function.Involutive rev)
    {left right : Multiset Word} {u v : Word}
    (h : u ::ₘ (left.map (orientations rev)).join = v ::ₘ (right.map (orientations rev)).join) :
    u = v ∧ left.map (orientations rev) = right.map (orientations rev) := by
  have classified := congrArg (Multiset.map (orientations rev)) h
  simp only [Multiset.map_cons, classify_orientations rev inv] at classified
  obtain ⟨_, pairs⟩ := odd_member_unique classified
  rw [pairs] at h
  exact ⟨(Multiset.cons_inj_left _).mp h, pairs⟩

/-- If no continuation is present, the unordered cycle multiset is also determined. -/
theorem closed_reverse_pairs_unique (rev : Word → Word) (inv : Function.Involutive rev)
    {left right : Multiset Word}
    (h : (left.map (orientations rev)).join = (right.map (orientations rev)).join) :
    left.map (orientations rev) = right.map (orientations rev) := by
  have classified := congrArg (Multiset.map (orientations rev)) h
  simp only [classify_orientations rev inv] at classified
  exact doubled_injective classified

/-- The cardinalities distinguish a closed assembly from one with a continuation. -/
theorem open_ne_closed (rev : Word → Word) (inv : Function.Involutive rev)
    (left right : Multiset Word) (u : Word) :
    u ::ₘ (left.map (orientations rev)).join ≠ (right.map (orientations rev)).join := by
  intro h
  have classified := congrArg (Multiset.map (orientations rev)) h
  simp only [Multiset.map_cons, classify_orientations rev inv] at classified
  have sizes := congrArg Multiset.card classified
  simp only [Multiset.card_cons, Multiset.card_add] at sizes
  omega

/-- An open word reverses its decorated vertices and keeps the terminal element. -/
def reverseWord {Decoration Element : Type*} (w : List Decoration × Element) :
    List Decoration × Element := (w.1.reverse, w.2)

theorem reverseWord_involutive {Decoration Element : Type*} :
    Function.Involutive (reverseWord (Decoration := Decoration) (Element := Element)) := by
  rintro ⟨letters, terminal⟩
  simp [reverseWord]

/-- A closed cycle contributes the same terminal-duplicate count in each direction.
Adding such a pair preserves the parity of the other returning paths. -/
theorem paired_duplicates_parity (continuing oneDirection : Nat) :
    (continuing + oneDirection + oneDirection) % 2 = continuing % 2 := by omega

end TetraStereo.Combinatorics.CactusPortReconstruction
