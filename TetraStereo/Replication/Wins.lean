import TetraStereo.Replication.Parity

/-!
# Parities used by first wins are unavailable to the blockers

Here a win means that the given root has a strictly positive average
gain over every rival simultaneously. The larger word set includes
shorter words. Blockage rules them out through the old budget N.
-/

noncomputable section
namespace Replication.FiniteBudget
open Finset

variable {I J : Type*} [Fintype J] {N : ℕ} {v : I → J → ℝ}

def wins (v : I → J → ℝ) (n : ℕ) : Finset (Word J n) := by
  classical
  exact univ.filter fun w => ∀ i, 0 < avg v i w

@[simp]
theorem mem_wins {w : Word J N} : w ∈ wins v N ↔ ∀ i, 0 < avg v i w := by
  classical
  simp [wins]

def parities (s : Finset (Word J N)) : Finset (Finset J) := by
  classical
  exact s.image fun w => oddSet w.val

lemma mem_parities {s : Finset (Word J N)} {a : Finset J} :
    a ∈ parities s ↔ ∃ w ∈ s, oddSet w.val = a := by
  classical
  unfold parities
  exact mem_image

lemma contact_inj {b : I → ℝ} {w : I → Word J N}
    (no : ∀ u : Word J N, ¬∀ i, b i < avg v i u)
    (tight : ∀ i, Contact (avg v) b i (w i)) :
    Function.Injective (fun i => oddSet (w i).val) := by
  intro i j eq
  by_contra ij
  obtain ⟨z, hz⟩ := midpoint_exists (u := w i) (w := w j) eq
  apply no z
  intro k
  by_cases kj : k = j
  · subst k
    exact midpoint_win (u := w j) (w := w i)
      (fun t => (hz t).trans (Nat.add_comm _ _)) (contact_le (tight j))
      ((tight i).2 j (Ne.symm ij))
  · exact midpoint_win hz (contact_le (tight i)) ((tight j).2 k kj)

lemma odd_first {w : Word J (N+1)} (h : Minimal (avg (N := N) v))
    (win : w ∈ wins v (N+1)) : oddSet w.val ≠ ∅ := by
  intro even
  obtain ⟨z, lt, same⟩ := halve (I := I) even
  have hw := w.property
  let u : Word J N := ⟨z.val, z.property.1, by omega⟩
  apply h.blocked u
  intro i
  exact ((mem_wins.mp win) i).trans_eq (same v i).symm

lemma avoid_first {b : I → ℝ} {u : Word J N} {i : I}
    (neg : ∀ j, b j ≤ 0) (no : ∀ a : Word J N, ¬∀ j, b j < avg v j a)
    (hu : Contact (avg v) b i u) :
    oddSet u.val ∉ parities (wins v (N+1)) := by
  intro mem
  obtain ⟨w, hw, eq⟩ := mem_parities.mp mem
  let a : Word J (N+1) := ⟨u.val, u.property.1, u.property.2.trans (Nat.le_succ _)⟩
  obtain ⟨z, hz⟩ := midpoint_exists (u := a) (w := w) eq.symm
  have twice := double_cost hz
  have ha : cost a.val ≤ N := u.property.2
  have le := w.property.2
  let c : Word J N := ⟨z.val, z.property.1, by omega⟩
  apply no c
  intro j
  exact midpoint_win (u := a) (z := z) (w := w) (i := j) (v := v)
    hz (contact_le hu) ((neg j).trans_lt ((mem_wins.mp hw) j))

lemma count_disjoint [Fintype I] {f : I → Finset J} {s : Finset (Finset J)}
    (inj : Function.Injective f) (ne : ∀ i, f i ≠ ∅) (emp : ∅ ∉ s)
    (disj : ∀ i, f i ∉ s) : Fintype.card I + s.card ≤ 2 ^ Fintype.card J - 1 := by
  classical
  let U := (univ : Finset J).powerset
  have e : (∅ : Finset J) ∈ U := mem_powerset.mpr (empty_subset _)
  have dj : Disjoint (univ.image f) s := by
    refine disjoint_left.mpr ?_
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact disj i
  have sub : univ.image f ∪ s ⊆ U.erase ∅ := by
    intro a ha
    refine mem_erase.mpr ⟨?_, mem_powerset.mpr (subset_univ _)⟩
    rintro rfl
    rcases mem_union.mp ha with ha | ha
    · obtain ⟨i, _, he⟩ := mem_image.mp ha
      exact ne i he
    · exact emp ha
  have c := card_le_card sub
  rw [card_union_of_disjoint dj, card_image_of_injective _ inj, card_univ,
    card_erase_of_mem e, show U.card = 2 ^ Fintype.card J by simp [U]] at c
  exact c

/-- The distinct parities of all first wins use slots unavailable to
the indispensable rivals. -/
theorem first_parity [Fintype I] (h : Minimal (avg (N := N) v)) :
    Fintype.card I + (parities (wins v (N+1))).card ≤ 2 ^ Fintype.card J - 1 := by
  classical
  obtain ⟨b, neg, no, havew⟩ := contacts h
  choose w hw ne using fun i => odd_contact (havew i)
  apply count_disjoint (contact_inj no hw) ne
  · intro he
    obtain ⟨c, hc, even⟩ := mem_parities.mp he
    exact odd_first h hc even
  · exact fun i => avoid_first neg no (hw i)

#print axioms first_parity

end Replication.FiniteBudget
