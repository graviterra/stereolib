import TetraStereo.Combinatorics.ContactPath

/-! # An interval condition for lifting one arbitrary check column

Choose all active nonsinks in order, then at most one active sink.
Consecutive differences on this list retain at most one occurrence of the
new column on the path. For a column with consecutive nonsink ones,
only the transition out of that block can add an occurrence.
-/

namespace TetraStereo.Combinatorics.ContactInterval

open ContactPath Finset

variable {I J : Type*}

/-- An interval of ones, possibly empty, in the specified list of rows. -/
def Block (x : I → Bool) (rows : List I) : Prop :=
  ¬ List.Sublist [true, false, true] (rows.map x)

/-- All active nonsinks in order followed by the first active sink, if it exists. -/
def chain (n s : List I) (e : I → Bool) : List I :=
  n.filter e ++ (s.filter e).take 1

private def bit (b : Bool) : ℕ := if b then 1 else 0

private def load (x : I → Bool) (l : List I) := (l.filter x).length

private theorem load_cons (x : I → Bool) (i : I) (l : List I) :
    load x (i :: l) = bit (x i) + load x l := by
  cases h : x i <;> simp [load, bit, h, Nat.add_comm]

private def changes (x : I → Bool) (prev : Bool) : List I → ℕ
  | [] => 0
  | i :: l => bit (x i ^^ prev) + changes x (x i) l

private theorem double_bound (x : I → Bool) (prev : Bool) (l : List I) :
    changes x prev l ≤ 2 * load x l + bit prev := by
  induction l generalizing prev with
  | nil => simp [changes]
  | cons i l ih =>
    rw [changes, load_cons]
    have h := ih (x i)
    have b : bit (x i ^^ prev) ≤ bit (x i) + bit prev := by
      cases x i <;> cases prev <;> decide
    omega

private theorem zero_tail (x : I → Bool) (n s : List I) (hs : s.length ≤ 1)
    (hz : true ∉ n.map x) :
    changes x false (n ++ s) = load x (n ++ s) := by
  induction n with
  | nil =>
    cases s with
    | nil => rfl
    | cons b s =>
      have : s = [] := by simpa using hs
      subst s
      rw [List.nil_append, changes, load_cons, Bool.xor_false]
      rfl
  | cons i n ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hz
    have hi : x i = false := by cases h : x i <;> simp_all
    rw [List.cons_append, changes, load_cons, hi, ih hz.2]
    simp

private theorem block_gain (x : I → Bool) (prev : Bool) (n s : List I)
    (hs : s.length ≤ 1)
    (h : ¬ List.Sublist [true, false, true] (prev :: n.map x)) :
    changes x prev (n ++ s) ≤ load x (n ++ s) + 1 := by
  induction n generalizing prev with
  | nil =>
    cases s with
    | nil => simp [changes]
    | cons b s =>
      have : s = [] := by simpa using hs
      subst s
      simp only [List.nil_append, changes, load_cons]
      have bound : bit (x b ^^ prev) ≤ 1 := by unfold bit; split <;> decide
      omega
  | cons i n ih =>
    rw [List.map_cons] at h
    have tail := ih (x i) (fun sub => h (sub.cons prev))
    rw [List.cons_append, changes, load_cons]
    by_cases step : prev = true ∧ x i = false
    · rw [step.1, step.2] at h ⊢
      have hz : true ∉ n.map x := fun hm =>
        h (List.cons_sublist_cons.mpr (List.cons_sublist_cons.mpr
          (List.singleton_sublist.mpr hm)))
      rw [zero_tail _ _ _ hs hz]
      simp [bit, Nat.add_comm]
    · have bound : bit (x i ^^ prev) ≤ bit (x i) := by
        cases hi : x i <;> cases hp : prev <;> simp_all [bit]
      omega

private theorem all_active (x : I → Bool) (l : List I) (ha : ∀ i ∈ l, x i = true)
    (prev : Bool) : changes x prev l ≤ bit (!prev) := by
  induction l generalizing prev with
  | nil => simp [changes]
  | cons i l ih =>
    rw [changes, ha i (by simp)]
    have h := ih (fun k hk => ha k (List.mem_cons_of_mem _ hk)) true
    cases prev <;> simp [bit] at h ⊢ <;> omega

variable [DecidableEq I]

/-- Compose backwards so no predecessor has yet been changed when it is used. -/
def trail (a : I) : List I → (I → Bool) → I → Bool
  | [] => id
  | b :: l => shear a b ∘ trail b l

def path : List I → (I → Bool) → I → Bool
  | [] => id
  | a :: l => trail a l

private theorem shear_change {a b : I} (ab : a ≠ b) : Change (shear a b) := by
  have inv : Function.Involutive (shear a b) := by
    intro x
    funext i
    by_cases h : i = b <;> simp [shear, h, ab]
  refine ⟨inv.bijective, fun x y => ?_⟩
  funext i
  by_cases h : i = b <;> simp [shear, h, Bool.xor_left_comm, Bool.xor_comm]

private theorem trail_change (a : I) (l : List I) (h : (a :: l).Nodup) :
    Change (trail a l) := by
  induction l generalizing a with
  | nil => exact ⟨Function.bijective_id, fun _ _ => rfl⟩
  | cons b l ih =>
    have ab : a ≠ b := fun e => (List.nodup_cons.mp h).1 (by simp [e])
    have hf := shear_change ab
    have hg := ih b (List.nodup_cons.mp h).2
    rw [trail]
    refine ⟨hf.1.comp hg.1, fun x y => ?_⟩
    simp only [Function.comp_apply, hg.2, hf.2]

theorem path_change (l : List I) (h : l.Nodup) : Change (path l) := by
  cases l with
  | nil => exact ⟨Function.bijective_id, fun _ _ => rfl⟩
  | cons a l => exact trail_change a l h

private theorem fixed (a : I) (l : List I) (x : I → Bool) (i : I) (hi : i ∉ l) :
    trail a l x i = x i := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    simp only [List.mem_cons, not_or] at hi
    simp [trail, shear, hi.1, ih b hi.2]

variable [Fintype I]

private theorem shear_weight (a b : I) (x : I → Bool) :
    weight (shear a b x) + bit (x b) = weight x + bit (x b ^^ x a) := by
  have split (y : I → Bool) :
      weight y = (∑ i ∈ univ.erase b, bit (y i)) + bit (y b) := by
    rw [sum_erase_add _ _ (mem_univ b)]
    exact card_filter _ _
  have same : (∑ i ∈ univ.erase b, bit (shear a b x i)) =
      ∑ i ∈ univ.erase b, bit (x i) := by
    refine sum_congr rfl (fun i hi => ?_)
    simp [shear, (mem_erase.mp hi).1]
  rw [split, split x, same, show shear a b x b = (x b ^^ x a) by simp [shear]]
  omega

private theorem trail_weight (x : I → Bool) (a : I) (l : List I) (h : (a :: l).Nodup) :
    weight (trail a l x) + load x l = weight x + changes x (x a) l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    have hw := shear_weight a b (trail b l x)
    rw [fixed b l x a (fun hu => ha (List.mem_cons_of_mem _ hu)),
      fixed b l x b (List.nodup_cons.mp hl).1] at hw
    have := ih b hl
    rw [trail, Function.comp_apply, load_cons, changes]
    omega

private theorem balance (x : I → Bool) (l : List I) (h : l.Nodup) :
    weight (path l x) + load x l = weight x + changes x false l := by
  cases l with
  | nil => rfl
  | cons a l =>
    have := trail_weight x a l h
    rw [path, load_cons, changes, Bool.xor_false]
    omega

private theorem loaded (x : I → Bool) (l : List I) (h : l.Nodup) :
    load x l ≤ weight x := by
  unfold load weight
  rw [← List.toFinset_card_of_nodup (h.filter x)]
  exact card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, (List.mem_filter.mp (List.mem_toFinset.mp hi)).2⟩

theorem path_double (x : I → Bool) (l : List I) (h : l.Nodup) :
    weight (path l x) ≤ 2 * weight x := by
  have w := balance x l h
  have b := double_bound x false l
  have := loaded x l h
  simp [bit] at b
  omega

theorem path_block (x : I → Bool) (n s : List I) (e : I → Bool)
    (h : (chain n s e).Nodup) (block : Block x n) :
    weight (path (chain n s e) x) ≤ weight x + 1 := by
  have sub : List.Sublist ((n.filter e).map x) (n.map x) :=
    List.Sublist.map x List.filter_sublist
  have start : ¬ List.Sublist [true,false,true] (false :: (n.filter e).map x) := by
    rw [List.sublist_cons_iff]
    exact fun bad => bad.elim (fun u => block (u.trans sub)) (by simp)
  have b := block_gain x false (n.filter e) ((s.filter e).take 1) (by simp) start
  have w := balance x (chain n s e) h
  unfold chain at w ⊢
  omega

theorem path_active (n s : List I) (e : I → Bool)
    (cover : ∀ i, i ∈ n ++ s) (sinks : s.length ≤ 4) (h : (chain n s e).Nodup) :
    weight (path (chain n s e) e) ≤ 4 := by
  have he : ∀ i ∈ chain n s e, e i = true := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (List.mem_filter.mp hi).2
    · exact (List.mem_filter.mp ((List.take_sublist _ _).subset hi)).2
  have b := all_active e (chain n s e) he false
  have w := balance e (chain n s e) h
  have eq : load e (chain n s e) = (chain n s e).length := by
    unfold load
    rw [List.filter_eq_self.mpr he]
  have total : weight e ≤ ((n ++ s).filter e).length := by
    apply le_trans _ (List.toFinset_card_le _)
    exact card_le_card fun i hi =>
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨cover _, (mem_filter.mp hi).2⟩)
  rw [List.filter_append, List.length_append] at total
  rw [eq, show (chain n s e).length = (n.filter e).length + min 1 (s.filter e).length by
    simp [chain]] at w
  have small : (s.filter e).length ≤ s.length := List.filter_sublist.length_le
  simp [bit] at b
  omega

/-- A single explicit change works for an arbitrary family of columns.
Only the columns of weight exactly three require the interval condition. -/
theorem restore (n s : List I) (e : I → Bool) (m : J → I → Bool)
    (unique : (n ++ s).Nodup) (cover : ∀ i, i ∈ n ++ s) (sinks : s.length ≤ 4)
    (old : ∀ j, weight (m j) ≤ 3) (blocks : ∀ j, weight (m j) = 3 → Block (m j) n) :
    Change (path (chain n s e)) ∧ weight (path (chain n s e) e) ≤ 4 ∧
      ∀ j, weight (path (chain n s e) (m j)) ≤ 4 := by
  have sub : List.Sublist (chain n s e) (n ++ s) :=
    List.Sublist.append List.filter_sublist ((List.take_sublist _ _).trans List.filter_sublist)
  have h := unique.sublist sub
  refine ⟨path_change _ h, path_active n s e cover sinks h, fun j => ?_⟩
  have oldj := old j
  by_cases triple : weight (m j) = 3
  · have := path_block (m j) n s e h (blocks j triple)
    omega
  · have := path_double (m j) _ h
    omega

assert_kernel_only TetraStereo.Combinatorics.ContactInterval.path_change
assert_kernel_only TetraStereo.Combinatorics.ContactInterval.path_double
assert_kernel_only TetraStereo.Combinatorics.ContactInterval.path_block
assert_kernel_only TetraStereo.Combinatorics.ContactInterval.path_active
assert_kernel_only TetraStereo.Combinatorics.ContactInterval.restore

end TetraStereo.Combinatorics.ContactInterval
