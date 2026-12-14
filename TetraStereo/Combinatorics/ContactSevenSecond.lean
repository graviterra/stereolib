import TetraStereo.Combinatorics.ContactSeven

/-! # A positive seven-site equation with full two-site projections

Use the first equation's sign conventions and physical encoding. The count
checks all pinned lifts. A separate list of witnesses suffices for projection
surjectivity without any assumption that the list exhausts the solutions.
-/

namespace TetraStereo.Combinatorics.ContactSevenSecond

open TetraStereo.Combinatorics.ContactSeven (Word Tail Arm arm parity term pair reverse
  reverse_twice reverse_arm bit Reads reading encode)

/-- The explicit scalar equation, in the convention of even readings. -/
def total (w a : Word) : ℤ :=
  pair 1 13 w.1 a.1 +
  pair 3 27 w.2.1 a.2.1 +
  pair 7 13 w.2.2.1 a.2.2.1 +
  pair 15 41 w.2.2.2.1 a.2.2.2.1 +
  pair 15 67 w.2.2.2.2.1 a.2.2.2.2.1 +
  pair 19 35 w.2.2.2.2.2.1 a.2.2.2.2.2.1 +
  pair 19 41 w.2.2.2.2.2.2 a.2.2.2.2.2.2

private def choices : List Tail := do
  let a ← [false,true]
  let b ← [false,true]
  let c ← [false,true]
  let d ← [false,true]
  let e ← [false,true]
  let f ← [false,true]
  return (a,b,c,d,e,f)

def lifts (w : Word) : List Tail :=
  choices.filter fun t => decide (total w (false,t) = 0)

private theorem complete : ∀ t : Tail, t ∈ choices := by decide +kernel

theorem mem_lifts (w : Word) (t : Tail) :
    t ∈ lifts w ↔ total w (false,t) = 0 := by
  simp [lifts, complete]

set_option maxHeartbeats 1600000 in
theorem count : ∀ w : Word, (lifts w).length = if parity w then 0 else 1 := by
  decide +kernel

private theorem pair_neg (x y : ℤ) (r a : Bool) :
    pair x y r (!a) = -pair x y r a := by
  cases r <;> cases a <;> simp [pair, term] <;> omega

theorem reverse_total (w a : Word) : total w (reverse a) = -total w a := by
  simp only [total, reverse, pair_neg]
  omega

theorem unique_pinned (w : Word) (h : parity w = false) :
    ∃! t : Tail, total w (false,t) = 0 := by
  have hc := count w
  rw [h] at hc
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hc
  exact ⟨t, (mem_lifts w t).mp (by simp [ht]),
    fun u hu => by simpa [ht] using (mem_lifts w u).mpr hu⟩

/-- The two physical lifts are exactly a choice and its simultaneous reversal. -/
theorem even_lifts (w : Word) (h : parity w = false) :
    ∃ a : Word, a ≠ reverse a ∧ ∀ b : Word, total w b = 0 ↔ b = a ∨ b = reverse a := by
  obtain ⟨t, ht, hu⟩ := unique_pinned w h
  refine ⟨(false,t), by simp [reverse], fun b => ?_⟩
  constructor
  · intro hb
    rcases b with ⟨_ | _, u⟩
    · exact Or.inl (congrArg (fun s => (false,s)) (hu u hb))
    · have eq : total w (reverse (true,u)) = 0 := by rw [reverse_total, hb, neg_zero]
      have e : reverse (true,u) = (false,t) :=
        congrArg (fun s => (false,s)) (hu (reverse (true,u)).2 eq)
      exact Or.inr (by rw [← e, reverse_twice])
  · rintro (rfl | rfl)
    · exact ht
    · rw [reverse_total, ht, neg_zero]

theorem odd_no_lift (w : Word) (h : parity w = true) (a : Word) : total w a ≠ 0 := by
  have hc := count w
  rw [h] at hc
  have empty := List.length_eq_zero_iff.mp hc
  have none : ∀ t, total w (false,t) ≠ 0 := by
    intro t ht
    have hm := (mem_lifts w t).mpr ht
    simp [empty] at hm
  rcases a with ⟨_ | _, t⟩
  · exact none t
  · intro ht
    have eq : total w (reverse (true,t)) = 0 := by rw [reverse_total, ht, neg_zero]
    exact none (reverse (true,t)).2 eq

/-- The same equation directly on the fourteen independent arm bits. -/
def scalar (s : Arm → Bool) : ℤ :=
  let atSite (i : Fin 7) (x y : ℤ) := term x (s (i,false)) + term y (s (i,true))
  atSite 0 1 13 + atSite 1 3 27 + atSite 2 7 13 +
    atSite 3 15 41 + atSite 4 15 67 + atSite 5 19 35 + atSite 6 19 41

theorem scalar_arm (w a : Word) : scalar (arm w a) = total w a := by
  simp [scalar, arm, bit, total, pair]

theorem physical_even (w : Word) (h : parity w = false) :
    ∃ s : Arm → Bool, ∀ t : Arm → Bool,
      scalar t = 0 ∧ Reads t w ↔ t = s ∨ t = (fun i => !s i) := by
  obtain ⟨a, _, ha⟩ := even_lifts w h
  have rev : (fun i => !arm w a i) = arm w (reverse a) :=
    funext fun i => (reverse_arm w a i).symm
  refine ⟨arm w a, fun t => ?_⟩
  rw [rev]
  constructor
  · rintro ⟨zero, hr⟩
    obtain ⟨b, rfl⟩ := encode hr
    rw [scalar_arm, ha] at zero
    rcases zero with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(scalar_arm w a).trans ((ha a).mpr (Or.inl rfl)), reading w a⟩
    · exact ⟨(scalar_arm w _).trans ((ha _).mpr (Or.inr rfl)), reading w _⟩

theorem physical_odd (w : Word) (h : parity w = true) (s : Arm → Bool)
    (hr : Reads s w) : scalar s ≠ 0 := by
  obtain ⟨a, rfl⟩ := encode hr
  rw [scalar_arm]
  exact odd_no_lift w h a

def project (s : Arm → Bool) (i j : Fin 7) : Bool × Bool × Bool × Bool :=
  (s (i,false), s (i,true), s (j,false), s (j,true))

-- Each row records first-arm signs and second-arm signs separately.
private def samples : List (Word × Word) :=
  [((false,false,false,false,true,false,false), (false,false,false,false,true,true,true)),
   ((false,true,false,true,false,false,true), (false,false,true,false,true,false,true)),
   ((false,false,true,true,true,true,false), (true,false,true,true,false,true,false)),
   ((true,false,true,false,true,false,false), (false,true,false,true,true,false,false)),
   ((true,true,false,false,false,true,true), (true,true,false,true,false,true,false)),
   ((false,false,false,false,false,true,true), (true,true,true,false,true,false,false)),
   ((true,false,true,true,false,false,true), (false,true,true,false,false,true,true)),
   ((false,true,true,false,true,true,true), (true,false,false,true,false,false,true)),
   ((false,false,false,true,true,true,false), (false,true,false,true,false,false,true)),
   ((false,true,true,false,false,true,false), (false,true,false,false,true,true,false)),
   ((true,false,false,true,true,false,true), (true,false,true,true,false,false,true)),
   ((true,true,true,false,false,false,true), (true,false,true,false,true,true,false)),
   ((true,false,true,true,false,true,false), (true,true,false,false,false,true,true)),
   ((true,true,false,false,false,false,true), (false,true,false,false,true,false,true)),
   ((false,true,true,true,true,true,true), (false,false,true,false,true,false,false)),
   ((true,false,false,true,true,true,true), (false,false,true,true,false,true,false)),
   ((false,false,false,false,true,false,false), (true,false,true,true,false,true,true)),
   ((true,true,false,false,true,true,false), (true,true,true,false,true,false,false)),
   ((false,false,true,true,false,false,true), (false,false,false,true,false,true,true)),
   ((false,true,true,false,false,false,false), (false,true,true,false,true,false,true)),
   ((false,true,false,true,false,false,true), (true,false,false,true,true,false,false)),
   ((false,true,false,true,false,true,true), (true,false,true,false,false,true,true)),
   ((true,false,false,true,true,true,false), (false,false,false,false,true,false,true)),
   ((false,false,false,false,true,false,false), (false,false,false,true,true,true,false)),
   ((false,true,true,false,false,false,true), (true,true,true,false,false,true,true)),
   ((false,false,true,true,true,true,false), (false,false,false,false,true,true,false)),
   ((false,true,true,false,false,false,false), (false,true,true,true,true,false,false)),
   ((false,false,true,true,true,false,false), (true,false,false,true,true,false,false)),
   ((true,true,true,true,true,false,false), (false,false,false,true,false,true,true)),
   ((true,true,true,true,false,true,true), (false,true,false,false,true,false,false)),
   ((true,true,true,false,true,true,true), (true,true,true,false,false,false,true)),
   ((true,true,true,true,false,true,true), (true,true,true,true,false,false,false)),
   ((false,false,false,true,false,false,false), (false,false,false,false,true,true,true)),
   ((false,true,false,false,true,false,true), (false,false,true,false,true,false,true)),
   ((false,true,false,false,true,true,false), (false,false,true,true,true,false,false)),
   ((false,false,true,true,true,false,true), (true,false,true,false,false,true,true)),
   ((false,true,true,false,false,true,false), (true,true,true,true,false,true,false)),
   ((true,false,true,true,false,false,false), (true,true,true,true,false,false,true))]

private def sample (s : Word × Word) (i : Arm) : Bool :=
  if i.2 then bit s.2 i.1 else bit s.1 i.1

private theorem valid : samples.all (fun s => scalar (sample s) == 0) = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem covered : ∀ i j : Fin 7, i ≠ j → ∀ a b c d : Bool,
    samples.any (fun s => project (sample s) i j == (a,b,c,d)) = true := by
  decide +kernel

/-- Any four prescribed signs on two distinct sites extend to a solution. -/
theorem two_sites (i j : Fin 7) (h : i ≠ j) (a b c d : Bool) :
    ∃ s : Arm → Bool, scalar s = 0 ∧ project s i j = (a,b,c,d) := by
  obtain ⟨r, hr, he⟩ := List.any_eq_true.mp (covered i j h a b c d)
  exact ⟨sample r, eq_of_beq (List.all_eq_true.mp valid r hr), eq_of_beq he⟩

end TetraStereo.Combinatorics.ContactSevenSecond

assert_kernel_only TetraStereo.Combinatorics.ContactSevenSecond.mem_lifts
assert_kernel_only TetraStereo.Combinatorics.ContactSevenSecond.count
assert_kernel_only TetraStereo.Combinatorics.ContactSevenSecond.reverse_total
assert_kernel_only TetraStereo.Combinatorics.ContactSevenSecond.unique_pinned
assert_kernel_only TetraStereo.Combinatorics.ContactSevenSecond.even_lifts
assert_kernel_only TetraStereo.Combinatorics.ContactSevenSecond.odd_no_lift
assert_kernel_only TetraStereo.Combinatorics.ContactSevenSecond.scalar_arm
assert_kernel_only TetraStereo.Combinatorics.ContactSevenSecond.physical_even
assert_kernel_only TetraStereo.Combinatorics.ContactSevenSecond.physical_odd
assert_kernel_only TetraStereo.Combinatorics.ContactSevenSecond.two_sites
