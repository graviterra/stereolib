import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import TetraStereo.KernelOnly

/-! # A seven-site signed equation with a unique lift of each even word

A bit is true for a negative arm. A signing is parametrized by its seven
readings and the seven signs on the first arms. At each site the second
arm is the first arm XOR the reading. Pinning the first arm of the first
site positive leaves six freely chosen signs.
-/

namespace TetraStereo.Combinatorics.ContactSeven

abbrev Tail := Bool × Bool × Bool × Bool × Bool × Bool
abbrev Word := Bool × Tail

def parity (w : Word) : Bool :=
  let (a,b,c,d,e,f,g) := w
  a ^^ b ^^ c ^^ d ^^ e ^^ f ^^ g

def term (weight : ℤ) (negative : Bool) : ℤ := if negative then -weight else weight

def pair (x y : ℤ) (r a : Bool) : ℤ := term x a + term y (a ^^ r)

/-- The explicit scalar equation, in the convention of even readings. -/
def total (w a : Word) : ℤ :=
  pair 5 (-13) w.1 a.1 +
  pair (-31) (-9) w.2.1 a.2.1 +
  pair (-9) 5 w.2.2.1 a.2.2.1 +
  pair (-19) 45 w.2.2.2.1 a.2.2.2.1 +
  pair 33 (-13) w.2.2.2.2.1 a.2.2.2.2.1 +
  pair (-59) (-7) w.2.2.2.2.2.1 a.2.2.2.2.2.1 +
  pair 43 33 w.2.2.2.2.2.2 a.2.2.2.2.2.2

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

def reverse (a : Word) : Word :=
  (!a.1, !a.2.1, !a.2.2.1, !a.2.2.2.1, !a.2.2.2.2.1, !a.2.2.2.2.2.1, !a.2.2.2.2.2.2)

theorem reverse_twice (a : Word) : reverse (reverse a) = a := by simp [reverse]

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

abbrev Arm := Fin 7 × Bool

def bit (w : Word) : Fin 7 → Bool :=
  ![w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2]

def arm (w a : Word) (i : Arm) : Bool :=
  bit a i.1 ^^ (i.2 && bit w i.1)

theorem reading (w a : Word) (i : Fin 7) :
    (arm w a (i,false) ^^ arm w a (i,true)) = bit w i := by
  simp [arm]

theorem reverse_arm (w a : Word) (i : Arm) : arm w (reverse a) i = !arm w a i := by
  have h : ∀ a : Word, ∀ i, bit (reverse a) i = !bit a i := by decide +kernel
  unfold arm
  rw [h]
  cases bit a i.1 <;> cases (i.2 && bit w i.1) <;> decide

/-- Six actual solutions suffice to distinguish all fourteen columns up to sign. -/
private def samples : List (Word × Word) :=
  [((false,true,false,true,false,true,true), (false,true,true,true,true,false,true)),
   ((false,false,true,false,true,true,true), (false,false,false,true,false,true,true)),
   ((true,false,false,false,false,true,false), (false,false,true,true,false,false,false)),
   ((true,true,true,true,false,true,true), (false,false,false,false,false,true,false)),
   ((false,true,false,false,false,false,true), (false,true,false,false,false,false,false)),
   ((false,false,false,false,true,false,true), (false,true,true,true,false,false,false))]

private theorem valid : samples.all (fun s => total s.1 s.2 == 0) = true := by decide +kernel

private theorem separate : ∀ i j : Arm, i ≠ j → ∀ b : Bool,
    samples.any (fun s => (arm s.1 s.2 i ^^ arm s.1 s.2 j) == b) = true := by
  decide +kernel

theorem both_ratios (i j : Arm) (h : i ≠ j) (b : Bool) :
    ∃ w a : Word, total w a = 0 ∧ (arm w a i ^^ arm w a j) = b := by
  obtain ⟨s, hs, hb⟩ := List.any_eq_true.mp (separate i j h b)
  exact ⟨s.1, s.2, eq_of_beq (List.all_eq_true.mp valid s hs), eq_of_beq hb⟩

/-- The same equation directly on the fourteen independent arm bits. -/
def scalar (s : Arm → Bool) : ℤ :=
  let atSite (i : Fin 7) (x y : ℤ) := term x (s (i,false)) + term y (s (i,true))
  atSite 0 5 (-13) + atSite 1 (-31) (-9) + atSite 2 (-9) 5 +
    atSite 3 (-19) 45 + atSite 4 33 (-13) + atSite 5 (-59) (-7) + atSite 6 43 33

def Reads (s : Arm → Bool) (w : Word) : Prop :=
  ∀ i, (s (i,false) ^^ s (i,true)) = bit w i

theorem scalar_arm (w a : Word) : scalar (arm w a) = total w a := by
  simp [scalar, arm, bit, total, pair]

theorem encode {s : Arm → Bool} {w : Word} (h : Reads s w) : ∃ a, s = arm w a := by
  let a : Word := (s (0,false), s (1,false), s (2,false), s (3,false),
    s (4,false), s (5,false), s (6,false))
  have left : ∀ i, bit a i = s (i,false) := by intro i; fin_cases i <;> rfl
  refine ⟨a, ?_⟩
  funext ⟨i, side⟩
  cases side <;> simp [arm, left, ← h i]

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

theorem physical_ratios (i j : Arm) (h : i ≠ j) (b : Bool) :
    ∃ s : Arm → Bool, scalar s = 0 ∧ (s i ^^ s j) = b := by
  obtain ⟨w, a, ha, eq⟩ := both_ratios i j h b
  exact ⟨arm w a, (scalar_arm w a).trans ha, eq⟩

end TetraStereo.Combinatorics.ContactSeven

assert_kernel_only TetraStereo.Combinatorics.ContactSeven.mem_lifts
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.count
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.reverse_twice
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.reverse_total
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.unique_pinned
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.even_lifts
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.odd_no_lift
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.reading
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.reverse_arm
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.both_ratios
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.scalar_arm
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.encode
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.physical_even
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.physical_odd
assert_kernel_only TetraStereo.Combinatorics.ContactSeven.physical_ratios
