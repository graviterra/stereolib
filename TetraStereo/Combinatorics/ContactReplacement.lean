import Mathlib.Algebra.BigOperators.Group.List.Defs
import TetraStereo.KernelOnly

/-! # Replacing four paired weights by two

For one fixed complementary reading, f n counts complementary signings
modulo reversal at absolute level n. A local signing modulo reversal
matches one orientation at a common positive level. At a common zero
level both orientations match. We keep repetitions in each list of levels.
-/

namespace TetraStereo.Combinatorics.ContactReplacement

def pair (x y : ℤ) (w : Bool) : ℤ := if w then x - y else x + y

/-- Pin the first site orientation and vary the remaining three. -/
def original (a b c d : Bool) : List ℕ :=
  let x := pair 1 17 a
  let y := pair 3 11 b
  let z := pair 5 7 c
  let w := pair 9 15 d
  [(x+y+z+w).natAbs, (x+y+z-w).natAbs, (x+y-z+w).natAbs, (x+y-z-w).natAbs,
   (x-y+z+w).natAbs, (x-y+z-w).natAbs, (x-y-z+w).natAbs, (x-y-z-w).natAbs]

def replacement (a b : Bool) : List ℕ :=
  let x := pair 21 (-5) a
  let y := pair 17 (-5) b
  [(x+y).natAbs, (x-y).natAbs]

def multiplicity (f : ℕ → ℕ) (n : ℕ) : ℕ := if n = 0 then 2 * f n else f n

def count (f : ℕ → ℕ) (levels : List ℕ) : ℕ := (levels.map (multiplicity f)).sum

def target (p localParity : Bool) : ℕ := if localParity = p then 1 else 0

def Covers (f : ℕ → ℕ) (p : Bool) : Prop :=
  ∀ a b c d, count f (original a b c d) = target p (a ^^ b ^^ c ^^ d)

variable {f : ℕ → ℕ} {p : Bool}

def evenOther (f : ℕ → ℕ) :=
  f 0 + f 8 + f 12 + f 16 + f 20 + f 24 + f 32 + f 36 + f 40 + f 44 + f 52 + f 56 + f 60

theorem even_cover (h : Covers f p) :
  evenOther f = 0 ∧ f 4 + f 28 = target p false ∧ f 48 = f 28 ∧ f 68 = f 28 := by
  have h0 := h false false false false
  rw [show original false false false false = [68, 20, 44, 4, 40, 8, 16, 32] by decide] at h0
  have h1 := h false false true true
  rw [show original false false true true = [24, 36, 28, 40, 4, 8, 0, 12] by decide] at h1
  have h2 := h false true false true
  rw [show original false true false true = [16, 28, 8, 4, 32, 44, 8, 20] by decide] at h2
  have h3 := h false true true false
  rw [show original false true true false = [32, 16, 36, 12, 48, 0, 52, 4] by decide] at h3
  have h4 := h true false false true
  rw [show original true false false true = [4, 16, 20, 8, 24, 12, 48, 36] by decide] at h4
  have h5 := h true false true false
  rw [show original true false true false = [20, 28, 24, 24, 8, 56, 4, 52] by decide] at h5
  have h6 := h true true false false
  rw [show original true true false false = [12, 36, 12, 60, 28, 20, 4, 44] by decide] at h6
  have h7 := h true true true true
  rw [show original true true true true = [32, 20, 28, 16, 16, 4, 12, 0] by decide] at h7
  have bound : ∀ b, target p b ≤ 1 := by intro b; unfold target; split <;> decide
  have hb := bound false
  simp [count, multiplicity] at h0 h1 h2 h3 h4 h5 h6 h7
  -- A repeated level cannot occur, including the doubled zero level.
  have z0 : f 0 = 0 := by clear h0 h2 h3 h4 h5 h6 h7; omega
  have z8 : f 8 = 0 := by clear h0 h1 h3 h4 h5 h6 h7; omega
  have z12 : f 12 = 0 := by clear h0 h1 h2 h3 h4 h5 h7; omega
  have z16 : f 16 = 0 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  have z24 : f 24 = 0 := by clear h0 h1 h2 h3 h4 h6 h7; omega
  simp only [z0, z8, z12, z16, z24, Nat.mul_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  have z32 : f 32 = 0 := by clear h0 h1 h2 h5 h6; omega
  have z20 : f 20 = 0 := by clear h0 h1 h2 h6; omega
  unfold evenOther
  simp only [z0, z8, z12, z16, z24, z20, z32] at *
  omega

def oddOther (f : ℕ → ℕ) :=
  f 2 + f 6 + f 10 + f 14 + f 18 + f 22 + f 26 + f 34 + f 42 + f 46 + f 50 + f 54 + f 58 + f 62 + f 66

theorem odd_cover (h : Covers f p) :
  oddOther f = 0 ∧ f 30 = target p true ∧ f 38 = target p true := by
  have h0 := h false false false true
  rw [show original false false false true = [38, 50, 14, 26, 10, 22, 14, 2] by decide] at h0
  have h1 := h false false true false
  rw [show original false false true false = [54, 6, 58, 10, 26, 22, 30, 18] by decide] at h1
  have h2 := h false true false false
  rw [show original false true false false = [46, 2, 22, 26, 62, 14, 38, 10] by decide] at h2
  have h3 := h false true true true
  rw [show original false true true true = [2, 14, 6, 18, 18, 30, 22, 34] by decide] at h3
  have h4 := h true false false false
  rw [show original true false false false = [34, 14, 10, 38, 6, 42, 18, 66] by decide] at h4
  have h5 := h true false true true
  rw [show original true false true true = [10, 2, 6, 6, 38, 26, 34, 22] by decide] at h5
  have h6 := h true true false true
  rw [show original true true false true = [18, 6, 42, 30, 2, 10, 26, 14] by decide] at h6
  have h7 := h true true true false
  rw [show original true true true false = [2, 50, 2, 46, 14, 34, 18, 30] by decide] at h7
  have bound : ∀ b, target p b ≤ 1 := by intro b; unfold target; split <;> decide
  have ht := bound true
  simp [count, multiplicity] at h0 h1 h2 h3 h4 h5 h6 h7
  have z2 : f 2 = 0 := by clear h0 h1 h2 h3 h4 h5 h6; omega
  have z6 : f 6 = 0 := by clear h0 h1 h2 h3 h4 h6 h7; omega
  have z14 : f 14 = 0 := by clear h1 h2 h3 h4 h5 h6 h7; omega
  have z18 : f 18 = 0 := by clear h0 h1 h2 h4 h5 h6 h7; omega
  simp only [z2, z6, z14, z18] at h0 h1 h2 h3 h4 h5 h6 h7
  have z34 : f 34 = 0 := by clear h1 h2 h4 h6; omega
  have z22 : f 22 = 0 := by clear h1 h4 h6; omega
  unfold oddOther
  simp only [z2, z6, z14, z18, z34, z22] at *
  omega

/-- Only levels attained by the original block are constrained. Counts on
each listed cover are one. All other attainable counts must vanish. -/
def admissible (f : ℕ → ℕ) (p : Bool) : Prop :=
  evenOther f = 0 ∧ oddOther f = 0 ∧
  ((p = false ∧ f 4 = 1 ∧ f 28 = 0 ∧ f 48 = 0 ∧ f 68 = 0 ∧ f 30 = 0 ∧ f 38 = 0) ∨
   (p = false ∧ f 4 = 0 ∧ f 28 = 1 ∧ f 48 = 1 ∧ f 68 = 1 ∧ f 30 = 0 ∧ f 38 = 0) ∨
   (p = true  ∧ f 4 = 0 ∧ f 28 = 0 ∧ f 48 = 0 ∧ f 68 = 0 ∧ f 30 = 1 ∧ f 38 = 1))

theorem classify (h : Covers f p) : admissible f p := by
  obtain ⟨he, h4, h48, h68⟩ := even_cover h
  obtain ⟨ho, h30, h38⟩ := odd_cover h
  refine ⟨he, ho, ?_⟩
  cases p <;> simp [target] at h4 h30 h38 ⊢ <;> omega

theorem covers_iff : Covers f p ↔ admissible f p := by
  refine ⟨classify, fun h a b c d => ?_⟩
  obtain ⟨he, ho, cases'⟩ := h
  unfold evenOther at he
  unfold oddOther at ho
  cases p <;> simp at cases' <;>
    cases a <;> cases b <;> cases c <;> cases d <;>
    simp [count, original, pair, multiplicity, target] <;> omega

theorem replacement_levels :
    replacement false false = [28, 4] ∧ replacement false true = [38, 6] ∧
    replacement true false = [38, 14] ∧ replacement true true = [48, 4] := by decide

theorem substitute (h : Covers f p) (a b : Bool) :
    count f (replacement a b) = target p (a ^^ b) := by
  obtain ⟨_, h4, h48, _⟩ := even_cover h
  obtain ⟨ho, _, h38⟩ := odd_cover h
  unfold oddOther at ho
  obtain ⟨r00, r01, r10, r11⟩ := replacement_levels
  cases a <;> cases b <;> simp [r00, r01, r10, r11, count, multiplicity] <;> omega

/-- Relative sign choices yielding total zero, for one local and one
complementary representative. At zero both relative signs work. -/
theorem orientations (x y : ℤ) :
    (if x + y = 0 then 1 else 0 : ℕ) + (if x - y = 0 then 1 else 0 : ℕ) =
      multiplicity (fun n => if n = y.natAbs then 1 else 0) x.natAbs := by
  simp only [multiplicity]
  repeat' split
  all_goals omega

theorem count_add (f g : ℕ → ℕ) (levels : List ℕ) :
    count (fun n => f n + g n) levels = count f levels + count g levels := by
  induction levels with
  | nil => simp [count]
  | cons a l ih =>
    unfold count at *
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [multiplicity]
    split <;> omega

end TetraStereo.Combinatorics.ContactReplacement

assert_kernel_only TetraStereo.Combinatorics.ContactReplacement.even_cover
assert_kernel_only TetraStereo.Combinatorics.ContactReplacement.odd_cover
assert_kernel_only TetraStereo.Combinatorics.ContactReplacement.classify
assert_kernel_only TetraStereo.Combinatorics.ContactReplacement.covers_iff
assert_kernel_only TetraStereo.Combinatorics.ContactReplacement.replacement_levels
assert_kernel_only TetraStereo.Combinatorics.ContactReplacement.substitute
assert_kernel_only TetraStereo.Combinatorics.ContactReplacement.orientations
assert_kernel_only TetraStereo.Combinatorics.ContactReplacement.count_add
