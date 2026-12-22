import TetraStereo.Combinatorics.HistoryWords

/-! Faithful integer history for any numbered elementary gate list.
The ordinary Boolean action is unrestricted by the history register.
Gates act in execution order, including two occurrences of an involution. -/

namespace Graviterra.HistoryStar.Record

-- shear y first, then x. Both shear parameters are even.
def push (a : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let y := p.2 + 2 * p.1
  (p.1 + (2 * (a+1)) * y,y)

def run (xs : List ℕ) : ℕ × ℕ :=
  xs.foldl (fun p a => push a p) (1,1)

theorem run_snoc (xs : List ℕ) (a : ℕ) :
    run (xs ++ [a]) = push a (run xs) := by
  simp [run,List.foldl_append]

def code : List ℕ → ℕ × ℕ
  | [] => (1,1)
  | a :: xs => push a (code xs)

theorem rev (xs : List ℕ) : run xs.reverse = code xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.reverse_cons, run_snoc, ih]; rfl

theorem positive (xs : List ℕ) : 0 < (code xs).1 ∧ 0 < (code xs).2 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp only [code,push]
    omega

theorem step_strict (a b x y z : ℕ) (hlt : a < b) (hx : x < z) :
    x + (2 * (a+1))*z < y + (2 * (b+1))*z := by
  have h := Nat.mul_le_mul_right z (show 2 * (a+1) + 1 ≤ 2 * (b+1) by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem separate (a b : ℕ) (p q : ℕ × ℕ) (p1 : 0 < p.1) (q1 : 0 < q.1)
    (e : push a p = push b q) : a = b ∧ p = q := by
  have x := congrArg Prod.fst e
  have y := congrArg Prod.snd e
  simp only [push] at x y
  rw [y] at x
  have h : a = b := by
    rcases Nat.lt_trichotomy a b with l | h | l
    · exact False.elim (Nat.ne_of_lt (step_strict a b p.1 q.1 (q.2+2*q.1) l (by omega)) x)
    · exact h
    · exact False.elim (Nat.ne_of_lt (step_strict b a q.1 p.1 (q.2+2*q.1) l (by omega)) x.symm)
  subst b
  exact ⟨rfl, Prod.ext (by omega) (by omega)⟩

theorem longer (a : ℕ) (xs : List ℕ) : 1 < (code (a :: xs)).2 := by
  have := positive xs
  simp only [code,push]
  omega

theorem unique : Function.Injective code := by
  intro xs
  induction xs with
  | nil =>
    rintro (_ | ⟨a,as⟩) e
    · rfl
    · exact False.elim (Nat.ne_of_lt (longer a as) (congrArg Prod.snd e))
  | cons a xs ih =>
    rintro (_ | ⟨b,bs⟩) e
    · exact False.elim (Nat.ne_of_lt (longer a xs) (congrArg Prod.snd e.symm))
    · obtain ⟨rfl,h⟩ := separate a b (code xs) (code bs) (positive xs).1 (positive bs).1 e
      rw [ih h]

theorem faithful : Function.Injective run := by
  intro xs ys h
  have e : code xs.reverse = code ys.reverse := by
    rw [← rev, ← rev, List.reverse_reverse, List.reverse_reverse, h]
  simpa using congrArg List.reverse (unique e)

variable {C D : Type} [DecidableEq C]

/-- Different operation lists remain different, while coincident
observable partitions have exactly the same sampled functions. -/
theorem remember_and_descend (g : ℕ → Gate C D) (v w : List ℕ) (diff : v ≠ w)
    (I K : C → Prop) (J L : D → Prop)
    (same : ∀ x y, projection (v.map g) I J x y ↔ projection (w.map g) K L x y)
    (t : Star C D) :
    run v ≠ run w ∧
    (t.chart (v.map g) I J).generated = (t.chart (w.map g) K L).generated :=
  ⟨fun h => diff (faithful h), word_space _ _ _ _ _ _ same t⟩

#print axioms faithful
#print axioms remember_and_descend
end Graviterra.HistoryStar.Record

