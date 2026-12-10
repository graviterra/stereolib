import Std

namespace TetraStereo.Combinatorics.FixedReferenceMonotonicity

universe u
variable {α : Type u}

/-- Each occurrence contributes its positional weight precisely when it is like
the fixed reference. Positions count from the right starting with zero. -/
def score (weight : Nat → Nat) (like : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if like x then weight xs.length else 0) + score weight like xs

/-- The maximum of a finite list of candidate scores (zero for an empty list). -/
def best (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => max (f x) (best f xs)

theorem score_le (w : Nat → Nat) (a b : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, a x = true → b x = true) :
    score w a xs ≤ score w b xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [score]
    cases ha : a x <;> cases hb : b x <;> simp_all <;> omega

theorem score_lt (w : Nat → Nat) (hw : ∀ i, 0 < w i) (a b : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, a x = true → b x = true)
    (flip : ∃ x ∈ xs, a x = false ∧ b x = true) :
    score w a xs < score w b xs := by
  induction xs with
  | nil => simp at flip
  | cons x xs ih =>
    obtain ⟨y, hy, ha, hb⟩ := flip
    have ht : ∀ z ∈ xs, a z = true → b z = true := fun z hz => h z (by simp [hz])
    rcases List.mem_cons.mp hy with rfl | hy
    · have hle := score_le w a b xs ht
      have hp := hw xs.length
      simp only [score, ha, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      omega
    · have hlt := ih ht ⟨y, hy, ha, hb⟩
      have hx := h x (by simp)
      simp only [score]
      cases hc : a x <;> cases hd : b x <;> simp_all <;> omega

private theorem best_lt (f g : α → Nat) (xs : List α) (ne : xs ≠ [])
    (h : ∀ x ∈ xs, f x < g x) : best f xs < best g xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have hx := h x (by simp)
    cases xs with
    | nil => simpa [best] using hx
    | cons y ys =>
      have ht := ih (by simp) (fun z hz => h z (by simp [hz]))
      simp only [best] at *
      omega

/-- Every allowed traversal contains the flipped occurrence. Its position and
the maximizing traversal can change. The candidate family is held fixed. -/
theorem best_improves (w : Nat → Nat) (hw : ∀ i, 0 < w i)
    (a b : α → Bool) (orders : List (List α)) (hne : orders ≠ [])
    (h : ∀ x, a x = true → b x = true)
    (flip : ∃ x, a x = false ∧ b x = true ∧ ∀ row ∈ orders, x ∈ row) :
    best (score w a) orders < best (score w b) orders := by
  obtain ⟨x, ha, hb, hall⟩ := flip
  apply best_lt _ _ _ hne
  intro row hr
  exact score_lt w hw a b row (fun y _ => h y) ⟨x, hall row hr, ha, hb⟩

/-- Binary positional scores give the usual lexicographic comparison on
equal-length bit words, with the first bit most significant. -/
theorem binary_best_improves (a b : α → Bool) (orders : List (List α))
    (hne : orders ≠ []) (h : ∀ x, a x = true → b x = true)
    (flip : ∃ x, a x = false ∧ b x = true ∧ ∀ row ∈ orders, x ∈ row) :
    best (score (fun i => 2 ^ i) a) orders < best (score (fun i => 2 ^ i) b) orders :=
  best_improves _ Nat.two_pow_pos a b orders hne h flip

private theorem best_eq_of_mem (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : best f xs = best g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [best, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- If the earlier sphere rows contain only unchanged comparisons and the first
affected sphere includes an improving occurrence in every candidate, then its
best score is the first unequal one. The admissible candidates at each sphere
must be shared between the two systems. -/
theorem first_changed_sphere (w : Nat → Nat) (hw : ∀ i, 0 < w i)
    (a b : α → Bool) (orders : Nat → List (List α)) (k : Nat)
    (early : ∀ j < k, ∀ row ∈ orders j, ∀ x ∈ row, a x = b x)
    (hne : orders k ≠ []) (h : ∀ x, a x = true → b x = true)
    (flip : ∃ x, a x = false ∧ b x = true ∧ ∀ row ∈ orders k, x ∈ row) :
    (∀ j < k, best (score w a) (orders j) = best (score w b) (orders j)) ∧
      best (score w a) (orders k) < best (score w b) (orders k) := by
  refine ⟨?_, best_improves w hw a b (orders k) hne h flip⟩
  intro j hj
  apply best_eq_of_mem
  intro row hr
  have he := early j hj row hr
  apply Nat.le_antisymm
  · exact score_le w a b row (fun x hx => (he x hx) ▸ id)
  · exact score_le w b a row (fun x hx => (he x hx) ▸ id)

end TetraStereo.Combinatorics.FixedReferenceMonotonicity
