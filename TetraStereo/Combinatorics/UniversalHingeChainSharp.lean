import TetraStereo.Combinatorics.UniversalHingeChain

/-! # Sharp universal interval for free chains

Two q-segment chains determine the common interval for every permitted
chain of at least q segments. All unit segments give the upper endpoint.
One length R and q−1 unit segments give the lower endpoint. Equality in
the threshold R = 2q−1 already destroys the common separation. -/

namespace TetraStereo.Combinatorics.Universal.Hinge

private theorem sum_ones (n : ℕ) : (List.replicate n (1:ℚ)).sum = n := by
  simp [List.sum_replicate]

theorem chain_common (q : ℕ) (R : ℚ) (hq : 2 ≤ q) (hr : 1 ≤ R) (t : ℝ) :
    (∀ xs : List ℚ, q ≤ xs.length → (∀ x ∈ xs, 1 ≤ x ∧ x ≤ R) → (Net.chain xs).Fits t) ↔
      0 < t ∧ (R:ℝ)+1-q < t ∧ t < q := by
  have cap (xs : List ℚ) (m : q ≤ xs.length) (b : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ R) :=
    fits_chain xs (hq.trans m) (fun x e => zero_lt_one.trans_le (b x e).1) t
  constructor
  · intro common
    let X := List.replicate q (1:ℚ)
    let Y := R :: List.replicate (q-1) (1:ℚ)
    have xn : q ≤ X.length := by simp [X]
    have yn : q ≤ Y.length := by simp [Y]; omega
    have xb : ∀ x ∈ X, 1 ≤ x ∧ x ≤ R := by
      intro x e
      rw [List.eq_of_mem_replicate e]
      exact ⟨le_rfl,hr⟩
    have yb : ∀ x ∈ Y, 1 ≤ x ∧ x ≤ R := by
      intro x e
      rcases List.mem_cons.mp e with rfl|e
      · exact ⟨hr,le_rfl⟩
      rw [List.eq_of_mem_replicate e]
      exact ⟨le_rfl,hr⟩
    have ux := common X xn xb
    have high := ((cap X xn xb).mp ux).2
    have low := ((cap Y yn yb).mp (common Y yn yb)).1
    have need : R+1-q ≤ chainLow Y := by
      have e : R ≤ longest Y := le_max_left _ _
      apply le_trans _ (le_max_right 0 (2 * longest Y - Y.sum))
      have total : Y.sum = R+((q:ℚ)-1) := by
        rw [show Y = R :: List.replicate (q-1) (1:ℚ) from rfl,List.sum_cons,sum_ones,
          Nat.cast_sub (by omega),Nat.cast_one]
      linarith
    refine ⟨Net.fits_pos ux,lt_of_le_of_lt (by exact_mod_cast need) low,?_⟩
    simpa [X,sum_ones] using high
  rintro ⟨ht,l,u⟩ xs m b
  have high := longest_upper xs (zero_le_one.trans hr) (fun x e => (b x e).2)
  obtain ⟨s,z⟩ := chain_others xs (fun x e => (b x e).1)
  have qm : (q:ℚ) ≤ xs.length := by exact_mod_cast m
  have low : chainLow xs ≤ max 0 (R+1-q) := by
    exact max_le_max le_rfl (by linarith)
  apply (cap xs m b).mpr
  have lt : (↑(max 0 (R+1-q)) : ℝ) < t := by
    push_cast
    exact max_lt ht l
  exact ⟨lt_of_le_of_lt (by exact_mod_cast low) lt,u.trans_le (by exact_mod_cast qm.trans s)⟩

theorem chain_room_iff (q : ℕ) (R : ℚ) (hq : 2 ≤ q) (hr : 1 ≤ R) :
    (∃ t : ℝ, ∀ xs : List ℚ, q ≤ xs.length →
      (∀ x ∈ xs, 1 ≤ x ∧ x ≤ R) → Room t (Net.chain xs)) ↔ R < 2*(q:ℚ)-1 := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨_,l,u⟩ := (chain_common q R hq hr t).mp (fun xs m b => (h xs m b).2.1)
    have e : (R:ℝ) < 2*(q:ℝ)-1 := by linarith
    exact_mod_cast e
  exact fun small => ⟨((R:ℝ)+1)/2,fun xs m b => chain_room xs q R hq m b small⟩

assert_kernel_only chain_common
assert_kernel_only chain_room_iff
end TetraStereo.Combinatorics.Universal.Hinge
