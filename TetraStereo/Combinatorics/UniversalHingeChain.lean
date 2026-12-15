import TetraStereo.Combinatorics.UniversalHingeChainSolve

/-! # A common span and a one-sided range for all bounded chains

For lengths in [1,R] and at least q ≥ 2 edges, R < 2q−1 puts the
shared span t = (R+1)/2 in every open interval. When the lower endpoint
is positive, the upper minus lower endpoint is twice the sum of all
lengths except one longest length. It exceeds t, which gives extra room
above t whenever the lower endpoint reaches 2t/3. -/

namespace TetraStereo.Combinatorics.Universal.Hinge

theorem chain_others (xs : List ℚ) (bounds : ∀ x ∈ xs, 1 ≤ x) :
    (xs.length : ℚ) ≤ xs.sum ∧ longest xs + xs.length ≤ xs.sum + 1 := by
  induction xs with
  | nil => simp [longest]
  | cons x xs ih =>
    have hx := bounds x (List.mem_cons_self ..)
    obtain ⟨s,l⟩ := ih (fun y m => bounds y (List.mem_cons_of_mem _ m))
    rw [List.length_cons,Nat.cast_succ,List.sum_cons,longest]
    refine ⟨by linarith,?_⟩
    rcases le_total x (longest xs) with e|e
    · rw [max_eq_right e]; linarith
    rw [max_eq_left e]; linarith

theorem chain_spread (xs : List ℚ) (q : ℕ) (R : ℚ) (hq : 2 ≤ q) (hm : q ≤ xs.length)
    (bounds : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ R) (small : R < 2*(q:ℚ)-1) :
    let t := ((R:ℝ)+1)/2
    0 < t ∧ (chainLow xs : ℝ) < t ∧ t < (xs.sum : ℝ) ∧
      (2*t/3 ≤ (chainLow xs : ℝ) → 5*t/3 < (xs.sum : ℝ)) := by
  have hr : 1 ≤ R := by
    cases xs with
    | nil => simp at hm; omega
    | cons x xs =>
      have h := bounds x (List.mem_cons_self ..)
      exact h.1.trans h.2
  have hi := longest_upper xs (show 0 ≤ R by linarith) (fun x m => (bounds x m).2)
  obtain ⟨s,l⟩ := chain_others xs (fun x m => (bounds x m).1)
  have q2 : (2:ℚ) ≤ q := by exact_mod_cast hq
  have qm : (q:ℚ) ≤ xs.length := by exact_mod_cast hm
  have result : 0 < (R+1)/2 ∧ chainLow xs < (R+1)/2 ∧ (R+1)/2 < xs.sum ∧
      (2*((R+1)/2)/3 ≤ chainLow xs → 5*((R+1)/2)/3 < xs.sum) := by
    rw [chainLow]
    refine ⟨by linarith,max_lt (by linarith) (by linarith),by linarith,?_⟩
    intro large
    rcases le_max_iff.mp large with f|f <;> linarith
  dsimp only
  exact_mod_cast result

theorem chain_direct (xs : List ℚ) (m : 2 ≤ xs.length) : (Net.chain xs).direct = false := by
  match xs with
  | [] | [_] => simp at m
  | _::_::_ => rfl

theorem chain_room (xs : List ℚ) (q : ℕ) (R : ℚ) (hq : 2 ≤ q) (hm : q ≤ xs.length)
    (bounds : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ R) (small : R < 2*(q:ℚ)-1) :
    Room (((R:ℝ)+1)/2) (Net.chain xs) := by
  let t := ((R:ℝ)+1)/2
  obtain ⟨_,lo,hi,wide⟩ := chain_spread xs q R hq hm bounds small
  have m := hq.trans hm
  have pos : ∀ x ∈ xs, 0 < x := fun x e => zero_lt_one.trans_le (bounds x e).1
  refine ⟨chain_direct xs m,(fits_chain xs m pos _).mpr ⟨lo,hi⟩,?_⟩
  rcases le_total (chainLow xs : ℝ) (2*t/3) with l|r
  · exact Or.inl fun d u v => (fits_chain xs m pos d).mpr ⟨l.trans_lt u,v.trans_lt hi⟩
  exact Or.inr fun d u v => (fits_chain xs m pos d).mpr ⟨lo.trans_le u,v.trans_lt (wide r)⟩

assert_kernel_only chain_others
assert_kernel_only chain_spread
assert_kernel_only chain_direct
assert_kernel_only chain_room
end TetraStereo.Combinatorics.Universal.Hinge
