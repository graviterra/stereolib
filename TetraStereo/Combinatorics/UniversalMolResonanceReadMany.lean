import TetraStereo.Combinatorics.UniversalMolResonanceReadHull

/-!
# Many matching states with a common sign

Each nonnegative product of coefficients preserves the direction of a
pairwise comparison. One strict comparison suffices for the entire sum.
The indexing family may repeat matching states and include zero weights.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin
open Equiv Finset
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {T U : Type*} [Fintype T] [Fintype U]

def allUp (z _w : I → Bool) : ℝ := if z = fun _ => true then 1 else 0

theorem allUp_entry (P Q : Perm I) : entry P Q allUp = 1/(2:ℝ)^Nat.card I := by
  rw [entry_eq, sum_eq_single (fun _ => true)]
  · simp only [allUp, Function.comp_def, if_true]
    rw [← Nat.card_eq_fintype_card, Nat.card_fun,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    norm_cast
  · intro z _ hz
    simp [allUp,hz]
  simp

def gram (P : T → Perm I) (a : T → ℝ) :=
  ∑ t, ∑ u, a t * a u * overlap (P t) (P u)

def many (P : T → Perm I) (a : T → ℝ) (g : (I → Bool) → (I → Bool) → ℝ) :=
  (∑ t, ∑ u, a t * a u * entry (P t) (P u) g) / gram P a

private theorem pos_overlap (P Q : Perm I) : 0 < overlap P Q := by
  rw [overlap_components]
  positivity

variable (P : T → Perm I) (a : T → ℝ)
    (ha : ∀ t u, 0 ≤ a t * a u) (t u : T) (hu : 0 < a t * a u)

include ha hu in
theorem gram_pos : 0 < gram P a := by
  have nn (i j : T) := mul_nonneg (ha i j) (pos_overlap (P i) (P j)).le
  exact sum_pos' (fun i _ => sum_nonneg fun j _ => nn i j)
    ⟨t,mem_univ _,sum_pos' (fun j _ => nn t j)
      ⟨u,mem_univ _,mul_pos hu (pos_overlap (P t) (P u))⟩⟩

include ha hu in
theorem gram_lt (i : I) (h : P t i ≠ P u i) : gram P a < (∑ k, a k)^2 := by
  have weak (v w : T) : a v * a w * overlap (P v) (P w) ≤ a v * a w := by
    apply mul_le_of_le_one_right (ha v w)
    by_cases z : ∃ j, P v j ≠ P w j
    · obtain ⟨j,hj⟩ := z
      linarith only [(overlap_bounds _ _ j hj).2]
    push Not at z
    rw [show P v = P w by exact Equiv.ext z,overlap_self]
  rw [pow_two,sum_mul]
  simp_rw [mul_sum]
  exact sum_lt_sum (fun v _ => sum_le_sum fun w _ => weak v w)
    ⟨t,mem_univ _,sum_lt_sum (fun w _ => weak t w)
      ⟨u,mem_univ _,mul_lt_of_lt_one_right hu
        (by linarith only [(overlap_bounds _ _ i h).2])⟩⟩

theorem allUp_reading : many P a allUp = (∑ v, a v)^2 * (1/(2:ℝ)^Nat.card I) / gram P a := by
  unfold many
  simp_rw [allUp_entry]
  rw [pow_two,sum_mul]
  simp_rw [mul_sum,sum_mul]

include ha hu in
theorem allUp_separates (i : I) (h : P t i ≠ P u i) (R : U → Perm I) (w : U → ℝ)
    (total : ∑ v, w v = 1) :
    (∑ v, w v * entry (R v) (R v) allUp) < many P a allUp := by
  simp_rw [allUp_entry]
  rw [← sum_mul,total,one_mul,allUp_reading,lt_div_iff₀ (gram_pos P a ha t u hu),mul_comm]
  exact mul_lt_mul_of_pos_right (gram_lt P a ha t u hu i h) (by positivity)

/-- A compatible bit pattern that separates j and k pairs every compatible
string with one having the opposite comparison. Without such a pattern,
the off-diagonal entry is zero. -/
theorem differing_eq (A B : Perm I) (j k : I) (v : I → Bool)
    (hv : v ∘ A = v ∘ B) (hjk : v j ≠ v k) :
    entry A B (differing j k) = overlap A B * (1/2) := by
  let g := fun z : I → Bool =>
    if z ∘ A = z ∘ B then differing j k z (z ∘ A) else 0
  rw [entry_eq,overlap,entry_eq]
  change (∑ z, g z) / _ = _
  let f := fun (z : I → Bool) (i : I) => Bool.xor (z i) (v i)
  have inv : Function.Involutive f := by
    intro z
    funext i
    simp only [f]
    cases z i <;> cases v i <;> rfl
  have keep (z : I → Bool) (hz : z ∘ A = z ∘ B) : f z ∘ A = f z ∘ B := by
    funext i
    exact congrArg₂ Bool.xor (congrFun hz i) (congrFun hv i)
  have tog (a b c d : Bool) (cd : c ≠ d) :
      (if Bool.xor a c = Bool.xor b d then (0:ℝ) else 1) + (if a = b then 0 else 1) = 1 := by
    cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | norm_num
  have comp (z : I → Bool) :
      g (f z) + g z = if z ∘ A = z ∘ B then 1 else 0 := by
    by_cases c : z ∘ A = z ∘ B
    · simp only [g,if_pos c, if_pos (keep z c),differing,f]
      exact tog _ _ _ _ hjk
    have cf : f z ∘ A ≠ f z ∘ B := fun e => c (by simpa only [inv z] using keep (f z) e)
    simp [g,c,cf]
  have eq : ∑ z, g (f z) = ∑ z, g z := Equiv.sum_comp inv.toPerm g
  simp_rw [← comp]
  rw [sum_add_distrib, eq, add_div]
  linarith

theorem differing_le (A B : Perm I) (j k : I) :
    entry A B (differing j k) ≤ overlap A B * (1/2) := by
  by_cases h : ∃ v : I → Bool, v ∘ A = v ∘ B ∧ v j ≠ v k
  · obtain ⟨v,hv,hjk⟩ := h
    exact (differing_eq A B j k v hv hjk).le
  push Not at h
  let g := fun z : I → Bool =>
    if z ∘ A = z ∘ B then differing j k z (z ∘ A) else 0
  rw [entry_eq,overlap,entry_eq]
  change (∑ z, g z) / _ ≤ _
  have zero (z : I → Bool) : g z = 0 := by
    unfold g
    split
    · rename_i hz
      exact if_pos (h z hz)
    rfl
  simp_rw [zero]
  rw [sum_const_zero,zero_div]
  have pos := (pos_overlap A B).le
  rw [overlap,entry_eq] at pos
  exact mul_nonneg pos (by norm_num)

include ha hu in
theorem pair_separates_many (i : I) (h : P t i ≠ P u i) (R : U → Perm I) (w : U → ℝ)
    (total : ∑ v, w v = 1) :
    let g := differing (P t i) (P u i)
    many P a g < ∑ v, w v * entry (R v) (R v) g := by
  let g := differing (P t i) (P u i)
  have weak (v r : T) :
      a v * a r * entry (P v) (P r) g ≤ a v * a r * overlap (P v) (P r) * (1/2) := by
    rw [mul_assoc (a v * a r)]
    exact mul_le_mul_of_nonneg_left (differing_le _ _ _ _) (ha v r)
  dsimp only
  simp_rw [baseline _ _ _ h]
  rw [← sum_mul,total,one_mul,many,div_lt_iff₀ (gram_pos P a ha t u hu),mul_comm (1/2:ℝ),gram]
  simp_rw [sum_mul]
  refine sum_lt_sum (fun v _ => sum_le_sum fun w _ => weak v w)
    ⟨t,mem_univ _,sum_lt_sum (fun w _ => weak t w) ⟨u,mem_univ _,?_⟩⟩
  rw [cross_zero,mul_zero]
  exact mul_pos (mul_pos hu (pos_overlap _ _)) (by norm_num)

assert_kernel_only allUp_entry
assert_kernel_only gram_pos
assert_kernel_only gram_lt
assert_kernel_only allUp_reading
assert_kernel_only allUp_separates
assert_kernel_only differing_eq
assert_kernel_only differing_le
assert_kernel_only pair_separates_many

end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin
