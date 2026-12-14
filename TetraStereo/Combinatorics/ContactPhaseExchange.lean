import TetraStereo.Combinatorics.ContactCircuitRank

/-! # An exchange between the two cycles of an affine half

A zero-score reversal from outside that changes one cycle product
must leave every ordinary group unsplit. Consequently an exchange has
either an exact match up to sign or two obstructions. At the minimum size of
the space of differences, the isolated changes give unique coordinates.
-/

namespace TetraStereo.Combinatorics.ContactPhaseExchange

open Finset ContactCircuitRank
open scoped Classical
noncomputable section

variable {A : Type*} [Fintype A]

/-- Coefficients are measured in units of one arm. The mask selects
ordinary groups on one cycle. A reversal into the affine half has to
remove every split, including on the other cycle. -/
def returnRule (r mask s : A → ℤ) (target extra : ℤ) : Prop :=
  ∀ v : A → ℤ, (∀ i, selectable (s i) (v i)) →
    (∑ i, v i * r i) = target →
    ((∑ i, mask i * v i) + extra) % 2 = 1 → v = s

/-- Compare left blocks j and k. The right block l can take either
orientation independently of j. In the exact-match case the reversal
does remove all ordinary splits, so that case must remain explicit. -/
theorem exchange (r mask j k l : A → ℤ) (target extra : ℤ)
    (small : ∀ i, (-1 ≤ j i ∧ j i ≤ 1) ∧ (-1 ≤ k i ∧ k i ≤ 1) ∧
      (-1 ≤ l i ∧ l i ≤ 1))
    (disj : ∀ i, j i = 0 ∨ l i = 0)
    (forward : returnRule r mask (fun i => j i + l i) target extra)
    (backward : returnRule r mask (fun i => j i - l i) target extra)
    (balance : ∑ i, (j i - k i) * r i = target)
    (change : ((∑ i, mask i * (j i - k i)) + extra) % 2 = 1) :
    k = l ∨ k = -l ∨
      ∃ a b, a ≠ b ∧ l a ≠ 0 ∧ l b ≠ 0 ∧ k a = l a ∧ k b = -l b := by
  by_cases hp : ∀ i, selectable (j i + l i) (j i - k i)
  · have h := forward (fun i => j i - k i) hp balance change
    right
    left
    funext i
    have he : j i - k i = j i + l i := congrFun h i
    change k i = -l i
    omega
  by_cases hm : ∀ i, selectable (j i - l i) (j i - k i)
  · have h := backward (fun i => j i - k i) hm balance change
    left
    funext i
    have he : j i - k i = j i - l i := congrFun h i
    omega
  obtain ⟨a,ha⟩ := not_forall.mp hp
  obtain ⟨b,hb⟩ := not_forall.mp hm
  have plus : l a ≠ 0 ∧ k a = l a := by
    have := small a
    have sep := disj a
    unfold selectable at ha
    omega
  have minus : l b ≠ 0 ∧ k b = -l b := by
    have := small b
    have sep := disj b
    unfold selectable at hb
    omega
  exact Or.inr (Or.inr ⟨a,b,by rintro rfl; omega,plus.1,minus.1,plus.2,minus.2⟩)

variable {G I : Type*} [AddCommGroup G] [Fintype I]

/-- The final bit toggles between the two maxima without changing
the common coordinates. -/
def encode (g : I → G) (d : G) (x : (I → Bit) × Bit) : G :=
  (∑ i, pick (x.1 i) (g i)) + pick x.2 d

private theorem observe (e : G →+ Bit) (b : Bit) (x : G) :
    e (pick b x) = b * e x := by
  have bits : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
  rcases bits b with rfl | rfl <;> simp [pick]

theorem coordinates (e : I → G →+ Bit) (g : I → G) (d : G)
    (unit : ∀ i j, e i (g j) = if i = j then 1 else 0)
    (ed : ∀ i, e i d = 0) (nd : d ≠ 0) :
    Function.Injective (encode g d) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  change (∑ i, pick (x i) (g i)) + pick a d =
    (∑ i, pick (y i) (g i)) + pick b d at h
  have xy : x = y := by
    funext i
    have hi := congrArg (e i) h
    simpa [map_sum, observe, ed, unit] using hi
  subst y
  have hab : pick a d = pick b d := add_left_cancel h
  have bits : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;>
    simp_all [pick]

variable [Fintype G]

theorem rank_bound (e : I → G →+ Bit) (g : I → G) (d : G)
    (unit : ∀ i j, e i (g j) = if i = j then 1 else 0)
    (ed : ∀ i, e i d = 0) (nd : d ≠ 0) :
    2 ^ (Fintype.card I + 1) ≤ Fintype.card G := by
  have h := Fintype.card_le_of_injective _ (coordinates e g d unit ed nd)
  simpa [Fintype.card_prod, Bit, ZMod.card, pow_add] using h

/-- At equality there are exactly two possible differences over any
fixed pattern of common coordinates. They differ by the toggle d. -/
theorem two_choices (e : I → G →+ Bit) (g : I → G) (d : G)
    (unit : ∀ i j, e i (g j) = if i = j then 1 else 0)
    (ed : ∀ i, e i d = 0) (nd : d ≠ 0)
    (size : Fintype.card G = 2 ^ (Fintype.card I + 1))
    (u v : G) (same : ∀ i, e i u = e i v) :
    u = v ∨ u = v + d := by
  have onto : Function.Bijective (encode g d) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    exact ⟨coordinates e g d unit ed nd, by
      rw [size]
      simp [Fintype.card_prod, Bit, ZMod.card, pow_add]⟩
  obtain ⟨⟨x,a⟩,h⟩ := onto.2 (u - v)
  change (∑ i, pick (x i) (g i)) + pick a d = u - v at h
  have hx : ∀ i, x i = 0 := by
    intro i
    have hi := congrArg (e i) h
    simpa [map_sum, observe, ed, unit, same] using hi
  have bits : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
  rcases bits a with rfl | rfl
  · left
    have hz : 0 = u - v := by simpa [hx, pick] using h
    exact sub_eq_zero.mp hz.symm
  · right
    have he : d = u - v := by simpa [hx, pick] using h
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp he.symm

section PrivateCoordinates

variable {B D : Type*} [Fintype B] [Fintype D]

/-- A cell fixes the entries of p on S and ignores all other coordinates. -/
def cell (S : Finset I) (p x : I → Bool) : ℤ :=
  if ∀ i ∈ S, x i = p i then 1 else 0

def productSign (T : Finset I) (x : I → Bool) : ℤ :=
  ∏ i ∈ T, if x i then (-1 : ℤ) else 1

/-- Work on the face with all positions outside T fixed to false.
A cell of support T now occupies exactly one point. -/
private def probe (T : Finset I) (x : I → Bool) : ℤ :=
  if ∀ i ∉ T, x i = false then productSign T x else 0

private def toggle (i : I) : Equiv.Perm (I → Bool) where
  toFun x j := if j = i then !x j else x j
  invFun x j := if j = i then !x j else x j
  left_inv x := by funext j; by_cases h : j = i <;> simp [h]
  right_inv x := by funext j; by_cases h : j = i <;> simp [h]

private theorem flip_probe (T : Finset I) (i : I) (h : i ∈ T) (x : I → Bool) :
    probe T (toggle i x) = -probe T x := by
  have other (j : I) (hj : j ≠ i) : toggle i x j = x j := by simp [toggle, hj]
  have outside : (∀ j ∉ T, toggle i x j = false) ↔ ∀ j ∉ T, x j = false := by
    apply forall_congr'
    intro j
    by_cases hj : j ∈ T
    · simp [hj]
    · rw [other j (by rintro rfl; contradiction)]
  unfold probe
  simp only [outside]
  split
  · unfold productSign
    rw [← prod_erase_mul _ _ h, ← prod_erase_mul T (fun j => if x j then (-1 : ℤ) else 1) h]
    have same : (∏ j ∈ T.erase i, if toggle i x j then (-1 : ℤ) else 1) =
        ∏ j ∈ T.erase i, if x j then (-1 : ℤ) else 1 := by
      apply prod_congr rfl
      intro j hj
      rw [other j (mem_erase.mp hj).1]
    rw [same]
    cases e : x i <;> simp [toggle, e]
  · simp

private theorem face_sum (T S : Finset I) (p : I → Bool) (maximal : T ⊆ S → S = T) :
    (∑ x, probe T x * cell S p x) = if S = T then productSign T p else 0 := by
  by_cases eq : S = T
  · subst S
    let y : I → Bool := fun i => if i ∈ T then p i else false
    rw [if_pos rfl, sum_eq_single y]
    · have a : ∀ i ∉ T, y i = false := by intro i hi; simp [y, hi]
      have b : ∀ i ∈ T, y i = p i := by intro i hi; simp [y, hi]
      simp only [probe, cell, if_pos a, if_pos b, mul_one]
      apply prod_congr rfl
      intro i hi
      rw [b i hi]
    · intro x _ ne
      unfold probe cell
      split <;> split <;> try simp
      exfalso
      apply ne
      funext i
      by_cases hi : i ∈ T
      · exact (‹∀ j ∈ T, x j = p j› i hi).trans (by simp [y, hi])
      · exact (‹∀ j ∉ T, x j = false› i hi).trans (by simp [y, hi])
    · simp
  · rw [if_neg eq]
    obtain ⟨i,hi,miss⟩ := not_subset.mp (mt maximal eq)
    let f := fun x => probe T x * cell S p x
    have inv (x : I → Bool) : f (toggle i x) = -f x := by
      have same : (∀ j ∈ S, toggle i x j = p j) ↔ ∀ j ∈ S, x j = p j := by
        apply forall_congr'
        intro j
        by_cases hj : j = i
        · subst j
          simp [miss]
        · simp [toggle, hj]
      simp only [f, flip_probe T i hi, cell, same, neg_mul]
    have hx : ∑ x, f (toggle i x) = ∑ x, f x :=
      Fintype.sum_equiv (toggle i) _ f fun _ => rfl
    simp_rw [inv, sum_neg_distrib] at hx
    change ∑ x, f x = 0
    omega

/-- A family of subcube covers of one common region, indexed by the
private assignments D. Each cell b occurs at just one assignment a b.
If fewer than |D| cells have maximal support T, their products balance
separately in every assignment. No ring or score hypotheses occur. -/
theorem private_balance (a : B → D) (s : B → Finset I) (p : B → I → Bool)
    (region : (I → Bool) → ℤ)
    (cover : ∀ d x, (∑ b, if a b = d then cell (s b) (p b) x else 0) = region x)
    (T : Finset I) (maximal : ∀ b, T ⊆ s b → s b = T)
    (few : Fintype.card {b // s b = T} < Fintype.card D) (d : D) :
    (∑ b, if a b = d ∧ s b = T then productSign T (p b) else 0) = 0 := by
  have same (z : D) :
      (∑ b, if a b = z ∧ s b = T then productSign T (p b) else 0) =
      ∑ x, probe T x * region x := by
    simp_rw [← cover z, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    by_cases h : a b = z
    · simp only [h, if_true, true_and, face_sum T (s b) (p b) (maximal b)]
    · simp [h]
  have gap : ¬Function.Surjective (fun b : {b // s b = T} => a b.1) :=
    fun h => (not_le_of_gt few) (Fintype.card_le_of_surjective _ h)
  unfold Function.Surjective at gap
  obtain ⟨z,hz⟩ := not_forall.mp gap
  rw [same d, ← same z]
  apply sum_eq_zero
  intro b _
  apply if_neg
  exact fun h => hz ⟨⟨b,h.2⟩,h.1⟩

end PrivateCoordinates

end
end TetraStereo.Combinatorics.ContactPhaseExchange

assert_kernel_only TetraStereo.Combinatorics.ContactPhaseExchange.exchange
assert_kernel_only TetraStereo.Combinatorics.ContactPhaseExchange.coordinates
assert_kernel_only TetraStereo.Combinatorics.ContactPhaseExchange.rank_bound
assert_kernel_only TetraStereo.Combinatorics.ContactPhaseExchange.two_choices
assert_kernel_only TetraStereo.Combinatorics.ContactPhaseExchange.private_balance
