import TetraStereo.Combinatorics.UniversalFlipFanRuntimeExamples

/-!
# A linear test for strict maximality in fan reversals

Count the occurrences of the maximum on the supplied list of distinct
labels. The additional guard is active only when a tip must reverse.
As for `runM`, the eager arithmetic RAM count excludes validation of
the geometric inputs and the bit complexity of rational operations.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip HexagonCage.Runtime

variable {J : Type}

/-- Each visited index costs an equality test, a Boolean-to-counter
conversion, an addition and a traversal step. -/
private def multiplicityM (k : J → ℚ) (m : ℚ) : List J → Meter ℕ
  | [] => unitOp 0
  | i::xs => (multiplicityM k m xs).next fun c =>
      ((unitOp (decide (k i = m))).localOp Bool.toNat).localOp (c + ·)

def uniqueM (xs : List J) (l L : ℚ) (k a b : J → ℚ) : Meter Bool :=
  (peakM k xs).next fun m =>
  (sweepM k a b m xs).next fun z =>
    let unique := (multiplicityM k m xs).localOp fun count => decide (count ≤ 1)
    (((bandM l L m).and unique).or (unitOp (!z.1))).and (unitOp (!z.2))

variable (xs : List J) (l L : ℚ) (k a b : J → ℚ) (m : ℚ)

private theorem multiplicityM_steps :
    (multiplicityM k m xs).steps = 4 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [multiplicityM,Meter.next,Meter.localOp,unitOp,ih,List.length_cons]
    omega

theorem uniqueM_steps : (uniqueM xs l L k a b).steps = 16 * xs.length + 16 := by
  simp only [uniqueM,Meter.next,Meter.localOp,Meter.and,Meter.or,Meter.both,peakM_steps,
    sweepM_steps,multiplicityM_steps,bandM,unitOp]
  omega

private theorem multiplicityM_out :
    (multiplicityM k m xs).out = (xs.filter (fun i => decide (k i = m))).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases hit : k i = m <;>
      simp [multiplicityM,Meter.next,Meter.localOp,unitOp,ih,hit]

private theorem multiplicityM_iff (full : ∀ i, i ∈ xs) (nodup : xs.Nodup) :
    (multiplicityM k m xs).out ≤ 1 ↔ ∀ i, k i = m → ∀ j, k j = m → i = j := by
  classical
  rw [multiplicityM_out,← List.toFinset_card_of_nodup (nodup.filter _),Finset.card_le_one]
  simp [full]

private theorem logic_guard (band unique found low : Bool) :
    (((band && unique) || !found) && !low) = true ↔
    ((band || !found) && !low) = true ∧ (found = true → unique = true) := by
  cases band <;> cases unique <;> cases found <;> cases low <;> decide

private theorem uniqueM_guard :
    (uniqueM xs l L k a b).out = true ↔
    (runM xs l L k a b).out.2 = true ∧ ((runM xs l L k a b).out.1 = true →
      (multiplicityM k (peakM k xs).out xs).out ≤ 1) := by
  simp only [uniqueM,runM,Meter.next,Meter.localOp,Meter.and,Meter.or,Meter.both,unitOp,
    logic_guard,decide_eq_true_eq]

variable {xs l L k a b} {p q : Fin 3 ⊕ J → V}

theorem uniqueM_signs (ne : xs ≠ []) (full : ∀ i, i ∈ xs) (nodup : xs.Nodup)
    (hl : 0 < l) (hk : ∀ i, 0 < k i)
    (hp : Model l L (fun i => k i) p) (hq : Model l L (fun i => k i) q)
    (ha : ∀ j, Signed (a j) (orient (p ∘ cell j)))
    (hb : ∀ j, Signed (b j) (orient (q ∘ cell j))) :
    (uniqueM xs l L k a b).out = true ↔ ∀ j,
      orient (p ∘ cell j) * orient (q ∘ cell j) < 0 →
        4-(k j : ℝ) ∈ Set.Icc (l : ℝ) (L : ℝ) ∧ ∀ i, i ≠ j → (k i : ℝ) < (k j : ℝ) := by
  obtain ⟨i,_⟩ := List.exists_mem_of_ne_nil xs ne
  letI : Nonempty J := ⟨i⟩
  letI : Finite J := Finite.of_finite_univ ((List.finite_toSet xs).subset fun j _ => full j)
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hk' : ∀ i, (0:ℝ) < k i := by intro j; exact_mod_cast hk j
  rw [uniqueM_guard,runM_signs ne full hl hk hp hq ha hb,family_motion hl' hk' hp hq,
    runM_reverses,multiplicityM_iff _ _ _ full nodup]
  let peak := (peakM k xs).out
  have upper (j) : k j ≤ peak := ((peakM_le xs k peak).mp le_rfl).2 j (full j)
  have codes (j) : a j*b j < 0 ↔ orient (p ∘ cell j) * orient (q ∘ cell j) < 0 := by
    rw [mul_neg_iff,mul_neg_iff,(ha j).1,(ha j).2,(hb j).1,(hb j).2]
  constructor
  · rintro ⟨ok,unique⟩ j neg
    obtain ⟨band,top⟩ := ok j neg
    have hit : k j = peak := by
      refine (upper j).antisymm ((peakM_le xs k (k j)).mpr ⟨(hk j).le,?_⟩)
      intro z _
      exact_mod_cast top z
    refine ⟨band,fun z nz => (top z).lt_of_ne ?_⟩
    intro eq
    have e : k z = k j := by exact_mod_cast eq
    exact nz (unique ⟨j,full j,(codes j).mpr neg⟩ z (e.trans hit) j hit)
  intro ok
  constructor
  · intro j neg
    refine ⟨(ok j neg).1,fun z => ?_⟩
    by_cases e : z = j
    · exact e ▸ le_rfl
    exact ((ok j neg).2 z e).le
  rintro ⟨j,_,neg⟩ x hx y hy
  have sole (z : J) (hit : k z = peak) : z = j := by
    by_contra bad
    have lt : k z < k j := by exact_mod_cast (ok j ((codes j).mp neg)).2 z bad
    exact (upper j).not_gt (hit ▸ lt)
  exact (sole x hx).trans (sole y hy).symm

/-- Opposite signs exchanged at a tie pass the original test but
fail the strict test. Keeping the signs passes both. With distinct
parameters, reversing just the unique maximum passes. -/
theorem uniqueM_replay :
    let tie := fun _ : Bool => (2 : ℚ)
    let exchange := fun i => -strictCode i
    (runM [false,true] 1 3 tie strictCode exchange).out.2 = true ∧
    (uniqueM [false,true] 1 3 tie strictCode exchange).out = false ∧
    (uniqueM [false,true] 1 3 tie strictCode strictCode).out = true ∧
    (uniqueM [false,true] 1 3 pairQ strictCode (fun _ => -1)).out = true ∧
    (uniqueM [false,true] 1 3 pairQ strictCode (fun _ => 1)).out = false := by
  decide +kernel

assert_kernel_only uniqueM_replay
assert_kernel_only uniqueM_steps
assert_kernel_only uniqueM_signs

end TetraStereo.Combinatorics.Universal.Flip.Fan
