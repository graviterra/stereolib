import TetraStereo.Combinatorics.FourLayers

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

theorem view_eq {x : ZMod n → Bool} (a : x ∈ views w) (k : ℕ) :
    scans k x = scans k w := by
  rw [equivalence]
  intro f _ stable
  obtain ⟨u,d,rfl|rfl⟩ := has_view.mp a
  · exact stable.affine u d _
  rw [stable.blind,stable.affine]

theorem self_mem (u : ZMod n → Bool) : u ∈ views u :=
  has_view.mpr ⟨0,1,Or.inl (by funext i; simp [step])⟩

theorem project_scans {l : ℕ} (h : l ≤ k) (e : scans k w = scans k v) :
    scans l w = scans l v := by
  funext t
  exact congrFun e (⟨t.val,t.property.1.trans h,t.property.2⟩ : Offsets n k)

/-- Isolating a word only inside its already measured class is sufficient.
    The separator may have either sign and need not be invariant. -/
theorem isolate {f : Scalar n} (hf : Order raw k f) (nz : f w ≠ 0)
    (one : ∀ x, scans k w = scans k x → f x ≠ 0 → x = w)
    (eq : scans k w = scans k v) : w ∈ views v := by
  have a := unit_pool eq hf
  rw [← views_sum,← views_sum,regroup,regroup] at a
  have sum (u : ZMod n → Bool) (t : scans k w = scans k u) :
      ∑ x, (freq (frames n) (view u) x : ℝ) * f x =
        (freq (frames n) (view u) w : ℝ) * f w := by
    apply sum_eq_single_of_mem _ (mem_univ _)
    intro x _ hx
    by_cases y : 0 < freq (frames n) (view u) x
    · have hit := (hits _ _ _).mp y
      have z : f x = 0 := by
        by_contra bad
        exact hx (one _ (t.trans (view_eq hit _).symm) bad)
      rw [z,mul_zero]
    rw [Nat.eq_zero_of_not_pos y,Nat.cast_zero,zero_mul]
  rw [sum w rfl,sum v eq] at a
  have t : freq (frames n) (view w) w = freq (frames n) (view v) w :=
    Nat.cast_injective (R := ℝ) (mul_right_cancel₀ nz a)
  apply (hits _ _ _).mp
  rw [← t]
  exact (hits _ _ _).mpr (self_mem _)

/-- The global mass removes the residual color ambiguity at cost one,
    which is free at even k. The test need separate only the given weight. -/
theorem layer_isolate (even : Even k) (two : 2 ≤ k)
    {f : Scalar n} (hf : Order raw k f) (nz : f w ≠ 0)
    (one : ∀ x, wt x = wt w → f x ≠ 0 → x = w) :
    scans k w = scans k v ↔ w ∈ views v := by
  refine ⟨fun eq => ?_,fun h => view_eq h _⟩
  let c := wt (flip w)
  let g : Scalar n := fun x => if wt w = c then (1:ℝ) else wt x - c
  have hg : Order raw 1 g := by
    unfold g
    by_cases e : wt w = c
    · simp only [if_pos e];exact (Order.const 1).raise (by decide)
    simp only [if_neg e]
    exact wt_order.sub ((Order.const _).raise (by decide))
  have u : g w ≠ 0 := by
    unfold g
    split
    · exact one_ne_zero
    exact sub_ne_zero.mpr (by assumption)
  refine isolate (hf.mul hg) (mul_ne_zero nz u) ?_ ((parity even).mpr eq)
  intro x ex t
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp t
  apply one x _ a
  rcases wt_layer (project_scans (Nat.le_succ_of_le two) ex) with e|e
  · exact e
  change wt x = c at e
  by_contra bad
  exact b (by simp [g,show wt w ≠ c from fun q => bad (e.trans q.symm),e])

theorem small_color (even : Even k) (two : 2 ≤ k) (size : (ones w).card ≤ k) :
    scans k w = scans k v ↔ w ∈ views v :=
  layer_isolate even two ((match_order _).raise size) (by rw [match_self];exact one_ne_zero)
    (fun _ e t => (match_unique e.symm t).symm)

theorem minority (even : Even k) (two : 2 ≤ k)
    (size : (ones w).card ≤ k ∨ (ones (flip w)).card ≤ k) :
    parityCounts k w = parityCounts k v ↔ w ∈ views v := by
  rw [one_arity even (by omega)]
  rcases size with a|a
  · exact small_color even two a
  refine ⟨fun e => ?_,fun h => view_eq h _⟩
  have b : flip w ∈ views w := has_view.mpr ⟨0,1,Or.inr (by funext i; simp [flip,step])⟩
  exact common b ((small_color even two a).mp ((view_eq b _).trans e))

assert_kernel_only isolate
assert_kernel_only layer_isolate
assert_kernel_only minority

end
end TetraStereo.Four
