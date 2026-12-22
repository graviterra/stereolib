import TetraStereo.Combinatorics.FourLawYTransfer

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {n : ℕ} [NeZero n] {x y : Word n} {A B S : Finset (ZMod n)} {f q : Scalar n}

theorem reduce_list (L : List (ZMod n)) (z : Word n) :
    mono L z = allUp L.toFinset z := by
  induction L with
  | nil => simp [mono,allUp]
  | cons a L ih =>
    change raw a z * mono L z = _
    rw [ih, List.toFinset_cons, ← singleton_union, join]
    simp [allUp]

/-- A first disagreement in oriented monomial sums. -/
structure First (x y : Word n) (S : Finset (ZMod n)) : Prop where
  diff : total (allUp S) x ≠ total (allUp S) y
  agree : ∀ T : Finset (ZMod n), T.card < S.card → total (allUp T) x = total (allUp T) y

theorem First.lower (h : First x y S) {d : ℕ} (lt : d < S.card) (o : Order raw d f) :
    total f x = total f y := by
  apply generate o (fun g => total g x = total g y)
  · intro u v i j
    simpa only [total,sum_add_distrib] using congrArg₂ (· + ·) i j
  · intro u v i j
    simpa only [total,sum_sub_distrib] using congrArg₂ (· - ·) i j
  intro c L le
  have a := h.agree L.toFinset (lt_of_le_of_lt (L.toFinset_card_le.trans le) lt)
  simpa only [total,reduce_list,mul_sum] using congrArg (c * ·) a

theorem starts (t : Tie6 x y) (bad : x ∉ views y) : ∃ U, First x y U ∧ 7 ≤ U.card := by
  have pos : 0 < total (allUp (ones x)) x := by
    apply sum_pos' (fun _ _ => prod_nonneg fun i _ => by unfold raw; split <;> norm_num)
    have e : place x (1,0) = x := by funext i; simp [place,step]
    exact ⟨(1,0),mem_univ _,by rw [e,match_self]; norm_num⟩
  have zero : total (allUp (ones x)) y = 0 := by
    refine sum_eq_zero fun u _ => ?_
    by_contra nz
    have w : wt x = wt (place y u) := t.same.trans (wt_step y _ _).symm
    exact bad (has_view.mpr ⟨u.2,u.1,.inl (match_unique w nz)⟩)
  let P := fun m : ℕ => ∃ U : Finset (ZMod n), U.card = m ∧ total (allUp U) x ≠ total (allUp U) y
  have ex : ∃ m, P m := ⟨_,ones x,rfl,by rw [zero]; exact pos.ne'⟩
  obtain ⟨U,hu,ne⟩ := Nat.find_spec ex
  refine ⟨U,⟨ne,fun T lt => ?_⟩,?_⟩
  · by_contra fail
    rw [hu] at lt
    exact Nat.find_min ex lt ⟨T,rfl,fail⟩
  · by_contra! low
    exact ne (total_eq t ((match_order _).raise (by omega)))

assert_kernel_only First.lower
assert_kernel_only starts

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Seven
