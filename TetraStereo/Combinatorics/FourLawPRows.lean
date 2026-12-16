import TetraStereo.Combinatorics.FourLawPTransferTwo

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {n : ℕ} [NeZero n]

namespace Select
variable {x y : ZMod n → Bool} {k l : ℕ}

/-- Two unlabelled rows are determined by their column sums and the
full matrix of second moments, even for an infinite index type. -/
theorem two_rows {I : Type} (A B C D : I → ℝ)
    (sum : ∀ i, A i+B i = C i+D i)
    (cross : ∀ i j, A i*A j + B i*B j = C i*C j + D i*D j) :
    A = C ∨ A = D := by
  by_cases h : ∀ i, A i = C i
  · exact .inl (funext h)
  push Not at h
  obtain ⟨i,hi⟩ := h
  have p : (A i-C i)*(A i-D i) = 0 := by
    have e := cross i i
    rw [show B i = C i + D i - A i by linarith [sum i]] at e
    linarith
  have ad := sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr hi))
  have bc : B i = C i := by linarith [sum i]
  right
  funext j
  have e := cross i j
  rw [bc,← ad,show B j = C j + D j - A j by linarith [sum j]] at e
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (A i-C i)*(A j-D j) = 0 by linarith)).resolve_left
  exact sub_ne_zero.mpr hi

variable {a b : (ZMod n)ˣ} {f : Signal n}

theorem recover (t : Tie8 x y) (cost : Test 2 f) (s : Picks f x a b) :
    ∃ u : (ZMod n)ˣ, ∀ L : List (ZMod n), L.length ≤ 3 → read L a x = read L u y := by
  obtain ⟨c,d,r⟩ := transfer t cost s
  let vec (i : (ZMod n)ˣ) (w : ZMod n → Bool) (L : Channel n 3) := read L.val i w
  have h := two_rows (vec a x) (vec b x) (vec c y) (vec d y)
    (fun L => selected t cost s r (at_offsets L.val L.property) (by decide))
    (fun L M => selected t cost s r
      ((at_offsets L.val L.property).mul (at_offsets M.val M.property)) le_rfl)
  rcases h with h|h
  · exact ⟨c,fun L hL => congrFun h ⟨L,hL⟩⟩
  exact ⟨d,fun L hL => congrFun h ⟨L,hL⟩⟩

theorem registered (ht : TranslationBound n 3)
    (t : Tie8 x y) (cost : Test 2 f) (s : Picks f x a b) : x ∈ views y := by
  obtain ⟨u,h⟩ := recover t cost s
  obtain ⟨i,e⟩ := ht (step 0 a x) (step 0 u y) h
  apply has_view.mpr
  refine ⟨i*u.val,a⁻¹*u,Or.inl ?_⟩
  funext j
  have g := congrFun e (j * (a⁻¹).val)
  simpa [step,add_mul,mul_assoc] using g

assert_kernel_only two_rows
assert_kernel_only registered

end Select

end Spectral

end Law

end
end TetraStereo.Four
