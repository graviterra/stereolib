import TetraStereo.Combinatorics.UniversalMolResonancePhaseMatrices

/-!
# Extending exchange bounds from seven rays

Three cones cover all nonnegative couplings. Each has four extremal rays
and can be split into two simplicial cones. Every fixed trial vector
defines a linear form in the three exchanges, so inequalities on the
rays extend to the corresponding cones.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

noncomputable def Form (a b c x y z : ℝ) := a*x + b*y + c*z

theorem cone_cases (x y z : ℝ) :
    (x ≤ y ∧ z ≤ x+2*y) ∨ (y ≤ x ∧ z ≤ 3*x) ∨ (x+2*y ≤ z ∧ 3*x ≤ z) := by
  rcases le_total x y with h | h
  · rcases le_total z (x+2*y) with l | l
    · exact Or.inl ⟨h,l⟩
    exact Or.inr (Or.inr ⟨l,by linarith⟩)
  · rcases le_total z (3*x) with l | l
    · exact Or.inr (Or.inl ⟨h,l⟩)
    exact Or.inr (Or.inr ⟨by linarith,l⟩)

theorem coneA {a b c x y z : ℝ}
    (hx : 0 ≤ x) (_hy : 0 ≤ y) (hz : 0 ≤ z)
    (xy : x ≤ y) (zl : z ≤ x+2*y)
    (r1 : 0 ≤ Form a b c 0 1 0) (r2 : 0 ≤ Form a b c 0 1 2)
    (r3 : 0 ≤ Form a b c 1 1 3) (r4 : 0 ≤ Form a b c 1 1 0) :
    0 ≤ Form a b c x y z := by
  rcases le_total z (3*x) with h | h
  · have u := mul_nonneg (sub_nonneg.mpr xy) r1
    have v := mul_nonneg hz r3
    have w := mul_nonneg (sub_nonneg.mpr h) r4
    unfold Form at u v w ⊢
    linarith only [u,v,w]
  · have u := mul_nonneg (sub_nonneg.mpr zl) r1
    have v := mul_nonneg (sub_nonneg.mpr h) r2
    have w := mul_nonneg hx r3
    unfold Form at u v w ⊢
    linarith only [u,v,w]

theorem coneB {a b c x y z : ℝ}
    (_hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (xy : y ≤ x) (zl : z ≤ 3*x)
    (r1 : 0 ≤ Form a b c 1 0 0) (r2 : 0 ≤ Form a b c 1 0 3)
    (r3 : 0 ≤ Form a b c 1 1 3) (r4 : 0 ≤ Form a b c 1 1 0) :
    0 ≤ Form a b c x y z := by
  rcases le_total z (3*y) with h | h
  · have u := mul_nonneg (sub_nonneg.mpr xy) r1
    have v := mul_nonneg hz r3
    have w := mul_nonneg (sub_nonneg.mpr h) r4
    unfold Form at u v w ⊢
    linarith only [u,v,w]
  · have u := mul_nonneg (sub_nonneg.mpr zl) r1
    have v := mul_nonneg (sub_nonneg.mpr h) r2
    have w := mul_nonneg hy r3
    unfold Form at u v w ⊢
    linarith only [u,v,w]

theorem coneC {a b c x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (_hz : 0 ≤ z)
    (xy : x+2*y ≤ z) (zl : 3*x ≤ z)
    (r1 : 0 ≤ Form a b c 0 0 1) (r2 : 0 ≤ Form a b c 1 0 3)
    (r3 : 0 ≤ Form a b c 1 1 3) (r4 : 0 ≤ Form a b c 0 1 2) :
    0 ≤ Form a b c x y z := by
  rcases le_total x y with h | h
  · have u := mul_nonneg (sub_nonneg.mpr xy) r1
    have v := mul_nonneg hx r3
    have w := mul_nonneg (sub_nonneg.mpr h) r4
    unfold Form at u v w ⊢
    linarith only [u,v,w]
  · have u := mul_nonneg (sub_nonneg.mpr zl) r1
    have v := mul_nonneg (sub_nonneg.mpr h) r2
    have w := mul_nonneg hy r3
    unfold Form at u v w ⊢
    linarith only [u,v,w]

private theorem margin {p q r t : ℝ} (a : 0 < p) (b : 0 < q) (c : 0 < r) (d : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ 5*δ ≤ p ∧ 5*δ ≤ q ∧ 5*δ ≤ r ∧ 5*δ ≤ t := by
  let m := min (min p q) (min r t)
  have hm : 0 < m := lt_min (lt_min a b) (lt_min c d)
  have u : m ≤ min p q := min_le_left _ _
  have v : m ≤ min r t := min_le_right _ _
  refine ⟨m/5,by linarith,?_⟩
  rw [show 5*(m/5) = m by ring]
  exact ⟨(le_min_iff.mp u).1,(le_min_iff.mp u).2,(le_min_iff.mp v).1,(le_min_iff.mp v).2⟩

theorem coneA_pos {a b c x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (xy : x ≤ y) (zl : z ≤ x+2*y) (hne : 0 < x+y+z)
    (r1 : 0 < Form a b c 0 1 0) (r2 : 0 < Form a b c 0 1 2)
    (r3 : 0 < Form a b c 1 1 3) (r4 : 0 < Form a b c 1 1 0) :
    0 < Form a b c x y z := by
  obtain ⟨δ,d,p,q,r,t⟩ := margin r1 r2 r3 r4
  have bound := coneA (a := a-δ) (b := b-δ) (c := c-δ) hx hy hz xy zl
  unfold Form at bound p q r t ⊢
  have low := bound (by linarith only [p,d]) (by linarith only [q,d])
    (by linarith only [r,d]) (by linarith only [t,d])
  linarith only [low,mul_pos d hne]

theorem coneB_pos {a b c x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (xy : y ≤ x) (zl : z ≤ 3*x) (hne : 0 < x+y+z)
    (r1 : 0 < Form a b c 1 0 0) (r2 : 0 < Form a b c 1 0 3)
    (r3 : 0 < Form a b c 1 1 3) (r4 : 0 < Form a b c 1 1 0) :
    0 < Form a b c x y z := by
  obtain ⟨δ,d,p,q,r,t⟩ := margin r1 r2 r3 r4
  have bound := coneB (a := a-δ) (b := b-δ) (c := c-δ) hx hy hz xy zl
  unfold Form at bound p q r t ⊢
  have low := bound (by linarith only [p,d]) (by linarith only [q,d])
    (by linarith only [r,d]) (by linarith only [t,d])
  linarith only [low,mul_pos d hne]

theorem coneC_pos {a b c x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (xy : x+2*y ≤ z) (zl : 3*x ≤ z) (hne : 0 < x+y+z)
    (r1 : 0 < Form a b c 0 0 1) (r2 : 0 < Form a b c 1 0 3)
    (r3 : 0 < Form a b c 1 1 3) (r4 : 0 < Form a b c 0 1 2) :
    0 < Form a b c x y z := by
  obtain ⟨δ,d,p,q,r,t⟩ := margin r1 r2 r3 r4
  have bound := coneC (a := a-δ) (b := b-δ) (c := c-δ) hx hy hz xy zl
  unfold Form at bound p q r t ⊢
  have low := bound (by linarith only [p,d]) (by linarith only [q,d])
    (by linarith only [r,d]) (by linarith only [t,d])
  linarith only [low,mul_pos d hne]

assert_kernel_only cone_cases
assert_kernel_only coneA
assert_kernel_only coneB
assert_kernel_only coneC
assert_kernel_only coneA_pos
assert_kernel_only coneB_pos
assert_kernel_only coneC_pos

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
