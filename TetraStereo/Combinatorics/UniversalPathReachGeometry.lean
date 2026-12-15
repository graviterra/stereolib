import TetraStereo.Combinatorics.UniversalPathReachSupport
import TetraStereo.Combinatorics.UniversalPathGeometry

/-!
# Sparse local recovery with and without hand comparisons

The geometric hypotheses refer only to the indicated reference pose.
A competing pose is allowed to be degenerate. For full radius-three
observations, nonzero reference volumes transfer along the local plan.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Reach

open HexagonStrip HexagonCage Atlas.Height
open scoped InnerProductSpace
noncomputable section

variable {I : Type} {E : I → I → Prop} {p q : I → V} {v : ℕ → I}
  {n i : ℕ} {r : ℕ → Finset ℕ} {f : ℕ → Brace}

theorem same_refl (p q : I → V) (x : I) : Same p q x x := by
  simp [Same,table]

theorem sparse_four (lists : Lists v n) (plan : Plan n r) (bases : PlanBases (Solid p) v n r)
    (read : ReadPlan (Same p q) v n r) : table p = table q :=
  funext fun i => funext fun j =>
    by_order (same_refl p q) (same_sym p q) (rule p q) lists plan bases read i j

theorem local_four (sym : ∀ x y, E x y → E y x) (ord : Prefix E v n)
    (lists : Lists v n) (uniq : Unique v n) (size : 4 ≤ n)
    (free : ∀ a b c d, Distinct4 a b c d → Solid p a b c d) :
    ∃ r, Plan n r ∧ ReadPlan (Near E 4) v n r ∧ KeepsBonds E v n r ∧
      (selected n r).card = 4*n-10 ∧
      ∀ q : I → V, ReadPlan (Same p q) v n r → table p = table q := by
  obtain ⟨s,plan,near,keep,count,bases,_⟩ := connected_order sym ord lists uniq size free
  exact ⟨s,plan,near,keep,count,fun _ => sparse_four lists plan bases⟩

private theorem positive {a b c : V} (h : det a b c ≠ 0) :
    0 < ⟪a,a⟫_ℝ * ⟪b,b⟫_ℝ - ⟪a,b⟫_ℝ * ⟪b,a⟫_ℝ := by
  let x := a 1*b 2-a 2*b 1
  let y := a 2*b 0-a 0*b 2
  let z := a 0*b 1-a 1*b 0
  have eq : ⟪a,a⟫_ℝ * ⟪b,b⟫_ℝ - ⟪a,b⟫_ℝ * ⟪b,a⟫_ℝ = x^2+y^2+z^2 := by
    simp only [PiLp.inner_apply]
    simp [Fin.sum_univ_succ,x,y,z]
    ring
  have value : det a b c = x*c 0 + y*c 1 + z*c 2 := by
    unfold det x y z
    ring
  rw [eq]
  by_contra! le
  have zero : x = 0 ∧ y = 0 ∧ z = 0 := by
    refine ⟨sq_eq_zero_iff.mp ?_,sq_eq_zero_iff.mp ?_,sq_eq_zero_iff.mp ?_⟩ <;>
      linarith only [le,sq_nonneg x,sq_nonneg y,sq_nonneg z]
  apply h
  simp [value,zero.1,zero.2.1,zero.2.2]

theorem area_of_solid {a b c d : I} (solid : Solid p a b c d) : 0 < area p a b c :=
  positive (a := p b-p a) (b := p c-p a) (c := p d-p a) solid

def tip (p : I → V) (v : ℕ → I) (u : Brace) (i : ℕ) :=
  vol p (v u.a) (v u.b) (v u.c) (v i)

def References (p : I → V) (v : ℕ → I) (n : ℕ) (f : ℕ → Brace) :=
  ∀ i < n, 4 ≤ i → tip p v (f i) (f i).d ≠ 0

def handBit (p : I → V) (v : ℕ → I) (u : Brace) (i : ℕ) :=
  decide (0 < tip p v u i * tip p v u u.d)

theorem sparse_three (lists : Lists v n) (plan : Plan3 n r f) (ref : References p v n f)
    (read : ReadPlan (Same p q) v n r)
    (hands : ∀ i < n, 4 ≤ i → handBit p v (f i) i = handBit q v (f i) i) :
    table p = table q := by
  have ok : Compare (Solid p) (Seam p q) v n f := by
    intro j hj le
    have good : Solid p (v (f j).a) (v (f j).b) (v (f j).c) (v (f j).d) := ref j hj le
    exact ⟨good,area_of_solid good,hands j hj le⟩
  exact funext fun a => funext fun b => by_signed_order (same_refl p q) (same_sym p q)
    (rule p q) (rule3 p q) lists plan ok read a b

theorem refs_of_free (free : ∀ a b c d, Distinct4 a b c d → Solid p a b c d)
    (uniq : Unique v n) (plan : Plan3 n r f) : References p v n f := by
  intro j hj le
  obtain ⟨eq,early,fresh⟩ := plan.2 j hj le
  obtain ⟨sub,count⟩ := plan.1 j hj
  rw [eq,Brace.tips,min_eq_right (by omega)] at count
  have distinct : (f j).a ≠ (f j).b ∧ (f j).a ≠ (f j).c ∧ (f j).b ≠ (f j).c := by
    grind [Finset.card_insert_le,Finset.card_singleton]
  have lt (t : ℕ) (h : t ∈ r j) := (Finset.mem_range.mp (sub h)).trans hj
  have ha := lt (f j).a (by simp [eq,Brace.tips])
  have hb := lt (f j).b (by simp [eq,Brace.tips])
  have hc := lt (f j).c (by simp [eq,Brace.tips])
  have hd := early.trans hj
  simp only [eq,Brace.tips,Finset.mem_insert,Finset.mem_singleton,not_or] at fresh
  apply free
  exact ⟨mt (uniq _ _ ha hb) distinct.1,mt (uniq _ _ ha hc) distinct.2.1,
    mt (uniq _ _ ha hd) (Ne.symm fresh.1),mt (uniq _ _ hb hc) distinct.2.2,
    mt (uniq _ _ hb hd) (Ne.symm fresh.2.1),mt (uniq _ _ hc hd) (Ne.symm fresh.2.2)⟩

theorem local_three (sym : ∀ x y, E x y → E y x) (ord : Prefix E v n)
    (lists : Lists v n) (uniq : Unique v n) (size : 4 ≤ n)
    (free : ∀ a b c d, Distinct4 a b c d → Solid p a b c d) :
    ∃ r f, Plan3 n r f ∧ ReadPlan (Near E 3) v n r ∧ LocalComparisons E v n f ∧
      (selected n r).card = 3*n-6 ∧ (comparisonSites n).card = n-4 ∧
      ∀ q : I → V, ReadPlan (Same p q) v n r →
        (∀ i < n, 4 ≤ i → handBit p v (f i) i = handBit q v (f i) i) → table p = table q := by
  obtain ⟨s,g,plan,near,comp⟩ := signed_plan sym ord
  obtain ⟨links,bits⟩ := signed_count plan size
  exact ⟨s,g,plan,near,comp,links,bits,fun _ =>
    sparse_three lists plan (refs_of_free free uniq plan)⟩

assert_kernel_only sparse_four
assert_kernel_only local_four
assert_kernel_only area_of_solid
assert_kernel_only sparse_three
assert_kernel_only refs_of_free
assert_kernel_only local_three
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Reach
