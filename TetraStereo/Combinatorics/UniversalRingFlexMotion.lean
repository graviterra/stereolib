import TetraStereo.Combinatorics.UniversalRingFlexLink
import TetraStereo.Combinatorics.UniversalRingFlexSpread
import TetraStereo.Combinatorics.UniversalRingFlexBend
import TetraStereo.Combinatorics.UniversalRingBoundaryMetric

/-! # Propagating one bend around an exact linkage

Only one site changes at a time. The length constraints are equalities,
and all previously achieved strict inequalities can be retained.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex
open HexagonStrip Filter Topology Set
open scoped InnerProductSpace
noncomputable section

variable {I : Type} {bond : I → I → Prop} {p q : I → V} {i : I}

def Locked (bond : I → I → Prop) (p q : I → V) :=
  ∀ i j, bond i j → table q (i,j) = table p (i,j)

def Bent (bond : I → I → Prop) (p : I → V) (i : I) :=
  ∃ a b, (∀ j, bond i j ↔ j = a ∨ j = b) ∧ Triangle (p i) (p a) (p b)

def General (p : I → V) :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Triangle (p i) (p j) (p k)

theorem keep_triangles [Fintype I] (p : I → V) :
    ∀ᶠ q in 𝓝 p, ∀ i j k, Triangle (p i) (p j) (p k) → Triangle (q i) (q j) (q k) := by
  simp only [eventually_all]
  intro i j k h
  exact triangle_stays (continuous_apply i) (continuous_apply j) (continuous_apply k) h

theorem keep_injective [Fintype I] (hp : Function.Injective p) :
    ∀ᶠ q in 𝓝 p, Function.Injective q := by
  have e : ∀ᶠ q in 𝓝 p, ∀ i j, i ≠ j → q i ≠ q j := by
    simp only [eventually_all]
    intro i j h
    exact (isClosed_eq (continuous_apply i) (continuous_apply j)).isOpen_compl.mem_nhds
      (show p i ≠ p j from hp.ne h)
  exact e.mono fun _ k _ _ eq => Classical.byContradiction fun ne => k _ _ ne eq

theorem Link.transfer {x : V} (L : Link bond) (h : Locked bond p q)
    (move : ∀ j, bond i j → ‖x-q j‖^2 = ‖q i-q j‖^2)
    [DecidableEq I] : Locked bond p (Function.update q i x) := by
  have t (j : I) (hj : bond i j) :
      table (Function.update q i x) (i,j) = table p (i,j) := by
    rw [← h i j hj]
    by_cases e : j = i
    · subst j; simp [table]
    simpa [table,Function.update_of_ne e] using move j hj
  intro a b ab
  by_cases ha : a = i
  · subst a; exact t b ab
  by_cases hb : b = i
  · subst b
    simpa only [table,norm_sub_rev (Function.update q i x i) (Function.update q i x a),
      norm_sub_rev (p i) (p a)] using t a (L.symm ab)
  simpa only [table,Function.update_of_ne ha,Function.update_of_ne hb] using h a b ab

theorem Link.displace (L : Link bond) (h : Locked bond p q)
    (test : V → Prop)
    (works : ∃ᶠ x in 𝓝 (q i), (∀ j, bond i j → ‖x-q j‖^2 = ‖q i-q j‖^2) ∧ test x) :
    ∃ᶠ r in 𝓝 q, Locked bond p r ∧ (∀ j, j ≠ i → r j = q j) ∧ test (r i) := by
  classical
  have ct : Continuous (fun x : V => Function.update q i x) :=
    continuous_const.update i continuous_id
  have lim : Tendsto (fun x : V => Function.update q i x) (𝓝 (q i)) (𝓝 q) := by
    simpa using ct.continuousAt (x := q i) |>.tendsto
  apply lim.frequently
  exact works.mono fun x z =>
    ⟨L.transfer h z.1,fun _ ne => Function.update_of_ne ne _ _,by simpa using z.2⟩

theorem Link.line {j k : I} (L : Link bond) (h : Locked bond p q)
    (inj : Function.Injective q) (bent : Bent bond q i)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (bad : ¬ Triangle (q i) (q j) (q k)) :
    ∃ᶠ r in 𝓝 q, Locked bond p r ∧ Triangle (r i) (r j) (r k) := by
  obtain ⟨a,b,e,t⟩ := bent
  have works := (repair_line t (inj.ne jk) bad).mono
    (q := fun x => (∀ l, bond i l → ‖x-q l‖^2 = ‖q i-q l‖^2) ∧ Triangle x (q j) (q k))
    (by
      rintro x ⟨u,v,w⟩
      refine ⟨fun l bl => ?_,w⟩
      rcases (e l).mp bl with rfl|rfl
      · exact u
      · exact v)
  apply (L.displace h _ works).mono
  rintro r ⟨z,f,m⟩
  exact ⟨z,by rw [f j ij.symm,f k ik.symm]; exact m⟩

assert_kernel_only keep_triangles
assert_kernel_only keep_injective
assert_kernel_only Link.transfer
assert_kernel_only Link.displace
assert_kernel_only Link.line

end
end TetraStereo.Combinatorics.RingBoundary.Flex
