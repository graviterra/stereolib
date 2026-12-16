import TetraStereo.Combinatorics.UniversalMolMirrorRegister

/-!
# Mirror registration for an arbitrary nonempty position family

A first anchor may always be prescribed. If possible add any site with
a different position, then any site off the resulting line. Missing
anchors are filled by repetition. For a line or a point the ambient
motion can fail to be unique, but the image of every input site is still
forced under every placement of the anchors.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror
open HexagonStrip MolIdeal
open scoped InnerProductSpace
open private gram from TetraStereo.Combinatorics.UniversalMolMirrorFrame

private theorem along {a b x : V} (h : ¬Good a b x) :
    ‖b-a‖^2 • (x-a) = ⟪b-a,x-a⟫_ℝ • (b-a) := by
  rw [Good,← cp_norm,add_sub_cancel_right,not_ne_iff] at h
  have z := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  have e := triple_cp (b-a) (b-a) (x-a)
  rw [z,show cp (b-a) 0 = 0 by ext i; fin_cases i <;> simp [cp],
    real_inner_self_eq_norm_sq] at e
  exact (sub_eq_zero.mp e.symm).symm

/-- Two distances determine a point known to lie on the line of the two
anchors. There is no assumption on the alternative point. -/
theorem line_unique {a b x y : V} (ne : b ≠ a) (h : ¬Good a b x)
    (l : ‖x-a‖^2 = ‖y-a‖^2) (r : ‖x-b‖^2 = ‖y-b‖^2) : x = y := by
  rw [norm_sub_rev x a,norm_sub_rev y a] at l
  rw [norm_sub_rev x b,norm_sub_rev y b] at r
  have same : ⟪b-a,x-a⟫_ℝ = ⟪b-a,y-a⟫_ℝ := gram rfl l r
  have t : Triangle a b y a b x := ⟨rfl,l.symm,r.symm⟩
  have k : ¬Good a b y := fun g => h (t.good g)
  have nz := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))
  suffices e : x-a = y-a from sub_left_inj.mp e
  apply smul_right_injective V nz
  dsimp only
  rw [along h,along k,same]

variable {I : Type} {p : I → V} {a b c : I}

/-- Every improper placement of the anchors has the indicated action on
the whole source family. No labels are required in the target space. -/
def Determines (p : I → V) (a b c : I) : Prop :=
  ∀ g, Michel.improper g → ∀ i y,
    Reads (p a) (p b) (p c) (g (p a)) (g (p b)) (g (p c)) (p i) y ↔ g (p i) = y

theorem good_determines (h : Good (p a) (p b) (p c)) : Determines p a b c := by
  intro g iso i y
  have t := triangle_of_improper iso (rfl : g (p a) = _) (rfl : g (p b) = _) (rfl : g (p c) = _)
  obtain ⟨f,_,e⟩ := register h t
  have m : f (p i) = g (p i) :=
    (e ..).mp (reads_of_improper iso rfl rfl rfl rfl)
  rw [e,m]

theorem line_determines (ne : p b ≠ p a) (h : ∀ i, ¬Good (p a) (p b) (p i)) :
    Determines p a b c := by
  intro g iso i y
  refine ⟨fun r => ?_,reads_of_improper iso rfl rfl rfl⟩
  have d := reads_of_improper iso (rfl : g (p a) = _) (rfl : g (p b) = _)
    (rfl : g (p c) = _) (rfl : g (p i) = _)
  have t := triangle_of_improper iso (rfl : g (p a) = _) (rfl : g (p b) = _) (rfl : g (p i) = _)
  have rev : Triangle (g (p a)) (g (p b)) (g (p i)) (p a) (p b) (p i) :=
    ⟨t.1.symm,t.2.1.symm,t.2.2.symm⟩
  exact line_unique (iso.1.injective.ne ne) (fun u => h i (rev.good u))
    (d.1.symm.trans r.1) (d.2.1.symm.trans r.2.1)

theorem point_determines (h : ∀ i, p i = p a) : Determines p a b c := by
  intro g iso i y
  refine ⟨fun r => ?_,reads_of_improper iso rfl rfl rfl⟩
  have d := r.1
  rw [h i,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at d
  rw [h i]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp d.symm))).symm

theorem choose_frame_pair (ne : p b ≠ p a) : ∃ c, Determines p a b c := by
  by_cases h : ∃ c, Good (p a) (p b) (p c)
  · obtain ⟨c,k⟩ := h
    exact ⟨c,good_determines k⟩
  exact ⟨b,line_determines ne (fun i x => h ⟨i,x⟩)⟩

theorem choose_frame_at (p : I → V) (a : I) : ∃ b c, Determines p a b c := by
  by_cases h : ∃ b, p b ≠ p a
  · obtain ⟨b,k⟩ := h
    exact ⟨b,choose_frame_pair k⟩
  push Not at h
  exact ⟨a,a,point_determines h⟩

theorem Determines.place (h : Determines p a b c) {A B C : V}
    (t : Triangle (p a) (p b) (p c) A B C) :
    ∃ g, Michel.improper g ∧ ∀ i y, Reads (p a) (p b) (p c) A B C (p i) y ↔ g (p i) = y := by
  obtain ⟨g,iso,rfl,rfl,rfl⟩ := t.place
  exact ⟨g,iso,h g iso⟩

theorem choose_frame {I : Type} [Nonempty I] (p : I → V) :
    ∃ a b c : I, ∀ A B C : V, Triangle (p a) (p b) (p c) A B C →
      ∃ g, Michel.improper g ∧ ∀ i y, Reads (p a) (p b) (p c) A B C (p i) y → g (p i) = y := by
  obtain ⟨a⟩ := ‹Nonempty I›
  obtain ⟨b,c,h⟩ := choose_frame_at p a
  refine ⟨a,b,c,fun A B C t => ?_⟩
  obtain ⟨g,iso,e⟩ := h.place t
  exact ⟨g,iso,fun i y => (e i y).mp⟩

assert_kernel_only line_unique
assert_kernel_only good_determines
assert_kernel_only line_determines
assert_kernel_only point_determines
assert_kernel_only choose_frame_pair
assert_kernel_only choose_frame_at
assert_kernel_only Determines.place
assert_kernel_only choose_frame
end TetraStereo.Combinatorics.UniversalStereo.MolMirror
