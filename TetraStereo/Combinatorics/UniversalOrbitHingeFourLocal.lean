import TetraStereo.Combinatorics.UniversalOrbitHingeFourLift

/-!
# Local validity of independent squared-length perturbations

At the regular tetrahedron the four length coordinates may vary
independently. A width of zero restricts its coordinate to the
corresponding coordinate hyperplane. Any additional open condition
true of that exact tetrahedron persists locally.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

open HexagonCage

variable {p q : Fin 4 → V} {a b : ℝ}

open Filter Set
open scoped Topology

def held (e : Width) (u : Row) : Prop :=
  (0 < e.a ∨ u.1 = 0) ∧ (0 < e.b ∨ u.2.1 = 0) ∧
  (0 < e.c ∨ u.2.2.1 = 0) ∧ (0 < e.d ∨ u.2.2.2 = 0)

theorem continuous_encoded : Continuous (fun u => encode (lift u)) := by
  apply continuous_pi
  rintro ⟨i,j⟩
  exact (PiLp.continuous_apply 2 _ j).comp ((continuous_apply i).comp continuous_lift)

private theorem injective_near : ∀ᶠ u in 𝓝 (0 : Row), Function.Injective (lift u) := by
  unfold Function.Injective
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases e : i = j
  · exact Eventually.of_forall fun _ _ => e
  have c := (((continuous_apply i).comp continuous_lift).sub
    ((continuous_apply j).comp continuous_lift)).norm.pow 2
  have h : 0 < ‖lift 0 i - lift 0 j‖^2 := by rw [regular_lift,regular i j e]; norm_num
  refine (c.continuousAt.eventually (lt_mem_nhds h)).mono fun u hu same => ?_
  change 0 < ‖lift u i - lift u j‖^2 at hu
  rw [same,sub_self,norm_zero] at hu
  norm_num at hu

private theorem under {t : ℚ} (n : 0 ≤ t) {f : Row → ℝ} (c : Continuous f) (z : f 0 = 0) :
    ∀ᶠ u in 𝓝 (0 : Row), (0 < t ∨ f u = 0) → |f u| ≤ t := by
  rcases n.eq_or_lt with r|r
  · subst t
    exact Eventually.of_forall fun u h => by simp [h.resolve_left (lt_irrefl _)]
  have g : |f 0| < (t:ℝ) := by rw [z,abs_zero]; exact_mod_cast r
  exact (c.abs.continuousAt.eventually (gt_mem_nhds g)).mono fun _ h _ => le_of_lt h

private theorem to_length {d x r : ℝ} (n : 0 ≤ d) (eq : d^2 = 1+x) (b : |x| ≤ r) :
    |d-1| ≤ r := by
  rw [abs_le] at b ⊢
  constructor
  · rcases le_total d 1 with l|l
    · linarith only [eq,b.1,mul_nonneg n (sub_nonneg.mpr l)]
    linarith only [b.1,b.2,l]
  rcases le_total d 1 with l|l
  · linarith only [b.1,b.2,l]
  linarith only [eq,b.2,mul_nonneg n (sub_nonneg.mpr l)]

theorem local_room {e : Width} (v : e.Valid) (S : Set Config)
    (h : S ∈ 𝓝 (chart (0,0))) :
    ∀ᶠ u in 𝓝 (0 : Row), held e u → Ready u ∧ encode (lift u) ∈ room e ∩ S := by
  have close : ∀ᶠ u in 𝓝 (0 : Row), encode (lift u) ∈ S := by
    apply continuous_encoded.continuousAt.preimage_mem_nhds
    rwa [regular_lift]
  filter_upwards [near_ready,injective_near,close,under v.1 (f := fun u => u.1)
    (by fun_prop) rfl,under v.2.1 (f := fun u => u.2.1) (by fun_prop) rfl,
    under v.2.2.1 (f := fun u => u.2.2.1) (by fun_prop) rfl,
    under v.2.2.2 (f := fun u => u.2.2.2) (by fun_prop) rfl] with u hu inj hs f g i j quiet
  obtain ⟨a,b,c,d⟩ := hu.lengths
  exact ⟨hu,in_room.mpr ⟨inj,to_length (norm_nonneg _) a (f quiet.1),
    to_length (norm_nonneg _) b (g quiet.2.1),to_length (norm_nonneg _) c (i quiet.2.2.1),
    to_length (norm_nonneg _) d (j quiet.2.2.2)⟩,hs⟩

assert_kernel_only continuous_encoded
assert_kernel_only local_room
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
