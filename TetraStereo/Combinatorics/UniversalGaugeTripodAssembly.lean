import TetraStereo.Combinatorics.UniversalGaugeTripodSpatial
import TetraStereo.Combinatorics.UniversalGaugeChain

/-!
# A common ring and its labelled methyl groups in both frames

Throughout both torsion choices the axial projection of every tip on
site i is 24i−ρ against (1,1,1). This identifies the site regardless of
the arm permutation. The open ball about each center excludes every
scaffold vertex. Labels here cover the polygon and the added methyl
groups only.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

abbrev Site (n : ℕ) := Node (Fin n)
abbrev Scaffold (n : ℕ) := { x : V // x ∈ Ribbon.spatial (Ribbon.loop (22*n)) }
abbrev Labelled (n : ℕ) := Scaffold n ⊕ (Site n × Option Color)

variable {n : ℕ} {ρ : ℝ}

def anchor (x : Site n) : Scaffold n := ⟨foot 2 (place x),Ribbon.foot_mem (place_bound x).le⟩

theorem anchor_injective (n : ℕ) : Function.Injective (@anchor n) := by
  intro x y eq
  have e : foot 2 (place x) = foot 2 (place y) := congrArg Subtype.val eq
  rw [← B_coord,← B_coord] at e
  have t := congrArg Prod.fst (B_injective e)
  simp only [coord] at t
  exact place_injective (by omega)

def methyl (ρ : ℝ) (b : Site n → Bool) (σ : Assignment (Site n)) :
    Site n × Option Color → V
  | (x,none) => center 2 (place x)
  | (x,some c) => center 2 (place x) + ρ • blade (b x) (σ x c)

def assemble (ρ : ℝ) (b : Site n → Bool) (σ : Assignment (Site n)) : Labelled n → V
  | .inl a => a.val
  | .inr u => methyl ρ b σ u

def frameOne (n : ℕ) (ρ : ℝ) : Labelled n → V :=
  assemble ρ (fun x => twist x.2) (fun x => cyclic (shift x.2))

def frameTwo (ρ : ℝ) (σ : Assignment (Site n)) : Labelled n → V :=
  assemble ρ (fun _ => false) σ

theorem frameOne_arm (ρ : ℝ) (x : Site n) (c : Color) :
    frameOne n ρ (.inr (x,some c)) = source ρ (place x) x.2 c := rfl

theorem frameTwo_arm (ρ : ℝ) (σ : Assignment (Site n)) (x : Site n) (c : Color) :
    frameTwo ρ σ (.inr (x,some c)) = tip 2 ρ (place x) (σ x c) := rfl

theorem anchor_bond (ρ : ℝ) (b : Site n → Bool) (σ : Assignment (Site n)) (x : Site n) :
    Ribbon.Bond (assemble ρ b σ (.inr (x,none))) (assemble ρ b σ (.inl (anchor x))) :=
  Ribbon.attachment _

theorem only_anchor (ρ : ℝ) (b : Site n → Bool) (σ : Assignment (Site n)) (x : Site n)
    (a : Scaffold n) :
    Ribbon.Bond (assemble ρ b σ (.inr (x,none))) (assemble ρ b σ (.inl a)) ↔ a = anchor x := by
  constructor
  · exact fun h => Subtype.ext (Ribbon.attachment_unique a.property h)
  rintro rfl
  exact anchor_bond _ _ _ _

private theorem blade_length (b : Bool) (c : Color) : ‖blade b c‖^2 = 3 :=
  turned_sq b (some c)

private theorem blade_injective (b : Bool) : Function.Injective (blade b) := by
  intro c d eq
  by_contra ne
  have h : ⟪blade b c,blade b d⟫_ℝ = -1 :=
    (turned_dot b (some c) (some d)).trans (axis_dot (mt Option.some.inj ne))
  rw [eq,real_inner_self_eq_norm_sq,blade_length] at h
  norm_num at h

theorem center_height (i : ℕ) : ⟪top,center 2 i⟫_ℝ = 24*i := by
  norm_num [top,center,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

theorem arm_height (ρ : ℝ) (i : ℕ) (b : Bool) (c : Color) :
    ⟪top,center 2 i + ρ • blade b c⟫_ℝ = 24*i - ρ := by
  have h : ⟪top,blade b c⟫_ℝ = -1 :=
    (turned_dot b none (some c)).trans (axis_dot (by simp))
  rw [inner_add_right,center_height,real_inner_smul_right,h]
  ring

theorem methyl_injective (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (b : Site n → Bool)
    (σ : Assignment (Site n)) : Function.Injective (methyl ρ b σ) := by
  rintro ⟨x,_|c⟩ ⟨y,_|d⟩ eq <;> simp only [methyl] at eq
  · have h := congrArg (fun p : V => ⟪top,p⟫_ℝ) eq
    simp only [center_height] at h
    have e : place x = place y := by exact_mod_cast (show (place x:ℝ) = place y by linarith)
    rw [place_injective e]
  · rw [← A_coord,← A_coord] at eq
    exact (free_arm_A (blade_length _ _) hr _ _ eq.symm).elim
  · rw [← A_coord,← A_coord] at eq
    exact (free_arm_A (blade_length _ _) hr _ _ eq).elim
  have h := congrArg (fun p : V => ⟪top,p⟫_ℝ) eq
  simp only [arm_height] at h
  have e : place x = place y := by exact_mod_cast (show (place x:ℝ) = place y by linarith)
  obtain rfl := place_injective e
  have same := smul_right_injective V hr.1.ne' (add_left_cancel eq)
  rw [(σ x).injective (blade_injective _ same)]

theorem methyl_off (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (b : Site n → Bool)
    (σ : Assignment (Site n)) (u : Site n × Option Color) :
    methyl ρ b σ u ∉ Ribbon.spatial (Ribbon.loop (22*n)) := by
  rcases u with ⟨x,_|c⟩
  · exact Ribbon.center_not_mem _ _
  exact Ribbon.arm_not_mem (blade_length _ _) hr _ _

theorem assemble_injective (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (b : Site n → Bool)
    (σ : Assignment (Site n)) : Function.Injective (assemble ρ b σ) := by
  rintro (a|u) (z|v) eq <;> simp only [assemble] at eq
  · exact congrArg Sum.inl (Subtype.ext eq)
  · exact (methyl_off hr b σ v (eq ▸ a.property)).elim
  · exact (methyl_off hr b σ u (eq.symm ▸ z.property)).elim
  exact congrArg Sum.inr (methyl_injective hr b σ eq)

theorem frameOne_injective (n : ℕ) (hr : ρ ∈ Set.Ioo (0:ℝ) 1) :
    Function.Injective (frameOne n ρ) :=
  assemble_injective hr _ _

theorem frameTwo_injective (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (σ : Assignment (Site n)) :
    Function.Injective (frameTwo ρ σ) :=
  assemble_injective hr _ _

assert_kernel_only anchor_injective
assert_kernel_only anchor_bond
assert_kernel_only only_anchor
assert_kernel_only arm_height
assert_kernel_only methyl_injective
assert_kernel_only methyl_off
assert_kernel_only assemble_injective
assert_kernel_only frameOne_injective
assert_kernel_only frameTwo_injective
end
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
