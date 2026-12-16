import TetraStereo.Combinatorics.UniversalMolFluxDepthStrip

/-!
# The sharp depth bound holds for spatial lengths at fixed projection

Distinct projected positions guarantee injective spatial positions.
The bound concerns exact distances on the listed pairs only. An
additional constraint such as a prescribed hand, angle, clearance or
nonintersection must be checked on the common lift separately.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth


open HexagonStrip
variable {I K : Type} {d : K → ℝ}

noncomputable def lift (p : I → ℝ × ℝ) (z : I → ℝ) (i : I) : V :=
  WithLp.toLp 2 ![(p i).1, (p i).2, z i]

theorem lift_injective {p : I → ℝ × ℝ} (inj : Function.Injective p) (z : I → ℝ) :
    Function.Injective (lift p z) := by
  intro i j h
  exact inj (Prod.ext (congrArg (fun v : V => v 0) h) (congrArg (fun v : V => v 1) h))

theorem lift_length (p : I → ℝ × ℝ) (z : I → ℝ) (i j : I) :
    ‖lift p z j - lift p z i‖ ^ 2 =
      ((p j).1 - (p i).1)^2 + ((p j).2 - (p i).2)^2 + (z j - z i)^2 := by
  simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Fin.sum_univ_succ,lift,add_assoc]

theorem copies_iff (p : I → ℝ × ℝ) (B : I → I → Prop) (x y : I → ℝ) :
    Copies B x y ↔
      ∀ i j, B i j → ‖lift p y j - lift p y i‖ = ‖lift p x j - lift p x i‖ := by
  have eq (i j : I) : (y j-y i)^2 = (x j-x i)^2 ↔
      ‖lift p y j - lift p y i‖ = ‖lift p x j - lift p x i‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),lift_length,lift_length,add_right_inj]
  simp only [Copies,eq]

def SpatialBound (d : K → ℝ) (flat : Bool) (degree n : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] (p : J → ℝ × ℝ) (B : J → J → Prop) (x : J → ℝ),
    Function.Injective p → Cap B degree → Legal d flat B x →
    ∃ y, Function.Injective (lift p y) ∧
      (∀ i j, B i j → ‖lift p y j - lift p y i‖ = ‖lift p x j - lift p x i‖) ∧
      (Finset.univ.image y).card ≤ n

theorem spatial_iff (d : K → ℝ) (flat : Bool) (degree n : ℕ) :
    SpatialBound d flat degree n ↔ GraphBound d flat degree n := by
  constructor
  · intro h J _ B x cap legal
    let p (i : J) : ℝ × ℝ := ((Strip.num i : ℝ),0)
    have inj : Function.Injective p := by
      intro i j eq
      apply Strip.num_inj
      simpa [p] using congrArg Prod.fst eq
    obtain ⟨y,_,hy,b⟩ := h J p B x inj cap legal
    exact ⟨y,(copies_iff p B x y).mpr hy,b⟩
  intro h J _ p B x inj cap legal
  obtain ⟨y,hy,b⟩ := h J B x cap legal
  exact ⟨y,lift_injective inj y,(copies_iff p B x y).mp hy,b⟩

theorem spatial_three [Fintype K] (pos : ∀ i, 0 < d i) (inj : Function.Injective d) (n : ℕ) :
    SpatialBound d true 3 n ↔ LinearIndependent ℚ d ∧ 2 ^ Fintype.card K ≤ n :=
  (spatial_iff d true 3 n).trans (three_levels pos inj n)

assert_kernel_only lift_injective
assert_kernel_only lift_length
assert_kernel_only copies_iff
assert_kernel_only spatial_iff
assert_kernel_only spatial_three
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

