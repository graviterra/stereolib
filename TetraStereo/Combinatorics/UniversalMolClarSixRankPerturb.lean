import TetraStereo.Combinatorics.UniversalMolClarSixRankOpen

/-! # Simultaneously generic separating lists arbitrarily close to a prescribed one
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Frame
variable {I H K : Type*} [Fintype I] [Fintype H] [Fintype K]
  {F : (I → ℂ) →ₗ[ℂ] Curve.Vector H} {W : K → Rows H} {B : Finset ℂ}

theorem zero_notin (h : Indep B) : (0 : ℂ) ∉ B := by
  intro m
  apply (card_erase_lt_of_mem m).not_ge
  apply over_card h
  intro z a
  rcases eq_or_ne z 0 with rfl|n
  · exact algebra_over (rational _).zero_mem
  exact over_mem (mem_erase.mpr ⟨n,a⟩)

theorem generic_live {Z : K × Coord H → ℝ} (g : Generic B Z) (k : K) (j : H) (b : Bool) :
    probe Z k j b ≠ 0 := by
  intro h
  have t := congrArg Complex.re h
  have r : Z (k,j,b,false) = 0 := by simpa [probe,raw,slot] using t
  have m := mem_union_right B (entry (asComplex Z) (k,j,b,false))
  apply zero_notin g.1
  simpa only [asComplex,r,Complex.ofReal_zero] using m

omit [Fintype I] in
theorem nearby (h : Separates F W) (b : Indep B)
    {V : Set (K → Rows H)} (v : IsOpen V) (e : W ∈ V) :
    ∃ Z, Generic B Z ∧ Separates F (probe Z) ∧ probe Z ∈ V := by
  let Z : K × Coord H → ℝ := fun p => encode (W p.1) p.2
  have u : probe Z = W := funext fun k => decode_raw (W k)
  let T := {W : K → Rows H | Separates F W} ∩ V
  have a : IsOpen (probe ⁻¹' T) := ((separates_open F K).inter v).preimage probe_cont
  have m : Z ∈ probe ⁻¹' T := by rw [Set.mem_preimage,u];exact ⟨h,e⟩
  obtain ⟨Y,y,g⟩ := (generic_dense b).inter_open_nonempty _ a ⟨Z,m⟩
  exact ⟨Y,g,y⟩

assert_kernel_only nearby
end
end TetraStereo.Clar.Six.Rank
