import TetraStereo.Combinatorics.UniversalOrbitHingeFourBypass

/-!
# Every bypass forces the two length differences to vanish separately

Any path avoiding all achiral configurations must use the nonidentity
exchange at the endpoint. Hence each squared-length difference must
vanish somewhere. The other difference is nonzero at that instant.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

open HexagonCage

variable {p q : Fin 4 → V} {a b : ℝ}

variable {D : Set Config} {ρ : Config}

def defect (p : Fin 4 → V) (i : Fin 4) := ‖p 0-p i‖^2 - ‖p 2-p i‖^2

theorem nonzero (c : Mirror.Chiral mark ρ) :
    defect (decode ρ) 1 ≠ 0 ∨ defect (decode ρ) 3 ≠ 0 := by
  by_contra! e
  exact achiral_iff.mpr (.inr ⟨sub_eq_zero.mp e.1,sub_eq_zero.mp e.2⟩) c

theorem swap_necessary {σ : Config} (γ : Path ρ σ)
    (c : ∀ t, Mirror.Chiral mark (γ t))
    (e : orbit mark false σ = orbit mark false (-ρ)) :
    Proper (decode σ) ((-decode ρ) ∘ swap) := by
  obtain ⟨π,h,m⟩ := orbit_proper_iff.mp e
  rcases allowed h with rfl|rfl
  · have cont : Continuous (fun t => decode (γ t)) := by
      apply continuous_pi
      intro i
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      exact continuous_pi fun l => (continuous_apply (i,l)).comp γ.continuous
    obtain ⟨t,r⟩ := four_fixed (by decide) _ cont 0 1 (by rw [γ.target,γ.source]; exact m)
    exact (c t (proper_orbit r)).elim
  exact m

theorem defect_flip (m : Proper p ((-q) ∘ swap)) {i : Fin 4} (e : swap i = i) :
    defect p i = -defect q i := by
  have d := ((sameShape_iff 1 _ _).mpr m).1
  simp only [defect,d,Function.comp_apply,e,swap_zero,swap_two,Atlas.neg_distance,neg_sub]

theorem must_zero (h : Mirror.bypass mark D ρ) (i : Fin 4) (f : swap i = i) :
    ∃ σ ∈ D, Mirror.Chiral mark σ ∧ defect (decode σ) i = 0 := by
  obtain ⟨σ,e,γ,hγ⟩ := h
  have flip := defect_flip (swap_necessary γ (fun t => (hγ t).2) e) f
  let g := fun t => defect (decode (γ t)) i
  have cont (j : Fin 4) : Continuous (fun t => decode (γ t) j) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    exact continuous_pi fun l => (continuous_apply (j,l)).comp γ.continuous
  have cg : Continuous g :=
    (((cont 0).sub (cont i)).norm.pow 2).sub (((cont 2).sub (cont i)).norm.pow 2)
  have neg : g 1 = -g 0 := by simpa only [g,γ.source,γ.target] using flip
  have zero : 0 ∈ Set.range g := by
    rcases le_total (g 0) 0 with l|l
    · exact intermediate_value_univ 0 1 cg ⟨l,by linarith only [neg,l]⟩
    exact intermediate_value_univ 1 0 cg ⟨by linarith only [neg,l],l⟩
  obtain ⟨t,r⟩ := zero
  exact ⟨_,(hγ t).1,(hγ t).2,r⟩

theorem must_separate (h : Mirror.bypass mark D ρ) :
    (∃ σ ∈ D, defect (decode σ) 1 = 0 ∧ defect (decode σ) 3 ≠ 0) ∧
    (∃ σ ∈ D, defect (decode σ) 3 = 0 ∧ defect (decode σ) 1 ≠ 0) := by
  obtain ⟨u,s,c,r⟩ := must_zero h 1 swap_one
  obtain ⟨v,t,d,l⟩ := must_zero h 3 swap_three
  exact ⟨⟨u,s,r,(nonzero c).resolve_left (not_not.mpr r)⟩,
    ⟨v,t,l,(nonzero d).resolve_right (not_not.mpr l)⟩⟩

assert_kernel_only nonzero
assert_kernel_only swap_necessary
assert_kernel_only defect_flip
assert_kernel_only must_zero
assert_kernel_only must_separate
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
