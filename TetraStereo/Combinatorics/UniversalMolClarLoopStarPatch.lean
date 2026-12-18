import TetraStereo.Combinatorics.UniversalMolClarLoopStarMass

/-! # The global Pauli optimum on the fifty-spin patch

Besides the four-right-site lozenge, the star centered at R8 also
attains the exact optimum for each coordinate of the phase.
-/
namespace TetraStereo.Clar.Circle
open Finset Equiv Quantum Inertia Letter
open scoped Classical ComplexConjugate
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
noncomputable section
variable {u v : ℂ}

def pStar := asPerm P valid.1
def qStar := asPerm Q valid.2.1
def rStar := asPerm R valid.2.2

theorem collision : Star.Coincident pStar qStar rStar :=
  fun z => @coincident (z ∘ Sum.inl) (z ∘ Sum.inr)

theorem star_site : Star.Fork pStar qStar rStar 8 := ⟨collision,by decide +kernel⟩

theorem star_indices : pStar 8 = 5 ∧ qStar 8 = 10 ∧ rStar 8 = 9 := by decide +kernel

theorem star_mass : Star.mass pStar qStar rStar = 23/8 := by
  simp only [Star.mass,energy,vector,Fintype.sum_unique]
  exact (normalization 1 (by simp)).1

theorem star_ensemble (u : ℂ) : Star.prep pStar qStar rStar u = ensemble u := by
  rw [Star.prep,Star.normal,star_mass]
  rfl

def uniform (b : Bool) : State := Sum.elim (fun _ => b) (fun _ => !b)

theorem joint_uniform {x : State} (p : Star.accepts pStar x) (q : Star.accepts qStar x) :
    ∃ b, uniform b = x := by
  let z : Bits := x ∘ Sum.inl
  let w : Bits := fun i => !(x (.inr i))
  have hp : Fits z w P := p
  have hq : Fits z w Q := q
  have e := common hp hq walkQ posQ (by decide +kernel)
  refine ⟨w (walkQ 0),?_⟩
  funext j
  cases j with
  | inl j =>
    obtain ⟨k,rfl⟩ := valid.1.1.2 j
    exact (e k).symm.trans (hp k).symm
  | inr j =>
    change (!(w (walkQ 0))) = x (.inr j)
    rw [← e j]
    exact Bool.not_not _

theorem star_count : Star.count pStar qStar = 2 := by
  have e : Fintype.card Bool = 2 := by decide
  rw [Star.count,← e,← card_univ]
  symm
  refine card_bij (fun b _ => uniform b) ?_ ?_ ?_
  · intro b _
    exact mem_filter.mpr ⟨mem_univ _,fun _ => (Bool.not_not _).symm,
      fun _ => (Bool.not_not _).symm⟩
  · intro b _ c _ h
    exact congrFun h (.inl 0)
  · intro x h
    obtain ⟨p,q⟩ := (mem_filter.mp h).2
    obtain ⟨b,e⟩ := joint_uniform p q
    exact ⟨b,mem_univ _,e⟩

theorem star_overlap : Star.overlap pStar qStar = (2:ℝ)⁻¹ ^ 24 := by
  rw [Star.overlap_count,star_count]
  norm_num [Site]

theorem star_slope : Star.slope pStar qStar rStar = (23 * 2^19 : ℝ)⁻¹ := by
  rw [Star.slope,star_mass,star_overlap]
  norm_num

theorem optimal_word (hu : u * conj u = 1) (hv : v * conj v = 1) :
    IsGreatest (Set.range fun w => ‖moment u w - moment v w‖)
      ((23 * 2^19 : ℝ)⁻¹ * max |u.im - v.im| |u.re - v.re|) := by
  have h := star_site.maximum hu hv
  rw [star_slope] at h
  have e : Star.gap pStar qStar rStar u v = fun w => ‖moment u w - moment v w‖ := by
    funext w
    rw [Star.gap,Star.signal,Star.signal,star_ensemble,star_ensemble]
    rfl
  rwa [e] at h

theorem second_patch (hu : u * conj u = 1) (hv : v * conj v = 1) :
    partialTrace (ensemble u) {.inr 8,.inl 10,.inl 9,.inl 5} =
      partialTrace (ensemble v) {.inr 8,.inl 10,.inl 9,.inl 5} ↔ u = v := by
  have h := star_site.patch_iff hu hv
  have eq : Star.patch pStar qStar rStar 8 = {.inr 8,.inl 10,.inl 9,.inl 5} := by decide +kernel
  rwa [star_ensemble,star_ensemble,eq] at h

assert_kernel_only star_site
assert_kernel_only star_slope
assert_kernel_only optimal_word
assert_kernel_only second_patch
end
end TetraStereo.Clar.Circle
