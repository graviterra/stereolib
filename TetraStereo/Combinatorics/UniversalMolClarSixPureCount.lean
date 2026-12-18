import TetraStereo.Combinatorics.UniversalMolClarSixPureEscape

/-! # Counting all nonexceptional pure fibers, including sparse support

The count is in density space, hence modulo a single common
phase. Competitors may start anywhere in the singlet subspace.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Finset Six.Phases Matching Quantum Support Inertia
open scoped Classical ComplexConjugate
noncomputable section

def rays (v : State → ℂ) : Set (Obs State) :=
  {D | ∃ g : State → ℂ, TotalSinglet (vector g) ∧ SameZ (vector v) (vector g) ∧ D = gram (vector g)}

def rayOf (a : Coeff50) := gram (vector (synthesize a))
def candidates (a : Coeff50) := {f | EqualZ a f}
def rows (a : Coeff50) := univ.filter (fun p => a p ≠ 0)

theorem respects (f g : Coeff50) (h : ∀ p q, edge f p q = edge g p q) :
    rayOf f = rayOf g := by
  have t (a : Coeff50) : Six.Pure.Uses (vector (synthesize a)) (fun _ => a) := fun _ => rfl
  apply (Six.Pure.gram_iff Patch50.chart (t f) (t g)).mpr
  funext p q
  simp only [gram,Six.Pure.coefficients,Fintype.sum_unique]
  rw [mul_comm,mul_comm _ (g q)]
  exact h q p

theorem all_candidates (a : Coeff50) :
    rays (synthesize a) = rayOf '' candidates a := by
  ext D
  constructor
  · rintro ⟨g,t,z,rfl⟩
    obtain ⟨b,rfl⟩ := drawn_vector.mp ((drawn_target a).confine Patch50.chart t z)
    exact ⟨b,(same_iff a b).mp z,rfl⟩
  rintro ⟨b,m,rfl⟩
  exact ⟨_,(drawn_target b).singlet,(same_iff a b).mpr m,rfl⟩

theorem count {a : Coeff50} (n : ¬Exceptional (synthesize a)) :
    ∃ B : Finset (Obs State), (B : Set (Obs State)) = rays (synthesize a) ∧
      B.card ≤ 2^((rows a).card-1) := by
  have h : Family a (candidates a) := fun _ m => m
  have c : Covers a (candidates a) (rows a) := by
    refine ⟨fun _ m => (mem_filter.mp m).2,fun p e => ?_⟩
    exact ⟨p,mem_filter.mpr ⟨mem_univ _,e⟩,h.lengths.self p⟩
  rw [all_candidates]
  exact Six.Phases.count rayOf respects h.lengths c (fun _ s => (h.sub s).split n)

theorem exceptional_rays (x y : ℂ) : rays (state x y) = boundary x y :=
  Set.ext fun _ => boundary_iff.symm

theorem infinite {v : State → ℂ} (h : Exceptional v) : (rays v).Infinite := by
  obtain ⟨x,y,a,b,rfl⟩ := h
  rw [exceptional_rays]
  let φ (u : Frame.Phase) := block (Complex.normSq x) (Complex.normSq y) (conj x * y * u.val)
  have nz : conj x * y ≠ 0 := mul_ne_zero (by simp [a]) b
  have inj : Function.Injective φ :=
    fun u t e => Subtype.ext (mul_left_cancel₀ nz (block_inj _ _ e))
  letI := Frame.phase_infinite
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨u,rfl⟩
  exact ⟨conj x * y * u.val,by rw [map_mul,u.property,mul_one,map_mul,Complex.normSq_conj],rfl⟩

theorem infinite_iff {v : State → ℂ} (h : Drawn G.edge (vector v)) :
    (rays v).Infinite ↔ Exceptional v := by
  refine ⟨fun k => ?_,infinite⟩
  obtain ⟨a,rfl⟩ := drawn_vector.mp h
  by_contra n
  obtain ⟨B,e,_⟩ := count n
  rw [←e] at k
  exact k B.finite_toSet

assert_kernel_only count
assert_kernel_only exceptional_rays
assert_kernel_only infinite_iff
end
end TetraStereo.Clar.Patch50.Rigidity
