import TetraStereo.Combinatorics.UniversalMolClarSixPureChoice
import TetraStereo.Combinatorics.UniversalMolClarSixPureCount

/-! # Exactly which scalars eliminate infinite pure fibers?

Any nonconstant real-linear reading of the coherence cuts a
fixed circle in at most two points. Its direction need not give
strict recovery of a real target against mixtures.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six Quantum Inertia Support
open scoped Classical ComplexConjugate
noncomputable section

def cuts (L : Reading) := realSlope L ≠ 0 ∨ imagSlope L ≠ 0
def limited (L : Reading) (f : State → ℂ) := {D ∈ rays f | L D = L (gram (vector f))}

variable {L : Reading} {f : State → ℂ}

def normal (L : Reading) : ℂ := ⟨realSlope L,-imagSlope L⟩

theorem nonzero (e : cuts L) : normal L ≠ 0 := by
  intro n
  rcases e with h|h
  · exact h (congrArg Complex.re n)
  have g : -imagSlope L = 0 := congrArg Complex.im n
  exact h (neg_eq_zero.mp g)

theorem two_intersections (e : cuts L) {x y : ℝ} {z w : ℂ}
    (u : Complex.normSq z = Complex.normSq w)
    (h : L (block x y z) = L (block x y w)) :
    z = w ∨ z = conj (w * normal L) / normal L := by
  have a : (z * normal L).re = (w * normal L).re := by
    rw [response_iff] at h
    simpa only [normal,Complex.mul_re,mul_neg,sub_neg_eq_add] using h
  have b : Complex.normSq (z * normal L) = Complex.normSq (w * normal L) := by
    rw [map_mul,map_mul,u]
  rw [Complex.normSq_apply,Complex.normSq_apply,a,add_right_inj,←pow_two,←pow_two] at b
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with t|t
  · exact .inl (mul_right_cancel₀ (nonzero e) (Complex.ext a t))
  exact .inr ((eq_div_iff (nonzero e)).mpr (Complex.ext a t))

theorem at_most_two (e : cuts L) (x y : ℂ) :
    ∃ A B, limited L (state x y) ⊆ ({A,B} : Set (Obs State)) := by
  let K := block (Complex.normSq x) (Complex.normSq y)
  let z := conj x * y
  refine ⟨K z,K (conj (z * normal L) / normal L),?_⟩
  intro D h
  obtain ⟨m,n⟩ := h
  rw [exceptional_rays] at m
  obtain ⟨w,d,rfl⟩ := m
  rw [state_gram] at n
  have p := two_intersections e (by rw [d,map_mul,Complex.normSq_conj]) n
  exact p.imp (congrArg K) (congrArg K)

theorem infinite_limited (h : Drawn G.edge (vector f)) :
    (limited L f).Infinite ↔ Exceptional f ∧ ¬cuts L := by
  constructor
  · intro n
    have x := (infinite_iff h).mp (n.mono fun _ m => m.1)
    refine ⟨x,fun c => ?_⟩
    obtain ⟨u,v,_,_,rfl⟩ := x
    obtain ⟨a,b,s⟩ := at_most_two c u v
    exact n ((Set.finite_singleton b).insert a |>.subset s)
  rintro ⟨h,n⟩
  apply (infinite h).mono
  obtain ⟨x,y,_,_,rfl⟩ := h
  intro D m
  refine ⟨m,?_⟩
  rw [exceptional_rays] at m
  obtain ⟨w,_,rfl⟩ := m
  have g : realSlope L = 0 := by_contra fun e => n (.inl e)
  have k : imagSlope L = 0 := by_contra fun e => n (.inr e)
  rw [state_gram,response_iff,g,k]
  simp

theorem cuts_iff :
    (∀ v, Drawn G.edge (vector v) → (limited L v).Finite) ↔ cuts L := by
  constructor
  · intro ok
    by_contra n
    exact (infinite_limited (state_drawn 1 1)).mpr
      ⟨⟨1,1,one_ne_zero,one_ne_zero,rfl⟩,n⟩ (ok _ (state_drawn 1 1))
  intro n v h
  exact by_contra fun m => ((infinite_limited h).mp m).2 n

assert_kernel_only at_most_two
assert_kernel_only infinite_limited
assert_kernel_only cuts_iff
end
end TetraStereo.Clar.Patch50.Rigidity
