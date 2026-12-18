import TetraStereo.Combinatorics.UniversalMolClarHiddenRouteAffinity
import TetraStereo.Combinatorics.UniversalMolClarHiddenPalette

/-! # Laboratory real outcomes and all three Pauli colors obey the obstruction -/
namespace TetraStereo.Clar.Hidden
open Finset Affinity Route Batch
open scoped Classical ComplexConjugate
noncomputable section
variable {Z : Type*} [Fintype Z]

def RealFrames {V : Type*} (G : V → Z → Bra) :=
  (∀ i, Frame (G i)) ∧ (∀ i z b, conj (G i z b) = G i z b)

theorem real_ray {a : Bra} (h : ∀ b, conj (a b) = a b) (i : Site) :
    (ray i a).y = 0 := by
  have c : column i a = a := by
    unfold column
    split
    · exact funext h
    rfl
  have t : (conj (a false)*a true).im = 0 := by
    have e : conj (conj (a false)*a true) = conj (a false)*a true := by simp [h]
    have p := congrArg Complex.im e
    rw [Complex.conj_im] at p
    linarith
  rw [ray,c]
  split
  · rfl
  simp only [direction,raw,t,zero_div]

theorem real_good {F : Site → Z → Bra} (f : RealFrames F) : Route.Good F := by
  intro z
  left
  have a (i) : (viewRay F z i).y = 0 := real_ray (f.2 i _) i
  intro i j k
  simp [normal,Affinity.inner,a]

theorem palette_ray {a : Bra} {c : Tri} (h : OnAxis a c) (i : Site) :
    ray i a = axis i a := by
  rw [ray,if_neg (by rw [h.1]; norm_num)]
  unfold column axis
  split
  · simp [mirror,mirrored,direction,raw,weight]
    ring
  rfl

theorem palette_good {F : Site → Bool → Bra} {C : Site → Tri} (h : Palette F C) :
    Route.Good F := by
  intro z
  right
  let v := viewRay F z
  have p (i j) : inner (v i) (v j)^2 = if C i = C j then 1 else 0 := by
    simp only [v,viewRay,palette_ray (h.pin _ _),inner_color (h.pin _ _) (h.pin _ _)]
  intro i j k
  change (1 - inner (v i) (v j)^2)*inner (v i) (v k)*inner (v j) (v k) = 0
  by_cases a : C i = C j
  · simp [p,a]
  by_cases b : C i = C k
  · have e : inner (v j) (v k) = 0 := sq_eq_zero_iff.mp
      ((p j k).trans (if_neg (fun t => a (b.trans t.symm))))
    rw [e,mul_zero]
  have e : inner (v i) (v k) = 0 := sq_eq_zero_iff.mp ((p i k).trans (if_neg b))
  rw [e,mul_zero,zero_mul]

assert_kernel_only real_good
assert_kernel_only palette_good

end
end TetraStereo.Clar.Hidden
