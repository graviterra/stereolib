import TetraStereo.Combinatorics.UniversalSpinMirrorInverse
import TetraStereo.Combinatorics.UniversalSpinTriangleCircle

/-!
# What one geometric reading adds to a symmetry-preserving similarity

Use the scalar normalizations of the polarized energy and of Tr(H²)
for four spin-half sites with a common fourth coupling r. The Pauli
calculation giving those two inputs is checked separately in SymPy.
The theorem below is algebraic in those inputs. It works in any real
algebra carrying the triangle relations and a symmetric background.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.MirrorVolume
open Universal.Flip Triangle

/-- The all-parallel reading for the six supplied edge weights. -/
def polarized (r u v w : ℝ) := (u+v+w+3*r)/4

/-- The unnormalized second moment for the same weights. -/
def second (r u v w : ℝ) := 3*(u^2+v^2+w^2+3*r^2)

def baseMean (u v w : ℝ) := (u+v+w)/3

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The background includes the mean base exchange and the fourth
site. Centering cancels the scalar part of the swap formula. -/
def model (L R : A) (background : ℝ → A) (u v w : ℝ) :=
  let a := baseMean u v w
  background a + D L R ((u-a)/2) ((v-a)/2) ((w-a)/2)

variable {u v w b c d r : ℝ} {p q : Pose}

/-- One change of basis works for the Hamiltonian and all triangle-invariant
observables. On this same family one further squared volume separates
the unordered base triples exactly, including repeated edges. -/
theorem circle_recovery {L R : A} (hL : L ^ 3 = 1) (hR : R * L = L ^ 2 * R)
    (hRR : R ^ 2 = 1) (background : ℝ → A)
    (hl : ∀ a, Commute L (background a)) (hr : ∀ a, Commute R (background a))
    (hp : lengths p = tetra u v w r) (hq : lengths q = tetra b c d r)
    (h₁ : polarized r u v w = polarized r b c d)
    (h₂ : second r u v w = second r b c d) :
    (∃ U V : A, U * V = 1 ∧ V * U = 1 ∧
      (∀ C : A, Commute L C → Commute R C → U * C * V = C) ∧
      U * model L R background u v w * V = model L R background b c d) ∧
    (poseVolumeSq p = poseVolumeSq q ↔ List.Perm [u,v,w] [b,c,d]) := by
  unfold polarized at h₁
  unfold second at h₂
  have hs : u+v+w = b+c+d := by linarith
  have ht : u^2+v^2+w^2 = b^2+c^2+d^2 := by linarith
  refine ⟨?_,pose_circle_iff hp hq hs ht⟩
  let a := baseMean u v w
  have eq : baseMean b c d = a := by simp only [a,baseMean,hs]
  have fst : (u-a)/2 + (v-a)/2 + (w-a)/2 = 0 := by unfold a baseMean; ring
  have snd : (b-a)/2 + (c-a)/2 + (d-a)/2 = 0 := by linarith
  have rad : ((u-a)/2)^2 + ((v-a)/2)^2 + ((w-a)/2)^2 =
      ((b-a)/2)^2 + ((c-a)/2)^2 + ((d-a)/2)^2 := by
    linarith only [ht,congrArg (fun z => a*z) hs]
  obtain ⟨U,V,i,j,hc,hm⟩ := (D_circle hL hR hRR fst snd rad).background
  refine ⟨U,V,i,j,hc,?_⟩
  rw [model,model,eq]
  exact hm _ (hl a) (hr a)

/-- The cubic needs only the two scalar readings, the squared volume
and the known common squared length to the fourth site. -/
theorem read_cubic (hp : lengths p = tetra u v w r) (X : ℝ) :
    inverseCubic (4 * polarized r u v w - 3*r)
      (second r u v w / 3 - 3*r^2) r (poseVolumeSq p) X = (X-u)*(X-v)*(X-w) := by
  rw [pose_volume hp, show 4 * polarized r u v w - 3*r = u+v+w by unfold polarized; ring,
    show second r u v w / 3 - 3*r^2 = u^2+v^2+w^2 by unfold second; ring, inverse_factor]

assert_kernel_only circle_recovery
assert_kernel_only read_cubic

end TetraStereo.Combinatorics.SpinReturn.MirrorVolume
