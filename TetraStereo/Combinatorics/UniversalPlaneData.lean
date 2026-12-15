import TetraStereo.Combinatorics.UniversalStereo

/-!
# Coordinates determined up to a height sign by three distance rows

Use A as origin, AB as the positive first axis and ABC as a positively
oriented base in the first two coordinates. Each scalar coordinate is
a rational multiple of one square root. No assumption of consistency
is needed to evaluate this candidate.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane
open HexagonStrip
variable {I : Type}

structure Frame (I : Type) where
  D : I → I → ℚ
  a : I
  b : I
  c : I

namespace Frame
variable (F : Frame I)

def u := F.D F.a F.b
def dot (j i : I) := (F.D F.a j + F.D F.a i - F.D j i)/2
def x (i : I) := F.dot F.b i / F.u
def w := F.D F.a F.c - F.u * (F.x F.c)^2
def y (i : I) := (F.dot F.c i - F.u * F.x F.c * F.x i) / F.w
def h (i : I) := F.D F.a i - F.u * (F.x i)^2 - F.w * (F.y i)^2

def Reads (p : I → V) :=
  ∀ j ∈ [F.a,F.b,F.c], ∀ i, ‖p i-p j‖^2 = (F.D j i:ℝ)

noncomputable def pose (f : I → Bool) (i : I) : V :=
  !₂[(F.x i:ℝ) * Real.sqrt F.u, (F.y i:ℝ) * Real.sqrt F.w,
    if f i then Real.sqrt (F.h i) else -Real.sqrt (F.h i)]

end Frame
end TetraStereo.Combinatorics.UniversalStereo.Plane
