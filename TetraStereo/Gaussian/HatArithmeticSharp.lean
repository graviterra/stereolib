import TetraStereo.Gaussian.HatArithmeticQuadratic

/-!
# Graviterra — both commutator constants are optimal

On any dyadic system whose stages admit the doubled blocks, two stage
lifts attain the opposite endpoints. At a maximum commutator rank of
one, their distances from the center are respectively one half and one.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter Function Set

variable {S : System} {N : ℕ → ℕ}

theorem square_zero_bound (X : Operators S) (h : X*X = 0) : imageRank (liftEnd S X) ≤ 1/2 := by
  have hh : liftEnd S X * liftEnd S X = 0 := by rw [← map_mul,h,map_zero]
  have hr : range (liftEnd S X) ⊆ {y | liftEnd S X y = 0} := by
    rintro _ ⟨x,rfl⟩
    exact DFunLike.congr_fun hh x
  have he : weight (range (liftEnd S X)) ≤ weight {y | liftEnd S X y = 0} := by
    rcases eq_or_ne (range (liftEnd S X)) {y | liftEnd S X y = 0} with e|e
    · rw [e]
    exact (un_strict ⟨_,image_hat S X⟩ ⟨_,kernel_hat S X⟩ hr e).le
  unfold imageRank
  linarith only [he,operator_nullity S X]

theorem bracket_involution (X Y : Operators S) (h : (X*Y-Y*X)*(X*Y-Y*X) = 1) :
    bracketRank (liftEnd S X) (liftEnd S Y) = 1 := by
  have he := congrArg (liftEnd S) h
  rw [map_mul,map_sub,map_mul,map_mul,map_one] at he
  apply imageRank_full
  intro y
  exact ⟨comm (liftEnd S X) (liftEnd S Y) y,DFunLike.congr_fun he y⟩

def Sharp (S : System) (r : ℝ) : Prop :=
  ∃ X Y : Operators S,
    bracketRank (liftEnd S X) (liftEnd S Y) = 1 ∧
    distance (liftEnd S X) 0 = r ∧
    (∀ Z, IsCentral Z → r ≤ distance (liftEnd S X) Z) ∧
    (∀ U : Space S → Space S, HasGraph U → bracketRank (liftEnd S X) U ≤ 1)

theorem central_zero (S : System) : IsCentral (0 : Space S → Space S) := by
  have h : IsCentral (scalarSeq S 0) :=
    ⟨scalarSeq_graph S 0,fun _ => scalarSeq_commute S 0⟩
  rw [map_zero] at h
  exact h

theorem lower_sharp (d : Dyadic S N) (X Y : Operators S)
    (hx : X*X = 0) (hy : (X*Y-Y*X)*(X*Y-Y*X) = 1) : Sharp S (1/2) := by
  have h := bracket_involution X Y hy
  have hl (Z) (hz : IsCentral Z) : 1/2 ≤ distance (liftEnd S X) Z := by
    have hi := lower d (named_graph S X) (named_graph S Y) hz
    rw [h] at hi
    linarith only [hi]
  refine ⟨X,Y,h,le_antisymm ?_ (hl _ (central_zero S)),hl,fun _ _ => imageRank_le _⟩
  simp only [distance,Pi.zero_apply,sub_zero]
  exact square_zero_bound X hx

theorem upper_sharp (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    (T : Operators S) (ht : T*T = -(1+1)) : Sharp S 1 := by
  have hs := congrArg (liftEnd S) ht
  rw [map_mul,map_neg,map_add,map_one] at hs
  have h (Z) (hz : IsCentral Z) := quadratic_distance d hn _ (named_graph S T) hs hz
  obtain ⟨Z,hz,Y,hy⟩ := upper d hn (named_graph S T)
  rw [h Z hz] at hy
  exact ⟨T,Y,le_antisymm (imageRank_le _) hy,h 0 (central_zero S),
    fun F hf => (h F hf).ge,fun _ _ => imageRank_le _⟩

theorem sharp (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
    (h : ∀ n, Doubled (S.V n)) : Sharp S (1/2) ∧ Sharp S 1 := by
  unfold Doubled at h
  choose X Y T hp using h
  exact ⟨lower_sharp d X Y (funext fun n => (hp n).1) (funext fun n => (hp n).2.1),
    upper_sharp d hn T (funext fun n => (hp n).2.2)⟩

#print axioms square_zero_bound
#print axioms lower_sharp
#print axioms upper_sharp
#print axioms sharp

end Graviterra.Hat.Arithmetic
