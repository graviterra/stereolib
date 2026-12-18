import TetraStereo.Combinatorics.UniversalMolClarSixPureThree

/-! # The only obstruction to binary subdivision is the exceptional plane -/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six.Phases Matching Quantum Support
open scoped Classical
noncomputable section

variable {a f : Coeff50} {F : Set Coeff50}

theorem Family.start (h : Family a F) (e : ¬Splits F) :
    ∃ t, (t = Q ∨ t = R) ∧ ¬Linked F P t := by
  have n : ¬∀ p q, Linked F p q := fun t => e (.inl t)
  push Not at n
  obtain ⟨p,q,t⟩ := n
  rcases h.only e t with ⟨rfl,k⟩|⟨k,rfl⟩
  · exact ⟨q,k,t⟩
  exact ⟨p,k,fun u => t u.swap⟩

theorem Family.escape (h : Family a F) (e : ¬Splits F) (x : f ∈ F) :
    Exceptional (synthesize f) := by
  obtain ⟨t,d,n⟩ := h.start e
  have z : f R = -f Q := by
    apply eq_neg_of_add_eq_zero_right
    by_contra k
    exact e (.inr ⟨P,t,n,h.binary e x k d⟩)
  have y : f t ≠ 0 :=
    mt (h.lengths.zero x).mp (h.lengths.ne (p := t) (q := P) (fun g => n g.swap))
  have q : f Q ≠ 0 := by
    intro u
    apply y
    rcases d with rfl|rfl
    · exact u
    rw [z,u,neg_zero]
  have p := mt (h.lengths.zero (p := P) x).mp (h.lengths.ne n)
  exact ⟨f P,f Q,p,q,congrArg synthesize (coordinate_eq f z
    fun i m j k => (h.lengths.zero x).mpr (h.no_others e i m j k))⟩

theorem same_iff {I : Type*} [Fintype I] {E : I → I → Prop} (a b : Coeff E) :
    SameZ (vector (synthesize a)) (vector (synthesize b)) ↔ EqualZ a b := by
  rw [labelled_z]
  have norm (t : Coeff E) (x : Bits I) :
      Complex.normSq (synthesize t (Bonds.flipped x)) =
        Complex.normSq (Dimer.d ^ Fintype.card I) * Complex.normSq (signal E t x) := by
    rw [←convert_norm,convert_synthesize,Pi.smul_apply,smul_eq_mul,map_mul]
  constructor
  · intro h x
    have e := h (Bonds.flipped x)
    rw [norm,norm] at e
    exact mul_left_cancel₀ (mt Complex.normSq_eq_zero.mp (pow_ne_zero _ Dimer.d_ne)) e
  intro h x
  have g := norm a (Bonds.flipped x)
  rw [flipped_twice,h,←norm,flipped_twice] at g
  exact g

theorem forced (n : Exceptional (synthesize f)) (z : EqualZ a f) :
    Exceptional (synthesize a) := by
  obtain ⟨x,y,p,q,e⟩ := n
  have w := (same_iff f a).mpr z.flip
  rw [e] at w
  obtain ⟨u,v,g,c,d⟩ := pure_fiber.mp ⟨(drawn_target a).singlet,w⟩
  refine ⟨u,v,?_,?_,g⟩
  · exact mt Complex.normSq_eq_zero.mpr (by rw [c]; exact mt Complex.normSq_eq_zero.mp p)
  exact mt Complex.normSq_eq_zero.mpr (by rw [d]; exact mt Complex.normSq_eq_zero.mp q)

theorem Family.split (h : Family a F) (n : ¬Exceptional (synthesize a)) : Splits F := by
  by_contra e
  obtain ⟨t,_,k⟩ := h.start e
  obtain ⟨f,x,_,_,_⟩ := h.lengths.varies e k
  exact n (forced (h.escape e x) (h f x))

assert_kernel_only Family.escape
assert_kernel_only same_iff
assert_kernel_only Family.split
end
end TetraStereo.Clar.Patch50.Rigidity
