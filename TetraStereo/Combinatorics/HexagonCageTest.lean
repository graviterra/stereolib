import TetraStereo.Combinatorics.HexagonCageCross

/-!
# Exact final screen on the entire carbon graph

An orientation request (x,a,b,c) asks for a positive determinant of
the three indicated vectors from x. A negative request swaps b and c.
The screen checks all graph constraints, even on unused links.
-/

namespace TetraStereo.Combinatorics.HexagonCage

open HexagonStrip

variable {I : Type} (G : I → I → Prop)

structure Hand (I : Type) where
  x : I
  a : I
  b : I
  c : I
  deriving DecidableEq

abbrev Apart (i j k l : I) := i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

structure Model (hands : List (Hand I)) (p : I → V) : Prop where
  inj : Function.Injective p
  bond : ∀ i j, G i j → ‖p i - p j‖^2 = 1
  span : ∀ i j k, G i j → G i k → j ≠ k → ‖p j - p k‖^2 = 8/3
  clear : ∀ i j k l, G i j → G k l → Apart i j k l →
    ¬ meets (p j - p i) (p l - p k) (p k - p i)
  oriented : ∀ h ∈ hands, 0 < det (p h.a - p h.x) (p h.b - p h.x) (p h.c - p h.x)

def Valid (hands : List (Hand I)) (b : Bool) (q : I → P) : Prop :=
  (∀ i j, q i = q j → i = j) ∧
  (∀ i j, G i j → dot (q i - q j) (q i - q j) = 1) ∧
  (∀ i j k, G i j → G i k → j ≠ k → dot (q j - q k) (q j - q k) = 8/3) ∧
  (∀ i j k l, G i j → G k l → Apart i j k l →
    hit (q j - q i) (q l - q k) (q k - q i) = false) ∧
  (∀ h ∈ hands, if b then 0 < volume (q h.a-q h.x) (q h.b-q h.x) (q h.c-q h.x)
    else volume (q h.a-q h.x) (q h.b-q h.x) (q h.c-q h.x) < 0)

instance validDecidable [Fintype I] [DecidableEq I] [DecidableRel G]
    (hands : List (Hand I)) (b : Bool) (q : I → P) : Decidable (Valid G hands b q) := by
  unfold Valid Apart
  refine @instDecidableAnd _ _ ?_ ?_ <;> try infer_instance
  refine @instDecidableAnd _ _ ?_ ?_ <;> try infer_instance
  refine @instDecidableAnd _ _ ?_ ?_ <;> try infer_instance

noncomputable def pose (f : Axes) (o : V) (q : I → P) (i : I) := o + f.act (q i)

theorem pose_sub (f : Axes) (o : V) (q : I → P) (i j : I) :
    pose f o q i - pose f o q j = f.act (q i - q j) := by
  rw [f.act_sub]
  exact add_sub_add_left_eq_sub _ _ _

theorem pose_sq (f : Axes) (o : V) (q : I → P) (i j : I) :
    ‖pose f o q i - pose f o q j‖^2 = (dot (q i - q j) (q i - q j) : ℝ) := by
  rw [pose_sub,f.act_sq]

theorem valid_iff (f : Axes) (o : V) (hands : List (Hand I)) (q : I → P) :
    Valid G hands f.positive q ↔ Model G hands (pose f o q) := by
  constructor
  · rintro ⟨hi,hb,hs,hc,ho⟩
    have bonds : ∀ i j, G i j → ‖pose f o q i - pose f o q j‖^2 = 1 := by
      intro i j h
      rw [pose_sq, hb i j h]
      norm_num
    refine ⟨fun {i j} h => hi i j (f.injective (add_left_cancel h)),bonds,?_,?_,?_⟩
    · intro i j k hij hik hjk
      rw [pose_sq,hs i j k hij hik hjk]
      norm_num
    · intro i j k l hij hkl ha
      have u := bonds i j hij
      have v := bonds k l hkl
      rw [norm_sub_rev, pose_sub] at u v
      rw [pose_sub,pose_sub,pose_sub,← hit_iff f _ _ _ u v, hc i j k l hij hkl ha]
      decide
    intro h hh
    rw [pose_sub,pose_sub,pose_sub,f.sign]
    exact ho h hh
  intro h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j he
    exact h.inj (by simp [pose,he])
  · intro i j hij
    have u := h.bond i j hij
    rw [pose_sq] at u
    exact_mod_cast u
  · intro i j k hij hik hjk
    have u := h.span i j k hij hik hjk
    rw [pose_sq] at u
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact u
  · intro i j k l hij hkl ha
    have u := h.bond i j hij
    have v := h.bond k l hkl
    rw [norm_sub_rev, pose_sub] at u v
    have hc := h.clear i j k l hij hkl ha
    rw [pose_sub,pose_sub,pose_sub,← hit_iff f _ _ _ u v] at hc
    simpa using hc
  intro r hr
  have ht := h.oriented r hr
  rw [pose_sub,pose_sub,pose_sub,f.sign] at ht
  exact ht

assert_kernel_only valid_iff
end TetraStereo.Combinatorics.HexagonCage
