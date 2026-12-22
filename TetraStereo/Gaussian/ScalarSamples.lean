import TetraStereo.Gaussian.ScalarJointCriterion

/-!
# Graviterra — a countable test with only ordinary integer samples

Only the indicated unary outputs and the finite base predicates are used.
For each width and predicate, check error sums on finite sets of ordinary
integers. No hidden operator occurs in the test. A single strict violation
excludes the candidate from the orbit with joint ranks.
-/

noncomputable section
namespace Graviterra.ScalarJoint

open Set Function ScalarTerms ScalarMeets ScalarTable
variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} {X Y Z : V →+ V} {n : ℕ} {P : Set (Sorts Unit n → V)}

def sample (S : Space V κ) (P : Set (Sorts Unit n → V)) (b : Bool) (X : V →+ V) :=
  score S P enter (leave b) (fun _ : Unit => .inl ()) X

def Fits (S : Space V κ) (D : Old V) (f : ℕ → V →+ V) (X : V →+ V) : Prop :=
  ∀ {n : ℕ} {P : Set (Sorts Unit n → V)}, D.has P → ∀ (b : Bool) (s : Finset ℕ),
    (∑ j ∈ s, |sample S P b (f j) - sample S P b X|) ≤ S.G.d (select enter '' P)

theorem Fits.same {f : ℕ → V →+ V} (h : Fits S D f X) (g : Fits S D f Y)
    (hp : D.has P) (b : Bool) : sample S P b X = sample S P b Y :=
  unique_reference (fun j => sample S P b (f j)) id injective_id (h hp b) (g hp b)

theorem Fits.frozen {f : ℕ → V →+ V} (x : Fits S D f X) (y : Fits S D f Y)
    (T : Ranks H) (inc : InAmbient H D)
    (hx : H.alg.has (ScalarTerms.graph X)) (hy : H.alg.has (ScalarTerms.graph Y))
    (hp : D.has P) (hz : D.has (ScalarTerms.graph Z)) :
    value S P X Z = value S P Y Z ∧ value S P Z X = value S P Z Y := by
  constructor
  · unfold value
    rw [← T.one (H.alg.observe (inc hp) hx (inc hz)),← T.one (H.alg.observe (inc hp) hy (inc hz)),
      first_eq,first_eq]
    exact x.same y (D.cap hp (D.test hz true)) false
  unfold value
  rw [← T.one (H.alg.observe (inc hp) (inc hz) hx),← T.one (H.alg.observe (inc hp) (inc hz) hy),
    second_eq,second_eq]
  exact x.same y (D.cap hp (D.test hz false)) true

variable (M : Setup H D C q U) {A : Old V} (sub : Contains A D)
include M sub

theorem fits_of_agrees (h : Agrees S D (U 0) X) : Fits S A (C ∘ q) X := by
  classical
  intro n P hp b s
  have eq : sample S P b (U 0) = sample S P b X :=
    h (sub hp) enter (leave b) (fun _ : Unit => .inl ())
  rw [← eq]
  have e := M.errors enter (leave b) (fun _ : Unit => .inl ()) (sub hp) (s.image q)
  rw [Finset.sum_image M.inj.injOn] at e
  exact e

theorem ground : Fits S A (C ∘ q) (U 0) :=
  fits_of_agrees M sub (Agrees.refl _ _ _)

theorem fits_swap (oldq : ∀ j, A.has (ScalarTerms.graph (C (q j))))
    {c : E} (a : Fits S A (C ∘ q) (C c)) :
    SameRanks S A (pairOp (U 0) (C c)) := by
  intro n P hp
  have hu : H.alg.has (ScalarTerms.graph (U 0)) := M.joint.has (.inr 0)
  have hh (j) := Fits.frozen (ground M sub) a M.ranks
    (fun {_} [_] {_} h => M.old (sub h)) hu (M.ordinary.has c) hp (oldq j)
  change value S P (U 0) (C c) = value S P (C c) (U 0)
  apply ScalarSquare.exchange _ _ (2 * (n : ℝ)) (2 * (n : ℝ))
    (fun i => value S P (C (q i)) (C c)) (fun i => value S P (C c) (C (q i)))
    (fun i j => value S P (C (q i)) (C (q j))) (fun m => (outer M (sub hp) c m).1)
    (fun m => (outer M (sub hp) c m).2)
  · intro j m
    rw [← (hh j).2]
    exact (outer M (sub hp) (q j) m).2
  intro j m
  rw [← (hh j).1]
  exact (outer M (sub hp) (q j) m).1

theorem dense_swap (approx : ∀ {m : ℕ} {Q : Set (Sorts Unit m → V)}, D.has Q →
    ScalarClosed.Approximated S A Q) {c : E} (small : SameRanks S A (pairOp (U 0) (C c))) :
    SameRanks S D (pairOp (U 0) (C c)) := by
  intro n P hp
  change value S P (U 0) (C c) = value S P (C c) (U 0)
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨Q,hq,d⟩ := approx hp _ (half_pos pos)
  have ht : value S Q (U 0) (C c) = value S Q (C c) (U 0) := small hq
  have hu : H.alg.has (ScalarTerms.graph (U 0)) := M.joint.has (.inr 0)
  have l := lipschitz M.ranks hu (M.ordinary.has c) (M.old hp) (M.old (sub hq))
  have r := lipschitz M.ranks (M.ordinary.has c) hu (M.old hp) (M.old (sub hq))
  rw [ht] at l
  rw [abs_sub_comm] at r
  exact (not_lt_of_ge ((abs_sub_le _ _ _).trans (add_le_add l r))) (by linarith only [d])

#print axioms Fits.same
#print axioms Fits.frozen
#print axioms fits_of_agrees
#print axioms ground
#print axioms fits_swap
#print axioms dense_swap

end Graviterra.ScalarJoint
end
