import TetraStereo.Gaussian.ScalarGeneric

/-!
# Graviterra — one-operator rank agreement forces the two-operator swap

For a candidate in the ordinary family, the comparison grid is wholly
old in either frozen coordinate. Thus agreement at one variable, with no
joint tests in the hypothesis, implies the complete joint rank criterion.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets
variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} {X Y Z : V →+ V} {n : ℕ} {P : Set (Sorts Unit n → V)}

theorem Agrees.frozen (a : Agrees S D X Y) (T : Ranks H) (inc : InAmbient H D)
    (hx : H.alg.has (ScalarTerms.graph X)) (hy : H.alg.has (ScalarTerms.graph Y))
    (hp : D.has P) (hz : D.has (ScalarTerms.graph Z)) :
    value S P X Z = value S P Y Z ∧ value S P Z X = value S P Z Y := by
  constructor
  · unfold value
    rw [← T.one (H.alg.observe (inc hp) hx (inc hz)),← T.one (H.alg.observe (inc hp) hy (inc hz)),
      first_eq,first_eq]
    exact a (D.cap hp (D.test hz true)) enter (leave false) (fun _ : Unit => .inl ())
  unfold value
  rw [← T.one (H.alg.observe (inc hp) (inc hz) hx),← T.one (H.alg.observe (inc hp) (inc hz) hy),
    second_eq,second_eq]
  exact a (D.cap hp (D.test hz false)) enter (leave true) (fun _ : Unit => .inl ())

variable (M : Setup H D C q U)
include M

theorem Setup.swap_of_agrees (oldq : ∀ j, D.has (ScalarTerms.graph (C (q j))))
    {c : E} (a : Agrees S D (U 0) (C c)) :
    SameRanks S D (pairOp (U 0) (C c)) := by
  intro n P hp
  have hu : H.alg.has (ScalarTerms.graph (U 0)) := M.joint.has (.inr 0)
  have hh (j) := a.frozen M.ranks M.old hu (M.ordinary.has c) hp (oldq j)
  change value S P (U 0) (C c) = value S P (C c) (U 0)
  apply ScalarSquare.exchange _ _ (2 * (n : ℝ)) (2 * (n : ℝ))
    (fun i => value S P (C (q i)) (C c)) (fun i => value S P (C c) (C (q i)))
    (fun i j => value S P (C (q i)) (C (q j))) (fun m => (outer M hp c m).1)
    (fun m => (outer M hp c m).2)
  · intro j m
    rw [← (hh j).2]
    exact (outer M hp (q j) m).2
  intro j m
  rw [← (hh j).1]
  exact (outer M hp (q j) m).1

theorem Setup.facts_of_agrees (oldq : ∀ j, D.has (ScalarTerms.graph (C (q j))))
    {c : E} (a : Agrees S D (U 0) (C c)) :
    Facts H D (pairOp (U 0) (C c)) :=
  facts M (c := c) (M.swap_of_agrees oldq a)

#print axioms Agrees.frozen
#print axioms Setup.swap_of_agrees
#print axioms Setup.facts_of_agrees

end Graviterra.ScalarTable
end
