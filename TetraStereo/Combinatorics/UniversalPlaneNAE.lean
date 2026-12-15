import TetraStereo.Combinatorics.UniversalPlaneNAELiteral
import TetraStereo.Combinatorics.UniversalPlaneGeometry

/-!
# Not-all-equal clauses on one common three-row frame

An ordered clause (x,y,z) specifies one dot product at the site for
the complement of y. Its vertical contribution is four exactly when
the three literal values are equal, and zero otherwise. The planar
contribution is an integer fixed by the three variable indices.

The construction permits repeated variables and arbitrary polarities.
A formula with n variables and m clauses uses 3+2n labels and m exact
dot requests. There are no additional requests for complements.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.NAE
open HexagonStrip
open scoped InnerProductSpace

variable {n : ℕ}

def Accepts (s : Fin n → Bool) (c : Clause n) :=
  ¬ (eval s c.1 = eval s c.2.1 ∧ eval s c.2.1 = eval s c.2.2)

def Satisfies (cs : List (Clause n)) (s : Fin n → Bool) :=
  ∀ c ∈ cs, Accepts s c

def Sat (cs : List (Clause n)) := ∃ s, Satisfies cs s

def target (x y z : Literal n) := (t x - t y) * (t z - t y)

def request (c : Clause n) : Constraint (Label n) :=
  .dot (.inr c.1) (.inr (mate c.2.1)) (.inr c.2.2) (.exactly (target c.1 c.2.1 c.2.2))

theorem vertical (a b c : Bool) :
    (sign a - sign (!b)) * (sign c - sign (!b)) = if a = b ∧ b = c then 4 else 0 := by
  cases a <;> cases b <;> cases c <;> norm_num [sign]

theorem dot_value (s : Fin n → Bool) (x y z : Literal n) :
    let p := point (bits s)
    ⟪p (.inr x) - p (.inr (mate y)),p (.inr z) - p (.inr (mate y))⟫_ℝ =
      (target x y z:ℝ) + if eval s x = eval s y ∧ eval s y = eval s z then 4 else 0 := by
  rw [← vertical]
  simp [PiLp.inner_apply,point,X,Y,Z,bits,t_mate,eval_mate,Fin.sum_univ_succ,target]
  ring

theorem clause_iff (s : Fin n → Bool) (c : Clause n) :
    (request c).Holds (point (bits s)) ↔ Accepts s c := by
  rw [request,Constraint.Holds,Band.exactly_iff,dot_value]
  unfold Accepts
  split <;> simp_all

theorem encoded_iff (cs : List (Clause n)) (s : Fin n → Bool) :
    Realizes (cs.map request) (point (bits s)) ↔ Satisfies cs s := by
  simp only [Realizes,distinct,true_and,List.forall_mem_map,clause_iff,Satisfies]

theorem reduction (cs : List (Clause n)) :
    Sat cs ↔ ∃ p, (frame n).Reads p ∧ Realizes (cs.map request) p := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨_,reads (bits s),(encoded_iff cs s).mpr h⟩
  rintro ⟨p,rows,ok⟩
  obtain ⟨_,m⟩ := (frame n).normalize_proper (by rw [u_one]; exact one_pos)
    (by rw [w_one]; exact one_pos) rows
  have hit := (proper_realizes m _).mp ok
  rw [pose_eq] at hit
  rw [decoded _ hit.1,encoded_iff] at hit
  exact ⟨_,hit⟩

theorem size (cs : List (Clause n)) :
    Fintype.card (Label n) = 3+2*n ∧ (cs.map request).length = cs.length := by
  simp [Label,Literal,Fintype.card_sum,Fintype.card_prod,mul_comm]

assert_kernel_only vertical
assert_kernel_only dot_value
assert_kernel_only clause_iff
assert_kernel_only encoded_iff
assert_kernel_only reduction
assert_kernel_only size

end TetraStereo.Combinatorics.UniversalStereo.Plane.NAE
