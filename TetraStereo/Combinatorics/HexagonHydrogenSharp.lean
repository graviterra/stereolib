import TetraStereo.Combinatorics.HexagonHydrogenCages
import TetraStereo.Combinatorics.HexagonHydrogenNine

/-!
# Sharp thresholds for the two-edge overlap

This module constructs the metric input of the forcing theorem, including
its complete hydrogen shells, in ordinary three-dimensional space. The
three nine-carbon graphs have the same labelled edges. Only the positions
of the two distal carbon labels differ between them.
-/

namespace TetraStereo.Combinatorics.HexagonHydrogen

open HexagonFrame HexagonStrip
open scoped InnerProductSpace
noncomputable section

private theorem third_coord (x y z : ℝ) : ![x,y,z] (2 : Fin 3) = z := rfl

theorem tetra_exists : ∃ a b c, Tetra a b c := by
  let r : ℝ := Real.sqrt (1 / 3)
  have hr : r^2 = 1/3 := Real.sq_sqrt (by norm_num)
  refine ⟨!₂[r,r,r],!₂[r,-r,-r],!₂[-r,r,-r],?_⟩
  constructor <;>
    norm_num [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three,
      third_coord, Real.norm_eq_abs, sq_abs] <;>
    linarith only [hr]

variable {a b c : V}

def Overlap (O a b c : V) (i j : Bool) : Prop :=
  let f := point O a b c
  Two (f K.X) (f K.A) (f K.B) (f K.U) (f (K.first i)) (f K.I)
    (f K.W) (f (K.second j)) (f K.Y)

theorem overlap (T : Tetra a b c) (O : V) (i j : Bool) : Overlap O a b c i j := by
  have edge : ∀ {x y}, sq (x-y) = 27 → ‖point O a b c x - point O a b c y‖^2 = 1 := by
    intro x y h
    rw [sq_point T,h]
    norm_num
  have span : ∀ {x y}, sq (x-y) = 72 → ‖point O a b c x - point O a b c y‖^2 = 8/3 := by
    intro x y h
    rw [sq_point T,h]
    norm_num
  constructor <;> first | apply edge | apply span
  all_goals cases i <;> cases j <;> decide +kernel

theorem distal_square (T : Tetra a b c) (O : V) (i j : Bool) :
    ‖point O a b c (K.first i) - point O a b c (K.second j)‖^2 =
      if i = j then (if i then 200/27 else 8/3) else 16/3 := by
  rw [sq_point T]
  have h : sq (K.first i - K.second j) =
      if i = j then (if i then 200 else 72) else 144 := by
    cases i <;> cases j <;> decide +kernel
  rw [h]
  cases i <;> cases j <;> norm_num

structure Realized (O a b c : V) (i j : Bool) (g : Template) (hs : Caps) (m : ℝ) : Prop where
  frame : Tetra a b c
  metric : Overlap O a b c i j
  pair : Pair (carbons O a b c g) O a b c i j
  induced : Induced (carbons O a b c g) g (point O a b c)
  contact : Witness (carbons O a b c g) (hydrogens O a b c hs) m

theorem realized {O : V} {i j : Bool} {g : Template} {hs : Caps} {m : ℝ}
    (T : Tetra a b c) (e : Exact g)
    (h : (coreSites i j).all (fun x => decide (x ∈ g.sites)) = true)
    (w : Witness (carbons O a b c g) (hydrogens O a b c hs) m) :
    Realized O a b c i j g hs m := by
  refine ⟨T,overlap T O i j,?_,chart_induced T O e,w⟩
  have k : ∀ x ∈ coreSites i j, carbons O a b c g (point O a b c x) :=
    fun x hx => ⟨x, of_decide_eq_true (List.all_eq_true.mp h x hx),rfl⟩
  simp only [coreSites,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    forall_const,and_true,ptX,ptA,ptB,ptU,ptFirst,ptI,ptW,ptSecond,ptY] at k
  obtain ⟨hX,hA,hB,hU,hC,hI,hW,hD,hY⟩ := k
  exact ⟨hX,hA,hB,hU,hC,hI,hW,hD,hY⟩

/-- The first bound is attained in both mixed choices and in the
double boat with no additional carbons. -/
theorem first_sharp (T : Tetra a b c) (O : V) :
    Realized O a b c true false singleMixed singleMixedCaps 33856 ∧
    Realized O a b c false true singleReverse singleReverseCaps 33856 ∧
    Realized O a b c true true singleDouble singleDoubleCaps 33856 := by
  rw [show (33856:ℝ) = 914112/27 by norm_num]
  exact ⟨realized T singleMixed_exact.1 (by decide +kernel) (singleMixed_witness T O),
    realized T singleReverse_exact.1 (by decide +kernel) (singleReverse_witness T O),
    realized T singleDouble_exact.1 (by decide +kernel) (singleDouble_witness T O)⟩

/-- Double boat with both third arms, right at the second threshold. -/
theorem second_sharp (T : Tetra a b c) (O : V) :
    Realized O a b c true true dibarrelane dibarrelaneCaps (996872/27) :=
  realized T dibarrelane_exact.1 (by decide +kernel) (dibarrelane_witness T O)

/-- Both outcomes of the strong forced-completion theorem actually
occur, with all the remaining rays occupied by hydrogen. -/
theorem strong_cages (T : Tetra a b c) (O : V) :
    Realized O a b c false false adamantane adamantaneCaps (1672344/27) ∧
    Strong (carbons O a b c adamantane) (hydrogens O a b c adamantaneCaps) ∧
    Realized O a b c true false bridged bridgedCaps (1387200/27) ∧
    Strong (carbons O a b c bridged) (hydrogens O a b c bridgedCaps) := by
  have u := adamantane_witness T O
  have v := bridged_witness T O
  exact ⟨realized T adamantane_exact.1 (by decide +kernel) u,
    (u.screen_iff le_rfl le_rfl).mpr (by norm_num),
    realized T bridged_exact.1 (by decide +kernel) v,
    (v.screen_iff le_rfl le_rfl).mpr (by norm_num)⟩

assert_kernel_only tetra_exists
assert_kernel_only overlap
assert_kernel_only distal_square
assert_kernel_only realized
assert_kernel_only first_sharp
assert_kernel_only second_sharp
assert_kernel_only strong_cages

end
end TetraStereo.Combinatorics.HexagonHydrogen
