import EndocyclicVacancyThreshold
import TetraStereo.Engine.RingMancudePositions
import TetraStereo.OneCenter.LocalizedRule3ReferenceExchange

namespace NitrogenAxisGeometry
open TetraStereo.OneCenter TetraStereo.Engine CartesianPoint3 RingMancudePositions
open private pairing? from TetraStereo.Engine.RingMonoalkeneReport

/-- Every opposite transverse ray at the nitrogen end of C=N gives the
pairing calculated from its one real substituent. The axial offset is free. -/
theorem imine_completion (p q a b n lp : CartesianPoint3) (k t : ℚ) (positive : 0 < k)
    (opposite : RationalVector3.OppositeSideArm (displacement q n) (displacement q lp)
      (displacement p q) k t) :
    let side := rule3SideProduct p q
    pairing? (side a n) (side a lp) (side b n) (side b lp) =
      pairing? (side a n) (-(side a n)) (side b n) (-(side b n)) := by
  dsimp only
  rw [rule3SideProduct_exchangeRightReference p q a n lp k t opposite,
    rule3SideProduct_exchangeRightReference p q b n lp k t opposite,right_lone_pair_scale _ _ _ positive]

/-- On N=N both virtual ray directions and both axial offsets may be
chosen independently. The one real/real side product determines the pairing. -/
theorem diazene_completion (p q l r u v : CartesianPoint3) (k t j s : ℚ)
    (hk : 0 < k) (hj : 0 < j)
    (left : RationalVector3.OppositeSideArm (displacement p l) (displacement p u) (displacement p q) k t)
    (right : RationalVector3.OppositeSideArm (displacement q r) (displacement q v) (displacement p q) j s) :
    let side := rule3SideProduct p q
    pairing? (side l r) (side l v) (side u r) (side u v) =
      pairing? (side l r) (-(side l r)) (-(side l r)) (side l r) := by
  dsimp only
  rw [rule3SideProduct_exchangeLeftReference p q l u r k t left,
    rule3SideProduct_exchangeLeftReference p q l u v k t left,left_lone_pair_scale _ _ _ hk,
    rule3SideProduct_exchangeRightReference p q l r v j s right]
  have flip (x : ℚ) : -(-j*x) = -j*(-x) := by ring
  rw [flip,right_lone_pair_scale _ _ _ hj,neg_neg]

/-- A neutral N with one real ligand fixes its winner. The four strict
assignments then distinguish precisely changes of the carbon-end rank. -/
theorem imine_histories (cis fresh entered : Bool) :
    let a := (RingAlkeneConfiguration.Ranks.mk fresh entered true true).readings cis
    a.firstRoot = a.independent ∧ a.secondRoot = a.bothEntered ∧
      (a.independent = a.bothEntered ↔ fresh = entered) := by
  cases cis <;> cases fresh <;> cases entered <;> decide

open RawMolecule RingAlkeneSphereAudit RingRationalLigand
open private later from TetraStereo.Engine.RingAlkeneSphereAudit

/-- A frontier can start at any depth, with different but tied earlier rows. -/
private theorem prefix_shift {left right : Table}
    (ties : List.Forall₂ (fun x y => compareSparseCanonicalLayer compareRule1aValue x y = .eq) left right)
    (xs ys : Table) {k b} (found : scan xs ys = .first k b) :
    scan (left ++ xs) (right ++ ys) = .first (k+left.length) b := by
  induction ties with
  | nil => simpa using found
  | cons eq _ ih => simp [scan,eq,ih,later,Nat.add_assoc]

/-- The two attachments after arriving at a neutral amine N. Each methyl
replaces one H. Rows are addressed from the original alkene-end root. -/
def nitrogenRow (paths : List Nat × List Nat) (methyls : Fin 3) : List (List Nat × ℚ) :=
  [(paths.1,if methyls.val > 0 then 6 else 1),(paths.2,if methyls.val == 2 then 6 else 1)]

/-- A fresh return to imine N presents two terminal copies of the starting
carbon. This wins against NH₂ and NHMe. Against NMe₂ the two labels tie and
the continuing methyl ligand wins one sphere later. -/
theorem molecular_amine_return {m : RawMolecule} {h : List Nat} {a b : Nat} {paths}
    {left right tail : Table} (methyls : Fin 3)
    (ties : List.Forall₂ (fun x y => compareSparseCanonicalLayer compareRule1aValue x y = .eq) left right)
    (ring : EndocyclicVacancyThreshold.rows m h a = some (left ++ [nitrogenRow paths 2]))
    (side : EndocyclicVacancyThreshold.rows m h b = some (right ++ nitrogenRow paths methyls :: tail))
    (continues : methyls = 2 → tail ≠ []) :
    mancude1966Arms? m h a b = some (.first ((if methyls = 2 then 1 else 0)+left.length) (methyls != 2)) := by
  change (do
    let x ← EndocyclicVacancyThreshold.rows m h a
    let y ← EndocyclicVacancyThreshold.rows m h b
    return scan x y) = _
  rw [ring,side]
  apply congrArg some
  apply prefix_shift ties
  have cc : compareRule1aValue 6 6 = .eq := by decide
  have ch : compareRule1aValue 6 1 = .gt := by decide
  fin_cases methyls <;> simp [nitrogenRow,scan,compareSparseCanonicalLayer,List.compareLex_cons_cons,
    compareSparseCanonicalEntry_samePath,cc,ch,later] at *
  cases tail <;> simp_all [scan,List.compareLex]

end NitrogenAxisGeometry
assert_kernel_only NitrogenAxisGeometry.imine_completion
assert_kernel_only NitrogenAxisGeometry.diazene_completion
assert_kernel_only NitrogenAxisGeometry.imine_histories
assert_kernel_only NitrogenAxisGeometry.molecular_amine_return
