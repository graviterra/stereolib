import TetraStereo.Combinatorics.UniversalCellAlgebraicRankQuery
import TetraStereo.Combinatorics.UniversalCellThresholdBase

/-!
# Selecting the exact algebraic endpoint of an upward family

The threshold need not be rational, so we resolve each branch guard
by asking whether it holds at the unique point of the boundary formula.
Only the original family's polynomial is used to select and order roots.
The same encoding works for singletons presented directly.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Polynomial Set

def queryAt (s : Formula Unit) : Branch Unit ℤ → ℤ
  | .leaf k => k
  | .fork g l r =>
    if decideSat [()] (.and s g) then queryAt s l else queryAt s r

theorem queryAt_spec (s : Formula Unit) (a : ℝ) (h : ∀ t : ℝ, t ∈ ray s ↔ t = a)
    (q : Branch Unit ℤ) : queryAt s q = q.read (fun _ => a) := by
  classical
  induction q with
  | leaf => rfl
  | fork g l r hl hr =>
    have eq : decideSat [()] (.and s g) = true ↔ g.Holds (fun _ => a) := by
      rw [unit_sat_iff]
      constructor
      · rintro ⟨t,hs,hg⟩
        exact (h t).mp hs ▸ hg
      intro hg
      exact ⟨a,(h a).mpr rfl,hg⟩
    simp only [queryAt,Branch.read,hl,hr,eq]

/-- Use s to specify which root of q to select. -/
def encodeRoot (s : Formula Unit) (q : List ℚ) : RootCode :=
  (q,(queryAt s (rankQuery q)).toNat / 4)

theorem encodeRoot_spec (s : Formula Unit) (a : ℝ) (h : ∀ t : ℝ, t ∈ ray s ↔ t = a)
    (q : List ℚ) (hn : readCoeffs q ≠ 0) (hr : aeval a (readCoeffs q) = 0) :
    Represents (encodeRoot s q) a := by
  refine ⟨(mem_realRoots _ _).mpr ⟨hn,hr⟩,?_⟩
  simp only [encodeRoot,queryAt_spec s a h,rankQuery_spec]
  omega

def singletonCode (s : Formula Unit) : RootCode := encodeRoot s (cutCoeffs s)

theorem singletonCode_spec (s : Formula Unit) (a : ℝ)
    (h : ∀ t : ℝ, s.Holds (fun _ => t) ↔ t = a) : Represents (singletonCode s) a :=
  encodeRoot_spec s a h _ (cutPolynomial_spec s).1 (cut_at_singleton s a h)

/-- The threshold code is meaningful for nonempty upward families
bounded below. It works for both attained and unattained boundaries. -/
def rootCode (f : Formula Unit) : RootCode :=
  encodeRoot (boundary f) (cutCoeffs f)

theorem rootCode_spec (f : Formula Unit) (up : Upward f)
    (hne : (ray f).Nonempty) (hb : BddBelow (ray f)) :
    Represents (rootCode f) (sInf (ray f)) :=
  encodeRoot_spec (boundary f) _ (fun t =>
    (boundary_iff f up hb t).trans (and_iff_right hne)) _
    (cutPolynomial_spec f).1 (cut_at_infimum f hne hb)

theorem rootCode_iff (f : Formula Unit) (up : Upward f)
    (hne : (ray f).Nonempty) (hb : BddBelow (ray f)) (x : ℝ) :
    Represents (rootCode f) x ↔ x = sInf (ray f) :=
  ⟨fun h => h.unique (rootCode_spec f up hne hb),fun eq => eq.symm ▸ rootCode_spec f up hne hb⟩

/-- Undo the encoding as an ordinary rational formula. Invalid codes
have an empty realization set, including a zero polynomial. -/
def codeExpr : List ℚ → Expr Unit
  | [] => 0
  | x::xs => .rat x + .var () * codeExpr xs

theorem codeExpr_eval (q : List ℚ) (a : ℝ) :
    (codeExpr q).eval (fun _ => a) = aeval a (readCoeffs q) := by
  induction q with
  | nil => simp [codeExpr,readCoeffs]
  | cons x xs ih => simp [codeExpr,readCoeffs,ih]

def decodeRoot (c : RootCode) : Formula Unit :=
  .and ((UP.zeroTest (c.1.map Expr.rat)).not)
    (.and (.eq (codeExpr c.1) 0)
      ((rankQuery c.1).choose fun z => if z = 4 * (c.2:ℤ) then .top else .bot))

theorem decodeRoot_iff (c : RootCode) (a : ℝ) :
    a ∈ ray (decodeRoot c) ↔ Represents c a := by
  have none : (UP.zeroTest (c.1.map Expr.rat)).Holds (fun _ : Unit => a) ↔
      readCoeffs c.1 = 0 := by
    rw [UP.holds_zeroTest,rational_spec]
    exact ⟨fun h => by_contra (fun ne => map_ne_zero ne h),fun h => by rw [h,Polynomial.map_zero]⟩
  simp only [ray,mem_setOf_eq,decodeRoot,Formula.Holds,none,codeExpr_eval,Branch.holds_choose,
    rankQuery_spec,Represents,mem_realRoots,Expr.eval_ofNat,Nat.cast_zero]
  split <;> simp_all [Ne]

theorem rootCode_roundtrip (f : Formula Unit) (up : Upward f)
    (hne : (ray f).Nonempty) (hb : BddBelow (ray f)) :
    ray (decodeRoot (rootCode f)) = {sInf (ray f)} := by
  ext x
  rw [decodeRoot_iff,rootCode_iff f up hne hb,mem_singleton_iff]

assert_kernel_only queryAt_spec
assert_kernel_only encodeRoot_spec
assert_kernel_only singletonCode_spec
assert_kernel_only rootCode_spec
assert_kernel_only decodeRoot_iff
assert_kernel_only rootCode_roundtrip

end TetraStereo.Combinatorics.Universal.Cell
