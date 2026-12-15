import TetraStereo.Combinatorics.UniversalChoiceLineGap
import TetraStereo.Combinatorics.UniversalCellAlgebraicRank

/-!
# Computing a small rational polynomial with a feasible root

Try the cut polynomial with an anchor, then its derivative, then its
two unit translates. A successful branch suffices, so the output
polynomial is never the product of all four. Its degree is at most the
sum of the input comparison degree bounds plus one.
-/

namespace TetraStereo.Combinatorics.Universal.Choice

open Polynomial Set Cell

/-- Horner step for substitution X ↦ X + c, using rational arithmetic. -/
def linearStep (c a : ℚ) : List ℚ → List ℚ
  | [] => [a]
  | b::bs => (a + c*b) :: linearStep c b bs

def translate (c : ℚ) : List ℚ → List ℚ
  | [] => []
  | a::as => linearStep c a (translate c as)

theorem linearStep_spec (c a : ℚ) (q : List ℚ) :
    readCoeffs (linearStep c a q) = C a + (X + C c) * readCoeffs q := by
  induction q generalizing a with
  | nil => simp [linearStep,readCoeffs]
  | cons b bs ih =>
    rw [linearStep,readCoeffs,ih,readCoeffs,map_add,map_mul]
    ring

theorem translate_spec (c : ℚ) (q : List ℚ) :
    readCoeffs (translate c q) = (readCoeffs q).comp (X + C c) := by
  induction q with
  | nil => simp [translate,readCoeffs]
  | cons a as ih => simp [translate,linearStep_spec,readCoeffs,ih,add_comp,mul_comp]

def coeffs (p : UP Unit) : List ℚ := p.map (Expr.evalQ (fun _ => 0))

def candidates (f : Formula Unit) (q : List ℚ) : Formula Unit :=
  .and f (.eq (codeExpr q) 0)

theorem candidates_iff (f : Formula Unit) (q : List ℚ) (x : ℝ) :
    x ∈ ray (candidates f q) ↔ x ∈ ray f ∧ aeval x (readCoeffs q) = 0 := by
  simp [candidates,ray,codeExpr_eval]

def acceptsRoot (f : Formula Unit) (q : List ℚ) := decideSat [()] (candidates f q)

/-- The fallback is arbitrary for an empty input, where the selector
will have no real point. -/
def trial (f : Formula Unit) (p : UP Unit) :=
  let q := coeffs p
  if acceptsRoot f q then q
  else
    let d := coeffs (UP.deriv p)
    if acceptsRoot f d then d
    else
      let l := translate 1 q
      if acceptsRoot f l then l else translate (-1) q

def sampleCoeffs (f : Formula Unit) := trial f (anchored f)

theorem sampleCoeffs_spec (f : Formula Unit) :
    readCoeffs (sampleCoeffs f) ≠ 0 ∧
    (readCoeffs (sampleCoeffs f)).natDegree ≤ Energy.cutBound () f + 1 := by
  let q := coeffs (anchored f)
  have eq : (readCoeffs q).map (algebraMap ℚ ℝ) = coverPoly f :=
    readCoeffs_map (anchored f)
  have hd : (readCoeffs (coeffs (UP.deriv (anchored f)))).map (algebraMap ℚ ℝ) =
      derivative (coverPoly f) := by
    rw [coeffs,readCoeffs_map,UP.spec_deriv]; rfl
  obtain ⟨hn,hp,hb,_⟩ := coverPoly_spec f
  have deg : (readCoeffs q).natDegree = (coverPoly f).natDegree := by
    rw [← eq,natDegree_map]
  have shift (c : ℚ) : readCoeffs (translate c q) ≠ 0 ∧
      (readCoeffs (translate c q)).natDegree ≤ Energy.cutBound () f + 1 := by
    have d : (readCoeffs (translate c q)).natDegree = (coverPoly f).natDegree := by
      rw [translate_spec,natDegree_comp,natDegree_X_add_C,mul_one,deg]
    exact ⟨fun h => hp.ne (by rw [← d,h,natDegree_zero]),d.le.trans hb⟩
  unfold sampleCoeffs trial
  dsimp only
  split
  · exact ⟨fun h => hn (by rw [← eq,h,Polynomial.map_zero]),deg.le.trans hb⟩
  split
  · refine ⟨fun h => hp.ne (natDegree_eq_zero_of_derivative_eq_zero ?_).symm,?_⟩
    · rw [← hd,h,Polynomial.map_zero]
    rw [← natDegree_map (p := readCoeffs _) (f := algebraMap ℚ ℝ),hd]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hb)
  split
  · exact shift 1
  exact shift (-1)

theorem sampleCoeffs_feasible (f : Formula Unit) (hs : f.Sat) :
    (ray (candidates f (sampleCoeffs f))).Nonempty := by
  obtain ⟨ρ,hρ⟩ := hs
  let p := anchored f
  let q := coeffs p
  have eq : (readCoeffs q).map (algebraMap ℚ ℝ) = coverPoly f := readCoeffs_map p
  have hd : (readCoeffs (coeffs (UP.deriv p))).map (algebraMap ℚ ℝ) =
      derivative (coverPoly f) := by
    rw [coeffs,readCoeffs_map,UP.spec_deriv]; rfl
  have shift (c : ℚ) (x : ℝ) : aeval x (readCoeffs (translate c q)) =
      (coverPoly f).eval (x + c) := by
    rw [translate_spec,aeval_comp,← eq,eval_map_algebraMap]
    simp
  have hit (a : List ℚ) (x : ℝ) (hx : x ∈ ray f) (he : aeval x (readCoeffs a) = 0) :
      acceptsRoot f a = true :=
    (unit_sat_iff _).mpr ⟨x,(candidates_iff _ _ _).mpr ⟨hx,he⟩⟩
  rw [← unit_sat_iff]
  change acceptsRoot f (trial f p) = true
  unfold trial
  dsimp only
  split
  · assumption
  next hq =>
    split
    · assumption
    next hd' =>
      split
      · assumption
      next hl =>
        rcases finite_sample f (x := ρ ()) hρ with hr|⟨x,hx,hr⟩|⟨x,hx,hr⟩|⟨x,hx,hr⟩
        · exact (hq (hit q (ρ ()) hρ (by rw [← eval_map_algebraMap,eq,hr]))).elim
        · exact (hd' (hit _ x hx (by rw [← eval_map_algebraMap,hd,hr]))).elim
        · exact (hl (hit _ x hx (by rw [shift]; simpa using hr))).elim
        exact hit _ x hx (by rw [shift]; simpa [sub_eq_add_neg] using hr)

assert_kernel_only translate_spec
assert_kernel_only sampleCoeffs_spec
assert_kernel_only sampleCoeffs_feasible

end TetraStereo.Combinatorics.Universal.Choice
