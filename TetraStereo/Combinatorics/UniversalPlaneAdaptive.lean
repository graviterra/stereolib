import TetraStereo.Combinatorics.UniversalPlaneQueries

/-!
# Adaptive distance oracles

At a node the next subtree may depend on the entire real answer.
For any always-correct tree the bound holds for each possible input.
A matching nonadaptive tree exists. Its decoder uses classical choice
and is a query-complexity construction, separate from the RAM solver.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
noncomputable section
variable {I : Type}

inductive Policy (I : Type) where
  | done : (I → I → ℝ) → Policy I
  | ask : (I × I) → (ℝ → Policy I) → Policy I

namespace Policy

def trace (T : I → I → ℝ) : Policy I → List (I × I)
  | done _ => []
  | ask e f => e :: trace T (f (T e.1 e.2))

def result (T : I → I → ℝ) : Policy I → (I → I → ℝ)
  | done R => R
  | ask e f => result T (f (T e.1 e.2))

theorem agree (T U : I → I → ℝ) (P : Policy I)
    (h : ∀ e ∈ trace T P, U e.1 e.2 = T e.1 e.2) : result U P = result T P := by
  induction P with
  | done => rfl
  | ask e f ih =>
    rw [result,result,h e (by simp [trace])]
    exact ih _ (fun z hz => h z (List.mem_cons_of_mem _ hz))

def fixed : List (I × I) → (List ℝ → I → I → ℝ) → Policy I
  | [],d => done (d [])
  | e :: es,d => ask e (fun a => fixed es (fun w => d (a::w)))

theorem fixed_trace (T : I → I → ℝ) (es : List (I × I)) (d : List ℝ → I → I → ℝ) :
    trace T (fixed es d) = es := by
  induction es generalizing d with
  | nil => rfl
  | cons e es ih => rw [fixed,trace,ih]

theorem fixed_result (T : I → I → ℝ) (es : List (I × I)) (d : List ℝ → I → I → ℝ) :
    result T (fixed es d) = d (es.map fun e => T e.1 e.2) := by
  induction es generalizing d with
  | nil => rfl
  | cons e es ih => rw [fixed,result,ih]; rfl

end Policy

variable (F : Frame I) (E : I → I → Prop) (hu : 0 < F.u) (hw : 0 < F.w) (r : F.Realization)

def Correct (P : Policy I) :=
  ∀ T : F.Completions E r, Policy.result T.val.val P = T.val.val

include hu hw in
theorem adaptive_lower [Finite I] (P : Policy I) (ok : F.Correct E r P)
    (T : F.Completions E r) :
    Nat.card (F.Part E) - 1 ≤ (Policy.trace T.val.val P).length := by
  obtain ⟨⟨_,p,rfl⟩,hit⟩ := T
  let es := Policy.trace (F.distances p).val P
  have isolate : F.Isolates E p es.get := by
    intro U known
    have agree := Policy.agree (F.distances p).val U.val.val P (by
      intro e he
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (show e ∈ es from he)
      exact known j)
    have fit : F.Matches E r U.val :=
      fun i j ij => (U.property i j ij).trans (hit i j ij)
    rw [ok ⟨U.val,fit⟩,ok ⟨F.distances p,hit⟩] at agree
    exact Subtype.ext (Subtype.ext agree)
  simpa only [Nat.card_fin] using F.query_lower E hu hw p es.get isolate

include hu hw in
theorem fixed_optimal [Finite I] :
    ∃ es : List (I × I), es.length = Nat.card (F.Part E) - 1 ∧
      ∀ p : F.Realization, ∃ P, F.Correct E p P ∧ ∀ T, Policy.trace T P = es := by
  classical
  obtain ⟨J,fin,q,len,iso⟩ := F.query_star E hu hw
  let k := Finite.equivFin J
  let es := (List.finRange (Nat.card J)).map (fun x => q (k.symm x))
  have mem (j : J) : q j ∈ es := List.mem_map.mpr
    ⟨k j,List.mem_finRange _,by simp⟩
  refine ⟨es,by simp only [es,List.length_map,List.length_finRange,len],?_⟩
  intro p
  let answers (T : F.Completions E p) := es.map fun e => T.val.val e.1 e.2
  have inject : Function.Injective answers := by
    rintro ⟨⟨_,a,rfl⟩,ha⟩ U equal
    have fit : F.Matches E a U.val :=
      fun i j h => (U.property i j h).trans (ha i j h).symm
    have h : (⟨U.val,fit⟩ : F.Completions E a) = F.baseTable E a := by
      apply iso a
      intro j
      exact (List.map_inj_left.mp equal (q j) (mem j)).symm
    exact Subtype.ext (congrArg (fun t : F.Completions E a => t.val) h.symm)
  letI : Nonempty (F.Completions E p) := ⟨F.baseTable E p⟩
  let d := fun w => (Function.invFun answers w).val.val
  refine ⟨Policy.fixed es d,?_,fun T => Policy.fixed_trace T es d⟩
  intro T
  rw [Policy.fixed_result]
  change (Function.invFun answers (answers T)).val.val = T.val.val
  rw [Function.leftInverse_invFun inject T]

assert_kernel_only Policy.agree
assert_kernel_only adaptive_lower
assert_kernel_only fixed_optimal
end
end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
