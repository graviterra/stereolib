import TetraStereo.Combinatorics.UniversalShellArithmetic

/-!
# Finite polynomial compiler for hydrogen completion

A single assignment chooses four rays at every listed carbon. All
carbon neighbours at unit distance must use these rays. The vacancy
tests compare a proposed endpoint with every carbon in the same
assignment. Their results determine which CH and HH comparisons apply.
-/

namespace TetraStereo.Combinatorics.UniversalShell

open HexagonCage HexagonHydrogen HexagonStrip
open scoped InnerProductSpace

open Universal

variable {I α : Type}

def guardTest (P : Prop) [Decidable P] (f : Formula α) : Formula α :=
  if P then f else .top

theorem holds_guardTest (ρ : α → ℝ) (P : Prop) [Decidable P] (f : Formula α) :
    (guardTest P f).Holds ρ ↔ (P → f.Holds ρ) := by
  by_cases h : P <;> simp [guardTest,h]

def vacantTest (atoms : List I) (v : I → Vec α) (r : I → Fin 4 → Vec α)
    (i : I) (k : Fin 4) : Formula α :=
  .all atoms fun j => .not (same (v j) (sum3 (v i) (r i k)))

theorem holds_vacantTest (atoms : List I) (v : I → Vec α) (r : I → Fin 4 → Vec α)
    (ρ : α → ℝ) (full : ∀ i, i ∈ atoms) (i : I) (k : Fin 4) :
    (vacantTest atoms v r i k).Holds ρ ↔
      Vacant (fun i => Vec.realize ρ (v i)) (fun i k => Vec.realize ρ (r i k)) i k := by
  simp [vacantTest,full,holds_same,eval_sum3,Vacant]

variable (G : I → I → Prop) [DecidableEq I] [DecidableRel G]
  (atoms : List I) (v : I → Vec α) (r : I → Fin 4 → Vec α)

def compile : Formula α :=
  .and (.all atoms fun i => .all (List.finRange 4) fun k => .eq (sq3 (r i k)) 1) <|
  .and (.all atoms fun i => .all (List.finRange 4) fun k => .all (List.finRange 4) fun l =>
      guardTest (k ≠ l) (tetra3 (r i k) (r i l))) <|
  .and (.all atoms fun i => .all atoms fun j =>
      .imp (.eq (sq3 (diff (v j) (v i))) 1)
        (.any (List.finRange 4) fun k => same (diff (v j) (v i)) (r i k))) <|
  .and (.all atoms fun i => .all atoms fun j =>
      guardTest (i ≠ j) (guardTest (¬ G i j) (.lt 23716 (ccExpr (v i) (v j))))) <|
  .and (.all atoms fun i => .all (List.finRange 4) fun k =>
      .imp (vacantTest atoms v r i k) (.all atoms fun j =>
        guardTest (i ≠ j) (.lt 30361 (chExpr (v i) (r i k) (v j))))) <|
  .all atoms fun i => .all (List.finRange 4) fun k =>
    .imp (vacantTest atoms v r i k) (.all atoms fun j => .all (List.finRange 4) fun l =>
      .imp (vacantTest atoms v r j l) (guardTest (i ≠ j)
        (.lt 33856 (hhExpr (v i) (r i k) (v j) (r j l)))))

theorem compile_iff (ρ : α → ℝ) (full : ∀ i, i ∈ atoms) :
    (compile G atoms v r).Holds ρ ↔
      Valid G (fun i => Vec.realize ρ (v i)) (fun i k => Vec.realize ρ (r i k)) := by
  simp [-sq_eq_one_iff,compile,full,List.mem_finRange,holds_guardTest,holds_tetra3,holds_same,
    holds_vacantTest atoms v r ρ full,eval_sq3,eval_diff,eval_ccExpr,eval_chExpr,eval_hhExpr]
  constructor
  · rintro ⟨hu,ht,hc,hcc,hch,hhh⟩
    exact ⟨hu,ht,hc,hcc,hch,hhh⟩
  · intro h
    exact ⟨h.unit,h.tetra,h.carbon,h.cc,h.ch,h.hh⟩

assert_kernel_only holds_guardTest
assert_kernel_only holds_vacantTest
assert_kernel_only compile_iff

end TetraStereo.Combinatorics.UniversalShell
