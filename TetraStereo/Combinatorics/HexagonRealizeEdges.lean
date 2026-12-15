import Mathlib.Tactic.FinCases
import TetraStereo.Combinatorics.HexagonRealize
import TetraStereo.Combinatorics.HexagonStripEdges

/-!
# From separation to an embedding of the entire labelled graph

The vertices have rung index 0,…,L and site 0=A, 1=X, 2=B. The bare
embedding predicate contains no exclusion radius for nonbonded pairs.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

noncomputable section

abbrev Site (L : ℕ) := Fin (L+1) × Fin 3

variable {L : ℕ} {A X B : ℕ → V}

def site (A X B : ℕ → V) (i : Site L) : V :=
  if i.2 = 0 then A i.1 else if i.2 = 1 then X i.1 else B i.1

/-- Exactly the two rails and the two edges of each rung, in both orders. -/
inductive Bond : Site L → Site L → Prop where
  | ax (i : Fin (L+1)) : Bond (i,0) (i,1)
  | bx (i : Fin (L+1)) : Bond (i,2) (i,1)
  | aa (i j : Fin (L+1)) (h : i.val+1 = j.val) : Bond (i,0) (j,0)
  | bb (i j : Fin (L+1)) (h : i.val+1 = j.val) : Bond (i,2) (j,2)
  | rev {i j : Site L} : Bond i j → Bond j i

def pos (A X B : ℕ → V) (i j : Site L) (s : ℝ) :=
  (1-s) • site A X B i + s • site A X B j

/-- Straight-edge embedding, independent of the conditions on bond angles. -/
structure Embedded (L : ℕ) (A X B : ℕ → V) : Prop where
  injective : Function.Injective (site (L := L) A X B)
  disjoint : ∀ {a b c d : Site L} {s t : ℝ}, Bond a b → Bond c d →
    a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
    pos A X B a b s ≠ pos A X B c d t
  common : ∀ {a b d : Site L} {s t : ℝ}, Bond a b → Bond a d → b ≠ d →
    s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
    pos A X B a b s = pos A X B a d t → s = 0 ∧ t = 0

theorem Embedded.rail_ne (he : Embedded L A X B) {i j : ℕ}
    (hi : i ≤ L) (hj : j ≤ L) (hne : i ≠ j) : A i ≠ A j := by
  intro h
  have hh := he.injective (a₁ := (⟨i, by omega⟩, 0)) (a₂ := (⟨j, by omega⟩, 0))
    (by simpa [site] using h)
  exact hne (congrArg (fun p : Site L => p.1.val) hh)

theorem Embedded.middle_ne (he : Embedded L A X B) {i j : ℕ}
    (hi : i ≤ L) (hj : j ≤ L) (hne : i ≠ j) : X i ≠ X j := by
  intro h
  have hh := he.injective (a₁ := (⟨i, by omega⟩, 1)) (a₂ := (⟨j, by omega⟩, 1))
    (by simpa [site] using h)
  exact hne (congrArg (fun p : Site L => p.1.val) hh)

theorem Ideal.length (h : Ideal L A X B) {i j : Site L} (e : Bond i j) :
    ‖site A X B i - site A X B j‖^2 = 1 := by
  induction e with
  | ax i => simpa [site] using h.first.rung i.val (by omega)
  | bx i => simpa [site] using h.second.rung i.val (by omega)
  | aa i j hij =>
    rw [norm_sub_rev]
    simpa [site, hij] using h.first.bond i.val (by omega)
  | bb i j hij =>
    rw [norm_sub_rev]
    simpa [site, hij] using h.second.bond i.val (by omega)
  | rev _ ih => rwa [norm_sub_rev]

private theorem site_cases (A X B : ℕ → V) (i : Site L) :
    site A X B i = A i.1 ∨ site A X B i = B i.1 ∨ site A X B i = X i.1 := by
  unfold site
  split_ifs <;> simp

private theorem same_rung (h : Ideal L A X B)
    (i : Fin (L+1)) (x y : Fin 3) (hne : x ≠ y) :
    1 ≤ ‖site A X B (i,x) - site A X B (i,y)‖ := by
  have hs {p q : V} (hu : 1 ≤ ‖p-q‖^2) : 1 ≤ ‖p-q‖ := by
    nlinarith only [hu, norm_nonneg (p-q)]
  have ax := hs (h.first.rung i.val (by omega)).ge
  have bx := hs (h.second.rung i.val (by omega)).ge
  have ab := hs ((by norm_num : (1:ℝ) ≤ 8/3).trans (h.rung i.val (by omega)).ge)
  fin_cases x <;> fin_cases y <;> first | exact (hne rfl).elim | norm_num [site]
  all_goals first | assumption | (rw [norm_sub_rev]; assumption)

theorem Ideal.all_separated (h : Ideal L A X B) (hs : Separated L A X B)
    {i j : Site L} (hne : i ≠ j) : 1 ≤ ‖site A X B i - site A X B j‖ := by
  rcases lt_trichotomy i.1.val j.1.val with hlt|heq|hgt
  · exact hs _ _ hlt (by omega) _ _ (site_cases _ _ _ i) (site_cases _ _ _ j)
  · obtain ⟨u,x⟩ := i
    obtain ⟨v,y⟩ := j
    have hv : u = v := Fin.ext heq
    subst v
    exact same_rung h u x y (fun hy => hne (by rw [hy]))
  · rw [norm_sub_rev]
    exact hs _ _ hgt (by omega) _ _ (site_cases _ _ _ j) (site_cases _ _ _ i)

theorem Ideal.embedding (h : Ideal L A X B) (hs : Separated L A X B) :
    Embedded L A X B := by
  constructor
  · intro i j he
    by_contra hne
    have claim := h.all_separated hs hne
    rw [he, sub_self, norm_zero] at claim
    norm_num at claim
  · intro a b c d s t hab hcd hac had hbc hbd hu hv
    exact no_cross (h.length hab) (h.length hcd)
      (h.all_separated hs hac) (h.all_separated hs had)
      (h.all_separated hs hbc) (h.all_separated hs hbd) hu hv
  · intro a b d s t hab had hbd hu hv he
    exact incident (h.length hab) (h.length had) (h.all_separated hs hbd) hu hv he

assert_kernel_only Ideal.length
assert_kernel_only Ideal.all_separated
assert_kernel_only Ideal.embedding
assert_kernel_only Embedded.rail_ne
assert_kernel_only Embedded.middle_ne

end

end TetraStereo.Combinatorics.HexagonStrip
