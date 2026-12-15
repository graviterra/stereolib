import TetraStereo.Combinatorics.UniversalHingeChainBounds

/-! # Exact chain formula for the executable network solver

A right-associated chain of at least two strictly positive lengths
has an open interval of endpoint distances. A singleton requires the
specified distance exactly. The empty input is invalid. -/

namespace TetraStereo.Combinatorics.Universal.Hinge

def Net.chain : List ℚ → Net
  | [] => .leaf (.exactly 0)
  | [x] => .leaf (.exactly x)
  | x::y::xs => .series (.leaf (.exactly x)) (Net.chain (y::xs))

def chainBand (x : ℚ) (xs : List ℚ) :=
  if xs.isEmpty then Window.exactly x else Window.opened (chainLow (x::xs)) (x::xs).sum

theorem chainBand_bounds (x : ℚ) (xs : List ℚ) (hx : 0 < x) :
    (chainBand x xs).lo = chainLow (x::xs) ∧ (chainBand x xs).hi = (x::xs).sum := by
  cases xs with
  | nil => simp [chainBand,Window.exactly,Window.closed,chainLow_single x hx]
  | cons => exact ⟨rfl,rfl⟩

theorem solve_single (x : ℚ) (hx : 0 < x) :
    (Net.leaf (.exactly x)).solve = some (.exactly x) := by
  have ok : (Window.exactly x).valid = true := by
    simp [Window.exactly,Window.closed,Window.valid,hx]
  rw [Net.solve]
  change (if (Window.exactly x).valid then some (Window.exactly x) else none) = _
  rw [if_pos ok]

theorem solve_join {P Q : Net} {u v : Window} (hp : P.solve = some u) (hq : Q.solve = some v)
    (valid : (u.series v).valid = true) : (P.series Q).solve = some (u.series v) := by
  rw [Net.solve,hp,hq]
  change (if (u.series v).valid then some (u.series v) else none) = _
  rw [if_pos valid]

theorem solve_chain_cons (x : ℚ) (xs : List ℚ) (pos : ∀ y ∈ x::xs, 0 < y) :
    (Net.chain (x::xs)).solve = some (chainBand x xs) := by
  induction xs generalizing x with
  | nil => exact solve_single x (pos x (List.mem_cons_self ..))
  | cons y xs ih =>
    have hx := pos x (List.mem_cons_self ..)
    have hy := pos y (by simp)
    have tail := ih y (fun z m => pos z (List.mem_cons_of_mem _ m))
    obtain ⟨l,r⟩ := chainBand_bounds y xs hy
    have eq : (Window.exactly x).series (chainBand y xs) =
        Window.opened (chainLow (x::y::xs)) (x::y::xs).sum := by
      rw [Window.series,l,r]
      change Window.opened (max (max (x-(y::xs).sum) (chainLow (y::xs)-x)) 0)
        (x+(y::xs).sum) = _
      rw [chainLow_step _ _ hx]
      simp only [List.sum_cons]
    have valid : ((Window.exactly x).series (chainBand y xs)).valid = true := by
      rw [eq,Window.valid,decide_eq_true_eq]
      have e := chain_strict x y xs pos
      exact ⟨lt_of_le_of_lt (le_max_left _ _) e,Or.inl e⟩
    rw [Net.chain,solve_join (solve_single x hx) tail valid,eq]
    rfl

theorem solve_chain (xs : List ℚ) (m : 2 ≤ xs.length) (pos : ∀ x ∈ xs, 0 < x) :
    (Net.chain xs).solve = some (Window.opened (chainLow xs) xs.sum) := by
  match xs with
  | [] | [_] => simp at m
  | x::y::ys => exact solve_chain_cons x (y::ys) pos

theorem fits_chain (xs : List ℚ) (m : 2 ≤ xs.length) (pos : ∀ x ∈ xs, 0 < x) (d : ℝ) :
    (Net.chain xs).Fits d ↔ (chainLow xs : ℝ) < d ∧ d < (xs.sum : ℝ) := by
  have n : (0:ℝ) ≤ chainLow xs := by
    exact_mod_cast (show 0 ≤ chainLow xs from le_max_left ..)
  rw [← Net.solve_iff,solve_chain xs m pos]
  simp only [Option.some.injEq,exists_eq_left',Window.opened_iff]
  exact ⟨And.right,fun h => ⟨n.trans_lt h.1,h⟩⟩

assert_kernel_only chainBand_bounds
assert_kernel_only solve_single
assert_kernel_only solve_join
assert_kernel_only solve_chain_cons
assert_kernel_only solve_chain
assert_kernel_only fits_chain
end TetraStereo.Combinatorics.Universal.Hinge
