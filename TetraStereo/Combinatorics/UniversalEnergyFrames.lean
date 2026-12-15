import TetraStereo.Combinatorics.UniversalEnergyMotion

/-!
# Joint assignments of several exact placements

One row contains coordinates and its own potential gates. Inter-row
tests see only those coordinates. A strict proximity test and its
Boolean negation handle the boundary at twice the requested radius.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
variable {α : Type} {n : ℕ} (D : Formula α) (p : Potential α) (a : ℚ)

abbrev Row (p : Potential α) (n : ℕ) := Fin n × (α ⊕ p.Aux)
def row (p : Potential α) (ρ : Row p n → ℝ) (j : Fin n) (i : α) := ρ (j,.inl i)

def frames (n : ℕ) : Formula (Row p n) :=
  .all (List.finRange n) fun j => (levelF D p a).rename (Prod.mk j)

theorem frames_iff (ρ : Row p n → ℝ) :
    (frames D p a n).Holds ρ ↔ ∀ j, (levelF D p a).Holds (ρ ∘ Prod.mk j) := by
  simp [frames,Formula.holds_rename]

theorem frames_sat_iff (f : Formula (Row p n)) (P : (Fin n → α → ℝ) → Prop)
    (spec : ∀ ρ, f.Holds ρ ↔ P (row p ρ)) :
    ((frames D p a n).and f).Sat ↔ ∃ z, (∀ j, z j ∈ below D p a) ∧ P z := by
  constructor
  · rintro ⟨ρ,h,h'⟩
    refine ⟨row p ρ,?_,(spec ρ).mp h'⟩
    intro j
    have hj := (frames_iff D p a ρ).mp h j
    obtain ⟨hd,he⟩ := project D p _ hj.1
    exact ⟨hd,he.le.trans hj.2⟩
  rintro ⟨z,hz,hp⟩
  choose w hw using fun j => p.finite_complete (z j) (hz j).1.2
  let ρ : Row p n → ℝ := fun ji => Sum.elim (z ji.1) (w ji.1) ji.2
  refine ⟨ρ,(frames_iff D p a ρ).mpr ?_,(spec ρ).mpr hp⟩
  intro j
  exact ⟨⟨(Formula.holds_rename ..).mpr (hz j).1.1,hw j⟩,
    (p.finite_sound _ _ (hw j)).2.ge.trans (hz j).2⟩

variable (xs : List α)
def rowNames (n : ℕ) := (List.finRange n).product (names p xs)

theorem rowNames_full (full : ∀ i, i ∈ xs) (n : ℕ) : ∀ j, j ∈ rowNames p xs n :=
  fun _ => List.mem_product.mpr ⟨List.mem_finRange _,names_full p xs full _⟩

def closeF (ε : ℚ) (j k : Fin n) : Formula (Row p n) :=
  .all xs fun i =>
    let d : Expr (Row p n) := .var (j,.inl i) - .var (k,.inl i)
    .and (.lt (0 - .rat (2*ε)) d) (.lt d (.rat (2*ε)))

theorem close_iff [Fintype α] (full : ∀ i, i ∈ xs) {ε : ℚ} (he : 0 < ε)
    (j k : Fin n) (ρ : Row p n → ℝ) :
    (closeF p xs ε j k).Holds ρ ↔ dist (row p ρ j) (row p ρ k) < 2 * (ε : ℝ) := by
  have pos : (0:ℝ) < 2 * (ε : ℝ) := by positivity
  simp [closeF,full,dist_pi_lt_iff pos,Real.dist_eq,abs_lt,row]

def matchF (j : Fin n) (x : α → ℚ) : Formula (Row p n) :=
  .all xs fun i => .eq (.var (j,.inl i)) (.rat (x i))

theorem match_iff (full : ∀ i, i ∈ xs) (j : Fin n) (x : α → ℚ) (ρ : Row p n → ℝ) :
    (matchF p xs j x).Holds ρ ↔ row p ρ j = realPoint x := by
  simp [matchF,full,row,realPoint,funext_iff]

assert_kernel_only frames_sat_iff
assert_kernel_only close_iff
end TetraStereo.Combinatorics.Universal.Energy
