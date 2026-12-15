import TetraStereo.Combinatorics.UniversalPotential

/-!
# Finite gate names and unique witness

The natural-number compiler uses exactly the prefix of length size.
On this prefix the finite renaming is the identity on indices. Its
fallback at other indices is immaterial by graph_spec. Consequently a
valid input has precisely one assignment of the entire finite gate type.
-/
namespace TetraStereo.Combinatorics.Universal.Potential
variable {α : Type}

abbrev Aux (p : Potential α) := Fin p.size

def index (p : Potential α) (j : ℕ) : p.Aux :=
  if h : j < p.size then ⟨j,h⟩ else ⟨0,p.size_pos⟩

@[simp] theorem index_val (p : Potential α) (i : p.Aux) : p.index i.val = i := by
  simp [index,i.isLt]

def compact (p : Potential α) : α ⊕ ℕ → α ⊕ p.Aux := Sum.map id p.index

def finiteGraph (p : Potential α) : Formula (α ⊕ p.Aux) := p.graph.rename p.compact

def finiteOutput (p : Potential α) : Expr (α ⊕ p.Aux) := p.output.rename p.compact

theorem compact_elim (p : Potential α) (ρ : α → ℝ) (σ : p.Aux → ℝ) :
    (Sum.elim ρ σ ∘ p.compact) = Sum.elim ρ (σ ∘ p.index) := by
  funext z
  cases z <;> rfl

theorem finite_eval (p : Potential α) (ρ : α → ℝ) (σ : p.Aux → ℝ) :
    p.finiteOutput.eval (Sum.elim ρ σ) = p.output.eval (Sum.elim ρ (σ ∘ p.index)) := by
  rw [finiteOutput,Expr.eval_rename,compact_elim]

theorem finite_holds (p : Potential α) (ρ : α → ℝ) (σ : p.Aux → ℝ) :
    p.finiteGraph.Holds (Sum.elim ρ σ) ↔ p.graph.Holds (Sum.elim ρ (σ ∘ p.index)) := by
  rw [finiteGraph,Formula.holds_rename,compact_elim]

theorem finite_spec (p : Potential α) (ρ : α → ℝ) (σ : p.Aux → ℝ) :
    p.finiteGraph.Holds (Sum.elim ρ σ) ↔
      p.Defined ρ ∧ σ = fun i => p.canonical ρ i.val := by
  rw [finite_holds,graph_spec]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    funext i
    simpa using h i.val (List.mem_range.mpr i.isLt)
  rintro rfl j hj
  have lt := List.mem_range.mp hj
  simp [index,lt]

theorem finite_sound (p : Potential α) (ρ : α → ℝ) (σ : p.Aux → ℝ)
    (h : p.finiteGraph.Holds (Sum.elim ρ σ)) :
    p.Value ρ (p.finiteOutput.eval (Sum.elim ρ σ)) := by
  rw [finite_eval]
  exact p.sound ρ _ ((p.finite_holds ρ σ).mp h)

theorem finite_complete (p : Potential α) (ρ : α → ℝ) (h : p.Defined ρ) :
    ∃ σ : p.Aux → ℝ, p.finiteGraph.Holds (Sum.elim ρ σ) :=
  ⟨_,(p.finite_spec ρ _).mpr ⟨h,rfl⟩⟩

theorem finite_unique (p : Potential α) (ρ : α → ℝ) :
    (∃! σ : p.Aux → ℝ, p.finiteGraph.Holds (Sum.elim ρ σ)) ↔ p.Defined ρ := by
  constructor
  · rintro ⟨σ,h,_⟩
    exact (p.finite_sound ρ σ h).1
  intro h
  exact ⟨_,(p.finite_spec ρ _).mpr ⟨h,rfl⟩,fun σ hs => ((p.finite_spec ρ σ).mp hs).2⟩

theorem finite_iff (p : Potential α) (ρ : α → ℝ) (x : ℝ) :
    (∃ σ : p.Aux → ℝ, p.finiteGraph.Holds (Sum.elim ρ σ) ∧
       p.finiteOutput.eval (Sum.elim ρ σ) = x) ↔ p.Value ρ x := by
  constructor
  · rintro ⟨σ,h,rfl⟩
    exact p.finite_sound ρ σ h
  intro v
  obtain ⟨σ,h⟩ := p.finite_complete ρ v.1
  exact ⟨σ,h,(p.finite_sound ρ σ h).unique v⟩

assert_kernel_only finite_spec
assert_kernel_only finite_sound
assert_kernel_only finite_complete
assert_kernel_only finite_unique
assert_kernel_only finite_iff

end TetraStereo.Combinatorics.Universal.Potential
