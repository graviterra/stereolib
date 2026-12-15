import TetraStereo.Combinatorics.UniversalBinarySelect

namespace TetraStereo.Combinatorics.Universal.Binary

namespace Select
variable {X P : Type}

/-!
# Independent queries about the same realization

Only the source enters the selection. Once a point has been fixed, a probe
can have its own free data, such as a rational coordinate cutoff. The two
sets of parameters have disjoint names.
-/

variable {Q : Type} [DecidableEq X] [DecidableEq P] [DecidableEq Q]

def observe (xs : List X) (f : Formula (X ⊕ P)) (g : Formula (X ⊕ Q)) :
    Formula (Aux X (P ⊕ Q)) :=
  let a : Aux X P → Aux X (P ⊕ Q) := Sum.map id Sum.inl
  let b : X ⊕ Q → Aux X (P ⊕ Q) := Sum.map some Sum.inr
  project ((order xs).map Sum.inl) (((select xs f).rename a).and (g.rename b))

theorem observe_iff (xs : List X) (full : ∀ i, i ∈ xs)
    (f : Formula (X ⊕ P)) (g : Formula (X ⊕ Q))
    (ρ : Aux X (P ⊕ Q) → ℝ) (p : P → ℝ) (q : Q → ℝ)
    (left : ∀ i, ρ (.inr (.inl i)) = p i) (right : ∀ i, ρ (.inr (.inr i)) = q i) :
    (observe xs f g).Holds ρ ↔
      ∃ z, z ∈ fiber (select xs f) p ∧ (fun i => z (some i)) ∈ fiber g q := by
  simp only [observe,project_iff,Formula.Holds,Formula.holds_rename]
  constructor
  · rintro ⟨σ,h,hf,hg⟩
    let z := fun i => σ (.inl i)
    have a : σ ∘ Sum.map id (Sum.inl : P → P ⊕ Q) = Sum.elim z p := by
      funext i
      cases i with
      | inl j => rfl
      | inr j => exact (h (.inr (.inl j)) (by simp)).trans (left j)
    have b : σ ∘ Sum.map some (Sum.inr : Q → P ⊕ Q) =
        Sum.elim (fun i => z (some i)) q := by
      funext i
      cases i with
      | inl j => rfl
      | inr j => exact (h (.inr (.inr j)) (by simp)).trans (right j)
    rw [a] at hf
    rw [b] at hg
    exact ⟨z,hf,hg⟩
  rintro ⟨z,hz,hg⟩
  let σ := Sum.elim z (Sum.elim p q)
  refine ⟨σ,?_,?_,?_⟩
  · rintro (i|j|k) h
    · exact (h (List.mem_map.mpr ⟨i,order_full _ full i,rfl⟩)).elim
    · exact (left j).symm
    exact (right k).symm
  · have a : σ ∘ Sum.map id (Sum.inl : P → P ⊕ Q) = Sum.elim z p := by
      funext i; cases i <;> rfl
    rw [a]; exact hz
  have b : σ ∘ Sum.map some (Sum.inr : Q → P ⊕ Q) =
      Sum.elim (fun i => z (some i)) q := by funext i; cases i <;> rfl
  rw [b]; exact hg

theorem same_point (xs : List X) (full : ∀ i, i ∈ xs) (f : Formula (X ⊕ P)) (p : P → ℝ)
    (z : Option X → ℝ) (chosen : z ∈ fiber (select xs f) p)
    (g : Formula (X ⊕ Q)) (ρ : Aux X (P ⊕ Q) → ℝ) (q : Q → ℝ)
    (left : ∀ i, ρ (.inr (.inl i)) = p i) (right : ∀ i, ρ (.inr (.inr i)) = q i) :
    (observe xs f g).Holds ρ ↔ (fun i => z (some i)) ∈ fiber g q := by
  rw [observe_iff xs full f g ρ p q left right]
  refine ⟨?_,fun a => ⟨z,chosen,a⟩⟩
  rintro ⟨y,hy,b⟩
  have u := (select_iff xs full f p).mp ⟨_,selected full chosen⟩
  rwa [u.unique hy chosen] at b

assert_kernel_only observe_iff
assert_kernel_only same_point
end Select
end TetraStereo.Combinatorics.Universal.Binary
