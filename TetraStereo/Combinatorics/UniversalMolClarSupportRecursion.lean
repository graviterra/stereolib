import TetraStereo.Combinatorics.UniversalMolClarSupportBounds

/-! # Reconstructing a matching vector after one deletion

The symmetric error is orthogonal to every dimer reconstruction on the
peeled vertex. In particular its squared norm enters additively.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V] {E : V → V → Prop}
  {S : Finset V} {i a b : V} {f g k : Spin V → ℂ} {B : ℝ}

def Approx (E : V → V → Prop) (S : Finset V) (f : Spin V → ℂ) (B : ℝ) :=
  ∃ y ∈ span E S, mass (f-y) ≤ B * loss E S f

omit [Fintype V] [DecidableEq V] in
theorem attach_sub (i a : V) (g u : Spin V → ℂ) :
    attach i a (g-u) = attach i a g - attach i a u := by
  funext x
  simp [attach,mul_sub]

theorem Approx.one (nonneg : 0 ≤ B) (hi : i ∈ S) (ha : a ∈ S) (l : Link E i a)
    (only : ∀ j ∈ neighbours E S i, j = a)
    (h : Regular S f) (p : Uses (cut S i a) g)
    (c : f - project {i,a} f = attach i a g)
    (small : Approx E (cut S i a) g B) : Approx E S f (2 + 4*B) := by
  obtain ⟨u,t,bound⟩ := small
  refine ⟨_,member_attach hi ha l t,?_⟩
  have v := p.sub (member_uses t)
  have w : ({i,a} : Finset V) ⊆ S := by
    intro j m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl <;> assumption
  have n : neighbours E S i ⊆ ({i,a} : Finset V) := fun j m => by simp [only j m]
  have e : f - attach i a u = attach i a (g-u) + project {i,a} f := by
    rw [attach_sub,← c]
    abel
  have o := (project_symmetric {i,a} f).orthogonal
    (show i ∈ ({i,a} : Finset V) by simp) (show a ∈ ({i,a} : Finset V) by simp) v
  rw [e,mass_orthogonal o,mass_pair l.1 v,two_project l.1 w h]
  have z := shell_bound hi (show i ∈ ({i,a} : Finset V) by simp) n f
  have a₁ := mul_le_mul_of_nonneg_left (loss_single hi only l.1 w h p c) nonneg
  linarith [loss_nonneg E S f,mul_nonneg nonneg (loss_nonneg E S f)]

theorem Approx.two (nonneg : 0 ≤ B) (hi : i ∈ S) (ha : a ∈ S) (hb : b ∈ S)
    (l : Link E i a) (m : Link E i b) (r : a ≠ b)
    (only : ∀ j ∈ neighbours E S i, j = a ∨ j = b)
    (h : Regular S f) (p : Uses (cut S i a) g) (q : Uses (cut S i b) k)
    (c : f - project {i,a,b} f = attach i a g + attach i b k)
    (left : Approx E (cut S i a) g B) (right : Approx E (cut S i b) k B) :
    Approx E S f (2 + 4*B) := by
  obtain ⟨u,t,b₁⟩ := left
  obtain ⟨v,j,b₂⟩ := right
  refine ⟨_,Submodule.add_mem _ (member_attach hi ha l t) (member_attach hi hb m j),?_⟩
  have a₁ := p.sub (member_uses t)
  have a₂ := q.sub (member_uses j)
  have ui : i ∈ ({i,a,b} : Finset V) := by simp
  have ua : a ∈ ({i,a,b} : Finset V) := by simp
  have ub : b ∈ ({i,a,b} : Finset V) := by simp
  have w : ({i,a,b} : Finset V) ⊆ S := by
    intro y my
    simp only [mem_insert,mem_singleton] at my
    rcases my with rfl|rfl|rfl <;> assumption
  have n : neighbours E S i ⊆ ({i,a,b} : Finset V) := by
    intro j mj
    rcases only j mj with rfl|rfl <;> assumption
  have e : f - (attach i a u + attach i b v) =
      attach i a (g-u) + attach i b (k-v) + project {i,a,b} f := by
    rw [attach_sub,attach_sub]
    calc
      _ = f - project {i,a,b} f - (attach i a u + attach i b v) + project {i,a,b} f := by abel
      _ = _ := by rw [c];abel
  have s := project_symmetric {i,a,b} f
  have o : pairing (attach i a (g-u) + attach i b (k-v)) (project {i,a,b} f) = 0 := by
    rw [pair_add,s.orthogonal ui ua a₁,s.orthogonal ui ub a₂,add_zero]
  rw [e,mass_orthogonal o,three_project l.1 m.1 r w h]
  have z := shell_bound hi ui n f
  have t₁ := mul_le_mul_of_nonneg_left (loss_triple hi only l.1 m.1 r w h p q c) nonneg
  linarith [mass_overlap l.1 m.1 r a₁ a₂]

assert_kernel_only Approx.one
assert_kernel_only Approx.two
end
end TetraStereo.Clar.Support
