import TetraStereo.Gaussian.ScalarCopiesEncode

/-!
# Graviterra — reallocation by support alone

Suppose each component evolves by a member of a fixed family of
arithmetic actions on the broadcast space. Equal supports suffice for
a rational conjugacy fixing every shared predicate. No compatibility
with ranks on the expanded diagrams is required.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable
variable {n : ℕ} {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  [Module ℚ (V (Copies n) u hu)]
local notation "B" => broadcast u hu
local notation "W" => V (Copies n) u hu
local notation "D" => shared n u hu

abbrev Similar (X Y : W → W) : Prop :=
  ∃ j : W ≃ₗ[ℚ] W, (∀ x, j (X x) = Y (j x)) ∧
    ∀ {K : Type} [Fintype K] {P : Set (K → W)}, (D).has P →
      ∀ v, v ∈ P ↔ j ∘ v ∈ P

variable {E C : Type} {p q : E → Copies n} {c d : Copies n → C} {A : C → V (Copies n) u hu → V (Copies n) u hu}
  {X Y : V (Copies n) u hu → V (Copies n) u hu}
  (ha : ∀ b, (ambient (model (Copies n) u hu)).alg.has (ScalarTerms.graph (A b)))
  (hx : ∀ i x, broadcast u hu i (X x) = A (c i) (broadcast u hu i x))
  (hy : ∀ i x, broadcast u hu i (Y x) = A (d i) (broadcast u hu i x))

include ha hx hy
theorem refine_copies (a : Allocation u hu p) (b : Allocation u hu q)
    (eq : ∀ e, c (p e) = d (q e)) : Similar X Y := by
  choose g hg using fun x => b.onto_fixed (a.encode x) (a.fixed x)
  have bij : Bijective g := by
    refine ⟨fun x y h => a.inj (by rw [← hg,← hg,h]),fun y => ?_⟩
    obtain ⟨x,h⟩ := a.onto_fixed (b.encode y) (b.fixed y)
    exact ⟨x,b.inj ((hg x).trans h)⟩
  have fix : ∀ {K : Type} [Fintype K] {P : Set (K → W)}, (D).has P →
      ∀ v, v ∈ P ↔ g ∘ v ∈ P := by
    intro K _ P hp v
    rw [a.reads hp v,b.reads hp (g ∘ v)]
    simp only [comp_apply,hg]
  let j : W ≃ₗ[ℚ] W :=
    { Equiv.ofBijective g bij with
      map_add' := fun x y => ((fix (raw n u hu).linear.sum
        (ScalarWitness.plug (ScalarLift.pair x y) (x+y))).mp rfl).symm
      map_smul' := fun k x => ((fix ((raw n u hu).linear.scalar k)
        (ScalarLift.pair x (k • x))).mp rfl).symm }
  have inter : ∀ x, g (X x) = Y (g x) := by
    intro x
    apply b.inj
    funext e
    rw [hg,a.intertwine ha hx,b.intertwine ha hy,eq,hg]
  exact ⟨j,inter,fix⟩

theorem by_support (h : Set.range c = Set.range d) : Similar X Y := by
  classical
  let R := {z : Copies n × Copies n // c z.1 = d z.2}
  let f : R → Copies n := fun z => z.val.1
  let g : R → Copies n := fun z => z.val.2
  have hf : Surjective f := by
    intro i
    have hi : c i ∈ Set.range d := h ▸ Set.mem_range_self i
    obtain ⟨j,hj⟩ := hi
    exact ⟨⟨(i,j),hj.symm⟩,rfl⟩
  have hg : Surjective g := by
    intro j
    have hj : d j ∈ Set.range c := h.symm ▸ Set.mem_range_self j
    obtain ⟨i,hi⟩ := hj
    exact ⟨⟨(i,j),hi⟩,rfl⟩
  exact refine_copies ha hx hy (Classical.choice (Allocation.exists_of_surjective hf))
    (Classical.choice (Allocation.exists_of_surjective hg)) (fun z => z.property)

#print axioms refine_copies
#print axioms by_support

end Graviterra.Gaussian.Cycle
end
