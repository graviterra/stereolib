import TetraStereo.Gaussian.PrimaryPacking
import TetraStereo.Gaussian.PrimaryWires

/-!
# Graviterra — realizing a primary allocation with h occurrences

The old geometry supplies the restricted-rank splits and an equivariant
identification of the input with an old subspace of h wires. Its required
size is exactly h by the finite cost calculation below. One comparison
and readout, identical for both operators, then realizes the scheduled
gap. Empty lists and zero exponents are allowed.
-/

noncomputable section
namespace Graviterra.Primary.Packing
open LinearMap Chain Polynomial
variable {K V ι P : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup P] [Module K P] {T U : Module.End K V}

def stage (p : Sample K) (E : Submodule K V) : ℕ → Wire K V
  | 0 => ⟨0,0,⊥⟩
  | j+1 => ⟨(powSample p j).n,(powSample p j).p,E⟩

theorem stage_eq (p : Sample K) (E : Submodule K V) (k : ℕ) :
    (stage p E k).value T = gate T E p k := by
  cases k with
  | zero =>
    apply bot_unique
    rintro _ ⟨x,hx,rfl⟩
    exact mem_box.mp hx.1 0
  | succ _ => rfl

theorem stage_closed {E : Submodule K V} (ok : ∀ x ∈ E, T x ∈ E)
    (p : Sample K) (k : ℕ) :
    ∀ x ∈ (stage p E k).space, T x ∈ (stage p E k).space := by
  cases k with
  | zero => simp [stage]
  | succ _ => exact ok

def width (R : Ranked T) (a : ℕ) (W : Wire K V) : ℝ :=
  a * ((W.n:ℝ)+1) * R.r W.space

theorem stage_width (R : Ranked T) (a : ℕ) (p : Sample K) (E : Submodule K V) (k : ℕ) :
    width R a (stage p E k) = a * ((p.n:ℝ)+1) * R.r E * k := by
  cases k with
  | zero => simp [width,stage,R.bot]
  | succ j => simp only [width,stage,size_pow,Nat.cast_succ]; ring

variable {R : Ranked T} (f : ι → Sample K) {a : ℕ} [DecidableEq ι] (m : Multiset ι)
  (L : ∀ i, Split R (f i) a (m.count i))

abbrev Slots := ↥m.toFinset × Bool

def stages (b : Slots m) : Wire K V :=
  let i := b.1.val
  let k := m.count i / (a*((f i).n+1))
  cond b.2 (stage (f i) (L i).left k) (stage (f i) (L i).right (k+1))

theorem stages_eq :
    (⨆ j, (stages f m L j).value U) = combined f m L U := by
  rw [iSup_prod]
  simp only [iSup_bool_eq,stages,cond_true,cond_false,stage_eq,combined,Split.output,
    iSup_subtype,Finset.sup_eq_iSup]

theorem stages_width (ha : 0 < a) :
    (∑ j, width R a (stages f m L j)) = (m.card:ℝ) := by
  rw [Fintype.sum_prod_type,← total_cost f m L ha,← Finset.sum_attach m.toFinset]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  simp only [stages,cond_true,cond_false,stage_width,Nat.cast_succ,Split.cost]
  ring

theorem stages_closed
    (sl : ∀ i x, x ∈ (L i).left → U x ∈ (L i).left)
    (sr : ∀ i x, x ∈ (L i).right → U x ∈ (L i).right) :
    ∀ j x, x ∈ (stages f m L j).space → U x ∈ (stages f m L j).space := by
  rintro ⟨i,_|_⟩
  · exact stage_closed (sr i.val) (f i.val) (_+1)
  exact stage_closed (sl i.val) (f i.val) _

def Equivariant {J : Submodule K (Fin m.card → P)}
    (e : Wire.domain (stages f m L) ≃ₗ[K] J) (A : Module.End K P)
    (U : Module.End K V) :=
  ∀ x : Wire.domain (stages f m L), ∀ y : Wire.domain (stages f m L),
    Wire.test (stages f m L) U x.val = y.val → Wire.probe A (e x).val = (e y).val

theorem realize (pair : Pairwise fun i j => IsCoprime (f i).p (f j).p) (ha : 0 < a)
    (sl : ∀ i x, x ∈ (L i).left → U x ∈ (L i).left)
    (sr : ∀ i x, x ∈ (L i).right → U x ∈ (L i).right)
    (free : ∀ i k, level (aeval U (f i).p) k = ⊥)
    {J : Submodule K (Fin m.card → P)}
    (e : Wire.domain (stages f m L) ≃ₗ[K] J)
    (A B : Module.End K P) (act : Equivariant f m L e A T) (base : Equivariant f m L e B U) :
    (∑ j, width R a (stages f m L j)) = (m.card:ℝ) ∧
    a * R.r (Wire.packed (stages f m L) e A) =
      Prices.payoff ((R.law (fun i => (f i).p) pair).gain (fun i => (f i).n+1) a) m ∧
    Wire.packed (stages f m L) e B = ⊥ := by
  refine ⟨stages_width f m L ha,?_,?_⟩
  · rw [Wire.packed_eq _ e A T
      (stages_closed f m L (fun i => (L i).stableL) (fun i => (L i).stableR))
      (fun x => act x _ rfl),stages_eq]
    exact combined_rank f pair m L ha
  rw [Wire.packed_eq _ e B U (stages_closed f m L sl sr) (fun x => base x _ rfl),stages_eq]
  exact combined_empty f m L sl sr free

end Graviterra.Primary.Packing

#print axioms Graviterra.Primary.Packing.stages_eq
#print axioms Graviterra.Primary.Packing.stages_width
#print axioms Graviterra.Primary.Packing.realize
