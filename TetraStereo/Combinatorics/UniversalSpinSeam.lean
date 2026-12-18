import TetraStereo.Combinatorics.UniversalSpinResults

/-!
# From two reserved parity coordinates to spin traces

After the marked blocks are identified along permutation cycles, the two
reserved parity columns are the standard basis of the syndrome space.
The two reserved bits are therefore determined by the marked bits.
We formalize that reduced selection model here. The separate sign-lattice
theorem identifying a particular arithmetic quotient with these selections
is an external input, not a claim of this module.
-/

noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Seam
open Equiv
variable {I P : Type} (σ : (I → Bool) → (P → Bool) → Bool × Bool)
    (g : Perm I)

/-- Physical bits, padding bits, and the unique solution in the two
reserved bits. The function σ computes the two marked syndromes. -/
def Selection :=
  {a : (I → Bool) × (P → Bool) × Bool × Bool //
    a.1 ∘ (g⁻¹ : Perm I) = a.1 ∧ a.2.2 = σ a.1 a.2.1}

def fixed (test : (I → Bool) → Prop) :=
  {x : I → Bool // x ∘ (g⁻¹ : Perm I) = x ∧ test x}

def selected (test : (I → Bool) → Prop) :=
  {k : Selection σ g // test k.val.1}

/-- The equivalence respects any condition on the physical marks, e.g.
a prescribed number of down spins. The padding contributes a free factor. -/
def restrictBits (test : (I → Bool) → Prop) :
    selected σ g test ≃ fixed g test × (P → Bool) where
  toFun k := (⟨k.val.val.1,k.val.property.1,k.property⟩, k.val.val.2.1)
  invFun z := ⟨⟨(z.1.val,z.2,σ z.1.val z.2),z.1.property.1,rfl⟩,z.1.property.2⟩
  left_inv k := by
    rcases k with ⟨⟨⟨x,y,b⟩,hx,hb⟩,ht⟩
    change b = σ x y at hb
    subst b
    rfl
  right_inv _ := rfl

variable [Fintype I] [Fintype P]

omit [Fintype I] in
theorem refined (test : (I → Bool) → Prop) :
    Nat.card (selected σ g test) = Nat.card (fixed g test) * 2 ^ Fintype.card P := by
  classical
  rw [Nat.card_congr (restrictBits σ g test), Nat.card_prod, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_eq_fintype_card (α := P)]

theorem classes :
    Nat.card (Selection σ g) = 2 ^ cycles g * 2 ^ Fintype.card P := by
  have e : Selection σ g ≃ selected σ g (fun _ => True) :=
    ⟨fun a => ⟨a,trivial⟩, fun a => a.val, fun _ => rfl, fun _ => rfl⟩
  have f : fixed g (fun _ => True) ≃ {x : I → Bool // x ∘ (g⁻¹ : Perm I) = x} :=
    ⟨fun a => ⟨a.val,a.property.1⟩,fun a => ⟨a.val,a.property,trivial⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr e, refined, Nat.card_congr (f.trans (cycleEquiv g)),
    Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  rfl

variable {L : Type} [Fintype L] (w : L → ℂ) (p : L → Perm I)

/-- The trace recursion initialized from raw selection counts. -/
def moment : ℕ → Perm I → ℂ
  | 0, h => (Nat.card (Selection σ h) : ℂ)
  | n+1, h => ∑ j, w j * moment n (h * p j)

theorem moment_eq (n : ℕ) :
    moment σ w p n g = 2 ^ Fintype.card P * cycleMoment 2 w p n g := by
  induction n generalizing g with
  | zero =>
    rw [moment, classes, cycleMoment, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      mul_comm]
  | succ n ih =>
    rw [moment, cycleMoment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih, mul_left_comm]

theorem trace_eq {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (B : Module.Basis (I → Bool) ℂ V) (ρ : Perm I →* Module.End ℂ V)
    (act : ∀ h x, ρ h (B x) = B (x ∘ (h⁻¹ : Perm I)))
    (H : Module.End ℂ V) (sum : H = ∑ j, w j • ρ (p j)) (n : ℕ) :
    moment σ w p n g = 2 ^ Fintype.card P * LinearMap.trace ℂ V (ρ g * H ^ n) := by
  rw [moment_eq, twisted_moment B ρ act w p H sum, Fintype.card_bool]

assert_kernel_only refined
assert_kernel_only classes
assert_kernel_only moment_eq
assert_kernel_only trace_eq

end TetraStereo.Combinatorics.SpinReturn.Seam
