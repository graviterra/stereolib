import TetraStereo.Combinatorics.UniversalMolClarPhysicalPanel
import TetraStereo.Combinatorics.UniversalMolClarRepair38

/-! # Laboratory budgets on the number of uses of the X axis -/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} {E : I → I → Prop}

def zEvent (z : Bits I) : Stripe.Event I := ⟨pt z,point_grid _,[],by simp,by simp⟩

theorem z_axes (z : Bits I) : axes (zEvent z) = fun _ => false := by
  funext i
  cases h : z i <;> norm_num [axes,zEvent,pt,h]

theorem z_bits (z : Bits I) : outcome (zEvent z) = Bonds.flipped z := by
  funext i
  rw [outcome,label,z_axes]
  cases i with
  | inl j => cases h : z (.inl j) <;> norm_num [swapLabel,Support.leftSide,zEvent,Bonds.flipped,pt,h]
  | inr j => cases h : z (.inr j) <;> norm_num [swapLabel,Support.leftSide,zEvent,Bonds.flipped,pt,h]

variable [Fintype I]

theorem z_sample (z : Bits I) : (zEvent z).probability = Stripe.sample (pt z) := by
  have k : (univ.filter fun i => (zEvent z).y i = 0).card = 0 := by
    rw [←axes_cost,z_axes]
    simp [flips]
  rw [Stripe.Event.probability,k,pow_zero,one_smul]
  rfl

theorem computational (z : Bits I) :
    effect (setting (fun _ => false) z) = Quantum.single z z := by
  rw [effect_tens,←tens_single z z]
  congr 1
  funext i x y
  cases x <;> cases y <;> cases h : z i <;> simp [projector,setting,bra,Quantum.single,h]

variable [DecidableEq I] {r s n : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

theorem z_read (A : Ens (Bits I) r) (z : Bits I) :
    Inertia.gram A (Bonds.flipped z) (Bonds.flipped z) =
      (Stripe.sample (pt z) (portrait A) : ℂ) := by
  have k := event A (zEvent z)
  rwa [z_axes,z_bits,computational,z_sample,Quantum.read,pair_single] at k

theorem same_z : SameZ A B ↔
    ∀ z, Stripe.sample (pt z) (portrait A) = Stripe.sample (pt z) (portrait B) := by
  constructor
  · exact fun h z => Complex.ofReal_injective
      ((z_read A z).symm.trans ((h _).trans (z_read B z)))
  · intro h z
    have k := z_read A (Bonds.flipped z)
    rw [Support.flipped_twice,h,←z_read,Support.flipped_twice] at k
    exact k

def Through (n : ℕ) (A : Ens (Bits I) r) (B : Ens (Bits I) s) :=
  ∀ a, flips a ≤ n → ∀ z, read A (effect (setting a z)) = read B (effect (setting a z))

theorem through : Through n A B ↔ Stripe.Through n (portrait A) (portrait B) := by
  constructor
  · intro h w cost
    have k := h (axes w) ((axes_cost w).trans_le cost) (outcome w)
    rwa [event,event,Complex.ofReal_inj] at k
  · intro h a b z
    rw [joint,joint,h _ ((stored_cost a z).trans_le b)]

theorem one (ha : Support.Drawn E A) (ma : read A eye = 1)
    (hb : Support.Drawn E B) (mb : read B eye = 1) : Through 1 A B ↔ SameZ A B := by
  rw [through,Stripe.one_iff (represented ha ma) (represented hb mb),same_z]

def Budget (E : I → I → Prop) (n : ℕ) :=
  ∀ (r s) (A : Ens (Bits I) r) (B : Ens (Bits I) s),
    Support.Drawn E A → read A eye = 1 → Support.Drawn E B → read B eye = 1 →
    Through n A B → Tables A B

theorem budget_iff (c : Chart E) : Budget E n ↔ Stripe.Budget E n := by
  constructor
  · intro h p q hp hq u
    obtain ⟨r,A,ha,ma,rfl⟩ := realizes hp
    obtain ⟨s,B,hb,mb,rfl⟩ := realizes hq
    exact (tables_iff c ha ma hb mb).mp (h r s A B ha ma hb mb (through.mpr u))
  · intro h r s A B ha ma hb mb u
    exact (tables_iff c ha ma hb mb).mpr (h _ _ (represented ha ma) (represented hb mb) (through.mp u))

theorem optimal38 : Budget Patch38.G.edge n ↔ 2 ≤ n :=
  (budget_iff Patch38.chart).trans Patch38.optimal

assert_kernel_only z_read
assert_kernel_only through
assert_kernel_only one
assert_kernel_only budget_iff
assert_kernel_only optimal38
end
end TetraStereo.Clar.Physical
