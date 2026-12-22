import TetraStereo.Gaussian.HatArithmeticDirection
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Algebra.Module.End

/-!
# Graviterra — a rank-one test for the commutator at a fixed vector

For x = 2^k y with a coordinate functional p taking value 2^k at x,
test the commutator against all rank-one maps v ↦ p(v) z. Varying z
produces the full image of 2^k (B - b) for one scalar b. The loss is
bounded by the size of the 2^k-torsion subgroup.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A X Y : Type} [AddCommGroup A] [AddCommGroup X] [AddCommGroup Y] {N : ℕ}

lemma cardinal (f : X →+ Y) :
    Nat.card X = Nat.card f.range * Nat.card f.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

def comm (B C : AddMonoid.End A) := B*C-C*B

def atVector (B : AddMonoid.End A) (x : A) : AddMonoid.End A →+ A where
  toFun C := comm B C x
  map_zero' := by simp [comm]
  map_add' C D := by simp [comm,mul_add,add_mul,add_sub_add_comm]; rfl

def discrepancy (B : AddMonoid.End A) (a : ℤ) :=
  Nat.card (B - (a : AddMonoid.End A)).range

def Best (B : AddMonoid.End A) (a : ℤ) : Prop :=
  ∀ b : ℤ, discrepancy B a ≤ discrepancy B b

theorem best_exists (B : AddMonoid.End A) : ∃ a, Best B a := by
  classical
  have h : ∃ m : ℕ, ∃ a, discrepancy B a = m := ⟨_,0,rfl⟩
  obtain ⟨a,ha⟩ := Nat.find_spec h
  exact ⟨a,fun b => ha.trans_le (Nat.find_min' h ⟨b,rfl⟩)⟩

theorem test_column (f : Free N A) (B : AddMonoid.End A)
    {x y : A} {k : ℕ} (hx : x = (2^k : ℕ) • y)
    (p : A →+ RingAt N) (hp : p x = ↑((2:ℕ)^k)) :
    ∃ b : ℤ, ∀ z : A, (2^k : ℕ) • (B - (b : AddMonoid.End A)) z ∈
      (atVector B x).range := by
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective (p (B y))
  refine ⟨b,fun z => ⟨(multiple f.killed z).comp p,?_⟩⟩
  have hB : B x = (2^k : ℕ) • B y := by rw [hx,map_nsmul]
  change B (multiple f.killed z (p x)) - multiple f.killed z (p (B x)) =
    (2^k : ℕ) • (B z - b • z)
  rw [hp,multiple_nat,hB,map_nsmul p,← hb,map_nsmul,map_nsmul,multiple_apply,smul_sub]

lemma card_bound [Finite A] (L D : AddMonoid.End A) (P : AddSubgroup A)
    (hp : ∀ x, D (L x) ∈ P) :
    Nat.card L.range ≤ Nat.card D.ker * Nat.card P := by
  let g := D.comp L.range.subtype
  have hker : Nat.card g.ker ≤ Nat.card D.ker :=
    Nat.card_le_card_of_injective (fun x : g.ker => (⟨x.val.val,x.property⟩ : D.ker))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : D.ker => z.val) h)))
  have hle : g.range ≤ P := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := x.property
    change D x.val ∈ P
    rw [← hy]
    exact hp _
  have hr := Nat.card_le_card_of_injective _ (Set.inclusion_injective (show
    (g.range : Set A) ⊆ (P : Set A) from hle))
  rw [cardinal g,mul_comm]
  exact Nat.mul_le_mul hker hr

theorem vector_test [Finite A] (f : Free N A) (B : AddMonoid.End A)
    {a : ℤ} (ha : Best B a) (x : A) :
    ∃ k : Fin (N+1), x ∈ ((2^k.val : ℕ) : AddMonoid.End A).range ∧
      discrepancy B a ≤ Nat.card ((2^k.val : ℕ) : AddMonoid.End A).ker *
        Nat.card (atVector B x).range := by
  obtain ⟨k,hk,y,p,hx,hp⟩ := f.direction x
  obtain ⟨b,hb⟩ := test_column f B hx p hp
  refine ⟨⟨k,Nat.lt_succ_of_le hk⟩,⟨y,hx.symm⟩,(ha b).trans ?_⟩
  exact card_bound (B - (b : AddMonoid.End A)) ((2^k : ℕ) : AddMonoid.End A)
    (atVector B x).range hb

#print axioms best_exists
#print axioms test_column
#print axioms vector_test

end Graviterra.Hat.Arithmetic
