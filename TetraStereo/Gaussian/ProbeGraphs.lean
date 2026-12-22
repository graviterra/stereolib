import TetraStereo.Gaussian.ProbeStages

/-!
# Graviterra — exact finite graph distance

The intersection of two graph probes is a copy of the kernel of
the difference of the two slopes, in each frame. For isomorphic
slopes one may divide on the right by the second slope before
counting. All normalizations are relative to the full frame space.
-/

noncomputable section
namespace Graviterra.Probe.FiniteStage

open Shear Hat Function

variable (I : Type) {V : Type} [AddCommGroup V]

def graph (A : AddMonoid.End V) : AddSubgroup (I → V × V) where
  carrier := {x | ∀ i, (x i).2 = A (x i).1}
  zero_mem' := fun _ => (map_zero A).symm
  add_mem' := by
    intro x y hx hy i
    change (x i).2 + (y i).2 = A ((x i).1 + (y i).1)
    rw [hx i,hy i,map_add]
  neg_mem' := by
    intro x hx i
    change -(x i).2 = A (-(x i).1)
    rw [hx i,map_neg]

variable (A B : AddMonoid.End V)

lemma inter_card :
    Nat.card ↥(graph I A ⊓ graph I B) = Nat.card (I → (A-B).ker) := by
  apply Nat.card_congr
  exact {
    toFun := fun x i => ⟨(x.val i).1,sub_eq_zero.mpr
      (((show ∀ j, (x.val j).2 = A (x.val j).1 from x.property.1) i).symm.trans
        ((show ∀ j, (x.val j).2 = B (x.val j).1 from x.property.2) i))⟩
    invFun := fun y => ⟨fun i => ((y i).val,A (y i).val),
      fun _ => rfl,fun i => sub_eq_zero.mp (y i).property⟩
    left_inv := fun x => Subtype.ext (funext fun i => Prod.ext rfl
      ((show ∀ j, (x.val j).2 = A (x.val j).1 from x.property.1) i).symm)
    right_inv := fun _ => rfl }

lemma graph_card : Nat.card (graph I A) = Nat.card (I → V) := by
  apply Nat.card_congr
  exact {
    toFun := fun x i => (x.val i).1
    invFun := fun y => ⟨fun i => (y i,A (y i)),fun _ => rfl⟩
    left_inv := fun x => Subtype.ext (funext fun i => Prod.ext rfl
      ((show ∀ j, (x.val j).2 = A (x.val j).1 from x.property) i).symm)
    right_inv := fun _ => rfl }

lemma kernel_transform {H : AddMonoid.End V} (h : A = H * B) (hb : Bijective B) :
    Nat.card (A-B).ker = Nat.card (H-1).ker := by
  have e (x : V) : (A-B) x = (H-1) (B x) := by rw [h]; rfl
  let g : (A-B).ker → (H-1).ker := fun x =>
    ⟨B x.val,(e x.val).symm.trans x.property⟩
  apply Nat.card_congr
  refine Equiv.ofBijective g ⟨fun _ _ q => Subtype.ext (hb.1 (congrArg Subtype.val q)),?_⟩
  rintro ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := hb.2 y
  exact ⟨⟨x,(e x).trans hy⟩,rfl⟩

lemma pair_count [Finite I] {H : AddMonoid.End V} (h : A = H * B) (hb : Bijective B) :
    Nat.card (↥(graph I A ⊓ graph I B) × ↥(graph I A ⊓ graph I B)) =
      Nat.card (I → (diag H H - 1).ker) := by
  have e : diag H H - 1 = diag (H-1) (H-1) :=
    AddMonoidHom.ext fun _ => Prod.ext rfl rfl
  have hd : Nat.card (diag H H - 1).ker = Nat.card (H-1).ker * Nat.card (H-1).ker := by
    rw [e]
    exact null_diag (H-1) (H-1)
  rw [Nat.card_prod,inter_card,Nat.card_fun,Nat.card_fun,hd,kernel_transform A B h hb,mul_pow]

variable [Finite I] [Nonempty I]

lemma copies (E R : Type) : size (I → E) (I → R) = size E R := by
  unfold size
  rw [Nat.card_fun,Nat.card_fun,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,
    mul_div_mul_left _ _ (by exact_mod_cast (Nat.card_pos (α := I)).ne')]

variable [Finite V]

theorem graph_half [Nontrivial V] : 2 * size (I → V × V) (graph I A) = 1 := by
  rw [two_mul,← size_prod,← size_self (I → V × V)]
  unfold size
  rw [Nat.card_prod,graph_card,Nat.card_fun,Nat.card_fun,Nat.card_prod,mul_pow]

theorem graph_gap [Nontrivial V] {H : AddMonoid.End V}
    (h : A = H * B) (hb : Bijective B) :
    gap (graph I A) (graph I B) = 1 - defect (diag H H - 1) := by
  have hs : size (I → V × V) (graph I A) + size (I → V × V) (graph I B) = 1 := by
    linarith only [graph_half I A,graph_half I B]
  rw [gap,hs]
  apply congrArg (fun t : ℝ => 1 - t)
  rw [two_mul,← size_prod]
  refine Eq.trans ?_ (copies I (V × V) (diag H H - 1).ker)
  unfold size
  rw [pair_count I A B h hb]

#print axioms inter_card
#print axioms graph_card
#print axioms kernel_transform
#print axioms graph_half
#print axioms graph_gap

end Graviterra.Probe.FiniteStage
