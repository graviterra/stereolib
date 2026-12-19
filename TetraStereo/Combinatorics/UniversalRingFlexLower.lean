import TetraStereo.Combinatorics.UniversalRingFlexClosure
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Basic

/-!
# Sharp sampling criterion and lower bounds on a free orbit

For a fixed sample B of translates of a free reference, coincidence of
a and b means exactly that a * b⁻¹ belongs to the hidden subgroup.
The decoder must work for every subgroup of the ambient group using
only the equality pattern on this one sample.

The exact condition is to generate every join-irreducible subgroup by
one observed difference. Each unordered pair generates just one cyclic
subgroup. In particular, every nonidentity involution must itself be a
difference. These bounds do not limit protocols for a smaller class of
markings or measurements with extra information.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Flex

variable {M : Type*} [Group M] {B : Finset M}

/-- Data from one free orbit under a left action have this form. -/
theorem free_comparison {X : Type*} [MulAction M X] {x : X}
    (free : Function.Injective fun g : M => g • x) (H : Subgroup M) (a b : M) :
    coincide H (b • x) (a • x) ↔ a * b⁻¹ ∈ H := by
  constructor
  · rintro ⟨g,hg,h⟩
    have e : g * b = a := free ((mul_smul g b x).trans h)
    rwa [← e,mul_inv_cancel_right]
  exact fun h => ⟨_,h,by rw [mul_smul,inv_smul_smul]⟩

def Separates (B : Finset M) : Prop :=
  ∀ H K : Subgroup M, (∀ a ∈ B, ∀ b ∈ B, a * b⁻¹ ∈ H ↔ a * b⁻¹ ∈ K) → H = K

def generated (p : M × M) : Subgroup M :=
  Subgroup.closure {p.1 * p.2⁻¹}

theorem generated_le (p : M × M) (H : Subgroup M) :
    generated p ≤ H ↔ p.1 * p.2⁻¹ ∈ H :=
  (Subgroup.closure_le H).trans Set.singleton_subset_iff

theorem generated_swap (p : M × M) : generated p.swap = generated p := by
  apply le_antisymm
  · rw [generated_le]
    simpa using (generated p).inv_mem ((generated_le p _).mp le_rfl)
  rw [generated_le]
  simpa using (generated p.swap).inv_mem ((generated_le p.swap _).mp le_rfl)

/-- Every join-irreducible must occur on an observed pair. -/
theorem necessary_pair (h : Separates B) {L : Subgroup M} (irr : SupIrred L) :
    ∃ p ∈ B.offDiag, generated p = L := by
  classical
  let tests := B.offDiag.filter fun p => generated p ≤ L
  let J := tests.sup generated
  have sub : J ≤ L := Finset.sup_le fun _ hp => (Finset.mem_filter.mp hp).2
  have eq : J = L := by
    apply h J L
    intro a ha b hb
    refine ⟨fun e => sub e,fun e => ?_⟩
    by_cases ne : a = b
    · rw [ne,mul_inv_cancel]
      exact J.one_mem
    have mem : (a,b) ∈ tests := Finset.mem_filter.mpr
      ⟨Finset.mem_offDiag.mpr ⟨ha,hb,ne⟩,(generated_le (a,b) _).mpr e⟩
    exact (generated_le (a,b) _).mp (Finset.le_sup mem)
  obtain ⟨p,hp,e⟩ := irr.finset_sup_eq eq
  exact ⟨p,(Finset.mem_filter.mp hp).1,e⟩

/-- The join-irreducible tests also suffice for finite ambient groups. -/
theorem separates_iff [Finite M] : Separates B ↔
    ∀ L : Subgroup M, SupIrred L → ∃ p ∈ B.offDiag, generated p = L := by
  refine ⟨fun h _ => necessary_pair h,fun h => ?_⟩
  have le (H K : Subgroup M) (pass : ∀ a ∈ B, ∀ b ∈ B, a * b⁻¹ ∈ H → a * b⁻¹ ∈ K) :
      H ≤ K := by
    obtain ⟨s,e,irr⟩ := exists_supIrred_decomposition H
    refine e.ge.trans (Finset.sup_le ?_)
    intro L hl
    obtain ⟨p,hp,rfl⟩ := h L (irr hl)
    obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp hp
    exact (generated_le p K).mpr
      (pass _ ha _ hb ((generated_le p H).mp ((Finset.le_sup hl).trans e.le)))
  intro H K data
  exact le_antisymm (le H K fun a ha b hb => (data a ha b hb).mp)
    (le K H fun a ha b hb => (data a ha b hb).mpr)

omit [Group M] in
/-- Count two distinct oriented witnesses per observable unordered pair. -/
theorem pair_budget {I : Type*} (S : Finset I) (test : I → M × M → Prop)
    (hit : ∀ i ∈ S, ∃ p ∈ B.offDiag, test i p)
    (flip : ∀ i p, test i p → test i p.swap)
    (unique : ∀ i j p, test i p → test j p → i = j) :
    2 * S.card ≤ B.card * (B.card - 1) := by
  classical
  have choose : ∀ i : S, ∃ p : (B.offDiag : Finset (M × M)), test i.val p.val := by
    intro i
    obtain ⟨p,hp,h⟩ := hit i.val i.property
    exact ⟨⟨p,hp⟩,h⟩
  let w (i : S) := Classical.choose (choose i)
  have ok (i : S) : test i.val (w i).val := Classical.choose_spec (choose i)
  let rev (p : (B.offDiag : Finset (M × M))) : (B.offDiag : Finset (M × M)) :=
    ⟨p.val.swap,by
      obtain ⟨ha,hb,ne⟩ := Finset.mem_offDiag.mp p.property
      exact Finset.mem_offDiag.mpr ⟨hb,ha,ne.symm⟩⟩
  let f (q : Bool × S) := if q.1 then rev (w q.2) else w q.2
  have valid (b : Bool) (i : S) : test i.val (f (b,i)).val := by
    cases b
    · exact ok i
    exact flip _ _ (ok i)
  have inj : Function.Injective f := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    have same : i = j :=
      Subtype.ext (unique _ _ _ (valid a i) (by rw [eq]; exact valid b j))
    subst j
    have ne := (Finset.mem_offDiag.mp (w i).property).2.2
    cases a <;> cases b
    · rfl
    · exact (ne (congrArg (fun p => p.val.1) eq)).elim
    · exact (ne (congrArg (fun p => p.val.1) eq.symm)).elim
    · rfl
  simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Finset.offDiag_card,
    Nat.mul_sub,Nat.mul_one] using Fintype.card_le_of_injective f inj

theorem irreducible_lower (h : Separates B) (S : Finset (Subgroup M))
    (irr : ∀ L ∈ S, SupIrred L) :
    2 * S.card ≤ B.card * (B.card - 1) := by
  refine pair_budget S (fun L p => generated p = L) (fun L hL => necessary_pair h (irr L hL))
    (fun _ p e => (generated_swap p).trans e) (fun _ _ _ a b => a.symm.trans b)

/-- Comparing the trivial subgroup with the subgroup of order two. -/
theorem involution_pair (h : Separates B) {g : M} (ne : g ≠ 1) (square : g * g = 1) :
    ∃ p ∈ B.offDiag, p.1 * p.2⁻¹ = g := by
  let L : Subgroup M :=
    { carrier := {a | a = 1 ∨ a = g}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [square]
      inv_mem' := by
        rintro a (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_right square] }
  by_contra fail
  have eq : L = ⊥ := by
    apply h L ⊥
    intro a ha b hb
    refine ⟨fun e => ?_,fun e => bot_le (a := L) e⟩
    rw [Subgroup.mem_bot]
    rcases e with e | e
    · exact e
    have d : a ≠ b := by
      intro ab
      exact ne (by rw [← e,ab,mul_inv_cancel])
    exact (fail ⟨(a,b),Finset.mem_offDiag.mpr ⟨ha,hb,d⟩,e⟩).elim
  exact ne (Subgroup.mem_bot.mp (eq.le (show g ∈ L from Or.inr rfl)))

theorem involution_lower (h : Separates B) (S : Finset M)
    (inv : ∀ g ∈ S, g ≠ 1 ∧ g * g = 1) :
    2 * S.card ≤ B.card * (B.card - 1) := by
  refine pair_budget S (fun g p => p.1 * p.2⁻¹ = g ∧ g * g = 1) ?_ ?_ ?_
  · intro g hg
    obtain ⟨ne,square⟩ := inv g hg
    obtain ⟨p,hp,e⟩ := involution_pair h ne square
    exact ⟨p,hp,e,square⟩
  · intro g p e
    refine ⟨?_,e.2⟩
    simpa only [mul_inv_rev,inv_inv,inv_eq_of_mul_eq_one_right e.2] using
      congrArg Inv.inv e.1
  exact fun _ _ _ a b => a.1.symm.trans b.1


/-- If the required involutions all reverse a two-colouring of the
addresses, only cross-colour pairs can witness them. This includes
the reflections of a dihedral group split by orientation. -/
theorem reflection_lower (h : Separates B) (S : Finset M)
    (inv : ∀ g ∈ S, g ≠ 1 ∧ g * g = 1) (positive : M → Prop)
    (rev : ∀ a b, a * b⁻¹ ∈ S → (positive a ↔ ¬positive b)) :
    4 * S.card ≤ B.card ^ 2 := by
  classical
  let A := B.filter positive
  let D := B.filter (fun b => ¬positive b)
  have cover : S ⊆ (A ×ˢ D).image (fun p => p.1 * p.2⁻¹) := by
    intro g hg
    obtain ⟨ne,sq⟩ := inv g hg
    obtain ⟨⟨a,b⟩,hp,e⟩ := involution_pair h ne sq
    obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp hp
    change a * b⁻¹ = g at e
    have r := rev a b (e.symm ▸ hg)
    apply Finset.mem_image.mpr
    by_cases pa : positive a
    · exact ⟨(a,b),Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨ha,pa⟩,Finset.mem_filter.mpr ⟨hb,r.mp pa⟩⟩,e⟩
    have pb : positive b := Classical.byContradiction fun np => pa (r.mpr np)
    exact ⟨(b,a),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hb,pb⟩,Finset.mem_filter.mpr ⟨ha,pa⟩⟩,by
        simpa only [mul_inv_rev,inv_inv,inv_eq_of_mul_eq_one_right sq] using congrArg Inv.inv e⟩
  have size : S.card ≤ A.card * D.card :=
    (Finset.card_le_card cover).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)
  have sum : A.card + D.card = B.card := Finset.card_filter_add_card_filter_not positive
  rw [← sum]
  exact (Nat.mul_le_mul_left _ size).trans (by
    rw [← Nat.mul_assoc]; exact four_mul_le_sq_add _ _)

assert_kernel_only reflection_lower

assert_kernel_only free_comparison
assert_kernel_only generated_le
assert_kernel_only generated_swap
assert_kernel_only necessary_pair
assert_kernel_only separates_iff
assert_kernel_only pair_budget
assert_kernel_only irreducible_lower
assert_kernel_only involution_pair
assert_kernel_only involution_lower

end TetraStereo.Combinatorics.RingBoundary.Flex
