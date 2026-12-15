import TetraStereo.Combinatorics.UniversalFlipSpiro

/-!
# An exact product with the auxiliary coordinates retained

Represent a pair of local configurations by the glued configuration
and one displacement vector for *every* local label. On the anchor
the displacement records the relative translation. Off the anchor it
also records the positions of the previously unconstrained old labels.
Thus no coordinates disappear, even in the disjoint case. The two
maps are continuous for arbitrary index sets with the product topology.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone

open HexagonStrip

variable {A J : Type} {used : Set A} {R : Set (A → V)} {S : Set (J → V)}

namespace Splice

noncomputable section

variable (e : J ↪ A)

def patch (p : A → V) (q : J → V) : A → V := Function.extend e q p

@[simp] theorem patch_in (p : A → V) (q : J → V) (i : J) :
    patch e p q (e i) = q i := e.injective.extend_apply q p i

theorem patch_out (p : A → V) (q : J → V) {x : A} (h : ¬ ∃ i, e i = x) :
    patch e p q x = p x := Function.extend_apply' q p x h

theorem continuous_patch {X : Type} [TopologicalSpace X]
    {p : X → A → V} {q : X → J → V} (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun t => patch e (p t) (q t)) := by
  apply continuous_pi
  intro x
  by_cases h : ∃ i, e i = x
  · obtain ⟨i,rfl⟩ := h
    simp only [patch_in]
    exact (continuous_apply i).comp hq
  simp only [patch_out _ _ _ h]
  exact (continuous_apply x).comp hp

variable (a : J)

theorem patch_mem (old : Supported used R) (fresh : ∀ i, e i ∈ used → i = a)
    {p : A → V} (hp : p ∈ R) (q : J → V) (eq : q a = p (e a)) :
    patch e p q ∈ R := by
  apply old _ hp
  intro x hx
  by_cases h : ∃ i, e i = x
  · obtain ⟨i,rfl⟩ := h
    rw [fresh i hx,patch_in,eq]
  exact patch_out e _ _ h

def pack (old : Supported used R) (fresh : ∀ i, e i ∈ used → i = a)
    (shift : Translates S) (r : R × S) : (attach R e S) × (J → V) :=
  let w (i : J) := r.1.val (e i) - r.2.val i
  let q (i : J) := w a + r.2.val i
  let z := patch e r.1.val q
  have hr : z ∈ R := patch_mem e a old fresh r.1.property q (sub_add_cancel _ _)
  have hs : z ∘ e ∈ S := by
    have eq : z ∘ e = q := funext (patch_in e _ _)
    rw [eq]
    exact shift _ r.2.property (w a)
  (⟨z,hr,hs⟩,w)

def unpack (old : Supported used R) (fresh : ∀ i, e i ∈ used → i = a)
    (shift : Translates S) (r : (attach R e S) × (J → V)) : R × S :=
  let q (i : J) := -r.2 a + r.1.val (e i)
  let p := patch e r.1.val (fun i => r.2 i + q i)
  have hr : p ∈ R := patch_mem e a old fresh r.1.property.1 _ (add_neg_cancel_left _ _)
  have hs : q ∈ S := shift _ r.1.property.2 (-r.2 a)
  (⟨p,hr⟩,⟨q,hs⟩)

variable (old : Supported used R) (fresh : ∀ i, e i ∈ used → i = a) (shift : Translates S)

theorem pack_continuous : Continuous (pack e a old fresh shift) := by
  have cp : Continuous (fun r : R × S => r.1.val) := continuous_subtype_val.comp continuous_fst
  have cq : Continuous (fun r : R × S => r.2.val) := continuous_subtype_val.comp continuous_snd
  have cw (i : J) : Continuous (fun r : R × S => r.1.val (e i) - r.2.val i) :=
    ((continuous_apply (e i)).comp cp).sub ((continuous_apply i).comp cq)
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    apply continuous_patch
    · exact continuous_subtype_val.comp continuous_fst
    apply continuous_pi
    intro i
    exact (cw a).add ((continuous_apply i).comp cq)
  exact continuous_pi cw

theorem unpack_continuous : Continuous (unpack e a old fresh shift) := by
  have cp : Continuous (fun r : (attach R e S) × (J → V) => r.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have cw (i : J) : Continuous (fun r : (attach R e S) × (J → V) => r.2 i) :=
    (continuous_apply i).comp continuous_snd
  have cq (i : J) : Continuous (fun r : (attach R e S) × (J → V) => -r.2 a + r.1.val (e i)) :=
    (cw a).neg.add ((continuous_apply (e i)).comp cp)
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    apply continuous_patch
    · exact cp
    apply continuous_pi
    intro i
    exact (cw i).add (cq i)
  apply Continuous.subtype_mk
  exact continuous_pi cq

theorem unpack_pack (r : R × S) : unpack e a old fresh shift (pack e a old fresh shift r) = r := by
  apply Prod.ext <;> apply Subtype.ext <;> funext x
  · by_cases h : ∃ i, e i = x
    · obtain ⟨i,rfl⟩ := h
      simp only [unpack,pack,patch_in,neg_add_cancel_left,sub_add_cancel]
    simp only [unpack,pack,patch_out _ _ _ h]
  simp only [unpack,pack,patch_in,neg_add_cancel_left]

theorem pack_unpack (r : (attach R e S) × (J → V)) :
    pack e a old fresh shift (unpack e a old fresh shift r) = r := by
  apply Prod.ext
  · apply Subtype.ext
    funext x
    by_cases h : ∃ i, e i = x
    · obtain ⟨i,rfl⟩ := h
      simp only [unpack,pack,patch_in,add_sub_cancel_right]
      exact add_neg_cancel_left _ _
    simp only [unpack,pack,patch_out _ _ _ h]
  funext i
  simp only [unpack,pack,patch_in,add_sub_cancel_right]

end

end Splice

/-- The old labels are kept in their full ambient space. The factors
on the right therefore include all the unused coordinate freedom of
the original relation. -/
noncomputable def attach_homeomorph (old : Supported used R) (e : J ↪ A) (a : J)
    (fresh : ∀ i, e i ∈ used → i = a) (shift : Translates S) :
    (attach R e S × (J → V)) ≃ₜ (R × S) where
  toFun := Splice.unpack e a old fresh shift
  invFun := Splice.pack e a old fresh shift
  left_inv := Splice.pack_unpack e a old fresh shift
  right_inv := Splice.unpack_pack e a old fresh shift
  continuous_toFun := Splice.unpack_continuous e a old fresh shift
  continuous_invFun := Splice.pack_continuous e a old fresh shift

theorem attach_product (old : Supported used R) (e : J ↪ A) (a : J)
    (fresh : ∀ i, e i ∈ used → i = a) (shift : Translates S) :
    Nonempty ((attach R e S × (J → V)) ≃ₜ (R × S)) :=
  ⟨attach_homeomorph old e a fresh shift⟩

assert_kernel_only attach_product

end TetraStereo.Combinatorics.Universal.Flip.Cone
