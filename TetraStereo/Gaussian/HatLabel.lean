import TetraStereo.Gaussian.HatLength

/-!
# Graviterra — arithmetic labels and rank separation

Hats are exact images of function sets in the quotient. Membership is
equivalent to negligible image in the quotient by the stage subgroup.
A surjective readout proves the converse rank test for inclusion.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Filter
open scoped Topology

variable {S : System} {I J A B : Type}

abbrev Label (S : System) (I : Type) := (n : ℕ) → AddSubgroup (I → S.V n)
abbrev Bundle (S : System) (I : Type) := (n : ℕ) → Ω S n → I → S.V n

def vector (S : System) (I : Type) : Bundle S I →+ (I → Space S) where
  toFun f i := realize S (fun n w => f n w i)
  map_zero' := by ext; exact map_zero (realize S)
  map_add' f g := by ext i; exact map_add (realize S) _ _

lemma vector_onto (S : System) (I : Type) : Surjective (vector S I) := by
  intro x
  choose f hf using fun i => onto S (x i)
  exact ⟨fun n w i => f i n w, funext hf⟩

def hat (P : Label S I) : Set (I → Space S) :=
  {x | ∃ f : Bundle S I, (∀ n w, f n w ∈ P n) ∧ vector S I f = x}

def residue (P : Label S I) (f : Bundle S I) (n : ℕ) (w : Ω S n) :=
  QuotientAddGroup.mk' (P n) (f n w)

lemma residue_eq (P : Label S I) (f : Bundle S I) (n : ℕ) (w v : Ω S n) :
    residue P f n w = residue P f n v ↔ f n w - f n v ∈ P n :=
  QuotientAddGroup.eq_iff_sub_mem

lemma hat_zero (P : Label S I) : 0 ∈ hat P :=
  ⟨0,fun n _ => (P n).zero_mem,map_zero _⟩

lemma hat_add (P : Label S I) {x y} (hx : x ∈ hat P) (hy : y ∈ hat P) :
    x+y ∈ hat P := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  exact ⟨f+g, fun n w => (P n).add_mem (hf n w) (hg n w), map_add _ _ _⟩

lemma hat_sub (P : Label S I) {x y} (hx : x ∈ hat P) (hy : y ∈ hat P) :
    x-y ∈ hat P := by
  obtain ⟨f,hf,rfl⟩ := hx
  obtain ⟨g,hg,rfl⟩ := hy
  exact ⟨f-g, fun n w => (P n).sub_mem (hf n w) (hg n w), map_sub _ _ _⟩

lemma hat_top (S : System) (I : Type) : hat (⊤ : Label S I) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨f,rfl⟩ := vector_onto S I x
  exact ⟨f,fun _ _ => trivial,rfl⟩

lemma size_joint (E : Type) [Finite E] [Nontrivial E] [Finite A] [Nonempty A]
    [Fintype I] (f : A → I → B) :
    size E (range f) ≤ ∑ i, size E (range fun x => f x i) := by
  let φ : range f → (i : I) → range (fun x => f x i) :=
    fun b i => ⟨b.val i, by obtain ⟨x,hx⟩ := b.property; exact ⟨x,congrFun hx i⟩⟩
  have hin : Injective φ := by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  rw [← size_pi]
  exact size_le E (Nat.card_le_card_of_injective _ hin)

variable [Fintype I]

lemma vector_zero (f : Bundle S I) : vector S I f = 0 ↔ Tiny S f := by
  constructor
  · intro h
    let g := fun i n (w : Ω S n) => f n w i
    have ht (i : I) : Tiny S (g i) := (realizes_zero S _).mp (congrFun h i)
    have hu := tendsto_finset_sum (f := fun i => cost S (g i)) (a := fun _ => (0 : ℝ))
      Finset.univ (fun i _ => ht i)
    rw [Finset.sum_const_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => size_nonneg _ _) (fun n => size_joint _ (f n))
  · intro hf
    ext i
    apply (realizes_zero S _).mpr
    exact hf.observe (fun n x y h => congrFun h i)

theorem mem_hat (P : Label S I) (f : Bundle S I) :
    vector S I f ∈ hat P ↔ Tiny S (residue P f) := by
  constructor
  · rintro ⟨g,hg,he⟩
    have hh : Tiny S (f-g) := (vector_zero _).mp (by rw [map_sub, he, sub_self])
    apply hh.observe
    intro n x y h
    apply (residue_eq P f n _ _).mpr
    change f n x - g n x = f n y - g n y at h
    rw [show f n x - f n y = g n x - g n y by
      rw [sub_eq_sub_iff_add_eq_add] at *
      exact h.trans (add_comm ..)]
    exact (P n).sub_mem (hg n x) (hg n y)
  · intro h
    let pick (n) := surjInv (QuotientAddGroup.mk'_surjective (P n))
    let g : Bundle S I := fun n w => pick n (residue P f n w)
    have hg : Tiny S g := h.observe (fun n x y he => congrArg (pick n) he)
    refine ⟨f-g,?_,by rw [map_sub,(vector_zero _).mpr hg,sub_zero]⟩
    intro n w
    change f n w - g n w ∈ P n
    apply QuotientAddGroup.eq_iff_sub_mem.mp
    exact (rightInverse_surjInv (QuotientAddGroup.mk'_surjective (P n))
      (residue P f n w)).symm

lemma hat_inf (P Q : Label S I) : hat (P ⊓ Q) = hat P ∩ hat Q := by
  ext x
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨⟨f,fun n w => (hf n w).1,rfl⟩,⟨f,fun n w => (hf n w).2,rfl⟩⟩
  obtain ⟨f,rfl⟩ := vector_onto S I x
  rw [mem_inter_iff, mem_hat, mem_hat, mem_hat]
  rintro ⟨hp,hq⟩
  apply hp.pair hq
  intro n x y h k
  exact (residue_eq ..).mpr ⟨(residue_eq ..).mp h,(residue_eq ..).mp k⟩

def stage (P : Label S I) (n : ℕ) := size (S.V n) (P n)

def dim (P : Label S I) := limUnder (along S) (stage P)

lemma stage_bound (P : Label S I) (n) : stage P n ≤ Fintype.card I :=
  (size_sub (S.V n) (P n)).trans_eq (size_power _ _)

lemma dim_tendsto (P : Label S I) : Tendsto (stage P) (along S) (𝓝 (dim P)) :=
  bounded_limit S (fun _ => size_nonneg _ _) (stage_bound P)

lemma dim_nonneg (P : Label S I) : 0 ≤ dim P :=
  ge_of_tendsto' (dim_tendsto P) (fun _ => size_nonneg _ _)

lemma dim_bound (P : Label S I) : dim P ≤ Fintype.card I :=
  le_of_tendsto' (dim_tendsto P) (stage_bound P)

lemma stage_mono {P Q : Label S I} (h : P ≤ Q) (n) : stage P n ≤ stage Q n :=
  size_le _ (Nat.card_le_card_of_injective (Set.inclusion (h n))
    (Set.inclusion_injective (h n)))

lemma dim_mono {P Q : Label S I} (h : P ≤ Q) : dim P ≤ dim Q :=
  le_of_tendsto_of_tendsto' (dim_tendsto P) (dim_tendsto Q) (stage_mono h)

section
variable [AddCommGroup A] [Finite A]

def cosets (P Q : AddSubgroup A) := (QuotientAddGroup.mk' Q).comp P.subtype

lemma size_cosets (E : Type) (P Q : AddSubgroup A) :
    size E (cosets P Q).range = size E P - size E ↥(P ⊓ Q) := by
  let e : (cosets P Q).ker ≃ ↥(P ⊓ Q) :=
    { toFun := fun y => ⟨y.val.val, y.val.property,
          (QuotientAddGroup.eq_zero_iff _).mp y.property⟩
      invFun := fun y => ⟨⟨y.val,y.property.1⟩,
          (QuotientAddGroup.eq_zero_iff _).mpr y.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact eq_sub_of_add_eq ((congrArg (size E (cosets P Q).range + ·)
    (size_congr E e).symm).trans (size_map E (cosets P Q)).symm)

end

def spread (P Q : Label S I) (n : ℕ) : ℝ := stage P n - stage (P ⊓ Q) n

lemma cost_upper {P : Label S I} (Q : Label S I) {f : Bundle S I}
    (n : ℕ) (h : ∀ w, f n w ∈ P n) :
    cost S (residue Q f) n ≤ spread P Q n := by
  have hh : range (residue Q f n) ⊆ ((cosets (P n) (Q n)).range : Set _) := by
    rintro _ ⟨w,rfl⟩
    exact ⟨⟨f n w,h w⟩,rfl⟩
  change _ ≤ size (S.V n) (P n) - size (S.V n) ↥(P n ⊓ Q n)
  rw [← size_cosets]
  exact size_le _ (Nat.card_le_card_of_injective _ (Set.inclusion_injective hh))

lemma cost_equal {P : Label S I} (Q : Label S I) {f : Bundle S I}
    (n : ℕ) (h : range (f n) = (P n : Set _)) :
    cost S (residue Q f) n = spread P Q n := by
  have hh : range (residue Q f n) = ((cosets (P n) (Q n)).range : Set _) := by
    ext b
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨⟨f n w,h.subset (mem_range_self w)⟩,rfl⟩
    rintro ⟨y,rfl⟩
    obtain ⟨w,hw⟩ := h.symm.subset y.property
    exact ⟨w, congrArg (QuotientAddGroup.mk' _) hw⟩
  unfold cost
  rw [hh]
  exact size_cosets _ _ _

lemma cover_inclusion (P Q : Label S I) {f : Bundle S I}
    (sur : ∀ᶠ n in along S, range (f n) = (P n : Set _))
    (h : vector S I f ∈ hat Q) : dim P = dim (P ⊓ Q) := by
  have h₀ := (mem_hat Q f).mp h
  have h₁ : Tendsto (spread P Q) (along S) (𝓝 0) :=
    Tendsto.congr' (sur.mono fun n hn => cost_equal Q n hn) h₀
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((dim_tendsto P).sub (dim_tendsto (P ⊓ Q))) h₁)

lemma hat_le_of_dim (P Q : Label S I) (h : dim P = dim (P ⊓ Q)) : hat P ⊆ hat Q := by
  rintro _ ⟨f,hf,rfl⟩
  have ht := (dim_tendsto P).sub (dim_tendsto (P ⊓ Q))
  rw [h,sub_self] at ht
  exact (mem_hat _ _).mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht (fun _ => size_nonneg _ _) (fun n => cost_upper Q n (hf n)))

lemma enumerate (P : Label S I) : ∃ f : Bundle S I, (∀ n w, f n w ∈ P n) ∧
    ∀ᶠ n in along S, range (f n) = (P n : Set _) := by
  classical
  have get (n : ℕ) : ∃ f : Ω S n → I → S.V n, (∀ w, f w ∈ P n) ∧
      (Fintype.card I ≤ n → range f = (P n : Set _)) := by
    by_cases h : Fintype.card I ≤ n
    · let e : I ↪ Fin (n + 1) :=
        (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb (Nat.le_succ_of_le h))
      let f := fun w : Ω S n => if w ∘ e ∈ P n then w ∘ e else 0
      refine ⟨f, fun w => ?_,fun _ => ?_⟩
      · unfold f
        split_ifs
        · assumption
        exact (P n).zero_mem
      apply Set.Subset.antisymm
      · rintro _ ⟨w,rfl⟩
        unfold f
        split_ifs
        · assumption
        exact (P n).zero_mem
      intro y hy
      refine ⟨extend e y 0, ?_⟩
      have he : extend e y 0 ∘ e = y := funext fun i => e.injective.extend_apply ..
      change y ∈ P n at hy
      simp only [f,he,if_pos hy]
    exact ⟨0,fun _ => (P n).zero_mem,fun h' => (h h').elim⟩
  choose f hf he using get
  exact ⟨f,hf,(eventually_ge_atTop (Fintype.card I) |>.filter_mono S.cofinal).mono he⟩

theorem hat_subset (P Q : Label S I) :
    hat P ⊆ hat Q ↔ dim P = dim (P ⊓ Q) := by
  refine ⟨fun h => ?_,hat_le_of_dim _ _⟩
  obtain ⟨f,hf,hs⟩ := enumerate P
  exact cover_inclusion P Q hs (h ⟨f,hf,rfl⟩)

lemma dim_mono_hat {P Q : Label S I} (h : hat P ⊆ hat Q) : dim P ≤ dim Q :=
  ((hat_subset _ _).mp h).trans_le (dim_mono inf_le_right)

theorem dim_eq_hat {P Q : Label S I} (h : hat P = hat Q) : dim P = dim Q :=
  le_antisymm (dim_mono_hat h.subset) (dim_mono_hat h.symm.subset)

theorem dim_strict {P Q : Label S I} (h : hat P ⊆ hat Q) (hne : hat P ≠ hat Q) :
    dim P < dim Q := by
  refine lt_of_le_of_ne (dim_mono_hat h) ?_
  intro he
  apply hne
  apply Set.Subset.antisymm h
  rw [hat_subset, inf_comm, ← (hat_subset _ _).mp h]
  exact he.symm

#print axioms mem_hat
#print axioms hat_subset
#print axioms dim_strict
#print axioms hat_inf

end Graviterra.Hat
