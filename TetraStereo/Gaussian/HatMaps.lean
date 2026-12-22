import TetraStereo.Gaussian.HatLabel
import Mathlib.Data.Fintype.Sum

/-!
# Graviterra — arithmetic hats under projections, products and inverse images

A stage map induces a map of quotients when its action on representatives
agrees with the displayed operation. Exact inverse images use tiny coset
membership. Exact images simply lift representatives. Finite-stage counting
gives the limiting rank identities.
-/

noncomputable section
namespace Graviterra.Hat

open Filter Function Set
open scoped Topology

variable {S : System} {I J : Type}

def Named (X : Set (I → Space S)) : Prop := ∃ P : Label S I, hat P = X

def un (P : Label S Unit) : Set (Space S) := {v | (fun _ => v) ∈ hat P}

def Single (X : Set (Space S)) : Prop := ∃ P : Label S Unit, un P = X

open scoped Classical in
def rank (X : Set (I → Space S)) : ℝ := if h : Named X then dim h.choose else 0

def weight (X : Set (Space S)) : ℝ := rank {x : Unit → Space S | x () ∈ X}

theorem rank_hat [Fintype I] (P : Label S I) : rank (hat P) = dim P := by
  have h : Named (hat P) := ⟨P,rfl⟩
  rw [rank,dif_pos h]
  exact dim_eq_hat h.choose_spec

lemma un_equiv (P : Label S Unit) (x : Unit → Space S) :
    x () ∈ un P ↔ x ∈ hat P := Iff.rfl

lemma weight_un (P : Label S Unit) : weight (un P) = dim P :=
  rank_hat P

lemma un_inf (P Q : Label S Unit) : un (P ⊓ Q) = un P ∩ un Q := by
  unfold un
  rw [hat_inf]
  rfl

lemma un_strict {X Y : Set (Space S)} (hx : Single X) (hy : Single Y)
    (h : X ⊆ Y) (hne : X ≠ Y) : weight X < weight Y := by
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := hy
  rw [weight_un,weight_un]
  exact dim_strict (fun x hx => h (a := x ()) hx)
    (fun he => hne (by unfold un; rw [he]))

abbrev Maps (S : System) (I J : Type) := (n : ℕ) → (I → S.V n) →+ (J → S.V n)

def act (F : Maps S I J) (f : Bundle S I) : Bundle S J := fun n w => F n (f n w)

def Compatible (F : Maps S I J) (φ : (I → Space S) → J → Space S) : Prop :=
  ∀ f, φ (vector S I f) = vector S J (act F f)

def push (F : Maps S I J) (P : Label S I) : Label S J := fun n => (P n).map (F n)

def pull (F : Maps S I J) (Q : Label S J) : Label S I := fun n => (Q n).comap (F n)

theorem hat_push (F : Maps S I J) {φ} (h : Compatible F φ) (P : Label S I) :
    hat (push F P) = φ '' hat P := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    choose f hf he using fun n w => (show ∃ y ∈ P n, F n y = g n w from hg n w)
    exact ⟨vector S I f,⟨f,hf,rfl⟩,(h f).trans
      (congrArg (vector S J) (funext fun n => funext (he n)))⟩
  rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
  exact ⟨act F f,fun n w => ⟨f n w,hf n w,rfl⟩,(h f).symm⟩

theorem hat_pull [Fintype I] [Fintype J] (F : Maps S I J) {φ}
    (h : Compatible F φ) (Q : Label S J) :
    hat (pull F Q) = φ ⁻¹' hat Q := by
  ext x
  obtain ⟨f,rfl⟩ := vector_onto S I x
  rw [mem_preimage,h,mem_hat,mem_hat]
  have e (n w v) : residue (pull F Q) f n w = residue (pull F Q) f n v ↔
      residue Q (act F f) n w = residue Q (act F f) n v := by
    rw [residue_eq,residue_eq]
    change F n (f n w - f n v) ∈ Q n ↔ F n (f n w) - F n (f n v) ∈ Q n
    rw [map_sub]
  exact ⟨fun ht => ht.observe fun n w v => (e n w v).mp,
    fun ht => ht.observe fun n w v => (e n w v).mpr⟩

def reindex (S : System) (a : J → I) : Maps S I J :=
  fun _ => { toFun := fun x => x ∘ a, map_zero' := rfl, map_add' := fun _ _ => rfl }

lemma reindex_ok (S : System) (a : J → I) :
    Compatible (reindex S a) (fun x => x ∘ a) := fun _ => rfl

def extendZero (S : System) (I J : Type) : Maps S J (I ⊕ J) :=
  fun n => {
    toFun := fun v => Sum.elim 0 v
    map_zero' := by ext i; cases i <;> rfl
    map_add' := by intros; ext i; cases i <;> simp }

lemma extendZero_ok (S : System) (I J : Type) :
    Compatible (extendZero S I J) (fun x => Sum.elim 0 x) := by
  intro f
  ext i
  cases i with
  | inr j => rfl
  | inl i => exact (map_zero (realize S)).symm

def restrict (F : Maps S I J) (P : Label S I) (n : ℕ) := (F n).comp (P n).subtype

lemma range_restrict (F : Maps S I J) (P : Label S I) (n) :
    (restrict F P n).range = push F P n := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,y.property,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨⟨y,hy⟩,rfl⟩

variable [Fintype I] [Fintype J]

lemma push_le (F : Maps S I J) (P : Label S I) : dim (push F P) ≤ dim P := by
  apply le_of_tendsto_of_tendsto' (dim_tendsto _) (dim_tendsto _)
  intro n
  have h := size_map (S.V n) (restrict F P n)
  rw [range_restrict] at h
  exact (le_add_of_nonneg_right (size_nonneg (S.V n) (restrict F P n).ker)).trans_eq h.symm

def fstLabel (P : Label S (I ⊕ J)) := push (reindex S Sum.inl) P

def sndLabel (P : Label S (I ⊕ J)) := push (reindex S Sum.inr) P

def kerLabel (P : Label S (I ⊕ J)) := pull (extendZero S I J) P

def kerEquiv (P : Label S (I ⊕ J)) (n : ℕ) :
    (restrict (reindex S Sum.inl) P n).ker ≃ kerLabel P n where
  toFun x := ⟨x.val.val ∘ Sum.inr, by
    have h : x.val.val ∘ Sum.inl = 0 := x.property
    have he : Sum.elim (0 : I → S.V n) (x.val.val ∘ Sum.inr) = x.val.val := by
      ext i
      cases i with
      | inl i => exact (congrFun h i).symm
      | inr j => rfl
    change Sum.elim (0 : I → S.V n) (x.val.val ∘ Sum.inr) ∈ P n
    rw [he]
    exact x.val.property⟩
  invFun y := ⟨⟨Sum.elim (0 : I → S.V n) y.val,y.property⟩,rfl⟩
  left_inv := by
    intro x
    have h : x.val.val ∘ Sum.inl = 0 := x.property
    apply Subtype.ext
    apply Subtype.ext
    ext i
    cases i with
    | inl i => exact (congrFun h i).symm
    | inr j => rfl
  right_inv := fun _ => rfl

theorem nullity (P : Label S (I ⊕ J)) : dim P = dim (fstLabel P) + dim (kerLabel P) := by
  apply tendsto_nhds_unique (dim_tendsto P)
  apply ((dim_tendsto (fstLabel P)).add (dim_tendsto (kerLabel P))).congr
  intro n
  have h := size_map (S.V n) (restrict (reindex S Sum.inl) P n)
  rw [range_restrict,size_congr _ (kerEquiv P n)] at h
  exact h.symm

def productLabel (P : J → Label S Unit) : Label S J := fun n =>
  { carrier := {x | ∀ j, (fun _ => x j) ∈ P j n}
    add_mem' := fun hx hy j => (P j n).add_mem (hx j) (hy j)
    zero_mem' := fun j => (P j n).zero_mem
    neg_mem' := fun hx j => (P j n).neg_mem (hx j) }

omit [Fintype J] in
lemma hat_product (P : J → Label S Unit) :
    hat (productLabel P) = {v | ∀ j, v j ∈ un (P j)} := by
  ext v
  constructor
  · rintro ⟨f,hf,rfl⟩ j
    exact ⟨(fun n w _ => f n w j),fun n w => hf n w j,rfl⟩
  intro hv
  choose f hf he using fun j => (show (fun _ : Unit => v j) ∈ hat (P j) from hv j)
  exact ⟨(fun n w j => f j n w ()),fun n w j => hf j n w,funext fun j => congrFun (he j) ()⟩

def productEquiv (P : J → Label S Unit) (n) : productLabel P n ≃ ((j : J) → P j n) where
  toFun x j := ⟨fun _ => x.val j,x.property j⟩
  invFun x := ⟨fun j => (x j).val (),fun j => (x j).property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem product_dim (P : J → Label S Unit) :
    dim (productLabel P) = ∑ j, dim (P j) := by
  apply tendsto_nhds_unique (dim_tendsto _)
  apply (tendsto_finset_sum (f := fun j => stage (P j)) Finset.univ
    (fun j _ => dim_tendsto (P j))).congr
  intro n
  exact ((size_congr _ (productEquiv P n)).trans (size_pi _ _)).symm

#print axioms hat_push
#print axioms hat_pull
#print axioms push_le
#print axioms nullity
#print axioms hat_product
#print axioms product_dim

end Graviterra.Hat
