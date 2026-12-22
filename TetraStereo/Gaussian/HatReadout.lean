import TetraStereo.Gaussian.HatMaps
import Mathlib.Data.Nat.Log
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Graviterra — continuum many independent readouts

Read one position of the stage input. Positions encode longer and longer
binary prefixes, so every fixed finite list of distinct paths is eventually
assigned distinct positions. A retraction to a stage subgroup gives a
simultaneously surjective list for every finite product of that subgroup.
-/

noncomputable section
namespace Graviterra.Hat

open Filter Function Set Cardinal
open scoped Cardinal Topology

variable {S : System} {J : Type}

abbrev Path := ℕ → Bool

lemma card_path : #Path = 𝔠 := by
  rw [show Path = (ℕ → Bool) from rfl,mk_arrow,mk_nat,mk_bool,lift_id,lift_id,two_power_aleph0]

def code (n : ℕ) : (Fin (Nat.log 2 (n + 1)) → Bool) ↪ Fin (n + 1) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using
      Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)))

def place (n : ℕ) (p : Path) : Fin (n + 1) := code n (fun i => p i)

lemma separate (p q : Path) (h : p ≠ q) :
    ∀ᶠ n in atTop, place n p ≠ place n q := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  filter_upwards [eventually_ge_atTop (2^(k+1))] with n hn he
  let i : Fin (Nat.log 2 (n+1)) :=
    ⟨k,Nat.le_log_of_pow_le one_lt_two (Nat.le_succ_of_le hn)⟩
  exact hk (congrFun ((code n).injective he) i)

lemma separate_family [Fintype J] (p : J → Path) (hp : Injective p) :
    ∀ᶠ n in atTop, Injective (place n ∘ p) := by
  have h : ∀ᶠ n in atTop, ∀ i j : J, place n (p i) = place n (p j) → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    exact (separate _ _ (hp.ne he)).mono fun _ h' he' => (h' he').elim
  exact h.mono fun _ h _ _ => h _ _

open scoped Classical in
def rawRead (P : Label S Unit) (p : Path) : Raw S := fun n w =>
  if (fun _ : Unit => w (place n p)) ∈ P n then w (place n p) else 0

lemma rawRead_mem (P : Label S Unit) (p : Path) (n) (w : Ω S n) :
    (fun _ => rawRead P p n w) ∈ P n := by
  unfold rawRead
  split_ifs
  · assumption
  all_goals exact (P n).zero_mem

lemma read_mem (P : Label S Unit) (p : Path) : realize S (rawRead P p) ∈ un P :=
  ⟨fun n w _ => rawRead P p n w,rawRead_mem P p,rfl⟩

def reads (P : Label S Unit) (p : J → Path) : Bundle S J := fun n w j => rawRead P (p j) n w

theorem read_cover [Fintype J] (P : Label S Unit) (p : J → Path) (hp : Injective p) :
    ∀ᶠ n in along S, range (reads P p n) = (productLabel (fun _ : J => P) n : Set _) := by
  apply Eventually.filter_mono S.cofinal
  filter_upwards [separate_family p hp] with n h
  ext y
  constructor
  · rintro ⟨w,rfl⟩ j
    exact rawRead_mem P _ _ _
  intro hy
  let w := extend (place n ∘ p) y 0
  refine ⟨w,funext fun j => ?_⟩
  have hw : w (place n (p j)) = y j := h.extend_apply ..
  change rawRead P (p j) n w = y j
  have hm : (fun _ : Unit => w (place n (p j))) ∈ P n := by rw [hw]; exact hy j
  rw [rawRead,if_pos hm,hw]

theorem read_rich (P : Label S Unit) {J : Type} [Fintype J] (p : J → Path)
    (hp : Injective p) (Q : Label S J)
    (h : (fun j => realize S (rawRead P (p j))) ∈ hat Q) :
    {v | ∀ j, v j ∈ un P} ⊆ hat Q := by
  rw [← hat_product (fun _ : J => P)]
  exact hat_le_of_dim _ _ (cover_inclusion _ _ (read_cover P p hp) h)

theorem card_upper (S : System) : #(Space S) ≤ 𝔠 := by
  classical
  let c : Raw S → ℕ → ℕ := fun f n => (Fintype.equivFin (Ω S n → S.V n) (f n)).val
  have hc : Injective c := by
    intro f g h
    exact funext fun n => (Fintype.equivFin _).injective (Fin.ext (congrFun h n))
  refine (mk_le_of_surjective (onto S)).trans ((mk_le_of_injective hc).trans_eq ?_)
  rw [mk_arrow,mk_nat,lift_id,aleph0_power_aleph0]

/-- Rank zero is equivalent to a literally trivial hat. -/
lemma hat_bot (S : System) (I : Type) : hat (⊥ : Label S I) = {0} := by
  ext x
  constructor
  · rintro ⟨f,hf,rfl⟩
    have he : f = 0 := funext fun n => funext fun w => hf n w
    rw [he,map_zero]
    exact mem_singleton _
  rintro rfl
  exact hat_zero _

lemma dim_bot (S : System) (I : Type) : dim (⊥ : Label S I) = 0 := by
  have he : stage (⊥ : Label S I) = fun _ => (0 : ℝ) := by
    funext n
    change size (S.V n) ↥(⊥ : AddSubgroup (I → S.V n)) = 0
    simp [size]
  rw [dim,he]
  exact Tendsto.limUnder_eq tendsto_const_nhds

lemma dim_top (S : System) (I : Type) [Fintype I] :
    dim (⊤ : Label S I) = Fintype.card I := by
  have he : stage (⊤ : Label S I) = fun _ => (Fintype.card I : ℝ) := by
    funext n
    change size (S.V n) ↥(⊤ : AddSubgroup (I → S.V n)) = _
    exact (size_congr _ (AddSubgroup.topEquiv : (⊤ : AddSubgroup (I → S.V n)) ≃+
      (I → S.V n)).toEquiv).trans (size_power _ _)
  rw [dim,he]
  exact Tendsto.limUnder_eq tendsto_const_nhds

lemma un_zero_iff (P : Label S Unit) : un P = {0} ↔ dim P = 0 := by
  have hb : un (⊥ : Label S Unit) = {0} := by
    unfold un
    rw [hat_bot]
    ext v
    simp [funext_iff]
  rw [← hb,← dim_bot S Unit]
  constructor
  · intro he
    rw [← weight_un,← weight_un,he]
  intro he
  apply Set.Subset.antisymm
  · have hh : hat P ⊆ hat (⊥ : Label S Unit) := by rw [hat_subset,inf_bot_eq]; exact he
    exact fun _ hx => hh hx
  rw [hb]
  exact singleton_subset_iff.mpr (hat_zero _)



lemma read_injective (P : Label S Unit) (h : un P ≠ {0}) :
    Injective (fun p => realize S (rawRead P p)) := by
  intro p q he
  by_contra hpq
  let f : Bool → Path := fun j => cond j p q
  have hf : Injective f := by
    intro i j
    cases i <;> cases j <;> simp [f,hpq,Ne.symm hpq]
  let a : Bool → Unit := fun _ => ()
  let D := push (reindex S a) (⊤ : Label S Unit)
  have hd : hat D = (fun x => x ∘ a) '' univ := by
    unfold D
    rw [hat_push _ (reindex_ok S a),hat_top]
  have hh : (fun j => realize S (rawRead P (f j))) ∈ hat D := by
    rw [hd]
    refine ⟨fun _ => realize S (rawRead P p),mem_univ _,funext ?_⟩
    intro j
    cases j
    · exact he
    rfl
  have hall := read_rich P f hf D hh
  rw [hd] at hall
  apply h
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr (show 0 ∈ un P from hat_zero P))
  intro x hx
  let y : Bool → Space S := fun j => cond j x 0
  have hy : ∀ j, y j ∈ un P := by
    intro j
    cases j
    · exact hat_zero _
    exact hx
  obtain ⟨z,_,hz⟩ := hall hy
  exact (congrFun hz true).symm.trans (congrFun hz false)

theorem card_un (P : Label S Unit) (h : un P ≠ {0}) : #(un P) = 𝔠 := by
  let c : Path → un P := fun p => ⟨_,read_mem P p⟩
  have hc : Injective c := fun _ _ he => read_injective P h (congrArg Subtype.val he)
  exact le_antisymm ((mk_le_of_injective (Subtype.val_injective (p := (· ∈ un P)))).trans
    (card_upper _)) (card_path.symm.trans_le (mk_le_of_injective hc))

theorem card_space (S : System) : #(Space S) = 𝔠 := by
  have h : un (⊤ : Label S Unit) ≠ {0} := by
    rw [Ne, un_zero_iff, dim_top]
    simp
  exact le_antisymm (card_upper _) (card_path.symm.trans_le (mk_le_of_injective
    (read_injective _ h)))

#print axioms separate_family
#print axioms read_cover
#print axioms read_rich
#print axioms card_un
#print axioms card_space

end Graviterra.Hat
