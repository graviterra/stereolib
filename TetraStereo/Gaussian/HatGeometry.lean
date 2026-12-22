import TetraStereo.Gaussian.HatReadout
import TetraStereo.Gaussian.HatCompact
import TetraStereo.Gaussian.ScalarMeets

/-!
# Graviterra — arithmetic realization of the ranked geometric hypotheses

This module supplies the concrete geometric space for the lifting theorem.
The interface allows arbitrary cardinality of the test language. Its
continuity and compactness fields follow from the function-quotient model.
-/

noncomputable section
namespace Graviterra.Hat

open Set Function Cardinal ScalarWitness ScalarFibres
open scoped Cardinal

variable {S : System} {I J : Type}

lemma un_all (P : J → Label S Unit) :
    ∃ L : Label S Unit, un L = {v | ∀ i, v ∈ un (P i)} ∧
      ∀ b : ℝ, (∀ s : Finset J, b ≤ dim (s.inf P)) → b ≤ dim L := by
  obtain ⟨L,hL,hb⟩ := all_meets P
  exact ⟨L,by unfold un; rw [hL]; rfl,hb⟩

lemma un_finite (P : J → Label S Unit) (s : Finset J) :
    un (s.inf P) = {v | ∀ i ∈ s, v ∈ un (P i)} := by
  unfold un
  rw [hat_finite]
  rfl

lemma infs (A : Set (Set (Space S))) (ha : ∀ X ∈ A, Single X) : Single (⋂₀ A) := by
  choose P hp using fun i : A => ha i.val i.property
  obtain ⟨L,hL,_⟩ := un_all P
  refine ⟨L,hL.trans ?_⟩
  ext x
  simp only [hp, mem_sInter, mem_setOf_eq, Subtype.forall]

def last (S : System) (I : Type) : Maps S Unit (Option I) :=
  fun _ => {
    toFun := fun x => plug 0 (x ())
    map_zero' := by ext i; cases i <;> rfl
    map_add' := by intros; ext i; cases i <;> simp [plug] }

lemma last_ok (S : System) (I : Type) :
    Compatible (last S I) (fun x => plug 0 (x ())) := by
  intro f
  ext i
  cases i with
  | none => rfl
  | some i => exact (map_zero (realize S)).symm

def test (S : System) (I : Type) (j : J) : Maps S (Option I ⊕ J) (Option I) :=
  fun _ => {
    toFun := fun z => plug (fun i => z (.inl (some i))) (z (.inl none) + z (.inr j))
    map_zero' := by ext i; cases i <;> simp [plug]
    map_add' := by intros; ext i; cases i <;> simp [plug,add_add_add_comm] }

lemma test_ok (S : System) (I : Type) (j : J) :
    Compatible (test S I j) (fun z => plug (fun i => z (.inl (some i)))
      (z (.inl none) + z (.inr j))) := by
  intro f
  ext i
  cases i with
  | none => exact (map_add (realize S) (fun n w => f n w (.inl none))
      (fun n w => f n w (.inr j))).symm
  | some i => rfl

lemma hat_fst (P : Label S (I ⊕ J)) : hat (fstLabel P) = left (hat P) :=
  hat_push _ (reindex_ok S Sum.inl) P

lemma hat_snd (P : Label S (I ⊕ J)) : hat (sndLabel P) = right (hat P) :=
  hat_push _ (reindex_ok S Sum.inr) P

lemma hat_ker [Fintype I] [Fintype J] (P : Label S (I ⊕ J)) :
    hat (kerLabel P) = kernel (hat P) :=
  hat_pull _ (extendZero_ok S I J) P

lemma vertical [Fintype I] {X : Set (Option I → Space S)} (h : Named X) : Single (vert X) := by
  obtain ⟨P,rfl⟩ := h
  refine ⟨pull (last S I) P,?_⟩
  unfold un
  rw [hat_pull _ (last_ok S I)]
  rfl

lemma named_probe [Fintype I] [Fintype J] {K : Set (Space S)}
    {X : J → Set (Option I → Space S)} (hk : Single K) (hx : ∀ j, Named (X j)) :
    Named (probe K X) := by
  obtain ⟨P,rfl⟩ := hk
  choose Q hq using hx
  let a (j : J) := fun _ : Unit => (Sum.inr j : Option I ⊕ J)
  let R := fun j => pull (reindex S (a j)) P ⊓ pull (test S I j) (Q j)
  obtain ⟨L,hL,_⟩ := all_meets R
  refine ⟨L,hL.trans ?_⟩
  ext z
  refine forall_congr' fun j => ?_
  unfold R
  rw [hat_inf,hat_pull _ (reindex_ok S (a j)),hat_pull _ (test_ok S I j),hq]
  rfl

lemma product_rank [Fintype J] (K : J → Set (Space S)) (h : ∀ j, Single (K j)) :
    rank (box K) = ∑ j, weight (K j) := by
  choose P hp using h
  have he : box K = hat (productLabel P) := by rw [hat_product]; simp only [hp,box]
  rw [he,rank_hat,product_dim]
  exact Finset.sum_congr rfl fun j _ => by rw [← hp, weight_un]

lemma rich {K : Set (Space S)} (h : Single K) :
    ∃ v : (𝔠 : Cardinal.{0}).ord.ToType → Space S, (∀ i, v i ∈ K) ∧
      ∀ {J : Type} [Fintype J] (f : J → (𝔠 : Cardinal.{0}).ord.ToType), Injective f →
        ∀ {P : Set (J → Space S)}, Named P → v ∘ f ∈ P → box (fun _ : J => K) ⊆ P := by
  obtain ⟨P,rfl⟩ := h
  obtain ⟨e⟩ := Cardinal.eq.mp ((mk_ord_toType 𝔠).trans card_path.symm)
  refine ⟨fun i => realize S (rawRead P (e i)),fun i => read_mem _ _,?_⟩
  intro J _ f hf X hx
  obtain ⟨Q,rfl⟩ := hx
  exact read_rich P (e ∘ f) (e.injective.comp hf) Q

def geometry (S : System) : Geometry (Space S) 𝔠 where
  unary := Single
  label := Named
  r := weight
  d := rank
  strict := un_strict
  meet := by
    rintro _ _ ⟨P,rfl⟩ ⟨Q,rfl⟩
    exact ⟨_,un_inf P Q⟩
  infs := infs
  full := ⟨_,hat_top _ _⟩
  vertical := vertical
  probe_ok := named_probe
  projection := by
    rintro _ _ _ _ _ ⟨P,rfl⟩
    exact ⟨_,hat_snd P⟩
  product := product_rank
  nullity := by
    rintro _ _ _ _ _ ⟨P,rfl⟩
    rw [← hat_fst,← hat_ker,rank_hat,rank_hat,rank_hat]
    exact nullity P
  mass := by
    rintro _ _ _ _ _ ⟨P,rfl⟩
    rw [← hat_fst,rank_hat]
    exact dim_bound _
  contract := by
    rintro _ _ _ _ _ ⟨P,rfl⟩
    rw [← hat_snd,rank_hat,rank_hat]
    exact push_le _ _
  rich := rich

theorem infBound (S : System) : ScalarMeets.InfBound (geometry S) := by
  intro J X hx b hb
  choose P hp using fun j => (show Single (X j) from hx j)
  obtain ⟨L,hL,hb'⟩ := un_all P
  have he : {v | ∀ i, v ∈ X i} = un L := by rw [hL]; simp only [hp]
  change b ≤ weight _
  rw [he,weight_un]
  apply hb' b
  intro s
  have h : {v | ∀ i ∈ s, v ∈ X i} = un (s.inf P) := by rw [un_finite]; simp only [hp]
  rw [← weight_un,← h]
  exact hb s

lemma directed_fip {V A : Type} [Nonempty A] (F : A → Set V)
    (hd : ∀ i j, ∃ k, F k ⊆ F i ∩ F j) (s : Finset A) :
    ∃ j, ∀ i ∈ s, F j ⊆ F i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨j,hj⟩ := ih
    obtain ⟨k,hk⟩ := hd i j
    refine ⟨k,?_⟩
    intro l hl x hx
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact (hk hx).1
    exact hj l hl (hk hx).2

theorem compact (S : System) :
    CosetCompact (fun L : {L : Set (Space S) // (geometry S).unary L} => L.val) := by
  intro A _ F hn hc hd
  choose x hx using hn
  choose L hl using hc
  choose P hp using fun i => (show Single (L i).val from (L i).property)
  have he (i : A) (v : Space S) :
      v ∈ F i ↔ (fun _ : Unit => v) - (fun _ => x i) ∈ hat (P i) := by
    have h : v ∈ F i ↔ v - x i ∈ (L i).val := hl i (x i) (hx i) v
    rw [← hp i] at h
    exact h
  have hf (s : Finset A) : ∃ y, ∀ i ∈ s, y - (fun _ : Unit => x i) ∈ hat (P i) := by
    obtain ⟨j,hj⟩ := directed_fip F hd s
    exact ⟨fun _ => x j,fun i hi => (he i _).mp (hj i hi (hx j))⟩
  obtain ⟨v,hv⟩ := compact_cosets P (fun i _ => x i) hf
  exact ⟨v (),fun i => (he i _).mpr (hv i)⟩

def ranked (S : System) : ScalarMeets.Space (Space S) 𝔠 where
  G := geometry S
  infBound := infBound S
  compact := compact S

#print axioms geometry
#print axioms infBound
#print axioms compact
#print axioms ranked

end Graviterra.Hat
