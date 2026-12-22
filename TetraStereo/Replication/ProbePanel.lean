import TetraStereo.Replication.ProbeTriangle
import TetraStereo.Replication.PairDamage
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Range

/-!
# Sharp three-copy transition for three coordinates

Panel recovery for the frequency promise, including the boundary at one half.
-/
noncomputable section
namespace Replication.Probe
open Finset PairPanel
open scoped Classical

local notation "I" => Fin 3
abbrev Word := I → ℕ
def all : Word := fun _ => 1

/-- A maximum comparison stated without choosing an ordering of the rows. -/
def Covers (A B : Set Row) (p : Word) : Prop :=
  ∀ x ∈ A, ∃ y ∈ B, score (counts p) x ≤ score (counts p) y

def Same (A B : Set Row) (p : Word) : Prop := Covers A B p ∧ Covers B A p

variable {A B : Set Row} {x y z u v : Row} {g : ℝ} {i j k : I} {p : Word}

/-- The maximum score on a nonempty finite family. -/
def reading (fa : A.Finite) (na : A.Nonempty) (p : Word) : ℝ :=
  fa.toFinset.sup' (fa.toFinset_nonempty.mpr na) (score (counts p))

lemma covers_iff (fa : A.Finite) (na : A.Nonempty) (fb : B.Finite) (nb : B.Nonempty) :
    Covers A B p ↔ reading fa na p ≤ reading fb nb p := by
  rw [reading,reading,Finset.sup'_le_iff]
  simp only [Covers,Finset.le_sup'_iff,Set.Finite.mem_toFinset]

theorem same_iff (fa : A.Finite) (na : A.Nonempty) (fb : B.Finite) (nb : B.Nonempty) :
    Same A B p ↔ reading fa na p = reading fb nb p := by
  rw [Same,covers_iff fa na fb nb,covers_iff fb nb fa na,le_antisymm_iff]

def Nine (A B : Set Row) : Prop :=
  ∀ i j : I, ∀ x ∈ A, ∃ y ∈ B, 2 * x i + x j ≤ 2 * y i + y j

lemma hit_nine (h : Hits 1 (i,j) p) (d : Covers A B p) (hx : x ∈ A) :
    ∃ y ∈ B, 2*x i + x j ≤ 2*y i + y j := by
  obtain ⟨y,hy,w⟩ := d _ hx
  refine ⟨y,hy,?_⟩
  by_cases e : i = j
  · subst j
    simp only [Hits,if_true] at h
    rw [pure_score h,pure_score h] at w
    have pos : (0:ℝ) < p i := Nat.cast_pos.mpr h.1
    linarith [le_of_mul_le_mul_left w pos]
  simp only [Hits,if_neg e] at h
  subst p
  change score (panel 2 (i,j)) x ≤ score (panel 2 (i,j)) y at w
  simpa [panel_score] using w

lemma anchor_below (va : Valid g A) (ab : Nine A B) (ba : Nine B A)
    (hx : x ∈ A) (a : Anchor A x) : ∃ y ∈ B, ∀ j, y j ≤ x j := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨y,hy,h⟩ := ab i i _ hx
  refine ⟨y,hy,?_⟩
  intro j
  obtain ⟨z,hz,h'⟩ := ba i j _ hy
  by_cases e : x = z
  · subst z; linarith
  linarith [hi _ hz e,(va.box _ hx j).1,(va.box _ hz j).2]

lemma incl (va : Valid g A) (vb : Valid g B) (ab : Nine A B) (ba : Nine B A)
    (a : ∀ x ∈ A, Anchor A x) (b : ∀ y ∈ B, Anchor B y) : A ⊆ B := by
  intro x hx
  obtain ⟨y,hy,h⟩ := anchor_below va ab ba hx (a _ hx)
  obtain ⟨z,hz,h'⟩ := anchor_below vb ba ab hy (b _ hy)
  obtain ⟨i,hi⟩ := a _ hz
  have eq : x = z := by
    by_contra ne
    linarith [hi _ hx (Ne.symm ne),h i,h' i]
  subst z
  have xy : x = y := funext fun j => le_antisymm (h' j) (h j)
  exact xy.symm ▸ hy

lemma score_all (x : Row) : score (counts all) x = ∑ l, x l := by
  simp [score,counts,all]

lemma sum_missing (k : I) : ∑ l, missing k l = 2 := by
  fin_cases k <;> simp [missing,Fin.sum_univ_three] <;> norm_num

lemma triangle_equal (vb : Valid g B) (hg : 1/2 ≤ g) (ab : Nine triangle B)
    (ba : Covers B triangle all) : B = triangle := by
  apply vb.force hg
  rintro _ ⟨k,rfl⟩
  have ex : ∃ i j, Dist i j k := by
    fin_cases k
    · exact ⟨1,2,by constructor <;> decide⟩
    · exact ⟨0,2,by constructor <;> decide⟩
    · exact ⟨0,1,by constructor <;> decide⟩
  obtain ⟨i,j,d⟩ := ex
  obtain ⟨y,hy,h⟩ := ab i j (missing k) ⟨k,rfl⟩
  simp only [missing,if_neg d.ik,if_neg d.jk] at h
  obtain ⟨_,⟨l,rfl⟩,w⟩ := ba _ hy
  rw [score_all,score_all,sum_missing,d.sum] at w
  have hi := (vb.box _ hy i).2
  have hj := (vb.box _ hy j).2
  have hk := (vb.box _ hy k).1
  have eq : missing k = y := by
    funext t
    rcases d.split t with rfl|rfl|rfl <;>
      simp only [missing,if_neg d.ik,if_neg d.jk,if_true] <;> linarith
  exact eq.symm ▸ hy

theorem recover (va : Valid g A) (vb : Valid g B) (hg : 1/2 ≤ g)
    (ab : Nine A B) (ba : Nine B A) (eq : g = 1/2 → Same A B all) : A = B := by
  rcases dichotomy va hg with a|⟨h,rfl⟩
  · rcases dichotomy vb hg with b|⟨h,rfl⟩
    · exact Set.Subset.antisymm (incl va vb ab ba a b) (incl vb va ba ab b a)
    exact triangle_equal va hg ba (eq h).1
  exact (triangle_equal vb hg ab (eq h).2).symm

def white : Row := fun _ => 1

theorem triangle_valid : Valid (1/2) triangle := by
  constructor
  · rintro _ ⟨i,rfl⟩ j
    unfold missing
    split <;> norm_num
  rintro _ ⟨i,rfl⟩
  refine ⟨fun j => missing i j / 2,⟨?_,?_⟩,?_⟩
  · intro j
    unfold missing
    split <;> norm_num
  · simp only [div_eq_mul_inv,← sum_mul,sum_missing]; norm_num
  rintro _ ⟨j,rfl⟩ ne
  have h : i ≠ j := fun e => ne (congrArg missing e)
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | (simp [gain,missing,Fin.sum_univ_three])

theorem white_valid : Valid (1/2) {white} := by
  constructor
  · rintro _ rfl i
    exact ⟨zero_le_one,le_rfl⟩
  rintro _ rfl
  refine ⟨fun _ => 1/3,⟨by intro; norm_num, by norm_num⟩,?_⟩
  rintro _ rfl h
  exact (h rfl).elim

lemma triangle_ne : triangle ≠ {white} := by
  intro h
  have m : missing 0 ∈ triangle := ⟨0,rfl⟩
  rw [h] at m
  have f : missing 0 = white := m
  simpa [missing,white] using congrFun f 0

/-- Every word omitting any coordinate misses the distinction, at any length. -/
theorem triangle_same (h : p k = 0) : Same triangle {white} p := by
  constructor
  · rintro _ ⟨i,rfl⟩
    refine ⟨white,rfl,?_⟩
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simp only [missing,white]; split <;> norm_num
  rintro _ rfl
  refine ⟨missing k,⟨k,rfl⟩,?_⟩
  apply sum_le_sum
  intro j _
  by_cases e : j = k
  · simp [e,counts,h]
  simp [missing,white,e]

lemma point_mass (h : Leads g x y) : ∃ p, Mix p ∧ g ≤ gain p x y := by
  obtain ⟨i,hi⟩ := h
  refine ⟨fun j => if i = j then 1 else 0,⟨?_,by simp⟩,?_⟩
  · intro j; split <;> norm_num
  simp [gain,ite_mul]
  linarith

lemma pair_valid (h : Separated g 1 x y) : Valid g {x,y} := by
  constructor
  · rintro u hu
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl
    · exact h.boxX
    exact h.boxY
  intro u hu
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu
  rcases hu with rfl|rfl
  · obtain ⟨p,hp,m⟩ := point_mass h.left
    refine ⟨p,hp,?_⟩
    intro z hz ne
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rwa [hz.resolve_left ne.symm]
  obtain ⟨p,hp,m⟩ := point_mass h.right
  refine ⟨p,hp,?_⟩
  intro z hz ne
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  rwa [hz.resolve_right ne.symm]

lemma pair_cover (h : observe (counts p) x y ≤ observe (counts p) u v) :
    Covers {x,y} {u,v} p := by
  intro z hz
  have b : score (counts p) z ≤ observe (counts p) x y := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl
    · exact le_max_left _ _
    exact le_max_right _ _
  rcases le_max_iff.mp (b.trans h) with hu|hv
  · exact ⟨u,by simp,hu⟩
  exact ⟨v,by simp,hv⟩

variable {J : Type*} {P : J → Word}

/-- The same fixed panel must distinguish all finite nonempty admissible families. -/
def Recovers (g : ℝ) (P : J → Word) : Prop :=
  ∀ (A B : Set Row) (fa : A.Finite) (na : A.Nonempty) (fb : B.Finite) (nb : B.Nonempty),
    Valid g A → Valid g B → (∀ a, reading fa na (P a) = reading fb nb (P a)) → A = B

lemma pairs (ok : Recovers g P) : Identifies g 1 (fun a => counts (P a)) := by
  intro x y u v h h' data
  have eq := ok {x,y} {u,v} ((Set.finite_singleton y).insert x) ⟨x,by simp⟩
    ((Set.finite_singleton v).insert u) ⟨u,by simp⟩ (pair_valid h) (pair_valid h') fun a =>
    (same_iff _ _ _ _).mp ⟨pair_cover (data a).le,pair_cover (data a).ge⟩
  have a : x ∈ ({u,v} : Set Row) := eq ▸ (show x ∈ ({x,y} : Set Row) by simp)
  have b : y ∈ ({u,v} : Set Row) := eq ▸ (show y ∈ ({x,y} : Set Row) by simp)
  have c : u ∈ ({x,y} : Set Row) := eq.symm ▸ (show u ∈ ({u,v} : Set Row) by simp)
  have d : v ∈ ({x,y} : Set Row) := eq.symm ▸ (show v ∈ ({u,v} : Set Row) by simp)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at a b c d
  grind

variable [Fintype J]

theorem under_half (hg : 0 < g) (h : g < 1/2) (cap : ∀ a, ∑ l, P a l ≤ 3) :
    ¬ Recovers g P := by
  intro ok
  exact too_short (n := 2) hg (by linarith) (by norm_num; linarith) cap (pairs ok)

theorem panel_iff (hg : 1/2 ≤ g) (h : g < 1) (cap : ∀ a, ∑ l, P a l ≤ 3) :
    Recovers g P ↔ (∀ ij, ∃ a, Hits 1 ij (P a)) ∧ (g = 1/2 → ∃ a, P a = all) := by
  constructor
  · intro ok
    refine ⟨mandatory (n := 1) (by linarith : 0 < g) h (by simpa using h) cap (pairs ok),?_⟩
    rintro rfl
    by_contra! no
    apply triangle_ne
    apply ok triangle {white} (Set.finite_range missing) ⟨missing 0,0,rfl⟩
      (Set.finite_singleton white) ⟨white,rfl⟩ triangle_valid white_valid
    intro a
    have m := cap a
    rw [Fin.sum_univ_three] at m
    have ex : ∃ i, P a i = 0 := by
      by_contra! hi
      apply no a
      funext l
      unfold all
      have := hi 0
      have := hi 1
      have := hi 2
      fin_cases l <;> simp <;> omega
    obtain ⟨i,hi⟩ := ex
    exact (same_iff _ _ _ _).mp (triangle_same hi)
  rintro ⟨n,t⟩ A B fa na fb nb va vb equal
  have same (a) : Same A B (P a) := (same_iff fa na fb nb).mpr (equal a)
  apply recover va vb hg
  · intro i j x hx
    obtain ⟨a,ha⟩ := n (i,j)
    exact hit_nine ha (same a).1 hx
  · intro i j x hx
    obtain ⟨a,ha⟩ := n (i,j)
    exact hit_nine ha (same a).2 hx
  intro he
  obtain ⟨a,ha⟩ := t he
  rw [← ha]
  exact same a

def Robust (g : ℝ) (P : J → Word) (t : ℕ) : Prop :=
  ∀ D : Finset J, D.card ≤ t → Recovers g (fun a : {a : J // a ∉ D} => P a.val)

variable {t : ℕ}
def triples (P : J → Word) := univ.filter (fun a => P a = all)

theorem robust_iff (hg : 1/2 ≤ g) (h : g < 1) (cap : ∀ a, ∑ l, P a l ≤ 3) :
    Robust g P t ↔ (∀ ij, t < (copies P 1 ij).card) ∧ (g = 1/2 → t < (triples P).card) := by
  constructor
  · intro ok
    constructor
    · intro ij
      by_contra! le
      obtain ⟨a,ha⟩ := ((panel_iff hg h
        (P := fun a : {a : J // a ∉ copies P 1 ij} => P a.val)
        (fun a => cap a.val)).mp (ok _ le)).1 ij
      exact a.property (mem_filter.mpr ⟨mem_univ _,ha⟩)
    intro he
    by_contra! le
    obtain ⟨a,ha⟩ := ((panel_iff hg h
      (P := fun a : {a : J // a ∉ triples P} => P a.val)
      (fun a => cap a.val)).mp (ok _ le)).2 he
    exact a.property (mem_filter.mpr ⟨mem_univ _,ha⟩)
  rintro ⟨n,r⟩ D hD
  apply (panel_iff hg h (P := fun a : {a : J // a ∉ D} => P a.val) (fun a => cap a.val)).mpr
  constructor
  · intro ij
    obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card (hD.trans_lt (n ij))
    exact ⟨⟨a,ha'⟩,(mem_filter.mp ha).2⟩
  intro he
  obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card (hD.trans_lt (r he))
  exact ⟨⟨a,ha'⟩,(mem_filter.mp ha).2⟩

lemma no_hit_all (ij : I × I) : ¬ Hits 1 ij all := by
  rcases ij with ⟨i,j⟩
  by_cases e : i = j
  · subst j
    simp only [Hits,if_true]
    obtain ⟨k,hk⟩ := exists_ne i
    intro h
    simpa [all] using h.2 k hk
  simp only [Hits,if_neg e]
  intro he
  simpa [word,all,Ne.symm e] using congrFun he i

theorem count_lower (hg : 1/2 ≤ g) (h : g < 1) (cap : ∀ a, ∑ l, P a l ≤ 3)
    (ok : Robust g P t) : (if g = 1/2 then 10 else 9) * (t+1) ≤ Fintype.card J := by
  obtain ⟨n,r⟩ := (robust_iff hg h cap).mp ok
  have dis : (↑(univ : Finset (I × I)) : Set (I × I)).PairwiseDisjoint (copies P 1) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro t' ht hu
    exact hab (Hits.unique (by decide : 0 < 1) (mem_filter.mp ht).2 (mem_filter.mp hu).2)
  have nine : 9*(t+1) ≤ (univ.biUnion (copies P 1)).card := by
    rw [card_biUnion dis]
    have l : ∑ _a : I × I, (t+1) ≤ ∑ a, (copies P 1 a).card :=
      sum_le_sum fun a _ => n a
    simpa using l
  split
  · rename_i he
    have sep : Disjoint (univ.biUnion (copies P 1)) (triples P) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨ij,_,m⟩ := mem_biUnion.mp ha
      have hit := (mem_filter.mp m).2
      have heq : P a = all := (mem_filter.mp hb).2
      rw [heq] at hit
      exact no_hit_all ij hit
    have u := card_le_univ (univ.biUnion (copies P 1) ∪ triples P)
    rw [card_union_of_disjoint sep] at u
    have := r he
    omega
  exact nine.trans (card_le_univ _)

omit [Fintype J] in
lemma replicate (ok : Recovers g P) (t : ℕ) :
    Robust g (fun a : J × Fin (t+1) => P a.1) t := by
  intro D hD A B fa na fb nb va vb same
  apply ok A B fa na fb nb va vb
  intro a
  have large : t < (univ.image (fun u : Fin (t+1) => (a,u))).card := by
    rw [card_image_of_injective _ (show Function.Injective (fun u : Fin (t+1) => (a,u)) from
      fun _ _ eq => congrArg Prod.snd eq),card_univ,Fintype.card_fin]
    omega
  obtain ⟨p,hp,hp'⟩ := exists_mem_notMem_of_card_lt_card (hD.trans_lt large)
  obtain ⟨u,_,rfl⟩ := mem_image.mp hp
  exact same ⟨(a,u),hp'⟩

def base (a : I × I) : Word := word 2 a
def plus : Option (I × I) → Word
  | some a => base a
  | none => all

lemma hits_base (a : I × I) : Hits 1 a (base a) := by
  rcases a with ⟨i,j⟩
  by_cases h : i = j
  · subst j
    simp only [Hits,if_true,base]
    exact ⟨by simp [word],fun l hl => by simp [word,Ne.symm hl]⟩
  simp [Hits,h,base]

theorem count_upper (hg : 1/2 ≤ g) (h : g < 1) (t : ℕ) :
    ∃ (K : Type) (_ : Fintype K) (Q : K → Word), Robust g Q t ∧ (∀ a, ∑ l, Q a l = 3) ∧
      Fintype.card K = (if g = 1/2 then 10 else 9) * (t+1) := by
  by_cases e : g = 1/2
  · have cost (a) : ∑ l, plus a l = 3 := by
      cases a with
      | none => simp [plus,all]
      | some i => exact word_cost 2 i
    have recov : Recovers g plus :=
      (panel_iff hg h (fun a => (cost a).le)).mpr
        ⟨fun ij => ⟨some ij,hits_base _⟩,fun _ => ⟨none,rfl⟩⟩
    exact ⟨_,inferInstance,_,replicate recov t,fun a => cost a.1,by simp [e]⟩
  have cost (a) : ∑ l, base a l = 3 := word_cost 2 a
  have recov : Recovers g base :=
    (panel_iff hg h (fun a => (cost a).le)).mpr
      ⟨fun ij => ⟨ij,hits_base _⟩,fun he => (e he).elim⟩
  exact ⟨_,inferInstance,_,replicate recov t,fun a => cost a.1,by rw [if_neg e]; simp⟩

#print axioms same_iff
#print axioms recover
#print axioms triangle_valid
#print axioms white_valid
#print axioms triangle_same
#print axioms under_half
#print axioms panel_iff
#print axioms robust_iff
#print axioms count_lower
#print axioms count_upper
end Replication.Probe
