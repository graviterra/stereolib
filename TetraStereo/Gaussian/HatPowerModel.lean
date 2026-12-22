import TetraStereo.Gaussian.ScalarLift

/-!
# Graviterra — the product of arbitrarily many copies of a ranked model

For a nonempty index type A, evaluate every predicate at every component.
Diagonal pullback preserves rank, and lifting uses the same number of
independent readouts. The construction imposes no size bound on A.
-/

noncomputable section
namespace Graviterra.Hat.Power

open Function Set Cardinal ScalarWitness ScalarFibres
open scoped Cardinal

variable {V I J : Type} {κ : Cardinal.{0}} (A : Type)

def repeatSet (K : Set V) : Set (A → V) := {x | ∀ a, x a ∈ K}

def every (P : Set (I → V)) : Set (I → A → V) :=
  {v | ∀ a, (fun i => v i a) ∈ P}

def diag (K : Set (A → V)) : Set V := {x | (fun _ => x) ∈ K}

def diagonal (P : Set (I → A → V)) : Set (I → V) := {x | (fun i _ => x i) ∈ P}

variable [Nonempty A]

lemma diag_repeat (K : Set V) : diag A (repeatSet A K) = K := by
  ext x
  exact ⟨fun h => h (Classical.arbitrary A),fun h _ => h⟩

lemma diagonal_every (P : Set (I → V)) : diagonal A (every A P) = P := by
  ext x
  exact ⟨fun h => h (Classical.arbitrary A),fun h _ => h⟩

lemma repeat_mono (K L : Set V) : repeatSet A K ⊆ repeatSet A L ↔ K ⊆ L :=
  ⟨fun h _ hx => h (a := fun _ => _) (fun _ => hx) (Classical.arbitrary A),
    fun h _ hx a => h (hx a)⟩

omit [Nonempty A] in
lemma every_image (P : Set (I → V)) (f : J → I) :
    every A ((fun u => u ∘ f) '' P) = (fun u => u ∘ f) '' every A P := by
  ext v
  constructor
  · intro h
    choose x hx he using h
    exact ⟨fun i a => x a i,hx,funext fun j => funext fun a => congrFun (he a) j⟩
  rintro ⟨x,hx,rfl⟩ a
  exact ⟨_,hx a,rfl⟩

omit [Nonempty A] in
lemma every_left (P : Set (I ⊕ J → V)) : every A (left P) = left (every A P) :=
  every_image A P Sum.inl

omit [Nonempty A] in
lemma every_right (P : Set (I ⊕ J → V)) : every A (right P) = right (every A P) :=
  every_image A P Sum.inr

omit [Nonempty A] in
lemma every_box (K : J → Set V) : every A (box K) = box (fun j => repeatSet A (K j)) := by
  ext u
  exact ⟨fun h j a => h a j,fun h a j => h j a⟩

omit [Nonempty A] in
lemma plug_apply (u : I → A → V) (x : A → V) (a : A) :
    (fun i => plug u x i a) = plug (fun i => u i a) (x a) := by
  funext i
  cases i <;> rfl

variable [AddCommGroup V]

omit [Nonempty A] in
lemma every_vert (P : Set (Option I → V)) : repeatSet A (vert P) = vert (every A P) := by
  ext x
  unfold repeatSet vert every
  simp only [mem_setOf_eq,plug_apply]
  rfl

omit [Nonempty A] in
lemma every_kernel (P : Set (I ⊕ J → V)) : every A (kernel P) = kernel (every A P) := by
  ext u
  refine forall_congr' fun a => ?_
  have he : (fun i => Sum.elim (0 : I → A → V) u i a) =
      Sum.elim (0 : I → V) (fun j => u j a) := by
    funext i
    cases i <;> rfl
  exact (congrArg (· ∈ P) he.symm).to_iff

omit [Nonempty A] in
lemma every_probe (K : Set V) (P : J → Set (Option I → V)) :
    every A (probe K P) = probe (repeatSet A K) (fun j => every A (P j)) := by
  ext z
  unfold every probe repeatSet
  simp only [mem_setOf_eq,plug_apply,Pi.add_apply]
  exact ⟨fun h j => ⟨fun a => (h a j).1,fun a => (h a j).2⟩,
    fun h a j => ⟨(h j).1 a,(h j).2 a⟩⟩

variable (G : Geometry V κ)

def unary (K : Set (A → V)) : Prop := ∃ L, G.unary L ∧ repeatSet A L = K
def label (P : Set (I → A → V)) : Prop := ∃ Q, G.label Q ∧ every A Q = P

omit [Nonempty A] in
lemma unary_infs (D : Set (Set (A → V))) (h : ∀ K ∈ D, unary A G K) :
    unary A G (⋂₀ D) := by
  choose L hl he using fun K : D => h K.val K.property
  refine ⟨⋂₀ range L,G.infs _ ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hl i
  ext x
  constructor
  · intro hx
    apply mem_sInter.mpr
    intro K hK
    let i : D := ⟨K,hK⟩
    change x ∈ i.val
    rw [← he i]
    exact fun a => mem_sInter.mp (hx a) _ (mem_range_self i)
  intro hx a
  apply mem_sInter.mpr
  rintro _ ⟨i,rfl⟩
  have hv : x ∈ repeatSet A (L i) := by rw [he]; exact mem_sInter.mp hx _ i.property
  exact hv a

def geometry : Geometry (A → V) κ where
  unary := unary A G
  label := label A G
  r K := G.r (diag A K)
  d P := G.d (diagonal A P)
  strict := by
    rintro _ _ ⟨K,hk,rfl⟩ ⟨L,hl,rfl⟩ h ne
    rw [diag_repeat,diag_repeat]
    exact G.strict hk hl ((repeat_mono _ _ _).mp h) (fun e => ne (congrArg (repeatSet A) e))
  meet := by
    rintro _ _ ⟨K,hk,rfl⟩ ⟨L,hl,rfl⟩
    refine ⟨_,G.meet hk hl,?_⟩
    ext x
    exact ⟨fun h => ⟨fun a => (h a).1,fun a => (h a).2⟩,fun h a => ⟨h.1 a,h.2 a⟩⟩
  infs := unary_infs A G
  full := ⟨_,G.full,eq_univ_of_forall fun _ _ => trivial⟩
  vertical := by
    rintro _ _ _ ⟨P,hp,rfl⟩
    exact ⟨_,G.vertical hp,every_vert _ _⟩
  probe_ok := by
    rintro I J _ _ _ Q ⟨K,hk,rfl⟩ hq
    choose P hp he using hq
    exact ⟨_,G.probe_ok hk hp,(every_probe A K P).trans (by
      rw [show (fun j => every A (P j)) = Q from funext he])⟩
  projection := by
    rintro _ _ _ _ _ ⟨P,hp,rfl⟩
    exact ⟨_,G.projection hp,every_right _ _⟩
  product := by
    intro J _ X hx
    choose K hk he using hx
    rw [← show (fun j => repeatSet A (K j)) = X from funext he,← every_box,diagonal_every]
    simp only [diag_repeat]
    exact G.product K hk
  nullity := by
    rintro _ _ _ _ _ ⟨P,hp,rfl⟩
    rw [← every_left,← every_kernel,diagonal_every,diagonal_every,diagonal_every]
    exact G.nullity hp
  mass := by
    rintro _ _ _ _ _ ⟨P,hp,rfl⟩
    rw [← every_left,diagonal_every]
    exact G.mass hp
  contract := by
    rintro _ _ _ _ _ ⟨P,hp,rfl⟩
    rw [← every_right,diagonal_every,diagonal_every]
    exact G.contract hp
  rich := by
    rintro _ ⟨K,hk,rfl⟩
    obtain ⟨v,hv,hr⟩ := G.rich hk
    refine ⟨fun i _ => v i,fun i _ => hv i,?_⟩
    rintro J _ f hf _ ⟨P,hp,rfl⟩ hx u hu a
    exact hr f hf hp (hx a) (fun j => hu j a)

variable {D : Language}

omit [Nonempty A] in
theorem compact_power {U : Type} {sub : U → Set V} (h : CosetCompact sub) :
    CosetCompact (fun L => repeatSet A (sub L)) := by
  classical
  intro B _ F hn hc hd
  choose L hl using hc
  let proj (a : A) := fun v : A → V => v a
  have hp (a : A) (i) (x : A → V) (hx : x ∈ F i) (b : V) :
      b ∈ proj a '' F i ↔ b - x a ∈ sub (L i) := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (hl i x hx v).mp hv a
    intro hb
    refine ⟨Function.update x a b,(hl i x hx _).mpr ?_,Function.update_self ..⟩
    intro j
    by_cases he : j = a
    · subst j
      simpa [Pi.sub_apply] using hb
    rw [Pi.sub_apply,Function.update_of_ne he]
    exact (hl i x hx x).mp hx j
  have directed (a : A) (i j : B) :
      ∃ k, proj a '' F k ⊆ (proj a '' F i) ∩ (proj a '' F j) := by
    obtain ⟨k,hk⟩ := hd i j
    refine ⟨k,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨v,(hk hv).1,rfl⟩,⟨v,(hk hv).2,rfl⟩⟩
  choose x hx using fun a => h (fun i => proj a '' F i) (fun i => (hn i).image _)
    (fun i => ⟨L i,by rintro _ ⟨v,hv,rfl⟩; exact hp a i v hv⟩) (directed a)
  refine ⟨x,?_⟩
  intro i
  obtain ⟨v,hv⟩ := hn i
  exact (hl i v hv _).mpr fun a => (hp a i v hv _).mp (hx a i)

def model (M : Model D V κ) : Model D (A → V) κ where
  G := geometry A M.G
  sub L := repeatSet A (M.sub L)
  ev P := every A (M.ev P)
  ordered L K := (M.ordered L K).trans (repeat_mono _ _ _).symm
  meets B v := by
    exact ⟨fun h i hi a => (M.meets B _).mp (h a) i hi,
      fun h a => (M.meets B _).mpr fun i hi => h i hi a⟩
  unary L := ⟨_,M.unary L,rfl⟩
  label P := ⟨_,M.label P,rfl⟩
  zero P := fun _ => M.zero P
  add P _ _ hx hy := fun a => M.add P (hx a) (hy a)
  diff P _ _ hx hy := fun a => M.diff P (hx a) (hy a)
  direction P := (congrArg (repeatSet A) (M.direction P)).trans (every_vert A _)
  full := by intro I _; rw [M.full]; exact eq_univ_of_forall fun _ _ => trivial
  both P Q := by
    rw [M.both]
    ext x
    exact ⟨fun h => ⟨fun a => (h a).1,fun a => (h a).2⟩,fun h a => ⟨h.1 a,h.2 a⟩⟩
  pull f P u := forall_congr' fun a => M.pull f P (fun i => u i a)
  drop P u := by
    constructor
    · intro h
      choose x hx using fun a => (M.drop P _).mp (h a)
      refine ⟨x,?_⟩
      intro a
      rw [plug_apply]
      exact hx a
    rintro ⟨v,hv⟩ a
    apply (M.drop P _).mpr
    have h := hv a
    rw [plug_apply] at h
    exact ⟨_,h⟩
  compact := compact_power A M.compact

variable {K : Type} [Field K] [Module K V] {M N : Model D V κ}

theorem linear (L : ScalarLift.LinearLanguage M N K) :
    ScalarLift.LinearLanguage M (model A N) K where
  scalar k := by
    obtain ⟨P,hp,hq⟩ := L.scalar k
    refine ⟨P,hp,?_⟩
    intro u
    rw [funext_iff]
    exact forall_congr' fun a => hq (fun i => u i a)
  sum := by
    obtain ⟨P,hp,hq⟩ := L.sum
    refine ⟨P,hp,?_⟩
    intro u
    rw [funext_iff]
    exact forall_congr' fun a => hq (fun i => u i a)

theorem lift (L : ScalarLift.LinearLanguage M N K) (hκ : ℵ₀ < κ)
    (size : #(V ⊕ (A → V)) ≤ κ) :
    ∃ g : V ≃ₗ[K] (A → V), ∀ {I : Type} [Fintype I] (P : D.Pred I) (u : I → V),
      u ∈ M.ev P ↔ ∀ a, (fun i => g (u i) a) ∈ N.ev P := by
  obtain ⟨g,hg,_⟩ := ScalarLift.lift _ _ K (linear A L) hκ size
    (fun _ : Empty => id) (fun _ => id) (fun i => i.elim)
  exact ⟨g,hg⟩

#print axioms geometry
#print axioms compact_power
#print axioms model
#print axioms lift

end Graviterra.Hat.Power
