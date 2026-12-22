import TetraStereo.Gaussian.ScalarExchange

/-!
# Graviterra — doubling a ranked geometry without changing rank

Each predicate is tested on each component separately. Diagonal pullback
recovers the original predicate exactly, so it defines the transported
rank and transports the independent readouts even for arbitrary families.
-/

noncomputable section
namespace Graviterra.Hat.Double

open Function Set Cardinal ScalarWitness ScalarExchange
open scoped Cardinal

variable {V I J : Type} {κ : Cardinal.{0}}

def square (K : Set V) : Set (V × V) := {x | x.1 ∈ K ∧ x.2 ∈ K}

def both (P : Set (I → V)) : Set (I → V × V) := {v | onBoth P v}

def diag (K : Set (V × V)) : Set V := {x | (x,x) ∈ K}

def diagonal (P : Set (I → V × V)) : Set (I → V) :=
  {u | (fun i => (u i,u i)) ∈ P}

lemma diag_square (K : Set V) : diag (square K) = K := by
  ext x
  exact and_self_iff

lemma diagonal_both (P : Set (I → V)) : diagonal (both P) = P := by
  ext u
  exact and_self_iff

lemma square_mono (K L : Set V) : square K ⊆ square L ↔ K ⊆ L :=
  ⟨fun h x hx => (show (x,x) ∈ square L from h ⟨hx,hx⟩).1,
   fun h _ hx => ⟨h hx.1,h hx.2⟩⟩

lemma square_inter (K L : Set V) : square (K ∩ L) = square K ∩ square L := by
  ext x
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,fun h =>
    ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩

lemma both_inter (P Q : Set (I → V)) : both (P ∩ Q) = both P ∩ both Q := by
  ext x
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩,fun h =>
    ⟨⟨h.1.1,h.2.1⟩,⟨h.1.2,h.2.2⟩⟩⟩

lemma both_full : both (Set.univ : Set (I → V)) = Set.univ :=
  eq_univ_of_forall fun _ => ⟨trivial,trivial⟩

lemma both_box (K : J → Set V) : both (box K) = box (fun j => square (K j)) := by
  ext u
  exact ⟨fun h j => ⟨h.1 j,h.2 j⟩,fun h => ⟨fun j => (h j).1,fun j => (h j).2⟩⟩

lemma both_image (P : Set (I → V)) (f : J → I) :
    both ((fun u => u ∘ f) '' P) = (fun u => u ∘ f) '' both P := by
  ext v
  constructor
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    exact ⟨fun i => (x i,y i),⟨hx,hy⟩,funext fun j => Prod.ext (congrFun ex j) (congrFun ey j)⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨⟨_,hx.1,rfl⟩,⟨_,hx.2,rfl⟩⟩

lemma both_left (P : Set (I ⊕ J → V)) : both (left P) = left (both P) :=
  both_image P Sum.inl

lemma both_right (P : Set (I ⊕ J → V)) : both (right P) = right (both P) :=
  both_image P Sum.inr

lemma plug_apply (f : V × V → V) (u : I → V × V) (x : V × V) :
    f ∘ plug u x = plug (f ∘ u) (f x) := by
  ext i
  cases i <;> rfl

variable [AddCommGroup V]

lemma both_vert (P : Set (Option I → V)) : square (vert P) = vert (both P) := by
  ext x
  change plug 0 x.1 ∈ P ∧ plug 0 x.2 ∈ P ↔
    Prod.fst ∘ plug 0 x ∈ P ∧ Prod.snd ∘ plug 0 x ∈ P
  rw [plug_apply,plug_apply]
  rfl

lemma both_kernel (P : Set (I ⊕ J → V)) : both (kernel P) = kernel (both P) := by
  ext u
  have e (f : V × V → V) (hf : f 0 = 0) :
      f ∘ Sum.elim (0 : I → V × V) u = Sum.elim (0 : I → V) (f ∘ u) := by
    ext i
    cases i
    · exact hf
    rfl
  unfold kernel both onBoth
  simp only [mem_setOf_eq,e Prod.fst rfl,e Prod.snd rfl]

lemma both_probe (K : Set V) (P : J → Set (Option I → V)) :
    both (probe K P) = probe (square K) (fun j => both (P j)) := by
  ext z
  unfold both probe onBoth square
  simp only [mem_setOf_eq,plug_apply,comp_apply,Prod.fst_add,Prod.snd_add]
  exact ⟨fun h j => ⟨⟨(h.1 j).1,(h.2 j).1⟩,⟨(h.1 j).2,(h.2 j).2⟩⟩,
    fun h => ⟨fun j => ⟨(h j).1.1,(h j).2.1⟩,fun j => ⟨(h j).1.2,(h j).2.2⟩⟩⟩

variable (G : Geometry V κ)

def unary (K : Set (V × V)) : Prop := ∃ L, G.unary L ∧ square L = K
def label (P : Set (I → V × V)) : Prop := ∃ Q, G.label Q ∧ both Q = P

lemma unary_infs (A : Set (Set (V × V))) (h : ∀ K ∈ A, unary G K) : unary G (⋂₀ A) := by
  choose L hl he using fun K : A => h K.val K.property
  refine ⟨⋂₀ range L,G.infs _ ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact hl i
  ext x
  constructor
  · intro hx
    apply mem_sInter.mpr
    intro K hK
    let i : A := ⟨K,hK⟩
    change x ∈ i.val
    rw [← he i]
    exact ⟨mem_sInter.mp hx.1 _ (mem_range_self i),mem_sInter.mp hx.2 _ (mem_range_self i)⟩
  intro hx
  have hv (i : A) : x ∈ square (L i) := by rw [he]; exact mem_sInter.mp hx _ i.property
  constructor
  · apply mem_sInter.mpr
    rintro _ ⟨i,rfl⟩
    exact (hv i).1
  apply mem_sInter.mpr
  rintro _ ⟨i,rfl⟩
  exact (hv i).2

def geometry : Geometry (V × V) κ where
  unary := unary G
  label := label G
  r K := G.r (diag K)
  d P := G.d (diagonal P)
  strict := by
    rintro _ _ ⟨K,hk,rfl⟩ ⟨L,hl,rfl⟩ h ne
    rw [diag_square,diag_square]
    exact G.strict hk hl ((square_mono _ _).mp h) (fun e => ne (congrArg square e))
  meet := by
    rintro _ _ ⟨K,hk,rfl⟩ ⟨L,hl,rfl⟩
    exact ⟨_,G.meet hk hl,square_inter _ _⟩
  infs := unary_infs G
  full := ⟨_,G.full,both_full⟩
  vertical := by
    rintro _ _ _ ⟨P,hp,rfl⟩
    exact ⟨_,G.vertical hp,both_vert _⟩
  probe_ok := by
    rintro I J _ _ _ Q ⟨K,hk,rfl⟩ hq
    choose P hp he using hq
    exact ⟨_,G.probe_ok hk hp,(both_probe K P).trans (by rw [show (fun j => both (P j)) = Q
      from funext he])⟩
  projection := by
    rintro _ _ _ _ _ ⟨P,hp,rfl⟩
    exact ⟨_,G.projection hp,both_right _⟩
  product := by
    intro J _ X hx
    choose K hk he using hx
    rw [← show (fun j => square (K j)) = X from funext he,← both_box,diagonal_both]
    simp only [diag_square]
    exact G.product K hk
  nullity := by
    rintro _ _ _ _ _ ⟨P,hp,rfl⟩
    rw [← both_left,← both_kernel,diagonal_both,diagonal_both,diagonal_both]
    exact G.nullity hp
  mass := by
    rintro _ _ _ _ _ ⟨P,hp,rfl⟩
    rw [← both_left,diagonal_both]
    exact G.mass hp
  contract := by
    rintro _ _ _ _ _ ⟨P,hp,rfl⟩
    rw [← both_right,diagonal_both,diagonal_both]
    exact G.contract hp
  rich := by
    rintro _ ⟨K,hk,rfl⟩
    obtain ⟨v,hv,hr⟩ := G.rich hk
    refine ⟨fun i => (v i,v i),fun i => ⟨hv i,hv i⟩,?_⟩
    rintro J _ f hf _ ⟨P,hp,rfl⟩ hx u hu
    have hall := hr f hf hp hx.1
    exact ⟨hall (fun j => (hu j).1),hall (fun j => (hu j).2)⟩

#print axioms both_probe
#print axioms unary_infs
#print axioms geometry

end Graviterra.Hat.Double
