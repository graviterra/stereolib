import TetraStereo.Gaussian.ScalarMatrices
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Order.Zorn

/-!
# Graviterra — simultaneous lifting of an arbitrary algebraic field extension

The codomain A may be noncommutative. We ask for a family of commuting
matrix systems, one index per element of the proposed extension L. The
systems at distinct indices commute with each other and with the initial
coefficient action. A partial lift need only commute with the systems at
indices outside its domain. A maximal such lift is therefore total.
-/

noncomputable section
namespace Graviterra.ScalarAlgebraic

open Set IntermediateField ScalarMatrices
open scoped IntermediateField

variable {K L A : Type*} [Field K] [Field L] [Algebra K L] [Ring A]
  {f : K →+* A} {P : Subring A}

/-- At a fixed index, systems of *different* sizes need not commute. -/
structure Supply (f : K →+* A) (P : Subring A) (L : Type*) where
  base : ∀ x, f x ∈ P
  matrices : L → ∀ (n : ℕ), 0 < n → System f (Fin n)
  inside : ∀ x n h i j, (matrices x n h).e i j ∈ P
  commute : ∀ x y, x ≠ y → ∀ n h i j m k u v,
    (matrices x n h).e i j * (matrices y m k).e u v =
      (matrices y m k).e u v * (matrices x n h).e i j

variable (S : Supply f P L)

def ready (x : L) (a : A) :=
  ∀ n h i j, a * (S.matrices x n h).e i j = (S.matrices x n h).e i j * a

structure Good (G : Set (L × A)) : Prop where
  old : ∀ x, (algebraMap K L x, f x) ∈ G
  unique : ∀ {x a b}, (x,a) ∈ G → (x,b) ∈ G → a = b
  add : ∀ {x a y b}, (x,a) ∈ G → (y,b) ∈ G → (x+y,a+b) ∈ G
  mul : ∀ {x a y b}, (x,a) ∈ G → (y,b) ∈ G → (x*y,a*b) ∈ G
  inv : ∀ {x a}, (x,a) ∈ G → ∃ b, (x⁻¹,b) ∈ G
  inP : ∀ {x a}, (x,a) ∈ G → a ∈ P
  spare : ∀ {x a}, (x,a) ∈ G → ∀ y, (¬∃ b, (y,b) ∈ G) → ready S y a

def pairs {T : Type*} [Field T] (i : T →+* L) (g : T →+* A) :=
  Set.range fun x => (i x,g x)

theorem of_pairs {T : Type*} [Field T] (i : T →+* L) (g : T →+* A)
    (old : ∀ x, (algebraMap K L x, f x) ∈ pairs i g)
    (inP : ∀ x, g x ∈ P)
    (comm : ∀ y, (¬∃ b, (y,b) ∈ pairs i g) → ∀ x, ready S y (g x)) :
    Good S (pairs i g) where
  old := old
  unique := by
    rintro x a b ⟨u,hu⟩ ⟨v,hv⟩
    obtain ⟨hx,ha⟩ := Prod.mk.inj hu
    obtain ⟨hy,hb⟩ := Prod.mk.inj hv
    exact ha.symm.trans ((congrArg g (i.injective (hx.trans hy.symm))).trans hb)
  add := by
    rintro x a y b ⟨u,hu⟩ ⟨v,hv⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv
    exact ⟨u+v, Prod.ext (map_add i u v) (map_add g u v)⟩
  mul := by
    rintro x a y b ⟨u,hu⟩ ⟨v,hv⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv
    exact ⟨u*v, Prod.ext (map_mul i u v) (map_mul g u v)⟩
  inv := by
    rintro x a ⟨u,hu⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
    exact ⟨g (u⁻¹), u⁻¹, Prod.ext (map_inv₀ i u) rfl⟩
  inP := by
    rintro x a ⟨u,hu⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
    exact inP u
  spare := by
    rintro x a ⟨u,hu⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
    intro y hy
    exact comm y hy u

theorem chain {c : Set (Set (L × A))} (hc : ∀ G ∈ c, Good S G)
    (h : IsChain (· ⊆ ·) c) (hne : c.Nonempty) : Good S (⋃₀ c) := by
  have joint {p q : L × A} (hp : p ∈ ⋃₀ c) (hq : q ∈ ⋃₀ c) :
      ∃ G ∈ c, p ∈ G ∧ q ∈ G := by
    obtain ⟨G,hG,hp⟩ := Set.mem_sUnion.mp hp
    obtain ⟨H,hH,hq⟩ := Set.mem_sUnion.mp hq
    obtain ⟨M,hM,hg,hh⟩ := h.directedOn G hG H hH
    exact ⟨M,hM,hg hp,hh hq⟩
  constructor
  · intro x
    obtain ⟨G,hG⟩ := hne
    exact mem_sUnion.mpr ⟨G,hG,(hc G hG).old x⟩
  · intro x a b ha hb
    obtain ⟨G,hG,ha,hb⟩ := joint ha hb
    exact (hc G hG).unique ha hb
  · intro x a y b ha hb
    obtain ⟨G,hG,ha,hb⟩ := joint ha hb
    exact mem_sUnion.mpr ⟨G,hG,(hc G hG).add ha hb⟩
  · intro x a y b ha hb
    obtain ⟨G,hG,ha,hb⟩ := joint ha hb
    exact mem_sUnion.mpr ⟨G,hG,(hc G hG).mul ha hb⟩
  · intro x a ha
    obtain ⟨G,hG,ha⟩ := mem_sUnion.mp ha
    obtain ⟨b,hb⟩ := (hc G hG).inv ha
    exact ⟨b,mem_sUnion.mpr ⟨G,hG,hb⟩⟩
  · intro x a ha
    obtain ⟨G,hG,ha⟩ := mem_sUnion.mp ha
    exact (hc G hG).inP ha
  · intro x a ha y hy
    obtain ⟨G,hG,ha⟩ := mem_sUnion.mp ha
    apply (hc G hG).spare ha y
    rintro ⟨b,hb⟩
    exact hy ⟨b,mem_sUnion.mpr ⟨G,hG,hb⟩⟩

variable {S} {G : Set (L × A)} (H : Good S G)

theorem Good.zero (H : Good S G) : ((0:L),(0:A)) ∈ G := by
  simpa using H.old 0

theorem Good.one (H : Good S G) : ((1:L),(1:A)) ∈ G := by
  simpa using H.old 1

def dom (H : Good S G) : IntermediateField K L where
  carrier := {x | ∃ a, (x,a) ∈ G}
  algebraMap_mem' x := ⟨_,H.old x⟩
  zero_mem' := ⟨_,H.zero⟩
  one_mem' := ⟨_,H.one⟩
  add_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨_, H.add ha hb⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨_, H.mul ha hb⟩
  inv_mem' := by
    rintro x ⟨a,ha⟩
    exact H.inv ha

def value (H : Good S G) (x : dom H) : A :=
  Classical.choose (show ∃ a, (x.val,a) ∈ G from x.property)

theorem value_mem (x : dom H) : (x.val,value H x) ∈ G :=
  Classical.choose_spec (show ∃ a, (x.val,a) ∈ G from x.property)

def action (H : Good S G) : dom H →+* A where
  toFun := value H
  map_zero' := H.unique (value_mem H 0) H.zero
  map_one' := H.unique (value_mem H 1) H.one
  map_add' x y := H.unique (value_mem H _) (H.add (value_mem H x) (value_mem H y))
  map_mul' x y := H.unique (value_mem H _) (H.mul (value_mem H x) (value_mem H y))

theorem action_mem (x : dom H) : (x.val,action H x) ∈ G := value_mem H x

def nextSystem (x : L) (hx : x ∉ dom H) (n : ℕ) (hn : 0 < n) :
    System (action H) (Fin n) where
  e := (S.matrices x n hn).e
  prod := (S.matrices x n hn).prod
  unit := (S.matrices x n hn).unit
  central y i j := (H.spare (action_mem H y) x hx n hn i j).symm


/-- Adjoin one missing element, consuming only its own system of units. -/
theorem step (x : L) (hx : x ∉ dom H) (halg : IsIntegral K x) :
    ∃ G' : Set (L × A), Good S G' ∧ G ⊆ G' ∧ ∃ b, (x,b) ∈ G' := by
  let D := dom H
  let U := D⟮x⟯
  letI : FiniteDimensional D U := adjoin.finiteDimensional
    (show IsIntegral D x from halg.tower_top)
  let n := Module.finrank D U
  have hn : 0 < n := Module.finrank_pos
  let M := nextSystem H x hx n hn
  let b := Module.finBasis D U
  let g : U →+* A := extend (action H) M b
  let i : U →+* L := algebraMap U L
  have sub : G ⊆ pairs i g := by
    rintro ⟨y,a⟩ hya
    let w : D := ⟨y,a,hya⟩
    refine ⟨algebraMap D U w, Prod.ext rfl ?_⟩
    exact (extends_base (action H) M b w).trans (H.unique (action_mem H w) hya)
  have has : ∃ a, (x,a) ∈ pairs i g := by
    let w : U := ⟨x, mem_adjoin_simple_self D x⟩
    exact ⟨g w,w,rfl⟩
  refine ⟨pairs i g, of_pairs S i g (fun k => sub (H.old k)) ?_ ?_, sub, has⟩
  · exact inside (action H) M b P (fun y => H.inP (action_mem H y))
      (S.inside x n hn)
  · intro y hy u m hm j l
    have diff : x ≠ y := by
      rintro rfl
      exact hy has
    have ny : ¬∃ a, (y,a) ∈ G := by
      rintro ⟨a,ha⟩
      exact hy ⟨a, sub ha⟩
    exact unused (action H) M b _ (fun w => H.spare (action_mem H w) y ny m hm j l)
      (fun i' j' => S.commute x y diff n hn i' j' m hm j l) u

/-- A single representation continuing the given coefficient operation
and preserving membership in the chosen subring, with no countability
assumption on the algebraic extension. -/
theorem lift [Nontrivial A] (S : Supply f P L) (algebraic : ∀ x : L, IsIntegral K x) :
    ∃ g : L →+* A, Function.Injective g ∧
      (∀ k, g (algebraMap K L k) = f k) ∧ (∀ x, g x ∈ P) := by
  have start : Good S (pairs (algebraMap K L) f) :=
    of_pairs S (algebraMap K L) f (fun x => ⟨x,rfl⟩) S.base
      (fun y _ x n hn i j => ((S.matrices y n hn).central x i j).symm)
  have upper : ∀ c ⊆ {G : Set (L × A) | Good S G}, IsChain (· ⊆ ·) c →
      c.Nonempty → ∃ B ∈ {G | Good S G}, ∀ M ∈ c, M ⊆ B :=
    fun c hc hh he => ⟨⋃₀ c, chain S hc hh he,
      fun M hM _ ha => mem_sUnion.mpr ⟨M,hM,ha⟩⟩
  obtain ⟨G,_,hmax⟩ := zorn_subset_nonempty _ upper _ start
  have H : Good S G := hmax.1
  have total (x : L) : x ∈ dom H := by
    by_contra hx
    obtain ⟨B,hB,hsub,b,hb⟩ := step H x hx (algebraic x)
    exact hx ⟨b,hmax.2 hB hsub hb⟩
  let g : L →+* A :=
    { toFun := fun x => action H ⟨x,total x⟩
      map_zero' := map_zero (action H)
      map_one' := map_one (action H)
      map_add' := fun x y => map_add (action H) ⟨x,total x⟩ ⟨y,total y⟩
      map_mul' := fun x y => map_mul (action H) ⟨x,total x⟩ ⟨y,total y⟩ }
  have mem (x : L) : (x,g x) ∈ G := action_mem H ⟨x,total x⟩
  exact ⟨g,g.injective, fun k => H.unique (mem _) (H.old k), fun x => H.inP (mem x)⟩

#print axioms chain
#print axioms step
#print axioms lift

end Graviterra.ScalarAlgebraic
end
