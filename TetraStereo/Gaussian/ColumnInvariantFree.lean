import TetraStereo.Gaussian.ScalarArithmetic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Field.Subfield.Basic

/-!
# Graviterra — free coordinates for invariant labels

The unary dichotomy is an explicit hypothesis on a piece of the diagram.
It is used only on one-coordinate images of kernels of projections.
A maximal surjective coordinate projection is then injective as well.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function Set ScalarTerms ScalarTable ScalarWitness
variable {V I J E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S} {P : Set (I → V)}

def Invariant (D : Old V) (P : Set (I → V)) : Prop :=
  ∀ T : V →+ V, D.has (ScalarTerms.graph T) → ∀ v ∈ P, T ∘ v ∈ P

def Simple (D : Old V) : Prop :=
  ∀ P : Set (Unit → V), D.has P → Invariant D P → P = {0} ∨ P = univ

def Center (D : Old V) (f : E →+* AddMonoid.End V) (B : Subfield E) : Prop :=
  ∀ T : V →+ V, D.has (ScalarTerms.graph T) →
    (∀ U : V →+ V, D.has (ScalarTerms.graph U) → Function.Commute T U) →
    ∃ a : B, T = f a.val

def Onto (P : Set (I → V)) (s : Finset I) : Prop :=
  ∀ y : s → V, ∃ x ∈ P, select (Subtype.val : s → I) x = y

structure Free (P : Set (I → V)) (s : Finset I) : Prop where
  onto : Onto P s
  det : ∀ x ∈ P, select (Subtype.val : s → I) x = 0 → x = 0

def Extends (P : Set (I → V)) : Prop :=
  ∀ (s : Finset I) (i : I) (x : I → V), x ∈ P → select (Subtype.val : s → I) x = 0 →
    x i ≠ 0 → ∀ v : V, ∃ y ∈ P, select (Subtype.val : s → I) y = 0 ∧ y i = v

theorem Invariant.image (h : Invariant D P) (p : J → I) :
    Invariant D (select p '' P) := by
  rintro T ht _ ⟨x,hx,rfl⟩
  exact ⟨T ∘ x,h _ ht x hx,rfl⟩

theorem Invariant.kernel (h : Invariant D P) (p : J → I) :
    Invariant D (part (select p) P) := by
  intro T ht x hx
  refine ⟨h _ ht x hx.1,funext fun j => ?_⟩
  exact (congrArg T (congrFun hx.2 j)).trans T.map_zero

theorem select_old [Fintype I] [Fintype J] (hp : D.has P) (p : J → I) :
    D.has (select p '' P) := by
  have h := D.project (I := J) (J := I) (D.cap (D.pull Sum.inr hp)
    (D.pull Sum.swap (select_has D p)))
  convert h using 1
  ext u
  change (∃ v ∈ P, select p v = u) ↔ ∃ v ∈ P, u = select p v
  simp only [eq_comm]

theorem kernel_old [Fintype I] [Fintype J] (hp : D.has P) (p : J → I) :
    D.has (part (select p) P) := by
  let s : I ⊕ J → Option I := Sum.elim some (fun _ => none)
  have h := D.cap hp (D.sub s (select_has D p))
  convert h using 1
  ext u
  change u ∈ P ∧ select p u = 0 ↔ u ∈ P ∧ 0 = select p u
  rw [eq_comm (a := select p u)]

theorem Invariant.extends_coords [Fintype I] (h : Invariant D P) (hp : D.has P)
    (hs : Simple D) : Extends P := by
  intro s i x hx hz ne v
  let p := (Subtype.val : s → I)
  let q := fun _ : Unit => i
  have d := hs _ (select_old (kernel_old hp p) q) ((h.kernel p).image q)
  rcases d with d|d
  · have mem : select q x ∈ select q '' part (select p) P := ⟨x,⟨hx,hz⟩,rfl⟩
    rw [d,mem_singleton_iff] at mem
    exact (ne (congrFun mem ())).elim
  · have mem : (fun _ : Unit => v) ∈ select q '' part (select p) P := d.symm ▸ mem_univ _
    obtain ⟨y,hy,e⟩ := mem
    exact ⟨y,hy.1,hy.2,congrFun e ()⟩

theorem free_of_extends [Fintype I] (hp : H.alg.has P) (h : Extends P) :
    ∃ s, Free P s := by
  classical
  let choices := Finset.univ.filter (Onto P)
  have nonempty : choices.Nonempty := by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact fun _ => ⟨0,H.zero hp,funext fun i => (Finset.notMem_empty _ i.property).elim⟩
  obtain ⟨s,hs,maximal⟩ := Finset.exists_max_image choices Finset.card nonempty
  have sur : Onto P s := (Finset.mem_filter.mp hs).2
  refine ⟨s,sur,?_⟩
  intro x hx hz
  funext i
  by_contra ne
  have out : i ∉ s := fun hi => ne (congrFun hz ⟨i,hi⟩)
  have big : Onto P (insert i s) := by
    intro y
    obtain ⟨z,zp,ze⟩ := sur (fun j => y ⟨j.val,Finset.mem_insert_of_mem j.property⟩)
    obtain ⟨w,wp,we,wi⟩ := h s i x hx hz ne (z i - y ⟨i,Finset.mem_insert_self ..⟩)
    refine ⟨z-w,H.diff hp zp wp,?_⟩
    funext j
    change z j.val - w j.val = y j
    rcases j with ⟨j,hj⟩
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · exact (congrArg (z _ - ·) wi).trans (sub_sub_cancel _ _)
    change z j - w j = _
    have a : w j = 0 := congrFun we ⟨j,hj'⟩
    rw [a,sub_zero]
    exact congrFun ze ⟨j,hj'⟩
  have le := maximal _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,big⟩)
  rw [Finset.card_insert_of_notMem out] at le
  exact Nat.not_succ_le_self _ le

theorem Invariant.free [Fintype I] (h : Invariant D P) (hd : InAmbient H D)
    (hp : D.has P) (hs : Simple D) : ∃ s, Free P s :=
  free_of_extends (hd hp) (h.extends_coords hp hs)

#print axioms Invariant.image
#print axioms Invariant.kernel
#print axioms select_old
#print axioms kernel_old
#print axioms Invariant.extends_coords
#print axioms free_of_extends
#print axioms Invariant.free

end Graviterra.ColumnInvariant
end
