import TetraStereo.Gaussian.ColumnInvariantFree

/-!
# Graviterra — the entries of an invariant label are old central maps

Use the inverse to a free coordinate projection. Restriction to each
coordinate axis and reading out one entry are operations in the old
diagram. Uniqueness of extension forces commutation with every old map.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function Set ScalarTerms ScalarTable ScalarWitness
open scoped Classical
variable {V I J E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (I → V)} {s : Finset I}

structure Lift (P : Set (I → V)) (s : Finset I) where
  val : (s → V) →+ (I → V)
  mem : ∀ y, val y ∈ P
  restrict : ∀ y, select (Subtype.val : s → I) (val y) = y
  inverse : ∀ x ∈ P, val (select (Subtype.val : s → I) x) = x

theorem Free.inj [Fintype I] (h : Free P s) (hp : H.alg.has P)
    {x y : I → V} (hx : x ∈ P) (hy : y ∈ P)
    (e : select (Subtype.val : s → I) x = select (Subtype.val : s → I) y) : x = y := by
  apply sub_eq_zero.mp
  exact h.det _ (H.diff hp hx hy) (by rw [map_sub,e,sub_self])

def Free.lift [Fintype I] (h : Free P s) (hp : H.alg.has P) : Lift P s := by
  choose a mem restrict using h.onto
  have inv (x) (hx : x ∈ P) : a (select (Subtype.val : s → I) x) = x :=
    h.inj hp (mem _) hx (restrict _)
  refine ⟨⟨⟨a,?_⟩,?_⟩,mem,restrict,inv⟩
  · exact inv 0 (H.zero hp)
  intro x y
  have hh : a x + a y ∈ P := by
    simpa only [zero_sub,sub_neg_eq_add] using H.diff hp (mem x) (H.diff hp (H.zero hp) (mem y))
  exact h.inj hp (mem _) hh (by rw [map_add,restrict,restrict,restrict])

def axis (j : J) : V →+ (J → V) where
  toFun x k := if k = j then x else 0
  map_zero' := funext fun _ => ite_self _
  map_add' x y := by ext k; by_cases e : k = j <;> simp [e]

theorem axis_apply (j : J) (x : V) (k : J) :
    axis j x k = if k = j then x else 0 := rfl

theorem axis_map (T : V →+ V) (j : J) (x : V) : axis j (T x) = T ∘ axis j x := by
  ext k
  by_cases e : k = j <;> simp [axis_apply,e]

namespace Lift
variable (L : Lift P s)

def entry (i : I) (j : s) : V →+ V where
  toFun v := L.val (axis j v) i
  map_zero' := congrFun ((congrArg L.val (axis j).map_zero).trans L.val.map_zero) i
  map_add' x y := congrFun ((congrArg L.val ((axis j).map_add x y)).trans (map_add L.val _ _)) i

theorem extend {y : s → V} {x : I → V} (hx : x ∈ P)
    (e : select (Subtype.val : s → I) x = y) : L.val y = x :=
  e ▸ L.inverse _ hx

theorem commutes (inv : Invariant D P) (i : I) (j : s) (T : V →+ V)
    (ht : D.has (ScalarTerms.graph T)) : Function.Commute (L.entry i j) T := by
  intro x
  have mem := inv T ht _ (L.mem (axis j x))
  apply congrFun (L.extend mem _)
  exact (congrArg (T ∘ ·) (L.restrict _)).trans (axis_map T j x).symm

theorem named [Fintype I] (hp : D.has P) (i : I) (j : s) :
    D.has (ScalarTerms.graph (L.entry i j)) := by
  have old : D.has {u : Bool ⊕ I → V | ∀ k : s,
      u (.inr k.val) = axis j (u (.inl false)) k} := by
    refine D.all (fun k : s => {u : Bool ⊕ I → V |
      u (.inr k.val) = axis j (u (.inl false)) k}) ?_
    intro k
    simp only [axis_apply]
    by_cases h : k = j
    · simp only [if_pos h]
      exact D.pull (J := Bool ⊕ I) (fun b : Bool => if b then .inl false else .inr k.val) D.diag
    simp only [if_neg h]
    exact D.sub (J := Bool ⊕ I) (fun b : Bool => if b then none else some (.inr k.val)) D.diag
  let eq : Bool → Bool ⊕ I := fun b => if b then .inl true else .inr i
  have h := D.project (I := Bool) (J := I)
    (D.cap (D.pull Sum.inr hp) (D.cap old (D.pull eq D.diag)))
  convert h using 1
  ext u
  change L.val (axis j (u false)) i = u true ↔
    ∃ x ∈ P, (∀ k : s, x k.val = axis j (u false) k) ∧ x i = u true
  constructor
  · exact fun e => ⟨_,L.mem _,congrFun (L.restrict _),e⟩
  rintro ⟨x,hx,he,ht⟩
  exact (congrFun (L.extend hx (show select (Subtype.val : s → I) x = axis j (u false) from
    funext he)) i).trans ht

theorem expand (y : s → V) (i : I) :
    L.val y i = ∑ j : s, L.entry i j (y j) := by
  have e : (∑ j : s, axis j (y j)) = y := by
    ext k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp only [axis_apply,if_true]
    · intro j _ hj
      exact if_neg (Ne.symm hj)
    · exact fun bad => (bad (Finset.mem_univ _)).elim
  have he := congrArg L.val e
  rw [map_sum] at he
  have r := congrFun he.symm i
  rw [Finset.sum_apply] at r
  exact r

theorem entries [Fintype I] {f : E →+* AddMonoid.End V} {B : Subfield E}
    (hp : D.has P) (inv : Invariant D P) (cen : Center D f B) :
    ∃ b : I → s → B, ∀ (y : s → V) (i : I), L.val y i = ∑ j : s, f (b i j).val (y j) := by
  choose b hb using fun i j => cen (L.entry i j) (L.named hp i j) (L.commutes inv i j)
  refine ⟨b,fun y i => (L.expand y i).trans ?_⟩
  exact Finset.sum_congr rfl fun j _ => congrArg (fun T : V →+ V => T (y j)) (hb i j)

end Lift

#print axioms Free.inj
#print axioms Free.lift
#print axioms axis_map
#print axioms Lift.entry
#print axioms Lift.commutes
#print axioms Lift.named
#print axioms Lift.expand
#print axioms Lift.entries

end Graviterra.ColumnInvariant
end
