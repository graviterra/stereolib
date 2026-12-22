import TetraStereo.Gaussian.HatRankMetric

/-!
# Graviterra — the lattice of a closed arity in the arithmetic table

The order is actual inclusion of subsets of a finite power. Closure under
finite sums and intersections and rank limits suffices for a complete
lattice. Arbitrary infima are literal intersections. Binary suprema are
literal sums. No formula for arbitrary algebraic sums is required.
-/

noncomputable section
namespace Graviterra.ColumnMinimum
open Hat Set
variable {S : Hat.System} {I : Type} {P Q R : Set (I → Space S)}

def join (P Q : Set (I → Space S)) := {x | ∃ u ∈ P, ∃ v ∈ Q, u+v = x}

lemma zero (hp : Named P) : 0 ∈ P := by
  obtain ⟨A,rfl⟩ := hp
  exact hat_zero _

lemma add (hp : Named P) {u v} (hu : u ∈ P) (hv : v ∈ P) : u + v ∈ P := by
  obtain ⟨A,rfl⟩ := hp
  exact hat_add _ hu hv

lemma cap [Fintype I] (hp : Named P) (hq : Named Q) : Named (P ∩ Q) := by
  obtain ⟨A,rfl⟩ := hp
  obtain ⟨B,rfl⟩ := hq
  exact ⟨_,hat_inf A B⟩

lemma sum (hp : Named P) (hq : Named Q) : Named (join P Q) := by
  obtain ⟨A,rfl⟩ := hp
  obtain ⟨B,rfl⟩ := hq
  exact ⟨_,hat_sup A B⟩

structure Arity (S : Hat.System) (I : Type) where
  has : Set (I → Space S) → Prop
  named : ∀ {P}, has P → Named P
  full : has univ
  inf : ∀ {P Q}, has P → has Q → has (P ∩ Q)
  sup : ∀ {P Q}, has P → has Q → has (join P Q)
  closed : ∀ {P}, Named P → (∀ ε : ℝ, 0 < ε → ∃ Q, has Q ∧ gap P Q < ε) → has P

structure Cell (A : Arity S I) where
  val : Set (I → Space S)
  old : A.has val

variable [Fintype I]

theorem Arity.all (A : Arity S I) {J : Type} (U : J → Set (I → Space S))
    (old : ∀ i, A.has (U i)) : A.has {v | ∀ i, v ∈ U i} := by
  apply closed_meet (D := {P | A.has P}) _ U (fun j => A.named (old j))
  · classical
    intro s
    change A.has {v | ∀ i ∈ s, v ∈ U i}
    induction s using Finset.induction_on with
    | empty => simpa using A.full
    | @insert i t _ ih =>
      have e : {v | ∀ j ∈ insert i t, v ∈ U j} = U i ∩ {v | ∀ j ∈ t, v ∈ U j} := by
        ext
        simp
      rw [e]
      exact A.inf (old i) ih
  intro L h
  apply A.closed ⟨L,rfl⟩
  intro ε he
  obtain ⟨M,hm,e⟩ := h _ he
  exact ⟨_,hm,by unfold gap at *; rwa [inter_comm,add_comm]⟩

theorem modular (hp : Named P) (hq : Named Q) :
    rank (join P Q) + rank (P ∩ Q) = rank P + rank Q := by
  obtain ⟨A,rfl⟩ := hp
  obtain ⟨B,rfl⟩ := hq
  unfold join
  simp only [← hat_sup,← hat_inf,rank_hat,dim_modular]

lemma mono (hp : Named P) (hq : Named Q) (h : P ⊆ Q) : rank P ≤ rank Q := by
  obtain ⟨A,rfl⟩ := hp
  obtain ⟨B,rfl⟩ := hq
  rw [rank_hat,rank_hat]
  exact dim_mono_hat h

lemma nonneg (hp : Named P) : 0 ≤ rank P := by
  obtain ⟨A,rfl⟩ := hp
  rw [rank_hat]
  exact dim_nonneg _

lemma strict (hp : Named P) (hq : Named Q) (h : P ⊆ Q) (ne : P ≠ Q) : rank P < rank Q := by
  obtain ⟨A,rfl⟩ := hp
  obtain ⟨B,rfl⟩ := hq
  rw [rank_hat,rank_hat]
  exact dim_strict h ne

namespace Cell
variable {A : Arity S I}

omit [Fintype I] in
theorem ext {x y : Cell A} (e : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

instance : PartialOrder (Cell A) := PartialOrder.lift Cell.val (fun _ _ => ext)

omit [Fintype I] in
theorem named (x : Cell A) : Named x.val := A.named x.old

instance : InfSet (Cell A) where
  sInf s := ⟨_,A.all (fun x : s => x.val.val) (fun x => x.val.old)⟩

instance : CompleteLattice (Cell A) :=
  completeLatticeOfInf (Cell A) fun s => by
    constructor
    · exact fun x hx _ h => h ⟨x,hx⟩
    exact fun _ le _ h x => le x.property h

theorem inf_val (x y : Cell A) : (x ⊓ y).val = x.val ∩ y.val := by
  let z : Cell A := ⟨_,A.inf x.old y.old⟩
  have eq : x ⊓ y = z := le_antisymm
    (fun _ h => ⟨(inf_le_left : x ⊓ y ≤ x) h,(inf_le_right : x ⊓ y ≤ y) h⟩)
    (le_inf (fun _ h => h.1) (fun _ h => h.2))
  exact congrArg val eq

theorem sup_val (x y : Cell A) : (x ⊔ y).val = join x.val y.val := by
  let z : Cell A := ⟨_,A.sup x.old y.old⟩
  have eq : x ⊔ y = z := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · exact fun u hu => ⟨u,hu,0,zero y.named,add_zero u⟩
    · exact fun u hu => ⟨0,zero x.named,u,hu,zero_add u⟩
    rintro _ ⟨u,hu,v,hv,rfl⟩
    exact add (x ⊔ y).named ((le_sup_left : x ≤ x ⊔ y) hu) ((le_sup_right : y ≤ x ⊔ y) hv)
  exact congrArg val eq

def size (x : Cell A) := rank x.val

theorem strict_size : StrictMono (size (A := A)) :=
  fun x y h => strict x.named y.named h.le (fun e => h.ne (ext e))

theorem valuation (x y : Cell A) :
    (x ⊔ y).size + (x ⊓ y).size = x.size + y.size := by
  unfold size
  rw [sup_val,inf_val]
  exact modular x.named y.named

end Cell
end Graviterra.ColumnMinimum

#print axioms Graviterra.ColumnMinimum.Arity.all
#print axioms Graviterra.ColumnMinimum.Cell.instCompleteLattice
#print axioms Graviterra.ColumnMinimum.Cell.strict_size
#print axioms Graviterra.ColumnMinimum.Cell.valuation
