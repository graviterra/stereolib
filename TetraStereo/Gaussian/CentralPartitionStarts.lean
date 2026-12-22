import TetraStereo.Gaussian.CentralPartitionFibre

/-!
# Graviterra — eliminations on the entire set of starting vectors

Use a unary predicate in the marked language for all inputs whose
column meets an invariant old relation. If an output is missing on
that set, successive binary tests find a single escaping input on
which all the scalar slopes hold simultaneously. The scalar identity
at that input gives a contradiction.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
open scoped Classical
variable {V E I : Type} [AddCommGroup V] [Field E] {D L : Old V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {a : I → E}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (I → V)}

def starts (f : E →+* AddMonoid.End V) (a : I → E) (P : Set (I → V)) :=
  {x | (fun l => f (a l) x) ∈ P}

theorem starts_fixed (inv : ColumnInvariant.Invariant D P)
    (comm : ∀ c : E, ∀ U : V →+ V, D.has (ScalarTerms.graph U) → Function.Commute U (f c)) :
    Fixed D (starts f a P) := by
  intro U u x hx
  have e : U ∘ (fun l => f (a l) x) = (fun l => f (a l) (U x)) := funext fun _ => comm _ U u x
  change (fun l => f (a l) (U x)) ∈ P
  rw [← e]
  exact inv U u _ hx

variable [Fintype I]

theorem starts_old (hp : L.has P) (cols : ∀ i, L.has (ScalarTerms.graph (f (a i)))) :
    Unary L (starts f a P) := by
  have e : L.has {w : Unit ⊕ I → V | ∀ i, f (a i) (w (Sum.inl ())) = w (Sum.inr i)} :=
    L.all (fun i : I => {w : Unit ⊕ I → V | f (a i) (w (Sum.inl ())) = w (Sum.inr i)})
      (fun i => L.pull (fun b : Bool => if b then Sum.inr i else Sum.inl ()) (cols i))
  have h := L.project (I := Unit) (J := I) (L.cap (L.pull Sum.inr hp) e)
  unfold Unary
  convert h using 1
  ext v
  change (fun i => f (a i) (v ())) ∈ P ↔ ∃ w ∈ P, ∀ i, f (a i) (v ()) = w i
  exact ⟨fun hv => ⟨_,hv,fun _ => rfl⟩,fun ⟨_,hw,e⟩ => (funext e).symm ▸ hw⟩

variable (hd : InAmbient H D) (inc : Extends L D) (named : ∀ b : B, Central D (f b.val))
  (keep : ∀ c : E, ∀ v ∈ P, f c ∘ v ∈ P) (hp : D.has P)
  (comm : ∀ c : E, ∀ U : V →+ V, D.has (ScalarTerms.graph U) → Function.Commute U (f c))
  (inv : ColumnInvariant.Invariant D P) (cols : ∀ i, L.has (ScalarTerms.graph (f (a i))))
include hd inc named keep hp comm inv cols

theorem Covers.erase (h : Covers D L f B) (ind : LinearIndependent B a)
    (s : Finset I) (i : I) (hi : i ∉ s) : starts f a P ⊆ output P s i := by
  induction s using Finset.strongInductionOn generalizing i with
  | _ s ih =>
    by_contra n
    let R := fun j : s => wire P s i j.val
    have d (j : s) : starts f a P ⊆ Domain (R j) := by
      intro x hx
      obtain ⟨v,hv,e⟩ := ih _ (Finset.erase_ssubset j.property) _ (Finset.notMem_erase _ _) hx
      exact ⟨v i,v,hv,e,rfl⟩
    obtain ⟨y,hy,ny,k⟩ := h.joint inc named R (fun j => wire_old hp s i j.val)
      (fun j => wire_inv inv s i j.val) (W := output P s i) (fun j => wire_vertical j.property)
      (starts_old (inc hp) cols) (starts_fixed inv comm) d n Finset.univ
    exact ny (wire_lifts hd keep hp ind hi (y := y) hy (fun j => k j (Finset.mem_univ j)))

theorem Covers.axes (h : Covers D L f B) (ind : LinearIndependent B a)
    {x : V} (hx : (fun l => f (a l) x) ∈ P) (i : I) : ColumnInvariant.axis i x ∈ P :=
  output_all (h.erase hd inc named keep hp comm inv cols ind _ i (Finset.notMem_erase _ _) hx)

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.starts_old
#print axioms Graviterra.CentralPartition.Covers.erase
#print axioms Graviterra.CentralPartition.Covers.axes
