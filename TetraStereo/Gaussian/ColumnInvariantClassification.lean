import TetraStereo.Gaussian.ColumnInvariantRank
import TetraStereo.Gaussian.ScalarMatrixRules

/-!
# Graviterra — the exact invariant-label criterion on a simple piece

Old coefficient graphs give the reverse construction by finitely many
linear equations. The old maps commute with these coefficients because
the latter preserve old labels.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function Set ScalarWitness ScalarTerms ScalarMatrixRules
variable {V I J E : Type} [AddCommGroup V] [Field E] {D : Old V}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (I → V)} {s : Finset I} {f : E →+* AddMonoid.End V} {B : Subfield E}

theorem commutes {T U : V →+ V} (h : ScalarTable.Preserves D U)
    (ht : D.has (ScalarTerms.graph T)) : Function.Commute T U :=
  fun x => h ht (ScalarLift.pair x (T x)) rfl

theorem Stable.invariant (h : Stable f P) (keep : ∀ a, ScalarTable.Preserves D (f a)) :
    Invariant D P :=
  fun T ht => h T (fun a => commutes (keep a) ht)

variable [Module ℚ V] [Fintype I] [Fintype J] (lin : WithLinear D ℚ)

include lin in
theorem row (b : J → E) (name : ∀ a, D.has (ScalarTerms.graph (f a))) :
    Form D (fun v : J → V => ∑ j, f (b j) (v j)) := by
  classical
  suffices ∀ t : Finset J, Form D (fun v : J → V => ∑ j ∈ t, f (b j) (v j)) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using form_zero (I := J) D
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    have he : Form D (fun v : J → V => f (b j) (v j)) :=
      D.pull (fun q : Bool => if q then none else some j) (name _)
    exact form_add lin he ih

include lin in
theorem Rows.old (h : Rows f P s) (name : ∀ a, D.has (ScalarTerms.graph (f a))) :
    D.has P := by
  obtain ⟨b,hb⟩ := h
  have all := D.all (fun i : I => {x : I → V | (∑ j : s, f (b i j) (x j.val)) = x i})
    (fun i => D.pull (plug (Subtype.val : s → I) i) (row lin (b i) name))
  convert all using 1
  ext x
  exact (hb x).trans (forall_congr' fun _ => eq_comm)

include lin in
theorem classification (hd : InAmbient H D) (hs : Simple D) (cen : Center D f B)
    (name : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
    (keep : ∀ a : B, ScalarTable.Preserves D (f a.val)) :
    D.has P ∧ Invariant D P ↔ ∃ s, Free P s ∧ Rows (f.comp B.subtype) P s := by
  constructor
  · exact fun h => h.2.describe hd hs cen h.1
  rintro ⟨_,_,rows⟩
  exact ⟨rows.old lin name,rows.stable.invariant keep⟩

#print axioms commutes
#print axioms Stable.invariant
#print axioms row
#print axioms Rows.old
#print axioms classification

end Graviterra.ColumnInvariant
end
