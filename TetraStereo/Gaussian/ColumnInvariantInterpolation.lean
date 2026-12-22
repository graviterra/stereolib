import TetraStereo.Gaussian.ColumnInvariantScalar

/-!
# Graviterra — independent scalar columns generate every block

An independent list of scalars acting on a nonzero vector gives an
independent list of vectors over the coefficient field. Interpolate an
arbitrary column by a linear endomorphism over the coefficient field.
Summing columns proves fullness, without a finite-degree assumption.
-/

noncomputable section
namespace Graviterra.ColumnInvariant
open Function Set ScalarTerms ScalarTable Module
variable {V I J E : Type} [AddCommGroup V] [Field E]
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {f : E →+* AddMonoid.End V} {B : Subfield E}

theorem interpolate (f : E →+* AddMonoid.End V) {a : I → E} (hi : LinearIndependent B a)
    {x : V} (hx : x ≠ 0) (y : I → V) :
    ∃ T : V →+ V, (∀ b : B, Function.Commute T (f b.val)) ∧ ∀ i, T (f (a i) x) = y i := by
  letI : Module B V := Module.compHom V (f.comp B.subtype)
  let L : E →ₗ[B] V := {
    toFun := fun t => f t x
    map_add' := fun s t => by rw [map_add]; rfl
    map_smul' := fun b t => by
      change f (b.val * t) x = f b.val (f t x)
      rw [map_mul]
      rfl }
  have ker : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun t ht => ?_
    by_contra ne
    have h : (f t⁻¹ * f t) x = 0 := (congrArg (f t⁻¹) ht).trans (f t⁻¹).map_zero
    rw [← map_mul,inv_mul_cancel₀ ne,map_one] at h
    exact hx h
  let b := Basis.span (hi.map' L ker)
  obtain ⟨T,e⟩ := (b.constr B y).exists_extend
  refine ⟨T.toAddMonoidHom,fun u v => T.map_smul u v,fun i => ?_⟩
  have eq : T (b i : V) = y i := (LinearMap.congr_fun e (b i)).trans (b.constr_basis B y i)
  rw [show (b i : V) = f (a i) x from Basis.span_apply _ i] at eq
  exact eq

theorem sum_mem [Fintype I] [Fintype J] {P : Set (I → V)} (hp : H.alg.has P)
    (w : J → I → V) (hw : ∀ j, w j ∈ P) : ∑ j, w j ∈ P := by
  classical
  suffices ∀ s : Finset J, (∑ j ∈ s, w j) ∈ P from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using H.zero hp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    simpa only [zero_sub,sub_neg_eq_add] using H.diff hp (hw j) (H.diff hp (H.zero hp) ih)

def col (f : E →+* AddMonoid.End V) (a : I → E) (v : J → V) (p : I × J) : V :=
  f (a p.1) (v p.2)

theorem Stable.full_of_columns [Fintype I] [Fintype J] {P : Set (I × J → V)}
    (stable : Stable (f.comp B.subtype) P) (hp : H.alg.has P)
    {a : I → E} (hi : LinearIndependent B a) (all : ∀ v : J → V, col f a v ∈ P) :
    P = univ := by
  classical
  apply eq_univ_of_forall
  intro y
  cases subsingleton_or_nontrivial V with
  | inl h => exact (show (0 : I × J → V) = y from Subsingleton.elim _ _) ▸ H.zero hp
  | inr h =>
    obtain ⟨x,hx⟩ := exists_ne (0 : V)
    choose T comm interp using fun j : J => interpolate f hi hx (fun i => y (i,j))
    let w (j : J) := T j ∘ col f a (axis j x)
    have mem (j : J) : w j ∈ P := stable (T j) (comm j) _ (all _)
    have eq : (∑ j, w j) = y := by
      funext p
      rw [Finset.sum_apply,Finset.sum_eq_single p.2]
      · rw [show w p.2 p = T p.2 (f (a p.1) (axis p.2 x p.2)) from rfl,axis_apply,if_pos rfl]
        exact interp p.2 p.1
      · intro j _ hj
        change T j (f (a p.1) (axis j x p.2)) = 0
        rw [axis_apply,if_neg (Ne.symm hj),(f _).map_zero,(T j).map_zero]
      · exact fun bad => (bad (Finset.mem_univ _)).elim
    exact eq ▸ sum_mem hp w mem

#print axioms interpolate
#print axioms sum_mem
#print axioms Stable.full_of_columns

end Graviterra.ColumnInvariant
end
