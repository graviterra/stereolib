import TetraStereo.Gaussian.CentralPartitionDirections

/-!
# Graviterra — simultaneous scalar slopes force each coordinate axis

The input x lies in all the wire domains by induction. Move it to a
common selection of visible slopes, one on each wire. At the new input
the original column still lies in the invariant relation. Subtracting the
wire lifts leaves an invertible scalar times that input in the vertical
fibre.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
open scoped Classical
variable {V E I : Type} [AddCommGroup V] [Field E] {D : Old V}
  {f : E →+* AddMonoid.End V} {B : Subfield E} {a : I → E}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {P : Set (I → V)} {s : Finset I} {i : I} {y : V}

theorem recover_input (f : E →+* AddMonoid.End V)
    (keep : ∀ c : E, ∀ v ∈ P, f c ∘ v ∈ P)
    (h0 : (0 : I → V) ∈ P) (ind : LinearIndependent B a) (hi : i ∉ s)
    (b : s → B)
    (e : f (a i) y - ∑ j : s, f (b j).val (f (a j.val) y) ∈ output P s i) :
    y ∈ output P s i := by
  let L : E →+ V := {
    toFun c := f c y
    map_zero' := by rw [_root_.map_zero]; rfl
    map_add' := by intro c d; rw [map_add]; rfl }
  let d := a i - ∑ j : s, (b j).val * a j.val
  have eq : f d y = f (a i) y - ∑ j : s, f (b j).val (f (a j.val) y) := by
    change L (a i - ∑ j : s, (b j).val * a j.val) = _
    rw [map_sub,map_sum]
    refine congrArg (fun z => f (a i) y - z) (Finset.sum_congr rfl ?_)
    intro j _
    change f ((b j).val * a j.val) y = _
    rw [map_mul]
    rfl
  by_cases z : d = 0
  · rw [z,_root_.map_zero] at eq
    have u := scalar_sum f ind i (Subtype.val : s → I)
      (fun j h => hi (h ▸ j.property)) y 1 b (by
        rw [Subfield.coe_one,map_one]
        exact sub_eq_zero.mp eq.symm)
    rw [Subfield.coe_one,map_one] at u
    exact ⟨0,⟨h0,fun _ _ => rfl⟩,u.symm⟩
  have m : f d y ∈ output P s i := eq.symm ▸ e
  have h := output_map (F := f d⁻¹) (keep d⁻¹) m
  change (f d⁻¹ * f d) y ∈ output P s i at h
  rw [← map_mul,inv_mul_cancel₀ z,map_one] at h
  exact h

variable [Fintype I] (hd : InAmbient H D)
  (keep : ∀ c : E, ∀ v ∈ P, f c ∘ v ∈ P)
  (hp : D.has P)
include hd keep hp

theorem wire_lifts (ind : LinearIndependent B a) (hi : i ∉ s)
    (hy : (fun l => f (a l) y) ∈ P)
    (slopes : ∀ j : s, ∃ b : B, wire P s i j.val y (f b.val y)) :
    y ∈ output P s i := by
  have ex (j : s) : ∃ (b : B) (w : I → V), w ∈ zeros P (s.erase j.val) ∧
      w j.val = y ∧ w i = f b.val y := slopes j
  choose b w hw h₁ h₂ using ex
  let z := fun j : s => f (a j.val) ∘ w j
  have lifts (j : s) : z j ∈ zeros P (s.erase j.val) ∧ z j j.val = f (a j.val) y := by
    refine ⟨⟨keep _ _ (hw j).1,fun k hk => ?_⟩,congrArg (f _) (h₁ j)⟩
    exact (congrArg (f _) ((hw j).2 k hk)).trans (f _).map_zero
  have hsum := ColumnInvariant.sum_mem (hd hp) z (fun j => (lifts j).1.1)
  apply recover_input f keep (H.zero (hd hp)) ind hi b
  let v := fun l => f (a l) y
  refine ⟨v-∑ j, z j,⟨H.diff (hd hp) hy hsum,fun l hl =>
    sub_eq_zero.mpr (lift_sum (x := v) z lifts hl).symm⟩,?_⟩
  rw [Pi.sub_apply,Finset.sum_apply]
  refine congrArg (fun u => f (a i) y - u) (Finset.sum_congr rfl ?_)
  intro j _
  change f (a j.val) (w j i) = _
  rw [h₂]
  change (f (a j.val) * f (b j).val) y = (f (b j).val * f (a j.val)) y
  rw [← map_mul,mul_comm,map_mul]

variable (comm : ∀ c : E, ∀ U : V →+ V, D.has (ScalarTerms.graph U) →
    Function.Commute U (f c)) (inv : ColumnInvariant.Invariant D P)
include comm inv

theorem Directions.erase (h : Directions D f B) (ind : LinearIndependent B a)
    {x : V} (hx : (fun l => f (a l) x) ∈ P) (s : Finset I) (i : I) (hi : i ∉ s) :
    x ∈ output P s i := by
  induction s using Finset.strongInductionOn generalizing i with
  | _ s ih =>
    by_contra n
    let R := fun j : s => wire P s i j.val
    have d (j : s) : x ∈ Domain (R j) := by
      obtain ⟨v,hv,e⟩ := ih _ (Finset.erase_ssubset j.property) _ (Finset.notMem_erase _ _)
      exact ⟨v i,v,hv,e,rfl⟩
    obtain ⟨U,u,ne,k⟩ := h.joint R (fun j => wire_old hp s i j.val)
      (fun j => wire_inv inv s i j.val) (W := output P s i)
      (fun j => wire_vertical j.property) (fun b => comm b.val) d n Finset.univ
    have hy : (fun l => f (a l) (U x)) ∈ P := by
      have e : U ∘ (fun l => f (a l) x) = (fun l => f (a l) (U x)) :=
        funext fun l => comm _ U u x
      exact e ▸ inv _ u _ hx
    exact ne (wire_lifts hd keep hp ind hi hy (fun j => k j (Finset.mem_univ j)))

theorem Directions.axes (h : Directions D f B) (ind : LinearIndependent B a)
    {x : V} (hx : (fun l => f (a l) x) ∈ P) (i : I) : ColumnInvariant.axis i x ∈ P :=
  output_all (h.erase hd keep hp comm inv ind hx _ i (Finset.notMem_erase _ _))

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.recover_input
#print axioms Graviterra.CentralPartition.wire_lifts
#print axioms Graviterra.CentralPartition.Directions.axes
