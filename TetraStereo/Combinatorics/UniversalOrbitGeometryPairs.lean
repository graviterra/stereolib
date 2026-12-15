import TetraStereo.Combinatorics.UniversalOrbitGeometry

/-!
# How many mirror pairs occur?

On an arbitrary subset of configurations each reflection-forgetting
class contributes one proper class, plus a second precisely if a
distinct mirror partner is also realized. The domain may exclude one
hand, and no permutation-invariance hypothesis is needed.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit
open Set Cardinal

section Split
variable {X A B : Type} (D : Set X) (f : X → A) (g : X → B)

/-- Coarse classes that contain two distinct fine classes. -/
def doubles := {q | ∃ x ∈ D, ∃ y ∈ D, g x = q ∧ g y = q ∧ f x ≠ f y}

theorem double_count (h : X → A)
    (split : ∀ x y, g x = g y ↔ f x = f y ∨ f x = h y) :
    #(f '' D) = #(g '' D) + #(doubles D f g) := by
  have rep (q : g '' D) : ∃ x ∈ D, g x = q.val := q.property
  choose pick ok key using rep
  have mem (q : doubles D f g) : q.val ∈ g '' D := by
    obtain ⟨x,hx,_,_,e,_⟩ := q.property
    exact ⟨x,hx,e⟩
  let base (q : doubles D f g) : g '' D := ⟨_,mem q⟩
  have alt (q : doubles D f g) : ∃ y ∈ D, g y = q.val ∧ f y ≠ f (pick (base q)) := by
    obtain ⟨x,hx,y,hy,e,a,b⟩ := q.property
    by_cases c : f x = f (pick (base q))
    · exact ⟨y,hy,a,c ▸ b.symm⟩
    exact ⟨x,hx,e,c⟩
  choose other good eq ne using alt
  let index : g '' D ⊕ doubles D f g → X := Sum.elim pick other
  have legal (q) : index q ∈ D := by
    cases q with
    | inl i => exact ok i
    | inr i => exact good i
  let F (q) : f '' D := ⟨_,index q,legal q,rfl⟩
  have separate (q : g '' D) (r : doubles D f g) : f (pick q) ≠ f (other r) := by
    intro e
    have e' : q = base r := Subtype.ext ((key q).symm.trans
      (((split _ _).mpr (.inl e)).trans (eq r)))
    exact ne r (e' ▸ e.symm)
  have bij : Function.Bijective F := by
    constructor
    · intro q r e
      have a : f (index q) = f (index r) := congrArg Subtype.val e
      have b := (split _ _).mpr (.inl a)
      cases q with
      | inl i =>
        cases r with
        | inl j => exact congrArg Sum.inl (Subtype.ext ((key i).symm.trans (b.trans (key j))))
        | inr j => exact (separate i j a).elim
      | inr i =>
        cases r with
        | inl j => exact (separate j i a.symm).elim
        | inr j => exact congrArg Sum.inr (Subtype.ext ((eq i).symm.trans (b.trans (eq j))))
    rintro ⟨_,x,hx,rfl⟩
    let q : g '' D := ⟨_,x,hx,rfl⟩
    by_cases e : f x = f (pick q)
    · exact ⟨.inl q,Subtype.ext e.symm⟩
    let r : doubles D f g := ⟨_,x,hx,pick q,ok q,rfl,key q,e⟩
    have a := ((split x (pick q)).mp (key q).symm).resolve_left e
    have b := ((split (other r) (pick q)).mp ((eq r).trans (key q).symm)).resolve_left (ne r)
    exact ⟨.inr r,Subtype.ext (b.trans a.symm)⟩
  rw [← Cardinal.mk_congr (Equiv.ofBijective F bij),mk_sum,lift_id,lift_id]

assert_kernel_only double_count
end Split

variable {I : Type} (m : Marking I) (D : Set (XYZ I → ℝ))

def pairs := doubles D (orbit m false) (orbit m true)

theorem pairs_iff {q} : q ∈ pairs m D ↔
    ∃ x ∈ D, orbit m true x = q ∧ orbit m false x ≠ orbit m false (-x) ∧
      orbit m false (-x) ∈ orbit m false '' D := by
  constructor
  · rintro ⟨x,hx,y,hy,e,a,b⟩
    have c := (orbit_split.mp (a.trans e.symm)).resolve_left b.symm
    exact ⟨x,hx,e,fun eq => b (eq.trans c.symm),y,hy,c⟩
  rintro ⟨x,hx,e,b,y,hy,c⟩
  exact ⟨x,hx,y,hy,e,(orbit_split.mpr (.inr c)).trans e,fun eq => b (eq.trans c)⟩

theorem pair_count :
    #(orbit m false '' D) = #(orbit m true '' D) + #(pairs m D) :=
  double_count D _ _ (fun y => orbit m false (-y)) (fun _ _ => orbit_split)

theorem pair_count_nat {p q : ℕ}
    (hp : #(orbit m false '' D) = (p : Cardinal))
    (hq : #(orbit m true '' D) = (q : Cardinal)) :
    #(pairs m D) = ((p - q : ℕ) : Cardinal) := by
  have eq := pair_count m D
  rw [hp,hq] at eq
  have fin := Cardinal.lt_aleph0.mp (show #(pairs m D) < ℵ₀ by
    apply lt_of_le_of_lt (self_le_add_left _ (q : Cardinal))
    rw [← eq]
    exact natCast_lt_aleph0)
  obtain ⟨n,e⟩ := fin
  rw [e,← Nat.cast_add] at eq
  have h : p = q + n := by exact_mod_cast eq
  rw [e,h,Nat.add_sub_cancel_left]

assert_kernel_only pairs_iff
assert_kernel_only pair_count
assert_kernel_only pair_count_nat

end TetraStereo.Combinatorics.Universal.Choice.Orbit
