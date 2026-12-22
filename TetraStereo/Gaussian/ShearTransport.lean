import TetraStereo.Gaussian.HatEnd
import TetraStereo.Gaussian.HatLabel

/-!
# Graviterra — from a small finite boundary to setwise invariance of a hat

An operator acts on every coordinate. Suppose that equal boundary records
on two input tuples of a distinguished subgroup imply equal output cosets
modulo that same subgroup. If the record alphabet has negligible length
and all stage maps are injective, the hat is carried onto itself.
-/

noncomputable section
namespace Graviterra.Shear
open Function Filter Topology Hat

variable {S : Hat.System} {J : Type}

def tupleMap (J : Type) {A : Type} [AddCommGroup A] (f : AddMonoid.End A) :
    AddMonoid.End (J → A) where
  toFun x := fun i => f (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem tupleMap_inj (J : Type) {A : Type} [AddCommGroup A] {f : AddMonoid.End A}
    (hf : Injective f) : Injective (tupleMap J f) :=
  fun _ _ e => funext fun i => hf (congrFun e i)

def push (T : Operators S) (P : Label S J) : Label S J :=
  fun n => (P n).map (tupleMap J (T n))

theorem hat_push (T : Operators S) (P : Label S J) :
    hat (push T P) = (tupleMap J (liftEnd S T)) '' hat P := by
  ext x
  constructor
  · rintro ⟨g,hg,rfl⟩
    have hh (n) (w : Ω S n) : ∃ y ∈ P n, tupleMap J (T n) y = g n w := hg n w
    choose f hf he using hh
    refine ⟨vector S J f, ⟨f,hf,rfl⟩, ?_⟩
    have h : g = fun n w => tupleMap J (T n) (f n w) := funext fun n =>
      funext fun w => (he n w).symm
    rw [h]
    rfl
  rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
  exact ⟨fun n w => tupleMap J (T n) (f n w), fun n w => ⟨f n w,hf n w,rfl⟩,rfl⟩

theorem dim_push (T : Operators S) (P : Label S J) (hi : ∀ n, Injective (T n)) :
    dim (push T P) = dim P := by
  have h : stage (push T P) = stage P := by
    funext n
    let f : P n → push T P n := fun x => ⟨tupleMap J (T n) x, x, x.property, rfl⟩
    have hf : Bijective f := by
      constructor
      · intro x y e
        exact Subtype.ext (tupleMap_inj J (hi n) (congrArg Subtype.val e))
      · rintro ⟨_,x,hx,rfl⟩
        exact ⟨⟨x,hx⟩,rfl⟩
    exact (size_congr _ (Equiv.ofBijective f hf)).symm
  rw [dim, h, dim]

/-- A single negligible record suffices, with no estimate required on inverse
transport. Strictness and rank preservation upgrade inclusion to equality. -/
theorem fixed_of_record [Fintype J] (T : Operators S) (P : Label S J)
    (hi : ∀ n, Injective (T n))
    {B : ℕ → Type} [∀ n, Finite (B n)]
    (f : ∀ n, (J → S.V n) → B n)
    (small : Tendsto (fun n => size (S.V n) (B n)) (along S) (𝓝 0))
    (record : ∀ n x y, x ∈ P n → y ∈ P n → f n x = f n y →
      tupleMap J (T n) (x-y) ∈ P n) :
    tupleMap J (liftEnd S T) '' hat P = hat P := by
  have sub : tupleMap J (liftEnd S T) '' hat P ⊆ hat P := by
    rintro _ ⟨_, ⟨g,hg,rfl⟩, rfl⟩
    let v : Bundle S J := fun n w => tupleMap J (T n) (g n w)
    change vector S J v ∈ hat P
    apply (mem_hat P v).mpr
    apply (tiny_range S (fun n w => f n (g n w)) small).observe
    intro n w z e
    rw [residue_eq]
    unfold v
    rw [← map_sub]
    exact record _ _ _ (hg n w) (hg n z) e
  rw [← hat_push] at sub ⊢
  by_contra ne
  exact (dim_strict sub ne).ne (dim_push T P hi)

#print axioms hat_push
#print axioms dim_push
#print axioms fixed_of_record

end Graviterra.Shear
end
