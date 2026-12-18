import TetraStereo.Combinatorics.UniversalMolClarStripDirection

/-! # Equality forces a straight boundary

Follow a simple route from entry to exit. Two successive rises
in distinct directions would close a directed triangle through
a forbidden chord. Projecting onto the resulting axis and using
the complementary descending path puts every point on the same
line, even when there are repeated boundary labels.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv
open scoped Classical
noncomputable section
variable {X : Type*} {σ : Perm X} {s t : X} {Y : Finset X}
  {u : X → ℤ} {p : X → Point}

structure Track (σ : Perm X) (u : X → ℤ) (p : X → Point) : Prop where
  steps : ∀ x, (u (σ x) = u x ∧ p (σ x) = p x) ∨
    (u (σ x) = u x + 1 ∧ Arrow (p x) (p (σ x))) ∨
    (u x = u (σ x) + 1 ∧ Arrow (p (σ x)) (p x))
  no_turn : ∀ x y z, u y = u x + 1 → u z = u y + 1 → ¬Arrow (p z) (p x)

variable (A : Track σ u p)
include A

theorem Track.outward (w : Walk σ s t Y) (up : ∀ x ∈ Y, u x ≤ u (σ x)) :
    ∃ d, p t = along d (p s) (u t - u s) ∧
      (u t = u s ∨ ∃ x, u t = u x + 1 ∧ p t = forward d (p x)) := by
  induction w with
  | start => exact ⟨.diagonal,by simp,.inl rfl⟩
  | @push v Z w n ih =>
    obtain ⟨d,dist,prev⟩ := ih fun x h => up x (mem_insert_of_mem h)
    rcases A.steps v with ⟨h,k⟩ | ⟨h,b,r⟩ | ⟨h,_⟩
    · exact ⟨d,by rw [k,h,dist],by rw [h,k];exact prev⟩
    · rcases prev with ueq|⟨x,g,i⟩
      · rw [ueq,sub_self,zero_along] at dist
        exact ⟨b,by rw [r,h,ueq,dist,add_sub_cancel_left,forward],.inr ⟨v,h,r⟩⟩
      have db : d = b := by
        by_contra a
        apply A.no_turn x v (σ v) g h
        rw [r,i]
        exact triangle _ a
      refine ⟨b,?_,.inr ⟨v,h,r⟩⟩
      rw [r,h,dist,db,forward,add_along]
      congr 1
      omega
    have k := up v (mem_insert_self _ _)
    omega

def residual (u : X → ℤ) (p : X → Point) (d : Direction) (x : X) :=
  u x - lengthwise d (p x)

theorem Track.residual_signs (d : Direction) {x : X} :
    (u x ≤ u (σ x) → residual u p d x ≤ residual u p d (σ x)) ∧
    (u (σ x) ≤ u x → residual u p d (σ x) ≤ residual u p d x) ∧
    (residual u p d (σ x) = residual u p d x → across d (p (σ x)) = across d (p x)) := by
  unfold residual
  rcases A.steps x with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · rw [h,k];simp
  · have := step_length d k
    omega
  have := step_length d k
  omega

theorem Track.straight [Fintype X] (one : Circuit σ) (w : Walk σ s t Y)
    (tight : ∑ x, rise σ u x ≤ u t - u s) :
    ∃ d, ∀ x y, across d (p x) = across d (p y) := by
  obtain ⟨up,down⟩ := w.monotone tight
  obtain ⟨d,h,_⟩ := A.outward w up
  have flat : residual u p d t = residual u p d s := by
    unfold residual
    rw [h,shift]
    omega
  have tie := w.settled (v := residual u p d)
    ⟨fun x hx => (A.residual_signs d).1 (up x hx),
     fun x hx => (A.residual_signs d).2.1 (down x hx)⟩ flat
  exact ⟨d,one.constant (fun x => across d (p x)) fun x => (A.residual_signs d).2.2 (tie x)⟩

assert_kernel_only Track.straight
end
end TetraStereo.Clar.Hex.Strip
