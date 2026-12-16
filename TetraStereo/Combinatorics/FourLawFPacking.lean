import TetraStereo.Combinatorics.FourLawFProject

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

def tors (G : Type) [AddCommGroup G] (p : ℕ) :=
  Nat.card {g : G // p • g = 0}

def RankLe (G : Type) [AddCommGroup G] (d : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → tors G p ≤ p^d

/-- Comparing a family of translates with the fibers of multiplication by p.
This avoids choosing generators of a p-primary subgroup. -/
theorem packing [Fintype I] (K : G → Prop) (h0 : K 0) (u : I → G)
    (h : ∀ i, ∀ g, K g → K (p • (u i + g)))
    (sep : ∀ i j, ∀ g l, K g → K l → u i + g = u j + l → i = j) :
    Fintype.card I ≤ tors G p := by
  classical
  let D := I × {g : G // K g}
  let f : D → G := fun a => u a.1 + a.2.val
  have inj : Function.Injective f := by
    rintro ⟨i,⟨g,hg⟩⟩ ⟨j,⟨l,hl⟩⟩ he
    obtain rfl := sep i j g l hg hl he
    have e : g = l := add_left_cancel (show u i + g = u i + l from he)
    subst l; rfl
  let r : G → G := Function.invFun (fun x : G => p • x)
  have hr (a : G) : p • r (p • a) = p • a :=
    Function.invFun_eq ⟨a,rfl⟩
  let F : D → {g : G // p • g = 0} × {g : G // K g} := fun a =>
    (⟨f a - r (p • f a),by rw [smul_sub, hr,sub_self]⟩,⟨p • f a,h _ _ a.2.property⟩)
  have hi : Function.Injective F := by
    intro a b e
    have c : f a - r (p • f a) = f b - r (p • f b) := congrArg (fun z => z.1.val) e
    have d : p • f a = p • f b := congrArg (fun z => z.2.val) e
    rw [d] at c
    exact inj (sub_left_inj.mp c)
  have z := Fintype.card_le_of_injective F hi
  have pos : 0 < Fintype.card {g : G // K g} := Fintype.card_pos_iff.mpr ⟨⟨0,h0⟩⟩
  simp only [D,Fintype.card_prod] at z
  rw [tors,Nat.card_eq_fintype_card]
  exact (Nat.le_of_mul_le_mul_right z pos)

omit [Fintype G] in
theorem clean (s : AddChar G ℂ) (a : G) : s a ≠ 0 := by
  intro h
  have e := s.map_add_eq_mul a (-a)
  simp [h] at e

theorem root_order (s : AddChar G ℂ) (a : G) : 0 < orderOf (s a) := by
  refine Nat.pos_of_dvd_of_pos ?_ (Fintype.card_pos (α := G))
  rw [orderOf_dvd_iff_pow_eq_one,← s.map_nsmul_eq_pow, card_nsmul_eq_zero];simp

assert_kernel_only packing

end Spectral

end Law

end
end TetraStereo.Four
