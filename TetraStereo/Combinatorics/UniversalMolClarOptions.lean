import TetraStereo.Combinatorics.UniversalMolClarPin

/-! # Small certificates for the allowed partners of a double -/
namespace TetraStereo.Clar.Packed
open Masks Matching
variable {n : ℕ} {g : Patch (Fin n)} {E : Fin n → Fin n → Prop}

def fingerprint (P : Drawing E) := encode P.val

theorem fingerprint_inj : Function.Injective (fingerprint (E := E)) := by
  intro P Q e
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have h := (Masks.bit P.val i (P.val i)).mpr rfl
  unfold fingerprint at e
  rw [e] at h
  exact ((Masks.bit Q.val i (P.val i)).mp h).symm

theorem pair_eq {P Q R S : Drawing E} :
    duo P Q = duo R S ↔ both P.val Q.val = both R.val S.val :=
  ⟨fun h => both_eq.mpr (congrArg Subtype.val h),fun e => Subtype.ext (both_eq.mp e)⟩

def admits (a : List Token) (b : ℕ) (choices : List ℕ) :=
  a.all fun t => (t.1 ||| b) != b || choices.contains t.1

theorem tested {a : List Token} {w : Tests n} {P Q : Drawing g.edge}
    {L : List (Drawing g.edge)} (t : tokens g w = a)
    (h : admits a (both P.val Q.val) (L.map fingerprint) = true) : Options P Q L := by
  intro x y e
  have k : token w x.val ∈ a := t ▸ mem_token.mpr ⟨x,rfl⟩
  have r : (encode x.val ||| both P.val Q.val) = both P.val Q.val := by
    rw [←pair_eq.mp e]
    simp [both]
  have b := List.all_eq_true.mp h _ k
  simp [token,r] at b
  obtain ⟨d,pd,hd,eq⟩ := b
  exact (show (⟨d,pd⟩ : Drawing g.edge) = x from fingerprint_inj eq) ▸ hd

assert_kernel_only tested
end TetraStereo.Clar.Packed
