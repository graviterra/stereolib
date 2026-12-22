import TetraStereo.Combinatorics.FourLawRUMoment
import TetraStereo.Combinatorics.FourLawRSNineOrbit
import TetraStereo.Combinatorics.FourTransport

/-! Affine-invariant weights on ordered six-tuples can be lifted to exact
integer representatives before reduction to the prime field. -/
namespace TetraStereo.Four.Completion
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
open Law.Spectral Law.Spectral.Select
variable {p : ℕ} [Fact p.Prime]

abbrev Six (F : Type) := (F × F) × (F × F) × (F × F)

def sites (z : Six (ZMod p)) : Finset (ZMod p) :=
  {z.1.1,z.1.2,z.2.1.1,z.2.1.2,z.2.2.1,z.2.2.2}

def tuples (A : Finset (ZMod p)) :=
  (A ×ˢ A) ×ˢ (A ×ˢ A) ×ˢ (A ×ˢ A)

def move (a : ZMod p) (u : (ZMod p)ˣ) : Equiv.Perm (Six (ZMod p)) :=
  let e := Equiv.prodCongr (gridPerm a u) (gridPerm a u)
  Equiv.prodCongr e (Equiv.prodCongr e e)

def lifted (W : Six (ZMod p) → ZMod p) (x : ZMod p → Bool) : ℕ :=
  ∑ z ∈ tuples (ones x), (W z).val

theorem lifted_order (W : Six (ZMod p) → ZMod p) :
    Order raw 6 (fun x => (lifted W x : ℝ)) := by
  have card (z : Six (ZMod p)) : (sites z).card ≤ 6 := by
    unfold sites
    have step {n : ℕ} (a : ZMod p) (s : Finset (ZMod p)) (h : s.card ≤ n) :
        (insert a s).card ≤ n+1 := (card_insert_le _ _).trans (by omega)
    apply step; apply step; apply step; apply step; apply step; simp
  have h : Order raw 6 (fun x => ∑ z, (W z).val * allUp (sites z) x) :=
    Order.sum' (f := fun z x => ((W z).val : ℝ) * allUp (sites z) x) _
      (fun z => (Order.const _).mul ((match_order (sites z)).raise (card z)))
  have e (x : ZMod p → Bool) : (lifted W x : ℝ) =
      ∑ z, (W z).val * allUp (sites z) x := by
    have t : tuples (ones x) = univ.filter (fun z => sites z ⊆ ones x) := by
      ext z
      simp only [tuples,mem_product,mem_filter,mem_univ,true_and,sites,insert_subset_iff,
        singleton_subset_iff]
      tauto
    rw [lifted,t,Nat.cast_sum,sum_filter]
    apply sum_congr rfl
    intro z _
    rw [Nine.indicator]
    split <;> simp
  simp_rw [e]
  exact h

theorem transfer {x y : ZMod p → Bool} (tie : Tie6 x y)
    (W : Six (ZMod p) → ZMod p) (inv : ∀ a u z, W (move a u z) = W z) :
    (∑ z ∈ tuples (ones x), W z) = ∑ z ∈ tuples (ones y), W z := by
  have e : lifted W x = lifted W y := by
    have h := Spacing.oriented (by decide : Even 6) tie.same tie.ub tie.eq (lifted_order W)
    apply Nat.cast_injective (R := ℝ)
    apply h
    intro a u v
    apply congrArg (Nat.cast (R := ℝ))
    apply Finset.sum_equiv (move a u)
    · intro z
      simp [tuples,move,ones,step,gridPerm]
    exact fun z _ => congrArg ZMod.val (inv a u z).symm
  have h := congrArg (fun n : ℕ => (n : ZMod p)) e
  simpa only [lifted,Nat.cast_sum,ZMod.natCast_zmod_val] using h

assert_kernel_only transfer
end
end TetraStereo.Four.Completion
