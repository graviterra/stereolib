import TetraStereo.Gaussian.ScalarErrors
import TetraStereo.Gaussian.ScalarDirect

/-!
# Graviterra — the specialization profile is independent of the orbit

The definition compares ranks in all finite one-operator tests.
Equality with a generic profile is membership in a single class.
Every orbit over the same ordinary action supplies the same profile.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets
variable {V E I J K : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {D : Old V} {C : E → V →+ V} {q q' : ℕ → E}
  {U U' : ℕ → V →+ V} {X Y Z : V →+ V}

def Agrees (S : Space V κ) (D : Old V) (X Y : V →+ V) : Prop :=
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → V)}, D.has P →
    ∀ (i o : J → I) (k : K → I), score S P i o k X = score S P i o k Y

theorem Agrees.refl (S : Space V κ) (D : Old V) (X : V →+ V) : Agrees S D X X :=
  fun {_ _ _} [_] [_] [_] {_} _ _ _ _ => rfl

theorem Agrees.symm (h : Agrees S D X Y) : Agrees S D Y X :=
  fun {_ _ _} [_] [_] [_] {_} hp i o k => (h hp i o k).symm

theorem Agrees.trans (h : Agrees S D X Y) (h' : Agrees S D Y Z) : Agrees S D X Z :=
  fun {_ _ _} [_] [_] [_] {_} hp i o k => (h hp i o k).trans (h' hp i o k)

theorem unique_reference (r : E → ℝ) (f : ℕ → E) (hf : Injective f)
    {a b h l : ℝ} (ha : ∀ s : Finset E, (∑ c ∈ s, |r c - a|) ≤ h)
    (hb : ∀ s : Finset E, (∑ c ∈ s, |r c - b|) ≤ l) : a = b := by
  classical
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨n,hn⟩ := exists_nat_gt ((h + l) / |a - b|)
  let s := (Finset.range n).image f
  have hh : (∑ _c ∈ s, |a - b|) ≤ h + l := by
    apply le_trans _ (add_le_add (ha s) (hb s))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro c _
    rw [abs_sub_comm (r c) a]
    exact abs_sub_le _ _ _
  simp only [s,Finset.sum_const,nsmul_eq_mul,Finset.card_image_of_injective _ hf,
    Finset.card_range] at hh
  exact (not_lt_of_ge hh) ((div_lt_iff₀ pos).mp hn)

variable (M : Setup H D C q U)
include M

theorem Setup.agrees (N : Setup H D C q' U') : Agrees S D (U 0) (U' 0) := by
  intro I J K _ _ _ P hp i o k
  exact unique_reference (fun c => score S P i o k (C c)) q M.inj
    (M.errors i o k hp) (N.errors i o k hp)

/-- Equality with the generic profile can be checked using only finite
sums of ranks at ordinary parameters. -/
theorem Setup.numerical :
    Agrees S D (U 0) X ↔
    ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {P : Set (I → V)}, D.has P →
      ∀ (i o : J → I) (k : K → I) (s : Finset E),
        (∑ c ∈ s, |score S P i o k (C c) - score S P i o k X|) ≤ S.G.d (select i '' P) := by
  constructor
  · intro a I J K _ _ _ P hp i o k s
    rw [← a hp i o k]
    exact M.errors i o k hp s
  intro f I J K _ _ _ P hp i o k
  exact unique_reference (fun c => score S P i o k (C c)) q M.inj
    (M.errors i o k hp) (f hp i o k)

#print axioms unique_reference
#print axioms Setup.agrees
#print axioms Setup.numerical

end Graviterra.ScalarTable
end
