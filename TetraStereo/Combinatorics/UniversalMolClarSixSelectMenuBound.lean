import TetraStereo.Combinatorics.UniversalMolClarSixSelectMenuChart
import TetraStereo.Combinatorics.UniversalMolClarCounts

/-! # Fixed menus after every real product observation
-/
namespace TetraStereo.Clar.Six.Menu
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

open Matching Support
variable {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T] {E : I → I → Prop}

def separates (E : I → I → Prop) (L : T → Reading (Bits I)) :=
  ∀ f g : Bits I → ℂ, Drawn E (vector f) → Drawn E (vector g) →
    energy (vector f) = 1 → energy (vector g) = 1 → SameZ (vector f) (vector g) →
    Six.Products (vector f) (vector g) →
    (∀ j, L j (gram (vector f)) = L j (gram (vector g))) → gram (vector f) = gram (vector g)

theorem scalar_bound (c : Chart E) {L : T → Reading (Bits I)} (h : separates E L) :
    Fintype.card (Drawing E) - 1 ≤ Fintype.card T := by
  by_contra! n
  obtain ⟨f,g,d,e,r,z,p,_,o⟩ := matching c (fun _ : Empty => 0) L
    (by simpa [charge] using n)
  exact r.different (h f g d e r.left r.right z p o)

def threshold (n : ℕ) := n-1+(n-1)/2

theorem rank_one (c : Chart E) {A : T → Bits I → ℂ}
    (h : separates E (fun i => readout (A i))) :
    threshold (Fintype.card (Drawing E)) ≤ Fintype.card T := by
  by_contra! n
  obtain ⟨f,g,d,e,r,z,p,o,_⟩ := matching c A (fun _ : Empty => 0)
    (by simp only [charge,Fintype.card_eq_zero];unfold threshold at n;omega)
  exact r.different (h f g d e r.left r.right z p fun j => by
    rw [readout_score,readout_score,o])

def flattened (W : Product.Row (Sites I)) (s : Bits I) := ∏ i, W i (s i)

theorem products_bound (c : Chart E) {W : T → Product.Row (Sites I)}
    (h : separates E (fun i => Six.probe (Product.effect (W i)))) :
    threshold (Fintype.card (Drawing E)) ≤ Fintype.card T :=
  rank_one c (A := fun i => flattened (W i)) h

theorem patch_scalar {L : T → Reading (Bits Patch50.Idx)} (h : separates Patch50.G.edge L) :
    679 ≤ Fintype.card T := by
  have t := scalar_bound Patch50.chart h
  rw [Patch50.drawings] at t
  exact t

theorem patch_rank_one {A : T → Bits Patch50.Idx → ℂ}
    (h : separates Patch50.G.edge (fun i => readout (A i))) :
    1018 ≤ Fintype.card T := by
  have t := rank_one Patch50.chart h
  rw [Patch50.drawings] at t
  exact t

assert_kernel_only scalar_bound
assert_kernel_only rank_one
assert_kernel_only products_bound
assert_kernel_only patch_scalar
assert_kernel_only patch_rank_one
end
end TetraStereo.Clar.Six.Menu
