import TetraStereo.Combinatorics.UniversalSpinReconstruction
import TetraStereo.Combinatorics.UniversalSpinCasimir
import TetraStereo.Combinatorics.UniversalSpinGround
import TetraStereo.Combinatorics.UniversalSpinBinary
import TetraStereo.Combinatorics.UniversalSpinDecoderSize

/-!
# From the integer lattice to quantum ground-state symmetry

For arbitrary finite spin-half networks we instantiate everything:
the configuration space, site action, Pauli operators, spin square,
real exchange couplings, the minimum energy, and the sign-row graph.
The input test uses no spectral data or quantum vectors. See
docs/papers/spin-symmetry-return/lattice-reconstruction.md.
-/
noncomputable section
namespace TetraStereo.Combinatorics.SpinReturn.Lattice.Network
open Equiv Module LinearMap HalfSpin Binary
variable {I P X Y G : Type} [Fintype I] [DecidableEq I]
  [Fintype P] [Fintype X] [Fintype Y] (B : Blocks I P X Y)

abbrev Coupling (I : Type) := I → I → ℝ

/-- On undirected networks use half of each exchange in each orientation. -/
def bonds (J : Coupling I) : Expansion I (Term I) :=
  ⟨exchangeWeight fun i j => (J i j : ℂ), word⟩

def spin (I : Type) [DecidableEq I] : Expansion I (Term I) := ⟨weight,word⟩

def H (J : Coupling I) := exchange (basis I) (fun i j => (J i j : ℂ))

theorem symmetric (J : Coupling I) : (H J).IsSymmetric :=
  exchange_hermitian (basis I) (action I) (act I) (unitary I) J

def energy (J : Coupling I) := (bottom_exists (H J) (symmetric J)).choose

theorem lowest (J : Coupling I) : Bottom (H J) (energy J) :=
  (bottom_exists (H J) (symmetric J)).choose_spec

theorem hsum (J : Coupling I) :
    H J = ∑ j, (bonds J).w j • action I ((bonds J).p j) :=
  exchange_sum (basis I) (action I) (act I) _

variable [Group G] (site : G →* Perm I)

def SymmetricWeights (J : Coupling I) : Prop :=
  ∀ g i j, J (site g i) (site g j) = J i j

def system (J : Coupling I) (h : SymmetricWeights site J) :
    Snapshot (casimir (basis I)) ((action I).comp site) where
  op := H J
  energy := energy J
  hermitian := symmetric J
  lowest := lowest J
  spin := exchange_commute (basis I) (action I) (act I) _
  invariant g := (exchange_invariant (basis I) (action I) (act I) _
    (site g) (fun i j => congrArg Complex.ofReal (h g i j))).symm

/-- Every group element acts on the **entire** ground eigenspace.
The identity gives the dimension, even at a degenerate minimum. -/
def character (J : Coupling I) (h : SymmetricWeights site J) (g : G) :=
  trace ℂ (Module.End.eigenspace (H J) (energy J))
    (levelAction (H J) (energy J) ((action I).comp site) (system site J h).invariant g)

/-- The scalar graph built solely from quotient orders and the exchange
weights is precisely the graph of the energy and character. -/
theorem reconstruct_character (J : Coupling I) (h : SymmetricWeights site J)
    (g : G) (E z : ℂ) :
    (bonds J).characterAt B (site g) E z ↔
    E = energy J ∧ character site J h g = z := by
  have inv : Commute (H J) (action I (site g)) := (system site J h).invariant g
  rw [Expansion.character_iff B (basis I) (action I) (act I) (bonds J)
    (H J) (hsum J) (symmetric J) (site g) inv, bottom_eq (lowest J)]
  constructor <;> rintro ⟨rfl,eq⟩ <;> exact ⟨rfl,eq⟩

/-- Equivalent ground representations exactly when the two reconstructed
graphs have the same character values. Their energies may differ. -/
def sameData (J K : Coupling I) :=
  ∀ (g : G) (z : ℂ), (∃ E, (bonds J).characterAt B (site g) E z) ↔
    ∃ E, (bonds K).characterAt B (site g) E z

variable [Fintype G]

theorem same_iff (J K : Coupling I) (hj : SymmetricWeights site J)
    (hk : SymmetricWeights site K) :
    sameData B site J K ↔
    SameSymmetry (H J) (energy J) ((action I).comp site) (system site J hj).invariant
      (H K) (energy K) (system site K hk).invariant := by
  rw [level_iff _ _ _ _ _ _ _ (symmetric J) (symmetric K)]
  simp only [sameData, reconstruct_character B site J hj, reconstruct_character B site K hk,
    exists_eq_left]
  have eq (T) (ht : SymmetricWeights site T) (g : G) :
      reading (H T) (energy T) (((action I).comp site) g) = character site T ht g :=
    reading_restrict _ _ (symmetric T) _ ((system site T ht).invariant g)
  simp only [eq J hj,eq K hk]
  exact ⟨fun h g => (h g _).mpr rfl, fun h g _ => by rw [h g]⟩

/-- No return premise, input eigenvalues, projector, group characters,
or assumptions on multiplicities. The chosen spin-square label may be
absent. For spin S use s = S(S+1). -/
theorem reconstruct_return
    (J K L : Coupling I) (hj : SymmetricWeights site J)
    (hk : SymmetricWeights site K) (hl : SymmetricWeights site L) (s : ℂ) :
    detected B (spin I) (bonds J) (bonds K) (bonds L) site s ↔
    Concealed (system site J hj) (system site K hk) (system site L hl) s :=
  reconstruction B (basis I) (action I) (act I)
    (system site J hj) (system site K hk) (system site L hl)
    (casimir_hermitian (basis I) (action I) (act I) (unitary I))
    (spin I) (bonds J) (bonds K) (bonds L) site (fun _ => rfl)
    (casimir_sum (basis I) (action I) (act I)) (hsum J) (hsum K) (hsum L) s

/-- Every finite site set has a realization without padding. -/
theorem all_sites
    (J K L : Coupling I) (hj : SymmetricWeights site J)
    (hk : SymmetricWeights site K) (hl : SymmetricWeights site L) (s : ℂ) :
    detected (Blocks.standard I Empty) (spin I) (bonds J) (bonds K) (bonds L) site s ↔
    Concealed (system site J hj) (system site K hk) (system site L hl) s :=
  reconstruct_return _ site J K L hj hk hl s

theorem eight_order (g : Perm (Fin 8)) :
    Nat.card (Classes (decoder32.edges g)) = 2 ^ cycles g * 16 := by
  rw [decoder32.order, Fintype.card_fin]
  rfl

/-- The exact 32+32 sign decoder, with four unused marks. -/
theorem eight_sites (r : G →* Perm (Fin 8)) (J K L : Coupling (Fin 8))
    (hj : SymmetricWeights r J) (hk : SymmetricWeights r K) (hl : SymmetricWeights r L)
    (s : ℂ) :
    detected decoder32 (spin (Fin 8)) (bonds J) (bonds K) (bonds L) r s ↔
    Concealed (system r J hj) (system r K hk) (system r L hl) s :=
  reconstruct_return decoder32 r J K L hj hk hl s

assert_kernel_only reconstruct_character
assert_kernel_only same_iff
assert_kernel_only reconstruct_return
assert_kernel_only all_sites
assert_kernel_only eight_order
assert_kernel_only eight_sites

end TetraStereo.Combinatorics.SpinReturn.Lattice.Network
