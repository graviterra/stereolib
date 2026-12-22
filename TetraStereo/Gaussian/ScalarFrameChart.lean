import TetraStereo.Gaussian.ScalarFrameTests
import TetraStereo.Gaussian.ScalarCopiesChart

/-!
# Graviterra — one coordinate change for all the amplified predicates

Use the same chart of the function space for every predicate, then
transpose. This identifies an individual vector with a block of vectors.
An arithmetic operator commuting with broadcasts acts diagonally in
these coordinates. The broadcasts themselves become coordinate copies.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Hat.FiniteCopies Shear ScalarTerms ScalarTable Cycle
variable {I J : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} (c : Chart (model I u hu) I)

local notation "W" => V I u hu

def expand (x : W) := turn (c.out x)

theorem expand_bij : Bijective (expand c) := (show Involutive
    (turn (I := I) (u := u) (hu := hu)) from twice).bijective.comp c.bij

theorem expand_add (x y : W) : expand c (x+y) = expand c x + expand c y := by
  have e : c.out (x+y) = c.out x + c.out y := by
    funext i
    exact ((c.read (ranks _).add (ScalarWitness.plug (ScalarLift.pair x y) (x+y))).mp rfl i).symm
  rw [expand,e,turn_add]
  rfl

def blocks : W ≃+ (I → W) where
  toEquiv := Equiv.ofBijective (expand c) (expand_bij c)
  map_add' := expand_add c

theorem blocks_broadcast (i : I) (x : W) :
    blocks c (broadcast u hu i x) = (fun _ => blocks c x i) := by
  classical
  funext j
  apply ext_broadcast u hu
  intro d
  change broadcast u hu d (turn (c.out (broadcast u hu i x)) j) =
    broadcast u hu d (turn (c.out x) i)
  rw [read,read,c.natural _ (broadcast_graph u hu i),broadcast_twice]

variable {X : V I u hu → V I u hu}

theorem blocks_uniform (h : Uniform X) (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph X))
    (x : W) : blocks c (X x) = X ∘ blocks c x := by
  classical
  funext i
  apply ext_broadcast u hu
  intro d
  change broadcast u hu d (turn (c.out (X x)) i) =
    broadcast u hu d (X (turn (c.out x) i))
  rw [read,c.natural X hx,h,h,read]

def spread (v : J → W) (p : J × I) := blocks c (v p.1) p.2

theorem row_spread (v : J → W) (i : I) :
    row i (spread c v) = (fun j => c.out (v j) i) :=
  funext fun j => congrFun (twice (c.out (v j))) i

theorem mem_spread [Fintype J] {P : Set (J → V I u hu)}
    (hp : (ambient (model I u hu)).alg.has P) (v : J → W) :
    spread c v ∈ amp P ↔ v ∈ P := by
  change (∀ i, row i (spread c v) ∈ P) ↔ _
  simp only [row_spread]
  exact (c.read hp v).symm

#print axioms expand_bij
#print axioms expand_add
#print axioms blocks_broadcast
#print axioms blocks_uniform
#print axioms row_spread
#print axioms mem_spread

end Graviterra.Gaussian.Fold
end
