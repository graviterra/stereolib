import TetraStereo.Combinatorics.UniversalContactRows
import TetraStereo.Combinatorics.UniversalContactCount

/-!
# The computed representatives are exactly the parity components

Compare the all-zero representative assignment with every other
assignment. Their difference can be chosen freely on the table's
representatives and also on the graph's components. Two vertices
therefore have equal representatives exactly when a forced walk
connects them. This includes paths through hidden vertices.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonCage.Runtime Parity

private theorem test_equal {X : Type} {x y : X} (same : ∀ f : X → Bool, f x = f y) :
    x = y := by
  classical
  simpa using same (fun z => decide (z = y))

private theorem recover (a b d : Bool) (h : (a ^^ d) = ((false ^^ d) ^^ b)) :
    a = b := by decide +revert

private theorem card_range {X Y Z : Type} (f : X → Y) (g : X → Z)
    (same : ∀ x y, f x = f y ↔ g x = g y) :
    Nat.card (Set.range f) = Nat.card (Set.range g) := by
  let pick (a : Set.range f) := Classical.choose a.property
  have hit (a : Set.range f) : f (pick a) = a.val := Classical.choose_spec a.property
  let h : Set.range f → Set.range g := fun a => ⟨g (pick a),pick a,rfl⟩
  refine Nat.card_congr (Equiv.ofBijective h ⟨?_,?_⟩)
  · intro a b eq
    have e : g (pick a) = g (pick b) := congrArg Subtype.val eq
    exact Subtype.ext ((hit a).symm.trans (((same _ _).mpr e).trans (hit b)))
  rintro ⟨_,x,rfl⟩
  let a : Set.range f := ⟨_,x,rfl⟩
  exact ⟨a,Subtype.ext ((same (pick a) x).mp (hit a))⟩

variable {J E : Type} [DecidableEq J]
variable (xs : List J) (es : List E) (i j : E → J) (allow : E → Bool → Meter Bool)
  (full : ∀ x, x ∈ xs) (ok : (rowsM xs es i j allow).out.1 = true)
include full ok

theorem rowsM_connected (x y : J) :
    (readM x (rowsM xs es i j allow).out.2).out.1 =
      (readM y (rowsM xs es i j allow).out.2).out.1 ↔
    Connected es i j (fun e b => (allow e b).out) x y := by
  let t := (rowsM xs es i j allow).out.2
  let A := fun e b => (allow e b).out
  let b₀ := paint t (fun _ => false)
  have sat : Legal es i j A b₀ := rowsM_witness xs es i j allow full ok
  have difference (f : J → Bool) (g : Component es i j A → Bool)
      (h : paint t f = shift b₀ g) (z : J) :
      f (readM z t).out.1 = g (component es i j A z) :=
    recover _ _ (readM z t).out.2 (congrFun h z)
  rw [← component_eq]
  constructor
  · intro eq
    apply test_equal
    intro g
    obtain ⟨_,f,h⟩ := (rowsM_solution xs es i j allow full _).mpr (sat.shifted g)
    exact (difference f g h x).symm.trans ((congrArg f eq).trans (difference f g h y))
  intro eq
  apply test_equal
  intro f
  have sol : Legal es i j A (paint t f) := rowsM_paint xs es i j allow full ok f
  obtain ⟨g,h,_⟩ := (legal_iff sat _).mp sol
  exact (difference f g h.symm x).trans ((congrArg g eq).trans (difference f g h.symm y).symm)

theorem rowsM_count (Live : J → Prop) :
    Nat.card (Set.range (fun x : Subtype Live =>
      (readM x.val (rowsM xs es i j allow).out.2).out.1)) =
    Nat.card (Visible es i j (fun e b => (allow e b).out) Live) := by
  apply card_range _ (fun x : Subtype Live => component es i j (fun e b => (allow e b).out) x.val)
  intro x y
  exact (rowsM_connected xs es i j allow full ok x.val y.val).trans
    (component_eq _ _ _ _ _ _).symm

assert_kernel_only rowsM_connected
assert_kernel_only rowsM_count

end TetraStereo.Combinatorics.Universal.Flip.Fan
