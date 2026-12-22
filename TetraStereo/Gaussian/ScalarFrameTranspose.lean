import TetraStereo.Gaussian.ScalarCopiesBroadcast

/-!
# Graviterra — exchanging the component index with an external copy index

The function model has one internal coordinate for each frame. A tuple
indexed by the frames has a second, external frame index. Transposition
of these two indices is an arithmetic involution on the original vectors.
-/

noncomputable section
namespace Graviterra.Gaussian.Fold

open Function Set Hat Shear ScalarTerms ScalarTable Cycle
variable {I J : Type} [Fintype I] [Nonempty I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}

theorem swap_exists (v : I → V I u hu) (i : I) :
    ∃ x : V I u hu, ∀ d, broadcast u hu d x = broadcast u hu i (v d) := by
  classical
  apply assemble u hu
  exact fun d => broadcast_twice u hu _ _ _

def turn (v : I → V I u hu) (i : I) := (swap_exists v i).choose

theorem read (v : I → V I u hu) (i d : I) :
    broadcast u hu d (turn v i) = broadcast u hu i (v d) :=
  (swap_exists v i).choose_spec d

theorem twice (v : I → V I u hu) : turn (turn v) = v := by
  classical
  funext i
  apply ext_broadcast u hu
  intro d
  rw [read,read]

theorem turn_zero : turn (0 : I → V I u hu) = 0 := by
  classical
  funext i
  apply ext_broadcast u hu
  intro d
  simp only [read,Pi.zero_apply,_root_.map_zero]

theorem turn_add (v w : I → V I u hu) : turn (v+w) = turn v + turn w := by
  classical
  funext i
  apply ext_broadcast u hu
  intro d
  simp only [read,Pi.add_apply,map_add]

def swap (J : Type) : (J × I → V I u hu) →+ (J × I → V I u hu) where
  toFun v := fun p => turn (fun d => v (p.1,d)) p.2
  map_zero' := funext fun p => congrFun turn_zero p.2
  map_add' v w := funext fun p =>
    congrFun (turn_add (fun d => v (p.1,d)) (fun d => w (p.1,d))) p.2

def slice (i : I) (v : J × I → V I u hu) (j : J) := v (j,i)
def row (i : I) (v : J × I → V I u hu) := slice i (swap J v)

theorem swap_twice (v : J × I → V I u hu) : swap J (swap J v) = v :=
  funext fun p => congrFun (twice (fun d => v (p.1,d))) p.2

theorem inspect (v : J × I → V I u hu) (i : I) (j : J) (d : I) :
    broadcast u hu d (row i v j) = broadcast u hu i (v (j,d)) :=
  read _ _ _

theorem by_row {x y : J × I → V I u hu} (h : ∀ i, row i x = row i y) : x = y := by
  have a : swap J x = swap J y := funext fun p => congrFun (h p.2) p.1
  exact (swap_twice x).symm.trans ((congrArg (swap J) a).trans (swap_twice y))

def Uniform (X : V I u hu → V I u hu) : Prop :=
  ∀ i x, broadcast u hu i (X x) = X (broadcast u hu i x)

theorem row_map {X : V I u hu → V I u hu} (h : Uniform X)
    (v : J × I → V I u hu) (i : I) :
    row i (X ∘ v) = X ∘ row i v := by
  classical
  funext j
  apply ext_broadcast u hu
  intro d
  rw [inspect,comp_apply,h,comp_apply,h,inspect]

theorem row_select {K : Type} (f : K → J) (v : J × I → V I u hu) (i : I) :
    row i (select (Prod.map f id) v) = select f (row i v) := rfl

theorem row_zero (i : I) : row i (0 : J × I → V I u hu) = 0 := by
  unfold row
  rw [AddMonoidHom.map_zero]
  rfl

theorem row_add (v w : J × I → V I u hu) (i : I) :
    row i (v+w) = row i v + row i w := by
  unfold row
  rw [map_add]
  rfl

#print axioms twice
#print axioms swap_twice
#print axioms by_row
#print axioms row_map
#print axioms row_add

end Graviterra.Gaussian.Fold
end
