import TetraStereo.Combinatorics.UniversalGaugeTripodColor

/-!
# Three-color feasibility with a supplied four-coloring

For a directed edge u → v introduce three labels c, a, b. Both u and c
are adjacent to a and b, which are adjacent to one another. With three
colors this forces c to take the color of u. The remaining edge c → v
imposes the original inequality. With four colors a fixed assignment
always works, even for an original self-loop. No symmetry of the input
relation is needed.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod

variable {I A : Type}

/-- The auxiliary triple may be keyed by an edge or shared at its source. -/
abbrev Bundle (I A : Type) := I ⊕ (A × Color)

def palette : Bundle I A → Fin 4
  | .inl _ => 0
  | .inr (_,k) => k.succ

def extendColor (source : A → I) (f : I → Color) : Bundle I A → Color
  | .inl u => f u
  | .inr (t,k) => f (source t) + k

def links (u : I) (t : A) : List (Bundle I A × Bundle I A) :=
  [(.inl u,.inr (t,1)),(.inl u,.inr (t,2)),
   (.inr (t,0),.inr (t,1)),(.inr (t,0),.inr (t,2)),
   (.inr (t,1),.inr (t,2))]

theorem palette_links (u : I) (t : A) :
    ∀ x y, (x,y) ∈ links u t → palette x ≠ palette y := by
  intro x y mem
  simp only [links,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [palette] <;> decide

theorem extend_links (source : A → I) (f : I → Color) (t : A) :
    ∀ x y, (x,y) ∈ links (source t) t → extendColor source f x ≠ extendColor source f y := by
  have more : ∀ z : Color, z ≠ z+1 ∧ z ≠ z+2 ∧ z+1 ≠ z+2 := by decide +kernel
  obtain ⟨one,two,both⟩ := more (f (source t))
  intro x y mem
  simp only [links,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [extendColor,add_zero] <;> assumption

theorem forced_clone (f : Bundle I A → Color) (u : I) (t : A)
    (h : ∀ x y, (x,y) ∈ links u t → f x ≠ f y) : f (.inl u) = f (.inr (t,0)) := by
  have force : ∀ a b x y : Color, x ≠ a → x ≠ b → y ≠ a → y ≠ b → a ≠ b → x = y := by
    decide +kernel
  apply force (f (.inr (t,1))) (f (.inr (t,2))) <;> apply h <;> simp [links]

abbrev J (I : Type) := Bundle I (I × I)

def four (x : J I) : Fin 4 := palette x

def gadget (p : I × I) : List (J I × J I) :=
  links p.1 p ++ [(.inr (p,0),.inl p.2)]

def liftGraph (E : I → I → Prop) (x y : J I) :=
  ∃ i j, E i j ∧ (x,y) ∈ gadget (i,j)

def liftEdges (es : List (I × I)) := es.flatMap gadget

theorem four_proper (E : I → I → Prop) : ∀ x y, liftGraph E x y → four x ≠ four y := by
  rintro x y ⟨i,j,_,mem⟩
  rcases List.mem_append.mp mem with l|r
  · exact palette_links i (i,j) x y l
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp r)
  simp only [four,palette]
  decide

theorem lift_iff (E : I → I → Prop) : Colorable (liftGraph E) ↔ Colorable E := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨fun i => f (.inl i),?_⟩
    intro i j edge
    have guard (x y) (mem : (x,y) ∈ links i (i,j)) : f x ≠ f y :=
      h x y ⟨i,j,edge,List.mem_append.mpr (.inl mem)⟩
    dsimp only
    rw [forced_clone f i (i,j) guard]
    exact h _ _ ⟨i,j,edge,List.mem_append.mpr (.inr List.mem_cons_self)⟩
  rintro ⟨f,h⟩
  refine ⟨extendColor Prod.fst f,?_⟩
  rintro x y ⟨i,j,edge,mem⟩
  rcases List.mem_append.mp mem with l|r
  · exact extend_links Prod.fst f (i,j) x y l
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp r)
  simpa only [extendColor,add_zero] using h i j edge

theorem relation_lift (es : List (I × I)) :
    relation (liftEdges es) = liftGraph (relation es) := by
  funext x y
  exact propext (by simp only [relation,liftEdges,liftGraph,List.mem_flatMap,Prod.exists])

theorem liftEdges_length (es : List (I × I)) : (liftEdges es).length = 6*es.length := by
  induction es with
  | nil => rfl
  | cons p es ih =>
    unfold liftEdges at *
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
      show (gadget p).length = 6 from rfl]
    omega

theorem liftEdges_iff (es : List (I × I)) :
    Colorable (relation (liftEdges es)) ↔ Colorable (relation es) := by
  rw [relation_lift,lift_iff]

theorem four_edges (es : List (I × I)) :
    ∀ x y, relation (liftEdges es) x y → four x ≠ four y := by
  rw [relation_lift]
  exact four_proper _

assert_kernel_only palette_links
assert_kernel_only extend_links
assert_kernel_only forced_clone
assert_kernel_only four_proper
assert_kernel_only lift_iff
assert_kernel_only relation_lift
assert_kernel_only liftEdges_length
assert_kernel_only liftEdges_iff
assert_kernel_only four_edges
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
