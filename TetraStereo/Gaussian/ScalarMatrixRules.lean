import TetraStereo.Gaussian.ScalarGenerated

/-!
# Graviterra — all finite rational images, preimages and sums

The minimal signature used for the lifting argument already permits the
full rational matrix calculus in every finite arity, including empty arities.
-/

noncomputable section
namespace Graviterra.ScalarMatrixRules

open Function Set ScalarTerms ScalarWitness ScalarTable
variable {V I J : Type} [AddCommGroup V] [Module ℚ V] {D : Old V}
  [Fintype I] [Fintype J] {f g : (I → V) → V}

def Form (D : Old V) (f : (I → V) → V) : Prop :=
  D.has {u : Option I → V | f (u ∘ some) = u none}

omit [Module ℚ V] in
theorem form_zero (D : Old V) : Form D (fun _ : I → V => 0) :=
  D.sub (fun b : Bool => if b then some (none : Option I) else none) D.diag

variable (lin : WithLinear D ℚ)
include lin

theorem form_one (i : I) (a : ℚ) : Form D (fun v : I → V => a • v i) :=
  D.pull (fun b : Bool => if b then none else some i) (lin.scalar a)

theorem form_add (hf : Form D f) (hg : Form D g) :
    Form D (fun v => f v + g v) := by
  let s : Bool → (Option I → Option I ⊕ Bool) :=
    fun b => plug (Sum.inl ∘ some) (Sum.inr b)
  let p : Option Bool → Option I ⊕ Bool := plug Sum.inr (Sum.inl none)
  have h := D.project (I := Option I) (J := Bool) (D.cap (D.pull (s false) hf)
    (D.cap (D.pull (s true) hg) (D.pull p lin.sum)))
  unfold Form
  convert h using 1
  ext v
  change f (v ∘ some) + g (v ∘ some) = v none ↔ ∃ w : Bool → V,
    f (v ∘ some) = w false ∧ g (v ∘ some) = w true ∧ w false + w true = v none
  constructor
  · exact fun h => ⟨ScalarLift.pair _ _,rfl,rfl,h⟩
  rintro ⟨w,e,r,t⟩
  rwa [e,r]

theorem form_sum (a : I → ℚ) (s : Finset I) :
    Form D (fun v : I → V => ∑ i ∈ s, a i • v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using form_zero (I := I) D
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact form_add lin (form_one lin i _) ih

def matrix (a : J → I → ℚ) (v : I → V) : J → V := fun j => ∑ i, a j i • v i

theorem matrix_graph (a : J → I → ℚ) : D.has (plot (matrix (V := V) a)) := by
  let m (j : J) : Option I → I ⊕ J := plug Sum.inl (.inr j)
  have h := D.all (fun j : J => {v : I ⊕ J → V |
    (∑ i, a j i • v (.inl i)) = v (.inr j)}) (fun j => D.pull (m j) (form_sum lin (a j) .univ))
  convert h using 1
  ext v
  change v ∘ Sum.inr = matrix a (v ∘ Sum.inl) ↔ _
  rw [eq_comm,funext_iff]
  rfl

omit lin [Module ℚ V] in
theorem map_image {φ : (I → V) → (J → V)} (hφ : D.has (plot φ))
    {P : Set (I → V)} (hp : D.has P) : D.has (φ '' P) := by
  have h := D.project (I := J) (J := I) (D.cap (D.pull Sum.swap hφ)
    (D.pull Sum.inr hp))
  convert h using 1
  ext u
  change (∃ v ∈ P, φ v = u) ↔ ∃ v, u = φ v ∧ v ∈ P
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,rfl,hv⟩
  rintro ⟨v,he,hv⟩
  exact ⟨v,hv,he.symm⟩

omit lin [Module ℚ V] in
theorem map_preimage {φ : (I → V) → (J → V)} (hφ : D.has (plot φ))
    {Q : Set (J → V)} (hq : D.has Q) : D.has (φ ⁻¹' Q) := by
  have h := D.project (I := I) (J := J) (D.cap hφ (D.pull Sum.inr hq))
  convert h using 1
  ext v
  change φ v ∈ Q ↔ ∃ w, w = φ v ∧ w ∈ Q
  simp

theorem image (a : J → I → ℚ) {P : Set (I → V)} (hp : D.has P) :
    D.has (matrix a '' P) := map_image (matrix_graph lin a) hp

theorem preimage (a : J → I → ℚ) {Q : Set (J → V)} (hq : D.has Q) :
    D.has (matrix a ⁻¹' Q) := map_preimage (matrix_graph lin a) hq

theorem sum {P Q : Set (I → V)} (hp : D.has P) (hq : D.has Q) :
    D.has (plus P Q) := by
  let x : I → I ⊕ (I ⊕ I) := fun i => .inr (.inl i)
  let y : I → I ⊕ (I ⊕ I) := fun i => .inr (.inr i)
  let s (i : I) : Option Bool → I ⊕ (I ⊕ I) :=
    plug (fun b => if b then y i else x i) (.inl i)
  have h := D.project (I := I) (J := I ⊕ I) (D.cap (D.pull x hp) (D.cap (D.pull y hq)
    (D.all (fun i : I => {v | v (x i) + v (y i) = v (.inl i)})
      (fun i => D.pull (s i) lin.sum))))
  convert h using 1
  ext u
  change (∃ v ∈ P, ∃ w ∈ Q, v + w = u) ↔ ∃ t : I ⊕ I → V,
    t ∘ Sum.inl ∈ P ∧ t ∘ Sum.inr ∈ Q ∧ ∀ i, t (.inl i) + t (.inr i) = u i
  exact ⟨fun ⟨v,hv,w,hw,e⟩ => ⟨Sum.elim v w,hv,hw,congrFun e⟩,
    fun ⟨_,hv,hw,e⟩ => ⟨_,hv,_,hw,funext e⟩⟩

#print axioms matrix_graph
#print axioms image
#print axioms preimage
#print axioms sum

end Graviterra.ScalarMatrixRules
end
