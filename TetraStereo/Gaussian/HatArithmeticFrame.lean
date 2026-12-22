import TetraStereo.Gaussian.HatArithmeticDiagonal

/-!
# Graviterra — finite scalar equations from a natural change of coordinates

A vector and a scalar functional pairing to one suffice to recover an
ordinary scalar matrix from any change of coordinates commuting with
all endomorphisms. A diagonal form with each factor the kernel of a
scalar therefore gives a presentation with one equation per coordinate.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Extension

variable {R V I : Type} [CommRing R] [AddCommGroup V] [Module R V] [Fintype I]

theorem Tests.dual (H : Tests R R) (x : V) (a : R) (h : ∀ c : R, c • x = 0 → c*a = 0) :
    ∃ l : V →ₗ[R] R, l x = a := by
  let L := LinearMap.id (R := R) (M := R)
  let P := LinearMap.range ((L.smulRight x).prod (L.smulRight a))
  have hp : Single P := by
    rintro z ⟨c,hc⟩
    have hz : c*a = z := congrArg Prod.snd hc
    exact hz.symm.trans (h c (congrArg Prod.fst hc))
  obtain ⟨l,hl⟩ := H.graph_extension hp
  refine ⟨l,hl x a ⟨1,?_⟩⟩
  change ((1:R) • x,(1:R)*a) = _
  rw [one_smul,one_mul]

def Equations (R : Type) [CommRing R] [Module R V] (P : Set (I → V)) : Prop :=
  ∃ A : I → I → R, ∀ y, y ∈ P ↔ ∀ i, row y (A i) = 0

theorem Equations.invariant {P : Set (I → V)} (h : Equations R P) : Invariant R P := by
  obtain ⟨A,ha⟩ := h
  intro T y hy
  apply (ha _).mpr
  intro i
  rw [row_comp,(ha y).mp hy i,map_zero]

theorem matrix_of_natural (u : V) (l : V →ₗ[R] R) (hu : l u = 1)
    (E : (I → V) ≃ₗ[R] (I → V)) (h : Natural E) :
    ∃ A : I → I → R, ∀ x i, E x i = row x (A i) := by
  classical
  let e : I → I → V := fun j i => if i = j then u else 0
  refine ⟨fun i j => l (E (e j) i),?_⟩
  intro x i
  let T : I → Module.End R V := fun j => l.smulRight (x j)
  have he : x = ∑ j, T j ∘ e j := by
    funext k
    rw [Finset.sum_apply,Finset.sum_eq_single k]
    · simp [T,e,hu]
    · intro j _ hj
      simp [e,Ne.symm hj]
    exact fun hk => (hk (Finset.mem_univ _)).elim
  calc
    E x i = E (∑ j, T j ∘ e j) i := congrArg (fun v => E v i) he
    _ = ∑ j, T j (E (e j) i) := by
      rw [map_sum,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      exact congrFun (h (T j) (e j)) i
    _ = _ := rfl

theorem finite_of_diagonal (u : V) (l : V →ₗ[R] R) (hu : l u = 1)
    (E : (I → V) ≃ₗ[R] (I → V)) (h : Natural E)
    (P : Set (I → V)) (b : I → R)
    (he : ∀ y, y ∈ P ↔ ∀ i, b i • E y i = 0) : Equations R P := by
  obtain ⟨A,hA⟩ := matrix_of_natural u l hu E h
  refine ⟨fun i => b i • A i,fun y => ?_⟩
  rw [he]
  exact forall_congr' fun i => by rw [hA,map_smul]

#print axioms Tests.dual
#print axioms Equations.invariant
#print axioms matrix_of_natural
#print axioms finite_of_diagonal

end Graviterra.Hat.Arithmetic.Extension
