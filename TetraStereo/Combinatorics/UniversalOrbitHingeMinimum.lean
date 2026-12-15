import TetraStereo.Combinatorics.UniversalOrbitGeometryClasses
import Mathlib.Topology.Order.IntermediateValue

/-!
# A lower bound on the number of sites for bypassing the achiral locus

With at most four fixed labels the vanishing of one determinant
certifies global achirality. The argument applies to every continuous
family on a preconnected domain. It needs no metric constraints,
no distinctness condition and no differentiability hypothesis.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

variable {x y z w : ℝ}

open HexagonCage

private theorem all_zero {u v w : V} (e : det u v w = 0)
    {i j k : V} (a : i = 0 ∨ i = u ∨ i = v ∨ i = w)
    (b : j = 0 ∨ j = u ∨ j = v ∨ j = w)
    (c : k = 0 ∨ k = u ∨ k = v ∨ k = w) : det i j k = 0 := by
  have r (p q : V) : det p p q = 0 := by simp [det]; ring
  have s (p q : V) : det p q p = 0 := by simp [det]; ring
  have t (p q : V) : det p q q = 0 := by simp [det]; ring
  have f (p q : V) : det 0 p q = 0 := by simp [det]
  have g (p q : V) : det p 0 q = 0 := by simp [det]
  have h (p q : V) : det p q 0 = 0 := by simp [det]
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl <;>
    rcases c with rfl|rfl|rfl|rfl <;> try simp only [r,s,t,f,g,h,e]
  all_goals unfold det at e ⊢; linarith only [e]

variable {J : Type} [Fintype J] {T : Type} [TopologicalSpace T] [PreconnectedSpace T]

private theorem four (n : Fintype.card J ≤ 4) [Nonempty J] :
    ∃ a b c d : J, ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin 4) by simpa using n)
  let f := Function.invFun e
  refine ⟨f 0,f 1,f 2,f 3,fun i => ?_⟩
  have h : i = f (e i) := (Function.leftInverse_invFun e.injective _).symm
  generalize e i = j at h
  fin_cases j
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  exact .inr (.inr (.inr h))

theorem four_fixed (n : Fintype.card J ≤ 4) (p : T → J → V) (hc : Continuous p)
    (u v : T) (e : Proper (p v) (-p u)) :
    ∃ t, Proper (p t) (-p t) := by
  rcases isEmpty_or_nonempty J with empty|nonempty
  · exact ⟨u,LinearIsometryEquiv.refl ℝ V,0,fun _ _ _ => rfl,fun i => isEmptyElim i⟩
  obtain ⟨a,b,c,d,full⟩ := four n
  let g := fun t => volumeAt a (p t) b c d
  have cg : Continuous g := by unfold g volumeAt det; fun_prop
  have flip : g v = -g u :=
    (((sameShape_iff a _ _).mpr e).2 b c d).trans (Atlas.volume_neg _ _ _ _ _)
  have zero : 0 ∈ Set.range g := by
    rcases le_total (g u) 0 with l|l
    · exact intermediate_value_univ u v cg ⟨l,by linarith only [flip,l]⟩
    exact intermediate_value_univ v u cg ⟨by linarith only [flip,l],l⟩
  obtain ⟨t,eq⟩ := zero
  refine ⟨t,(sameShape_iff a _ _).mp ⟨fun i j => (Atlas.neg_distance _ i j).symm,?_⟩⟩
  have mem (i : J) : p t i - p t a = 0 ∨ p t i - p t a = p t b - p t a ∨
      p t i - p t a = p t c - p t a ∨ p t i - p t a = p t d - p t a := by
    rcases full i with rfl|rfl|rfl|rfl <;> simp
  intro i j k
  have z : volumeAt a (p t) i j k = 0 := all_zero eq (mem i) (mem j) (mem k)
  rw [Atlas.volume_neg,z,neg_zero]

theorem four_marked (n : Fintype.card J ≤ 4) (m : Marking J)
    (inj : Function.Injective m.kind) (D : Set (XYZ J → ℝ)) (ρ : XYZ J → ℝ) :
    ¬ Mirror.bypass m D ρ := by
  rintro ⟨σ,e,γ,hγ⟩
  obtain ⟨π,h,a⟩ := orbit_proper_iff.mp e
  have ep : π = Equiv.refl J := Equiv.ext fun i => inj (h.1 i)
  subst π
  have cont : Continuous (fun t => decode (γ t)) := by
    apply continuous_pi
    intro i
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    exact continuous_pi fun k => (continuous_apply (i,k)).comp γ.continuous
  obtain ⟨t,ach⟩ := four_fixed n _ cont 0 1 (by rw [γ.target,γ.source]; exact a)
  exact ((Mirror.chiral_injective m _ inj).mp (hγ t).2) ach

theorem three_marked (n : Fintype.card J ≤ 3) (m : Marking J) (ρ : XYZ J → ℝ) :
    ¬ Mirror.Chiral m ρ := by
  classical
  apply not_not.mpr
  apply proper_orbit
  rcases isEmpty_or_nonempty J with empty|nonempty
  · exact ⟨LinearIsometryEquiv.refl ℝ V,0,fun _ _ _ => rfl,fun i => isEmptyElim i⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card J ≤ Fintype.card (Fin 3) by simpa using n)
  let f := Function.invFun e
  let p := decode ρ
  let a := f 0
  let b := f 1
  let c := f 2
  have mem (i : J) : p i - p a = 0 ∨ p i - p a = p b - p a ∨
      p i - p a = p c - p a ∨ p i - p a = p c - p a := by
    have h : i = f (e i) := (Function.leftInverse_invFun e.injective _).symm
    generalize e i = j at h
    rw [h]
    fin_cases j
    · exact .inl (sub_self _)
    · exact .inr (.inl rfl)
    exact .inr (.inr (.inl rfl))
  change Proper p (-p)
  apply (sameShape_iff a _ _).mp
  refine ⟨fun i j => (Atlas.neg_distance _ i j).symm,?_⟩
  have eq : volumeAt a p b c c = 0 := by simp [volumeAt,det]; ring
  intro i j k
  have z : volumeAt a p i j k = 0 := all_zero eq (mem i) (mem j) (mem k)
  rw [Atlas.volume_neg,z,neg_zero]

theorem flat_four {p : Fin 4 → V} (e : volumeAt 1 p 0 2 3 = 0) :
    Proper p (-p) := by
  have mem (i : Fin 4) : p i - p 1 = 0 ∨ p i - p 1 = p 0 - p 1 ∨
      p i - p 1 = p 2 - p 1 ∨ p i - p 1 = p 3 - p 1 := by
    fin_cases i <;> simp
  apply (sameShape_iff 1 _ _).mp
  refine ⟨fun i j => (Atlas.neg_distance _ i j).symm,?_⟩
  intro i j k
  have z : volumeAt 1 p i j k = 0 := all_zero e (mem i) (mem j) (mem k)
  rw [Atlas.volume_neg,z,neg_zero]

assert_kernel_only flat_four
assert_kernel_only three_marked
assert_kernel_only four_fixed
assert_kernel_only four_marked
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
