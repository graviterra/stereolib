import TetraStereo.Combinatorics.UniversalMolClarIntrinsic

/-! # A fixed active dimer splits off and is real -/
namespace TetraStereo.Clar.Expansion
open Finset Equiv MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {f : Poly (Sites I)}
  {a : Expansion E f} {P Q : Perm I} {r : I} {x : Bits I}

def pairSites (P : Perm I) (r : I) : Finset (Sites I) := {.inr r,.inl (P r)}
def Stationary (a : Expansion E f) (P : Perm I) (r : I) := ∀ Q ∈ a.s, Q r = P r
def Mobile (a : Expansion E f) (P : Perm I) (r : I) := ∃ Q ∈ a.s, Q r ≠ P r

theorem static_iff : ¬a.Mobile P r ↔ a.Stationary P r := by simp [Mobile,Stationary]

theorem pair_internal (e : Q r = P r) : internal Q (pairSites P r) := by
  intro i
  simp [pairSites,←e]

def equalBits (P : Perm I) (r : I) (z : Bits I) : ℂ :=
  if z (.inl (P r)) = z (.inr r) then 1 else 0

theorem pair_fits (d : Q r = P r) (z w : Bits I) :
    fits Q (mix (pairSites P r) z w) ↔ z (.inl (P r)) = z (.inr r) ∧
      ∀ i, i ≠ r → w (.inl (Q i)) = w (.inr i) := by
  constructor
  · intro h
    refine ⟨by simpa [mix,pairSites,d] using h r, fun i hi => ?_⟩
    simpa [mix,pairSites,←d,hi] using h i
  · rintro ⟨hz,hw⟩ i
    by_cases hi : i = r
    · subst i; simp [mix,pairSites,d,hz]
    · simp [mix,pairSites,←d,hi,hw i hi]

theorem Stationary.detach (d : a.Stationary P r) (z w : Bits I) :
    eval (pt (mix (pairSites P r) z w)) f =
      equalBits P r z * ∑ Q ∈ a.s,
        if (∀ i, i ≠ r → w (.inl (Q i)) = w (.inr i)) then a.a Q else 0 := by
  rw [a.value,mul_sum]
  apply sum_congr rfl
  intro Q hQ
  rw [pair_fits (d Q hQ)]
  unfold equalBits
  split_ifs <;> simp_all

theorem Stationary.product (d : a.Stationary P r) : ProductAcross (pairSites P r) f :=
  ⟨equalBits P r,fun w => ∑ Q ∈ a.s,
    if (∀ i, i ≠ r → w (.inl (Q i)) = w (.inr i)) then a.a Q else 0,d.detach⟩

variable [Fintype I]
theorem Stationary.component (d : a.Stationary P r) (m : P ∈ a.s) :
    a.component (.inr r) = pairSites P r := by
  refine Subset.antisymm (a.component_sub (fun Q hQ => pair_internal (d Q hQ))
    (by simp [pairSites])) ?_
  have h := a.in_component (.inr r)
  exact insert_subset h (singleton_subset_iff.mpr ((a.component_closed _ _ m r).mpr h))

omit [Fintype I] in
theorem Stationary.value (d : a.Stationary P r) (b : Based (pt x) f) (z : Bits I) :
    eval (pt z) (slice x (pairSites P r) f) = equalBits P r z := by
  have e := d.detach x x
  have hx : x (.inl (P r)) = x (.inr r) := by
    obtain ⟨Q,hQ,h⟩ := a.compatible x (by rw [show eval (pt x) f = 1 from b];exact one_ne_zero)
    rw [←d _ hQ];exact h r
  rw [mix_self,show eval (pt x) f = 1 from b,equalBits,if_pos hx,one_mul] at e
  rw [slice_eval,d.detach,←e,mul_one]

theorem Stationary.real (d : a.Stationary P r) (b : Based (pt x) f) :
    bar (slice x (pairSites P r) f) = slice x (pairSites P r) f := by
  apply corners_ext (fun i => by rw [degBar]; exact slice_thin _ _ _ i) (slice_thin _ _ _)
  intro z
  rw [evalBar (realGrid (point_grid z)),d.value b]
  unfold equalBits
  split <;> simp

theorem Stationary.avoid (d : a.Stationary P r) (t : Thin f) (b : Based (pt x) f)
    {p : Poly (Sites I)} (h : Part (pt x) f p) (pr : Prime p) :
    Disjoint (pairSites P r) p.vars := by
  rcases d.product.prime t b pr h.2.2 with g|g
  · have block := (block_iff t b d.product).mpr ⟨p,h,pr,g⟩
    exact (block.2 (d.real b)).elim
  · exact disjoint_left.mpr fun _ m j => mem_compl.mp (g j) m

assert_kernel_only Stationary.avoid
assert_kernel_only Stationary.component
assert_kernel_only Stationary.value
end
end TetraStereo.Clar.Expansion
