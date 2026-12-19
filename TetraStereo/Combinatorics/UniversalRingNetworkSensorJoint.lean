import TetraStereo.Combinatorics.UniversalRingNetworkSensorNecessity
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# A single ideal for every observed symmetry pattern after geometric loss

Record all raw pair comparisons and all squared distances. Form the identity
ideal before asking for any symmetry or removing any placement. One product
implements the ideal quotient for geometric loss. Boolean polynomials then
recover the complete family of possible observed stabilizers.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint
open HexagonStrip Filter Topology Set Equiv Recover Flex MvPolynomial
noncomputable section
open scoped Classical

variable {I Y : Type}

abbrev Slots (I : Type) := (I × I) ⊕ ((I × I) × (I × I))
abbrev Poly (I : Type) := MvPolynomial (Slots I) ℝ

def record (read : (I → V) → I × I → Y) (q : I → V) : Slots I → ℝ
  | .inl x => table q x
  | .inr (x,y) => if read q x = read q y then 1 else 0

/-- L specifies the ensemble. Its identities are independent of all queries. -/
def laws (L : Filter (I → V)) (read : (I → V) → I × I → Y) :=
  identities (Filter.map (record read) L)

variable [Fintype I] (L : Filter (I → V)) (read : (I → V) → I × I → Y)
  (B : Finset (Perm I))

def delta (B : Finset (Perm I)) : Poly I :=
  rename Sum.inl (obstruction B)

theorem active (q : I → V) :
    eval (record read q) (delta B) ≠ 0 ↔ loses B q := by
  rw [delta,eval_rename]
  exact product_nonzero (table q) B

/-- One multiplication suffices even for higher-degree laws of the readings. -/
theorem quotient (f : Poly I) :
    f ∈ laws (L ⊓ 𝓟 {q | loses B q}) read ↔ delta B * f ∈ laws L read := by
  rw [laws,laws,mem_id,mem_id,eventually_map,eventually_map,eventually_inf_principal]
  refine eventually_congr ?_
  exact Eventually.of_forall fun q => by
    change (loses B q → _) ↔ _
    rw [← active read B q,map_mul,mul_eq_zero]
    tauto

theorem destruction :
    (∃ᶠ q in L, loses B q) ↔ delta B ∉ laws L read := by
  simp only [laws,mem_id,eventually_map,← active read B,Filter.Frequently,ne_eq,not_not]

/-- A polynomial selector is tested on raw observations. -/
def selects (f : Poly I) (W : (I → V) → Prop) :=
  ∀ q, eval (record read q) f = if W q then 1 else 0

theorem possible {W : (I → V) → Prop} {f : Poly I} (hf : selects read f W) :
    (∃ᶠ q in L, loses B q ∧ W q) ↔ delta B * f ∉ laws L read := by
  rw [← quotient,laws,mem_id,eventually_map,eventually_inf_principal,Filter.Frequently]
  apply not_congr
  apply eventually_congr
  exact Eventually.of_forall fun q => by
    change (¬ (loses B q ∧ W q)) ↔ (loses B q → _)
    rw [hf q]
    by_cases w : W q <;> simp [w]

theorem inevitable {W : (I → V) → Prop} {f : Poly I} (hf : selects read f W) :
    ((∃ᶠ q in L, loses B q) ∧ ∀ᶠ q in L, loses B q → W q) ↔
      delta B ∉ laws L read ∧ delta B * (1 - f) ∈ laws L read := by
  rw [destruction L read B,← quotient]
  apply and_congr_right
  intro _
  rw [laws,mem_id,eventually_map,eventually_inf_principal]
  apply eventually_congr
  exact Eventually.of_forall fun q => by
    change (loses B q → W q) ↔ (loses B q → _)
    rw [map_sub,map_one,hf q]
    by_cases w : W q <;> simp [w]

def flag (g : Perm I) : Poly I :=
  ∏ x : I × I, X (.inr ((g x.1,g x.2),x))

theorem flag_selects (g : Perm I) :
    selects read (flag g) (fun q => g ∈ observed read q) := by
  intro q
  rw [flag,map_prod]
  split
  · rename_i h
    exact Finset.prod_eq_one fun x _ => by rw [eval_X,record,if_pos (h x.1 x.2)]
  · rename_i h
    change ¬ ∀ i j, read q (g i,g j) = read q (i,j) at h
    push Not at h
    obtain ⟨i,j,v⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ (i,j)) (by rw [eval_X,record,if_neg v])

/-- Each query says which permutations must survive and which must fail.
Permutations outside the two sets are left unconstrained. -/
def pattern (yes no : Set (Perm I)) : Poly I :=
  (∏ g ∈ yes.toFinset, flag g) * ∏ g ∈ no.toFinset, (1 - flag g)

theorem pattern_selects (yes no : Set (Perm I)) :
    selects read (pattern yes no) (fun q =>
      yes ⊆ observed read q ∧ Disjoint no (observed read q)) := by
  intro q
  rw [pattern,map_mul,map_prod,map_prod]
  split
  · rename_i h
    have a : (∏ g ∈ yes.toFinset, eval (record read q) (flag g)) = 1 := by
      exact Finset.prod_eq_one fun g hg => (flag_selects read g q).trans
        (if_pos (h.1 (Set.mem_toFinset.mp hg)))
    rw [a,one_mul]
    apply Finset.prod_eq_one
    intro g hg
    have x : g ∉ observed read q :=
      Set.disjoint_left.mp h.2 (Set.mem_toFinset.mp hg)
    rw [map_sub,map_one,flag_selects read g q,if_neg x,sub_zero]
  · rename_i h
    by_cases m : yes ⊆ observed read q
    · have u : ¬ Disjoint no (observed read q) := fun y => h ⟨m,y⟩
      obtain ⟨g,x,y⟩ := Set.not_disjoint_iff.mp u
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (Set.mem_toFinset.mpr x) (by
        rw [map_sub,map_one,flag_selects read g q,if_pos y,sub_self])
    obtain ⟨g,x,y⟩ := Set.not_subset.mp m
    apply mul_eq_zero_of_left
    exact Finset.prod_eq_zero (Set.mem_toFinset.mpr x) (by
      rw [flag_selects read g q,if_neg y])

theorem exact_selects (G H : Set (Perm I)) (sub : H ⊆ G) :
    selects read (pattern H (G \ H)) (fun q => G ∩ observed read q = H) := by
  intro q
  rw [pattern_selects read H (G \ H) q]
  have e : H ⊆ observed read q ∧ Disjoint (G \ H) (observed read q) ↔
      G ∩ observed read q = H := by
    rw [Set.disjoint_left]
    exact ⟨fun h => Set.Subset.antisymm (fun g b =>
        Classical.byContradiction fun n => h.2 ⟨b.1,n⟩ b.2) (fun g b => ⟨sub b,h.1 b⟩),
      fun h => ⟨fun g b => (show g ∈ G ∩ observed read q from h.symm ▸ b).2,
        fun g b c => b.2 (h ▸ (show g ∈ G ∩ observed read q from ⟨b.1,c⟩))⟩⟩
  simp only [e]

/-- There is no need to know the observation group at any deformed pose. -/
theorem exact_group (G H : Set (Perm I)) (sub : H ⊆ G) :
    (∃ᶠ q in L, loses B q ∧ G ∩ observed read q = H) ↔
      delta B * pattern H (G \ H) ∉ laws L read :=
  possible L read B (exact_selects read G H sub)

/-- Without preselecting a surviving group, the desired permutations
are those of the original observation compatible with the bond graph. -/
def keep (bond : I → I → Prop) (read : (I → V) → I × I → Y) (p : I → V) :=
  pattern (support bond ∩ observed read p) ∅

theorem keep_selects (bond : I → I → Prop) (p : I → V) :
    selects read (keep bond read p) (retained bond read p) := by
  intro q
  have e : Disjoint (∅ : Set (Perm I)) (observed read q) :=
    Set.disjoint_left.mpr (fun _ h => h.elim)
  simp only [keep,pattern_selects read _ _ q,e,and_true,retained]

theorem survival (bond : I → I → Prop) (p : I → V) :
    (∃ᶠ q in L, loses B q ∧ retained bond read p q) ↔
      delta B * keep bond read p ∉ laws L read :=
  possible L read B (keep_selects read bond p)

theorem unavoidable (bond : I → I → Prop) (p : I → V) :
    ((∃ᶠ q in L, loses B q) ∧ ∀ᶠ q in L, loses B q → retained bond read p q) ↔
      delta B ∉ laws L read ∧ delta B * (1 - keep bond read p) ∈ laws L read :=
  inevitable L read B (keep_selects read bond p)

/-- One ideal calculated on **all** legal placements near the reference
answers every exact-group query on this graph without specifying generators. -/
theorem ring_groups (bond : I → I → Prop) (p : I → V) (A : (I → V) → Prop)
    (H : Set (Perm I)) (sub : H ⊆ support bond) :
    (∃ᶠ q in 𝓝 p, legal bond p A q ∧
      (∀ g ∈ support bond, Preserved (table q) g → g = 1) ∧
      support bond ∩ observed read q = H) ↔
    delta (support bond \ {1}).toFinset * pattern H (support bond \ H) ∉
      laws (𝓝 p ⊓ 𝓟 {q | legal bond p A q}) read := by
  rw [← exact_group _ _ _ _ _ sub,frequently_inf_principal]
  have eq (q : I → V) : loses (↑(support bond \ {1}).toFinset) q ↔
      ∀ g ∈ support bond, Preserved (table q) g → g = 1 := by
    rw [Set.coe_toFinset]
    exact ⟨fun h g a b => Classical.byContradiction fun n => h g ⟨a,n⟩ b,
      fun h g a b => a.2 (h g a.1 b)⟩
  simp only [eq,Set.mem_setOf_eq]

assert_kernel_only ring_groups
assert_kernel_only pattern_selects
assert_kernel_only exact_selects
assert_kernel_only exact_group
assert_kernel_only keep_selects
assert_kernel_only survival
assert_kernel_only unavoidable
assert_kernel_only active
assert_kernel_only quotient
assert_kernel_only destruction
assert_kernel_only possible
assert_kernel_only inevitable
assert_kernel_only flag_selects
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor.Joint
