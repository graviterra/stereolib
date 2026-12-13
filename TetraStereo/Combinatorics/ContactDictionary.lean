import Mathlib.Tactic.Abel
import TetraStereo.Combinatorics.ContactGates

/-! # Triangular dictionaries of binary labels

A dictionary starts with a basis. Each other entry is the output of
a gate that adds two or three earlier entries. Site labels are sums
of two entries, allowing zero at either endpoint. Evaluation at free
input bits gives a linear form on the label space. The discrepancies
between this evaluation and arbitrary wire values lie in the span of
the gate checks, including for assignments inconsistent with the gates.
-/

namespace TetraStereo.Combinatorics.ContactDictionary

open Finset ContactGates ContactPerturb

variable {I J P H V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Gates can share the same depth, but must have distinct outputs. -/
structure Order (q : J → Gate P) where
  depth : P → ℕ
  outputs : Function.Injective (fun j => (q j).out)
  left (j : J) : depth (q j).x < depth (q j).out
  right (j : J) : depth (q j).y < depth (q j).out
  third (j : J) (t : P) : (q j).z = some t → depth t < depth (q j).out

variable {q : J → Gate P}

/-- In any nonzero combination, a deepest active output detects the
coefficient of its own gate. -/
theorem independent [Fintype J] (ord : Order q) :
    LinearIndependent (ZMod 2) (L ∘ q) := by
  classical
  by_contra dep
  obtain ⟨c,rel,i,hi⟩ := Fintype.not_linearIndependent_iff.mp dep
  let A := univ.filter fun j => c j ≠ 0
  have active : A.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,best⟩ := exists_max_image A (fun l => ord.depth (q l).out) active
  let p := fun t => decide (t = (q j).out)
  have earlier (t) (h : ord.depth t < ord.depth (q j).out) : p t = false :=
    decide_eq_false (fun eq => h.ne (congrArg ord.depth eq))
  have val (l) (hl : l ∈ A) : L (q l) p = if l = j then 1 else 0 := by
    have bound := best l hl
    have z : ContactGates.read p (q l).z = false := by
      cases hz : (q l).z with
      | none => rfl
      | some t => exact earlier t ((ord.third l t hz).trans_le bound)
    rw [L,check,earlier _ ((ord.left l).trans_le bound),
      earlier _ ((ord.right l).trans_le bound),z]
    by_cases e : l = j
    · simp [e,p,scalar]
    · have ne : (q l).out ≠ (q j).out := fun eq => e (ord.outputs eq)
      simp [e,p,scalar,ne]
  have h := congrFun rel p
  simp only [sum_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,Pi.zero_apply] at h
  rw [sum_eq_single_of_mem j (mem_univ _),val j hj,if_pos rfl,mul_one] at h
  · exact (mem_filter.mp hj).2 h
  · intro l _ ne
    by_cases hl : c l = 0
    · rw [hl,zero_mul]
    · rw [val l (mem_filter.mpr ⟨mem_univ _,hl⟩),if_neg ne,mul_zero]

def atPin (v : P → V) : Option P → V
  | none => 0
  | some t => v t

def siteLabel (v : P → V) (a : Site P) := atPin v a.x + atPin v a.y

/-- Each pin is either an input basis element or computed by a gate. -/
structure Dictionary (q : J → Gate P) (v : P → V) (b : Module.Basis H (ZMod 2) V)
    extends Order q where
  input : H → P
  base (i : H) : v (input i) = b i
  covers (t : P) : (∃ i, t = input i) ∨ ∃ j, t = (q j).out
  adds (j : J) : v (q j).out = v (q j).x + v (q j).y + atPin v (q j).z

variable {v : P → V} {b : Module.Basis H (ZMod 2) V}

def wire (x : Option P) (p : P → Bool) := scalar (ContactGates.read p x)

private theorem check_formula : ∀ a b c d : Bool,
    scalar (a ^^ b ^^ c ^^ d) = scalar d - (scalar a + scalar b + scalar c) := by decide

private theorem check_eq (r : Gate P) :
    L r = wire (some r.out) - (wire (some r.x) + wire (some r.y) + wire r.z) := by
  funext p
  exact check_formula _ _ _ _

private theorem xor_formula : ∀ x y : Bool, scalar (x ^^ y) = scalar x + scalar y := by decide

private theorem site_eq (a : Site P) : X a = wire a.x + wire a.y := by
  funext p
  exact xor_formula _ _

/-- Extend the input wire coordinates linearly from the dictionary basis. -/
noncomputable def extend (D : Dictionary q v b) : V →ₗ[ZMod 2] ((P → Bool) → ZMod 2) :=
  b.constr (ZMod 2) (fun i => wire (some (D.input i)))

/-- Modulo the check span, a wire equals the input expression for its label. -/
theorem wire_mem (D : Dictionary q v b) (x : Option P) :
    wire x - extend D (atPin v x) ∈ space (ZMod 2) (L ∘ q) := by
  have null : wire (none : Option P) - extend D (atPin v none) ∈ space (ZMod 2) (L ∘ q) := by
    rw [atPin,map_zero,sub_zero,show wire (none : Option P) = 0 from rfl]
    exact Submodule.zero_mem _
  cases x with
  | none => exact null
  | some t =>
    suffices ∀ n, ∀ u, D.depth u ≤ n →
        wire (some u) - extend D (v u) ∈ space (ZMod 2) (L ∘ q) from
      this _ t le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u hu
      rcases D.covers u with ⟨i,rfl⟩ | ⟨j,rfl⟩
      · rw [D.base,extend,Module.Basis.constr_basis,sub_self]
        exact Submodule.zero_mem _
      have prev (w) (h : D.depth w < D.depth (q j).out) :=
        ih (D.depth w) (h.trans_le hu) w le_rfl
      let S := space (ZMod 2) (L ∘ q)
      have z : wire (q j).z - extend D (atPin v (q j).z) ∈ S := by
        cases hz : (q j).z with
        | none => exact null
        | some w => exact prev w (D.third j w hz)
      have row : L (q j) ∈ S := Submodule.subset_span ⟨j,rfl⟩
      have h := S.add_mem row (S.add_mem
        (S.add_mem (prev _ (D.left j)) (prev _ (D.right j))) z)
      rw [D.adds,map_add,map_add]
      rw [check_eq] at h
      convert h using 1
      abel

theorem site_mem (D : Dictionary q v b) (a : Site P) :
    X a - extend D (siteLabel v a) ∈ space (ZMod 2) (L ∘ q) := by
  rw [site_eq,siteLabel,map_add,add_sub_add_comm]
  exact Submodule.add_mem _ (wire_mem D _) (wire_mem D _)

/-- Any zero-sum collection of physical labels induces a perturbation
inside the check span. -/
theorem dependency (D : Dictionary q v b) (a : I → Site P) (C : Finset I)
    (zero : ∑ i ∈ C, siteLabel v (a i) = 0) :
    (∑ i ∈ C, X (a i)) ∈ space (ZMod 2) (L ∘ q) := by
  have h := (space (ZMod 2) (L ∘ q)).sum_mem (fun i (_ : i ∈ C) => site_mem D (a i))
  rwa [sum_sub_distrib,← map_sum,zero,map_zero,sub_zero] at h

private theorem scalar_zero (x : Bool) : scalar x = 0 ↔ x = false := by
  cases x <;> simp [scalar]

private theorem scalar_bit : ∀ z : ZMod 2, scalar (decide (z = 1)) = z := by decide

private theorem bit_scalar (x : Bool) : decide (scalar x = 1) = x := by
  cases x <;> decide

private def ev (p : P → Bool) : ((P → Bool) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.proj p

private theorem vanishes {p : P → Bool} (good : ∀ j, check (q j) p = false) :
    space (ZMod 2) (L ∘ q) ≤ LinearMap.ker (ev p) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  apply LinearMap.mem_ker.mpr
  exact (scalar_zero _).mpr (good j)

/-- The site readings on all coherent assignments are precisely the
evaluations of linear forms on the original labels. -/
theorem evaluations (D : Dictionary q v b) (p : P → Bool) (good : ∀ j, check (q j) p = false) :
    ∃ u : V →ₗ[ZMod 2] ZMod 2, ∀ a, X a p = u (siteLabel v a) := by
  refine ⟨(ev p).comp (extend D),fun a => ?_⟩
  have h := LinearMap.mem_ker.mp (vanishes good (site_mem D a))
  rw [map_sub,sub_eq_zero] at h
  exact h

theorem realize (D : Dictionary q v b) (u : V →ₗ[ZMod 2] ZMod 2) :
    ∃ p, (∀ j, check (q j) p = false) ∧ ∀ a, X a p = u (siteLabel v a) := by
  let p := fun t => decide (u (v t) = 1)
  have pin (x : Option P) : wire x p = u (atPin v x) := by
    cases x with
    | none => rw [atPin,map_zero]; rfl
    | some t => exact scalar_bit _
  refine ⟨p,?_,?_⟩
  · intro j
    apply (scalar_zero _).mp
    change L (q j) p = 0
    simp only [check_eq,Pi.sub_apply,Pi.add_apply,pin,atPin,D.adds,map_add,sub_self]
  · intro a
    rw [site_eq,Pi.add_apply,pin,pin,siteLabel,map_add]

/-- The span test is also necessary. Evaluate the presumed relation
at the coordinate forms to detect every component of the label sum. -/
theorem dependency_iff (D : Dictionary q v b) (a : I → Site P) (C : Finset I) :
    (∑ i ∈ C, X (a i)) ∈ space (ZMod 2) (L ∘ q) ↔
      ∑ i ∈ C, siteLabel v (a i) = 0 := by
  refine ⟨fun h => ?_,dependency D a C⟩
  apply b.ext_elem
  intro t
  obtain ⟨p,good,hp⟩ := realize D (b.coord t)
  have eq := LinearMap.mem_ker.mp (vanishes good h)
  change (∑ i ∈ C, X (a i)) p = 0 at eq
  rw [sum_apply] at eq
  simp_rw [hp] at eq
  change b.coord t (∑ i ∈ C, siteLabel v (a i)) = b.coord t 0
  rwa [map_zero,map_sum]

/-- The affine table generated by the given labels. -/
def Affine (v : P → V) (a : I → Site P) (offset w : I → Bool) :=
  ∃ u : V →ₗ[ZMod 2] ZMod 2, ∀ i, w i = (decide (u (siteLabel v (a i)) = 1) ^^ offset i)

theorem affine_iff (D : Dictionary q v b) (a : I → Site P) (offset w : I → Bool) :
    Affine v a offset w ↔ Binary q a offset w := by
  constructor
  · rintro ⟨u,hw⟩
    obtain ⟨p,good,hp⟩ := realize D u
    refine ⟨p,good,fun i => ?_⟩
    rw [hw,← hp,X,bit_scalar]
  · rintro ⟨p,good,hw⟩
    obtain ⟨u,hu⟩ := evaluations D p good
    refine ⟨u,fun i => ?_⟩
    rw [hw,← hu,X,bit_scalar]

/-- For any triangular dictionary and one spare zero-sum block,
the signed gate equations realize the entire affine table with a
single design, simultaneously for all words and affine offsets. -/
theorem compile [Fintype J] (D : Dictionary q v b) (a : I → Site P)
    (C : Option J → Finset I) (nonempty : ∀ u, (C u).Nonempty)
    (separate : ∀ u w, u ≠ w → Disjoint (C u) (C w))
    (zero : ∀ u, ∑ i ∈ C u, siteLabel v (a i) = 0)
    (k : I) (anchor : (a k).y = none) (unused : ∀ u, k ∉ C u) :
    ∃ (F : J → Finset I) (f : I → Bool), (∀ j l, j ≠ l → Disjoint (F j) (F l)) ∧
      (∀ j, k ∉ F j) ∧ f k = false ∧
      ∀ offset w, Affine v a offset w ↔ Signed q a k F f offset w := by
  obtain ⟨F,f,apart,out,plain,iff⟩ := ContactGates.compile (independent D.toOrder)
    C nonempty separate (fun u => dependency D a (C u) (zero u)) k anchor unused
  exact ⟨F,f,apart,out,plain,fun offset w => (affine_iff D a offset w).trans (iff offset w)⟩

assert_kernel_only TetraStereo.Combinatorics.ContactDictionary.independent
assert_kernel_only TetraStereo.Combinatorics.ContactDictionary.wire_mem
assert_kernel_only TetraStereo.Combinatorics.ContactDictionary.site_mem
assert_kernel_only TetraStereo.Combinatorics.ContactDictionary.dependency
assert_kernel_only TetraStereo.Combinatorics.ContactDictionary.evaluations
assert_kernel_only TetraStereo.Combinatorics.ContactDictionary.realize
assert_kernel_only TetraStereo.Combinatorics.ContactDictionary.dependency_iff
assert_kernel_only TetraStereo.Combinatorics.ContactDictionary.affine_iff
assert_kernel_only TetraStereo.Combinatorics.ContactDictionary.compile

end TetraStereo.Combinatorics.ContactDictionary
