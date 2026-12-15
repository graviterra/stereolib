import TetraStereo.Combinatorics.UniversalGaugePhase

/-! # Copy a color using a chain of allowed distances

Per vertex four sites suffice. All comparisons go between two layers.
No coloring or geometric information about the input graph is needed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {I : Type} {n : ℕ}
abbrev Node (I : Type) := I × Stage

def wire (E : I → I → Prop) (x y : Node I) : Prop :=
  (x.1 = y.1 ∧ x.2 = 0 ∧ y.2 = 1) ∨
  (x.1 = y.1 ∧ x.2 = 1 ∧ y.2 = 2) ∨
  (x.1 = y.1 ∧ x.2 = 2 ∧ y.2 = 3) ∨
  (E x.1 y.1 ∧ x.2 = 0 ∧ y.2 = 3)

theorem wire_allowed {E : I → I → Prop} {x y : Node I} (link : wire E x y) :
    Allowed x.2 y.2 :=
  link.imp And.right (Or.imp And.right (Or.imp And.right And.right))

def Copies (E : I → I → Prop) (c : Node I → Color) :=
  ∀ x y, wire E x y → Correct x.2 y.2 (c x) (c y)

/-- In fact there is a bijection. There are no additional three-way choices. -/
theorem copies_iff (E : I → I → Prop) (c : Node I → Color) :
    Copies E c ↔ ∃ g, Coloring E g ∧ c = g ∘ Prod.fst := by
  constructor
  · intro h
    have copy (i : I) (s : Stage) : c (i,s) = c (i,0) := by
      have h₀ := h (i,0) (i,1) (.inl ⟨rfl,rfl,rfl⟩)
      have h₁ := h (i,1) (i,2) (.inr (.inl ⟨rfl,rfl,rfl⟩))
      have h₂ := h (i,2) (i,3) (.inr (.inr (.inl ⟨rfl,rfl,rfl⟩)))
      norm_num [Correct,Fin.ext_iff] at h₀ h₁ h₂
      fin_cases s <;> simp_all [Fin.ext_iff]
    refine ⟨fun i => c (i,0),?_,funext fun x => copy _ _⟩
    intro i j e
    have diff := (h (i,0) (j,3) (.inr (.inr (.inr ⟨e,rfl,rfl⟩)))).mpr ⟨rfl,rfl⟩
    rwa [copy j 3] at diff
  rintro ⟨g,cg,rfl⟩ ⟨i,s⟩ ⟨j,t⟩ link
  change (i = j ∧ s = 0 ∧ t = 1) ∨ (i = j ∧ s = 1 ∧ t = 2) ∨
    (i = j ∧ s = 2 ∧ t = 3) ∨ (E i j ∧ s = 0 ∧ t = 3) at link
  rcases link with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨e,rfl,rfl⟩
  · norm_num [Correct,Fin.ext_iff]
  · norm_num [Correct,Fin.ext_iff]
  · norm_num [Correct,Fin.ext_iff]
  exact iff_of_true (cg _ _ e) ⟨rfl,rfl⟩

theorem copies_exists (E : I → I → Prop) : (∃ c, Copies E c) ↔ Colorable E := by
  simp only [copies_iff]
  exact ⟨fun ⟨_,g,h,_⟩ => ⟨g,h⟩,fun ⟨g,h⟩ => ⟨_,g,h,rfl⟩⟩

def wires (es : List (Fin n × Fin n)) : List (Node (Fin n) × Node (Fin n)) :=
  ((List.finRange n).flatMap fun i =>
    [((i,0),(i,1)),((i,1),(i,2)),((i,2),(i,3))]) ++
    es.map fun p => ((p.1,0),(p.2,3))

theorem wires_count (es : List (Fin n × Fin n)) :
    (wires es).length = 3*n + es.length := by
  have count (xs : List (Fin n)) :
      (xs.flatMap fun i => ([((i,0),(i,1)),((i,1),(i,2)),((i,2),(i,3))] :
        List (Node (Fin n) × Node (Fin n)))).length = 3*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,
        List.length_nil]; omega
  simp only [wires,List.length_append,List.length_map,count,List.length_finRange]

theorem wires_relation (es : List (Fin n × Fin n)) :
    relation (wires es) = wire (relation es) := by
  funext x y
  rcases x with ⟨i,s⟩
  rcases y with ⟨j,t⟩
  apply propext
  simp only [relation,wires,List.mem_append,List.mem_flatMap,List.mem_map,
    List.mem_finRange,true_and,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
    Prod.exists,wire]
  grind

def layer : Stage → ℕ
  | 0 => 0
  | 1 => 20
  | 2 => 1
  | 3 => 21

def place (x : Node (Fin n)) := x.1.val + layer x.2 * n

theorem place_injective : Function.Injective (@place n) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ e
  fin_cases s <;> fin_cases t <;> norm_num [place,layer,Fin.ext_iff] at e ⊢ <;> omega

theorem place_bound (x : Node (Fin n)) : place x < 22*n := by
  rcases x with ⟨i,s⟩
  fin_cases s <;> norm_num [place,layer] <;> omega

theorem place_spacing {x y : Node (Fin n)} (h : Allowed x.2 y.2) :
    9/10 * (↑(20*n) : ℝ) ≤ |(place x : ℝ)-place y| ∧
    |(place x : ℝ)-place y| ≤ 11/10 * (↑(20*n) : ℝ) := by
  have span : (18*n + place x ≤ place y ∨ 18*n + place y ≤ place x) ∧
      place x ≤ place y + 22*n ∧ place y ≤ place x + 22*n := by
    unfold place
    rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] <;> norm_num [layer] <;> omega
  have scaled : ((18:ℝ)*n + place x ≤ place y ∨ (18:ℝ)*n + place y ≤ place x) ∧
      (place x:ℝ) ≤ place y + 22*n ∧ (place y:ℝ) ≤ place x + 22*n := by exact_mod_cast span
  push_cast
  rw [le_abs,abs_le]
  rcases scaled with ⟨a|a,b,c⟩ <;> constructor
  · right; linarith
  · constructor <;> linarith
  · left; linarith
  constructor <;> linarith

assert_kernel_only copies_iff
assert_kernel_only copies_exists
assert_kernel_only wires_count
assert_kernel_only wires_relation
assert_kernel_only place_injective
assert_kernel_only place_bound
assert_kernel_only place_spacing
end
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
