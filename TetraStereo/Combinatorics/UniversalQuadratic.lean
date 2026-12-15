import TetraStereo.Combinatorics.UniversalDegree
import TetraStereo.Combinatorics.UniversalDecide

/-!
# Lowering polynomial formulas to quadratic comparisons

Introduce one scalar for each distinct product subexpression. Sums and
differences remain in the affine expressions. A single system of gate
equations sits outside the Boolean formula, including its negations.
The system forces a unique extension of every input assignment, even for
products in inactive branches or repeated in several different predicates.
-/

namespace TetraStereo.Combinatorics.Universal.Quadratic

variable {α : Type}

abbrev Gate (α : Type) := Expr α × Expr α

def products : Expr α → List (Gate α)
  | .var _ | .rat _ => []
  | .add a b | .sub a b => products a ++ products b
  | .mul a b => (products a ++ products b) ++ [(a,b)]

def collect : Formula α → List (Gate α)
  | .top | .bot => []
  | .eq a b | .le a b | .lt a b => products a ++ products b
  | .and f g | .or f g => collect f ++ collect g
  | .not f => collect f

private def Closed (s : List (Gate α)) : Prop :=
  ∀ g ∈ s, products g.1 ++ products g.2 ⊆ s

private theorem Closed.append {s t : List (Gate α)} (hs : Closed s) (ht : Closed t) :
    Closed (s ++ t) := by
  intro g hg a ha
  rcases List.mem_append.mp hg with h|h
  · exact List.mem_append_left _ (hs g h ha)
  exact List.mem_append_right _ (ht g h ha)

private theorem closed_products (e : Expr α) : Closed (products e) := by
  induction e with
  | var _ | rat _ => simp [products,Closed]
  | add _ _ h k | sub _ _ h k => exact h.append k
  | mul a b h k =>
    intro g hg z hz
    simp only [products,List.mem_append,List.mem_singleton] at hg
    apply List.mem_append_left
    rcases hg with (ha|hb)|rfl
    · exact List.mem_append_left _ (h g ha hz)
    · exact List.mem_append_right _ (k g hb hz)
    exact hz

private theorem closed_collect (f : Formula α) : Closed (collect f) := by
  induction f with
  | top | bot => simp [collect,Closed]
  | lt a b | le a b | eq a b => exact (closed_products a).append (closed_products b)
  | and _ _ h k | or _ _ h k => exact h.append k
  | not _ h => exact h

abbrev Name (s : List (Gate α)) := α ⊕ {g // g ∈ s}

def names (xs : List α) (s : List (Gate α)) : List (Name s) :=
  xs.map Sum.inl ++ s.attach.map Sum.inr

theorem full_names (xs : List α) (s : List (Gate α)) (full : ∀ i, i ∈ xs) :
    ∀ i, i ∈ names xs s := by
  rintro (i|g) <;> simp [names,full]

def restrict {s : List (Gate α)} (σ : Name s → ℝ) (i : α) := σ (.inl i)

noncomputable def extend (s : List (Gate α)) (ρ : α → ℝ) : Name s → ℝ
  | .inl i => ρ i
  | .inr g => g.val.1.eval ρ * g.val.2.eval ρ

@[simp] theorem restrict_extend (s : List (Gate α)) (ρ : α → ℝ) :
    restrict (extend s ρ) = ρ := rfl

variable [DecidableEq α]

/-- A product is looked up by both operands. The fallback is unreachable
for an expression whose product list is included in s. -/
def affine (s : List (Gate α)) : Expr α → Expr (Name s)
  | .var i => .var (.inl i)
  | .rat q => .rat q
  | .add a b => .add (affine s a) (affine s b)
  | .sub a b => .sub (affine s a) (affine s b)
  | .mul a b =>
      if h : (a,b) ∈ s then .var (.inr ⟨(a,b),h⟩) else .rat 0

def equation (s : List (Gate α)) (g : Gate α) : Formula (Name s) :=
  .eq (affine s (.mul g.1 g.2)) (.mul (affine s g.1) (affine s g.2))

def body (s : List (Gate α)) : Formula α → Formula (Name s)
  | .top => .top
  | .bot => .bot
  | .lt a b => .lt (affine s a) (affine s b)
  | .le a b => .le (affine s a) (affine s b)
  | .eq a b => .eq (affine s a) (affine s b)
  | .and f g => .and (body s f) (body s g)
  | .or f g => .or (body s f) (body s g)
  | .not f => .not (body s f)

def gates (f : Formula α) := (collect f).dedup

def lower (f : Formula α) : Formula (Name (gates f)) :=
  .and (.all (gates f) (equation (gates f))) (body (gates f) f)

private theorem closed_gates (f : Formula α) : Closed (gates f) := by
  intro g hg z hz
  exact List.mem_dedup.mpr (closed_collect f g (List.mem_dedup.mp hg) hz)

theorem affine_degree (s : List (Gate α)) (a : Expr α) : (affine s a).degree ≤ 1 := by
  induction a with
  | var _ => exact le_rfl
  | rat _ => exact Nat.zero_le _
  | add _ _ h k | sub _ _ h k => exact max_le h k
  | mul _ _ => rw [affine]; split <;> simp [Expr.degree]

theorem body_degree (s : List (Gate α)) (f : Formula α) : (body s f).Bounded 1 := by
  induction f with
  | top | bot => trivial
  | lt a b | le a b | eq a b => exact ⟨affine_degree s a,affine_degree s b⟩
  | and _ _ h k | or _ _ h k => exact ⟨h,k⟩
  | not _ h => exact h

theorem lower_degree (f : Formula α) : (lower f).Bounded 2 := by
  refine ⟨(Formula.bounded_all _ _ _).mpr ?_,(body_degree _ f).mono (by decide)⟩
  intro g _
  exact ⟨(affine_degree _ _).trans (by decide),
    Nat.add_le_add (affine_degree _ _) (affine_degree _ _)⟩

variable {s : List (Gate α)}

omit [DecidableEq α] in
private theorem left {x y : List (Gate α)} (h : x ++ y ⊆ s) : x ⊆ s :=
  fun _ hx => h (List.mem_append_left _ hx)

omit [DecidableEq α] in
private theorem right {x y : List (Gate α)} (h : x ++ y ⊆ s) : y ⊆ s :=
  fun _ hy => h (List.mem_append_right _ hy)

private theorem affine_extend (ρ : α → ℝ) (e : Expr α) (he : products e ⊆ s) :
    (affine s e).eval (extend s ρ) = e.eval ρ := by
  induction e with
  | var _ | rat _ => rfl
  | add _ _ h k | sub _ _ h k =>
    simp only [affine,Expr.eval,h (left he),k (right he)]
  | mul a b _ _ =>
    have g : (a,b) ∈ s := he (by simp [products])
    rw [affine,dif_pos g]
    rfl

private theorem affine_eval (σ : Name s → ℝ) (h : ∀ g ∈ s, (equation s g).Holds σ)
    (e : Expr α) (he : products e ⊆ s) :
    (affine s e).eval σ = e.eval (restrict σ) := by
  induction e with
  | var _ | rat _ => rfl
  | add _ _ hx hy | sub _ _ hx hy =>
    simp only [affine,Expr.eval,hx (left he),hy (right he)]
  | mul a b hx hy =>
    have g : (a,b) ∈ s := he (by simp [products])
    refine Eq.trans (h (a,b) g) ?_
    exact congrArg₂ (· * ·) (hx (left (left he))) (hy (right (left he)))

private theorem equations_iff (hs : Closed s) (σ : Name s → ℝ) :
    (Formula.all s (equation s)).Holds σ ↔ σ = extend s (restrict σ) := by
  rw [Formula.holds_all]
  constructor
  · intro h
    funext z
    rcases z with i | ⟨⟨a,b⟩,hg⟩
    · rfl
    have he := affine_eval σ h (.mul a b) (by
      intro w hw
      rw [products,List.mem_append,List.mem_singleton] at hw
      exact hw.elim (fun k => hs (a,b) hg k) (fun e => e.symm ▸ hg))
    rw [affine,dif_pos hg] at he
    exact he
  intro h g hg
  let ρ := restrict σ
  have eqn : (equation s g).Holds (extend s ρ) := by
    unfold equation
    rw [Formula.Holds,Expr.eval,affine_extend ρ g.1 (left (hs g hg)),
      affine_extend ρ g.2 (right (hs g hg)),affine,dif_pos (show (g.1,g.2) ∈ s from hg)]
    rfl
  exact h.symm ▸ eqn

private theorem body_extend (ρ : α → ℝ) (f : Formula α) (h : collect f ⊆ s) :
    (body s f).Holds (extend s ρ) ↔ f.Holds ρ := by
  induction f with
  | top | bot => rfl
  | lt a b | le a b | eq a b =>
    simp only [body,Formula.Holds,affine_extend ρ a (left h),affine_extend ρ b (right h)]
  | and _ _ ha hb | or _ _ ha hb =>
    simp only [body,Formula.Holds,ha (left h),hb (right h)]
  | not _ ha => exact not_congr (ha h)

/-- The gate equations determine every extra coordinate, even if the
original Boolean formula never needed the value of that subexpression. -/
theorem lower_iff (f : Formula α) (σ : Name (gates f) → ℝ) :
    (lower f).Holds σ ↔ f.Holds (restrict σ) ∧ σ = extend (gates f) (restrict σ) := by
  rw [lower,Formula.Holds,equations_iff (closed_gates f)]
  have he := body_extend (restrict σ) f (s := gates f) (fun _ h => List.mem_dedup.mpr h)
  constructor
  · rintro ⟨h,b⟩
    exact ⟨he.mp (h ▸ b),h⟩
  rintro ⟨b,h⟩
  exact ⟨h,h.symm ▸ he.mpr b⟩

theorem lower_extend (f : Formula α) (ρ : α → ℝ) :
    (lower f).Holds (extend (gates f) ρ) ↔ f.Holds ρ := by
  rw [lower_iff,restrict_extend,and_iff_left rfl]

/-- A bijection of satisfying assignments, stronger than preservation of
the existence of one satisfying assignment. -/
noncomputable def solutions_equiv (f : Formula α) :
    {σ // (lower f).Holds σ} ≃ {ρ // f.Holds ρ} where
  toFun σ := ⟨restrict σ.val,((lower_iff f σ.val).mp σ.property).1⟩
  invFun ρ := ⟨extend (gates f) ρ.val,(lower_extend f ρ.val).mpr ρ.property⟩
  left_inv σ := Subtype.ext ((lower_iff f σ.val).mp σ.property).2.symm
  right_inv _ := rfl

theorem unique_extension (f : Formula α) (ρ : α → ℝ) :
    f.Holds ρ ↔ ∃! σ, (lower f).Holds σ ∧ restrict σ = ρ := by
  constructor
  · intro h
    refine ⟨extend _ ρ,⟨(lower_extend _ _).mpr h,rfl⟩,?_⟩
    rintro σ ⟨hv,rfl⟩
    exact ((lower_iff f σ).mp hv).2
  rintro ⟨σ,⟨hv,rfl⟩,_⟩
  exact ((lower_iff f σ).mp hv).1

theorem lower_sat_iff (f : Formula α) : (lower f).Sat ↔ f.Sat := by
  constructor
  · rintro ⟨σ,h⟩
    exact ⟨_,((lower_iff f σ).mp h).1⟩
  rintro ⟨ρ,h⟩
  exact ⟨_,(lower_extend _ _).mpr h⟩

def solve (xs : List α) (f : Formula α) : Bool :=
  decideSat (names xs (gates f)) (lower f)

theorem solve_iff (xs : List α) (f : Formula α) (full : ∀ i, i ∈ xs) :
    solve xs f = true ↔ f.Sat := by
  rw [solve,decideSat_iff _ _ (full_names xs _ full),lower_sat_iff]

open HexagonCage in
theorem graph_quadratic {I : Type} (G : I → I → Prop) [DecidableEq I] [DecidableRel G]
    (atoms : List I) (hands : List (Hand I)) (capped : Bool) (full : ∀ i, i ∈ atoms) :
    let f := lower (graphFormula G atoms hands capped)
    f.Bounded 2 ∧ (f.Sat ↔ ∃ p, Model G hands p ∧ (capped = true → ∃ H, Completion G p H)) :=
  ⟨lower_degree _,(lower_sat_iff _).trans (graphFormula_sat_iff G atoms hands capped full)⟩

assert_kernel_only lower_degree
assert_kernel_only lower_iff
assert_kernel_only unique_extension
assert_kernel_only lower_sat_iff
assert_kernel_only solve_iff
assert_kernel_only graph_quadratic

end TetraStereo.Combinatorics.Universal.Quadratic
