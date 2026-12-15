import TetraStereo.Combinatorics.UniversalBinaryLex
import TetraStereo.Combinatorics.UniversalEnergyComponentCountMargins

namespace TetraStereo.Combinatorics.Universal.Binary

namespace Select
open Energy.ComponentCount
variable {X P : Type}

/-!
# A compact slice for every nonempty real fiber, even for strict tests

The leading variable is a common margin t with 0 < t ≤ 1. Every original
coordinate satisfies |x| t ≤ 1. A feasible point gives a positive lower
bound on the best t. Above any such bound the search set is compact.
-/

theorem compact_first (xs : List X) {S : Set (X → ℝ)}
    (c : IsCompact S) (h : S.Nonempty) : ∃ x, first S xs x := by
  induction xs generalizing S with
  | nil =>
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hx,fun _ _ => id⟩
  | cons i xs ih =>
    obtain ⟨y,hy,top⟩ := c.exists_isMaxOn h (continuous_apply i).continuousOn
    obtain ⟨x,⟨hx,e⟩,best⟩ := ih
      (c.inter_right (isClosed_eq (continuous_apply i) (continuous_const (y:=y i))))
      ⟨y,hy,rfl⟩
    change x i = y i at e
    refine ⟨x,hx,fun z hz a => ?_⟩
    have b : z i ≤ y i := top hz
    rcases a with l|⟨t,w⟩
    · exact (not_lt.mpr b) (e ▸ l)
    exact best z ⟨hz,t.symm.trans e⟩ w

abbrev Aux (X P : Type) := Option X ⊕ P

def liftKey : X ⊕ P → Aux X P := Sum.map some id

def unbox (x : Option X → ℝ) (p : P → ℝ) : X ⊕ P → ℝ :=
  Sum.elim (fun i => x (some i)) p

def room (xs : List X) (f : Formula (X ⊕ P)) : Formula (Aux X P) :=
  let t : Expr (Aux X P) := .var (.inl none)
  .and (.and (.lt 0 t) (.le t 1))
    (.and (Formula.all xs fun i =>
      let v := t * .var (.inl (some i))
      .and (.le (-1) v) (.le v 1))
      ((positive f true).marginF liftKey (.inl none)))

def bounded (x : Option X → ℝ) := ∀ i, -1 ≤ x none * x (some i) ∧ x none * x (some i) ≤ 1

theorem room_iff (xs : List X) (full : ∀ i, i ∈ xs) (f : Formula (X ⊕ P)) (p : P → ℝ)
    (x : Option X → ℝ) :
    x ∈ fiber (room xs f) p ↔
      (0 < x none ∧ x none ≤ 1) ∧ bounded x ∧
      (positive f true).safe (unbox x p) (x none) := by
  have e : Sum.elim x p ∘ liftKey = unbox x p := by funext i; cases i <;> rfl
  simp [fiber,room,Positive.marginF_iff,e,full,bounded]

theorem safe_closed (p : P → ℝ) (F : Positive (X ⊕ P)) :
    IsClosed {x : Option X → ℝ | F.safe (unbox x p) (x none)} := by
  have c : Continuous (fun x => unbox (X:=X) x p) := by
    apply continuous_pi
    rintro (i|j)
    · exact continuous_apply _
    exact continuous_const
  have e (a : Expr (X ⊕ P)) := (Energy.continuous_eval a).comp c
  induction F with
  | weak a b => exact isClosed_le (e a) (e b)
  | strict a b => exact isClosed_le ((e a).add (continuous_apply none)) (e b)
  | both _ _ h k => exact h.inter k
  | either _ _ h k => exact h.union k

theorem room_compact (xs : List X) (full : ∀ i, i ∈ xs) (f : Formula (X ⊕ P)) (p : P → ℝ)
    {r : ℝ} (pos : 0 < r) (small : r ≤ 1) :
    IsCompact (fiber (room xs f) p ∩ {x | r ≤ x none}) := by
  let S := fiber (room xs f) p ∩ {x | r ≤ x none}
  have c : IsClosed S := by
    have a : IsClosed {x : Option X → ℝ | bounded x} := by
      unfold bounded
      rw [Set.setOf_forall]
      apply isClosed_iInter
      intro i
      have m := (continuous_apply (A:=fun _ : Option X => ℝ) none).mul
        (continuous_apply (some i))
      exact (isClosed_le continuous_const m).inter (isClosed_le m continuous_const)
    have ee : S = {x | r ≤ x none ∧ x none ≤ 1} ∩
        ({x | bounded x} ∩ {x | (positive f true).safe (unbox x p) (x none)}) := by
      ext x
      simp only [S,Set.mem_inter_iff,Set.mem_setOf_eq,room_iff xs full]
      exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,
        fun h => ⟨⟨⟨pos.trans_le h.1.1,h.1.2⟩,h.2⟩,h.1.1⟩⟩
    rw [ee]
    exact ((isClosed_le continuous_const (continuous_apply none)).inter
      (isClosed_le (continuous_apply none) continuous_const)).inter (a.inter (safe_closed ..))
  apply (isCompact_univ_pi fun _ : Option X => (isCompact_Icc (a:=-1/r) (b:=1/r))).of_isClosed_subset c
  intro x hx i _
  obtain ⟨⟨h,b⟩,c,_⟩ := (room_iff xs full f p x).mp hx.1
  have m : r ≤ x none := hx.2
  cases i with
  | none =>
    exact ⟨le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) pos.le) h.le,
      b.trans ((le_div_iff₀ pos).mpr (by simpa using small))⟩
  | some i =>
    have v := c i
    rw [Set.mem_Icc,div_le_iff₀ pos,le_div_iff₀ pos]
    rcases le_total 0 (x (some i)) with s|s
    · constructor <;> nlinarith [mul_le_mul_of_nonneg_left m s]
    constructor <;> nlinarith [mul_le_mul_of_nonpos_left m s]

assert_kernel_only compact_first
assert_kernel_only room_iff
assert_kernel_only room_compact
end Select
end TetraStereo.Combinatorics.Universal.Binary
