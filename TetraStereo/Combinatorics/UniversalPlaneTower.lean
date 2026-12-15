import TetraStereo.Combinatorics.UniversalPlaneRadical

/-!
# Exact evaluation of local polynomial tests

Each variable is a rational coefficient times one square root. The
list of radicands is local to the test. We can discard repeated, zero,
negative and unit radicands. No number field or independence assumption
is needed. A repeated value is interpreted in the real numbers.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane
open Universal

variable {A α : Type}

def Ops.term (o : Ops A) (ρ : α → A) : Expr α → A
  | .var i => ρ i
  | .rat r => o.rat r
  | .add a b => o.add (o.term ρ a) (o.term ρ b)
  | .sub a b => o.sub (o.term ρ a) (o.term ρ b)
  | .mul a b => o.mul (o.term ρ a) (o.term ρ b)

def Ops.check (o : Ops A) (ρ : α → A) : Formula α → Bool
  | .top => true
  | .bot => false
  | .lt a b => o.pos (o.sub (o.term ρ b) (o.term ρ a))
  | .le a b => !o.pos (o.sub (o.term ρ a) (o.term ρ b))
  | .eq a b =>
    let x := o.term ρ a
    let y := o.term ρ b
    !o.pos (o.sub x y) && !o.pos (o.sub y x)
  | .and a b => o.check ρ a && o.check ρ b
  | .or a b => o.check ρ a || o.check ρ b
  | .not a => !o.check ρ a

variable {o : Ops A} {v : A → ℝ}

theorem Sound.term (s : Sound o v) (ρ : α → A) (e : Expr α) :
    v (o.term ρ e) = e.eval (v ∘ ρ) := by
  induction e <;> simp_all only [Ops.term,Expr.eval,Function.comp_apply,s.rat,s.add,s.sub,s.mul]

theorem Sound.check (s : Sound o v) (ρ : α → A) (e : Formula α) :
    o.check ρ e = true ↔ e.Holds (v ∘ ρ) := by
  induction e <;>
    simp_all only [Ops.check,Formula.Holds,Bool.and_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',← Bool.not_eq_true,s.pos,s.sub,s.term,sub_pos,not_lt,
      le_antisymm_iff.symm,Bool.false_eq_true]

structure Tower where
  A : Type
  ops : Ops A
  read : ℚ → ℚ → A

def ground : Tower := ⟨ℚ,base,fun c q => if q = 1 then c else 0⟩

def Tower.up (t : Tower) (q : ℚ) : Tower :=
  ⟨t.A × t.A,extend t.ops q,fun c d =>
    if d = q then (t.ops.rat 0,t.ops.rat c) else (t.read c d,t.ops.rat 0)⟩

def Tower.Valid (t : Tower) (rs : List ℚ) :=
  ∃ v : t.A → ℝ, Sound t.ops v ∧
    ∀ c : ℚ, ∀ q ∈ rs, v (t.read c q) = (c:ℝ) * Real.sqrt q

def tower : List ℚ → Tower
  | [] => ground
  | q::qs =>
    let t := tower qs
    if q ≤ 0 ∨ q = 1 ∨ q ∈ qs then t else t.up q

theorem tower_valid (rs : List ℚ) : (tower rs).Valid rs := by
  suffices ∃ v : (tower rs).A → ℝ, Sound (tower rs).ops v ∧
      ∀ c q : ℚ, q ≤ 0 ∨ q = 1 ∨ q ∈ rs →
        v ((tower rs).read c q) = (c:ℝ) * Real.sqrt q from
    let ⟨v,s,h⟩ := this
    ⟨v,s,fun c q e => h c q (.inr (.inr e))⟩
  induction rs with
  | nil =>
    refine ⟨_,base_sound,?_⟩
    intro c q h
    rcases h with h|rfl|h
    · have a : (q:ℝ) ≤ 0 := by exact_mod_cast h
      simp [tower,ground,Real.sqrt_eq_zero_of_nonpos a,ne_of_lt (lt_of_le_of_lt h zero_lt_one)]
    · simp [tower,ground]
    contradiction
  | cons q qs ih =>
    obtain ⟨v,s,h⟩ := ih
    rw [tower]
    by_cases easy : q ≤ 0 ∨ q = 1 ∨ q ∈ qs
    · rw [if_pos easy]
      refine ⟨v,s,?_⟩
      intro c d hd
      apply h
      simp only [List.mem_cons] at hd
      rcases hd with a|a|rfl|a <;> tauto
    rw [if_neg easy]
    refine ⟨_,extend_sound s q,?_⟩
    intro c d hd
    change extVal v q (if d = q then ((tower qs).ops.rat 0,(tower qs).ops.rat c)
      else ((tower qs).read c d,(tower qs).ops.rat 0)) = _
    by_cases eq : d = q
    · simp [extVal,eq,s.rat]
    have good : d ≤ 0 ∨ d = 1 ∨ d ∈ qs := by simpa [eq] using hd
    simp [extVal,eq,s.rat,h c d good]

assert_kernel_only Sound.check
assert_kernel_only tower_valid
end TetraStereo.Combinatorics.UniversalStereo.Plane
