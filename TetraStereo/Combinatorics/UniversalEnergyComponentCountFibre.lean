import TetraStereo.Combinatorics.UniversalEnergyComponentCountBound
import TetraStereo.Combinatorics.UniversalEnergyScaleSyntax

/-!
# A single syntactic component bound for every compact real fibre

Keep the parameters and the squared-distance centre free. Eliminate the
point realizing a local minimum and its neighbourhood quantifiers. The
degree sum in the single remaining value coordinate bounds the number
of components, uniformly over all specializations of those free names.
The centre is needed only for the proof and never needs to be computed.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.ComponentCount

open Set Scale

variable {α β σ : Type}

def fibre (F : Formula (α ⊕ β)) (b : β → ℝ) := {x | F.Holds (Sum.elim x b)}

def fibreF (F : Formula (α ⊕ β)) (b : β → σ) : Formula (α ⊕ σ) :=
  F.rename (Sum.elim Sum.inl (Sum.inr ∘ b))

theorem fibreF_iff (F : Formula (α ⊕ β)) (b : β → σ) (ρ : σ → ℝ) (x : α → ℝ) :
    (fibreF F b).Holds (Sum.elim x ρ) ↔ x ∈ fibre F (ρ ∘ b) := by
  have h : Sum.elim x ρ ∘ Sum.elim Sum.inl (Sum.inr ∘ b) = Sum.elim x (ρ ∘ b) := by
    funext i
    cases i <;> rfl
  rw [fibreF,Formula.holds_rename,h]
  rfl

def qF (c : α → σ) : List α → Expr (α ⊕ σ)
  | [] => 0
  | i::is =>
    let d : Expr (α ⊕ σ) := .var (.inr (c i)) - .var (.inl i)
    d*d + qF c is

theorem qF_eval (xs : List α) (c : α → σ) (ρ : σ → ℝ) (x : α → ℝ) :
    (qF c xs).eval (Sum.elim x ρ) = q xs (ρ ∘ c) x := by
  induction xs with
  | nil => simp [qF,q,delta]
  | cons i xs ih => simp [qF,q_cons,ih,sq]

variable [DecidableEq α] [DecidableEq σ] (xs : List α) (F : Formula (α ⊕ β))

def guardF (b : β → σ) (c w : α → σ) (r s : σ) : Formula σ :=
  everyF xs r ((fibreF F b).imp
    ((ltF xs (Sum.inr ∘ w) Sum.inl (.var (.inr s))).imp
      (.le (.var (.inr r)) (qF c xs))))

def localF (b : β → σ) (c : α → σ) (r : σ) : Formula σ :=
  someF xs r (.and (fibreF F b)
    (.and (.eq (qF c xs) (.var (.inr r)))
      (someF [()] (.inr r) (.and (.lt 0 (.var (.inl ())))
        (guardF xs F (Sum.inr ∘ Sum.inr ∘ b) (Sum.inr ∘ Sum.inr ∘ c)
          (Sum.inr ∘ Sum.inl) (.inr (.inr r)) (.inl ()))))))

variable [Fintype α] (full : ∀ i, i ∈ xs)
include full

theorem guardF_iff (b : β → σ) (c w : α → σ) (r s : σ) (ρ : σ → ℝ) (hs : 0 < ρ s) :
    (guardF xs F b c w r s).Holds ρ ↔
      ∀ z, z ∈ fibre F (ρ ∘ b) → dist (ρ ∘ w) z < ρ s → ρ r ≤ q xs (ρ ∘ c) z := by
  rw [guardF,everyF_iff _ full]
  apply forall_congr'
  intro z
  rw [Formula.holds_imp,fibreF_iff,Formula.holds_imp,
    ltF_iff xs full _ _ (Expr.var (Sum.inr s)) (Sum.elim z ρ) hs,
    Formula.Holds,qF_eval]
  rfl

theorem localF_iff (b : β → σ) (c : α → σ) (r : σ) (ρ : σ → ℝ) :
    (localF xs F b c r).Holds ρ ↔
      ρ r ∈ minValues (fibre F (ρ ∘ b)) (q xs (ρ ∘ c)) := by
  rw [localF,someF_iff _ full]
  apply exists_congr
  intro w
  rw [Formula.Holds,fibreF_iff,Formula.Holds,Formula.Holds,qF_eval,someF_iff [()] (by simp)]
  have aux (s : Unit → ℝ) (hs : 0 < s ()) :=
    guardF_iff xs F full (Sum.inr ∘ Sum.inr ∘ b) (Sum.inr ∘ Sum.inr ∘ c)
      (Sum.inr ∘ Sum.inl) (.inr (.inr r)) (.inl ()) (Sum.elim s (Sum.elim w ρ)) hs
  simp only [Formula.Holds,Expr.eval,Nat.cast_zero,Rat.cast_zero,Sum.elim_inl,Sum.elim_inr]
  rw [Scale.local_iff]
  constructor
  · rintro ⟨hw,e,s,hs,h⟩
    refine ⟨hw,e,s (),hs,?_⟩
    rw [e]
    exact (aux s hs).mp h
  rintro ⟨hw,e,s,hs,h⟩
  refine ⟨hw,e,fun _ => s,hs,(aux _ hs).mpr ?_⟩
  rw [e] at h
  exact h

variable [DecidableEq β]

def slice : Formula (Unit ⊕ α ⊕ β) :=
  localF xs F (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl) (.inl ())

def fibreBound : ℕ := cutBound (.inl ()) (slice xs F)

theorem minima_bound (b : β → ℝ) (c : α → ℝ) :
    (minValues (fibre F b) (q xs c)).Finite ∧
      (minValues (fibre F b) (q xs c)).ncard ≤ fibreBound xs F := by
  let ρ := Sum.elim (fun _ : Unit => (0:ℝ)) (Sum.elim c b)
  have spec (t : ℝ) (_ : t ∈ (univ : Set ℝ)) :
      t ∈ minValues (fibre F b) (q xs c) ↔
        (slice xs F).Holds (Function.update ρ (.inl ()) t) := by
    have hb : Function.update ρ (.inl ()) t ∘ Sum.inr ∘ Sum.inr = b := by
      funext i
      exact Function.update_of_ne Sum.inr_ne_inl t ρ
    have hc : Function.update ρ (.inl ()) t ∘ Sum.inr ∘ Sum.inl = c := by
      funext i
      exact Function.update_of_ne Sum.inr_ne_inl t ρ
    rw [slice,localF_iff xs F full,hb,hc,Function.update_self]
  simpa only [inter_univ,fibreBound] using
    countable_slice_bound (.inl ()) ρ (minValues_countable _ _) isOpen_univ (slice xs F) spec

theorem fibreBound_spec (b : β → ℝ) (hc : IsCompact (fibre F b)) :
    Finite (ConnectedComponents (fibre F b)) ∧
      Nat.card (ConnectedComponents (fibre F b)) ≤ fibreBound xs F :=
  bound xs full hc (minima_bound xs F full b)

assert_kernel_only localF_iff
assert_kernel_only minima_bound
assert_kernel_only fibreBound_spec

end TetraStereo.Combinatorics.Universal.Energy.ComponentCount
