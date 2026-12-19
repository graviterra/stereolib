import TetraStereo.Combinatorics.UniversalMolJointSheetsRecognize

/-!
# A single probe for two correlated polynomial observations

The realization space of the input formula may be infinite. The
finiteness condition here concerns only the two readings on that
space. The projected graph is obtained by eliminating exactly the
original variable names.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal

variable {I : Type} [DecidableEq I] (xs : List I) (f : Formula I) (u v : Expr I)

def scan : Formula (Fin 2 ⊕ I) :=
  .and (f.rename Sum.inr) (.eq (.var (.inl 1))
    (u.rename Sum.inr + .var (.inl 0) * v.rename Sum.inr))

def shadow : Graph :=
  (project (xs.map Sum.inr) (scan f u v)).rename (Sum.elim id fun _ => 0)

def pairs : Set (ℝ × ℝ) :=
  {p | ∃ ρ, f.Holds ρ ∧ p = (u.eval ρ,v.eval ρ)}

theorem shadow_iff (full : ∀ i, i ∈ xs) (b t : ℝ) :
    (shadow xs f u v).Holds ![b,t] ↔
      ∃ p ∈ pairs f u v, t = reading b p := by
  rw [shadow,Formula.holds_rename,project_iff]
  simp only [scan,Formula.Holds,Formula.holds_rename,
    Expr.eval_rename,Expr.eval]
  constructor
  · rintro ⟨σ,keep,ok,line⟩
    have x : σ (.inl 0) = b := keep _ (by simp)
    have y : σ (.inl 1) = t := keep _ (by simp)
    rw [x,y] at line
    exact ⟨_,⟨_,ok,rfl⟩,line⟩
  rintro ⟨p,⟨ρ,ok,rfl⟩,line⟩
  refine ⟨Sum.elim ![b,t] ρ,?_,ok,line⟩
  intro j miss
  cases j with
  | inl a => rfl
  | inr i => exact False.elim (miss (List.mem_map_of_mem (full i)))

theorem covers_shadow (full : ∀ i, i ∈ xs) (h : (pairs f u v).Finite) :
    Covers (shadow xs f u v) h.toFinset := by
  intro b t
  simp only [shadow_iff xs f u v full,h.mem_toFinset]

theorem recognizes_pair (full : ∀ i, i ∈ xs) :
    recognize (shadow xs f u v) = true ↔ (pairs f u v).Finite := by
  rw [recognize_iff]
  refine ⟨?_,fun h => ⟨_,covers_shadow xs f u v full h⟩⟩
  rintro ⟨S,h⟩
  refine S.finite_toSet.subset ?_
  intro p hp
  exact h.contained.mp (fun b => (shadow_iff xs f u v full _ _).mpr ⟨_,hp,rfl⟩)

def mix : Expr I := u + .rat (index (shadow xs f u v)) * v

def first : Scalar := intercept (shadow xs f u v) (index (shadow xs f u v))
def second : Scalar := slope (shadow xs f u v) (index (shadow xs f u v))

theorem mix_spec (full : ∀ i, i ∈ xs) (h : (pairs f u v).Finite) {ρ : I → ℝ}
    (ok : f.Holds ρ) :
    (first xs f u v).eval (fun _ => (mix xs f u v).eval ρ) = u.eval ρ ∧
      (second xs f u v).eval (fun _ => (mix xs f u v).eval ρ) = v.eval ρ := by
  have member : (u.eval ρ,v.eval ρ) ∈ h.toFinset :=
    h.mem_toFinset.mpr ⟨ρ,ok,rfl⟩
  have e := recovers (covers_shadow xs f u v full h) member
  simp only [decoded,reading,Prod.mk.injEq] at e
  simpa [first,second,mix] using e

assert_kernel_only shadow_iff
assert_kernel_only covers_shadow
assert_kernel_only recognizes_pair
assert_kernel_only mix_spec

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
