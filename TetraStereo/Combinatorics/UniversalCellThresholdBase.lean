import TetraStereo.Combinatorics.UniversalQuantified

/-!
# A symbolic lower endpoint for an upward closed family

The endpoint c is characterized by a single elimination. Every
accepted t is at least c, and every t strictly larger than c is
accepted. This leaves acceptance of c itself open. An empty family
has no endpoint. The resulting formula uses only rational literals
even when the endpoint is irrational.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Set

variable (f : Formula Unit)

def ray := {a : ℝ | f.Holds (fun _ => a)}

def Upward := ∀ a b : ℝ, a ≤ b → a ∈ ray f → b ∈ ray f

/-- The remaining name is the candidate threshold. The true name
denotes a universally quantified trial value. -/
def boundary : Formula Unit :=
  let trial := f.rename (fun _ => true)
  let check : Formula Bool :=
    .and (trial.imp (.le (.var false) (.var true)))
      ((Formula.lt (.var false) (.var true)).imp trial)
  (eliminate true check.not).not.rename (fun _ => ())

theorem boundary_spec (c : ℝ) :
    c ∈ ray (boundary f) ↔ ∀ t : ℝ, (t ∈ ray f → c ≤ t) ∧ (c < t → t ∈ ray f) := by
  simp [ray,boundary,Formula.holds_rename,eliminate_iff,Function.comp_def]

theorem above_inf (up : Upward f) (hne : (ray f).Nonempty) {t : ℝ}
    (ht : sInf (ray f) < t) : t ∈ ray f := by
  obtain ⟨a,ha,hat⟩ := exists_lt_of_csInf_lt hne ht
  exact up _ _ hat.le ha

theorem boundary_iff (up : Upward f) (hb : BddBelow (ray f)) (c : ℝ) :
    c ∈ ray (boundary f) ↔ (ray f).Nonempty ∧ c = sInf (ray f) := by
  rw [boundary_spec]
  constructor
  · intro h
    have ne : (ray f).Nonempty := ⟨c+1,(h _).2 (lt_add_one _)⟩
    refine ⟨ne,le_antisymm (le_csInf ne (fun t ht => (h t).1 ht)) ?_⟩
    by_contra! ht
    obtain ⟨b,hb',hlt⟩ := exists_between ht
    exact hlt.not_ge (csInf_le hb ((h b).2 hb'))
  rintro ⟨ne,rfl⟩ t
  exact ⟨fun ht => csInf_le hb ht,above_inf f up ne⟩

inductive Threshold where
  | unreachable
  | attained
  | unattained
  deriving Repr, DecidableEq

/-- Three outcomes for upward closed families bounded below. -/
def classify : Threshold :=
  if decideSat [()] f then
    if decideSat [()] ((boundary f).and f) then .attained else .unattained
  else .unreachable

theorem unit_sat_iff : decideSat [()] f = true ↔ (ray f).Nonempty := by
  rw [decideSat_iff _ _ (by simp)]
  exact ⟨fun ⟨ρ,hρ⟩ => ⟨ρ (),hρ⟩,fun ⟨t,ht⟩ => ⟨fun _ => t,ht⟩⟩

theorem classify_unreachable_iff : classify f = .unreachable ↔ ray f = ∅ := by
  rw [classify,← not_nonempty_iff_eq_empty,← unit_sat_iff]
  split <;> simp_all
  split <;> simp

theorem boundary_accepted_iff (up : Upward f) (hb : BddBelow (ray f)) :
    decideSat [()] ((boundary f).and f) = true ↔ sInf (ray f) ∈ ray f := by
  rw [unit_sat_iff]
  constructor
  · rintro ⟨t,ht,hf⟩
    exact ((boundary_iff f up hb t).mp ht).2 ▸ hf
  intro h
  exact ⟨_,(boundary_iff f up hb _).mpr ⟨⟨_,h⟩,rfl⟩,h⟩

assert_kernel_only boundary_spec
assert_kernel_only boundary_iff
assert_kernel_only classify_unreachable_iff
assert_kernel_only boundary_accepted_iff

end TetraStereo.Combinatorics.Universal.Cell
