import TetraStereo.Combinatorics.UniversalHingeSpatial

/-!
# Ordered distance constraints

A row fixes a site by one, two or three distances to earlier sites.
Omitted sites are free inputs. Rows are stored last first. The step
operator reads earlier sites and a trial value for the site it writes.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
open Filter Topology
variable {I : Type}

inductive Pins (I : Type) where
  | one (a : I) (r : ℚ)
  | two (a b : I) (r s : ℚ)
  | three (a b c : I) (r s t : ℚ)

def Pins.uses : Pins I → List I
  | .one a _ => [a]
  | .two a b _ _ => [a,b]
  | .three a b c _ _ _ => [a,b,c]

def Pins.Fits (p : I → V) (x : V) : Pins I → Prop
  | .one a r => ‖x-p a‖^2 = r
  | .two a b r s => ‖x-p a‖^2 = r ∧ ‖x-p b‖^2 = s
  | .three a b c r s t => ‖x-p a‖^2 = r ∧ ‖x-p b‖^2 = s ∧ ‖x-p c‖^2 = t

def Pins.Regular (p : I → V) (x : V) : Pins I → Prop
  | .one a _ => x ≠ p a
  | .two a b _ _ => cp (p b-p a) (x-p a) ≠ 0
  | .three a b c _ _ _ => det (x-p a) (p b-p a) (p c-p a) ≠ 0

structure Step (I : Type) where
  site : I
  pins : Pins I

def Satisfies (rs : List (Step I)) (p : I → V) : Prop :=
  ∀ r ∈ rs, r.pins.Fits p (p r.site)

def Regular (rs : List (Step I)) (p : I → V) : Prop :=
  ∀ r ∈ rs, r.pins.Regular p (p r.site)

def Ordered : List (Step I) → Prop
  | [] => True
  | r::rs => r.site ∉ r.pins.uses ∧
    (∀ t ∈ rs, t.site ≠ r.site ∧ r.site ∉ t.pins.uses) ∧ Ordered rs

theorem Pins.stable [DecidableEq I] (u : Pins I) {i : I} (h : i ∉ u.uses)
    (p : I → V) (x v : V) :
    u.Fits (Function.update p i v) x ↔ u.Fits p x := by
  cases u <;> simp [uses] at h
  · simp [Fits,Function.update_of_ne (Ne.symm h)]
  · simp [Fits,Function.update_of_ne (Ne.symm h.1),Function.update_of_ne (Ne.symm h.2)]
  simp [Fits,Function.update_of_ne (Ne.symm h.1),Function.update_of_ne (Ne.symm h.2.1),
    Function.update_of_ne (Ne.symm h.2.2)]

theorem Ordered.extend [DecidableEq I] {r : Step I} {rs : List (Step I)}
    (h : Ordered (r::rs)) {p : I → V} (f : Satisfies rs p) {v : V}
    (g : r.pins.Fits p v) : Satisfies (r::rs) (Function.update p r.site v) := by
  rw [Ordered] at h
  intro t ht
  rcases List.mem_cons.mp ht with e|e
  · subst t
    rw [Function.update_self,Pins.stable _ h.1]
    exact g
  rw [Function.update_of_ne (h.2.1 t e).1,Pins.stable _ (h.2.1 t e).2]
  exact f t e

assert_kernel_only Pins.stable
assert_kernel_only Ordered.extend
end
end TetraStereo.Combinatorics.Universal.Packing
