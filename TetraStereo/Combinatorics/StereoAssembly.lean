import Mathlib.Data.Bool.Basic
import Mathlib.Data.Set.Image
import Mathlib.Logic.Function.Basic
import TetraStereo.KernelOnly

/-! # Independent XOR controls and Sidon families of stereochemical words

An assignment chooses one setting of each control, with possibly different
setting types. Every assignment is allowed. The readout is a binary word
on arbitrary sites. A fixed change of one setting has the same XOR effect
in every context. This includes any sitewise XOR of local readouts.

If three or more words occur and each nonzero difference identifies its
unordered pair of words, the entire readout factors through one control.
The factorization argument does not require a finite number of sites.
-/

namespace TetraStereo.Combinatorics.StereoAssembly

open Function

variable {Site I : Type*} {Setting : I → Type*}

abbrev Word (Site : Type*) := Site → Bool

/-- Sitewise difference, also the operation for assembling contributions. -/
def delta (a b : Word Site) : Word Site := fun j => a j ^^ b j

/-- Nonzero differences uniquely identify unordered pairs of output words. -/
def Sidon (S : Set (Word Site)) : Prop :=
  ∀ ⦃a b c d⦄, a ∈ S → b ∈ S → c ∈ S → d ∈ S → a ≠ b → delta a b = delta c d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Three distinct outputs, without imposing finiteness on the setting spaces. -/
def HasThree (f : (∀ i, Setting i) → Word Site) : Prop :=
  ∃ x y z, f x ≠ f y ∧ f x ≠ f z ∧ f y ≠ f z

section Independent

variable [DecidableEq I] {f : (∀ i, Setting i) → Word Site}

/-- The difference between two settings is independent of all other controls. -/
def Independent (f : (∀ i, Setting i) → Word Site) : Prop :=
  ∀ (i : I) (s t : ∀ j, Setting j) (a b : Setting i),
    delta (f (update s i a)) (f (update s i b)) =
    delta (f (update t i a)) (f (update t i b))

/-- A control can change at least one site in at least one context. -/
def Active (f : (∀ i, Setting i) → Word Site) (i : I) : Prop :=
  ∃ (s : ∀ j, Setting j) (a b : Setting i), f (update s i a) ≠ f (update s i b)

private theorem delta_cancel {a b c : Word Site} (h : delta a b = delta a c) : b = c := by
  funext j
  have hj := congrFun h j
  simpa [delta] using hj

omit [DecidableEq I] in
private theorem third (many : HasThree f) (p q : Word Site) :
    ∃ s, f s ≠ p ∧ f s ≠ q := by
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := many
  by_contra fail
  have pair (s) : f s = p ∨ f s = q := by
    by_cases h : f s = p
    · exact Or.inl h
    · exact Or.inr (by_contra fun h' => fail ⟨s, h, h'⟩)
  rcases pair x with hx | hx <;> rcases pair y with hy | hy <;>
    rcases pair z with hz | hz <;> simp_all

/-- Each active pair is transported as an unordered pair to any context. -/
theorem transport_pair (ind : Independent f) (sid : Sidon (Set.range f))
    (i : I) (s t : ∀ j, Setting j) (a b : Setting i)
    (ne : f (update s i a) ≠ f (update s i b)) :
    (f (update s i a) = f (update t i a) ∧ f (update s i b) = f (update t i b)) ∨
    (f (update s i a) = f (update t i b) ∧ f (update s i b) = f (update t i a)) :=
  sid ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ne (ind i s t a b)

/-- A third word fixes the orientation of a transported pair. Every word then
depends only on the setting of the active control. -/
theorem factor_through_active (ind : Independent f) (sid : Sidon (Set.range f))
    (many : HasThree f) {i : I} (act : Active f i) :
    ∃ g : Setting i → Word Site, ∀ s, f s = g (s i) := by
  obtain ⟨s, a, b, hab⟩ := act
  obtain ⟨u, hua, hub⟩ := third many (f (update s i a)) (f (update s i b))
  -- In context u the settings a, b and u i give three distinct words.
  have distinct : f (update u i a) ≠ f (update u i b) ∧
      f (update u i a) ≠ f u ∧ f (update u i b) ≠ f u := by
    rcases transport_pair ind sid i s u a b hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← ha, ← hb]
      exact ⟨hab, hua.symm, hub.symm⟩
    · rw [← ha, ← hb]
      exact ⟨hab.symm, hub.symm, hua.symm⟩
  refine ⟨fun c => f (update u i c), fun t => ?_⟩
  -- The two pairs sharing the setting a must still share that same word.
  have anchor : f (update u i a) = f (update t i a) := by
    rcases transport_pair ind sid i u t a b distinct.1 with hit | swap
    · exact hit.1
    have ac := transport_pair ind sid i u t a (u i) (by
      rw [update_eq_self]
      exact distinct.2.1)
    rw [update_eq_self] at ac
    rcases ac with hit | other
    · exact hit.1
    · exact (distinct.2.2 (swap.2.trans other.2.symm)).elim
  have all := ind i t u a (t i)
  rw [update_eq_self, ← anchor] at all
  exact delta_cancel all

/-- No two distinct independent controls can both vary a Sidon family of
three or more words. -/
theorem at_most_one_active (ind : Independent f) (sid : Sidon (Set.range f))
    (many : HasThree f) {i j : I} (hi : Active f i) (hj : Active f j) : i = j := by
  obtain ⟨g, hg⟩ := factor_through_active ind sid many hi
  obtain ⟨s, a, b, ne⟩ := hj
  by_contra h
  apply ne
  rw [hg, hg, update_of_ne h, update_of_ne h]

end Independent

/-- XOR any finite list of contributions with a fixed reference word.
The local contribution can involve any subset of the sites. -/
def assemble (base : Word Site) (part : ∀ i, Setting i → Word Site) :
    List I → (∀ i, Setting i) → Word Site
  | [], _ => base
  | i :: rest, s => delta (part i (s i)) (assemble base part rest s)

private theorem exchange (a b c d : Word Site) :
    delta (delta a b) (delta c d) = delta (delta a c) (delta b d) := by
  funext j
  simp only [delta]
  cases a j <;> cases b j <;> cases c j <;> cases d j <;> rfl

variable [DecidableEq I] (base : Word Site) (part : ∀ i, Setting i → Word Site)

/-- The abstract independence law follows directly from the XOR readout. -/
theorem assemble_independent (controls : List I) : Independent (assemble base part controls) := by
  induction controls with
  | nil => intro i s t a b; rfl
  | cons j rest ih =>
    intro i s t a b
    simp only [assemble, exchange (part j _) (assemble base part rest _), ih i s t a b]
    by_cases h : j = i
    · subst j
      simp only [update_self]
    · simp only [update_of_ne h]
      congr 1
      funext k
      simp [delta]

omit [DecidableEq I] in
private theorem assemble_agree (controls : List I) (s t : ∀ i, Setting i)
    (h : ∀ i ∈ controls, s i = t i) :
    assemble base part controls s = assemble base part controls t := by
  induction controls with
  | nil => rfl
  | cons j rest ih =>
    simp only [assemble, h j (List.mem_cons_self ..), ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

private theorem active_exists {f : (∀ i, Setting i) → Word Site} (many : HasThree f)
    (controls : List I)
    (support : ∀ s t, (∀ i ∈ controls, s i = t i) → f s = f t) :
    ∃ i, Active f i := by
  by_contra none
  induction controls with
  | nil =>
    obtain ⟨x, y, _, ne, _⟩ := many
    exact ne (support x y (by simp))
  | cons i rest ih =>
    apply ih
    intro s t agree
    have unchanged : f s = f (update s i (t i)) := by
      by_contra h
      exact none ⟨i, s, s i, t i, by rwa [update_eq_self]⟩
    refine unchanged.trans (support _ t ?_)
    intro j hj
    by_cases h : j = i
    · subst j
      exact update_self _ _ _
    · rw [update_of_ne h]
      exact agree j ((List.mem_cons.mp hj).resolve_left h)

/-- For any finite assembly and arbitrary site set, a Sidon range with at
least three words has exactly one active control, which determines the word. -/
theorem sidon_assembly (controls : List I)
    (sid : Sidon (Set.range (assemble base part controls)))
    (many : HasThree (assemble base part controls)) :
    ∃! i, Active (assemble base part controls) i ∧
      ∃ g : Setting i → Word Site, ∀ s, assemble base part controls s = g (s i) := by
  have ind := assemble_independent base part controls
  obtain ⟨i, hi⟩ := active_exists many controls (assemble_agree base part controls)
  exact ⟨i, ⟨hi, factor_through_active ind sid many hi⟩,
    fun _ h => at_most_one_active ind sid many h.1 hi⟩

end TetraStereo.Combinatorics.StereoAssembly

assert_kernel_only TetraStereo.Combinatorics.StereoAssembly.transport_pair
assert_kernel_only TetraStereo.Combinatorics.StereoAssembly.factor_through_active
assert_kernel_only TetraStereo.Combinatorics.StereoAssembly.at_most_one_active
assert_kernel_only TetraStereo.Combinatorics.StereoAssembly.assemble_independent
assert_kernel_only TetraStereo.Combinatorics.StereoAssembly.sidon_assembly
