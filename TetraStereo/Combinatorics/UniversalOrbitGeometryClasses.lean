import TetraStereo.Combinatorics.UniversalOrbitGeometry

/-!
# Five mutually exclusive outcomes of a mirror query

A path keeps its atom labels throughout. A permissible permutation is
allowed at the final comparison. Removing the entire achiral locus
before computing path components distinguishes passages requiring
an achiral configuration from passages that can avoid all such points.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror

variable {I : Type} (m : Marking I) (D : Set (XYZ I → ℝ)) (x : XYZ I → ℝ)

def Chiral := orbit m false x ≠ orbit m false (-x)

theorem chiral_injective (h : Function.Injective m.kind) :
    Chiral m x ↔ ¬ HexagonCage.Proper (UniversalStereo.decode x) (-UniversalStereo.decode x) := by
  apply not_congr
  rw [orbit_proper_iff]
  constructor
  · rintro ⟨π,p,e⟩
    have id' : π = Equiv.refl I := Equiv.ext fun i => h (p.1 i)
    subst π
    exact e
  exact fun e => ⟨Equiv.refl I,Allowed.refl m,e⟩

def available := ∃ y, orbit m false y = orbit m false (-x) ∧ y ∈ D

def linked := ∃ y, orbit m false y = orbit m false (-x) ∧ JoinedIn D x y

def bypass := linked m {z | z ∈ D ∧ Chiral m z} x

theorem linked_available (h : linked m D x) : available m D x := by
  obtain ⟨y,e,p⟩ := h
  exact ⟨y,e,p.target_mem⟩

theorem bypass_linked (h : bypass m D x) : linked m D x := by
  obtain ⟨y,e,p⟩ := h
  exact ⟨y,e,p.mono (fun _ hz => hz.1)⟩

theorem bypass_chiral (h : bypass m D x) : Chiral m x := by
  obtain ⟨_,_,p⟩ := h
  exact p.source_mem.2

inductive Outcome
  | achiral
  | unpaired
  | separate
  | forced
  | bypass
  deriving DecidableEq, Repr

def Is : Outcome → Prop
  | .achiral => ¬ Chiral m x
  | .unpaired => Chiral m x ∧ ¬ available m D x
  | .separate => Chiral m x ∧ available m D x ∧ ¬ linked m D x
  | .forced => Chiral m x ∧ linked m D x ∧ ¬ bypass m D x
  | .bypass => bypass m D x

theorem classification : ∃! status, Is m D x status := by
  by_cases a : Chiral m x
  · by_cases b : available m D x
    · by_cases c : linked m D x
      · by_cases d : bypass m D x
        · exact ⟨.bypass,d,by intro s h; cases s <;> simp_all [Is]⟩
        exact ⟨.forced,⟨a,c,d⟩,by intro s h; cases s <;> simp_all [Is]⟩
      have d : ¬ bypass m D x := mt (bypass_linked m D x) c
      exact ⟨.separate,⟨a,b,c⟩,by intro s h; cases s <;> simp_all [Is]⟩
    have c : ¬ linked m D x := mt (linked_available m D x) b
    have d : ¬ bypass m D x := mt (bypass_linked m D x) c
    exact ⟨.unpaired,⟨a,b⟩,by intro s h; cases s <;> simp_all [Is]⟩
  have d : ¬ bypass m D x := mt (bypass_chiral m D x) a
  exact ⟨.achiral,a,by intro s h; cases s <;> simp_all [Is]⟩

theorem forced_iff : Is m D x .forced ↔ Chiral m x ∧ linked m D x ∧
    ∀ y, orbit m false y = orbit m false (-x) → ∀ γ : Path x y,
      (∀ t, γ t ∈ D) → ∃ t, ¬ Chiral m (γ t) := by
  rw [Is]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h y e γ hγ
    by_contra! c
    exact h ⟨y,e,γ,fun t => ⟨hγ t,c t⟩⟩
  rintro h ⟨y,e,γ,hγ⟩
  obtain ⟨t,ne⟩ := h y e γ (fun t => (hγ t).1)
  exact ne (hγ t).2

assert_kernel_only chiral_injective
assert_kernel_only linked_available
assert_kernel_only bypass_linked
assert_kernel_only bypass_chiral
assert_kernel_only classification
assert_kernel_only forced_iff
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
