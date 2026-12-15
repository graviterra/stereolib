import TetraStereo.Combinatorics.UniversalOrbitGeometryClasses

/-!
# Compiling mirror outcomes for domains given by finite rational polynomial formulas

The first argument of a mirror relation is the candidate endpoint. The
second is the starting configuration. Only the endpoint is projected
out, leaving a formula for every real starting configuration.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
open UniversalStereo Energy.Scale
variable {α I : Type}

def selfF (g : Formula (α ⊕ α)) := g.rename (Sum.elim id id)

variable [DecidableEq α]

def projectF (xs : List α) (g : Formula (α ⊕ α)) : Formula α :=
  match xs with
  | [] => selfF g
  | i :: _ => someF xs i g

def pathF (xs : List α) (f : Formula α) : Formula (α ⊕ α) :=
  match xs with
  | [] => f.rename Sum.inl
  | i :: _ => reachable xs f i

def availableF (xs : List α) (g : Formula (α ⊕ α)) (f : Formula α) :=
  projectF xs (g.and (f.rename Sum.inl))

def linkedF (xs : List α) (g : Formula (α ⊕ α)) (f : Formula α) :=
  projectF xs (g.and (pathF xs f))

def bypassF (xs : List α) (g : Formula (α ⊕ α)) (f : Formula α) :=
  linkedF xs g (f.and (selfF g).not)

def statusF (xs : List α) (g : Formula (α ⊕ α)) (f : Formula α) : Outcome → Formula α
  | .achiral => selfF g
  | .unpaired => (selfF g).not.and (availableF xs g f).not
  | .separate => (selfF g).not.and ((availableF xs g f).and (linkedF xs g f).not)
  | .forced => (selfF g).not.and ((linkedF xs g f).and (bypassF xs g f).not)
  | .bypass => bypassF xs g f

variable [DecidableEq I] (atoms : List I) (m : Marking I) (f : Formula (XYZ I)) (s : Outcome)

def query := f.and (statusF (coordinates atoms) (mirrorF atoms m) f s)

def occurs := decideSat (coordinates atoms) (query atoms m f s)

def always := !(decideSat (coordinates atoms) (f.and (query atoms m f s).not))

def pinned (r : Record (XYZ I)) := verify (coordinates atoms) (query atoms m f s) r

def witness := extract (coordinates atoms) (query atoms m f s)

section Generic

omit [DecidableEq α] in
theorem selfF_iff (g : Formula (α ⊕ α)) (x : α → ℝ) :
    (selfF g).Holds x ↔ g.Holds (Sum.elim x x) := by
  have e : x ∘ Sum.elim id id = Sum.elim x x := by funext j; cases j <;> rfl
  rw [selfF,Formula.holds_rename,e]

variable {xs : List α} (full : ∀ i, i ∈ xs)
include full

theorem projectF_iff (g : Formula (α ⊕ α)) (x : α → ℝ) :
    (projectF xs g).Holds x ↔ ∃ y, g.Holds (Sum.elim y x) := by
  cases xs with
  | nil =>
    rw [projectF,selfF_iff]
    refine ⟨fun h => ⟨x,h⟩,?_⟩
    rintro ⟨y,hy⟩
    have e : y = x := by funext i; exact (List.not_mem_nil (full i)).elim
    exact e ▸ hy
  | cons i is => exact someF_iff _ full i _ _

theorem pathF_iff [Fintype α] (φ : Formula α) (x y : α → ℝ) :
    (pathF xs φ).Holds (Sum.elim y x) ↔ JoinedIn (domain φ) x y := by
  cases xs with
  | nil =>
    have e : y = x := by funext i; exact (List.not_mem_nil (full i)).elim
    subst y
    rw [pathF,Formula.holds_rename]
    exact ⟨fun h => JoinedIn.refl h,fun h => h.source_mem⟩
  | cons i is =>
    rw [pathF,reachable_iff full]
    exact ⟨JoinedIn.symm,JoinedIn.symm⟩

assert_kernel_only selfF_iff
assert_kernel_only projectF_iff
assert_kernel_only pathF_iff
end Generic

variable {atoms} (full : ∀ i, i ∈ atoms)
include full

theorem availableF_iff (x : XYZ I → ℝ) :
    (availableF (coordinates atoms) (mirrorF atoms m) f).Holds x ↔ available m (domain f) x := by
  simp only [availableF,projectF_iff (covers_coordinates _ full),Formula.Holds,mirrorF_iff full,
    Formula.holds_rename,available]
  rfl

variable [Fintype I]

theorem linkedF_iff (x : XYZ I → ℝ) :
    (linkedF (coordinates atoms) (mirrorF atoms m) f).Holds x ↔ linked m (domain f) x := by
  simp only [linkedF,projectF_iff (covers_coordinates _ full),Formula.Holds,mirrorF_iff full,
    pathF_iff (covers_coordinates _ full),linked]

theorem bypassF_iff (x : XYZ I → ℝ) :
    (bypassF (coordinates atoms) (mirrorF atoms m) f).Holds x ↔ bypass m (domain f) x := by
  have eq : domain (f.and (selfF (mirrorF atoms m)).not) =
      {z | z ∈ domain f ∧ Chiral m z} := by
    ext z
    simp only [domain,Set.mem_setOf,Formula.Holds,selfF_iff,mirrorF_iff full,Chiral,ne_eq]
  rw [bypassF,linkedF_iff _ _ full,eq,bypass]

theorem query_iff (x : XYZ I → ℝ) :
    (query atoms m f s).Holds x ↔ f.Holds x ∧ Is m (domain f) x s := by
  cases s <;>
    simp only [query,statusF,Formula.Holds,selfF_iff,mirrorF_iff full,availableF_iff _ _ full,
      linkedF_iff _ _ full,bypassF_iff _ _ full,Is,Chiral,ne_eq,not_not]

theorem occurs_iff :
    occurs atoms m f s = true ↔ ∃ x ∈ domain f, Is m (domain f) x s := by
  simp only [occurs,decideSat_iff _ _ (covers_coordinates _ full),Formula.Sat,query_iff _ _ _ full]
  rfl

theorem always_iff :
    always atoms m f s = true ↔ ∀ x ∈ domain f, Is m (domain f) x s := by
  simp only [always,Bool.not_eq_true',← Bool.not_eq_true,decideSat_iff _ _ (covers_coordinates _ full),
    Formula.Sat,Formula.Holds,query_iff _ _ _ full,not_exists,domain,Set.mem_setOf]
  constructor
  · intro h x hx
    by_contra ne
    exact h x ⟨hx,fun e => ne e.2⟩
  rintro h x ⟨hx,ne⟩
  exact ne ⟨hx,h x hx⟩

theorem pinned_iff {r : Record (XYZ I)} {x : XYZ I → ℝ}
    (tags : r.map Prod.fst = coordinates atoms) (hx : States r x) :
    pinned atoms m f s r = true ↔ f.Holds x ∧ Is m (domain f) x s := by
  have cov := covers_coordinates _ full
  rw [pinned,← query_iff _ _ _ full,verify_iff cov]
  constructor
  · rintro ⟨_,y,hy,h⟩
    have e := States.unique hy hx (by rwa [tags])
    exact e ▸ h
  exact fun h => ⟨tags,x,hx,h⟩

theorem witness_iff : occurs atoms m f s = true ↔
    ∃ r, witness atoms m f s = some r ∧ (∃! x, States r x) ∧
      ∀ x, States r x → (f.Holds x ∧ Is m (domain f) x s) ∧ ∀ i, IsAlgebraic ℚ (x i) := by
  have cov := covers_coordinates _ full
  simp only [occurs,decideSat_iff _ _ cov,extract_exact cov,query_iff _ _ _ full,witness]

assert_kernel_only availableF_iff
assert_kernel_only linkedF_iff
assert_kernel_only bypassF_iff
assert_kernel_only query_iff
assert_kernel_only occurs_iff
assert_kernel_only always_iff
assert_kernel_only pinned_iff
assert_kernel_only witness_iff

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror
