import TetraStereo.Combinatorics.UniversalRingNetworkOrdinary
import TetraStereo.Combinatorics.UniversalRingNetworkQuerySpectrum

/-!
# From a skeleton and rational squared distances to finite decisions

The catalogue ranges over the actual class of markings. No group needs
to be supplied. The tests below consume a finite spectrum of masks.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Set Universal.Choice.Orbit Equiv Recover Flex
variable {I : Type} [DecidableEq I] [Fintype I]
  (sites : List I) (bond : I → I → Prop) [DecidableRel bond] (D : I × I → ℚ)

def ambient : Finset (Perm I) :=
  ((allPerms sites).filter fun a => decide
    ((∀ i j, bond (a i) (a j) ↔ bond i j) ∧ ∀ i j, D (a i,a j) = D (i,j))).toFinset

def groups : Finset (Finset (Perm I)) :=
  ((paletteOn bond sites).map fun m =>
    (ambient sites bond D).filter fun a => preserves sites m a).toFinset

/- Keep the bounded quantifiers polymorphic in the element type. In
particular, enumerating a list of masks must never synthesize a loop
over the powerset of the entire permutation group. -/
def bounded {α : Type} (s : Finset α) (f : α → Bool) : Bool :=
  decide (∀ a ∈ s, f a = true)

def anyOf {α : Type} (s : Finset α) (f : α → Bool) : Bool :=
  decide (∃ a ∈ s, f a = true)

theorem bounded_iff {α : Type} (s : Finset α) (f : α → Bool) :
    bounded s f = true ↔ ∀ a ∈ s, f a = true := by simp [bounded]

theorem anyOf_iff {α : Type} (s : Finset α) (f : α → Bool) :
    anyOf s f = true ↔ ∃ a ∈ s, f a = true := by simp [anyOf]

def accepts (H S : Finset (Perm I)) (a : Perm I) : Bool :=
  anyOf H fun b => decide (a * b⁻¹ ∈ S)

def jointCheck (C : Finset (Finset (Perm I))) : Bool :=
  bounded (ambient sites bond D) fun a =>
    decide (a ≠ 1 → anyOf C (fun S => decide (a ∉ S)) = true)

def uniqueGroups (K : Finset (Perm I)) (Gs C : Finset (Finset (Perm I))) : Bool :=
  bounded Gs fun H => bounded Gs fun G =>
    decide (bounded C (fun S => bounded K (fun a =>
      decide (accepts H S a = accepts G S a))) = true → H = G)

def fitGroups (K : Finset (Perm I)) (Gs C : Finset (Finset (Perm I)))
    (data : Finset (Perm I) → Perm I → Bool) :=
  Gs.filter fun H => bounded C fun S => bounded K fun a => decide (data S a = accepts H S a)

def ordinaryCheck (C : Finset (Finset (Perm I))) : Bool :=
  uniqueGroups (ambient sites bond D) (groups sites bond D) C

/-- The equality bit for pose S and address a is all the decoder sees. -/
def decode (C : Finset (Finset (Perm I))) (data : Finset (Perm I) → Perm I → Bool) :=
  fitGroups (ambient sites bond D) (groups sites bond D) C data

theorem ordinary_spec (C : Finset (Finset (Perm I))) :
    ordinaryCheck sites bond D C = true ↔
      ∀ H ∈ groups sites bond D, ∀ G ∈ groups sites bond D,
        (∀ S ∈ C, ∀ a ∈ ambient sites bond D, accepts H S a = accepts G S a) → H = G := by
  simp only [ordinaryCheck,uniqueGroups,bounded_iff,decide_eq_true_eq]

theorem decode_spec (C : Finset (Finset (Perm I))) (data : Finset (Perm I) → Perm I → Bool)
    (H : Finset (Perm I)) :
    H ∈ decode sites bond D C data ↔ H ∈ groups sites bond D ∧
      ∀ S ∈ C, ∀ a ∈ ambient sites bond D, data S a = accepts H S a := by
  simp only [decode,fitGroups,Finset.mem_filter,bounded_iff,decide_eq_true_eq]

variable {p : I → V} (full : ∀ i, i ∈ sites) (hd : (fun ij => (D ij : ℝ)) = table p)

include full hd in
theorem ambient_iff (a : Perm I) : a ∈ ambient sites bond D ↔ a ∈ candidates bond p := by
  have all : a ∈ allPerms sites := mem_allPerms sites a (fun i e => (e (full i)).elim)
  rw [ambient,List.mem_toFinset,List.mem_filter,and_iff_right all,decide_eq_true_eq]
  change _ ↔ _ ∧ Preserved (table p) a
  rw [← hd]
  simp only [Preserved,Rat.cast_inj]

include full hd in
theorem groups_iff (H : Finset (Perm I)) :
    H ∈ groups sites bond D ↔ ∃ m, Marks bond m ∧
      (↑H : Set (Perm I)) = stabilizer m (table p) := by
  rw [groups,List.mem_toFinset,List.mem_map]
  have key (m : Marking I) (hm : Marks bond m) (a : Perm I) :
      a ∈ (ambient sites bond D).filter (fun g => preserves sites m g) ↔
        a ∈ stabilizer m (table p) := by
    rw [Finset.mem_filter,ambient_iff sites bond D full hd,preserves_iff full]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨supported hm h,h.1⟩⟩
  constructor
  · rintro ⟨m,u,rfl⟩
    have h := paletteOn_sound bond sites u
    exact ⟨m,h,Set.ext (key m h)⟩
  rintro ⟨m,hm,eq⟩
  obtain ⟨n,h,agree⟩ := paletteOn_complete bond sites full m hm
  refine ⟨n,h,?_⟩
  ext a
  rw [key n (paletteOn_sound bond sites h)]
  change _ ↔ a ∈ (↑H : Set (Perm I))
  rw [eq]
  exact and_congr (agree a) Iff.rfl

/-- The finite analogue of the ordinary response function. -/
theorem accepts_iff {H : Finset (Perm I)} {G : Subgroup (Perm I)}
    (eq : (↑H : Set (Perm I)) = G) (S : Finset (Perm I)) (a : Perm I) :
    accepts H S a = true ↔ hit G ↑S a := by
  simp only [accepts,anyOf_iff,decide_eq_true_eq]
  change (∃ b ∈ (↑H : Set (Perm I)), _) ↔ _
  rw [eq]
  rfl

/-- A compressed description of a window by its complete mask spectrum. -/
def Represents (C : Finset (Finset (Perm I))) (X : Set (Table I)) :=
  ∀ S : Finset (Perm I), S ∈ C ↔ (↑S : Set (Perm I)) ∈ mask '' X

variable {C : Finset (Finset (Perm I))} {X : Set (Table I)}

theorem Represents.lift (spec : Represents C X) {S : Set (Perm I)} (h : S ∈ mask '' X) :
    ∃ T ∈ C, (↑T : Set (Perm I)) = S := by
  classical
  exact ⟨S.toFinite.toFinset,(spec _).mpr (by simpa using h),S.toFinite.coe_toFinset⟩

include full hd in
theorem jointCheck_iff (w : Window bond p X) (spec : Represents C X) :
    jointCheck sites bond D C = true ↔ JointIdentifies bond p X := by
  rw [jointCheck,joint_criterion w]
  simp only [bounded_iff,anyOf_iff,decide_eq_true_eq]
  simp only [ambient_iff sites bond D full hd]
  constructor
  · intro h g hg ne
    obtain ⟨S,s,n⟩ := h g hg ne
    exact ⟨_,(spec S).mp s,n⟩
  intro h g hg ne
  obtain ⟨S,s,n⟩ := h g hg ne
  obtain ⟨T,t,rfl⟩ := spec.lift s
  exact ⟨T,t,n⟩

assert_kernel_only bounded_iff
assert_kernel_only anyOf_iff
assert_kernel_only ordinary_spec
assert_kernel_only decode_spec
assert_kernel_only ambient_iff
assert_kernel_only groups_iff
assert_kernel_only accepts_iff
assert_kernel_only Represents.lift
assert_kernel_only jointCheck_iff

end TetraStereo.Combinatorics.RingBoundary.Network
