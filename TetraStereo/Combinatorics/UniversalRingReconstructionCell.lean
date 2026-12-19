import TetraStereo.Combinatorics.UniversalRingBoundaryPeak

/-!
# Finding the relevant copies without knowing their symmetries

Each entry of the perturbed table is decoded to the nearest distinct
value in the center table. This defines an open window using D alone.
The reconstruction accepts no marking or list of allowed permutations.
The marking enters only in the statement and proof of correctness.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Recover
open Universal.Choice.Orbit Equiv Set HexagonStrip Filter Topology
noncomputable section
variable {I Y : Type}

def cell (D : Table I) : Set (Table I) :=
  {E | ∀ i j, D i ≠ D j → |E i - D i| < |E i - D j|}

theorem center (D : Table I) : D ∈ cell D := by
  intro i j ne
  simpa using abs_pos.mpr (sub_ne_zero.mpr ne)

theorem cell_open [Fintype I] (D : Table I) : IsOpen (cell D) := by
  simp only [cell,Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop)

theorem reflects {D E : Table I} (e : E ∈ cell D) (g : Perm I) :
    relabel g E ∈ cell D ↔ Preserved D g := by
  constructor
  · intro f i j
    by_contra ne
    exact (lt_asymm (e (g i,g j) (i,j) ne)) (f (i,j) (g i,g j) (Ne.symm ne))
  · rintro h ⟨i,j⟩ k ne
    have eq := h i j
    simpa only [relabel,eq] using e (g i,g j) k (by rw [eq]; exact ne)

def free (E : Table I) := ∀ g, Preserved E g → g = 1

theorem relabel_mul (g k : Perm I) (E : Table I) :
    relabel k (relabel g E) = relabel (g*k) E := rfl

theorem injective {E : Table I} (e : free E) :
    Function.Injective (fun g : Perm I => relabel g E) := by
  intro g k eq
  have t : g * k⁻¹ = 1 := e _ ((relabel_iff _ _).mp (by
    rw [← relabel_mul,show relabel g E = relabel k E from eq,relabel_mul,mul_inv_cancel]
    rfl))
  exact mul_inv_eq_one.mp t

/-- The ground truth, used to specify the answer. -/
def stabilizer (m : Marking I) (D : Table I) : Subgroup (Perm I) where
  carrier := {g | Allowed m g ∧ Preserved D g}
  one_mem' := ⟨Allowed.refl m,fun _ _ => rfl⟩
  mul_mem' := by
    intro g k a b
    exact ⟨b.1.trans a.1,fun i j => (a.2 (k i) (k j)).trans (b.2 i j)⟩
  inv_mem' := by
    intro g a
    exact ⟨a.1.symm,fun i j => by simpa using (a.2 (g⁻¹ i) (g⁻¹ j)).symm⟩

/-- A set of tables obtained by one common reading inside the cell.
S is the family available for observation. -/
def cluster (read : Table I → Y) (S : Set (Table I)) (D E : Table I) :=
  {P | P ∈ cell D ∧ P ∈ S ∧ read E = read P}

/-- All simultaneous coordinate matches from a reference copy. -/
def recover (E : Table I) (B : Set (Table I)) : Set (Perm I) :=
  {g | relabel g E ∈ B}

variable {D E : Table I} {S : Set (Table I)} {m : Marking I} {read : Table I → Y}

theorem cluster_iff (h : Faithful m read) (near : E ∈ cell D) (P : Table I) :
    P ∈ cluster read S D E ↔ P ∈ S ∧ ∃ g ∈ stabilizer m D, relabel g E = P := by
  constructor
  · rintro ⟨p,s,r⟩
    obtain ⟨g,a,rfl⟩ := (h _ _).mp r
    exact ⟨s,g,⟨a,(reflects near g).mp p⟩,rfl⟩
  rintro ⟨s,g,a,rfl⟩
  exact ⟨(reflects near g).mpr a.2,s,(h _ _).mpr ⟨g,a.1,rfl⟩⟩

theorem exact_recovery (h : Faithful m read) (near : E ∈ cell D) (asym : free E)
    (avail : ∀ g ∈ stabilizer m D, relabel g E ∈ S) :
    recover E (cluster read S D E) = (stabilizer m D : Set (Perm I)) := by
  ext g
  change relabel g E ∈ cluster read S D E ↔ g ∈ stabilizer m D
  rw [cluster_iff h near]
  constructor
  · rintro ⟨_,k,a,eq⟩
    rwa [← injective asym eq]
  exact fun a => ⟨avail g a,g,a,rfl⟩

/-- In every neighborhood there are probes working even before saturation. -/
theorem arbitrarily_close [Fintype I] (hn : 3 ≤ Fintype.card I)
    {U : Set (I → V)} (hu : IsOpen U) {p : I → V} (hp : p ∈ U) :
    ∃ᶠ q in 𝓝 p, q ∈ U ∧ table q ∈ cell (table p) ∧ free (table q) ∧
      ∀ g : Perm I, Preserved (table p) g → relabel g (table q) ∈ table '' U := by
  have cellN := (cell_open (table p)).mem_nhds (center (table p))
  have stays : ∀ᶠ q in 𝓝 p, q ∈ U := hu.mem_nhds hp
  apply ((mem_closure_iff_frequently.mp (dense_asymmetric hn p)).and_eventually
    (stays.and (nearby_copies hu hp cellN))).mono
  rintro q ⟨a,u,s⟩
  exact ⟨u,(s (Equiv.refl I) (fun _ _ => rfl)).1,a,fun g e => (s g e).2⟩

theorem window_recovery [Fintype I] (hn : 3 ≤ Fintype.card I) (h : Faithful m read)
    {U : Set (I → V)} (hu : IsOpen U) {p : I → V} (hp : p ∈ U) :
    ∃ᶠ q in 𝓝 p, q ∈ U ∧ table q ∈ cell (table p) ∧ free (table q) ∧
      recover (table q) (cluster read (table '' U) (table p) (table q)) =
        (stabilizer m (table p) : Set (Perm I)) :=
  (arbitrarily_close hn hu hp).mono fun _ t =>
    ⟨t.1,t.2.1,t.2.2.1,exact_recovery h t.2.1 t.2.2.1 fun g a => t.2.2.2 g a.2⟩

assert_kernel_only center
assert_kernel_only cell_open
assert_kernel_only reflects
assert_kernel_only relabel_mul
assert_kernel_only injective
assert_kernel_only cluster_iff
assert_kernel_only exact_recovery
assert_kernel_only arbitrarily_close
assert_kernel_only window_recovery

end
end TetraStereo.Combinatorics.RingBoundary.Recover
