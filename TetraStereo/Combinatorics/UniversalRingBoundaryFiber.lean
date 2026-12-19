import TetraStereo.Combinatorics.UniversalRingBoundaryMultiplicity

/-!
# A neighborhood in which precisely the colliding copies remain

A faithful reading of the unlabelled table identifies exactly the
allowed relabellings. It need not use distances in any particular
order. No continuity of this reading or topology of its outputs is
needed. All neighborhoods in this file are on the input side.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Filter Topology Set
noncomputable section
open scoped Classical

variable {I Y : Type} (m : Marking I)

def Faithful (read : Table I → Y) :=
  ∀ E F, read E = read F ↔ ∃ g, Allowed m g ∧ relabel g E = F

def orbit (E : Table I) : Set (Table I) := {F | ∃ g, Allowed m g ∧ relabel g E = F}

theorem orbit_faithful : Faithful m (orbit m) := by
  intro E F
  constructor
  · intro e
    have mem : F ∈ orbit m F := ⟨_,Allowed.refl m,rfl⟩
    rwa [← e] at mem
  rintro ⟨g,a,rfl⟩
  ext H
  constructor
  · rintro ⟨h,b,rfl⟩
    refine ⟨h.trans g.symm,b.trans a.symm,?_⟩
    funext ⟨i,j⟩
    simp [relabel]
  rintro ⟨h,b,rfl⟩
  exact ⟨h.trans g,b.trans a,rfl⟩

theorem relabel_cont (g : Perm I) : Continuous (relabel g) := by
  unfold relabel
  fun_prop

theorem relabel_iff (g : Perm I) (D : Table I) : relabel g D = D ↔ Preserved D g := by
  simp only [funext_iff, Prod.forall, relabel, Preserved]

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- A single neighborhood excludes every relabelling that moves D. -/
theorem isolate (D : Table I) :
    ∃ W ∈ 𝓝 D, ∀ E ∈ W, ∀ g, relabel g E ∈ W → Preserved D g := by
  have near : ∀ᶠ p : Table I × Table I in 𝓝 (D,D),
      ∀ g : Perm I, relabel g p.1 = p.2 → Preserved D g := by
    rw [eventually_all]
    intro g
    by_cases h : Preserved D g
    · exact Eventually.of_forall fun _ _ => h
    have sep := (isClosed_eq ((relabel_cont g).comp
      (continuous_fst (Y := Table I))) continuous_snd).isOpen_compl
    exact (show ∀ᶠ p : Table I × Table I in 𝓝 (D,D), relabel g p.1 ≠ p.2 from
      sep.mem_nhds (fun e => h ((relabel_iff g D).mp e))).mono fun _ ne e => (ne e).elim
  obtain ⟨U,u,V,v,sub⟩ := mem_nhds_prod_iff.mp near
  exact ⟨U ∩ V,inter_mem u v,fun E e g f => sub (a := (E,relabel g E)) ⟨e.1,f.2⟩ g rfl⟩

variable (S : Set (Table I)) {read : Table I → Y}

def copies (D E : S) := (fixes m S D).image (fun g => relabel g E.val)

/-- Every sufficiently small neighborhood sees exactly the same list
of local copies for all sufficiently close feasible E. The neighborhood
is chosen first and the allowed proximity of E depends on it. -/
theorem local_fiber (h : Faithful m read) (D : S) :
    ∃ W ∈ 𝓝 D.val, ∀ V ∈ 𝓝 D.val, V ⊆ W → ∀ᶠ E : S in 𝓝 D,
      (copies m S D E : Set (Table I)) = V ∩ {F | read E.val = read F} := by
  obtain ⟨W,w,sep⟩ := isolate D.val
  refine ⟨W,w,fun V v sub => ?_⟩
  have stays : ∀ᶠ E : S in 𝓝 D, ∀ g : Perm I, Preserved D.val g → relabel g E.val ∈ V := by
    rw [eventually_all]
    intro g
    by_cases p : Preserved D.val g
    · have near : V ∈ 𝓝 (relabel g D.val) := by rwa [(relabel_iff _ _).mpr p]
      have passes : ∀ᶠ E : S in 𝓝 D, relabel g E.val ∈ V :=
        ((relabel_cont g).comp continuous_subtype_val).continuousAt (x := D) near
      exact passes.mono fun _ e _ => e
    exact Eventually.of_forall fun _ e => (p e).elim
  have ev : ∀ᶠ E : S in 𝓝 D, E.val ∈ W := continuous_subtype_val.continuousAt w
  filter_upwards [stays,ev] with E stay e
  ext F
  simp only [Finset.mem_coe, copies, Finset.mem_image, mem_fixes, Set.mem_inter_iff,
    Set.mem_setOf_eq, h _ _]
  constructor
  · rintro ⟨g,⟨a,p⟩,rfl⟩
    exact ⟨stay g p,g,a,rfl⟩
  rintro ⟨f,g,a,rfl⟩
  exact ⟨g,⟨a,sep E.val e g (sub f)⟩,rfl⟩

assert_kernel_only orbit_faithful
assert_kernel_only relabel_cont
assert_kernel_only relabel_iff
assert_kernel_only isolate
assert_kernel_only local_fiber

end
end TetraStereo.Combinatorics.RingBoundary
