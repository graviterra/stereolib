import TetraStereo.Combinatorics.UniversalContactRemote

/-!
# The sharp lower bound on the remote contact

The shared flat pose at the critical bound joins both endpoint
sign patterns. Its two paths already have distinct vertices. Relaxing
the bound retains those same paths, even if the relaxed model also
permits coincident tips. The endpoints fit up to 8/3 while a path
exists only up to 2. Both thresholds are attained.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Remote

variable {p q : Sites} {r : ℝ}

theorem critical (hp : Endpoint true p) (hq : Endpoint false q) :
    JoinedIn (system 2) p q := by
  obtain ⟨z,hz,_,a,b,_⟩ := midpoint hp hq
  have safe : IntervalScreen (screen 2) := contacts_screen es Prod.fst Prod.snd (lo 2) hi
  have left : JoinedIn (system 2) p z :=
    a.join one_pos k_pos safe (hp.mem_iff.mpr (by norm_num)) hz
  have right : JoinedIn (system 2) q z :=
    b.join one_pos k_pos safe (hq.mem_iff.mpr (by norm_num)) hz
  exact left.trans right.symm

theorem path_iff (hp : Endpoint true p) (hq : Endpoint false q) :
    JoinedIn (system r) p q ↔ r ≤ 2 :=
  ⟨threshold hp hq,fun h => (critical hp hq).mono (mono h)⟩

theorem injective_path_iff (hp : Endpoint true p) (hq : Endpoint false q) :
    JoinedIn {z | z ∈ system r ∧ Function.Injective z} p q ↔ r ≤ 2 := by
  constructor
  · intro path
    exact threshold hp hq (path.mono fun _ h => h.1)
  intro h
  exact (critical hp hq).mono fun _ hz => ⟨mono h hz,injective (by norm_num) hz⟩

/-- A fixed pair of labelled poses works for every choice of r. -/
theorem exact_threshold :
    ∃ p q, Endpoint true p ∧ Endpoint false q ∧ Function.Injective p ∧ Function.Injective q ∧
      ∀ r : ℝ, (p ∈ system r ↔ r ≤ 8/3) ∧ (q ∈ system r ↔ r ≤ 8/3) ∧
        (JoinedIn (system r) p q ↔ r ≤ 2) ∧
        (JoinedIn {z | z ∈ system r ∧ Function.Injective z} p q ↔ r ≤ 2) := by
  obtain ⟨p,hp⟩ := endpoint true
  obtain ⟨q,hq⟩ := endpoint false
  exact ⟨p,q,hp,hq,hp.injective,hq.injective,fun _ =>
    ⟨hp.mem_iff,hq.mem_iff,path_iff hp hq,injective_path_iff hp hq⟩⟩

assert_kernel_only critical
assert_kernel_only path_iff
assert_kernel_only injective_path_iff
assert_kernel_only exact_threshold

end TetraStereo.Combinatorics.Universal.Flip.Fan.Remote
