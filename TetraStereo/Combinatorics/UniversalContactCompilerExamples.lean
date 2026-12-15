import TetraStereo.Combinatorics.UniversalContactCompiler
import TetraStereo.Combinatorics.UniversalContactEncodingOdd
import TetraStereo.Combinatorics.UniversalContactRational

/-!
# Compiled obstructions of unbounded size and a remote contact threshold

Each odd cycle gives a finite list in the common language. Every
shorter contact list is satisfiable on the same labelled fan, while
the full cycle makes every ambient extension unsatisfiable. In the
six-site Cartesian example the endpoint and motion thresholds survive
the compiler's distinctness requirement for every rational floor.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data.Examples

open HexagonStrip UniversalStereo Set Encoding.Odd

variable {n : ℕ}

def cycleData (es : List (Vertex n)) : Data (Vertex n) (Vertex n) where
  xs := List.finRange (2*n+3)
  es := es
  l := 1
  L := 2
  k := Encoding.Odd.k n
  i := id
  j := (· + 1)
  lo := fun _ => 1
  hi := fun _ => 4

theorem cycle_listed (es : List (Vertex n)) : (cycleData es).Listed :=
  ⟨List.ne_nil_of_mem (List.mem_finRange (0 : Vertex n)),List.mem_finRange⟩

theorem cycle_valid (es : List (Vertex n)) : (cycleData es).Valid :=
  ⟨zero_lt_one,fun x => lt_of_lt_of_le (by norm_num : (0:ℚ) < 3/4) ((codes n).bounds x).1⟩

theorem cycle_guard (es : List (Vertex n)) : (cycleData es).Guard :=
  guard_of_injective (codes n).distinct

theorem cycle_region (es : List (Vertex n)) : (cycleData es).region = ring es := by
  simp [region,cycleData,ring,Encoding.system,Encoding.lo,Encoding.hi]
  rfl

theorem cycle_solver (es : List (Vertex n)) :
    (cycleData es).solveM.out = some true ↔ ∃ e, e ∉ es := by
  rw [solveM_true (cycle_listed es),and_iff_right (cycle_valid es),cycle_region,feasible_iff]

theorem cycle_compiled (es : List (Vertex n)) :
    (compile (cycleData es).atoms (cycleData es).constraints).Sat ↔ ∃ e, e ∉ es :=
  (solveM_compile (cycle_listed es) (cycle_valid es) (cycle_guard es)).symm.trans
    (cycle_solver es)

theorem cycle_full (n : ℕ) :
    (cycleData (n := n) (List.finRange (2*n+3))).solveM.out = some false := by
  rw [solveM_false (cycle_listed _),cycle_region,← Set.not_nonempty_iff_eq_empty]
  exact ⟨cycle_valid _,full_impossible n⟩

theorem cycle_ambient {I : Type} [DecidableEq I] {f : (Fin 3 ⊕ Vertex n) → I}
    {cs : List (Constraint I)}
    (sub : (cycleData (n := n) (List.finRange (2*n+3))).onSites f ⊆ cs)
    (xs : List I) (full : ∀ x, x ∈ xs) : ¬ (compile xs cs).Sat :=
  solveM_rejects_ambient_compile (cycle_listed _) sub (cycle_full n) xs full

/-- The fixed fan is retained in every test. Only the list of optional
contacts varies. Its length cannot be bounded by a universal constant. -/
theorem compiled_unbounded (m : ℕ) :
    ∃ n : ℕ, m < 2*n+3 ∧
      ¬ (compile (cycleData (n := n) (List.finRange (2*n+3))).atoms
        (cycleData (n := n) (List.finRange (2*n+3))).constraints).Sat ∧
      ∀ es : List (Vertex n), es.length ≤ m →
        (compile (cycleData es).atoms (cycleData es).constraints).Sat := by
  obtain ⟨n,large,_,small⟩ := unbounded m
  refine ⟨n,large,?_,fun es le => ?_⟩
  · exact solveM_rejects_compile (cycle_listed _) (cycle_full n)
  obtain ⟨p,mem,_⟩ := small es le 1 (by norm_num)
  exact (cycle_compiled es).mpr ((feasible_iff es).mp ⟨p,mem⟩)

section Remote

open RationalRemote

private theorem threshold_guard : (D (48/25)).Guard := by
  unfold Guard
  decide +kernel

private theorem widen {r t : ℚ} (le : r ≤ t) : (D t).region ⊆ (D r).region := by
  intro z h
  refine ⟨h.1,fun e he => ?_⟩
  have contact := h.2 e he
  refine ⟨?_,contact.2⟩
  apply le_trans _ contact.1
  apply Rat.cast_le.mpr
  simp only [D]
  split
  · exact le_rfl
  exact le

theorem remote_endpoints (r : ℚ) :
    (Realizes (D r).constraints (realSites p) ↔ r ≤ 64/25) ∧
    (Realizes (D r).constraints (realSites q) ↔ r ≤ 64/25) := by
  rw [realizes_iff (listed r),realizes_iff (listed r)]
  have hp := threshold_guard.injective (listed _) (valid _) passes.source_mem
  have hq := threshold_guard.injective (listed _) (valid _) passes.target_mem
  rw [and_iff_right hp,and_iff_right hq]
  exact endpoints r

/-- At nonpositive floors the guard need not hold. A motion at the
critical positive floor witnesses all weaker cases with the same
injective poses throughout. -/
theorem remote_motion (r : ℚ) :
    JoinedIn {z | Realizes (D r).constraints z} (realSites p) (realSites q) ↔
      r ≤ 48/25 := by
  constructor
  · intro path
    exact (path_iff r).mp (path.mono fun z hz => ((realizes_iff (listed r) z).mp hz).2)
  intro le
  apply passes.mono
  intro z hz
  exact (realizes_iff (listed r) z).mpr
    ⟨threshold_guard.injective (listed _) (valid _) hz,widen le hz⟩

theorem remote_ambient {I : Type} {f : (Fin 3 ⊕ Fin 3) → I} {cs : List (Constraint I)}
    {x y : I → V} (sub : (D 2).onSites f ⊆ cs)
    (hx : x ∘ f = realSites p) (hy : y ∘ f = realSites q) :
    ¬ JoinedIn {z | Realizes cs z} x y :=
  pathM_rejects_ambient (listed _) sub hx hy replay_block

end Remote

assert_kernel_only cycle_region
assert_kernel_only cycle_solver
assert_kernel_only cycle_compiled
assert_kernel_only cycle_full
assert_kernel_only cycle_ambient
assert_kernel_only compiled_unbounded
assert_kernel_only remote_endpoints
assert_kernel_only remote_motion
assert_kernel_only remote_ambient

end TetraStereo.Combinatorics.Universal.Flip.Fan.Data.Examples
