import TetraStereo.Combinatorics.UniversalPathDenominatorMatrix
import TetraStereo.Combinatorics.UniversalPathDenominatorEliminate
import TetraStereo.Combinatorics.UniversalPathDenominatorInterval
import Mathlib.Data.Fin.VecNotation

/-!
# Exact replays of three ordered cycle denominator lists

The inputs here are literals. To compare them with the audit, run
`python3 -B tools/ring_product_audit.py` and index each fixture's
`reflection_denominators` by its first cycle's `edges`, preserving
the order. File hashes below identify the corresponding input data.

Lean verifies the arithmetic and the conclusions for any group gains
with those denominators. The extraction of the cycles and the assignment
of matrices to them remain external.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Denominator.Replay

-- cyclodextrin-host-input.json, edges [4, 2, 0, 1, 3, 5, 6]
-- SHA-256 5cf02862c6ce287cd2e25a8ee7e4d5692bfbf2024d8bbc4b3913a967b30ff2e5
def host : Fin 7 → ℕ :=
  ![29867191416949,13751570031035833,4307564310420581,14760253630176717,
    4866755666378523,6590109534330445,5198623012077689]

-- glucopyranose-input.json, edges [2, 1, 0, 5, 4, 3]
-- SHA-256 8866360f584c3918d548f2a6fe5fd6771775b622da5a2fd56f6e15efc449c68b
def glucose : Fin 6 → ℕ :=
  ![47374806522957073,40955089323984099,33338057483383059,42162036917165441,
    40936044354525,12147678537135685]

-- fructofuranose-input.json, edges [2, 1, 0, 4, 3]
-- SHA-256 d2e9e1dccb0245a7d8ff34c3b58757a933c379b318b7167ee3ea961fff587253
def fructose : Fin 5 → ℕ :=
  ![2921172772298783,341678137457087,4467006669455693,44994680596539421,
    51544646203890355]

theorem host_check : check host (List.finRange 7) = true := by decide +kernel
theorem glucose_check : check glucose (List.finRange 6) = true := by decide +kernel
theorem fructose_check : check fructose (List.finRange 5) = true := by decide +kernel

variable {G : Type} [Group G] {d : G → ℕ} {k : ℕ}

def Outcome (F : Fin k → G) (count : ℕ) :=
  Nat.card (Set.range (word F (List.finRange k))) = count ∧
  ∀ u, word F (List.finRange k) u = 1 ↔ ∀ i, u i = false

theorem verify {F : Fin k → G} {a : Fin k → ℕ} (h : Law d) (eq : d ∘ F = a)
    (pass : check a (List.finRange k) = true) : Outcome F (2^k) := by
  subst a
  have ⟨ex,sep⟩ := check_sound pass
  refine ⟨?_,fun u => ?_⟩
  · simpa using product_count h sep List.mem_finRange
  simpa [List.mem_finRange] using (closure_iff (u := u) h ex)

theorem host_result {F : Fin 7 → G} (h : Law d) (eq : d ∘ F = host) :
    Outcome F 128 := verify h eq host_check

theorem glucose_result {F : Fin 6 → G} (h : Law d) (eq : d ∘ F = glucose) :
    Outcome F 64 := verify h eq glucose_check

theorem fructose_result {F : Fin 5 → G} (h : Law d) (eq : d ∘ F = fructose) :
    Outcome F 32 := verify h eq fructose_check

theorem matrix_result {n : Type} [Fintype n] [DecidableEq n] {a : Fin k → ℕ}
    (F : Fin k → Matrix n n ℚ) (sq : ∀ i, F i * F i = 1)
    (eq : ∀ i, (F i).den = a i) (pass : check a (List.finRange k) = true) :
    Outcome (gains F sq) (2^k) :=
  verify joint_law ((gains_den F sq).trans (funext eq)) pass

assert_kernel_only host_check
assert_kernel_only glucose_check
assert_kernel_only fructose_check
assert_kernel_only verify
assert_kernel_only host_result
assert_kernel_only glucose_result
assert_kernel_only fructose_result
assert_kernel_only matrix_result
end TetraStereo.Combinatorics.UniversalStereo.Path.Denominator.Replay
