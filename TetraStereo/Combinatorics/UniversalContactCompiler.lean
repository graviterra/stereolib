import TetraStereo.Combinatorics.UniversalContactCompilerBase

/-!
# Exact compilation and restriction of larger stereochemical problems

The common compiler insists on distinct sites. Under the stated guard
the fan solver already guarantees this, for both existence and paths.
For negative transfer no such guard is needed. A realization or path
satisfying a larger constraint list must project to a fan realization
or path, even if extra constraints couple the fan to the other sites.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data

open HexagonStrip UniversalStereo Set

variable {J E I : Type} {D : Data J E}

theorem constraints_sat [DecidableEq J] (h : D.Listed) :
    (compile D.atoms D.constraints).Sat ↔ ∃ p ∈ D.region, Function.Injective p := by
  rw [existence_iff _ _ h.atoms]
  exact exists_congr fun p => (realizes_iff h p).trans and_comm

theorem solveM_compile [DecidableEq J] (h : D.Listed) (v : D.Valid) (g : D.Guard) :
    D.solveM.out = some true ↔ (compile D.atoms D.constraints).Sat := by
  rw [solveM_true h,and_iff_right v,existence_iff _ _ h.atoms]
  exact exists_congr fun p => (g.realizes_iff h v p).symm

theorem solveM_rejects_compile [DecidableEq J] (h : D.Listed)
    (bad : D.solveM.out = some false) : ¬ (compile D.atoms D.constraints).Sat := by
  rw [constraints_sat h]
  obtain ⟨_,empty⟩ := (solveM_false h).mp bad
  simp [empty]

theorem Guard.region_eq (g : D.Guard) (h : D.Listed) (v : D.Valid) :
    {p | Realizes D.constraints p} = D.region := Set.ext fun p => g.realizes_iff h v p

section Ambient

variable {f : (Fin 3 ⊕ J) → I} {cs : List (Constraint I)} {p q : I → V}

/-- Restriction is necessary even without an injective index map.
An ambient model may impose arbitrary additional relations. -/
theorem project_realization (h : D.Listed) (sub : D.onSites f ⊆ cs)
    (hp : Realizes cs p) : p ∘ f ∈ D.region :=
  (onSites_iff h f p).mp fun c hc => hp.2 c (sub hc)

/-- Restrict an entire motion to the indexed sites. -/
theorem project_motion (h : D.Listed) (sub : D.onSites f ⊆ cs)
    (path : JoinedIn {z | Realizes cs z} p q) : JoinedIn D.region (p ∘ f) (q ∘ f) := by
  have cont : Continuous (fun z : I → V => z ∘ f) :=
    continuous_pi fun x => continuous_apply (f x)
  apply (path.map cont).mono
  rintro _ ⟨z,hz,rfl⟩
  exact project_realization h sub hz

theorem solveM_rejects_ambient [DecidableEq J] (h : D.Listed) (sub : D.onSites f ⊆ cs)
    (bad : D.solveM.out = some false) : ¬ ∃ z, Realizes cs z := by
  rintro ⟨z,hz⟩
  have inside := project_realization h sub hz
  rw [((solveM_false h).mp bad).2] at inside
  exact inside

theorem solveM_rejects_ambient_compile [DecidableEq J] [DecidableEq I]
    (h : D.Listed) (sub : D.onSites f ⊆ cs) (bad : D.solveM.out = some false)
    (xs : List I) (full : ∀ x, x ∈ xs) : ¬ (compile xs cs).Sat := by
  rw [existence_iff _ _ full]
  exact solveM_rejects_ambient h sub bad

end Ambient

section Cartesian

variable {n : ℕ} {F : Data (Fin n) E} {p q : QSites (Fin n)}

theorem pathM_constraints (h : F.Listed) (v : F.Valid) (g : F.Guard) :
    (F.pathM p q).out = some true ↔
    JoinedIn {z | Realizes F.constraints z} (realSites p) (realSites q) := by
  rw [pathM_true h,and_iff_right v,g.region_eq h v]

theorem pathM_rejects_ambient {f : (Fin 3 ⊕ Fin n) → I} {cs : List (Constraint I)}
    {x y : I → V} (h : F.Listed) (sub : F.onSites f ⊆ cs)
    (hx : x ∘ f = realSites p) (hy : y ∘ f = realSites q)
    (bad : (F.pathM p q).out = some false) : ¬ JoinedIn {z | Realizes cs z} x y := by
  intro path
  have inner := project_motion h sub path
  rw [hx,hy] at inner
  exact ((pathM_false h).mp bad).2 inner

end Cartesian

assert_kernel_only constraints_sat
assert_kernel_only solveM_compile
assert_kernel_only solveM_rejects_compile
assert_kernel_only Guard.region_eq
assert_kernel_only project_realization
assert_kernel_only project_motion
assert_kernel_only solveM_rejects_ambient
assert_kernel_only solveM_rejects_ambient_compile
assert_kernel_only pathM_constraints
assert_kernel_only pathM_rejects_ambient

end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
