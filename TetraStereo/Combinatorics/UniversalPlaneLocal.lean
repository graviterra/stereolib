import TetraStereo.Combinatorics.UniversalPlaneTower
import TetraStereo.Combinatorics.UniversalPlaneData
import TetraStereo.Combinatorics.UniversalAtlasSense

/-!
# Deciding all seven local predicates with at most six square roots

There are two shared base radicals and at most four squared heights.
Evaluation is exact on the support of the predicate. The assigned
interpretation outside that support is irrelevant.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
open Universal Atlas HexagonStrip
variable {I : Type} (F : Frame I) (f : I → Bool) (c : Constraint I)

def roots := F.u :: F.w :: (support c).map F.h

theorem roots_size : (F.roots c).length ≤ 6 :=
  by simpa only [roots,List.length_cons,List.length_map] using Nat.succ_le_succ (Nat.succ_le_succ (support_length c))

def assignment (t : Tower) (r : Coord I) : t.A :=
  let i := r.1
  if r.2 = 0 then t.read (F.x i) F.u else
    if r.2 = 1 then t.read (F.y i) F.w else
      t.read (if f i then 1 else -1) (F.h i)

def accepts : Bool :=
  let t := tower (F.roots c)
  t.ops.check (F.assignment f t) (c.compile position)

private theorem on_site (t : Tower) (v : t.A → ℝ)
    (good : ∀ r : ℚ, ∀ d ∈ F.roots c, v (t.read r d) = (r:ℝ) * Real.sqrt d)
    (i : I) (hi : i ∈ support c) :
    decode (v ∘ F.assignment f t) i = F.pose f i := by
  have a := good (F.x i) F.u (by simp [roots])
  have b := good (F.y i) F.w (by simp [roots])
  have h := good (if f i then 1 else -1) (F.h i)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,hi,rfl⟩)))
  ext j
  change v (F.assignment f t (i,j)) = _
  fin_cases j
  · exact a
  · exact b
  change v (t.read (if f i then 1 else -1) (F.h i)) =
    (if f i then Real.sqrt (F.h i) else -Real.sqrt (F.h i))
  rw [h]
  split <;> simp

theorem accepts_iff : F.accepts f c = true ↔ c.Holds (F.pose f) := by
  obtain ⟨v,s,good⟩ := tower_valid (F.roots c)
  unfold accepts
  rw [s.check,Constraint.compile_iff]
  exact holds_on_support (F.on_site f c _ v good)

theorem accepts_local {g : I → Bool} (h : ∀ i ∈ support c, f i = g i) :
    F.accepts f c = F.accepts g c := by
  apply Bool.eq_iff_iff.mpr
  rw [accepts_iff,accepts_iff]
  exact holds_on_support (fun i hi => by simp only [pose,h i hi])

assert_kernel_only roots_size
assert_kernel_only accepts_iff
assert_kernel_only accepts_local
end TetraStereo.Combinatorics.UniversalStereo.Plane.Frame
