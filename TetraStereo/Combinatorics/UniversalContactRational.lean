import TetraStereo.Combinatorics.UniversalContactCartesian
import TetraStereo.Combinatorics.UniversalContactRemoteThreshold

/-!
# A remote contact measured from rational Cartesian inputs

Here the base edge has squared length 36/25 at both endpoints.
Only the last coordinate of tip 0 changes sign. The other two tips
have squared separation 64/25 at both endpoints. The three tests
change only the lower bound on this last separation.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.RationalRemote

open Remote (Edge)
open HexagonStrip

def D (r : ℚ) : Data (Fin 3) Edge where
  xs := List.finRange 3
  es := Remote.es
  l := 1
  L := 2
  k := ![256/125,32/25,32/25]
  i := Prod.fst
  j := Prod.snd
  lo := fun e => if e.1 = 0 then 1/4 else r
  hi := fun e => if e.1 = 0 then 3 else 4

private def pose (z : ℚ) : QSites (Fin 3) :=
  Sum.elim ![![3/5,0,0],![-3/5,0,0],![0,4/5,0]]
    ![![0,-12/25,z],![0,0,-4/5],![0,0,4/5]]

def p := pose (-16/25)
def q := pose (16/25)

theorem listed (r : ℚ) : (D r).Listed := by
  constructor
  · exact List.ne_nil_of_mem (List.mem_finRange (0 : Fin 3))
  exact List.mem_finRange

theorem replay_steps (r : ℚ) : ((D r).pathM p q).steps = 736 := by
  rw [Data.pathM_steps]
  rfl

theorem replay_pass : ((D (48/25)).pathM p q).out = some true := by decide +kernel

theorem replay_block : ((D 2).pathM p q).out = some false := by decide +kernel

theorem replay_invalid : ((D 3).pathM p q).out = none := by decide +kernel

theorem valid (r : ℚ) : (D r).Valid :=
  ((Data.pathM_true (listed _)).mp replay_pass).1

theorem passes : JoinedIn (D (48/25)).region (realSites p) (realSites q) :=
  ((Data.pathM_true (listed _)).mp replay_pass).2

theorem blocked :
    realSites p ∈ (D 2).region ∧ realSites q ∈ (D 2).region ∧
      ¬ JoinedIn (D 2).region (realSites p) (realSites q) := by
  obtain ⟨⟨_,a,b⟩,c⟩ := (Data.pathM_false (listed _)).mp replay_block
  exact ⟨a,b,c⟩

theorem invalid : ¬ (realSites p ∈ (D 3).region ∧ realSites q ∈ (D 3).region) := by
  exact fun h => (Data.pathM_none (listed _)).mp replay_invalid ⟨valid 3,h⟩

private theorem bound {r : ℚ} {z : Remote.Sites} (h : z ∈ (D r).region) :
    (r:ℝ) ≤ sepSq z 1 2 := (h.2 (1,2) (by change (1,2) ∈ Remote.es; decide)).1

private theorem change_bound {r t : ℚ} {z : Remote.Sites}
    (h : z ∈ (D r).region) (le : (t:ℝ) ≤ sepSq z 1 2) : z ∈ (D t).region := by
  refine ⟨h.1,?_⟩
  intro e he
  obtain ⟨low,high⟩ := h.2 e he
  refine ⟨?_,high⟩
  change e ∈ [(0,1),(0,2),(1,2)] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  · exact low
  · exact low
  exact le

private theorem remote_distance (u : ℚ) : sepSq (realSites (pose u)) 1 2 = 64/25 := by
  let w (v : ℚ) : V := WithLp.toLp 2 fun i => ((![0,0,v] i : ℚ):ℝ)
  change ‖w (-4/5) - w (4/5)‖^2 = 64/25
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  norm_num [w,Fin.sum_univ_succ]

theorem endpoints (r : ℚ) :
    (realSites p ∈ (D r).region ↔ r ≤ 64/25) ∧ (realSites q ∈ (D r).region ↔ r ≤ 64/25) := by
  have fit {u : ℚ} (h : realSites (pose u) ∈ (D 2).region) :
      realSites (pose u) ∈ (D r).region ↔ r ≤ 64/25 := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    constructor
    · intro ok
      exact (bound ok).trans_eq (remote_distance u)
    intro le
    apply change_bound h
    rw [remote_distance]
    exact le
  exact ⟨fit blocked.1,fit blocked.2.1⟩

theorem reversal :
    orient (realSites p ∘ cell 0) * orient (realSites q ∘ cell 0) < 0 := by
  rw [← volumeM_real,← volumeM_real]
  have h : (volumeM p 0).out * (volumeM q 0).out < 0 := by decide +kernel
  exact_mod_cast h

private theorem flat_bound {r : ℚ} {z : Remote.Sites} (h : z ∈ (D r).region)
    (flat : orient (z ∘ cell 0) = 0) : sepSq z 1 2 ≤ 48/25 := by
  obtain ⟨s,hs,fit⟩ := h.1
  have pos := (valid r).pos.trans_le hs.1
  have eq := ((fit 0).flat_iff pos ((valid r).hK 0)).mp flat
  have top : s = 244/125 := by
    rw [eq]
    change 4-((256/125:ℚ):ℝ) = 244/125
    norm_num
  have circle := pair_circle (fit 1) (fit 2) pos (by linarith only [top])
  change (4-s)*(4*((32/25:ℚ):ℝ)*(32/25:ℚ)-
    (((32/25:ℚ):ℝ)+(32/25:ℚ)-sepSq z 1 2)^2) =
    4*((32/25:ℚ):ℝ)*(32/25:ℚ)*sepSq z 1 2 at circle
  rw [top] at circle
  push_cast at circle
  have roots : sepSq z 1 2 * (sepSq z 1 2 - 48/25) = 0 := by linarith only [circle]
  rcases mul_eq_zero.mp roots with e|e <;> linarith only [e]

/-- Every rational bound is classified by the same Cartesian inputs. -/
theorem path_iff (r : ℚ) :
    JoinedIn (D r).region (realSites p) (realSites q) ↔ r ≤ 48/25 := by
  constructor
  · intro path
    obtain ⟨z,h,flat⟩ := Tree.must_zero path (cell 0) reversal
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact (bound h).trans (flat_bound h flat)
  intro le
  have lower : (r:ℝ) ≤ ((48/25:ℚ):ℝ) := Rat.cast_le.mpr le
  exact passes.mono fun _ h => change_bound h (lower.trans (bound h))

theorem classification (r : ℚ) :
    ((D r).pathM p q).out =
      if r ≤ 48/25 then some true else if r ≤ 64/25 then some false else none := by
  obtain ⟨a,b⟩ := endpoints r
  split
  · rename_i le
    exact (Data.pathM_true (listed r)).mpr ⟨valid r,(path_iff r).mpr le⟩
  rename_i bad
  split
  · rename_i le
    exact (Data.pathM_false (listed r)).mpr
      ⟨⟨valid r,a.mpr le,b.mpr le⟩,fun path => bad ((path_iff r).mp path)⟩
  rename_i large
  exact (Data.pathM_none (listed r)).mpr fun h => large (a.mp h.2.1)

assert_kernel_only listed
assert_kernel_only replay_steps
assert_kernel_only replay_pass
assert_kernel_only replay_block
assert_kernel_only replay_invalid
assert_kernel_only valid
assert_kernel_only passes
assert_kernel_only blocked
assert_kernel_only invalid
assert_kernel_only endpoints
assert_kernel_only reversal
assert_kernel_only path_iff
assert_kernel_only classification

end TetraStereo.Combinatorics.Universal.Flip.Fan.RationalRemote
