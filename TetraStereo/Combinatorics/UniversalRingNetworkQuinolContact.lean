import TetraStereo.Combinatorics.UniversalRingNetworkQuinolThreshold

/-!
# One H···H contact per conformer labels all four graph permutations

On each addressed copy measure the distance between the hydroxyl H
at position 1 and the aromatic H at position 2. Lengths are in 0.01 Å.
Errors can vary independently over addresses and over the two poses.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

def probe : Site × Site := ((true,tail),(true,ringH true))
def lengthAt (E : Table Site) : ℝ := √(E probe)
def short (d : ℝ) : Bool := decide (d < 290)

theorem probe_sq (y z : Arm) (h : Circle y z) :
    T y z probe = 89289 - 248 * √3 * y true := by
  unfold T probe
  norm_num [coord,axis,along,across,offset,signZ,show ringH true ≠ tail by decide]
  linarith only [h true,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem spread : 150 < √3 * amp := by
  have large : (√3 * amp)^2 = 24576 := by norm_num [mul_pow,amp_sq]
  nlinarith only [large,show 0 < √3 * amp from mul_pos (by positivity) amp_pos]

theorem near_bound {y z : Arm} (c : Circle y z) (h : y true = amp) :
    lengthAt (T y z) < 230 := by
  rw [lengthAt,probe_sq y z c,h]
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 230)).mpr
  linarith only [spread]

theorem far_bound {y z : Arm} (c : Circle y z) (h : y true = -amp) :
    350 < lengthAt (T y z) := by
  rw [lengthAt,probe_sq y z c,h]
  apply (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 350)).mpr
  linarith only [spread]

def Code (read : Perm Site → ℝ × ℝ) (g : Perm Site) :=
  (short (read g).1,short (read g).2)

def Accurate (read : Perm Site → ℝ × ℝ) := ∀ g ∈ K,
  |(read g).1 - lengthAt (relabel g cis)| ≤ 60 ∧
  |(read g).2 - lengthAt (relabel g trans)| ≤ 60

variable {read : Perm Site → ℝ × ℝ}

private theorem low {a d : ℝ} (h : |a-d| ≤ 60) (u : d < 230) : short a = true := by
  simp only [short,decide_eq_true_eq]
  linarith only [(abs_le.mp h).2,u]

private theorem high {a d : ℝ} (h : |a-d| ≤ 60) (u : 350 < d) : short a = false := by
  simp only [short,decide_eq_false_iff_not]
  linarith only [(abs_le.mp h).1,u]

theorem bits (h : Accurate read) :
    Code read 1 = (true,true) ∧ Code read A = (false,false) ∧
    Code read B = (true,false) ∧ Code read AB = (false,true) := by
  have u := h 1 K.one_mem
  have a := h A ((candidates_iff _).mpr (.inr (.inl rfl)))
  have b := h B ((candidates_iff _).mpr (.inr (.inr (.inl rfl))))
  have d := h AB ((candidates_iff _).mpr (.inr (.inr (.inr rfl))))
  have c := near_bound cis_circle rfl
  have t := near_bound trans_circle rfl
  have x : 350 < lengthAt (relabel A cis) := by
    rw [cis,turnA]
    exact far_bound (fun i => by simp [sameY,amp_sq]) rfl
  have y : 350 < lengthAt (relabel A trans) := by
    rw [trans,turnA]
    exact far_bound (fun i => by cases i <;> simp [oppositeY,amp_sq]) rfl
  have z : 350 < lengthAt (relabel B trans) := by
    rw [trans,turnB]
    exact far_bound (fun i => trans_circle (!i)) rfl
  rw [(relabel_iff _ _).mpr cis_mask.2.1] at b
  rw [(relabel_iff _ _).mpr trans_mask.2.2,
    AB,← relabel_mul,relabel_mul,show A * B = B * A by rfl,← relabel_mul,
    (relabel_iff _ _).mpr cis_mask.2.1] at d
  exact ⟨Prod.ext (low u.1 c) (low u.2 t),Prod.ext (high a.1 x) (high a.2 y),
    Prod.ext (low b.1 c) (high b.2 z),Prod.ext (high d.1 x) (low d.2 t)⟩

assert_kernel_only probe_sq
assert_kernel_only spread
assert_kernel_only near_bound
assert_kernel_only far_bound
assert_kernel_only bits

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
