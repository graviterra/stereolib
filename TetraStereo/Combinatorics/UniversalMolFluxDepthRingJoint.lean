import TetraStereo.Combinatorics.UniversalMolFluxDepthRingExact
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingWords

/-!
# Coupling the two sign words of a simple ring

Both rails start at the same site and end at the same site. Their
signed totals must agree. Once the left rail satisfies the five-sign
criterion, that one scalar equality is sufficient. Start the right
rail at the left origin and integrate its signs in order.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring

variable {n : ℕ} {z : Profile}

noncomputable def rightWord (n : ℕ) (z : Profile) : RailWord n := fun i =>
  decide (0 < z (i.val+1) true - z i.val true)

def Joint (n : ℕ) (w : RailWord n × RailWord n) : Prop :=
  ∃ z, Simple n z ∧ word n z = w.1 ∧ rightWord n z = w.2

noncomputable def total (w : RailWord n) : ℝ :=
  ∑ i, if w i then (1:ℝ) else -1

theorem left_card (hn : 3 ≤ n) :
    Nat.card {w : RailWord n // SimpleWord n w} = 32 :=
  simpleWord_card hn (simple_iff hn)

private theorem total_axis (u : units n z) (b : Bool) :
    total (n := n) (fun i => decide (0 < z (i.val+1) b - z i.val b)) =
      z (top n) b - z 0 b := by
  have step (i : Fin (top n)) :
      (if decide (0 < z (i.val+1) b - z i.val b) then (1:ℝ) else -1) =
        z (i.val+1) b - z i.val b := by
    have eq : (z (i.val+1) b - z i.val b)^2 = (1:ℝ)^2 := by
      rw [u _ i.isLt b,one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e <;> simp [e]
  have telescopes (m : ℕ) :
      ∑ i ∈ Finset.range m, (z (i+1) b - z i b) = z m b - z 0 b := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; ring
  unfold total
  simp only [step]
  rw [Fin.sum_univ_eq_sum_range (fun i => z (i+1) b - z i b),telescopes]

theorem total_left (u : units n z) :
    total (word n z) = z (top n) false - z 0 false :=
  total_axis u false

theorem total_right (u : units n z) :
    total (rightWord n z) = z (top n) true - z 0 true :=
  total_axis u true

private noncomputable def delta (r : RailWord n) (i : ℕ) : ℝ :=
  if h : i < top n then if r ⟨i,h⟩ then 1 else -1 else 0

noncomputable def pairProfile (z : Profile) (r : RailWord n) : Profile :=
  fun i b => if b then z 0 false + ∑ j ∈ Finset.range i, delta r j else z i false

private theorem pair_step (r : RailWord n) (i : ℕ) (hi : i < top n) :
    pairProfile z r (i+1) true - pairProfile z r i true =
      if r ⟨i,hi⟩ then 1 else -1 := by
  simp [pairProfile,Finset.sum_range_succ,delta,hi]

theorem pair_units (u : units n z) (r : RailWord n) : units n (pairProfile z r) := by
  intro i hi b
  cases b
  · exact u i hi false
  rw [pair_step r i hi]
  split <;> norm_num

theorem pair_right (z : Profile) (r : RailWord n) : rightWord n (pairProfile z r) = r := by
  funext i
  unfold rightWord
  rw [pair_step r i i.isLt]
  cases r i <;> simp

theorem pair_simple (hn : 3 ≤ n) (h : Simple n z) (r : RailWord n)
    (eq : total (word n z) = total r) : Simple n (pairProfile z r) := by
  obtain ⟨_,u,st⟩ := (simple_iff hn).mp h
  have v := pair_units u r
  refine (simple_iff hn).mpr ⟨?_,v,st⟩
  have start : pairProfile z r 0 false = pairProfile z r 0 true := by simp [pairProfile]
  refine ⟨start,?_⟩
  have diff : total (word n (pairProfile z r)) = total (rightWord n (pairProfile z r)) := by
    rw [pair_right]
    exact eq
  rw [total_left v,total_right v,start] at diff
  exact sub_left_inj.mp diff

theorem joint_iff (hn : 3 ≤ n) (w : RailWord n × RailWord n) :
    Joint n w ↔ (∃ a, fiveWord n a = w.1) ∧ total w.1 = total w.2 := by
  constructor
  · rintro ⟨z,h,left,right⟩
    obtain ⟨j,u,_⟩ := (simple_iff hn).mp h
    refine ⟨(simpleWord_iff hn (simple_iff hn) _).mp ⟨z,h,left⟩,?_⟩
    rw [← left,← right,total_left u,total_right u,j.1,j.2]
  rintro ⟨good,eq⟩
  obtain ⟨z,h,left⟩ := (simpleWord_iff hn (simple_iff hn) _).mpr good
  exact ⟨pairProfile z w.2,pair_simple hn h _ (left ▸ eq),left,pair_right z _⟩

assert_kernel_only left_card
assert_kernel_only total_left
assert_kernel_only total_right
assert_kernel_only pair_units
assert_kernel_only pair_right
assert_kernel_only pair_simple
assert_kernel_only joint_iff

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
