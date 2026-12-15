import TetraStereo.Combinatorics.UniversalEnergyChecked
import TetraStereo.Combinatorics.UniversalEnergyJoinWalkReplay
import TetraStereo.Combinatorics.UniversalEnergyInterval
import Mathlib.Analysis.Convex.Extrema

/-!
# A certified one-step decision on two intervals

The unit radius works on [-1,0] ∪ [3,4]. Each component holds at most
one point of a packing at separation two. The whole set holds two.
The code runs just the one-step sparse walk. Its answer agrees with
the general checked decision for every pair of rational endpoints,
including endpoints outside the domain.
-/
namespace TetraStereo.Combinatorics.Universal.Energy

open Set

/-- A local segment test suffices for the global scale certificate.
A positive local minimum, restricted to the chord to its centre, would
be a minimum of a convex function there, contradicting its endpoint. -/
theorem reliable_of_short_segments {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} {ε : ℝ} (he : 0 < ε)
    (hs : ∀ u ∈ K, ∀ v ∈ K, dist u v < 2*ε → segment ℝ u v ⊆ K) :
    Reliable K ε := by
  intro u hu v _ hd
  have hpos : 0 < 2*ε := mul_pos zero_lt_two he
  refine ⟨u,2*ε,⟨hu,hpos,?_⟩,by rwa [dist_self],hd⟩
  intro w hw hwpos hwlt hmin
  have hc : ConvexOn ℝ (segment ℝ u w) (dist u) := by
    simpa only [dist_comm _ u] using convexOn_dist u (convex_segment u w)
  have hm := IsMinOn.of_isLocalMinOn_of_convexOn (right_mem_segment ℝ u w)
    (hmin.on_subset (hs u hu w hw hwlt)) hc
  have h : dist u w ≤ dist u u := hm (left_mem_segment ℝ u w)
  exact hwpos.not_ge (by simpa using h)

assert_kernel_only reliable_of_short_segments

namespace TwoIntervals

def z : Expr Unit := .var ()
def domain : Formula Unit :=
  .or (.and (.le (.rat (-1)) z) (.le z 0)) (.and (.le 3 z) (.le z 4))
def flat : Potential Unit := .poly 0
theorem full : ∀ i : Unit, i ∈ [()] := by simp

abbrev Point := Unit → ℝ
local notation "K" => below domain flat 0

def box (a b : ℝ) : Set Point := Icc (fun _ => a) (fun _ => b)

private theorem all_unit (p : Unit → Prop) : (∀ i, p i) ↔ p () :=
  ⟨fun h => h (),fun h _ => h⟩

theorem mem_box (u : Point) (a b : ℝ) : u ∈ box a b ↔ a ≤ u () ∧ u () ≤ b := by
  simp [box,Pi.le_def,all_unit]

theorem domain_eq : K = box (-1) 0 ∪ box 3 4 := by
  ext u
  norm_num [mem_box,below,region,allowed,Potential.val,Potential.Defined,flat,domain,z]

theorem compact : IsCompact K := by
  rw [domain_eq]
  exact isCompact_Icc.union isCompact_Icc

variable {u v : Point}

def Same (u v : Point) :=
  (u ∈ box (-1) 0 ∧ v ∈ box (-1) 0) ∨ (u ∈ box 3 4 ∧ v ∈ box 3 4)

theorem Same.chord (h : Same u v) : segment ℝ u v ⊆ K := by
  rw [domain_eq]
  rcases h with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact ((convex_Icc _ _).segment_subset hu hv).trans subset_union_left
  exact ((convex_Icc _ _).segment_subset hu hv).trans subset_union_right

theorem close_iff_same (hu : u ∈ K) (hv : v ∈ K) : dist u v < 2*1 ↔ Same u v := by
  rw [dist_pi_lt_iff (by norm_num : (0:ℝ) < 2*1)]
  simp only [Same,domain_eq,mem_union,mem_box,Real.dist_eq,abs_lt,all_unit] at hu hv ⊢
  constructor
  · intro h
    rcases hu with ha|ha <;> rcases hv with hb|hb
    · exact Or.inl ⟨ha,hb⟩
    · linarith [ha.2,hb.1,h.1]
    · linarith [ha.1,hb.2,h.2]
    exact Or.inr ⟨ha,hb⟩
  rintro (⟨⟨a,b⟩,⟨c,d⟩⟩|⟨⟨a,b⟩,⟨c,d⟩⟩) <;> constructor <;> linarith

theorem reliable : Reliable K 1 :=
  reliable_of_short_segments one_pos fun _ hu _ hv hd => ((close_iff_same hu hv).mp hd).chord

theorem scale_cert : Scale.cert [()] domain flat 0 1 = true := by
  rw [Scale.cert_iff _ _ _ _ full _ one_pos,Rat.cast_one,Rat.cast_zero]
  exact reliable

theorem joined_iff_same : JoinedIn K u v ↔ Same u v := by
  refine ⟨fun h => ?_,fun h => JoinedIn.of_segment_subset h.chord⟩
  have hu := h.source_mem
  have hv := h.target_mem
  have gap : (fun _ : Unit => (1:ℝ)) ∉ K := by norm_num [domain_eq,mem_box]
  have avoid : (1:ℝ) ∉ uIcc (u ()) (v ()) :=
    fun hm => gap ((Interval.joined_iff K u v).mp h _ hm)
  simp only [domain_eq,mem_union,mem_box] at hu hv
  rw [mem_uIcc] at avoid
  simp only [Same,mem_box]
  rcases hu with ha|ha <;> rcases hv with hb|hb
  · exact Or.inl ⟨ha,hb⟩
  · exact (avoid (Or.inl ⟨by linarith [ha.2],by linarith [hb.1]⟩)).elim
  · exact (avoid (Or.inr ⟨by linarith [hb.2],by linarith [ha.1]⟩)).elim
  exact Or.inr ⟨ha,hb⟩

/-- At this scale, no path can have two separated points. -/
theorem component_close (h : JoinedIn K u v) : dist u v < 2*1 :=
  (close_iff_same h.source_mem h.target_mem).mpr (joined_iff_same.mp h)

assert_kernel_only compact
assert_kernel_only scale_cert
assert_kernel_only joined_iff_same
assert_kernel_only component_close

/-- Two points fit globally, and a third is impossible. -/
theorem packing : Packing K 1 2 ∧ ¬ Packing K 1 3 := by
  constructor
  · let p : Fin 2 → Point := fun i _ => if i = 0 then 0 else 3
    have hp (i : Fin 2) : p i ∈ K := by
      fin_cases i <;> norm_num [domain_eq,mem_box,p]
    refine ⟨p,hp,?_⟩
    intro i j hne
    rw [← not_lt,close_iff_same (hp i) (hp j)]
    fin_cases i <;> fin_cases j <;> norm_num [Same,mem_box,p] at *
  rintro ⟨p,hp,hd⟩
  let label (i : Fin 3) := decide (p i () ≤ 0)
  have hinj : Function.Injective label := by
    intro i j hij
    by_contra hne
    apply (hd i j hne).not_gt
    rw [close_iff_same (hp i) (hp j)]
    have hi := hp i
    have hj := hp j
    simp only [domain_eq,mem_union,mem_box] at hi hj
    simp only [label,decide_eq_decide] at hij
    simp only [Same,mem_box]
    rcases hi with ha|ha <;> rcases hj with hb|hb
    · exact Or.inl ⟨ha,hb⟩
    · linarith [hij.mp ha.2,hb.1]
    · linarith [hij.mpr hb.2,ha.1]
    exact Or.inr ⟨ha,hb⟩
  have h := Fintype.card_le_of_injective label hinj
  norm_num at h

/-- Each path component has packing number one, a sharper bound
than the packing number of the entire set. -/
theorem component_packing (hu : u ∈ K) :
    Packing {w | JoinedIn K u w} 1 1 ∧ ¬ Packing {w | JoinedIn K u w} 1 2 := by
  refine ⟨⟨fun _ => u,fun _ => JoinedIn.refl hu,fun i j h => (h (Subsingleton.elim i j)).elim⟩,?_⟩
  rintro ⟨p,hp,hd⟩
  have h₀ : JoinedIn K u (p 0) := hp 0
  have h₁ : JoinedIn K u (p 1) := hp 1
  exact (hd 0 1 (by decide)).not_gt (component_close (h₀.symm.trans h₁))

theorem one_step : (∃ p, Centres K 1 u v 1 p) ↔ JoinedIn K u v := by
  constructor
  · rintro ⟨p,hp⟩
    have hu : u ∈ K := hp.1 ▸ hp.2.2.1 0
    have hv : v ∈ K := hp.2.1 ▸ hp.2.2.1 (Fin.last 1)
    have hd : dist (p 0) (p (Fin.last 1)) < 2*1 := hp.2.2.2 0
    rw [hp.1,hp.2.1] at hd
    exact joined_iff_same.mpr ((close_iff_same hu hv).mp hd)
  intro h
  have h0 : Centres K 1 u u 0 (fun _ => u) :=
    ⟨rfl,rfl,fun _ => h.source_mem,fun i => Fin.elim0 i⟩
  exact ⟨_,h0.snoc h.target_mem (component_close h)⟩

variable (x y : Unit → ℚ)

def solveM := reachJoinM domain flat 0 [()] 1 x y 1

theorem solveM_iff : (solveM x y).out = true ↔ JoinedIn K (realPoint x) (realPoint y) := by
  rw [solveM,reachJoinM_out _ _ _ _ _ _ _ full,reach_iff _ _ _ _ _ _ _ full one_pos,
    Rat.cast_one,Rat.cast_zero,one_step]

theorem checked_eq :
    (checkPathM domain flat 0 [()] full x y).out = some (solveM x y).out := by
  have hc : IsCompact (below domain flat ((0 : ℚ) : ℝ)) := by simpa using compact
  rw [checkPathM_some _ _ _ _ _ _ _ hc,Rat.cast_zero]
  exact solveM_iff x y

theorem solveM_steps :
    (solveM x y).steps = reachJoinCost domain flat 0 [()] 1 x y 1 :=
  reachJoinM_steps ..

assert_kernel_only packing
assert_kernel_only component_packing
assert_kernel_only one_step
assert_kernel_only solveM_iff
assert_kernel_only checked_eq
assert_kernel_only solveM_steps

#guard (solveM (fun _ => -1) (fun _ => 0)).out
#guard (solveM (fun _ => 4) (fun _ => 3)).out
#guard !(solveM (fun _ => 0) (fun _ => 3)).out
#guard !(solveM (fun _ => 3) (fun _ => 0)).out
#guard !(solveM (fun _ => 1) (fun _ => 1)).out
#guard !(solveM (fun _ => 0) (fun _ => 1)).out
#guard (solveM (fun _ => -1/2) (fun _ => -1/2)).out

end TwoIntervals
end TetraStereo.Combinatorics.Universal.Energy
