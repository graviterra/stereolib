import TetraStereo.Combinatorics.UniversalMolFluxDepthRingRiseSites

/-!
# A common direction along the central run excludes all inner crossings

Use signed height as a parameter. Between sites 2 and 2n−1 it
increases by one. At either end one additional edge may turn back
over the neighboring height interval. Two nonadjacent edges can
then meet only at a vertex height of both. Their distinct projected
endpoints rule this out.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth


namespace Ring
open HexagonStrip
variable {n i j : ℕ} {s t : ℝ} {z : Profile}

def Steady (n : ℕ) (z : Profile) : Prop :=
  ∀ i : ℕ, 2 ≤ i → i ≤ 2*n-2 →
    z (i+1) false - z i false = z 3 false - z 2 false

private noncomputable def parameter (z : Profile) (x : ℝ) : ℝ :=
  2 + (x - z 2 false) * (z 3 false - z 2 false)

private noncomputable def atSite (z : Profile) (i : ℕ) :=
  parameter z (z i false)

private theorem jump_one (hn : 3 ≤ n) (u : units n z) :
    (z 3 false - z 2 false)^2 = 1 :=
  u 2 (by unfold top; omega) false

private theorem central (hn : 3 ≤ n) (u : units n z) (run : Steady n z)
    (lo : 2 ≤ i) (hi : i < 2*n) : atSite z i = i := by
  induction i,lo using Nat.le_induction with
  | base => simp [atSite,parameter]
  | succ i lo ih =>
    have prev := ih (by omega)
    have h := run i lo (by omega)
    unfold atSite parameter at prev ⊢
    push_cast
    rw [sub_eq_iff_eq_add.mp h]
    linear_combination prev + jump_one hn u

private theorem unitParam (hn : 3 ≤ n) (u : units n z) (hi : i < 2*n) :
    atSite z (i+1) - atSite z i = 1 ∨ atSite z (i+1) - atSite z i = -1 := by
  have h : (atSite z (i+1) - atSite z i)^2 = (1:ℝ)^2 := by
    have e : atSite z (i+1) - atSite z i =
        (z (i+1) false-z i false)*(z 3 false-z 2 false) := by
      unfold atSite parameter
      ring
    rw [e,mul_pow,jump_one hn u,u i (by unfold top; omega),one_pow,mul_one]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp h

private theorem blend (i : ℕ) (s : ℝ) :
    parameter z (arc (place n z) i false s 2) =
      atSite z i + s * (atSite z (i+1) - atSite z i) := by
  simp [arc,place,lift,atSite,parameter]
  ring

private theorem endpoint {p : Pose} (i : ℕ) (h : s = 0 ∨ s = 1) :
    ∃ k, i ≤ k ∧ k ≤ i+1 ∧ arc p i false s = p k false := by
  rcases h with rfl|rfl
  · exact ⟨i,le_rfl,by omega,by simp [arc]⟩
  exact ⟨i+1,by omega,le_rfl,by simp [arc]⟩

private theorem far (hn : 3 ≤ n) (u : units n z) (run : Steady n z)
    (lo : 1 ≤ i) (hi : j < 2*n) (gap : i+2 ≤ j)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (e : arc (place n z) i false s = arc (place n z) j false t) : False := by
  let m := max (i+1) 3
  have mi : (i+1:ℕ) ≤ m := le_max_left _ _
  have mj : m ≤ j := by unfold m; omega
  have ml : 3 ≤ m := le_max_right _ _
  have mh : m ≤ 2*n-2 := by unfold m; omega
  have x := central hn u run (i := i+1) (by omega) (by omega)
  have y := central hn u run (i := j) (by omega) hi
  have xl : atSite z (i+1) ≤ m := x.le.trans (by exact_mod_cast mi)
  have yl : (m : ℝ) ≤ atSite z j := le_trans (by exact_mod_cast mj : (m:ℝ) ≤ j) y.ge
  have dx := unitParam hn u (i := i) (by omega)
  have dy := unitParam hn u hi
  have xa : atSite z i ≤ m := by
    by_cases h : 2 ≤ i
    · rw [central hn u run h (by omega)]
      exact_mod_cast (by omega : i ≤ m)
    have le : ((i+1 : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : i+1+1 ≤ m)
    rcases dx with d|d <;> linarith
  have ya : (m : ℝ) ≤ atSite z (j+1) := by
    by_cases h : j+1 < 2*n
    · rw [central hn u run (by omega) h]
      exact_mod_cast (by omega : m ≤ j+1)
    have le : (m:ℝ)+1 ≤ j := by exact_mod_cast (by omega : m+1 ≤ j)
    rcases dy with d|d <;> linarith
  have eq := congrArg (fun v : V => parameter z (v 2)) e
  dsimp only at eq
  rw [blend,blend] at eq
  have both : (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
    obtain ⟨s₀,s₁⟩ := hs
    obtain ⟨t₀,t₁⟩ := ht
    rcases dx with d|d <;> rcases dy with f|f <;> rw [d,f] at eq <;>
      constructor <;> first | left; linarith | right; linarith
  obtain ⟨k,_,hk,ek⟩ := endpoint (p := place n z) i both.1
  obtain ⟨l,hl,_,el⟩ := endpoint (p := place n z) j both.2
  rw [ek,el,place_eq_iff,drawing_eq_iff] at e
  have := e.1.1
  omega

private theorem neighbor (hn : 3 ≤ n) (u : units n z) (hi : i+1 < 2*n)
    (eq : arc (place n z) i false s = arc (place n z) (i+1) false t) :
    (i : ℝ) + s = (↑(i+1:ℕ) : ℝ) + t := by
  have h := congrArg (fun v : V => parameter z (v 2)) eq
  dsimp only at h
  rw [blend,blend] at h
  have either : s = 1+t ∨ s = 1-t := by
    rcases unitParam hn u (i := i) (by omega) with e|e <;>
      rcases unitParam hn u hi with d|d <;> rw [e,d] at h <;>
      first | left; linarith | right; linarith
  push_cast
  rcases either with e|e
  · linarith
  by_cases zt : t = 0
  · linarith
  exfalso
  have bad : place n z i false = place n z (i+1+1) false := by
    ext k
    have he := congrArg (fun v : V => v k) eq
    simp only [arc,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,e] at he
    apply mul_left_cancel₀ zt
    linarith
  rw [place_eq_iff,drawing_eq_iff] at bad
  have := bad.1.1
  omega

theorem inner (hn : 3 ≤ n) (u : units n z) (run : Steady n z)
    (i j : ℕ) (li : 1 ≤ i) (hi : i < 2*n) (lj : 1 ≤ j) (hj : j < 2*n)
    (s t : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (eq : arc (place n z) i false s = arc (place n z) j false t) :
    (i : ℝ) + s = (j : ℝ) + t := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · by_cases e : j = i+1
    · subst j
      exact neighbor hn u hj eq
    exact (far hn u run li hj (by omega) hs ht eq).elim
  · have h := congrArg (fun v : V => parameter z (v 2)) eq
    dsimp only at h
    rw [blend,blend] at h
    rcases unitParam hn u hi with d|d <;> rw [d] at h <;> linarith
  by_cases e : i = j+1
  · subst i
    exact (neighbor hn u hi eq.symm).symm
  exact (far hn u run lj hi (by omega) ht hs eq.symm).elim

assert_kernel_only inner
end Ring
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

