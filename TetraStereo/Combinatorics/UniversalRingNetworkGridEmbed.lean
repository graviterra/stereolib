import TetraStereo.Combinatorics.UniversalRingNetworkGridEmbedCert
import TetraStereo.Combinatorics.UniversalRingNetworkEightEmbedBall
import TetraStereo.Combinatorics.UniversalRingNetworkGridSharp

/-!
# An open set of straight embeddings

All closed bond segments meet only at their prescribed common endpoints.
Thus the separation at the centre survives perturbations of all sites,
including those along either exact flex.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Grid
open HexagonStrip Filter Topology Set Flex

variable {q : Site → V} {i j k l : Site} {n : Normal} {z : V}

private theorem shadow_mix (n : Normal) (x y : V) (a b : ℝ) :
    shadow n (a • x + b • y) = a * shadow n x + b * shadow n y := by
  simp only [shadow,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

private theorem low (n : Normal) (h : z ∈ segment ℝ (q k) (q l)) :
    shadow n (q k) ≤ shadow n z ∨ shadow n (q l) ≤ shadow n z := by
  obtain ⟨x,y,hx,hy,one,rfl⟩ := h
  rw [shadow_mix]
  rcases le_total (shadow n (q k)) (shadow n (q l)) with kl|lk
  · left
    calc
      _ = (x+y) * shadow n (q k) := by rw [one,one_mul]
      _ ≤ _ := by rw [add_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left kl hy)
  right
  calc
    _ = (x+y) * shadow n (q l) := by rw [one,one_mul]
    _ ≤ _ := by rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left lk hx) le_rfl

private theorem Before.le (h : Before n q i j) : shadow n (q i) ≤ shadow n (q j) := by
  rcases h with rfl|lt
  · exact le_rfl
  exact lt.le

private theorem endpoint (h : z ∈ segment ℝ (q i) (q j))
    (ik : Before n q i k) (jk : Before n q j k) (bound : shadow n (q k) ≤ shadow n z) :
    (k = i ∨ k = j) ∧ z = q k := by
  obtain ⟨x,y,hx,hy,one,rfl⟩ := h
  rw [shadow_mix] at bound
  have same : x * shadow n (q k) + y * shadow n (q k) = shadow n (q k) := by
    rw [← add_mul,one,one_mul]
  have first (pos : 0 < x) : i = k := by
    rcases ik with eq|lt
    · exact eq
    exact (not_lt.mpr (same.trans_le bound)
      (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt pos)
        (mul_le_mul_of_nonneg_left jk.le hy))).elim
  have second (pos : 0 < y) : j = k := by
    rcases jk with eq|lt
    · exact eq
    exact (not_lt.mpr (same.trans_le bound)
      (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ik.le hx)
        (mul_lt_mul_of_pos_left lt pos))).elim
  rcases hx.eq_or_lt with zero|pos
  · have hy1 : y = 1 := by rwa [← zero,zero_add] at one
    have e := second (by rw [hy1]; exact one_pos)
    exact ⟨.inr e.symm,by rw [← zero,zero_smul,zero_add,hy1,one_smul,e]⟩
  have e := first pos
  refine ⟨.inl e.symm,?_⟩
  rcases hy.eq_or_lt with zero|pos'
  · have hx1 : x = 1 := by rwa [← zero,add_zero] at one
    rw [← zero,zero_smul,add_zero,hx1,one_smul,e]
  rw [e,second pos',← add_smul,one,one_smul]

/-- This uses the entire closed segments, including endpoints and
pairs of bars incident at a vertex. -/
def Embedded (q : Site → V) :=
  Function.Injective q ∧ ∀ i j, Bond i j → ∀ k l, Bond k l →
    ¬(i = k ∧ j = l) → ¬(i = l ∧ j = k) →
    ∀ z ∈ segment ℝ (q i) (q j), z ∈ segment ℝ (q k) (q l) →
      ∃ t, (t = i ∨ t = j) ∧ (t = k ∨ t = l) ∧ z = q t

theorem embedded_near : ∀ᶠ q in 𝓝 base, Embedded q := by
  filter_upwards [keep_injective base_injective,separation_near] with q inj sep
  refine ⟨inj,?_⟩
  intro i j h k l g e f z x y
  obtain ⟨n,ik,il,jk,jl⟩ := sep i j h k l g e f
  rcases low n y with bound|bound
  · obtain ⟨mem,eq⟩ := endpoint x ik jk bound
    exact ⟨k,mem,.inl rfl,eq⟩
  obtain ⟨mem,eq⟩ := endpoint x il jl bound
  exact ⟨l,mem,.inr rfl,eq⟩

theorem embedded_base : Embedded base := embedded_near.self_of_nhds

theorem Embedded.no_through_vertex (emb : Embedded q) (h : Bond i j) (ki : k ≠ i) (kj : k ≠ j) :
    q k ∉ segment ℝ (q i) (q j) := by
  have incident : ∀ t, ∃ y, Bond t y := by decide
  obtain ⟨x,hx⟩ := incident k
  intro e
  obtain ⟨t,_,m,eq⟩ := emb.2 _ _ hx _ _ h (fun u => ki u.1) (fun u => kj u.1) _
    (left_mem_segment ℝ _ _) e
  rw [← emb.1 eq] at m
  exact m.elim ki kj

assert_kernel_only embedded_near
assert_kernel_only embedded_base
assert_kernel_only Embedded.no_through_vertex

open UniversalStereo.Path

theorem Embedded.transport {q t : Site → V} (h : Embedded t) (eq : table t = table q) :
    Embedded q := by
  obtain ⟨R,b,e⟩ := affine_of_sq (p := q) (q := t) (fun i j => congrFun eq.symm (i,j))
  have inj : Function.Injective (fun x => R x + b) :=
    fun _ _ h => R.injective (add_right_cancel h)
  have into {i j : Site} {z : V} (m : z ∈ segment ℝ (q i) (q j)) :
      R z + b ∈ segment ℝ (t i) (t j) := by
    obtain ⟨x,y,hx,hy,one,rfl⟩ := m
    refine ⟨x,y,hx,hy,one,?_⟩
    rw [← e,← e,smul_add,smul_add,map_add,map_smul,map_smul,add_add_add_comm,← add_smul,one,one_smul]
  constructor
  · intro i j qeq
    exact h.1 (by rw [← e,← e,qeq])
  intro i j ij k l kl ne nr z x y
  obtain ⟨x,al,ar,eq'⟩ := h.2 _ _ ij _ _ kl ne nr _ (into x) (into y)
  exact ⟨x,al,ar,inj (eq'.trans (e x).symm)⟩

theorem embedded_window :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : Site → V, table q ∈ Metric.ball (table base) δ → Embedded q := by
  obtain ⟨δ,pos,reg⟩ := registration_window Site.u (p := base) (U := {q | Embedded q}) embedded_near
  refine ⟨δ,pos,fun q near => ?_⟩
  obtain ⟨t,h,eq⟩ := reg q near
  exact Embedded.transport h eq

assert_kernel_only Embedded.transport
assert_kernel_only embedded_window


/-- Every table of a sufficiently small test window has only
straight embeddings as realizations. Joint measurements separate the
groups in every such window, but one shape with all its copies fails. -/
theorem sharp_embedded : ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
    (∀ q, table q ∈ ball Bond base ρ → Embedded q) ∧
    ¬ OrdinaryIdentifies Bond base (ball Bond base ρ) ∧
    (∀ E ∈ ball Bond base ρ, ¬ JointIdentifies Bond base (oneShape E)) ∧
    JointIdentifies Bond base (ball Bond base ρ) := by
  obtain ⟨δ,pos,w⟩ := embedded_window
  exact ⟨δ,pos,fun _ h small => ⟨fun q e => w q (Metric.ball_subset_ball small e.2),sharp h⟩⟩

assert_kernel_only sharp_embedded

end TetraStereo.Combinatorics.RingBoundary.Network.Grid
