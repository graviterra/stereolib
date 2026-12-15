import TetraStereo.Combinatorics.UniversalEnergyReal
import TetraStereo.Combinatorics.UniversalEnergyChecked

/-!
# Attainment of a true path barrier

One compact upper sublevel admitting a path suffices. If a path failed
to exist at the infimum, a rational fence would separate the endpoints
there. Every path in the upper sublevel must hit the uncovered compact
part. Its minimum would be a strictly higher lower bound.
-/
namespace TetraStereo.Combinatorics.Universal.Energy
open Set

variable {α : Type} {D : Formula α} {p : Potential α} {u v : α → ℝ} {a b : ℝ}

theorem sublevel_mono (h : a ≤ b) : below D p a ⊆ below D p b :=
  fun _ hz => ⟨hz.1,hz.2.trans h⟩

theorem compact_lower (hc : IsCompact (below D p b)) (h : a ≤ b) :
    IsCompact (below D p a) := by
  have he : ContinuousOn p.val (below D p b) := p.continuousOn_val.mono fun _ hz => hz.1.2
  have eq : below D p a = {z ∈ below D p b | p.val z ≤ a} :=
    Set.ext fun _ => ⟨fun hz => ⟨sublevel_mono h hz,hz.2⟩,fun hz => ⟨hz.1.1,hz.2⟩⟩
  exact hc.of_isClosed_subset (eq.symm ▸ hc.isClosed.isClosed_le he (continuousOn_const (c := a)))
    (sublevel_mono h)

theorem fence_hit {f : Fence α} (h : Separates (below D p a) u v f)
    (path : JoinedIn (below D p b) u v) :
    ({z ∈ below D p b | ¬ (left f z ∨ right f z)}).Nonempty := by
  obtain ⟨γ,hγ⟩ := path
  by_contra hn
  have cover : range γ ⊆ {z | left f z} ∪ {z | right f z} := by
    rintro _ ⟨t,rfl⟩
    exact by_contra fun he => hn ⟨γ t,hγ t,he⟩
  obtain ⟨z,_,hl,hr⟩ := isPreconnected_range γ.continuous _ _ (open_left f) (open_right f)
    cover ⟨u,⟨0,γ.source⟩,h.1⟩ ⟨v,⟨1,γ.target⟩,h.2.1⟩
  exact exclusive f z hl hr

def ceilings (D : Formula α) (p : Potential α) (u v : α → ℝ) :=
  {t | JoinedIn (below D p t) u v}

noncomputable def barrier (D : Formula α) (p : Potential α) (u v : α → ℝ) :=
  sInf (ceilings D p u v)

variable [Fintype α] [DecidableEq α] (xs : List α) (full : ∀ i, i ∈ xs)
include full

theorem minimax (hc : IsCompact (below D p b)) (path : JoinedIn (below D p b) u v) :
    IsLeast (ceilings D p u v) (barrier D p u v) := by
  let S := ceilings D p u v
  let m := barrier D p u v
  have hb : b ∈ S := path
  have hn : S.Nonempty := ⟨b,hb⟩
  have hx : p.val u ∈ lowerBounds S := fun _ ht => (JoinedIn.source_mem ht).2
  have hy : p.val v ∈ lowerBounds S := fun _ ht => (JoinedIn.target_mem ht).2
  have lb : m ∈ lowerBounds S := fun _ ht => csInf_le ⟨_,hx⟩ ht
  have hu : u ∈ below D p m := ⟨path.source_mem.1,le_csInf hn hx⟩
  have hv : v ∈ below D p m := ⟨path.target_mem.1,le_csInf hn hy⟩
  have cm := compact_lower hc (lb hb)
  refine ⟨?_,lb⟩
  change JoinedIn (below D p m) u v
  suffices join : v ∈ connectedComponentIn (below D p m) u by
    have small := smallConnected_of_goodBall cm (Param.good xs D p full m)
    obtain ⟨γ,hγ⟩ := small.path_near cm.isClosed (connectedComponentIn_subset _ _)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hu) join one_pos
    exact ⟨γ,fun t => (hγ t).1⟩
  by_contra split
  obtain ⟨f,hf⟩ := (fence_iff cm hu hv).mpr split
  let C := {z ∈ below D p b | ¬ (left f z ∨ right f z)}
  have cc : IsCompact C := hc.inter_right ((open_left f).union (open_right f)).isClosed_compl
  have he : ContinuousOn p.val C := p.continuousOn_val.mono fun _ hz => hz.1.1.2
  obtain ⟨w,hw,hmin⟩ := cc.exists_isMinOn (fence_hit hf path) he
  have hi : m < p.val w := lt_of_not_ge fun l => hw.2 (hf.2.2 w ⟨hw.1.1,l⟩)
  refine hi.not_ge (le_csInf hn ?_)
  intro t ht
  rcases le_total t b with h|h
  · obtain ⟨z,hz,hout⟩ := fence_hit hf (show JoinedIn (below D p t) u v from ht)
    exact (hmin (show z ∈ C from ⟨sublevel_mono h hz,hout⟩)).trans hz.2
  exact hw.1.2.trans h

theorem barrier_iff (hc : IsCompact (below D p b)) (path : JoinedIn (below D p b) u v)
    (t : ℝ) : JoinedIn (below D p t) u v ↔ barrier D p u v ≤ t := by
  have h := minimax xs full hc path
  exact ⟨fun pth => h.2 pth,fun le => JoinedIn.mono h.1 (sublevel_mono le)⟩

theorem peak (hc : IsCompact (below D p b)) (path : JoinedIn (below D p b) u v) :
    ∃ γ : Path u v, (∀ t, γ t ∈ below D p (barrier D p u v)) ∧
      ∃ t, p.val (γ t) = barrier D p u v := by
  have h := minimax xs full hc path
  obtain ⟨γ,hγ⟩ := h.1
  have cont := p.continuous_along γ.continuous (fun t => (hγ t).1.2)
  obtain ⟨s,_,top⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cont.continuousOn
  refine ⟨γ,hγ,s,le_antisymm (hγ s).2 (h.2 ?_)⟩
  exact ⟨γ,fun t => ⟨(hγ t).1,top (mem_univ t)⟩⟩

assert_kernel_only minimax
assert_kernel_only barrier_iff
assert_kernel_only peak
end TetraStereo.Combinatorics.Universal.Energy
