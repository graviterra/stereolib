import TetraStereo.Combinatorics.UniversalChoiceSlice
import Mathlib.Order.Interval.Set.Infinite

/-! # A finite list of possible ranks or a full interval of feasible values -/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
variable {α β : Type}
open Polynomial Set

def offCuts (f : Formula Unit) :=
  f.and ((Formula.eq (codeExpr (cutCoeffs f)) 0).not)

def wide (f : Formula Unit) := decideSat [()] (offCuts f)

theorem wide_iff (f : Formula Unit) :
    wide f = true ↔ ∃ t ∈ ray f, t ∉ realRoots (cutCoeffs f) := by
  rw [wide,decideSat_iff _ _ (by simp)]
  have nz : readCoeffs (cutCoeffs f) ≠ 0 := (cutPolynomial_spec f).1
  simp only [mem_realRoots,and_iff_right nz]
  constructor
  · rintro ⟨x,h⟩
    have e : x = fun _ => x () := by funext i; cases i; rfl
    rw [e] at h
    exact ⟨x (),by simpa [offCuts,ray,codeExpr_eval] using h⟩
  rintro ⟨t,h⟩
  exact ⟨fun _ => t,by simpa [offCuts,ray,codeExpr_eval] using h⟩

theorem narrow_root {f : Formula Unit} (h : wide f = false) {t : ℝ} (ht : t ∈ ray f) :
    t ∈ realRoots (cutCoeffs f) := by
  by_contra hn
  exact Bool.false_ne_true (h.symm.trans ((wide_iff f).mpr ⟨t,ht,hn⟩))

theorem wide_interval (f : Formula Unit) :
    wide f = true ↔ ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ ray f := by
  constructor
  · intro h
    obtain ⟨t,ht,off⟩ := (wide_iff f).mp h
    have hi : t ∈ interior (ray f) := by
      by_contra hn
      exact off ((mem_realRoots _ _).mpr ⟨(cutPolynomial_spec f).1,
        cut_at_frontier f t ⟨subset_closure ht,hn⟩⟩)
    obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (mem_interior_iff_mem_nhds.mp hi)
    exact ⟨a,b,ha.trans hb,sub⟩
  rintro ⟨a,b,lt,sub⟩
  by_contra! h
  exact Ioo_infinite lt ((realRoots (cutCoeffs f)).finite_toSet.subset
    fun _ hx => narrow_root (Bool.eq_false_iff.mpr h) (sub hx))

def options (f : Formula Unit) : List RootCode :=
  (List.range (Energy.cutBound () f)).map fun j => (cutCoeffs f,j)

theorem rootRank_bound (f : Formula Unit) {t : ℝ} (h : t ∈ realRoots (cutCoeffs f)) :
    rootRank (cutCoeffs f) t < Energy.cutBound () f := by
  have lt : rootRank (cutCoeffs f) t < (realRoots (cutCoeffs f)).card := by
    apply Finset.card_lt_card
    exact ⟨Finset.filter_subset _ _,fun rev => (lt_irrefl t) (Finset.mem_filter.mp (rev h)).2⟩
  apply lt.trans_le
  change ((cutPolynomial f).map (algebraMap ℚ ℝ)).roots.toFinset.card ≤ _
  rw [(cutPolynomial_spec f).2.2]
  exact (Multiset.toFinset_card_le _).trans (Energy.cuts_card ..)

theorem options_complete {f : Formula Unit} (h : wide f = false) {t : ℝ} (ht : t ∈ ray f) :
    ∃ c ∈ options f, Represents c t := by
  have hr := narrow_root h ht
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_range.mpr (rootRank_bound f hr),rfl⟩,hr,rfl⟩

theorem options_unique {f : Formula Unit} {t : ℝ} {c d : RootCode}
    (hc : c ∈ options f) (hd : d ∈ options f) (rc : Represents c t) (rd : Represents d t) :
    c = d := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
  exact Prod.ext rfl (rc.2.symm.trans rd.2)

assert_kernel_only wide_iff
assert_kernel_only narrow_root
assert_kernel_only wide_interval
assert_kernel_only rootRank_bound
assert_kernel_only options_complete
assert_kernel_only options_unique
end TetraStereo.Combinatorics.Universal.Choice
