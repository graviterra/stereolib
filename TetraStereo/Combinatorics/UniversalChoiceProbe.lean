import TetraStereo.Combinatorics.UniversalChoiceRate
import TetraStereo.Combinatorics.UniversalChoiceDimension
import TetraStereo.Combinatorics.UniversalShape

/-! # Compiling the six-site observation problem at fixed dimension three

The domain includes every injective labelled placement. None of the
twelve rows names the target. Each row bounds a squared-distance error.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Probe
open UniversalStereo Dimension Rate Cell Set
abbrev Atom := Fin 6
abbrev Label := UniversalStereo.Coord Atom
def atoms := List.finRange 6

theorem full (i : Atom) : i ∈ atoms := List.mem_finRange i

def source := compile atoms []
def delta (i j : Atom) (r : ℚ) := pairSquare i j - (Expr.rat r)

def observations : List (Expr Label) :=
  [delta 1 0 1, delta 2 0 1, delta 3 0 1, delta 4 0 1, delta 5 0 1,
   delta 1 2 2, delta 1 3 2, delta 1 4 2, delta 1 5 2, delta 2 3 2,
   delta 3 4 2, delta 2 5 2]

def contact := delta 4 5 2

theorem source_iff (x : Label → ℝ) : source.Holds x ↔ Function.Injective (decode x) := by
  simp [source,compile_iff atoms _ x full,Realizes]

theorem delta_eval (i j : Atom) (r : ℚ) (x : Label → ℝ) :
    (delta i j r).eval x = ‖decode x i - decode x j‖^2 - r := by
  simp [delta]

theorem contact_eval (x : Label → ℝ) :
    contact.eval x = ‖decode x 4 - decode x 5‖^2 - 2 := by
  rw [contact,delta_eval]; norm_num

theorem observations_iff (ε : ℝ) (x : Label → ℝ) :
    (∀ e ∈ observations, |e.eval x| ≤ ε) ↔ Recorded ε (decode x) := by
  simp only [observations,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,delta_eval,Rat.cast_one,Rat.cast_ofNat]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
    exact ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩
  exact fun h => ⟨h.oz,h.oa,h.ob,h.oc,h.od,h.za,h.zb,h.zc,h.zd,h.ab,h.bc,h.ad⟩

theorem meaning (K : ℝ) :
    Works source observations contact K ↔ 0 ≤ K ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ ε : ℝ, 0 ≤ ε → ε < ρ → ∀ p : Atom → Space 3, Function.Injective p →
        Recorded ε p → |‖p 4 - p 5‖^2 - 2| ≤ K * ε := by
  simp only [Works,source_iff,observations_iff,contact_eval]
  apply and_congr_right'
  refine exists_congr fun ρ => and_congr_right' ?_
  constructor
  · intro h ε he lt p
    simpa only [decode_encode] using h ε he lt (encode p)
  exact fun h ε he lt x => h ε he lt (decode x)

theorem open_answer {c : ℝ} {tag : Threshold} {code : RootCode}
    (h : Answer (Ioi c) tag code) : tag = .unattained ∧ Represents code c := by
  cases tag with
  | unreachable =>
    change Ioi c = ∅ at h
    exact False.elim (nonempty_Ioi.ne_empty h)
  | attained =>
    obtain ⟨k,_,e⟩ := h
    have lt : c < k := by change k ∈ Ioi c; rw [e]; exact (le_refl k)
    obtain ⟨u,hu,hk⟩ := exists_between lt
    have m : u ∈ Ici k := e ▸ (show u ∈ Ioi c from hu)
    exact False.elim (hk.not_ge m)
  | unattained =>
    obtain ⟨k,hk,eq⟩ := h
    exact ⟨rfl,(Ioi_inj.mp eq).symm ▸ hk⟩

assert_kernel_only source_iff
assert_kernel_only observations_iff
assert_kernel_only meaning
assert_kernel_only open_answer
end TetraStereo.Combinatorics.Universal.Choice.Probe
