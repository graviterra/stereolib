import TetraStereo.Combinatorics.UniversalChoiceAdam
import TetraStereo.Combinatorics.UniversalStereoDecide

/-!
# A ten-carbon interval fixture for the mixed-constraint solver

The twelve lengths are allowed one percent error. The eighteen
unnormalized local dots are allowed absolute error 0.01. A single
extra nonbond lower bound of 2 is globally impossible even inside
these intervals. The thresholds describe this mathematical fixture.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Adam.Fixture

open HexagonStrip UniversalStereo
open scoped InnerProductSpace

abbrev Site := Fin 10

def lengthBand := Band.closed (99/100) (101/100)
def dotBand := Band.closed (-1/3 - 1/100) (-1/3 + 1/100)

def links (p q x : Site) : List (Constraint Site) :=
  [.bond x p lengthBand,.bond x q lengthBand,.dot p x q dotBand]

def stars (p x y z : Site) : List (Constraint Site) :=
  [.dot x p y dotBand,.dot x p z dotBand,.dot y p z dotBand]

def base :=
  links 0 1 4 ++ links 0 2 5 ++ links 0 3 6 ++
  links 1 2 7 ++ links 1 3 8 ++ links 2 3 9 ++
  stars 0 4 5 6 ++ stars 1 4 7 8 ++ stars 2 5 7 9 ++ stars 3 6 8 9

def blocked : List (Constraint Site) := .nonbond 0 7 {lower := some 2} :: base

theorem counts : base.length = 30 ∧ blocked.length = 31 := by decide +kernel

def Matches (f : Site → V) (cs : List (Constraint Site)) := ∀ c ∈ cs, c.Holds f

theorem split_matches (f : Site → V) (as bs : List (Constraint Site)) :
    Matches f (as ++ bs) ↔ Matches f as ∧ Matches f bs := by
  simp only [Matches,List.forall_mem_append]

theorem bond_ok (a b : V) (h : lengthBand.contains ‖b-a‖) : Bond (201/10000) a b := by
  norm_num [lengthBand,Band.closed,Band.contains] at h
  rw [Bond,abs_le]
  constructor <;> nlinarith [h.1,h.2,norm_nonneg (b-a)]

theorem angle_ok (a b c : V) (h : dotBand.contains ⟪b-a,c-a⟫_ℝ) :
    Angle (1/100) a b c := by
  norm_num [dotBand,Band.closed,Band.contains] at h
  rw [Angle,abs_le]
  constructor <;> linarith [h.1,h.2]

theorem link_ok {f : Site → V} {p q x : Site} (h : Matches f (links p q x)) :
    Link (201/10000) (1/100) (f p) (f q) (f x) := by
  rw [Matches,links,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons] at h
  exact ⟨bond_ok _ _ h.1,bond_ok _ _ h.2.1,angle_ok _ _ _ h.2.2.1⟩

theorem star_ok {f : Site → V} {p x y z : Site} (h : Matches f (stars p x y z)) :
    Star (1/100) (f p) (f x) (f y) (f z) := by
  rw [Matches,stars,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons] at h
  exact ⟨angle_ok _ _ _ h.1,angle_ok _ _ _ h.2.1,angle_ok _ _ _ h.2.2.1⟩

theorem local_ok {f : Site → V} (h : Matches f base) :
    Local (201/10000) (1/100) (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) := by
  simp only [base,split_matches] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩,i⟩,j⟩,k⟩,l⟩
  exact ⟨link_ok a,link_ok b,link_ok c,link_ok d,link_ok e,link_ok g,
    star_ok i,star_ok j,star_ok k,star_ok l⟩

theorem impossible (f : Site → V) : ¬ Matches f blocked := by
  intro h
  rw [Matches,blocked,List.forall_mem_cons] at h
  have far := h.1
  norm_num [Constraint.Holds,Band.contains] at far
  exact ((local_ok h.2).excludes (by norm_num)).not_ge far

theorem rejected : solve (List.finRange 10) blocked = false := by
  apply (rejected_iff _ _ (fun i => List.mem_finRange i)).mpr
  exact fun f hf => impossible f hf.2

assert_kernel_only counts
assert_kernel_only local_ok
assert_kernel_only impossible
assert_kernel_only rejected

end TetraStereo.Combinatorics.Universal.Choice.Adam.Fixture
