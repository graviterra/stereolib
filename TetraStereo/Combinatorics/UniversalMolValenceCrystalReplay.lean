import TetraStereo.Combinatorics.UniversalMolValenceCrystalCarbon
import TetraStereo.Combinatorics.UniversalMolValenceCrystalRing

/-!
# Distinguishing all four local SMILES variants on a common coordinate table

Only the eight atomic sites actually read by the two orientation rows
are constrained. The remaining table entries need no assumptions.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Valence.Crystal
open OneCenter HexagonStrip
open MolQuery (expanded)
noncomputable section

/-- The map from atom indices in the expanded SMILES to the two four-site
arrays. The sulfur row uses ring closure 1 before C2. -/
structure Matches (p : ℕ → V) (s t : Fin 4 → V) : Prop where
  sulfur : p 1 = s 0
  oxygen : p 0 = s 1
  ring : p 20 = s 3
  next : p 2 = s 2
  fifth : p 15 = t 0
  third : p 5 = t 1
  methyl : p 7 = t 2
  phenyl : p 8 = t 3

theorem attainable (s t : Fin 4 → V) : ∃ p, Matches p s t := by
  refine ⟨fun i => match i with
    | 1 => s 0
    | 0 => s 1
    | 20 => s 3
    | 2 => s 2
    | 15 => t 0
    | 5 => t 1
    | 7 => t 2
    | 8 => t 3
    | _ => 0, ?_⟩
  constructor <;> rfl

theorem local_iff {s t : Fin 4 → V} {p : ℕ → V} (hs : volume s < 0)
    (ht : 0 < volume t) (hp : Matches p s t) {n : ℕ} (h : n = 41) (f g : Bool) :
    (∀ r ∈ rows h f g, r.Holds (fun i => p i.val)) ↔ f = false ∧ g = false := by
  have swap : det (s 1-s 0) (s 3-s 0) (s 2-s 0) = -volume s := by
    unfold volume det
    ring
  have pos := neg_pos.mpr hs
  change 0 < det (t 1-t 0) (t 2-t 0) (t 3-t 0) at ht
  cases f <;> cases g <;>
    simp [rows,Constraint.Holds,sense,Sense.accepts,hp.sulfur,hp.oxygen,hp.ring,
      hp.next,hp.fifth,hp.third,hp.methyl,hp.phenyl,swap,pos,ht,
      not_lt_of_ge pos.le,not_lt_of_ge ht.le]

theorem replay {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {s t : Fin 4 → V} (hs : Box s) (ht : Carbon.Box t)
    {p : ℕ → V} (hp : Matches p (cartesian a b c s) (cartesian a b c t)) (f g : Bool) :
    ∃ cert, parseAndNormalizeOpenSMILESCertified (source f g) = .ok cert ∧
      (expanded cert).atomCount = 41 ∧
      (Frame.Holds (expanded cert) (fun i => p i.val) ↔ f = false ∧ g = false) := by
  obtain ⟨cert,parse,h,compiled⟩ := parsed f g
  refine ⟨cert,parse,h,?_⟩
  rw [← Frame.compile_iff,compiled]
  have iffRows := local_iff (negative ha hb hc hs) (Carbon.positive ha hb hc ht) hp h f g
  constructor
  · rintro ⟨cs,e,sat⟩
    obtain rfl := Option.some.inj e
    exact iffRows.mp sat
  exact fun yes => ⟨_,rfl,iffRows.mpr yes⟩

assert_kernel_only attainable
assert_kernel_only local_iff
assert_kernel_only replay
end
end TetraStereo.Combinatorics.UniversalStereo.Valence.Crystal
