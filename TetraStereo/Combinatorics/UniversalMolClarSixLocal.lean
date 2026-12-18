import TetraStereo.Combinatorics.UniversalMolClarSixInterpolation

/-! # Thirty-three moments determine all low X/Z moments

The last six readings on the hybrid panel interpolate freely on
the hidden six-dimensional section. Correcting their residuals
therefore leaves the first thirty-three readings and every other
low X/Z moment unchanged.
-/
namespace TetraStereo.Clar.Patch50
open Six Quantum Cell
open scoped Classical
noncomputable section

variable {r s m : ℕ} {A : Ens Space r} {B : Ens Space s}

def Hits (w : Fin m → Word50) (A : Ens Space r) (B : Ens Space s) :=
  ∀ i, read A (matrix (w i)) = read B (matrix (w i))

def Short (A : Ens Space r) (B : Ens Space s) :=
  ∀ w : Word50, RealWord w → weight w ≤ 5 → read A (matrix w) = read B (matrix w)

namespace Hybrid
def first33 (i : Fin 33) := panel ⟨i.val,by omega⟩

theorem first_weight (i : Fin 33) : weight (first33 i) = 4 := by
  rw [first33,panel_weight,if_pos i.isLt]

theorem last_resolves : Resolves (UpTo 5 center)
    (fun i => probe (matrix (lastSix i))) := by
  rintro A ⟨_,a,_,z⟩ g hit
  exact after_four (drawn _) a z (fun S k => g S (by omega)) (fun i => probe_eq (hit i))

theorem complete_head (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (hit : Hits first33 A B) : Short A B := by
  obtain ⟨x,tail⟩ := interpolate move_inj keep_five (by simp [Branch]) lastSix last_resolves A B
  obtain ⟨C,D,c,d,u,eq⟩ := correction ha hb z (combine move x)
  have high : Products C D := by
    apply sufficient c d u
    intro i
    by_cases p : i.val < 33
    · let j : Fin 33 := ⟨i.val,p⟩
      change read C (matrix (first33 j)) = read D (matrix (first33 j))
      apply (eq _).mpr
      rw [hit j,sub_self,combine_zero (move_zero _
        ((first_weight j).le.trans (by decide))) x]
    let k : Fin 6 := ⟨i.val - 33,by omega⟩
    have e : i = ⟨33+k.val,by omega⟩ := Fin.ext (by simp only [k];omega)
    rw [e]
    exact (eq _).mpr (tail k)
  intro w real low
  exact sub_eq_zero.mp (((eq w).mp (products_iff.mp high _ real)).trans
    (combine_zero (move_zero w low) x))

theorem short_iff (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B) (z : SameZ A B) :
    Short A B ↔ Hits first33 A B :=
  ⟨fun h i => h _ (panel_real _) ((first_weight i).le.trans (by decide)),complete_head ha hb z⟩

assert_kernel_only short_iff
end Hybrid
end
end TetraStereo.Clar.Patch50
