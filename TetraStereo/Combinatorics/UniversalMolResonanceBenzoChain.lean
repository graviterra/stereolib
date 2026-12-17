import TetraStereo.Combinatorics.UniversalMolResonanceBenzo
import TetraStereo.Combinatorics.UniversalMolResonanceReconstruction

/-!
# A missing comparison in benzo[a]coronene

Two sub-half readings in the equal positive sum of P,Q,R enforce an
equality on all common strings. The endpoint reading is exactly one half.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo.Chain
open Equiv Finset
noncomputable section

theorem by_label {A B : Perm Site} {n : ℕ} (c : Components A B B n)
    (j k : Site) : entry A B (differing j k) =
      if c.label j = c.label k then 0 else overlap A B * (1/2) := by
  split
  · rename_i eq
    rw [entry_eq]
    have zero (z : Site → Bool) :
        (if z ∘ A = z ∘ B then differing j k z (z ∘ A) else 0) = 0 := by
      split
      · rename_i hz
        apply if_pos
        exact (c.spans z hz hz j).trans (eq ▸ (c.spans z hz hz k).symm)
      rfl
    simp [zero]
  rename_i ne
  let v := fun i => decide (c.label i = c.label k)
  apply differing_eq A B j k v
  · funext i
    simp only [Function.comp_apply, v, (c.edge i).1]
  simp [v,ne]

def drawings : Fin 3 → Perm Site := ![P,Q,R]

def mismatch (j k : Site) := many drawings (fun _ => 1) (differing j k)

theorem normalization : gram drawings (fun _ => 1) = 801/256 := by
  obtain ⟨_,_,a,b,_,c,_⟩ := identical
  have swap (A B : Perm Site) : overlap A B = overlap B A :=
    entry_comm A B _
  simp only [gram, Fin.sum_univ_three, one_mul,
    show drawings 0 = P from rfl, show drawings 1 = Q from rfl, show drawings 2 = R from rfl,
    overlap_self,swap Q P,swap R P,swap R Q,a,b,c]
  norm_num

theorem formula (j k : Site) (h : j ≠ k) :
    mismatch j k =
    (3/2 + 2 * ((if pq.label j = pq.label k then 0 else 1/32) +
      (if pr.label j = pr.label k then 0 else 1/2048) +
      (if qr.label j = qr.label k then 0 else 1/2048))) / (801/256) := by
  obtain ⟨_,_,a,b,_,c,_⟩ := identical
  rw [mismatch,many,normalization]
  simp only [Fin.sum_univ_three, one_mul,
    show drawings 0 = P from rfl, show drawings 1 = Q from rfl, show drawings 2 = R from rfl,
    entry_comm Q P,entry_comm R P,entry_comm R Q,baseline _ j k h,
    by_label pq,by_label pr,by_label qr,a,b,c]
  norm_num
  ring

theorem readings :
    mismatch 1 2 = 1/2 - 1/3204 ∧
    mismatch 2 11 = 1/2 - 65/3204 ∧
    mismatch 1 11 = 1/2 := by
  rw [formula 1 2 (by decide),formula 2 11 (by decide),formula 1 11 (by decide)]
  norm_num [show pq.label 1 ≠ pq.label 2 by decide,
    show pr.label 1 = pr.label 2 from rfl,
    show qr.label 1 ≠ qr.label 2 by decide,
    show pq.label 2 = pq.label 11 from rfl,
    show pr.label 2 ≠ pr.label 11 by decide,
    show qr.label 2 = qr.label 11 from rfl,
    show pq.label 1 ≠ pq.label 11 by decide,
    show pr.label 1 ≠ pr.label 11 by decide,
    show qr.label 1 ≠ qr.label 11 by decide]

theorem nontransitive :
    mismatch 1 2 < 1/2 ∧ mismatch 2 11 < 1/2 ∧ ¬ mismatch 1 11 < 1/2 := by
  rw [readings.1,readings.2.1,readings.2.2]
  norm_num

theorem forced (z : Site → Bool) (h : Rebuild.Shared drawings (fun _ => 1) z) :
    z 1 = z 11 := by
  have eq := (Rebuild.reconstruction drawings (fun _ => 1) (by simp)
    ⟨0,one_ne_zero⟩ z).mp h
  exact (eq 1 2 nontransitive.1).trans (eq 2 11 nontransitive.2.1)

assert_kernel_only by_label
assert_kernel_only normalization
assert_kernel_only formula
assert_kernel_only readings
assert_kernel_only nontransitive
assert_kernel_only forced
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo.Chain
