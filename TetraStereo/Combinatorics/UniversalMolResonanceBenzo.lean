import TetraStereo.Combinatorics.UniversalMolResonanceBenzoPaths

/-!
# A fixed third drawing resolves two equal pairwise overlap tables

All four permutations act on the same carbon labels. Keep P and Q
fixed. Compare the real positive equal sums P+R and P+S by the
one-sided event compatible with both P and Q.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
open Equiv Triple

theorem counts :
    panelCounts P Q R = (1024,16,16,4) ∧ panelCounts P Q S = (1024,16,16,8) := by
  unfold panelCounts
  rw [count pq,count pr,count qr,count ps,count qs,count pqr,count pqs]
  norm_num

theorem identical :
    sizes pr = sizes ps ∧ sizes qr = sizes qs ∧
    overlap P Q = 1/16 ∧ overlap P R = 1/1024 ∧ overlap P S = 1/1024 ∧
    overlap Q R = 1/1024 ∧ overlap Q S = 1/1024 := by
  rw [sizes_pr,sizes_ps,sizes_qr,sizes_qs,pair_entry,pair_entry,pair_entry,pair_entry,pair_entry]
  norm_num [joint,count pq,count pr,count ps,count qr,count qs,Site]

theorem distinct :
    joint P Q R = 1/4096 ∧ joint P Q S = 1/2048 ∧
    probe P Q R = 257/4100 ∧ probe P Q S = 258/4100 ∧
    probe P Q S - probe P Q R = 1/4100 := by
  obtain ⟨_,_,a,b,c,_⟩ := identical
  rw [probe_eq,probe_eq,a,b,c]
  norm_num [joint,count pqr,count pqs,Site]

assert_kernel_only counts
assert_kernel_only identical
assert_kernel_only distinct
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Benzo
