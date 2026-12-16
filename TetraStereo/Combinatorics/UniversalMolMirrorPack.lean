import TetraStereo.Combinatorics.UniversalOrbitFingerprintPolyGrid

/-!
# Compress a table with arbitrary repeated rows, ignoring only their order

The same operation will be used on ordered pairs inside each frame and
then again on the frame summaries. The two levels need no common ordering.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Deck
open Universal.Choice.Orbit.Fingerprint
noncomputable section

variable {I : Type} [Fintype I] {d : ℕ}

def width (n d : ℕ) := n + (d-1)*n*(n+1)/2

def table (r : I → List ℝ) := Finset.univ.toList.map r

def pack (d : ℕ) (r : I → List ℝ) : List ℝ :=
  (triangle (Fintype.card I) d).map fun v => probe (table r) v.1 v.2

theorem pack_length (d : ℕ) (r : I → List ℝ) :
    (pack d r).length = width (Fintype.card I) d := by
  rw [pack,List.length_map,triangle_length,width]

theorem invariant {r s : I → List ℝ} (σ : Equiv.Perm I) (h : ∀ i, r i = s (σ i)) :
    pack d r = pack d s := by
  have rel : (Finset.univ.toList.map σ).Perm Finset.univ.toList := by
    apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map σ.injective)
      (Finset.nodup_toList _)).mpr
    intro j
    simp only [List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,iff_true]
    exact σ.surjective j
  have perm : (table r).Perm (table s) := by
    rw [show r = s ∘ σ from funext h,table,← List.map_map]
    exact rel.map s
  apply List.map_congr_left
  exact fun _ _ => (perm.map _).prod_eq

theorem hit {r s : I → List ℝ} (hr : ∀ i, (r i).length = d)
    (hs : ∀ i, (s i).length = d) (eq : pack d r = pack d s) (i : I) :
    ∃ j, r i = s j := by
  have point (t : I → List ℝ) (h : ∀ i, (t i).length = d) :
      ∀ z ∈ table t, z.length = d := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact h j
  have e := match_triangle (point r hr) (point s hs) (by simp [table])
  have found : r i ∈ table s := by
    apply e _ _ (List.mem_map.mpr ⟨i,by simp,rfl⟩)
    intro a b ha hb
    simp only [table,List.length_map,Finset.length_toList,Finset.card_univ] at ha hb
    exact List.map_inj_left.mp eq (a,b) ((mem_triangle _ _ a b).mpr ⟨ha,hb⟩)
  obtain ⟨j,_,z⟩ := List.mem_map.mp found
  exact ⟨j,z.symm⟩

assert_kernel_only pack_length
assert_kernel_only invariant
assert_kernel_only hit

end
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Deck

