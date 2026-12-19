import TetraStereo.Combinatorics.UniversalRingNetworkSensorProduct
import TetraStereo.Combinatorics.UniversalRingNetworkEightSharp
import TetraStereo.Combinatorics.UniversalRingNetworkEightEmbed

/-!
# An unchanged, nontrivial contact panel at a branch point

A uniform squared-distance cutoff of 9/2 records nonbonded contacts
with both swappable pairs. Even when intersected with the graph action,
the panel keeps exactly the four original site permutations. Independent
errors of 1/4 in squared distances are harmless throughout a neighbourhood.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorEight
open HexagonStrip Filter Topology Set Equiv Recover Flex Sensor Eight Eight.Site
noncomputable section

def cut (E : Table Site) (ij : Site × Site) := E ij < 9/2
def read (q : Site → V) := cut (table q)
def W (q : Site → V) := read q = read base
def L := germ Bond base (fun _ => True) W

private def closePair (i j : Site) := decide (sq i j ≤ 4)

theorem base_cut (i j : Site) : read base (i,j) ↔ closePair i j = true := by
  rw [read,cut,base_sq,closePair,decide_eq_true_eq]
  constructor
  · intro m
    by_contra b
    have high : (5:ℝ) ≤ sq i j := by exact_mod_cast Nat.lt_of_not_ge b
    linarith
  intro h
  have low : (sq i j : ℝ) ≤ 4 := by exact_mod_cast h
  linarith

theorem nontrivial_panel :
    read base (u,a) ∧ read base (u,b) ∧ read base (v,c) ∧ read base (v,d) ∧
    ¬ read base (v,a) ∧ ¬ read base (u,c) := by
  simp only [base_cut]
  decide

theorem margin :
    ∀ᶠ q in 𝓝 base, ∀ E : Table Site, (∀ i, |E i - table q i| ≤ 1/4) →
      cut E = read base := by
  have small : ∀ᶠ q in 𝓝 base, ∀ i, |table q i - table base i| < 1/4 := by
    rw [eventually_all]
    intro i
    have h : Continuous fun q => |table q i - table base i| :=
      (((continuous_apply i).comp continuous_table).sub continuous_const).abs
    exact (h.continuousAt (x := base)).eventually
      (gt_mem_nhds (by norm_num : |table base i - table base i| < 1/4))
  filter_upwards [small] with q z E noise
  funext ⟨i,j⟩
  apply propext
  have t := (abs_sub_le (E (i,j)) (table q (i,j)) (table base (i,j))).trans_lt
    (add_lt_add_of_le_of_lt (noise (i,j)) (z (i,j)))
  rw [base_sq,abs_lt] at t
  rw [cut,base_cut,closePair,decide_eq_true_eq]
  constructor
  · intro m
    by_contra b
    have high : (5:ℝ) ≤ sq i j := by exact_mod_cast Nat.lt_of_not_ge b
    linarith
  intro h
  have low : (sq i j : ℝ) ≤ 4 := by exact_mod_cast h
  linarith

theorem stable : ∀ᶠ q in 𝓝 base, W q :=
  margin.mono fun q e => e (table q) (by intro i; norm_num)

private def row (f : Site → Site → Bool) (i : Site) := ∑ j, (f i j).toNat
private def key (i : Site) := (row closePair i,row edge i)
private def tag : Site → ℕ × ℕ
  | a | b => (4,5)
  | c | d => (2,5)
  | u => (5,3)
  | v => (3,3)
  | r => (5,5)
  | s => (3,5)

private theorem classify (g : Perm Site) (m : ∀ i, key (g i) = key i) :
    g = 1 ∨ g = A ∨ g = B ∨ g = AB := by
  have eq : ∀ i, key i = tag i := by decide
  have t (i : Site) : tag (g i) = tag i := by rw [← eq,← eq,m]
  have first : ∀ i j, i ≠ j → tag i = tag a → tag j = tag b →
      (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by decide
  have last : ∀ i j, i ≠ j → tag i = tag c → tag j = tag d →
      (i = c ∧ j = d) ∨ (i = d ∧ j = c) := by decide
  have fix : ∀ i, (tag i = tag u → i = u) ∧ (tag i = tag v → i = v) ∧
      (tag i = tag r → i = r) ∧ (tag i = tag s → i = s) := by decide
  have gu := (fix _).1 (t u)
  have gv := (fix _).2.1 (t v)
  have gr := (fix _).2.2.1 (t r)
  have gs := (fix _).2.2.2 (t s)
  rcases first _ _ (g.injective.ne (by decide : a ≠ b)) (t a) (t b) with ⟨l,z⟩|⟨l,z⟩ <;>
    rcases last _ _ (g.injective.ne (by decide : c ≠ d)) (t c) (t d) with ⟨x,y⟩|⟨x,y⟩
  · left; ext i; cases i <;> assumption
  · right; right; left; ext i; cases i <;> assumption
  · right; left; ext i; cases i <;> assumption
  right; right; right; ext i; cases i <;> assumption

theorem panel_group {q : Site → V} (w : W q) :
    support Bond ∩ observed read q = (candidates Bond base : Set (Perm Site)) := by
  ext g
  constructor
  · rintro ⟨e,h⟩
    have obs : ∀ i j, closePair (g i) (g j) = closePair i j := by
      intro i j
      apply Bool.eq_iff_iff.mpr
      rw [← base_cut,← base_cut,← show read q = read base from w,h i j]
    have bnd : ∀ i j, edge (g i) (g j) = edge i j := fun i j =>
      Bool.eq_iff_iff.mpr (e i j)
    have same (f : Site → Site → Bool) (z : ∀ i j, f (g i) (g j) = f i j) (i : Site) :
        row f (g i) = row f i := by
      symm
      exact Fintype.sum_equiv g _ _ fun j => by simp only [z i j]
    exact (all_candidates _).mpr (classify g fun i =>
      Prod.ext (same _ obs i) (same _ bnd i))
  intro gk
  change g ∈ candidates Bond base at gk
  refine ⟨gk.1,fun i j => ?_⟩
  rw [show read q = read base from w]
  simp only [read,cut,gk.2 i j]

assert_kernel_only base_cut
assert_kernel_only nontrivial_panel
assert_kernel_only margin
assert_kernel_only stable
assert_kernel_only panel_group

end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorEight

