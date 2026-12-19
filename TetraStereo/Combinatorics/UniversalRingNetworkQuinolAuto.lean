import TetraStereo.Combinatorics.UniversalRingNetworkQuinolGraph

/-!
# The hydroquinone graph forces a Klein four action

The degree-three neighbour of a degree-two site is an ipso carbon.
Once its image and the image of one adjacent ring carbon have been
chosen, degree and adjacency force every other site, including each H.
No colours, coordinates or presumed group order enter this argument.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open Equiv Role

def atomicNumber : Site → ℕ
  | (_,ipso) | (_,flank _) => 6
  | (_,oxy) => 8
  | _ => 1

def degree (i : Site) : ℕ :=
  if atomicNumber i = 6 then 3 else if atomicNumber i = 8 then 2 else 1

theorem degree_count : ∀ i, degree i = ∑ j, if Bond i j then 1 else 0 := by decide

def aromatic (i j : Site) : Bool :=
  edge i j && atomicNumber i == 6 && atomicNumber j == 6

/-- For each orientation of the alternating ring bonds, the selected pair
of ipso bonds and the opposite flank-to-flank bond have order two. -/
def kekule (k : Bool) (i j : Site) : ℕ :=
  if Bond i j then
    match i.2, j.2 with
    | ipso, flank y | flank y, ipso => if k == y then 2 else 1
    | flank y, flank _ => if k == y then 1 else 2
    | _,_ => 1
  else 0

theorem formula :
    Fintype.card Site = 14 ∧
    (Finset.univ.filter (fun i => atomicNumber i = 6)).card = 6 ∧
    (Finset.univ.filter (fun i => atomicNumber i = 8)).card = 2 ∧
    (Finset.univ.filter (fun i => atomicNumber i = 1)).card = 6 := by decide

theorem aromatic_count : ∀ i,
    (∑ j, if aromatic i j then 1 else 0 : ℕ) = if atomicNumber i = 6 then 2 else 0 := by
  decide

set_option maxHeartbeats 800000 in
theorem kekule_support : ∀ k i j, kekule k i j = kekule k j i ∧
    (kekule k i j ≠ 0 ↔ Bond i j) ∧
    kekule k i j + kekule (!k) i j = (if aromatic i j then 3 else if Bond i j then 2 else 0) := by
  decide

/-- Four units at each carbon, two at each oxygen, one at every hydrogen. -/
theorem valence : ∀ k i, (∑ j, kekule k i j) =
    if atomicNumber i = 6 then 4 else if atomicNumber i = 8 then 2 else 1 := by decide

private theorem deg {g : Perm Site} (h : ∀ i j, Bond (g i) (g j) ↔ Bond i j)
    (i : Site) : degree (g i) = degree i := by
  rw [degree_count,degree_count]
  symm
  exact Fintype.sum_equiv g _ _ fun j => by simp only [h i j]

private theorem anchored {g : Perm Site} (h : ∀ i j, Bond (g i) (g j) ↔ Bond i j)
    (p : g (false,ipso) = (false,ipso))
    (q : g (false,flank false) = (false,flank false)) : g = 1 := by
  have force {i t : Site} (hi : g i = i) (ht : g t = t) (j : Site)
      (hj : Bond i j) (ne : j ≠ t)
      (uniq : ∀ v, Bond i v → degree v = degree j → v ≠ t → v = j) : g j = j :=
    uniq _ (by rw [← hi]; exact (h _ _).mpr hj) (deg h j)
      (fun eq => ne (g.injective (eq.trans ht.symm)))
  have r := force q p (true,flank false) (by decide) (by decide) (by decide)
  have s := force r q (true,ipso) (by decide) (by decide) (by decide)
  have u := force s r (true,flank true) (by decide) (by decide) (by decide)
  have v := force u s (false,flank true) (by decide) (by decide) (by decide)
  have op := force p p (false,oxy) (by decide) (by decide) (by decide)
  have os := force s s (true,oxy) (by decide) (by decide) (by decide)
  have tp := force op op (false,tail) (by decide) (by decide) (by decide)
  have ts := force os os (true,tail) (by decide) (by decide) (by decide)
  have hq := force q q (false,ringH false) (by decide) (by decide) (by decide)
  have hr := force r r (true,ringH false) (by decide) (by decide) (by decide)
  have hu := force u u (true,ringH true) (by decide) (by decide) (by decide)
  have hv := force v v (false,ringH true) (by decide) (by decide) (by decide)
  apply Equiv.ext
  rintro ⟨x,_|_|_|y|y⟩ <;> cases x <;> try cases y
  all_goals assumption

theorem four (g : Perm Site) : (∀ i j, Bond (g i) (g j) ↔ Bond i j) ↔
    g = 1 ∨ g = A ∨ g = B ∨ g = AB := by
  have canonical : ∀ a : Perm Site, a = 1 ∨ a = A ∨ a = B ∨ a = AB →
      ∀ i j, Bond (a i) (a j) ↔ Bond i j := by
    rintro a (rfl|rfl|rfl|rfl) <;> decide
  refine ⟨fun h => ?_,canonical g⟩
  have pair : ∀ i j : Site, degree i = 3 → degree j = 2 → Bond i j →
      ∃ x, i = (x,ipso) := by decide
  have branch : ∀ x j, degree j = 3 → Bond (x,ipso) j → ∃ y, j = (x,flank y) := by
    decide
  obtain ⟨x,hx⟩ := pair _ _ (deg h (false,ipso)) (deg h (false,oxy))
    ((h _ _).mpr (by decide))
  obtain ⟨y,hy⟩ := branch x _ (deg h (false,flank false))
    (by rw [← hx]; exact (h _ _).mpr (by decide))
  have frame : ∃ a : Perm Site, (a = 1 ∨ a = A ∨ a = B ∨ a = AB) ∧
      a (false,ipso) = (x,ipso) ∧ a (false,flank false) = (x,flank y) := by
    cases x <;> cases y
    · exact ⟨1,.inl rfl,rfl,rfl⟩
    · exact ⟨A,.inr (.inl rfl),rfl,rfl⟩
    · exact ⟨B,.inr (.inr (.inl rfl)),rfl,rfl⟩
    · exact ⟨AB,.inr (.inr (.inr rfl)),rfl,rfl⟩
  obtain ⟨a,ha,ax,ay⟩ := frame
  have eq : a⁻¹ * g = 1 := by
    apply anchored
    · intro i j
      rw [← canonical a ha]
      simp only [Perm.mul_apply,show a⁻¹ = a.symm from rfl,Equiv.apply_symm_apply,h]
    · rw [Perm.mul_apply,hx,← ax]
      exact a.symm_apply_apply _
    · rw [Perm.mul_apply,hy,← ay]
      exact a.symm_apply_apply _
  rwa [inv_mul_eq_one.mp eq |>.symm]

assert_kernel_only formula
assert_kernel_only degree_count
assert_kernel_only aromatic_count
assert_kernel_only kekule_support
assert_kernel_only valence
assert_kernel_only four

end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
