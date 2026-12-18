import TetraStereo.Combinatorics.UniversalMolClarXYZBound

/-! # An elimination depth controlled by the varying north edges -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}
variable {T : Finset (Pair E)}

def live (c : Chart E) (S : Finset (Pair E)) :=
  univ.filter (fun v => ∃ b, c.L b = north (c.R v) ∧ changes S v b)
def holes (c : Chart E) (S : Finset (Pair E)) :=
  univ.filter (fun v => ∃ b, c.L b = north (c.R v) ∧ changes S v b ∧ ∃ d ∈ S, Empty d v b)

def depth (c : Chart E) (S : Finset (Pair E)) :=
  (live c S).card + (holes c S).card

omit [Fintype I] in
theorem change_mono (h : T ⊆ S) (t : changes T v b) : changes S v b := by
  obtain ⟨d,hd,e,he,n⟩ := t
  exact ⟨d,h hd,e,h he,n⟩

theorem live_mono (c : Chart E) (h : T ⊆ S) : live c T ⊆ live c S := by
  intro i hi
  obtain ⟨v,b,k,w⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨v,b,k,change_mono h w⟩

theorem holes_mono (c : Chart E) (h : T ⊆ S) : holes c T ⊆ holes c S := by
  intro i hi
  obtain ⟨v,b,k,w,d,hd,n⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨v,b,k,change_mono h w,d,h hd,n⟩

theorem depth_bound (c : Chart E) (S : Finset (Pair E)) : depth c S ≤ 2 * (live c S).card := by
  have h : holes c S ⊆ live c S := by
    intro i hi
    obtain ⟨v,b,k,w,_⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨v,b,k,w⟩
  rw [depth,two_mul]
  exact Nat.add_le_add_left (card_le_card h) _

theorem freeze (h : T ⊆ S) (p : c.L b = north (c.R v)) (k : changes S v b)
    {n : ℕ} (r : ∀ d ∈ T, combined d v b = n) : depth c T < depth c S := by
  have sub : live c T ⊂ live c S := by
    refine ⟨live_mono c h,fun g => ?_⟩
    have w : v ∈ live c S := mem_filter.mpr ⟨mem_univ _,b,p,k⟩
    obtain ⟨j,l,t⟩ := (mem_filter.mp (g w)).2
    rw [c.li (l.trans p.symm)] at t
    obtain ⟨d,hd,e,he,n⟩ := t
    exact n ((r _ hd).trans (r _ he).symm)
  exact Nat.add_lt_add_of_lt_of_le (card_lt_card sub) (card_le_card (holes_mono c h))

theorem fill (h : T ⊆ S) (p : c.L b = north (c.R v)) (k : changes S v b)
    {d : Pair E} (hd : d ∈ S) (w : Empty d v b)
    (r : ∀ e ∈ T, ¬Empty e v b) : depth c T < depth c S := by
  have sub : holes c T ⊂ holes c S := by
    refine ⟨holes_mono c h,fun g => ?_⟩
    have m : v ∈ holes c S := mem_filter.mpr ⟨mem_univ _,b,p,k,d,hd,w⟩
    obtain ⟨j,l,_,e,he,e'⟩ := (mem_filter.mp (g m)).2
    rw [c.li (l.trans p.symm)] at e'
    exact r e he e'
  exact Nat.add_lt_add_of_le_of_lt (card_le_card (live_mono c h)) (card_lt_card sub)

assert_kernel_only depth_bound
assert_kernel_only freeze
assert_kernel_only fill
end
end TetraStereo.Clar.XYZ
