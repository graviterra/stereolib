import TetraStereo.Combinatorics.HexagonOrbitGrid

/-!
# Positive certificates in three dimensions

Each disjoint pair of bonds of each accepted word projects onto two
strictly separated intervals along at least one of seven integer axes.
The signs of the endpoint inequalities persist all along both edges.
This permits short nonbonded distances and arbitrarily skew edges.
-/

namespace TetraStereo.Combinatorics.HexagonOrbit.Verify

open TetraStereo.Combinatorics.HexagonStrip
open TetraStereo.Combinatorics.HexagonStrip.OuterCheck
open TetraStereo.Combinatorics.HexagonEnumeration

def direction (k : Fin 7) : Grid :=
  match k.val with
  | 0 => (0,1,1)
  | 1 => (1,-1,1)
  | 2 => (1,1,-1)
  | 3 => (1,-1,0)
  | 4 => (1,0,-1)
  | 5 => (2,0,1)
  | _ => (2,1,0)

def checkEdge (r : ℕ) (a b c d : Site 6) : Prop :=
  a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ∃ k : Fin 7, below (direction k) (grid r a) (grid r b) (grid r c) (grid r d) ∨
                 below (direction k) (grid r c) (grid r d) (grid r a) (grid r b)

instance (r : ℕ) (a b c d : Site 6) : Decidable (checkEdge r a b c d) := by
  unfold checkEdge
  infer_instance

def checks (r : ℕ) : Prop :=
  ∀ (i j : Fin 7), i.val ≤ j.val → ∀ (x y z u : Bool),
    checkEdge r (start i x) (stop i x y) (start j z) (stop j z u)

instance (r : ℕ) : Decidable (checks r) := by
  unfold checks
  infer_instance

private theorem sorted {m : ℕ} (h : checks m) (i j : Fin 7) (x y z u : Bool) :
    checkEdge m (start i x) (stop i x y) (start j z) (stop j z u) := by
  rcases le_total i.val j.val with hij|hji
  · exact h i j hij x y z u
  intro hac had hbc hbd
  obtain ⟨k,hk⟩ := h j i hji z u x y (Ne.symm hac) (Ne.symm hbc) (Ne.symm had) (Ne.symm hbd)
  exact ⟨k,hk.symm⟩

set_option maxHeartbeats 20000000 in
private theorem distinct : ∀ r : Fin 128, valid r = true →
    ∀ (i j : Fin 7) (x y : Fin 3), grid r (i,x) = grid r (j,y) → i = j ∧ x = y := by
  decide +kernel

private theorem injective_lift : Function.Injective lift := by
  intro p q h
  have he : ∀ x y : ℤ, scale * x = scale * y → x = y := by
    intro x y hxy
    exact_mod_cast (mul_left_cancel₀ scale_pos.ne' hxy)
  exact Prod.ext (he _ _ (congrArg (fun v : V => v 0) h))
    (Prod.ext (he _ _ (congrArg (fun v : V => v 1) h))
              (he _ _ (congrArg (fun v : V => v 2) h)))

theorem injective_sites (r : Fin 128) (hr : valid r = true) :
    Function.Injective (site (L:=6) (sample r).A (sample r).X (sample r).B) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  rw [sample_site, sample_site] at h
  have z := distinct r hr i j x y (injective_lift h)
  exact Prod.ext z.1 z.2

private noncomputable def project (w : Grid) (p : V) : ℝ :=
  w.1 * p 0 + w.2.1 * p 1 + w.2.2 * p 2

private theorem linear (w a b : Grid) (s : ℝ) :
    project w ((1-s) • lift a + s • lift b) =
      scale * ((1-s) * proj w a + s * proj w b) := by
  change w.1 * ((1-s) * (scale*a.1) + s * (scale*b.1)) +
    w.2.1 * ((1-s) * (scale*a.2.1) + s * (scale*b.2.1)) +
    w.2.2 * ((1-s) * (scale*a.2.2) + s * (scale*b.2.2)) = _
  unfold proj
  push_cast
  ring

private theorem ordered {a b c d : ℤ} {s t : ℝ}
    (hb : max a b < min c d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-s)*a+s*b < (1-t)*c+t*d := by
  have ha : (a:ℝ) ≤ ((max a b : ℤ):ℝ) := by exact_mod_cast le_max_left a b
  have hbb : (b:ℝ) ≤ ((max a b : ℤ):ℝ) := by exact_mod_cast le_max_right a b
  have hc : ((min c d : ℤ):ℝ) ≤ (c:ℝ) := by exact_mod_cast min_le_left c d
  have hd : ((min c d : ℤ):ℝ) ≤ (d:ℝ) := by exact_mod_cast min_le_right c d
  have hm : ((max a b : ℤ):ℝ) < ((min c d : ℤ):ℝ) := by exact_mod_cast hb
  linarith only [hm, mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hbb hs.1, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hd ht.1]

private theorem apart {w a b c d : Grid} {s t : ℝ}
    (h : below w a b c d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-s) • lift a + s • lift b ≠ (1-t) • lift c + t • lift d := by
  intro he
  have hf := congrArg (project w) he
  rw [linear, linear] at hf
  exact (mul_lt_mul_of_pos_left (ordered h hs ht) scale_pos).ne hf

private theorem test_ok {r : Fin 128} {a b c d : Site 6} {s t : ℝ}
    (h : checkEdge r a b c d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    pos (sample r).A (sample r).X (sample r).B a b s ≠
    pos (sample r).A (sample r).X (sample r).B c d t := by
  unfold pos
  rw [sample_site, sample_site, sample_site, sample_site]
  obtain ⟨_,h0|h0⟩ := h hac had hbc hbd
  · exact apart h0 hs ht
  · exact (apart h0 ht hs).symm

private theorem reverse_pos (A X B : ℕ → V) (a b : Site 6) (s : ℝ) :
    pos A X B b a s = pos A X B a b (1-s) := by
  unfold pos
  module

private theorem flip {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    1-s ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩

theorem disjoint {r : Fin 128} {a b c d : Site 6} {s t : ℝ}
    (h : checks r) (hab : Bond a b) (hcd : Bond c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    pos (sample r).A (sample r).X (sample r).B a b s ≠
    pos (sample r).A (sample r).X (sample r).B c d t := by
  obtain ⟨i,x,y,e⟩ := canonical hab
  obtain ⟨j,z,u,f⟩ := canonical hcd
  have h := sorted h i j x y z u
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact test_ok (r:=r) h hac had hbc hbd hs ht
  · rw [reverse_pos _ _ _ (start j z)]
    exact test_ok (r:=r) h had hac hbd hbc hs (flip ht)
  · rw [reverse_pos _ _ _ (start i x)]
    exact test_ok (r:=r) h hbc hbd hac had (flip hs) ht
  · rw [reverse_pos _ _ _ (start i x), reverse_pos _ _ _ (start j z)]
    exact test_ok (r:=r) h hbd hbc had hac (flip hs) (flip ht)

theorem fit_of_checks (r : Fin 128) (hr : valid r = true) (hc : checks r) : (sample r).fits := by
  have inj := injective_sites r hr
  have h := (sample r).ideal
  refine ⟨inj, disjoint (r:=r) hc, ?_⟩
  intro a b d s t hab had hbd hs ht he
  exact common (h.length hab) (h.length had) (inj.ne hbd) hs ht he

assert_kernel_only fit_of_checks

end TetraStereo.Combinatorics.HexagonOrbit.Verify
