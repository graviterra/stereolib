import TetraStereo.Combinatorics.HexagonStripGrid

/-! # Nonintersection certificates for the two outer releases

For each pair of disjoint edges there is an integer linear functional
whose values at both endpoints of one edge are strictly below both
values for the other. The certificate uses only seven possible axes.
Strict inequalities persist under arbitrary convex interpolation.
-/

namespace TetraStereo.Combinatorics.HexagonStrip

namespace OuterCheck

def side (x : Bool) : Fin 3 := if x then 0 else 2

def start (i : Fin 7) (x : Bool) : Site 6 := (i,side x)

def stop (i : Fin 7) (x y : Bool) : Site 6 :=
  if h : y = true ∧ i.val+1 < 7 then (⟨i.val+1,h.2⟩,side x) else (i,1)

/-- Orient the two kinds of bonds of the strip canonically. -/
theorem canonical {a b : Site 6} (h : Bond a b) :
    ∃ (i : Fin 7) (x y : Bool),
      (a = start i x ∧ b = stop i x y) ∨ (b = start i x ∧ a = stop i x y) := by
  induction h with
  | ax i => exact ⟨i, true, false, Or.inl ⟨rfl, by simp [stop]⟩⟩
  | bx i => exact ⟨i, false, false, Or.inl ⟨rfl, by simp [stop]⟩⟩
  | aa i j hij =>
    refine ⟨i, true, true, Or.inl ⟨rfl, ?_⟩⟩
    rw [stop, dif_pos (by exact ⟨rfl,by omega⟩)]
    exact Prod.ext (Fin.ext hij.symm) rfl
  | bb i j hij =>
    refine ⟨i, false, true, Or.inl ⟨rfl, ?_⟩⟩
    rw [stop, dif_pos (by exact ⟨rfl,by omega⟩)]
    exact Prod.ext (Fin.ext hij.symm) rfl
  | rev _ ih =>
    obtain ⟨i,x,y,g⟩ := ih
    exact ⟨i,x,y,g.symm⟩

def axis (k : Fin 7) : Grid :=
  match k.val with
  | 0 => (1,0,-1)
  | 1 => (0,1,0)
  | 2 => (1,0,1)
  | 3 => (1,1,0)
  | 4 => (1,-1,1)
  | 5 => (2,-1,-2)
  | _ => (2,-2,-1)

def proj (w p : Grid) := w.1*p.1 + w.2.1*p.2.1 + w.2.2*p.2.2

def below (w a b c d : Grid) : Prop :=
  max (proj w a) (proj w b) < min (proj w c) (proj w d)

instance (w a b c d : Grid) : Decidable (below w a b c d) := by
  unfold below
  infer_instance

def checkEdge (r : ℕ) (a b c d : Site 6) : Prop :=
  a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ∃ k : Fin 7, below (axis k) (outer r a) (outer r b) (outer r c) (outer r d) ∨
                 below (axis k) (outer r c) (outer r d) (outer r a) (outer r b)

instance (r : ℕ) (a b c d : Site 6) : Decidable (checkEdge r a b c d) := by
  unfold checkEdge
  infer_instance

def checks (r : ℕ) : Prop :=
  ∀ (i j : Fin 7) (x y z u : Bool),
    checkEdge r (start i x) (stop i x y) (start j z) (stop j z u)

instance (r : ℕ) : Decidable (checks r) := by
  unfold checks
  infer_instance

set_option maxHeartbeats 2000000 in
theorem checks0 : checks 0 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checks4 : checks 4 := by decide +kernel

theorem distinct (r : ℕ) (hr : r = 0 ∨ r = 4) :
    ∀ (i j : Fin 7) (x y : Fin 3), outer r (i,x) = outer r (j,y) → i = j ∧ x = y := by
  rcases hr with rfl|rfl <;> decide +kernel

private theorem injective_lift : Function.Injective liftGrid := by
  intro p q h
  have he : ∀ x y : ℤ, sc * x = sc * y → x = y := by
    intro x y hxy
    exact_mod_cast (mul_left_cancel₀ sc_pos.ne' hxy)
  exact Prod.ext (he _ _ (congrArg (fun v : V => v 0) h))
    (Prod.ext (he _ _ (congrArg (fun v : V => v 1) h))
              (he _ _ (congrArg (fun v : V => v 2) h)))

theorem injective_sites (r : ℕ) (hr : r = 0 ∨ r = 4) :
    Function.Injective (site (L:=6) (outerA r) (outerX r) (outerB r)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  rw [site_outer, site_outer] at h
  have z := distinct r hr i j x y (injective_lift h)
  exact Prod.ext z.1 z.2

private noncomputable def project (w : Grid) (p : V) : ℝ :=
  w.1 * p 0 + w.2.1 * p 1 + w.2.2 * p 2

private theorem linear (w a b : Grid) (s : ℝ) :
    project w ((1-s) • liftGrid a + s • liftGrid b) =
      sc * ((1-s) * proj w a + s * proj w b) := by
  change w.1 * ((1-s) * (sc*a.1) + s * (sc*b.1)) +
    w.2.1 * ((1-s) * (sc*a.2.1) + s * (sc*b.2.1)) +
    w.2.2 * ((1-s) * (sc*a.2.2) + s * (sc*b.2.2)) = _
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
    (1-s) • liftGrid a + s • liftGrid b ≠ (1-t) • liftGrid c + t • liftGrid d := by
  intro he
  have hf := congrArg (project w) he
  rw [linear, linear] at hf
  exact (mul_lt_mul_of_pos_left (ordered h hs ht) sc_pos).ne hf

private theorem test_ok {r : ℕ} {a b c d : Site 6} {s t : ℝ}
    (h : checkEdge r a b c d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    pos (outerA r) (outerX r) (outerB r) a b s ≠
    pos (outerA r) (outerX r) (outerB r) c d t := by
  unfold pos
  rw [site_outer, site_outer, site_outer, site_outer]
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

theorem disjoint {r : ℕ} {a b c d : Site 6} {s t : ℝ}
    (h : checks r) (hab : Bond a b) (hcd : Bond c d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    pos (outerA r) (outerX r) (outerB r) a b s ≠
    pos (outerA r) (outerX r) (outerB r) c d t := by
  obtain ⟨i,x,y,e⟩ := canonical hab
  obtain ⟨j,z,u,f⟩ := canonical hcd
  specialize h i j x y z u
  rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact test_ok h hac had hbc hbd hs ht
  · rw [reverse_pos _ _ _ (start j z)]
    exact test_ok h had hac hbd hbc hs (flip ht)
  · rw [reverse_pos _ _ _ (start i x)]
    exact test_ok h hbc hbd hac had (flip hs) ht
  · rw [reverse_pos _ _ _ (start i x), reverse_pos _ _ _ (start j z)]
    exact test_ok h hbd hbc had hac (flip hs) (flip ht)

/-- Endpoint inequality suffices here, even for short nonbonded distances. -/
theorem common {a b d : V} {s t : ℝ}
    (hab : ‖a-b‖^2 = 1) (had : ‖a-d‖^2 = 1)
    (hbd : b ≠ d)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : (1-s) • a + s • b = (1-t) • a + t • d) :
    s = 0 ∧ t = 0 := by
  have hr : s • (a-b) = t • (a-d) := by
    calc
      s • (a-b) = a - ((1-s) • a + s • b) := by module
      _ = a - ((1-t) • a + t • d) := by rw [h]
      _ = t • (a-d) := by module
  have hn := congrArg (fun v : V => ‖v‖^2) hr
  dsimp only at hn
  rw [norm_smul, norm_smul, mul_pow, mul_pow, hab, had,
    Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1, mul_one, mul_one] at hn
  have he : s = t := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hn with he | he
    · exact he
    · linarith only [he, hs.1, ht.1]
  rw [he] at hr ⊢
  have h0 : t • (b-d) = 0 := by
    rw [show b-d = (a-d) - (a-b) by module, smul_sub, hr, sub_self]
  have hz := (smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hbd)
  exact ⟨hz,hz⟩

end OuterCheck

theorem outer_embedding (r : ℕ) (hr : r = 0 ∨ r = 4)
    (h : Ideal 6 (outerA r) (outerX r) (outerB r)) :
    Embedded 6 (outerA r) (outerX r) (outerB r) := by
  have inj := OuterCheck.injective_sites r hr
  have hc : OuterCheck.checks r := by
    rcases hr with rfl|rfl
    · exact OuterCheck.checks0
    · exact OuterCheck.checks4
  refine ⟨inj, OuterCheck.disjoint hc, ?_⟩
  intro a b d s t hab had hbd hs ht he
  exact OuterCheck.common (h.length hab) (h.length had) (inj.ne hbd) hs ht he

assert_kernel_only outer_embedding

end TetraStereo.Combinatorics.HexagonStrip
