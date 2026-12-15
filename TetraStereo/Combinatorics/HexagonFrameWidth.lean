import TetraStereo.Combinatorics.HexagonFrameFind

/-!
# A common denominator and a linear coordinate bit bound

One write refines the grid by a factor of three. If all old components
are at most B in magnitude, each frame ray has components at most 6 B
and a new position has components at most 19 B. Use the simpler factor
20, including for the seed. This argument uses no geometry hypotheses
and applies to branches that will be rejected by the final screen.
-/

namespace TetraStereo.Combinatorics.HexagonCage
variable {I : Type}

private def ScalarBound (k : ℕ) (B x : ℚ) : Prop :=
  (∃ z : ℤ, x * 3^k = z) ∧ |x| ≤ B

private def GridBound (k : ℕ) (B : ℚ) (p : P) : Prop :=
  ScalarBound k B p.1 ∧ ScalarBound k B p.2.1 ∧ ScalarBound k B p.2.2

variable {k : ℕ} {B C x y : ℚ} {a b c X : P}

private theorem ScalarBound.add (h : ScalarBound k B x) (g : ScalarBound k C y) :
    ScalarBound k (B+C) (x+y) := by
  obtain ⟨⟨m,hm⟩,hx⟩ := h
  obtain ⟨⟨n,hn⟩,hy⟩ := g
  exact ⟨⟨m+n, by rw [add_mul,hm,hn,Int.cast_add]⟩,
    (abs_add_le _ _).trans (add_le_add hx hy)⟩

private theorem ScalarBound.neg (h : ScalarBound k B x) :
    ScalarBound k B (-x) := by
  obtain ⟨⟨m,hm⟩,hx⟩ := h
  exact ⟨⟨-m,by rw [neg_mul,hm,Int.cast_neg]⟩, by rwa [abs_neg]⟩

private theorem ScalarBound.next (h : ScalarBound k B x) :
    ScalarBound (k+1) B x := by
  obtain ⟨⟨m,hm⟩,hx⟩ := h
  exact ⟨⟨m*3,by rw [pow_succ,← mul_assoc,hm,Int.cast_mul,Int.cast_ofNat]⟩,hx⟩

private theorem ScalarBound.slope (h : ScalarBound k B x) :
    ScalarBound (k+1) (2*B) ((-5/3) * x) := by
  obtain ⟨⟨m,hm⟩,hx⟩ := h
  refine ⟨⟨-5*m,?_⟩,?_⟩
  · rw [pow_succ,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,← hm]
    ring
  · rw [abs_mul]
    norm_num
    linarith only [hx,abs_nonneg x]

private theorem GridBound.add (h : GridBound k B a) (g : GridBound k C b) :
    GridBound k (B+C) (a+b) :=
  ⟨h.1.add g.1,h.2.1.add g.2.1,h.2.2.add g.2.2⟩

private theorem GridBound.neg (h : GridBound k B a) :
    GridBound k B (-a) :=
  ⟨h.1.neg,h.2.1.neg,h.2.2.neg⟩

private theorem GridBound.sub (h : GridBound k B a) (g : GridBound k C b) :
    GridBound k (B+C) (a-b) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

private theorem GridBound.next (h : GridBound k B a) :
    GridBound (k+1) B a :=
  ⟨h.1.next,h.2.1.next,h.2.2.next⟩

private theorem GridBound.mono (h : GridBound k B a) (le : B ≤ C) :
    GridBound k C a :=
  ⟨⟨h.1.1,h.1.2.trans le⟩,⟨h.2.1.1,h.2.1.2.trans le⟩,⟨h.2.2.1,h.2.2.2.trans le⟩⟩

private theorem GridBound.slope (h : GridBound k B a) :
    GridBound (k+1) (2*B) ((-5/3:ℚ) • a) :=
  ⟨h.1.slope,h.2.1.slope,h.2.2.slope⟩

variable [DecidableEq I] {q : I → P}

private theorem write_grid (h : ∀ i, GridBound k B (q i)) (hx : GridBound k B X)
    (ha : GridBound k (6*B) a) (hb : GridBound k (6*B) b) (hc : GridBound k (6*B) c)
    (r : Ring I) (bit : Bool) (i : I) :
    GridBound (k+1) (20*B) (write q r X a b c bit i) := by
  have hpos := (abs_nonneg X.1).trans hx.1.2
  unfold write
  split
  · exact hx.next.mono (by linarith)
  split
  · exact (hx.add ha).next.mono (by linarith)
  split
  · exact (hx.add hb).next.mono (by linarith)
  split
  · exact (hx.add (ha.sub hc)).next.mono (by linarith)
  split
  · exact (hx.add (hb.sub hc)).next.mono (by linarith)
  split
  · unfold offset
    split
    · exact (hx.next.add hc.slope).mono (by linarith)
    · exact (hx.add ((ha.add hb).sub hc)).next.mono (by linarith)
  exact (h i).next.mono (by linarith)

private theorem advance_grid (h : ∀ i, GridBound k (20^k) (q i))
    (bits : Ring I → Bool) (l : Link I) (i : I) :
    GridBound (k+1) (20^(k+1)) (advance bits q l i) := by
  have ha := (h l.src.a).sub (h l.src.x)
  have hb := (h l.src.b).sub (h l.src.x)
  have hc := (h l.src.a).sub (h l.src.u)
  have hd := ((ha.add hb).add hc).neg
  have hpos : (0:ℚ) ≤ 20^k := by positivity
  unfold advance
  rw [pow_succ,mul_comm]
  apply write_grid h (h _) (ha.mono (by linarith))
  · split
    · exact hd.mono (by linarith)
    · exact hb.mono (by linarith)
  · split
    · exact hc.mono (by linarith)
    · exact hd.mono (by linarith)

private theorem fold_grid (h : ∀ i, GridBound k (20^k) (q i))
    (bits : Ring I → Bool) (ls : List (Link I)) (i : I) :
    GridBound (k+ls.length) (20^(k+ls.length)) (ls.foldl (advance bits) q i) := by
  induction ls generalizing k q with
  | nil => exact h i
  | cons l ls ih =>
    rw [List.length_cons,show k+(ls.length+1) = k+1+ls.length by omega,List.foldl_cons]
    exact ih (advance_grid h bits l)

private theorem seed_grid (r : Ring I) (bit : Bool) (i : I) :
    GridBound 1 (20^1) (write (fun _ => 0) r 0 qa qb qc bit i) := by
  have hz : ScalarBound 0 1 0 := ⟨⟨0,by norm_num⟩,by norm_num⟩
  have hp : ScalarBound 0 (6*1) 1 := ⟨⟨1,by norm_num⟩,by norm_num⟩
  have h0 : GridBound 0 1 0 := ⟨hz,hz,hz⟩
  have ha : GridBound 0 (6*1) qa := ⟨hp,hp,hp⟩
  have hb : GridBound 0 (6*1) qb := ⟨hp,hp.neg,hp.neg⟩
  have hc : GridBound 0 (6*1) qc := ⟨hp.neg,hp,hp.neg⟩
  rw [pow_one]
  simpa only [mul_one] using write_grid (fun _ => h0) h0 ha hb hc r bit i

/-- The denominator is intentionally not reduced. -/
def AtWidth (k : ℕ) (x : ℚ) : Prop :=
  ∃ z : ℤ, x = (z:ℚ)/3^k ∧ |z| ≤ (60:ℤ)^k

def Width (k : ℕ) (p : P) : Prop :=
  AtWidth k p.1 ∧ AtWidth k p.2.1 ∧ AtWidth k p.2.2

omit [DecidableEq I] in
private theorem ScalarBound.width (h : ScalarBound k (20^k) x) : AtWidth k x := by
  obtain ⟨⟨z,hz⟩,hx⟩ := h
  refine ⟨z,(eq_div_iff (by positivity)).mpr hz,?_⟩
  have hb : |(z:ℚ)| ≤ 60^k := calc
    |(z:ℚ)| = |x| * 3^k := by rw [← hz,abs_mul,abs_of_nonneg (by positivity : (0:ℚ) ≤ 3^k)]
    _ ≤ 20^k * 3^k := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = 60^k := by rw [← mul_pow]; norm_num
  exact_mod_cast hb

theorem place_width (t : Plan I) (bits : Ring I → Bool) (i : I) :
    Width (t.rest.length+2) (place t bits i) := by
  have h := fold_grid (seed_grid t.first.src (bits t.first.src)) bits t.links i
  rw [show 1+t.links.length = t.rest.length+2 by simp [Plan.links]; omega] at h
  exact ⟨h.1.width,h.2.1.width,h.2.2.width⟩

theorem findCover_width [Fintype I] {G : I → I → Prop} [DecidableRel G]
    {atoms : List I} {t : Plan I} (h : findCover G atoms = some t) :
    ∃ k ≤ Fintype.card I + 2, ∀ bits i, Width k (place t bits i) :=
  ⟨_,Nat.add_le_add_right (findCover_length h) 2,place_width t⟩

assert_kernel_only place_width
assert_kernel_only findCover_width

end TetraStereo.Combinatorics.HexagonCage
