import TetraStereo.Combinatorics.UniversalRingNetworkQuinolThreshold

/-!
# A single hydroxyl can break the ambiguity in any neighbourhood

At any placement satisfying the prescribed internal coordinates, choose
either hydroxyl and move its hydrogen alone. Interpolate squared coordinates
and take signed roots so that even the planar and vertical cases are covered.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set Recover Flex Role UniversalStereo.Path
noncomputable section

private def shift (u d t : ℝ) := if u < 0 then -√(u^2 + t*d) else √(u^2 + t*d)

private theorem shift_cont (u d : ℝ) : Continuous (shift u d) := by
  unfold shift
  split <;> fun_prop

private theorem shift_zero (u d : ℝ) : shift u d 0 = u := by
  simp only [shift,zero_mul,add_zero,Real.sqrt_sq_eq_abs]
  split
  · rename_i h
    rw [abs_of_neg h,neg_neg]
  rename_i h
  rw [abs_of_nonneg (le_of_not_gt h)]

private theorem shift_sq {u d : ℝ} (h : 0 ≤ d ∨ 0 < u^2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (shift u d t)^2 = u^2 + t*d := by
  have ok : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 ≤ u^2 + t*d := by
    rcases h with v|v
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt ht) v)
    have lim : Tendsto (fun t : ℝ => u^2 + t*d) (𝓝[>] 0) (𝓝 (u^2)) := by
      simpa using ((show Continuous (fun t : ℝ => u^2 + t*d) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    exact lim.eventually (le_mem_nhds v)
  filter_upwards [ok] with t ht
  simp only [shift]
  split <;> simp [Real.sq_sqrt ht]

private def vary (s : Bool) (u : Arm) (d t : ℝ) : Arm :=
  fun i => if i = s then shift (u i) d t else u i

private theorem vary_zero (s : Bool) (u : Arm) (d : ℝ) : vary s u d 0 = u := by
  funext i
  simp [vary,shift_zero]

private theorem vary_cont (s : Bool) (y z : Arm) (d : ℝ) :
    Continuous (fun t => pose (vary s y (-d) t) (vary s z d t)) := by
  apply continuous_pi
  intro i
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro l
  by_cases e : i.1 = s <;> by_cases h : i.2 = tail <;> fin_cases l <;>
    simp [offset,vary,h,e,Matrix.cons_val_two]
  all_goals
    first
    | exact continuous_const
    | exact shift_cont _ _
    | exact continuous_const.add (shift_cont _ _)

private theorem vary_breaks {y z : Arm} (c : Circle y z) (s : Bool) :
    ∃ d : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      Circle (vary s y (-d) t) (vary s z d t) ∧
      (vary s z d t false)^2 ≠ (vary s z d t true)^2 ∧
      (vary s z d t s)^2 ≠ (z s)^2 := by
  obtain ⟨d,nd,p,r⟩ : ∃ d : ℝ, d ≠ 0 ∧ (0 ≤ -d ∨ 0 < (y s)^2) ∧
      (0 ≤ d ∨ 0 < (z s)^2) := by
    by_cases v : 0 < (y s)^2
    · exact ⟨1,one_ne_zero,.inr v,.inl zero_le_one⟩
    exact ⟨-1,by norm_num,.inl (by norm_num),.inr (by linarith only [c s,v])⟩
  have move : ∀ᶠ t in 𝓝[>] (0:ℝ), (z s)^2 + t*d ≠ (z s)^2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun q => mul_ne_zero (ne_of_gt ht) nd (by linarith only [q])
  have splitZ : ∀ᶠ t in 𝓝[>] (0:ℝ), (z s)^2 + t*d ≠ (z (!s))^2 := by
    by_cases e : (z s)^2 = (z (!s))^2
    · rw [← e]
      exact move
    have cont : Continuous (fun t : ℝ => (z s)^2 + t*d) := by fun_prop
    exact (cont.continuousAt (x := 0) |>.eventually_ne (by simpa using e :
      (z s)^2 + 0*d ≠ (z (!s))^2)).filter_mono nhdsWithin_le_nhds
  refine ⟨d,?_⟩
  filter_upwards [shift_sq p,shift_sq r,move,splitZ] with t hp hr m b
  refine ⟨?_,?_,by simpa [vary,hr] using m⟩
  · intro i
    by_cases e : i = s
    · subst i
      simp only [vary,if_true,hp,hr]
      linarith only [c s]
    simpa [vary,e] using c i
  cases s
  · simpa [vary,hr] using b
  simpa [vary,hr] using Ne.symm b

/-- Choose either hydroxyl. Every neighbourhood of every admissible
placement contains a new shape reached by moving just that H, retaining
all lengths and angles, for which even separate readings suffice. -/
theorem tilt {p : Site → V} (h : InternalCoordinates p) (s : Bool) :
    ∃ᶠ q in 𝓝 p, InternalCoordinates q ∧ (∀ i, i ≠ (s,tail) → q i = p i) ∧
      q (s,tail) ≠ p (s,tail) ∧ OrdinaryIdentifies Bond refPose (shape (table q)) := by
  obtain ⟨F,f⟩ := frame_motion (internal_iff.mp h)
  obtain ⟨y,z,c,e⟩ := registered_iff.mp f
  obtain ⟨d,good⟩ := vary_breaks c s
  let u (t : ℝ) := pose (vary s y (-d) t) (vary s z d t)
  let q (t : ℝ) := F.symm ∘ u t
  have init : F.symm ∘ pose y z = p := by
    rw [← e]
    funext i
    simp
  have cont : Continuous q := by
    apply continuous_pi
    intro i
    exact F.symm.continuous.comp ((continuous_apply i).comp (vary_cont s y z d))
  have lim : Tendsto q (𝓝[>] (0:ℝ)) (𝓝 p) := by
    have atZero : q 0 = p := by simp only [q,u,vary_zero,init]
    simpa only [atZero] using (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply lim.frequently
  apply Eventually.frequently
  filter_upwards [good] with t ht
  have distEq : table (q t) = table (u t) := by
    funext ij
    simp only [q,table,Function.comp_apply,← dist_eq_norm,F.symm.dist_eq]
  refine ⟨(chemistry_iff).mpr ⟨_,_,ht.1,distEq⟩,?_,?_,?_⟩
  · intro i ne
    rw [← init]
    have other : i.2 = tail → i.1 ≠ s := fun a b => ne (Prod.ext b a)
    by_cases b : i.2 = tail
    · simp [q,u,pose,offset,vary,b,other b]
    simp [q,u,pose,offset,b]
  · rw [← init]
    intro eq
    have k := F.symm.injective eq
    have r := congrArg (fun x : V => (x 2)^2) k
    apply ht.2.2
    simpa [u,pose,offset,Matrix.cons_val_two] using r
  rw [distEq]
  exact (one_shape ht.1).1.mpr ht.2.1

assert_kernel_only tilt
end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
