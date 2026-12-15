import TetraStereo.Combinatorics.UniversalContactSampling

/-!
# Rightmost admissible parameter for one contact

The test inspects either relative orientation at the upper endpoint
and at the two contact events. It need only be correct inside the
parameter band, since the guards mask out-of-band results. The lower
endpoint is the default. If a feasible parameter exists, the default
can win only when it is itself feasible. This costs three calls to the
test and 45 further steps on the eager rational RAM.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open Set HexagonCage.Runtime

private def largerM (x y : Meter ℚ) : Meter ℚ :=
  x.next fun u => y.next fun v =>
    (unitOp (decide (u ≤ v))).localOp fun ok => if ok then v else u

private theorem largerM_out (x y : Meter ℚ) : (largerM x y).out = max x.out y.out := by
  simp [largerM,Meter.next,Meter.localOp,unitOp,max_def]

private def maskedM (l H a b D : ℚ) (test : ℚ → Meter Bool) : Meter ℚ :=
  (eventM a b D).next fun x =>
    let inside := (unitOp (decide (l ≤ x))).and (unitOp (decide (x ≤ H)))
    let accept := ((unitOp (decide (0 < D))).and inside).and (test x)
    accept.localOp fun ok => if ok then x else l

private theorem maskedM_out (l H a b D : ℚ) (test : ℚ → Meter Bool) :
    (maskedM l H a b D test).out =
      let x := (eventM a b D).out
      if (0 < D ∧ x ∈ Icc l H) ∧ (test x).out = true then x else l := by
  simp only [maskedM,Meter.next,Meter.and,Meter.both,Meter.localOp,unitOp,
    Bool.and_eq_true,decide_eq_true_eq,mem_Icc]

def limitM (l H a b lo hi : ℚ) (test : ℚ → Meter Bool) : Meter ℚ :=
  largerM ((test H).localOp fun ok => if ok then H else l)
    (largerM (maskedM l H a b lo test) (maskedM l H a b hi test))

variable (l H a b lo hi : ℚ) (test : ℚ → Meter Bool)

theorem limitM_steps {t : ℕ} (ht : ∀ x, (test x).steps = t) :
    (limitM l H a b lo hi test).steps = 3*t+45 := by
  simp only [limitM,largerM,maskedM,Meter.next,Meter.localOp,Meter.and,Meter.both,
    unitOp,eventM_steps,ht]
  omega

private def Result (l H : ℚ) (test : ℚ → Meter Bool) (x : ℚ) : Prop :=
  x ∈ Icc l H ∧ (x = l ∨ (test x).out = true)

private theorem result_max {x y : ℚ} (hx : Result l H test x) (hy : Result l H test y) :
    Result l H test (max x y) := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  rwa [max_eq_left h]

theorem limitM_result (band : l ≤ H) :
    (limitM l H a b lo hi test).out ∈ Icc l H ∧
      ((limitM l H a b lo hi test).out = l ∨
        (test (limitM l H a b lo hi test).out).out = true) := by
  have default : Result l H test l := ⟨left_mem_Icc.mpr band,Or.inl rfl⟩
  have masked (D : ℚ) : Result l H test (maskedM l H a b D test).out := by
    rw [maskedM_out]
    dsimp only
    split
    · rename_i h
      exact ⟨h.1.2,Or.inr h.2⟩
    exact default
  change Result l H test _
  rw [limitM,largerM_out,largerM_out]
  refine result_max l H test ?_ (result_max l H test (masked _) (masked _))
  simp only [Meter.localOp]
  split
  · rename_i h
    exact ⟨right_mem_Icc.mpr band,Or.inr h⟩
  exact default

theorem limitM_mem (band : l ≤ H) : (limitM l H a b lo hi test).out ∈ Icc l H :=
  (limitM_result l H a b lo hi test band).1

private theorem masked_hit {x D : ℚ} (pos : (0:ℝ) < D) (eq : (x:ℝ) = event a b D)
    (hx : x ∈ Icc l H) (ok : (test x).out = true) :
    x ≤ (maskedM l H a b D test).out := by
  have same : (eventM a b D).out = x :=
    Rat.cast_injective ((eventM_real a b D).trans eq.symm)
  have p : 0 < D := by exact_mod_cast pos
  simp only [maskedM_out,same,p,hx,ok,true_and,↓reduceIte,le_refl]

private theorem accepted_candidate {x : ℚ}
    (band : l ≤ H) (hx : x ∈ Icc l H) (ok : (test x).out = true)
    (candidate : Candidate l H (fun _ : Unit => a) (fun _ => b) (fun _ => lo) (fun _ => hi) x) :
    x ≤ (limitM l H a b lo hi test).out := by
  rcases candidate with e|e|⟨_,D,h,pos,eq⟩
  · have same : x = l := by exact_mod_cast e
    rw [same]
    exact (limitM_mem l H a b lo hi test band).1
  · have same : x = H := by exact_mod_cast e
    subst x
    rw [limitM,largerM_out]
    apply le_max_of_le_left
    simp [Meter.localOp,ok]
  rw [limitM,largerM_out,largerM_out]
  apply le_max_of_le_right
  rcases h with rfl|rfl
  · exact le_max_of_le_left (masked_hit l H a b test pos eq hx ok)
  exact le_max_of_le_right (masked_hit l H a b test pos eq hx ok)

variable {l H a b lo hi test} {d : Bool → ℝ → ℝ}
variable (band : l ≤ H) (ht : (H:ℝ) < 4) (ha : (0:ℝ) < a) (hb : (0:ℝ) < b)
    (cap : (H:ℝ) ≤ 4-a) (cont : ∀ pos, Continuous (d pos))
    (nn : ∀ pos, ∀ s ∈ Icc (l:ℝ) H, 0 ≤ d pos s)
    (circle : ∀ pos, ∀ s ∈ Icc (l:ℝ) H,
      (4-s)*(4*(a:ℝ)*b-((a:ℝ)+b-d pos s)^2) = 4*(a:ℝ)*b*d pos s)
    (oracle : ∀ x ∈ Icc l H, (test x).out = true ↔ ∃ pos, d pos x ∈ Icc (lo:ℝ) hi)

include band ht ha hb cap cont nn circle oracle

theorem limitM_hit {s : ℝ} (hs : s ∈ Icc (l:ℝ) H) {pos : Bool}
    (ok : d pos s ∈ Icc (lo:ℝ) hi) :
    s ≤ ((limitM l H a b lo hi test).out : ℝ) ∧
      (test (limitM l H a b lo hi test).out).out = true := by
  obtain ⟨r,hr,candidate,good,best⟩ :=
    event_greatest (E := Unit) (l := l) (H := H) (a := fun _ => a) (b := fun _ => b)
      (lo := fun _ => lo) (hi := fun _ => hi) (d := fun _ => d pos)
      ht (fun _ => ha) (fun _ => hb) (fun _ => cap) (fun _ => cont pos)
      (fun _ => nn pos) (fun _ => circle pos) ⟨s,hs,fun _ => ok⟩
  obtain ⟨x,rfl⟩ := candidate_rat (l := l) (H := H)
    (a := fun _ : Unit => a) (b := fun _ => b) (lo := fun _ => lo) (hi := fun _ => hi)
    candidate
  have mem : x ∈ Icc l H := ⟨by exact_mod_cast hr.1,by exact_mod_cast hr.2⟩
  have hit := (oracle x mem).mpr ⟨pos,good ()⟩
  have le := accepted_candidate l H a b lo hi test band mem hit candidate
  refine ⟨(best s hs (fun _ => ok)).trans (by exact_mod_cast le),?_⟩
  rcases (limitM_result l H a b lo hi test band).2 with e|yes
  · rw [le.antisymm (e.trans_le mem.1)] at hit
    exact hit
  exact yes

theorem limitM_spec {s : ℝ} (hs : s ∈ Icc (l:ℝ) H) {pos : Bool}
    (ok : d pos s ∈ Icc (lo:ℝ) hi) :
    s ≤ ((limitM l H a b lo hi test).out : ℝ) ∧
      ∃ bit, d bit (limitM l H a b lo hi test).out ∈ Icc (lo:ℝ) hi := by
  obtain ⟨le,hit⟩ := limitM_hit band ht ha hb cap cont nn circle oracle hs ok
  exact ⟨le,(oracle _ (limitM_mem l H a b lo hi test band)).mp hit⟩

assert_kernel_only limitM_steps
assert_kernel_only limitM_result
assert_kernel_only limitM_mem
assert_kernel_only limitM_hit
assert_kernel_only limitM_spec

end TetraStereo.Combinatorics.Universal.Flip.Fan
