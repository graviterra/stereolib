import TetraStereo.Combinatorics.UniversalAtlasLocal

/-!
# The exact sign relation on a fixed realized table

Tag each entry with a Boolean reversal flag. For an absolute hand this
reverses the requested sense. Other constraints are unchanged. The
same entry can occur more than once, with independent flags.

For every local test size, the permissible flags are precisely those
agreeing on pairs of hands seen by one test. In the global problem the
hand flags all agree. The reference realization is essential. No metric
completion problem is being solved by these Boolean equivalences.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip

variable {I : Type} {D : I → I → ℝ} {n : ℕ}

def flipHand : Constraint I → Constraint I
  | .hand a i j k .positive => .hand a i j k .negative
  | .hand a i j k .negative => .hand a i j k .positive
  | c => c

def reassigned (t : Constraint I × Bool) : Constraint I :=
  if t.2 then flipHand t.1 else t.1

theorem flip_metric {c : Constraint I} (m : IsMetric c) : flipHand c = c := by
  cases c <;> first | rfl | exact False.elim m

theorem flip_holds (c : Constraint I) (p : I → V) : (flipHand c).Holds p ↔ c.Holds (-p) := by
  by_cases m : IsMetric c
  · rw [flip_metric m,metric_neg m]
  cases c with
  | hand a i j k s =>
    change _ ↔ s.accepts (volumeAt a (-p) i j k)
    rw [volume_neg]
    cases s <;> simp [flipHand,Constraint.Holds,Sense.accepts,volumeAt]
  | _ => exact (m trivial).elim

theorem reassigned_support (t : Constraint I × Bool) : support (reassigned t) = support t.1 := by
  unfold reassigned
  split
  · cases t.1 <;> try rfl
    case hand s => cases s <;> rfl
  rfl

theorem reassigned_metric (t : Constraint I × Bool) :
    IsMetric (reassigned t) ↔ IsMetric t.1 := by
  unfold reassigned
  split
  · cases t.1 <;> try rfl
    case hand s => cases s <;> rfl
  rfl

theorem reassigned_iff {t : Constraint I × Bool} {p : I → V} (m : ¬ IsMetric t.1)
    (h : t.1.Holds p) : (reassigned t).Holds p ↔ t.2 = false := by
  have bad := exclusive m h
  unfold reassigned
  cases t.2 <;> simp [flip_holds,h,bad]

variable (ts : List (Constraint I × Bool))

def LocalBits (n : ℕ) :=
  ∀ t ∈ ts, ¬ IsMetric t.1 → ∀ u ∈ ts, ¬ IsMetric u.1 → Together n t.1 u.1 → t.2 = u.2

def GlobalBits :=
  ∀ t ∈ ts, ¬ IsMetric t.1 → ∀ u ∈ ts, ¬ IsMetric u.1 → t.2 = u.2

private theorem on_of_agree (g : Global D (ts.map Prod.fst)) (xs : List I)
    (same : ∀ t ∈ ts, ¬ IsMetric t.1 → support t.1 ⊆ xs →
      ∀ u ∈ ts, ¬ IsMetric u.1 → support u.1 ⊆ xs → t.2 = u.2) :
    ∃ p, (∀ i j, ‖p i-p j‖^2 = D i j) ∧ Function.Injective p ∧
      ∀ d ∈ ts.map reassigned, support d ⊆ xs → d.Holds p := by
  obtain ⟨p,dist,inj,ok⟩ := g
  have hit (t) (ht : t ∈ ts) : t.1.Holds p := ok _ (List.mem_map_of_mem ht)
  by_cases changed : ∃ t ∈ ts, ¬ IsMetric t.1 ∧ support t.1 ⊆ xs ∧ t.2 = true
  · obtain ⟨t,ht,m,sub,yes⟩ := changed
    refine ⟨-p,fun i j => (neg_distance p i j).trans (dist i j),
      fun _ _ e => inj (neg_injective e),?_⟩
    intro d hd used
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    rw [reassigned_support] at used
    by_cases met : IsMetric u.1
    · simpa [reassigned,flip_metric met,metric_neg met] using hit u hu
    have flag : u.2 = true := (same t ht m sub u hu met used).symm.trans yes
    simpa [reassigned,flag,flip_holds] using hit u hu
  refine ⟨p,dist,inj,?_⟩
  intro d hd used
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hd
  rw [reassigned_support] at used
  by_cases met : IsMetric t.1
  · simpa [reassigned,flip_metric met] using hit t ht
  have no : t.2 ≠ true := fun yes => changed ⟨t,ht,met,used,yes⟩
  simpa [reassigned,no] using hit t ht

theorem local_bits_iff (g : Global D (ts.map Prod.fst)) :
    AtMost D (ts.map reassigned) n ↔ LocalBits ts n := by
  constructor
  · intro h t ht m u hu r near
    obtain ⟨p,dist,_,ok⟩ := g
    have ht' := reassigned_iff (t := t) m (ok _ (List.mem_map_of_mem ht))
    have hu' := reassigned_iff (t := u) r (ok _ (List.mem_map_of_mem hu))
    have pair : Together n (reassigned t) (reassigned u) := by
      simpa only [Together,reassigned_support] using near
    have eq := h.agree dist _ (List.mem_map_of_mem ht) (mt (reassigned_metric t).mp m)
      _ (List.mem_map_of_mem hu) (mt (reassigned_metric u).mp r) pair
    rw [ht',hu'] at eq
    exact Bool.eq_iff_iff.mpr (by simpa only [Bool.not_eq_false] using not_congr eq)
  intro h xs size
  obtain ⟨p,eq,inj,ok⟩ := on_of_agree ts g xs (fun t ht a x u hu b y =>
    h t ht a u hu b ⟨xs,size,x,y⟩)
  exact ⟨p,fun i _ j _ => eq i j,inj.injOn,ok⟩

theorem global_bits_iff (g : Global D (ts.map Prod.fst)) :
    Global D (ts.map reassigned) ↔ GlobalBits ts := by
  constructor
  · intro h t ht a u hu b
    have loc : AtMost D (ts.map reassigned) 8 := fun xs _ => h.on xs
    apply (local_bits_iff ts g).mp loc t ht a u hu b
    refine ⟨support t.1 ++ support u.1,?_,fun _ x => List.mem_append_left _ x,
      fun _ y => List.mem_append_right _ y⟩
    rw [List.length_append]
    exact Nat.add_le_add (support_length _) (support_length _)
  intro h
  let xs := (ts.map reassigned).flatMap support
  obtain ⟨p,eq,inj,ok⟩ := on_of_agree ts g xs (fun t ht m _ u hu r _ => h t ht m u hu r)
  exact ⟨p,eq,inj,fun c hc => ok c hc fun i hi => List.mem_flatMap.mpr ⟨c,hc,hi⟩⟩

assert_kernel_only flip_holds
assert_kernel_only reassigned_support
assert_kernel_only reassigned_metric
assert_kernel_only local_bits_iff
assert_kernel_only global_bits_iff
end TetraStereo.Combinatorics.UniversalStereo.Atlas
