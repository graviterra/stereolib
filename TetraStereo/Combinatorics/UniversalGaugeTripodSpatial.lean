import TetraStereo.Combinatorics.UniversalGaugeTripodClearance
import TetraStereo.Combinatorics.UniversalGaugeTripodLatticeSegments
import TetraStereo.Combinatorics.UniversalGaugeTripodSimple
import Mathlib.Data.List.Chain

/-!
# The spatial polygon bearing all named-arm sites

For positive n, the backbone has 28n+4 distinct carbons. All bonds have
squared length 3, angles at distinct neighbors have cosine −1/3 and
edges with disjoint endpoints are disjoint as closed segments. The n+1
methyl carbons attach to specified sites. Other hydrogens, nonzero
atomic radii, energetics and stability are outside these statements.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod.Ribbon
open HexagonStrip
noncomputable section

def Bond (x y : V) :=
  ∃ p u, Near p u ∧ ((x = A u ∧ y = B p) ∨ (x = B p ∧ y = A u))

variable {x y z w : V} {p q u : Index} {cs : List Cell} {i n : ℕ}

theorem Bond.sq (h : Bond x y) : ‖x-y‖^2 = 3 := by
  obtain ⟨p,u,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · rw [norm_sub_rev]
    exact h.sq
  exact h.sq

theorem Bond.symm (h : Bond x y) : Bond y x := by
  obtain ⟨p,u,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact ⟨_,_,h,.inr ⟨rfl,rfl⟩⟩
  exact ⟨_,_,h,.inl ⟨rfl,rfl⟩⟩

theorem Bond.bend (h : Bond x y) (k : Bond x z) (ne : y ≠ z) :
    Bend (.exactly (-1/3)) (y-x) (z-x) := by
  obtain ⟨p,u,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h <;>
    obtain ⟨q,v,k,⟨e,rfl⟩|⟨e,rfl⟩⟩ := k
  · obtain rfl := A_injective e
    exact h.bendA k (fun eq => ne (congrArg B eq))
  · exact (A_ne_B _ _ e).elim
  · exact (A_ne_B _ _ e.symm).elim
  obtain rfl := B_injective e
  exact h.bendB k (fun eq => ne (congrArg A eq))

private theorem reverse_left (h : Separated x y z w) : Separated y x z w := by
  intro s t hs ht eq
  apply h (1-s) t ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩ ht
  rw [← eq,sub_smul,one_smul,← neg_sub x y,smul_neg]
  abel

private theorem reverse_right (h : Separated x y z w) : Separated x y w z := by
  intro s t hs ht eq
  apply h s (1-t) hs ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  rw [eq,sub_smul,one_smul,← neg_sub z w,smul_neg]
  abel

theorem Bond.disjoint (h : Bond x y) (k : Bond z w)
    (xz : x ≠ z) (xw : x ≠ w) (yz : y ≠ z) (yw : y ≠ w) : Separated x y z w := by
  obtain ⟨p,u,h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h <;>
    obtain ⟨q,v,k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := k
  · exact h.separated k (mt (congrArg B) yw) (mt (congrArg A) xz)
  · exact reverse_right (h.separated k (mt (congrArg B) yz) (mt (congrArg A) xw))
  · exact reverse_left (h.separated k (mt (congrArg B) xw) (mt (congrArg A) yz))
  exact reverse_left (reverse_right (h.separated k (mt (congrArg B) xz) (mt (congrArg A) yw)))

def spatial (cs : List Cell) := cs.flatMap fun c => [B c.1,A c.2]

theorem Trace.spatial (h : Trace p q cs) :
    (Ribbon.spatial cs ++ [B q]).head? = some (B p) ∧
    (Ribbon.spatial cs ++ [B q]).IsChain Bond := by
  induction h with
  | nil => exact ⟨rfl,.singleton _⟩
  | @step p b u r cs l k _ ih =>
    change (B p :: A u :: (Ribbon.spatial cs ++ [B r])).head? = _ ∧
      (B p :: A u :: (Ribbon.spatial cs ++ [B r])).IsChain Bond
    refine ⟨rfl,(ih.2.cons ?_).cons_cons ⟨_,_,l,.inr ⟨rfl,rfl⟩⟩⟩
    intro a ha
    rw [ih.1,Option.mem_some_iff] at ha
    exact ⟨_,_,k,.inl ⟨rfl,ha.symm⟩⟩

theorem mem_B : B p ∈ spatial cs ↔ p ∈ cs.map Prod.fst := by
  simp only [spatial,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨c,h,e|e⟩
    · exact ⟨c,h,B_injective e.symm⟩
    exact (A_ne_B _ _ e.symm).elim
  rintro ⟨c,h,e⟩
  exact ⟨c,h,.inl (congrArg B e.symm)⟩

theorem mem_A : A u ∈ spatial cs ↔ u ∈ cs.map Prod.snd := by
  simp only [spatial,List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨c,h,e|e⟩
    · exact (A_ne_B _ _ e).elim
    exact ⟨c,h,A_injective e.symm⟩
  rintro ⟨c,h,e⟩
  exact ⟨c,h,.inr (congrArg A e.symm)⟩

theorem spatial_nodup (l : (cs.map Prod.fst).Nodup) (r : (cs.map Prod.snd).Nodup) :
    (spatial cs).Nodup := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    rw [List.map_cons,List.nodup_cons] at l r
    change (B c.1 :: A c.2 :: spatial cs).Nodup
    simp only [List.nodup_cons,List.mem_cons,mem_A,mem_B]
    exact ⟨not_or.mpr ⟨(A_ne_B _ _).symm,l.1⟩,r.1,ih l.2 r.2⟩

theorem spatial_length (cs : List Cell) : (spatial cs).length = 2*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (B c.1 :: A c.2 :: spatial cs).length = _
    simp [ih,mul_add,add_assoc]

theorem foot_mem (le : i ≤ n) : foot 2 i ∈ spatial (loop n) := by
  rw [← B_coord,mem_B]
  exact spine_mem le

theorem center_not_mem (n i : ℕ) : center 2 i ∉ spatial (loop n) := by
  rw [← A_coord,mem_A]
  exact center_free n i

theorem arm_not_mem {d : V} (hd : ‖d‖^2 = 3) {ρ : ℝ} (hr : ρ ∈ Set.Ioo (0:ℝ) 1)
    (n i : ℕ) : center 2 i + ρ • d ∉ spatial (loop n) := by
  rw [← A_coord]
  simp only [spatial,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  rintro ⟨c,_,eq|eq⟩
  · exact free_arm_B hd hr _ _ eq
  exact free_arm_A hd hr _ _ eq

theorem attachment (i : ℕ) : Bond (center 2 i) (foot 2 i) := by
  rw [← A_coord,← B_coord]
  exact ⟨_,_,Near.self _,.inl ⟨rfl,rfl⟩⟩

theorem attachment_unique (h : x ∈ spatial (loop n)) (k : Bond (center 2 i) x) :
    x = foot 2 i := by
  rw [← A_coord] at k
  obtain ⟨p,u,k,⟨e,rfl⟩|⟨e,_⟩⟩ := k
  · obtain rfl := (A_injective e).symm
    rw [single_attachment (mem_B.mp h) k]
    exact B_coord _ _
  exact (A_ne_B _ _ e).elim

structure Polygon (n : ℕ) (pts : List V) : Prop where
  length : pts.length = 28*n+4
  distinct : pts.Nodup
  start : (pts ++ [foot 2 0]).head? = some (foot 2 0)
  cycle : (pts ++ [foot 2 0]).IsChain Bond
  includes : ∀ i ≤ n, foot 2 i ∈ pts
  free : ∀ i, center 2 i ∉ pts
  unique : ∀ i x, x ∈ pts → Bond (center 2 i) x → x = foot 2 i

theorem polygon (hn : 0 < n) : Polygon n (spatial (loop n)) := by
  have walk := (loop_trace n).spatial
  rw [spine,B_coord] at walk
  refine ⟨?_,spatial_nodup (loop_nodup hn false) (loop_nodup hn true),walk.1,walk.2,
    fun _ le => foot_mem le,center_not_mem n,fun _ _ => attachment_unique⟩
  rw [spatial_length,length_loop]
  omega

assert_kernel_only Bond.sq
assert_kernel_only Bond.bend
assert_kernel_only Bond.disjoint
assert_kernel_only Trace.spatial
assert_kernel_only spatial_nodup
assert_kernel_only arm_not_mem
assert_kernel_only attachment
assert_kernel_only polygon
end
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod.Ribbon
