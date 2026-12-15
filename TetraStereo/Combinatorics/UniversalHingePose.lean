import TetraStereo.Combinatorics.UniversalHingeNet
import TetraStereo.Combinatorics.UniversalHingeSpatial

/-!
# Individual lengths and the spatial meaning of a network expression

Each series operation creates one internal atom. At a parallel operation
the two terminal positions are shared and all internal atoms are separate.
The list of internal sites follows reverse construction order. Only actual
leaves contribute to the list of measured segments.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

namespace Net

inductive Pose : Net → V → V → List V → List (V × V) → Prop where
  | leaf {w : Window} {a b : V} (length : w.Holds ‖a-b‖) : Pose (.leaf w) a b [] [(a,b)]
  | parallel {P Q a b xs ys es fs} (p : Pose P a b xs es) (q : Pose Q a b ys fs) :
      Pose (.parallel P Q) a b (ys ++ xs) (es ++ fs)
  | series {P Q a b x xs ys es fs} (p : Pose P a x xs es) (q : Pose Q x b ys fs) :
      Pose (.series P Q) a b (ys ++ xs ++ [x]) (es ++ fs)

variable {a b x : V} {xs ys : List V} {es fs : List (V × V)} {N P Q : Net}

theorem Pose.direct_edge (h : N.Pose a b xs es) (e : N.direct = true) : (a,b) ∈ es := by
  induction h with
  | leaf => simp
  | series => simp [direct] at e
  | parallel _ _ i j =>
    rw [direct,Bool.or_eq_true] at e
    exact List.mem_append.mpr (e.imp i j)

/-- A weak witness needs only distinct sites and a bend at each
directed two-bond path. It may have nonincident edge crossings. -/
def Turns (es : List (V × V)) :=
  ∀ {u v w}, (u,v) ∈ es → (v,w) ∈ es → u ≠ w → Bent u v w

def Loose (N : Net) (a b : V) :=
  ∃ xs es, N.Pose a b xs es ∧ (xs ++ [a,b]).Nodup ∧ Turns es

def Incident (es : List (V × V)) (a b : V) := (a,b) ∈ es ∨ (b,a) ∈ es

def Drawing (sites : List V) (es : List (V × V)) :=
  sites.Nodup ∧
  (∀ {u v w}, Incident es u v → Incident es v w → u ≠ w → Bent u v w) ∧
  (∀ {u v w z}, (u,v) ∈ es → (w,z) ∈ es → Far u v w z →
    ∀ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
      u + s • (v-u) ≠ w + t • (z-w)) ∧
  ∀ {u v w}, (u,v) ∈ es → w ∈ sites → w ≠ u → w ≠ v →
    ∀ t : ℝ, w ≠ u + t • (v-u)

def Embedded (N : Net) (a b : V) := ∃ xs es, N.Pose a b xs es ∧ Drawing (xs ++ [a,b]) es

theorem Embedded.loose (h : N.Embedded a b) : N.Loose a b := by
  obtain ⟨xs,es,p,nd,turns,_⟩ := h
  exact ⟨xs,es,p,nd,fun g k => turns (.inl g) (.inl k)⟩

theorem strict_of_bent (h : Bent a x b) (ax : a ≠ x) (ab : a ≠ b) (_xb : x ≠ b) :
    ‖a-x‖ < ‖x-b‖ + ‖a-b‖ ∧ ‖x-b‖ < ‖a-x‖ + ‖a-b‖ ∧ ‖a-b‖ < ‖a-x‖ + ‖x-b‖ := by
  have e := h.flip.swap.strict ab.symm
  have f := h.swap.strict ax.symm
  rw [norm_sub_rev b a,norm_sub_rev b x,add_comm] at e
  rw [norm_sub_rev x a] at f
  exact ⟨e,h.strict ax,f⟩

theorem Pose.fits (h : N.Pose a b xs es) (nd : (xs ++ [a,b]).Nodup) (t : Turns es) :
    N.Fits ‖a-b‖ := by
  induction h with
  | leaf h => exact h
  | @parallel P Q a b xs ys es fs p q i j =>
    rw [List.append_assoc,List.nodup_append] at nd
    exact ⟨i nd.2.1 (fun e f => t (List.mem_append_left _ e) (List.mem_append_left _ f)),
      j (List.nodup_append.mpr ⟨nd.1,(List.nodup_append.mp nd.2.1).2.1,
        fun _ hu _ hv => nd.2.2 _ hu _ (List.mem_append_right _ hv)⟩)
        (fun e f => t (List.mem_append_right _ e) (List.mem_append_right _ f))⟩
  | @series P Q a b x xs ys es fs p q i j =>
    simp only [List.append_assoc,List.singleton_append] at nd
    have v := List.nodup_append.mp nd
    have w := List.nodup_append.mp v.2.1
    have z := w.2.1
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at z
    have ne := z.2.1
    have e : (xs ++ [a,x]).Nodup := by
      refine List.nodup_append.mpr ⟨w.1,by simpa using (Ne.symm z.1.1),?_⟩
      intro k m j y
      exact w.2.2 k m j (by simp only [List.mem_cons,List.not_mem_nil,or_false] at y ⊢; tauto)
    have f : (ys ++ [x,b]).Nodup := by
      refine List.nodup_append.mpr ⟨v.1,by simpa using z.1.2,?_⟩
      intro k m j y
      apply v.2.2 k m j
      exact List.mem_append_right _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at y ⊢; tauto)
    have l := i e (fun u v => t (List.mem_append_left _ u) (List.mem_append_left _ v))
    have r := j f (fun u v => t (List.mem_append_right _ u) (List.mem_append_right _ v))
    apply series_intro l r (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
    · rw [add_comm,norm_sub_rev x b]; simpa only [dist_eq_norm] using dist_triangle a b x
    · rw [norm_sub_rev a x]; simpa only [dist_eq_norm] using dist_triangle x a b
    · simpa only [dist_eq_norm] using dist_triangle a x b
    intro pl qr
    exact strict_of_bent (t (List.mem_append_left _ (p.direct_edge pl))
      (List.mem_append_right _ (q.direct_edge qr)) ne) (Ne.symm z.1.1) ne z.1.2

theorem Loose.fits (h : N.Loose a b) : N.Fits ‖a-b‖ := by
  obtain ⟨_,_,p,nd,t⟩ := h
  exact p.fits nd t

assert_kernel_only Pose.direct_edge
assert_kernel_only Embedded.loose
assert_kernel_only strict_of_bent
assert_kernel_only Pose.fits
assert_kernel_only Loose.fits
end Net
end
end TetraStereo.Combinatorics.Universal.Hinge
