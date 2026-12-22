import TetraStereo.Gaussian.TensorDetectionSeparate
import TetraStereo.Gaussian.TensorDetectionOrder

/-!
# Graviterra — exact finite reconstruction under tensor composition

A nonempty finite family is recovered up to its maximal members from
any single degree at least their number. In an inclusion test only the
target family needs finitely many cofinal maximal members. The space,
field and multiplicities are unrestricted. The sequence is indexed by
n starting at zero, with entry n representing the positive degree n+1.
-/

noncomputable section
namespace Graviterra.TensorDetection
open Set
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {S T : Set (Submodule K V)} {C : Submodule K V} {n : ℕ}

def grades (S : Set (Submodule K V)) (n : ℕ) := record (Fin (n+1)) S

def decode (W : (n : ℕ) → Submodule K (Tensor K V (Fin (n+1)))) : Set (Submodule K V) :=
  {C | ∀ n, power (Fin (n+1)) C ≤ W n}

theorem adjunction (W : (n : ℕ) → Submodule K (Tensor K V (Fin (n+1)))) :
    grades S ≤ W ↔ S ⊆ decode W :=
  ⟨fun le C h n => record_le.mp (le n) C h,
    fun h n => record_le.mpr fun _ e => h e n⟩

theorem record_down (I : Type w) (h : down T ⊆ down S) : record I T ≤ record I S := by
  apply record_le.mpr
  intro B hb
  obtain ⟨A,ha,le⟩ := h (below hb)
  exact (power_mono I le).trans (member I ha)

theorem record_peaks (I : Type w) (h : Based S) : record I (peaks S) = record I S :=
  le_antisymm (record_down I h.down_peaks.subset) (record_down I h.down_peaks.symm.subset)

theorem recover (h : Based S) (size : (peaks S).ncard ≤ n) :
    power (Fin n) C ≤ record (Fin n) S ↔ C ∈ down S := by
  rw [← record_peaks (Fin n) h,← h.down_peaks]
  exact at_degree h.finite h.nonempty size

theorem degree_le (h : Based S) (size : (peaks S).ncard ≤ n) :
    record (Fin n) T ≤ record (Fin n) S ↔ down T ⊆ down S :=
  ⟨fun le => down_le.mpr fun C hc => (recover h size).mp (record_le.mp le C hc),
    record_down _⟩

theorem decode_grades (h : Based S) : decode (grades S) = down S := by
  ext C
  constructor
  · intro hc
    exact (recover h (Nat.le_succ _)).mp (hc _)
  rintro ⟨A,ha,le⟩ i
  exact (power_mono _ le).trans (member _ ha)

theorem grades_le (h : Based S) : grades T ≤ grades S ↔ down T ⊆ down S := by
  rw [adjunction,decode_grades h,down_le]

theorem enough (h : Based S) (size : (peaks S).ncard ≤ n) :
    record (Fin n) T ≤ record (Fin n) S ↔ grades T ≤ grades S :=
  (degree_le h size).trans (grades_le h).symm

theorem degree_eq (hs : Based S) (ht : Based T)
    (s : (peaks S).ncard ≤ n) (t : (peaks T).ncard ≤ n) :
    record (Fin n) S = record (Fin n) T ↔ peaks S = peaks T := by
  rw [hs.peaks_iff ht,le_antisymm_iff,degree_le ht t,degree_le hs s]
  exact ⟨fun h => Subset.antisymm h.1 h.2,fun h => ⟨h.subset,h.symm.subset⟩⟩

theorem grades_eq (hs : Based S) (ht : Based T) :
    grades S = grades T ↔ peaks S = peaks T := by
  rw [hs.peaks_iff ht,le_antisymm_iff,grades_le ht,grades_le hs]
  exact ⟨fun h => Subset.antisymm h.1 h.2,fun h => ⟨h.subset,h.symm.subset⟩⟩

theorem finite_recovery (hs : S.Finite) (ne : S.Nonempty) (size : (peaks S).ncard ≤ n) :
    power (Fin n) C ≤ record (Fin n) S ↔ ∃ A ∈ S, C ≤ A :=
  recover (based hs ne) size

theorem finite_classification (hs : S.Finite) (ns : S.Nonempty)
    (ht : T.Finite) (nt : T.Nonempty) :
    (∀ n : ℕ, 0 < n → record (Fin n) S = record (Fin n) T) ↔ peaks S = peaks T := by
  rw [← grades_eq (based hs ns) (based ht nt)]
  constructor
  · exact fun h => funext fun n => h _ (Nat.succ_pos n)
  intro h n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact congrFun h k

theorem closure_record (S : Set (Submodule K V)) :
    grades (decode (grades S)) = grades S := by
  refine le_antisymm ((adjunction _).mpr (Subset.refl _)) ?_
  have h : S ⊆ decode (grades S) := (adjunction _).mp le_rfl
  exact fun n => record_down _ (down_mono h)

end Graviterra.TensorDetection

#print axioms Graviterra.TensorDetection.adjunction
#print axioms Graviterra.TensorDetection.recover
#print axioms Graviterra.TensorDetection.enough
#print axioms Graviterra.TensorDetection.decode_grades
#print axioms Graviterra.TensorDetection.degree_eq
#print axioms Graviterra.TensorDetection.finite_recovery
#print axioms Graviterra.TensorDetection.finite_classification
#print axioms Graviterra.TensorDetection.closure_record
