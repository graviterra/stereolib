import TetraStereo.Combinatorics.UniversalAtlasFive
import TetraStereo.Combinatorics.UniversalAtlasPacket

/-!
# Exact preservation of every prescribed bit

Five-site consistency preserves the given orientation data even on
repeated or coplanar quadruples. A finite nonempty system also has
a parameterization by at most four real rows and the shared bits.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip
variable {I : Type} {D : I → I → ℝ} {cs : List (Constraint I)}
  {w : Quad I → Bool}

theorem Oriented.every (h : Oriented D cs w 5) {p : I → V}
    (eq : ∀ i j, ‖p i-p j‖^2 = D i j)
    (good : ∀ q, volume p q ≠ 0 → Codes p w q) (q) : Codes p w q := by
  by_cases z : volume p q = 0
  · rcases h.transfer eq (labels q) ((labels_length q).le.trans (by decide : 4 ≤ 5)) with a|a
    · exact a.2 q (fun _ t => t)
    have v := a.2 q (fun _ t => t)
    have neg : volume (-p) q = -volume p q := volume_neg ..
    simpa only [Codes,neg,z,neg_zero] using v
  exact good q z

theorem prescribed_iff : Oriented D cs w 5 ↔
    ∃ p : I → V, (∀ i j, ‖p i-p j‖^2 = D i j) ∧ Realizes cs p ∧ ∀ q, Codes p w q := by
  constructor
  · intro h
    obtain ⟨p,eq,inj⟩ := h.metric
    rcases h.orientation eq with f|f
    · exact ⟨p,eq,⟨inj,h.satisfies eq f⟩,h.every eq f⟩
    have d := fun i j => (neg_distance p i j).trans (eq i j)
    exact ⟨-p,d,⟨fun _ _ e => inj (neg_injective e),h.satisfies d f⟩,h.every d f⟩
  rintro ⟨p,eq,⟨inj,ok⟩,bits⟩ ys _
  exact ⟨p,fun i _ j _ => eq i j,inj.injOn,fun c hc _ => ok c hc,fun q _ => bits q⟩

theorem packet_five [DecidableEq I] {xs : List I} (full : ∀ i, i ∈ xs) (o : I)
    (cs : List (Constraint I)) : (compile xs cs).Sat ↔
      ∃ v : Packet I ℝ, v.Agrees (rebuild xs o v.input) ∧
        ∃ b, Oriented (rebuild xs o v.input) cs b 5 := by
  rw [packet_compile full o cs]
  apply exists_congr
  intro v
  unfold ValidPacket
  dsimp only
  rw [← eight_iff full, five_iff]

assert_kernel_only prescribed_iff
assert_kernel_only packet_five
end TetraStereo.Combinatorics.UniversalStereo.Atlas
