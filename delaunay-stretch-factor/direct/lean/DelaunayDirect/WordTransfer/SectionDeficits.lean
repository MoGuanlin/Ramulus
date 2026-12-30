import DelaunayDirect.WordTransfer.ChordLabels
import DelaunayDirect.WordTransfer.SectionFace

namespace DelaunayDirect.WordTransfer.QueryFrame

open DirectModel Real

theorem incidenceValue_sub (F : QueryFrame) (C : ℝ) (T : Triangle)
    (fA fB fA' fB' : ℝ) (p q : PhysState) :
    F.incidenceValue C T fA fB p - F.incidenceValue C T fA' fB' q =
      T.circumdisk.radius * (H C p - H C q) - ((fA' + fB') / 2 - (fA + fB) / 2) := by
  unfold incidenceValue
  ring

namespace LiftedIncidence

variable {F : QueryFrame} {T : Triangle} {p q : PhysState} {C : ℝ}

section Identities

variable {A B A' B' : Pt} {fA fB fA' fB' : ℝ}
  (hp : F.LiftedIncidence T A B fA fB p) (hq : F.LiftedIncidence T A' B' fA' fB' q)

include hp hq

theorem chords (ho : LiftOrder p q) :
    dist A A' = 2 * T.circumdisk.radius * sin (rPlus p q) ∧
    dist B B' = 2 * T.circumdisk.radius * sin (rMinus p q) := by
  obtain ⟨hr, hs⟩ := hp.change_bounds hq ho
  rw [dist_comm B B']
  exact ⟨hp.upper_position.chord hq.upper_position hr, hq.lower_position.chord hp.lower_position hs⟩

theorem e_sub_e :
    q.e - p.e = labelChange T fA fA' - labelChange T fB fB' := by
  apply mul_left_cancel₀ T.circumdisk.radius_pos.ne'
  rw [mul_sub, hq.weight_mul_e, hp.weight_mul_e, mul_sub, weight_mul_labelChange,
    weight_mul_labelChange]
  ring

theorem alpha_sub_alpha :
    q.alpha - p.alpha = deficit T (rMinus p q) fB fB' - deficit T (rPlus p q) fA fA' := by
  rw [PhysState.alpha, PhysState.alpha, add_sub_add_comm, (lift_changes p q).2, hp.e_sub_e hq]
  unfold deficit
  ring

theorem gain_sub_mean :
    T.circumdisk.radius * faceGain p q - ((fA' + fB') / 2 - (fA + fB) / 2) =
      T.circumdisk.radius * (deficit T (rPlus p q) fA fA' + deficit T (rMinus p q) fB fB' -
        |deficit T (rMinus p q) fB fB' - deficit T (rPlus p q) fA fA'|) := by
  rw [faceGain, (lift_changes p q).1, hp.alpha_sub_alpha hq, mean_sub_mean T]
  unfold deficit
  ring

theorem gain_sub_mean_eq_two_mul_min :
    T.circumdisk.radius * faceGain p q - ((fA' + fB') / 2 - (fA + fB) / 2) =
      2 * T.circumdisk.radius *
        min (deficit T (rPlus p q) fA fA') (deficit T (rMinus p q) fB fB') := by
  rw [hp.gain_sub_mean hq, ← two_nsmul_inf_eq_add_sub_abs_sub, two_smul, ← two_mul,
    ← mul_assoc, mul_comm T.circumdisk.radius]

theorem gain_sub_mean_le_drop (ho : LiftOrder p q) (hpass : ∀ W : PhysWord, W.PassesAt C) :
    T.circumdisk.radius * faceGain p q - ((fA' + fB') / 2 - (fA + fB) / 2) ≤
      F.incidenceValue C T fA fB p - F.incidenceValue C T fA' fB' q := by
  rw [incidenceValue_sub]
  have hg := le_sub_iff_add_le.mpr (H_face hpass (hp.isFaceStep hq ho))
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hg T.circumdisk.radius_pos.le) _

theorem two_mul_min_le_drop (ho : LiftOrder p q) (hpass : ∀ W : PhysWord, W.PassesAt C) :
    2 * T.circumdisk.radius *
        min (deficit T (rPlus p q) fA fA') (deficit T (rMinus p q) fB fB') ≤
      F.incidenceValue C T fA fB p - F.incidenceValue C T fA' fB' q :=
  (hp.gain_sub_mean_eq_two_mul_min hq).symm.trans_le (hp.gain_sub_mean_le_drop hq ho hpass)

end Identities

section Labels

variable {S : Finset Pt} {D : DelaunayTriangulation S} {f : S → ℝ} {A B A' B' : S}
  (hp : F.LiftedIncidence T A.val B.val (f A) (f B) p)
  (hq : F.LiftedIncidence T A'.val B'.val (f A') (f B') q)
  (ho : LiftOrder p q) (hT : T ∈ D.triangles) (hf : EdgeLabels D f)

include hp hq ho hT hf

theorem label_bounds :
    |labelChange T (f A) (f A')| ≤ sin (rPlus p q) ∧
    |labelChange T (f B) (f B')| ≤ sin (rMinus p q) := by
  obtain ⟨ha, hb⟩ := hp.chords hq ho
  exact ⟨abs_labelChange_le hT hf hp.upper hq.upper ha,
    abs_labelChange_le hT hf hp.lower hq.lower hb⟩

theorem deficits_nonneg :
    0 ≤ deficit T (rPlus p q) (f A) (f A') ∧ 0 ≤ deficit T (rMinus p q) (f B) (f B') := by
  obtain ⟨ha, hb⟩ := hp.label_bounds hq ho hT hf
  exact ⟨deficit_nonneg ho.nonneg.1 ha, deficit_nonneg ho.nonneg.2 hb⟩

theorem deficits_pos (hr : 0 < rPlus p q ∧ 0 < rMinus p q) :
    0 < deficit T (rPlus p q) (f A) (f A') ∧ 0 < deficit T (rMinus p q) (f B) (f B') := by
  obtain ⟨ha, hb⟩ := hp.label_bounds hq ho hT hf
  exact ⟨deficit_pos hr.1 ha, deficit_pos hr.2 hb⟩

theorem gain_sub_mean_nonneg :
    0 ≤ T.circumdisk.radius * faceGain p q - ((f A' + f B') / 2 - (f A + f B) / 2) := by
  rw [hp.gain_sub_mean_eq_two_mul_min hq]
  obtain ⟨ha, hb⟩ := hp.deficits_nonneg hq ho hT hf
  exact mul_nonneg (mul_pos zero_lt_two T.circumdisk.radius_pos).le (le_min ha hb)

theorem value_le (hpass : ∀ W : PhysWord, W.PassesAt C) :
    F.incidenceValue C T (f A') (f B') q ≤ F.incidenceValue C T (f A) (f B) p :=
  sub_nonneg.mp ((hp.gain_sub_mean_nonneg hq ho hT hf).trans (hp.gain_sub_mean_le_drop hq ho hpass))

theorem value_lt (hpass : ∀ W : PhysWord, W.PassesAt C)
    (hr : 0 < rPlus p q ∧ 0 < rMinus p q) :
    F.incidenceValue C T (f A') (f B') q < F.incidenceValue C T (f A) (f B) p := by
  obtain ⟨ha, hb⟩ := hp.deficits_pos hq ho hT hf hr
  have hw := mul_pos zero_lt_two T.circumdisk.radius_pos
  exact sub_pos.mp ((mul_pos hw (lt_min ha hb)).trans_le (hp.two_mul_min_le_drop hq ho hpass))

end Labels

end LiftedIncidence

end DelaunayDirect.WordTransfer.QueryFrame
