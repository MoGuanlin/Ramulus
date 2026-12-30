module

public import DelaunayDirect.NumericInterface.UpperSectorSupportEnclosure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set SectorSupport

namespace ODERootData

variable (R : ODERootData) {i a b : ℕ} {w : ℝ}

def supportStep : ℝ := (R.D + R.q) / 16384

def supportNode (i : ℕ) : ℝ := -R.D + i * R.supportStep

theorem supportStep_pos : 0 < R.supportStep :=
  div_pos (by linarith only [R.phase_order.1]) (by norm_num)

theorem supportNode_zero : R.supportNode 0 = -R.D := by simp [supportNode]

theorem supportNode_last : R.supportNode 16384 = R.q := by
  norm_num [supportNode, supportStep]
  ring

theorem supportNode_succ (i : ℕ) :
    R.supportNode (i + 1) = R.supportNode i + R.supportStep := by
  simp [supportNode, add_mul, add_assoc]

theorem strictMono_supportNode : StrictMono R.supportNode := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [R.supportNode_succ]
  exact lt_add_of_pos_right _ R.supportStep_pos

theorem supportNode_mem (hi : i ≤ 16384) : R.supportNode i ∈ Icc (-R.D) R.q := by
  rw [← R.supportNode_zero, ← R.supportNode_last]
  exact ⟨R.strictMono_supportNode.monotone (Nat.zero_le i), R.strictMono_supportNode.monotone hi⟩

theorem exists_supportNode_step (hab : a < b) (hw : w ∈ Icc (R.supportNode a) (R.supportNode b)) :
    ∃ i ∈ Ico a b, w - R.supportNode i ∈ Icc 0 R.supportStep := by
  induction b with
  | zero => exact (Nat.not_lt_zero a hab).elim
  | succ b ih =>
    rcases le_or_gt (R.supportNode b) w with h | h
    · refine ⟨b, ⟨Nat.le_of_lt_succ hab, Nat.lt_succ_self _⟩, sub_nonneg.mpr h, ?_⟩
      rw [sub_le_iff_le_add', ← R.supportNode_succ]
      exact hw.2
    · have hab' := R.strictMono_supportNode.lt_iff_lt.mp (hw.1.trans_lt h)
      obtain ⟨i, hi, hs⟩ := ih hab' ⟨hw.1, h.le⟩
      exact ⟨i, ⟨hi.1, Nat.lt_succ_of_lt hi.2⟩, hs⟩

def SupportBracketTest (wi Li : ℝ) : Prop :=
  ∀ w L, R.InSupportCell wi Li R.supportStep w L →
    1 < R.U_star * sin (-w - L) ∧ 1 < R.U_star * cos (-w - L)

def SupportValueTest (wi Li l h : ℝ) : Prop :=
  BernsteinCover (fun M => ∀ w L, R.InSupportCell wi Li R.supportStep w L →
    EnclosurePos R.supportStep (M (R.cellValueRow wi Li)) (M (R.cellSlopeRow w L)))
    4 (toBernstein l h)

def SupportSlopeTest (wi Li l h : ℝ) : Prop :=
  BernsteinCover (fun M => ∀ w L, R.InSupportCell wi Li R.supportStep w L →
    ∀ j, 0 < M (R.cellSlopeRow w L) j) 4 (toBernstein l h)

end ODERootData

structure UpperSectorSupportCert (R : ODERootData) : Prop where
  full : ∀ i : ℕ, i < 16256 → ∀ Li ∈ Icc 0 R.L_star, R.alpha (R.supportNode i) = SectorSpan.mu Li →
    R.SupportBracketTest (R.supportNode i) Li ∨ R.SupportValueTest (R.supportNode i) Li 0 (3 / 8)
  last : ∀ i : ℕ, 16256 ≤ i → i < 16384 → ∀ Li ∈ Icc 0 R.L_star,
    R.alpha (R.supportNode i) = SectorSpan.mu Li →
    R.SupportValueTest (R.supportNode i) Li 0 0.305 ∧
    R.SupportSlopeTest (R.supportNode i) Li 0.305 (3 / 8)

def ODERootData.supportPhase (R : ODERootData) (i : ℕ) : ℝ :=
  R.P (R.spanOfQ (R.supportNode i))

namespace UpperSectorSpanCert

variable (S : UpperSectorSpanCert) {R : ODERootData} (H : UpperSectorTraceCert R)
  (T : UpperTraceCert R) {a b i : ℕ} {z : ℝ}
include S H T

theorem supportPhase_zero : R.supportPhase 0 = R.D := by
  rw [ODERootData.supportPhase, R.supportNode_zero, S.spanOfQ_initial H T, H.P_zero T]

theorem supportPhase_last : R.supportPhase 16384 = R.p := by
  rw [ODERootData.supportPhase, R.supportNode_last, S.spanOfQ_q H T, H.P_star T]

theorem supportPhase_mem (hi : i ≤ 16384) : R.supportPhase i ∈ Icc R.p R.D :=
  S.P_mem H T (S.spanOfQ_spec H T (R.supportNode_mem hi)).1

theorem strictAntiOn_supportPhase : StrictAntiOn R.supportPhase (Iic 16384) := by
  intro a ha b hb hab
  obtain ⟨hla, hqa⟩ := S.spanOfQ_spec H T (R.supportNode_mem ha)
  obtain ⟨hlb, hqb⟩ := S.spanOfQ_spec H T (R.supportNode_mem hb)
  apply S.strictAntiOn_P H T hla hlb
  rw [← (S.strictMonoOn_Q H T).lt_iff_lt hla hlb, hqa, hqb]
  exact R.strictMono_supportNode hab

theorem supportPhase_cut_mem : R.supportPhase 16256 ∈ Ioo R.p R.D := by
  rw [← S.supportPhase_last H T, ← S.supportPhase_zero H T]
  have h := S.strictAntiOn_supportPhase H T
  have hc : 16256 ∈ Iic (16384 : ℕ) := mem_Iic.mpr (by decide)
  exact ⟨h hc (mem_Iic.mpr le_rfl) (by decide), h (mem_Iic.mpr (Nat.zero_le _)) hc (by decide)⟩

theorem exists_supportPhase_cell (hab : a < b) (hb : b ≤ 16384)
    (hz : z ∈ Icc (R.supportPhase b) (R.supportPhase a)) :
    ∃ i ∈ Ico a b, ∃ Li ∈ Icc 0 R.L_star, R.Q Li = R.supportNode i ∧
      ∃ L ∈ Icc 0 R.L_star, R.P L = z ∧ R.Q L - R.Q Li ∈ Icc 0 R.supportStep := by
  have ha := hab.le.trans hb
  have hz' := Icc_subset_Icc (S.supportPhase_mem H T hb).1 (S.supportPhase_mem H T ha).2 hz
  obtain ⟨hL, he⟩ := S.spanOfP_spec H T hz'
  obtain ⟨hla, hqa⟩ := S.spanOfQ_spec H T (R.supportNode_mem ha)
  obtain ⟨hlb, hqb⟩ := S.spanOfQ_spec H T (R.supportNode_mem hb)
  rw [← he] at hz
  have hm := (S.strictMonoOn_Q H T).monotoneOn
  have hp := S.strictAntiOn_P H T
  have hw : R.Q (R.spanOfP z) ∈ Icc (R.supportNode a) (R.supportNode b) := by
    rw [← hqa, ← hqb]
    exact ⟨hm hla hL ((hp.le_iff_ge hL hla).mp hz.2), hm hL hlb ((hp.le_iff_ge hlb hL).mp hz.1)⟩
  obtain ⟨i, hi, hs⟩ := R.exists_supportNode_step hab hw
  obtain ⟨hli, hqi⟩ := S.spanOfQ_spec H T (R.supportNode_mem (hi.2.le.trans hb))
  exact ⟨i, hi, _, hli, hqi, _, hL, he, by rwa [hqi]⟩

end UpperSectorSpanCert

namespace UpperSectorSupportCert

variable {R : ODERootData} (C : UpperSectorSupportCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R) (T : UpperTraceCert R) {i : ℕ} {Li L z u : ℝ}
include C S H T

theorem supportQuartic_pos_or_bracket_full_cell (hi : i < 16256)
    (hli : Li ∈ Icc 0 R.L_star) (hqi : R.Q Li = R.supportNode i)
    (hL : L ∈ Icc 0 R.L_star) (hs : R.Q L - R.Q Li ∈ Icc 0 R.supportStep)
    (hu : u ∈ Icc (0 : ℝ) (3 / 8)) :
    0 < quartic (R.supportCoeffs (R.P L)) u ∨ 1 < R.U_star * sin (R.P L) := by
  have ha := (S.Q_spec H T hli).2
  rw [hqi] at ha
  have hc := C.full i hi Li hli ha
  rw [← hqi] at hc
  rcases hc with hb | hv
  · exact Or.inr (hb _ _ (S.inSupportCell_of_Q_step H T hli hL hs)).1
  · exact Or.inl (S.supportQuartic_pos_of_cell H T hli hL hs hv hu)

theorem supportQuartic_nonneg_full_cell (hi : i < 16256)
    (hli : Li ∈ Icc 0 R.L_star) (hqi : R.Q Li = R.supportNode i)
    (hL : L ∈ Icc 0 R.L_star) (hs : R.Q L - R.Q Li ∈ Icc 0 R.supportStep)
    (hu : u ∈ Icc (0 : ℝ) (3 / 8)) : 0 ≤ quartic (R.supportCoeffs (R.P L)) u := by
  rcases C.supportQuartic_pos_or_bracket_full_cell S H T hi hli hqi hL hs hu with hp | hb
  · exact hp.le
  · exact (R.supportQuartic_nonneg_iff _ hu).mpr (S.combinedW_nonneg_of_bracket H T
      (R.added_subset_combined (S.P_mem H T hL)) hb (stateOfTan_mem hu))

theorem supportQuartics_pos_last_cell (hi : i ∈ Ico 16256 16384)
    (hli : Li ∈ Icc 0 R.L_star) (hqi : R.Q Li = R.supportNode i)
    (hL : L ∈ Icc 0 R.L_star) (hs : R.Q L - R.Q Li ∈ Icc 0 R.supportStep) :
    (∀ u ∈ Icc (0 : ℝ) 0.305, 0 < quartic (R.supportCoeffs (R.P L)) u) ∧
    (∀ u ∈ Icc (0.305 : ℝ) (3 / 8), 0 < quartic (R.supportSlopeCoeffs (R.P L)) u) := by
  have ha := (S.Q_spec H T hli).2
  rw [hqi] at ha
  have hc := C.last i hi.1 hi.2 Li hli ha
  rw [← hqi] at hc
  exact ⟨fun _ hu => S.supportQuartic_pos_of_cell H T hli hL hs hc.1 hu,
    fun _ hu => S.supportSlopeQuartic_pos_of_cell H T hli hL hs hc.2 hu⟩

theorem supportQuartic_nonneg_full (hz : z ∈ Icc (R.supportPhase 16256) R.D)
    (hu : u ∈ Icc (0 : ℝ) (3 / 8)) : 0 ≤ quartic (R.supportCoeffs z) u := by
  rw [← S.supportPhase_zero H T] at hz
  obtain ⟨i, hi, Li, hli, hqi, L, hL, rfl, hs⟩ :=
    S.exists_supportPhase_cell H T (by decide) (by decide) hz
  exact C.supportQuartic_nonneg_full_cell S H T hi.2 hli hqi hL hs hu

theorem supportQuartics_pos_last (hz : z ∈ Icc R.p (R.supportPhase 16256)) :
    (∀ u ∈ Icc (0 : ℝ) 0.305, 0 < quartic (R.supportCoeffs z) u) ∧
    (∀ u ∈ Icc (0.305 : ℝ) (3 / 8), 0 < quartic (R.supportSlopeCoeffs z) u) := by
  rw [← S.supportPhase_last H T] at hz
  obtain ⟨i, hi, Li, hli, hqi, L, hL, rfl, hs⟩ :=
    S.exists_supportPhase_cell H T (by decide) le_rfl hz
  exact C.supportQuartics_pos_last_cell S H T hi hli hqi hL hs

end UpperSectorSupportCert

end DelaunayDirect
