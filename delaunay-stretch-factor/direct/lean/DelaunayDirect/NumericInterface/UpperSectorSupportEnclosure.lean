module

public import DelaunayDirect.NumericInterface.SectorBernstein
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set

namespace SectorSupport

def BernsteinCover (test : Module.End ℝ (Fin 5 → ℝ) → Prop) :
    ℕ → Module.End ℝ (Fin 5 → ℝ) → Prop
  | 0, M => test M
  | n + 1, M => test M ∨
      BernsteinCover test n (splitLeft ∘ₗ M) ∧ BernsteinCover test n (splitRight ∘ₗ M)

variable {n : ℕ} {M : Module.End ℝ (Fin 5 → ℝ)}
  {test test' : Module.End ℝ (Fin 5 → ℝ) → Prop} {a : Fin 5 → ℝ}

theorem BernsteinCover.imp (hc : BernsteinCover test n M)
    (ht : ∀ N, test N → test' N) : BernsteinCover test' n M := by
  induction n generalizing M with
  | zero => exact ht M hc
  | succ n ih =>
    rw [BernsteinCover] at hc ⊢
    exact hc.imp (ht M) (fun h => ⟨ih h.1, ih h.2⟩)

theorem bernsteinEval_pos_of_cover (hc : BernsteinCover (fun N => ∀ i, 0 < N a i) n M) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 < bernsteinEval (M a) t := by
  induction n generalizing M with
  | zero => exact fun _ ht => bernsteinEval_pos hc ht
  | succ n ih =>
    rw [BernsteinCover] at hc
    rcases hc with h | ⟨hl, hr⟩
    · exact fun _ ht => bernsteinEval_pos h ht
    · exact bernsteinEval_pos_of_split (ih hl) (ih hr)

theorem quartic_pos_of_cover {l h u : ℝ}
    (hc : BernsteinCover (fun N => ∀ i, 0 < N a i) n (toBernstein l h))
    (hu : u ∈ Icc l h) : 0 < quartic a u :=
  quartic_pos_of_bernsteinEval (bernsteinEval_pos_of_cover hc) hu

def EnclosurePos (δ : ℝ) (a b : Fin 5 → ℝ) : Prop :=
  ∀ d ∈ Icc (-5 * δ) 0, ∀ i, 0 < a i + d * b i

end SectorSupport

open SectorSupport

namespace UpperSectorSpanCert

variable (S : UpperSectorSpanCert) {R : ODERootData} (H : UpperSectorTraceCert R)
  (T : UpperTraceCert R) {z zi δ l h u : ℝ} {n : ℕ}
include S H T

theorem hasDerivWithinAt_map_supportCoeffs (M : Module.End ℝ (Fin 5 → ℝ))
    (hz : z ∈ Icc R.p R.D) (i : Fin 5) :
    HasDerivWithinAt (fun x => M (R.supportCoeffs x) i)
      (M (R.supportSlopeCoeffs z) i) (Icc R.p R.D) z := by
  have row (a : Fin 5 → ℝ) : M a i = ∑ j, M.toMatrix' i j * a j :=
    congrFun (M.toMatrix'_mulVec a).symm i
  simp only [row]
  exact HasDerivWithinAt.fun_sum fun j _ =>
    (S.hasDerivWithinAt_supportCoeffs H T hz j).const_mul _

theorem exists_map_supportCoeffs_eq (M : Module.End ℝ (Fin 5 → ℝ))
    (hz : z ∈ Icc R.p R.D) (hi : zi ∈ Icc R.p R.D) (hle : z ≤ zi) (i : Fin 5) :
    ∃ x ∈ Icc z zi, M (R.supportCoeffs z) i =
      M (R.supportCoeffs zi) i + (z - zi) * M (R.supportSlopeCoeffs x) i := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact ⟨z, ⟨le_rfl, le_rfl⟩, by simp⟩
  have hd (x : ℝ) (hx : x ∈ Icc z zi) :=
    (S.hasDerivWithinAt_map_supportCoeffs H T M (Icc_subset_Icc hz.1 hi.2 hx) i).mono
      (Icc_subset_Icc hz.1 hi.2)
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope (fun x => M (R.supportCoeffs x) i)
    (fun x => M (R.supportSlopeCoeffs x) i) hlt (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
  refine ⟨x, Ioo_subset_Icc_self hx, ?_⟩
  linarith only [(eq_div_iff (sub_pos.mpr hlt).ne').mp he]

theorem map_supportCoeffs_pos_of_enclosure (M : Module.End ℝ (Fin 5 → ℝ))
    (hz : z ∈ Icc R.p R.D) (hi : zi ∈ Icc R.p R.D) (hd : z - zi ∈ Icc (-5 * δ) 0)
    (hc : ∀ x ∈ Icc z zi,
      EnclosurePos δ (M (R.supportCoeffs zi)) (M (R.supportSlopeCoeffs x))) :
    ∀ i, 0 < M (R.supportCoeffs z) i := by
  intro i
  obtain ⟨x, hx, he⟩ := S.exists_map_supportCoeffs_eq H T M hz hi (sub_nonpos.mp hd.2) i
  rw [he]
  exact hc x hx _ hd i

theorem supportQuartic_pos_of_enclosure
    (hz : z ∈ Icc R.p R.D) (hi : zi ∈ Icc R.p R.D) (hd : z - zi ∈ Icc (-5 * δ) 0)
    (hc : BernsteinCover (fun M => ∀ x ∈ Icc z zi,
      EnclosurePos δ (M (R.supportCoeffs zi)) (M (R.supportSlopeCoeffs x)))
      n (toBernstein l h)) (hu : u ∈ Icc l h) : 0 < quartic (R.supportCoeffs z) u :=
  quartic_pos_of_cover (hc.imp fun M => S.map_supportCoeffs_pos_of_enclosure H T M hz hi hd) hu

end UpperSectorSpanCert

namespace ODERootData

variable (R : ODERootData)

def InSupportCell (wi Li δ w L : ℝ) : Prop :=
  w ∈ Icc (-R.D) R.q ∧ L ∈ Icc 0 R.L_star ∧ R.alpha w = SectorSpan.mu L ∧
    w - wi ∈ Icc 0 δ ∧ L - Li ∈ Icc 0 (4 * δ)

def cellValueRow (wi Li : ℝ) : Fin 5 → ℝ :=
  valueRow R.U_star (-wi - Li) (Li ^ 2 * SectorSpan.R_0 Li * R.g wi)
    (Li ^ 2 * SectorSpan.R_0 Li * R.gSlope wi)

def cellSlopeRow (w L : ℝ) : Fin 5 → ℝ :=
  slopeRow R.U_star (-w - L) (L ^ 2 * SectorSpan.R_0 L * R.gSlope w)
    (L * R.addedJSecondFactor w L)

end ODERootData

namespace UpperSectorSpanCert

variable (S : UpperSectorSpanCert) {R : ODERootData} (H : UpperSectorTraceCert R)
  (T : UpperTraceCert R) {wi w Li L δ x l h u : ℝ} {n : ℕ}
include S H T

theorem spanOfQ_sub_mem (hi : wi ∈ Icc (-R.D) R.q) (hw : w ∈ Icc (-R.D) R.q)
    (hs : w - wi ∈ Icc 0 δ) : R.spanOfQ w - R.spanOfQ wi ∈ Icc 0 (4 * δ) := by
  rcases (sub_nonneg.mp hs.1).eq_or_lt with rfl | hlt
  · rw [sub_self]
    exact ⟨le_rfl, mul_nonneg (by norm_num) (hs.1.trans hs.2)⟩
  have hb := S.spanOfQ_step H T hi hw hlt
  exact ⟨hs.1.trans hb.1.le, hb.2.le.trans (mul_le_mul_of_nonneg_left hs.2 (by norm_num))⟩

theorem inSupportCell_of_Q_step (hi : Li ∈ Icc 0 R.L_star) (hL : L ∈ Icc 0 R.L_star)
    (hs : R.Q L - R.Q Li ∈ Icc 0 δ) : R.InSupportCell (R.Q Li) Li δ (R.Q L) L := by
  obtain ⟨hw, he⟩ := S.Q_spec H T hL
  have hb := S.spanOfQ_sub_mem H T (S.Q_spec H T hi).1 hw hs
  rw [S.spanOfQ_Q H T hL, S.spanOfQ_Q H T hi] at hb
  exact ⟨hw, hL, he, hs, hb⟩

theorem P_sub_mem_of_Q_step (hi : Li ∈ Icc 0 R.L_star) (hL : L ∈ Icc 0 R.L_star)
    (hs : R.Q L - R.Q Li ∈ Icc 0 δ) : R.P L - R.P Li ∈ Icc (-5 * δ) 0 := by
  obtain ⟨_, _, _, _, hb⟩ := S.inSupportCell_of_Q_step H T hi hL hs
  unfold ODERootData.P
  constructor <;> linarith only [hs.1, hs.2, hb.1, hb.2]

theorem exists_span_inSupportCell (hi : Li ∈ Icc 0 R.L_star) (hL : L ∈ Icc 0 R.L_star)
    (hs : R.Q L - R.Q Li ∈ Icc 0 δ) (hx : x ∈ Icc (R.P L) (R.P Li)) :
    ∃ K, R.InSupportCell (R.Q Li) Li δ (R.Q K) K ∧ R.P K = x := by
  have hx' := Icc_subset_Icc (S.P_mem H T hL).1 (S.P_mem H T hi).2 hx
  obtain ⟨hK, he⟩ := S.spanOfP_spec H T hx'
  rw [← he] at hx
  have ha := S.strictAntiOn_P H T
  have hm := (S.strictMonoOn_Q H T).monotoneOn
  refine ⟨_, S.inSupportCell_of_Q_step H T hi hK ?_, he⟩
  exact ⟨sub_nonneg.mpr (hm hi hK ((ha.le_iff_ge hK hi).mp hx.2)),
    (sub_le_sub (hm hK hL ((ha.le_iff_ge hL hK).mp hx.1)) le_rfl).trans hs.2⟩

theorem supportQuartic_pos_of_cell (hi : Li ∈ Icc 0 R.L_star) (hL : L ∈ Icc 0 R.L_star)
    (hs : R.Q L - R.Q Li ∈ Icc 0 δ)
    (hc : BernsteinCover (fun M => ∀ w K, R.InSupportCell (R.Q Li) Li δ w K →
      EnclosurePos δ (M (R.cellValueRow (R.Q Li) Li)) (M (R.cellSlopeRow w K)))
      n (toBernstein l h)) (hu : u ∈ Icc l h) : 0 < quartic (R.supportCoeffs (R.P L)) u := by
  refine S.supportQuartic_pos_of_enclosure H T (S.P_mem H T hL) (S.P_mem H T hi)
    (S.P_sub_mem_of_Q_step H T hi hL hs) (hc.imp ?_) hu
  intro M hm x hx
  obtain ⟨K, hk, rfl⟩ := S.exists_span_inSupportCell H T hi hL hs hx
  rw [S.supportCoeffs_P H T hi, S.supportSlopeCoeffs_P H T hk.2.1]
  exact hm _ _ hk

theorem supportSlopeQuartic_pos_of_cell (hi : Li ∈ Icc 0 R.L_star) (hL : L ∈ Icc 0 R.L_star)
    (hs : R.Q L - R.Q Li ∈ Icc 0 δ)
    (hc : BernsteinCover (fun M => ∀ w K, R.InSupportCell (R.Q Li) Li δ w K →
      ∀ i, 0 < M (R.cellSlopeRow w K) i) n (toBernstein l h)) (hu : u ∈ Icc l h) :
    0 < quartic (R.supportSlopeCoeffs (R.P L)) u := by
  rw [S.supportSlopeCoeffs_P H T hL]
  exact quartic_pos_of_cover (hc.imp fun _ hm => hm _ _ (S.inSupportCell_of_Q_step H T hi hL hs)) hu

end UpperSectorSpanCert

end DelaunayDirect
