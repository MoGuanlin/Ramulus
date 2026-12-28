module

public import DelaunayStretch.NumericInterface.CentralFirst
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Real Set Calibration

namespace Calibration

variable {a b r : ℝ}

theorem centralSecondCell_subset (i : Fin 32) :
    Icc (centralSecondEdge i.val) (centralSecondEdge (i.val + 1)) ⊆ Icc (1 / 7) (1 / 5) :=
  Icc_subset_Icc (cellPoint_mem (by norm_num) (by decide) i.isLt.le).1
    (cellPoint_mem (by norm_num) (by decide) (Nat.succ_le_of_lt i.isLt)).2

theorem centralSecond_hull (hs : Icc a b ⊆ Icc (1 / 7 : ℝ) (1 / 5)) (hr : r ∈ Icc a b) :
    InCenterHull a b (centerU r) := by
  have hab := hr.1.trans hr.2
  have ha := (show (0 : ℝ) ≤ 1 / 7 by norm_num).trans (hs (left_mem_Icc.mpr hab)).1
  have hb := (hs (right_mem_Icc.mpr hab)).2
  exact (inCenterHull_iff ha hab hb).mpr (center_slab ha (hb.trans_lt (by norm_num)) hr).1

theorem mid_mem (h : a ≤ b) : (a + b) / 2 ∈ Icc a b := by
  constructor <;> linarith

theorem exists_unit_increment {F D : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (D t) t) :
    ∃ t ∈ Icc (0 : ℝ) 1, F 1 = F 0 + D t := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F D zero_lt_one
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  exact ⟨t, Ioo_subset_Icc_self ht, by rw [he, sub_zero, div_one, add_sub_cancel]⟩

end Calibration

def ODERootData.TZ (R : ODERootData) (P : ℝ → ℝ) (l r : ℝ) : ℝ :=
  R.centralValue l (P l) r (zPlus r) (R.A (zMinus r))

namespace UpperNumericCertificate

variable {R : ODERootData} (C : UpperNumericCertificate R) {a b l r z : ℝ}
include C

theorem central_second_angles (hr : r ∈ Icc (1 / 7 : ℝ) (1 / 5)) :
    zPlus r ∈ Ioo (-(π / 2)) (π / 2) ∧ zMinus r ∈ Ioo (-0.31 : ℝ) 0.806 := by
  obtain ⟨i, hi⟩ := exists_mem_cell (n := 32) (by decide) hr
  rw [zPlus_eq, zMinus_eq]
  exact C.central_second_angle_check i r hi _ (centralSecond_hull (centralSecondCell_subset i) hi)

theorem hasDerivAt_A_jet (hz : z ∈ Ioo (-0.31 : ℝ) 0.806) :
    HasDerivAt R.A (R.AjetSlope z) z := by
  rw [ODERootData.AjetSlope, C.Ajet_eq hz]
  exact (C.hasDerivAt_A hz).differentiableAt.hasDerivAt

theorem A_midpoint {m : ℝ} (hm : m ∈ Ioo (-0.31 : ℝ) 0.806)
    (hz : z ∈ Ioo (-0.31 : ℝ) 0.806) :
    ∃ w ∈ uIcc m z, R.A z = R.smoothA m + R.AjetSlope w * (z - m) := by
  let p : ℝ → ℝ := AffineMap.lineMap m z
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (R.A ∘ p) (R.AjetSlope (p t) * (z - m)) t :=
    (C.hasDerivAt_A_jet ((convex_Ioo _ _).lineMap_mem hm hz ht)).comp t
      AffineMap.hasDerivAt_lineMap
  obtain ⟨t, ht, he⟩ := exists_unit_increment hd
  refine ⟨p t, ?_, ?_⟩
  · rw [← segment_eq_uIcc]
    exact lineMap_mem_segment ℝ m z ht
  · simpa [p, R.A_eq_smoothA (Ioo_subset_Icc_self hm)] using he

theorem A_midpoint_slab {m : ℝ} (hsub : Icc a b ⊆ Icc (1 / 7 : ℝ) (1 / 5))
    (hm : m ∈ Icc a b) (hr : r ∈ Icc a b) :
    ∃ t ∈ Icc a b, R.A (zMinus r) = R.smoothA (zMinus m) +
      R.AjetSlope (zMinus t) * (zMinus r - zMinus m) := by
  obtain ⟨w, hw, he⟩ := C.A_midpoint (C.central_second_angles (hsub hm)).2
    (C.central_second_angles (hsub hr)).2
  have hi := uIcc_subset_Icc hm hr
  have hu := continuousOn_centerU.mono ((hi.trans hsub).trans
    (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hc : ContinuousOn zMinus (uIcc m r) :=
    (hu.sub (continuousOn_id.div_const 2)).congr fun x _ => zMinus_eq x
  obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc hc hw
  exact ⟨t, hi ht, he⟩

theorem hasDerivAt_TZ {P x s : ℝ → ℝ} {t dx ds d : ℝ}
    (hx : HasDerivAt x dx t) (hs : HasDerivAt s ds t) (hP : HasDerivAt P d (x t))
    (hr : s t ∈ Icc (1 / 7 : ℝ) (1 / 5)) :
    HasDerivAt (fun v => R.TZ P (x v) (s v))
      (R.centralDl d (zPlus (s t)) * dx +
       R.centralDr (x t) (s t) (zPlus (s t)) (deriv centerU (s t)) (R.A (zMinus (s t)))
         (R.AjetSlope (zMinus (s t))) * ds) t := by
  have h₀ : 0 ≤ s t := (by norm_num : (0 : ℝ) ≤ 1 / 7).trans hr.1
  have h : |s t| < 1 := (abs_of_nonneg h₀).trans_lt (hr.2.trans_lt (by norm_num))
  have hp := (hasDerivAt_centerZ 1 h).comp t hs
  have hm := (hasDerivAt_centerZ (-1) h).comp t hs
  have hy := (hasDerivAt_openingRatio (add_pos_of_pos_of_nonneg zero_lt_one h₀).ne').comp t hs
  have hA := (C.hasDerivAt_A_jet (C.central_second_angles hr).2).comp t hm
  have hsin := ((hx.const_add 1).const_mul R.U_star).mul hp.sin
  refine ((((hP.comp t hx).const_add 1).sub hsin).add (hy.mul hA)).congr_deriv ?_
  simp only [ODERootData.centralDl, ODERootData.centralDr, zPlus, zMinus, Function.comp_apply]
  ring

theorem central_second_box_neg {P : ℝ → ℝ} {lo hi lm : ℝ} {slopes : Set ℝ}
    (hsub : Icc a b ⊆ Icc (1 / 7 : ℝ) (1 / 5)) (hr : r ∈ Icc a b)
    (hl : l ∈ Icc lo hi) (hlm : lm ∈ Icc lo hi)
    (hP : ∀ x ∈ Icc lo hi, ∃ d ∈ slopes, HasDerivAt P d x)
    (hbox : R.CentralSecondBox a b lo hi lm (P lm) slopes) :
    R.TZ P l r < 0 := by
  let rm := (a + b) / 2
  have hrm : rm ∈ Icc a b := mid_mem (hr.1.trans hr.2)
  let x : ℝ → ℝ := AffineMap.lineMap lm l
  let s : ℝ → ℝ := AffineMap.lineMap rm r
  have hx (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x t ∈ Icc lo hi :=
    (convex_Icc _ _).lineMap_mem hlm hl ht
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : s t ∈ Icc a b :=
    (convex_Icc _ _).lineMap_mem hrm hr ht
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun v => R.TZ P (x v) (s v))
        (R.centralDl (deriv P (x t)) (zPlus (s t)) * (l - lm) +
         R.centralDr (x t) (s t) (zPlus (s t)) (deriv centerU (s t)) (R.A (zMinus (s t)))
           (R.AjetSlope (zMinus (s t))) * (r - rm)) t := by
    obtain ⟨_, _, hp⟩ := hP _ (hx t ht)
    exact C.hasDerivAt_TZ (x := x) (s := s) AffineMap.hasDerivAt_lineMap
      AffineMap.hasDerivAt_lineMap hp.differentiableAt.hasDerivAt (hsub (hs t ht))
  obtain ⟨t, ht, he⟩ := exists_unit_increment hd
  have hm := (C.central_second_angles (hsub hrm)).2
  have ht' := hsub (hs t ht)
  obtain ⟨v, hv, hA⟩ := C.A_midpoint_slab hsub hrm (hs t ht)
  obtain ⟨d, hd', hp⟩ := hP _ (hx t ht)
  have hum := centralSecond_hull (Icc_subset_Icc (hsub hrm).1 (hsub hrm).2)
    (show rm ∈ Icc rm rm from ⟨le_rfl, le_rfl⟩)
  have hn := hbox _ hum l hl r hr _ (hx t ht) d hd' _ (hs t ht) _
    (centralSecond_hull hsub (hs t ht)) v hv _ (centralSecond_hull hsub hv)
  have hst : |s t| < 1 := abs_lt.mpr ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  simp only [rm, ← zPlus_eq, ← zMinus_eq] at hn
  rw [← hA, ← R.A_eq_smoothA (Ioo_subset_Icc_self hm), centerJet_eq hst, ← hp.deriv,
    add_assoc] at hn
  simp only [x, s, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at he
  rw [he]
  exact hn

theorem priced_range_deriv {p q : ℝ} (hp : p ∈ pricePhases) (hq : q ∈ pricePhases)
    (hpq : p ≤ q) (hl : l ∈ Icc (R.Λ p) (R.Λ q)) :
    ∃ d ∈ Icc (-R.U_star * sin q) (-R.U_star * sin p), HasDerivAt R.analyticPrice d l := by
  have hsub : Icc p q ⊆ pricePhases := Icc_subset_Icc hp.1 hq.2
  have hc := C.continuousOn_Λ_grid.mono (hsub.trans pricePhases_subset_grid)
  rw [← hc.image_Icc_of_monotoneOn hpq (C.strictMonoOn_Λ.monotoneOn.mono hsub)] at hl
  obtain ⟨θ, hθ, rfl⟩ := hl
  exact ⟨_, (C.priced_range hp hq hθ).2,
    (C.hasDerivAt_analyticPrice (C.Λ_mem_analyticRange (hsub hθ))).differentiableAt.hasDerivAt⟩

theorem central_second_slab {i : Fin 32}
    (hr : r ∈ Icc (centralSecondEdge i.val) (centralSecondEdge (i.val + 1))) :
    (∀ l ∈ Icc (-1 : ℝ) (-0.42), R.TZ R.linePrice l r < 0) ∧
    (∀ l ∈ Icc (-0.42 : ℝ) 0.5, R.TZ R.polyPrice l r < 0) ∧
    (∀ l ∈ R.analyticRange, R.TZ R.analyticPrice l r < 0) := by
  obtain ⟨hline, hpoly, han⟩ := C.central_second_box_check i
  have hs := centralSecondCell_subset i
  refine ⟨?_, ?_, ?_⟩
  · intro l hl
    refine C.central_second_box_neg hs hr hl (mid_mem (hl.1.trans hl.2)) ?_ hline
    exact fun x _ => ⟨1.18, rfl, R.hasDerivAt_linePrice x⟩
  · intro l hl
    obtain ⟨p, q, _, hv, hbox⟩ := hpoly.exists_cell hl
    refine C.central_second_box_neg hs hr hv (mid_mem (hv.1.trans hv.2)) ?_ hbox
    exact fun x hx => ⟨Qd x, mem_image_of_mem Qd hx, R.hasDerivAt_polyPrice x⟩
  · intro l hl
    rw [← C.Λ_image] at hl
    obtain ⟨θ, hθ, rfl⟩ := hl
    obtain ⟨p, q, hsub, hv, hbox⟩ := han.exists_cell hθ
    have hpq := hv.1.trans hv.2
    have hp := hsub (left_mem_Icc.mpr hpq)
    have hq := hsub (right_mem_Icc.mpr hpq)
    have hm := mid_mem hpq
    dsimp only [ODERootData.pointLambda] at hbox
    rw [← C.Λ_eq (pricePhases_subset_grid hp), ← C.Λ_eq (pricePhases_subset_grid hq),
      ← C.Λ_eq (pricePhases_subset_grid (hsub hm)), ← C.analyticPrice_Λ (hsub hm)] at hbox
    exact C.central_second_box_neg hs hr (C.priced_range hp hq hv).1
      (C.priced_range hp hq hm).1 (fun _ => C.priced_range_deriv hp hq hpq) hbox

theorem central_second (hr : r ∈ Icc (1 / 7 : ℝ) (1 / 5)) (hl : l ∈ Icc (-1 : ℝ) 1) :
    1 + R.g l - R.U_star * (1 + l) * sin (zPlus r) + openingRatio r * R.A (zMinus r) < 0 := by
  obtain ⟨i, hi⟩ := exists_mem_cell (n := 32) (by decide) hr
  obtain ⟨hline, hpoly, han⟩ := C.central_second_slab (i := i) hi
  rcases Icc_subset_Icc_union_Icc (b := -0.42) hl with hv | hv
  · rw [R.g_eq_linePrice hv.2]
    exact hline l hv
  rcases Icc_subset_Icc_union_Icc (b := R.b_star) hv with hv | hv
  · rw [R.g_eq_polyPrice hv]
    exact hpoly l ⟨hv.1, hv.2.trans C.b_star_mem.2.le⟩
  · rw [C.g_eq_analyticPrice hv.1]
    exact han l (C.price_subset_analyticRange hv)

theorem central_domain (hr : r ∈ Icc (0 : ℝ) (1 / 5)) :
    |zPlus r| ≤ π / 2 ∧ |zMinus r| ≤ π / 2 := by
  rcases Icc_subset_Icc_union_Icc (b := 1 / 7) hr with h | h
  · exact C.central_first_domain h
  obtain ⟨hp, hm⟩ := C.central_second_angles h
  exact ⟨abs_le.mpr (Ioo_subset_Icc_self hp),
    abs_le.mpr (smoothAngles_subset (Ioo_subset_Icc_self hm))⟩

theorem central_price (hr : r ∈ Icc (0 : ℝ) (1 / 5)) (hl : l ∈ Icc (-1 : ℝ) 1) :
    1 + R.g l - R.U_star * (1 + l) * sin (zPlus r) + openingRatio r * R.A (zMinus r) ≤ 0 := by
  rcases Icc_subset_Icc_union_Icc (b := 1 / 7) hr with h | h
  · exact C.central_first_price h hl
  · exact (C.central_second h hl).le

end UpperNumericCertificate
end DelaunayStretch
