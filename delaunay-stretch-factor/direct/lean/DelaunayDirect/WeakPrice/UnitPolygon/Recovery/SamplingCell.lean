module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.SamplingCubeTranslation
import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set Metric

variable {b : ℕ} {V τ l₁ l₂ r : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p q v : StripPoint}

theorem h₀_pos (b : ℕ) : 0 < h₀ b := pow_pos (ε_pos b) _

def forwardSlope (b : ℕ) (P : StripPoint → ℝ) (q v : StripPoint) : ℝ :=
  (P (q + h₀ b • v) - P q) / h₀ b

structure CellSelection where
  vertex : StripPoint
  wBase : StripPoint
  kBase : StripPoint
  uBase : StripPoint

structure CellSelection.LiesIn (c : CellSelection) (b : ℕ) (S : Set StripPoint) : Prop where
  vertex : c.vertex ∈ S
  wEdge : c.wBase ∈ S ∧ c.wBase + h₀ b • ((1, 0, 0) : StripPoint) ∈ S
  kEdge : c.kBase ∈ S ∧ c.kBase + h₀ b • ((0, 1, 0) : StripPoint) ∈ S
  uEdge : c.uBase ∈ S ∧ c.uBase + h₀ b • ((0, 0, 1) : StripPoint) ∈ S

def CellSelection.data (c : CellSelection) (b : ℕ) (P : StripPoint → ℝ) : RowData :=
  (P c.vertex, forwardSlope b P c.wBase (1, 0, 0),
    forwardSlope b P c.kBase (0, 1, 0), forwardSlope b P c.uBase (0, 0, 1))

variable {c : CellSelection} {S S' : Set StripPoint}

theorem CellSelection.LiesIn.mono (hc : c.LiesIn b S) (h : S ⊆ S') : c.LiesIn b S' :=
  ⟨h hc.vertex, ⟨h hc.wEdge.1, h hc.wEdge.2⟩, ⟨h hc.kEdge.1, h hc.kEdge.2⟩,
    ⟨h hc.uEdge.1, h hc.uEdge.2⟩⟩

theorem CellSelection.LiesIn.data_congr {P P' : StripPoint → ℝ} (hc : c.LiesIn b S)
    (h : EqOn P P' S) : c.data b P = c.data b P' := by
  unfold CellSelection.data forwardSlope
  rw [h hc.vertex, h hc.wEdge.2, h hc.wEdge.1, h hc.kEdge.2, h hc.kEdge.1,
    h hc.uEdge.2, h hc.uEdge.1]

theorem exists_forwardSlope_sampledValue_near (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2)
    (he : q ∈ programBox b ∩ closedBall p (h₀ b) ∧
      q + h₀ b • v ∈ programBox b ∩ closedBall p (h₀ b)) :
    ∃ t ∈ Ioo 0 (h₀ b), q + t • v ∈ programBox b ∩ closedBall p (h₀ b) ∧
      forwardSlope b (sampledValue b Q) q v = fderiv ℝ (sampledValue b Q) (q + t • v) v := by
  have hh := h₀_pos b
  obtain ⟨t, ht, hx, hder⟩ := exists_sampledValue_slope hq hb hV₀ hV hh he.1.1 he.2.1
  refine ⟨t, ht, ⟨hx, ?_⟩, hder⟩
  have ht' : t / h₀ b ∈ Icc 0 1 := ⟨div_nonneg ht.1.le hh.le, (div_le_one hh).mpr ht.2.le⟩
  simpa only [smul_smul, div_mul_cancel₀ _ hh.ne'] using
    (convex_closedBall p (h₀ b)).add_smul_mem he.1.2 he.2.2 ht'

theorem norm_cellData_sampledValue_sub_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ programBox b)
    (hc : c.LiesIn b (programBox b ∩ closedBall p (h₀ b))) :
    ‖c.data b (sampledValue b Q) - valueSlopes (sampledValue b Q) p‖ ≤
      12 * B b * h₀ b / α b := by
  obtain ⟨_, _, hw, ew⟩ := exists_forwardSlope_sampledValue_near hq hb hV₀ hV hc.wEdge
  obtain ⟨_, _, hk, ek⟩ := exists_forwardSlope_sampledValue_near hq hb hV₀ hV hc.kEdge
  obtain ⟨_, _, hu, eu⟩ := exists_forwardSlope_sampledValue_near hq hb hV₀ hV hc.uEdge
  have near {x : StripPoint} (hx : x ∈ programBox b ∩ closedBall p (h₀ b)) :=
    norm_valueSlopes_sampledValue_sub_le hq hb hV₀ hV hx.1 hp (mem_closedBall_iff_norm.mp hx.2)
  simp only [CellSelection.data, ew, ek, eu, valueSlopes, norm_prod_le_iff,
    Prod.fst_sub, Prod.snd_sub] at near ⊢
  exact ⟨(near hc.vertex).1, (near hw).2.1, (near hk).2.2.1, (near hu).2.2.2⟩

theorem norm_roundedRowCoords_sub (p : StripPoint) (r : ℝ) :
    ‖(p.1, p.2.1, r) - trueRowCoords p‖ = |r - tanh p.2.2| := by
  simp [trueRowCoords, Prod.norm_def, Real.norm_eq_abs]

def cellRowError (b : ℕ) : ℝ :=
  ε b ^ 9 + 120 * B b * α b + 240 * B b * h₀ b / α b + 50 * B b * h₀ b

theorem samplingRows_cellData_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ programBox b)
    (hc : c.LiesIn b (programBox b ∩ closedBall p (h₀ b)))
    (hr : r ∈ Icc (-1) 1) (hr' : |r - tanh p.2.2| ≤ h₀ b)
    (hτ : |τ| = 1) (hl : l₁ ^ 2 + l₂ ^ 2 = 1) (hl₂ : 0 ≤ l₂) :
    samplingRows V τ l₁ l₂ (p.1, p.2.1, r) (c.data b (sampledValue b Q)) ≤
      (cellRowError b, cellRowError b) := by
  have ha := trueRowCoords_mem_rowBox (programBox_subset_foldedBox b hp)
  have ha' : (p.1, p.2.1, r) ∈ rowBox b := ⟨ha.1, ha.2.1, hr⟩
  have hd := (norm_roundedRowCoords_sub p r).trans_le hr'
  have hD := norm_valueSlopes_sampledValue_le hq hb hV₀ hV hp
  have hd' := norm_cellData_sampledValue_sub_le hq hb hV₀ hV hp hc
  have hV' : |V| ≤ 2 := abs_le.mpr ⟨by linarith only [hV₀], hV⟩
  have he : ε b ^ 9 + 120 * B b * α b + 50 * B b * h₀ b + 20 * (12 * B b * h₀ b / α b) =
      cellRowError b := by unfold cellRowError; ring
  simpa only [he] using samplingRows_le_of_near ha ha' hD hd hd' hV' hτ hl
    (samplingRows_sampledValue_le hq hb hV₀ hV hp hτ hl hl₂)

theorem cellData_rows_le (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ programBox b)
    (hc : c.LiesIn b (programBox b ∩ closedBall p (h₀ b)))
    (hr : r ∈ Icc (-1) 1) (hr' : |r - tanh p.2.2| ≤ h₀ b)
    (hτ : |τ| = 1) (hl : l₁ ^ 2 + l₂ ^ 2 = 1) (hl₂ : 0 ≤ l₂) :
    let D := c.data b (sampledValue b Q)
    (-rowG τ r D ≤ cellRowError b) ∧
      l₁ * stripX p.1 * rowV p.2.1 r D + l₂ * rowC τ p.1 (stripC p.1) p.2.1 r D -
        stripX p.1 * V ≤ cellRowError b := by
  have h := samplingRows_cellData_le hq hb hV₀ hV hp hc hr hr' hτ hl hl₂
  rw [samplingRows_of_le hp.1.2] at h
  exact h

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
