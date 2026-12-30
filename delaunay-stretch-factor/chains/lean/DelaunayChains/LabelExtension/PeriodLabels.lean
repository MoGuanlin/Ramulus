import DelaunayChains.LabelExtension.FiniteLabels

noncomputable section

namespace DelaunayChains.LabelExtension

open Filter Real Set Topology

def periodLabel (L κ : ℝ) (l : ℕ) (b : ℝ) : ℝ := L + κ ^ l * (b - L)

@[simp] theorem periodLabel_zero (L κ b : ℝ) : periodLabel L κ 0 b = b := by
  simp [periodLabel]

@[simp] theorem periodLabel_tip (L κ : ℝ) (l : ℕ) : periodLabel L κ l L = L := by
  simp [periodLabel]

theorem periodLabel_add (L κ : ℝ) (m l : ℕ) (b : ℝ) :
    periodLabel L κ (m + l) b = periodLabel L κ m (periodLabel L κ l b) := by
  rw [periodLabel, periodLabel, periodLabel, add_sub_cancel_left, pow_add, mul_assoc]

theorem dist_periodLabel {κ : ℝ} (hk : 0 ≤ κ) (L : ℝ) (l : ℕ) (b c : ℝ) :
    dist (periodLabel L κ l b) (periodLabel L κ l c) = κ ^ l * dist b c := by
  rw [Real.dist_eq, periodLabel, periodLabel, add_sub_add_left_eq_sub, ← mul_sub,
    sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (pow_nonneg hk l), Real.dist_eq]

theorem isCompact_insert_iUnion_of_tendstoUniformlyOn
    {α β : Type*} [TopologicalSpace α] [MetricSpace β] {S : Set α} {p : β}
    {f : ℕ → α → β} (hs : IsCompact S) (hc : ∀ l, ContinuousOn (f l) S)
    (ht : TendstoUniformlyOn f (fun _ => p) atTop S) :
    IsCompact (insert p (⋃ l, f l '' S)) := by
  refine isCompact_iff_isSeqCompact.mpr ?_
  intro u hu
  by_cases hr : ∃ l, ∃ᶠ n in atTop, u n ∈ f l '' S
  · obtain ⟨l, hl⟩ := hr
    obtain ⟨a, ha, hφ⟩ := (hs.image_of_continuousOn (hc l)).tendsto_subseq' hl
    exact ⟨a, mem_insert_of_mem _ (mem_iUnion.mpr ⟨l, ha⟩), hφ⟩
  refine ⟨p, mem_insert .., id, strictMono_id, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨m, hm⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp ht ε hε)
  have htail : ∀ᶠ n in atTop, ∀ l ∈ Iio m, u n ∉ f l '' S :=
    (finite_Iio m).eventually_all.mpr fun l _ => not_frequently.mp fun hl => hr ⟨l, hl⟩
  filter_upwards [htail] with n hn
  change dist (u n) p < ε
  rcases hu n with he | hx
  · rwa [he, dist_self]
  obtain ⟨l, hl⟩ := mem_iUnion.mp hx
  have hml : m ≤ l := le_of_not_gt fun hlt => hn l hlt hl
  obtain ⟨z, hz, he⟩ := hl
  rw [← he, dist_comm]
  exact hm l hml z hz

namespace PieceLabel

variable {A : Set (Pt × ℝ)} {S : Set Pt} (hc : IsCompact A) (hi : InjOn Prod.fst A)
  (hs : Prod.fst '' A = S)

def ofGraph : PieceLabel S :=
  hs ▸ ofParam hc continuous_fst.continuousOn hi continuous_snd.continuousOn

theorem ofGraph_apply {a : Pt × ℝ} (ha : a ∈ A) : (ofGraph hc hi hs).val a.1 = a.2 := by
  subst S
  exact ofParam_apply hc continuous_fst.continuousOn hi continuous_snd.continuousOn ha

end PieceLabel

namespace UnitPeriod

variable {N : LimitFigureBounds} (P : UnitPeriod N)
  (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star))) {τ d z w : Pt} {κ : ℝ} {l m : ℕ}

def increment : ℝ := G.value P.U.g

def tipLabel (κ : ℝ) : ℝ := P.increment G / (1 - κ)

theorem periodLabel_one (hk : PeriodScaleBounds κ) (b : ℝ) :
    periodLabel (P.tipLabel G κ) κ 1 b = P.increment G + κ * b := by
  have he : (1 - κ) * P.tipLabel G κ = P.increment G :=
    mul_div_cancel₀ _ (sub_pos.mpr hk.lt_one).ne'
  rw [periodLabel, pow_one]
  linarith only [he]

namespace Tests

variable {P} (h : P.Tests τ)

def labeledLevel (κ : ℝ) (l : ℕ) (z : Pt) : Pt × ℝ :=
  (periodMap τ κ l z, periodLabel (P.tipLabel G κ) κ l ((h.label G).val z))

def forwardGraph (κ : ℝ) : Set (Pt × ℝ) :=
  insert (τ, P.tipLabel G κ) (⋃ l, h.labeledLevel G κ l '' P.sites)

theorem continuousOn_labeledLevel (κ : ℝ) (l : ℕ) :
    ContinuousOn (h.labeledLevel G κ l) P.sites := by
  unfold labeledLevel periodMap periodLabel
  have hc := (h.label G).continuousOn
  fun_prop

theorem fst_forwardGraph (κ : ℝ) :
    Prod.fst '' h.forwardGraph G κ = P.forwardSites τ κ := by
  simp only [forwardGraph, forwardSites, image_insert_eq, image_iUnion, image_image, labeledLevel]

variable (hk : PeriodScaleBounds κ)
include hk

theorem dist_labeledLevel_tip (l : ℕ) (z : Pt) :
    dist (h.labeledLevel G κ l z) (τ, P.tipLabel G κ) =
      κ ^ l * dist (z, (h.label G).val z) (τ, P.tipLabel G κ) := by
  simp only [labeledLevel, Prod.dist_eq, dist_periodMap_tip hk.pos.le,
    mul_max_of_nonneg _ _ (pow_nonneg hk.pos.le l)]
  rw [← dist_periodLabel hk.pos.le (P.tipLabel G κ) l, periodLabel_tip]

theorem tendstoUniformlyOn_labeledLevel :
    TendstoUniformlyOn (h.labeledLevel G κ) (fun _ => (τ, P.tipLabel G κ)) atTop P.sites := by
  have hc := (h.label G).compact.image_of_continuousOn
    (continuousOn_id.prodMk (h.label G).continuousOn)
  obtain ⟨C, hC⟩ := hc.isBounded.subset_closedBall (τ, P.tipLabel G κ)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hk.pos.le hk.lt_one).mul_const C
  rw [zero_mul] at ht
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with l hl z hz
  rw [dist_comm, h.dist_labeledLevel_tip G hk]
  exact (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hC (mem_image_of_mem _ hz)))
    (pow_nonneg hk.pos.le l)).trans_lt hl

theorem compact_forwardGraph : IsCompact (h.forwardGraph G κ) :=
  isCompact_insert_iUnion_of_tendstoUniformlyOn (h.label G).compact
    (h.continuousOn_labeledLevel G κ) (h.tendstoUniformlyOn_labeledLevel G hk)

variable (hj : P.Joins τ d κ)
include hj

theorem labeledLevel_eq_of_lt (hlm : l < m) (hz : z ∈ P.sites) (hw : w ∈ P.sites)
    (he : periodMap τ κ l z = periodMap τ κ m w) :
    h.labeledLevel G κ l z = h.labeledLevel G κ m w := by
  refine Prod.ext he ?_
  obtain ⟨rfl, i, rfl, rfl⟩ := (h.level_eq_iff_of_lt hk hj hlm hz hw).mp he
  simp only [labeledLevel, h.label_end G hj hk.pos, periodLabel_add, P.periodLabel_one G hk,
    increment]

theorem injOn_fst_forwardGraph : InjOn Prod.fst (h.forwardGraph G κ) := by
  have ht : τ ∉ Prod.fst '' (⋃ l, h.labeledLevel G κ l '' P.sites) := by
    simp only [image_iUnion, image_image, labeledLevel, mem_iUnion, not_exists]
    exact h.tip_notMem_level hk
  refine (injOn_insert (fun ha => ht (mem_image_of_mem _ ha))).mpr ⟨?_, ht⟩
  intro a ha b hb he
  obtain ⟨l, z, hz, rfl⟩ := mem_iUnion.mp ha
  obtain ⟨m, w, hw, rfl⟩ := mem_iUnion.mp hb
  rcases lt_trichotomy l m with hlt | rfl | hgt
  · exact h.labeledLevel_eq_of_lt G hk hj hlt hz hw he
  · rw [periodMap_injective hk.pos τ l he]
  · exact (h.labeledLevel_eq_of_lt G hk hj hgt hw hz he.symm).symm

def forwardLabel : PieceLabel (P.forwardSites τ κ) :=
  PieceLabel.ofGraph (h.compact_forwardGraph G hk) (h.injOn_fst_forwardGraph G hk hj)
    (h.fst_forwardGraph G κ)

theorem forwardLabel_tip : (h.forwardLabel G hk hj).val τ = P.tipLabel G κ :=
  PieceLabel.ofGraph_apply _ _ _ (mem_insert (τ, P.tipLabel G κ) _)

theorem forwardLabel_level (l : ℕ) (hz : z ∈ P.sites) :
    (h.forwardLabel G hk hj).val (periodMap τ κ l z) =
      periodLabel (P.tipLabel G κ) κ l ((h.label G).val z) := by
  have ha : h.labeledLevel G κ l z ∈ h.forwardGraph G κ :=
    mem_insert_of_mem _ (mem_iUnion.mpr ⟨l, mem_image_of_mem _ hz⟩)
  exact PieceLabel.ofGraph_apply _ _ _ ha

theorem forwardLabel_unit : EqOn (h.forwardLabel G hk hj).val (h.label G).val P.sites := by
  intro z hz
  simpa only [periodMap_zero, periodLabel_zero] using h.forwardLabel_level G hk hj 0 hz

end Tests
end UnitPeriod
end DelaunayChains.LabelExtension
