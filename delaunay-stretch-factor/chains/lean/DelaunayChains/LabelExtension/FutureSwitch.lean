import DelaunayChains.LabelExtension.IncidentSwitch
import DelaunayChains.LabelExtension.PeriodMap
import DelaunayChains.LabelExtension.ReflectedProjection

noncomputable section

namespace DelaunayChains.LabelExtension.UnitPeriod

open Set Switch
open scoped InnerProductSpace

variable {N : LimitFigureBounds} (P : UnitPeriod N)

def laterSites (τ : Pt) (κ : ℝ) : Set Pt :=
  insert τ (⋃ l : ℕ, periodMap τ κ (l + 1) '' P.sites)

def forwardSites (τ : Pt) (κ : ℝ) : Set Pt :=
  insert τ (⋃ l : ℕ, periodMap τ κ l '' P.sites)

theorem forwardSites_eq (τ : Pt) (κ : ℝ) :
    P.forwardSites τ κ = P.sites ∪ P.laterSites τ κ := by
  have hid : periodMap τ κ 0 = id := funext (periodMap_zero τ κ)
  rw [forwardSites, laterSites, union_insert,
    ← union_iUnion_nat_succ (fun l => periodMap τ κ l '' P.sites), hid, image_id]

theorem periodMap_forwardSites (P : UnitPeriod N) (τ : Pt) (κ : ℝ) :
    periodMap τ κ 1 '' P.forwardSites τ κ = P.laterSites τ κ := by
  rw [forwardSites, laterSites, image_insert_eq, periodMap_tip, image_iUnion]
  simp only [image_image, ← periodMap_add, Nat.add_comm 1]

variable {P} {τ z X : Pt} {κ : ℝ} {l : ℕ}

theorem periodMap_mem_laterSites (hl : 1 ≤ l) (hz : z ∈ P.sites) :
    periodMap τ κ l z ∈ P.laterSites τ κ := by
  cases l with
  | zero => exact (Nat.not_succ_le_zero _ hl).elim
  | succ n => exact mem_insert_of_mem _ (mem_iUnion.mpr ⟨n, mem_image_of_mem _ hz⟩)

theorem later_cases (hX : X ∈ P.laterSites τ κ) :
    X = τ ∨ (∃ z ∈ P.sites, periodMap τ κ 1 z = X) ∨
      ∃ l : ℕ, 2 ≤ l ∧ ∃ z ∈ P.sites, periodMap τ κ l z = X := by
  rcases hX with rfl | hX
  · exact Or.inl rfl
  obtain ⟨l, hz⟩ := mem_iUnion.mp hX
  cases l with
  | zero => exact Or.inr (Or.inl hz)
  | succ n => exact Or.inr (Or.inr ⟨n + 2, Nat.le_add_left .., hz⟩)

namespace Tests

variable (h : P.Tests τ)
include h

theorem arc_inner_concave :
    ConcaveOn ℝ (Icc (startAngle N) (endAngle N)) (fun θ => ⟪normal θ, conjPt τ⟫_ℝ) := by
  apply concaveOn_normal_inner
  intro θ hθ
  have hz : normal θ ∈ P.sites := mem_insert_of_mem _ (Or.inl ⟨θ, hθ, rfl⟩)
  obtain ⟨hx, hy, he, _⟩ := h.site_bounds hz
  exact lt_trans (by norm_num)
    (h.tip.inner_lower hx.1 (hy.2.trans_lt he) (by norm_num) (by norm_num))

theorem arc_inner_gt (hz : z ∈ arc N) : 69 / 100 < ⟪z, conjPt τ⟫_ℝ := by
  obtain ⟨θ, hθ, rfl⟩ := hz
  have hB : 69 / 100 < ⟪normal (startAngle N), conjPt τ⟫_ℝ := by
    have hy : 839 / 1000 < -y (normal (startAngle N)) := by linarith only [h.fan.start_y_hi]
    rw [inner_conjPt, sub_eq_add_neg, ← neg_mul]
    exact lt_trans (by norm_num) (add_lt_add
      (mul_lt_mul_of_pos h.fan.start_x_lo h.tip.abscissa.1 (by norm_num) h.tip.x_pos)
      (mul_lt_mul_of_pos hy h.tip.ordinate.1 (by norm_num) h.tip.y_pos))
  have hD : 69 / 100 < ⟪normal (endAngle N), conjPt τ⟫_ℝ :=
    lt_trans (by norm_num)
      (h.tip.inner_lower h.fan.end_x_lo h.fan.end_y.2 (by norm_num) (by norm_num))
  have hle := hθ.1.trans hθ.2
  exact (lt_min hB hD).trans_le (h.arc_inner_concave.ge_on_segment
    (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) (by rwa [segment_eq_Icc hle]))

theorem reflected_projection (hz : z ∈ P.sites) :
    69 / 100 < ⟪z, conjPt τ⟫_ℝ ∧ ⟪τ, conjPt τ⟫_ℝ < 74 / 100 := by
  refine ⟨?_, h.tip.inner_self_conj_lt⟩
  obtain ⟨_, hy, he, _⟩ := h.site_bounds hz
  have hright (hx : 909 / 1000 < x z) : 69 / 100 < ⟪z, conjPt τ⟫_ℝ :=
    lt_trans (by norm_num)
      (h.tip.inner_lower hx (hy.2.trans_lt he) (by norm_num) (by norm_num))
  rcases hz with rfl | hz | ⟨p, hp, rfl⟩
  · exact hright h.fan.apex_x_lo
  · exact h.arc_inner_gt hz
  · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.mp hp
    apply hright
    cases i with
    | short => exact lt_trans (by norm_num) (h.run_bounds hs).short_x.1
    | long => exact (h.run_bounds hs).long_x.1

variable (hk : PeriodScaleBounds κ)
include hk

theorem first_norm_gt (hz : z ∈ P.sites) : 1 < ‖periodMap τ κ 1 z‖ := by
  have ht := h.tip.norm_bounds.1
  have ht₀ : 0 < ‖τ‖ := lt_trans (by norm_num) ht
  have hdrop : -(5 / 100) < ⟪z, conjPt τ⟫_ℝ - ⟪τ, conjPt τ⟫_ℝ := by
    linarith only [h.reflected_projection hz]
  calc
    1 < ‖τ‖ - (5 / 100 * κ) / ‖τ‖ := by
      have herr : (5 / 100 * κ) / ‖τ‖ < 22 / 10000 :=
        (div_lt_iff₀ ht₀).mpr (by linarith only [ht, hk.upper])
      linarith only [ht, herr]
    _ < ⟪τ, periodMap τ κ 1 z⟫_ℝ / ‖τ‖ := by
      rw [lt_div_iff₀' ht₀, mul_sub, mul_div_cancel₀ _ ht₀.ne', periodMap_one, map_sub,
        inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right, inner_sub_right,
        inner_conjPt_comm τ z]
      linarith only [mul_lt_mul_of_pos_left hdrop hk.pos]
    _ ≤ ‖periodMap τ κ 1 z‖ := (div_le_iff₀' ht₀).mpr (real_inner_le_norm ..)

theorem deep_norm_gt (hl : 2 ≤ l) (hz : z ∈ P.sites) : 1 < ‖periodMap τ κ l z‖ := by
  have hd := hk.dist_lt hl (h.site_bounds hz).2.2.2
  rw [dist_comm, dist_eq_norm] at hd
  calc
    1 < ‖τ‖ - κ ^ 2 * (13 / 10) := by
      linarith only [h.tip.norm_bounds.1, (sq_lt_sq₀ hk.pos.le (by norm_num)).mpr hk.upper]
    _ ≤ ‖periodMap τ κ l z‖ := by
      linarith only [hd, norm_sub_norm_le τ (periodMap τ κ l z)]

theorem later_power_pos (hX : X ∈ P.laterSites τ κ) : 0 < unitDisk.power X := by
  have hn : 1 < ‖X‖ := by
    rcases later_cases hX with rfl | ⟨z, hz, rfl⟩ | ⟨l, hl, z, hz, rfl⟩
    · exact lt_trans (by norm_num) h.tip.norm_bounds.1
    · exact h.first_norm_gt hk hz
    · exact h.deep_norm_gt hk hl hz
  rw [unitDisk_power, sub_pos]
  simpa only [one_pow] using (sq_lt_sq₀ zero_le_one (norm_nonneg X)).mpr hn

theorem forward_contacts :
    Disjoint unitDisk.openDisk (P.forwardSites τ κ) ∧
      unitDisk.closedDisk ∩ P.forwardSites τ κ = insert (apex N) (arc N) := by
  have hd : Disjoint unitDisk.closedDisk (P.laterSites τ κ) :=
    Set.disjoint_left.mpr fun _ hx hy =>
      (h.later_power_pos hk hy).not_ge ((Disk.power_nonpos_iff ..).mpr hx)
  rw [forwardSites_eq, Set.disjoint_union_right, inter_union_distrib_left, P.switch_contacts.2,
    hd.inter_eq, union_empty]
  exact ⟨⟨P.switch_contacts.1, hd.mono_left Metric.ball_subset_closedBall⟩, rfl⟩

theorem forward_power_nonneg (hX : X ∈ P.forwardSites τ κ) : 0 ≤ unitDisk.power X :=
  le_of_not_gt fun hn => Set.disjoint_left.mp (h.forward_contacts hk).1
    ((Disk.power_neg_iff ..).mp hn) hX

end Tests
end DelaunayChains.LabelExtension.UnitPeriod
