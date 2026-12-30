import DelaunayChains.LimitFigure.RunDisk
import DelaunayChains.LimitFigure.RunTemplates

namespace DelaunayChains.LimitFigure

open Real Set
open Complex (I)
open scoped ComplexConjugate

noncomputable section

def fanDisk : Disk := ⟨0, 1, zero_lt_one⟩

@[simp] theorem mem_fanCircle (z : ℂ) : toPt z ∈ fanDisk.circle ↔ ‖z‖ = 1 := by
  simp [Disk.mem_circle, fanDisk]

structure UnitFan where
  lo : ℝ
  hi : ℝ
  span : lo < hi
  apex : ℂ
  arc : ℝ → ℂ
  label : ℝ → ℝ
  tangent : ℝ → ℂ
  apex_unit : ‖apex‖ = 1
  arc_unit : ∀ s, ‖arc s‖ = 1
  velocity : ∀ s, HasDerivAt arc (tangent s) s
  speed : ∀ s, ‖tangent s‖ = 1
  label_deriv : ∀ s, HasDerivAt label 1 s
  simple : InjOn arc (Icc lo hi)
  ne_apex : ∀ s ∈ Icc lo hi, arc s ≠ apex
  label_le : ∀ s ∈ Icc lo hi, |label s| ≤ dist (arc s) apex

namespace UnitFan

variable (F : UnitFan)

def spoke (s : ℝ) : Set Pt := segment ℝ (toPt F.apex) (toPt (F.arc s))

theorem contacts (s : ℝ) :
    toPt F.apex ∈ fanDisk.circle ∧ toPt (F.arc s) ∈ fanDisk.circle := by
  simp only [mem_fanCircle, F.apex_unit, F.arc_unit, and_self]

theorem spoke_subset (s : ℝ) : F.spoke s ⊆ fanDisk.closedDisk :=
  (convex_closedBall _ _).segment_subset (Metric.sphere_subset_closedBall (F.contacts s).1)
    (Metric.sphere_subset_closedBall (F.contacts s).2)

theorem spoke_label {s : ℝ} (hs : s ∈ Icc F.lo F.hi) :
    |F.label s - 0| ≤ dist (toPt (F.arc s)) (toPt F.apex) := by
  rw [sub_zero, toPt.dist_map]
  exact F.label_le s hs

def sites : Set (ℂ × ℝ) :=
  insert (F.apex, 0) ((fun s => (F.arc s, F.label s)) '' Icc F.lo F.hi)

theorem spoke_sites {s : ℝ} (hs : s ∈ Icc F.lo F.hi) :
    (F.apex, 0) ∈ F.sites ∧ (F.arc s, F.label s) ∈ F.sites :=
  ⟨mem_insert _ _, mem_insert_of_mem _ ⟨s, hs, rfl⟩⟩

theorem isCompact_sites : IsCompact F.sites := by
  have ha : Continuous F.arc := continuous_iff_continuousAt.mpr fun s => (F.velocity s).continuousAt
  have hl : Continuous F.label :=
    continuous_iff_continuousAt.mpr fun s => (F.label_deriv s).continuousAt
  exact (isCompact_Icc.image (ha.prodMk hl)).insert _

theorem injOn_fst : InjOn Prod.fst F.sites := by
  rintro _ (rfl | ⟨s, hs, rfl⟩) _ (rfl | ⟨t, ht, rfl⟩) h
  · rfl
  · exact (F.ne_apex t ht h.symm).elim
  · exact (F.ne_apex s hs h).elim
  · rw [F.simple hs ht h]

end UnitFan

private theorem norm_chord {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    ‖2 * I * r * unitDir x‖ = 2 * r := by
  simp [abs_of_nonneg hr]

theorem injOn_unitDir {a b : ℝ} (h : b - a < 2 * π) : InjOn unitDir (Icc a b) := by
  have sep {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hlt : x < y) :
      unitDir y ≠ unitDir x := by
    have hp : 0 < sin ((y - x) / 2) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.1, hy.2])
    have hc := unitDir_chord ((y + x) / 2) ((y - x) / 2)
    rw [show (y + x) / 2 + (y - x) / 2 = y by ring,
      show (y + x) / 2 - (y - x) / 2 = x by ring] at hc
    apply dist_pos.mp
    rw [dist_eq_norm, hc, norm_chord hp.le]
    exact mul_pos two_pos hp
  intro x hx y hy he
  exact le_antisymm (le_of_not_gt fun hyx => sep hy hx hyx he)
    (le_of_not_gt fun hxy => sep hx hy hxy he.symm)

theorem hasDerivAt_Zf (s : ℝ) : HasDerivAt Zf (unitDir (-s)) s := by
  have hd := (hasDerivAt_unitDir (-s)).scomp s (hasDerivAt_neg' s)
  refine (hd.const_mul I).congr_deriv ?_
  simp [← mul_assoc]

theorem neg_mem_central {H s : ℝ} (hs : s ∈ Icc (-(2 * H)) (2 * H)) :
    -s ∈ Icc (-(2 * H)) (2 * H) := ⟨neg_le_neg hs.2, neg_le.mp hs.1⟩

theorem central_spoke_length (fig : LimitFigureBounds) {s : ℝ}
    (hs : s ∈ Icc (-(2 * fig.H)) (2 * fig.H)) :
    dist (Zf s) Qf = 2 * cos (s / 2) ∧ fig.H ≤ cos (s / 2) := by
  have ha : |s / 2| ≤ fig.H := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (show fig.H ≤ π by linarith [fig.hH_root.2.1, one_le_pi_div_two]) ha
  rw [cos_abs, fig.hH_root.2.2] at hc
  refine ⟨?_, hc⟩
  rw [dist_eq_norm, Zf_sub_Qf, norm_chord (fig.hH_root.1.le.trans hc)]

theorem central_spoke_label (fig : LimitFigureBounds) {s : ℝ}
    (hs : s ∈ Icc (-(2 * fig.H)) (2 * fig.H)) : |s| ≤ dist (Zf s) Qf := by
  obtain ⟨hd, hc⟩ := central_spoke_length fig hs
  rw [hd]
  exact (abs_le.mpr hs).trans (mul_le_mul_of_nonneg_left hc two_pos.le)

def centralFan (fig : LimitFigureBounds) : UnitFan where
  lo := -(2 * fig.H)
  hi := 2 * fig.H
  span := by linarith [fig.hH_root.1]
  apex := Qf
  arc := Zf
  label := id
  tangent s := unitDir (-s)
  apex_unit := by simp [Qf]
  arc_unit s := by simp [Zf]
  velocity := hasDerivAt_Zf
  speed s := norm_unitDir _
  label_deriv := hasDerivAt_id
  simple := by
    intro s hs t ht he
    apply neg_injective
    exact injOn_unitDir (by linarith [fig.hH_root.2.1, one_le_pi_div_two])
      (neg_mem_central hs) (neg_mem_central ht) (mul_left_cancel₀ Complex.I_ne_zero he)
  ne_apex := by
    intro s hs
    obtain ⟨hd, hc⟩ := central_spoke_length fig hs
    exact dist_pos.mp (hd.symm ▸ mul_pos two_pos (fig.hH_root.1.trans_le hc))
  label_le _ hs := central_spoke_label fig hs

def pointStar (z : ℂ) : ℂ := -conj z
def siteStar (z : ℂ × ℝ) : ℂ × ℝ := (pointStar z.1, -z.2)

@[simp] theorem pointStar_re (z : ℂ) : (pointStar z).re = -z.re := rfl

@[simp] theorem pointStar_im (z : ℂ) : (pointStar z).im = z.im := by simp [pointStar]

@[simp] theorem pointStar_pointStar (z : ℂ) : pointStar (pointStar z) = z := by
  simp [pointStar]

@[simp] theorem siteStar_siteStar (z : ℂ × ℝ) : siteStar (siteStar z) = z := by
  simp [siteStar]

@[simp] theorem dist_pointStar (z w : ℂ) : dist (pointStar z) (pointStar w) = dist z w := by
  rw [pointStar, pointStar, dist_neg_neg, Complex.dist_conj_conj]

@[simp] theorem pointStar_Qf : pointStar Qf = Qf := by simp [pointStar, Qf]

@[simp] theorem pointStar_Zf (s : ℝ) : pointStar (Zf s) = Zf (-s) := by
  simp [pointStar, Zf]

theorem central_reflection (fig : LimitFigureBounds) :
    siteStar '' (centralFan fig).sites = (centralFan fig).sites := by
  have h : MapsTo siteStar (centralFan fig).sites (centralFan fig).sites := by
    rintro _ (rfl | ⟨s, hs, rfl⟩)
    · exact Or.inl (show siteStar (Qf, 0) = (Qf, 0) by simp [siteStar])
    · exact Or.inr ⟨-s, neg_mem_central hs,
        show (Zf (-s), -s) = siteStar (Zf s, s) by simp [siteStar]⟩
  exact h.image_subset.antisymm fun z hz => ⟨_, h hz, siteStar_siteStar z⟩

theorem reflected_speed {z : ℝ → ℂ} {f : ℝ → ℝ} {v : ℂ} {d s : ℝ} {J : Set ℝ}
    (hz : HasDerivWithinAt z v J s) (hf : HasDerivWithinAt f d J s) (hv : ‖v‖ = d) :
    HasDerivWithinAt (fun x => pointStar (z x)) (pointStar v) J s ∧
    HasDerivWithinAt (fun x => -f x) (-d) J s ∧ ‖pointStar v‖ = |-d| :=
  ⟨(hasDerivWithinAt_conj hz).neg, hf.neg, by simp [pointStar, ← hv]⟩

theorem reflected_label {z w : ℂ} {a b : ℝ} (h : |a - b| ≤ dist z w) :
    |-a - -b| ≤ dist (pointStar z) (pointStar w) := by
  rwa [dist_pointStar, neg_sub_neg, abs_sub_comm]

theorem dist_unitDir_le {x y : ℝ} (hxy : x ≤ y) : dist (unitDir y) (unitDir x) ≤ y - x := by
  rw [dist_eq_norm]
  simpa only [one_mul] using norm_image_sub_le_of_norm_deriv_le_segment' (a := x) (b := y)
    (C := 1) (f' := fun s => I * unitDir s)
    (fun s _ => (hasDerivAt_unitDir s).hasDerivWithinAt) (by intro s _; simp) y ⟨hxy, le_rfl⟩

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem switch_arc_order : p.g - p.q < p.u - p.w ∧ p.u - p.w < p.g + p.q := by
  constructor
  · linarith only [p.switch_span, p.switchAngle.2.1]
  · unfold u
    linarith only [p.switchAngle.1]

theorem hasDerivAt_switchLabel (θ : ℝ) : HasDerivAt p.switchLabel 1 θ :=
  ((hasDerivAt_id' θ).sub_const (p.g - p.q)).sub_const (2 * sin p.q)

theorem switch_monotone :
    Monotone (fun θ => p.switchLabel θ + dist (unitDir θ) p.E) ∧
    Monotone (fun θ => p.switchLabel θ - dist (unitDir θ) p.E) := by
  have bound {x y : ℝ} (hxy : x ≤ y) :=
    abs_le.mp ((abs_dist_sub_le (unitDir y) (unitDir x) p.E).trans (dist_unitDir_le hxy))
  constructor <;> intro x y hxy <;> unfold switchLabel
  · linarith only [(bound hxy).1]
  · linarith only [(bound hxy).2]

theorem switch_spoke_start : p.switchLabel (p.g - p.q) + dist p.Bf p.E = 0 := by
  rw [p.switchLabel_start, dist_comm, dist_eq_norm, p.E_sub_Bf, norm_chord p.sin_q_pos.le,
    neg_add_cancel]

theorem switch_spoke_end : p.switchLabel (p.u - p.w) - dist p.Df p.E = 0 := by
  rw [p.switchLabel_end, dist_comm, dist_eq_norm, p.E_sub_Df, norm_chord p.sin_w_pos.le, sub_self]

theorem switch_spoke_label {θ : ℝ} (hθ : θ ∈ Icc (p.g - p.q) (p.u - p.w)) :
    |p.switchLabel θ| ≤ dist (unitDir θ) p.E := by
  have hl := p.switch_spoke_start.symm.le.trans (p.switch_monotone.1 hθ.1)
  have hu := (p.switch_monotone.2 hθ.2).trans p.switch_spoke_end.le
  exact abs_le.mpr ⟨neg_le_iff_add_nonneg.mpr hl, sub_nonpos.mp hu⟩

theorem switch_inj : InjOn unitDir (Icc (p.g - p.q) (p.g + p.q)) :=
  injOn_unitDir (by linarith only [p.q_mem.2])

def switchFan : UnitFan where
  lo := p.g - p.q
  hi := p.u - p.w
  span := p.switch_arc_order.1
  apex := p.E
  arc := unitDir
  label := p.switchLabel
  tangent θ := I * unitDir θ
  apex_unit := norm_unitDir _
  arc_unit := norm_unitDir
  velocity := hasDerivAt_unitDir
  speed θ := by simp
  label_deriv := p.hasDerivAt_switchLabel
  simple := p.switch_inj.mono (Icc_subset_Icc le_rfl p.switch_arc_order.2.le)
  ne_apex := by
    intro θ hθ he
    have hlt := hθ.2.trans_lt p.switch_arc_order.2
    exact hlt.ne (p.switch_inj ⟨hθ.1, hlt.le⟩ ⟨hθ.1.trans hlt.le, le_rfl⟩ he)
  label_le _ hθ := p.switch_spoke_label hθ

end RunTemplates

end

end DelaunayChains.LimitFigure
