import DelaunayChains.LimitFigure.Placements
import DelaunayChains.LimitFigure.FanSpokes
import DelaunayChains.LimitFigure.RunSiteSeparation

namespace DelaunayChains.LimitFigure

open Set

noncomputable section

def mapPt (f : ℂ → ℂ) (a : Pt) : Pt := toPt (f (toPt.symm a))

@[simp] theorem mapPt_toPt (f : ℂ → ℂ) (z : ℂ) : mapPt f (toPt z) = toPt (f z) := by
  rw [mapPt, toPt.symm_apply_apply]

private theorem image_segments_of_dist {f : Pt → Pt} {r : ℝ}
    (hf : ∀ a b, dist (f a) (f b) = r * dist a b) (a b : Pt) :
    f '' segment ℝ a b = segment ℝ (f a) (f b) ∧
    f '' openSegment ℝ a b = openSegment ℝ (f a) (f b) := by
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      f (AffineMap.lineMap a b t) = AffineMap.lineMap (f a) (f b) t := by
    apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
    · rw [hf, hf, dist_left_lineMap, Real.norm_of_nonneg ht.1, mul_left_comm]
    · rw [hf, hf, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), mul_left_comm]
  simp only [segment_eq_image_lineMap, openSegment_eq_image_lineMap, image_image]
  exact ⟨image_congr h, image_congr (fun t ht => h t (Ioo_subset_Icc_self ht))⟩

theorem dist_mapPt_pointStar (a b : Pt) :
    dist (mapPt pointStar a) (mapPt pointStar b) = dist a b := by
  rw [mapPt, mapPt, toPt.dist_map, dist_pointStar, toPt.symm.dist_map]

theorem pointStar_segments (a b : Pt) :
    mapPt pointStar '' segment ℝ a b = segment ℝ (mapPt pointStar a) (mapPt pointStar b) ∧
    mapPt pointStar '' openSegment ℝ a b = openSegment ℝ (mapPt pointStar a) (mapPt pointStar b) :=
  image_segments_of_dist (r := 1) (fun _ _ => by rw [dist_mapPt_pointStar, one_mul]) a b

def diskStar (D : Disk) : Disk :=
  ⟨mapPt pointStar D.center, D.radius, D.radius_pos⟩

@[simp] theorem diskStar_center (D : Disk) : (diskStar D).center = mapPt pointStar D.center := rfl

@[simp] theorem diskStar_radius (D : Disk) : (diskStar D).radius = D.radius := rfl

@[simp] theorem diskStar_diskStar (D : Disk) : diskStar (diskStar D) = D := by
  cases D
  simp [diskStar, mapPt]

@[simp] theorem diskStar_fanDisk : diskStar fanDisk = fanDisk := by
  simp [diskStar, mapPt, pointStar, fanDisk]

theorem dist_diskStar_center (D : Disk) (z : ℂ) :
    dist (toPt (pointStar z)) (diskStar D).center = dist (toPt z) D.center := by
  rw [diskStar_center, ← mapPt_toPt, dist_mapPt_pointStar]

@[simp] theorem power_diskStar (D : Disk) (z : ℂ) :
    (diskStar D).power (toPt (pointStar z)) = D.power (toPt z) := by
  rw [Disk.power, dist_diskStar_center]
  rfl

@[simp] theorem mem_diskStar_circle (D : Disk) (z : ℂ) :
    toPt (pointStar z) ∈ (diskStar D).circle ↔ toPt z ∈ D.circle := by
  rw [← Disk.power_eq_zero_iff, power_diskStar, Disk.power_eq_zero_iff]

@[simp] theorem mem_diskStar_openDisk (D : Disk) (z : ℂ) :
    toPt (pointStar z) ∈ (diskStar D).openDisk ↔ toPt z ∈ D.openDisk := by
  rw [← Disk.power_neg_iff, power_diskStar, Disk.power_neg_iff]

@[simp] theorem mem_diskStar_closedDisk (D : Disk) (z : ℂ) :
    toPt (pointStar z) ∈ (diskStar D).closedDisk ↔ toPt z ∈ D.closedDisk := by
  rw [← Disk.power_nonpos_iff, power_diskStar, Disk.power_nonpos_iff]

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig)

theorem dist_mapPt_place (l : ℕ) (a b : Pt) :
    dist (mapPt (p.place l) a) (mapPt (p.place l) b) = p.scale l * dist a b := by
  rw [mapPt, mapPt, toPt.dist_map, p.dist_place, toPt.symm.dist_map]

theorem place_segments (l : ℕ) (a b : Pt) :
    mapPt (p.place l) '' segment ℝ a b =
      segment ℝ (mapPt (p.place l) a) (mapPt (p.place l) b) ∧
    mapPt (p.place l) '' openSegment ℝ a b =
      openSegment ℝ (mapPt (p.place l) a) (mapPt (p.place l) b) :=
  image_segments_of_dist (p.dist_mapPt_place l) a b

def placeDisk (l : ℕ) (D : Disk) : Disk :=
  ⟨mapPt (p.place l) D.center, p.scale l * D.radius, mul_pos (p.scale_pos l) D.radius_pos⟩

@[simp] theorem placeDisk_center (l : ℕ) (D : Disk) :
    (p.placeDisk l D).center = mapPt (p.place l) D.center := rfl

theorem dist_placeDisk_center (l : ℕ) (D : Disk) (z : ℂ) :
    dist (toPt (p.place l z)) (p.placeDisk l D).center = p.scale l * dist (toPt z) D.center := by
  rw [p.placeDisk_center, ← mapPt_toPt, p.dist_mapPt_place]

@[simp] theorem placeDisk_radius (l : ℕ) (D : Disk) :
    (p.placeDisk l D).radius = p.scale l * D.radius := rfl

theorem power_placeDisk (l : ℕ) (D : Disk) (z : ℂ) :
    (p.placeDisk l D).power (toPt (p.place l z)) = p.scale l ^ 2 * D.power (toPt z) := by
  rw [Disk.power, p.dist_placeDisk_center, p.placeDisk_radius, mul_pow, mul_pow, ← mul_sub,
    Disk.power]

@[simp] theorem mem_placeDisk_circle (l : ℕ) (D : Disk) (z : ℂ) :
    toPt (p.place l z) ∈ (p.placeDisk l D).circle ↔ toPt z ∈ D.circle := by
  rw [Disk.mem_circle, p.dist_placeDisk_center, p.placeDisk_radius,
    mul_right_inj' (p.scale_pos l).ne', Disk.mem_circle]

@[simp] theorem mem_placeDisk_openDisk (l : ℕ) (D : Disk) (z : ℂ) :
    toPt (p.place l z) ∈ (p.placeDisk l D).openDisk ↔ toPt z ∈ D.openDisk := by
  rw [Disk.mem_openDisk, p.dist_placeDisk_center, p.placeDisk_radius,
    mul_lt_mul_iff_right₀ (p.scale_pos l), Disk.mem_openDisk]

@[simp] theorem mem_placeDisk_closedDisk (l : ℕ) (D : Disk) (z : ℂ) :
    toPt (p.place l z) ∈ (p.placeDisk l D).closedDisk ↔ toPt z ∈ D.closedDisk := by
  rw [Disk.mem_closedDisk, p.dist_placeDisk_center, p.placeDisk_radius,
    mul_le_mul_iff_right₀ (p.scale_pos l), Disk.mem_closedDisk]

end RunTemplates

structure IsLabeledChord (D : Disk) (a b : ℂ × ℝ) : Prop where
  left_mem : toPt a.1 ∈ D.circle
  right_mem : toPt b.1 ∈ D.circle
  ne : a.1 ≠ b.1
  label_le : |a.2 - b.2| ≤ dist (toPt a.1) (toPt b.1)

namespace IsLabeledChord

theorem of_length {D : Disk} {z w : ℂ} {A B d : ℝ}
    (hc : toPt z ∈ D.circle ∧ toPt w ∈ D.circle) (hd : 0 < d)
    (he : dist z w = d ∧ |A - B| = d) : IsLabeledChord D (z, A) (w, B) := by
  refine ⟨hc.1, hc.2, dist_pos.mp (he.1.symm ▸ hd), ?_⟩
  simp only [toPt.dist_map, he.1, he.2, le_refl]

variable {D : Disk} {a b : ℂ × ℝ} (h : IsLabeledChord D a b)

include h

theorem symm : IsLabeledChord D b a := by
  refine ⟨h.right_mem, h.left_mem, h.ne.symm, ?_⟩
  rw [abs_sub_comm, dist_comm]
  exact h.label_le

theorem segment_subset : segment ℝ (toPt a.1) (toPt b.1) ⊆ D.closedDisk :=
  (convex_closedBall _ _).segment_subset (Metric.sphere_subset_closedBall h.left_mem)
    (Metric.sphere_subset_closedBall h.right_mem)

theorem openSegment_subset : openSegment ℝ (toPt a.1) (toPt b.1) ⊆ D.openDisk :=
  openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall h.left_mem)
    (Metric.sphere_subset_closedBall h.right_mem) (toPt.injective.ne h.ne)

theorem reflected : IsLabeledChord (diskStar D) (siteStar a) (siteStar b) := by
  refine ⟨(mem_diskStar_circle _ _).mpr h.left_mem, (mem_diskStar_circle _ _).mpr h.right_mem,
    (Function.Involutive.injective pointStar_pointStar).ne h.ne, ?_⟩
  simp only [siteStar, toPt.dist_map]
  exact reflected_label (by simpa only [toPt.dist_map] using h.label_le)

theorem place {fig : LimitFigureBounds} (p : RunTemplates fig) (l : ℕ) :
    IsLabeledChord (p.placeDisk l D) (p.placeSite l a) (p.placeSite l b) := by
  refine ⟨(p.mem_placeDisk_circle l _ _).mpr h.left_mem,
    (p.mem_placeDisk_circle l _ _).mpr h.right_mem, ?_, ?_⟩
  · apply dist_pos.mp
    rw [RunTemplates.placeSite, RunTemplates.placeSite, p.dist_place]
    exact mul_pos (p.scale_pos l) (dist_pos.mpr h.ne)
  · simp only [RunTemplates.placeSite, toPt.dist_map]
    exact p.place_label_le l (by simpa only [toPt.dist_map] using h.label_le)

end IsLabeledChord

theorem reflected_chord_label {z w : ℂ} {A B d : ℝ} (h : dist z w = d ∧ |A - B| = d) :
    dist (pointStar z) (pointStar w) = d ∧ |-A - -B| = d := by
  rw [dist_pointStar, neg_sub_neg, abs_sub_comm]
  exact h

theorem UnitFan.spoke_chord (F : UnitFan) {s : ℝ} (hs : s ∈ Icc F.lo F.hi) :
    IsLabeledChord fanDisk (F.apex, 0) (F.arc s, F.label s) := by
  refine ⟨(F.contacts s).1, (F.contacts s).2, (F.ne_apex s hs).symm, ?_⟩
  rw [abs_sub_comm, dist_comm]
  exact F.spoke_label hs

namespace RunTemplates

variable {fig : LimitFigureBounds} (p : RunTemplates fig) {x θ : ℝ}

def MDisk (hx : x ∈ Icc (-fig.H) p.g) : Disk := p.isRun_M.disk toPt hx

@[simp] theorem MDisk_center (hx : x ∈ Icc (-fig.H) p.g) :
    (p.MDisk hx).center = toPt (p.M.center x) := rfl

@[simp] theorem MDisk_radius (hx : x ∈ Icc (-fig.H) p.g) :
    (p.MDisk hx).radius = p.M.radius x := rfl

theorem M_chord (hx : x ∈ Icc (-fig.H) p.g) :
    IsLabeledChord (p.MDisk hx) (p.M.A x, p.M.FA x) (p.M.Y x, p.M.FY x) :=
  .of_length (p.isRun_M.contacts toPt hx) (mul_pos two_pos (p.isRun_M.positive x hx))
    (p.isRun_M.chord_label hx)

def UDisk (hx : x ∈ Icc p.j p.g) : Disk :=
  p.isRun_U.disk (Complex.conjLIE.trans toPt) hx

@[simp] theorem UDisk_center (hx : x ∈ Icc p.j p.g) :
    (p.UDisk hx).center = toPt (p.oU x) := rfl

@[simp] theorem UDisk_radius (hx : x ∈ Icc p.j p.g) :
    (p.UDisk hx).radius = p.U.radius x := rfl

theorem U_chord_label (hx : x ∈ Icc p.j p.g) :
    dist (p.AU x) (p.YU x) = 2 * p.U.h x ∧ |p.U.FA x - p.U.FY x| = 2 * p.U.h x := by
  rw [AU, YU, Complex.dist_conj_conj]
  exact p.isRun_U.chord_label hx

theorem U_chord (hx : x ∈ Icc p.j p.g) :
    IsLabeledChord (p.UDisk hx) (p.AU x, p.U.FA x) (p.YU x, p.U.FY x) :=
  .of_length (p.isRun_U.contacts (Complex.conjLIE.trans toPt) hx)
    (mul_pos two_pos (p.isRun_U.positive x hx)) (p.U_chord_label hx)

def switchDisk (l : ℕ) : Disk := p.placeDisk l fanDisk
def placedUDisk (l : ℕ) (hx : x ∈ Icc p.j p.g) : Disk := p.placeDisk l (p.UDisk hx)

@[simp] theorem switchDisk_center (l : ℕ) :
    (p.switchDisk l).center = toPt (p.place l 0) := by
  simp [switchDisk, mapPt, fanDisk]

@[simp] theorem switchDisk_radius (l : ℕ) : (p.switchDisk l).radius = p.scale l := by
  rw [switchDisk, p.placeDisk_radius, fanDisk, mul_one]

@[simp] theorem placedUDisk_center (l : ℕ) (hx : x ∈ Icc p.j p.g) :
    (p.placedUDisk l hx).center = toPt (p.place l (p.oU x)) := by
  rw [placedUDisk, p.placeDisk_center, p.UDisk_center, mapPt_toPt]

@[simp] theorem placedUDisk_radius (l : ℕ) (hx : x ∈ Icc p.j p.g) :
    (p.placedUDisk l hx).radius = p.scale l * p.U.radius x := rfl

theorem placedSwitch_spoke (l : ℕ) (hθ : θ ∈ Icc (p.g - p.q) (p.u - p.w)) :
    IsLabeledChord (p.switchDisk l) (p.placeSite l (p.E, 0))
      (p.placeSite l (unitDir θ, p.switchLabel θ)) :=
  (p.switchFan.spoke_chord hθ).place p l

theorem placedU_chord (l : ℕ) (hx : x ∈ Icc p.j p.g) :
    IsLabeledChord (p.placedUDisk l hx) (p.placeSite l (p.AU x, p.U.FA x))
      (p.placeSite l (p.YU x, p.U.FY x)) :=
  (p.U_chord hx).place p l

theorem placedU_chord_label (l : ℕ) (hx : x ∈ Icc p.j p.g) :
    dist (p.place l (p.AU x)) (p.place l (p.YU x)) = p.scale l * (2 * p.U.h x) ∧
    |p.placeLabel l (p.U.FA x) - p.placeLabel l (p.U.FY x)| = p.scale l * (2 * p.U.h x) := by
  rw [p.dist_place, p.abs_placeLabel_sub, (p.U_chord_label hx).1, (p.U_chord_label hx).2]
  exact ⟨rfl, rfl⟩

theorem M_start_spoke :
    IsLabeledChord fanDisk (p.M.A (-fig.H), p.M.FA (-fig.H))
      (p.M.Y (-fig.H), p.M.FY (-fig.H)) := by
  rw [p.M_initial.2.1, p.M_initial.2.2, p.M_long_initial.1, p.M_long_initial.2]
  exact ((centralFan fig).spoke_chord (right_mem_Icc.mpr (centralFan fig).span.le)).symm

theorem M_end_spoke :
    IsLabeledChord (p.switchDisk 0) (p.M.A p.g, p.M.FA p.g) (p.M.Y p.g, p.M.FY p.g) := by
  rw [p.M_join.1, p.M_join.2]
  exact p.placedSwitch_spoke 0 (left_mem_Icc.mpr p.switch_arc_order.1.le)

theorem U_start_spoke (l : ℕ) :
    IsLabeledChord (p.switchDisk l) (p.placeSite l (p.AU p.j, p.U.FA p.j))
      (p.placeSite l (p.YU p.j, p.U.FY p.j)) := by
  rw [(p.U_start_join l).1, (p.U_start_join l).2]
  exact (p.placedSwitch_spoke l (right_mem_Icc.mpr p.switch_arc_order.1.le)).symm

theorem U_end_spoke (l : ℕ) :
    IsLabeledChord (p.switchDisk (l + 1)) (p.placeSite l (p.AU p.g, p.U.FA p.g))
      (p.placeSite l (p.YU p.g, p.U.FY p.g)) := by
  rw [(p.U_join l).1, (p.U_join l).2]
  exact p.placedSwitch_spoke (l + 1) (left_mem_Icc.mpr p.switch_arc_order.1.le)

def MSites : Set (ℂ × ℝ) :=
  p.M.sites (LinearIsometryEquiv.refl ℝ ℂ) (-fig.H) p.g

def USites : Set (ℂ × ℝ) := p.U.sites Complex.conjLIE p.j p.g

def periodSites : Set (ℂ × ℝ) := p.switchFan.sites ∪ p.USites

def levelSites (l : ℕ) : Set (ℂ × ℝ) := p.placeSite l '' p.periodSites

def periodsWithTip : Set (ℂ × ℝ) := insert (p.T, p.L) (⋃ l, p.levelSites l)

def armSites : Set (ℂ × ℝ) := p.MSites ∪ p.periodsWithTip

theorem injOn_fst_MSites : InjOn Prod.fst p.MSites :=
  p.isRun_M.injOn_fst_sites fig p.M_subset_anchor p.hC (fun _ _ => rfl)
    (LinearIsometryEquiv.refl ℝ ℂ)

theorem injOn_fst_USites : InjOn Prod.fst p.USites :=
  p.isRun_U.injOn_fst_sites fig (p.U_subset_M.trans p.M_subset_anchor) p.hC
    (fun _ _ => rfl) Complex.conjLIE

theorem MDisk_contacts_iff {s : ℝ} {b : ℂ × ℝ} (hs : s ∈ Icc (-fig.H) p.g)
    (hb : b ∈ p.MSites) :
    toPt b.1 ∈ (p.MDisk hs).closedDisk ↔
      b = (p.M.A s, p.M.FA s) ∨ b = (p.M.Y s, p.M.FY s) :=
  p.isRun_M.disk_contacts_iff fig p.M_subset_anchor p.hC (fun _ _ => rfl)
    (LinearIsometryEquiv.refl ℝ ℂ) hs hb

theorem UDisk_contacts_iff {s : ℝ} {b : ℂ × ℝ} (hs : s ∈ Icc p.j p.g) (hb : b ∈ p.USites) :
    toPt b.1 ∈ (p.UDisk hs).closedDisk ↔
      b = (p.AU s, p.U.FA s) ∨ b = (p.YU s, p.U.FY s) :=
  p.isRun_U.disk_contacts_iff fig (p.U_subset_M.trans p.M_subset_anchor) p.hC
    (fun _ _ => rfl) Complex.conjLIE hs hb

end RunTemplates

end

end DelaunayChains.LimitFigure
