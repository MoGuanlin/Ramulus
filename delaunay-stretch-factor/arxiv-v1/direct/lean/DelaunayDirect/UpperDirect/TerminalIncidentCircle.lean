module

public import DelaunayDirect.UpperDirect.TerminalCrossings
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open EuclideanGeometry Set
open scoped RealInnerProductSpace EuclideanSpace

namespace TerminalRefinement

section Plane

variable {A B Q Y n : Point}

theorem inner_sub_eq_zero_iff_mem_line (hab : A ≠ B) (hn : n ≠ 0) (hb : ⟪n, B - A⟫ = 0) :
    ⟪n, Y - A⟫ = 0 ↔ Y ∈ line[ℝ, A, B] := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ A B) Y,
    direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub, vsub_eq_sub]
  refine ⟨fun hy => Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hn
    (sub_ne_zero.mpr hab.symm) hy hb, fun hy => ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy
  rw [← hr, real_inner_smul_right, hb, mul_zero]

theorem exists_normal_toward (hab : A ≠ B) (hq : Q ∉ line[ℝ, A, B]) :
    ∃ n : Point, ⟪n, B - A⟫ = 0 ∧ 0 < ⟪n, Q - A⟫ := by
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  let v := o.rightAngleRotation (B - A)
  have hv : v ≠ 0 := (map_ne_zero_iff _ o.rightAngleRotation.injective).mpr
    (sub_ne_zero.mpr hab.symm)
  have hb : ⟪v, B - A⟫ = 0 := o.inner_rightAngleRotation_self _
  refine ⟨⟪v, Q - A⟫ • v, ?_, ?_⟩
  · rw [real_inner_smul_left, hb, mul_zero]
  · rw [real_inner_smul_left, mul_self_pos]
    exact (inner_sub_eq_zero_iff_mem_line hab hv hb).not.mpr hq

theorem sSameSide_iff_inner_pos (hab : A ≠ B) (hb : ⟪n, B - A⟫ = 0)
    (hq : 0 < ⟪n, Q - A⟫) :
    line[ℝ, A, B].SSameSide Y Q ↔ 0 < ⟪n, Y - A⟫ := by
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hq
  have hzero (P : Point) := inner_sub_eq_zero_iff_mem_line (Y := P) hab hn hb
  have ho := (hzero Q).not.mp hq.ne'
  have ha := left_mem_affineSpan_pair ℝ A B
  constructor
  · intro h
    have hm : Y ∈ {P | line[ℝ, A, B].SSameSide Q P} := h.symm
    rw [AffineSubspace.setOfPred_sSameSide_eq_image2 ho ha] at hm
    obtain ⟨r, hr, P, hp, rfl⟩ := hm
    dsimp only
    rw [vadd_eq_add, vsub_eq_sub, add_sub_assoc, inner_add_right, (hzero P).mpr hp,
      add_zero, real_inner_smul_right]
    exact mul_pos hr hq
  · intro hy
    let r := ⟪n, Y - A⟫ / ⟪n, Q - A⟫
    have hp : Y - r • (Q - A) ∈ line[ℝ, A, B] := by
      rw [← hzero, sub_right_comm, inner_sub_right, real_inner_smul_right,
        show r * ⟪n, Q - A⟫ = ⟪n, Y - A⟫ from div_mul_cancel₀ _ hq.ne', sub_self]
    have hs := AffineSubspace.sSameSide_smul_vsub_vadd_left ho ha hp (div_pos hy hq)
    rwa [vadd_eq_add, vsub_eq_sub, add_comm, sub_add_cancel] at hs

theorem power_eq_sub_inner {c d : Sphere Point} (ha : A ∈ c) (ha' : A ∈ d) (Y : Point) :
    d.power Y = c.power Y - 2 * ⟪d.center - c.center, Y - A⟫ := by
  rw [Sphere.power, Sphere.power, ← mem_sphere.mp ha, ← mem_sphere.mp ha']
  simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right, real_inner_comm]
  ring

end Plane

private theorem first_contact {ι : Type*} [Finite ι] (p h : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∃ i, 0 < h i) :
    ∃ (z : ι) (t : ℝ), 0 < h z ∧ p z = t * h z ∧ ∀ i, t * h i ≤ p i := by
  let T := {i : ι // 0 < h i}
  obtain ⟨q, hq⟩ := hq
  have : Nonempty T := ⟨⟨q, hq⟩⟩
  obtain ⟨z, hmin⟩ := Finite.exists_min (fun i : T => p i.val / h i.val)
  have ht := div_nonneg (hp z.val) z.property.le
  refine ⟨z.val, _, z.property, (div_mul_cancel₀ _ z.property.ne').symm, fun i => ?_⟩
  rcases lt_or_ge 0 (h i) with hi | hi
  · exact (le_div_iff₀ hi).mp (hmin ⟨i, hi⟩)
  · exact (mul_nonpos_of_nonneg_of_nonpos ht hi).trans (hp i)

variable {S : Finset Point} {A B X Q : S} {c d : Sphere Point}

structure IncidentCircle (A B Q : S) (c : Sphere Point) : Prop where
  ne : A ≠ B
  left_mem : (A : Point) ∈ c
  right_mem : (B : Point) ∈ c
  empty : EmptyCircle S c
  contact : ∃ Z : S, (Z : Point) ∈ c ∧
    line[ℝ, (A : Point), (B : Point)].SSameSide (Z : Point) (Q : Point)

theorem exists_incidentCircle (hab : A ≠ B) (ha : (A : Point) ∈ c) (hb : (B : Point) ∈ c)
    (hc : EmptyCircle S c) (hq : (Q : Point) ∉ line[ℝ, (A : Point), (B : Point)]) :
    ∃ d, IncidentCircle A B Q d := by
  have hab' := Subtype.coe_ne_coe.mpr hab
  obtain ⟨n, hn, hnq⟩ := exists_normal_toward hab' hq
  let H (Y : S) := 2 * ⟪n, (Y : Point) - A⟫
  have hp (Y : S) : 0 ≤ c.power Y :=
    (Sphere.power_nonneg_iff_radius_le_dist_center (Sphere.radius_nonneg_of_mem ha)).mpr (hc Y)
  obtain ⟨Z, t, hz, heq, hle⟩ := first_contact (fun Y : S => c.power Y) H hp
    ⟨Q, mul_pos two_pos hnq⟩
  let d : Sphere Point := ⟨c.center + t • n, dist (A : Point) (c.center + t • n)⟩
  have hda : (A : Point) ∈ d := rfl
  have hr := Sphere.radius_nonneg_of_mem hda
  have hpow (Y : S) : d.power Y = c.power Y - t * H Y := by
    rw [power_eq_sub_inner ha hda, show d.center - c.center = t • n from add_sub_cancel_left _ _,
      real_inner_smul_left, mul_left_comm]
  refine ⟨d, hab, hda, ?_, ?_, Z, ?_, ?_⟩
  · rw [← Sphere.power_eq_zero_iff_mem_sphere hr, hpow,
      (Sphere.power_eq_zero_iff_mem_sphere (Sphere.radius_nonneg_of_mem ha)).mpr hb]
    simp only [H, hn, mul_zero, sub_zero]
  · intro Y
    rw [← Sphere.power_nonneg_iff_radius_le_dist_center hr, hpow]
    exact sub_nonneg.mpr (hle Y)
  · rw [← Sphere.power_eq_zero_iff_mem_sphere hr, hpow, sub_eq_zero]
    exact heq
  · exact (sSameSide_iff_inner_pos hab' hn hnq).mpr (pos_of_mul_pos_right hz two_pos.le)

namespace IncidentCircle

theorem radius_pos (hc : IncidentCircle A B Q c) : 0 < c.radius := by
  have h := dist_triangle_right (A : Point) (B : Point) c.center
  rw [mem_sphere.mp hc.left_mem, mem_sphere.mp hc.right_mem] at h
  have hd := dist_pos.mpr (Subtype.coe_ne_coe.mpr hc.ne)
  linarith only [h, hd]

theorem swap (hc : IncidentCircle A B Q c) : IncidentCircle B A Q c := by
  refine ⟨hc.ne.symm, hc.right_mem, hc.left_mem, hc.empty, ?_⟩
  simpa only [pair_comm (B : Point) (A : Point)] using hc.contact

theorem unique (hc : IncidentCircle A B Q c) (hd : IncidentCircle A B Q d) : c = d := by
  by_contra hne
  have hab := Subtype.coe_ne_coe.mpr hc.ne
  have hn := sub_ne_zero.mpr
    ((Sphere.center_ne_iff_ne_of_mem hd.left_mem hc.left_mem).mpr (Ne.symm hne))
  have hr := hc.radius_pos.le
  have hr' := hd.radius_pos.le
  have hdiff (P : S) : 2 * ⟪d.center - c.center, (P : Point) - A⟫ = c.power P - d.power P := by
    rw [power_eq_sub_inner hc.left_mem hd.left_mem, sub_sub_cancel]
  have hb : ⟪d.center - c.center, (B : Point) - A⟫ = 0 := by
    rw [← mul_eq_zero_iff_left (two_ne_zero : (2 : ℝ) ≠ 0), hdiff,
      (Sphere.power_eq_zero_iff_mem_sphere hr).mpr hc.right_mem,
      (Sphere.power_eq_zero_iff_mem_sphere hr').mpr hd.right_mem, sub_self]
  obtain ⟨Z, hz, hZ⟩ := hd.contact
  have hpos : 0 < ⟪d.center - c.center, (Z : Point) - A⟫ := by
    refine lt_of_le_of_ne ?_ (Ne.symm ((inner_sub_eq_zero_iff_mem_line hab hn hb).not.mpr
      hZ.left_notMem))
    rw [← mul_nonneg_iff_of_pos_left (two_pos : (0 : ℝ) < 2), hdiff,
      (Sphere.power_eq_zero_iff_mem_sphere hr').mpr hz, sub_zero]
    exact (Sphere.power_nonneg_iff_radius_le_dist_center hr).mpr (hc.empty Z)
  obtain ⟨Y, hy, hY⟩ := hc.contact
  have hYpos := (sSameSide_iff_inner_pos hab hb hpos).mp (hY.trans hZ.symm)
  have hle := (Sphere.power_nonneg_iff_radius_le_dist_center hr').mpr (hd.empty Y)
  rw [power_eq_sub_inner hc.left_mem hd.left_mem,
    (Sphere.power_eq_zero_iff_mem_sphere hr).mpr hy, sub_nonneg] at hle
  exact (mul_pos two_pos hYpos).not_ge hle

end IncidentCircle

end TerminalRefinement

open TerminalRefinement

variable {S : Finset Point} {A B X Q : S}

theorem LegalDelaunay.existsUnique_incidentCircle (D : LegalDelaunay S) (e : D.graph.Adj A B)
    (hq : (Q : Point) ∉ line[ℝ, (A : Point), (B : Point)]) :
    ∃! c, IncidentCircle A B Q c := by
  obtain ⟨c, ha, hb, hc⟩ := D.empty_circle e
  obtain ⟨d, hd⟩ := exists_incidentCircle e.ne ha hb hc hq
  exact ⟨d, hd, fun _ h => h.unique hd⟩

end DelaunayDirect
