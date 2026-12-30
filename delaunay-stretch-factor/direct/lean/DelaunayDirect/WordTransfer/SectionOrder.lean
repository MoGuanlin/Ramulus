import DelaunayDirect.WordTransfer.SectionLifts
import DelaunayDirect.WordTransfer.InteriorEdge
import DelaunayDirect.WordTransfer.SideState

namespace DelaunayDirect.WordTransfer.QueryFrame.CrossedSide.Incident

open Real

variable {F : QueryFrame} {T : Triangle} {s s' : F.CrossedSide} {P Q : Pt}
  (h : s.Incident T) (h' : s'.Incident T)

include h

theorem lift_ranges :
    s.φ + s.t T ∈ Set.Ioo (F.sectionAngle T) (2 * π - F.sectionAngle T) ∧
    s.φ - s.t T ∈ Set.Ioo (-(F.sectionAngle T)) (F.sectionAngle T) := by
  have hz : |(0 : ℝ) - 0| ≤ dist s.A s.B := by rw [sub_self, abs_zero]; exact dist_nonneg
  obtain ⟨_, _, hb, hu, hu'⟩ := interior_angles (h.state_isInterior hz)
  exact ⟨⟨hu, hu'⟩, abs_lt.mp hb⟩

private theorem lift_window :
    s.φ + s.t T ∈ Set.Ioo (-(F.sectionAngle T)) (2 * π - F.sectionAngle T) ∧
    s.φ - s.t T ∈ Set.Ioo (-(F.sectionAngle T)) (2 * π - F.sectionAngle T) := by
  obtain ⟨hu, hb⟩ := h.lift_ranges
  have hlt := hb.2.trans hu.1
  exact ⟨⟨hb.1.trans hlt, hu.2⟩, hb.1, hlt.trans hu.2⟩

include h'

theorem new_index_of_section (hp : Wbtw ℝ s.A P s.B) (hq : Wbtw ℝ s'.A Q s'.B)
    (hy : F.Y P = F.Y Q) (hx : F.X P < F.X Q) :
    (s'.A = s.A ∧ 0 < s.normal s'.B) ∨ (s'.B = s.B ∧ 0 < s.normal s'.A) := by
  have hqT : Q ∈ T.region := (convex_convexHull ℝ _).mem_of_wbtw hq
    (T.vertex_mem_region h'.upper) (T.vertex_mem_region h'.lower)
  obtain ⟨D, hd, hn⟩ := s.exists_vertex_normal_pos hp hqT hy hx
  have ha : D ≠ s.A := fun he => hn.ne' (he ▸ s.coords_A.2)
  have hb : D ≠ s.B := fun he => hn.ne' (he ▸ s.coords_B.2)
  have above : s'.A ≠ s.B := fun he =>
    (s.straddles.lower.trans s'.straddles.upper).ne (congrArg F.Y he.symm)
  have below : s'.B ≠ s.A := fun he =>
    (s'.straddles.lower.trans s.straddles.upper).ne (congrArg F.Y he)
  have hu := (h.mem_vertices_iff_of_third hd ha hb).mp h'.upper
  have hl := ((h.mem_vertices_iff_of_third hd ha hb).mp h'.lower).resolve_left below
  rcases hu with hu | hu | hu
  · have hnew := hl.resolve_left fun hl => by
      rw [hu, hl] at hq
      exact (s.normal_lt hy hx).ne ((s.normal_eq_zero hp).trans (s.normal_eq_zero hq).symm)
    exact Or.inl ⟨hu, hnew.symm ▸ hn⟩
  · exact (above hu).elim
  · have hold := hl.resolve_right fun hl => s'.straddles.ne (hu.trans hl.symm)
    exact Or.inr ⟨hold, hu.symm ▸ hn⟩

theorem lift_change_of_section (hp : Wbtw ℝ s.A P s.B) (hq : Wbtw ℝ s'.A Q s'.B)
    (hy : F.Y P = F.Y Q) (hx : F.X P < F.X Q) :
    (s'.A = s.A ∧ s'.φ + s'.t T = s.φ + s.t T ∧
      s'.φ - s'.t T ∈ Set.Ioo (s.φ - s.t T) (s.φ + s.t T)) ∨
    (s'.B = s.B ∧ s'.φ - s'.t T = s.φ - s.t T ∧
      s'.φ + s'.t T ∈ Set.Ioo (s.φ - s.t T) (s.φ + s.t T)) := by
  obtain ⟨hu, hb⟩ := h.lift_ranges
  obtain ⟨wu, wb⟩ := h.lift_window
  obtain ⟨wu', wb'⟩ := h'.lift_window
  rcases h.new_index_of_section h' hp hq hy hx with ⟨ha, hn⟩ | ⟨ha, hn⟩
  · have he := h'.upper_position
    rw [ha] at he
    exact Or.inl ⟨ha, he.unique h.upper_position wu' wu,
      h.between_of_normal_pos hb.1 hu.2 h'.lower_position wb' hn⟩
  · have he := h'.lower_position
    rw [ha] at he
    exact Or.inr ⟨ha, he.unique h.lower_position wb' wb,
      h.between_of_normal_pos hb.1 hu.2 h'.upper_position wu' hn⟩

end DelaunayDirect.WordTransfer.QueryFrame.CrossedSide.Incident
