import DelaunayDirect.EndRegions.ProfilePicard

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Metric Real Set

variable {S : Set (ℝ × ℝ × ℝ)} {c t v : ℝ}

def profileRegion : Set (ℝ × ℝ × ℝ) :=
  {x | 0 < x.2.2 ∧ 1 < x.1 * sin x.2.1}

lemma isOpen_profileRegion : IsOpen profileRegion := by
  change IsOpen ({x : ℝ × ℝ × ℝ | 0 < x.2.2} ∩ {x | 1 < x.1 * sin x.2.1})
  exact (isOpen_lt continuous_const continuous_snd.snd).inter
    (isOpen_lt continuous_const (by fun_prop))

lemma odeHv_continuousAt (hv : 0 < v) (hb : 1 < c * sin t) :
    ContinuousAt (fun x : ℝ × ℝ × ℝ => profileHv (odeP x.1 x.2.1 x.2.2)) (c, t, v) := by
  have hp := (odeP_contDiffAt hv hb).continuousAt
  exact (hp.add (continuousAt_const.div hp (odeP_mem hv hb).1.ne')).div_const 2

theorem profile_compact_bounds (hS : IsCompact S) (hs : S ⊆ profileRegion) :
    ∃ R > 0, ∃ B ≥ 0, ∃ K ≥ 0, ∀ x ∈ cthickening R S,
      x ∈ profileRegion ∧ |odeRHS x.1 x.2.1 x.2.2| ≤ B ∧
        |profileHv (odeP x.1 x.2.1 x.2.2)| ≤ K := by
  obtain ⟨R, hR, hr⟩ := hS.exists_cthickening_subset_open isOpen_profileRegion hs
  have hc : IsCompact (cthickening R S) := hS.cthickening
  have hf : ContinuousOn (fun x => odeRHS x.1 x.2.1 x.2.2) (cthickening R S) :=
    fun _ hx => (odeRHS_contDiffAt (hr hx).1 (hr hx).2).continuousAt.continuousWithinAt
  have hk : ContinuousOn (fun x => profileHv (odeP x.1 x.2.1 x.2.2)) (cthickening R S) :=
    fun _ hx => (odeHv_continuousAt (hr hx).1 (hr hx).2).continuousWithinAt
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn hf
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn hk
  refine ⟨R, hR, |B|, abs_nonneg _, |K|, abs_nonneg _, fun x hx => ⟨hr hx, ?_, ?_⟩⟩
  · exact (Real.norm_eq_abs _).symm.trans_le ((hB x hx).trans (le_abs_self _))
  · exact (Real.norm_eq_abs _).symm.trans_le ((hK x hx).trans (le_abs_self _))

private lemma rectangle_mem {R r w : ℝ} (hx : (c, t, v) ∈ S)
    (hr : r ∈ Icc t (t + R)) (hw : w ∈ closedBall v R) :
    (c, r, w) ∈ cthickening R S := by
  apply closedBall_subset_cthickening hx R
  have hd : dist r t ≤ R := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1)]
    exact sub_le_iff_le_add'.mpr hr.2
  exact max_le ((dist_self c).trans_le (dist_nonneg.trans hd)) (max_le hd hw)

theorem profile_uniform_tube (hS : IsCompact S) (hs : S ⊆ profileRegion) :
    ∃ δ > 0, ∃ R > 0, ∃ B K : ℝ, ∀ ⦃c t v : ℝ⦄, (c, t, v) ∈ S →
      ∀ d ∈ Icc t (t + δ), IsPicardTube (odeRHS c) t d v R B K ∧ B * (d - t) < R ∧
        ∀ r ∈ Icc t d, ∀ w ∈ closedBall v R, (c, r, w) ∈ profileRegion := by
  obtain ⟨R, hR, B, hB, K, hK, h⟩ := profile_compact_bounds hS hs
  obtain ⟨e, he, he'⟩ := exists_pos_mul_lt hR B
  obtain ⟨s, hs₀, hs'⟩ := exists_pos_mul_lt (zero_lt_one : (0 : ℝ) < 1) K
  let δ := min R (min e s)
  refine ⟨δ, lt_min hR (lt_min he hs₀), R, hR, B, K, ?_⟩
  intro c t v hx d hd
  obtain ⟨hdR, hde, hds⟩ : d - t ≤ R ∧ d - t ≤ e ∧ d - t ≤ s := by
    simpa only [δ, le_min_iff] using sub_le_iff_le_add'.mpr hd.2
  have hm := (mul_le_mul_of_nonneg_left hde hB).trans_lt he'
  have hshort := (mul_le_mul_of_nonneg_left hds hK).trans_lt hs'
  have hbox (r : ℝ) (hr : r ∈ Icc t d) (w : ℝ) (hw : w ∈ closedBall v R) :=
    h (c, r, w) (rectangle_mem hx ⟨hr.1, hr.2.trans (sub_le_iff_le_add'.mp hdR)⟩ hw)
  refine ⟨?_, hm, fun r hr w hw => (hbox r hr w hw).1⟩
  exact odeRHS_picardTube hd.1 hB hK
    (fun w hw => (hbox t (left_mem_Icc.mpr hd.1) w hw).1.1)
    (fun r hr => (hbox r hr v (mem_closedBall_self hR.le)).1.2)
    (fun r hr w hw => (hbox r hr w hw).2.1)
    (fun r hr w hw => (hbox r hr w hw).2.2) hshort

theorem profile_uniform_step (hS : IsCompact S) (hs : S ⊆ profileRegion) :
    ∃ δ > 0, ∀ ⦃c t v : ℝ⦄, (c, t, v) ∈ S →
      ∃ V : ℝ → ℝ, V t = v ∧ IsIntegralCurveOn V (odeRHS c) (Icc t (t + δ)) ∧
        (∀ r ∈ Icc t (t + δ), (c, r, V r) ∈ profileRegion) ∧
        ∀ d ∈ Icc t (t + δ), ∀ W, W t = v → IsIntegralCurveOn W (odeRHS c) (Icc t d) →
          EqOn V W (Icc t d) := by
  obtain ⟨δ, hδ, R, _, B, K, hu⟩ := profile_uniform_tube hS hs
  refine ⟨δ, hδ, ?_⟩
  intro c t v hx
  obtain ⟨h, hm, hreg⟩ := hu hx _ (right_mem_Icc.mpr (le_add_of_nonneg_right hδ.le))
  obtain ⟨V, he, hV, _⟩ := h.exists_solution (x := v) (by simpa using hm)
  refine ⟨V, he, hV, ?_, ?_⟩
  · intro r hr
    exact hreg r hr _ (ball_subset_closedBall (h.solution_mem hV (by simpa [he] using hm) hr))
  · intro d hd W hw hW
    obtain ⟨hd', hm', _⟩ := hu hx d hd
    exact hd'.unique (hV.mono (Icc_subset_Icc le_rfl hd.2)) hW
      (by simpa [he] using hm') (he.trans hw.symm)

end DelaunayDirect.EndRegions
