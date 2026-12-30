import DelaunayDirect.DelaunayCompletion.AllPairs

namespace DelaunayDirect.RetentionBridge

open Filter Topology DelaunayCompletion

variable {S X : Finset Pt} {D : DelaunayTriangulation S} {DX : DelaunayTriangulation X}
  {η ε : ℝ}

theorem ratio_bounds_of_metricTests (e : S ≃ X) (hη : 0 < η) (hη' : η < 1)
    (hm : MetricTests (fun i : S => i.val) (fun i => (e i).val) η)
    {i j : S} (hij : i ≠ j)
    (hd : (1 - η) * d_D D i j ≤ d_D DX (e i) (e j) ∧
      d_D DX (e i) (e j) ≤ (1 + η) * d_D D i j) :
    (1 - η) / (1 + η) * (d_D D i j / dist i j) ≤ d_D DX (e i) (e j) / dist (e i) (e j) ∧
    d_D DX (e i) (e j) / dist (e i) (e j) ≤ (1 + η) / (1 - η) * (d_D D i j / dist i j) := by
  obtain ⟨hl, hu⟩ := hm.lengths i j hij
  rw [div_mul_div_comm, div_mul_div_comm]
  constructor
  · exact div_le_div₀ (d_D_nonneg DX _ _) hd.1 (dist_pos.mpr (e.injective.ne hij)) hu.le
  · exact div_le_div₀ (mul_nonneg (add_nonneg zero_le_one hη.le) (d_D_nonneg D i j)) hd.2
      (mul_pos (sub_pos.mpr hη') (dist_pos.mpr hij)) hl.le

private theorem eventually_ratio_bounds (r : ℝ) (hε : 0 < ε) :
    ∀ᶠ η in 𝓝 (0 : ℝ), r - ε < (1 - η) / (1 + η) * r ∧
      (1 + η) / (1 - η) * r < r + ε := by
  have hm : ContinuousAt (fun η : ℝ => 1 - η) 0 := continuousAt_const.sub continuousAt_id
  have hp : ContinuousAt (fun η : ℝ => 1 + η) 0 := continuousAt_const.add continuousAt_id
  have lower : ContinuousAt (fun η : ℝ => (1 - η) / (1 + η) * r) 0 :=
    (hm.div hp (by simp)).mul continuousAt_const
  have upper : ContinuousAt (fun η : ℝ => (1 + η) / (1 - η) * r) 0 :=
    (hp.div hm (by simp)).mul continuousAt_const
  refine Eventually.and (continuousAt_const.eventually_lt lower ?_)
    (upper.eventually_lt continuousAt_const ?_)
  · simpa using sub_lt_self r hε
  · simpa using lt_add_of_pos_right r hε

theorem exists_gp_ratio_approximation (D : DelaunayTriangulation S)
    (realize : ∀ η : ℝ, 0 < η → η < 1 → RationalRealization D η)
    (hε : 0 < ε) :
    ∃ (X : Finset Pt) (DX : DelaunayTriangulation X) (e : S ≃ X),
      GeneralPosition X ∧ RationalSites X ∧ ∀ i j : S, i ≠ j →
        let r := d_D D i j / dist i j
        d_D DX (e i) (e j) / dist (e i) (e j) ∈ Set.Ioo (r - ε) (r + ε) := by
  have near : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ i j : S,
      let r := d_D D i j / dist i j
      r - ε < (1 - η) / (1 + η) * r ∧ (1 + η) / (1 - η) * r < r + ε := by
    simp only [eventually_all]
    exact fun i j => eventually_ratio_bounds _ hε
  obtain ⟨η, hη, hη', hr⟩ := ((eventually_lt_nhds zero_lt_one).and near).exists_gt
  obtain ⟨X, DX, e, hrat, hgp, hm, hd⟩ := realize η hη hη'
  refine ⟨X, DX, e, hgp, hrat, ?_⟩
  intro i j hij
  obtain ⟨hl, hu⟩ := ratio_bounds_of_metricTests e hη hη' hm hij (hd i j)
  exact ⟨(hr i j).1.trans_le hl, hu.trans_lt (hr i j).2⟩

end DelaunayDirect.RetentionBridge
