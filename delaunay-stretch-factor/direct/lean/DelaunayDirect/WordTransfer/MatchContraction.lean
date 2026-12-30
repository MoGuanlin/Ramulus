import DelaunayDirect.WordTransfer.FinalBounds
import DelaunayDirect.WordTransfer.NumericAux
import Mathlib.Topology.MetricSpace.Contracting

namespace DelaunayDirect.WordTransfer.Match

open DirectModel Filter Metric Set
open scoped Topology

theorem ρ_pos : 0 < ρ := by norm_num [ρ]

theorem cube_subset_interior_boxE : closedBall m ρ ⊆ interior boxE := by
  rintro ⟨c, x, y⟩ hz
  simp only [mem_closedBall, Prod.dist_eq, Real.dist_eq, m, ρ, max_le_iff, abs_le] at hz
  obtain ⟨⟨hc, hc'⟩, ⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := hz
  rw [mem_interior_iff_mem_nhds]
  change boxI ×ˢ (Icc _ _ ×ˢ Icc _ _) ∈ 𝓝 (c, x, y)
  unfold boxI
  refine prod_mem_nhds (Icc_mem_nhds ?_ ?_)
    (prod_mem_nhds (Icc_mem_nhds ?_ ?_) (Icc_mem_nhds ?_ ?_))
  all_goals linarith

theorem cube_subset_boxE : closedBall m ρ ⊆ boxE :=
  cube_subset_interior_boxE.trans interior_subset

theorem m_mem_cube : m ∈ closedBall m ρ := mem_closedBall_self ρ_pos.le

theorem m_mem_boxE : m ∈ boxE := cube_subset_boxE m_mem_cube

theorem enclosure {p : Triple} (hp : dist p m < ρ / 8) :
    C_lo15 < p.1 ∧ p.1 < C_hi15 := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hp
  exact enclosure_of_center_bound hp.1

variable {T : Triple → Triple}

theorem mapsTo_ball (hlip : LipschitzOnWith (1 / 5) T boxE)
    (hdisp : dist (T m) m < ρ / 10) :
    MapsTo T (closedBall m ρ) (ball m ρ) := by
  intro z hz
  have h := hlip.dist_le_mul z (cube_subset_boxE hz) m m_mem_boxE
  norm_num at h
  rw [mem_closedBall] at hz
  rw [mem_ball]
  linarith only [dist_triangle (T z) (T m) m, h, hdisp, hz, ρ_pos]

theorem dist_le_of_fixedPoint (hlip : LipschitzOnWith (1 / 5) T boxE)
    {p z : Triple} (hp : p ∈ boxE) (hfix : T p = p) (hz : z ∈ boxE) :
    dist z p ≤ 5 / 4 * dist z (T z) := by
  have h := hlip.dist_le_mul z hz p hp
  rw [hfix] at h
  norm_num at h
  linarith only [h, dist_triangle z (T z) p]

theorem iterate_from_center (hlip : LipschitzOnWith (1 / 5) T boxE)
    (hdisp : dist (T m) m < ρ / 10) :
    ∃ p ∈ interior boxE, T p = p ∧ (∀ z ∈ boxE, T z = z → z = p) ∧
      Tendsto (fun n : ℕ => T^[n] m) atTop (𝓝 p) ∧
      ∀ n : ℕ, dist (T^[n] m) p < ρ / 8 * (1 / 5 : ℝ) ^ n := by
  have hs := (mapsTo_ball hlip hdisp).mono_right ball_subset_closedBall
  have hc : ContractingWith (1 / 5) (hs.restrict T _ _) :=
    ⟨by norm_num, (hlip.mono cube_subset_boxE).mapsToRestrict hs⟩
  let start : closedBall m ρ := ⟨m, m_mem_cube⟩
  let : Nonempty (closedBall m ρ) := ⟨start⟩
  let : CompleteSpace (closedBall m ρ) := isClosed_closedBall.isComplete.completeSpace_coe
  let p := ContractingWith.fixedPoint _ hc
  have hfix : T p = p := congrArg Subtype.val hc.fixedPoint_isFixedPt
  refine ⟨p, cube_subset_interior_boxE p.property, hfix, ?_, ?_, ?_⟩
  · intro z hz he
    have h := dist_le_of_fixedPoint hlip (cube_subset_boxE p.property) hfix hz
    rw [he, dist_self, mul_zero] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  · have ht := (continuous_subtypeVal.tendsto p).comp (hc.tendsto_iterate_fixedPoint start)
    simpa only [Function.comp_def, MapsTo.iterate_restrict, MapsTo.val_restrict_apply] using ht
  · intro n
    have h := hc.apriori_dist_iterate_fixedPoint_le start n
    rw [MapsTo.iterate_restrict, Subtype.dist_eq, Subtype.dist_eq] at h
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h
    apply h.trans_lt
    change dist m (T m) * (1 / 5 : ℝ) ^ n / (1 - 1 / 5) < _
    rw [dist_comm m]
    calc
      _ < (ρ / 10) * (1 / 5 : ℝ) ^ n / (1 - 1 / 5) := by gcongr
      _ = _ := by ring

theorem fixedPoint_in_boxE (hlip : LipschitzOnWith (1 / 5) T boxE)
    (hdisp : dist (T m) m < ρ / 10) :
    ∃ p ∈ interior boxE, T p = p ∧ (∀ z ∈ boxE, T z = z → z = p) ∧
      dist p m < ρ / 8 ∧ C_lo15 < p.1 ∧ p.1 < C_hi15 := by
  obtain ⟨p, hp, he, hu, _, h⟩ := iterate_from_center hlip hdisp
  have hpm : dist p m < ρ / 8 := by simpa [dist_comm p] using h 0
  exact ⟨p, hp, he, hu, hpm, enclosure hpm⟩

end DelaunayDirect.WordTransfer.Match
