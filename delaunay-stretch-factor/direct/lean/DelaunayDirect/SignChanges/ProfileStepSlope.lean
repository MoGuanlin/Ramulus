import DelaunayDirect.SignChanges.ProfileSlope
import DelaunayDirect.SignChanges.ProfileGrid

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Real Set ExitInterval ProfileSlope
open TrigPoint (midIndex scpt smallsc smallsc_bounds)

noncomputable section

variable {a x : ℝ} {i j : ℕ}

theorem hull_raw (hij : i ≤ j) :
    (coord i).hull (coord j) = raw (14631618052676 + step * i) (14631618052679 + step * j) := by
  have h := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hij) (by decide : 0 ≤ step)
  rw [coord_raw, coord_raw]
  unfold hull raw
  dsimp only
  rw [min_eq_left (ProfileSearch.grid_strictMono.monotone (add_le_add le_rfl h)),
    max_eq_right (ProfileSearch.grid_strictMono.monotone (add_le_add le_rfl h))]

def trigOn (i j : ℕ) :=
  let m := midIndex (14631618052676 + step * i) (14631618052679 + step * j)
  ((coord i).hull (coord j)).sc (scpt smallsc m)

theorem trigOn_contains (ha : IsCosineRoot a) (hij : i ≤ j) (hj : j ≤ cells)
    (hx : x ∈ Icc (knot a i) (knot a j)) : (trigOn i j).Contains x := by
  have h := hull_covers (mem_coord ha i) (mem_coord ha j) (Icc_subset_uIcc hx)
  rw [hull_raw hij] at h
  rw [trigOn, hull_raw hij]
  apply smallsc_bounds.mem_sc_raw _ h
  norm_num [abs_le, midIndex, step, cells] at hj ⊢
  omega

theorem trigOn_zero : trigOn 0 0 = initialTrig := by
  rw [trigOn, hull_raw le_rfl, initialTrig, tBox_raw]
  simp only [Nat.cast_zero, mul_zero, add_zero]

def stepValue (W : ExitInterval) :=
  W.add ((point (grid step)).roundedMul ((rat (-22) 100).hull (rat 22 100)))

variable {M : MatchingRootBounds} (P : ProfileBounds M) {W : ExitInterval}

theorem step_change (hi : i < cells) (hx : x ∈ Icc (knot M.a0 i) (knot M.a0 (i + 1))) :
    |P.V_ext x - P.V_ext (knot M.a0 i)| ≤ 22 / 100 * grid step := by
  rcases hx.1.eq_or_lt with he | h
  · rw [he, sub_self, abs_zero, grid_step]
    norm_num
  have hs : Icc (knot M.a0 i) x ⊆ domExt M.a0 :=
    (Icc_subset_Icc le_rfl hx.2).trans (step_subset M.ha0_root hi)
  have hd : DifferentiableOn ℝ P.V_ext (Icc (knot M.a0 i) x) :=
    fun t ht => ((P.hV_ext_reg.2 t (hs ht)).2.mono hs).differentiableWithinAt
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope _ h hd.continuousOn (hd.mono Ioo_subset_Icc_self)
  have hu : x - knot M.a0 i ≤ grid step := sub_le_iff_le_add'.mpr
    (hx.2.trans_eq (knot_succ _ _))
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he, abs_mul, abs_of_pos (sub_pos.mpr h)]
  exact mul_le_mul (P.hV_ext_deriv_bound t (hs (Ioo_subset_Icc_self ht))).le hu
    (sub_nonneg.mpr h.le) (by norm_num)

theorem mem_stepValue (hi : i < cells) (hx : x ∈ Icc (knot M.a0 i) (knot M.a0 (i + 1)))
    (hw : P.V_ext (knot M.a0 i) ∈ W.carrier) : P.V_ext x ∈ (stepValue W).carrier := by
  have hp : 0 < grid step := grid_step.symm ▸ (by norm_num : (0 : ℝ) < 1 / 8192)
  have hd : |(P.V_ext x - P.V_ext (knot M.a0 i)) / grid step| ≤ 22 / 100 := by
    rw [abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr (step_change P hi hx)
  have hs : Icc (-(22 / 100 : ℝ)) (22 / 100) ⊆ ((rat (-22) 100).hull (rat 22 100)).carrier := by
    apply Icc_subset_uIcc.trans
    simpa only [Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, neg_div] using
      hull_covers (mem_rat (-22) 100) (mem_rat 22 100)
  have he := mem_roundedMul (mem_point (grid step)) (hs (abs_le.mp hd))
  rw [mul_div_cancel₀ _ hp.ne'] at he
  simpa only [stepValue, add_sub_cancel] using mem_add hw he

theorem mem_anchorSlope (hi : i < cells) (hw : P.V_ext (knot M.a0 i) ∈ W.carrier)
    (h : Guards (trigOn i i) W) :
    derivWithin P.V_ext (domExt M.a0) (knot M.a0 i) ∈ (eval (trigOn i i) W).carrier := by
  have hr := step_subset M.ha0_root hi (left_mem_Icc.mpr
    ((knot_strictMono M.a0).monotone (Nat.le_succ i)))
  exact mem_derivWithin P hr (trigOn_contains M.ha0_root le_rfl hi.le ⟨le_rfl, le_rfl⟩) hw h

theorem mem_initialSlope (h : Guards initialTrig initialValue) :
    derivWithin P.V_ext (domExt M.a0) (r0_of M.a0) ∈ (eval initialTrig initialValue).carrier := by
  rw [← trigOn_zero] at h
  simpa only [trigOn_zero, knot_zero] using mem_anchorSlope P (by decide) (mem_initialValue P) h

theorem mem_stepSlope (hi : i < cells) (hx : x ∈ Icc (knot M.a0 i) (knot M.a0 (i + 1)))
    (hw : P.V_ext (knot M.a0 i) ∈ W.carrier) (h : Guards (trigOn i (i + 1)) (stepValue W)) :
    derivWithin P.V_ext (domExt M.a0) x ∈ (eval (trigOn i (i + 1)) (stepValue W)).carrier :=
  mem_derivWithin P (step_subset M.ha0_root hi hx)
    (trigOn_contains M.ha0_root (Nat.le_succ i) hi hx) (mem_stepValue P hi hx hw) h

end

end DelaunayDirect.SignChanges.ProfileGrid
