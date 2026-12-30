import DelaunayChains.LimitFigure.ArmConvergence

namespace DelaunayChains.LimitFigure

open ODEModel Set

noncomputable section

theorem C_star_pos (fig : LimitFigureBounds) : 0 < fig.C_star :=
  lt_of_lt_of_le (by norm_num [c0_center]) fig.hrootA.1.1

namespace Arm

variable {fig : LimitFigureBounds} (A : Arm fig)

def runLoss (n : ℕ) : ℝ :=
  controlLoss (A.a n) (A.g n) (fun x => (A.run n x).h) (A.s n) (fig.tFam fig.C_star)

def switchLoss (n : ℕ) : ℝ :=
  (A.finish n).h * ((A.g n - fig.g_star) ^ 2 + ((A.y n).2 - fig.q_star) ^ 2)

def drop (n : ℕ) : ℝ := A.potential n - A.potential (n + 1)

theorem runLoss_nonneg (n : ℕ) : 0 ≤ A.runLoss n :=
  ((A.isRun n).loss fig fig.hrootA.1 (A.a_lt_g n) (A.interval_subset n)
    (fun x _ => A.run_height_pos n x)).1

theorem switchLoss_nonneg (n : ℕ) : 0 ≤ A.switchLoss n :=
  mul_nonneg (A.run_height_pos n (A.g n)).le (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem step_loss (n : ℕ) :
    1 / 10 * A.runLoss n + 3 / 2000 * A.switchLoss n ≤ A.drop n ∧
    (A.drop n = 0 ↔
      EqOn (A.s n) (fig.tFam fig.C_star) (Icc (A.a n) (A.g n)) ∧ A.y n = starAngles fig) := by
  have h := (A.isRun n).step_loss fig (y := A.y n) (A.mem n) (A.a_mem n) (A.a_lt_g n)
    (fun x _ => A.run_height_pos n x)
  simp only [run_initial] at h
  rw [drop, potential_succ, sub_eq_zero, eq_comm]
  exact h

theorem drop_nonneg (n : ℕ) : 0 ≤ A.drop n :=
  (add_nonneg (mul_nonneg (by norm_num) (A.runLoss_nonneg n))
    (mul_nonneg (by norm_num) (A.switchLoss_nonneg n))).trans (A.step_loss n).1

theorem sum_range_drop (m : ℕ) : ∑ n ∈ Finset.range m, A.drop n = -A.potential m := by
  simp only [drop, Finset.sum_range_sub', potential_zero, zero_sub]

theorem hasSum_drop : HasSum A.drop (fig.C_star * A.Xlim - A.Flim) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg A.drop_nonneg]
  simp only [sum_range_drop]
  simpa only [neg_sub] using A.tendsto_potential.neg

theorem summable_runLoss : Summable A.runLoss := by
  refine Summable.of_nonneg_of_le A.runLoss_nonneg ?_ (A.hasSum_drop.summable.mul_left 10)
  intro n
  linarith only [(A.step_loss n).1, A.switchLoss_nonneg n]

theorem summable_switchLoss : Summable A.switchLoss := by
  refine Summable.of_nonneg_of_le A.switchLoss_nonneg ?_
    (A.hasSum_drop.summable.mul_left (2000 / 3))
  intro n
  linarith only [(A.step_loss n).1, A.runLoss_nonneg n]

theorem loss :
    1 / 10 * (∑' n, A.runLoss n) + 3 / 2000 * (∑' n, A.switchLoss n) ≤
      fig.C_star * A.Xlim - A.Flim :=
  hasSum_le (fun n => (A.step_loss n).1)
    ((A.summable_runLoss.hasSum.mul_left (1 / 10)).add
      (A.summable_switchLoss.hasSum.mul_left (3 / 2000))) A.hasSum_drop

theorem Flim_le : A.Flim ≤ fig.C_star * A.Xlim :=
  sub_nonneg.mp (A.hasSum_drop.nonneg A.drop_nonneg)

theorem Flim_div_le_Xlim : A.Flim / fig.C_star ≤ A.Xlim := by
  rw [div_le_iff₀ (C_star_pos fig), mul_comm]
  exact A.Flim_le

theorem Xlim_pos : 0 < A.Xlim :=
  (div_pos A.Flim_pos (C_star_pos fig)).trans_le A.Flim_div_le_Xlim

theorem ratio_le : A.Flim / A.Xlim ≤ fig.C_star :=
  (div_le_iff₀ A.Xlim_pos).mpr A.Flim_le

theorem gap_eq_zero_iff :
    fig.C_star * A.Xlim - A.Flim = 0 ↔ ∀ n, A.drop n = 0 := by
  have hz : fig.C_star * A.Xlim - A.Flim = 0 ↔ HasSum A.drop 0 :=
    ⟨fun h => h ▸ A.hasSum_drop, A.hasSum_drop.unique⟩
  rw [hz, hasSum_zero_iff_of_nonneg A.drop_nonneg, funext_iff]
  rfl

theorem ratio_eq_iff :
    A.Flim / A.Xlim = fig.C_star ↔ ∀ n,
      EqOn (A.s n) (fig.tFam fig.C_star) (Icc (A.a n) (A.g n)) ∧ A.y n = starAngles fig := by
  rw [div_eq_iff A.Xlim_pos.ne', eq_comm, ← sub_eq_zero, A.gap_eq_zero_iff]
  exact forall_congr' fun n => (A.step_loss n).2

variable (fig : LimitFigureBounds)

private theorem stationary_subset (n : ℕ) :
    Icc (armArg fig (fun _ => starAngles fig) n) fig.g_star ⊆ J_anchor fig.H := by
  refine Icc_subset_Icc ?_ (g_mem_anchor fig fig.hrootA.2.1).2
  cases n with
  | zero => exact le_rfl
  | succ n => exact (j_mem_anchor fig fig.hrootA.2.1).1

def stationary : Arm fig where
  y _ := starAngles fig
  s _ := fig.tFam fig.C_star
  mem _ := fig.hrootA.2.1
  continuous n := by
    intro x hx
    have ht := fig.hrootA.2.2.1.1 x (stationary_subset fig n hx)
    exact (ht.2.2.2.mono (stationary_subset fig n)).continuousWithinAt
  control n x hx := matched_control fig fig.hrootA.1 (stationary_subset fig n hx)

theorem stationary_ratio : (stationary fig).Flim / (stationary fig).Xlim = fig.C_star :=
  (stationary fig).ratio_eq_iff.mpr fun _ => ⟨fun _ _ => rfl, rfl⟩

theorem stationary_calibration :
    (stationary fig).Flim = fig.C_star * (stationary fig).Xlim :=
  (div_eq_iff (stationary fig).Xlim_pos.ne').mp (stationary_ratio fig)

theorem ratio_maximum :
    IsGreatest (Set.range fun B : Arm fig => B.Flim / B.Xlim) fig.C_star := by
  refine ⟨⟨stationary fig, stationary_ratio fig⟩, ?_⟩
  rintro _ ⟨B, rfl⟩
  exact B.ratio_le

end Arm

end

end DelaunayChains.LimitFigure
