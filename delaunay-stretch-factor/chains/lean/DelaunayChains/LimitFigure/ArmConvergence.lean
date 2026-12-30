import DelaunayChains.LimitFigure.ArmSequence

namespace DelaunayChains.LimitFigure

open ODEModel Set Filter
open scoped Topology

noncomputable section

def RunState.XF (p : RunState) : ℝ × ℝ := (p.X, p.F)

theorem RunState.dist_XF_eq {p q : RunState} (h : |q.X - p.X| ≤ q.F - p.F) :
    dist q.XF p.XF = q.F - p.F := by
  simp only [XF, Prod.dist_eq, Real.dist_eq, abs_of_nonneg ((abs_nonneg _).trans h),
    max_eq_right h]

namespace Arm

variable {fig : LimitFigureBounds} (A : Arm fig)

theorem summable_height : Summable (fun n => (A.start n).h) :=
  Summable.of_nonneg_of_le (fun n => (A.start_height_pos n).le) A.start_height_le
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left fig.H)

theorem summable_gain : Summable A.gain :=
  Summable.of_nonneg_of_le A.gain_nonneg (fun n => (A.step_increments n).2)
    (A.summable_height.mul_left (11 / 10))

theorem summable_abs_X : Summable (fun n => |(A.start (n + 1)).X - (A.start n).X|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => (A.step_increments n).1)
    A.summable_gain

theorem summable_abs_F : Summable (fun n => |(A.start (n + 1)).F - (A.start n).F|) :=
  A.summable_gain.abs

def motion (n m : ℕ) (x : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range m, dist (A.run n (x (i + 1))).XF (A.run n (x i)).XF) +
    dist (A.start (n + 1)).XF (A.finish n).XF

theorem motion_eq_gain (n m : ℕ) (x : ℕ → ℝ) (hx : MonotoneOn x (Iic m))
    (ha : x 0 = A.a n) (hg : x m = A.g n) : A.motion n m x = A.gain n := by
  have hmem (i : ℕ) (hi : i ≤ m) : x i ∈ Icc (A.a n) (A.g n) := by
    rw [← ha, ← hg]
    exact ⟨hx (Nat.zero_le m) hi (Nat.zero_le i), hx hi self_mem_Iic hi⟩
  have hsum : (∑ i ∈ Finset.range m, dist (A.run n (x (i + 1))).XF (A.run n (x i)).XF) =
      (A.run n (x m)).F - (A.run n (x 0)).F := by
    refine (Finset.sum_congr rfl ?_).trans (Finset.sum_range_sub (fun i => (A.run n (x i)).F) m)
    intro i hi
    have h := Finset.mem_range.mp hi
    exact RunState.dist_XF_eq ((A.isRun n).increments (A.run_height_pos n (A.a n))
      (hmem i h.le) (hmem (i + 1) h) (hx h.le h (Nat.le_succ i))).1
  rw [motion, hsum, ha, hg, run_initial, RunState.dist_XF_eq (A.switch_increments n).1]
  exact sub_add_sub_cancel' _ _ _

theorem summable_motion (m : ℕ → ℕ) (x : ℕ → ℕ → ℝ)
    (hx : ∀ n, MonotoneOn (x n) (Iic (m n))) (ha : ∀ n, x n 0 = A.a n)
    (hg : ∀ n, x n (m n) = A.g n) : Summable (fun n => A.motion n (m n) (x n)) :=
  A.summable_gain.congr fun n => (A.motion_eq_gain n (m n) (x n) (hx n) (ha n) (hg n)).symm

def Xlim : ℝ := (A.start 0).X + ∑' n, ((A.start (n + 1)).X - (A.start n).X)

def Flim : ℝ := 2 * fig.H + ∑' n, A.gain n

theorem Flim_ge : 2 * fig.H ≤ A.Flim := le_add_of_nonneg_right (tsum_nonneg A.gain_nonneg)

theorem Flim_pos : 0 < A.Flim := (mul_pos zero_lt_two fig.hH_root.1).trans_le A.Flim_ge

private theorem tendsto_of_summable_increments (z : ℕ → ℝ)
    (hz : Summable (fun n => z (n + 1) - z n)) :
    Tendsto z atTop (𝓝 (z 0 + ∑' n, (z (n + 1) - z n))) := by
  refine (hz.hasSum.tendsto_sum_nat.const_add (z 0)).congr' (.of_forall fun n => ?_)
  rw [Finset.sum_range_sub, add_comm, sub_add_cancel]

theorem tendsto_start_height : Tendsto (fun n => (A.start n).h) atTop (𝓝 0) :=
  A.summable_height.tendsto_atTop_zero

theorem tendsto_start_X : Tendsto (fun n => (A.start n).X) atTop (𝓝 A.Xlim) :=
  tendsto_of_summable_increments (fun n => (A.start n).X) A.summable_abs_X.of_abs

theorem tendsto_start_F : Tendsto (fun n => (A.start n).F) atTop (𝓝 A.Flim) :=
  tendsto_of_summable_increments (fun n => (A.start n).F) A.summable_gain

theorem tendsto_run {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Icc (A.a n) (A.g n)) :
    Tendsto (fun n => (A.run n (x n)).h) atTop (𝓝 0) ∧
    Tendsto (fun n => (A.run n (x n)).X) atTop (𝓝 A.Xlim) ∧
    Tendsto (fun n => (A.run n (x n)).F) atTop (𝓝 A.Flim) := by
  have hp : Tendsto (fun n => (A.run n (x n)).XF) atTop (𝓝 (A.Xlim, A.Flim)) := by
    refine (A.tendsto_start_X.prodMk_nhds A.tendsto_start_F).congr_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) A.tendsto_start_height)
    obtain ⟨hX, hF⟩ := A.run_increments n (hx n)
    rw [dist_comm]
    exact (RunState.dist_XF_eq hX).trans_le hF.le
  exact ⟨squeeze_zero (fun n => (A.run_height_pos n (x n)).le)
    (fun n => A.run_height_le n (hx n)) A.tendsto_start_height, hp.fst_nhds, hp.snd_nhds⟩

def potential (n : ℕ) : ℝ :=
  runPotential fig.C_star (fig.tFam fig.C_star) (A.a n)
    (A.start n).h (A.start n).X (A.start n).F

@[simp] theorem potential_zero : A.potential 0 = 0 := runPotential_initial fig fig.hrootA.1

theorem potential_succ (n : ℕ) :
    A.potential (n + 1) = postSwitchPotential fig fig.C_star (A.y n)
      (A.finish n).h (A.finish n).X (A.finish n).F := rfl

theorem tendsto_runPotential {x : ℕ → ℝ} (hx : ∀ n, x n ∈ Icc (A.a n) (A.g n)) :
    Tendsto (fun n => runPotential fig.C_star (fig.tFam fig.C_star) (x n)
      (A.run n (x n)).h (A.run n (x n)).X (A.run n (x n)).F)
      atTop (𝓝 (A.Flim - fig.C_star * A.Xlim)) := by
  let Z := Z_of fig.C_star (fig.tFam fig.C_star) (fun _ => 0)
  have hc : ContinuousOn Z (J_anchor fig.H) :=
    fun _ hy => (hasDerivWithinAt_Z fig.hrootA.2.2.1.1 hy).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨hh, hX, hF⟩ := A.tendsto_run hx
  have hz : Tendsto (fun n => (A.run n (x n)).h * Z (x n)) atTop (𝓝 0) :=
    hh.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := M)
      (.of_forall fun n => hM (x n) (A.interval_subset n (hx n))))
  simpa only [runPotential, Z, add_zero] using (hF.sub (hX.const_mul fig.C_star)).add hz

theorem tendsto_potential : Tendsto A.potential atTop (𝓝 (A.Flim - fig.C_star * A.Xlim)) := by
  unfold potential
  simpa only [run_initial] using
    A.tendsto_runPotential (x := A.a) (fun n => left_mem_Icc.mpr (A.a_lt_g n).le)

end Arm

end

end DelaunayChains.LimitFigure
