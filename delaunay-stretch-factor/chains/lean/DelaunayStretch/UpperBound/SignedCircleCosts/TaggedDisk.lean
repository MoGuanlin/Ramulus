module

public import DelaunayStretch.UpperBound.SignedCircleCosts.SharedGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.SignedCircleCosts
open Real Set Side Ladder

variable {n : ℕ} {A : DiskChain n} {i : Fin (n + 1)} {j : Fin (n + 2)}
  {O : Disk} {a φ b ψ : ℝ}

private theorem contact_mem_disk (hon : ∀ s, A.pos (tag j s) ∈ O.circle) :
    A.contact j ∈ O.closedDisk :=
  (convex_closedBall O.center O.radius).segment_subset
    (Metric.sphere_subset_closedBall (hon upper)) (Metric.sphere_subset_closedBall (hon lower))
    (A.contact_mem_G j)

def centerAngle (O : Disk) : ℝ := arcsin (y O.center / O.radius)

theorem centerAngle_spec (A : DiskChain n) (i : Fin (n + 1)) :
    |centerAngle (A.disk i)| < π / 2 ∧
      y (A.disk i).center = (A.disk i).radius * sin (centerAngle (A.disk i)) := by
  have hne : A.contact i.castSucc ≠ A.contact i.succ :=
    fun he => (A.contacts i.castSucc_lt_succ).ne (congrArg x he)
  have hm := midpoint_mem_openSegment (𝕜 := ℝ) (A.contact i.castSucc) (A.contact i.succ)
  have hd := ((A.disk i).mem_openDisk _).mp (openSegment_subset_ball_of_ne
    (contact_mem_disk (A.entrance_on i)) (contact_mem_disk (A.exit_on i)) hne hm)
  have hy : y (midpoint ℝ (A.contact i.castSucc) (A.contact i.succ)) = 0 := by
    obtain ⟨u, v, _, _, _, he⟩ := hm
    rw [← he]
    change u * y (A.contact i.castSucc) + v * y (A.contact i.succ) = 0
    simp [A.axis]
  have hr := (A.disk i).radius_pos
  rw [← sq_lt_sq₀ dist_nonneg hr.le, dist_sq_coordinates, hy, zero_sub, neg_sq] at hd
  have h : |y (A.disk i).center / (A.disk i).radius| < 1 := by
    rw [abs_div, abs_of_pos hr, div_lt_one hr]
    exact abs_lt_of_sq_lt_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_lt hd) hr.le
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  refine ⟨abs_lt.mpr ⟨neg_pi_div_two_lt_arcsin.mpr hl, arcsin_lt_pi_div_two.mpr hu⟩, ?_⟩
  rw [centerAngle, sin_arcsin hl.le hu.le, mul_div_cancel₀ _ hr.ne']

private theorem terminal_angles (O : Disk) (s : Side) :
    tipAngle 0 (centerAngle O) s = -O.arcHalfAngle s ∧
    tipAngle π (-centerAngle O) s = O.arcHalfAngle s := by
  cases s <;> simp only [tipAngle, centerAngle, Disk.arcHalfAngle, height, neg_neg,
    arccos_eq_pi_div_two_sub_arcsin, neg_div, arcsin_neg] <;> constructor <;> ring

theorem GateAt.source (A : DiskChain n) :
    GateAt A 0 (A.disk 0) 0 (centerAngle (A.disk 0)) := by
  have hy : y (A.pos .source) = 0 := by rw [← A.start, A.axis]
  have hx : x (A.pos .source) < x (A.disk 0).center := by
    have hd := (A.disk 0).abs_sub_x_le (contact_mem_disk (A.exit_on 0)) A.source_on
      ((A.axis _).trans hy.symm)
    have ht := A.contacts (Fin.succ_pos (0 : Fin (n + 1)))
    simp only [A.start] at ht
    by_contra! he
    rw [abs_of_nonneg (sub_nonneg.mpr he)] at hd
    linarith only [ht, (le_abs_self _).trans hd]
  obtain ⟨hf, hc⟩ := centerAngle_spec A 0
  refine ⟨(point_gates hc hf).1, hf, fun s => ?_⟩
  rw [tag_zero, tip_eq_arcPoint, (terminal_angles _ _).1,
    ← (A.disk 0).arcPos_left s A.source_on hy hx, (A.disk 0).arcPoint_arcPos s A.source_on]

theorem GateAt.sink (A : DiskChain n) :
    GateAt A (Fin.last (n + 1)) (A.disk (Fin.last n)) π (-centerAngle (A.disk (Fin.last n))) := by
  have hy : y (A.pos .sink) = 0 := by rw [← A.finish, A.axis]
  have hx : x (A.disk (Fin.last n)).center < x (A.pos .sink) := by
    have hd := (A.disk _).abs_sub_x_le (contact_mem_disk (A.entrance_on (Fin.last n)))
      A.sink_on ((A.axis _).trans hy.symm)
    have ht := A.contacts (Fin.castSucc_lt_last (Fin.last n))
    simp only [A.finish] at ht
    by_contra! he
    rw [abs_of_nonpos (sub_nonpos.mpr he)] at hd
    linarith only [ht, (neg_le_abs _).trans hd]
  obtain ⟨hf, hc⟩ := centerAngle_spec A (Fin.last n)
  refine ⟨(point_gates hc hf).2, by rwa [abs_neg], fun s => ?_⟩
  rw [tag_last, tip_eq_arcPoint, (terminal_angles _ _).2,
    ← (A.disk _).arcPos_right s A.sink_on hy hx, (A.disk _).arcPoint_arcPos s A.sink_on]

structure DiskGates (A : DiskChain n) (i : Fin (n + 1)) (a φ b ψ : ℝ) : Prop where
  entrance : GateAt A i.castSucc (A.disk i) a φ
  exit : GateAt A i.succ (A.disk i) b ψ

theorem exists_diskGates (A : DiskChain n) (i : Fin (n + 1)) :
    ∃ a φ b ψ, DiskGates A i a φ b ψ := by
  obtain ⟨a, φ, ha⟩ : ∃ a φ, GateAt A i.castSucc (A.disk i) a φ := by
    cases i using Fin.cases with
    | zero => exact ⟨_, _, GateAt.source A⟩
    | succ k =>
      rw [Fin.castSucc_succ]
      exact exists_gateAt A k _ fun s => (A.gate_on k s).2
  obtain ⟨b, ψ, hb⟩ : ∃ b ψ, GateAt A i.succ (A.disk i) b ψ := by
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last]; exact ⟨_, _, GateAt.sink A⟩
    | cast k => exact exists_gateAt A k _ fun s => (A.gate_on k s).1
  exact ⟨a, φ, b, ψ, ha, hb⟩

@[simp] theorem levelSign_zero (A : DiskChain n) : levelSign A 0 = 0 := by
  simp [levelSign]

@[simp] theorem levelSign_last (A : DiskChain n) : levelSign A (Fin.last (n + 1)) = 0 := by
  simp [levelSign, DiskChain.h]

theorem width_mul_levelSign (hend : A.d (Fin.last (n + 1)) = 0) (j : Fin (n + 2)) :
    2 * A.h j * levelSign A j = A.d j := by
  cases j using Fin.cases with
  | zero => simp
  | succ k =>
    cases k using Fin.lastCases with
    | last => simp [hend]
    | cast k =>
      rw [levelSign, DiskChain.h, mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ (A.g_pos k).ne']

namespace DiskGates

variable (g : DiskGates A i a φ b ψ)
include g

theorem turn_bound : |ψ - φ| ≤ b - a := by
  apply tip_order_iff.mp
  intro s
  rw [← g.entrance.arcPos_eq, ← g.exit.arcPos_eq]
  exact A.ordered i s

theorem lt : a < b := by
  have hd := g.turn_bound
  refine (sub_nonneg.mp ((abs_nonneg _).trans hd)).lt_of_ne ?_
  rintro rfl
  rw [sub_self, abs_nonpos_iff, sub_eq_zero] at hd
  subst ψ
  exact (A.contacts i.castSucc_lt_succ).ne
    (congrArg x (g.entrance.visit_eq.symm.trans g.exit.visit_eq))

theorem rail_upper : A.rail i upper = (A.disk i).radius * (b - a - (ψ - φ)) := by
  rw [DiskChain.rail, g.entrance.arcPos_eq, g.exit.arcPos_eq]
  simp only [tipAngle]
  ring

theorem rail_lower : A.rail i lower = (A.disk i).radius * (b - a + (ψ - φ)) := by
  rw [DiskChain.rail, g.entrance.arcPos_eq, g.exit.arcPos_eq]
  simp only [tipAngle]
  ring

theorem mean_eq : (A.rail i upper + A.rail i lower) / 2 = (A.disk i).radius * (b - a) := by
  rw [g.rail_upper, g.rail_lower]
  ring

theorem tied_iff : |ψ - φ| = b - a ↔ A.rail i upper = 0 ∨ A.rail i lower = 0 := by
  rw [abs_eq (sub_nonneg.mpr g.lt.le), g.rail_upper, g.rail_lower, mul_eq_zero, mul_eq_zero,
    or_iff_right (A.disk i).radius_pos.ne', or_iff_right (A.disk i).radius_pos.ne',
    sub_eq_zero, add_eq_zero_iff_neg_eq]
  simp only [eq_comm (a := ψ - φ)]

theorem rail_pos_of_terminal (hi : i = 0 ∨ i = Fin.last n) (s : Side) : 0 < A.rail i s := by
  have hd : |ψ - φ| < b - a := by
    rcases hi with rfl | rfl
    · have ha := (g.entrance.unique (GateAt.source A)).1
      subst a
      have hr := g.entrance.gate.reverse
      rw [sub_zero] at hr
      have ht := turn_lt_of_terminal g.exit.gate.reverse hr (sub_lt_self _ g.lt)
        (by rw [abs_sub_comm, sub_sub_cancel]; simpa using g.turn_bound)
      simpa only [abs_sub_comm φ ψ, sub_sub_cancel, sub_zero] using ht
    · have hb := (g.exit.unique (GateAt.sink A)).1
      subst b
      exact turn_lt_of_terminal g.entrance.gate g.exit.gate g.lt g.turn_bound
  refine lt_of_le_of_ne (A.weight_nonneg (.rail i s)) fun he => hd.ne (g.tied_iff.mpr ?_)
  cases s
  · exact Or.inl he.symm
  · exact Or.inr he.symm

theorem turn (hend : A.d (Fin.last (n + 1)) = 0) :
    ψ - φ = levelSign A i.castSucc * sin a - levelSign A i.succ * sin b := by
  have hd := A.d_succ i
  rw [g.rail_upper, g.rail_lower, ← width_mul_levelSign hend i.castSucc,
    ← width_mul_levelSign hend i.succ, ← g.entrance.width_eq, ← g.exit.width_eq,
    halfWidth, halfWidth] at hd
  apply mul_left_cancel₀ (A.disk i).radius_pos.ne'
  linarith only [hd]

theorem reverse_turn (hend : A.d (Fin.last (n + 1)) = 0) :
    φ - ψ = levelSign A i.succ * sin (π - b) - levelSign A i.castSucc * sin (π - a) := by
  rw [sin_pi_sub, sin_pi_sub, ← neg_sub, g.turn hend, neg_sub]

end DiskGates

def diskExcess (R : ODERootData) (A : DiskChain n) (i : Fin (n + 1)) : ℝ :=
  (A.rail i upper + A.rail i lower) / 2 -
    R.U_star * (x (A.contact i.succ) - x (A.contact i.castSucc))

theorem DiskGates.excess_eq (g : DiskGates A i a φ b ψ) (R : ODERootData) :
    circleExcess R (A.disk i) a φ b ψ = diskExcess R A i := by
  rw [circleExcess, g.entrance.visit_eq, g.exit.visit_eq, diskExcess, g.mean_eq]

theorem DiskGates.reversed_excess_eq (g : DiskGates A i a φ b ψ) (R : ODERootData) :
    circleExcess R (reversed (A.disk i)) (π - b) ψ (π - a) φ = diskExcess R A i := by
  rw [circleExcess_reversed, g.excess_eq]

theorem sum_contact_progress (A : DiskChain n) :
    ∑ i : Fin (n + 1), (x (A.contact i.succ) - x (A.contact i.castSucc)) = A.L := by
  let f (j : Fin (n + 2)) := x (A.contact j)
  rw [Finset.sum_sub_distrib, A.L_eq, ← A.start, ← A.finish, sub_eq_sub_iff_add_eq_add,
    add_comm, add_comm (x (A.contact (Fin.last (n + 1))))]
  exact (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)

theorem P_eq_sum_means (hend : A.d (Fin.last (n + 1)) = 0)
    (hg : ∀ k : Fin n, |A.d k.castSucc.succ| ≤ A.g k.castSucc.succ)
    {a φ b ψ : Fin (n + 1) → ℝ} (g : ∀ i, DiskGates A i (a i) (φ i) (b i) (ψ i)) :
    A.P = ∑ i, (A.disk i).radius * (b i - a i) :=
  (A.P_eq_mean hend hg).trans (Finset.sum_congr rfl fun i _ => (g i).mean_eq)

theorem sum_diskExcess_of_le (R : ODERootData) (hend : A.d (Fin.last (n + 1)) = 0)
    (hg : ∀ k : Fin n, |A.d k.castSucc.succ| ≤ A.g k.castSucc.succ) :
    ∑ i, diskExcess R A i = A.P - R.U_star * A.L := by
  unfold diskExcess
  rw [Finset.sum_sub_distrib, ← A.P_eq_mean hend hg, ← Finset.mul_sum, sum_contact_progress]

theorem sum_diskExcess (R : ODERootData) (hs : A.IsSigned) :
    ∑ i, diskExcess R A i = A.P - R.U_star * A.L :=
  sum_diskExcess_of_le R hs.1 fun k => (hs.2 k).le

end DelaunayStretch.SignedCircleCosts
