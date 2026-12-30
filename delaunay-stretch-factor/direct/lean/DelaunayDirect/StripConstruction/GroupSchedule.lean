import DelaunayDirect.StripConstruction.PairSchedule
import DelaunayDirect.StripConstruction.SwitchSharpness

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Set Filter DirectModel

structure GroupSchedule (p : GroupProfile) (n : ℕ) : Prop where
  hn : 4 ≤ n
  small : 1 / (n : ℝ) < p.β p.x_star
  sw : SwitchSchedule p.b n
  surplus : ∀ e : ActiveEdge,
    e.D + (sw.perturbed.finish e).D < sw.perturbed.length e

namespace GroupSchedule

theorem eventually_valid (p : GroupProfile) :
    ∀ᶠ n : ℕ in atTop, GroupSchedule p n := by
  have hd := (d_ratio_mem p.b_bounds.1 p.b_le_one).1
  filter_upwards [eventually_ge_atTop 4,
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const p.beta_x_pos,
    SwitchSchedule.eventually_strict_run p.b_bounds.1 p.b_le_one hd] with n hn ht hw
  obtain ⟨sw, _, _, _, h⟩ := hw
  exact ⟨hn, ht, sw, fun e => (h e).1⟩

variable {p : GroupProfile} {n : ℕ} (h : GroupSchedule p n)

def first (F : Fan n) : PairSchedule p n :=
  ⟨F.initial, p.fan_start F, h.sw.hn, h.small⟩

def later (e : ActiveEdge) (he : e.r = p.y_star) : PairSchedule p n :=
  ⟨e, he.symm ▸ p.y_start, h.sw.hn, h.small⟩

def run : SwitchRun n := h.sw.perturbed

theorem turn : h.run.b = p.b := h.sw.turn _

theorem strict_folds : h.run.StrictFolds := h.sw.strict_fold

theorem acute (i : Fin n) : (h.run.q i).θ < π / 2 := by
  have hg := right_mem_Icc.mpr (SwitchSchedule.gap_pos h.sw.hn).le
  exact (SwitchSchedule.angleRange_subset h.sw.hb h.sw.h1 (h.sw.angles_mem hg i).1).2

theorem ratio_lt (e : ActiveEdge) : h.run.ratio e < d_ratio p.b :=
  (h.run.ratio_lt_d_ratio e (h.surplus e).le).trans_eq (congrArg d_ratio h.turn)

variable (s : PairSchedule p n)

def finish : ActiveEdge := s.finish.switch h.run (h.surplus s.finish).le

theorem finish_r : (h.finish s).r = p.y_star := by
  change π - s.finish.r - h.run.b = p.y_star
  rw [s.finish_r, h.turn, GroupProfile.b, sub_sub_cancel]

theorem finish_interior : (h.finish s).r ∈ interior domR :=
  (h.finish_r s).symm ▸ p.y_interior

theorem finish_labels :
    (h.finish s).L = (h.run.finish s.finish).f ∧ (h.finish s).low = s.finish.L :=
  s.finish.switch_labels h.run (h.surplus _).le

theorem finish_x :
    x (h.finish s).A = x s.finish.A + (h.finish s).D * cos p.y_star := by
  calc
    _ = x s.finish.A + (h.finish s).D * cos (h.finish s).r :=
      s.finish.switch_x h.run (h.surplus _).le
    _ = _ := by rw [h.finish_r]

theorem finish_D_lt : (h.finish s).D < d_ratio p.b * s.start.D := by
  have hd := (d_ratio_mem p.b_bounds.1 p.b_le_one).1
  calc
    _ < d_ratio p.b * s.finish.D := (div_lt_iff₀ s.finish.pos).mp (h.ratio_lt s.finish)
    _ < _ := mul_lt_mul_of_pos_left s.finish_D_lt hd

end GroupSchedule
end DelaunayDirect.StripConstruction
