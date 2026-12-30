import DelaunayDirect.StripConstruction.BlockJoins
import DelaunayDirect.StripConstruction.NumericAux
import DelaunayDirect.StripConstruction.PairJoinMargin
import DelaunayDirect.StripConstruction.WordRatio

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real Filter DirectModel
open scoped EuclideanGeometry

theorem GroupProfile.ofMatch_strictJoins (M : MatchingRootBounds) (h : MatchAngleBounds M) :
    (ofMatch M).StrictJoins M.a0 :=
  ⟨M.hr0_bounds.2.trans (lt_trans (by norm_num) h.beta₀.1),
    h.betaX.2.trans (lt_trans (by norm_num) h.T.1),
    h.R.2.trans (lt_trans (by norm_num) h.betaY.1)⟩

namespace GroupWord

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)

theorem diagonal_tie (i : Fin k) (j : Fin n) :
    let e := (w.group i).state j.castSucc
    let f := (w.group i).state j.succ
    ∠ f.B e.B e.A + ∠ f.B f.A e.A = π := by
  rw [PairSchedule.state_succ]
  exact ActiveEdge.pair_diagonal_tie ..

def foldSum (i : Fin k) (j l : Fin n) : ℝ :=
  let A := (w.group i).finish.A
  ∠ (w.switchState i j.succ).B (w.switchState i j.castSucc).B A +
    ∠ (w.switchState i j.succ).B (w.switchState i l.succ).B A

theorem foldSum_eq (i : Fin k) (j l : Fin n) (hjl : j.succ = l.castSucc) :
    w.foldSum i j l = π - SwitchSchedule.gap n :=
  w.schedule.sw.opposite_sum_eq (Set.right_mem_Icc.mpr
    (SwitchSchedule.gap_pos w.schedule.sw.hn).le) (w.group i).finish j l hjl

structure InteriorSums : Prop where
  seam : ∠ Fan.base (w.fan.P 1) (w.fan.P 0) +
    ∠ (w.fan.P 0) (reflectPt (w.fan.P 1)) Fan.base = π
  spoke : ∀ j : ℕ, j + 2 ≤ n →
    ∠ (w.fan.P (j + 1)) (w.fan.P j) Fan.base +
      ∠ Fan.base (w.fan.P (j + 2)) (w.fan.P (j + 1)) = π
  diagonal : ∀ (i : Fin k) (j : Fin n),
    let e := (w.group i).state j.castSucc
    let f := (w.group i).state j.succ
    ∠ f.B e.B e.A + ∠ f.B f.A e.A = π
  fanPair : w.fanPairSum < π
  pairs : ∀ (i : Fin k) (j l : Fin n), j.succ = l.castSucc → (w.group i).joinSum j l < π
  pairSwitch : ∀ i, w.pairSwitchSum i < π
  folds : ∀ (i : Fin k) (j l : Fin n), j.succ = l.castSucc → w.foldSum i j l < π
  switchPair : ∀ i j : Fin k, i.succ = j.castSucc → w.switchPairSum i j < π

theorem eventually_interiorSums {a : ℝ} (ha : IsCosineRoot a) (hm : p.JoinMargin)
    (hj : p.StrictJoins a) :
    ∀ᶠ m : ℕ in atTop, GroupSchedule p m ∧ ∀ (l : ℕ) (u : GroupWord p m l), u.InteriorSums := by
  filter_upwards [GroupSchedule.eventually_valid p, PairSchedule.eventually_joinSum_lt_pi hm,
    eventually_strict_joins ha hj] with m hs hp hjm
  refine ⟨hs, fun l u => ?_⟩
  obtain ⟨hf, hx, hy⟩ := hjm l u
  refine ⟨u.fan.seam_tie, fun _ h => u.fan.spoke_tie h, u.diagonal_tie, hf,
    fun i => hp (u.group i), hx, ?_, hy⟩
  intro i j v hjv
  rw [u.foldSum_eq i j v hjv]
  exact sub_lt_self _ (SwitchSchedule.gap_pos hs.sw.hn)

variable (M : MatchingRootBounds) (h : MatchAngleBounds M)

include h in
theorem eventually_interiorSums_ofMatch :
    ∀ᶠ m : ℕ in atTop, GroupSchedule (GroupProfile.ofMatch M) m ∧
      ∀ (l : ℕ) (u : GroupWord (GroupProfile.ofMatch M) m l), u.InteriorSums :=
  eventually_interiorSums M.ha0_root (GroupProfile.ofMatch_joinMargin M)
    (GroupProfile.ofMatch_strictJoins M h)

include h in
theorem eventually_ratio_and_interiorSums_ofMatch {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, 0 < l ∧ ∀ᶠ m : ℕ in atTop,
      ∃ u : GroupWord (GroupProfile.ofMatch M) m l,
        u.InteriorSums ∧ 9 / 10 < x u.finish.A ∧ M.C_circ - ε < u.finish.L / x u.finish.A := by
  filter_upwards [eventually_ratio_ofMatch M hε] with l hl
  refine ⟨hl.1, ?_⟩
  filter_upwards [hl.2, eventually_interiorSums_ofMatch M h] with m hr hi
  exact ⟨ofSize hi.1 hl.1, hi.2 l _, hr.2 _⟩

end GroupWord
end DelaunayDirect.StripConstruction
