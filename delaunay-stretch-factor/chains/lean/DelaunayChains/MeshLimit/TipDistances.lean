module

public import DelaunayChains.MeshLimit.SigmaCover
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public noncomputable section

namespace DelaunayChains.MeshLimit

open Filter

private theorem le_liminf_of_deficits {a : ℝ} {d : ℕ → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, a - δ < d n) :
    (a : EReal) ≤ liminf (fun n => (d n : EReal)) atTop := by
  refine (le_liminf_iff).mpr fun b hb => ?_
  obtain ⟨r, hbr, hra⟩ := EReal.exists_between_coe_real hb
  have hr := h (a - r) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hra))
  rw [sub_sub_cancel] at hr
  exact hr.mono fun _ hn => hbr.trans (EReal.coe_lt_coe_iff.mpr hn)

namespace FiniteMesh

variable {D : MeshData} (M : FiniteMesh D) (C : ChordDisks D)

def leftSite (n : ℕ) : M.sites n := ⟨D.leftTip, (M.tips_mem n).1⟩

def rightSite (n : ℕ) : M.sites n := ⟨D.rightTip, (M.tips_mem n).2⟩

theorem dist_tipSites (n : ℕ) :
    dist (M.leftSite n) (M.rightSite n) = dist D.leftTip D.rightTip := rfl

def tipDistance (n : ℕ) : ℝ :=
  d_D (M.triangulation C n) (M.leftSite n) (M.rightSite n)

def tipRatio (n : ℕ) : ℝ :=
  M.tipDistance C n / dist (M.leftSite n) (M.rightSite n)

variable {G : ChordSweep D} {F Fe : Pt → ℝ} (L : MeshLabels G F Fe)
  {l : ℝ} (hne : D.leftTip ≠ D.rightTip) (htips : F D.rightTip - F D.leftTip = 2 * l)

include L hne htips

theorem not_frequently_short {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ᶠ n in atTop, M.tipDistance C n ≤ 2 * l - δ := by
  intro hshort
  obtain ⟨j, hj, p, _, P, _, _, ha⟩ := exists_short_path_limit (T := 2 * l)
    (M.triangulation C) compact_frameBox convex_frameBox
    (fun n => (M.subset_K n).trans D.in_box)
    (fun n => (M.tips_mem n).1) (fun n => (M.tips_mem n).2) hne hδ hshort
  have hlt : P.a < 2 * l := ha.trans_lt (sub_lt_self _ hδ)
  exact hlt.not_ge (M.tip_label_le_time C hj.tendsto_atTop (fun n => (p n).val) L P
    (P.lengths.eventually_le_const hlt) htips)

theorem eventually_tipDistance_gt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 2 * l - δ < M.tipDistance C n :=
  (not_frequently.mp (M.not_frequently_short C L hne htips hδ)).mono
    fun _ hn => lt_of_not_ge hn

theorem eventually_walkCost_gt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ p : (M.triangulation C n).graph.Walk (M.leftSite n) (M.rightSite n),
      2 * l - δ < walkCost dist p :=
  (M.eventually_tipDistance_gt C L hne htips hδ).mono fun _ hn p =>
    hn.trans_le (d_D_le_walkCost _ _ _ p)

theorem le_liminf_tipDistance :
    ((2 * l : ℝ) : EReal) ≤ liminf (fun n => (M.tipDistance C n : EReal)) atTop :=
  le_liminf_of_deficits fun _ => M.eventually_tipDistance_gt C L hne htips

variable {U : ℝ} (hcal : 2 * l = U * dist D.leftTip D.rightTip)
include hcal

theorem eventually_tipRatio_gt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, U - ε < M.tipRatio C n := by
  have hsep := dist_pos.mpr hne
  filter_upwards [M.eventually_tipDistance_gt C L hne htips (mul_pos hε hsep)] with n hn
  rw [tipRatio, dist_tipSites, lt_div_iff₀ hsep, sub_mul, ← hcal]
  exact hn

theorem le_liminf_tipRatio :
    (U : EReal) ≤ liminf (fun n => (M.tipRatio C n : EReal)) atTop :=
  le_liminf_of_deficits fun _ => M.eventually_tipRatio_gt C L hne htips hcal

end FiniteMesh

end DelaunayChains.MeshLimit
