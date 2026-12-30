import DelaunayChains.Interfaces
import DelaunayChains.MeshLimit.TipDistances

namespace DelaunayChains.MeshLimit

open Filter Interfaces

variable {D : MeshData} (M : FiniteMesh D) {fig : LimitFigureBounds}
  (P : FigureContract fig) (C : ChordDisks D)
  {G : ChordSweep D} {Fe : Pt → ℝ} (L : MeshLabels G P.F_label Fe)
  (hleft : D.leftTip = P.T_tip_star) (hright : D.rightTip = P.T_tip)

include hleft hright

theorem mesh_tip_calibration :
    D.leftTip ≠ D.rightTip ∧
    P.F_label D.rightTip - P.F_label D.leftTip = 2 * P.L_tip ∧
    2 * P.L_tip = fig.C_star * dist D.leftTip D.rightTip := by
  rw [hleft, hright]
  refine ⟨dist_pos.mp ?_, P.hlabel_tips, ?_⟩
  · rw [P.hdist_tips]
    exact mul_pos two_pos P.hTx_pos
  · rw [P.hdist_tips, P.hL_eq, mul_left_comm]

include C L

theorem FiniteMesh.calibrated_liminf :
    ((2 * P.L_tip : ℝ) : EReal) ≤ liminf (fun n => (M.tipDistance C n : EReal)) atTop ∧
    (fig.C_star : EReal) ≤ liminf (fun n => (M.tipRatio C n : EReal)) atTop := by
  obtain ⟨hne, htips, hcal⟩ := mesh_tip_calibration P hleft hright
  exact ⟨M.le_liminf_tipDistance C L hne htips, M.le_liminf_tipRatio C L hne htips hcal⟩

theorem FiniteMesh.exists_tip_mesh {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ¬Collinear ℝ (M.sites n : Set Pt) ∧
      dist (M.leftSite n) (M.rightSite n) = 2 * P.T_x ∧
      fig.C_star - ε < M.tipRatio C n := by
  obtain ⟨hne, htips, hcal⟩ := mesh_tip_calibration P hleft hright
  obtain ⟨n, hn⟩ := (M.eventually_tipRatio_gt C L hne htips hcal hε).exists
  refine ⟨n, M.noncollinear n, ?_, hn⟩
  rw [M.dist_tipSites, hleft, hright, P.hdist_tips]

theorem meshLower : DelaunayWitnesses fig.C_star := by
  intro ε hε
  let M := D.finiteMesh
  obtain ⟨n, _, hsep, hratio⟩ := M.exists_tip_mesh P C L hleft hright hε
  refine ⟨M.sites n, M.triangulation C n, M.leftSite n, M.rightSite n, dist_pos.mp ?_, hratio⟩
  rw [hsep]
  exact mul_pos two_pos P.hTx_pos

def chordMeshContract (hSigma : D.sigma = P.Sigma) : MeshContract fig P where
  K_compact := D.K
  Fe := Fe
  hSigma_sub_K := fun _ hp => D.boundary (.inl (.inl (hSigma.symm.subset hp)))
  hK_compact := D.compact
  hFe_cont := L.continuous
  hFe_eq := fun _ hp => L.agrees (hSigma.symm.subset hp)
  lower_witnesses := meshLower P C L hleft hright

end DelaunayChains.MeshLimit
