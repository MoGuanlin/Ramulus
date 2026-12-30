import DelaunayChains.ExactValue.RootIdentification
import DelaunayChains.ExactValue.FiniteStages
import Mathlib.Analysis.Real.Pi.Bounds

namespace DelaunayChains.ExactValue

open Interfaces ODEModel

variable {S : ShootingBounds} {B : BoxBounds S} {fig : LimitFigureBounds}

theorem pi_half_lt_level (S : ShootingBounds) : L_pi2 < S.C := by
  refine lt_trans ?_ S.hC_lo
  unfold L_pi2 C_lo18
  linarith only [Real.pi_lt_d2]

theorem chain_inequality (caps : MaximalChainContract) (signed : CriterionContract)
    (potential : PotentialContract S B) (switches : SwitchContract S B) :
    ChainInequality S.C :=
  signed.sufficiency caps (pi_half_lt_level S).le (switches.criterion potential)

theorem delaunay_upper_bound (caps : MaximalChainContract) (signed : CriterionContract)
    (potential : PotentialContract S B) (switches : SwitchContract S B) :
    DelaunayUpperBound S.C :=
  (chain_inequality caps signed potential switches).delaunayUpperBound

theorem tip_calibration (P : FigureContract fig) (E : MeshContract fig P)
    (roots : RootContract S fig) :
    0 < dist P.T_tip_star P.T_tip ∧
      (E.Fe P.T_tip - E.Fe P.T_tip_star) / dist P.T_tip_star P.T_tip = S.C := by
  rw [P.hdist_tips, E.hFe_eq _ P.hT_mem, E.hFe_eq _ P.hTstar_mem, P.hlabel_tips]
  have hsep := mul_pos two_pos P.hTx_pos
  refine ⟨hsep, (div_eq_iff hsep.ne').mpr ?_⟩
  rw [P.hL_eq, roots.roots_agree.1]
  ring

theorem tip_ratio_iff (P : FigureContract fig) (roots : RootContract S fig)
    {X : Finset Pt} (D : DelaunayTriangulation X) (u v : X)
    (hsep : dist u v = dist P.T_tip_star P.T_tip) (ε : ℝ) :
    u ≠ v ∧ (S.C - ε < d_D D u v / dist u v ↔
      2 * P.L_tip - ε * (2 * P.T_x) < d_D D u v) := by
  rw [P.hdist_tips] at hsep
  have hpos : 0 < dist u v := hsep.symm ▸ mul_pos two_pos P.hTx_pos
  refine ⟨dist_pos.mp hpos, ?_⟩
  rw [lt_div_iff₀ hpos, hsep, P.hL_eq, roots.roots_agree.1]
  ring_nf

theorem delaunay_int_gp_lower_bound (gp : IntegerCoordinatesContract)
    (P : FigureContract fig) (E : MeshContract fig P)
    (roots : RootContract S fig) : DelaunayIntGPWitnesses S.C := by
  intro ε hε
  have hhalf := half_pos hε
  obtain ⟨X, D, u, v, hne, hmesh⟩ := E.lower_witnesses (ε / 2) hhalf
  obtain ⟨Y, D', u', v', hgp, hint, hne', happrox⟩ :=
    gp.approx_pair X D u v hne (ε / 2) hhalf
  refine ⟨Y, D', u', v', hgp, hint, hne', ?_⟩
  rw [roots.roots_agree.1]
  calc
    fig.C_star - ε = fig.C_star - ε / 2 - ε / 2 := by ring
    _ < d_D D u v / dist u v - ε / 2 := sub_lt_sub_right hmesh _
    _ < d_D D' u' v' / dist u' v' := happrox

theorem dyadic_threshold (S : ShootingBounds) {ε : ℝ} (hε : 0 < ε) :
    ∃ (l : ℕ) (a : ℚ), IsLeast {n : ℕ | (1 / 2 : ℝ) ^ n < ε} l ∧
      0 < (a : ℝ) ∧ (a : ℝ) < S.C ∧ S.C < (a : ℝ) + (1 / 2 : ℝ) ^ l := by
  have hex := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  let l := Nat.find hex
  have hpos : 0 < S.C := lt_trans (by unfold C_lo18; norm_num) S.hC_lo
  have hlt : max 0 (S.C - (1 / 2 : ℝ) ^ l) < S.C :=
    max_lt hpos (sub_lt_self _ (by positivity))
  obtain ⟨a, ha, hC⟩ := exists_rat_btwn hlt
  obtain ⟨ha₀, ha'⟩ := max_lt_iff.mp ha
  exact ⟨l, a, ⟨Nat.find_spec hex, fun _ hn => Nat.find_min' hex hn⟩,
    ha₀, hC, sub_lt_iff_lt_add.mp ha'⟩

theorem integer_certificate_at_tolerance (gp : IntegerCoordinatesContract)
    (P : FigureContract fig) (E : MeshContract fig P)
    (roots : RootContract S fig) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℚ) (m : ℕ), 0 < (a : ℝ) ∧ (a : ℝ) < S.C ∧ S.C - ε < (a : ℝ) ∧
      IsLeast {k | StagePass a k} m ∧
      ∃ X ∈ stageCandidates m, ∃ (D : DelaunayTriangulation X) (u v : X) (d : ℕ),
        GeneralPosition X ∧ IntegerSites X ∧ u ≠ v ∧ RoundedCertificate D u v a m d ∧
        S.C - ε < d_D D u v / dist u v := by
  obtain ⟨l, a, hl, ha, hlt, hnear⟩ := dyadic_threshold S hε
  have hgap : S.C - ε < (a : ℝ) :=
    sub_lt_iff_lt_add.mpr (hnear.trans (add_lt_add_right hl.1 _))
  have lower := delaunay_int_gp_lower_bound gp P E roots
  obtain ⟨m, hm⟩ := exists_first_passing_stage lower ha hlt
  obtain ⟨_, X, hX, D, u, v, hgp, hint, hne, d, hd⟩ := hm.1
  exact ⟨a, m, ha, hlt, hgap, hm, X, hX, D, u, v, d, hgp, hint, hne, hd,
    hgap.trans (hd.sound hne ha)⟩

theorem exact_delaunay_stretch (caps : MaximalChainContract) (signed : CriterionContract)
    (potential : PotentialContract S B) (switches : SwitchContract S B)
    (gp : IntegerCoordinatesContract) (P : FigureContract fig) (E : MeshContract fig P) :
    C_D = S.C ∧ C_D_gp = S.C ∧ C_D_int_gp = S.C ∧ C_lo18 < C_D ∧ C_D < C_hi18 := by
  have upper := delaunay_upper_bound caps signed potential switches
  have lower := delaunay_int_gp_lower_bound gp P E (rootContract S fig)
  obtain ⟨h, hgp, hint⟩ := C_D_eq_C_D_gp_eq_int_of_bounds upper lower
  exact ⟨h, hgp, hint, S.hC_lo.trans_eq h.symm, h.trans_lt S.hC_hi⟩

end DelaunayChains.ExactValue
