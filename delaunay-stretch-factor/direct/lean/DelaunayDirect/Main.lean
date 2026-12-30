import DelaunayDirect.GPBridge
import DelaunayDirect.LowerBridge
import DelaunayDirect.MinimalFailure
import DelaunayDirect.SaturatedTrials
import DelaunayDirect.WordTransfer
import DelaunayDirect.PriceBridge

namespace DelaunayDirect

open DirectModel

structure DirectNumericCert where
  M : MatchingRootBounds
  P : ProfileBounds M
  ivl : IntervalBounds M P
  hCap : PreliminaryCap
  hPrice : PriceBridge.PriceBridgeCert M P
  hMatchAngles : StripConstruction.MatchAngleBounds M
  hSumBounds : (StripConstruction.GroupProfile.ofMatch M).SumBounds

noncomputable def DirectNumericCert.ofChecks (M : MatchingRootBounds) (P : ProfileBounds M)
    (hCap : PreliminaryCap) (hPrice : PriceBridge.PriceBridgeCert M P)
    (hβx : M.beta_fam M.C_circ M.x_star ∈ Set.Ioo (5957 / 10000) (5959 / 10000))
    (hβy : M.beta_fam M.C_circ M.y_star ∈ Set.Ioo (6882 / 10000) (6884 / 10000))
    (hT : T_b (Real.pi - M.x_star - M.y_star) ∈ Set.Ioo (7121 / 10000) (7124 / 10000))
    (hR : R_b (Real.pi - M.x_star - M.y_star) ∈ Set.Ioo (293 / 10000) (295 / 10000))
    (hs : (StripConstruction.GroupProfile.ofMatch M).SumBounds) : DirectNumericCert where
  M := M
  P := P
  ivl := {
    r1_root := MediumAngles.r₁ M
    hr1_bounds := by
      have hr := (PriceBridge.crossingSigns_of_cert P hPrice.delayed).r₁_spec.1
      norm_num [Set.mem_Ioo] at hr ⊢
      exact hr
    hF_gt_204 := by linarith only [Real.pi_gt_three, M.hr0_bounds.2] }
  hCap := hCap
  hPrice := hPrice
  hMatchAngles := ⟨M.hbeta_r0_bounds, hβx, hβy, hT, hR⟩
  hSumBounds := hs

theorem direct_delaunay_upper_bound (cert : DirectNumericCert) :
    DelaunayUpperBound cert.M.C_circ :=
  WordTransfer.upper_bound_of_two_sign_price MinimalFailure.minimalFailureContract SaturatedTrials.saturationContract
    (WordTransfer.transferContract.cap_U0 cert.hCap) cert.M.hC_lo cert.M.hC_hi
    (PriceBridge.twoSignPrice cert.M cert.P cert.ivl cert.hPrice)

theorem direct_delaunay_lower_witnesses (cert : DirectNumericCert) :
    DelaunayWitnesses cert.M.C_circ :=
  (LowerBridge.coreLowerContract cert.M cert.hMatchAngles cert.hSumBounds).exists_core

theorem direct_delaunay_gp_witnesses (cert : DirectNumericCert) :
    DelaunayGPWitnesses cert.M.C_circ :=
  GPBridge.gpContract.witnesses_to_gp (direct_delaunay_lower_witnesses cert)

theorem direct_delaunay_rational_gp_witnesses (cert : DirectNumericCert) :
    ∀ ε : ℝ, 0 < ε → ∃ (X : Finset Pt) (DX : DelaunayTriangulation X) (x y : X),
      GeneralPosition X ∧ RationalSites X ∧ x ≠ y ∧
      cert.M.C_circ - ε < d_D DX x y / dist x y :=
  GPBridge.exists_rational_gp_witness (direct_delaunay_lower_witnesses cert)

theorem exact_direct_delaunay_stretch (cert : DirectNumericCert) :
    C_D = cert.M.C_circ ∧ C_D_gp = cert.M.C_circ ∧ C_lo15 < C_D ∧ C_D < C_hi15 :=
  WordTransfer.exact_stretch_of_bounds (direct_delaunay_upper_bound cert)
    (direct_delaunay_gp_witnesses cert) cert.M.hC_lo cert.M.hC_hi

end DelaunayDirect
