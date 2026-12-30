import DelaunayDirect.SignChanges.FaceCenter
import DelaunayDirect.SignChanges.CornerH

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Real Set ProfileRoot

noncomputable section

variable {M : MatchingRootBounds} {P : ProfileBounds M} {r₁ v : ℝ}

local notation "T" => r0_of M.a0
local notation "β" => M.beta_fam M.C_circ

theorem beta_agree (P : ProfileBounds M) :
    EqOn β P.beta_ext (Icc T (135 / 100)) := by
  intro r hr
  have hd : r ∈ domR := ⟨le_trans (by norm_num) (M.hr0_bounds.1.le.trans hr.1), hr.2⟩
  have he : r ∈ domExt M.a0 := ⟨hr.1, hr.2.trans (by norm_num)⟩
  have hb := M.hbeta_mem _ M.hmatch.1.1 r hd
  have hp := IsRoot.of_min hb (M.hbeta_min _ M.hmatch.1.1 r hd)
  rw [← P.hV_ext_agree r hd] at hp
  have hu := (profile_root_iff P he (coeffB_gt_one he)).mp hp
  rw [← (half_spec hb).2, hu, (half_spec (P.hbeta_ext_mem r he)).2]

theorem core_start_angle (P : ProfileBounds M) (hs : Steps) (ha : StartAngleChecks) :
    β T ∈ Ioo (10692 / 10000) (10693 / 10000) := by
  have ht : T ∈ Icc T (135 / 100) := ⟨le_rfl, M.hr0_bounds.2.le.trans (by norm_num)⟩
  rw [beta_agree P ht]
  exact ha.subset (mem_bBox P hs)

theorem IsCrossing.parametrizes (h : IsCrossing P r₁) {D : Candidates} (hv : T ≤ v)
    (hx : D.X v = Icc (T + sin (min v (P.beta_ext T))) (π - T + sin T)) :
    Parametrizes D T v (frozenX P.beta_ext T r₁ v) := by
  have hr : r₁ ∈ Icc T (135 / 100) := ⟨h.domain.1, h.domain.2.trans (by norm_num)⟩
  have hb := beta_agree P
  rw [← hb (left_mem_Icc.mpr (hr.1.trans hr.2))] at hx
  have hp := Parametrizes.of_beta M hr ((hb hr).trans h.eq) hv hx
  have he : EqOn (frozenX P.beta_ext T r₁ v) (frozenX β T r₁ v) (Icc T (π - T)) := by
    intro r hmem
    by_cases hl : r ≤ r₁
    · rw [frozenX, frozenX, hb ⟨hmem.1, hl.trans hr.2⟩]
    · simp only [frozenX, hl, ↓reduceIte]
  refine ⟨hp.continuous.congr he, ?_, he.image_eq.trans hp.image⟩
  intro x hx y hy hxy
  rw [he hx, he hy]
  exact hp.increasing hx hy hxy

open scoped Topology

local notation "S" => domExt M.a0
local notation "b" => P.beta_ext T
local notation "x₀" => (T + sin b)

theorem IsCrossing.frozen_endpoints (h : IsCrossing P r₁) (hs : Steps)
    (ha : StartAngleChecks) (hv : b ≤ v) :
    frozenX P.beta_ext T r₁ v T ∈ x0Box.carrier ∧
      frozenX P.beta_ext T r₁ v (π - T) ∈ xUBox.carrier := by
  have hf : r₁ < π - T := by linarith [h.domain.2, M.hr0_bounds.2, pi_gt_three]
  have ht : T ≤ v := le_trans M.hr0_bounds.2.le
    (le_trans (by norm_num) ((ha.subset (mem_bBox P hs)).1.le.trans hv))
  simp only [frozenX, h.domain.1, hf.not_ge, ↓reduceIte, min_eq_right hv, min_eq_right ht]
  exact ⟨mem_x0Box P hs ha, mem_xUBox M⟩

variable {k : ℝ → ℝ}

theorem IsCrossing.freePiece_of_param (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks)
    {B : ℝ → ℝ} (hB : EqOn B P.V_ext (Icc T P.R_zero)) (hv : b ≤ v)
    (hk : ∀ r ∈ Icc T (π - T), k (frozenX P.beta_ext T r₁ v r) =
      rawK M.C_circ B (min v (frozenD P.beta_ext T r₁ r)) r) :
    FreePiece P r₁ k := by
  intro r hr
  have hrR : r ∈ Icc T P.R_zero :=
    ⟨hr.1, hr.2.trans (h.domain.2.trans (le_trans (by norm_num) P.hR_bounds.1.le))⟩
  have ha := (clock_monotonicity P hs hc).1.antitoneOn
  have hm := (ha (h.free_subset_clock (left_mem_Icc.mpr h.domain.1))
    (h.free_subset_clock hr) hr.1).trans hv
  have he := hk r ⟨hr.1, hrR.2.trans (root_bounds P).1.le⟩
  simpa only [frozenX, frozenD, hr.2, ↓reduceIte, min_eq_right hm, rawK, hB hrR] using he

theorem IsCrossing.frozen_start_deriv (h : IsCrossing P r₁) (hs : Steps)
    (hc : ClockChecks) (hk : FreePiece P r₁ k) :
    HasDerivWithinAt k (derivWithin (rawK M.C_circ P.V_ext b) (Ici T) T) (Ici x₀) x₀ := by
  have ht : T < r₁ := M.hr0_bounds.2.trans (lt_trans (by norm_num) h.bracket.1)
  have sub : Icc T r₁ ⊆ S := Icc_subset_Icc le_rfl (h.domain.2.trans (by norm_num))
  have hinit := left_mem_Icc.mpr ht.le
  have htS := sub hinit
  have hm := (clock_monotonicity P hs hc).2.mono h.free_subset_clock
  have hspeed := (clock_on_prefix P hs hc (h.free_subset_clock hinit)).2
  have hb := (diffBeta P T htS).hasDerivWithinAt
  have hx := (hasDerivAt_id' T).hasDerivWithinAt.add hb.sin
  have hcont := continuousOn_id.add (continuous_sin.comp_continuousOn
    ((diffBeta P).continuousOn.mono sub))
  have hn : S ∈ 𝓝[≥] T := Icc_mem_nhdsGE (start_lt_end M)
  rw [start_partial, derivWithin_of_mem_nhdsWithin hn (uniqueDiffWithinAt_Ici T) (diffValue P T htS)]
  refine right_deriv_of_param (x := fun r => r + sin (P.beta_ext r))
    ht hcont hm (hx.mono_of_mem_nhdsWithin hn)
    (lt_trans (by norm_num) hspeed) ?_
  have hd := rawK_along (diffValue P T htS).hasDerivWithinAt hb (rawDerivative_beta P htS)
  exact ((hd.mono sub).congr_of_mem hk hinit).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht)

theorem IsCrossing.mem_frozen_start (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks)
    (ha : StartAngleChecks) (hk : FreePiece P r₁ k) :
    k x₀ ∈ k0Box.carrier ∧ derivWithin k (Ici x₀) x₀ ∈ k0pBox.carrier := by
  rw [hk T (left_mem_Icc.mpr h.domain.1),
    (h.frozen_start_deriv hs hc hk).derivWithin (uniqueDiffWithinAt_Ici x₀)]
  exact ⟨mem_k0Box P hs ha, mem_k0pBox P hs ha⟩

theorem IsCrossing.frozen_start (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks)
    (ht : StartChecks) (hk : FreePiece P r₁ k) :
    b ∈ Ioo (10692 / 10000) (10693 / 10000) ∧ k x₀ < 0 ∧ 0 < derivWithin k (Ici x₀) x₀ := by
  rw [hk T (left_mem_Icc.mpr h.domain.1),
    (h.frozen_start_deriv hs hc hk).derivWithin (uniqueDiffWithinAt_Ici x₀)]
  exact start_signs P hs ht

end

end DelaunayDirect.SignChanges.ProfileGrid

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ProfileGrid

noncomputable section

variable {M : MatchingRootBounds} {P : ProfileBounds M}
local notation "C" => M.C_circ
local notation "T" => r0_of M.a0
local notation "F" => (π - T)

variable (P) in
theorem stationary_clip {D : Candidates} {w : FacePoint} {u p : ℝ}
    (ha : w.A ∈ Icc T F) (hf : w.f ∈ Ioc 0 T) (hv : D.G F = profileG P F)
    (hsigns : (cos w.A * cos w.φ + sin w.A * u) * cos (exitR w.A w.f F - w.φ) ∈
      Icc (stationN C w.f F (derivWithin (profileG P) (Iic F) F))
        (stationN C w.f F (derivWithin (profileG P) (Ici F) F)))
    (hd : D.LA w C u F p = 0) :
    ∃! g, ModeSlope C T P.R_zero F P.V_ext .clip F (profileG P F) g none ∧
      Stationary C w.A w.f (exitJ w.A w.f) F w.φ u (profileG P F) g := by
  have hc : 0 < C := lt_trans (by norm_num [C_lo15]) M.hC_lo
  have hA := ha.2.trans_lt (F_lt_pi M)
  have hs := (sin_pos_of_pos_of_lt_pi (hf.1.trans_le (hf.2.trans ha.1)) hA).ne'
  have hs' := sin_pos_of_pos_of_lt_pi hf.1 ((hf.2.trans ha.1).trans_lt hA)
  rw [(dProfileG_left_F P).derivWithin (uniqueDiffWithinAt_Iic F),
    (dProfileG_right_F P).derivWithin (uniqueDiffWithinAt_Ici F)] at hsigns
  obtain ⟨g, ⟨⟨m, hm⟩, hn⟩, hu⟩ := clip_slope («T» := T) (R := P.R_zero) (V := P.V_ext)
    hc hs' hsigns.1 hsigns.2
  rw [profileG_F] at hv ⊢
  refine ⟨g, ⟨?_, ?_⟩, fun g' h => hu g' ⟨⟨.clip, h.1⟩, h.2.product⟩⟩
  · rwa [← (modeSlope_none_iff P hm).mp rfl]
  · have hz : D.LA w C u F g = 0 := by
      rw [D.LA_eq w C u F g hc.ne' hs, ← D.LA_eq w C u F p hc.ne' hs, hd]
    unfold Candidates.LA at hz
    rw [hv] at hz
    exact stationary_of_fixed_y hs (sub_le_sub_left hf.2 π) hn hz

theorem OuterData.gj_bounds {m : ExitMode} {x : FacePoint} {u : ℝ} {B : OuterBox}
    (hx : OuterData M P m x u) (hB : B.Contains x) (hs : Steps) (hq : CurvatureChecks)
    (hg : B.exits.OnGrid) (hb : (modeBox m).Covers B.exits) :
    x.G = profileG P x.y ∧ (gj B.exits m).Encloses x.G x.g x.gg :=
  ⟨modeSlope_value P hx.slope, mem_gj P hs hq hg hb hB.exit hx.slope⟩

theorem TimeLeaf.lower_of_frozen {D : Candidates} {w : FacePoint} {u l r m r₁ : ℝ}
    (h : IsCrossing P r₁) (hs : Steps) (hc : ClockChecks)
    (hb : D.b = P.beta_ext T) (hr : r ≤ π - D.b)
    (hx : D.X (max T r) = Icc (T + sin (min (max T r) D.b)) (F + sin T))
    (hk : FrozenPrice P r₁ (max T r) (D.k (max T r)))
    (cover : MinimizerCover D w T C u (testY T m) (max T r) (frozenX P.beta_ext T r₁ (max T r))
      (derivWithin (D.k (max T r)) (D.X (max T r))) (tBox.hull fBox).lo (tBox.hull fBox).hi) :
    TimeLeaf M P D w u l r := by
  rw [hb] at hx
  have hv := le_max_left T r
  have hp := h.parametrizes hv hx
  have hd := (hk.inward_slopes hp h hs hc hv).1
  have hbox := ExitInterval.hull_covers (mem_tBox M.ha0_root) (mem_fBox M.ha0_root)
  exact .lower_of_cover ((h.cut_lt_start hs hc).le.trans hb.ge) hr hp hd
    (Icc_subset_uIcc.trans hbox) cover

variable {f : ℝ → ℝ}

variable (M) in
theorem Corner.top_mem : F ∈ cA.carrier ∩ Icc T F := by
  have h := mem_fBox M.ha0_root
  exact ⟨ExitInterval.hull_covers (ExitInterval.mem_sub h mem_eps) h right_mem_uIcc,
    right_mem_Icc.mpr (by linarith only [M.hr0_bounds.2, pi_gt_three])⟩

theorem Corner.gridInverse_cA (hf : IsExitInverse T f) : GridInverse cA (fFor cA) := by
  have h := (top_mem M).1
  exact gridInverse hf cA_grid (h.1.trans h.2)

theorem Corner.mem_fFor_top (hf : IsExitInverse T f) : T ∈ (fFor cA).carrier := by
  have h := (gridInverse_cA hf).mem hf (top_mem M)
  rwa [hf.at_top] at h

theorem Corner.Region.jp_fFor {A y φ t z : ℝ} (h : Region M A y φ t)
    (hf : IsExitInverse T f) (hz : z ∈ Icc A F) :
    exitJ' z (f z) (exitJ z (f z)) ∈
      (ExitInterval.raw 15535032137695 15538506530276).carrier := by
  rw [← jp_raw (fFor tBox)]
  exact h.mem_jp hf (gridInverse_cA hf) (gridInverse_tBox hf) hz

theorem Corner.Region.displacement_fFor {A y φ t : ℝ} (h : Region M A y φ t)
    (hf : IsExitInverse T f) : F - (A - f A) - T ∈ Icc 0 ((F - A) ^ 2) :=
  h.displacement hf (gridInverse_cA hf) (gridInverse_tBox hf) jp_checked

theorem Corner.Germ.h_bounds {w : FacePoint} {t i j : ℝ}
    {Q : ExitSegment (-(F - w.A)) (w.y - T)} (g : Germ P f w Q)
    (h : Region M w.A w.y w.φ t) (hf : IsExitInverse T f)
    (hs : Steps) (hc : CurvatureChecks) (hi : i ∈ Icc (0 : ℝ) 1) (hj : j ∈ Icc (0 : ℝ) 1) :
    18 / 10 < Q.Dy i ∧ Q.DA j < 1 := by
  have hp := g.partials h hf (gridInverse_cA hf) (gridInverse_tBox hf) hs hc
    cornerTime_grid h.mem_time
  exact ⟨h_checked.bounds.1.trans_le (hp i hi).state.baseExit.1,
    (hp j hj).state.baseAngle.2.trans_lt h_checked.bounds.2⟩

theorem TimeCover.corner_fFor {D : Candidates} {B : OuterBox} {m : ExitMode}
    {I : ExitInterval} {W : Set ℝ} {l r r₁ : ℝ} (hf : IsExitInverse T f)
    (hs : Steps) (hc : CurvatureChecks) (ha : StartAngleChecks)
    (margins : ∀ i : Fin 32, CornerMarginTest (ExitInterval.units (Corner.margin
      (Corner.box.face .middle (fFor Corner.cA) (fFor tBox) (Corner.slice i))).lo))
    (hr : T ≤ r₁) (hb : D.b = P.beta_ext T) (hG : D.G T = profileG P T)
    (price : ∀ σ ∈ Icc T D.b, D.X σ = Icc (T + sin (min σ D.b)) (F + sin T) ∧
      FrozenPrice P r₁ σ (D.k σ))
    (hl : I.lo ≤ l) (hu : r ≤ I.hi)
    (test : let Q := I.trimTime B.angles
            Q.lo ≤ Q.hi → Corner.Guard m B.angles B.exits B.orientations I) :
    TimeCover B.Ahi (fun i j => ∀ x u, OuterData M P m x u → B.Contains x →
      u ∈ W → TimeLeaf M P D x u i j) l r :=
  TimeCover.corner_grid hf (Corner.gridInverse_cA hf) (gridInverse_tBox hf) hs hc ha
    (Corner.checks_fFor Corner.h_checked margins) hr hb hG price hl hu test

end

end DelaunayDirect.SignChanges
