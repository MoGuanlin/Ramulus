import DelaunayDirect.SignChanges.CornerBoxes

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ExitInterval ProfileGrid

noncomputable section

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "C" => M.C_circ
local notation "R" => P.R_zero
local notation "V" => P.V_ext
local notation "S" => domExt M.a0

namespace IsExitInverse

variable {c x : ℝ}

theorem divisor_pos (hf : IsExitInverse c f) (hx : x ∈ Icc c (π - c)) :
    0 < 1 + cos (f x) := by
  have h := hf.value x hx
  have hc : c ≤ π / 2 := by linarith only [hx.1, hx.2]
  exact add_pos_of_pos_of_nonneg zero_lt_one (cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr (half_pos pi_pos).le).trans h.1.le, h.2.trans hc⟩)

theorem dj (hf : IsExitInverse c f) (hx : x ∈ Icc c (π - c)) :
    HasDerivWithinAt (fun z => exitJ z (f z)) (exitJ' x (f x) (exitJ x (f x)))
      (Icc c (π - c)) x := by
  have hd := (hf.divisor_pos hx).ne'
  have hn := ((Real.hasDerivAt_cos x).const_sub 1).hasDerivWithinAt (s := Icc c (π - c))
  refine (hn.div ((hf.df x hx).cos.const_add 1) hd).congr_deriv ?_
  unfold exitJ' exitJ
  field_simp
  ring

theorem j_top (hf : IsExitInverse T f) : exitJ F (f F) = 1 := by
  have hF : T ≤ F := by linarith only [M.hr0_bounds.2, pi_gt_three]
  have hd := (hf.divisor_pos (right_mem_Icc.mpr hF)).ne'
  rw [hf.at_top] at hd
  rw [exitJ, hf.at_top, cos_pi_sub, sub_neg_eq_add, div_self hd]

end IsExitInverse

namespace Corner

variable {A y φ t u : ℝ} {w : FacePoint} {I J J₀ : ExitInterval}

theorem cornerJ_iff (hg : I.OnGrid) :
    CornerJ I.hi ↔ units I.hi < 35184372088832 := by
  obtain ⟨l, r, rfl⟩ := hg
  simp only [CornerJ, raw, units_grid]
  rw [← show grid 35184372088832 = 2 by norm_num [grid],
    ProfileSearch.grid_strictMono.lt_iff_lt]

theorem jp_iff (x : Exit) :
    CornerJ (State.jp x).hi ↔ units (State.jp x).hi < 35184372088832 :=
  cornerJ_iff (OnGrid.outward _)

theorem Region.displacement (h : Region M A y φ t) (hf : IsExitInverse T f)
    (run : GridInverse cA J) (atCut : GridInverse tBox J₀)
    (test : CornerJ (State.jp (exitRanges cA J J₀)).hi) :
    F - (A - f A) - T ∈ Icc 0 ((F - A) ^ 2) := by
  have sub : Icc A F ⊆ Icc T F := fun _ hz => (h.angles hz).2
  refine exit_displacement (j := fun z => exitJ z (f z))
    (jp := fun z => exitJ' z (f z) (exitJ z (f z))) (sub_nonneg.mp h.xi.1)
    (fun z hz => (hf.df z (sub hz)).mono sub) (fun _ hz => (hf.dj (sub hz)).mono sub)
    hf.at_top hf.j_top (fun z hz => (hf.slope z (sub hz)).2) ?_
  exact fun _ hz => (h.mem_jp hf run atCut hz).2.trans_lt test

theorem profile_fields {v p k : ℝ}
    (hm : ModeSlope C T R F V .middle y v p (some k)) (hy : y < R) :
    v = G_of C V y ∧ p = C * sin y + derivWithin V S y ∧
      k = C * cos y + derivWithin (derivWithin V S) S y := by
  cases hm with
  | profile h =>
    have hs : y ∈ S := ⟨h.1, by linarith only [hy, P.hR_bounds.2]⟩
    rw [ProfileRoot.slope_eq_deriv P hs, ProfileRoot.curvature_eq_deriv P hs]
    exact ⟨rfl, rfl, rfl⟩
  | quadratic h => exact (hy.not_ge h.1).elim

theorem continuousOn_gg (D : SmoothProfile P .middle) :
    ContinuousOn D.gg (Ico T R) := by
  have sub : Ico T R ⊆ S := fun _ h => ⟨h.1, by linarith only [h.2, P.hR_bounds.2]⟩
  have hc : ContinuousOn (fun z => C * cos z) (Ico T R) :=
    (continuous_const.mul continuous_cos).continuousOn
  apply (hc.add ((ProfileRoot.continuousOn_curvature P).mono sub)).congr
  intro z hz
  have hm : z ∈ ExitMode.middle.yRange T F := ⟨hz.1, hz.2.le.trans (root_bounds P).1.le⟩
  exact (profile_fields (D.mode z hm) hz.2).2.2

theorem initial_profile {v p k : ℝ} (hm : ModeSlope C T R F V .middle T v p (some k)) :
    v = G_of C V T ∧ p = C * sin T + odeRHS C T (V T) := by
  have hs : T ∈ S := ⟨le_rfl, (ProfileRoot.start_lt_end M).le⟩
  have h := profile_fields hm (start_lt_root P)
  have hd := (P.hV_ext_reg.2 T hs).2.derivWithin (ProfileRoot.uniqueDiffOn_ext M T hs)
  exact ⟨h.1, by rw [h.2.1, hd]⟩

structure Germ (P : ProfileBounds M) (f : ℝ → ℝ) (w : FacePoint)
    (Q : ExitSegment (-(F - w.A)) (w.y - T)) : Prop where
  target : Q.target w.φ = w
  angle : Q.A₀ = F
  exit : Q.y₀ = T
  smooth : Q.Smooth
  inverse : ∀ q ∈ Icc (0 : ℝ) 1, f (Q.A q) = Q.f q
  mode : ∀ q ∈ Icc (0 : ℝ) 1, ModeSlope C T P.R_zero F P.V_ext
    .middle (Q.y q) (Q.G q) (Q.g q) (some (Q.gg q))

theorem Region.germ (h : Region M w.A w.y w.φ t) (hw : OuterData M P .middle w u)
    (hf : IsExitInverse T f) :
    ∃ Q : ExitSegment (-(F - w.A)) (w.y - T), Germ P f w Q := by
  obtain ⟨D, hp, hk⟩ := smooth_middle_at P hw.slope
  have hv := modeSlope_value P hw.slope
  have ha : MapsTo (SignChanges.coord F (-(F - w.A))) (Icc 0 1) (Icc T F) :=
    fun _ hq => (h.segment P hq).1.2
  have hy : MapsTo (SignChanges.coord T (w.y - T)) (Icc 0 1) (Ico T R) :=
    fun _ hq => (h.segment P hq).2.1.2
  have hm : MapsTo (SignChanges.coord T (w.y - T)) (Icc 0 1) (ExitMode.middle.yRange T F) :=
    fun _ hq => ⟨(hy hq).1, (hy hq).2.le.trans (root_bounds P).1.le⟩
  let Q := D.segment hf ha hm
  have ht : Q.target w.φ = w := by
    simp only [ExitSegment.target, ExitSegment.A, ExitSegment.y, Q, SmoothProfile.segment,
      Function.comp_apply, SignChanges.coord, one_mul, neg_sub, add_sub_cancel,
      hw.exit_eq hf, ← hv, ← hp, ← hk]
  refine ⟨Q, ht, rfl, rfl, ⟨?_, ?_⟩, fun _ _ => rfl, fun _ hq => D.mode _ (hm hq)⟩
  · exact (continuousOn_gg D).comp Q.cy hy
  · intro q hq
    have hc := Ioo_subset_Icc_self hq
    exact D.dg_coord hm hc (.inl (hy hc).2.ne)

namespace Germ

variable {Q : ExitSegment (-(π - r0_of M.a0 - w.A)) (w.y - r0_of M.a0)} (g : Germ P f w Q)

include g

theorem initial (hf : IsExitInverse T f) :
    Q.f 0 = T ∧ Q.G 0 = G_of C V T ∧ Q.g 0 = C * sin T + odeRHS C T (V T) := by
  have h₀ := left_mem_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)
  have hm := g.mode 0 h₀
  have he := g.inverse 0 h₀
  simp only [ExitSegment.A, ExitSegment.y, SignChanges.coord, zero_mul, add_zero,
    g.angle, g.exit, hf.at_top] at hm he
  exact ⟨he.symm, initial_profile hm⟩

theorem displacement (h : Region M w.A w.y w.φ t) (hf : IsExitInverse T f)
    (run : GridInverse cA J) (atCut : GridInverse tBox J₀)
    (test : CornerJ (State.jp (exitRanges cA J J₀)).hi) :
    F - (Q.A 1 - Q.f 1) - T ∈ Icc 0 ((F - w.A) ^ 2) := by
  have ha : Q.A 1 = w.A := congrArg FacePoint.A g.target
  rw [← g.inverse 1 (right_mem_Icc.mpr zero_le_one), ha]
  exact h.displacement hf run atCut test

theorem partials (h : Region M w.A w.y w.φ t) (hf : IsExitInverse T f)
    (run : GridInverse cA J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (hi : MiddleGrid I) (ht : t ∈ I.carrier) :
    ∀ q ∈ Icc (0 : ℝ) 1, (box.face .middle J J₀ I).PartialBounds Q C t w.φ q := by
  have ha : Q.A 1 = w.A := congrArg FacePoint.A g.target
  have hy : Q.y 1 = w.y := congrArg FacePoint.y g.target
  have hr : Region M (Q.A 1) (Q.y 1) w.φ t := by rwa [ha, hy]
  exact hr.partials g.angle g.exit hf run atCut hs hc hi ht g.inverse g.mode

end Germ

theorem Region.timeTest_of_slice {D : Candidates} {σ : ℝ}
    (h : Region M w.A w.y w.φ t) (hw : OuterData M P .middle w u)
    (hf : IsExitInverse T f) (run : GridInverse cA J) (atCut : GridInverse tBox J₀)
    (hs : Steps) (hc : CurvatureChecks) (hi : MiddleGrid I) (ht : t ∈ I.carrier)
    (test : CornerJ (State.jp (exitRanges cA J J₀)).hi)
    (hσ : σ = min D.b (π - t))
    (ha : CornerAngles (cos w.A / sin w.A) (cos σ / sin σ) (sin w.φ))
    (hGT : D.G T = 0) (hx : T + sin σ ∈ D.X σ)
    (hk : D.k σ (T + sin σ) =
      P_pi2 - σ + sin σ - C * sin (T + σ) + 2 * sin σ * (C * cos T - 1))
    (check : let e := box.face .middle J J₀ I
             ∀ c ∈ cBox.carrier, ∀ s ∈ e.state.φ.s.carrier, ∀ z ∈ e.Z0.carrier,
             ∀ a ∈ (State.DA e.x e.g).carrier, ∀ b ∈ (State.Dy e.x e.g).carrier,
             ∀ d ∈ e.E0A.carrier, ∀ v ∈ e.E0y.carrier, CornerSlopes c s z a b d v) :
    TimeTest M P D w t := by
  obtain ⟨Q, g⟩ := h.germ hw hf
  obtain ⟨hf₀, hG, hg⟩ := g.initial hf
  have hr := g.displacement h hf run atCut test
  have hq := g.partials h hf run atCut hs hc hi ht
  have h₁ := (hq 1 (right_mem_Icc.mpr zero_le_one)).values
  have hA : Q.A 1 = w.A := congrArg FacePoint.A g.target
  have hT : D.G T = Q.G 0 := by rw [hGT, hG, G_of, P.hV_ext_reg.1]; ring
  rw [← g.target]
  refine .corner Q g.smooth g.angle g.exit hf₀ hG hg h.time h.xi h.eta hr h.orientation
    hσ (by rwa [hA]) hT hx hk ?_
  intro i hi' j hj k hk' l hl
  exact check _ h₁.cost _ h₁.state.orientation.1 _ h₁.mem_Z0
    _ (hq i hi').state.baseAngle _ (hq j hj).state.baseExit
    _ (hq k hk').baseAngle _ (hq l hl).baseExit

end Corner

end

end DelaunayDirect.SignChanges
