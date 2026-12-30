import DelaunayDirect.SignChanges.StateHeight

namespace DelaunayDirect.SignChanges

open DirectModel Real Set Filter
open scoped Topology

noncomputable section

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ}
  {m : ExitMode} {B : OuterBox} {w : FacePoint} {u : ℝ}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "C" => M.C_circ
local notation "R" => P.R_zero
local notation "V" => P.V_ext

namespace ProfileGrid

structure SmoothProfile (P : ProfileBounds M) (m : ExitMode) where
  g : ℝ → ℝ
  gg : ℝ → ℝ
  mode : ∀ y ∈ m.yRange T F,
    ModeSlope C T P.R_zero F P.V_ext m y (profileG P y) (g y) (some (gg y))
  dG : ∀ y ∈ m.yRange T F, HasDerivWithinAt (profileG P) (g y) (m.yRange T F) y
  cg : ContinuousOn g (m.yRange T F)
  dg : ∀ y ∈ m.yRange T F, y ≠ P.R_zero → HasDerivWithinAt g (gg y) (m.yRange T F) y

variable (P) {x v p k : ℝ} {gg : Option ℝ}

theorem dMiddleGSlope_of_mode (h : ModeSlope C T R F V .middle x v p (some k)) (hn : x ≠ R) :
    HasDerivWithinAt (middleGSlope P) k (Icc T F) x := by
  cases h with
  | profile hx =>
    apply (dMiddleGSlope_profile P hx).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (hx.2.lt_of_ne hn))]
      with y hy h using ⟨hy.1, h⟩
  | quadratic hx =>
    apply (dMiddleGSlope_quadratic P hx).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ici_mem_nhds (hx.1.lt_of_ne hn.symm))]
      with y hy h using ⟨h, hy.2⟩

theorem smooth_middle_at (h : ModeSlope C T R F V .middle x v p gg) :
    ∃ D : SmoothProfile P .middle, p = D.g x ∧ gg = some (D.gg x) := by
  have hx : x ∈ Icc T F := h.y_mem ⟨(start_lt_root P).le, (root_bounds P).1.le⟩
  obtain ⟨k, rfl⟩ : ∃ k, gg = some k := by cases h <;> exact ⟨_, rfl⟩
  obtain ⟨hv, hp⟩ := middle_value_slope P h
  rw [hv, hp] at h
  have select (y : ℝ) (hy : y ∈ Icc T F) :
      ∃ z, ModeSlope C T R F V .middle y (profileG P y) (middleGSlope P y) (some z) ∧
        (y = x → z = k) := by
    by_cases he : y = x
    · subst y
      exact ⟨k, h, fun _ => rfl⟩
    · obtain ⟨z, hz⟩ := exists_middle_curvature P hy
      exact ⟨z, hz, fun e => (he e).elim⟩
  choose! d hd he using select
  exact ⟨⟨middleGSlope P, d, hd, fun _ => dProfileG P, continuousOn_middleGSlope P,
    fun y hy => dMiddleGSlope_of_mode P (hd y hy)⟩, hp, congrArg some (he x hx rfl).symm⟩

def upperProfile : SmoothProfile P .upper where
  g y := C * sin y
  gg y := C * cos y
  mode y hy := by rw [profileG_upper P hy]; exact .upper hy
  dG _ := dProfileG_upper P
  cg := (continuous_const.mul continuous_sin).continuousOn
  dg y _ _ := ((Real.hasDerivAt_sin y).const_mul C).hasDerivWithinAt

theorem smooth_profile_at (h : ModeSlope C T R F V m x v p gg) (hs : m ≠ .clip) :
    ∃ D : SmoothProfile P m, p = D.g x ∧ gg = some (D.gg x) := by
  cases m with
  | middle => exact smooth_middle_at P h
  | upper => cases h; exact ⟨upperProfile P, rfl, rfl⟩
  | clip => exact (hs rfl).elim

end ProfileGrid

open ProfileGrid

theorem ExitMode.convex_yRange (m : ExitMode) (t z : ℝ) : Convex ℝ (m.yRange t z) := by
  cases m <;> exact convex_Icc _ _

namespace ProfileGrid.SmoothProfile

variable (D : SmoothProfile P m) {A₀ y₀ a b q : ℝ}

def segment (hf : IsExitInverse T f)
    (ha : MapsTo (SignChanges.coord A₀ a) (Icc 0 1) (Icc T F))
    (hy : MapsTo (SignChanges.coord y₀ b) (Icc 0 1) (m.yRange T F)) : ExitSegment a b := by
  let A := SignChanges.coord A₀ a
  let y := SignChanges.coord y₀ b
  refine ⟨A₀, y₀, f ∘ A, profileG P ∘ y, D.g ∘ y, D.gg ∘ y, ?_, ?_, ?_, ?_, ?_⟩
  · have hpos : 0 < M.a0 := lt_trans (by norm_num) M.ha0_root.1
    exact fun _ hq => (hpos.trans_le (physical_sine (ha hq)).1).ne'
  · intro q hq
    have h := hf.value _ (ha hq)
    have ht : T ≤ π / 2 := by linarith only [(ha hq).1, (ha hq).2]
    have hc : 0 ≤ cos (f (A q)) := cos_nonneg_of_mem_Icc
      ⟨(neg_nonpos.mpr (half_pos pi_pos).le).trans h.1.le, h.2.trans ht⟩
    exact (add_pos_of_pos_of_nonneg zero_lt_one hc).ne'
  · exact fun q hq => (hf.df _ (ha hq)).comp q (coord_deriv _ _ _).hasDerivWithinAt ha
  · exact fun q hq => (D.dG _ (hy hq)).comp q (coord_deriv _ _ _).hasDerivWithinAt hy
  · exact D.cg.comp (by unfold y SignChanges.coord; fun_prop) hy

theorem dg_coord (hy : MapsTo (SignChanges.coord y₀ b) (Icc 0 1) (m.yRange T F))
    (hq : q ∈ Icc (0 : ℝ) 1) (hn : SignChanges.coord y₀ b q ≠ R ∨ b = 0) :
    HasDerivWithinAt (D.g ∘ SignChanges.coord y₀ b) (D.gg (SignChanges.coord y₀ b q) * b) (Icc 0 1) q := by
  rcases hn with hn | rfl
  · exact (D.dg _ (hy hq) hn).comp q (coord_deriv _ _ _).hasDerivWithinAt hy
  · simp only [Function.comp_def, SignChanges.coord, mul_zero, add_zero]
    exact hasDerivWithinAt_const _ _ _

end ProfileGrid.SmoothProfile

namespace OuterBox

structure SmoothMidpoints (B : OuterBox) (m : ExitMode) : Prop where
  angle : ParameterMidpointTest tBox.hi fBox.lo B.angles.mid
  exit : match m with
    | .middle => ParameterMidpointTest tBox.hi fBox.lo B.exits.mid
    | .upper => ParameterMidpointTest fBox.hi piBox.lo B.exits.mid
    | .clip => False

theorem SmoothMidpoints.smooth (h : B.SmoothMidpoints m) : m ≠ .clip := by
  rintro rfl
  exact h.exit

variable (M) in
theorem SmoothMidpoints.exit_mem (h : B.SmoothMidpoints m) :
    B.exits.mid ∈ m.yRange T F := by
  cases m with
  | middle => exact Compare.angle_mid_mem M h.exit
  | upper =>
    have hy : ParameterMidpointTest fBox.hi piBox.lo B.exits.mid := h.exit
    exact ⟨(mem_fBox M.ha0_root).2.trans hy.1, hy.2.trans mem_piBox.1⟩
  | clip => exact (h.smooth rfl).elim

end OuterBox

inductive CenterSegment (P : ProfileBounds M) (f : ℝ → ℝ) (m : ExitMode) (B : OuterBox) :
    FacePoint → Prop where
  | segment {a b : ℝ} (S : ExitSegment a b) (p : ℝ)
      (ha : S.A₀ = B.angles.mid) (hy : S.y₀ = B.exits.mid)
      (he : ∀ q ∈ Icc (0 : ℝ) 1, f (S.A q) = S.f q)
      (hm : ∀ q ∈ Icc (0 : ℝ) 1,
        ModeSlope C T P.R_zero F P.V_ext m (S.y q) (S.G q) (S.g q) (some (S.gg q)))
      (hd : ∀ q ∈ Ioo (0 : ℝ) 1, S.y q ≠ P.R_zero ∨ b = 0 →
        HasDerivWithinAt S.g (S.gg q * b) (Icc 0 1) q) :
      CenterSegment P f m B (S.target (SignChanges.coord B.orientations.mid p 1))

theorem OuterData.center_segment (hw : OuterData M P m w u)
    (hf : IsExitInverse T f) (test : B.SmoothMidpoints m) : CenterSegment P f m B w := by
  obtain ⟨D, hp, hk⟩ := smooth_profile_at P hw.slope test.smooth
  have hv := modeSlope_value P hw.slope
  have ha := coord_mapsTo (convex_Icc T F) (Compare.angle_mid_mem M test.angle) hw.angle
  have hy := coord_mapsTo (m.convex_yRange T F) (test.exit_mem M)
    (hw.slope.y_mem ⟨(start_lt_root P).le, (root_bounds P).1.le⟩)
  let S := D.segment hf ha hy
  let p := w.φ - B.orientations.mid
  have ht : S.target (SignChanges.coord B.orientations.mid p 1) = w := by
    simp only [ExitSegment.target, ExitSegment.A, ExitSegment.y, S, SmoothProfile.segment,
      Function.comp_apply, p, SignChanges.coord, one_mul, add_sub_cancel, hw.exit_eq hf, ← hv, ← hp, ← hk]
  rw [← ht]
  exact .segment S p rfl rfl (fun _ _ => rfl) (fun _ h => D.mode _ (hy h))
    (fun _ h => D.dg_coord hy (Ioo_subset_Icc_self h))

end

end DelaunayDirect.SignChanges
