import DelaunayDirect.SignChanges.NumericAux
import DelaunayDirect.SignChanges.VerifierInputs

namespace DelaunayDirect.SignChanges

open Real DirectModel Set ExitInterval ProfileGrid

noncomputable section

variable {M : MatchingRootBounds} {P : ProfileBounds M} {r₁ v u l : ℝ} {f : ℝ → ℝ}
  {w : FacePoint} {m : ExitMode} {B : OuterBox} {I U V Q : ExitInterval} {W : Set ℝ}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "C" => M.C_circ
local notation "xᵥ" => frozenX P.beta_ext T r₁

variable (P r₁) in
def profileCandidates : Candidates where
  b := P.beta_ext T
  G := profileG P
  X t := Icc (T + sin (min t (P.beta_ext T))) (F + sin T)
  k t x :=
    let r := Function.invFunOn (xᵥ t) (Icc T F) x
    rawK C (profileB P) (min t (frozenD P.beta_ext T r₁ r)) r

local notation "𝒟" => profileCandidates P r₁

theorem ProfileGrid.IsCrossing.param (h : IsCrossing P r₁) (hv : T ≤ v) :
    Parametrizes 𝒟 T v (xᵥ v) :=
  h.parametrizes hv rfl

theorem ProfileGrid.IsCrossing.price (h : IsCrossing P r₁) (hv : T ≤ v) :
    FrozenPrice P r₁ v ((𝒟).k v) := by
  intro r hr
  simp only [profileCandidates, (h.param hv).increasing.injOn.leftInvOn_invFunOn hr]

namespace GridCheck

theorem enclosures (n : SignChangeBounds) (hf : IsExitInverse T f)
    (grid : B.Grid m) (mid : ParameterMidpointTest tBox.hi fBox.lo B.angles.mid)
    (hw : OuterData M P m w u) (hb : B.Contains w) (hu : u ∈ U.carrier) (hv : v ∈ V.carrier) :
    ∀ z, ∃ S : GapSegment w u z, S.z₀ = z ∧ (compareBox B U V).Encloses S 𝒟 C
      (testY T B.exits.mid) (middleGSlope P (testY T B.exits.mid)) v := by
  intro z
  have ho := hb.angle.1.trans hb.angle.2
  have e := Compare.encloses_of_state (A := B.angles) (Φ := B.orientations) (y := B.exits)
    (D := 𝒟) (w := w) (P := P) hf hw.angle
    (hw.exit_eq hf) hb.angle hb.orientation hu hv grid.angles grid.orientations grid.exits mid
    (gridInverse hf grid.angles ho) (gridInverse_mid hf grid.angles ho) (gridInverse_tBox hf)
    n.steps n.curvature rfl z z
  exact ⟨_, rfl, e⟩

theorem Lower.cover {a : Compare} {Y p : ℝ} (tree : Lower a Q)
    (n : SignChangeBounds) (h : IsCrossing P r₁) (hv : T ≤ v)
    (encl : ∀ z, ∃ S : GapSegment w u z, S.z₀ = z ∧ a.Encloses S 𝒟 C Y p v) :
    MinimizerCover 𝒟 w T C u Y v (xᵥ v) (derivWithin ((𝒟).k v) ((𝒟).X v)) Q.lo Q.hi := by
  induction tree with
  | slope grid test =>
    obtain ⟨_, _, e⟩ := encl 0
    exact (h.price hv).cover_of_slope (h.param hv) h n.steps n.curvature n.clock hv grid
      e.orientation e.trial e.time test
  | @gap Q grid order mid phase test =>
    obtain ⟨S, he, e⟩ := encl (xᵥ v Q.mid)
    exact (h.price hv).cover_of_gap (h.param hv) h n.steps n.curvature n.clock hv grid order
      mid phase S he e test
  | split order _ _ left right => exact .split (mid_spec order).1 left right

theorem Time.leaf (test : Time m B U I) (n : SignChangeBounds)
    (h : IsCrossing P r₁) (hf : IsExitInverse T f) (grid : B.Grid m)
    (mid : ParameterMidpointTest tBox.hi fBox.lo B.angles.mid) (hi : MiddleGrid I)
    (hl : I.lo ≤ l) (hw : OuterData M P m w u) (hb : B.Contains w) (hu : u ∈ U.carrier) :
    TimeLeaf M P 𝒟 w u l I.hi := by
  have ho := hb.angle.1.trans hb.angle.2
  have run := gridInverse hf grid.angles ho
  have cut := gridInverse_tBox hf
  have sub : Icc l I.hi ⊆ I.carrier := Icc_subset_Icc hl le_rfl
  cases test with
  | corner guard =>
    exact .corner_grid hw hb hf (Corner.gridInverse_cA hf) cut n.steps n.curvature n.start.1
      (Corner.checks_fFor Corner.h_checked n.margins) h.domain.1 rfl rfl
      (fun _ hv => ⟨rfl, h.price hv.1⟩) sub (fun _ => guard)
  | direct pos =>
    exact .direct_grid hw hb hf grid run cut n.steps n.curvature hi sub
      ((B.face m _ _ I).direct_iff.mpr pos)
  | centered hm pos =>
    exact .centered_grid hw hb hf grid hm run (gridInverse_mid hf grid.angles ho) cut
      n.steps n.curvature hi sub pos
  | upper passed =>
    obtain ⟨Q, choice, g, phase, gap⟩ := passed
    obtain ⟨ht, he, hp⟩ := upper_arguments M (goLeft (compareBox B U (sigmaBox I)))
    have hq : ProbeRange M Q := by rcases choice with rfl | rfl | rfl <;> assumption
    obtain ⟨a, ha⟩ := hq.2
    have hv := (sigma_bounds (D := 𝒟) (P := P) n.steps n.start.1 rfl hi.grid).2
    have hb' : (𝒟).b ∈ Ico T π := ⟨(h.cut_lt_start n.steps n.clock).le,
      (n.start.1.subset (mem_bBox P n.steps)).2.trans (by linarith [pi_gt_three])⟩
    have hs : T ≤ (𝒟).σ T I.hi := le_min hb'.1 (le_max_left _ _)
    obtain ⟨S, hS, e⟩ := enclosures (r₁ := r₁) n hf grid mid hw hb hu hv (xᵥ _ a)
    exact (h.price hs).upper_of_gap (h.param hs) h n.steps n.curvature n.clock hb' g phase
      ha S hS e gap
  | lower guard tree =>
    obtain ⟨hr, _, hv⟩ := h.tau_bounds (D := 𝒟) n.steps n.clock rfl hi.grid guard
    have ht := le_max_left T I.hi
    exact .lower_of_frozen h n.steps n.clock rfl hr rfl (h.price ht)
      (tree.cover n h ht (enclosures n hf grid mid hw hb hu hv))

theorem time_cover {a b l : ℝ} (n : SignChangeBounds)
    (h : IsCrossing P r₁) (hf : IsExitInverse T f) (grid : B.Grid m)
    (mid : ParameterMidpointTest tBox.hi fBox.lo B.angles.mid)
    (tree : TimeCover B.Ahi (fun i j => MiddleGrid ⟨i, j⟩ ∧ Time m B U ⟨i, j⟩) a b)
    (hw : W ⊆ U.carrier) (ha : a ≤ l) (hb : b ≤ B.Ahi) :
    TimeCover B.Ahi (fun i j => ∀ w u, OuterData M P m w u → B.Contains w →
      u ∈ W → TimeLeaf M P 𝒟 w u i j) l b := by
  induction tree generalizing l with
  | above hit => exact .above (hit.trans_le ha)
  | leaf test =>
    exact .leaf fun _ _ hx hB hu => test.2.leaf n h hf grid mid test.1 ha hx hB (hw hu)
  | @split a b c hm _ _ left right =>
    rcases le_total l c with hl | hr
    · exact .split ⟨hl, hm.2⟩ (left ha (hm.2.trans (min_le_right _ _)))
        (right le_rfl (min_le_right _ _))
    · simpa only [min_eq_left hb] using right hr (min_le_right _ _)

theorem Run.cover (tree : Run m B U) (n : SignChangeBounds)
    (h : IsCrossing P r₁) (hf : IsExitInverse T f) (hw : W ⊆ U.carrier) :
    OuterCover M P 𝒟 m B W := by
  have cut := gridInverse_tBox hf
  induction tree generalizing W with
  | heightStep grid order _ ih =>
    exact .height_grid hw hf grid (gridInverse hf grid.angles order) cut n.steps n.curvature
      (fun ok _ sub => ih ok sub)
  | @centerStep B U it grid order mid retry _ ih =>
    refine .center_step (z := center m B) (it := it) ?_ (fun ok _ => ih ok hw)
      (fun ok stop => (stop (retry ok)).elim)
    intro x u hx hb _
    exact (hx.center_segment hf mid).encloses hx hb hf grid mid
      (gridInverse hf grid.angles order) (gridInverse_mid hf grid.angles order)
      cut n.steps n.curvature
  | time grid mid tree =>
    exact .time (time_cover n h hf grid mid tree hw
      ((min_le_left _ _).trans (mem_tBox M.ha0_root).1) le_rfl)
  | split cut lp rp _ _ left right =>
    exact .split cut (.start_grid lp (left Subset.rfl)) (.start_grid rp (right Subset.rfl))

end GridCheck

def SignChangeBounds.crossingPoint (n : SignChangeBounds) (P : ProfileBounds M) :=
  (exists_crossing P n.steps n.clock n.crossing).choose

theorem SignChangeBounds.isCrossing (n : SignChangeBounds) (P : ProfileBounds M) :
    IsCrossing P (n.crossingPoint P) :=
  (exists_crossing P n.steps n.clock n.crossing).choose_spec

theorem SignChangeBounds.delayedCover (n : SignChangeBounds) (h : IsCrossing P r₁)
    (hf : IsExitInverse T f) : DelayedCover M P 𝒟 := by
  let A := tBox.hull fBox
  refine ⟨A.lo, A.hi, (min_le_left _ _).trans (mem_tBox M.ha0_root).1,
    (mem_fBox M.ha0_root).2.trans (le_max_right _ _), ?_⟩
  intro m i
  exact ⟨GridCheck.root m i, A.sectionBox_covers i.val (by decide : 0 < 8),
    modeBox_covers M m, Icc_subset_uIcc.trans (hull_covers (mem_point 0) mem_piBox),
    .start_grid AngleGrid.initial ((n.runs m i).cover n h hf Subset.rfl)⟩

end

end DelaunayDirect.SignChanges
