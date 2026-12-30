import DelaunayDirect.SignChanges.ProfileRanges

namespace DelaunayDirect.SignChanges.ProfileGrid

open DirectModel Set ExitInterval ProfileRanges ProfileRoot

noncomputable section

section Increments

variable {a b : ℝ} {S : Set ℝ} {f : ℝ → ℝ} {W D L Q : ExitInterval}

theorem taylor_increment {p q : ℝ → ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ S)
    (hf : ∀ t ∈ S, HasDerivWithinAt f (p t) S t)
    (hp : ∀ t ∈ S, HasDerivWithinAt p (q t) S t) :
    ∃ z ∈ Icc a b, f b = f a + (b - a) * (p a + (b - a) * q z / 2) := by
  rcases hab.eq_or_lt with rfl | h
  · exact ⟨a, ⟨le_rfl, le_rfl⟩, by simp⟩
  have hd (t) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun x => f x + (b - x) * p x) ((b - t) * q t) (Icc a b) t := by
    have ht' := hs ht
    have h₁ := ((hasDerivAt_id' t).const_sub b).hasDerivWithinAt (s := S)
    refine (((hf t ht').add (h₁.mul (hp t ht'))).mono hs).congr_deriv ?_
    ring
  have hg (t : ℝ) : HasDerivAt (fun x => (b - x) ^ 2) (-2 * (b - t)) t := by
    refine (((hasDerivAt_id' t).const_sub b).pow 2).congr_deriv ?_
    norm_num
  obtain ⟨z, hz, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    _ (fun t => (b - t) * q t) h (HasDerivWithinAt.continuousOn hd)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    _ (fun t => -2 * (b - t)) (by fun_prop) (fun t _ => hg t)
  refine ⟨z, Ioo_subset_Icc_self hz, ?_⟩
  apply mul_left_cancel₀ (sub_pos.mpr hz.2).ne'
  linarith only [he]

def meanValueBox (W D L : ExitInterval) := W.add (D.roundedMul L)

def taylorBox (W D L Q : ExitInterval) :=
  meanValueBox W D (L.add (D.roundedMul Q).half)

theorem mem_meanValueBox (hf : DifferentiableOn ℝ f S) (hab : a ≤ b) (hs : Icc a b ⊆ S)
    (hw : f a ∈ W.carrier) (hd : b - a ∈ D.carrier)
    (hl : ∀ t ∈ Icc a b, derivWithin f S t ∈ L.carrier) :
    f b ∈ (meanValueBox W D L).carrier := by
  have hu : uIcc a b ⊆ Icc a b := by rw [uIcc_of_le hab]
  obtain ⟨z, hz, he⟩ := interval_increment (g := f) (d := derivWithin f S)
    (fun t ht => (hf t ht).hasDerivWithinAt) (hu.trans hs)
  have h := mem_add hw (mem_roundedMul hd (hl z (hu hz)))
  rw [mul_comm, ← he, add_sub_cancel] at h
  exact h

theorem mem_taylorBox (hf : DifferentiableOn ℝ f S) (hp : DifferentiableOn ℝ (derivWithin f S) S)
    (hab : a ≤ b) (hs : Icc a b ⊆ S) (hw : f a ∈ W.carrier) (hd : b - a ∈ D.carrier)
    (hl : derivWithin f S a ∈ L.carrier)
    (hq : ∀ t ∈ Icc a b, derivWithin (derivWithin f S) S t ∈ Q.carrier) :
    f b ∈ (taylorBox W D L Q).carrier := by
  obtain ⟨z, hz, he⟩ := taylor_increment hab hs
    (fun t ht => (hf t ht).hasDerivWithinAt) (fun t ht => (hp t ht).hasDerivWithinAt)
  rw [he]
  exact mem_add hw (mem_roundedMul hd (mem_add hl (mem_half (mem_roundedMul hd (hq z hz)))))

end Increments

structure StepChecks (i : ℕ) (W : ExitInterval) : Prop where
  atKnot : Checks (coord i) (trigOn i i) W
  onStep : Checks (segment i) (trigOn i (i + 1)) (stepValue W)

def cellSlope (i : ℕ) (W : ExitInterval) :=
  let g := wholeStep i W
  g.p.inter (meanValueBox (anchor i W).p (raw 0 step) g.q)

def cell (i : ℕ) (W : ExitInterval) : Prof :=
  let g := wholeStep i W
  let p := cellSlope i W
  { g with p := p, v := g.v.inter (meanValueBox W (raw 0 step) p) }

def evalAt (i : ℕ) (W D : ExitInterval) : Prof :=
  let a := anchor i W
  let g := cell i W
  ⟨taylorBox a.v D a.p g.q, meanValueBox a.p D g.q, g.q, meanValueBox a.b D g.bp, g.bp⟩

def nextValue (i : ℕ) (W : ExitInterval) :=
  taylorBox W (point (grid step)) (anchor i W).p (cell i W).q

variable {a x : ℝ} {i : ℕ} {W D X : ExitInterval}

theorem mem_stepRange (hx : x ∈ Icc (knot a i) (knot a (i + 1))) :
    x - knot a i ∈ (raw 0 step).carrier := by
  have h₀ : grid 0 = 0 := by simp [grid]
  exact ⟨h₀.le.trans (sub_nonneg.mpr hx.1), sub_le_iff_le_add'.mpr (hx.2.trans_eq (knot_succ _ _))⟩

variable {M : MatchingRootBounds} (P : ProfileBounds M)

local notation "S" => domExt M.a0
local notation "r" => knot M.a0 i
local notation "s" => knot M.a0 (i + 1)

theorem diffValue : DifferentiableOn ℝ P.V_ext S :=
  fun _ ht => (profile_slope P ht).differentiableWithinAt

theorem diffSlope : DifferentiableOn ℝ (derivWithin P.V_ext S) S :=
  fun _ ht => (dSlope P ht).differentiableWithinAt

theorem diffBeta : DifferentiableOn ℝ P.beta_ext S :=
  fun _ ht => (dBeta P ht).differentiableWithinAt

theorem mem_cellSlope (hi : i < cells) (hx : x ∈ Icc r s) (hw : P.V_ext r ∈ W.carrier)
    (h : StepChecks i W) : derivWithin P.V_ext S x ∈ (cellSlope i W).carrier := by
  have sub : Icc r x ⊆ Icc r s := Icc_subset_Icc le_rfl hx.2
  have hs := sub.trans (step_subset M.ha0_root hi)
  have ha := mem_anchor P hi hw h.atKnot
  have hg (t) (ht : t ∈ Icc r s) := mem_wholeStep P hi ht hw h.onStep
  exact mem_inter (hg x hx).slope (mem_meanValueBox (diffSlope P) hx.1 hs ha.slope
    (mem_stepRange hx) (fun t ht => (hg t (sub ht)).curvature))

theorem mem_cell (hi : i < cells) (hx : x ∈ Icc r s) (hw : P.V_ext r ∈ W.carrier)
    (h : StepChecks i W) : (cell i W).Contains P x (AngleOn (coord i)) := by
  have sub : Icc r x ⊆ Icc r s := Icc_subset_Icc le_rfl hx.2
  have hs := sub.trans (step_subset M.ha0_root hi)
  have hg := mem_wholeStep P hi hx hw h.onStep
  have hp (t) (ht : t ∈ Icc r s) := mem_cellSlope P hi ht hw h
  exact ⟨mem_inter hg.value (mem_meanValueBox (diffValue P) hx.1 hs hw (mem_stepRange hx)
    (fun t ht => hp t (sub ht))), hp x hx, hg.curvature, hg.beta, hg.betaRate⟩

theorem mem_evalAt (hi : i < cells) (hx : x ∈ Icc r s) (hw : P.V_ext r ∈ W.carrier)
    (h : StepChecks i W) (hd : x - r ∈ D.carrier) :
    (evalAt i W D).Contains P x (AngleOn (coord i)) := by
  have sub : Icc r x ⊆ Icc r s := Icc_subset_Icc le_rfl hx.2
  have hs := sub.trans (step_subset M.ha0_root hi)
  have ha := mem_anchor P hi hw h.atKnot
  have hg (t) (ht : t ∈ Icc r x) := mem_cell P hi (sub ht) hw h
  have hc (t) (ht : t ∈ Icc r x) := (hg t ht).curvature
  have hx' := hg x (right_mem_Icc.mpr hx.1)
  exact ⟨mem_taylorBox (diffValue P) (diffSlope P) hx.1 hs ha.value hd ha.slope hc,
    mem_meanValueBox (diffSlope P) hx.1 hs ha.slope hd hc, hx'.curvature,
    fun hon => mem_meanValueBox (diffBeta P) hx.1 hs (ha.beta hon) hd
      (fun t ht => (hg t ht).betaRate hon), hx'.betaRate⟩

theorem mem_partialStep (hi : i < cells) (hw : P.V_ext r ∈ W.carrier) (h : StepChecks i W)
    {d : ℝ} (hd : d ∈ Icc (0 : ℝ) (1 / 8192)) (hD : d ∈ D.carrier) :
    (evalAt i W D).Contains P (r + d) (AngleOn (coord i)) := by
  have hx : r + d ∈ Icc r s := by
    rw [knot_succ, grid_step]
    exact ⟨le_add_of_nonneg_right hd.1, add_le_add le_rfl hd.2⟩
  exact mem_evalAt P hi hx hw h (by rwa [add_sub_cancel_left])

theorem mem_nextValue (hi : i < cells) (hw : P.V_ext r ∈ W.carrier) (h : StepChecks i W) :
    P.V_ext s ∈ (nextValue i W).carrier := by
  have hd : grid step ∈ Icc (0 : ℝ) (1 / 8192) := by rw [grid_step]; norm_num
  rw [knot_succ]
  exact (mem_partialStep P hi hw h hd (mem_point _)).value

def knotValue : ℕ → ExitInterval
  | 0 => initialValue
  | i + 1 => nextValue i (knotValue i)

def anchorAt (i : ℕ) := anchor i (knotValue i)
def cellAt (i : ℕ) := cell i (knotValue i)

def Steps : Prop := ∀ i < cells, StepChecks i (knotValue i)

theorem mem_knotValue (hs : Steps) (hi : i ≤ cells) :
    P.V_ext r ∈ (knotValue i).carrier := by
  induction i with
  | zero => exact mem_initialValue P
  | succ i ih =>
    have h := Nat.lt_of_succ_le hi
    exact mem_nextValue P h (ih h.le) (hs i h)

theorem mem_anchorAt (hs : Steps) (hi : i < cells) :
    (anchorAt i).Contains P r (AngleOn (coord i)) :=
  mem_anchor P hi (mem_knotValue P hs hi.le) (hs i hi).atKnot

theorem mem_cellAt (hs : Steps) (hi : i < cells) (hx : x ∈ Icc r s) :
    (cellAt i).Contains P x (AngleOn (coord i)) :=
  mem_cell P hi hx (mem_knotValue P hs hi.le) (hs i hi)

theorem exists_step {a : ℝ} {n : ℕ} (hn : 0 < n) (hx : x ∈ Icc (r0_of a) (knot a n)) :
    ∃ j < n, x ∈ Icc (knot a j) (knot a (j + 1)) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl _)
  | succ n ih =>
    rcases le_or_gt (knot a n) x with hl | hu
    · exact ⟨n, Nat.lt_succ_self n, hl, hx.2⟩
    have hn' : 0 < n := (knot_strictMono a).lt_iff_lt.mp
      ((knot_zero a).le.trans_lt (hx.1.trans_lt hu))
    obtain ⟨j, hj, h⟩ := ih hn' ⟨hx.1, hu.le⟩
    exact ⟨j, Nat.lt_succ_of_lt hj, h⟩

def stepPoint (a : ℝ) (i : ℕ) (x : ℝ) :=
  max (knot a i) (min (knot a (i + 1)) x)

def stepDelta (i : ℕ) (X : ExitInterval) : ExitInterval :=
  let d := X.sub (coord i)
  ⟨max 0 (min (grid step) d.lo), max 0 (min (grid step) d.hi)⟩

def ev (i : ℕ) (W X : ExitInterval) := evalAt i W (stepDelta i X)

theorem mem_stepPoint (a : ℝ) (i : ℕ) (x : ℝ) :
    stepPoint a i x ∈ Icc (knot a i) (knot a (i + 1)) :=
  ⟨le_max_left _ _, max_le ((knot_strictMono a).monotone (Nat.le_succ i)) (min_le_left _ _)⟩

theorem mem_stepDelta (ha : IsCosineRoot a) (hx : x ∈ X.carrier) :
    stepPoint a i x - knot a i ∈ (stepDelta i X).carrier := by
  have hd := mem_sub hx (mem_coord ha i)
  rw [stepPoint, ← max_sub_sub_right, ← min_sub_sub_right, sub_self, knot_succ,
    add_sub_cancel_left]
  exact ⟨max_le_max le_rfl (min_le_min le_rfl hd.1), max_le_max le_rfl (min_le_min le_rfl hd.2)⟩

theorem stepPoint_eq (hx : max (r0_of a) x ∈ Icc (knot a i) (knot a (i + 1))) :
    stepPoint a i x = max (r0_of a) x := by
  have hk := (knot_zero a).symm.le.trans ((knot_strictMono a).monotone (Nat.zero_le i))
  rw [stepPoint, min_eq_right ((le_max_right _ _).trans hx.2)]
  exact le_antisymm (max_le hx.1 (le_max_right _ _))
    (max_le (hk.trans (le_max_left _ _)) (le_max_right _ _))

theorem mem_ev (hi : i < cells) (hw : P.V_ext r ∈ W.carrier)
    (h : StepChecks i W) (hx : x ∈ X.carrier) :
    (ev i W X).Contains P (stepPoint M.a0 i x) (AngleOn (coord i)) :=
  mem_evalAt P hi (mem_stepPoint _ _ _) hw h (mem_stepDelta M.ha0_root hx)

theorem mem_ev_endpoint (hi : i < cells) (hw : P.V_ext r ∈ W.carrier)
    (h : StepChecks i W) (hx : max (r0_of M.a0) x ∈ Icc r s) :
    (ev i W (point x)).Contains P (max (r0_of M.a0) x) (AngleOn (coord i)) := by
  simpa only [stepPoint_eq hx] using mem_ev P hi hw h (mem_point x)

local notation "T" => r0_of M.a0

theorem mem_initial_right (h : StepChecks 0 initialValue) (hx : x ≤ T) :
    let g := ev 0 initialValue (point x)
    derivWithin P.V_ext (Ici T) T ∈ g.p.carrier ∧
      derivWithin (derivWithin P.V_ext (Ici T)) (Ici T) T ∈ g.q.carrier ∧
      derivWithin P.beta_ext (Ici T) T ∈ g.bp.carrier := by
  have hm : max T x ∈ Icc (knot M.a0 0) (knot M.a0 (0 + 1)) := by
    rw [max_eq_left hx, ← knot_zero M.a0]
    exact left_mem_Icc.mpr ((knot_strictMono M.a0).monotone (Nat.le_succ 0))
  have hg := mem_ev_endpoint P (by decide) (mem_initialValue P) h hm
  rw [max_eq_left hx] at hg
  have ht : T ∈ S := ⟨le_rfl, (start_lt_end M).le⟩
  have hn := Icc_mem_nhdsGE (start_lt_end M)
  have hu := uniqueDiffWithinAt_Ici T
  have he := slope_eq_near P (uniqueDiffOn_Ici T) hn
  dsimp only
  rw [he.derivWithin_eq_of_mem self_mem_Ici, he.eq_of_nhdsWithin self_mem_Ici,
    derivWithin_of_mem_nhdsWithin hn hu (diffSlope P T ht),
    derivWithin_of_mem_nhdsWithin hn hu (diffBeta P T ht)]
  exact ⟨hg.slope, hg.curvature, hg.betaRate ((angleOn_coord_iff 0).mpr (by decide))⟩

end

end DelaunayDirect.SignChanges.ProfileGrid
