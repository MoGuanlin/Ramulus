import DelaunayChains.LabelExtension.BoundarySites
import DelaunayChains.LabelExtension.FigureLabels
import DelaunayChains.LabelExtension.RunRescaling

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

variable {a b s : ℝ} {N : LimitFigureBounds}

def curveParam (a b s : ℝ) : ℝ := a + (b - a) * s

@[simp] theorem curveParam_zero (a b : ℝ) : curveParam a b 0 = a := by simp [curveParam]

@[simp] theorem curveParam_one (a b : ℝ) : curveParam a b 1 = b := by simp [curveParam]

theorem strictMono_curveParam (hab : a < b) : StrictMono (curveParam a b) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr hab)) _

theorem image_curveParam (hab : a < b) :
    curveParam a b '' Icc 0 1 = Icc a b := by
  have hc : Continuous (curveParam a b) := by unfold curveParam; fun_prop
  rw [hc.image_Icc_of_strictMono (strictMono_curveParam hab), curveParam_zero, curveParam_one]

theorem curveParam_mem (hab : a < b) (hs : s ∈ Icc (0 : ℝ) 1) :
    curveParam a b s ∈ Icc a b := by
  rw [← image_curveParam hab]
  exact mem_image_of_mem _ hs

theorem Central.right_param (N : LimitFigureBounds) (s : ℝ) :
    curveParam 0 (2 * N.H) s = 2 * N.H * s := by simp [curveParam]

theorem Switch.start_lt_end (N : LimitFigureBounds) : startAngle N < endAngle N :=
  (angle_bounds N).1.2.trans (angle_bounds N).2.1

theorem Switch.arc_param (N : LimitFigureBounds) (s : ℝ) :
    curveParam (startAngle N) (endAngle N) s =
      startAngle N + 2 * (N.q_star - N.wfun N.q_star) * s := by
  unfold curveParam startAngle endAngle
  ring

theorem conjPt_pow_apply (l : ℕ) (z : Pt) :
    (conjPt ^ l) z = if l % 2 = 1 then conjPt z else z := by
  have hsq : conjPt ^ 2 = 1 := by
    rw [pow_two]
    exact LinearIsometryEquiv.ext conjPt_conjPt
  rw [pow_eq_pow_mod l hsq]
  rcases Nat.mod_two_eq_zero_or_one l with he | he <;> simp [he]

def RunSite.curveIndex : RunSite → Fin 3
  | .short => 1
  | .long => 2

namespace UnitPeriod

variable (P : UnitPeriod N) (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star)))

def curvePoint : Fin 3 → ℝ → Pt :=
  ![normal ∘ curveParam (Switch.startAngle N) (Switch.endAngle N),
    conjPt ∘ P.U.site .short ∘ curveParam P.U.a P.U.g,
    conjPt ∘ P.U.site .long ∘ curveParam P.U.a P.U.g]

def curveValue : Fin 3 → ℝ → ℝ :=
  ![Switch.arcLabel N ∘ curveParam (Switch.startAngle N) (Switch.endAngle N),
    G.along .short ∘ curveParam P.U.a P.U.g, G.along .long ∘ curveParam P.U.a P.U.g]

theorem curvePoint_switch (s : ℝ) :
    P.curvePoint 0 s = normal (Switch.startAngle N + 2 * (N.q_star - N.wfun N.q_star) * s) :=
  congrArg normal (Switch.arc_param N s)

theorem curveValue_switch (s : ℝ) :
    P.curveValue G 0 s = 2 * (N.q_star - N.wfun N.q_star) * s - 2 * sin N.q_star := by
  change Switch.arcLabel N (curveParam _ _ s) = _
  rw [Switch.arcLabel, Switch.arc_param, add_sub_cancel_left]

theorem image_curvePoint (i : Fin 3) : P.curvePoint i '' Icc 0 1 = P.curve i := by
  have hr (j : RunSite) :
      (conjPt ∘ P.U.site j ∘ curveParam P.U.a P.U.g) '' Icc 0 1 =
        conjPt '' (P.U.site j '' Icc P.U.a P.U.g) := by
    rw [image_comp, image_comp, image_curveParam P.U.ordered]
  fin_cases i
  · simp [curvePoint, curve, Switch.arc, image_comp, image_curveParam (Switch.start_lt_end N)]
  · exact hr .short
  · exact hr .long

theorem curvePoint_mem (i : Fin 3) (hs : s ∈ Icc (0 : ℝ) 1) :
    P.curvePoint i s ∈ P.sites := by
  rw [← P.iUnion_curve]
  exact mem_iUnion.mpr ⟨i, P.image_curvePoint i ▸ mem_image_of_mem (P.curvePoint i) hs⟩

theorem label_curvePoint {τ : Pt} (h : P.Tests τ) (i : Fin 3) (hs : s ∈ Icc (0 : ℝ) 1) :
    (h.label G).val (P.curvePoint i s) = P.curveValue G i s := by
  fin_cases i
  · have ht := curveParam_mem (Switch.start_lt_end N) hs
    exact (h.label_fan G (mem_insert_of_mem _ (mem_image_of_mem normal ht))).trans
      (Switch.label_point N h.fan ht)
  · exact h.label_site G .short (curveParam_mem P.U.ordered hs)
  · exact h.label_site G .long (curveParam_mem P.U.ordered hs)

end UnitPeriod

namespace MainRun

variable (M : MainRun N) (P : UnitPeriod N) (τ : Pt) (κ : ℝ)

def rootPoint : Fin 3 → ℝ → Pt :=
  ![Central.point ∘ curveParam 0 (2 * N.H), M.run.site .short ∘ curveParam M.run.a M.run.g,
    M.run.site .long ∘ curveParam M.run.a M.run.g]

def rootValue (F : M.run.ShortLabel (2 * N.H)) : Fin 3 → ℝ → ℝ :=
  ![curveParam 0 (2 * N.H), F.along .short ∘ curveParam M.run.a M.run.g,
    F.along .long ∘ curveParam M.run.a M.run.g]

theorem image_rootPoint (i : Fin 3) : M.rootPoint i '' Icc 0 1 = M.rootCurve i := by
  fin_cases i <;> simp [rootPoint, rootCurve, Central.rightArc, image_comp,
    image_curveParam (mul_pos zero_lt_two N.hH_root.1), image_curveParam M.run.ordered]

def curvePoint : BoundaryCurve → ℝ → Pt
  | (none, i) => M.rootPoint i
  | (some l, i) => (M.place ∘ periodMap τ κ l) ∘ P.curvePoint i

theorem curvePoint_level (l : Fin 4) (i : Fin 3) (s : ℝ) :
    M.curvePoint P τ κ (some l, i) s =
      M.place τ + (M.scale * κ ^ l.val) • (conjPt ^ l.val) (P.curvePoint i s - τ) := by
  simp only [curvePoint, Function.comp_apply, periodMap, place, smul_add, smul_smul, add_assoc]

theorem image_curvePoint (c : BoundaryCurve) :
    M.curvePoint P τ κ c '' Icc 0 1 = M.curveSites P τ κ c := by
  rcases c with ⟨_ | l, i⟩
  · exact M.image_rootPoint i
  · rw [curvePoint, image_comp, P.image_curvePoint, curveSites, levelCurve]

theorem curvePoint_mem (c : BoundaryCurve) (hs : s ∈ Icc (0 : ℝ) 1) :
    M.curvePoint P τ κ c s ∈ M.curveSites P τ κ c := by
  rw [← M.image_curvePoint]
  exact mem_image_of_mem _ hs

variable {P τ κ} {d : Pt} (F : M.run.ShortLabel (2 * N.H))
  (G : P.U.ShortLabel (2 * sin (N.wfun N.q_star))) (h : P.Tests τ)
  (hk : PeriodScaleBounds κ) (hj : P.Joins τ d κ) (ho : PlacementBounds M.origin M.scale)

theorem root_central (s : ℝ) :
    M.rootPoint 0 s = tangent (-(2 * N.H * s)) ∧ M.rootValue F 0 s = 2 * N.H * s :=
  ⟨congrArg Central.point (Central.right_param N s), Central.right_param N s⟩

theorem root_run (i : RunSite) (s : ℝ) :
    let t := curveParam (-N.H) N.g_star s
    M.rootPoint i.curveIndex s = M.run.site i t ∧ M.rootValue F i.curveIndex s = F.along i t := by
  rw [← M.start, ← M.anchored.finish]
  cases i <;> exact ⟨rfl, rfl⟩

theorem outgoing_curve (i : RunSite) (hs : s ∈ Icc (0 : ℝ) 1) :
    let j := ODEModel.j_arg N.wfun N.g_star N.q_star
    let t := curveParam j N.g_star s
    P.curvePoint i.curveIndex s = normal (Switch.endAngle N) +
        M.outgoingScale P • conjPt (M.run.site i t - M.run.site .short j) ∧
      P.curveValue G i.curveIndex s = 2 * sin (N.wfun N.q_star) +
        M.outgoingScale P * (F.along i t - F.value j) := by
  rw [← P.start, ← P.anchored.finish]
  have ht := curveParam_mem P.U.ordered hs
  cases i with
  | short => exact ⟨M.outgoing_site P .short ht, M.outgoing_along P F G .short ht⟩
  | long => exact ⟨M.outgoing_site P .long ht, M.outgoing_along P F G .long ht⟩

def curveValue (κ : ℝ) : BoundaryCurve → ℝ → ℝ
  | (none, i) => M.rootValue F i
  | (some l, i) => fun t => M.tipLabel F G κ +
      M.scale * κ ^ l.val * (P.curveValue G i t - P.tipLabel G κ)

theorem label_rootPoint (i : Fin 3) (hs : s ∈ Icc (0 : ℝ) 1) :
    (M.label F G h hk hj ho).val (M.rootPoint i s) = M.rootValue F i s := by
  fin_cases i
  · have ht := curveParam_mem (mul_pos zero_lt_two N.hH_root.1) hs
    have ha := Icc_subset_Icc (Central.zero_mem_interval N).1 le_rfl ht
    exact (M.label_central F G h hk hj ho
      (mem_insert_of_mem _ (mem_image_of_mem Central.point ha))).trans (Central.label_point N ha)
  · exact M.label_main F G h hk hj ho .short (curveParam_mem M.run.ordered hs)
  · exact M.label_main F G h hk hj ho .long (curveParam_mem M.run.ordered hs)

theorem boundaryLabel_curvePoint (c : BoundaryCurve) (hs : s ∈ Icc (0 : ℝ) 1) :
    M.boundaryLabel F G h hk hj ho (M.curvePoint P τ κ c s) = M.curveValue F G κ c s := by
  rw [M.boundaryLabel_sites F G h hk hj ho
    (M.curveSites_subset h hk ho c (M.curvePoint_mem P τ κ c hs))]
  rcases c with ⟨_ | l, i⟩
  · exact M.label_rootPoint F G h hk hj ho i hs
  · rw [curvePoint, Function.comp_apply, Function.comp_apply,
      M.label_level F G h hk hj ho l.val (P.curvePoint_mem i hs), P.label_curvePoint G h i hs,
      curveValue]

theorem forall_curveSites_iff (c : BoundaryCurve) (Q : Pt → ℝ → Prop) :
    (∀ X ∈ M.curveSites P τ κ c, Q X (M.boundaryLabel F G h hk hj ho X)) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, Q (M.curvePoint P τ κ c t) (M.curveValue F G κ c t) := by
  rw [← M.image_curvePoint, forall_mem_image]
  exact forall₂_congr fun t ht => by rw [M.boundaryLabel_curvePoint F G h hk hj ho c ht]

end MainRun
end DelaunayChains.LabelExtension
