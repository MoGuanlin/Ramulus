import DelaunayChains.LabelExtension.SweepTransport
import DelaunayChains.LabelExtension.PieceSweeps
import DelaunayChains.LabelExtension.GeneratingChords

noncomputable section

namespace DelaunayChains.LabelExtension

open Set LocalSweep

theorem star_openSegment (a b : Pt) :
    starPt '' openSegment ℝ a b = openSegment ℝ (starPt a) (starPt b) :=
  image_openSegment ℝ starPt.toLinearMap.toAffineMap a b

namespace MainRun

variable {N : LimitFigureBounds} (M : MainRun N) (P : UnitPeriod N)
  (τ : Pt) {κ : ℝ} (hk : 0 < κ)

theorem levelMap_eq_similarity (κ : ℝ) (l : ℕ) (z : Pt) :
    M.levelMap τ κ l z = M.place τ + (M.scale * κ ^ l) • (conjPt ^ l) (z - τ) := by
  rw [levelMap, periodMap, place, place, smul_add, smul_smul, add_assoc]

include hk in
theorem levelMap_motion {A B n : ℝ → Pt} {S : Set ℝ} (l : ℕ) (h : Motion A B n S) :
    Motion (M.levelMap τ κ l ∘ A) (M.levelMap τ κ l ∘ B) ((conjPt ^ l) ∘ n) S := by
  simpa only [Function.comp_def, levelMap_eq_similarity] using
    h.similarity (conjPt ^ l) (mul_pos M.scale_pos (pow_pos hk l)) (M.place τ) τ

include hk in
theorem switchMotion (l : ℕ) :
    Motion (fun _ => M.levelMap τ κ l (Switch.apex N)) (fun θ => M.levelMap τ κ l (normal θ))
      (fun θ => (conjPt ^ l) (Switch.sweepNormal N θ))
      (Icc (Switch.startAngle N) (Switch.endAngle N)) :=
  M.levelMap_motion τ hk l (Switch.sweepMotion N)

include hk in
theorem outgoingMotion (l : ℕ) :
    Motion (fun s => M.levelMap τ κ l (conjPt (P.U.site .short s)))
      (fun s => M.levelMap τ κ l (conjPt (P.U.site .long s)))
      (fun s => (conjPt ^ l) (conjPt (normal s))) (Icc P.U.a P.U.g) :=
  M.levelMap_motion τ hk l (P.U.sweepMotion.isometry conjPt)

theorem reversedMainMotion :
    Motion (fun s => starPt (M.run.site .short (-s))) (fun s => starPt (M.run.site .long (-s)))
      (fun s => -starPt (normal (-s))) (Icc (-M.run.g) (-M.run.a)) :=
  (M.run.sweepMotion.isometry starPt).reverse

theorem openSegment_star_main_start :
    openSegment ℝ (starPt (M.run.site .short M.run.a)) (starPt (M.run.site .long M.run.a)) =
      openSegment ℝ Central.apex (Central.point (-(2 * N.H))) := by
  rw [← star_openSegment, M.openSegment_main_start, star_openSegment, Central.star_apex,
    Central.endpoint, Central.star_point]

theorem normal_star_main_start :
    -starPt (normal M.run.a) = Central.sweepNormal (-(2 * N.H)) := by
  change - -conjPt (normal M.run.a) = _
  rw [neg_neg, conjPt_normal, M.start, neg_neg, Central.sweepNormal_left]

theorem normal_main_start : Central.sweepNormal (2 * N.H) = normal M.run.a := by
  rw [Central.sweepNormal_right, M.start]

theorem normal_main_end :
    normal M.run.g = (conjPt ^ 0) (Switch.sweepNormal N (Switch.startAngle N)) := by
  rw [M.anchored.finish, Switch.sweepNormal_start, pow_zero]
  rfl

theorem normal_outgoing_start (l : ℕ) :
    (conjPt ^ l) (Switch.sweepNormal N (Switch.endAngle N)) =
      (conjPt ^ l) (conjPt (normal P.U.a)) := by
  rw [Switch.sweepNormal_end, P.normal_start]

theorem normal_outgoing_end (l : ℕ) :
    (conjPt ^ l) (conjPt (normal P.U.g)) =
      (conjPt ^ (l + 1)) (Switch.sweepNormal N (Switch.startAngle N)) := by
  rw [P.anchored.finish, Switch.sweepNormal_start, pow_succ, LinearIsometryEquiv.coe_mul]
  rfl

variable {M P τ hk} {d : Pt} {D : Disk} {a b : Pt}

theorem Chord.subset_interior_sweptRegion (hc : M.Chord P τ hk D a b) (hj : P.Joins τ d κ) :
    openSegment ℝ a b ⊆ interior (M.sweptRegion P τ hk) := by
  have covers {B : Disk} {u v : Pt} (c : M.Chord P τ hk B u v) := c.subset_sweptRegion
  have central (s : ℝ) (hs : s ∈ Icc (-(2 * N.H)) (2 * N.H)) := covers (.central hs)
  have main (s : ℝ) (hs : s ∈ Icc M.run.a M.run.g) := covers (.main hs)
  have left (s : ℝ) (hs : s ∈ Icc (-M.run.g) (-M.run.a)) :=
    covers (.star (.main (s := -s) ⟨le_neg.mp hs.2, neg_le.mp hs.1⟩))
  have fan (l : ℕ) (θ : ℝ) (hθ : θ ∈ Icc (Switch.startAngle N) (Switch.endAngle N)) :=
    covers (.switch l hθ)
  have run (l : ℕ) (s : ℝ) (hs : s ∈ Icc P.U.a P.U.g) := covers (.outgoing l hs)
  have hC := neg_lt_self (mul_pos zero_lt_two N.hH_root.1)
  have hS := (Switch.angle_bounds N).1.2.trans (Switch.angle_bounds N).2.1
  have leftCentral := M.reversedMainMotion.join (Central.sweepMotion N)
    (neg_lt_neg M.run.ordered) hC (by rw [neg_neg, M.normal_star_main_start])
    (by rw [neg_neg, M.openSegment_star_main_start]) left central
  have centralMain := (Central.sweepMotion N).join M.run.sweepMotion hC M.run.ordered
    M.normal_main_start M.openSegment_main_start.symm central main
  have mainFan := M.run.sweepMotion.join (M.switchMotion τ hk 0) M.run.ordered hS
    M.normal_main_end (M.openSegment_main_end τ κ) main (fan 0)
  have fanRun (l : ℕ) := (M.switchMotion τ hk l).join (M.outgoingMotion P τ hk l)
    hS P.U.ordered (normal_outgoing_start P l) (M.openSegment_outgoing_start P τ κ l).symm
    (fan l) (run l)
  have runFan (l : ℕ) := (M.outgoingMotion P τ hk l).join (M.switchMotion τ hk (l + 1))
    P.U.ordered hS (normal_outgoing_end P l) (M.openSegment_outgoing_end hj l)
    (run l) (fan (l + 1))
  induction hc with
  | central hs =>
    exact (Central.sweepMotion N).interior_on_Icc central leftCentral.2 centralMain.1 hs
  | main hs => exact M.run.sweepMotion.interior_on_Icc main centralMain.2 mainFan.1 hs
  | switch l hθ =>
    refine (M.switchMotion τ hk l).interior_on_Icc (fan l) ?_ (fanRun l).1 hθ
    cases l with
    | zero => exact mainFan.2
    | succ i => exact (runFan i).2
  | outgoing l hs =>
    exact (M.outgoingMotion P τ hk l).interior_on_Icc (run l) (fanRun l).2 (runFan l).1 hs
  | star _ ih =>
    have hstar : MapsTo starPt (M.sweptRegion P τ hk) (M.sweptRegion P τ hk) :=
      fun _ hz => star_mem_sweptRegion hz
    rw [← star_openSegment]
    exact ((starPt.toHomeomorph.isOpenMap.mapsTo_interior hstar).mono_left ih).image_subset

theorem isOpen_sweptRegion (M : MainRun N) (hk : 0 < κ) (hj : P.Joins τ d κ) :
    IsOpen (M.sweptRegion P τ hk) := by
  apply subset_interior_iff_isOpen.mp
  rintro z ⟨D, a, b, hc, hz⟩
  exact hc.subset_interior_sweptRegion hj hz

end MainRun
end DelaunayChains.LabelExtension
