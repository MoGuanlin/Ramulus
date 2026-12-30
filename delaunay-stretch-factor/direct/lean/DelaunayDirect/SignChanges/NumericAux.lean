import DelaunayDirect.SignChanges.FaceCenter
import DelaunayDirect.SignChanges.CornerSlices
import DelaunayDirect.SignChanges.InverseRun

namespace DelaunayDirect.SignChanges

open ExitInterval ProfileGrid

noncomputable section

namespace GridCheck

def compareBox (B : OuterBox) (U V : ExitInterval) :=
  Compare.ofState B.angles B.exits B.orientations U V
    (fFor B.angles) (fFor (point B.angles.mid)) (fFor tBox)

def goLeft (a : Compare) (Q : ExitInterval) : Bool :=
  let g := freezeAt Q a.V
  let h := Compare.height (-1) (point a.Φ.mid) (point a.U.mid) a.V
  let θ := phaseBox (point a.Φ.mid) a.V g.x
  decide (0 < units (g.p.add ((cBox.roundedMul h).roundedMul θ.cs)).mid)

def Upper (a : Compare) : Prop :=
  ∃ Q, (Q = tBox ∨ Q = fBox ∨ Q = upperProbeBox (goLeft a) 10 tBox fBox) ∧
    SlopeInputs Q a.Φ a.V ∧ a.CenterCheck Q ∧
    GapTest (a.gap (-1) (freezeAt Q a.V) (freezeAt Q a.V)).hi

inductive Lower (a : Compare) : ExitInterval → Prop where
  | slope {Q} (grid : SlopeInputs Q a.Φ a.V)
      (test : let s := tiltedSlopeBox a.Φ a.U a.V (freezeAt Q a.V)
              SlopeTest tBox.hi fBox.lo Q.lo Q.hi s.lo s.hi) : Lower a Q
  | gap {Q} (grid : SlopeInputs Q a.Φ a.V) (order : Q.lo ≤ Q.hi)
      (mid : ParameterMidpointTest tBox.hi fBox.lo Q.mid) (phase : a.CenterCheck (point Q.mid))
      (test : GapTest (a.gap 1 (freezeAt Q a.V) (freezeAt (point Q.mid) a.V)).hi) : Lower a Q
  | split {Q : ExitInterval} (order : Q.lo ≤ Q.hi)
      (left : Lower a ⟨Q.lo, Q.mid⟩) (right : Lower a ⟨Q.mid, Q.hi⟩) : Lower a Q

inductive Time (m : ExitMode) (B : OuterBox) (U I : ExitInterval) : Prop where
  | corner (test : Corner.Guard m B.angles B.exits B.orientations I)
  | direct (test : 0 < units (B.face m (fFor B.angles) (fFor tBox) I).E.lo)
  | centered (mid : B.SmoothMidpoints m)
      (test : B.CenteredTime m (fFor B.angles) (fFor (point B.angles.mid)) (fFor tBox) I)
  | upper (test : Upper (compareBox B U (sigmaBox I)))
  | lower (guard : I.hi ≤ (piBox.sub bBox).lo)
      (test : Lower (compareBox B U (tauBox I)) (tBox.hull fBox))

def height (m : ExitMode) (B : OuterBox) (U : ExitInterval) :=
  B.height m U (fFor B.angles) (fFor tBox)

def center (m : ExitMode) (B : OuterBox) :=
  B.center m (fFor B.angles) (fFor (point B.angles.mid)) (fFor tBox)

inductive Run (m : ExitMode) : OuterBox → ExitInterval → Prop where
  | heightStep {B U} (grid : OuterBox.Grid B m) (order : B.Alo ≤ B.Ahi)
      (next : ¬ (height m B U).Rejects → Run m B (height m B U).updated) : Run m B U
  | centerStep {B U it} (grid : OuterBox.Grid B m) (order : B.Alo ≤ B.Ahi)
      (mid : B.SmoothMidpoints m)
      (retry : (center m B).Passes B.exits it → (center m B).Retry B.exits it)
      (next : (center m B).Passes B.exits it → Run m (B.narrow (center m B)) U) : Run m B U
  | time {B U} (grid : OuterBox.Grid B m)
      (mid : ParameterMidpointTest tBox.hi fBox.lo B.angles.mid)
      (tree : TimeCover B.Ahi (fun l r => MiddleGrid ⟨l, r⟩ ∧ Time m B U ⟨l, r⟩)
        B.angles.initialTime.lo B.Ahi) : Run m B U
  | split {B U L R} (cut : OuterSplit B L R)
      (lp : AngleGrid L.orientations) (rp : AngleGrid R.orientations)
      (left : Run m L (State.initialU L.orientations))
      (right : Run m R (State.initialU R.orientations)) : Run m B U

def root (m : ExitMode) (i : Fin 8) : OuterBox :=
  let A := (tBox.hull fBox).sectionBox i.val 8
  let Φ := (point 0).hull piBox
  ⟨A.lo, A.hi, (modeBox m).lo, (modeBox m).hi, Φ.lo, Φ.hi⟩

end GridCheck

structure SignChangeBounds : Prop where
  steps : Steps
  curvature : CurvatureChecks
  clock : ClockChecks
  width : WidthChecks
  crossing : CrossingChecks
  start : StartChecks
  margins : ∀ i : Fin 32, CornerMarginTest (units (Corner.margin
    (Corner.box.face .middle (fFor Corner.cA) (fFor tBox) (Corner.slice i))).lo)
  runs : ∀ m i, GridCheck.Run m (GridCheck.root m i) (State.initialU ((point 0).hull piBox))

end

end DelaunayDirect.SignChanges
