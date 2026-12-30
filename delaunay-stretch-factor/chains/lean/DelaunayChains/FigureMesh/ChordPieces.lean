import DelaunayChains.FigureMesh.Extension
import Mathlib.Tactic.DeriveCountable

noncomputable section

namespace DelaunayChains.FigureMesh

open LabelExtension Set

inductive ArmPiece where
  | main
  | switch (level : ℕ)
  | outgoing (level : ℕ)
  deriving Countable

inductive ChordPiece where
  | central
  | right (piece : ArmPiece)
  | left (piece : ArmPiece)
  deriving Countable, Inhabited

variable (N : LimitFigureBounds)

local notation "L" =>
  MainRun.levelMap (mainRun N) (UnitPeriod.tip (period N)) (UnitPeriod.scale (period N))

abbrev GeneratingChord : Disk → Pt → Pt → Prop :=
  (mainRun N).Chord (period N) (period N).tip (periodScaleBounds N).pos

def runPair (R : PositiveRun) (t : ℝ) : Pt × Pt :=
  let s := curveParam R.a R.g t
  (R.site .short s, R.site .long s)

def armPair : ArmPiece → ℝ → Pt × Pt
  | .main => runPair (mainRun N).run
  | .switch l => fun t =>
      (L l (Switch.apex N), L l (normal (curveParam (Switch.startAngle N) (Switch.endAngle N) t)))
  | .outgoing l => Prod.map (L l ∘ conjPt) (L l ∘ conjPt) ∘ runPair (period N).U

def chordPair : ChordPiece → ℝ → Pt × Pt
  | .central => fun t => (Central.apex, Central.point (curveParam (-(2 * N.H)) (2 * N.H) t))
  | .right j => armPair N j
  | .left j => Prod.map starPt starPt ∘ armPair N j

private theorem continuous_param (a b : ℝ) : Continuous (curveParam a b) := by
  unfold curveParam
  fun_prop

private theorem continuousOn_runPair (R : PositiveRun) :
    ContinuousOn (runPair R) (Icc 0 1) :=
  ((R.continuousOn_site .short).prodMk (R.continuousOn_site .long)).comp
    (continuous_param R.a R.g).continuousOn (fun _ ht => curveParam_mem R.ordered ht)

private theorem continuousOn_armPair (j : ArmPiece) : ContinuousOn (armPair N j) (Icc 0 1) := by
  have hL (l : ℕ) : Continuous (L l) :=
    ((mainRun N).levelAffine (period N).tip (period N).scale l).continuous_of_finiteDimensional
  cases j with
  | main => exact continuousOn_runPair (mainRun N).run
  | switch l =>
    exact continuousOn_const.prodMk ((hL l).comp (continuous_normal.comp
      (continuous_param (Switch.startAngle N) (Switch.endAngle N)))).continuousOn
  | outgoing l =>
    have h := (hL l).comp conjPt.continuous
    exact (h.prodMap h).comp_continuousOn (continuousOn_runPair (period N).U)

theorem continuousOn_chordPair (i : ChordPiece) : ContinuousOn (chordPair N i) (Icc 0 1) := by
  cases i with
  | central =>
    exact continuousOn_const.prodMk (Central.continuous_point.comp
      (continuous_param (-(2 * N.H)) (2 * N.H))).continuousOn
  | right j => exact continuousOn_armPair N j
  | left j =>
    exact (starPt.continuous.prodMap starPt.continuous).comp_continuousOn
      (continuousOn_armPair N j)

private theorem central_order : -(2 * N.H) < 2 * N.H :=
  neg_lt_self (mul_pos two_pos N.hH_root.1)

theorem chordPair_has_disk (i : ChordPiece) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ D, GeneratingChord N D (chordPair N i t).1 (chordPair N i t).2 := by
  have arm (j : ArmPiece) :
      ∃ D, GeneratingChord N D (armPair N j t).1 (armPair N j t).2 := by
    cases j with
    | main => exact ⟨_, .main (curveParam_mem (mainRun N).run.ordered ht)⟩
    | switch l => exact ⟨_, .switch l (curveParam_mem (Switch.start_lt_end N) ht)⟩
    | outgoing l => exact ⟨_, .outgoing l (curveParam_mem (period N).U.ordered ht)⟩
  cases i with
  | central => exact ⟨_, .central (curveParam_mem (central_order N) ht)⟩
  | right j => exact arm j
  | left j =>
    obtain ⟨D, hc⟩ := arm j
    exact ⟨_, hc.star⟩

def generatingPairs : Set (Pt × Pt) := ⋃ i, chordPair N i '' Icc 0 1

private theorem central_mem_pairs {s : ℝ} (hs : s ∈ Icc (-(2 * N.H)) (2 * N.H)) :
    (Central.apex, Central.point s) ∈ generatingPairs N := by
  obtain ⟨t, ht, rfl⟩ := (image_curveParam (central_order N)).symm.subset hs
  exact mem_iUnion.mpr ⟨.central, t, ht, rfl⟩

private theorem star_mem_pairs {a b : Pt} (he : (a, b) ∈ generatingPairs N) :
    (starPt a, starPt b) ∈ generatingPairs N := by
  obtain ⟨i, t, ht, hab⟩ := mem_iUnion.mp he
  change Prod.map starPt starPt (a, b) ∈ generatingPairs N
  rw [← hab]
  cases i with
  | central =>
    have hs := curveParam_mem (central_order N) ht
    simp only [chordPair, Prod.map_apply', Central.star_apex, Central.star_point]
    exact central_mem_pairs N ⟨neg_le_neg hs.2, neg_le.mp hs.1⟩
  | right j => exact mem_iUnion.mpr ⟨.left j, t, ht, rfl⟩
  | left j =>
    refine mem_iUnion.mpr ⟨.right j, t, ht, ?_⟩
    simp only [chordPair, Function.comp_apply, Prod.map_apply', starPt_starPt]

theorem mem_generatingPairs_iff {e : Pt × Pt} :
    e ∈ generatingPairs N ↔ ∃ D, GeneratingChord N D e.1 e.2 := by
  constructor
  · intro he
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp he
    exact chordPair_has_disk N i ht
  · rcases e with ⟨a, b⟩
    rintro ⟨D, hc⟩
    change GeneratingChord N D a b at hc
    induction hc with
    | central hs => exact central_mem_pairs N hs
    | main hs =>
      obtain ⟨t, ht, rfl⟩ := (image_curveParam (mainRun N).run.ordered).symm.subset hs
      exact mem_iUnion.mpr ⟨.right .main, t, ht, rfl⟩
    | switch l hθ =>
      obtain ⟨t, ht, rfl⟩ := (image_curveParam (Switch.start_lt_end N)).symm.subset hθ
      exact mem_iUnion.mpr ⟨.right (.switch l), t, ht, rfl⟩
    | outgoing l hs =>
      obtain ⟨t, ht, rfl⟩ := (image_curveParam (period N).U.ordered).symm.subset hs
      exact mem_iUnion.mpr ⟨.right (.outgoing l), t, ht, rfl⟩
    | star _ ih => exact star_mem_pairs N ih

theorem sweptRegion_eq_iUnion :
    sweptRegion N = ⋃ i, ⋃ t ∈ Icc (0 : ℝ) 1,
      openSegment ℝ (chordPair N i t).1 (chordPair N i t).2 := by
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨D, a, b, hc, hz⟩
    have he : (a, b) ∈ generatingPairs N := (mem_generatingPairs_iff N).mpr ⟨D, hc⟩
    obtain ⟨i, t, ht, hab⟩ := mem_iUnion.mp he
    exact ⟨i, t, ht, by rw [hab]; exact hz⟩
  · rintro ⟨i, t, ht, hz⟩
    obtain ⟨D, hc⟩ := chordPair_has_disk N i ht
    exact hc.subset_sweptRegion hz

end DelaunayChains.FigureMesh
