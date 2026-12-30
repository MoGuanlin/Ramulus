module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.FiniteValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Real Set Core

variable {b n j : ℕ} {V : ℝ}

namespace Continuation

private theorem continuous_face {X : Type} [TopologicalSpace X] (F : X → CoreFace b)
    (hL : Continuous fun x => (F x).L) (ht : Continuous fun x => (F x).t) :
    (Continuous fun x => φ (F x).t) ∧ (Continuous fun x => (F x).δ) ∧
    Continuous fun x => CoreFace.outgoing (F x).L (F x).t := by
  have h1 (x) : (F x).t < 1 := by linarith only [(F x).ht.2, s_pos b]
  have hp : Continuous fun x => φ (F x).t := by
    simp only [φ, fun x => (h1 x).ne, ↓reduceIte]
    exact continuous_const.mul (continuous_arctan.comp (ht.div (continuous_const.sub ht)
      (fun x => (sub_pos.mpr (h1 x)).ne')))
  have hd : Continuous fun x => (F x).δ := by
    simp only [CoreFace.δ, d, ← sin_φ]
    exact ((hL.inv₀ fun x => (F x).L_pos.ne').mul (continuous_sin.comp hp)).arcsin
  exact ⟨hp, hd, (hL.mul (continuous_sin.comp (hp.add hd))).div (continuous_sin.comp hp)
    (fun x => (F x).sin_φ_pos.ne')⟩

private abbrev Controls (b n : ℕ) :=
  (Fin n → Icc (s b / 8) (1 - s b / 8)) × (Fin (n + 1) → Icc (R b) (R b ^ 5))

private def geometries (b n : ℕ) : Set (Controls b n) :=
  {g | (∀ i : Fin n, (g.2 i.succ).val = CoreFace.outgoing (g.2 i.castSucc) (g.1 i)) ∧
    ∀ i l : Fin n, i.succ = l.castSucc →
      φ (g.1 l) ≤ φ (g.1 i) + d (g.2 i.castSucc).val⁻¹ (g.1 i)}

private theorem closed_geometries (hb : 32 ≤ b) (n : ℕ) : IsClosed (geometries b n) := by
  let F (i : Fin n) (g : Controls b n) : CoreFace b :=
    ⟨g.2 i.castSucc, g.1 i, hb, (g.2 i.castSucc).property.1, (g.1 i).property⟩
  have hc (i) := continuous_face (F i) (by unfold F; fun_prop) (by unfold F; fun_prop)
  simp only [geometries, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_eq ?_ (hc i).2.2)
    (isClosed_iInter fun i => isClosed_iInter fun l => isClosed_iInter fun _ =>
      isClosed_le (hc l).1 ((hc i).1.add (hc i).2.1))
  fun_prop

private abbrev Box (b n : ℕ) :=
  valueBox b × geometries b n × (Fin (n + 1) → unitInterval) ×
    (Vertex n → Icc (-(R b ^ 5 + n)) (R b ^ 5 + n))

variable (hb : 32 ≤ b) (hn : n ≤ stepLimit b) (m : Fin n → Bool)

private def geometry (x : Box b n) : Core b n where
  hb := hb
  hn := hn
  move := m
  t i := x.2.1.val.1 i
  L i := x.2.1.val.2 i
  ht i := (x.2.1.val.1 i).property
  hL i := (x.2.1.val.2 i).property
  length_step := x.2.1.property.1
  hinge := x.2.1.property.2

private def labels (x : Box b n) (v : Vertex n) : ℝ := x.2.2.2 v

private def valid : Set (Box b n) :=
  {x | (geometry hb hn m x).L 0 = exp x.1.val.1 ∧
    (∀ i : Fin n, i.val = 0 → (geometry hb hn m x).t i ≤ x.1.val.2.1) ∧
    (x.2.2.1 0).val = x.1.val.2.2.2 ∧
    labels x ∈ (geometry hb hn m x).extensions x.1.val.2.2.1}

private theorem closed_valid : IsClosed (valid hb hn m) := by
  simp only [valid, extensions, mem_ofPred_eq, admissible_iff, moving, endpoint, labels]
  dsimp +instances only [geometry]
  simp only [ofPred_and, ofPred_forall]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
  all_goals first | apply isClosed_eq | apply isClosed_le
  all_goals fun_prop

private theorem first_iff (C : Core b n) {t : ℝ} (ht : t ∈ Icc 0 1) (i : Fin n) :
    φ (C.t i) ≤ φ t ↔ C.t i ≤ t := by
  apply strictMonoOn_φ.le_iff_le _ ht
  constructor <;> linarith only [(C.ht i).1, (C.ht i).2, s_pos b]

variable (hj : j ≤ stepLimit b) (hs : n ≤ j) (a : Bool)

private def record (x : valid hb (hs.trans hj) m) :
    Continuation b j x.val.1.val.1 x.val.1.val.2.1 x.val.1.val.2.2.2 where
  n := n
  steps := hs
  budget := hj
  core := geometry hb (hs.trans hj) m x.val
  initial := x.property.1
  first i hi := (first_iff _ x.val.1.property.2.1 i).mpr (x.property.2.1 i hi)
  terminal := a
  frac := x.val.2.2.1
  start := x.property.2.2.1

private def output (V : ℝ) (x : valid hb (hs.trans hj) m) : valueBox b × ℝ :=
  (x.val.1, (record hb m hj hs a x).payoff V (labels x.val))

private theorem continuous_ray : Continuous FanCap.ray := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_cos
  · exact continuous_sin

private theorem continuous_transit (i : Fin n) :
    Continuous fun x : valid hb hn m =>
      (geometry hb hn m x.val).transit i (x.val.2.2.1 i.castSucc) (x.val.2.2.1 i.succ) := by
  let F (x : valid hb hn m) := (geometry hb hn m x.val).face i
  have hl : Continuous fun x => (F x).L := by dsimp [F, face, geometry]; fun_prop
  obtain ⟨_, hd, ho⟩ := continuous_face F hl (by dsimp [F, face, geometry]; fun_prop)
  have hf (k : Fin (n + 1)) : Continuous fun x : valid hb hn m =>
      (geometry hb hn m x.val).fromHeld i (x.val.2.2.1 k) := by
    dsimp +instances only [fromHeld, geometry]
    cases m i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  exact ((hf i.castSucc).smul (hl.smul (continuous_const (y := FanCap.ray 0)))).dist
    ((hf i.succ).smul (ho.smul (continuous_ray.comp hd)))

private theorem continuous_output (V : ℝ) : Continuous (output hb m hj hs a V) := by
  unfold output
  dsimp only [payoff, vertex, length, record]
  refine Continuous.prodMk (by fun_prop) (Continuous.div
    (Continuous.sub ?_ (continuous_const.mul (Continuous.add
      (continuous_finsetSum Finset.univ fun i _ => continuous_transit hb (hs.trans hj) m i) ?_)))
    (by fun_prop) fun _ => (exp_pos _).ne')
  · dsimp +instances only [endpoint, geometry, labels]
    fun_prop
  · dsimp only [geometry]
    fun_prop

private theorem compact_output (V : ℝ) : IsCompact (range (output hb m hj hs a V)) := by
  have : CompactSpace (valueBox b) := isCompact_iff_compactSpace.mp
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have : CompactSpace (geometries b n) :=
    isCompact_iff_compactSpace.mp (closed_geometries hb n).isCompact
  have : CompactSpace (valid hb (hs.trans hj) m) :=
    isCompact_iff_compactSpace.mp (closed_valid hb (hs.trans hj) m).isCompact
  exact isCompact_range (continuous_output hb m hj hs a V)

end Continuation

open Continuation

variable (hb : 32 ≤ b) (hj : j ≤ stepLimit b)
include hb hj

theorem isCompact_scoreGraph (V : ℝ) :
    IsCompact {w : valueBox b × ℝ | w.2 ∈ feasibleScores b V j w.1} := by
  let S := ⋃ i : Fin (j + 1), ⋃ m : Fin i.val → Bool, ⋃ a : Bool,
    range (output hb m hj (Nat.le_of_lt_succ i.isLt) a V)
  have hc : IsCompact S := isCompact_iUnion fun i => isCompact_iUnion fun m =>
    isCompact_iUnion fun a => compact_output hb m hj (Nat.le_of_lt_succ i.isLt) a V
  convert hc using 1
  ext w
  simp only [S, mem_iUnion, mem_range, mem_ofPred_eq]
  constructor
  · rcases w with ⟨p, u⟩
    change u ∈ feasibleScores b V j p.val → _
    rintro ⟨r, f, hf, rfl⟩
    let C := r.core
    let g : geometries b r.n := ⟨(fun i => ⟨C.t i, C.ht i⟩, fun i => ⟨C.L i, C.hL i⟩),
      C.length_step, C.hinge⟩
    let x : Box b r.n := (p, g, r.frac, fun v => ⟨f v, abs_le.mp (C.abs_label_le hf v)⟩)
    have hx : x ∈ valid hb C.hn C.move :=
      ⟨r.initial, fun i hi => (first_iff C p.property.2.1 i).mp (r.first i hi), r.start, hf⟩
    exact ⟨⟨r.n, Nat.lt_succ_of_le r.steps⟩, C.move, r.terminal, ⟨x, hx⟩, rfl⟩
  · rintro ⟨i, m, a, x, rfl⟩
    exact ⟨record hb m hj (Nat.le_of_lt_succ i.isLt) a x, labels x.val, x.property.2.2.2, rfl⟩

theorem isCompact_feasibleScores (V : ℝ) {p : State} (hp : p ∈ valueBox b) :
    IsCompact (feasibleScores b V j p) := by
  have h := (isCompact_scoreGraph hb hj V).inter_right
    (isClosed_eq continuous_fst (continuous_const (y := (⟨p, hp⟩ : valueBox b))))
  convert h.image continuous_snd using 1
  ext u
  refine ⟨fun hu => ⟨(⟨p, hp⟩, u), ⟨hu, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨⟨q, v⟩, ⟨hv, hq⟩, rfl⟩
  change q = _ at hq
  subst q
  exact hv

theorem Qj_isGreatest {p : State} (hp : p ∈ valueBox b) :
    IsGreatest (feasibleScores b V j p) (valueAt (Qj b V j) p) :=
  (isCompact_feasibleScores hb hj V hp).isGreatest_sSup (feasibleScores_nonempty hb hj hp)

theorem exists_score_eq_Qj {σ t k z : ℝ} (hp : (σ, t, k, z) ∈ valueBox b) (V : ℝ) :
    ∃ r : Continuation b j σ t z, r.score V k = Qj b V j σ t k z := by
  have h := Qj_isGreatest (V := V) hb hj hp
  obtain ⟨r, f, hf, he⟩ := h.1
  exact ⟨r, le_antisymm (h.2 (r.score_mem hp.2.2.1))
    (he.symm.trans_le (r.payoff_le_score hp.2.2.1 hf))⟩

theorem isCompact_Qj_superlevel (V c : ℝ) :
    IsCompact {p : valueBox b | c ≤ valueAt (Qj b V j) p.val} := by
  have h := (isCompact_scoreGraph hb hj V).inter_right
    (isClosed_le (continuous_const (y := c)) continuous_snd)
  convert h.image continuous_fst using 1
  ext p
  have hp := Qj_isGreatest (V := V) hb hj p.property
  refine ⟨fun hle => ⟨(p, _), ⟨hp.1, hle⟩, rfl⟩, ?_⟩
  rintro ⟨⟨q, v⟩, ⟨hv, hle⟩, rfl⟩
  exact hle.trans (hp.2 hv)

theorem upperSemicontinuous_Qj (V : ℝ) :
    UpperSemicontinuous (fun p : valueBox b => valueAt (Qj b V j) p.val) :=
  upperSemicontinuous_iff_isClosed_preimage.mpr fun c =>
    (isCompact_Qj_superlevel hb hj V c).isClosed

theorem measurable_Qj (V : ℝ) :
    Measurable (fun p : valueBox b => valueAt (Qj b V j) p.val) :=
  (upperSemicontinuous_Qj hb hj V).measurable

end DelaunayDirect.WeakPrice.UnitPolygon
