import DelaunayDirect.MinimalFailure.RecordPropagation

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates AngleEquations
open JumpPropagation (Trial)
open TrialVariation (Neighbors)
noncomputable section

variable {V : ℝ} {p : List Bool} {u : Row p} {i : Fin p.length}

namespace AngleRecord

structure FaceChecks (V δ P : ℝ) (s r : PhysState) (first last : Prop) : Prop where
  valid : IsFaceStep s r
  decrease : r.t < s.t
  slack : |r.φ - s.φ| < s.t - r.t → |V * s.h| < 1 ∧
    (¬ first → F V δ P s = 0) ∧ (¬ last → G V δ P s r = 0)
  tight : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → r.φ - s.φ = ε * (s.t - r.t) →
    ¬ first ∧ ¬ last ∧ F V δ P s ≤ 0 ∧ 0 ≤ G V δ P s r ∧
    (1 - ε * z r * cos r.t) * sin r.t * F V δ P s +
      (1 - ε * z s * cos s.t) * G V δ P s r = 0
  terminal : r.t = 0 → Terminal V δ P s r

def Tight (d : AngleRecord p) (V : ℝ) (i : Fin p.length) : Prop :=
  |(d.state V i.succ).φ - (d.state V i.castSucc).φ| = d.t i.castSucc - d.t i.succ

structure TrialChecks (d : AngleRecord p) (V : ℝ) (j : Trial p) : Prop where
  order : d.t j.1.castSucc < d.t j.1.succ
  common : d.ratio j.1.castSucc = d.ratio j.1.succ
  neighbors : ∃ n : Neighbors j,
    (|d.ratio j.1.castSucc| < 1 → d.Tight V n.left ∨ d.Tight V n.right) ∧
    (|d.ratio j.1.castSucc| = 1 → 0 < d.ratio j.1.castSucc *
      ((d.state V n.left.castSucc).h - (d.state V n.right.castSucc).h))

structure Complete (d : AngleRecord p) (V : ℝ) : Prop where
  trials : 1 ≤ Fintype.card (Trial p)
  length : p.length = 2 * Fintype.card (Trial p) + 1
  alternating : p.IsChain (· ≠ ·)
  delta : d.δ ∈ Set.Ioc 0 (π / 2)
  apices : d.ratio 0 = 0 ∧ d.ratio (Fin.last p.length) = 0
  bound : ∀ k, |d.ratio k| ≤ 1
  exceptional : Fintype.card {j : Trial p // |d.ratio j.1.castSucc| < 1} ≤ 3
  entry : (d.state V 0).IsEntry
  exit : (d.state V (Fin.last p.length)).IsExit
  interior : ∀ k, k ≠ 0 → k ≠ Fin.last p.length → (d.state V k).IsInterior
  face : ∀ i : Fin p.length, p[i] = true →
    FaceChecks V d.δ (d.values V i.castSucc).price (d.state V i.castSucc) (d.state V i.succ)
      (i.castSucc = 0) (i.succ = Fin.last p.length)
  trial : ∀ j, d.TrialChecks V j

theorem face_alpha (d : AngleRecord p) (V : ℝ) (hi : p[i] = true) :
    (d.state V i.succ).alpha = (d.state V i.castSucc).alpha := by
  let s := d.state V i.castSucc
  change (d.values V i.succ).φ + d.ratio i.succ * sin (d.t i.succ) = s.φ + s.e
  rw [d.face V hi]
  simp only [advance]
  split <;> simp only [s, add_assoc, sub_add_cancel]

variable {d : AngleRecord p}

theorem Complete.apex_angles (h : d.Complete V) (i : Fin p.length) :
    (d.t i.castSucc = π ↔ i.castSucc = 0) ∧
      (d.t i.succ = 0 ↔ i.succ = Fin.last p.length) := by
  refine ⟨⟨fun he => ?_, fun e => ?_⟩, ⟨fun he => ?_, fun e => ?_⟩⟩
  · by_contra ne
    exact (h.interior _ ne i.castSucc_ne_last).2.2.2.1.ne he
  · rw [e]; exact h.entry.2.2.1
  · by_contra ne
    exact (h.interior _ i.succ_ne_zero ne).2.2.1.ne' he
  · rw [e]; exact h.exit.2.2.1

theorem Complete.trial_states (h : d.Complete V) (j : Trial p) :
    (d.state V j.1.castSucc).IsInterior ∧ (d.state V j.1.succ).IsInterior := by
  obtain ⟨n, _⟩ := (h.trial j).neighbors
  exact ⟨h.interior _ (n.left_end ▸ n.left.succ_ne_zero) j.1.castSucc_ne_last,
    h.interior _ j.1.succ_ne_zero (n.right_start ▸ n.right.castSucc_ne_last)⟩

theorem Complete.ratio_eq (h : d.Complete V) (k : Fin (p.length + 1)) :
    z (d.state V k) = d.ratio k := by
  by_cases left : k = 0
  · subst k
    rw [z, h.entry.2.2.2.1, zero_div, h.apices.1]
  by_cases right : k = Fin.last p.length
  · subst k
    rw [z, h.exit.2.2.2.1, zero_div, h.apices.2]
  exact (d.ratios V (h.interior k left right)).2.2

theorem Complete.trial_data (h : d.Complete V) (j : Trial p) :
    let s := d.state V j.1.castSucc
    let r := d.state V j.1.succ
    0 < sin s.t ∧ 0 < sin r.t ∧ s.φ = r.φ ∧ a s = a r ∧ z s = z r := by
  obtain ⟨hs, hr⟩ := h.trial_states j
  obtain ⟨ps, asrc, zs⟩ := d.ratios V hs
  obtain ⟨pr, adst, zr⟩ := d.ratios V hr
  have eq := (d.trial V j).symm
  exact ⟨ps, pr, congrArg Values.φ eq, asrc.trans ((congrArg Values.center eq).trans adst.symm),
    zs.trans ((h.trial j).common.trans zr.symm)⟩

theorem Complete.trial_ratio (h : d.Complete V) (j : Trial p) :
    d.ratio j.1.castSucc ∈ Set.Ioo (-1 : ℝ) 1 ∨
      d.ratio j.1.castSucc = 1 ∨ d.ratio j.1.castSucc = -1 :=
  (h.bound _).lt_or_eq.imp abs_lt.mp (abs_eq zero_le_one).mp

end AngleRecord

open AngleRecord
namespace ProjectedMaximum

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hV : 159 / 100 ≤ V)
include h hV

theorem record_face_checks (hi : p[i] = true) :
    let d := ofRow V u
    FaceChecks V d.δ (d.values V i.castSucc).price (d.state V i.castSucc) (d.state V i.succ)
      (i.castSucc = 0) (i.succ = Fin.last p.length) := by
  dsimp only
  rw [h.record_state hV, h.record_state hV, h.record_values hV]
  have hm := (step_at h.path i).1
  rw [hi, step] at hm
  exact ⟨(h.shortest.valid h.isEntry h.isExit hm).2, (h.strict_moves hV _ hm).1,
    fun hs => h.slack_angle_equations hV hi hs,
    fun _ sign ht => h.tight_angle_equations hV hi sign ht, h.record_terminal hV hi⟩

theorem record_trial_checks (j : Trial p) : (ofRow V u).TrialChecks V j := by
  have hm := (step_at h.path j.1).1
  rw [j.2, step] at hm
  refine ⟨h.strict_moves hV _ hm, (h.record_trial j).2, h.trial_neighbors j, ?_, ?_⟩
  · intro he
    simp only [Tight, h.record_state hV]
    exact h.exceptional_tight hV ⟨j, he⟩
  · intro hs
    rw [h.record_state hV, h.record_state hV]
    exact h.saturated_face_heights hV ⟨j, hs⟩

theorem complete_record : (ofRow V u).Complete V := by
  obtain ⟨pos, count⟩ := h.jump_count hV
  have len : (moves p u).length = p.length := by
    simpa using congrArg List.length h.pattern
  have trials := JumpPropagation.trial_count u
  refine ⟨pos, by omega, h.alternating_pattern, h.delta_mem hV, h.base_allowed.apices,
    h.base_allowed.bound, h.exceptional_count hV, ?_, ?_, ?_, fun _ => h.record_face_checks hV,
    h.record_trial_checks hV⟩
  · rw [h.record_state hV]; exact h.isEntry
  · rw [h.record_state hV]; exact h.isExit
  · intro k ha hb
    rw [h.record_state hV]
    exact h.interior_at k ha hb

end ProjectedMaximum

def failingCounts (V : ℝ) : Set ℕ :=
  {k | ∃ A : PhysWord, ¬ A.PassesAt V ∧ faceCount A.moves = k}

theorem minimum_record (hV : 159 / 100 ≤ V) (A : PhysWord) (hf : ¬ A.PassesAt V) :
    ∃ (p : List Bool) (d : AngleRecord p), d.Complete V ∧
      IsLeast (failingCounts V) (Fintype.card (Trial p) + 1) := by
  obtain ⟨B, a, c, _, _, fail, h⟩ := projected_failure hV A hf
  obtain ⟨u, ha, hl, hc⟩ := represent h.path h.pattern
  let p := B.moves.map MoveStep.isFace
  have row : ProjectedMaximum V p (start u) (moves p u) (finish u) := by
    rw [ha, hl, hc]
    exact h
  have count := (congrArg faceCount hl.symm).trans (row.jump_count hV).2
  refine ⟨p, ofRow V u, row.complete_record hV, ⟨B, fail, count⟩, ?_⟩
  rintro k ⟨W, hw, rfl⟩
  exact count.symm.trans_le (h.shortest.min_faces hV W hw)

end
end DelaunayDirect.MinimalFailure
