import DelaunayDirect.MinimalFailure.TightAngleEquations

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Variations
open JumpPropagation (Trial)
open SuffixPrices (Q atCut)
noncomputable section

structure AngleRecord (p : List Bool) where
  φ₀ : ℝ
  δ : ℝ
  t : Fin (p.length + 1) → ℝ
  ratio : Fin (p.length + 1) → ℝ

variable {V : ℝ} {p : List Bool} {u : Row p} {i : Fin p.length}

namespace AngleRecord

structure Values where
  φ : ℝ
  center : ℝ
  price : ℝ

def Values.state (v : Values) (A z : ℝ) : PhysState :=
  ⟨v.φ, A, z * sin A, cos A * cos v.φ + v.center * sin A⟩

def advance (V δ P : ℝ) (s : PhysState) (B Z : ℝ) : Values :=
  let φ' := s.φ + (s.e - Z * sin B)
  if B = 0 then ⟨φ', 0, 0⟩ else
    ⟨φ', (s.h - cos B * cos φ') / sin B,
      (sin s.t * P - (s.t - B) - Q V δ s.φ * cos s.t + Q V δ φ' * cos B) / sin B⟩

def values (d : AngleRecord p) (V : ℝ) : Fin (p.length + 1) → Values :=
  Fin.induction (motive := fun _ => Values) ⟨d.φ₀, 0, 0⟩ fun i v =>
    if p[i] then advance V d.δ v.price (v.state (d.t i.castSucc) (d.ratio i.castSucc))
      (d.t i.succ) (d.ratio i.succ)
    else v

def state (d : AngleRecord p) (V : ℝ) (k : Fin (p.length + 1)) : PhysState :=
  (d.values V k).state (d.t k) (d.ratio k)

theorem initial (d : AngleRecord p) (V : ℝ) : d.values V 0 = ⟨d.φ₀, 0, 0⟩ := by
  simp only [values, Fin.induction_zero]

theorem face (d : AngleRecord p) (V : ℝ) (hi : p[i] = true) :
    d.values V i.succ = advance V d.δ (d.values V i.castSucc).price
      (d.state V i.castSucc) (d.t i.succ) (d.ratio i.succ) := by
  simp only [state, values, Fin.induction_succ, hi, ite_true]

theorem trial (d : AngleRecord p) (V : ℝ) (j : Trial p) :
    d.values V j.1.succ = d.values V j.1.castSucc := by
  simp only [values, Fin.induction_succ, j.2, Bool.false_eq_true, ite_false]

theorem propagation (d : AngleRecord p) (V : ℝ) {j : Trial p} (n : TrialVariation.Neighbors j)
    (hb : d.t j.1.castSucc ∈ Set.Ioo 0 π) :
    let s := d.state V n.left.castSucc
    let P := (d.values V n.left.castSucc).price
    let B := d.t j.1.castSucc
    let φ' := s.φ + (s.e - d.ratio j.1.castSucc * sin B)
    0 < sin B ∧ d.values V n.right.castSucc =
      ⟨φ', (s.h - cos B * cos φ') / sin B,
        (sin s.t * P - (s.t - B) - Q V d.δ s.φ * cos s.t + Q V d.δ φ' * cos B) / sin B⟩ := by
  refine ⟨sin_pos_of_mem_Ioo hb, ?_⟩
  rw [n.right_start, d.trial V j, ← n.left_end, d.face V n.left_face]
  simp only [advance, n.left_end, hb.1.ne', ite_false]

theorem ratios (d : AngleRecord p) (V : ℝ) {k : Fin (p.length + 1)}
    (hs : (d.state V k).IsInterior) :
    0 < sin (d.t k) ∧ a (d.state V k) = (d.values V k).center ∧
      z (d.state V k) = d.ratio k := by
  have hp : 0 < sin (d.t k) := sin_pos_of_pos_of_lt_pi hs.2.2.1 hs.2.2.2.1
  refine ⟨hp, ?_, ?_⟩
  · dsimp only [a, state, Values.state]
    rw [mul_comm (cos (d.t k)), add_sub_cancel_left, mul_div_cancel_right₀ _ hp.ne']
  · exact mul_div_cancel_right₀ _ hp.ne'

def Terminal (V δ P : ℝ) (s r : PhysState) : Prop :=
  sin s.t * P - (s.t - r.t) - Q V δ s.φ * cos s.t + Q V δ r.φ = 0

theorem terminal_of_price {δ P K : ℝ} {s r : PhysState} (hb : r.t = 0)
    (eq : sin r.t * K = sin s.t * P - (s.t - r.t) - Q V δ s.φ * cos s.t +
      Q V δ r.φ * cos r.t) : Terminal V δ P s r := by
  simpa only [Terminal, hb, sin_zero, zero_mul, cos_zero, mul_one] using eq.symm

def ofRow (V : ℝ) (u : Row p) : AngleRecord p where
  φ₀ := (start u).2.φ
  δ := normalizedExcess V (start u) (moves p u) (finish u)
  t := (base p u).t
  ratio := (base p u).ratio

def observed (V : ℝ) (u : Row p) (k : Fin (p.length + 1)) : Values :=
  let s := (decode (u k)).2
  ⟨s.φ, a s, atCut V (ofRow V u).δ p u k⟩

end AngleRecord

open AngleRecord
namespace ProjectedMaximum

variable (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
include h

theorem record_initial : (ofRow V u).values V 0 = observed V u 0 := by
  rw [initial, observed, (h.apex_prices_at _).1]
  have ht : (decode (u 0)).2.t = π := h.entry
  simp only [a, ht, sin_pi, div_zero]
  rfl

theorem observed_state (k : Fin (p.length + 1)) :
    (observed V u k).state ((ofRow V u).t k) ((ofRow V u).ratio k) = (decode (u k)).2 := by
  let s := (decode (u k)).2
  have he : z s * sin s.t = s.e := (h.ratio_at k).2
  have hh : cos s.t * cos s.φ + a s * sin s.t = s.h := by
    by_cases left : k = 0
    · have hs : s.IsEntry := by unfold s; rw [left]; exact h.isEntry
      simp [hs.2.2.1, hs.2.2.2.2]
    by_cases right : k = Fin.last p.length
    · have hs : s.IsExit := by unfold s; rw [right]; exact h.isExit
      simp [hs.2.2.1, hs.2.2.2.2]
    have hs := h.interior_at k left right
    have hp : 0 < sin s.t := sin_pos_of_pos_of_lt_pi hs.2.2.1 hs.2.2.2.1
    rw [a, div_mul_cancel₀ _ hp.ne', mul_comm, add_sub_cancel]
  change PhysState.mk s.φ s.t (z s * sin s.t) (cos s.t * cos s.φ + a s * sin s.t) = s
  rw [he, hh]

theorem record_trial (j : Trial p) :
    observed V u j.1.succ = observed V u j.1.castSucc ∧
      (ofRow V u).ratio j.1.castSucc = (ofRow V u).ratio j.1.succ := by
  have hm := (step_at h.path j.1).1
  rw [j.2, step] at hm
  obtain ⟨_, ha, hz⟩ := ClosedTrial.ratios (h.shortest.move hm).1
  have hφ : (decode (u j.1.castSucc)).2.φ = (decode (u j.1.succ)).2.φ :=
    (h.trial_cuts j).2.2
  refine ⟨?_, hz⟩
  simp only [observed, hφ, ha, h.trial_price_at _ _ j.2]

variable (hV : 159 / 100 ≤ V)
include hV

theorem record_terminal (hi : p[i] = true) (hb : (decode (u i.succ)).2.t = 0) :
    Terminal V (ofRow V u).δ (observed V u i.castSucc).price
      (decode (u i.castSucc)).2 (decode (u i.succ)).2 :=
  terminal_of_price hb (h.face_price_fifteen hV hi)

theorem record_face (hi : p[i] = true) :
    let d := ofRow V u
    observed V u i.succ = advance V d.δ (observed V u i.castSucc).price
      (decode (u i.castSucc)).2 (d.t i.succ) (d.ratio i.succ) := by
  intro d
  let s := (decode (u i.castSucc)).2
  let r := (decode (u i.succ)).2
  have hm := (step_at h.path i).1
  rw [hi, step] at hm
  have hh : s.h = r.h := (h.path.move hm).2.2.2.1
  have hφ : s.φ + (s.e - z r * sin r.t) = r.φ := by
    have inc : r.φ - s.φ = z s * sin s.t - z r * sin r.t := h.face_increment_at hV hi
    rw [← show z s * sin s.t = s.e from (h.ratio_at _).2, ← inc, add_sub_cancel]
  change Values.mk r.φ (a r) (atCut V d.δ p u i.succ) =
    advance V d.δ (atCut V d.δ p u i.castSucc) s r.t (z r)
  simp only [advance, hφ]
  by_cases last : i.succ = Fin.last p.length
  · have hb : r.t = 0 := by unfold r; rw [last]; exact h.exit
    simp only [a, hb, sin_zero, div_zero, ite_true, last, (h.apex_prices_at _).2]
  have hr := h.interior_at i.succ i.succ_ne_zero last
  have hb : 0 < r.t := hr.2.2.1
  have hf : 0 < sin r.t := sin_pos_of_pos_of_lt_pi hb hr.2.2.2.1
  rw [ite_eq_right hb.ne', hh, a, mul_comm (cos r.φ)]
  exact congrArg (Values.mk r.φ _) ((eq_div_iff hf.ne').mpr
    ((mul_comm _ _).trans (h.face_price_fifteen hV hi)))

theorem record_values (k : Fin (p.length + 1)) :
    (ofRow V u).values V k = observed V u k := by
  induction k using Fin.induction with
  | zero => exact h.record_initial
  | succ i ih =>
    cases hi : p[i] with
    | false => exact ((ofRow V u).trial V ⟨i, hi⟩).trans (ih.trans (h.record_trial ⟨i, hi⟩).1.symm)
    | true =>
      rw [face _ _ hi, state, ih, h.observed_state, h.record_face hV hi]

theorem record_state (k : Fin (p.length + 1)) :
    (ofRow V u).state V k = (decode (u k)).2 := by
  rw [state, h.record_values hV, h.observed_state]

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
