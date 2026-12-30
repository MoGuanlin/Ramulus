import DelaunayDirect.DirectModel
import DelaunayDirect.MinimalFailure.SectionBounds

namespace DelaunayDirect.MinimalFailure
open DirectModel Real
noncomputable section

structure ClosedState (s : PhysState) : Prop where
  φ₀ : 0 ≤ s.φ
  φπ : s.φ ≤ π
  t₀ : 0 ≤ s.t
  tπ : s.t ≤ π
  label : |s.e| ≤ sin s.t
  lower : cos (s.φ + s.t) ≤ s.h
  upper : s.h ≤ cos (s.φ - s.t)

def Horizontal (s : PhysState) := s.φ = 0 ∨ s.φ = π
def Marked (s : PhysState) := s.h = cos (s.φ - s.t) ∨ s.h = cos (s.φ + s.t)

open Classical in
def markPrice (V : ℝ) (s : PhysState) : ℝ :=
  if Horizontal s then 0 else
  if s.h = cos (s.φ - s.t) then -s.e - V * sin (s.φ - s.t) else s.e - V * sin (s.φ + s.t)

def Incoming (s : PhysState) (a : ℝ) := s.φ - s.t = -a ∨ s.φ + s.t = 2 * π - a
def Outgoing (s : PhysState) (a : ℝ) := s.φ - s.t = a ∨ s.φ + s.t = a

def L (V a : ℝ) (s : PhysState) := s.t - V * sin a - |s.alpha - a|
def W (V a : ℝ) (s : PhysState) := s.t - π + V * sin a + |s.alpha + a - π|

variable {s r : PhysState} {a V : ℝ}

theorem ClosedState.wall_prices (hs : ClosedState s) (hn : ¬ Horizontal s) (V : ℝ) :
    (s.h = cos (s.φ - s.t) → markPrice V s = -s.e - V * sin (s.φ - s.t)) ∧
    (s.h = cos (s.φ + s.t) → markPrice V s = s.e - V * sin (s.φ + s.t)) := by
  rw [markPrice, ite_eq_right hn]
  split_ifs with h
  · refine ⟨fun _ => rfl, fun k => ?_⟩
    have hp := sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hs.φ₀ (fun e => hn (.inl e.symm)))
      (lt_of_le_of_ne hs.φπ (fun e => hn (.inr e)))
    rw [cos_sub] at h
    rw [cos_add] at k
    have ht : sin s.t = 0 := (mul_eq_zero.mp
      (show sin s.φ * sin s.t = 0 by linarith)).resolve_left hp.ne'
    have he := hs.label
    rw [ht, abs_nonpos_iff] at he
    simp [sin_sub, sin_add, ht, he]
  · exact ⟨fun e => (h e).elim, fun _ => rfl⟩

theorem ClosedState.rectangle (hs : ClosedState s) (ha : arccos s.h = a) :
    (-a ≤ s.φ - s.t ∧ s.φ - s.t ≤ a ∧ a ≤ s.φ + s.t ∧ s.φ + s.t ≤ 2 * π - a) ∧
    (Marked s ↔ Incoming s a ∨ Outgoing s a) := by
  have hc : cos a = s.h := ha ▸ cos_arccos ((neg_one_le_cos _).trans hs.lower)
    (hs.upper.trans (cos_le_one _))
  obtain ⟨p, q, u, v, _, lo, hi⟩ := hs
  have fold (x : ℝ) (h : |x| ≤ π) : arccos (cos x) = |x| := by
    simpa only [cos_abs] using arccos_cos (abs_nonneg x) h
  have h₁ := fold (s.φ - s.t) (abs_le.mpr (by constructor <;> linarith))
  have h₂ := fold (π - (s.φ + s.t)) (abs_le.mpr (by constructor <;> linarith))
  rw [cos_pi_sub, arccos_neg] at h₂
  have hu := arccos_le_arccos hi
  have hv := arccos_le_arccos lo
  rw [h₁, ha, abs_le] at hu
  have hv' : |π - (s.φ + s.t)| ≤ π - a := by linarith
  rw [abs_le] at hv'
  refine ⟨⟨hu.1, hu.2, by linarith, by linarith⟩, ?_⟩
  constructor
  · rintro (h | h)
    · rw [← h, ha, eq_comm, abs_eq (ha ▸ arccos_nonneg _)] at h₁
      grind [Incoming, Outgoing]
    · rw [← h, ha, eq_comm, abs_eq (sub_nonneg.mpr (ha ▸ arccos_le_pi _))] at h₂
      grind [Incoming, Outgoing]
  · rintro ((h | h) | (h | h)) <;> simp [Marked, h, hc]

theorem ClosedState.apex_guards (hs : ClosedState s) (ha : arccos s.h = a) :
    |s.φ - (π - a)| ≤ π - s.t ∧ |a - s.φ| ≤ s.t ∧
    (|s.φ - (π - a)| = π - s.t ↔ Incoming s a) ∧ (|a - s.φ| = s.t ↔ Outgoing s a) := by
  have box := (hs.rectangle ha).1
  rw [abs_le, abs_le, abs_eq (sub_nonneg.mpr hs.tπ), abs_eq hs.t₀]
  grind [Incoming, Outgoing]

theorem ClosedState.label_bounds (hs : ClosedState s) :
    -s.t ≤ s.e ∧ s.e ≤ s.t ∧ s.t - π ≤ s.e ∧ s.e ≤ π - s.t := by
  have h := abs_le.mp hs.label
  have h' := sin_le (sub_nonneg.mpr hs.tπ)
  rw [sin_pi_sub] at h'
  exact ⟨by linarith [sin_le hs.t₀], by linarith [sin_le hs.t₀], by linarith, by linarith⟩

theorem L_le_W (hV : 159 / 100 ≤ V) (ha : 0 ≤ a) (hb : a ≤ π) (s : PhysState) :
    L V a s ≤ W V a s := by
  unfold L W
  linarith [section_bound hV ha hb s.alpha]

theorem aux_face (V a : ℝ) (s r : PhysState) :
    faceGain s r + L V a r ≤ L V a s ∧ faceGain s r + W V a r ≤ W V a s := by
  unfold faceGain L W
  constructor
  · rw [abs_sub_comm r.alpha s.alpha]
    linarith [abs_sub_le s.alpha r.alpha a]
  · have h := abs_sub_abs_le_abs_sub (r.alpha + a - π) (s.alpha + a - π)
    ring_nf at h ⊢
    linarith

theorem ClosedState.side_prices (hs : ClosedState s) (ha : arccos s.h = a)
    (hn : ¬ Horizontal s) (V : ℝ) :
    (Incoming s a → markPrice V s = W V a s) ∧ (Outgoing s a → markPrice V s = L V a s) := by
  have hc : cos a = s.h := ha ▸ cos_arccos ((neg_one_le_cos _).trans hs.lower)
    (hs.upper.trans (cos_le_one _))
  obtain ⟨hu, hv⟩ := hs.wall_prices hn V
  have bounds := hs.label_bounds
  unfold W L PhysState.alpha
  constructor <;> rintro (h | h)
  · rw [hu (by rw [h, cos_neg, hc]), h, sin_neg, abs_of_nonpos (by linarith)]
    linarith
  · rw [hv (by rw [h, cos_two_pi_sub, hc]), h, sin_two_pi_sub, abs_of_nonneg (by linarith)]
    linarith
  · rw [hu (by rw [h, hc]), h, abs_of_nonneg (by linarith)]
    linarith
  · rw [hv (by rw [h, hc]), h, abs_of_nonpos (by linarith)]
    linarith

theorem ClosedState.sandwich (hs : ClosedState s) (ha : arccos s.h = a)
    (hV : 159 / 100 ≤ V) (hm : Marked s) :
    L V a s ≤ markPrice V s ∧ markPrice V s ≤ W V a s := by
  obtain ⟨box, sides⟩ := hs.rectangle ha
  have h₀ : 0 ≤ a := ha ▸ arccos_nonneg _
  have hπ : a ≤ π := ha ▸ arccos_le_pi _
  by_cases hh : Horizontal s
  · rw [markPrice, ite_eq_left hh]
    have ht : s.t = a ∨ s.t = π - a := by grind [Horizontal]
    have he := hs.label
    rcases ht with h | h <;> simp only [h, sin_pi_sub] at he
    all_goals
      have he' := abs_le.mp (he.trans (le_mul_of_one_le_left
        (sin_nonneg_of_nonneg_of_le_pi h₀ hπ) (show 1 ≤ V by linarith)))
      unfold L W PhysState.alpha
      grind [Horizontal, abs_eq_max_neg]
  · have h := L_le_W hV h₀ hπ s
    obtain ⟨hi, ho⟩ := hs.side_prices ha hh V
    exact (sides.mp hm).elim (fun e => by rw [hi e]; exact ⟨h, le_rfl⟩)
      (fun e => by rw [ho e]; exact ⟨le_rfl, h⟩)

theorem ClosedState.extreme (hs : ClosedState s) (ha : arccos s.h = a)
    (he : a = 0 ∨ a = π) (V : ℝ) : L V a s = W V a s := by
  have box := (hs.rectangle ha).1
  have bounds := hs.label_bounds
  unfold L W PhysState.alpha
  rcases he with rfl | rfl <;> simp only [sin_zero, sin_pi, mul_zero] <;>
    grind [abs_eq_max_neg]

theorem ClosedState.horizontal_sides (hs : ClosedState s) (ha : arccos s.h = a)
    (hh : Horizontal s) : Incoming s a ∧ Outgoing s a := by
  have b := (hs.rectangle ha).1
  grind [Horizontal, Incoming, Outgoing]

theorem face_sides (hs : ClosedState s) (hr : ClosedState r) (ha : arccos s.h = a)
    (hb : arccos r.h = a) (hg : |r.φ - s.φ| ≤ s.t - r.t) :
    (Incoming r a → Incoming s a) ∧ (Outgoing s a → Outgoing r a) := by
  have bs := (hs.rectangle ha).1
  have br := (hr.rectangle hb).1
  have g := abs_le.mp hg
  unfold Incoming Outgoing
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

theorem marked_face_passes (hs : ClosedState s) (hr : ClosedState r) (hh : s.h = r.h)
    (hg : |r.φ - s.φ| ≤ s.t - r.t) (ms : Marked s) (mr : Marked r) (hV : 159 / 100 ≤ V) :
    faceGain s r + markPrice V r ≤ markPrice V s := by
  let a := arccos s.h
  have ha : arccos r.h = a := congrArg arccos hh.symm
  obtain ⟨bs, es⟩ := hs.rectangle (a := a) rfl
  have br := (hr.rectangle ha).1
  have gs := abs_le.mp hg
  by_cases h : Horizontal s ∧ Horizontal r
  · simp only [markPrice, h.1, h.2, ↓reduceIte, add_zero, faceGain, PhysState.alpha]
    have se := hs.label_bounds
    have re := hr.label_bounds
    grind [Horizontal, abs_eq_max_neg]
  obtain ⟨hi, ho⟩ := face_sides hs hr rfl ha hg
  have cases : (Incoming s a ∧ ¬ Horizontal s) ∨ (Outgoing r a ∧ ¬ Horizontal r) := by
    by_cases u : Horizontal s
    · exact .inr ⟨ho (hs.horizontal_sides rfl u).2, fun v => h ⟨u, v⟩⟩
    by_cases v : Horizontal r
    · exact .inl ⟨hi (hr.horizontal_sides ha v).1, u⟩
    exact (es.mp ms).elim (fun i => .inl ⟨i, u⟩) (fun o => .inr ⟨ho o, v⟩)
  rcases cases with ⟨h, hn⟩ | ⟨h, hn⟩
  · rw [(hs.side_prices rfl hn V).1 h]
    exact (add_le_add_right (hr.sandwich ha hV mr).2 _).trans (aux_face V a s r).2
  · rw [(hr.side_prices ha hn V).2 h]
    exact (aux_face V a s r).1.trans (hs.sandwich rfl hV ms).1

def ClosedTrial (w v : ℝ) (s r : PhysState) : Prop :=
  0 < w ∧ 0 < v ∧ ClosedState s ∧ ClosedState r ∧ 0 < sin s.t ∧ 0 < sin r.t ∧
  s.φ = r.φ ∧ s.t ≤ r.t ∧ w * sin s.t = v * sin r.t ∧ w * s.e = v * r.e ∧
  w * (s.h - cos s.φ * cos s.t) = v * (r.h - cos r.φ * cos r.t)

theorem ClosedTrial.walls {w v : ℝ} (h : ClosedTrial w v s r) (V : ℝ) :
    (Marked s ↔ Marked r) ∧
    v * markPrice V r - w * markPrice V s = V * (trialMu w v s r * sin s.φ) := by
  obtain ⟨hw, hv, _, _, _, _, hφ, _, hx, he, hb⟩ := h
  rw [hφ] at hb
  have hu : w * (s.h - cos (s.φ - s.t)) = v * (r.h - cos (r.φ - r.t)) := by
    rw [cos_sub, cos_sub, hφ]
    linear_combination hb - sin r.φ * hx
  have hd : w * (s.h - cos (s.φ + s.t)) = v * (r.h - cos (r.φ + r.t)) := by
    rw [cos_add, cos_add, hφ]
    linear_combination hb + sin r.φ * hx
  replace hu := congrArg (· = 0) hu
  replace hd := congrArg (· = 0) hd
  simp only [mul_eq_zero, hw.ne', hv.ne', false_or, sub_eq_zero, eq_iff_iff] at hu hd
  refine ⟨or_congr hu hd, ?_⟩
  have hh : Horizontal s ↔ Horizontal r := by simp [Horizontal, hφ]
  unfold markPrice trialMu
  by_cases hor : Horizontal r
  · rw [ite_eq_left hor, ite_eq_left (hh.mpr hor)]
    rcases hor with e | e <;> simp [hφ, e]
  rw [ite_eq_right hor, ite_eq_right (mt hh.mp hor)]
  simp only [hu]
  split_ifs
  · rw [sin_sub, sin_sub, hφ]
    linear_combination he - V * cos r.φ * hx
  · rw [sin_add, sin_add, hφ]
    linear_combination -he + V * cos r.φ * hx

end
end DelaunayDirect.MinimalFailure
