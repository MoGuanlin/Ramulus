import DelaunayDirect.DirectModel
import DelaunayDirect.MediumAngles.AngleRectangle
import DelaunayDirect.MediumAngles.Comparison

namespace DelaunayDirect.MediumAngles

open DirectModel Real Set

noncomputable section

theorem closedPriced_iff (p : PhysState) :
    p.IsClosedPriced ↔ ClosedAngles p.φ p.t p.h ∧ |p.e| = sin p.t := by
  constructor
  · rintro (⟨ha, hb, ht, he, hh⟩ | ⟨ha, hb, ht, he, hh⟩ | ⟨ha, hb, hc, hd, he, hh⟩)
    · simp [ClosedAngles, ht, he, hh, ha, hb, pi_pos.le, cos_add_pi, cos_sub_pi]
    · simp [ClosedAngles, ht, he, hh, ha, hb, pi_pos.le]
    · exact ⟨⟨⟨ha, hb⟩, ⟨hc.le, hd.le⟩, hh⟩, he⟩
  rintro ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩, hlo, hhi⟩, he⟩
  rcases hd.eq_or_lt with ht | ht
  · simp only [ht, cos_add_pi, cos_sub_pi, sin_pi, abs_eq_zero] at hlo hhi he
    exact .inl ⟨ha, hb, ht, he, le_antisymm hhi hlo⟩
  rcases hc.eq_or_lt with hu | hu
  · simp only [← hu, add_zero, sub_zero, sin_zero, abs_eq_zero] at hlo hhi he
    exact .inr (.inl ⟨ha, hb, hu.symm, he, le_antisymm hhi hlo⟩)
  exact .inr (.inr ⟨ha, hb, hu, ht, he, hlo, hhi⟩)

theorem positivePath_saturated {α h x y t : ℝ}
    (hx : ClosedAngles (α - sin x) x h) (hy : ClosedAngles (α - sin y) y h)
    (ht : t ∈ Ioo x y) : (PhysState.mk (α - sin t) t (sin t) h).IsSaturated := by
  obtain ⟨⟨ha, hb⟩, ⟨hc, hd⟩, hlo, hhi⟩ := positivePath_strict hx hy ht
  have he := abs_of_pos (sin_pos_of_pos_of_lt_pi hc hd)
  exact ⟨⟨ha, hb, hc, hd, he.le, hlo, hhi⟩, he⟩

def reflect (p : PhysState) : PhysState := ⟨π - p.φ, p.t, -p.e, -p.h⟩
def supplement (p : PhysState) : PhysState := ⟨p.φ, π - p.t, p.e, -p.h⟩

@[simp] theorem reflect_reflect (p : PhysState) : reflect (reflect p) = p := by
  simp [reflect]

@[simp] theorem supplement_supplement (p : PhysState) : supplement (supplement p) = p := by
  simp [supplement]

theorem reflect_supplement (p : PhysState) :
    reflect (supplement p) = supplement (reflect p) := rfl

@[simp] theorem alpha_reflect (p : PhysState) : (reflect p).alpha = π - p.alpha := by
  dsimp [reflect, PhysState.alpha]
  ring

@[simp] theorem alpha_supplement (p : PhysState) : (supplement p).alpha = p.alpha := rfl

variable {p q : PhysState}

theorem reflect_closed (hp : p.IsClosedPriced) : (reflect p).IsClosedPriced := by
  obtain ⟨⟨hφ, ht, hl, hu⟩, he⟩ := (closedPriced_iff p).mp hp
  rw [closedPriced_iff]
  refine ⟨⟨⟨sub_nonneg.mpr hφ.2, sub_le_self _ hφ.1⟩, ht, ?_⟩, (abs_neg _).trans he⟩
  dsimp [reflect]
  rw [show π - p.φ + p.t = π - (p.φ - p.t) by ring, ← sub_add_eq_sub_sub,
    cos_pi_sub, cos_pi_sub]
  exact ⟨neg_le_neg hu, neg_le_neg hl⟩

theorem supplement_closed (hp : p.IsClosedPriced) : (supplement p).IsClosedPriced := by
  obtain ⟨⟨hφ, ht, hl, hu⟩, he⟩ := (closedPriced_iff p).mp hp
  rw [closedPriced_iff]
  refine ⟨⟨hφ, ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩, ?_⟩, he.trans (sin_pi_sub _).symm⟩
  dsimp [supplement]
  rw [show p.φ + (π - p.t) = p.φ - p.t + π by ring,
    show p.φ - (π - p.t) = p.φ + p.t - π by ring, cos_add_pi, cos_sub_pi]
  exact ⟨neg_le_neg hu, neg_le_neg hl⟩

def ClosedFace (p q : PhysState) : Prop :=
  p.IsClosedPriced ∧ q.IsClosedPriced ∧ p.h = q.h ∧ p.alpha = q.alpha ∧
    |q.φ - p.φ| ≤ p.t - q.t

theorem reflect_face (h : ClosedFace p q) : ClosedFace (reflect p) (reflect q) := by
  obtain ⟨hp, hq, hh, ha, hg⟩ := h
  refine ⟨reflect_closed hp, reflect_closed hq, congrArg Neg.neg hh, by simp [ha], ?_⟩
  simpa only [reflect, sub_sub_sub_cancel_left, abs_sub_comm p.φ] using hg

theorem supplement_face (h : ClosedFace p q) : ClosedFace (supplement q) (supplement p) := by
  obtain ⟨hp, hq, hh, ha, hg⟩ := h
  refine ⟨supplement_closed hq, supplement_closed hp, congrArg Neg.neg hh.symm, ha.symm, ?_⟩
  simpa only [supplement, sub_sub_sub_cancel_left, abs_sub_comm p.φ] using hg

def trialZ (p : PhysState) : ℝ := p.e / sin p.t
def trialU (p : PhysState) : ℝ := (p.h - cos p.φ * cos p.t) / sin p.t

@[simp] theorem trialU_reflect (p : PhysState) : trialU (reflect p) = -trialU p := by
  simp only [trialU, reflect, cos_pi_sub]; ring

@[simp] theorem trialU_supplement (p : PhysState) : trialU (supplement p) = -trialU p := by
  simp only [trialU, supplement, cos_pi_sub, sin_pi_sub]; ring

def ClosedTrial (p q : PhysState) : Prop :=
  p.IsClosedPriced ∧ q.IsClosedPriced ∧ 0 < p.t ∧ p.t ≤ q.t ∧ q.t < π ∧
    p.φ = q.φ ∧ trialZ p = trialZ q ∧ trialU p = trialU q

theorem reflect_trial (h : ClosedTrial p q) : ClosedTrial (reflect p) (reflect q) := by
  obtain ⟨hp, hq, ha, hb, hc, hφ, hz, hu⟩ := h
  refine ⟨reflect_closed hp, reflect_closed hq, ha, hb, hc, by simp [reflect, hφ], ?_, by simp [hu]⟩
  simpa only [trialZ, reflect, neg_div] using congrArg Neg.neg hz

theorem supplement_trial (h : ClosedTrial p q) : ClosedTrial (supplement q) (supplement p) := by
  obtain ⟨hp, hq, ha, hb, hc, hφ, hz, hu⟩ := h
  refine ⟨supplement_closed hq, supplement_closed hp, sub_pos.mpr hc, sub_le_sub_left hb _,
    sub_lt_self _ ha, hφ.symm, ?_, by simp [hu]⟩
  simpa only [trialZ, supplement, sin_pi_sub] using hz.symm

theorem closedTrial_of_step {w w' : ℝ} (hp : p.IsSaturated) (hq : q.IsSaturated)
    (h : IsTrialStep w w' p q) : ClosedTrial p q := by
  obtain ⟨hw, _, ⟨_, _, ha, hb, _⟩, ⟨_, _, hc, hd, _⟩, hφ, ht, hs, he, hh⟩ := h
  have ratio (x y : ℝ) (heq : w * x = w' * y) : x / sin p.t = y / sin q.t := by
    rw [div_eq_div_iff (sin_pos_of_pos_of_lt_pi ha hb).ne' (sin_pos_of_pos_of_lt_pi hc hd).ne']
    apply mul_left_cancel₀ hw.ne'
    rw [← mul_assoc, heq, mul_right_comm, ← hs, mul_right_comm, mul_assoc]
  exact ⟨PhysState.IsPriced.isClosedPriced (.inr (.inr hp)),
    PhysState.IsPriced.isClosedPriced (.inr (.inr hq)), ha, ht, hd, hφ, ratio _ _ he, ratio _ _ hh⟩

def SupplementOdd (K : PhysState → ℝ) : Prop := ∀ p, K (supplement p) = -K p

def signedPrice (C : ℝ) (K : PhysState → ℝ) (p : PhysState) : ℝ :=
  if p.e = 0 then cos p.t * (P_pi2 - C * sin p.φ)
  else if p.e < 0 then K (reflect p) else K p

def priceI (C : ℝ) (K : PhysState → ℝ) (p : PhysState) : ℝ :=
  (p.t - P_pi2 + K p + C * cos p.t * sin p.φ) / sin p.t

def priceK (C : ℝ) (I : PhysState → ℝ) (p : PhysState) : ℝ :=
  P_pi2 - p.t - C * cos p.t * sin p.φ + sin p.t * I p

variable (C : ℝ) {K I : PhysState → ℝ}

theorem signedPrice_entry (hp : p.IsEntry) : signedPrice C K p = -P_pi2 + C * sin p.φ := by
  simp [signedPrice, hp.2.2.2.1, hp.2.2.1]; ring

theorem signedPrice_exit (hp : p.IsExit) : signedPrice C K p = P_pi2 - C * sin p.φ := by
  simp [signedPrice, hp.2.2.2.1, hp.2.2.1]

theorem signedPrice_reflect (p : PhysState) : signedPrice C K (reflect p) = signedPrice C K p := by
  unfold signedPrice
  rw [reflect_reflect]
  simp only [reflect, sin_pi_sub, neg_eq_zero, neg_lt_zero]
  rcases lt_trichotomy p.e 0 with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

theorem signedPrice_supplement (hk : SupplementOdd K) : SupplementOdd (signedPrice C K) := by
  intro p
  unfold signedPrice
  rw [reflect_supplement, hk, hk]
  simp only [supplement, cos_pi_sub, neg_mul]
  by_cases he : p.e = 0
  · simp [he]
  by_cases hl : p.e < 0 <;> simp [he, hl]

theorem priceI_reflect (p : PhysState) :
    priceI C (signedPrice C K) (reflect p) = priceI C (signedPrice C K) p := by
  unfold priceI
  rw [signedPrice_reflect]
  simp [reflect, sin_pi_sub]

theorem priceI_supplement (hk : SupplementOdd K) : SupplementOdd (priceI C K) := by
  intro p
  unfold priceI
  rw [hk]
  simp only [supplement, P_pi2, cos_pi_sub, sin_pi_sub]; ring

theorem priceK_supplement (hi : SupplementOdd I) : SupplementOdd (priceK C I) := by
  intro p
  unfold priceK
  rw [hi]
  simp only [supplement, P_pi2, cos_pi_sub, sin_pi_sub]; ring

def D (φ u : ℝ) : ℝ :=
  let q := φ / P_pi2 - 1
  let r := 2 * q ^ 2 - 1
  (-0.34577168 - 1.57622784 * q + 0.56819470 * r) * u +
    (0.24447666 + 0.15554036 * q + 0.17220560 * r) * (4 * u ^ 3 - 3 * u)

theorem D_neg (φ u : ℝ) : D φ (-u) = -D φ u := by unfold D; ring

def median (x y z : ℝ) : ℝ := max (min x z) (min y (max x z))

theorem median_neg_rev (x y z : ℝ) : median (-z) (-y) (-x) = -median x y z := by
  simp only [median, min_neg_neg, max_neg_neg, min_comm z x, max_comm z x]
  rw [min_max_distrib_left, min_eq_right min_le_max, min_comm _ y, max_comm]

def pairedMedian (L I : PhysState → ℝ) (p : PhysState) : ℝ :=
  median (L p) (I p) (-L (supplement p))

theorem pairedMedian_supplement (L : PhysState → ℝ) (hi : SupplementOdd I) :
    SupplementOdd (pairedMedian L I) := by
  intro p
  simpa only [pairedMedian, supplement_supplement, hi p, neg_neg] using
    median_neg_rev (L p) (I p) (-L (supplement p))

def uncorrectedK (C b : ℝ) (W : PhysState → ℝ) (p : PhysState) : ℝ :=
  if p.t < b then W p else if π - p.t < b then -W (supplement p)
  else pairedMedian W (priceK C (fun q => D q.φ (trialU q))) p

theorem uncorrectedK_supplement {b : ℝ} (hb : b ≤ P_pi2) (W : PhysState → ℝ) :
    SupplementOdd (uncorrectedK C b W) := by
  intro p
  have hd : SupplementOdd (fun q => D q.φ (trialU q)) := by
    intro q
    change D q.φ (trialU (supplement q)) = -D q.φ (trialU q)
    rw [trialU_supplement]
    exact D_neg _ _
  have hm := pairedMedian_supplement W (priceK_supplement C hd) p
  unfold uncorrectedK
  rw [show (supplement p).t = π - p.t from rfl, sub_sub_cancel, supplement_supplement, hm]
  unfold P_pi2 at hb
  split_ifs <;> first | rfl | rw [neg_neg] | linarith

end

end DelaunayDirect.MediumAngles
