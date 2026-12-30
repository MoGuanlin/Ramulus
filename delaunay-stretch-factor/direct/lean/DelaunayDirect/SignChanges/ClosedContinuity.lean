import DelaunayDirect.SignChanges.ApexFaces
import DelaunayDirect.SignChanges.ExitContinuity

namespace DelaunayDirect.SignChanges

open DirectModel Real Set ProfileGrid

noncomputable section

abbrev PricePoint := ℝ × ℝ × ℝ × ℝ

namespace PricePoint

def state (x : PricePoint) : PhysState := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩

def priced := {x | (state x).IsClosedPriced}

def positive := priced ∩ {x | x.2.2.1 = sin x.2.1}

def negative := priced ∩ {x | x.2.2.1 = -sin x.2.1}

def band (J : Set ℝ) := positive ∩ {x | x.2.1 ∈ J}

theorem isClosed_priced : IsClosed priced := by
  simp only [priced, closedPriced_iff, state, mem_Icc, ofPred_and]
  repeat' apply IsClosed.inter
  all_goals first | apply isClosed_le | apply isClosed_eq
  all_goals fun_prop

theorem isClosed_positive : IsClosed positive :=
  isClosed_priced.inter (isClosed_eq (by fun_prop) (by fun_prop))

theorem isClosed_negative : IsClosed negative :=
  isClosed_priced.inter (isClosed_eq (by fun_prop) (by fun_prop))

theorem isClosed_band {J : Set ℝ} (h : IsClosed J) : IsClosed (band J) :=
  isClosed_positive.inter (h.preimage (continuous_fst.comp continuous_snd))

theorem signs : positive ∪ negative = priced := by
  refine Subset.antisymm (union_subset inter_subset_left inter_subset_left) ?_
  intro x hx
  rcases eq_or_eq_neg_of_abs_eq (closedPriced_iff.mp hx).2.2.1 with he | he
  · exact .inl ⟨hx, he⟩
  · exact .inr ⟨hx, he⟩

def trialCoord (x : PricePoint) := (x.2.2.2 - cos x.2.1 * cos x.1) / sin x.2.1

variable {M : MatchingRootBounds} {x : PricePoint}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "D" => band (Icc T F)

theorem middle_sat (hx : x ∈ D) : ClosedSat (state x) := by
  obtain ⟨hp, _, he, hh⟩ := closedPriced_iff.mp hx.1.1
  have hT : 0 < T := lt_trans (by norm_num) M.hr0_bounds.1
  exact ⟨hp, ⟨hT.trans_le hx.2.1, hx.2.2.trans_lt (F_lt_pi M)⟩, he, hh⟩

theorem trialCoord_spec (hx : x ∈ D) :
    |trialCoord x| ≤ sin x.1 ∧ x.2.2.2 = cos x.2.1 * cos x.1 + sin x.2.1 * trialCoord x := by
  have hs := middle_sat hx
  obtain ⟨u, hu, he⟩ := hs.trial_coord
  have eq : trialCoord x = u := by
    unfold trialCoord
    dsimp only [state] at he
    rw [he, add_sub_cancel_left, mul_div_cancel_left₀ _ (middle_sin_ne hx.2)]
  rw [eq]
  exact ⟨hu, he⟩

variable (M) in
theorem continuousOn_trialCoord : ContinuousOn trialCoord D := by
  have hc : Continuous (fun x : PricePoint => x.2.2.2 - cos x.2.1 * cos x.1) := by fun_prop
  exact hc.continuousOn.div (continuous_sin.comp (continuous_fst.comp continuous_snd)).continuousOn
    (fun _ hx => middle_sin_ne hx.2)

theorem continuousOn_trialPrice_iff (K : PhysState → ℝ) :
    ContinuousOn (trialPrice M.C_circ K ∘ state) D ↔ ContinuousOn (K ∘ state) D := by
  have cs : ContinuousOn (fun x : PricePoint => sin x.2.1) D := by fun_prop
  have cc : ContinuousOn (fun x : PricePoint => M.C_circ * cos x.2.1 * sin x.1) D := by fun_prop
  have ct : ContinuousOn (fun x : PricePoint => x.2.1 - P_pi2) D := by fun_prop
  constructor
  · intro hi
    refine (((cs.mul hi).sub cc).sub ct).congr ?_
    intro x hx
    simp only [Function.comp_apply, state, trialPrice, Pi.sub_apply, Pi.mul_apply,
      mul_div_cancel₀ _ (middle_sin_ne hx.2)]
    ring
  · intro hk
    exact ((ct.add hk).add cc).div cs (fun _ hx => middle_sin_ne hx.2)

end PricePoint

open PricePoint

structure ClosedApexValues (c : ℝ) (K : PhysState → ℝ) : Prop where
  zero : ∀ p ∈ Icc 0 π, K ⟨p, 0, 0, cos p⟩ = P_pi2 - c * sin p
  top : ∀ p ∈ Icc 0 π, K ⟨p, π, 0, -cos p⟩ = -P_pi2 + c * sin p

variable {M : MatchingRootBounds} {P : ProfileBounds M} {f : ℝ → ℝ}
  {K K₀ : PhysState → ℝ} {s : PhysState}

local notation "T" => r0_of M.a0
local notation "F" => (π - T)
local notation "D" => band (Icc T F)

namespace PriceFormulas

variable (d : PriceFormulas P f K K₀)
include d

theorem continuousOn_middle (base : ContinuousOn (K₀ ∘ state) D) :
    ContinuousOn (K ∘ state) D := by
  have cp : ContinuousOn (fun x : PricePoint => x.1) D := continuousOn_fst
  have ct : ContinuousOn (fun x : PricePoint => x.2.1) D := by fun_prop
  have cu := continuousOn_trialCoord M
  have cl := continuousOn_exitMax P d.inverse cp cu ct (fun _ hx => hx.2)
  have cr := continuousOn_exitMax P d.inverse cp cu.neg (continuousOn_const.sub ct)
    (show MapsTo (fun x => π - x.2.1) D (Icc T F) from fun x hx =>
      ⟨by linarith only [hx.2.2], sub_le_sub_left hx.2.1 π⟩)
  have ci := (continuousOn_trialPrice_iff K₀).mpr base
  apply (continuousOn_trialPrice_iff K).mp
  refine ((cl.sup ci).inf cr.neg).congr ?_
  intro x hx
  obtain ⟨hu, he⟩ := trialCoord_spec hx
  obtain ⟨L, U, hL, hU, _, med⟩ := d.median (middle_sat hx) hx.1.2 hx.2 _ hu he
  rw [← hL.csSup_eq, ← neg_neg U, ← hU.csSup_eq] at med
  exact med

theorem middlePath (n : SignChangeBounds) (base : ContinuousOn (K₀ ∘ state) D)
    {v : PhysState} (h : SatFace s v) (hs : s.e = sin s.t) (hv : v.e = sin v.t) :
    let l := max v.t T
    let r := min F s.t
    let c := n.crossingPoint P
    let k := K ∘ positiveAt s.alpha s.h
    let k₀ := K₀ ∘ positiveAt s.alpha s.h
    MonotoneOn k₀ (Icc l r) → ExitSupports P c l r k k₀ →
      ExitSupports P c (π - r) (π - l) (fun t => -k (π - t)) (fun t => -k₀ (π - t)) →
      MiddlePath n P v.t s.t k k₀ := by
  intro l r c k k₀ hm high low
  let path (t : ℝ) : PricePoint := (s.alpha - sin t, t, sin t, s.h)
  have cp : ContinuousOn path (Icc l r) := by unfold path; fun_prop
  have hp : MapsTo path (Icc l r) D := by
    intro t ht
    obtain ⟨hv', hT⟩ := max_le_iff.mp ht.1
    obtain ⟨hF, hs'⟩ := le_min_iff.mp ht.2
    have htv : t ∈ Icc v.t s.t := ⟨hv', hs'⟩
    exact ⟨⟨(h.on_path hs hv htv htv le_rfl).src.priced, rfl⟩, hT, hF⟩
  exact ⟨(d.continuousOn_middle base).comp cp hp, base.comp cp hp, hm, high, low⟩

omit d in
private theorem priced_cases (hs : s.IsClosedPriced) :
    (∃ p ∈ Icc 0 π, s = ⟨p, 0, 0, cos p⟩) ∨
    (∃ p ∈ Icc 0 π, s = ⟨p, π, 0, -cos p⟩) ∨ ClosedSat s := by
  rcases hs with ⟨hp, hq, ht, he, hh⟩ | ⟨hp, hq, ht, he, hh⟩ | ⟨hp, hq, ht, hu, he, hh⟩
  · exact .inr (.inl ⟨s.φ, ⟨hp, hq⟩, by cases s; simp_all only⟩)
  · exact .inl ⟨s.φ, ⟨hp, hq⟩, by cases s; simp_all only⟩
  · exact .inr (.inr ⟨⟨hp, hq⟩, ⟨ht, hu⟩, he, hh⟩)

variable (ap : ClosedApexValues M.C_circ K)
include ap

theorem reflect_closed (hs : s.IsClosedPriced) :
    (reflection s).IsClosedPriced ∧ K (reflection s) = K s := by
  have hp := (closedPriced_iff.mp hs).1
  have hr : π - s.φ ∈ Icc 0 π := ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
  rcases priced_cases hs with ⟨p, h, rfl⟩ | ⟨p, h, rfl⟩ | h
  · change π - p ∈ Icc 0 π at hr
    rw [show reflection ⟨p, 0, 0, cos p⟩ = ⟨π - p, 0, 0, cos (π - p)⟩ by
      simp [reflection, cos_pi_sub]]
    exact ⟨.inr (.inl ⟨hr.1, hr.2, rfl, rfl, rfl⟩),
      by rw [ap.zero _ hr, ap.zero p h, sin_pi_sub]⟩
  · change π - p ∈ Icc 0 π at hr
    rw [show reflection ⟨p, π, 0, -cos p⟩ = ⟨π - p, π, 0, -cos (π - p)⟩ by
      simp [reflection, cos_pi_sub]]
    exact ⟨.inl ⟨hr.1, hr.2, rfl, rfl, rfl⟩, by rw [ap.top _ hr, ap.top p h, sin_pi_sub]⟩
  · exact ⟨h.reflect.priced, d.reflect h⟩

theorem supp_closed (hs : s.IsClosedPriced) :
    (supplement s).IsClosedPriced ∧ K (supplement s) = -K s := by
  rcases priced_cases hs with ⟨p, h, rfl⟩ | ⟨p, h, rfl⟩ | h
  · simp only [supplement, sub_zero]
    exact ⟨.inl ⟨h.1, h.2, rfl, rfl, rfl⟩, by rw [ap.top p h, ap.zero p h]; ring⟩
  · simp only [supplement, sub_self, neg_neg]
    exact ⟨.inr (.inl ⟨h.1, h.2, rfl, rfl, rfl⟩), by rw [ap.top p h, ap.zero p h]; ring⟩
  · exact ⟨h.supp.priced, d.supp h⟩

theorem lower_closed (hs : s.IsClosedPriced) (he : s.e = sin s.t) (ht : s.t ≤ T) :
    K s = sInf (endCosts P s.φ s.t s.h) := by
  rcases priced_cases hs with ⟨p, h, rfl⟩ | ⟨p, _, rfl⟩ | h
  · exact (ap.zero _ h).trans (endMinimum_zero P h).csInf_eq.symm
  · exact False.elim ((show T < π by linarith only [M.hr0_bounds.2, pi_gt_three]).not_ge ht)
  · exact (d.lower h he ht).csInf_eq.symm

theorem continuousOn_lower : ContinuousOn (K ∘ state) (band (Iic T)) := by
  have ct : MapsTo (fun x : PricePoint => x.2.1) (band (Iic T)) (Icc 0 T) :=
    fun _ hx => ⟨(closedPriced_iff.mp hx.1.1).2.1.1, hx.2⟩
  have cm := continuousOn_endMinimum P (φ := Prod.fst) (h := fun x => x.2.2.2)
    continuousOn_fst (by fun_prop) (by fun_prop) ct
  exact cm.congr fun _ hx => d.lower_closed ap hx.1.1 hx.1.2 hx.2

theorem continuousOn_upper : ContinuousOn (K ∘ state) (band (Ici F)) := by
  let z (x : PricePoint) : PricePoint := (x.1, π - x.2.1, x.2.2.1, -x.2.2.2)
  have hz : MapsTo z (band (Ici F)) (band (Iic T)) := by
    intro x hx
    refine ⟨⟨(d.supp_closed ap hx.1.1).1, ?_⟩, ?_⟩
    · change x.2.2.1 = sin (π - x.2.1)
      rw [sin_pi_sub, hx.1.2]
    · change π - x.2.1 ≤ T
      linarith only [show F ≤ x.2.1 from hx.2]
  refine ((d.continuousOn_lower ap).neg.comp (by unfold z; fun_prop) hz).congr ?_
  intro x hx
  exact (neg_neg (K (state x))).symm.trans (congrArg Neg.neg (d.supp_closed ap hx.1.1).2.symm)

theorem continuousOn_positive (base : ContinuousOn (K₀ ∘ state) D) :
    ContinuousOn (K ∘ state) positive := by
  have mid := (d.continuousOn_middle base).union_of_isClosed (d.continuousOn_upper ap)
    (isClosed_band isClosed_Icc) (isClosed_band isClosed_Ici)
  refine ((d.continuousOn_lower ap).union_of_isClosed mid (isClosed_band isClosed_Iic)
    ((isClosed_band isClosed_Icc).union (isClosed_band isClosed_Ici))).mono ?_
  intro x hx
  rcases le_total x.2.1 T with h | h
  · exact .inl ⟨hx, h⟩
  rcases le_total x.2.1 F with k | k
  · exact .inr (.inl ⟨hx, h, k⟩)
  · exact .inr (.inr ⟨hx, k⟩)

theorem continuousOn_closed (base : ContinuousOn (K₀ ∘ state) D) :
    ContinuousOn (K ∘ state) priced := by
  let y (x : PricePoint) : PricePoint := (π - x.1, x.2.1, -x.2.2.1, -x.2.2.2)
  have hy : MapsTo y negative positive := by
    intro x hx
    refine ⟨(d.reflect_closed ap hx.1).1, ?_⟩
    change -x.2.2.1 = sin x.2.1
    rw [hx.2, neg_neg]
  have hp := d.continuousOn_positive ap base
  rw [← signs]
  refine hp.union_of_isClosed ?_ isClosed_positive isClosed_negative
  exact (hp.comp (by unfold y; fun_prop) hy).congr fun _ hx => (d.reflect_closed ap hx.1).2.symm

end PriceFormulas

end

end DelaunayDirect.SignChanges
