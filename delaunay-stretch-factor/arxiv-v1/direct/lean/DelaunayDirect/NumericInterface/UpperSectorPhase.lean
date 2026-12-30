module

public import DelaunayDirect.NumericInterface.UpperSectorMatch
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set Filter SectorSpan
open scoped Topology

namespace SectorSpan

theorem continuousOn_invFunOn_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    ContinuousOn (Function.invFunOn f (Icc a b)) (f '' Icc a b) := by
  have he := hc.domRestrict.isClosedEmbedding hi.injective
  rw [← range_domRestrict, ← image_univ, he.isEmbedding.isInducing.continuousOn_image_iff]
  exact continuous_subtypeVal.continuousOn.congr fun x _ => hi.leftInvOn_invFunOn x.property

theorem hasDerivWithinAt_of_comp_left {f g h : ℝ → ℝ} {s t : Set ℝ} {x f' h' : ℝ}
    (hx : x ∈ s) (hg : ContinuousWithinAt g s x) (hm : MapsTo g s t)
    (hf : HasDerivWithinAt f f' t (g x)) (hh : HasDerivWithinAt h h' s x)
    (hn : f' ≠ 0) (he : EqOn (f ∘ g) h s) :
    HasDerivWithinAt g (h' / f') s x := by
  have hd := hf.hasFDerivWithinAt.of_comp_of_leftInverse (hg.tendsto_nhdsWithin hm)
    hh.hasFDerivWithinAt (he.eventuallyEq_of_mem self_mem_nhdsWithin)
    (f'symm := .toSpanSingleton ℝ f'⁻¹) (fun _ => by simp [hn]) hx
  simpa [div_eq_mul_inv] using hd.hasDerivWithinAt

theorem hasDerivWithinAt_invFunOn_Icc {a b x f' : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) (hx : x ∈ Icc a b)
    (hf : HasDerivWithinAt f f' (Icc a b) x) (hn : f' ≠ 0) :
    HasDerivWithinAt (Function.invFunOn f (Icc a b)) f'⁻¹ (f '' Icc a b) (f x) := by
  have hy := mem_image_of_mem f hx
  have hs := surjOn_image f (Icc a b)
  rw [← one_div]
  refine hasDerivWithinAt_of_comp_left hy (continuousOn_invFunOn_Icc hc hi _ hy)
    hs.mapsTo_invFunOn ?_ (hasDerivWithinAt_id _ _) hn hs.rightInvOn_invFunOn.eqOn
  rwa [hi.leftInvOn_invFunOn hx]

end SectorSpan

namespace ODERootData

variable (R : ODERootData)

theorem span_subset_grid : Icc 0 R.L_star ⊆ Icc 0 0.684 :=
  Icc_subset_Icc le_rfl R.L_star_mem.2

theorem phase_subset_trace : Icc (-R.D) R.q ⊆ Icc (-R.D) R.p :=
  Icc_subset_Icc le_rfl R.q_mem.2

def Q (L : ℝ) : ℝ := Function.invFunOn R.alpha (Icc (-R.D) R.q) (mu L)

def P (L : ℝ) : ℝ := -R.Q L - L

def phaseSlope (z L : ℝ) : ℝ :=
  muSlope L / (1 - R.g z * R.gSecond z / R.gSlope z ^ 2)

def spanOfQ : ℝ → ℝ := Function.invFunOn R.Q (Icc 0 R.L_star)

end ODERootData

namespace UpperSectorTraceCert

variable {R : ODERootData} (H : UpperSectorTraceCert R) (T : UpperTraceCert R)
include H T

theorem Q_eq_of_alpha_eq_mu {z L : ℝ} (hz : z ∈ Icc (-R.D) R.q)
    (he : R.alpha z = mu L) : R.Q L = z := by
  rw [ODERootData.Q, ← he]
  exact ((H.strictMonoOn_alpha T).mono R.phase_subset_trace).injOn.leftInvOn_invFunOn hz

theorem Q_zero : R.Q 0 = -R.D :=
  H.Q_eq_of_alpha_eq_mu T ⟨le_rfl, R.q_mem.1⟩ (R.alpha_initial.trans mu_zero.symm)

theorem Q_star : R.Q R.L_star = R.q :=
  H.Q_eq_of_alpha_eq_mu T ⟨R.q_mem.1, le_rfl⟩ R.alpha_q_eq_mu

theorem P_zero : R.P 0 = R.D := by rw [ODERootData.P, H.Q_zero T, neg_neg, sub_zero]

theorem P_star : R.P R.L_star = R.p := by
  rw [ODERootData.P, H.Q_star T, R.neg_q_sub_L_star]

end UpperSectorTraceCert

namespace UpperSectorSpanCert

variable (S : UpperSectorSpanCert) {R : ODERootData} (H : UpperSectorTraceCert R)
  (T : UpperTraceCert R) {L : ℝ}
include S H T

theorem Q_spec (hL : L ∈ Icc 0 R.L_star) :
    R.Q L ∈ Icc (-R.D) R.q ∧ R.alpha (R.Q L) = mu L := by
  have h := mem_image_of_mem mu hL
  rw [S.mu_image_eq_alpha_image H T] at h
  exact Function.invFunOn_pos h

theorem Q_mem_trace (hL : L ∈ Icc 0 R.L_star) : R.Q L ∈ Icc (-R.D) R.p :=
  R.phase_subset_trace (S.Q_spec H T hL).1

theorem strictMonoOn_Q : StrictMonoOn R.Q (Icc 0 R.L_star) := by
  intro x hx y hy hxy
  rw [← (H.strictMonoOn_alpha T).lt_iff_lt (S.Q_mem_trace H T hx) (S.Q_mem_trace H T hy),
    (S.Q_spec H T hx).2, (S.Q_spec H T hy).2]
  exact S.strictMonoOn_mu (R.span_subset_grid hx) (R.span_subset_grid hy) hxy

theorem strictAntiOn_P : StrictAntiOn R.P (Icc 0 R.L_star) := by
  intro x hx y hy hxy
  exact sub_lt_sub (neg_lt_neg (S.strictMonoOn_Q H T hx hy hxy)) hxy

theorem continuousOn_Q : ContinuousOn R.Q (Icc 0 R.L_star) := by
  have hi := ((H.strictMonoOn_alpha T).mono R.phase_subset_trace).injOn
  refine (continuousOn_invFunOn_Icc (T.continuousOn_alpha.mono R.phase_subset_trace) hi).comp
    (continuousOn_mu.mono R.span_subset_grid) ?_
  rw [← S.mu_image_eq_alpha_image H T]
  exact mapsTo_image _ _

theorem continuousOn_P : ContinuousOn R.P (Icc 0 R.L_star) :=
  (S.continuousOn_Q H T).neg.sub continuousOn_id

theorem Q_range : R.Q '' Icc 0 R.L_star = Icc (-R.D) R.q := by
  rw [(S.continuousOn_Q H T).image_Icc_of_monotoneOn R.L_star_mem.1.le
    (S.strictMonoOn_Q H T).monotoneOn, H.Q_zero T, H.Q_star T]

theorem P_range : R.P '' Icc 0 R.L_star = Icc R.p R.D := by
  rw [(S.continuousOn_P H T).image_Icc_of_antitoneOn R.L_star_mem.1.le
    (S.strictAntiOn_P H T).antitoneOn, H.P_zero T, H.P_star T]

theorem Q_range_Ioc : R.Q '' Ioc 0 R.L_star = Ioc (-R.D) R.q := by
  rw [(S.continuousOn_Q H T).image_Ioc_of_strictMonoOn R.L_star_mem.1.le
    (S.strictMonoOn_Q H T), H.Q_zero T, H.Q_star T]

theorem P_range_Ioc : R.P '' Ioc 0 R.L_star = Ico R.p R.D := by
  rw [(S.continuousOn_P H T).image_Ioc_of_strictAntiOn R.L_star_mem.1.le
    (S.strictAntiOn_P H T), H.P_zero T, H.P_star T]

theorem Q_mem_Ioc (hL : L ∈ Ioc 0 R.L_star) : R.Q L ∈ Ioc (-R.D) R.q := by
  rw [← S.Q_range_Ioc H T]
  exact mem_image_of_mem _ hL

theorem P_mem (hL : L ∈ Icc 0 R.L_star) : R.P L ∈ Icc R.p R.D := by
  rw [← S.P_range H T]
  exact mem_image_of_mem _ hL

theorem deriv_R_mul_g_Q (hL : L ∈ Icc 0 R.L_star) :
    deriv SectorSpan.R L * R.g (R.Q L) = SectorSpan.R L * R.gSlope (R.Q L) := by
  rcases hL.1.eq_or_lt with h | h
  · subst L
    rw [H.Q_zero T, R.g_initial, R_zero, mul_zero, zero_mul]
  exact (R.alpha_eq_mu_iff (S.Q_mem_trace H T hL) ⟨h, (R.span_subset_grid hL).2⟩).mp
    (S.Q_spec H T hL).2

theorem hasDerivWithinAt_Q (hL : L ∈ Icc 0 R.L_star) :
    HasDerivWithinAt R.Q (deriv mu L / deriv R.alpha (R.Q L)) (Icc 0 R.L_star) L := by
  have hz := S.Q_mem_trace H T hL
  have ha := (T.hasDerivAt_alpha hz).differentiableAt.hasDerivAt
  have hm := (hasDerivAt_mu (R.span_subset_grid hL)).differentiableAt.hasDerivAt
  exact hasDerivWithinAt_of_comp_left hL (S.continuousOn_Q H T _ hL)
    (fun _ hx => S.Q_mem_trace H T hx) ha.hasDerivWithinAt hm.hasDerivWithinAt
    (ne_of_gt (lt_trans (by norm_num) (H.deriv_alpha_bounds T hz).1))
    (fun _ hx => (S.Q_spec H T hx).2)

theorem derivWithin_Q (hL : L ∈ Icc 0 R.L_star) :
    derivWithin R.Q (Icc 0 R.L_star) L = deriv mu L / deriv R.alpha (R.Q L) :=
  (S.hasDerivWithinAt_Q H T hL).derivWithin (uniqueDiffOn_Icc R.L_star_mem.1 L hL)

theorem derivWithin_Q_eq_phaseSlope (hL : L ∈ Icc 0 R.L_star) :
    derivWithin R.Q (Icc 0 R.L_star) L = R.phaseSlope (R.Q L) L := by
  rw [S.derivWithin_Q H T hL, (hasDerivAt_mu (R.span_subset_grid hL)).deriv,
    (T.hasDerivAt_alpha (S.Q_mem_trace H T hL)).deriv, ODERootData.phaseSlope]

theorem derivWithin_Q_bounds (hL : L ∈ Icc 0 R.L_star) :
    derivWithin R.Q (Icc 0 R.L_star) L ∈ Ioo (1 / 4) 0.64 := by
  obtain ⟨ha, hb⟩ := H.deriv_alpha_bounds T (S.Q_mem_trace H T hL)
  obtain ⟨hc, hd⟩ := S.deriv_mu_bounds (R.span_subset_grid hL)
  have hp : 0 < deriv R.alpha (R.Q L) := lt_trans (by norm_num) ha
  rw [S.derivWithin_Q H T hL, mem_Ioo, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

theorem hasDerivWithinAt_P (hL : L ∈ Icc 0 R.L_star) :
    HasDerivWithinAt R.P (-1 - derivWithin R.Q (Icc 0 R.L_star) L) (Icc 0 R.L_star) L := by
  have hd := (S.hasDerivWithinAt_Q H T hL).differentiableWithinAt.hasDerivWithinAt
  exact (hd.neg.sub (hasDerivWithinAt_id _ _)).congr_deriv (by linarith)

theorem derivWithin_P (hL : L ∈ Icc 0 R.L_star) :
    derivWithin R.P (Icc 0 R.L_star) L = -1 - derivWithin R.Q (Icc 0 R.L_star) L :=
  (S.hasDerivWithinAt_P H T hL).derivWithin (uniqueDiffOn_Icc R.L_star_mem.1 L hL)

theorem derivWithin_P_lt_neg_one (hL : L ∈ Icc 0 R.L_star) :
    derivWithin R.P (Icc 0 R.L_star) L < -1 := by
  rw [S.derivWithin_P H T hL]
  linarith only [(S.derivWithin_Q_bounds H T hL).1]

theorem spanOfQ_Q (hL : L ∈ Icc 0 R.L_star) : R.spanOfQ (R.Q L) = L :=
  (S.strictMonoOn_Q H T).injOn.leftInvOn_invFunOn hL

theorem spanOfQ_spec {z : ℝ} (hz : z ∈ Icc (-R.D) R.q) :
    R.spanOfQ z ∈ Icc 0 R.L_star ∧ R.Q (R.spanOfQ z) = z := by
  rw [← S.Q_range H T] at hz
  exact Function.invFunOn_pos hz

theorem spanOfQ_initial : R.spanOfQ (-R.D) = 0 := by
  rw [← H.Q_zero T, S.spanOfQ_Q H T ⟨le_rfl, R.L_star_mem.1.le⟩]

theorem spanOfQ_q : R.spanOfQ R.q = R.L_star := by
  rw [← H.Q_star T, S.spanOfQ_Q H T ⟨R.L_star_mem.1.le, le_rfl⟩]

theorem continuousOn_spanOfQ : ContinuousOn R.spanOfQ (Icc (-R.D) R.q) := by
  rw [← S.Q_range H T]
  exact continuousOn_invFunOn_Icc (S.continuousOn_Q H T) (S.strictMonoOn_Q H T).injOn

theorem hasDerivWithinAt_spanOfQ {z : ℝ} (hz : z ∈ Icc (-R.D) R.q) :
    HasDerivWithinAt R.spanOfQ (derivWithin R.Q (Icc 0 R.L_star) (R.spanOfQ z))⁻¹
      (Icc (-R.D) R.q) z := by
  rw [← S.Q_range H T] at hz ⊢
  obtain ⟨L, hL, rfl⟩ := hz
  rw [S.spanOfQ_Q H T hL]
  exact hasDerivWithinAt_invFunOn_Icc (S.continuousOn_Q H T) (S.strictMonoOn_Q H T).injOn hL
    (S.hasDerivWithinAt_Q H T hL).differentiableWithinAt.hasDerivWithinAt
    (ne_of_gt (lt_trans (by norm_num) (S.derivWithin_Q_bounds H T hL).1))

theorem derivWithin_spanOfQ_bounds {z : ℝ} (hz : z ∈ Icc (-R.D) R.q) :
    derivWithin R.spanOfQ (Icc (-R.D) R.q) z ∈ Ioo 1 4 := by
  obtain ⟨ha, hb⟩ := S.derivWithin_Q_bounds H T (S.spanOfQ_spec H T hz).1
  have hp : 0 < derivWithin R.Q (Icc 0 R.L_star) (R.spanOfQ z) := lt_trans (by norm_num) ha
  rw [(S.hasDerivWithinAt_spanOfQ H T hz).derivWithin (uniqueDiffOn_Icc R.phase_order.1 z hz),
    ← one_div, mem_Ioo, lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

theorem spanOfQ_step {x y : ℝ} (hx : x ∈ Icc (-R.D) R.q) (hy : y ∈ Icc (-R.D) R.q)
    (hxy : x < y) : R.spanOfQ y - R.spanOfQ x ∈ Ioo (y - x) (4 * (y - x)) := by
  have hsub := Icc_subset_Icc hx.1 hy.2
  have hd (z : ℝ) (hz : z ∈ Ioo x y) :
      HasDerivAt R.spanOfQ (derivWithin R.spanOfQ (Icc (-R.D) R.q) z) z :=
    (S.hasDerivWithinAt_spanOfQ H T (hsub (Ioo_subset_Icc_self hz))).differentiableWithinAt
      |>.hasDerivWithinAt.hasDerivAt (mem_of_superset (Icc_mem_nhds hz.1 hz.2) hsub)
  obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope R.spanOfQ _ hxy
    ((S.continuousOn_spanOfQ H T).mono hsub) hd
  have hb := S.derivWithin_spanOfQ_bounds H T (hsub (Ioo_subset_Icc_self hz))
  rwa [he, mem_Ioo, lt_div_iff₀ (sub_pos.mpr hxy), div_lt_iff₀ (sub_pos.mpr hxy), one_mul] at hb

end UpperSectorSpanCert

end DelaunayDirect
