module

public import DelaunayDirect.NumericInterface.UpperSectorPhase
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set
open scoped Topology

namespace ContactSide

variable (v : ContactSide)

theorem w_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 π) : 0 < v.w x := by
  have h₀ := cos_lt_cos_of_nonneg_of_le_pi le_rfl hx.2.le hx.1
  have hπ := cos_lt_cos_of_nonneg_of_le_pi hx.1.le le_rfl hx.2
  rw [cos_zero] at h₀
  rw [cos_pi] at hπ
  cases v <;> simp only [w, sign] <;> linarith

theorem continuousOn_coord_pi : ContinuousOn v.coord (Icc 0 π) :=
  fun x _ => (v.hasStrictDerivAt_coord x).hasDerivAt.continuousAt.continuousWithinAt

theorem strictMonoOn_coord_pi : StrictMonoOn v.coord (Icc 0 π) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) v.continuousOn_coord_pi ?_
  rw [interior_Icc]
  intro x hx
  rw [(v.hasStrictDerivAt_coord x).hasDerivAt.deriv]
  exact v.w_pos_of_mem_Ioo hx

theorem coord_image : v.coord '' Icc 0 π = Icc 0 π := by
  rw [v.continuousOn_coord_pi.image_Icc_of_monotoneOn pi_pos.le v.strictMonoOn_coord_pi.monotoneOn]
  simp [coord]

end ContactSide

namespace ProfileMatch

open ContactSide

def e (b : ℝ) : ℝ := Function.invFunOn outgoing.coord (Icc 0 π) (incoming.coord b)

def L (b : ℝ) : ℝ := b - e b

def k (b : ℝ) : ℝ := sin (e b) / sin b

variable {a b : ℝ}

theorem e_spec (hb : b ∈ Icc 0 π) :
    e b ∈ Icc 0 π ∧ outgoing.coord (e b) = incoming.coord b := by
  have h := mem_image_of_mem incoming.coord hb
  rw [incoming.coord_image, ← outgoing.coord_image] at h
  exact Function.invFunOn_pos h

theorem match_eq (hb : b ∈ Icc 0 π) : e b + sin (e b) = b - sin b := by
  simpa only [coord, sign, one_mul, neg_one_mul, sub_neg_eq_add] using (e_spec hb).2

theorem e_eq_iff (ha : a ∈ Icc 0 π) (hb : b ∈ Icc 0 π) :
    e b = a ↔ a + sin a = b - sin b := by
  refine ⟨fun h => h ▸ match_eq hb, fun h => ?_⟩
  apply outgoing.strictMonoOn_coord_pi.injOn (e_spec hb).1 ha
  rw [(e_spec hb).2]
  simpa only [coord, sign, one_mul, neg_one_mul, sub_neg_eq_add] using h.symm

theorem e_zero : e 0 = 0 :=
  (e_eq_iff (left_mem_Icc.mpr pi_pos.le) (left_mem_Icc.mpr pi_pos.le)).mpr (by simp)

theorem e_pi : e π = π :=
  (e_eq_iff (right_mem_Icc.mpr pi_pos.le) (right_mem_Icc.mpr pi_pos.le)).mpr (by simp)

theorem strictMonoOn_e : StrictMonoOn e (Icc 0 π) := by
  intro x hx y hy hxy
  rw [← outgoing.strictMonoOn_coord_pi.lt_iff_lt (e_spec hx).1 (e_spec hy).1,
    (e_spec hx).2, (e_spec hy).2]
  exact incoming.strictMonoOn_coord_pi hx hy hxy

theorem continuousOn_e : ContinuousOn e (Icc 0 π) := by
  refine (SectorSpan.continuousOn_invFunOn_Icc outgoing.continuousOn_coord_pi
    outgoing.strictMonoOn_coord_pi.injOn).comp incoming.continuousOn_coord_pi ?_
  intro x hx
  rw [outgoing.coord_image, ← incoming.coord_image]
  exact mem_image_of_mem _ hx

theorem e_mem_Ioo (hb : b ∈ Ioo 0 π) : e b ∈ Ioo 0 π := by
  have h := Ioo_subset_Icc_self hb
  exact ⟨e_zero ▸ strictMonoOn_e (left_mem_Icc.mpr pi_pos.le) h hb.1,
    e_pi ▸ strictMonoOn_e h (right_mem_Icc.mpr pi_pos.le) hb.2⟩

theorem L_eq (hb : b ∈ Icc 0 π) : L b = sin b + sin (e b) := by
  unfold L
  linarith only [match_eq hb]

theorem sin_b_pos (hb : b ∈ Ioo 0 π) : 0 < sin b := sin_pos_of_pos_of_lt_pi hb.1 hb.2

theorem e_lt (hb : b ∈ Ioo 0 π) : e b < b := by
  rw [← sub_pos, ← L, L_eq (Ioo_subset_Icc_self hb)]
  exact add_pos (sin_b_pos hb) (sin_b_pos (e_mem_Ioo hb))

theorem k_pos (hb : b ∈ Ioo 0 π) : 0 < k b :=
  div_pos (sin_b_pos (e_mem_Ioo hb)) (sin_b_pos hb)

theorem k_mul_sin (hb : b ∈ Ioo 0 π) : k b * sin b = sin (e b) :=
  div_mul_cancel₀ _ (sin_b_pos hb).ne'

theorem reflect_iff (a b : ℝ) :
    (π - b) + sin (π - b) = (π - a) - sin (π - a) ↔ a + sin a = b - sin b := by
  rw [sin_pi_sub, sin_pi_sub]
  constructor <;> intro h <;> linarith

theorem e_reflect (hb : b ∈ Icc 0 π) : e (π - e b) = π - b := by
  have h {x : ℝ} (hx : x ∈ Icc 0 π) : π - x ∈ Icc 0 π :=
    ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  exact (e_eq_iff (h hb) (h (e_spec hb).1)).mpr ((reflect_iff _ _).mpr (match_eq hb))

theorem reflect_angles (ha : 0 < a) (hab : a < b) (hb : b < π) (hs : π ≤ a + b) :
    0 < π - b ∧ π - b < π - a ∧ π - a < π ∧ (π - b) + (π - a) ≤ π :=
  ⟨sub_pos.mpr hb, sub_lt_sub_left hab _, sub_lt_self _ ha, by linarith only [hs]⟩

def cornerValue (W : ℝ → ℝ → ℝ) (a b u v : ℝ) : ℝ :=
  sin a * (1 + W a u) + sin b * (1 - W b v)

def cornerDistance (a b u v : ℝ) : ℝ :=
  ‖((sin b * (1 - v) : ℝ) : ℂ) -
    ((sin a * (1 + u) : ℝ) : ℂ) * Complex.exp ((↑(b - a) : ℂ) * Complex.I)‖

theorem cornerValue_reflect {W : ℝ → ℝ → ℝ} {u v : ℝ}
    (ha : W (π - a) (-u) = -W a u) (hb : W (π - b) (-v) = -W b v) :
    cornerValue W (π - b) (π - a) (-v) (-u) = cornerValue W a b u v := by
  rw [cornerValue, cornerValue, ha, hb, sin_pi_sub, sin_pi_sub]
  ring

private theorem norm_swap (x y t : ℝ) :
    ‖(x : ℂ) - y * Complex.exp (t * Complex.I)‖ =
      ‖(y : ℂ) - x * Complex.exp (t * Complex.I)‖ := by
  have hu : Complex.normSq (Complex.exp (t * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_sub, Complex.normSq_mul, hu, Complex.re_ofReal_mul, Complex.conj_re]
  ring

theorem cornerDistance_reflect (a b u v : ℝ) :
    cornerDistance (π - b) (π - a) (-v) (-u) = cornerDistance a b u v := by
  rw [cornerDistance, cornerDistance, sin_pi_sub, sin_pi_sub, sub_neg_eq_add, ← sub_eq_add_neg,
    show π - a - (π - b) = b - a by ring]
  exact norm_swap _ _ _

def eSlope (b : ℝ) : ℝ := (1 - cos b) / (1 + cos (e b))

def eSecond (b : ℝ) : ℝ := (sin b + sin (e b) * eSlope b ^ 2) / (1 + cos (e b))

def LSlope (b : ℝ) : ℝ := 1 - eSlope b

def LSecond (b : ℝ) : ℝ := -eSecond b

def kSlope (b : ℝ) : ℝ := (eSlope b * cos (e b) - k b * cos b) / sin b

def kSecond (b : ℝ) : ℝ :=
  (eSecond b * cos (e b) - eSlope b ^ 2 * sin (e b) - 2 * kSlope b * cos b +
    k b * sin b) / sin b

theorem denom_pos (hb : b ∈ Ioo 0 π) : 0 < 1 + cos (e b) := by
  simpa only [w, sign, neg_one_mul, sub_neg_eq_add] using outgoing.w_pos_of_mem_Ioo (e_mem_Ioo hb)

theorem hasDerivAt_e (hb : b ∈ Ioo 0 π) : HasDerivAt e (eSlope b) b := by
  have h := SectorSpan.hasDerivWithinAt_of_comp_left (Ioo_subset_Icc_self hb)
    (continuousOn_e b (Ioo_subset_Icc_self hb)) (show MapsTo e (Icc 0 π) (Icc 0 π) from
      fun _ hx => (e_spec hx).1)
    (outgoing.hasStrictDerivAt_coord (e b)).hasDerivAt.hasDerivWithinAt
    (incoming.hasStrictDerivAt_coord b).hasDerivAt.hasDerivWithinAt
    (outgoing.w_pos_of_mem_Ioo (e_mem_Ioo hb)).ne' (fun _ hx => (e_spec hx).2)
  simpa only [eSlope, w, sign, one_mul, neg_one_mul, sub_neg_eq_add] using
    h.hasDerivAt (Icc_mem_nhds hb.1 hb.2)

private theorem hasDerivAt_quot {f g : ℝ → ℝ} {p q : ℝ}
    (hf : HasDerivAt f p b) (hg : HasDerivAt g q b) (hn : g b ≠ 0) :
    HasDerivAt (fun x => f x / g x) ((p - f b / g b * q) / g b) b := by
  refine (hf.fun_div hg hn).congr_deriv ?_
  field_simp

theorem hasDerivAt_eSlope (hb : b ∈ Ioo 0 π) : HasDerivAt eSlope (eSecond b) b := by
  refine (hasDerivAt_quot ((hasDerivAt_cos b).const_sub 1)
    ((hasDerivAt_e hb).cos.const_add 1) (denom_pos hb).ne').congr_deriv ?_
  unfold eSecond eSlope
  ring

theorem hasDerivAt_L (hb : b ∈ Ioo 0 π) : HasDerivAt L (LSlope b) b :=
  (hasDerivAt_id' b).fun_sub (hasDerivAt_e hb)

theorem hasDerivAt_LSlope (hb : b ∈ Ioo 0 π) : HasDerivAt LSlope (LSecond b) b :=
  (hasDerivAt_eSlope hb).const_sub 1

theorem hasDerivAt_k (hb : b ∈ Ioo 0 π) : HasDerivAt k (kSlope b) b := by
  refine (hasDerivAt_quot (hasDerivAt_e hb).sin (hasDerivAt_sin b)
    (sin_b_pos hb).ne').congr_deriv ?_
  rw [kSlope, k, mul_comm (eSlope b)]

theorem hasDerivAt_kSlope (hb : b ∈ Ioo 0 π) : HasDerivAt kSlope (kSecond b) b := by
  have hn := ((hasDerivAt_eSlope hb).fun_mul (hasDerivAt_e hb).cos).fun_sub
    ((hasDerivAt_k hb).fun_mul (hasDerivAt_cos b))
  refine (hasDerivAt_quot hn (hasDerivAt_sin b) (sin_b_pos hb).ne').congr_deriv ?_
  unfold kSecond kSlope
  ring

end ProfileMatch

namespace ODERootData

open ProfileMatch

variable (R : ODERootData) {a b : ℝ}

def profileEnd : ℝ := π / 2 + R.D

theorem B_0_add_profileEnd : R.B_0 + R.profileEnd = π := by
  unfold B_0 profileEnd
  ring

theorem B_0_lt_one : R.B_0 < 1 := by
  unfold B_0
  linarith only [pi_lt_d2, R.D_bracket.1]

theorem profileEnd_mem : R.profileEnd ∈ Ioo (π / 2) π := by
  exact ⟨lt_add_of_pos_right _ R.D_mem.1, by linarith only [R.B_0_mem.1, R.B_0_add_profileEnd]⟩

theorem profile_angle_bounds :
    0 < R.B_0 ∧ R.B_0 < 1 ∧ 1.4 < π / 2 ∧ π / 2 < R.profileEnd ∧ R.profileEnd < π :=
  ⟨R.B_0_mem.1, R.B_0_lt_one, by linarith only [pi_gt_three], R.profileEnd_mem⟩

theorem profileMatch_subset : Ioc 0 R.profileEnd ⊆ Ioo 0 π :=
  fun _ hb => ⟨hb.1, hb.2.trans_lt R.profileEnd_mem.2⟩

theorem profileEnd_interior : R.profileEnd ∈ Ioo 0 π :=
  ⟨pi_div_two_pos.trans R.profileEnd_mem.1, R.profileEnd_mem.2⟩

theorem sin_profileEnd : sin R.profileEnd = R.D := by
  rw [profileEnd, add_comm, sin_add_pi_div_two, R.cos_D]

theorem profileEnd_match :
    R.B_0 + sin R.B_0 = π / 2 ∧ R.profileEnd - sin R.profileEnd = π / 2 := by
  rw [R.sin_B_0, R.sin_profileEnd, B_0, profileEnd, sub_add_cancel, add_sub_cancel_right]
  exact ⟨rfl, rfl⟩

theorem e_profileEnd : e R.profileEnd = R.B_0 :=
  (e_eq_iff ⟨R.B_0_mem.1.le, R.B_0_mem.2.le.trans (half_le_self pi_pos.le)⟩
    (Ioo_subset_Icc_self R.profileEnd_interior)).mpr
    (R.profileEnd_match.1.trans R.profileEnd_match.2.symm)

theorem e_le_B_0_iff (hb : b ∈ Icc 0 π) : e b ≤ R.B_0 ↔ b ≤ R.profileEnd := by
  rw [← R.e_profileEnd]
  exact strictMonoOn_e.le_iff_le hb (Ioo_subset_Icc_self R.profileEnd_interior)

theorem match_sum_le_pi_iff (hb : b ∈ Icc 0 π) : e b + b ≤ π ↔ b ≤ R.profileEnd := by
  have h : StrictMonoOn (fun x => e x + x) (Icc 0 π) := strictMonoOn_e.add strictMonoOn_id
  simpa only [R.e_profileEnd, R.B_0_add_profileEnd] using
    h.le_iff_le hb (Ioo_subset_Icc_self R.profileEnd_interior)

theorem matched_angle_bounds (hb : 0 < b) (hs : a + b ≤ π) (hm : a + sin a = b - sin b) :
    0 < a ∧ a ≤ R.B_0 ∧ R.B_0 < 1 ∧ b ≤ R.profileEnd := by
  have ha : 0 < a := by
    by_contra! h
    have hsin := (le_abs_self (sin a)).trans abs_sin_le_abs
    rw [abs_of_nonpos h] at hsin
    linarith only [hm, sin_lt hb, hsin]
  have hb' : b ∈ Icc 0 π := ⟨hb.le, by linarith only [hs, ha]⟩
  have he := (e_eq_iff ⟨ha.le, by linarith only [hs, hb]⟩ hb').mpr hm
  have hend := (R.match_sum_le_pi_iff hb').mp (by rwa [he])
  exact ⟨ha, he ▸ (R.e_le_B_0_iff hb').mpr hend, R.B_0_lt_one, hend⟩

theorem profileMatch_unit (hb : b ∈ Icc 0 R.profileEnd) : e b ∈ Icc (0 : ℝ) 1 := by
  have h : b ∈ Icc 0 π := ⟨hb.1, hb.2.trans R.profileEnd_mem.2.le⟩
  exact ⟨(e_spec h).1.1, ((R.e_le_B_0_iff h).mpr hb.2).trans R.B_0_lt_one.le⟩

theorem profileCorner_of_reduced {W : ℝ → ℝ → ℝ} {U u v : ℝ}
    (hr : ∀ x ∈ Ioo 0 π, ∀ r ∈ Icc (-1 : ℝ) 1, W (π - x) (-r) = -W x r)
    (h : ∀ y ∈ Ioc 0 R.profileEnd, ∀ r ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      cornerValue W (e y) y r s ≤ U * cornerDistance (e y) y r s)
    (ha : 0 < a) (hab : a < b) (hb : b < π) (hm : a + sin a = b - sin b)
    (hu : u ∈ Icc (-1 : ℝ) 1) (hv : v ∈ Icc (-1 : ℝ) 1) :
    cornerValue W a b u v ≤ U * cornerDistance a b u v := by
  have hb' : b ∈ Icc 0 π := ⟨(ha.trans hab).le, hb.le⟩
  have he := (e_eq_iff ⟨ha.le, (hab.trans hb).le⟩ hb').mpr hm
  rcases le_total (a + b) π with hs | hs
  · have hend := (R.matched_angle_bounds (ha.trans hab) hs hm).2.2.2
    simpa only [he] using h b ⟨ha.trans hab, hend⟩ u hu v hv
  · obtain ⟨hp, hlt, _, hsum⟩ := reflect_angles ha hab hb hs
    have hend := (R.matched_angle_bounds (hp.trans hlt) hsum ((reflect_iff a b).mpr hm)).2.2.2
    have he' : e (π - a) = π - b := he ▸ e_reflect hb'
    have neg_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : -x ∈ Icc (-1 : ℝ) 1 :=
      ⟨neg_le_neg hx.2, neg_le.mp hx.1⟩
    have hc := h (π - a) ⟨hp.trans hlt, hend⟩ (-v) (neg_mem hv) (-u) (neg_mem hu)
    rwa [he', cornerValue_reflect (hr a ⟨ha, hab.trans hb⟩ u hu)
      (hr b ⟨ha.trans hab, hb⟩ v hv), cornerDistance_reflect] at hc

theorem profileEnd_data :
    L R.profileEnd = 2 * R.D ∧ k R.profileEnd = 1 ∧ eSlope R.profileEnd = 1 ∧
      LSlope R.profileEnd = 0 := by
  have hc : cos R.profileEnd = -cos R.B_0 := by
    rw [show R.profileEnd = π - R.B_0 by linarith only [R.B_0_add_profileEnd], cos_pi_sub]
  have hd := denom_pos R.profileEnd_interior
  rw [R.e_profileEnd] at hd
  rw [L_eq (Ioo_subset_Icc_self R.profileEnd_interior), k, LSlope, eSlope, hc, R.e_profileEnd,
    R.sin_profileEnd, R.sin_B_0, sub_neg_eq_add, div_self R.D_mem.1.ne', div_self hd.ne']
  exact ⟨(two_mul _).symm, rfl, rfl, sub_self _⟩

end ODERootData

end DelaunayDirect
