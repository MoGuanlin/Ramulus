module

public import DelaunayDirect.NumericInterface.UpperProfilePolynomial
import DelaunayDirect.NumericInterface.UpperWallCapTaylorGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Monotone.Union
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Real Set

structure UpperProfilePhasesAndKnotsCert (R : ODERootData) : Prop where
  j_lt : R.j R.p < 0.037
  value_gt : 1 < R.f R.p - R.rho R.p * R.U_star * sin R.p

namespace ODERootData

variable (R : ODERootData)

private theorem profileTrig_q :
    R.U_star * cos R.q ∈ Icc 1.4682 1.4685 ∧
    R.U_star * sin (-R.q) ∈ Icc 0.6188 0.6192 := by
  have hq : -R.q ∈ Icc 0.39898 0.399 := by
    have hb := R.box
    simp only [ODE.InRootBox, abs_le] at hb
    unfold q ODE.q
    constructor <;> linarith
  have hs₀ : 0.38838 ≤ sin (-R.q) := by
    refine le_trans ?_ (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [two_le_pi]) (by linarith [two_le_pi, hq.2]) hq.1)
    linarith only [sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.39898)]
  have hs₁ : sin (-R.q) ≤ 0.3885 := by
    refine le_trans (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [two_le_pi, hq.1]) (by linarith [two_le_pi]) hq.2) ?_
    linarith only [sin_lt_sub_cube_add_pow_five (by norm_num : (0 : ℝ) < 0.399)]
  have hc := sin_sq_add_cos_sq (-R.q)
  rw [cos_neg] at hc
  have hc₀ : 0.9214 ≤ cos R.q := by
    rw [← sq_le_sq₀ (by norm_num) (R.phase_cos_pos R.q_mem).le]
    linarith only [hc, pow_le_pow_left₀ (by linarith only [hs₀]) hs₁ 2]
  have hc₁ : cos R.q ≤ 0.9215 := by
    rw [← sq_le_sq₀ (R.phase_cos_pos R.q_mem).le (by norm_num)]
    linarith only [hc, pow_le_pow_left₀ (by norm_num) hs₀ 2]
  have hu₀ := R.price_bracket.1.le
  have hu₁ := R.price_bracket.2.le
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact le_trans (by norm_num) (mul_le_mul hu₀ hc₀ (by norm_num) R.price_pos.le)
  · exact le_trans (mul_le_mul hu₁ hc₁ (R.phase_cos_pos R.q_mem).le (by norm_num)) (by norm_num)
  · exact le_trans (by norm_num) (mul_le_mul hu₀ hs₀ (by norm_num) R.price_pos.le)
  · exact le_trans (mul_le_mul hu₁ hs₁ (by linarith only [hs₀]) (by norm_num)) (by norm_num)

private theorem profileTan_p : tan (-R.p) < 0.293 := by
  have hp : -R.p ≤ 0.284 := by linarith only [abs_le.mp R.box.2.2.1]
  have hs := sin_le_sin_of_le_of_le_pi_div_two (by linarith [R.phase_order.2.2.2, two_le_pi])
    (by linarith [two_le_pi]) hp
  rw [tan_eq_sin_div_cos, div_lt_iff₀ (by rw [cos_neg]; exact R.phase_cos_pos R.p_mem)]
  linarith only [hs, sin_lt_sub_cube_add_pow_five (by norm_num : (0 : ℝ) < 0.284),
    one_sub_sq_div_two_le_cos (x := -R.p),
    pow_le_pow_left₀ (neg_nonneg.mpr R.phase_order.2.2.2.le) hp 2]

theorem profileValue_p_sub_one :
    R.f R.p - R.rho R.p * R.U_star * sin R.p - 1 =
      R.t_star / R.s * (R.g R.q - R.gSlope R.q * tan (-R.p)) := by
  calc
    _ = R.j R.p + R.jSlope R.p * tan (-R.p) := by
      rw [j, jSlope, rho, tan_neg, tan_eq_sin_div_cos]
      field_simp [R.price_pos.ne', (R.phase_cos_pos R.p_mem).ne']
      ring
    _ = _ := by rw [R.j_p_eq_span, R.jSlope_p_eq_span, R.spanRatio_star]; ring

end ODERootData

namespace UpperTraceCert

open ODERootData

variable {R : ODERootData} (T : UpperTraceCert R)
include T

private theorem profileG_q : R.g R.q ∈ Icc 0.813 0.818 ∧ R.gSlope R.q < 2.77 := by
  obtain ⟨⟨ha₀, ha₁⟩, ⟨hb₀, hb₁⟩⟩ := R.profileTrig_q
  obtain ⟨hy₀, hy₁⟩ := Ioo_subset_Icc_self T.sigma_q
  have hy := (R.state _ R.q_mem).1
  have hc := ODE.c_pos (R.abs_sigma_lt R.q_mem)
  have hc₀ : 0.7722 ≤ ODE.c (R.sigma R.q) := by
    rw [← sq_le_sq₀ (by norm_num) hc.le, ODE.c_sq (R.abs_sigma_lt R.q_mem)]
    linarith only [pow_le_pow_left₀ hy.le hy₁ 2]
  have hc₁ : ODE.c (R.sigma R.q) ≤ 0.7724 := by
    rw [← sq_le_sq₀ hc.le (by norm_num), ODE.c_sq (R.abs_sigma_lt R.q_mem)]
    linarith only [pow_le_pow_left₀ (by norm_num) hy₀ 2]
  have he : R.slope R.q = (R.U_star * cos R.q - R.sigma R.q -
      R.U_star * sin (-R.q) * R.sigma R.q * ODE.c (R.sigma R.q) ^ 2) /
        ODE.c (R.sigma R.q) ^ 3 := by
    rw [ODERootData.slope, ODE.slope, ODE.Fx, ODE.c_sq (R.abs_sigma_lt R.q_mem), sin_neg]
    ring
  have hfp : R.slope R.q ∈ Icc 1.298 1.301 := by
    rw [he, mem_Icc, le_div_iff₀ (pow_pos hc 3), div_le_iff₀ (pow_pos hc 3)]
    constructor
    · calc
        _ ≤ (1.298 : ℝ) * 0.7724 ^ 3 := by gcongr
        _ ≤ 1.4682 - 0.6353 - 0.6192 * 0.6353 * 0.7724 ^ 2 := by norm_num
        _ ≤ _ := by gcongr
    · calc
        _ ≤ (1.4685 : ℝ) - 0.6352 - 0.6188 * 0.6352 * 0.7722 ^ 2 := by gcongr
        _ ≤ 1.301 * 0.7722 ^ 3 := by norm_num
        _ ≤ _ := by gcongr
  have hg : R.g R.q = 1 + (1 - R.U_star * cos R.q * R.sigma R.q) / ODE.c (R.sigma R.q) -
      R.U_star * sin (-R.q) * (1 + ODE.c (R.sigma R.q)) + R.sigma R.q * R.slope R.q := by
    rw [g, f, ODE.f, ODE.F, ODERootData.slope, ODE.slope, sin_neg]
    ring
  have ha : 0 ≤ R.U_star * cos R.q := by linarith only [ha₀]
  have hb : 0 ≤ R.U_star * sin (-R.q) := by linarith only [hb₀]
  have hu : 0 ≤ 1 - R.U_star * cos R.q * R.sigma R.q :=
    sub_nonneg.mpr ((mul_le_mul ha₁ hy₁ hy.le (by norm_num)).trans (by norm_num))
  obtain ⟨hf₀, hf₁⟩ := hfp
  refine ⟨?_, by rw [gSlope]; linarith only [hf₁, ha₁]⟩
  rw [hg]
  constructor
  · calc
      _ ≤ (1 : ℝ) + (1 - 1.4685 * 0.6353) / 0.7724 - 0.6192 * (1 + 0.7724) +
          0.6352 * 1.298 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (1 : ℝ) + (1 - 1.4682 * 0.6352) / 0.7722 - 0.6188 * (1 + 0.7722) +
          0.6353 * 1.301 := by gcongr
      _ ≤ _ := by norm_num

theorem upperProfilePhasesAndKnotsCert : UpperProfilePhasesAndKnotsCert R := by
  obtain ⟨⟨hg₀, hg₁⟩, hgp⟩ := T.profileG_q
  have hs := R.control_order.1.trans R.control_order.2.1
  constructor
  · rw [R.j_p_eq_span, R.spanRatio_star, div_mul_eq_mul_div, div_lt_iff₀ hs]
    have ht : R.t_star ≤ 0.0294 := by linarith only [abs_le.mp R.box.2.2.2.2]
    linarith only [mul_le_mul ht hg₁ T.g_q_pos.le (by norm_num), abs_le.mp R.box.2.2.2.1]
  · rw [← sub_pos, R.profileValue_p_sub_one]
    apply mul_pos (div_pos R.control_order.1 hs)
    linarith only [hg₀, hgp, mul_lt_mul_of_pos_left R.profileTan_p (T.gSlope_pos R.q_mem)]

end UpperTraceCert

namespace ODERootData

variable (R : ODERootData) {i : Fin 129}

def profilePhase (i : Fin 129) : ℝ :=
  if i ≤ 64 then -R.D + (R.p + R.D) * i.val / 64
  else R.p + (R.D - R.p) * ((i.val : ℝ) - 64) / 64

theorem profilePhase_trace (hi : i ≤ 64) :
    R.profilePhase i = -R.D + (R.p + R.D) * i.val / 64 := ite_eq_left hi

theorem profilePhase_added (hi : 64 ≤ i) :
    R.profilePhase i = R.p + (R.D - R.p) * ((i.val : ℝ) - 64) / 64 := by
  rcases hi.eq_or_lt with rfl | h
  · rw [R.profilePhase_trace le_rfl]
    norm_num
  · exact ite_eq_right h.not_ge

theorem profilePhase_zero : R.profilePhase 0 = -R.D := by
  simp [R.profilePhase_trace (Fin.zero_le _)]

theorem profilePhase_p : R.profilePhase 64 = R.p := by
  norm_num [R.profilePhase_added le_rfl]

theorem profilePhase_last : R.profilePhase (Fin.last 128) = R.D := by
  rw [R.profilePhase_added (Fin.le_last _)]
  norm_num

theorem strictMono_profilePhase : StrictMono R.profilePhase := by
  apply StrictMonoOn.Iic_union_Ici (a := (64 : Fin 129))
  · intro i hi j hj hij
    rw [R.profilePhase_trace hi, R.profilePhase_trace hj]
    have h : 0 < R.p + R.D := by linarith only [R.phase_order.1, R.phase_order.2.1]
    gcongr
    exact Fin.lt_def.mp hij
  · intro i hi j hj hij
    rw [R.profilePhase_added hi, R.profilePhase_added hj]
    have h := sub_pos.mpr R.p_lt_D
    gcongr
    exact Fin.lt_def.mp hij

theorem profilePhase_mem (i : Fin 129) : R.profilePhase i ∈ Icc (-R.D) R.D := by
  rw [← R.profilePhase_zero, ← R.profilePhase_last]
  exact ⟨R.strictMono_profilePhase.monotone (Fin.zero_le _),
    R.strictMono_profilePhase.monotone (Fin.le_last _)⟩

theorem profilePhase_mem_trace (hi : i ≤ 64) : R.profilePhase i ∈ Icc (-R.D) R.p :=
  ⟨(R.profilePhase_mem i).1, (R.strictMono_profilePhase.monotone hi).trans_eq R.profilePhase_p⟩

theorem profilePhase_mem_added (hi : 64 < i) (hl : i < Fin.last 128) :
    R.profilePhase i ∈ Ioo R.p R.D := by
  rw [← R.profilePhase_p, ← R.profilePhase_last]
  exact ⟨R.strictMono_profilePhase hi, R.strictMono_profilePhase hl⟩

def profilePhaseG (i : Fin 129) : ℝ :=
  if i ≤ 64 then R.g (R.profilePhase i)
  else if i = Fin.last 128 then 2 + 2 * R.profileH
  else 2 + 2 * R.U_star * sin (R.profilePhase i) + 0.037

theorem profilePhaseG_trace (hi : i ≤ 64) :
    R.profilePhaseG i = R.combinedG (R.profilePhase i) := by
  rw [profilePhaseG, ite_eq_left hi, R.combinedG_eq_g (R.profilePhase_mem_trace hi)]

theorem profilePhaseG_last : R.profilePhaseG (Fin.last 128) = 2 + 2 * R.profileH := by
  rw [profilePhaseG, ite_eq_right (by decide), ite_eq_left rfl]

theorem profilePhaseG_added (hi : 64 < i) (hl : i < Fin.last 128) :
    R.profilePhaseG i = 2 + 2 * R.U_star * sin (R.profilePhase i) + 0.037 := by
  rw [profilePhaseG, ite_eq_right hi.not_ge, ite_eq_right hl.ne]

end ODERootData

namespace UpperTraceCert

variable {R : ODERootData} (T : UpperTraceCert R) (S : UpperSectorSpanCert)
  (H : UpperSectorTraceCert R)
include T S H

theorem combinedG_lt_profileBound {z : ℝ} (hz : z ∈ Icc R.p R.D) :
    R.combinedG z < 2 + 2 * R.U_star * sin z + 0.037 := by
  rw [S.combinedG_added H T hz]
  have h := (S.strictAntiOn_addedJ H T).antitoneOn (left_mem_Icc.mpr R.p_lt_D.le) hz hz.1
  rw [S.addedJ_p H T] at h
  exact add_lt_add_right (h.trans_lt T.upperProfilePhasesAndKnotsCert.j_lt) _

theorem combinedG_zero_lt : R.combinedG 0 < 2.037 := by
  have h := T.combinedG_lt_profileBound S H ⟨R.phase_order.2.2.2.le, R.D_mem.1.le⟩
  rw [sin_zero, mul_zero] at h
  linarith only [h]

theorem combinedG_le_profilePhaseG (i : Fin 129) :
    R.combinedG (R.profilePhase i) ≤ R.profilePhaseG i := by
  rcases le_or_gt i 64 with hi | hi
  · exact (R.profilePhaseG_trace hi).ge
  rcases (Fin.le_last i).eq_or_lt with rfl | hl
  · rw [R.profilePhase_last, R.profilePhaseG_last, S.combinedG_D H T]
  rw [R.profilePhaseG_added hi hl]
  exact (T.combinedG_lt_profileBound S H (Ioo_subset_Icc_self (R.profilePhase_mem_added hi hl))).le

end UpperTraceCert

namespace ProfileGrid

def knotPhaseIndex (j : Fin 65) : Fin 129 := ⟨2 * (j.val - 32), by omega⟩

theorem knotPhaseIndex_le (j : Fin 65) : knotPhaseIndex j ≤ 64 := by
  change 2 * (j.val - 32) ≤ 64
  omega

theorem strictMonoOn_knotPhaseIndex : StrictMonoOn knotPhaseIndex (Ici 32) := by
  intro i hi j _ hij
  change 32 ≤ i.val at hi
  change 2 * (i.val - 32) < 2 * (j.val - 32)
  omega

end ProfileGrid

open ProfileGrid

namespace ODERootData

variable (R : ODERootData) {j : Fin 65}

def profileKnotPhase (j : Fin 65) : ℝ := R.profilePhase (knotPhaseIndex j)

theorem profileKnotPhase_mem (j : Fin 65) : R.profileKnotPhase j ∈ Icc (-R.D) R.p :=
  R.profilePhase_mem_trace (knotPhaseIndex_le j)

theorem profileKnotPhase_d : R.profileKnotPhase 32 = -R.D := R.profilePhase_zero

theorem profileKnotPhase_last : R.profileKnotPhase (Fin.last 64) = R.p := R.profilePhase_p

def profileKnot (j : Fin 65) : ℝ :=
  if j ≤ 32 then R.profileD * j.val / 32 else R.rho (R.profileKnotPhase j)

def profileKnotValue (j : Fin 65) : ℝ :=
  if j ≤ 32 then R.profilePoly (R.profileKnot j)
  else R.f (R.profileKnotPhase j) - R.profileKnot j * R.U_star * sin (R.profileKnotPhase j)

theorem profileKnot_poly (hj : j ≤ 32) :
    R.profileKnot j = R.profileD * j.val / 32 := ite_eq_left hj

theorem profileKnotValue_poly (hj : j ≤ 32) :
    R.profileKnotValue j = R.profilePoly (R.profileKnot j) := ite_eq_left hj

theorem profileKnot_zero : R.profileKnot 0 = 0 := by
  simp [R.profileKnot_poly (Fin.zero_le _)]

theorem profileKnot_d : R.profileKnot 32 = R.profileD := by
  norm_num [R.profileKnot_poly le_rfl]

theorem profileKnotValue_d : R.profileKnotValue 32 = R.profileLine R.profileD := by
  rw [R.profileKnotValue_poly le_rfl, R.profileKnot_d, R.profilePoly_d]

theorem profileKnot_trace (hj : 32 ≤ j) : R.profileKnot j = R.rho (R.profileKnotPhase j) := by
  rcases hj.eq_or_lt with rfl | h
  · rw [R.profileKnot_d, R.profileKnotPhase_d, R.profileD_eq_combinedRho,
      R.combinedRho_eq_rho (left_mem_Icc.mpr R.p_mem.1)]
  · exact ite_eq_right h.not_ge

theorem profileKnotValue_trace (hj : 32 ≤ j) :
    R.profileKnotValue j =
      R.f (R.profileKnotPhase j) - R.profileKnot j * R.U_star * sin (R.profileKnotPhase j) := by
  rcases hj.eq_or_lt with rfl | h
  · rw [R.profileKnotValue_d, R.profileLine_eq_initial, R.profileKnot_d,
      R.combinedF_eq_f (left_mem_Icc.mpr R.p_mem.1), R.profileKnotPhase_d]
  · exact ite_eq_right h.not_ge

theorem profileKnot_last : R.profileKnot (Fin.last 64) = R.rho R.p := by
  rw [R.profileKnot_trace (Fin.le_last _), R.profileKnotPhase_last]

def profileKnotCell (j : Fin 64) : Set ℝ := Icc (R.profileKnot j.castSucc) (R.profileKnot j.succ)

theorem strictMonoOn_profileKnot_poly : StrictMonoOn R.profileKnot (Iic 32) := by
  intro i hi j hj hij
  rw [R.profileKnot_poly hi, R.profileKnot_poly hj]
  have h := R.profileD_pos
  gcongr
  exact Fin.lt_def.mp hij

theorem profileKnot_cover_poly :
    (⋃ i : Fin 32, R.profileKnotCell (i.castAdd 32)) = Icc 0 R.profileD := by
  have hm : Monotone (R.profileKnot ∘ Fin.castAdd 32 : Fin 33 → ℝ) := by
    intro i j hij
    exact R.strictMonoOn_profileKnot_poly.monotoneOn (Fin.le_last i) (Fin.le_last j) hij
  rw [← R.profileKnot_zero, ← R.profileKnot_d]
  exact ODE.TaylorGrid.iUnion_cell hm

end ODERootData

namespace UpperTraceCert

variable {R : ODERootData} (T : UpperTraceCert R)
include T

theorem strictMono_profileKnot : StrictMono R.profileKnot := by
  apply R.strictMonoOn_profileKnot_poly.Iic_union_Ici
  intro i hi j hj hij
  rw [R.profileKnot_trace hi, R.profileKnot_trace hj]
  exact T.strictMonoOn_rho (R.profileKnotPhase_mem i) (R.profileKnotPhase_mem j)
    (R.strictMono_profilePhase (strictMonoOn_knotPhaseIndex hi hj hij))

theorem profileKnot_le_d_iff (j : Fin 65) : R.profileKnot j ≤ R.profileD ↔ j ≤ 32 := by
  rw [← R.profileKnot_d, T.strictMono_profileKnot.le_iff_le]

theorem profileKnot_cover :
    (⋃ i : Fin 64, R.profileKnotCell i) = Icc 0 (R.rho R.p) := by
  rw [← R.profileKnot_zero, ← R.profileKnot_last]
  exact ODE.TaylorGrid.iUnion_cell T.strictMono_profileKnot.monotone

end UpperTraceCert

end DelaunayDirect
