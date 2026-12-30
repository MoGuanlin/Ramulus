module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.IntrinsicTravel
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Real Set
open scoped EuclideanGeometry

variable {b : ℕ} {y σ t k z : ℝ}

theorem step_length_mem (hb : 32 ≤ b) (hσ : σ ∈ Icc (M b - 1) (2 * M b + 1))
    {L : ℝ} (hL : |L - exp σ| ≤ 1) : L ∈ Icc (R b) (R b ^ 5) := by
  have hm : 8 ≤ M b := by
    rw [M, ε_eq_inv_pow, inv_inv, ← pow_mul]
    exact (show (8 : ℝ) = 2 ^ 3 by norm_num).trans_le
      (pow_le_pow_right₀ one_le_two (show 3 ≤ b * 10 by omega))
  have hm₀ : 0 ≤ M b := by linarith only [hm]
  have h₂ : 2 / 3 ≤ log 2 := by linarith only [log_two_gt_d9]
  have h₃ : log 2 ≤ 3 / 4 := by linarith only [log_two_lt_d9]
  have hlo : M b * log 2 ≤ σ - log 2 := by
    linarith only [hσ.1, hm, h₃, mul_le_mul_of_nonneg_left h₃ hm₀]
  have hhi : σ + log 2 ≤ 5 * M b * log 2 := by
    linarith only [hσ.2, hm, h₃, mul_le_mul_of_nonneg_left h₂ hm₀]
  have hmid : σ - log 2 ≤ σ + log 2 := by linarith only [h₂]
  have hl := (mem_σRange_iff.mp (show σ - log 2 ∈ σRange b from ⟨hlo, hmid.trans hhi⟩)).1
  have hu := (mem_σRange_iff.mp (show σ + log 2 ∈ σRange b from ⟨hlo.trans hmid, hhi⟩)).2
  rw [exp_sub, exp_log zero_lt_two] at hl
  rw [exp_add, exp_log zero_lt_two] at hu
  obtain ⟨hl', hu'⟩ := abs_le.mp hL
  constructor <;> linarith only [hl, hu, hl', hu', large_R hb]

namespace CoreFace

variable (F : CoreFace b)

theorem abs_outgoing_sub_le_one : |outgoing F.L F.t - F.L| ≤ 1 := by
  have h := abs_dist_sub_le F.fresh F.old 0
  rwa [F.dist_fresh, F.dist_old, dist_comm F.fresh F.old, F.exposed_edge.1] at h

theorem dist_eq_firstTravel {w : ℝ} (hσ : exp σ = F.L)
    (hw : outgoing F.L F.t * w = exp σ * z + y) :
    dist (z • F.old) (w • F.fresh) = firstTravel y σ F.t z := by
  rw [old, fresh, smul_smul, smul_smul, mul_comm w, hw, mul_comm z, ← hσ,
    dist_comm, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [FanCap.ray, Real.dist_eq, δ, firstTravel, stepSize, exp_neg, ← hσ, mul_pow]

end CoreFace

structure ForwardStep (b : ℕ) (y σ t k z : ℝ) : Prop where
  hb : 32 ≤ b
  hσ : σ ∈ Icc (M b - 1) (2 * M b + 1)
  ht : t ∈ Icc (s b / 4) (1 - s b / 4)
  hk : k ∈ Icc (-1) 1
  hz : z ∈ Icc 0 1
  hlabel : |exp σ * k + 1| ≤ exp σ * Aplus σ t
  hradius : exp σ * z + y ∈ Ioo 0 (exp σ * Aplus σ t)

namespace ForwardStep

variable (S : ForwardStep b y σ t k z)
include S

theorem length_mem : exp σ ∈ Icc (R b) (R b ^ 5) :=
  step_length_mem S.hb S.hσ (by simp)

theorem angle_mem : t ∈ Icc (s b / 8) (1 - s b / 8) := by
  constructor <;> linarith only [S.ht.1, S.ht.2, s_pos b]

theorem initial_mem : (σ, t, k, z) ∈ valueBox b := by
  refine ⟨mem_σRange_iff.mpr S.length_mem, ?_, S.hk, S.hz⟩
  constructor <;> linarith only [S.ht.1, S.ht.2, s_pos b]

theorem stepSize_mem : stepSize σ ∈ Ioc 0 (1 / 10) := by
  refine ⟨exp_pos _, ?_⟩
  rw [stepSize, exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [S.length_mem.1, large_R S.hb])

def face : CoreFace b := ⟨exp σ, t, S.hb, S.length_mem.1, S.angle_mem⟩

theorem outgoing_eq : CoreFace.outgoing (exp σ) t = exp σ * Aplus σ t :=
  S.face.outgoing_eq_Aplus rfl

theorem outgoing_mem : exp σ * Aplus σ t ∈ Icc (R b) (R b ^ 5) := by
  rw [← S.outgoing_eq]
  exact step_length_mem S.hb S.hσ S.face.abs_outgoing_sub_le_one

theorem Aplus_pos : 0 < Aplus σ t :=
  pos_of_mul_pos_right ((R_pos b).trans_le S.outgoing_mem.1) (exp_pos σ).le

theorem exp_Φ : exp (Φ y σ t k z).1 = exp σ * Aplus σ t := by
  change exp (σ + log (Aplus σ t)) = _
  rw [exp_add, exp_log S.Aplus_pos]

theorem tPlus_spec : tPlus σ t ∈ Icc 0 1 ∧ φ (tPlus σ t) = φ t + d (exp σ)⁻¹ t := by
  obtain ⟨hp, hd, _, hu⟩ := S.face.angle_bounds
  rw [tPlus, stepSize, exp_neg]
  exact tInv_spec ⟨(add_pos hp hd).le, hu.le⟩

private theorem rescale (x u : ℝ) :
    exp (Φ y σ t k z).1 * ((x + u * stepSize σ) / Aplus σ t) = exp σ * x + u := by
  rw [S.exp_Φ, stepSize, exp_neg]
  have := S.Aplus_pos
  field_simp

theorem label_eq :
    exp (Φ y σ t k z).1 * (Φ y σ t k z).2.2.1 = exp σ * k + 1 := by
  simpa only [Φ, one_mul] using S.rescale k 1

theorem radius_eq :
    exp (Φ y σ t k z).1 * (Φ y σ t k z).2.2.2 = exp σ * z + y :=
  S.rescale z y

theorem label_mem : (Φ y σ t k z).2.2.1 ∈ Icc (-1) 1 := by
  have h := S.hlabel
  rw [← S.label_eq, ← S.exp_Φ, abs_mul, abs_of_pos (exp_pos _)] at h
  exact abs_le.mp ((mul_le_iff_le_one_right (exp_pos _)).mp h)

theorem fraction_mem : (Φ y σ t k z).2.2.2 ∈ Ioo 0 1 := by
  have h := S.hradius
  rw [← S.radius_eq, ← S.exp_Φ] at h
  exact ⟨pos_of_mul_pos_right h.1 (exp_pos _).le, (mul_lt_iff_lt_one_right (exp_pos _)).mp h.2⟩

theorem Φ_mem : Φ y σ t k z ∈ valueBox b := by
  refine ⟨mem_σRange_iff.mpr ?_, S.tPlus_spec.1, S.label_mem, Ioo_subset_Icc_self S.fraction_mem⟩
  rw [S.exp_Φ]
  exact S.outgoing_mem

theorem transit_eq {n : ℕ} {C : Core b n} {i : Fin n} {u v : unitInterval}
    (hm : C.move i = true) (hf : C.face i = S.face)
    (hu : (u : ℝ) = z) (hv : (v : ℝ) = (Φ y σ t k z).2.2.2) :
    C.transit i u v = firstTravel y σ t z := by
  simp only [Core.transit, Core.fromHeld, hm, ↓reduceIte, hf, hu, hv]
  apply S.face.dist_eq_firstTravel rfl
  change CoreFace.outgoing (exp σ) t * _ = _
  rw [S.outgoing_eq, ← S.exp_Φ, S.radius_eq]

theorem travel_le : firstTravel y σ t z ≤ travelBound y σ t z :=
  firstTravel_le (S.stepSize_mem.2.trans (by norm_num)) S.hz

end ForwardStep

end DelaunayDirect.WeakPrice.UnitPolygon
