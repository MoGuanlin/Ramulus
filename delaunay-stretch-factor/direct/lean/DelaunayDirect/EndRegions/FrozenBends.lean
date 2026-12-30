import DelaunayDirect.EndRegions.FrozenPartials
import DelaunayDirect.EndRegions.CenteredGain

noncomputable section
namespace DelaunayDirect.EndRegions
open DirectModel Real Set PriceChecks Topology

variable {M : MatchingRootBounds} {P : ProfileBounds M} {φ z s t x : ℝ}

structure InBendBox (φ z s : ℝ) : Prop where
  hs : s ∈ Icc 0.52 bCap
  hu : φ - s ∈ Icc 1 1.31
  hz : z ∈ Icc (-1) (-0.975)

lemma IsDelayedWinner.bendBox (h : IsDelayedWinner P φ z t s) (cert : EndRegionBounds M P) :
    InBendBox φ z s := by
  obtain ⟨hs, hz, hu, _⟩ := h.bounds cert
  exact ⟨⟨by linarith [hs.1], h.hs.2⟩, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    ⟨h.hz.1.le, hz.le⟩⟩

namespace InBendBox
variable (h : InBendBox φ z s)
include h

lemma s_mem : s ∈ Ioc 0 bCap := ⟨by linarith [h.hs.1], h.hs.2⟩

lemma s_range : s ∈ Icc 0.52 0.90 :=
  ⟨h.hs.1, h.hs.2.trans (by unfold bCap; norm_num)⟩

lemma z_mem : z ∈ Icc (-1) 1 := ⟨h.hz.1, h.hz.2.trans (by norm_num)⟩

lemma phi_mem : φ ∈ Ioo 0 π :=
  ⟨by linarith [h.s_mem.1, h.hu.1], by linarith [h.s_range.2, h.hu.2, pi_gt_three]⟩

theorem j_bounds : j z s ∈ Ioo 0 0.08 := by
  have hs := h.s_range.2
  have hd := (le_abs_self _).trans (abs_sin_sub_sin_le 0.90 s)
  rw [abs_of_nonneg (sub_nonneg.mpr hs)] at hd
  have he : s + z * sin s < 0.08 + sin 0.08 := calc
    _ ≤ 0.90 - 0.975 * sin 0.90 := by
      linarith only [hs, hd, mul_le_mul_of_nonneg_right h.hz.2 (sin_pos_on_cap h.s_mem).le]
    _ < _ := by linarith only [sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.90),
      sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.08)]
  exact ⟨(j_mem h.z_mem h.s_mem).1, (e_strictMono he).trans_eq (e_of_add_sin _)⟩

theorem projected (P : ProfileBounds M) :
    T M < r φ z s ∧ r φ z s < 1.39 ∧ 1.39 < P.R_zero := by
  unfold r
  exact ⟨by linarith [M.hr0_bounds, h.hu.1, h.j_bounds.1],
    by linarith [h.hu.2, h.j_bounds.2], by linarith [P.hR_bounds]⟩

lemma core (P : ProfileBounds M) : InFrozenCore P φ z s := by
  obtain ⟨ht, hr, hR⟩ := h.projected P
  exact ⟨h.s_mem, ⟨h.j_bounds.1, h.j_bounds.2.trans (by unfold bCap; norm_num)⟩,
    ⟨ht, hr.trans hR⟩⟩

end InBendBox

lemma PriceChecks.ReadsExt.regular {R : ℕ → ProfileRowData}
    (read : ReadsExt R P) (hx : x ∈ Ioo (T M) P.R_zero) :
    ∃ ζ, Reads R M.a0 M.C_circ x ⟨P.V_ext x, deriv P.V_ext x, deriv (deriv P.V_ext) x, ζ⟩ := by
  have hn : domExt M.a0 ∈ 𝓝 x := Icc_mem_nhds hx.1 (hx.2.trans (R_lt_ext P))
  have hc : M.C_circ ∈ boxI :=
    ⟨le_trans (by unfold C_lo15; norm_num) M.hC_lo.le,
      M.hC_hi.le.trans (by unfold C_hi15; norm_num)⟩
  have hb : 1 < M.C_circ * sin x := lt_trans (by norm_num : (1 : ℝ) < 1.1)
    (profile_b_lower M.ha0_root hc ⟨hx.1.le, (hx.2.trans (R_lt_ext P)).le.trans (by norm_num)⟩)
  rw [(regularODE_second P.hV_ext_reg hn hb).deriv]
  exact read x (mem_of_mem_nhds hn)

def frozenBend (P : ProfileBounds M) (φ z s t : ℝ) :=
  let n := 1 - z * cos t
  2 * M.C_circ * sin t * sin (φ - t) - sin t ^ 2 * (w P φ z s - z * wz P φ z s) -
    2 * sin t * cos t * wφ P φ z s + sin t ^ 2 * wφφ P φ z s -
    2 * sin t * n * wφz P φ z s + n ^ 2 * wzz P φ z s

theorem InBendBox.bends_of_reads {R : ℕ → ProfileRowData}
    (h : InBendBox φ z s) (ht : t ∈ Icc 0 s) (read : ReadsExt R P)
    (test : Bends R M.a0 M.C_circ) :
    0 < w P φ z s - (1 + z) * wz P φ z s ∧ 0 < frozenBend P φ z s t := by
  have hs := h.s_mem.1
  have hy : t / s ∈ Icc 0 1 := ⟨div_nonneg ht.1 hs.le, (div_le_one hs).mpr ht.2⟩
  have hr := (h.core P).hr
  obtain ⟨_, hx⟩ := read.regular hr
  have signs := test s h.s_range (φ - s) h.hu z h.hz (t / s) hy _ hx
  have he : φ - s + s * (1 - t / s) = φ - t := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hs.ne']
    ring
  dsimp only at signs
  rw [he, mul_div_cancel₀ _ hs.ne'] at signs
  have hm := Ioo_subset_Icc_self hr
  have hw : w P φ z s = sin (j z s) * G P (r φ z s) / sin s := div_mul_eq_mul_div _ _ _
  rw [sub_pos]
  simp only [frozenBend, hw, wφ, wz, wφφ, wφz, wzz, m, massWith,
    Gslope_regular P hm, G, G_of, B_regular P hm]
  exact signs

theorem EndRegionBounds.bends (cert : EndRegionBounds M P)
    (h : InBendBox φ z s) (ht : t ∈ Icc 0 s) :
    0 < w P φ z s - (1 + z) * wz P φ z s ∧ 0 < frozenBend P φ z s t := by
  obtain ⟨_, read, _, _, test⟩ := cert.price_checks
  exact h.bends_of_reads ht read test

theorem EndRegionBounds.wzz_pos (cert : EndRegionBounds M P) (h : InBendBox φ z s) :
    0 < deriv (deriv (fun y => w P φ y s)) z := by
  rw [(h.core P).hessian.2.2.2.deriv]
  have hb := (cert.bends h (left_mem_Icc.mpr h.s_mem.1.le)).2
  simp only [frozenBend, sin_zero, cos_zero, zero_pow (by decide : 2 ≠ 0),
    zero_mul, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hb
  exact pos_of_mul_pos_right hb (sq_nonneg _)

end DelaunayDirect.EndRegions
