import DelaunayDirect.EndRegions.FrozenPartials
import DelaunayDirect.EndRegions.ImmediateSlopes

noncomputable section
namespace DelaunayDirect.EndRegions
open DirectModel Real Set

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ z s t : ℝ}

def frozenSupport (s u v α : ℝ) :=
  let φ := (u + v) / 2
  let t := (v - u) / 2
  let z := (α - φ) / sin t
  P_pi2 + u - α - M.C_circ * sin u + 2 * sin t * w P φ z s

lemma frozenSupport_eval (φ z s : ℝ) (ht : t ∈ Ioc 0 bCap) :
    frozenSupport P s (φ - t) (φ + t) (φ + z * sin t) =
      convertReward M φ z t (w P φ z s) := by
  simp only [frozenSupport, show (φ - t + (φ + t)) / 2 = φ by ring,
    show (φ + t - (φ - t)) / 2 = t by ring, add_sub_cancel_left,
    mul_div_cancel_right₀ _ (sin_pos_on_cap ht).ne', convertReward]
  ring

theorem frozenSupport_le_K₀ (hs : s ≤ bCap) (hφ : φ ∈ Icc 0 π) (hz : z ∈ Icc (-1) 1)
    (ht : t ∈ Ioc 0 s) :
    frozenSupport P s (φ - t) (φ + t) (φ + z * sin t) ≤ K₀ P φ z t := by
  have ht' : t ∈ Ioc 0 bCap := ⟨ht.1, ht.2.trans hs⟩
  rw [frozenSupport_eval P φ z s ht']
  exact convertReward_mono M φ z ht' ((le_max_left _ _).trans (b₁_le_W P hφ hz ht' ⟨ht.2, hs⟩))

def frozenU (φ z s t : ℝ) :=
  1 - M.C_circ * cos (φ - t) - (w P φ z s - z * wz P φ z s) * cos t +
    wφ P φ z s * sin t - wz P φ z s

def frozenV (φ z s t : ℝ) :=
  (w P φ z s - z * wz P φ z s) * cos t + wφ P φ z s * sin t - wz P φ z s

namespace InFrozenCore
variable {P}

theorem frozenSupport_deriv (h : InFrozenCore P φ z s) (ht : t ∈ Ioc 0 bCap) :
    HasFaceDerivAt (frozenSupport P s) (φ - t) (φ + t) (φ + z * sin t)
      (frozenU P φ z s t) (frozenV P φ z s t) (2 * wz P φ z s - 1) := by
  intro U V A q du dv dα hu hv hα hU hV hA
  let X y := (U y + V y) / 2
  let θ y := (V y - U y) / 2
  let Z y := (A y - X y) / sin (θ y)
  have hp := sin_pos_on_cap ht
  have hx : X q = φ := by simp only [X, hu, hv]; ring
  have hθ : θ q = t := by simp only [θ, hu, hv]; ring
  have hz : Z q = z := by
    simp only [Z, hα, hx, hθ, add_sub_cancel_left, mul_div_cancel_right₀ _ hp.ne']
  have dx : HasDerivAt X ((du + dv) / 2) q := (hU.fun_add hV).div_const 2
  have dθ : HasDerivAt θ ((dv - du) / 2) q := (hV.fun_sub hU).div_const 2
  have dz : HasDerivAt Z ((dα - (du + dv) / 2 - z * cos t * ((dv - du) / 2)) / sin t) q := by
    refine ((hA.fun_sub dx).fun_div dθ.sin (by rw [hθ]; exact hp.ne')).congr_deriv ?_
    rw [hx, hθ, hα]
    field_simp
    ring
  have core : InFrozenCore P (X q) (Z q) s := by rwa [hx, hz]
  have base := ((hU.const_add P_pi2).fun_sub hA).fun_sub (hU.sin.const_mul M.C_circ)
  refine (base.fun_add ((dθ.sin.const_mul 2).fun_mul (core.w_along dx dz))).congr_deriv ?_
  rw [hu, hx, hθ, hz, frozenU, frozenV]
  field_simp
  ring

theorem frozenV_add_trial {d : ℝ} (h : InFrozenCore P φ z s) (hz : z ∈ Icc (-1) 1)
    (hd : HasDerivAt (w P φ z) d s) :
    frozenV P φ z s s + sin s * d = 0 := by
  have du := (hasDerivAt_id' s).const_sub φ
  have dv := (hasDerivAt_id' s).const_add φ
  have dz := (hasDerivAt_sin s).const_mul z
  have di := rawSupport_deriv P (φ := φ) (g := G P) hz h.hs rfl h.G_deriv
    rfl rfl rfl du dv (dz.const_add φ)
  have base := (((hasDerivAt_id' s).const_sub P_pi2).fun_sub dz).fun_sub
    (du.sin.const_mul M.C_circ)
  have dc := base.fun_add (((hasDerivAt_sin s).const_mul 2).fun_mul hd)
  have he := (uniqueDiffOn_Ioc _ _ _ h.hs).eq_deriv _ di.hasDerivWithinAt
    (dc.hasDerivWithinAt.congr_of_mem (fun _ hy => rawSupport_eval M (G P) φ z hy) h.hs)
  rw [frozenV, wφ, div_mul_cancel₀ _ (sin_pos_on_cap h.hs).ne', wz, m]
  linarith only [he]

end InFrozenCore
end DelaunayDirect.EndRegions
