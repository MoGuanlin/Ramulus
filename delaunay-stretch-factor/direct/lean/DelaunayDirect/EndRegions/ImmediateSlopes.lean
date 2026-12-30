import DelaunayDirect.EndRegions.StoppingPrice
import DelaunayDirect.EndRegions.RawFace

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

def HasFaceDerivAt (S : ℝ → ℝ → ℝ → ℝ) (u v α ku kv kα : ℝ) : Prop :=
  ∀ {U V A : ℝ → ℝ} {s du dv dα : ℝ}, U s = u → V s = v → A s = α →
    HasDerivAt U du s → HasDerivAt V dv s → HasDerivAt A dα s →
    HasDerivAt (fun q => S (U q) (V q) (A q)) (ku * du + kv * dv + kα * dα) s

lemma HasFaceDerivAt.reflect {S : ℝ → ℝ → ℝ → ℝ} {u v α a b c : ℝ}
    (h : HasFaceDerivAt S (π - v) (π - u) (π - α) a b c) :
    HasFaceDerivAt (fun x y z => S (π - y) (π - x) (π - z)) u v α (-b) (-a) (-c) := by
  intro U V A s du dv dα hu hv hα hU hV hA
  have hd := h (U := fun q => π - V q) (V := fun q => π - U q) (A := fun q => π - A q)
    (congrArg (π - ·) hv) (congrArg (π - ·) hu) (congrArg (π - ·) hα)
    (hV.const_sub π) (hU.const_sub π) (hA.const_sub π)
  convert hd using 1
  ring

variable {M : MatchingRootBounds} (P : ProfileBounds M) {φ z t x a d : ℝ}

def rawSupport (M : MatchingRootBounds) (g : ℝ → ℝ) (u _v α : ℝ) :=
  let a := e (α - u)
  P_pi2 + u - α - M.C_circ * sin u + 2 * sin a * g (u + a)

def addedSupport (M : MatchingRootBounds) (f : ℝ → ℝ) (u v α : ℝ) :=
  P_pi2 + α - v - M.C_circ * sin v + 2 * sin ((v - u) / 2) * f ((u + v) / 2)

lemma rawSupport_eval (M : MatchingRootBounds) (g : ℝ → ℝ) (φ z : ℝ) (ht : t ∈ Ioc 0 bCap) :
    rawSupport M g (φ - t) (φ + t) (φ + z * sin t) =
      convertReward M φ z t (sin (j z t) / sin t * g (r φ z t)) := by
  have hs := sin_pos_on_cap ht
  unfold rawSupport convertReward r j
  rw [show φ + z * sin t - (φ - t) = t + z * sin t by ring]
  dsimp only
  field_simp
  ring

lemma addedSupport_eval (M : MatchingRootBounds) (f : ℝ → ℝ) (φ z t : ℝ) :
    addedSupport M f (φ - t) (φ + t) (φ + z * sin t) =
      convertReward M φ z t (z - M.C_circ * cos φ + f φ) := by
  rw [addedSupport, show (φ + t - (φ - t)) / 2 = t by ring,
    show (φ - t + (φ + t)) / 2 = φ by ring, convertReward, sin_add, sin_sub]
  ring

lemma rawSupport_deriv {g : ℝ → ℝ} (hz : z ∈ Icc (-1) 1) (ht : t ∈ Ioc 0 bCap)
    (hg : g (r φ z t) = G P (r φ z t)) (hd : HasDerivAt g d (r φ z t)) :
    let μ := massWith P (r φ z t) (j z t) d
    HasFaceDerivAt (rawSupport M g) (φ - t) (φ + t) (φ + z * sin t)
      (1 - M.C_circ * cos (φ - t) + 2 * sin (j z t) * d - 2 * μ) 0 (2 * μ - 1) := by
  intro μ U V A s du dv dα hu _ hα hU _ hA
  have hq : t + z * sin t = A s - U s := by rw [hu, hα]; ring
  have hj := (e_hasDerivAt (j_input_mem hz ht)).comp_of_eq s (hA.fun_sub hU) hq
  have he : e (A s - U s) = j z t := by rw [← hq]; rfl
  have hr : r φ z t = U s + e (A s - U s) := by rw [he, hu]; rfl
  have hG := hd.comp_of_eq s (hU.fun_add hj) hr
  have hbase := ((hU.const_add P_pi2).fun_sub hA).fun_sub (hU.sin.const_mul M.C_circ)
  have h := hbase.fun_add ((hj.sin.const_mul 2).fun_mul hG)
  convert h using 1
  · rfl
  simp only [Function.comp_apply]
  rw [← hr, hg, he, hu]
  unfold μ massWith j
  ring

lemma raw_u_eq (hx : x ∈ Icc (T M) (F M)) (ha : a ∈ Ioc 0 bCap) :
    1 - M.C_circ * cos (x - a) + 2 * sin a * G' P x - 2 * m P x a =
      ((1 - cos a) * Q M (x + a) - 2 * cos a * (B P x - sin a * B' P x)) /
        (1 + cos a) := by
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  rw [m, Gslope_middle P hx, massWith, G, G_of, G', Q, cos_sub, cos_add]
  field_simp
  ring

lemma raw_u_nonpos (hx : x ∈ Icc (T M) (F M)) (ha : a ∈ Ioc 0 bCap) :
    1 - M.C_circ * cos (x - a) + 2 * sin a * G' P x - 2 * m P x a ≤ 0 := by
  have hc := cos_pos_on_cap (Ioc_subset_Icc_self ha)
  rw [raw_u_eq P hx ha]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (raw_face_middle P hx ha)) (by positivity)

lemma addedSupport_deriv (M : MatchingRootBounds) (z t : ℝ) {f : ℝ → ℝ} (hd : HasDerivAt f d φ) :
    HasFaceDerivAt (addedSupport M f) (φ - t) (φ + t) (φ + z * sin t)
      (-cos t * f φ + sin t * d)
      (-1 - M.C_circ * cos (φ + t) + cos t * f φ + sin t * d) 1 := by
  intro U V A s du dv dα hu hv _ hU hV hA
  have ht : (V s - U s) / 2 = t := by rw [hu, hv]; ring
  have hφ : (U s + V s) / 2 = φ := by rw [hu, hv]; ring
  have hf := hd.comp_of_eq s ((hU.fun_add hV).div_const 2) hφ.symm
  have hs := ((hV.fun_sub hU).div_const 2).sin
  have hbase := ((hA.const_add P_pi2).fun_sub hV).fun_sub (hV.sin.const_mul M.C_circ)
  convert hbase.fun_add ((hs.const_mul 2).fun_mul hf) using 1
  · rfl
  simp only [Function.comp_apply]
  rw [ht, hφ, hv]
  ring

end DelaunayDirect.EndRegions
