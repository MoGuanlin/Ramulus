module

public import DelaunayDirect.GPMotion.SectorAngles
public import DelaunayDirect.GPMotion.Similarity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open EuclideanGeometry Filter Topology
open scoped ComplexConjugate CoordinatePlane Real

theorem complexCoord_orientation :
    Orientation.map (Fin 2) complexCoord.toLinearEquiv (o : Orientation ℝ Pt (Fin 2)) =
      Complex.orientation :=
  ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation_map complexCoord.toLinearEquiv).symm

@[simp] theorem complexCoord_re (a : Pt) : (complexCoord a).re = x a := by
  simp [complexCoord, x]

@[simp] theorem complexCoord_im (a : Pt) : (complexCoord a).im = y a := by
  simp [complexCoord, y]

theorem fanArg_eq_arg (r a : Pt) :
    fanArg r a = (conj (complexCoord r) * complexCoord a).arg := by
  rw [fanArg, o.oangle_map_complex complexCoord complexCoord_orientation,
    Complex.arg_coe_angle_toReal_eq_arg]

theorem hasDerivAt_fanArg {f : ℝ → Pt} {v r : Pt} {t : ℝ}
    (hf : HasDerivAt f v t) (hr : r ≠ 0) (ha : f t ≠ 0) (hcut : o.oangle r (f t) ≠ π) :
    HasDerivAt (fun s => fanArg r (f s)) (complexCoord v / complexCoord (f t)).im t := by
  have hc : conj (complexCoord r) ≠ 0 := by simpa using hr
  have hs : conj (complexCoord r) * complexCoord (f t) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg, ← fanArg_eq_arg, fanArg]
    exact ⟨Real.Angle.toReal_eq_pi_iff.not.mpr hcut, mul_ne_zero hc (by simpa using ha)⟩
  have hd : HasDerivAt (fun s => complexCoord (f s)) (complexCoord v) t :=
    complexCoord.hasFDerivAt.comp_hasDerivAt t hf
  have hl := (hd.const_mul (conj (complexCoord r))).clog_real hs
  rw [mul_div_mul_left _ _ hc] at hl
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.log_im, fanArg_eq_arg] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hl

private theorem eventually_angle_eq_sub_fanArg {f g : ℝ → Pt} {t : ℝ}
    (hf : ContinuousAt f t) (hg : ContinuousAt g t) (hs : (o.oangle (f t) (g t)).sign = 1) :
    ∀ᶠ s in 𝓝 t, InnerProductGeometry.angle (f s) (g s) =
      fanArg (f t) (g s) - fanArg (f t) (f s) := by
  have ha := o.left_ne_zero_of_oangle_sign_eq_one hs
  have hn : (o.oangle (f t) (g t)).sign ≠ 0 := hs.trans_ne one_ne_zero
  have hc : ContinuousAt (fun s => o.oangle (f t) (f s)) t :=
    (o.continuousAt_oangle (x := (f t, f t)) ha ha).comp₂
      (g := fun _ : ℝ => f t) (h := f) continuousAt_const hf
  have hx : o.oangle (f t) (f t) ≠ π := (o.oangle_self _).trans_ne Real.Angle.pi_ne_zero.symm
  filter_upwards [hc.eventually_ne hx, eventually_oangle_sign_eq hf hg hn,
    eventually_oangle_sign_eq (continuousAt_const (y := f t)) hg hn] with s hcut h h'
  rw [angle_eq_sub_fanArg ha hcut (h.trans hs), h', hs]
  simp

theorem hasDerivAt_angle_of_oangle_sign_eq_one {f g : ℝ → Pt} {v w : Pt} {t : ℝ}
    (hf : HasDerivAt f v t) (hg : HasDerivAt g w t) (hs : (o.oangle (f t) (g t)).sign = 1) :
    HasDerivAt (fun s => InnerProductGeometry.angle (f s) (g s))
      (complexCoord w / complexCoord (g t) - complexCoord v / complexCoord (f t)).im t := by
  have ha := o.left_ne_zero_of_oangle_sign_eq_one hs
  have hb := o.right_ne_zero_of_oangle_sign_eq_one hs
  have hn : (o.oangle (f t) (g t)).sign ≠ 0 := hs.trans_ne one_ne_zero
  have hx : o.oangle (f t) (f t) ≠ π := (o.oangle_self _).trans_ne Real.Angle.pi_ne_zero.symm
  have hy := (Real.Angle.sign_ne_zero_iff.mp hn).2
  rw [Complex.sub_im]
  exact ((hasDerivAt_fanArg hg ha hb hy).fun_sub
    (hasDerivAt_fanArg hf ha ha hx)).congr_of_eventuallyEq
      (eventually_angle_eq_sub_fanArg hf.continuousAt hg.continuousAt hs)

section Sites

variable {ι : Type*} [Fintype ι] {p : ι → Pt} {i j k : ι}

theorem angleRate_eq_im_div_sub (hs : (∡ (p j) (p i) (p k)).sign = 1) (w : ι → Pt) :
    angleRate p j i k w =
      ((complexCoord (w k) - complexCoord (w i)) / (complexCoord (p k) - complexCoord (p i)) -
       (complexCoord (w j) - complexCoord (w i)) / (complexCoord (p j) - complexCoord (p i))).im := by
  have hn := oangle_sign_eq_zero_iff_collinear.not.mp (hs.trans_ne one_ne_zero)
  let q (t : ℝ) := p + t • w
  have h₀ : q 0 = p := by simp [q]
  have hq : HasDerivAt q w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p
  have hd (a : ι) : HasDerivAt (fun t => q t a) (w a) 0 :=
    (hasFDerivAt_apply (𝕜 := ℝ) a (q 0)).comp_hasDerivAt 0 hq
  have h := hasFDerivAt_angle hn
  rw [← h₀] at h hs
  have he := (h.comp_hasDerivAt 0 hq).unique (hasDerivAt_angle_of_oangle_sign_eq_one
    ((hd j).fun_sub (hd i)) ((hd k).fun_sub (hd i)) hs)
  simpa only [h₀, vsub_eq_sub, map_sub] using he

end Sites

def planeCross (a b : Pt) : ℝ := x a * y b - y a * x b

def orientDet (a b c : Pt) : ℝ := planeCross (b - a) (c - a)

theorem complexCoord_conj_mul_im (a b : Pt) :
    (conj (complexCoord a) * complexCoord b).im = planeCross a b := by
  rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, complexCoord_re, complexCoord_im,
    complexCoord_re, complexCoord_im, neg_mul, ← sub_eq_add_neg, planeCross]

theorem oangle_sign_eq_sign_orientDet (a b c : Pt) :
    (∡ b a c).sign = SignType.sign (orientDet a b c) := by
  change (o.oangle (b - a) (c - a)).sign = _
  rw [o.oangle_map_complex complexCoord complexCoord_orientation, Real.Angle.sign,
    Real.Angle.sin_coe, Complex.sin_arg, orientDet, ← complexCoord_conj_mul_im]
  generalize conj (complexCoord (b - a)) * complexCoord (c - a) = z
  by_cases hz : z = 0
  · simp [hz]
  rw [div_eq_mul_inv, sign_mul, sign_pos (inv_pos.mpr (norm_pos_iff.mpr hz)), mul_one]

theorem oangle_sign_eq_one_iff_orientDet_pos (a b c : Pt) :
    (∡ b a c).sign = 1 ↔ 0 < orientDet a b c := by
  rw [oangle_sign_eq_sign_orientDet, sign_eq_one_iff]

theorem orientDet_eq_zero_iff_collinear (a b c : Pt) :
    orientDet a b c = 0 ↔ Collinear ℝ ({a, b, c} : Set Pt) := by
  rw [← sign_eq_zero_iff, ← oangle_sign_eq_sign_orientDet, oangle_sign_eq_zero_iff_collinear,
    Set.insert_comm]

def rayRate (d v : Pt) : ℝ := planeCross d v / (x d ^ 2 + y d ^ 2)

theorem im_div_eq_rayRate (d v : Pt) :
    (complexCoord v / complexCoord d).im = rayRate d v := by
  rw [Complex.div_im, ← sub_div, Complex.normSq_apply, rayRate, planeCross]
  simp only [complexCoord_re, complexCoord_im, sq, mul_comm]

theorem rayRate_denominator_pos {a b : Pt} (h : a ≠ b) :
    0 < x (b - a) ^ 2 + y (b - a) ^ 2 := by
  change 0 < (x b - x a) ^ 2 + (y b - y a) ^ 2
  rw [← dist_sq_coordinates]
  exact sq_pos_of_pos (dist_pos.mpr h.symm)

theorem rayRate_sub_eq_coefficients (d u v : Pt) :
    rayRate d (v - u) =
      -y d / (x d ^ 2 + y d ^ 2) * (x v - x u) +
       x d / (x d ^ 2 + y d ^ 2) * (y v - y u) := by
  rw [rayRate, planeCross, show x (v - u) = x v - x u from rfl,
    show y (v - u) = y v - y u from rfl, sub_div, neg_div, neg_mul,
    div_mul_eq_mul_div, div_mul_eq_mul_div, sub_eq_neg_add]

section Coordinates

variable {ι : Type*} {p : ι → Pt} {i j k : ι}

def angleRateCoords (p : ι → Pt) (j i k : ι) (w : ι → Pt) : ℝ :=
  if 0 < orientDet (p i) (p j) (p k) then
    rayRate (p k - p i) (w k - w i) - rayRate (p j - p i) (w j - w i)
  else
    rayRate (p j - p i) (w j - w i) - rayRate (p k - p i) (w k - w i)

variable [Fintype ι]

theorem angleRate_eq_sub_rayRate (hs : (∡ (p j) (p i) (p k)).sign = 1) (w : ι → Pt) :
    angleRate p j i k w =
      rayRate (p k - p i) (w k - w i) - rayRate (p j - p i) (w j - w i) := by
  rw [angleRate_eq_im_div_sub hs, Complex.sub_im, ← im_div_eq_rayRate, ← im_div_eq_rayRate]
  simp only [map_sub]

theorem angleRate_eq_coordinates (h : ¬Collinear ℝ ({p j, p i, p k} : Set Pt)) (w : ι → Pt) :
    angleRate p j i k w = angleRateCoords p j i k w := by
  have hpos := oangle_sign_eq_one_iff_orientDet_pos (p i) (p j) (p k)
  rw [angleRateCoords]
  rcases (∡ (p j) (p i) (p k)).sign.trichotomy with hs | hs | hs
  · have hr : (∡ (p k) (p i) (p j)).sign = 1 := by
      rw [oangle_rev, Real.Angle.sign_neg, hs, neg_neg]
    rw [ite_eq_right (hpos.not.mp (hs.trans_ne (by decide))), angleRate_comm,
      angleRate_eq_sub_rayRate hr]
  · exact (h (oangle_sign_eq_zero_iff_collinear.mp hs)).elim
  · rw [ite_eq_left (hpos.mp hs), angleRate_eq_sub_rayRate hs]

end Coordinates

variable {S : Finset Pt} (D : DelaunayTriangulation S) (u v : S)

theorem edgeAngleRate_eq_coordinates (w : S → Pt) :
    edgeAngleRate D s(u, v) w =
      ∑ z ∈ oppositeSites D u v, angleRateCoords Subtype.val u z v w := by
  rw [edgeAngleRate_apply]
  refine Finset.sum_congr rfl fun z hz => angleRate_eq_coordinates ?_ w
  obtain ⟨_, h⟩ := mem_oppositeSites.mp hz
  rw [Set.insert_comm]
  exact h.noncollinear

theorem fderiv_oppositeAngleSum_eq_coordinates {p : S → Pt}
    (hn : ∀ z ∈ oppositeSites D u v, ¬Collinear ℝ ({p u, p z, p v} : Set Pt)) (w : S → Pt) :
    fderiv ℝ (oppositeAngleSum D u v) p w =
      ∑ z ∈ oppositeSites D u v, angleRateCoords p u z v w := by
  have hd : HasFDerivAt (oppositeAngleSum D u v)
      (∑ z ∈ oppositeSites D u v, angleRate p u z v) p :=
    HasFDerivAt.fun_sum (A := fun z (q : S → Pt) => ∠ (q u) (q z) (q v))
      fun z hz => hasFDerivAt_angle (hn z hz)
  rw [hd.fderiv, sum_apply]
  exact Finset.sum_congr rfl fun z hz => angleRate_eq_coordinates (hn z hz) w

theorem angleRateCoords_mem_subfield {ι : Type*} {p w : ι → Pt} (K : Subfield ℝ)
    (hp : ∀ a r, p a r ∈ K) (hw : ∀ a r, w a r ∈ K) (j i k : ι) :
    angleRateCoords p j i k w ∈ K := by
  have hr (a : ι) : rayRate (p a - p i) (w a - w i) ∈ K := by
    have hd (r : Fin 2) : (p a - p i) r ∈ K := K.sub_mem (hp a r) (hp i r)
    have hv (r : Fin 2) : (w a - w i) r ∈ K := K.sub_mem (hw a r) (hw i r)
    exact K.div_mem (K.sub_mem (K.mul_mem (hd 0) (hv 1)) (K.mul_mem (hd 1) (hv 0)))
      (K.add_mem (K.pow_mem (hd 0) 2) (K.pow_mem (hd 1) 2))
  unfold angleRateCoords
  split
  · exact K.sub_mem (hr k) (hr j)
  · exact K.sub_mem (hr j) (hr k)

theorem fderiv_oppositeAngleSum_rational {p w : S → Pt}
    (hn : ∀ z ∈ oppositeSites D u v, ¬Collinear ℝ ({p u, p z, p v} : Set Pt))
    (hp : ∀ a r, ∃ q : ℚ, p a r = q) (hw : ∀ a r, ∃ q : ℚ, w a r = q) :
    ∃ q : ℚ, fderiv ℝ (oppositeAngleSum D u v) p w = q := by
  let K := (Rat.castHom ℝ).fieldRange
  have hm {f : S → Pt} (hf : ∀ a r, ∃ q : ℚ, f a r = q) (a : S) (r : Fin 2) :
      f a r ∈ K := by
    obtain ⟨q, hq⟩ := hf a r
    exact RingHom.mem_fieldRange.mpr ⟨q, hq.symm⟩
  have h : fderiv ℝ (oppositeAngleSum D u v) p w ∈ K := by
    rw [fderiv_oppositeAngleSum_eq_coordinates D u v hn]
    exact K.sum_mem fun z _ => angleRateCoords_mem_subfield K (hm hp) (hm hw) u z v
  obtain ⟨q, hq⟩ := RingHom.mem_fieldRange.mp h
  exact ⟨q, hq.symm⟩

theorem fderiv_oppositeAngleSum_coeff_rational {p : S → Pt}
    (hn : ∀ z ∈ oppositeSites D u v, ¬Collinear ℝ ({p u, p z, p v} : Set Pt))
    (hp : ∀ a r, ∃ q : ℚ, p a r = q) (b : S) (d : Fin 2) :
    ∃ q : ℚ, fderiv ℝ (oppositeAngleSum D u v) p (Pi.single b (EuclideanSpace.single d 1)) = q := by
  refine fderiv_oppositeAngleSum_rational D u v hn hp fun a r => ?_
  by_cases ha : a = b
  · subst a
    by_cases hr : r = d
    · exact ⟨1, by simp [hr]⟩
    · exact ⟨0, by simp [hr]⟩
  · exact ⟨0, by simp [ha]⟩

end DelaunayDirect.GPMotion
