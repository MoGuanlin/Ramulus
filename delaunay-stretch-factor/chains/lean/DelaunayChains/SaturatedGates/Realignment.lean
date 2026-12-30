module

public import DelaunayChains.ChainReduction.RigidMotion
public import Mathlib.Analysis.Complex.Isometry

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology
open scoped ComplexConjugate

def complexCoord : Pt ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

@[simp] theorem complexCoord_re (p : Pt) : (complexCoord p).re = x p := by
  simp [complexCoord, x]

@[simp] theorem complexCoord_im (p : Pt) : (complexCoord p).im = y p := by
  simp [complexCoord, y]

theorem norm_complexCoord_sub (u v : Pt) : ‖complexCoord (v - u)‖ = dist u v := by
  rw [complexCoord.norm_map, ← dist_eq_norm, dist_comm]

open Classical in
def terminalRotation (u v : Pt) : Circle :=
  ⟨if u = v then 1 else conj (complexCoord (v - u)) / (dist u v : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    split
    · exact norm_one
    · rename_i h
      rw [norm_div, Complex.norm_conj, norm_complexCoord_sub, Complex.norm_of_nonneg dist_nonneg,
        div_self (dist_ne_zero.mpr h)]⟩

theorem terminalRotation_eq {u v : Pt} (h : u ≠ v) :
    (terminalRotation u v : ℂ) = conj (complexCoord (v - u)) / (dist u v : ℂ) := by
  simp [terminalRotation, h]

theorem terminalRotation_re {u v : Pt} (h : u ≠ v) :
    (terminalRotation u v : ℂ).re = (x v - x u) / dist u v := by
  rw [terminalRotation_eq h, Complex.div_ofReal_re, Complex.conj_re, complexCoord_re]
  rfl

theorem terminalRotation_im {u v : Pt} (h : u ≠ v) :
    (terminalRotation u v : ℂ).im = (y u - y v) / dist u v := by
  rw [terminalRotation_eq h, Complex.div_ofReal_im, Complex.conj_im, complexCoord_im,
    ← neg_sub (y v)]
  rfl

theorem terminalRotation_mul (u v : Pt) :
    (terminalRotation u v : ℂ) * complexCoord (v - u) = dist u v := by
  rcases eq_or_ne u v with rfl | h
  · simp
  rw [terminalRotation_eq h, div_mul_eq_mul_div, Complex.conj_mul', norm_complexCoord_sub,
    pow_two, mul_self_div_self]

def realign (a u v : Pt) : Pt ≃ᵃⁱ[ℝ] Pt :=
  let R := (complexCoord.trans (rotation (terminalRotation u v))).trans complexCoord.symm
  ((AffineIsometryEquiv.vaddConst ℝ u).symm.trans R.toAffineIsometryEquiv).trans
    (AffineIsometryEquiv.vaddConst ℝ a)

section Geometry

variable (a u v : Pt)

theorem realign_apply (p : Pt) :
    realign a u v p = complexCoord.symm ((terminalRotation u v : ℂ) * complexCoord (p - u)) + a :=
  rfl

theorem realign_sub (p q : Pt) :
    complexCoord (realign a u v p - realign a u v q) =
      (terminalRotation u v : ℂ) * complexCoord (p - q) := by
  rw [realign_apply, realign_apply, add_sub_add_right_eq_sub, ← map_sub,
    complexCoord.apply_symm_apply, ← mul_sub, ← map_sub, sub_sub_sub_cancel_right]

@[simp] theorem realign_left : realign a u v u = a := by
  simp [realign_apply]

@[simp] theorem realign_right : realign a u v v = a + !₂[dist u v, 0] := by
  rw [realign_apply, terminalRotation_mul, add_comm]
  rfl

theorem realign_length :
    x (realign a u v v) - x (realign a u v u) = ‖v - u‖ := by
  rw [realign_left, realign_right, ← dist_eq_norm, dist_comm v u]
  exact add_sub_cancel_left (x a) (dist u v)

theorem realign_axis (ha : y a = 0) (hne : u ≠ v) :
    y (realign a u v u) = 0 ∧ y (realign a u v v) = 0 ∧
      x (realign a u v u) < x (realign a u v v) := by
  rw [realign_left, realign_right]
  exact ⟨ha, (add_zero (y a)).trans ha, lt_add_of_pos_right _ (dist_pos.mpr hne)⟩

theorem dist_realign (p q : Pt) : dist (realign a u v p) (realign a u v q) = dist p q :=
  (realign a u v).dist_map p q

theorem realign_mem_circle (O : Disk) (p : Pt) :
    realign a u v p ∈ (O.map (realign a u v)).circle ↔ p ∈ O.circle :=
  O.mem_circle_map _ _

theorem realign_mem_openSegment (p q r : Pt) :
    realign a u v p ∈ openSegment ℝ (realign a u v q) (realign a u v r) ↔
      p ∈ openSegment ℝ q r := by
  have him : realign a u v '' openSegment ℝ q r =
      openSegment ℝ (realign a u v q) (realign a u v r) :=
    image_openSegment ℝ (realign a u v).toAffineEquiv.toAffineMap q r
  rw [← him]
  exact (realign a u v).injective.mem_set_image

end Geometry

section Continuity

variable {α : Type*} {l : Filter α} {a u v p : α → Pt} {a₀ u₀ v₀ p₀ : Pt}

theorem tendsto_terminalRotation (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀))
    (hne : u₀ ≠ v₀) :
    Tendsto (fun t => (terminalRotation (u t) (v t) : ℂ)) l (𝓝 (terminalRotation u₀ v₀ : ℂ)) := by
  have hd := hu.dist hv
  have hz := (complexCoord.continuous.tendsto _).comp (hv.sub hu)
  have hr := (Complex.continuous_ofReal.tendsto _).comp hd
  rw [terminalRotation_eq hne]
  refine (hz.star.div hr (Complex.ofReal_ne_zero.mpr (dist_ne_zero.mpr hne))).congr' ?_
  filter_upwards [hd.eventually_ne (dist_ne_zero.mpr hne)] with t ht
  exact (terminalRotation_eq (dist_ne_zero.mp ht)).symm

theorem tendsto_realign (ha : Tendsto a l (𝓝 a₀)) (hu : Tendsto u l (𝓝 u₀))
    (hv : Tendsto v l (𝓝 v₀)) (hp : Tendsto p l (𝓝 p₀)) (hne : u₀ ≠ v₀) :
    Tendsto (fun t => realign (a t) (u t) (v t) (p t)) l (𝓝 (realign a₀ u₀ v₀ p₀)) := by
  have hz := (complexCoord.continuous.tendsto _).comp (hp.sub hu)
  have hm := (tendsto_terminalRotation hu hv hne).mul hz
  exact ((complexCoord.symm.continuous.tendsto _).comp hm).add ha

theorem continuousAt_realign (hne : u₀ ≠ v₀) :
    ContinuousAt (fun z : Pt × Pt × Pt × Pt => realign z.1 z.2.1 z.2.2.1 z.2.2.2)
      (a₀, u₀, v₀, p₀) :=
  tendsto_realign continuousAt_fst continuousAt_snd.fst continuousAt_snd.snd.fst
    continuousAt_snd.snd.snd hne

end Continuity

section InitialChain

variable {n : ℕ} (C : DiskChain n)

theorem complexCoord_terminals :
    complexCoord (C.pos .sink - C.pos .source) = (C.L : ℂ) := by
  rw [map_sub]
  apply Complex.ext
  · rw [Complex.sub_re, complexCoord_re, complexCoord_re, Complex.ofReal_re, C.L_eq]
  · rw [Complex.sub_im, complexCoord_im, complexCoord_im, ← C.finish, ← C.start,
      C.axis, C.axis, sub_self, Complex.ofReal_im]

@[simp] theorem terminalRotation_initial : terminalRotation (C.pos .source) (C.pos .sink) = 1 := by
  apply Circle.ext
  rw [terminalRotation_eq (dist_pos.mp C.L_pos), complexCoord_terminals,
    Complex.conj_ofReal, Circle.coe_one]
  exact div_self (Complex.ofReal_ne_zero.mpr C.L_pos.ne')

@[simp] theorem realign_initial :
    realign (C.pos .source) (C.pos .source) (C.pos .sink) = AffineIsometryEquiv.refl ℝ Pt := by
  apply AffineIsometryEquiv.ext
  intro p
  rw [realign_apply, terminalRotation_initial, Circle.coe_one, one_mul,
    complexCoord.symm_apply_apply, sub_add_cancel]
  rfl

variable {α : Type*} {l : Filter α} {u v p : α → Pt} {p₀ : Pt}

theorem tendsto_realign_initial (hu : Tendsto u l (𝓝 (C.pos .source)))
    (hv : Tendsto v l (𝓝 (C.pos .sink))) (hp : Tendsto p l (𝓝 p₀)) :
    Tendsto (fun t => realign (C.pos .source) (u t) (v t) (p t)) l (𝓝 p₀) := by
  simpa only [realign_initial, AffineIsometryEquiv.coe_refl, id_eq] using
    tendsto_realign (tendsto_const_nhds (x := C.pos .source)) hu hv hp (dist_pos.mp C.L_pos)

theorem eventually_realign_axis (hu : Tendsto u l (𝓝 (C.pos .source)))
    (hv : Tendsto v l (𝓝 (C.pos .sink))) :
    ∀ᶠ t in l,
      let e := realign (C.pos .source) (u t) (v t)
      y (e (u t)) = 0 ∧ y (e (v t)) = 0 ∧ x (e (u t)) < x (e (v t)) := by
  have ha : y (C.pos .source) = 0 := C.start ▸ C.axis 0
  filter_upwards [(hu.dist hv).eventually_ne C.L_pos.ne'] with t ht
  exact realign_axis _ _ _ ha (dist_ne_zero.mp ht)

end InitialChain

end DelaunayChains.SaturatedGates
