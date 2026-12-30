module

public import DelaunayStretch.UpperBound.Projections.ExteriorRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.MarkReduction.QueryAlignment
open SignedCircleCosts Real Set Side Filter
open scoped Topology

variable {U V : Pt} {O : Disk} {a φ b ψ μ ν : ℝ}

def angle (U V : Pt) : ℝ := -arctan ((y V - y U) / (x V - x U))

def align (U V P : Pt) : Pt := rotateAbout U (angle U V) P - U

theorem align_eq (U V P : Pt) :
    align U V P = frameVector (angle U V) (x P - x U) (y P - y U) := by
  rw [align, rotateAbout, add_sub_cancel_left]
  rfl

theorem isometry (U V : Pt) : Isometry (align U V) := by
  apply Isometry.of_dist_eq
  intro P Q
  rw [align, align, dist_sub_right, (isometry_rotateAbout _ _).dist_eq]

theorem length_eq (U V : Pt) : dist (align U V U) (align U V V) = ‖V - U‖ := by
  rw [(isometry U V).dist_eq, dist_comm, dist_eq_norm]

@[simp] theorem align_source (U V : Pt) : align U V U = 0 := by
  rw [align_eq]
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [frameVector]

private theorem horizontal {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    let δ := -arctan (Y / X)
    y (frameVector δ X Y) = 0 ∧ 0 < x (frameVector δ X Y) := by
  intro δ
  have hc : 0 < cos δ := by simpa only [δ, cos_neg] using cos_arctan_pos (Y / X)
  have hs : sin δ / cos δ = -Y / X := by
    simp only [δ, ← tan_eq_sin_div_cos, tan_neg, tan_arctan, neg_div]
  have hy : X * sin δ + Y * cos δ = 0 := by
    linear_combination (div_eq_div_iff hc.ne' hX.ne').mp hs
  refine ⟨hy, pos_of_mul_pos_left ?_ hc.le⟩
  change 0 < (X * cos δ - Y * sin δ) * cos δ
  refine hX.trans_eq ?_
  linear_combination sin δ * hy - X * sin_sq_add_cos_sq δ

theorem align_sink (hx : x U < x V) : align U V V = !₂[‖V - U‖, 0] := by
  have ha : y (align U V V) = 0 ∧ 0 < x (align U V V) := by
    rw [align_eq]
    exact horizontal (sub_pos.mpr hx) _
  have he : align U V V = !₂[x (align U V V), 0] := by
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    exact ⟨rfl, ha.1⟩
  have hl := length_eq U V
  rw [align_source, dist_zero_left, he, norm_horizontal ha.2.le] at hl
  exact he.trans (by rw [hl])

theorem angle_horizontal (hy : y U = y V) : angle U V = 0 := by
  simp [angle, hy]

theorem align_horizontal (hy : y U = y V) (P : Pt) : align U V P = P - U := by
  rw [align, angle_horizontal hy, rotateAbout_zero]

theorem align_frameVector (U V P : Pt) (φ u v : ℝ) :
    align U V (P + frameVector φ u v) =
      align U V P + frameVector (φ + angle U V) u v := by
  rw [align_eq, align_eq]
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [frameVector, x, y, cos_add, sin_add] <;> ring

def disk (U V : Pt) (O : Disk) : Disk := ⟨align U V O.center, O.radius, O.radius_pos⟩

@[simp] theorem halfWidth_disk (U V : Pt) (O : Disk) (θ : ℝ) :
    halfWidth (disk U V O) θ = halfWidth O θ := rfl

private theorem chord_frame (O : Disk) (θ φ t : ℝ) :
    chordPoint O θ φ t = O.center + frameVector φ (-(O.radius * cos θ)) (halfWidth O θ * t) := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  constructor <;> simp [chordPoint, frameVector, x, y] <;> ring

theorem disk_chordPoint (U V : Pt) (O : Disk) (θ φ t : ℝ) :
    chordPoint (disk U V O) θ (φ + angle U V) t = align U V (chordPoint O θ φ t) := by
  rw [chord_frame, chord_frame, align_frameVector]
  rfl

theorem disk_tip (U V : Pt) (O : Disk) (θ φ : ℝ) (s : Side) :
    tip (disk U V O) θ (φ + angle U V) s = align U V (tip O θ φ s) :=
  disk_chordPoint U V O θ φ _

private theorem centerAngle_eq (hf : |φ| < π / 2)
    (hy : y O.center = O.radius * sin φ) : centerAngle O = φ := by
  rw [centerAngle, hy, mul_div_cancel_left₀ _ O.radius_pos.ne']
  exact arcsin_sin' (abs_le.mp hf.le)

theorem source_gate (ht : tip O 0 φ upper = U) (hf : |φ + angle U V| < π / 2) :
    let D := disk U V O
    let χ := φ + angle U V
    Gate D 0 χ ∧ visit D 0 χ = align U V U ∧ χ = centerAngle D ∧
      x (align U V U) < x D.center := by
  intro D χ
  have hv : visit D 0 χ = align U V U := by
    rw [← tip_eq_visit_of_point D χ upper (.inl rfl), disk_tip, ht]
  have hy : y (visit D 0 χ) = 0 := by rw [hv, align_source]; rfl
  have hc : 0 < cos χ := cos_pos_of_mem_Ioo (abs_lt.mp hf)
  refine ⟨.point (.inl rfl) hc hy, hv, (centerAngle_eq hf ?_).symm, ?_⟩
  · simpa [visit, y_chordPoint, halfWidth, sub_eq_zero] using hy
  · rw [← hv]
    simpa [visit, x_chordPoint, halfWidth] using mul_pos D.radius_pos hc

theorem sink_gate (hx : x U < x V) (ht : tip O π ψ upper = V)
    (hf : |ψ + angle U V| < π / 2) :
    let D := disk U V O
    let χ := ψ + angle U V
    Gate D π χ ∧ visit D π χ = align U V V ∧ χ = -centerAngle D ∧
      x D.center < x (align U V V) := by
  intro D χ
  have hv : visit D π χ = align U V V := by
    rw [← tip_eq_visit_of_point D χ upper (.inr rfl), disk_tip, ht]
  have hy : y (visit D π χ) = 0 := by rw [hv, align_sink hx]; rfl
  have hc : 0 < cos χ := cos_pos_of_mem_Ioo (abs_lt.mp hf)
  refine ⟨.point (.inr rfl) hc hy, hv, ?_, ?_⟩
  · have he : centerAngle D = -χ := by
      apply centerAngle_eq (by rwa [abs_neg])
      simpa [visit, y_chordPoint, halfWidth, sin_neg, sub_eq_zero, add_eq_zero_iff_eq_neg] using hy
    rw [he, neg_neg]
  · rw [← hv]
    simpa [visit, x_chordPoint, halfWidth] using mul_pos D.radius_pos hc

theorem ordered_rails (ha : MovingGate O a φ) (hb : MovingGate O b ψ)
    (ha' : MovingGate (disk U V O) a (φ + angle U V))
    (hb' : MovingGate (disk U V O) b (ψ + angle U V))
    (ht : ψ - φ = μ * sin a - ν * sin b) (hd : |ψ - φ| ≤ b - a) :
    let D := disk U V O
    let δ := angle U V
    ψ + δ - (φ + δ) = μ * sin a - ν * sin b ∧
      ∀ s, D.arcPos s (align U V (tip O a φ s)) ≤ D.arcPos s (align U V (tip O b ψ s)) ∧
        gateRail D a (φ + δ) b (ψ + δ) s = gateRail O a φ b ψ s := by
  refine ⟨(fraction_turn_rotate_iff _).mpr ht, fun s => ?_⟩
  rw [← disk_tip, ← disk_tip, ha'.arcPos_tip, hb'.arcPos_tip,
    gateRail_eq ha' hb', gateRail_eq ha hb]
  refine ⟨tip_order_iff.mpr (by rwa [add_sub_add_right_eq_sub]) s, ?_⟩
  cases s <;> simp only [disk, tipAngle] <;> ring

variable {ι : Type*} [TopologicalSpace ι] {p : ι} {u v P Q : ι → Pt}
  {f θ : ι → ℝ} {D : ι → Disk}

private theorem coord_x (h : ContinuousAt P p) : ContinuousAt (fun i => x (P i)) p :=
  (PiLp.continuous_apply _ _ _).continuousAt.comp h

private theorem coord_y (h : ContinuousAt P p) : ContinuousAt (fun i => y (P i)) p :=
  (PiLp.continuous_apply _ _ _).continuousAt.comp h

private theorem pair (hf : ContinuousAt f p) (hθ : ContinuousAt θ p) :
    ContinuousAt (fun i => (!₂[f i, θ i] : Pt)) p := by
  have h : ContinuousAt (fun i => ![f i, θ i]) p :=
    continuousAt_pi.mpr (Fin.forall_fin_two.mpr ⟨hf, hθ⟩)
  exact (PiLp.continuous_toLp _ _).continuousAt.comp h

section

variable (hu : ContinuousAt u p) (hv : ContinuousAt v p) (hx : x (u p) < x (v p))
include hu hv hx

theorem continuousAt_angle :
    ContinuousAt (fun i => angle (u i) (v i)) p := by
  have hs := ((coord_y hv).sub (coord_y hu)).div ((coord_x hv).sub (coord_x hu))
    (sub_pos.mpr hx).ne'
  exact (continuous_arctan.continuousAt.comp hs).neg

theorem continuousAt_align (hP : ContinuousAt P p) :
    ContinuousAt (fun i => align (u i) (v i) (P i)) p := by
  simp_rw [align_eq]
  have ha := continuousAt_angle hu hv hx
  have hc := continuous_cos.continuousAt.comp ha
  have hs := continuous_sin.continuousAt.comp ha
  have hX := (coord_x hP).sub (coord_x hu)
  have hY := (coord_y hP).sub (coord_y hu)
  exact pair ((hX.mul hc).sub (hY.mul hs)) ((hX.mul hs).add (hY.mul hc))

theorem forward_near (hy : y (u p) = y (v p)) (hf : ContinuousAt f p)
    (h : |f p| < π / 2) :
    ∀ᶠ i in 𝓝 p, |f i + angle (u i) (v i)| < π / 2 :=
  (hf.add (continuousAt_angle hu hv hx)).abs.eventually_lt continuousAt_const
    (by simpa [angle_horizontal hy] using h)

theorem order_near (hy : y (u p) = y (v p)) (hP : ContinuousAt P p)
    (hQ : ContinuousAt Q p) (h : x (P p) < x (Q p)) :
    ∀ᶠ i in 𝓝 p, x (align (u i) (v i) (P i)) < x (align (u i) (v i) (Q i)) := by
  apply (coord_x (continuousAt_align hu hv hx hP)).eventually_lt
    (coord_x (continuousAt_align hu hv hx hQ))
  rw [align_horizontal hy, align_horizontal hy]
  exact sub_lt_sub_right h _

end

private theorem y_align_base (hU : y U = 0) (hV : y V = 0) (P : Pt) :
    y (align U V P) = y P := by
  rw [align_horizontal (hU.trans hV.symm)]
  exact sub_eq_self.mpr hU

theorem visit_base (hU : y U = 0) (hV : y V = 0) (O : Disk) (a φ : ℝ) :
    visit (disk U V O) a (φ + angle U V) = visit O a φ - U := by
  have he : visitParam (disk U V O) a (φ + angle U V) = visitParam O a φ := by
    simp only [visitParam_eq_heights, disk_tip, y_align_base hU hV]
  rw [visit, he, disk_chordPoint, align_horizontal (hU.trans hV.symm)]
  rfl

theorem continuousAt_visit (ht : ∀ s, ContinuousAt (fun i => tip (D i) (θ i) (f i) s) p)
    (hs : Straddles (D p) (θ p) (f p)) :
    ContinuousAt (fun i => visit (D i) (θ i) (f i)) p := by
  have hu := coord_y (ht upper)
  have hl := coord_y (ht lower)
  have hc : ContinuousAt (fun i => visitParam (D i) (θ i) (f i)) p := by
    simp_rw [visitParam_eq_heights]
    exact (hu.add hl).neg.div (hu.sub hl) (sub_pos.mpr (hs.2.trans hs.1)).ne'
  simp_rw [visit, chordPoint_eq_affine]
  exact (((continuousAt_const.add hc).div_const 2).smul (ht upper)).add
    (((continuousAt_const.sub hc).div_const 2).smul (ht lower))

theorem proper_near (hu : ContinuousAt u p) (hv : ContinuousAt v p)
    (hx : x (u p) < x (v p)) (hU : y (u p) = 0) (hV : y (v p) = 0)
    (hθ : ContinuousAt θ p) (hf : ContinuousAt f p)
    (ht : ∀ s, ContinuousAt (fun i => tip (D i) (θ i) (f i) s) p)
    (ha : θ p ∈ Ioo 0 π) (hg : MovingGate (D p) (θ p) (f p)) :
    let B := fun i => disk (u i) (v i) (D i)
    let χ := fun i => f i + angle (u i) (v i)
    ContinuousAt (fun i => visit (B i) (θ i) (χ i)) p ∧
      ∀ᶠ i in 𝓝 p, Gate (B i) (θ i) (χ i) ∧ |χ i| < π / 2 := by
  intro B χ
  have ht' (s : Side) : ContinuousAt (fun i => tip (B i) (θ i) (χ i) s) p := by
    simp only [B, χ, disk_tip]
    exact continuousAt_align hu hv hx (ht s)
  have hs : Straddles (B p) (θ p) (χ p) := by
    simpa only [Straddles, B, χ, disk_tip, y_align_base hU hV] using hg.crossing ha
  refine ⟨continuousAt_visit ht' hs, ?_⟩
  filter_upwards [hθ.eventually (isOpen_Ioo.mem_nhds ha),
    forward_near hu hv hx (hU.trans hV.symm) hf hg.forward,
    continuousAt_const.eventually_lt (coord_y (ht' upper)) hs.1,
    (coord_y (ht' lower)).eventually_lt continuousAt_const hs.2] with i hi hi' h₁ h₂
  exact ⟨.proper hi ⟨h₁, h₂⟩, hi'⟩

theorem gate_near (hu : ContinuousAt u p) (hv : ContinuousAt v p)
    (hx : x (u p) < x (v p)) (hU : y (u p) = 0) (hV : y (v p) = 0)
    (hθ : ContinuousAt θ p) (hf : ContinuousAt f p)
    (ht : ∀ s, ContinuousAt (fun i => tip (D i) (θ i) (f i) s) p)
    (hg : MovingGate (D p) (θ p) (f p))
    (h₀ : θ p = 0 → ∀ᶠ i in 𝓝 p, θ i = 0 ∧ tip (D i) 0 (f i) upper = u i)
    (hπ : θ p = π → ∀ᶠ i in 𝓝 p, θ i = π ∧ tip (D i) π (f i) upper = v i) :
    let B := fun i => disk (u i) (v i) (D i)
    let χ := fun i => f i + angle (u i) (v i)
    ContinuousAt (fun i => visit (B i) (θ i) (χ i)) p ∧
      ∀ᶠ i in 𝓝 p, Gate (B i) (θ i) (χ i) ∧ |χ i| < π / 2 := by
  intro B χ
  have hχ := forward_near hu hv hx (hU.trans hV.symm) hf hg.forward
  rcases hg.angle.1.eq_or_lt with h | ha
  · have he : ∀ᶠ i in 𝓝 p, visit (B i) (θ i) (χ i) = align (u i) (v i) (u i) ∧
        Gate (B i) (θ i) (χ i) ∧ |χ i| < π / 2 := by
      filter_upwards [h₀ h.symm, hχ] with i hi hχi
      rw [hi.1]
      obtain ⟨g, e, _⟩ := source_gate hi.2 hχi
      exact ⟨e, g, hχi⟩
    exact ⟨(continuousAt_align hu hv hx hu).congr_of_eventuallyEq (he.mono fun _ h => h.1),
      he.mono fun _ h => h.2⟩
  rcases hg.angle.2.lt_or_eq with hb | h
  · exact proper_near hu hv hx hU hV hθ hf ht ⟨ha, hb⟩ hg
  have he : ∀ᶠ i in 𝓝 p, visit (B i) (θ i) (χ i) = align (u i) (v i) (v i) ∧
      Gate (B i) (θ i) (χ i) ∧ |χ i| < π / 2 := by
    filter_upwards [hπ h, hχ, (coord_x hu).eventually_lt (coord_x hv) hx] with i hi hχi hxi
    rw [hi.1]
    obtain ⟨g, e, _⟩ := sink_gate hxi hi.2 hχi
    exact ⟨e, g, hχi⟩
  exact ⟨(continuousAt_align hu hv hx hv).congr_of_eventuallyEq (he.mono fun _ h => h.1),
    he.mono fun _ h => h.2⟩

end DelaunayStretch.MarkReduction.QueryAlignment
