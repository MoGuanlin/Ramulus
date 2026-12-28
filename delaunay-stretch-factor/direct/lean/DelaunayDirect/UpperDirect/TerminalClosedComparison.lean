module

public import DelaunayDirect.UpperDirect.TerminalAngularOrder
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set AffineMap EuclideanGeometry

variable {P : ℝ} {R : SideReading} {f : ℝ → ℝ → ℝ → ℝ}
variable {A B C : Point} {b c γ x y : ℝ}

theorem fraction_lineMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : E} (hne : U ≠ V) {z : ℝ} (hz : z ∈ Icc 0 1) :
    dist (lineMap U V z) U / dist U V = z := by
  rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hz.1,
    mul_div_cancel_right₀ _ (dist_pos.mpr hne).ne']

theorem triangleComparison_iff_fractions :
    TriangleComparison P R ↔
      ∀ ⦃A B C : Point⦄, ¬ Collinear ℝ ({A, B, C} : Set Point) →
        ∀ ⦃a b c : ℝ⦄, |b - a| ≤ dist A B → |c - b| ≤ dist B C → |c - a| ≤ dist A C →
        ∀ ⦃x y : ℝ⦄, x ∈ Icc 0 1 → y ∈ Icc 0 1 →
          R (dist A C) a c (π - ∠ A B C) y - R (dist A B) a b (∠ A C B) x ≤
            P * dist (lineMap A C y) (lineMap A B x) := by
  constructor
  · intro hc A B C hn a b c hab hbc hac x y hx hy
    have h := hc hn hab hbc hac (lineMap_mem_segment ℝ A B hx) (lineMap_mem_segment ℝ A C hy)
    rwa [exitAt, fraction_lineMap (ne₁₃_of_not_collinear hn) hy,
      fraction_lineMap (ne₁₂_of_not_collinear hn) hx] at h
  · intro hc A B C hn a b c hab hbc hac Y Z hY hZ
    rw [segment_eq_image_lineMap] at hY hZ
    obtain ⟨x, hx, rfl⟩ := hY
    obtain ⟨y, hy, rfl⟩ := hZ
    rw [exitAt, fraction_lineMap (ne₁₃_of_not_collinear hn) hy,
      fraction_lineMap (ne₁₂_of_not_collinear hn) hx]
    exact hc hn hab hbc hac hx hy

def InteriorTriangleComparison (P : ℝ) (R : SideReading) : Prop :=
  ∀ ⦃A B C : Point⦄, ¬ Collinear ℝ ({A, B, C} : Set Point) →
    ∀ ⦃b c : ℝ⦄, |b| < dist A B → |c - b| < dist B C → |c| < dist A C →
    ∀ ⦃x y : ℝ⦄, x ∈ Ioo 0 1 → y ∈ Ioo 0 1 →
      R (dist A C) 0 c (π - ∠ A B C) y - R (dist A B) 0 b (∠ A C B) x ≤
        P * dist (lineMap A C y) (lineMap A B x)

theorem TriangleComparison.interior (hc : TriangleComparison P R) :
    InteriorTriangleComparison P R := by
  intro A B C hn b c hab hbc hac x y hx hy
  refine triangleComparison_iff_fractions.mp hc hn ?_ hbc.le ?_
    (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
  · simpa only [sub_zero] using hab.le
  · simpa only [sub_zero] using hac.le

theorem readSide_sub_readSide (L M a b c φ ψ x y : ℝ) :
    readSide f M a c ψ y - readSide f L a b φ x =
      readSide f M 0 (c - a) ψ y - readSide f L 0 (b - a) φ x := by
  simp only [readSide, ofNormalized, sub_zero, zero_add, add_sub_add_left_eq_sub]

theorem abs_scaled_label_lt {L : ℝ} (hL : 0 < L) (hb : |b| ≤ L) (hγ : γ ∈ Ioo 0 1) :
    |γ * b| < L := by
  rw [abs_mul, abs_of_pos hγ.1]
  exact (mul_le_mul_of_nonneg_left hb hγ.1.le).trans_lt (mul_lt_of_lt_one_left hL hγ.2)

theorem InteriorTriangleComparison.scaled (hc : InteriorTriangleComparison P R)
    (hn : ¬ Collinear ℝ ({A, B, C} : Set Point))
    (hab : |b| ≤ dist A B) (hbc : |c - b| ≤ dist B C) (hac : |c| ≤ dist A C)
    (hγ : γ ∈ Ioo 0 1) (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    R (dist A C) 0 (γ * c) (π - ∠ A B C) y - R (dist A B) 0 (γ * b) (∠ A C B) x ≤
      P * dist (lineMap A C y) (lineMap A B x) := by
  refine hc hn (abs_scaled_label_lt (dist_pos.mpr (ne₁₂_of_not_collinear hn)) hab hγ) ?_
    (abs_scaled_label_lt (dist_pos.mpr (ne₁₃_of_not_collinear hn)) hac hγ) hx hy
  rw [← mul_sub]
  exact abs_scaled_label_lt (dist_pos.mpr (ne₂₃_of_not_collinear hn)) hbc hγ

theorem ReadingLocallyLipschitz.continuousOn_scaled_readSide (hf : ReadingLocallyLipschitz f)
    {L φ : ℝ} (hL : 0 < L) (hb : |b| ≤ L) (hφ : φ ∈ Ioo 0 π) :
    ContinuousOn (fun p : ℝ × ℝ => readSide f L 0 (p.1 * b) φ p.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1 * b / L, p.2))
      (Icc 0 1 ×ˢ Icc 0 1) (Icc (-1) 1 ×ˢ Icc 0 1) := by
    rintro ⟨γ, z⟩ ⟨hγ, hz⟩
    refine ⟨?_, hz⟩
    change γ * b / L ∈ Icc (-1) 1
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hL, div_le_one hL, abs_mul, abs_of_nonneg hγ.1]
    exact (mul_le_of_le_one_left (abs_nonneg b) hγ.2).trans hb
  simp only [readSide, ofNormalized, sub_zero, zero_add]
  exact ((hf.continuousOn_transverse (mapsTo_readingParam hφ)).comp
    (((continuous_fst.mul_const b).div_const L).prodMk continuous_snd).continuousOn hm).const_mul L

namespace InteriorTriangleComparison

variable (hc : InteriorTriangleComparison P (readSide f)) (hf : ReadingLocallyLipschitz f)
include hc hf

theorem scaled_closed (hn : ¬ Collinear ℝ ({A, B, C} : Set Point))
    (hab : |b| ≤ dist A B) (hbc : |c - b| ≤ dist B C) (hac : |c| ≤ dist A C)
    (hγ : γ ∈ Icc 0 1) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    readSide f (dist A C) 0 (γ * c) (π - ∠ A B C) y -
      readSide f (dist A B) 0 (γ * b) (∠ A C B) x ≤
        P * dist (lineMap A C y) (lineMap A B x) := by
  have hn' : ¬ Collinear ℝ ({A, C, B} : Set Point) := by rwa [pair_comm C B]
  have hin := hf.continuousOn_scaled_readSide (dist_pos.mpr (ne₁₂_of_not_collinear hn)) hab
    ⟨angle_pos_of_not_collinear hn', angle_lt_pi_of_not_collinear hn'⟩
  have hout := hf.continuousOn_scaled_readSide (dist_pos.mpr (ne₁₃_of_not_collinear hn)) hac
    ⟨sub_pos.mpr (angle_lt_pi_of_not_collinear hn), sub_lt_self _ (angle_pos_of_not_collinear hn)⟩
  let U := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hcl : closure U = Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1 := by
    unfold U
    rw [closure_prod_eq, closure_prod_eq, closure_Ioo zero_ne_one]
  let F := fun p : ℝ × ℝ × ℝ =>
    readSide f (dist A C) 0 (p.1 * c) (π - ∠ A B C) p.2.2 -
      readSide f (dist A B) 0 (p.1 * b) (∠ A C B) p.2.1
  let G := fun p : ℝ × ℝ × ℝ => P * dist (lineMap A C p.2.2) (lineMap A B p.2.1)
  have hF : ContinuousOn F (closure U) := by
    rw [hcl]
    refine (hout.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn ?_).sub
      (hin.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn ?_)
    · exact fun _ hp => ⟨hp.1, hp.2.2⟩
    · exact fun _ hp => ⟨hp.1, hp.2.1⟩
  have hG : Continuous G := continuous_const.mul
    ((lineMap_continuous.comp continuous_snd.snd).dist (lineMap_continuous.comp continuous_snd.fst))
  have h : ∀ p ∈ U, F p ≤ G p := fun _ hp => hc.scaled hn hab hbc hac hp.1 hp.2.1 hp.2.2
  exact le_on_closure h hF hG.continuousOn (x := (γ, x, y)) (by rw [hcl]; exact ⟨hγ, hx, hy⟩)

theorem triangleComparison : TriangleComparison P (readSide f) := by
  refine triangleComparison_iff_fractions.mpr ?_
  intro A B C hn a b c hab hbc hac x y hx hy
  rw [readSide_sub_readSide]
  have hbc' : |(c - a) - (b - a)| ≤ dist B C := by rwa [sub_sub_sub_cancel_right]
  simpa only [one_mul] using hc.scaled_closed hf hn hab hbc' hac
    (right_mem_Icc.mpr zero_le_one) hx hy

end InteriorTriangleComparison

theorem ReadingLocallyLipschitz.triangleComparison_iff_interior (hf : ReadingLocallyLipschitz f) :
    TriangleComparison P (readSide f) ↔ InteriorTriangleComparison P (readSide f) :=
  ⟨TriangleComparison.interior, fun hc => hc.triangleComparison hf⟩

end DelaunayDirect.TerminalRefinement
