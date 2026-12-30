import DelaunayDirect.EndRegions.HeightRectangle

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

structure IsClosedFace (s r : PhysState) : Prop where
  src : IsClosedState s
  dst : IsClosedState r
  height_eq : s.h = r.h
  width : |r.φ - s.φ| ≤ s.t - r.t

variable {s r : PhysState} {q τ : ℝ}

lemma IsClosedFace.of_physical (hf : IsFaceStep s r) : IsClosedFace s r :=
  ⟨.of_physical hf.1, .of_physical hf.2.1, hf.2.2.1, hf.2.2.2⟩

lemma face_width_iff : |r.φ - s.φ| ≤ s.t - r.t ↔
    s.φ - s.t ≤ r.φ - r.t ∧ r.φ + r.t ≤ s.φ + s.t := by
  rw [abs_le]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

lemma IsClosedFace.uv (hf : IsClosedFace s r) :
    s.φ - s.t ≤ r.φ - r.t ∧ r.φ + r.t ≤ s.φ + s.t :=
  face_width_iff.mp hf.width

lemma IsClosedFace.angle_le (hf : IsClosedFace s r) : r.t ≤ s.t :=
  sub_nonneg.mp ((abs_nonneg _).trans hf.width)

lemma IsClosedFace.eq_of_src_zero (hf : IsClosedFace s r) (ht : s.t = 0) : s = r := by
  have hr := le_antisymm (hf.angle_le.trans_eq ht) hf.dst.ht.1
  exact (hf.src.eq_exitApex ht).trans
    ((congrArg exitApex hf.height_eq).trans (hf.dst.eq_exitApex hr).symm)

lemma IsClosedFace.eq_of_dst_pi (hf : IsClosedFace s r) (ht : r.t = π) : s = r := by
  have hs := le_antisymm hf.src.ht.2 (ht.ge.trans hf.angle_le)
  exact (hf.src.eq_entryApex hs).trans
    ((congrArg entryApex hf.height_eq).trans (hf.dst.eq_entryApex ht).symm)

def facePoint (s r : PhysState) (q : ℝ) : PhysState :=
  ⟨(1 - q) * s.φ + q * r.φ, (1 - q) * s.t + q * r.t, (1 - q) * s.e + q * r.e, s.h⟩

@[simp] lemma facePoint_zero (s r : PhysState) : facePoint s r 0 = s := by
  simp [facePoint]

lemma facePoint_one (hh : s.h = r.h) : facePoint s r 1 = r := by
  simp [facePoint, hh]

lemma continuous_facePoint (s r : PhysState) : Continuous (coordsOfState ∘ facePoint s r) := by
  unfold Function.comp coordsOfState facePoint
  fun_prop

lemma facePoint_alpha (s r : PhysState) (q : ℝ) :
    (facePoint s r q).alpha = (1 - q) * s.alpha + q * r.alpha := by
  simp only [PhysState.alpha, facePoint]
  ring

lemma IsClosedFace.angle_pos (hf : IsClosedFace s r) (ht : 0 < s.t) (hq : q ∈ Ico 0 1) :
    0 < (facePoint s r q).t :=
  add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hq.2) ht) (mul_nonneg hq.1 hf.dst.ht.1)

lemma IsClosedFace.point (hf : IsClosedFace s r) (hq : q ∈ Icc 0 1) :
    IsClosedState (facePoint s r q) := by
  have hs : (s.φ, s.t, s.e) ∈ closedSlice s.h := hf.src
  have hr : (r.φ, r.t, r.e) ∈ closedSlice s.h := by rw [hf.height_eq]; exact hf.dst
  exact convex_closedSlice _ hs hr (sub_nonneg.mpr hq.2) hq.1 (sub_add_cancel _ _)

private lemma abs_increments (x y : ℝ) (hq : q ∈ Icc 0 1) :
    |(1 - q) * x + q * y - x| = q * |y - x| ∧
    |y - ((1 - q) * x + q * y)| = (1 - q) * |y - x| := by
  rw [show (1 - q) * x + q * y - x = q * (y - x) by ring,
    show y - ((1 - q) * x + q * y) = (1 - q) * (y - x) by ring,
    abs_mul, abs_mul, abs_of_nonneg hq.1, abs_of_nonneg (sub_nonneg.mpr hq.2)]
  exact ⟨rfl, rfl⟩

theorem IsClosedFace.split (hf : IsClosedFace s r) (hq : q ∈ Icc 0 1) :
    IsClosedFace s (facePoint s r q) ∧ IsClosedFace (facePoint s r q) r ∧
    |(facePoint s r q).alpha - s.alpha| + |r.alpha - (facePoint s r q).alpha| =
      |r.alpha - s.alpha| := by
  have hm := hf.point hq
  obtain ⟨h₁, h₂⟩ := abs_increments s.φ r.φ hq
  refine ⟨⟨hf.src, hm, rfl, ?_⟩, ⟨hm, hf.dst, hf.height_eq, ?_⟩, ?_⟩
  · exact h₁.trans_le ((mul_le_mul_of_nonneg_left hf.width hq.1).trans_eq
      (by dsimp [facePoint]; ring))
  · exact h₂.trans_le ((mul_le_mul_of_nonneg_left hf.width (sub_nonneg.mpr hq.2)).trans_eq
      (by dsimp [facePoint]; ring))
  · obtain ⟨h₃, h₄⟩ := abs_increments s.alpha r.alpha hq
    rw [facePoint_alpha, h₃, h₄]
    ring

theorem IsClosedFace.split_at (hf : IsClosedFace s r) (hτ : τ ∈ Icc r.t s.t) :
    ∃ m : PhysState, m.t = τ ∧ IsClosedFace s m ∧ IsClosedFace m r ∧
      |m.alpha - s.alpha| + |r.alpha - m.alpha| = |r.alpha - s.alpha| := by
  have hc : Continuous (fun q => (facePoint s r q).t) := (continuous_facePoint s r).snd.fst
  have hmem : τ ∈ Icc (facePoint s r 1).t (facePoint s r 0).t := by
    rwa [facePoint_one hf.height_eq, facePoint_zero]
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn hmem
  exact ⟨_, he, hf.split hq⟩

theorem IsClosedFace.split_at_cuts (hf : IsClosedFace s r) {lo hi : ℝ}
    (hl : r.t ≤ lo) (hm : lo ≤ hi) (hu : hi ≤ s.t) :
    ∃ x y : PhysState, x.t = hi ∧ y.t = lo ∧
      IsClosedFace s x ∧ IsClosedFace x y ∧ IsClosedFace y r ∧
      |x.alpha - s.alpha| + |y.alpha - x.alpha| + |r.alpha - y.alpha| =
        |r.alpha - s.alpha| := by
  obtain ⟨x, hx, hsx, hxr, ha⟩ := hf.split_at ⟨hl.trans hm, hu⟩
  obtain ⟨y, hy, hxy, hyr, hb⟩ := hxr.split_at ⟨hl, hm.trans_eq hx.symm⟩
  exact ⟨x, y, hx, hy, hsx, hxy, hyr, by rw [add_assoc, hb, ha]⟩

end DelaunayDirect.EndRegions
