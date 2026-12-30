import DelaunayDirect.DirectModel
import DelaunayDirect.EndRegions.LabelBounds

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Real Set

@[mk_iff isClosedState_iff]
structure IsClosedState (s : PhysState) : Prop where
  hφ : s.φ ∈ Icc 0 π
  ht : s.t ∈ Icc 0 π
  hd : |s.e| ≤ sin s.t
  hh : s.h ∈ Icc (cos (s.φ + s.t)) (cos (s.φ - s.t))

def stateOfCoords (x : ℝ × ℝ × ℝ × ℝ) : PhysState :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩

def coordsOfState (s : PhysState) : ℝ × ℝ × ℝ × ℝ := (s.φ, s.t, s.e, s.h)

@[simp] lemma stateOfCoords_coordsOfState (s : PhysState) :
    stateOfCoords (coordsOfState s) = s := rfl

@[simp] lemma coordsOfState_stateOfCoords (x : ℝ × ℝ × ℝ × ℝ) :
    coordsOfState (stateOfCoords x) = x := rfl

def closedDomain : Set (ℝ × ℝ × ℝ × ℝ) := {x | IsClosedState (stateOfCoords x)}

def closedSlice (h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | IsClosedState ⟨x.1, x.2.1, x.2.2, h⟩}

variable {s : PhysState} {h φ t d x : ℝ}

lemma IsClosedState.height (hs : IsClosedState s) : s.h ∈ Icc (-1) 1 :=
  ⟨(neg_one_le_cos _).trans hs.hh.1, hs.hh.2.trans (cos_le_one _)⟩

theorem isClosed_closedDomain : IsClosed closedDomain := by
  simp only [closedDomain, isClosedState_iff, stateOfCoords, mem_Icc, ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop

theorem isCompact_closedDomain : IsCompact closedDomain := by
  have box : IsCompact (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) π ×ˢ
      Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  apply box.of_isClosed_subset isClosed_closedDomain
  intro x (hx : IsClosedState (stateOfCoords x))
  exact ⟨hx.hφ, hx.ht, abs_le.mp (hx.hd.trans (sin_le_one _)), hx.height⟩

private lemma height_le_cos_iff (hh : h ∈ Icc (-1) 1) (hx : x ∈ Icc (-π) π) :
    h ≤ cos x ↔ x ∈ Icc (-(arccos h)) (arccos h) := by
  have he := strictAntiOn_cos.le_iff_ge
    (show arccos h ∈ Icc 0 π from ⟨arccos_nonneg _, arccos_le_pi _⟩)
    (show |x| ∈ Icc 0 π from ⟨abs_nonneg _, abs_le.mpr hx⟩)
  rw [cos_arccos hh.1 hh.2, cos_abs, abs_le] at he
  exact he

private lemma cos_le_height_iff (hh : h ∈ Icc (-1) 1) (hx : x ∈ Icc 0 (2 * π)) :
    cos x ≤ h ↔ x ∈ Icc (arccos h) (2 * π - arccos h) := by
  have he := height_le_cos_iff (h := -h) (x := x - π)
    ⟨by linarith [hh.2], by linarith [hh.1]⟩ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [cos_sub_pi, neg_le_neg_iff, arccos_neg] at he
  rw [he, mem_Icc, mem_Icc]
  constructor <;> rintro ⟨hl, hr⟩ <;> constructor <;> linarith

theorem height_rectangle_iff (hh : h ∈ Icc (-1) 1) :
    (φ ∈ Icc 0 π ∧ t ∈ Icc 0 π ∧ h ∈ Icc (cos (φ + t)) (cos (φ - t))) ↔
    φ - t ∈ Icc (-(arccos h)) (arccos h) ∧ φ + t ∈ Icc (arccos h) (2 * π - arccos h) := by
  have walls (hp : φ ∈ Icc 0 π) (ht : t ∈ Icc 0 π) :=
    and_congr (height_le_cos_iff hh (x := φ - t)
      ⟨by linarith [hp.1, ht.2], by linarith [hp.2, ht.1]⟩)
      (cos_le_height_iff hh (x := φ + t)
        ⟨add_nonneg hp.1 ht.1, by linarith [hp.2, ht.2]⟩)
  constructor
  · rintro ⟨hp, ht, hl, hr⟩
    exact (walls hp ht).mp ⟨hr, hl⟩
  · rintro ⟨hu, hv⟩
    have hp : φ ∈ Icc 0 π := ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
    have ht : t ∈ Icc 0 π := ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩
    exact ⟨hp, ht, And.symm ((walls hp ht).mpr ⟨hu, hv⟩)⟩

lemma IsClosedState.rectangle (hs : IsClosedState s) :
    s.φ - s.t ∈ Icc (-(arccos s.h)) (arccos s.h) ∧
    s.φ + s.t ∈ Icc (arccos s.h) (2 * π - arccos s.h) :=
  (height_rectangle_iff hs.height).mp ⟨hs.hφ, hs.ht, hs.hh⟩

lemma IsClosedState.at_one (hs : IsClosedState s) (hh : s.h = 1) : s.φ = s.t := by
  have hu := hs.rectangle.1
  rw [hh, arccos_one, neg_zero, Icc_self, mem_singleton_iff] at hu
  exact sub_eq_zero.mp hu

lemma IsClosedState.at_neg_one (hs : IsClosedState s) (hh : s.h = -1) : s.φ + s.t = π := by
  have hv := hs.rectangle.2
  rwa [hh, arccos_neg_one, two_mul, add_sub_cancel_right, Icc_self, mem_singleton_iff] at hv

theorem convex_closedSlice (h : ℝ) : Convex ℝ (closedSlice h) := by
  rintro ⟨φ, t, d⟩ (hs : IsClosedState ⟨φ, t, d, h⟩)
    ⟨φ', t', d'⟩ (hs' : IsClosedState ⟨φ', t', d', h⟩) a b ha hb hab
  have hu := (convex_Icc (𝕜 := ℝ) _ _) hs.rectangle.1 hs'.rectangle.1 ha hb hab
  have hv := (convex_Icc (𝕜 := ℝ) _ _) hs.rectangle.2 hs'.rectangle.2 ha hb hab
  simp only [smul_eq_mul] at hu hv
  obtain ⟨hp, ht, hh⟩ :=
    (height_rectangle_iff (φ := a * φ + b * φ') (t := a * t + b * t') hs.height).mpr
      ⟨by rw [add_sub_add_comm, ← mul_sub, ← mul_sub]; exact hu,
       by rw [add_add_add_comm, ← mul_add, ← mul_add]; exact hv⟩
  exact ⟨hp, ht, abs_label_interpolation hs.ht hs'.ht hs.hd hs'.hd ha hb hab, hh⟩

lemma isClosedState_zero_iff :
    IsClosedState ⟨φ, 0, d, h⟩ ↔ φ ∈ Icc 0 π ∧ d = 0 ∧ h = cos φ := by
  simp [isClosedState_iff, pi_pos.le, abs_nonpos_iff]

lemma isClosedState_pi_iff :
    IsClosedState ⟨φ, π, d, h⟩ ↔ φ ∈ Icc 0 π ∧ d = 0 ∧ h = -cos φ := by
  simp [isClosedState_iff, pi_pos.le, abs_nonpos_iff, cos_add_pi, cos_sub_pi]

def exitApex (h : ℝ) : PhysState := ⟨arccos h, 0, 0, h⟩

def entryApex (h : ℝ) : PhysState := ⟨π - arccos h, π, 0, h⟩

lemma exitApex_closed (hh : h ∈ Icc (-1) 1) : IsClosedState (exitApex h) :=
  isClosedState_zero_iff.mpr
    ⟨⟨arccos_nonneg _, arccos_le_pi _⟩, rfl, (cos_arccos hh.1 hh.2).symm⟩

lemma entryApex_closed (hh : h ∈ Icc (-1) 1) : IsClosedState (entryApex h) := by
  refine isClosedState_pi_iff.mpr ⟨⟨sub_nonneg.mpr (arccos_le_pi _),
    sub_le_self _ (arccos_nonneg _)⟩, rfl, ?_⟩
  rw [cos_pi_sub, cos_arccos hh.1 hh.2, neg_neg]

lemma IsClosedState.eq_exitApex (hs : IsClosedState s) (ht : s.t = 0) : s = exitApex s.h := by
  rcases s with ⟨φ, t, d, h⟩
  change t = 0 at ht
  subst t
  obtain ⟨hp, rfl, rfl⟩ := isClosedState_zero_iff.mp hs
  simp only [exitApex, arccos_cos hp.1 hp.2]

lemma IsClosedState.eq_entryApex (hs : IsClosedState s) (ht : s.t = π) : s = entryApex s.h := by
  rcases s with ⟨φ, t, d, h⟩
  change t = π at ht
  subst t
  obtain ⟨hp, rfl, rfl⟩ := isClosedState_pi_iff.mp hs
  simp only [entryApex, arccos_neg, arccos_cos hp.1 hp.2, sub_sub_cancel]

lemma IsClosedState.of_physical (hs : s.IsPhysical) : IsClosedState s := by
  rcases s with ⟨φ, t, d, h⟩
  simp only [PhysState.IsPhysical, PhysState.IsEntry, PhysState.IsExit, PhysState.IsInterior] at hs
  rcases hs with ⟨hp, hq, rfl, hd, hh⟩ | ⟨hp, hq, rfl, hd, hh⟩ | ⟨hp, hq, ht, ht', hd, hl, hr⟩
  · exact isClosedState_pi_iff.mpr ⟨⟨hp.le, hq.le⟩, hd, hh⟩
  · exact isClosedState_zero_iff.mpr ⟨⟨hp.le, hq.le⟩, hd, hh⟩
  · exact ⟨⟨hp.le, hq.le⟩, ⟨ht.le, ht'.le⟩, hd, ⟨hl.le, hr.le⟩⟩

end DelaunayDirect.EndRegions
