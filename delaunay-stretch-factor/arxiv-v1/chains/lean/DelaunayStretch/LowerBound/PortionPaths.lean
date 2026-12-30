module

public import DelaunayStretch.LowerBound.ExcursionLabels
public import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set Side

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R) (hn : 0 < n)
  {s : Side} {a b : Pt}

section Subpath

variable (ha : a ∈ fullRail C n s) (hb : b ∈ fullRail C n s)

def railSubpath : Path a b where
  toFun t := railParam C hn s (Icc.convexComb ((railParam C hn s).symm ⟨a, ha⟩)
    ((railParam C hn s).symm ⟨b, hb⟩) t)
  continuous_toFun := continuous_subtypeVal.comp
    ((railParam C hn s).continuous.comp (Icc.continuous_convexComb _ _))
  source' := by simp
  target' := by simp

theorem railLabel_comp_railSubpath :
    railLabel C n ∘ railSubpath C hn ha hb =
      Path.segment (railLabel C n a) (railLabel C n b) := by
  funext t
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]
  exact railLabel_railParam C hn s (Icc.convexComb ((railParam C hn s).symm ⟨a, ha⟩)
    ((railParam C hn s).symm ⟨b, hb⟩) t)

theorem range_railSubpath (hle : railLabel C n a ≤ railLabel C n b) :
    range (railSubpath C hn ha hb) =
      railLabel C n ⁻¹' Icc (railLabel C n a) (railLabel C n b) ∩ fullRail C n s := by
  have hsub : range (railSubpath C hn ha hb) ⊆ fullRail C n s :=
    range_subset_iff.mpr fun _ => (railParam C hn s _).property
  rw [← segment_eq_Icc hle, ← Path.range_segment, ← railLabel_comp_railSubpath C hn ha hb,
    range_comp, (railLabel_bijOn C hn s).injOn.preimage_image_inter hsub]

end Subpath

theorem rightRail_subset_fullRail (n : ℕ) (s : Side) : rightRail C n s ⊆ fullRail C n s :=
  subset_union_right

include hn in
theorem railLabel_bijOn_rightPrefix (hb : b ∈ rightRail C n s) :
    BijOn (railLabel C n) (rightPrefix C n s b)
      (Icc (railLabel C n (rootStart R s)) (railLabel C n b)) := by
  have hs : rightRail C n s ⊆ railCurve C n :=
    (rightRail_subset_fullRail C n s).trans (fullRail_subset_railCurve C n s)
  refine ⟨fun _ hp => ⟨(rootStart_mem_rightPrefix C hn hp.1).2, hp.2⟩,
    (railLabel_bijOn C hn s).injOn.mono (fun _ hp => Or.inr hp.1), ?_⟩
  have h := (isPathConnected_rightRail C n s).isConnected.isPreconnected.intermediate_value
    (rootStart_mem_rightRail C n s) hb ((continuousOn_railLabel C hn).mono hs)
  intro t ht
  obtain ⟨p, hp, rfl⟩ := h ht
  exact ⟨p, ⟨hp, ht.2⟩, rfl⟩

def rightPrefixPath (s : Side) : Path (rootStart R s) (rightSupport C hn s) :=
  railSubpath C hn (rightRail_subset_fullRail C n s (rootStart_mem_rightRail C n s))
    (rightRail_subset_fullRail C n s (rightSupport_mem_rightRail C hn s))

def supportTailPath (s : Side) : Path (rightSupport C hn s) (rightTerminal R n) :=
  railSubpath C hn (rightRail_subset_fullRail C n s (rightSupport_mem_rightRail C hn s))
    (rightRail_subset_fullRail C n s (rightTerminal_mem_rightRail C n s))

theorem range_rightPrefixPath (s : Side) :
    range (rightPrefixPath C hn s) = rightPrefix C n s (rightSupport C hn s) := by
  have hb := rightSupport_mem_rightRail C hn s
  rw [rightPrefixPath, range_railSubpath C hn _ _ (rootStart_mem_rightPrefix C hn hb).2,
    ← (railLabel_bijOn_rightPrefix C hn hb).image_eq]
  exact (railLabel_bijOn C hn s).injOn.preimage_image_inter (fun _ h => Or.inr h.1)

theorem range_supportTailPath (s : Side) :
    range (supportTailPath C hn s) = supportTail C hn s := by
  rw [supportTailPath, range_railSubpath C hn _ _ (rightTerminal_mem_supportTail C hn s).2,
    railLabel_rightTerminal C hn, ← (railLabel_bijOn_supportTail C hn s).image_eq]
  exact (railLabel_bijOn C hn s).injOn.preimage_image_inter (fun _ h => Or.inr h.1)

def rightTerminalPath : Path (rightSupport C hn lower) (rightSupport C hn upper) :=
  (supportTailPath C hn lower).trans (supportTailPath C hn upper).symm

theorem range_rightTerminalPath : range (rightTerminalPath C hn) = rightTerminalPortion C hn := by
  rw [rightTerminalPath, Path.trans_range, Path.symm_range, range_supportTailPath,
    range_supportTailPath, union_comm]
  rfl

def centralBottomPath : Path (mirrorPoint (rightSupport C hn lower)) (rightSupport C hn lower) :=
  (((rightPrefixPath C hn lower).symm.map mirrorPoint_isometry.continuous).cast
    rfl (mirror_rootStart R lower).symm).trans (rightPrefixPath C hn lower)

theorem range_centralBottomPath : range (centralBottomPath C hn) = centralBottom C hn := by
  rw [centralBottomPath, Path.trans_range, Path.cast_coe, Path.map_coe, range_comp,
    Path.symm_range, range_rightPrefixPath]
  rfl

def railPortionPath : (i : Fin 5) → Path (supportPoint C hn (i + 1)) (supportPoint C hn i)
  | 0 => (rightPrefixPath C hn upper).symm.cast rfl (rootStart_upper R).symm
  | 1 => rightTerminalPath C hn
  | 2 => centralBottomPath C hn
  | 3 => (rightTerminalPath C hn).symm.map mirrorPoint_isometry.continuous
  | 4 => ((rightPrefixPath C hn upper).map mirrorPoint_isometry.continuous).cast
      ((rootStart_upper R).symm.trans (mirror_rootStart R upper).symm) rfl

theorem range_railPortionPath (i : Fin 5) :
    range (railPortionPath C hn i) = railPortion C hn i := by
  fin_cases i
  · exact (Path.symm_range _).trans (range_rightPrefixPath C hn upper)
  · exact range_rightTerminalPath C hn
  · exact range_centralBottomPath C hn
  · exact (range_comp mirrorPoint (rightTerminalPath C hn).symm).trans
      (congrArg (image mirrorPoint) ((Path.symm_range _).trans (range_rightTerminalPath C hn)))
  · exact (range_comp mirrorPoint (rightPrefixPath C hn upper)).trans
      (congrArg (image mirrorPoint) (range_rightPrefixPath C hn upper))

def truncatedRayPath (i : Fin 5) : Path (supportPoint C hn i) (rayTip C hn i) :=
  Path.segment _ _

theorem range_truncatedRayPath (i : Fin 5) :
    range (truncatedRayPath C hn i) = truncatedRay C hn i :=
  (Path.range_segment _ _).trans (truncatedRay_eq_segment C hn i).symm

def excursionPortionPath (i : Fin 5) : Path (rayTip C hn (i + 1)) (rayTip C hn i) :=
  (truncatedRayPath C hn (i + 1)).symm.trans
    ((railPortionPath C hn i).trans (truncatedRayPath C hn i))

theorem range_excursionPortionPath (i : Fin 5) :
    range (excursionPortionPath C hn i) = excursionPortion C hn i := by
  rw [excursionPortionPath, Path.trans_range, Path.symm_range, Path.trans_range,
    range_truncatedRayPath, range_railPortionPath, range_truncatedRayPath, union_comm,
    excursionPortion_eq]

end DelaunayStretch.LowerBound.TwoWingChain
