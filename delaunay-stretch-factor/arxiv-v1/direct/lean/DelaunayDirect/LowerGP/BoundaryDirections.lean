module

public import DelaunayDirect.LowerGP.FanDirections
public import DelaunayDirect.LowerGP.CoreReflection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set Filter Topology

variable {R : ODERootData} {h : ℝ} {K n : ℕ}

theorem displacement_sub_pi (h φ : ℝ) : displacement h (φ - π) = -displacement h φ := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [displacement, cos_sub_pi, sin_sub_pi]

def Face.HasBearing (h : ℝ) (G : Face Site) (φ : ℝ) : Prop :=
  G.dst.point = G.src.point + displacement h φ

theorem Face.HasBearing.flip {G : Face Site} {φ : ℝ} (hp : G.HasBearing h φ) :
    G.flip.HasBearing h (φ - π) := by
  change G.src.point = G.dst.point + _
  rw [HasBearing] at hp
  rw [hp, displacement_sub_pi, add_neg_cancel_right]

theorem CoreStrip.rightBoundary_sites (S : CoreStrip n) :
    S.rightBoundary.map (fun G => G.map S.edge.site) =
      S.assignedUpper ++ Face.reversePath S.forwardLower := by
  rw [rightBoundary, List.map_append, List.map_cons, forwardLower, Face.reversePath_reversePath]
  rfl

namespace FixedBlocks

variable (F : FixedBlocks R h K) (he : Even K)
    (V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B))
    (hr : F.last.precedingAngle < F.closingAngle)

def rightWord : List ℝ :=
  F.upperBearings ++ (F.lowerBearings he V).reverse.map (fun φ => φ - π)

def leftWord : List ℝ :=
  (F.rightWord he V).reverse.map (fun φ => -(2 * π) - φ)

def boundaryWord : List ℝ := F.rightWord he V ++ F.leftWord he V

theorem rightWord_steps :
    let S := F.rightHalf he V hr
    List.Forall₂ (Face.HasBearing h) (S.rightBoundary.map (fun G => G.map S.edge.site))
      (F.rightWord he V) := by
  intro S
  obtain ⟨hu, hl⟩ := F.rightHalf_steps he V hr
  rw [S.rightBoundary_sites, rightWord, Face.reversePath]
  exact List.rel_append (hu.imp fun _ _ H => H.1)
    (List.rel_map (fun {_ _} H => Face.HasBearing.flip H.1) (List.rel_reverse hl))

theorem boundaryWord_steps :
    let S := F.rightHalf he V hr
    List.Forall₂ (Face.HasBearing h) (S.coreBoundary.map (fun G => G.map S.coreSite))
      (F.boundaryWord he V) := by
  intro S
  have hd := F.rightWord_steps he V hr
  rw [(F.rightHalf_valid he V hr).coreBoundary_sites, boundaryWord, leftWord]
  exact List.rel_append hd
    (List.rel_map (fun {G _} H => G.reflect_displacement H) (List.rel_reverse hd))

namespace ForwardDirections

variable {F he V} (H : F.ForwardDirections he V)
include H

theorem upper_blocks_mem (hK : 0 < K) :
    ∀ φ ∈ F.blockBearings (-1) K le_rfl, φ ∈ Ioo (-1.96) (-0.45) := by
  obtain ⟨tail, heq, hf, ht⟩ := H.upper hK
  rw [upperBearings] at heq
  rw [List.append_cancel_left heq, List.forall_mem_append]
  exact ⟨fun φ hφ => Ioo_subset_Ioo (by norm_num) (by norm_num) (hf φ hφ), ht⟩

theorem upper_mem (hK : 0 < K) :
    ∀ φ ∈ F.upperBearings, φ ∈ Ioo (-1.96) 0 := by
  rw [upperBearings, List.forall_mem_append]
  exact ⟨fun φ hφ => Ioo_subset_Ioo_left (by norm_num)
      (InitialFan.bearings_mem F.mesh le_rfl φ hφ),
    fun φ hφ => Ioo_subset_Ioo_right (by norm_num) (H.upper_blocks_mem hK φ hφ)⟩

theorem lower_mem (hK : 0 < K) :
    ∀ φ ∈ F.lowerBearings he V, φ ∈ Ioo (-0.28) 1.96 := by
  obtain ⟨tail, heq, hf, ht⟩ := H.lower hK
  rw [heq, List.forall_mem_append]
  exact ⟨fun φ hφ => Ioo_subset_Ioo_right (by norm_num) (hf φ hφ),
    fun φ hφ => Ioo_subset_Ioo_left (by norm_num) (ht φ hφ)⟩

theorem rightWord_mem (hK : 0 < K) :
    ∀ φ ∈ F.rightWord he V, φ ∈ Ioo (-π - 0.28) 0 := by
  simp only [rightWord, List.forall_mem_append, List.forall_mem_map, List.mem_reverse]
  refine ⟨fun φ hφ => Ioo_subset_Ioo_left (by linarith only [pi_gt_d2])
    (H.upper_mem hK φ hφ), ?_⟩
  intro φ hφ
  obtain ⟨hl, hu⟩ := H.lower_mem hK φ hφ
  exact ⟨by linarith only [hl], by linarith only [hu, pi_gt_d2]⟩

theorem leftWord_mem (hK : 0 < K) :
    ∀ φ ∈ F.leftWord he V, φ ∈ Ioo (-(2 * π)) (-π + 0.28) := by
  simp only [leftWord, List.forall_mem_map, List.mem_reverse]
  intro φ hφ
  obtain ⟨hl, hu⟩ := H.rightWord_mem hK φ hφ
  exact ⟨by linarith only [hu], by linarith only [hl]⟩

theorem boundaryWord_mem (hK : 0 < K) :
    ∀ φ ∈ F.boundaryWord he V, φ ∈ Ioo (-(2 * π)) 0 := by
  rw [boundaryWord, List.forall_mem_append]
  exact ⟨fun φ hφ => Ioo_subset_Ioo_left (by linarith only [pi_gt_d2]) (H.rightWord_mem hK φ hφ),
    fun φ hφ => Ioo_subset_Ioo_right (by linarith only [pi_gt_d2]) (H.leftWord_mem hK φ hφ)⟩

theorem upper_rise (hK : 0 < K) :
    F.upperBearings.Pairwise (fun α β => β - α < 1.51) := by
  have hi := InitialFan.bearings_mem F.mesh le_rfl
  have hblocks := H.upper_blocks_mem hK
  rw [upperBearings, List.pairwise_append]
  refine ⟨(InitialFan.bearings_decreasing F.mesh _).imp ?_,
    List.pairwise_of_forall_mem_list ?_, ?_⟩
  · exact fun hlt => (sub_neg.mpr hlt).trans (by norm_num)
  · intro α ha β hb
    linarith only [(hblocks α ha).1, (hblocks β hb).2]
  · intro α ha β hb
    linarith only [(hi α ha).1, (hblocks β hb).2]

theorem lower_fall (hK : 0 < K) :
    (F.lowerBearings he V).Pairwise (fun α β => α - β < 1.51) := by
  obtain ⟨tail, heq, hf, ht⟩ := H.lower hK
  rw [heq, List.pairwise_append]
  refine ⟨List.pairwise_of_forall_mem_list ?_, List.pairwise_of_forall_mem_list ?_, ?_⟩
  · intro α ha β hb
    linarith only [(hf α ha).2, (hf β hb).1]
  · intro α ha β hb
    linarith only [(ht α ha).2, (ht β hb).1]
  · intro α ha β hb
    linarith only [(hf α ha).2, (ht β hb).1]

theorem rightWord_rise (hK : 0 < K) :
    (F.rightWord he V).Pairwise (fun α β => β - α < 1.51) := by
  rw [rightWord, List.pairwise_append, List.pairwise_map, List.pairwise_reverse]
  refine ⟨H.upper_rise hK, ?_, ?_⟩
  · simpa only [sub_sub_sub_cancel_right] using H.lower_fall hK
  · intro α ha
    simp only [List.forall_mem_map, List.mem_reverse]
    intro β hb
    linarith only [(H.upper_mem hK α ha).1, (H.lower_mem hK β hb).2, pi_gt_d2]

theorem across_halves (hK : 0 < K) {α β : ℝ}
    (ha : α ∈ F.rightWord he V) (hb : β ∈ F.leftWord he V) : β - α < 0.56 := by
  linarith only [(H.rightWord_mem hK α ha).1, (H.leftWord_mem hK β hb).2]

theorem boundaryWord_rise (hK : 0 < K) :
    (F.boundaryWord he V).Pairwise (fun α β => β - α < 1.51) := by
  rw [boundaryWord, List.pairwise_append]
  refine ⟨H.rightWord_rise hK, ?_, fun _ ha _ hb => (H.across_halves hK ha hb).trans
    (by norm_num)⟩
  rw [leftWord, List.pairwise_map, List.pairwise_reverse]
  simpa only [sub_sub_sub_cancel_left] using H.rightWord_rise hK

theorem boundaryWord_pairwise (hK : 0 < K) :
    (F.boundaryWord he V).Pairwise (fun α β => β - α < π / 2) :=
  (H.boundaryWord_rise hK).imp fun hlt => hlt.trans (by linarith only [pi_gt_d2])

end ForwardDirections

end FixedBlocks

end DelaunayDirect.LowerGP
