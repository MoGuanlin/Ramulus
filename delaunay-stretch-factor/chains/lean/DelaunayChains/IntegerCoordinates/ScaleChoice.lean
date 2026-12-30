import DelaunayChains.IntegerCoordinates.SideExposure
import DelaunayChains.IntegerCoordinates.StrictFaces

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Filter Topology
open scoped Classical

variable {S X : Finset Pt}

def siteSeparation (S : Finset Pt) : ℝ :=
  ⨅ e : S.offDiag, dist e.val.1 e.val.2

theorem siteSeparation_le_dist {p q : S} (hne : p ≠ q) : siteSeparation S ≤ dist p q := by
  let e : S.offDiag := ⟨(p.val, q.val), Finset.mem_offDiag.mpr
    ⟨p.property, q.property, Subtype.coe_ne_coe.mpr hne⟩⟩
  exact ciInf_le (Set.finite_range (fun e : S.offDiag => dist e.val.1 e.val.2)).bddBelow e

theorem three_le_card_sites (D : DelaunayTriangulation S) : 3 ≤ S.card := by
  obtain ⟨T, ht⟩ := D.nonempty
  exact T.card_vertices.symm.le.trans (Finset.card_le_card (D.vertices_subset T ht))

theorem exists_siteSeparation (D : DelaunayTriangulation S) :
    ∃ p q : S, p ≠ q ∧ dist p q = siteSeparation S := by
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 3)
    (three_le_card_sites D))
  have : Nonempty S.offDiag := ⟨⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hne⟩⟩⟩
  obtain ⟨e, he⟩ := Finite.ciInf_mem (fun e : S.offDiag => dist e.val.1 e.val.2)
  obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp e.property
  exact ⟨⟨_, hu⟩, ⟨_, hv⟩, Subtype.coe_ne_coe.mp huv, he⟩

theorem siteSeparation_pos (D : DelaunayTriangulation S) : 0 < siteSeparation S := by
  obtain ⟨p, q, hne, he⟩ := exists_siteSeparation D
  exact (dist_pos.mpr hne).trans_eq he

def maxDisplacement (π : X → S) : ℝ :=
  ⨆ x : X, dist x.val (π x).val

theorem dist_le_maxDisplacement (π : X → S) (x : X) :
    dist x.val (π x).val ≤ maxDisplacement π :=
  le_ciSup (Set.finite_range (fun z : X => dist z.val (π z).val)).bddAbove x

theorem exists_maxDisplacement (E : DelaunayTriangulation X) (π : X → S) :
    ∃ x : X, dist x.val (π x).val = maxDisplacement π := by
  have : Nonempty X := (Finset.card_pos.mp
    (lt_of_lt_of_le (by decide : 0 < 3) (three_le_card_sites E))).coe_sort
  exact Finite.ciSup_mem (fun x : X => dist x.val (π x).val)

theorem maxDisplacement_nonneg (E : DelaunayTriangulation X) (π : X → S) :
    0 ≤ maxDisplacement π := by
  obtain ⟨x, hx⟩ := exists_maxDisplacement E π
  exact dist_nonneg.trans_eq hx

variable (D : DelaunayTriangulation S) (α : ℝ)

theorem tendsto_maxDisplacement :
    Tendsto (fun k => maxDisplacement (copyProjection D α k)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hb => Eventually.of_forall fun k =>
    hb.trans_le (maxDisplacement_nonneg (roundedDelaunay D α k) _), ?_⟩
  intro ε hε
  have hall : ∀ᶠ k in atTop, ∀ l : copyLabels D, dist (roundedCopy D α k l) l.val.1 < ε := by
    refine eventually_all.mpr fun l => ?_
    exact ((tendsto_roundedCopy D α l).dist tendsto_const_nhds).eventually_lt_const
      (by rwa [dist_self])
  filter_upwards [hall] with k hk
  obtain ⟨x, hx⟩ := exists_maxDisplacement (roundedDelaunay D α k) (copyProjection D α k)
  obtain ⟨l, rfl⟩ := (roundedEquiv D α k).surjective x
  rw [← hx, copyProjection_roundedEquiv, roundedEquiv_val]
  exact hk l

structure ScaleTests (ρ : ℝ) (k : ℕ) : Prop where
  pos : 0 < k
  faces : StrictFaces D α k
  exposure : SideExposure D α k
  displacement : maxDisplacement (copyProjection D α k) < min ρ (siteSeparation S / 4)

variable {D α} {ρ : ℝ}

theorem eventually_scaleTests (h : VelocityConditions D α) (hρ : 0 < ρ) :
    ∀ᶠ k in atTop, ScaleTests D α ρ k := by
  have he := lt_min hρ (div_pos (siteSeparation_pos D) (by norm_num : (0 : ℝ) < 4))
  filter_upwards [eventually_gt_atTop 0, eventually_strictFaces h, eventually_sideExposure h,
    (tendsto_maxDisplacement D α).eventually_lt_const he] with k hk hf hs hd
  exact ⟨hk, hf, hs, hd⟩

theorem exists_first_scale (h : VelocityConditions D α) (hρ : 0 < ρ) :
    ∃ k, IsLeast {j | ScaleTests D α ρ j} k := by
  have hex := (eventually_scaleTests h hρ).exists
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hj => Nat.find_min' hex hj⟩

theorem exists_scaleTests (D : DelaunayTriangulation S) (hρ : 0 < ρ) :
    ∃ α k, VelocityConditions D α ∧ ScaleTests D α ρ k := by
  obtain ⟨α, h⟩ := exists_velocityConditions D
  obtain ⟨k, hk⟩ := exists_first_scale h hρ
  exact ⟨α, k, h, hk.1⟩

end DelaunayChains.IntegerCoordinates
