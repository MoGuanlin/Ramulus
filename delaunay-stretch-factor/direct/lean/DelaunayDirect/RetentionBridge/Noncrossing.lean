module

public import DelaunayDirect.DelaunayCompletion.Determinants
import Mathlib.Tactic.Ring

public noncomputable section
namespace DelaunayDirect.RetentionBridge

open DelaunayCompletion
open scoped InnerProductSpace

private theorem zero_on_generators {s : Set Pt} (f : Pt →ᵃ[ℝ] ℝ)
    (hs : ∀ u ∈ s, 0 ≤ f u) {z : Pt} (hz : z ∈ interior (convexHull ℝ s))
    (hle : f z ≤ 0) : ∀ u ∈ s, f u = 0 := by
  have hhalf : convexHull ℝ s ⊆ f ⁻¹' Set.Ici 0 :=
    convexHull_min (fun u hu => hs u hu) ((convex_Ici _).affine_preimage f)
  have hzero : f z = 0 := le_antisymm hle (hhalf (interior_subset hz))
  intro u hu
  have hlim := AffineMap.lineMap_continuous.tendsto' _ _
    (AffineMap.lineMap_apply_zero (k := ℝ) z u)
  obtain ⟨t, ht, hmem⟩ :=
    (hlim.eventually_mem (mem_interior_iff_mem_nhds.mp hz)).exists_lt
  have h : 0 ≤ f (AffineMap.lineMap z u t) := hhalf hmem
  rw [f.apply_lineMap, AffineMap.lineMap_apply_ring, hzero, mul_zero, zero_add] at h
  exact le_antisymm (nonpos_of_mul_nonneg_right h ht) (hs u hu)

private def powerDifference (O P : Disk) : Pt →ᵃ[ℝ] ℝ where
  toFun q := O.power q - P.power q
  linear := (2 : ℝ) • innerₗ Pt (P.center - O.center)
  map_vadd' q v := by
    change O.power (v + q) - P.power (v + q) =
      2 * ⟪P.center - O.center, v⟫_ℝ + (O.power q - P.power q)
    rw [Disk.power_sub, Disk.power_sub, inner_add_right]
    ring

theorem contacts_on_circle_of_segment_meets_interior {O P : Disk}
    {u v z : Pt} {s : Set Pt} (hu : u ∈ O.circle) (hv : v ∈ O.circle)
    (huP : u ∉ P.openDisk) (hvP : v ∉ P.openDisk)
    (hsP : s ⊆ P.circle) (hsO : ∀ q ∈ s, q ∉ O.openDisk)
    (hseg : z ∈ segment ℝ u v) (hint : z ∈ interior (convexHull ℝ s)) :
    s ⊆ O.circle := by
  let f := powerDifference O P
  have endpoint (q : Pt) (hq : q ∈ O.circle) (hqP : q ∉ P.openDisk) : f q ≤ 0 := by
    change O.power q - P.power q ≤ 0
    rw [(O.power_eq_zero_iff q).mpr hq, sub_nonpos]
    exact le_of_not_gt fun h => hqP ((P.power_neg_iff q).mp h)
  have hedge : segment ℝ u v ⊆ f ⁻¹' Set.Iic 0 :=
    ((convex_Iic _).affine_preimage f).segment_subset (endpoint u hu huP) (endpoint v hv hvP)
  have hcontact (q : Pt) (hq : q ∈ s) : f q = O.power q := by
    change O.power q - P.power q = O.power q
    rw [(P.power_eq_zero_iff q).mpr (hsP hq), sub_zero]
  have hhalf (q : Pt) (hq : q ∈ s) : 0 ≤ f q := by
    rw [hcontact q hq]
    exact le_of_not_gt fun h => hsO q hq ((O.power_neg_iff q).mp h)
  intro q hq
  apply (O.power_eq_zero_iff q).mp
  rw [← hcontact q hq]
  exact zero_on_generators f hhalf hint (hedge hseg) q hq

private def areaAlongEdge (u v : Pt) : Pt →ᵃ[ℝ] ℝ where
  toFun := orient u v
  linear := (x v - x u) • (EuclideanSpace.proj 1).toLinearMap -
    (y v - y u) • (EuclideanSpace.proj 0).toLinearMap
  map_vadd' q w := by
    change orient u v (w + q) =
      (x v - x u) * y w - (y v - y u) * x w + orient u v q
    simp only [orient, x, y, PiLp.add_apply]
    ring

theorem segment_disjoint_interior_triangle {u v w : Pt} (h : orient u v w ≠ 0) :
    Disjoint (segment ℝ u v) (interior (convexHull ℝ ({u, v, w} : Set Pt))) := by
  let f := orient u v w • areaAlongEdge u v
  have hu : f u = 0 := by
    change orient u v w * orient u v u = 0
    simp [orient]
  have hv : f v = 0 := by
    change orient u v w * orient u v v = 0
    simp [orient, mul_comm]
  have hw : 0 < f w := mul_self_pos.mpr h
  have hedge : segment ℝ u v ⊆ f ⁻¹' Set.Iic 0 :=
    ((convex_Iic _).affine_preimage f).segment_subset hu.le hv.le
  have hhalf : ∀ q ∈ ({u, v, w} : Set Pt), 0 ≤ f q := by
    simp [hu, hv, hw.le]
  refine Set.disjoint_left.mpr fun z hz hint => ?_
  exact hw.ne' (zero_on_generators f hhalf hint (hedge hz) w (by simp))

variable {ι : Type*} {p : ι → Pt} {i j k a b c : ι}

theorem circle_contacts_subset_triple (hp : StrictTests p)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {O : Disk} (hi : p i ∈ O.circle) (hj : p j ∈ O.circle) (hk : p k ∈ O.circle) :
    Set.range p ∩ O.circle ⊆ ({p i, p j, p k} : Set Pt) := by
  rintro _ ⟨⟨l, rfl⟩, hl⟩
  by_cases he : i = l ∨ j = l ∨ k = l
  · rcases he with rfl | rfl | rfl <;> simp
  push Not at he
  exfalso
  apply hp.quad i j k l hij hik he.1 hjk he.2.1 he.2.2
  rw [liftDet_eq_neg_power hi hj hk, (O.power_eq_zero_iff _).mpr hl, mul_zero]

theorem segment_disjoint_interior_of_emptyTriples (hp : StrictTests p)
    (hijk : EmptyTriple p i j k) (habc : EmptyTriple p a b c) :
    Disjoint (segment ℝ (p i) (p j))
      (interior (convexHull ℝ ({p a, p b, p c} : Set Pt))) := by
  obtain ⟨hij, hik, hjk, O, hi, hj, hk, hO⟩ := hijk
  obtain ⟨_, _, _, P, ha, hb, hc, hP⟩ := habc
  refine Set.disjoint_left.mpr fun z hz hint => ?_
  have hsites : ({p a, p b, p c} : Set Pt) ⊆ Set.range p := by
    rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Set.mem_range_self a, Set.mem_range_self b, Set.mem_range_self c⟩
  have hcontacts : ({p a, p b, p c} : Set Pt) ⊆ P.circle := by
    rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ha, hb, hc⟩
  have hcircle : ({p a, p b, p c} : Set Pt) ⊆ O.circle := by
    refine contacts_on_circle_of_segment_meets_interior hi hj (hP i) (hP j)
      hcontacts ?_ hz hint
    intro q hq
    obtain ⟨l, rfl⟩ := hsites hq
    exact hO l
  have hsub := (Set.subset_inter hsites hcircle).trans
    (circle_contacts_subset_triple hp hij hik hjk hi hj hk)
  exact Set.disjoint_left.mp (segment_disjoint_interior_triangle (hp.triple i j k hij hik hjk))
    hz (interior_mono (convexHull_mono hsub) hint)

end DelaunayDirect.RetentionBridge
