module

public import DelaunayStretch.LowerBound.HexSites
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Set AffineSubspace
open scoped InnerProductSpace

namespace ParabolicLift

def lift (p : Pt) : Pt × ℝ := (p, ‖p‖ ^ 2)

theorem fst_image_lift (X : Set Pt) : Prod.fst '' (lift '' X) = X := by
  rw [image_image]
  exact image_id X

def plane (o : Pt) (c : ℝ) : Pt →ᵃ[ℝ] ℝ :=
  (2 : ℝ) • (innerₗ Pt o).toAffineMap + AffineMap.const ℝ Pt c

theorem plane_apply (o : Pt) (c : ℝ) (p : Pt) : plane o c p = 2 * ⟪o, p⟫_ℝ + c := rfl

theorem exists_plane (f : Pt →ᵃ[ℝ] ℝ) : ∃ o c, f = plane o c := by
  let v := (InnerProductSpace.toDual ℝ Pt).symm (LinearMap.toContinuousLinearMap f.linear)
  refine ⟨(1 / 2 : ℝ) • v, f 0, ?_⟩
  ext p
  have hv : ⟪v, p⟫_ℝ = f.linear p := InnerProductSpace.toDual_symm_apply
  rw [plane_apply, real_inner_smul_left, hv, f.decomp', Pi.sub_apply]
  ring

theorem height_sub_plane (o p : Pt) (c : ℝ) :
    (lift p).2 - plane o c p = dist p o ^ 2 - (‖o‖ ^ 2 + c) := by
  rw [plane_apply, dist_eq_norm, norm_sub_sq_real, real_inner_comm p o]
  dsimp only [lift]
  ring

theorem affineSpan_eq_top_of_noncollinear {X : Set Pt} (hX : ¬Collinear ℝ X) :
    affineSpan ℝ X = ⊤ := by
  rw [affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial]
  by_contra h
  have hd := Submodule.finrank_lt h
  rw [finrank_euclideanSpace_fin] at hd
  exact hX (collinear_iff_finrank_le_one.mpr (Nat.le_of_lt_succ hd))

theorem cospherical_of_on_plane {X : Set Pt} {f : Pt →ᵃ[ℝ] ℝ}
    (h : ∀ p ∈ X, (lift p).2 = f p) : EuclideanGeometry.Cospherical X := by
  obtain ⟨o, c, rfl⟩ := exists_plane f
  refine ⟨o, Real.sqrt (‖o‖ ^ 2 + c), fun p hp => ?_⟩
  have he := height_sub_plane o p c
  rw [h p hp, sub_self, eq_comm, sub_eq_zero] at he
  rw [← he, Real.sqrt_sq dist_nonneg]

theorem vertical_mem_vectorSpan {X : Set Pt} (hX : ¬EuclideanGeometry.Cospherical X) :
    ((0, 1) : Pt × ℝ) ∈ vectorSpan ℝ (lift '' X) := by
  obtain ⟨a, ha⟩ : X.Nonempty := by
    by_contra! he
    exact hX ⟨0, 0, by simp [he]⟩
  by_contra hv
  obtain ⟨L, hL, hk⟩ := Submodule.exists_le_ker_of_notMem hv
  let F := L.comp (LinearMap.inl ℝ Pt ℝ)
  let f := (L (0, 1))⁻¹ • (AffineMap.const ℝ Pt (L (lift a)) - F.toAffineMap)
  apply hX
  apply cospherical_of_on_plane (f := f)
  intro p hp
  have he := LinearMap.mem_ker.mp (hk (vsub_mem_vectorSpan ℝ
    (mem_image_of_mem lift hp) (mem_image_of_mem lift ha)))
  rw [vsub_eq_sub, map_sub, sub_eq_zero] at he
  have hd : lift p = (p, 0) + ‖p‖ ^ 2 • ((0, 1) : Pt × ℝ) := by
    ext <;> simp [lift]
  change ‖p‖ ^ 2 = (L (0, 1))⁻¹ * (L (lift a) - L (p, 0))
  rw [← he, hd, map_add, map_smul, smul_eq_mul, add_sub_cancel_left,
    mul_comm (‖p‖ ^ 2), inv_mul_cancel_left₀ hL]

theorem affineSpan_lift_eq_top {X : Set Pt} (hn : ¬Collinear ℝ X)
    (hc : ¬EuclideanGeometry.Cospherical X) : affineSpan ℝ (lift '' X) = ⊤ := by
  rw [affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial]
  let V := vectorSpan ℝ (lift '' X)
  let π₁ : Pt × ℝ →ᵃ[ℝ] Pt := AffineMap.fst
  have hmap : V.map π₁.linear = ⊤ := by
    unfold V
    rw [π₁.map_vectorSpan, AffineMap.coe_fst, fst_image_lift]
    exact vectorSpan_eq_top_of_affineSpan_eq_top ℝ Pt Pt (affineSpan_eq_top_of_noncollinear hn)
  apply top_unique
  rintro ⟨p, z⟩ _
  obtain ⟨⟨q, t⟩, ht, hq⟩ := Submodule.mem_map.mp (show p ∈ V.map π₁.linear by simp [hmap])
  change q = p at hq
  subst q
  have h := V.add_mem ht (V.smul_mem (z - t) (vertical_mem_vectorSpan hc))
  have he : (p, t) + (z - t) • ((0, 1) : Pt × ℝ) = (p, z) := by
    ext <;> simp
  rwa [he] at h

def hull (S : Finset Pt) : Set (Pt × ℝ) := convexHull ℝ (lift '' (S : Set Pt))

def IsBelow (S : Finset Pt) (f : Pt →ᵃ[ℝ] ℝ) : Prop :=
  ∀ p ∈ S, f p ≤ (lift p).2

def contacts (S : Finset Pt) (f : Pt →ᵃ[ℝ] ℝ) : Set Pt :=
  {p ∈ (S : Set Pt) | (lift p).2 = f p}

def cut (S : Finset Pt) (f : Pt →ᵃ[ℝ] ℝ) : Set (Pt × ℝ) :=
  {z ∈ hull S | z.2 = f z.1}

variable {S : Finset Pt} {f g : Pt →ᵃ[ℝ] ℝ} {p : Pt} {z : Pt × ℝ}

theorem lift_mem_hull (hp : p ∈ S) : lift p ∈ hull S :=
  subset_convexHull ℝ _ (mem_image_of_mem lift hp)

theorem lift_mem_cut (hp : p ∈ contacts S f) : lift p ∈ cut S f :=
  ⟨lift_mem_hull hp.1, hp.2⟩

theorem contacts_finite (S : Finset Pt) (f : Pt →ᵃ[ℝ] ℝ) : (contacts S f).Finite :=
  S.finite_toSet.subset fun _ hp => hp.1

theorem IsBelow.le_on_hull (h : IsBelow S f) (hz : z ∈ hull S) : f z.1 ≤ z.2 := by
  let d : Pt × ℝ →ᵃ[ℝ] ℝ := f.comp AffineMap.fst - AffineMap.snd
  have hle : hull S ⊆ d ⁻¹' Iic 0 := by
    apply convexHull_min _ (Convex.affine_preimage d (convex_Iic 0))
    rintro _ ⟨p, hp, rfl⟩
    exact sub_nonpos.mpr (h p hp)
  exact sub_nonpos.mp (hle hz)

theorem IsBelow.isExposed_cut (h : IsBelow S f) : IsExposed ℝ (hull S) (cut S f) := by
  rintro ⟨w, hw, hw'⟩
  let L := f.linear.comp (LinearMap.fst ℝ Pt ℝ) - LinearMap.snd ℝ Pt ℝ
  have he (z : Pt × ℝ) : L z = f z.1 - z.2 - f 0 := by
    change f.linear z.1 - z.2 = _
    rw [f.decomp', Pi.sub_apply, sub_right_comm]
  refine ⟨LinearMap.toContinuousLinearMap L, ?_⟩
  change cut S f = {x ∈ hull S | ∀ y ∈ hull S, L y ≤ L x}
  simp only [he, sub_le_sub_iff_right]
  ext x
  refine and_congr_right fun hx => ⟨fun hx' y hy => ?_, fun hmax => ?_⟩
  · rw [hx', sub_self]
    exact sub_nonpos.mpr (h.le_on_hull hy)
  · have hle := hmax w hw
    rw [hw', sub_self] at hle
    exact (sub_nonneg.mp hle).antisymm (h.le_on_hull hx)

theorem IsBelow.cut_eq (h : IsBelow S f) :
    cut S f = convexHull ℝ (lift '' contacts S f) := by
  have hA : Convex ℝ (hull S) := convex_convexHull ℝ _
  have he := h.isExposed_cut.isExtreme
  refine Subset.antisymm ?_ (convexHull_min (image_subset_iff.mpr fun _ hp =>
    lift_mem_cut hp) (h.isExposed_cut.convex hA))
  have hkeep : hull S ⊆ {z ∈ hull S | z ∈ cut S f → z ∈ convexHull ℝ (lift '' contacts S f)} := by
    refine convexHull_min ?_ (convex_iff_openSegment_subset.mpr ?_)
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨lift_mem_hull hp, fun hz => subset_convexHull ℝ _ ⟨p, ⟨hp, hz.2⟩, rfl⟩⟩
    · rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ z hz
      exact ⟨hA.openSegment_subset hx hy hz, fun hc =>
        (convex_convexHull ℝ _).openSegment_subset
          (hx' (he.left_mem_of_mem_openSegment hx hy hc hz))
          (hy' (he.right_mem_of_mem_openSegment hx hy hc hz)) hz⟩
  exact fun _ hz => (hkeep hz.1).2 hz

theorem IsBelow.project_cut (h : IsBelow S f) :
    Prod.fst '' cut S f = convexHull ℝ (contacts S f) := by
  rw [h.cut_eq, ← AffineMap.coe_fst (k := ℝ), AffineMap.image_convexHull,
    AffineMap.coe_fst, fst_image_lift]

def IsLowerFacet (S : Finset Pt) (f : Pt →ᵃ[ℝ] ℝ) : Prop :=
  IsBelow S f ∧ affineSpan ℝ (Prod.fst '' cut S f) = ⊤

theorem IsLowerFacet.three_le_ncard_contacts (h : IsLowerFacet S f) :
    3 ≤ (contacts S f).ncard := by
  have hs := h.2
  rw [h.1.project_cut, affineSpan_convexHull] at hs
  let _ := (contacts_finite S f).fintype
  let _ := (nonempty_of_affineSpan_eq_top ℝ Pt Pt hs).to_subtype
  have hd := finrank_vectorSpan_range_add_one_le ℝ ((↑) : contacts S f → Pt)
  rw [Subtype.range_coe, vectorSpan_eq_top_of_affineSpan_eq_top ℝ Pt Pt hs, finrank_top,
    finrank_euclideanSpace_fin, fintypeCard_eq_ncard] at hd
  exact hd

theorem isLowerFacet_iff :
    IsLowerFacet S f ↔ IsBelow S f ∧ 3 ≤ (contacts S f).ncard := by
  refine ⟨fun h => ⟨h.1, h.three_le_ncard_contacts⟩, ?_⟩
  rintro ⟨h, hc⟩
  refine ⟨h, ?_⟩
  rw [h.project_cut, affineSpan_convexHull]
  apply affineSpan_eq_top_of_noncollinear
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (two_lt_ncard_iff (contacts_finite S f)).mp hc
  have hsub : ({a, b, c} : Set Pt) ⊆ contacts S f :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have hs : EuclideanGeometry.Cospherical {a, b, c} :=
    cospherical_of_on_plane (f := f) fun _ hp => (hsub hp).2
  exact fun hl => affineIndependent_iff_not_collinear_set.mp
    (hs.affineIndependent_of_ne hab hac hbc) (hl.subset hsub)

def diskPlane (O : Disk) : Pt →ᵃ[ℝ] ℝ := plane O.center (O.radius ^ 2 - ‖O.center‖ ^ 2)

theorem height_sub_diskPlane (O : Disk) (p : Pt) :
    (lift p).2 - diskPlane O p = O.power p := by
  rw [diskPlane, height_sub_plane, add_sub_cancel, Disk.power]

theorem contacts_diskPlane (S : Finset Pt) (O : Disk) :
    contacts S (diskPlane O) = O.boundarySites S := by
  ext p
  exact and_congr_right fun _ => by
    rw [← sub_eq_zero, height_sub_diskPlane, O.power_eq_zero_iff]

theorem isBelow_diskPlane_iff {O : Disk} :
    IsBelow S (diskPlane O) ↔ Disjoint O.openDisk (S : Set Pt) := by
  have hneg (p : Pt) : (lift p).2 < diskPlane O p ↔ p ∈ O.openDisk := by
    rw [← sub_neg, height_sub_diskPlane, O.power_neg_iff]
  exact ⟨fun h => disjoint_left.mpr fun p hp hs => (h p hs).not_gt ((hneg p).mpr hp),
    fun h p hp => le_of_not_gt fun hlt => disjoint_left.mp h ((hneg p).mp hlt) hp⟩

theorem isLowerFacet_diskPlane_iff {O : Disk} :
    IsLowerFacet S (diskPlane O) ↔
      Disjoint O.openDisk (S : Set Pt) ∧ 3 ≤ (O.boundarySites S).ncard := by
  rw [isLowerFacet_iff, isBelow_diskPlane_iff, contacts_diskPlane]

theorem project_cut_diskPlane {O : Disk} (h : Disjoint O.openDisk (S : Set Pt)) :
    Prod.fst '' cut S (diskPlane O) = O.face S := by
  rw [(isBelow_diskPlane_iff.mpr h).project_cut, contacts_diskPlane, Disk.face]

theorem exists_diskPlane_of_one_lt_ncard_contacts (h : 1 < (contacts S f).ncard) :
    ∃ O : Disk, f = diskPlane O := by
  obtain ⟨o, c, rfl⟩ := exists_plane f
  obtain ⟨p, hp, hne⟩ := exists_ne_of_one_lt_ncard h o
  have he := height_sub_plane o p c
  rw [hp.2, sub_self, eq_comm, sub_eq_zero] at he
  refine ⟨⟨o, dist p o, dist_pos.mpr hne⟩, congrArg (plane o) ?_⟩
  rw [he, add_sub_cancel_left]

theorem IsLowerFacet.exists_unique_disk (h : IsLowerFacet S f) :
    ∃! O : Disk, f = diskPlane O ∧ Disjoint O.openDisk (S : Set Pt) ∧
      contacts S f = O.boundarySites S ∧ Prod.fst '' cut S f = O.face S := by
  have hcard := h.three_le_ncard_contacts
  obtain ⟨O, rfl⟩ := exists_diskPlane_of_one_lt_ncard_contacts (S := S) (f := f)
    (lt_of_lt_of_le (by decide : 1 < 3) hcard)
  have he := isBelow_diskPlane_iff.mp h.1
  refine ⟨O, ⟨rfl, he, contacts_diskPlane S O, project_cut_diskPlane he⟩, ?_⟩
  rintro O' ⟨_, _, hO', _⟩
  by_contra hne
  have both {p : Pt} (hp : p ∈ contacts S (diskPlane O)) : p ∈ O'.circle ∩ O.circle :=
    ⟨(show p ∈ O'.boundarySites S from hO' ▸ hp).2,
      (show p ∈ O.boundarySites S from contacts_diskPlane S O ▸ hp).2⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (two_lt_ncard_iff (contacts_finite S _)).mp hcard
  exact (Disk.eq_or_eq_of_mem_circles hne hab (both ha) (both hb) (both hc)).elim hac.symm hbc.symm

end ParabolicLift

namespace LowerBound.TwoWingChain
open ParabolicLift

variable {R : ODERootData} (C : LowerNumericCertificate R) {n m : ℕ}

theorem affineSpan_lift_hexSites (hn : 0 < n) (hm : 2 ≤ m) :
    affineSpan ℝ (lift '' (hexSites C n m : Set Pt)) = ⊤ :=
  affineSpan_lift_eq_top (hexSites_noncollinear C n hm) (hexSites_not_cospherical C hn hm)

theorem isLowerFacet_occurrence (hn : 0 < n) (hm : 2 ≤ m)
    (a : Fin (wingCount R n + wingCount R n + 1)) :
    IsLowerFacet (hexSites C n m) (diskPlane ((twoWingChain C n).disk a)) := by
  have hm' : 0 < m := by omega
  refine isLowerFacet_diskPlane_iff.mpr ⟨disjoint_openDisk_hexSites C hn hm' a, ?_⟩
  rw [boundarySites_hexSites C hn hm', ncard_coe_finset]
  exact (Nat.succ_le_succ hm).trans (card_circleSamples_ge C hm' a)

end LowerBound.TwoWingChain

end DelaunayStretch
