module

public import DelaunayDirect.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion
open scoped InnerProductSpace

def height (p : Pt) : ℝ := ‖p‖ ^ 2

structure LiftPlane where
  c : Pt
  a : ℝ

namespace LiftPlane

def eval (L : LiftPlane) (p : Pt) : ℝ := 2 * ⟪L.c, p⟫_ℝ + L.a

def Below (L : LiftPlane) (S : Set Pt) : Prop := ∀ p ∈ S, L.eval p ≤ height p

def contacts (L : LiftPlane) (S : Set Pt) : Set Pt := {p ∈ S | L.eval p = height p}

theorem contacts_subset (L : LiftPlane) (S : Set Pt) : L.contacts S ⊆ S :=
  fun _ hp => hp.1

theorem slack (L : LiftPlane) (p : Pt) :
    height p - L.eval p = dist p L.c ^ 2 - (‖L.c‖ ^ 2 + L.a) := by
  rw [height, eval, dist_eq_norm, norm_sub_sq_real, real_inner_comm p L.c]
  ring

theorem nearest {S : Set Pt} {L : LiftPlane} (hL : L.Below S) {p : Pt}
    (hp : p ∈ L.contacts S) {q : Pt} (hq : q ∈ S) :
    dist p L.c ≤ dist q L.c ∧ (q ∈ L.contacts S ↔ dist q L.c = dist p L.c) := by
  have he := L.slack p
  rw [hp.2, sub_self, eq_comm, sub_eq_zero] at he
  have h := L.slack q
  rw [← he] at h
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, ← sq_eq_sq₀ dist_nonneg dist_nonneg]
  exact ⟨sub_nonneg.mp (h ▸ sub_nonneg.mpr (hL q hq)), by
    rw [← sub_eq_zero, ← h, sub_eq_zero, eq_comm]
    exact ⟨fun hq' => hq'.2, fun hq' => ⟨hq, hq'⟩⟩⟩

theorem contact_disk {S : Set Pt} {L : LiftPlane} (hL : L.Below S) {p q : Pt}
    (hp : p ∈ L.contacts S) (hq : q ∈ L.contacts S) (hpq : p ≠ q) :
    ∃ O : Disk, O.center = L.c ∧ (∀ z ∈ S, z ∉ O.openDisk) ∧ L.contacts S = S ∩ O.circle := by
  have hr : 0 < dist p L.c := by
    refine dist_pos.mpr fun he => hpq (he.trans (dist_eq_zero.mp ?_).symm)
    exact ((nearest hL hp hq.1).2.mp hq).trans (dist_eq_zero.mpr he)
  let O : Disk := ⟨L.c, dist p L.c, hr⟩
  refine ⟨O, rfl, fun z hz h => (nearest hL hp hz).1.not_gt ((O.mem_openDisk z).mp h), ?_⟩
  ext z
  exact ⟨fun hz => ⟨hz.1, (O.mem_circle z).mpr ((nearest hL hp hz.1).2.mp hz)⟩,
    fun hz => (nearest hL hp hz.1).2.mpr ((O.mem_circle z).mp hz.2)⟩

theorem triple_noncollinear {S : Set Pt} {L : LiftPlane} (hL : L.Below S) {p q r : Pt}
    (hp : p ∈ L.contacts S) (hq : q ∈ L.contacts S) (hr : r ∈ L.contacts S)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : ¬Collinear ℝ ({p, q, r} : Set Pt) := by
  obtain ⟨O, _, _, he⟩ := contact_disk hL hp hq hpq
  have hc : EuclideanGeometry.Cospherical (L.contacts S) :=
    ⟨O.center, O.radius, fun _ hz => (he.subset hz).2⟩
  exact affineIndependent_iff_not_collinear_set.mp
    (hc.affineIndependent_of_mem_of_ne hp hq hr hpq hpr hqr)

theorem eq_of_three_contacts {S : Set Pt} {L M : LiftPlane} (hL : L.Below S) (hM : M.Below S)
    {p q r : Pt} (hp : p ∈ L.contacts S ∩ M.contacts S) (hq : q ∈ L.contacts S ∩ M.contacts S)
    (hr : r ∈ L.contacts S ∩ M.contacts S) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    L = M := by
  have he : L.c = M.c := by
    by_contra hne
    rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
        finrank_euclideanSpace_fin hne hpq rfl ((nearest hL hp.1 hq.1.1).2.mp hq.1)
        ((nearest hL hp.1 hr.1.1).2.mp hr.1) rfl ((nearest hM hp.2 hq.2.1).2.mp hq.2)
        ((nearest hM hp.2 hr.2.1).2.mp hr.2) with h | h
    · exact hpr h.symm
    · exact hqr h.symm
  have ha := hp.1.2.trans hp.2.2.symm
  rw [eval, eval, he, add_right_inj] at ha
  cases L; cases M; congr

def radial (c : Pt) (r : ℝ) : LiftPlane := ⟨c, r ^ 2 - ‖c‖ ^ 2⟩

theorem radial_slack (c : Pt) (r : ℝ) (p : Pt) :
    height p - (radial c r).eval p = dist p c ^ 2 - r ^ 2 := by
  rw [slack]
  simp [radial]

theorem radial_below_iff (S : Set Pt) (c : Pt) {r : ℝ} (hr : 0 ≤ r) :
    (radial c r).Below S ↔ ∀ p ∈ S, r ≤ dist p c := by
  refine forall₂_congr fun p _ => ?_
  rw [← sub_nonneg, radial_slack, sub_nonneg, sq_le_sq₀ hr dist_nonneg]

theorem mem_radial_contacts (S : Set Pt) (c : Pt) {r : ℝ} (hr : 0 ≤ r) (p : Pt) :
    p ∈ (radial c r).contacts S ↔ p ∈ S ∧ dist p c = r := by
  change p ∈ S ∧ _ ↔ _
  rw [eq_comm, ← sub_eq_zero, radial_slack, sub_eq_zero, sq_eq_sq₀ dist_nonneg hr]

theorem tangent (S : Set Pt) {p : Pt} (hp : p ∈ S) :
    (radial p 0).Below S ∧ (radial p 0).contacts S = {p} := by
  refine ⟨(radial_below_iff S p le_rfl).2 fun _ _ => dist_nonneg, ?_⟩
  ext q
  simp [mem_radial_contacts S p le_rfl]
  exact fun h => h.symm ▸ hp

theorem eval_combo (L : LiftPlane) (p q : Pt) {s t : ℝ} (hst : s + t = 1) :
    L.eval (s • p + t • q) = s * L.eval p + t * L.eval q := by
  simp only [eval, inner_add_right, real_inner_smul_right]
  calc
    _ = 2 * (s * ⟪L.c, p⟫_ℝ + t * ⟪L.c, q⟫_ℝ) + (s + t) * L.a := by rw [hst, one_mul]
    _ = _ := by ring

theorem combo_le {L M : LiftPlane} {p q : Pt} (hp : M.eval p ≤ L.eval p)
    (hq : M.eval q ≤ L.eval q) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    M.eval (s • p + t • q) ≤ L.eval (s • p + t • q) := by
  rw [eval_combo _ _ _ hst, eval_combo _ _ _ hst]
  exact add_le_add (mul_le_mul_of_nonneg_left hp hs) (mul_le_mul_of_nonneg_left hq ht)

theorem eq_of_combo_eq {L M : LiftPlane} {p q : Pt} (hp : M.eval p ≤ L.eval p)
    (hq : M.eval q ≤ L.eval q) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (he : M.eval (s • p + t • q) = L.eval (s • p + t • q)) :
    M.eval p = L.eval p ∧ M.eval q = L.eval q := by
  rw [eval_combo _ _ _ hst, eval_combo _ _ _ hst] at he
  exact ⟨hp.eq_or_lt.resolve_right fun h => he.not_lt (add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left h hs) (mul_le_mul_of_nonneg_left hq ht.le)),
    hq.eq_or_lt.resolve_right fun h => he.not_lt (add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left hp hs.le) (mul_lt_mul_of_pos_left h ht))⟩

theorem compare_on_hull {S A : Set Pt} {L M : LiftPlane} (hA : A ⊆ L.contacts S)
    (hM : M.Below S) {p : Pt} (hp : p ∈ convexHull ℝ A) :
    M.eval p ≤ L.eval p ∧
      (M.eval p = L.eval p → p ∈ convexHull ℝ (A ∩ M.contacts S)) := by
  let U := {q | M.eval q ≤ L.eval q ∧
    (M.eval q = L.eval q → q ∈ convexHull ℝ (A ∩ M.contacts S))}
  suffices convexHull ℝ A ⊆ U from this hp
  apply convexHull_min
  · intro q hq
    obtain ⟨hqS, hqL⟩ := hA hq
    exact ⟨(hM q hqS).trans_eq hqL.symm,
      fun he => subset_convexHull ℝ _ ⟨hq, hqS, he.trans hqL⟩⟩
  · refine convex_iff_forall_pos.mpr ?_
    intro u hu v hv s t hs ht hst
    refine ⟨combo_le hu.1 hv.1 hs.le ht.le hst, fun he => ?_⟩
    obtain ⟨eu, ev⟩ := eq_of_combo_eq hu.1 hv.1 hs ht hst he
    exact convex_convexHull ℝ _ (hu.2 eu) (hv.2 ev) hs.le ht.le hst

theorem hull_inter_contacts {S A : Set Pt} {L M : LiftPlane} (hL : L.Below S)
    (hM : M.Below S) (hA : A ⊆ L.contacts S) :
    convexHull ℝ A ∩ convexHull ℝ (M.contacts S) = convexHull ℝ (A ∩ M.contacts S) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_mono Set.inter_subset_right))
  rintro p ⟨hp, hp'⟩
  obtain ⟨hle, he⟩ := compare_on_hull hA hM hp
  exact he (hle.antisymm (compare_on_hull (Set.Subset.refl _) hL hp').1)

end LiftPlane

theorem triangle_support {S : Finset Pt} (D : DelaunayTriangulation S)
    {T : Triangle} (hT : T ∈ D.triangles) :
    let L := LiftPlane.radial T.circumdisk.center T.circumdisk.radius
    L.Below S ∧ (T.vertices : Set Pt) ⊆ L.contacts S := by
  have hr := T.circumdisk.radius_pos.le
  refine ⟨(LiftPlane.radial_below_iff _ _ hr).mpr ?_, ?_⟩
  · exact fun p hp => le_of_not_gt fun h =>
      D.empty_disk T hT p hp ((T.circumdisk.mem_openDisk p).mpr h)
  · exact fun p hp => (LiftPlane.mem_radial_contacts _ _ hr p).mpr
      ⟨D.vertices_subset T hT hp, (T.circumdisk.mem_circle p).mp (T.on_circle hp)⟩

end DelaunayDirect.GPMotion
