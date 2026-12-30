import DelaunayChains.LabelExtension.BoundarySites
import DelaunayChains.LabelExtension.FigureContacts
import DelaunayChains.LabelExtension.FigureJoins
import DelaunayChains.LabelExtension.PeriodLabels
import DelaunayChains.LabelExtension.FigureLabels
import DelaunayChains.LabelExtension.GeneratingChords
import DelaunayChains.LabelExtension.PieceSweeps
import DelaunayChains.LabelExtension.SweptOpen
import DelaunayChains.LabelExtension.ClosedSweep
import DelaunayChains.LabelExtension.SweptFrontier

namespace DelaunayChains.LabelExtension

open Set

theorem mem_unitDisk_iff_of_axis {z : Pt} (hx : x z = 0) :
    z ∈ unitDisk.openDisk ↔ |y z| < 1 := by
  rw [← Disk.power_neg_iff, unitDisk_power, sub_neg, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  change x z ^ 2 + y z ^ 2 < 1 ↔ _
  simp [hx]

namespace MainRun

variable {N : LimitFigureBounds} {M : MainRun N} {P : UnitPeriod N} {τ d : Pt} {κ : ℝ}
  {D : Disk} {C : Set Pt} {a b z : Pt}
  (h : P.Tests τ) (hk : PeriodScaleBounds κ) (ho : PlacementBounds M.origin M.scale)
  (hj : P.Joins τ d κ)
include h hk ho

section Disks

include hj

theorem Generator.openDisk_subset_sweptRegion (hg : M.Generator P τ hk.pos D C) :
    D.openDisk ⊆ M.sweptRegion P τ hk.pos := by
  obtain ⟨a, b, hc⟩ := hg.exists_chord
  have hm : midpoint ℝ a b ∈ openSegment ℝ a b := midpoint_mem_openSegment _ _
  have hd : IsPreconnected D.openDisk := (convex_ball _ _).isPreconnected
  refine hd.subset_of_closure_inter_subset (M.isOpen_sweptRegion hk.pos hj)
    ⟨_, (hc.emptyChord h hk ho hj).openSegment_subset_openDisk hm, hc.subset_sweptRegion hm⟩ ?_
  rw [M.closure_sweptRegion h hk ho hj]
  have hclear := (M.generator_contacts h hk ho hj hg).1
  exact fun _ hz => hz.1.resolve_right (hclear.notMem_of_mem_left hz.2)

theorem unitDisk_subset_sweptRegion : unitDisk.openDisk ⊆ M.sweptRegion P τ hk.pos :=
  Generator.openDisk_subset_sweptRegion h hk ho hj .central

end Disks

theorem Chord.same_halfPlane (hc : M.Chord P τ hk.pos D a b) :
    (0 ≤ x a ∧ 0 ≤ x b) ∨ (x a ≤ 0 ∧ x b ≤ 0) := by
  have main (i : RunSite) {s : ℝ} (hs : s ∈ Icc M.run.a M.run.g) : 0 ≤ x (M.run.site i s) := by
    rcases eq_or_ne (M.run.site i s) Central.apex with he | hn
    · rw [he]
      exact le_rfl
    exact (M.arm_x_pos h hk ho (Or.inl (mem_iUnion.mpr ⟨i, s, hs, rfl⟩)) hn).le
  have level (l : ℕ) {w : Pt} (hw : w ∈ P.sites) : 0 ≤ x (M.levelMap τ κ l w) :=
    (M.forward_x_pos h hk ho (UnitPeriod.periodMap_mem_forwardSites l hw)).le
  induction hc with
  | central hs =>
    exact (le_total 0 _).imp (fun hp => ⟨le_rfl, hp⟩) (fun hn => ⟨le_rfl, hn⟩)
  | main hs => exact Or.inl ⟨main .short hs, main .long hs⟩
  | switch l hθ =>
    exact Or.inl ⟨level l (mem_insert ..), level l (mem_insert_of_mem _ (Or.inl ⟨_, hθ, rfl⟩))⟩
  | outgoing l hs =>
    exact Or.inl ⟨level l (P.outgoing_mem_sites .short hs), level l (P.outgoing_mem_sites .long hs)⟩
  | star _ ih =>
    simp only [x_starPt, neg_nonneg, neg_nonpos]
    exact ih.symm

theorem Chord.endpoints_on_axis (hc : M.Chord P τ hk.pos D a b)
    (hz : z ∈ openSegment ℝ a b) (hx : x z = 0) : x a = 0 ∧ x b = 0 := by
  obtain ⟨s, t, hs, ht, _, rfl⟩ := hz
  change s * x a + t * x b = 0 at hx
  have aux {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : s * u + t * v = 0) : u = 0 ∧ v = 0 := by
    rwa [add_eq_zero_iff_of_nonneg (mul_nonneg hs.le hu) (mul_nonneg ht.le hv),
      mul_eq_zero_iff_left hs.ne', mul_eq_zero_iff_left ht.ne'] at he
  rcases hc.same_halfPlane h hk ho with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact aux ha hb hx
  · have hn := aux (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)
      (by rw [mul_neg, mul_neg, ← neg_add, hx, neg_zero])
    simpa only [neg_eq_zero] using hn

include hj

theorem Chord.pair_eq_of_axis (hc : M.Chord P τ hk.pos D a b)
    (hz : z ∈ openSegment ℝ a b) (hx : x z = 0) :
    ({a, b} : Set Pt) = {Central.apex, Central.point 0} := by
  obtain ⟨ha, hb⟩ := hc.endpoints_on_axis h hk ho hz hx
  have he := hc.emptyChord h hk ho hj
  have hab : {a, b} ⊆ M.sites P τ κ ∩ {X | x X = 0} :=
    pair_subset ⟨he.left_mem.1, ha⟩ ⟨he.right_mem.1, hb⟩
  rw [M.sites_inter_axis h hk ho] at hab
  rcases pair_subset_iff.mp hab with ⟨rfl | rfl, rfl | rfl⟩
  · exact (he.ne rfl).elim
  · rfl
  · exact pair_comm _ _
  · exact (he.ne rfl).elim

theorem mem_sweptRegion_iff_of_axis (hx : x z = 0) :
    z ∈ M.sweptRegion P τ hk.pos ↔ |y z| < 1 := by
  rw [← mem_unitDisk_iff_of_axis hx]
  refine ⟨?_, fun hz => unitDisk_subset_sweptRegion h hk ho hj hz⟩
  rintro ⟨D, a, b, hc, hz⟩
  rw [openSegment_eq_of_pair_eq (hc.pair_eq_of_axis h hk ho hj hz hx)] at hz
  have hd : M.Chord P τ hk.pos unitDisk Central.apex (Central.point 0) :=
    .central (Central.zero_mem_interval N)
  exact (hd.emptyChord h hk ho hj).openSegment_subset_openDisk hz

end MainRun
end DelaunayChains.LabelExtension
