module

public import DelaunayChains.MaximalChain.CircularOrder
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side Set
open scoped Real

variable {n : ℕ} (C : DiskChain n) (j : Fin n)

def gateSide : Pt →ᵃ[ℝ] ℝ := (C.disk j.castSucc).powerDiff (C.disk j.succ)

theorem gateSide_endpoint (s : Side) : gateSide C j (C.pos (.gate j s)) = 0 := by
  rw [gateSide, Disk.powerDiff_apply, ((C.disk _).power_eq_zero_iff _).mpr (C.gate_on j s).1,
    ((C.disk _).power_eq_zero_iff _).mpr (C.gate_on j s).2, sub_self]

theorem gateSide_zero {p : Pt} (hp : p ∈ C.G j.castSucc.succ) : gateSide C j p = 0 := by
  have h := mem_image_of_mem (gateSide C j) hp
  rwa [DiskChain.G, tag_gate, tag_gate, image_segment, gateSide_endpoint, gateSide_endpoint,
    segment_same, mem_singleton_iff] at h

theorem gateSide_axis {p : Pt} (hp : y p = 0) :
    gateSide C j p = 2 * (x (C.disk j.succ).center - x (C.disk j.castSucc).center) *
      (x p - x (C.contact j.castSucc.succ)) := by
  have h := (C.disk j.castSucc).powerDiff_sub_of_y_eq (C.disk j.succ)
    (hp.trans (C.axis j.castSucc.succ).symm)
  rwa [← gateSide, gateSide_zero C j (C.contact_mem_G _), sub_zero] at h

variable (i : Fin (n + 1)) (hi : i = j.castSucc ∨ i = j.succ)
include hi

theorem gateSide_zero_on_arc (s : Side) {p : Pt} (hp : p ∈ (C.disk i).circle)
    (hs : 0 ≤ s.height p) (hz : gateSide C j p = 0) : p = C.pos (.gate j s) := by
  rw [gateSide, Disk.powerDiff_apply, sub_eq_zero] at hz
  rw [← Disk.power_eq_zero_iff] at hp
  have h : p ∈ (C.disk j.castSucc).circle ∩ (C.disk j.succ).circle := by
    rw [mem_inter_iff, ← Disk.power_eq_zero_iff, ← Disk.power_eq_zero_iff]
    rcases hi with rfl | rfl
    · exact ⟨hp, hz.symm.trans hp⟩
    · exact ⟨hz.trans hp, hp⟩
  rw [C.crossing, mem_insert_iff, mem_singleton_iff] at h
  cases s
  · exact h.resolve_right fun e => (C.straddle j).2.not_ge (e ▸ hs : 0 ≤ y (C.pos (.gate j lower)))
  · exact h.resolve_left fun e => (C.straddle j).1.not_ge (e ▸ neg_nonneg.mp hs)

theorem gateSide_arc (s : Side) {p : Pt} (hp : p ∈ (C.disk i).circle) (hs : 0 ≤ s.height p) :
    (gateSide C j p ≤ 0 ↔ (C.disk i).arcPos s p ≤ (C.disk i).arcPos s (C.pos (.gate j s))) ∧
    (0 ≤ gateSide C j p ↔ (C.disk i).arcPos s (C.pos (.gate j s)) ≤ (C.disk i).arcPos s p) := by
  let O := C.disk i
  let f := fun t => gateSide C j (O.arcPoint s t)
  have hc : Continuous f :=
    (gateSide C j).continuous_of_finiteDimensional.comp (O.continuous_arcPoint s)
  have hon (r) : C.pos (.gate j r) ∈ O.circle := by
    rcases hi with h | h <;> simp only [O, h]
    · exact (C.gate_on j r).1
    · exact (C.gate_on j r).2
  have hne : C.pos (.gate j upper) ≠ C.pos (.gate j lower) :=
    fun h => ((C.straddle j).2.trans (C.straddle j).1).ne' (congrArg y h)
  have hin : C.contact j.castSucc.succ ∈ O.openDisk :=
    openSegment_subset_ball_of_ne (Metric.sphere_subset_closedBall (hon upper))
      (Metric.sphere_subset_closedBall (hon lower)) hne (C.contact_mem j)
  have hw := axis_width C i
  obtain ⟨⟨yl, xl⟩, yr, xr⟩ := O.axis_ends s hw (C.axis _) hin
  have step := mul_pos zero_lt_two (sub_pos.mpr (C.centers j.castSucc_lt_succ))
  have left : f (-O.arcHalfAngle s) ≤ 0 := by
    rw [show f _ = _ from gateSide_axis C j yl]
    exact (mul_neg_of_pos_of_neg step (sub_neg.mpr xl)).le
  have right : 0 ≤ f (O.arcHalfAngle s) := by
    rw [show f _ = _ from gateSide_axis C j yr]
    exact (mul_pos step (sub_pos.mpr xr)).le
  have root {t : ℝ} (ht : t ∈ Icc (-O.arcHalfAngle s) (O.arcHalfAngle s)) (hz : f t = 0) :
      t = O.arcPos s (C.pos (.gate j s)) := by
    have hπ := (abs_le.mpr ht).trans_lt (O.arcHalfAngle_spec s hw).1.2
    have he := gateSide_zero_on_arc C j i hi s (O.arcPoint_mem_circle s t)
      ((O.height_arcPoint_nonneg_iff s hw hπ.le).mpr ht) hz
    rw [← he, O.arcPos_arcPoint s (Ioo_subset_Ioc_self (abs_lt.mp hπ))]
  have ht := (O.arcPos_mem_iff s hw hp).mpr hs
  have he : f (O.arcPos s p) = gateSide C j p := by simp only [f, O.arcPoint_arcPos s hp]
  have neg (h : gateSide C j p ≤ 0) : O.arcPos s p ≤ O.arcPos s (C.pos (.gate j s)) := by
    obtain ⟨t, hmem, hz⟩ := intermediate_value_Icc ht.2 hc.continuousOn ⟨he.trans_le h, right⟩
    exact hmem.1.trans_eq (root ⟨ht.1.trans hmem.1, hmem.2⟩ hz)
  have pos (h : 0 ≤ gateSide C j p) : O.arcPos s (C.pos (.gate j s)) ≤ O.arcPos s p := by
    obtain ⟨t, hmem, hz⟩ := intermediate_value_Icc ht.1 hc.continuousOn ⟨left, h.trans_eq he.symm⟩
    exact (root ⟨hmem.1, hmem.2.trans ht.2⟩ hz).symm.trans_le hmem.2
  have eq (h : O.arcPos s p = O.arcPos s (C.pos (.gate j s))) : gateSide C j p = 0 := by
    rw [O.arcPos_injOn s hp (hon s) h, gateSide_endpoint]
  exact ⟨⟨neg, fun h => le_of_not_gt fun e => e.ne' (eq (h.antisymm (pos e.le)))⟩,
    ⟨pos, fun h => le_of_not_gt fun e => e.ne (eq ((neg e.le).antisymm h))⟩⟩

omit hi

def negativeColumn (f : Pt →ᵃ[ℝ] ℝ) (k : Fin (n + 2)) : Prop :=
  (∀ p ∈ C.G k, f p ≤ 0) ∧
  ∀ p ∈ openSegment ℝ (C.pos (tag k upper)) (C.pos (tag k lower)), f p < 0

private theorem negativeColumn_of_contact (f : Pt →ᵃ[ℝ] ℝ) (k : Fin (n + 2))
    (h : ∀ s, f (C.pos (tag k s)) ≤ 0) (hc : f (C.contact k) < 0) : negativeColumn C f k := by
  have closed (p) (hp : p ∈ C.G k) : f p ≤ 0 := by
    have hm := mem_image_of_mem f hp
    rw [DiskChain.G, image_segment, segment_eq_Icc'] at hm
    exact hm.2.trans (max_le (h upper) (h lower))
  refine ⟨closed, fun p hp => ?_⟩
  have hm := mem_image_of_mem f hp
  rw [image_openSegment] at hm
  by_cases he : f (C.pos (tag k upper)) = f (C.pos (tag k lower))
  · have ht := mem_image_of_mem f (C.contact_mem_G k)
    rw [DiskChain.G, image_segment, he, segment_same, mem_singleton_iff] at ht
    rw [he, openSegment_same, mem_singleton_iff, ← ht] at hm
    exact hm.trans_lt hc
  · rw [openSegment_eq_Ioo' he] at hm
    exact hm.2.trans_le (max_le (h upper) (h lower))

theorem neighboring_gates :
    negativeColumn C (gateSide C j) j.castSucc.castSucc ∧
    negativeColumn C (-gateSide C j) j.succ.succ := by
  have step := mul_pos zero_lt_two (sub_pos.mpr (C.centers j.castSucc_lt_succ))
  constructor
  · apply negativeColumn_of_contact
    · intro s
      apply (gateSide_arc C j _ (Or.inl rfl) s (C.entrance_on _ s) (tag_height C _ s)).1.mpr
      simpa only [tag_gate] using C.ordered j.castSucc s
    · rw [gateSide_axis C j (C.axis _)]
      exact mul_neg_of_pos_of_neg step (sub_neg.mpr (C.contacts j.castSucc.castSucc_lt_succ))
  · apply negativeColumn_of_contact
    · intro s
      apply neg_nonpos.mpr
      apply (gateSide_arc C j _ (Or.inr rfl) s (C.exit_on _ s) (tag_height C _ s)).2.mpr
      simpa only [Fin.castSucc_succ, tag_gate] using C.ordered j.succ s
    · apply neg_neg_of_pos
      rw [gateSide_axis C j (C.axis _)]
      exact mul_pos step (sub_pos.mpr (C.contacts (Fin.strictMono_succ j.castSucc_lt_succ)))

end DelaunayChains.MaximalChain
