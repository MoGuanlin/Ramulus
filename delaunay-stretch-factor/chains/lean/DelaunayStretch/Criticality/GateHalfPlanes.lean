module

public import DelaunayStretch.Criticality.AxialIntervals
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open AffineMap Ladder Side Set
open scoped InnerProductSpace

variable {n : ℕ} (C : DiskChain n)

theorem tag_mem_G (k : Fin (n + 2)) (s : Side) : C.pos (tag k s) ∈ C.G k := by
  cases s
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

theorem tag_height_nonneg (k : Fin (n + 2)) (s : Side) : 0 ≤ s.height (C.pos (tag k s)) := by
  cases k using Fin.cases with
  | zero => exact ((s.height_eq_zero_iff _).mpr C.source_axis).ge
  | succ i =>
    cases i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, tag_last]
      exact ((s.height_eq_zero_iff _).mpr C.sink_axis).ge
    | cast j =>
      rw [tag_gate]
      cases s
      · exact (C.straddle j).1.le
      · exact neg_nonneg.mpr (C.straddle j).2.le

theorem center_dist_pos (j : Fin n) :
    0 < dist (C.disk j.succ).center (C.disk j.castSucc).center :=
  dist_pos.mpr fun he => (C.centers j.castSucc_lt_succ).ne (congrArg x he.symm)

theorem inner_center_sub_chord (j : Fin n) :
    ⟪(C.disk j.succ).center - (C.disk j.castSucc).center,
      C.pos (.gate j upper) - C.pos (.gate j lower)⟫_ℝ = 0 := by
  have hz (s : Side) := C.power_sub_eq_inner j (C.pos (.gate j s))
  simp only [((C.disk j.castSucc).power_eq_zero_iff _).mpr (C.gate_on j _).1,
    ((C.disk j.succ).power_eq_zero_iff _).mpr (C.gate_on j _).2, inner_sub_right] at hz
  rw [inner_sub_right]
  linarith only [hz upper, hz lower]

theorem center_sub_eq_dist_smul_normal (j : Fin n) :
    (C.disk j.succ).center - (C.disk j.castSucc).center =
      dist (C.disk j.succ).center (C.disk j.castSucc).center • C.normal j.castSucc.succ := by
  let a := C.pos (.gate j upper)
  let b := C.pos (.gate j lower)
  let v := (C.disk j.succ).center - (C.disk j.castSucc).center
  have hx : 0 < x v := sub_pos.mpr (C.centers j.castSucc_lt_succ)
  have hy : 0 < y a - y b := sub_pos.mpr ((C.straddle j).2.trans (C.straddle j).1)
  let t := x v / (y a - y b)
  have ht : 0 < t := div_pos hx hy
  have he : v = (t * C.g j.castSucc.succ) • C.normal j.castSucc.succ := by
    rw [normal, tag_gate, tag_gate, smul_smul, mul_inv_cancel_right₀ (C.g_pos j).ne']
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨(div_mul_cancel₀ _ hy.ne').symm, ?_⟩)
    change y v = x v / (y a - y b) * (x b - x a)
    have h : ⟪v, a - b⟫_ℝ = 0 := C.inner_center_sub_chord j
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, PiLp.sub_apply] at h
    rw [div_mul_eq_mul_div, eq_div_iff hy.ne']
    unfold x y
    linarith only [h]
  have hn := congrArg norm he
  rw [norm_smul, Real.norm_of_nonneg (mul_pos ht (C.g_pos j)).le, C.norm_normal, mul_one] at hn
  rw [dist_eq_norm]
  change v = ‖v‖ • _
  rw [hn]
  exact he

def gateOffset (j : Fin n) : Pt →ᵃ[ℝ] ℝ :=
  let k := j.castSucc.succ
  (innerₗ Pt (C.normal k)).toAffineMap - AffineMap.const ℝ Pt ⟪C.normal k, C.contact k⟫_ℝ

theorem gateOffset_apply (j : Fin n) (p : Pt) :
    C.gateOffset j p = ⟪C.normal j.castSucc.succ, p - C.contact j.castSucc.succ⟫_ℝ := by
  rw [inner_sub_right]
  rfl

theorem gateOffset_sub (j : Fin n) (p q : Pt) :
    C.gateOffset j p - C.gateOffset j q = ⟪C.normal j.castSucc.succ, p - q⟫_ℝ := by
  rw [gateOffset_apply, gateOffset_apply, ← inner_sub_right, sub_sub_sub_cancel_right]

theorem power_sub_eq_gateOffset (j : Fin n) (p : Pt) :
    (C.disk j.castSucc).power p - (C.disk j.succ).power p =
      2 * dist (C.disk j.succ).center (C.disk j.castSucc).center * C.gateOffset j p := by
  rw [C.power_sub_eq_inner, C.center_sub_eq_dist_smul_normal, real_inner_smul_left,
    C.gateOffset_apply, mul_assoc]

theorem gateOffset_eq_zero_iff (j : Fin n) (p : Pt) :
    C.gateOffset j p = 0 ↔ (C.disk j.castSucc).power p = (C.disk j.succ).power p := by
  rw [iff_comm, ← sub_eq_zero, C.power_sub_eq_gateOffset, mul_eq_zero,
    or_iff_right (mul_pos zero_lt_two (C.center_dist_pos j)).ne']

theorem gateOffset_eq_zero_of_mem_gate (j : Fin n) {p : Pt} (hp : p ∈ C.G j.castSucc.succ) :
    C.gateOffset j p = 0 :=
  (C.gateOffset_eq_zero_iff j p).mpr (C.power_eq_of_mem_gate j hp)

theorem gateOffset_sub_of_y_eq (j : Fin n) {p q : Pt} (hy : y p = y q) :
    C.gateOffset j p - C.gateOffset j q = x (C.normal j.castSucc.succ) * (x p - x q) := by
  rw [gateOffset_sub]
  unfold y at hy
  simp [PiLp.inner_apply, Fin.sum_univ_two, x, hy, mul_comm]

theorem gateOffset_on_axis (j : Fin n) {p : Pt} (hy : y p = 0) :
    C.gateOffset j p = x (C.normal j.castSucc.succ) * (x p - x (C.contact j.castSucc.succ)) := by
  have h := C.gateOffset_sub_of_y_eq j (hy.trans (C.axis j.castSucc.succ).symm)
  rwa [C.gateOffset_eq_zero_of_mem_gate j (C.contact_mem_G _), sub_zero] at h

theorem mem_gate_line_iff (j : Fin n) (p : Pt) :
    p ∈ line[ℝ, C.pos (.gate j upper), C.pos (.gate j lower)] ↔ C.gateOffset j p = 0 := by
  let a := C.pos (.gate j upper)
  let b := C.pos (.gate j lower)
  have hz (t : ℝ) : C.gateOffset j (lineMap a b t) = 0 := by
    have h (s : Side) : C.gateOffset j (C.pos (.gate j s)) = 0 := by
      simpa only [tag_gate] using C.gateOffset_eq_zero_of_mem_gate j (C.tag_mem_G _ s)
    unfold a b
    rw [apply_lineMap, h, h, lineMap_same_apply]
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    exact hz t
  · intro hp
    let t := (y p - y a) / (y b - y a)
    have hy : y (lineMap a b t) = y p := by
      rw [lineMap_apply_module']
      change t * (y b - y a) + y a = y p
      have hne : y b - y a ≠ 0 := (sub_neg.mpr ((C.straddle j).2.trans (C.straddle j).1)).ne
      rw [show t * (y b - y a) = y p - y a from div_mul_cancel₀ _ hne, sub_add_cancel]
    have hx := C.gateOffset_sub_of_y_eq j hy
    rw [hz, hp, sub_zero, eq_comm, mul_eq_zero, or_iff_right (C.normal_x_pos j).ne',
      sub_eq_zero] at hx
    exact ⟨t, PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, hy⟩)⟩

theorem gateOffset_eq_zero_iff_of_mem_circle (j : Fin n) {i : Fin (n + 1)}
    (hi : i = j.castSucc ∨ i = j.succ) (s : Side) {p : Pt}
    (hp : p ∈ (C.disk i).circle) (hs : 0 ≤ s.height p) :
    C.gateOffset j p = 0 ↔ p = C.pos (.gate j s) := by
  rw [gateOffset_eq_zero_iff]
  constructor
  · intro he
    have hm : p ∈ (C.disk j.castSucc).circle ∩ (C.disk j.succ).circle := by
      rw [mem_inter_iff, ← Disk.power_eq_zero_iff, ← Disk.power_eq_zero_iff, he, and_self]
      rcases hi with rfl | rfl
      · exact he.symm.trans (((C.disk _).power_eq_zero_iff p).mpr hp)
      · exact ((C.disk _).power_eq_zero_iff p).mpr hp
    rw [C.crossing, mem_insert_iff, mem_singleton_iff] at hm
    obtain ⟨ha, hb⟩ := C.straddle j
    cases s
    · exact hm.resolve_right fun h => hb.not_ge (h ▸ hs : 0 ≤ y (C.pos (.gate j lower)))
    · exact hm.resolve_left fun h => ha.not_ge (h ▸ neg_nonneg.mp hs)
  · rintro rfl
    rw [((C.disk _).power_eq_zero_iff _).mpr (C.gate_on j s).1,
      ((C.disk _).power_eq_zero_iff _).mpr (C.gate_on j s).2]

private theorem sign_of_unique_zero {f : ℝ → ℝ} {a b c t : ℝ} (hf : Continuous f)
    (ha : f a ≤ 0) (hb : 0 ≤ f b) (hz : ∀ u ∈ Icc a b, f u = 0 → u = c)
    (ht : t ∈ Icc a b) : (f t ≤ 0 ↔ t ≤ c) ∧ (0 ≤ f t ↔ c ≤ t) := by
  have hc : f c = 0 := by
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc (ht.1.trans ht.2) hf.continuousOn ⟨ha, hb⟩
    rwa [← hz u hu he]
  have hl (h : f t ≤ 0) : t ≤ c := by
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc ht.2 hf.continuousOn ⟨h, hb⟩
    exact hu.1.trans_eq (hz u ⟨ht.1.trans hu.1, hu.2⟩ he)
  have hr (h : 0 ≤ f t) : c ≤ t := by
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc ht.1 hf.continuousOn ⟨ha, h⟩
    exact (hz u ⟨hu.1, hu.2.trans ht.2⟩ he).symm.trans_le hu.2
  refine ⟨⟨hl, fun h => le_of_not_gt fun h' => ?_⟩, ⟨hr, fun h => le_of_not_gt fun h' => ?_⟩⟩
  · exact h'.ne' (by rw [h.antisymm (hr h'.le), hc])
  · exact h'.ne (by rw [(hl h'.le).antisymm h, hc])

theorem gateOffset_arc_iff (j : Fin n) {i : Fin (n + 1)} (hi : i = j.castSucc ∨ i = j.succ)
    (s : Side) {p : Pt} (hp : p ∈ (C.disk i).circle) (hs : 0 ≤ s.height p) :
    (C.gateOffset j p ≤ 0 ↔ (C.disk i).arcPos s p ≤ (C.disk i).arcPos s (C.pos (.gate j s))) ∧
    (0 ≤ C.gateOffset j p ↔ (C.disk i).arcPos s (C.pos (.gate j s)) ≤ (C.disk i).arcPos s p) := by
  let O := C.disk i
  have h := C.abs_y_center_lt_radius i
  have hc : C.contact j.castSucc.succ ∈ O.openDisk := by
    rcases hi with rfl | rfl
    · exact (C.contact_interior j).1
    · exact (C.contact_interior j).2
  obtain ⟨⟨hyl, hxl⟩, hyr, hxr⟩ := O.axis_ends s h (C.axis _) hc
  let f := fun t => C.gateOffset j (O.arcPoint s t)
  have hf : Continuous f := by
    unfold f
    simp_rw [gateOffset_apply]
    exact continuous_const.inner ((O.continuous_arcPoint s).sub continuous_const)
  have hl : f (-(O.arcHalfAngle s)) ≤ 0 := by
    rw [show f _ = _ from C.gateOffset_on_axis j hyl]
    exact (mul_neg_of_pos_of_neg (C.normal_x_pos j) (sub_neg.mpr hxl)).le
  have hr : 0 ≤ f (O.arcHalfAngle s) := by
    rw [show f _ = _ from C.gateOffset_on_axis j hyr]
    exact (mul_pos (C.normal_x_pos j) (sub_pos.mpr hxr)).le
  have hz (t : ℝ) (ht : t ∈ Icc (-(O.arcHalfAngle s)) (O.arcHalfAngle s)) (he : f t = 0) :
      t = O.arcPos s (C.pos (.gate j s)) := by
    have htπ := (abs_le.mpr ht).trans_lt (O.arcHalfAngle_spec s h).1.2
    have he' := (C.gateOffset_eq_zero_iff_of_mem_circle j hi s (O.arcPoint_mem_circle s t)
      ((O.height_arcPoint_nonneg_iff s h htπ.le).mpr ht)).mp he
    rw [← he', O.arcPos_arcPoint s (Ioo_subset_Ioc_self (abs_lt.mp htπ))]
  have ht := (O.arcPos_mem_iff s h hp).mpr hs
  simpa only [f, O.arcPoint_arcPos s hp] using sign_of_unique_zero hf hl hr hz ht

def SharedEndpoint (i : Fin (n + 1)) (p : Pt) : Prop :=
  ∃ s : Side, p = C.pos (tag i.castSucc s) ∧ p = C.pos (tag i.succ s)

theorem SharedEndpoint.mem {C : DiskChain n} {i : Fin (n + 1)} {p : Pt}
    (h : C.SharedEndpoint i p) : p ∈ C.G i.castSucc ∩ C.G i.succ := by
  obtain ⟨s, ha, hb⟩ := h
  exact ⟨ha.symm ▸ C.tag_mem_G _ s, hb.symm ▸ C.tag_mem_G _ s⟩

private theorem gate_halfPlane (k : Fin (n + 2)) (f : Pt →ᵃ[ℝ] ℝ)
    (hc : f (C.contact k) < 0) (h : ∀ s, f (C.pos (tag k s)) ≤ 0) {p : Pt} (hp : p ∈ C.G k) :
    f p ≤ 0 ∧ (f p = 0 → ∃ s, p = C.pos (tag k s)) := by
  have hG : C.G k ⊆ f ⁻¹' Iic 0 :=
    (Convex.affine_preimage f (convex_Iic 0)).segment_subset (h upper) (h lower)
  refine ⟨hG hp, fun hz => ?_⟩
  by_contra hn
  have hne (s) : C.pos (tag k s) ≠ p := fun he => hn ⟨s, he.symm⟩
  have ho := mem_openSegment_of_ne_left_right (hne upper) (hne lower) hp
  have he := (Transfer.isExposed_zero_of_nonpos (A := C.G k) f (fun _ hq => hG hq)).isExtreme
  have ha := C.tag_mem_G k upper
  have hb := C.tag_mem_G k lower
  have hzero : C.G k ⊆ f ⁻¹' {0} :=
    (Convex.affine_preimage f (convex_singleton (𝕜 := ℝ) 0)).segment_subset
      (he.left_mem_of_mem_openSegment ha hb ⟨hp, hz⟩ ho).2
      (he.right_mem_of_mem_openSegment ha hb ⟨hp, hz⟩ ho).2
  exact hc.ne (hzero (C.contact_mem_G k))

theorem prev_gate_halfPlane (j : Fin n) {p : Pt} (hp : p ∈ C.G j.castSucc.castSucc) :
    C.gateOffset j p ≤ 0 ∧ (C.gateOffset j p = 0 ↔ C.SharedEndpoint j.castSucc p) := by
  have hc : C.gateOffset j (C.contact j.castSucc.castSucc) < 0 := by
    rw [C.gateOffset_on_axis j (C.axis _)]
    exact mul_neg_of_pos_of_neg (C.normal_x_pos j) (sub_neg.mpr (C.contacts j.castSucc.castSucc_lt_succ))
  have hend (s : Side) : C.gateOffset j (C.pos (tag j.castSucc.castSucc s)) ≤ 0 := by
    apply (C.gateOffset_arc_iff j (Or.inl rfl) s (C.entrance_on _ s) (C.tag_height_nonneg _ s)).1.mpr
    simpa only [tag_gate] using C.ordered j.castSucc s
  obtain ⟨hle, hz⟩ := C.gate_halfPlane _ _ hc hend hp
  refine ⟨hle, fun he => ?_, fun h => C.gateOffset_eq_zero_of_mem_gate j h.mem.2⟩
  obtain ⟨s, rfl⟩ := hz he
  refine ⟨s, rfl, ?_⟩
  rw [tag_gate]
  exact (C.gateOffset_eq_zero_iff_of_mem_circle j (Or.inl rfl) s (C.entrance_on _ s)
    (C.tag_height_nonneg _ s)).mp he

theorem next_gate_halfPlane (j : Fin n) {p : Pt} (hp : p ∈ C.G j.succ.succ) :
    0 ≤ C.gateOffset j p ∧ (C.gateOffset j p = 0 ↔ C.SharedEndpoint j.succ p) := by
  have hc : 0 < C.gateOffset j (C.contact j.succ.succ) := by
    rw [C.gateOffset_on_axis j (C.axis _)]
    exact mul_pos (C.normal_x_pos j) (sub_pos.mpr (C.contacts j.succ.castSucc_lt_succ))
  have hend (s : Side) : 0 ≤ C.gateOffset j (C.pos (tag j.succ.succ s)) := by
    apply (C.gateOffset_arc_iff j (Or.inr rfl) s (C.exit_on _ s) (C.tag_height_nonneg _ s)).2.mpr
    simpa only [Fin.castSucc_succ, tag_gate] using C.ordered j.succ s
  obtain ⟨hle, hz⟩ := C.gate_halfPlane _ (-C.gateOffset j) (neg_lt_zero.mpr hc)
    (fun s => neg_nonpos.mpr (hend s)) hp
  refine ⟨neg_nonpos.mp hle, fun he => ?_, fun h => C.gateOffset_eq_zero_of_mem_gate j h.mem.1⟩
  obtain ⟨s, rfl⟩ := hz (neg_eq_zero.mpr he)
  refine ⟨s, ?_, rfl⟩
  rw [Fin.castSucc_succ, tag_gate]
  exact (C.gateOffset_eq_zero_iff_of_mem_circle j (Or.inr rfl) s (C.exit_on _ s)
    (C.tag_height_nonneg _ s)).mp he

end DelaunayStretch.DiskChain
