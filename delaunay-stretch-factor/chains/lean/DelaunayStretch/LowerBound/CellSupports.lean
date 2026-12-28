module

public import DelaunayStretch.LowerBound.HexSites
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound.TwoWingChain
open Set Filter Ladder Side
open scoped InnerProductSpace

variable {R : ODERootData} (C : LowerNumericCertificate R) {n m : ℕ}
  {i : Fin (wingCount R n + wingCount R n + 1)} {s : Side} {p d : Pt}

private theorem exists_step_of_mem_Icc (hm : 0 < m) {f : Fin (m + 1) → ℝ} {t : ℝ}
    (ht : t ∈ Icc (f 0) (f (Fin.last m))) :
    ∃ k : Fin m, t ∈ Icc (f k.castSucc) (f k.succ) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  suffices ∀ j : Fin (l + 1), t ≤ f j.succ →
      ∃ k : Fin (l + 1), t ∈ Icc (f k.castSucc) (f k.succ) from this (Fin.last l) ht.2
  intro j
  induction j using Fin.induction with
  | zero => exact fun h => ⟨0, ht.1, h⟩
  | succ j ih =>
    intro h
    rcases le_total t (f j.castSucc.succ) with h' | h'
    · exact ih h'
    · exact ⟨j.succ, h', h⟩

theorem exists_railSample_interval (hm : 0 < m) (hp : p ∈ arc C n i s) :
    let O := (twoWingChain C n).disk i
    ∃ k : Fin m, O.arcPos s p ∈ Icc (O.arcPos s (railSample C n m i s k.castSucc))
      (O.arcPos s (railSample C n m i s k.succ)) := by
  apply exists_step_of_mem_Icc hm (f := fun k =>
    ((twoWingChain C n).disk i).arcPos s (railSample C n m i s k))
  rw [railSample_zero, railSample_last C hm]
  exact ((mem_arc_iff C).mp hp).2

theorem exists_arcSample_dist_le (hm : 0 < m) (hp : p ∈ arc C n i s) :
    ∃ q ∈ arcSamples C n m i s, dist p q ≤ (twoWingChain C n).rail i s / m := by
  let O := (twoWingChain C n).disk i
  obtain ⟨k, hlo, hhi⟩ := exists_railSample_interval C hm hp
  refine ⟨_, (mem_arcSamples_iff C).mpr ⟨k.castSucc, rfl⟩, ?_⟩
  have hq := ((mem_arc_iff C).mp (railSample_mem_arc C hm i s k.castSucc)).1
  rw [dist_comm]
  refine (O.chord_le_arc s _ _ hq ((mem_arc_iff C).mp hp).1 hlo).trans ?_
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_right hhi _) O.radius_pos.le).trans_eq ?_
  rw [arcPos_railSample_step C hm, DiskChain.rail, mul_div_assoc]

theorem rail_le_P (i : Fin (wingCount R n + wingCount R n + 1)) (s : Side) :
    (twoWingChain C n).rail i s ≤ (twoWingChain C n).P := by
  rw [← label_rail]
  exact (sub_le_self _ (label_mem C n (tag i.castSucc s)).1).trans (label_mem C n _).2

def supportValue (K : Set Pt) (d : Pt) : ℝ :=
  sSup ((fun x => ⟪x, d⟫_ℝ) '' K)

theorem inner_le_supportValue {K : Set Pt} (hK : IsCompact K) (hp : p ∈ K) (d : Pt) :
    ⟪p, d⟫_ℝ ≤ supportValue K d :=
  le_csSup (hK.image (continuous_id.inner continuous_const)).bddAbove (mem_image_of_mem _ hp)

theorem exists_frontier_supportValue {K : Set Pt} (hK : IsCompact K) (hne : K.Nonempty)
    (hd : ‖d‖ = 1) :
    ∃ p ∈ frontier K, ⟪p, d⟫_ℝ = supportValue K d := by
  obtain ⟨p, hp, he, hmax⟩ := hK.exists_sSup_image_eq_and_ge hne
    (f := fun x => ⟪x, d⟫_ℝ) (continuous_id.inner continuous_const).continuousOn
  refine ⟨p, ⟨subset_closure hp, fun hi => ?_⟩, he.symm⟩
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  have hq : p + (r / 2) • d ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr),
      hd, mul_one]
    exact half_lt_self hr
  have hle := hmax _ (hb hq)
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd, one_pow,
    mul_one, add_le_iff_nonpos_right] at hle
  exact (half_pos hr).not_ge hle

private theorem exists_gate_endpoint_inner_ge {l : ℕ} {Q : DiskChain l} {a : Fin (l + 2)}
    (hp : p ∈ Q.G a) (d : Pt) :
    ∃ s, ⟪p, d⟫_ℝ ≤ ⟪Q.pos (tag a s), d⟫_ℝ := by
  have hc := ((innerₗ Pt).flip d).convexOn convex_univ
  rcases le_max_iff.mp (hc.le_max_of_mem_segment (mem_univ _) (mem_univ _) hp) with h | h
  · exact ⟨upper, h⟩
  · exact ⟨lower, h⟩

theorem exists_arcSample_near_support (hm : 0 < m)
    (i : Fin (wingCount R n + wingCount R n + 1)) (hd : ‖d‖ = 1) :
    let Q := twoWingChain C n
    ∃ s, ∃ a ∈ arc C n i s, ⟪a, d⟫_ℝ = supportValue (Q.powerCell i) d ∧
      ∃ q ∈ arcSamples C n m i s, dist a q ≤ Q.rail i s / m := by
  let Q := twoWingChain C n
  have hc := Q.isCompact_powerCell i
  obtain ⟨a, ha, he⟩ := exists_frontier_supportValue hc
    ((Q.interior_powerCell_nonempty i).mono interior_subset) hd
  have endpoint {s : Side} {q : Pt} (hq : q ∈ arcSamples C n m i s)
      (hle : ⟪a, d⟫_ℝ ≤ ⟪q, d⟫_ℝ) : ⟪q, d⟫_ℝ = supportValue (Q.powerCell i) d :=
    (inner_le_supportValue hc (arc_subset_powerCell C i s (arcSamples_subset_arc C hm i s hq)) d)
      |>.antisymm (he.symm.trans_le hle)
  have h₀ (s : Side) (q : Pt) : dist q q ≤ Q.rail i s / m := by
    rw [dist_self]
    exact div_nonneg (Q.weight_nonneg (.rail i s)) (Nat.cast_nonneg m)
  rw [frontier_powerCell] at ha
  rcases ha with (ha | ha) | ha
  · obtain ⟨s, hs⟩ := exists_gate_endpoint_inner_ge ha d
    have hq := entrance_mem_arcSamples C m i s
    exact ⟨s, _, entrance_mem_arc C i s, endpoint hq hs, _, hq, h₀ s _⟩
  · obtain ⟨s, hs⟩ := exists_gate_endpoint_inner_ge ha d
    have hq := exit_mem_arcSamples C hm i s
    exact ⟨s, _, exit_mem_arc C i s, endpoint hq hs, _, hq, h₀ s _⟩
  · obtain ⟨s, hs⟩ := mem_iUnion.mp ha
    exact ⟨s, a, hs, he, exists_arcSample_dist_le C hm hs⟩

theorem exists_circleSample_support_le (hm : 0 < m)
    (i : Fin (wingCount R n + wingCount R n + 1)) (hd : ‖d‖ = 1) :
    let Q := twoWingChain C n
    ∃ q ∈ circleSamples C n m i,
      supportValue (Q.powerCell i) d ≤ ⟪q, d⟫_ℝ + max (Q.rail i upper) (Q.rail i lower) / m := by
  obtain ⟨s, a, _, he, q, hq, hdist⟩ := exists_arcSample_near_support C hm i hd
  refine ⟨q, arcSamples_subset_circleSamples C m i s hq, ?_⟩
  rw [← he, ← sub_le_iff_le_add', ← inner_sub_left]
  refine (real_inner_le_norm _ _).trans ?_
  rw [hd, mul_one, ← dist_eq_norm]
  refine hdist.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m))
  cases s
  · exact le_max_left _ _
  · exact le_max_right _ _

private theorem max_rail_div_le_P_div (i : Fin (wingCount R n + wingCount R n + 1)) (m : ℕ) :
    let Q := twoWingChain C n
    max (Q.rail i upper) (Q.rail i lower) / m ≤ Q.P / m :=
  div_le_div_of_nonneg_right (max_le (rail_le_P C i upper) (rail_le_P C i lower))
    (Nat.cast_nonneg m)

theorem exists_circleSample_inner_ge (hm : 0 < m) (hp : p ∈ (twoWingChain C n).powerCell i)
    (hd : ‖d‖ = 1) :
    ∃ q ∈ circleSamples C n m i, ⟪p, d⟫_ℝ ≤ ⟪q, d⟫_ℝ + (twoWingChain C n).P / m := by
  obtain ⟨q, hq, h⟩ := exists_circleSample_support_le C hm i hd
  exact ⟨q, hq, (inner_le_supportValue ((twoWingChain C n).isCompact_powerCell i) hp d).trans
    (h.trans (add_le_add_right (max_rail_div_le_P_div C i m) _))⟩

theorem circleSamples_subset_face_hexSites (hn : 0 < n) (hm : 0 < m)
    (i : Fin (wingCount R n + wingCount R n + 1)) :
    (circleSamples C n m i : Set Pt) ⊆ ((twoWingChain C n).disk i).face (hexSites C n m) := by
  rw [← boundarySites_hexSites C hn hm]
  exact Disk.boundarySites_subset_face _ _

theorem exists_face_hexSites_inner_ge (hn : 0 < n) (hm : 0 < m)
    (hp : p ∈ (twoWingChain C n).powerCell i) (hd : ‖d‖ = 1) :
    ∃ q ∈ ((twoWingChain C n).disk i).face (hexSites C n m),
      ⟪p, d⟫_ℝ ≤ ⟪q, d⟫_ℝ + (twoWingChain C n).P / m := by
  obtain ⟨q, hq, h⟩ := exists_circleSample_inner_ge C hm hp hd
  exact ⟨q, circleSamples_subset_face_hexSites C hn hm i hq, h⟩

end DelaunayStretch.LowerBound.TwoWingChain
