module

public import DelaunayChains.ChainReduction.RailOrder
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains
open Ladder Set
open scoped InnerProductSpace Real

theorem ChainReduction.isExposed_convexHull_zero {X : Set Pt} (f : Pt →ᵃ[ℝ] ℝ)
    (h : ∀ p ∈ X, f p ≤ 0) :
    IsExposed ℝ (convexHull ℝ X) (convexHull ℝ (X ∩ {p | f p = 0})) := by
  have hX := subset_convexHull ℝ X
  have hA := convex_convexHull ℝ X
  have hle : convexHull ℝ X ⊆ f ⁻¹' Iic 0 :=
    convexHull_min (fun p hp => h p hp) (Convex.affine_preimage f (convex_Iic 0))
  have he := ChainReduction.isExposed_zero_of_nonpos (A := convexHull ℝ X) f
    (fun _ hp => hle hp)
  have hcut := ChainReduction.convexHull_inter_of_isExtreme hA (he.convex hA) he.isExtreme hX
  rw [inter_eq_self_of_subset_right he.subset, ← inter_assoc,
    inter_eq_self_of_subset_left hX] at hcut
  rwa [← hcut]

namespace Disk

variable (O : Disk) (s : Side)

def arcCut (a b : Pt) : Pt →ᵃ[ℝ] ℝ :=
  let m := (O.arcPos s a + O.arcPos s b) / 2
  let n := O.arcPoint s m - O.center
  (innerₗ Pt n).toAffineMap - AffineMap.const ℝ Pt ⟪n, a⟫_ℝ

theorem arcCut_apply (a b p : Pt) :
    O.arcCut s a b p =
      ⟪O.arcPoint s ((O.arcPos s a + O.arcPos s b) / 2) - O.center, p - a⟫_ℝ := by
  rw [inner_sub_right]
  rfl

theorem inner_arcPoint_sub (θ φ : ℝ) :
    ⟪O.arcPoint s θ - O.center, O.arcPoint s φ - O.center⟫_ℝ =
      O.radius ^ 2 * Real.cos (φ - θ) := by
  cases s <;>
    simp [PiLp.inner_apply, Fin.sum_univ_two, arcPoint, x, y, Real.cos_sub] <;> ring

private theorem cos_sub_midpoint (t α β : ℝ) :
    Real.cos (t - (α + β) / 2) - Real.cos (α - (α + β) / 2) =
      2 * Real.sin ((t - α) / 2) * Real.sin ((β - t) / 2) := by
  rw [Real.two_mul_sin_mul_sin, ← Real.cos_neg (α - (α + β) / 2)]
  ring_nf

variable {a b p : Pt}

theorem arcCut_eq (ha : a ∈ O.circle) (hp : p ∈ O.circle) :
    O.arcCut s a b p = O.radius ^ 2 *
      (2 * Real.sin ((O.arcPos s p - O.arcPos s a) / 2) *
        Real.sin ((O.arcPos s b - O.arcPos s p) / 2)) := by
  have proj (θ : ℝ) {q : Pt} (hq : q ∈ O.circle) :
      ⟪O.arcPoint s θ - O.center, q - O.center⟫_ℝ =
        O.radius ^ 2 * Real.cos (O.arcPos s q - θ) := by
    simpa only [O.arcPoint_arcPos s hq] using O.inner_arcPoint_sub s θ (O.arcPos s q)
  rw [arcCut_apply, ← sub_sub_sub_cancel_right p a O.center, inner_sub_right,
    proj _ hp, proj _ ha, ← mul_sub, cos_sub_midpoint]

theorem half_arcPos_sub_mem (p q : Pt) :
    (O.arcPos s p - O.arcPos s q) / 2 ∈ Ioo (-π) π := by
  apply abs_lt.mp
  rw [abs_div, abs_two, div_lt_iff₀ zero_lt_two, mul_comm π]
  exact Complex.abs_arg_sub_arg_lt _ _

theorem sin_half_arcPos_sub_pos_iff (p q : Pt) :
    0 < Real.sin ((O.arcPos s p - O.arcPos s q) / 2) ↔ O.arcPos s q < O.arcPos s p := by
  have h := O.half_arcPos_sub_mem s p q
  exact ⟨fun hs => lt_of_not_ge fun he => hs.not_ge
    (Real.sin_nonpos_of_nonpos_of_neg_pi_le (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr he) zero_le_two) h.1.le),
    fun he => Real.sin_pos_of_pos_of_lt_pi (half_pos (sub_pos.mpr he)) h.2⟩

theorem sin_half_arcPos_sub_neg_iff (p q : Pt) :
    Real.sin ((O.arcPos s p - O.arcPos s q) / 2) < 0 ↔ O.arcPos s p < O.arcPos s q := by
  rw [← neg_pos, ← Real.sin_neg, ← neg_div, neg_sub, sin_half_arcPos_sub_pos_iff]

theorem arcCut_pos_iff (ha : a ∈ O.circle) (hp : p ∈ O.circle)
    (hab : O.arcPos s a ≤ O.arcPos s b) :
    0 < O.arcCut s a b p ↔ O.arcPos s p ∈ Ioo (O.arcPos s a) (O.arcPos s b) := by
  rw [arcCut_eq O s ha hp, mul_pos_iff_of_pos_left (pow_pos O.radius_pos 2),
    mul_assoc, mul_pos_iff_of_pos_left zero_lt_two, mul_pos_iff,
    sin_half_arcPos_sub_pos_iff, sin_half_arcPos_sub_pos_iff,
    sin_half_arcPos_sub_neg_iff, sin_half_arcPos_sub_neg_iff,
    or_iff_left (fun h => hab.not_gt (h.2.trans h.1)), mem_Ioo]

theorem arcCut_eq_zero_iff (ha : a ∈ O.circle) (hb : b ∈ O.circle) (hp : p ∈ O.circle) :
    O.arcCut s a b p = 0 ↔ p = a ∨ p = b := by
  have hz (u v : Pt) : Real.sin ((O.arcPos s u - O.arcPos s v) / 2) = 0 ↔
      O.arcPos s u = O.arcPos s v := by
    have h := O.half_arcPos_sub_mem s u v
    rw [Real.sin_eq_zero_iff_of_lt_of_lt h.1 h.2, div_eq_zero_iff, sub_eq_zero,
      or_iff_left two_ne_zero]
  rw [arcCut_eq O s ha hp, mul_eq_zero, or_iff_right (pow_ne_zero 2 O.radius_pos.ne'),
    mul_eq_zero, mul_eq_zero, or_iff_right two_ne_zero, hz, hz,
    (O.arcPos_injOn s).eq_iff hp ha, (O.arcPos_injOn s).eq_iff hb hp, eq_comm (a := b)]

theorem isFaceEdge_of_consecutive {S : Finset Pt}
    (ha : a ∈ O.boundarySites S) (hb : b ∈ O.boundarySites S)
    (hab : O.arcPos s a < O.arcPos s b)
    (hgap : ∀ p ∈ O.boundarySites S, O.arcPos s p ∉ Ioo (O.arcPos s a) (O.arcPos s b)) :
    O.IsFaceEdge S a b := by
  have hpair : ({a, b} : Set Pt) ⊆ O.boundarySites S :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  have hcut : O.boundarySites S ∩ {p | O.arcCut s a b p = 0} = {a, b} := by
    refine Subset.antisymm (fun p hp => (O.arcCut_eq_zero_iff s ha.2 hb.2 hp.1.2).mp hp.2) ?_
    exact fun p hp => ⟨hpair hp, (O.arcCut_eq_zero_iff s ha.2 hb.2 (hpair hp).2).mpr hp⟩
  refine ⟨fun he => hab.ne (congrArg (O.arcPos s) he), ?_⟩
  rw [← convexHull_pair, ← hcut]
  apply ChainReduction.isExposed_convexHull_zero
  exact fun p hp => not_lt.mp fun hpos =>
    hgap p hp ((O.arcCut_pos_iff s ha.2 hp.2 hab.le).mp hpos)

variable {S : Finset Pt}

def arcTail (a b : S) : Finset S := by
  classical
  exact Finset.univ.filter fun p : S =>
    p.val ∈ O.circle ∧ O.arcPos s p.val ∈ Ioc (O.arcPos s a.val) (O.arcPos s b.val)

theorem mem_arcTail {a b p : S} :
    p ∈ O.arcTail s a b ↔
      p.val ∈ O.circle ∧ O.arcPos s p.val ∈ Ioc (O.arcPos s a.val) (O.arcPos s b.val) := by
  classical
  simp [arcTail]

theorem arcTail_ssubset {a b c : S} (hc : c ∈ O.arcTail s a b) :
    O.arcTail s c b ⊂ O.arcTail s a b := by
  have hac := ((O.mem_arcTail s).mp hc).2.1
  refine ⟨fun p hp => ?_, fun h => (lt_irrefl _) ((O.mem_arcTail s).mp (h hc)).2.1⟩
  obtain ⟨hpO, hcp, hpb⟩ := (O.mem_arcTail s).mp hp
  exact (O.mem_arcTail s).mpr ⟨hpO, hac.trans hcp, hpb⟩

theorem exists_next_arcSite {a b : S} (ha : a.val ∈ O.circle) (hb : b.val ∈ O.circle)
    (hab : O.arcPos s a.val < O.arcPos s b.val) :
    ∃ c ∈ O.arcTail s a b, O.IsFaceEdge S a.val c.val ∧
      ∀ p ∈ O.arcTail s a b, O.arcPos s c.val ≤ O.arcPos s p.val := by
  have hlast : b ∈ O.arcTail s a b := (O.mem_arcTail s).mpr ⟨hb, hab, le_rfl⟩
  obtain ⟨c, hc, hmin⟩ := (O.arcTail s a b).exists_min_image
    (fun p => O.arcPos s p.val) ⟨b, hlast⟩
  obtain ⟨hcO, hac, hcb⟩ := (O.mem_arcTail s).mp hc
  refine ⟨c, hc, O.isFaceEdge_of_consecutive s ⟨a.property, ha⟩ ⟨c.property, hcO⟩ hac ?_, hmin⟩
  rintro p hp ⟨hap, hpc⟩
  exact hpc.not_ge (hmin ⟨p, hp.1⟩ ((O.mem_arcTail s).mpr ⟨hp.2, hap, hpc.le.trans hcb⟩))

end Disk

namespace DelaunayTriangulation

variable {S : Finset Pt} (D : DelaunayTriangulation S) {O : Disk} (s : Side) {a b : S}

theorem exists_arc_path (hO : O ∈ D.circumdisks) (ha : a.val ∈ O.circle)
    (hb : b.val ∈ O.circle) (hab : O.arcPos s a.val ≤ O.arcPos s b.val) :
    ∃ w : D.graph.Path a b,
      (∀ p : S, p ∈ w.val.support ↔ p.val ∈ O.circle ∧
        O.arcPos s p.val ∈ Icc (O.arcPos s a.val) (O.arcPos s b.val)) ∧
      (∀ e ∈ w.val.darts, O.IsFaceEdge S e.fst.val e.snd.val ∧
        O.arcPos s e.fst.val < O.arcPos s e.snd.val) ∧
      walkCost dist w.val ≤ O.radius * (O.arcPos s b.val - O.arcPos s a.val) := by
  induction ht : O.arcTail s a b using Finset.strongInductionOn generalizing a with
  | _ T ih =>
    subst T
    rcases hab.eq_or_lt with heq | hlt
    · have he : a = b := Subtype.ext (O.arcPos_injOn s ha hb heq)
      subst b
      refine ⟨⟨.nil, .nil⟩, fun p => ?_, by simp, by simp⟩
      rw [SimpleGraph.Walk.mem_support_nil_iff, Icc_self, mem_singleton_iff]
      exact ⟨by rintro rfl; exact ⟨ha, rfl⟩,
        fun h => Subtype.ext (O.arcPos_injOn s h.1 ha h.2)⟩
    obtain ⟨c, hc, hedge, hmin⟩ := O.exists_next_arcSite s ha hb hlt
    obtain ⟨hcO, hac, hcb⟩ := (O.mem_arcTail s).mp hc
    obtain ⟨q, hq, hsteps, hcost⟩ := ih _ (O.arcTail_ssubset s hc) hcO hcb rfl
    have hadj : D.graph.Adj a c := D.adj_of_faceEdge hO hedge
    have hnew : a ∉ q.val.support := fun h => hac.not_ge ((hq a).mp h).2.1
    refine ⟨⟨.cons hadj q.val, q.property.cons hnew⟩, fun p => ?_, ?_, ?_⟩
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons, hq]
      constructor
      · rintro (rfl | ⟨hp, hcp, hpb⟩)
        · exact ⟨ha, le_rfl, hlt.le⟩
        · exact ⟨hp, hac.le.trans hcp, hpb⟩
      · rintro ⟨hp, hap, hpb⟩
        rcases hap.eq_or_lt with he | h
        · exact Or.inl (Subtype.ext (O.arcPos_injOn s hp ha he.symm))
        · exact Or.inr ⟨hp, hmin p ((O.mem_arcTail s).mpr ⟨hp, h, hpb⟩), hpb⟩
    · intro e he
      rw [SimpleGraph.Walk.darts_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨hedge, hac⟩
      · exact hsteps e he
    · rw [walkCost_cons]
      refine (add_le_add (O.chord_le_arc s _ _ ha hcO hac.le) hcost).trans_eq ?_
      rw [← mul_add, add_comm, sub_add_sub_cancel]

theorem d_D_le_arc (hO : O ∈ D.circumdisks) (ha : a.val ∈ O.circle)
    (hb : b.val ∈ O.circle) (hab : O.arcPos s a.val ≤ O.arcPos s b.val) :
    d_D D a b ≤ O.radius * (O.arcPos s b.val - O.arcPos s a.val) := by
  obtain ⟨w, _, _, hw⟩ := D.exists_arc_path s hO ha hb hab
  exact (d_D_le_walkCost D a b w.val).trans hw

namespace SegmentOrder

variable {D} {u v : S} {n : ℕ} (C : D.SegmentOrder u v n)
  (hu : y u.val = 0) (hv : y v.val = 0) (hx : x u.val < x v.val)

theorem exists_rail_path (i : Fin (n + 1)) (s : Side) :
    ∃ w : D.graph.Path (C.site (tag i.castSucc s)) (C.site (tag i.succ s)),
      (∀ p : S, p ∈ w.val.support ↔ p.val ∈ (C.disk i).circle ∧ 0 ≤ s.height p.val) ∧
      (∀ e ∈ w.val.darts, (C.disk i).IsFaceEdge S e.fst.val e.snd.val ∧
        (C.disk i).arcPos s e.fst.val < (C.disk i).arcPos s e.snd.val) ∧
      walkCost dist w.val ≤ (C.chain hu hv hx).rail i s := by
  obtain ⟨w, hsites, hsteps, hcost⟩ := D.exists_arc_path s (C.disk_mem i)
    (a := C.site (tag i.castSucc s)) (b := C.site (tag i.succ s))
    (C.entrance_vertex i s).2 (C.exit_vertex i s).2 (C.rail_order hu hv hx i s)
  refine ⟨w, fun p => ?_, hsteps, hcost⟩
  rw [hsites]
  exact and_congr_right fun hp => C.arcPos_mem_rail_iff hu hv hx i s ⟨p.property, hp⟩

theorem d_D_le_rail (i : Fin (n + 1)) (s : Side) :
    d_D D (C.site (tag i.castSucc s)) (C.site (tag i.succ s)) ≤
      (C.chain hu hv hx).rail i s :=
  D.d_D_le_arc s (C.disk_mem i) (C.entrance_vertex i s).2 (C.exit_vertex i s).2
    (C.rail_order hu hv hx i s)

end SegmentOrder
end DelaunayTriangulation
end DelaunayChains
