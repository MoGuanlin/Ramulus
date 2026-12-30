module

public import DelaunayChains.MaximalChain.VariationContacts
import Mathlib.Order.Filter.Finite

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Set
open scoped Real

variable {n : ℕ} {ι : Type*} {l : Filter ι}

theorem arcPos_mem_Ioo {O : Disk} {p : Pt} {s : Side} (hw : |y O.center| < O.radius)
    (hp : p ∈ O.circle) (hs : 0 ≤ s.height p) : O.arcPos s p ∈ Ioo (-π) π :=
  abs_lt.mp ((abs_le.mpr ((O.arcPos_mem_iff s hw hp).mpr hs)).trans_lt
    (O.arcHalfAngle_spec s hw).1.2)

theorem radial_mem_slitPlane {O : Disk} {p : Pt} {s : Side} (hw : |y O.center| < O.radius)
    (hp : p ∈ O.circle) (hs : 0 ≤ s.height p) : O.radial s p ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.mpr ⟨(arcPos_mem_Ioo hw hp hs).2.ne, norm_pos_iff.mp ?_⟩
  rw [O.norm_radial s p hp]
  exact O.radius_pos

namespace TendstoDisk

variable {A : ι → Disk} {O : Disk} {p : ι → Pt} {q : Pt}
  (h : TendstoDisk A l O) (hp : Tendsto p l (𝓝 q))
include h hp

theorem tendsto_radial (s : Side) :
    Tendsto (fun t => (A t).radial s (p t)) l (𝓝 (O.radial s q)) := by
  have hx := ((continuous_x.tendsto _).comp hp).sub ((continuous_x.tendsto _).comp h.center)
  have hy := (continuous_y.tendsto _).comp hp
  have hc := (continuous_y.tendsto _).comp h.center
  cases s
  · exact (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp ((hy.sub hc).prodMk_nhds hx)
  · exact (Complex.equivRealProdCLM.symm.continuous.tendsto _).comp ((hc.sub hy).prodMk_nhds hx)

theorem tendsto_arcPos {s : Side} (hw : |y O.center| < O.radius)
    (hq : q ∈ O.circle) (hs : 0 ≤ s.height q) :
    Tendsto (fun t => (A t).arcPos s (p t)) l (𝓝 (O.arcPos s q)) :=
  (Complex.continuousAt_arg (radial_mem_slitPlane hw hq hs)).tendsto.comp (h.tendsto_radial hp s)

end TendstoDisk

namespace VariationData

variable (D : VariationData n)

def rail (i : Fin (n + 1)) (s : Side) : ℝ :=
  (D.disk i).radius * ((D.disk i).arcPos s (D.pos (tag i.succ s)) -
    (D.disk i).arcPos s (D.pos (tag i.castSucc s)))

def weight : Edge n → ℝ
  | .rail i s => D.rail i s
  | .rung j => dist (D.pos (.gate j .upper)) (D.pos (.gate j .lower))

theorem rail_nonneg_iff (i : Fin (n + 1)) (s : Side) :
    0 ≤ D.rail i s ↔ (D.disk i).arcPos s (D.pos (tag i.castSucc s)) ≤
      (D.disk i).arcPos s (D.pos (tag i.succ s)) := by
  rw [rail, mul_nonneg_iff_of_pos_left (D.disk i).radius_pos, sub_nonneg]

theorem rail_eq_zero_of_eq {i : Fin (n + 1)} {s : Side}
    (he : D.pos (tag i.castSucc s) = D.pos (tag i.succ s)) : D.rail i s = 0 := by
  rw [rail, he, sub_self, mul_zero]

def OrderedAtTies (C : DiskChain n) : Prop :=
  ∀ i s, C.rail i s = 0 → D.pos (tag i.castSucc s) ≠ D.pos (tag i.succ s) → 0 ≤ D.rail i s

theorem orderedAtTies_of_eq {C : DiskChain n}
    (he : ∀ (i : Fin (n + 1)) s, C.pos (tag i.castSucc s) = C.pos (tag i.succ s) →
      D.pos (tag i.castSucc s) = D.pos (tag i.succ s)) : D.OrderedAtTies C :=
  fun i s hz hne => (hne (he i s ((C.rail_eq_zero_iff i s).mp hz))).elim

theorem HasOrderedContacts.toDiskChain_weight {D : VariationData n}
    (h : D.HasOrderedContacts) (ho : D.ArcOrdered) : (h.toDiskChain ho).weight = D.weight := by
  funext e
  cases e with
  | rail => rfl
  | rung j => simp only [DiskChain.weight, DiskChain.g, tag_gate, weight, toDiskChain]

end VariationData

namespace TendstoVariation

variable {D : ι → VariationData n} {C : DiskChain n} (h : TendstoVariation D l C)
include h

theorem tendsto_entrance_arcPos (i : Fin (n + 1)) (s : Side) :
    Tendsto (fun t => ((D t).disk i).arcPos s ((D t).pos (tag i.castSucc s))) l
      (𝓝 ((C.disk i).arcPos s (C.pos (tag i.castSucc s)))) :=
  (h.disk i).tendsto_arcPos (h.pos _) (axis_width C i) (C.entrance_on i s) (tag_height C _ s)

theorem tendsto_exit_arcPos (i : Fin (n + 1)) (s : Side) :
    Tendsto (fun t => ((D t).disk i).arcPos s ((D t).pos (tag i.succ s))) l
      (𝓝 ((C.disk i).arcPos s (C.pos (tag i.succ s)))) :=
  (h.disk i).tendsto_arcPos (h.pos _) (axis_width C i) (C.exit_on i s) (tag_height C _ s)

theorem tendsto_rail (i : Fin (n + 1)) (s : Side) :
    Tendsto (fun t => (D t).rail i s) l (𝓝 (C.rail i s)) :=
  (h.disk i).radius.mul ((h.tendsto_exit_arcPos i s).sub (h.tendsto_entrance_arcPos i s))

theorem tendsto_weight : Tendsto (fun t => (D t).weight) l (𝓝 C.weight) := by
  apply tendsto_pi_nhds.mpr
  intro e
  cases e with
  | rail i s => exact h.tendsto_rail i s
  | rung j =>
    simp only [DiskChain.weight, DiskChain.g, tag_gate]
    exact (h.pos (.gate j .upper)).dist (h.pos (.gate j .lower))

theorem eventually_strict_order :
    ∀ᶠ t in l, ∀ i s, 0 < C.rail i s →
      ((D t).disk i).arcPos s ((D t).pos (tag i.castSucc s)) <
        ((D t).disk i).arcPos s ((D t).pos (tag i.succ s)) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun s => eventually_all.mpr fun hp => ?_
  exact (h.tendsto_entrance_arcPos i s).eventually_lt (h.tendsto_exit_arcPos i s)
    (sub_pos.mp ((mul_pos_iff_of_pos_left (C.disk i).radius_pos).mp hp))

theorem eventually_arcOrdered (ht : ∀ᶠ t in l, (D t).OrderedAtTies C) :
    ∀ᶠ t in l, (D t).ArcOrdered := by
  filter_upwards [h.eventually_strict_order, ht] with t hs ht i s
  rcases (show 0 ≤ C.rail i s from C.weight_nonneg (.rail i s)).eq_or_lt with hz | hp
  · apply ((D t).rail_nonneg_iff i s).mp
    by_cases he : (D t).pos (tag i.castSucc s) = (D t).pos (tag i.succ s)
    · exact ((D t).rail_eq_zero_of_eq he).ge
    · exact ht i s hz.symm he
  · exact (hs i s hp).le

end TendstoVariation
end DelaunayChains.MaximalChain
