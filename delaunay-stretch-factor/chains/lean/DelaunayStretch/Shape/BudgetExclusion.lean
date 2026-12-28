module

public import DelaunayStretch.Shape.BudgetSequence
import Mathlib.Order.Filter.Finite
import Mathlib.Order.OrderIsoNat
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Ladder Set
open scoped Topology

variable {m n : ℕ} {C : ℕ → DiskChain n} {marks : Finset (Fin (n + 1))}
  {A : AxialData n} {t : ℝ}

namespace IsBudgetMaximizing

variable (hC : IsBudgetMaximizing C m marks)
include hC

section Limits

variable (hA : HasAxialLimit C A) (hR : HasRadiusLimits C A)
include hA hR

theorem not_entrance_cluster_past_exit (i : Fin (n + 1)) (s : Side)
    (ht : t ∈ Ioc (A.contact i.succ) 1) :
    ¬MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (tag i.castSucc s)) := by
  induction i using Fin.reverseInduction generalizing t with
  | last =>
    rw [Fin.succ_last, hA.contact_last] at ht
    exact (ht.1.not_ge ht.2).elim
  | cast j ih =>
    intro hp
    obtain ⟨u, hu, hq⟩ := hR.propagate_right_cluster hA hp ht
    rw [tag_gate] at hq
    have hr := (hC.endpoint_limit_cases hA hq).resolve_left
      ((hA.contact_neighbors j).1.trans hu.1).not_gt
    apply ih (t := u) ⟨hr, hu.2⟩
    rwa [Fin.castSucc_succ, tag_gate]

theorem not_exit_cluster_before_entrance (i : Fin (n + 1)) (s : Side)
    (ht : t ∈ Ico 0 (A.contact i.castSucc)) :
    ¬MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (tag i.succ s)) := by
  induction i using Fin.induction generalizing t with
  | zero =>
    rw [Fin.castSucc_zero, hA.contact_zero] at ht
    exact (ht.2.not_ge ht.1).elim
  | succ j ih =>
    intro hp
    obtain ⟨u, hu, hq⟩ := hR.propagate_left_cluster hA hp ht
    rw [Fin.castSucc_succ] at hu hq
    rw [tag_gate] at hq
    have hl := (hC.endpoint_limit_cases hA hq).resolve_right
      (hu.2.trans (hA.contact_neighbors j).2).not_gt
    apply ih (t := u) ⟨hu.1, hl⟩
    rwa [tag_gate]

theorem not_endpoint_cluster_of_limits (j : Fin n) (s : Side) (ht : t ∈ Icc 0 1) :
    ¬MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (.gate j s)) := by
  intro hp
  rcases hC.endpoint_limit_cases hA hp with hl | hr
  · apply hC.not_exit_cluster_before_entrance hA hR j.castSucc s ⟨ht.1, hl⟩
    rwa [tag_gate]
  · apply hC.not_entrance_cluster_past_exit hA hR j.succ s ⟨hr, ht.2⟩
    rwa [Fin.castSucc_succ, tag_gate]

end Limits

theorem not_endpoint_cluster (j : Fin n) (s : Side) (ht : t ∈ Icc 0 1) :
    ¬MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (.gate j s)) := by
  intro hp
  obtain ⟨φ, hφ, hp'⟩ := hp.tendsto_subseq
  obtain ⟨ψ, hψ, A, hD, hA, hR⟩ := (hC.subseq hφ).exists_limits_subseq
  exact hD.not_endpoint_cluster_of_limits hA hR j s ht (hp'.comp hψ.tendsto_atTop).mapClusterPt

end IsBudgetMaximizing

theorem notMem_closure_endpoint_of_not_cluster {j : Fin n} {s : Side}
    (h : ¬MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (.gate j s))) :
    (!₂[t, 0] : Pt) ∉ closure (range fun k => (C k).pos (.gate j s)) := by
  intro hp
  apply h
  refine mapClusterPt_atTop_iff_forall_mem_closure.mpr fun N => ?_
  rw [← image_univ, ← Iio_union_Ici (a := N), image_union, closure_union,
    ((finite_Iio_nat N).image _).isClosed.closure_eq] at hp
  rcases hp with ⟨k, _, he⟩ | htail
  · exfalso
    have hy : y ((C k).pos (.gate j s)) = 0 := congrArg y he
    cases s
    · exact ((C k).straddle j).1.ne' hy
    · exact ((C k).straddle j).2.ne hy
  · exact htail

theorem exists_endpoint_dist_lower_bound_of_not_cluster
    (h : ∀ (j : Fin n) (s : Side) (t : ℝ), t ∈ Icc 0 1 →
      ¬MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (.gate j s))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (j : Fin n) (s : Side) (t : ℝ), t ∈ Icc 0 1 →
      δ ≤ dist ((C k).pos (.gate j s)) !₂[t, 0] := by
  let q (t : ℝ) : Pt := !₂[t, 0]
  have hq : Continuous q := continuous_iff_continuousAt.mpr fun _ =>
    tendsto_pt_iff.mpr ⟨tendsto_id, tendsto_const_nhds⟩
  have hall : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (j : Fin n) (s : Side) (k : ℕ) (t : ℝ), t ∈ Icc 0 1 →
      δ ≤ dist ((C k).pos (.gate j s)) (q t) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun s => ?_
    let E := range fun k => (C k).pos (.gate j s)
    have hpos (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < Metric.infDist (q t) E :=
      (Metric.infDist_pos_iff_notMem_closure (range_nonempty _)).mp
        (notMem_closure_endpoint_of_not_cluster (h j s t ht))
    obtain ⟨ε, hε, hb⟩ := isCompact_Icc.exists_forall_le'
      ((Metric.continuous_infDist_pt E).comp hq).continuousOn hpos
    filter_upwards [(eventually_le_nhds hε).filter_mono nhdsWithin_le_nhds] with δ hδ k t ht
    rw [dist_comm]
    exact (hδ.trans (hb t ht)).trans (Metric.infDist_le_dist_of_mem (mem_range_self k))
  obtain ⟨δ, hδ, hb⟩ := (eventually_mem_nhdsWithin.and hall).exists
  exact ⟨δ, hδ, fun k j s => hb j s k⟩

theorem IsBudgetMaximizing.exists_endpoint_dist_lower_bound (hC : IsBudgetMaximizing C m marks) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k : ℕ) (j : Fin n) (s : Side) (t : ℝ), t ∈ Icc 0 1 →
      δ ≤ dist ((C k).pos (.gate j s)) !₂[t, 0] :=
  exists_endpoint_dist_lower_bound_of_not_cluster fun j s _ => hC.not_endpoint_cluster j s

end DelaunayStretch.DiskChain
