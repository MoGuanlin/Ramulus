module

public import DelaunayStretch.Criticality.LongPropagation
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Thickening

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Set
open scoped Topology

theorem Side.eq_or_eq_opposite (s u : Side) : s = u ∨ s = u.opposite := by
  cases s <;> cases u <;> simp

namespace DiskChain

variable {n : ℕ} {C : ℕ → DiskChain n} {A : AxialData n} {i : Fin (n + 1)}
  {j : Fin n} {s : Side} {t : ℝ}

namespace HasRadiusLimits

variable (hR : HasRadiusLimits C A) (hA : HasAxialLimit C A)
include hR hA

theorem propagate_right_cluster
    (hp : MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (tag i.castSucc s)))
    (ht : t ∈ Ioc (A.contact i.succ) 1) :
    ∃ u ∈ Icc (A.contact i.succ) 1,
      MapClusterPt (!₂[u, 0] : Pt) atTop (fun k => (C k).pos (tag i.succ s)) := by
  rcases hR i with ⟨_, _, hf⟩ | ⟨b, hd⟩
  · exact ⟨t, ⟨ht.1.le, ht.2⟩, hf.propagate_right_cluster hA hp ht.1⟩
  rcases s.eq_or_eq_opposite b with rfl | rfl
  · obtain ⟨u, hu, hc, hq⟩ := hd.propagate_right_short_cluster hA hp ht.1
    exact ⟨u, ⟨hc.le, hu.2.trans (hA.axial_mem i).2.2⟩, hq⟩
  · obtain ⟨u, hu, hc, hq⟩ := hd.propagate_right_long_cluster hA hp ht.1
    exact ⟨u, ⟨hc, hu.2.trans ht.2⟩, hq⟩

theorem propagate_left_cluster
    (hp : MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (tag i.succ s)))
    (ht : t ∈ Ico 0 (A.contact i.castSucc)) :
    ∃ u ∈ Icc 0 (A.contact i.castSucc),
      MapClusterPt (!₂[u, 0] : Pt) atTop (fun k => (C k).pos (tag i.castSucc s)) := by
  rcases hR i with ⟨_, _, hf⟩ | ⟨b, hd⟩
  · exact ⟨t, ⟨ht.1, ht.2.le⟩, hf.propagate_left_cluster hA hp ht.2⟩
  rcases s.eq_or_eq_opposite b with rfl | rfl
  · obtain ⟨u, hu, hc, hq⟩ := hd.propagate_left_short_cluster hA hp ht.2
    exact ⟨u, ⟨(hA.axial_mem i).1.1.trans hu.1, hc.le⟩, hq⟩
  · obtain ⟨u, hu, hc, hq⟩ := hd.propagate_left_long_cluster hA hp ht.2
    exact ⟨u, ⟨ht.1.trans hu.1, hc⟩, hq⟩

end HasRadiusLimits
end DiskChain
end DelaunayStretch
