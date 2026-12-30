module

public import Mathlib.Topology.List
public import Mathlib.Topology.Constructions

namespace DelaunayDirect.MinimalFailure
open Filter
open scoped Topology

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

private theorem nhds_cons_map (a : α) (l : List α) :
    𝓝 (a :: l) = (𝓝 a ×ˢ 𝓝 l).map (fun p => p.1 :: p.2) := by
  rw [nhds_cons, Filter.map_prod]
  rfl

public theorem continuous_list_map_param {f : β → α → γ}
    (hf : Continuous fun p : β × α => f p.1 p.2) :
    Continuous fun p : β × List α => p.2.map (f p.1) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨b, l⟩
  rw [ContinuousAt, nhds_prod_eq]
  induction l with
  | nil =>
    rw [nhds_nil, prod_pure, tendsto_map'_iff]
    exact tendsto_const_nhds
  | cons a l ih =>
    rw [nhds_cons_map, prod_map_right, tendsto_map'_iff]
    exact ((hf.tendsto (b, a)).comp
      (tendsto_fst.prodMk_nhds (tendsto_fst.comp tendsto_snd))).cons
      (ih.comp (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)))

public theorem isOpen_forall_mem_list {s : Set α} (hs : IsOpen s) :
    IsOpen {l : List α | ∀ a ∈ l, a ∈ s} := by
  apply isOpen_iff_mem_nhds.mpr
  intro l hl
  induction l with
  | nil => simp [nhds_nil]
  | cons a l ih =>
    obtain ⟨ha, ht⟩ := List.forall_mem_cons.mp hl
    rw [nhds_cons_map, mem_map]
    exact mem_of_superset (prod_mem_prod (hs.mem_nhds ha) (ih ht))
      (fun _ h => List.forall_mem_cons.mpr h)

end DelaunayDirect.MinimalFailure
