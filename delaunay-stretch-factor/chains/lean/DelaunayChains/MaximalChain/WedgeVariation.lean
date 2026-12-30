module

public import DelaunayChains.MaximalChain.Wedge
import Mathlib.Order.Filter.Finite

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side

def raisedCenter (O : Disk) (s : ℝ) : Pt := !₂[x O.center, y O.center + s]

def raisedDisk (O : Disk) (a : Pt) (s : ℝ) : Disk where
  center := raisedCenter O s
  radius := if 0 < dist a (raisedCenter O s) then dist a (raisedCenter O s) else O.radius
  radius_pos := by split <;> first | assumption | exact O.radius_pos

theorem raisedDisk_spec {O : Disk} {a : Pt} (ha : a ∈ O.circle) :
    TendstoDisk (raisedDisk O a) (𝓝[>] 0) O ∧
    ∀ᶠ s in 𝓝[>] 0, a ∈ (raisedDisk O a s).circle := by
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : Tendsto (raisedCenter O) (𝓝[>] 0) (𝓝 O.center) := by
    refine tendsto_pt ?_ ?_
    · exact tendsto_const_nhds
    · change Tendsto (fun s => y O.center + s) _ _
      simpa only [add_zero] using hs.const_add (y O.center)
  have hr : Tendsto (fun s => dist a (raisedCenter O s)) (𝓝[>] 0) (𝓝 O.radius) := by
    rw [← (O.mem_circle a).mp ha]
    exact tendsto_const_nhds.dist hc
  have he : ∀ᶠ s in 𝓝[>] 0, dist a (raisedCenter O s) = (raisedDisk O a s).radius := by
    filter_upwards [hr.eventually_const_lt O.radius_pos] with s h
    exact (ite_eq_left h).symm
  exact ⟨⟨hc, hr.congr' he⟩, he⟩

variable {n : ℕ} (C : DiskChain (n + 1)) (j : Fin n)

def wedgeVariation (s : ℝ) : VariationData (n + 1) :=
  let O := Function.update C.disk j.castSucc.succ
    (raisedDisk (C.disk j.castSucc.succ) (C.pos (.gate j.castSucc upper)) s)
  ⟨O, fun
    | .source => C.pos .source
    | .sink => C.pos .sink
    | .gate k b => gatePoint (O k.castSucc) (O k.succ) b⟩

namespace wedgeVariation

section Geometry

variable (s : ℝ)

theorem middle : (wedgeVariation C j s).disk j.castSucc.succ =
    raisedDisk (C.disk j.castSucc.succ) (C.pos (.gate j.castSucc upper)) s :=
  Function.update_self _ _ _

theorem disk_eq {i : Fin (n + 2)} (hi : i ≠ j.castSucc.succ) :
    (wedgeVariation C j s).disk i = C.disk i :=
  Function.update_of_ne hi _ _

theorem gate (k : Fin (n + 1)) (b : Side) :
    (wedgeVariation C j s).pos (.gate k b) =
      gatePoint ((wedgeVariation C j s).disk k.castSucc) ((wedgeVariation C j s).disk k.succ) b :=
  rfl

theorem gate_eq {k : Fin (n + 1)} (hl : k ≠ j.castSucc) (hr : k ≠ j.succ) (b : Side) :
    (wedgeVariation C j s).pos (.gate k b) = C.pos (.gate k b) := by
  rw [gate, disk_eq C j s (Fin.strictMono_castSucc.injective.ne hr),
    disk_eq C j s (Fin.strictMono_succ.injective.ne hl), gatePoint_eq_pos]

end Geometry

theorem tendsto_disk (i : Fin (n + 2)) :
    TendstoDisk (fun s => (wedgeVariation C j s).disk i) (𝓝[>] 0) (C.disk i) := by
  by_cases hi : i = j.castSucc.succ
  · subst i
    simp only [middle]
    exact (raisedDisk_spec (C.gate_on j.castSucc upper).2).1
  · simp only [disk_eq C j _ hi]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

theorem tendstoVariation : TendstoVariation (wedgeVariation C j) (𝓝[>] 0) C where
  disk := tendsto_disk C j
  pos z := by
    cases z with
    | source | sink => exact tendsto_const_nhds
    | gate k b => exact tendsto_gatePoint_pos (tendsto_disk C j) k b

theorem eventually_contacts :
    ∀ᶠ s in 𝓝[>] 0, (wedgeVariation C j s).HasOrderedContacts := by
  apply (tendstoVariation C j).eventually_hasOrderedContacts _ (.of_forall fun _ =>
    ⟨C.source_axis, C.sink_axis⟩)
  filter_upwards [eventually_labeledGates (tendsto_disk C j)] with s hs
  refine ⟨?_, ?_, hs.gate_on⟩
  · rw [disk_eq C j s (Fin.succ_pos j.castSucc).ne]
    exact C.source_on
  · rw [disk_eq C j s (Fin.castSucc_lt_last j.succ).ne']
    exact C.sink_on

variable {C j} (h : UpperWedge C j)
include h

theorem eventually_upper :
    ∀ᶠ s in 𝓝[>] 0, ∀ k,
      (wedgeVariation C j s).pos (.gate k upper) = C.pos (.gate k upper) := by
  unfold UpperWedge at h
  refine eventually_all.mpr fun k => ?_
  have hm : ∀ᶠ s in 𝓝[>] 0, C.pos (.gate k upper) ∈
      ((wedgeVariation C j s).disk k.castSucc).circle ∩
        ((wedgeVariation C j s).disk k.succ).circle := by
    filter_upwards [(raisedDisk_spec (C.gate_on j.castSucc upper).2).2] with s hs
    constructor
    · by_cases he : k.castSucc = j.castSucc.succ
      · rw [he, middle, show k = j.succ from Fin.strictMono_castSucc.injective he, ← h]
        exact hs
      · rw [disk_eq C j s he]
        exact (C.gate_on k upper).1
    · by_cases he : k.succ = j.castSucc.succ
      · rw [he, middle, Fin.strictMono_succ.injective he]
        exact hs
      · rw [disk_eq C j s he]
        exact (C.gate_on k upper).2
  exact (eventually_eq_gatePoint (tendsto_disk C j) k upper
    (p := fun _ => C.pos (.gate k upper)) tendsto_const_nhds hm).symm

theorem eventually_upper_rail :
    ∀ᶠ s in 𝓝[>] 0, ∀ i, (wedgeVariation C j s).rail i upper = C.rail i upper := by
  filter_upwards [eventually_upper h] with s hs i
  have fixed (k : Fin (n + 3)) :
      (wedgeVariation C j s).pos (tag k upper) = C.pos (tag k upper) := by
    cases k using Fin.cases with
    | zero => rfl
    | succ k =>
      cases k using Fin.lastCases with
      | last => rw [Fin.succ_last, tag_last]; rfl
      | cast k => rw [tag_gate, hs]
  by_cases hi : i = j.castSucc.succ
  · subst i
    have hz := (upperWedge_iff C j).mp h
    rw [hz]
    apply VariationData.rail_eq_zero_of_eq
    rw [fixed, fixed, (C.rail_eq_zero_iff _ _).mp hz]
  · rw [VariationData.rail, disk_eq C j s hi, fixed, fixed]
    rfl

theorem eventually_lower_pos :
    ∀ᶠ s in 𝓝[>] 0, 0 < (wedgeVariation C j s).rail j.castSucc.succ lower :=
  ((tendstoVariation C j).tendsto_rail _ _).eventually_const_lt h.lower_pos

end wedgeVariation
end DelaunayChains.MaximalChain
