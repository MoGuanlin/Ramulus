module

public import DelaunayChains.MaximalChain.GateVariation
import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder NormedSpace
open scoped InnerProductSpace

private theorem norm_axis_unit : ‖(!₂[1, 0] : Pt)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

def terminalDir (u v : Pt) : Pt :=
  if u = v then !₂[1, 0] else normalize (v - u)

theorem norm_terminalDir (u v : Pt) : ‖terminalDir u v‖ = 1 := by
  by_cases h : u = v
  · rw [terminalDir, ite_eq_left h, norm_axis_unit]
  · rw [terminalDir, ite_eq_right h, norm_normalize (sub_ne_zero.mpr (Ne.symm h))]

def variationAlign (u v : Pt) : Pt ≃ᵃⁱ[ℝ] Pt :=
  directAlign (norm_terminalDir u v) u

theorem variationAlign_source (u v : Pt) : variationAlign u v u = 0 := by
  rw [variationAlign, directAlign_apply, sub_self, map_zero]

theorem variationAlign_sink (u v : Pt) : variationAlign u v v = !₂[dist u v, 0] := by
  have he : dist u v • terminalDir u v = v - u := by
    by_cases h : u = v
    · simp [h]
    · rw [terminalDir, ite_eq_right h, dist_eq_norm', norm_smul_normalize]
  rw [variationAlign, directAlign_apply, ← he, map_smul, rotateToAxis_dir]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp

private theorem axis_projections (p : Pt) :
    ⟪p, !₂[1, 0]⟫_ℝ = x p ∧ ⟪p, quarterTurn !₂[1, 0]⟫_ℝ = y p := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, quarterTurn, x, y]

theorem variationAlign_unit (p : Pt) : variationAlign 0 !₂[1, 0] p = p := by
  have hd : terminalDir 0 !₂[1, 0] = !₂[1, 0] := by
    rw [terminalDir, sub_zero, normalize_eq_self_of_norm_eq_one norm_axis_unit, ite_self]
  rw [variationAlign, directAlign_apply, sub_zero]
  refine PiLp.ext (Fin.forall_fin_two.mpr ?_)
  change ⟪p, terminalDir 0 !₂[1, 0]⟫_ℝ = x p ∧
    ⟪p, quarterTurn (terminalDir 0 !₂[1, 0])⟫_ℝ = y p
  rw [hd]
  exact axis_projections p

variable {n : ℕ} {ι : Type*} {l : Filter ι} {C : DiskChain n}

section Terminals

variable {u v : ι → Pt} (hu : Tendsto u l (𝓝 (C.pos .source)))
  (hv : Tendsto v l (𝓝 (C.pos .sink)))
include hu hv

theorem eventually_terminals_ne : ∀ᶠ t in l, u t ≠ v t := by
  filter_upwards [(hu.dist hv).eventually_const_lt C.L_pos] with t ht
  exact dist_pos.mp ht

variable (h : IsNormalized C)
include h

theorem IsNormalized.tendsto_terminalDir :
    Tendsto (fun t => terminalDir (u t) (v t)) l (𝓝 (!₂[1, 0] : Pt)) := by
  have hd := hv.sub hu
  rw [h.source, h.sink, sub_zero] at hd
  have hr : Tendsto (fun t => dist (u t) (v t)) l (𝓝 1) := by
    rw [← h.L_eq_one]
    exact hu.dist hv
  have hm := (hr.inv₀ one_ne_zero).smul hd
  rw [inv_one, one_smul] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_terminals_ne hu hv] with t ht
  rw [terminalDir, ite_eq_right ht, NormedSpace.normalize, dist_eq_norm']

theorem IsNormalized.tendsto_variationAlign {p : ι → Pt} {q : Pt}
    (hp : Tendsto p l (𝓝 q)) :
    Tendsto (fun t => variationAlign (u t) (v t) (p t)) l (𝓝 q) := by
  have hw := hp.sub hu
  rw [h.source, sub_zero] at hw
  have hd := h.tendsto_terminalDir hu hv
  apply tendsto_pt
  · rw [← (axis_projections q).1]
    exact hw.inner hd
  · rw [← (axis_projections q).2]
    exact hw.inner (tendsto_quarterTurn hd)

theorem IsNormalized.tendsto_map_disk {O : ι → Disk} {A : Disk} (ho : TendstoDisk O l A) :
    TendstoDisk (fun t => (O t).map (variationAlign (u t) (v t))) l A :=
  ⟨h.tendsto_variationAlign hu hv ho.center, ho.radius⟩

end Terminals

structure VariationData (n : ℕ) where
  disk : Fin (n + 1) → Disk
  pos : Tag n → Pt

namespace VariationData

variable (D : VariationData n)

def motion : Pt ≃ᵃⁱ[ℝ] Pt := variationAlign (D.pos .source) (D.pos .sink)

def align : VariationData n where
  disk i := (D.disk i).map D.motion
  pos z := D.motion (D.pos z)

theorem align_source : D.align.pos .source = 0 := variationAlign_source _ _

theorem align_sink : D.align.pos .sink = !₂[dist (D.pos .source) (D.pos .sink), 0] :=
  variationAlign_sink _ _

theorem align_dist (a b : Tag n) : dist (D.align.pos a) (D.align.pos b) = dist (D.pos a) (D.pos b) :=
  D.motion.dist_map _ _

structure Incident : Prop where
  source_on : D.pos .source ∈ (D.disk 0).circle
  sink_on : D.pos .sink ∈ (D.disk (Fin.last n)).circle
  gate_on : ∀ j s, D.pos (.gate j s) ∈ (D.disk j.castSucc).circle ∩ (D.disk j.succ).circle

theorem Incident.align {D : VariationData n} (h : D.Incident) : D.align.Incident where
  source_on := (Disk.mem_circle_map _ D.motion _).mpr h.source_on
  sink_on := (Disk.mem_circle_map _ D.motion _).mpr h.sink_on
  gate_on j s := ⟨(Disk.mem_circle_map _ D.motion _).mpr (h.gate_on j s).1,
    (Disk.mem_circle_map _ D.motion _).mpr (h.gate_on j s).2⟩

end VariationData

structure TendstoVariation (D : ι → VariationData n) (l : Filter ι) (C : DiskChain n) : Prop where
  disk : ∀ i, TendstoDisk (fun t => (D t).disk i) l (C.disk i)
  pos : ∀ z, Tendsto (fun t => (D t).pos z) l (𝓝 (C.pos z))

theorem TendstoVariation.align {D : ι → VariationData n} (h : TendstoVariation D l C)
    (hn : IsNormalized C) : TendstoVariation (fun t => (D t).align) l C where
  disk i := hn.tendsto_map_disk (h.pos .source) (h.pos .sink) (h.disk i)
  pos z := hn.tendsto_variationAlign (h.pos .source) (h.pos .sink) (h.pos z)

end DelaunayChains.MaximalChain
