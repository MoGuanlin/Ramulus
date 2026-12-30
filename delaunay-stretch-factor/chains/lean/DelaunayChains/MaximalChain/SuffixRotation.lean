module

public import DelaunayChains.MaximalChain.Rotation
public import DelaunayChains.MaximalChain.PathGap
public import Mathlib.Topology.Order.LocalExtr

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side

variable {n : ℕ}

theorem VariationData.incident_of_rail_on {D : VariationData n}
    (h : ∀ i s, D.pos (tag i.castSucc s) ∈ (D.disk i).circle ∧
      D.pos (tag i.succ s) ∈ (D.disk i).circle) : D.Incident where
  source_on := (h 0 upper).1
  sink_on := by simpa only [Fin.succ_last, tag_last] using (h (Fin.last n) upper).2
  gate_on j s := by
    simpa only [Set.mem_inter_iff, Fin.castSucc_succ, tag_gate] using
      And.intro (h j.castSucc s).2 (h j.succ s).1

theorem VariationData.RigidOnRail.rail_on {D : VariationData n} {C : DiskChain n}
    {i : Fin (n + 1)} {s : Side} (h : D.RigidOnRail C i s) :
    D.pos (tag i.castSucc s) ∈ (D.disk i).circle ∧ D.pos (tag i.succ s) ∈ (D.disk i).circle := by
  obtain ⟨e, -, hd, hp, hq⟩ := h
  rw [hd, hp, hq, Disk.mem_circle_map, Disk.mem_circle_map]
  exact ⟨C.entrance_on i s, C.exit_on i s⟩

variable (C : DiskChain n) (i : Fin (n + 1))

def suffixRotation (t : ℝ) : VariationData n where
  disk j := if i < j then (C.disk j).map (rotateAbout (C.disk i).center t) else C.disk j
  pos z := if i.castSucc < tagLevel z then rotateAbout (C.disk i).center t (C.pos z) else C.pos z

namespace suffixRotation

section Geometry

variable (t : ℝ)

theorem source : (suffixRotation C i t).pos .source = C.pos .source := by
  simp [suffixRotation, tagLevel]

theorem sink : (suffixRotation C i t).pos .sink =
    rotateAbout (C.disk i).center t (C.pos .sink) := by
  simp [suffixRotation, tagLevel]

theorem pivot : (suffixRotation C i t).disk i = C.disk i := by
  simp [suffixRotation]

theorem entrance (s : Side) :
    (suffixRotation C i t).pos (tag i.castSucc s) = C.pos (tag i.castSucc s) := by
  simp [suffixRotation]

theorem exit (s : Side) : (suffixRotation C i t).pos (tag i.succ s) =
    rotateAbout (C.disk i).center t (C.pos (tag i.succ s)) := by
  simp [suffixRotation]

theorem rigid {j : Fin (n + 1)} (hj : j ≠ i) (s : Side) :
    (suffixRotation C i t).RigidOnRail C j s := by
  rcases lt_or_gt_of_ne hj with h | h
  · refine ⟨AffineIsometryEquiv.refl ℝ Pt, fun _ => rfl, ?_, ?_, ?_⟩ <;>
      simp [suffixRotation, h.not_gt, h.not_ge, Disk.map]
  · refine ⟨rotateAbout (C.disk i).center t, isDirectMotion_rotateAbout _ _, ?_, ?_, ?_⟩ <;>
      simp [suffixRotation, h, h.le]

theorem incident : (suffixRotation C i t).Incident := by
  apply VariationData.incident_of_rail_on
  intro j s
  by_cases hj : j = i
  · subst j
    rw [pivot, entrance, exit]
    refine ⟨C.entrance_on i s, ?_⟩
    simpa only [map_rotateAbout_center] using
      ((C.disk i).mem_circle_map (rotateAbout (C.disk i).center t) _).mpr (C.exit_on i s)
  · exact (rigid C i t hj s).rail_on

theorem orderedAtTies (hp : ∀ s, 0 < C.rail i s) : (suffixRotation C i t).OrderedAtTies C := by
  apply VariationData.orderedAtTies_of_rigid
  intro j s hz
  exact rigid C i t (fun he => (hp s).ne' (he ▸ hz)) s

theorem weight_rung (j : Fin n) : (suffixRotation C i t).weight (.rung j) = C.weight (.rung j) := by
  simp only [VariationData.weight, DiskChain.weight, DiskChain.g, tag_gate, suffixRotation, tagLevel]
  by_cases h : i.castSucc < j.castSucc.succ <;> simp [h]

end Geometry

theorem tendstoVariation : TendstoVariation (suffixRotation C i) (𝓝 0) C where
  disk j := by
    by_cases h : i < j
    · simp only [suffixRotation, ite_eq_left h]
      exact ⟨tendsto_rotateAbout _ _, tendsto_const_nhds⟩
    · simp only [suffixRotation, ite_eq_right h]
      exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  pos z := by
    by_cases h : i.castSucc < tagLevel z
    · simp only [suffixRotation, ite_eq_left h]
      exact tendsto_rotateAbout _ _
    · simp only [suffixRotation, ite_eq_right h]
      exact tendsto_const_nhds

theorem eventually_weight_eq :
    ∀ᶠ t in 𝓝 0, ∀ e ∉ railCut i, (suffixRotation C i t).weight e = C.weight e := by
  filter_upwards [(tendstoVariation C i).eventually_rail_eq_of_motion] with t ht e he
  cases e with
  | rung j => exact weight_rung C i t j
  | rail j s =>
    have hj : j ≠ i := by
      rintro rfl
      exact he ((mem_railCut _ _).mpr ⟨s, rfl⟩)
    exact ht j s (rigid C i t hj s)

theorem eventually_rail (s : Side) :
    ∀ᶠ t in 𝓝 0, (suffixRotation C i t).rail i s =
      C.rail i s + rotationSign s * (C.disk i).radius * t := by
  filter_upwards [(tendstoVariation C i).eventually_rail_of_rotated_exit i s tendsto_id] with t ht
  exact ht (pivot C i t) (entrance C i t s) (exit C i t s)

def displacement (t : ℝ) : Pt :=
  rotateAbout (C.disk i).center t (C.pos .sink) - C.pos .source

theorem displacement_zero (hn : IsNormalized C) : displacement C i 0 = !₂[1, 0] := by
  rw [displacement, rotateAbout_zero, hn.source, hn.sink, sub_zero]

variable (hn : IsNormalized C) (hp : ∀ s, 0 < C.rail i s) {k : ℕ} (hk : n + 1 ≤ k)
include hn hp hk

theorem eventually_cap_bound :
    ∀ᶠ t in 𝓝 0, (∀ e, 0 ≤ (suffixRotation C i t).weight e) ∧
      Ladder.P (suffixRotation C i t).weight ≤ R_n k * ‖displacement C i t‖ := by
  simpa only [source, sink, dist_eq_norm', displacement] using
    (tendstoVariation C i).eventually_cap_bound hn (.of_forall (incident C i))
      (.of_forall fun t => orderedAtTies C i t hp) hk

variable {s a : Side} (hsa : s ≠ a) (hu : ¬ Critical C.weight (.rail i s))
include hsa hu

theorem eventually_affine_of_unused :
    ∀ᶠ t in 𝓝 0, Ladder.P (suffixRotation C i t).weight =
        C.P + rotationSign a * (C.disk i).radius * t ∧
      C.P + rotationSign a * (C.disk i).radius * t ≤ R_n k * ‖displacement C i t‖ := by
  have hb := eventually_cap_bound C i hn hp hk
  have ha := eventually_P_affine_of_unused C.weight_nonneg (tendstoVariation C i).tendsto_weight
    (hb.mono fun _ h => h.1) hsa hu (eventually_weight_eq C i) (eventually_rail C i a)
  filter_upwards [ha, hb] with t he ht
  exact ⟨he, he.symm.trans_le ht.2⟩

theorem isLocalMax_of_unused (hmax : C.P = R_n k) :
    IsLocalMax (fun t => C.P + rotationSign a * (C.disk i).radius * t -
      R_n k * ‖displacement C i t‖) 0 := by
  have hzero : C.P + rotationSign a * (C.disk i).radius * 0 - R_n k * ‖displacement C i 0‖ = 0 := by
    rw [mul_zero, add_zero, displacement, rotateAbout_zero, ← dist_eq_norm',
      ← DiskChain.L, hn.L_eq_one, mul_one, hmax, sub_self]
  filter_upwards [eventually_affine_of_unused C i hn hp hk hsa hu] with t ht
  exact (sub_nonpos.mpr ht.2).trans_eq hzero.symm

end suffixRotation
end DelaunayChains.MaximalChain
