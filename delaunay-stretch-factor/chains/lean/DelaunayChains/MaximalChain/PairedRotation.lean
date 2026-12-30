module

public import DelaunayChains.MaximalChain.SuffixRotation
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side

variable {n : ℕ}

theorem TendstoVariation.eventually_rail_of_rotated_entrance
    {ι : Type*} {l : Filter ι} {C : DiskChain n} {D : ι → VariationData n}
    (h : TendstoVariation D l C) (i : Fin (n + 1)) (s : Side)
    {θ : ι → ℝ} (hθ : Tendsto θ l (𝓝 0)) :
    ∀ᶠ t in l, (D t).disk i = C.disk i →
      (D t).pos (tag i.castSucc s) =
        rotateAbout (C.disk i).center (θ t) (C.pos (tag i.castSucc s)) →
      (D t).pos (tag i.succ s) = C.pos (tag i.succ s) →
      (D t).rail i s = C.rail i s - rotationSign s * (C.disk i).radius * θ t := by
  let a := (C.disk i).arcPos s (C.pos (tag i.succ s))
  let b := (C.disk i).arcPos s (C.pos (tag i.castSucc s))
  have hδ := (tendsto_const_nhds (x := a - b)).sub (hθ.const_mul (rotationSign s))
  rw [mul_zero, sub_zero] at hδ
  filter_upwards [h.eventually_rail_of_advance i s hδ] with t ht hd hp hq
  rw [hd, hp, hq] at ht
  have he := (isDirectMotion_rotateAbout (C.disk i).center (θ t)).map_advance s
    (C.entrance_on i s) (C.exit_on i s)
  rw [map_rotateAbout_center] at he
  rw [ht (by
    apply (rotateAbout (C.disk i).center (θ t)).injective
    rw [rotateAbout_arcPoint, add_assoc, sub_add_cancel]
    exact he), DiskChain.rail]
  dsimp only [a, b]
  ring

variable (C : DiskChain n) (i j : Fin (n + 1))

def pairedMotion (t : ℝ) (l : Fin (n + 2)) : Pt ≃ᵃⁱ[ℝ] Pt :=
  if l ≤ i.castSucc then rotateAbout (C.disk i).center (t / (C.disk i).radius)
  else if j.castSucc < l then rotateAbout (C.disk j).center (t / (C.disk j).radius)
  else AffineIsometryEquiv.refl ℝ Pt

def pairedRotation (t : ℝ) : VariationData n where
  disk k := (C.disk k).map (pairedMotion C i j t k.castSucc)
  pos z := pairedMotion C i j t (tagLevel z) (C.pos z)

namespace pairedRotation

theorem source (t : ℝ) : (pairedRotation C i j t).pos .source =
    rotateAbout (C.disk i).center (t / (C.disk i).radius) (C.pos .source) := by
  simp [pairedRotation, pairedMotion, tagLevel]

theorem sink (t : ℝ) : (pairedRotation C i j t).pos .sink =
    rotateAbout (C.disk j).center (t / (C.disk j).radius) (C.pos .sink) := by
  simp [pairedRotation, pairedMotion, tagLevel, i.castSucc_lt_last.not_ge]

def displacement (t : ℝ) : Pt :=
  rotateAbout (C.disk j).center (t / (C.disk j).radius) (C.pos .sink) -
    rotateAbout (C.disk i).center (t / (C.disk i).radius) (C.pos .source)

theorem displacement_zero (hn : IsNormalized C) : displacement C i j 0 = !₂[1, 0] := by
  simp [displacement, hn.source, hn.sink]

theorem gate_length (t : ℝ) (l : Fin (n + 2)) :
    dist ((pairedRotation C i j t).pos (tag l upper))
      ((pairedRotation C i j t).pos (tag l lower)) = C.g l := by
  simp [pairedRotation, DiskChain.g]

theorem middle_disk (t : ℝ) {k : Fin (n + 1)} (hi : i ≤ k) (hj : k ≤ j) :
    (pairedRotation C i j t).disk k = C.disk k := by
  rcases hi.eq_or_lt with rfl | h
  · simp [pairedRotation, pairedMotion, map_rotateAbout_center]
  · simp [pairedRotation, pairedMotion, h.not_ge, hj.not_gt, Disk.map]

theorem middle_pos (t : ℝ) {l : Fin (n + 2)} (hi : i.castSucc < l) (hj : l ≤ j.castSucc)
    (s : Side) : (pairedRotation C i j t).pos (tag l s) = C.pos (tag l s) := by
  simp [pairedRotation, pairedMotion, hi.not_ge, hj.not_gt]

theorem entrance (t : ℝ) (s : Side) : (pairedRotation C i j t).pos (tag i.castSucc s) =
    rotateAbout (C.disk i).center (t / (C.disk i).radius) (C.pos (tag i.castSucc s)) := by
  simp [pairedRotation, pairedMotion]

theorem rigid (t : ℝ) {k : Fin (n + 1)} (hi : k ≠ i) (hj : k ≠ j) (s : Side) :
    (pairedRotation C i j t).RigidOnRail C k s := by
  have he : pairedMotion C i j t k.succ = pairedMotion C i j t k.castSucc := by
    simp only [pairedMotion, Fin.succ_le_castSucc_iff, Fin.castSucc_lt_succ_iff,
      Fin.castSucc_le_castSucc_iff, Fin.castSucc_lt_castSucc_iff]
    simp [le_iff_lt_or_eq, hi, hj.symm]
  refine ⟨pairedMotion C i j t k.castSucc, ?_, rfl, ?_, ?_⟩
  · unfold pairedMotion
    split_ifs
    · exact isDirectMotion_rotateAbout _ _
    · exact isDirectMotion_rotateAbout _ _
    · exact fun _ => rfl
  · simp only [pairedRotation, tagLevel_tag]
  · simp only [pairedRotation, tagLevel_tag, he]

private theorem tendsto_angle (k : Fin (n + 1)) :
    Tendsto (fun t : ℝ => t / (C.disk k).radius) (𝓝 0) (𝓝 0) := by
  simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).div_const (C.disk k).radius

theorem tendsto_motion (l : Fin (n + 2)) (p : Pt) :
    Tendsto (fun t => pairedMotion C i j t l p) (𝓝 0) (𝓝 p) := by
  unfold pairedMotion
  split_ifs
  · exact (tendsto_rotateAbout _ _).comp (tendsto_angle C i)
  · exact (tendsto_rotateAbout _ _).comp (tendsto_angle C j)
  · exact tendsto_const_nhds

theorem tendstoVariation : TendstoVariation (pairedRotation C i j) (𝓝 0) C where
  disk k := ⟨tendsto_motion C i j k.castSucc _, tendsto_const_nhds⟩
  pos z := tendsto_motion C i j (tagLevel z) _

variable {i j} (hij : i < j)
include hij

theorem exit (t : ℝ) (s : Side) : (pairedRotation C i j t).pos (tag j.succ s) =
    rotateAbout (C.disk j).center (t / (C.disk j).radius) (C.pos (tag j.succ s)) := by
  simp [pairedRotation, pairedMotion, hij.not_gt]

theorem incident (t : ℝ) : (pairedRotation C i j t).Incident := by
  apply VariationData.incident_of_rail_on
  intro k s
  by_cases hi : k = i
  · subst k
    rw [middle_disk C i j t le_rfl hij.le, entrance,
      middle_pos C i j t i.castSucc_lt_succ (Fin.succ_le_castSucc_iff.mpr hij)]
    refine ⟨?_, C.exit_on i s⟩
    simpa only [map_rotateAbout_center] using ((C.disk i).mem_circle_map
      (rotateAbout (C.disk i).center (t / (C.disk i).radius)) _).mpr (C.entrance_on i s)
  by_cases hj : k = j
  · subst k
    rw [middle_disk C i j t hij.le le_rfl, exit C hij,
      middle_pos C i j t (Fin.castSucc_lt_castSucc_iff.mpr hij) le_rfl]
    refine ⟨C.entrance_on j s, ?_⟩
    simpa only [map_rotateAbout_center] using ((C.disk j).mem_circle_map
      (rotateAbout (C.disk j).center (t / (C.disk j).radius)) _).mpr (C.exit_on j s)
  exact (rigid C i j t hi hj s).rail_on

theorem eventually_rail :
    ∀ᶠ t in 𝓝 0, ∀ k s, (pairedRotation C i j t).rail k s =
      C.rail k s - rotationSign s * (if k = i then t else 0) +
        rotationSign s * (if k = j then t else 0) := by
  have hv := tendstoVariation C i j
  refine eventually_all.mpr fun k => eventually_all.mpr fun s => ?_
  by_cases hi : k = i
  · subst k
    filter_upwards [hv.eventually_rail_of_rotated_entrance i s (tendsto_angle C i)] with t ht
    rw [ht (middle_disk C i j t le_rfl hij.le) (entrance C i j t s)
      (middle_pos C i j t i.castSucc_lt_succ (Fin.succ_le_castSucc_iff.mpr hij) s)]
    simp [hij.ne, mul_assoc, mul_div_cancel₀ _ (C.disk i).radius_pos.ne']
  by_cases hj : k = j
  · subst k
    filter_upwards [hv.eventually_rail_of_rotated_exit j s (tendsto_angle C j)] with t ht
    rw [ht (middle_disk C i j t hij.le le_rfl)
      (middle_pos C i j t (Fin.castSucc_lt_castSucc_iff.mpr hij) le_rfl s) (exit C hij t s)]
    simp [hi, mul_assoc, mul_div_cancel₀ _ (C.disk j).radius_pos.ne']
  filter_upwards [hv.eventually_rail_eq_of_motion] with t ht
  simp [ht k s (rigid C i j t hi hj s), hi, hj]

end pairedRotation
end DelaunayChains.MaximalChain
