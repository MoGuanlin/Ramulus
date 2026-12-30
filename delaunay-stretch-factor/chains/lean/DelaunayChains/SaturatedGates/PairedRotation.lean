module

public import DelaunayChains.SaturatedGates.SuffixRotation

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder

variable {n : ℕ} (C : DiskChain n) (i j : Fin (n + 1)) (t : ℝ)

def pairedMotion (k : Fin (n + 2)) : Pt → Pt :=
  if k ≤ i.castSucc then rotateAt (C.disk i).center (t / (C.disk i).radius)
  else if j.succ ≤ k then rotateAt (C.disk j).center (t / (C.disk j).radius)
  else id

namespace pairedMotion

@[simp] theorem zero (k : Fin (n + 2)) : pairedMotion C i j 0 k = id := by
  unfold pairedMotion
  split_ifs <;> funext p <;> simp

theorem direct (k : Fin (n + 2)) :
    ∃ z : Circle, IsDirectSimilarity (pairedMotion C i j t k) z := by
  unfold pairedMotion
  split_ifs
  · exact ⟨_, rotateAt_direct _ _⟩
  · exact ⟨_, rotateAt_direct _ _⟩
  · exact ⟨1, Circle.coe_ne_zero _, fun p q => by rw [Circle.coe_one, one_mul]; rfl⟩

theorem tendsto (k : Fin (n + 2)) (p : Pt) :
    Tendsto (fun t => pairedMotion C i j t k p) (𝓝 0) (𝓝 p) := by
  have hr (O : Disk) :
      Tendsto (fun t => rotateAt O.center (t / O.radius) p) (𝓝 0) (𝓝 p) := by
    have ha : Tendsto (fun t : ℝ => t / O.radius) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, zero_div] using (tendsto_id (x := 𝓝 (0 : ℝ))).div_const O.radius
    simpa only [Function.comp_def, rotateAt_zero] using
      (hasDerivAt_rotateAt O.center p 0).continuousAt.tendsto.comp ha
  unfold pairedMotion
  split_ifs
  · exact hr _
  · exact hr _
  · exact tendsto_const_nhds

theorem left : pairedMotion C i j t i.castSucc =
    rotateAt (C.disk i).center (t / (C.disk i).radius) := by
  simp [pairedMotion]

theorem right (hij : i < j) : pairedMotion C i j t j.succ =
    rotateAt (C.disk j).center (t / (C.disk j).radius) := by
  simp [pairedMotion, hij.le.not_gt]

theorem middle {k : Fin (n + 2)} (hl : i.succ ≤ k) (hr : k ≤ j.castSucc) :
    pairedMotion C i j t k = id := by
  rw [pairedMotion, ite_eq_right (i.castSucc_lt_succ.trans_le hl).not_ge,
    ite_eq_right (hr.trans_lt j.castSucc_lt_succ).not_ge]

theorem exit_eq_entrance (k : Fin (n + 1)) (hi : k ≠ i) (hj : k ≠ j) :
    pairedMotion C i j t k.succ = pairedMotion C i j t k.castSucc := by
  simp only [pairedMotion, Fin.castSucc_le_castSucc_iff, Fin.succ_le_castSucc_iff,
    Fin.succ_le_succ_iff, hi.le_iff_lt, hj.symm.le_iff_lt]

end pairedMotion

def pairedRotation : GateData n where
  disk k := { C.disk k with
    center := pairedMotion C i j t k.castSucc (C.disk k).center }
  pos
    | .source => rotateAt (C.disk i).center (t / (C.disk i).radius) (C.pos .source)
    | .sink => rotateAt (C.disk j).center (t / (C.disk j).radius) (C.pos .sink)
    | .gate k s => pairedMotion C i j t k.castSucc.succ (C.pos (.gate k s))

namespace pairedRotation

@[simp] theorem zero : pairedRotation C i j 0 = GateData.ofChain C := by
  unfold pairedRotation GateData.ofChain
  congr 1
  · funext k
    simp
  · funext w
    cases w <;> simp

@[simp] theorem source : (pairedRotation C i j t).pos .source =
    rotateAt (C.disk i).center (t / (C.disk i).radius) (C.pos .source) := rfl

@[simp] theorem sink : (pairedRotation C i j t).pos .sink =
    rotateAt (C.disk j).center (t / (C.disk j).radius) (C.pos .sink) := rfl

@[simp] theorem radius (k : Fin (n + 1)) :
    ((pairedRotation C i j t).disk k).radius = (C.disk k).radius := rfl

theorem position (k : Fin (n + 2)) (s : Side) :
    (pairedRotation C i j t).pos (tag k s) = pairedMotion C i j t k (C.pos (tag k s)) := by
  cases k using Fin.cases with
  | zero => simp [pairedMotion]
  | succ k =>
    cases k using Fin.lastCases with
    | last => simp [pairedMotion, i.castSucc_lt_last.not_ge, Fin.le_last]
    | cast k => rw [tag_gate]; rfl

theorem center (k : Fin (n + 1)) :
    ((pairedRotation C i j t).disk k).center =
      pairedMotion C i j t k.castSucc (C.disk k).center := rfl

theorem fixed_disk (k : Fin (n + 1)) (hl : i ≤ k) (hr : k ≤ j) :
    (pairedRotation C i j t).disk k = C.disk k := by
  rcases hl.eq_or_lt with rfl | h
  · simp [pairedRotation, pairedMotion.left]
  · simp only [pairedRotation, pairedMotion.middle C i j t (Fin.succ_le_castSucc_iff.mpr h)
      (Fin.castSucc_le_castSucc_iff.mpr hr), id_eq]

theorem transports_rung (k : Fin n) :
    (pairedRotation C i j t).Transports C (pairedMotion C i j t k.castSucc.succ) (.rung k) :=
  ⟨rfl, rfl, trivial⟩

theorem transports_rail (k : Fin (n + 1)) (hi : k ≠ i) (hj : k ≠ j) (s : Side) :
    (pairedRotation C i j t).Transports C (pairedMotion C i j t k.castSucc) (.rail k s) := by
  refine ⟨position C i j t k.castSucc s, ?_, center C i j t k⟩
  rw [Edge.right, position, pairedMotion.exit_eq_entrance C i j t k hi hj]

theorem keepsZeros (hi : PositivePair C i) (hj : PositivePair C j) :
    (pairedRotation C i j t).KeepsZeros C := by
  intro k s hz
  have hki : k ≠ i := by rintro rfl; exact (hi s).ne' hz
  have hkj : k ≠ j := by rintro rfl; exact (hj s).ne' hz
  exact (transports_rail C i j t k hki hkj s).coincident hz

theorem tendsto : GateTendsto (pairedRotation C i j) (𝓝 0) C := by
  refine ⟨fun k => ⟨pairedMotion.tendsto C i j k.castSucc _, tendsto_const_nhds⟩,
    fun w => ?_⟩
  have ht (k : Fin (n + 2)) (s : Side) :
      Tendsto (fun t => (pairedRotation C i j t).pos (tag k s)) (𝓝 0)
        (𝓝 (C.pos (tag k s))) := by
    simp only [position]
    exact pairedMotion.tendsto C i j k _
  cases w with
  | source => exact ht 0 .upper
  | sink => simpa only [tag_last] using ht (Fin.last _) .upper
  | gate k s => exact pairedMotion.tendsto C i j k.castSucc.succ _

variable {i j}

theorem center_exit (hij : i < j) (k : Fin (n + 1)) :
    ((pairedRotation C i j t).disk k).center =
      pairedMotion C i j t k.succ (C.disk k).center := by
  rcases eq_or_ne k i with rfl | hi
  · rw [fixed_disk C _ _ t k le_rfl hij.le, pairedMotion.middle C _ _ t le_rfl
      (Fin.succ_le_castSucc_iff.mpr hij), id_eq]
  rcases eq_or_ne k j with rfl | hj
  · rw [fixed_disk C _ _ t k hij.le le_rfl, pairedMotion.right C _ _ t hij, rotateAt_self]
  rw [pairedMotion.exit_eq_entrance C _ _ t k hi hj, center]

theorem incidence (hij : i < j) : GateIncidence (pairedRotation C i j t) := by
  apply GateIncidence.of_endpoints
  · intro k s
    obtain ⟨z, hz⟩ := pairedMotion.direct C i j t k.castSucc
    rw [Disk.mem_circle, position, center, hz.dist_eq, Circle.norm_coe, one_mul,
      radius, ← Disk.mem_circle]
    exact C.entrance_on k s
  · intro k s
    obtain ⟨z, hz⟩ := pairedMotion.direct C i j t k.succ
    rw [Disk.mem_circle, position, center_exit C t hij, hz.dist_eq, Circle.norm_coe,
      one_mul, radius, ← Disk.mem_circle]
    exact C.exit_on k s

end pairedRotation

end DelaunayChains.SaturatedGates
