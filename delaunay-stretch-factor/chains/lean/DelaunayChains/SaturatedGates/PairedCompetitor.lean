module

public import DelaunayChains.SaturatedGates.PairedRotation

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder

variable {n : ℕ} (C : DiskChain n) (i j : Fin (n + 1)) (t : ℝ)

def pairedDistance : ℝ :=
  dist (rotateAt (C.disk i).center (t / (C.disk i).radius) (C.pos .source))
    (rotateAt (C.disk j).center (t / (C.disk j).radius) (C.pos .sink))

@[simp] theorem pairedDistance_zero : pairedDistance C i j 0 = C.L := by
  simp [pairedDistance, DiskChain.L]

structure PairedCompetitor (A : DiskChain n) : Prop where
  lt : i < j
  disk : A.disk = ((pairedRotation C i j t).aligned (C.pos .source)).disk
  pos : A.pos = ((pairedRotation C i j t).aligned (C.pos .source)).pos
  separation : A.L = pairedDistance C i j t
  gate : ∀ k, A.g k = C.g k
  rail : ∀ k, k ≠ i → k ≠ j → ∀ s, A.rail k s = C.rail k s

namespace PairedCompetitor

variable {C i j t} {A : DiskChain n}

private theorem of_scaling (hij : i < j)
    (hd : A.disk = ((pairedRotation C i j t).aligned (C.pos .source)).disk)
    (hp : A.pos = ((pairedRotation C i j t).aligned (C.pos .source)).pos)
    (hL : A.L = pairedDistance C i j t)
    (hs : ∀ f z, IsDirectSimilarity f z → ∀ e, (pairedRotation C i j t).Transports C f e →
      A.weight e = ‖z‖ * C.weight e) : PairedCompetitor C i j t A := by
  have fixed (e : Edge n) (k : Fin (n + 2))
      (he : (pairedRotation C i j t).Transports C (pairedMotion C i j t k) e) :
      A.weight e = C.weight e := by
    obtain ⟨z, hz⟩ := pairedMotion.direct C i j t k
    simpa only [Circle.norm_coe, one_mul] using hs _ _ hz e he
  refine ⟨hij, hd, hp, hL, fun k => ?_, fun k hi hj s => ?_⟩
  · cases k using Fin.cases with
    | zero => rw [DiskChain.g_zero, DiskChain.g_zero]
    | succ k =>
      cases k using Fin.lastCases with
      | last => rw [Fin.succ_last, DiskChain.g_last, DiskChain.g_last]
      | cast k => exact fixed (.rung k) _ (pairedRotation.transports_rung C i j t k)
  · exact fixed (.rail k s) _ (pairedRotation.transports_rail C i j t k hi hj s)

theorem of_isChain (hij : i < j)
    (hc : ((pairedRotation C i j t).aligned (C.pos .source)).IsChain) :
    PairedCompetitor C i j t (((pairedRotation C i j t).aligned (C.pos .source)).toChain hc) :=
  of_scaling hij rfl rfl (dist_realign _ _ _ _ _)
    (fun _ _ hf _ he => he.aligned_weight hf rfl rfl)

theorem initial (h : PairedCompetitor C i j 0 A) : A = C :=
  GateData.eq_chain_of_initial (pairedRotation.zero C i j) h.disk h.pos

theorem radius (h : PairedCompetitor C i j t A) (k : Fin (n + 1)) :
    (A.disk k).radius = (C.disk k).radius := by
  rw [h.disk]
  rfl

theorem h_eq (h : PairedCompetitor C i j t A) : A.h = C.h := by
  funext k
  rw [DiskChain.h, DiskChain.h, h.gate]

theorem rail_eq (h : PairedCompetitor C i j t A) (k : Fin (n + 1)) (s : Side) :
    A.rail k s = ((pairedRotation C i j t).aligned (C.pos .source)).rail k s := by
  rw [DiskChain.rail, h.disk, h.pos]
  rfl

end PairedCompetitor

variable {i j}

theorem exists_paired_competitors (hij : i < j) (hi : PositivePair C i) (hj : PositivePair C j) :
    ∃ A : ℝ → DiskChain n,
      (∀ e, Tendsto (fun t => (A t).weight e) (𝓝 0) (𝓝 (C.weight e))) ∧
      (∀ᶠ t in 𝓝 0, PairedCompetitor C i j t (A t)) ∧
      ∀ᶠ t in 𝓝 0, ∀ k s, (A t).rail k s = 0 ↔ C.rail k s = 0 := by
  obtain ⟨A, hw, ha⟩ := (pairedRotation.tendsto C i j).exists_aligned_chains_scaling
    (Eventually.of_forall fun t => pairedRotation.incidence C t hij)
    (Eventually.of_forall fun t => pairedRotation.keepsZeros C i j t hi hj)
  refine ⟨A, hw, ?_, ?_⟩
  · filter_upwards [ha] with t ⟨hd, hp, _, hL, _, hs⟩
    exact PairedCompetitor.of_scaling hij hd hp hL hs
  · filter_upwards [ha] with t ⟨_, _, _, _, hz, _⟩
    exact hz

namespace pairedRotation

theorem left_vectors (hij : i < j) (s : Side) :
    let G := pairedRotation C i j t
    let B := G.aligned (C.pos .source)
    let z : ℂ := terminalRotation (G.pos .source) (G.pos .sink)
    let O := C.disk i
    complexCoord (B.pos (tag i.castSucc s) - (B.disk i).center) =
        z * (Circle.exp (t / O.radius) : ℂ) *
          complexCoord (C.pos (tag i.castSucc s) - O.center) ∧
      complexCoord (B.pos (tag i.succ s) - (B.disk i).center) =
        z * complexCoord (C.pos (tag i.succ s) - O.center) := by
  have he := (rotateAt_direct (C.disk i).center (t / (C.disk i).radius)).sub
    (C.pos (tag i.castSucc s)) (C.disk i).center
  rw [rotateAt_self] at he
  simp only [GateData.aligned, Disk.map, fixed_disk C i j t i le_rfl hij.le, position,
    pairedMotion.left, pairedMotion.middle C i j t le_rfl (Fin.succ_le_castSucc_iff.mpr hij),
    id_eq, realign_sub, he, mul_assoc, and_self]

theorem right_vectors (hij : i < j) (s : Side) :
    let G := pairedRotation C i j t
    let B := G.aligned (C.pos .source)
    let z : ℂ := terminalRotation (G.pos .source) (G.pos .sink)
    let O := C.disk j
    complexCoord (B.pos (tag j.castSucc s) - (B.disk j).center) =
        z * complexCoord (C.pos (tag j.castSucc s) - O.center) ∧
      complexCoord (B.pos (tag j.succ s) - (B.disk j).center) =
        z * (Circle.exp (t / O.radius) : ℂ) * complexCoord (C.pos (tag j.succ s) - O.center) := by
  have he := (rotateAt_direct (C.disk j).center (t / (C.disk j).radius)).sub
    (C.pos (tag j.succ s)) (C.disk j).center
  rw [rotateAt_self] at he
  simp only [GateData.aligned, Disk.map, fixed_disk C i j t j hij.le le_rfl, position,
    pairedMotion.middle C i j t (Fin.succ_le_castSucc_iff.mpr hij) le_rfl,
    pairedMotion.right C i j t hij, id_eq, realign_sub, he, mul_assoc, and_self]

end pairedRotation

end DelaunayChains.SaturatedGates
