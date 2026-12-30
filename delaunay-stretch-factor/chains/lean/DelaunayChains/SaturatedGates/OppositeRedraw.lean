module

public import DelaunayChains.SaturatedGates.RadialRedraw
public import DelaunayChains.SaturatedGates.RailSimilarity
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side
open scoped ContDiff

section Smoothness

variable {a c b : Pt}

theorem contDiffAt_redrawCenter (h : ¬Collinear ℝ ({a, c, b} : Set Pt)) :
    ContDiffAt ℝ ∞ (redrawCenter a c) b := by
  let e := realign 0 a c
  have hy : y (e b) ≠ 0 := (realign_y_eq_zero_iff (ne₁₂_of_not_collinear h)).not.mpr h
  have he : ContDiff ℝ ∞ e := e.toAffineIsometry.toContinuousAffineMap.contDiff
  have hi : ContDiff ℝ ∞ e.symm := e.symm.toAffineIsometry.toContinuousAffineMap.contDiff
  have hu : ContDiffAt ℝ ∞ (fun p => x (e p)) b := contDiffAt_euclidean.mp he.contDiffAt 0
  have hv : ContDiffAt ℝ ∞ (fun p => y (e p)) b := contDiffAt_euclidean.mp he.contDiffAt 1
  have hh := (((hu.pow 2).add (hv.pow 2)).sub
    ((contDiffAt_const (c := dist a c)).mul hu)).div
      ((contDiffAt_const (c := (2 : ℝ))).mul hv) (mul_ne_zero two_ne_zero hy)
  unfold redrawCenter
  apply hi.contDiffAt.fun_comp
  exact contDiffAt_euclidean.mpr (Fin.forall_fin_two.mpr ⟨contDiffAt_const, hh⟩)

theorem contDiffAt_redrawDisk (O : Disk) (h : ¬Collinear ℝ ({a, c, b} : Set Pt)) :
    ContDiffAt ℝ ∞ (fun p => ((redrawDisk O a c p).center, (redrawDisk O a c p).radius)) b := by
  have hp : a ≠ redrawCenter a c b := by
    intro ha
    have hd := ((eq_redrawCenter_iff h).mp rfl).1
    rw [← ha, dist_self, dist_eq_zero] at hd
    exact ne₁₂_of_not_collinear h hd.symm
  have hc := contDiffAt_redrawCenter h
  have hr := (contDiffAt_const (c := a)).dist ℝ hc hp
  refine hc.prodMk (hr.congr_of_eventuallyEq ?_)
  filter_upwards [hr.continuousAt.eventually (lt_mem_nhds (dist_pos.mpr hp))] with p ht
  exact ite_eq_left ht

theorem contDiff_similarityAt (a p : Pt) :
    ContDiff ℝ ∞ (fun z : ℂ => similarityAt a z p) := by
  unfold similarityAt
  fun_prop

end Smoothness

section OuterDisks

def similarityDisk (a : Pt) (z : ℂ) (O : Disk) : Disk where
  center := similarityAt a z O.center
  radius := if z = 0 then O.radius else ‖z‖ * O.radius
  radius_pos := by
    split
    · exact O.radius_pos
    · rename_i hz
      exact mul_pos (norm_pos_iff.mpr hz) O.radius_pos

theorem similarityDisk_eq (a : Pt) (O : Disk) {z : ℂ} (hz : z ≠ 0) :
    similarityDisk a z O = (similarityAt_direct a hz).disk O := by
  simp [similarityDisk, IsDirectSimilarity.disk, hz]

@[simp] theorem similarityDisk_one (a : Pt) (O : Disk) : similarityDisk a 1 O = O := by
  simp [similarityDisk]

theorem tendsto_similarityDisk {α : Type*} {l : Filter α} {m : α → ℂ}
    (hm : Tendsto m l (𝓝 1)) (a : Pt) (O : Disk) :
    DiskTendsto (fun t => similarityDisk a (m t) O) l O :=
  DiskTendsto.of_similarityAt a O hm <|
    (hm.eventually_ne one_ne_zero).mono fun _ hz => ⟨hz, similarityDisk_eq a O hz⟩

end OuterDisks

variable {n : ℕ} (C : DiskChain n) (j : Fin n) (z : ℂ × ℂ)

def oppositeLeftEnd : Pt :=
  similarityAt (C.pos (.gate j upper)) z.1 (C.pos (tag j.castSucc.castSucc lower))

def oppositeRightEnd : Pt :=
  similarityAt (C.pos (.gate j lower)) z.2 (C.pos (tag j.succ.succ upper))

def oppositeLeftDisk : Disk :=
  redrawDisk (C.disk j.castSucc) (C.pos (.gate j upper)) (C.pos (.gate j lower))
    (oppositeLeftEnd C j z)

def oppositeRightDisk : Disk :=
  redrawDisk (C.disk j.succ) (C.pos (.gate j lower)) (C.pos (.gate j upper))
    (oppositeRightEnd C j z)

@[simp] theorem oppositeLeftEnd_initial :
    oppositeLeftEnd C j (1, 1) = C.pos (tag j.castSucc.castSucc lower) :=
  similarityAt_one _ _

@[simp] theorem oppositeRightEnd_initial :
    oppositeRightEnd C j (1, 1) = C.pos (tag j.succ.succ upper) :=
  similarityAt_one _ _

variable {C j}

theorem Wedge.oppositeLeft_initial (hl : Wedge C j.castSucc upper) :
    oppositeLeftDisk C j (1, 1) = C.disk j.castSucc := by
  rw [oppositeLeftDisk, oppositeLeftEnd_initial]
  exact hl.exit_triple.swap.initial

theorem Wedge.oppositeRight_initial (hr : Wedge C j.succ lower) :
    oppositeRightDisk C j (1, 1) = C.disk j.succ := by
  rw [oppositeRightDisk, oppositeRightEnd_initial]
  exact hr.entrance_triple.swap.initial

theorem Wedge.oppositeLeft_spec (hl : Wedge C j.castSucc upper) :
    DiskTendsto (oppositeLeftDisk C j) (𝓝 (1, 1)) (C.disk j.castSucc) ∧
      ∀ᶠ z in 𝓝 (1, 1), InscribedTriple (oppositeLeftDisk C j z)
        (C.pos (.gate j upper)) (C.pos (.gate j lower)) (oppositeLeftEnd C j z) :=
  hl.exit_triple.swap.redraw
    (tendsto_similarityAt (continuous_fst.tendsto ((1, 1) : ℂ × ℂ)) _ _)

theorem Wedge.oppositeRight_spec (hr : Wedge C j.succ lower) :
    DiskTendsto (oppositeRightDisk C j) (𝓝 (1, 1)) (C.disk j.succ) ∧
      ∀ᶠ z in 𝓝 (1, 1), InscribedTriple (oppositeRightDisk C j z)
        (C.pos (.gate j lower)) (C.pos (.gate j upper)) (oppositeRightEnd C j z) :=
  hr.entrance_triple.swap.redraw
    (tendsto_similarityAt (continuous_snd.tendsto ((1, 1) : ℂ × ℂ)) _ _)

theorem eventually_opposite_smooth (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ lower) :
    ∀ᶠ z in 𝓝 (1, 1),
      ContDiffAt ℝ ∞ (fun w => ((oppositeLeftDisk C j w).center, (oppositeLeftDisk C j w).radius)) z ∧
      ContDiffAt ℝ ∞ (fun w => ((oppositeRightDisk C j w).center, (oppositeRightDisk C j w).radius)) z := by
  have hC : ContDiff ℝ ∞ (oppositeLeftEnd C j) :=
    (contDiff_similarityAt _ _).comp contDiff_fst
  have hE : ContDiff ℝ ∞ (oppositeRightEnd C j) :=
    (contDiff_similarityAt _ _).comp contDiff_snd
  filter_upwards [hl.oppositeLeft_spec.2, hr.oppositeRight_spec.2] with z hL hR
  exact ⟨(contDiffAt_redrawDisk _ hL.noncollinear).comp z hC.contDiffAt,
    (contDiffAt_redrawDisk _ hR.noncollinear).comp z hE.contDiffAt⟩

end DelaunayChains.SaturatedGates
