module

public import DelaunayChains.MaximalChain.VariationMotion
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side
open scoped InnerProductSpace

theorem norm_rotation_dir (t : ℝ) : ‖(!₂[Real.cos t, -Real.sin t] : Pt)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

def rotateAbout (o : Pt) (t : ℝ) : Pt ≃ᵃⁱ[ℝ] Pt :=
  (directAlign (norm_rotation_dir t) o).trans (AffineIsometryEquiv.vaddConst ℝ o)

theorem isDirectMotion_rotateAbout (o : Pt) (t : ℝ) : IsDirectMotion (rotateAbout o t) :=
  rotateToAxis_quarter (norm_rotation_dir t)

theorem rotateAbout_apply (o : Pt) (t : ℝ) (p : Pt) :
    rotateAbout o t p = o + (Real.cos t • (p - o) + Real.sin t • quarterTurn (p - o)) := by
  let d : Pt := !₂[Real.cos t, -Real.sin t]
  change (!₂[⟪p - o, d⟫_ℝ, ⟪p - o, quarterTurn d⟫_ℝ] : Pt) + o = _
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [PiLp.inner_apply, Fin.sum_univ_two, d, quarterTurn, x, y] <;> ring

theorem x_rotateAbout (o : Pt) (t : ℝ) (p : Pt) :
    x (rotateAbout o t p) =
      x o + (Real.cos t * (x p - x o) - Real.sin t * (y p - y o)) := by
  simp [rotateAbout_apply, quarterTurn, x, y]
  ring

theorem y_rotateAbout (o : Pt) (t : ℝ) (p : Pt) :
    y (rotateAbout o t p) =
      y o + (Real.cos t * (y p - y o) + Real.sin t * (x p - x o)) := by
  simp [rotateAbout_apply, quarterTurn, x, y]

@[simp] theorem rotateAbout_zero (o p : Pt) : rotateAbout o 0 p = p := by
  simp [rotateAbout_apply]

@[simp] theorem rotateAbout_center (o : Pt) (t : ℝ) : rotateAbout o t o = o := by
  simp [rotateAbout_apply, quarterTurn, x, y]

theorem map_rotateAbout_center (O : Disk) (t : ℝ) : O.map (rotateAbout O.center t) = O := by
  simp [Disk.map]

theorem tendsto_rotateAbout (o p : Pt) : Tendsto (fun t => rotateAbout o t p) (𝓝 0) (𝓝 p) := by
  have h : Continuous (fun t => rotateAbout o t p) := by
    simp only [rotateAbout_apply]
    exact continuous_const.add ((Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const))
  simpa only [rotateAbout_zero] using h.tendsto 0

def rotationSign : Side → ℝ
  | upper => -1
  | lower => 1

theorem rotateAbout_arcPoint (O : Disk) (s : Side) (t a : ℝ) :
    rotateAbout O.center t (O.arcPoint s a) = O.arcPoint s (a + rotationSign s * t) := by
  cases s <;> refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [rotateAbout_apply, quarterTurn, Disk.arcPoint, rotationSign, x, y,
      Real.sin_add, Real.cos_add] <;> ring

variable {n : ℕ} {ι : Type*} {l : Filter ι} {C : DiskChain n} {D : ι → VariationData n}

theorem TendstoVariation.eventually_rail_of_rotated_exit (h : TendstoVariation D l C)
    (i : Fin (n + 1)) (s : Side) {θ : ι → ℝ} (hθ : Tendsto θ l (𝓝 0)) :
    ∀ᶠ t in l, (D t).disk i = C.disk i →
      (D t).pos (tag i.castSucc s) = C.pos (tag i.castSucc s) →
      (D t).pos (tag i.succ s) = rotateAbout (C.disk i).center (θ t) (C.pos (tag i.succ s)) →
      (D t).rail i s = C.rail i s + rotationSign s * (C.disk i).radius * θ t := by
  let a := (C.disk i).arcPos s (C.pos (tag i.succ s))
  let b := (C.disk i).arcPos s (C.pos (tag i.castSucc s))
  have hδ := (hθ.const_mul (rotationSign s)).const_add (a - b)
  rw [mul_zero, add_zero] at hδ
  filter_upwards [h.eventually_rail_of_advance i s hδ] with t ht hd hp hq
  have he : (C.disk i).arcPoint s (a + rotationSign s * θ t) =
      rotateAbout (C.disk i).center (θ t) (C.pos (tag i.succ s)) := by
    rw [← rotateAbout_arcPoint, show (C.disk i).arcPoint s a = _ from
      (C.disk i).arcPoint_arcPos s (C.exit_on i s)]
  rw [hd, hp, hq, ← add_assoc, add_sub_cancel] at ht
  rw [ht he, DiskChain.rail]
  dsimp only [a, b]
  ring

end DelaunayChains.MaximalChain
