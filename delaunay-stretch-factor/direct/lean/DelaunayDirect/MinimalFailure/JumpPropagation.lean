import DelaunayDirect.MinimalFailure.JumpSpace
import DelaunayDirect.MinimalFailure.Variations
import DelaunayDirect.MinimalFailure.FaceMoments

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Filter
open scoped Topology
noncomputable section

namespace JumpPropagation

variable {p : List Bool}

def base (u : Row p) : Xi p :=
  ((start u).1, fun j => jump (step false (u j.1.castSucc) (u j.1.succ)))

theorem sum_trials (f : MoveStep → ℝ) (F : List MoveStep → ℝ) (hn : F [] = 0)
    (hc : ∀ m l, F (m :: l) = f m + F l) (hf : ∀ w s r, f (.face w s r) = 0)
    (u : Row p) :
    (∑ j : Trial p, f (step false (u j.1.castSucc) (u j.1.succ))) = F (moves p u) := by
  have hall : (∑ i, f (AngleVariation.moveAt u i)) = F (moves p u) := by
    simpa using AngleVariation.sum_from f F hn hc u 0
  refine Eq.trans ?_ hall
  apply Fintype.sum_of_injective (fun j : Trial p => j.1) Subtype.val_injective
  · intro i hi
    have ht : p[i] = true := Bool.eq_true_of_not_eq_false fun e => hi ⟨⟨i, e⟩, rfl⟩
    rw [AngleVariation.moveAt, ht, step, hf]
  · intro j
    rw [AngleVariation.moveAt, j.2]

theorem trial_count (u : Row p) :
    Fintype.card (Trial p) + faceCount (moves p u) = (moves p u).length := by
  have h := sum_trials (fun m => if m.isFace then 0 else 1)
    (fun l => (l.length : ℝ) - faceCount l) (by simp [faceCount])
    (by intro m l; cases m <;> simp [faceCount, MoveStep.isFace] <;> ring)
    (by intros; rfl) u
  simp only [step, MoveStep.isFace, Bool.false_eq_true, ite_false, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact_mod_cast eq_sub_iff_add_eq.mp h

theorem sum_base (u : Row p) :
    (∑ j, (base u).2 j) = ((moves p u).map jump).sum :=
  sum_trials jump (fun l => (l.map jump).sum) rfl (by intros; simp) (by intros; rfl) u

theorem sumSquares_base (u : Row p) : sumSquares (base u) = xiSq (start u) (moves p u) := by
  unfold sumSquares xiSq
  exact congrArg ((start u).1 ^ 2 + ·) (sum_trials (fun m => jump m ^ 2)
    (fun l => (l.map fun m => jump m ^ 2).sum) rfl (by intros; simp)
    (by intros; simp [jump]) u)

def decrease (u : Row p) (i : Fin p.length) : ℝ :=
  (u i.castSucc).2.2.1 - (u i.succ).2.2.1

private def width : Triple →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _
private def ordinate : Triple →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ _ _)
private def height : Triple →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ _ _)

private def rotate (l : ℝ) : Triple →ₗ[ℝ] Triple :=
  (cos l • width - sin l • ordinate).prod ((sin l • width + cos l • ordinate).prod height)

def propagate (u : Row p) : Fin (p.length + 1) → Xi p →ₗ[ℝ] Triple :=
  Fin.induction (motive := fun _ => Xi p →ₗ[ℝ] Triple)
    ((initial p).smulRight (0, -1, (start u).2.h)) fun i g =>
      if hi : p[i] = false then
        g - (coordinate ⟨i, hi⟩).smulRight (0, 1, cos (u i.castSucc).2.1)
      else (rotate (decrease u i)).comp g

theorem entry (u : Row p) (ξ : Xi p) :
    propagate u 0 ξ = (0, -ξ.1, ξ.1 * (start u).2.h) := by
  simp [propagate, initial, Prod.smul_mk]

theorem face (u : Row p) (ξ : Xi p) (i : Fin p.length) (hi : p[i] = true) :
    let d := propagate u i.castSucc ξ
    let l := decrease u i
    propagate u i.succ ξ = (d.1 * cos l - d.2.1 * sin l, d.1 * sin l + d.2.1 * cos l, d.2.2) := by
  have ne : ¬ p[i] = false := by simp [hi]
  rw [propagate, Fin.induction_succ, dite_eq_right ne]
  simp [rotate, width, ordinate, height, mul_comm]

theorem trial (u : Row p) (ξ : Xi p) (j : Trial p) :
    let d := propagate u j.1.castSucc ξ
    propagate u j.1.succ ξ = (d.1, d.2.1 - ξ.2 j, d.2.2 - ξ.2 j * cos (u j.1.castSucc).2.1) := by
  rw [propagate, Fin.induction_succ, dite_eq_left j.2]
  simp [coordinate, Prod.smul_mk, Prod.sub_def]

theorem continuous_propagate (u : Row p) (i : Fin (p.length + 1)) :
    Continuous (propagate u i) :=
  (propagate u i).continuous_of_finiteDimensional

def terminal (u : Row p) : Xi p →ₗ[ℝ] Triple := propagate u (Fin.last p.length)

def directionSum (u : Row p) (f : ℝ → ℝ) : Xi p →ₗ[ℝ] ℝ :=
  f (start u).2.φ • initial p +
    (∑ j : Trial p, f (u j.1.castSucc).2.1 • coordinate j) +
    f (finish u).2.φ • ordinate.comp (terminal u)

theorem directionSum_apply (u : Row p) (f : ℝ → ℝ) (ξ : Xi p) :
    directionSum u f ξ = ξ.1 * f (start u).2.φ +
      (∑ j : Trial p, ξ.2 j * f (u j.1.castSucc).2.1) + (terminal u ξ).2.1 * f (finish u).2.φ := by
  simp [directionSum, LinearMap.sum_apply, initial, coordinate, ordinate, mul_comm]

theorem directionSum_eq (u v : Row p) (hφ : ∀ i, (v i).2.1 = (u i).2.1)
    (hy : (terminal u (base v)).2.1 = (finish v).1) (f : ℝ → ℝ) :
    directionSum u f (base v) = moment f (directions (start v) (moves p v) (finish v)) := by
  have ht := sum_trials (fun m => jump m * f m.src.φ) (trialSum f) rfl
    (trialSum_cons f) (by intros; simp [jump]) v
  rw [directionSum_apply, hy, moment_directions, ← ht]
  simp only [base, start, finish, step, MoveStep.src, decode, hφ]

def constraints (u : Row p) : Xi p →ₗ[ℝ] Triple :=
  let e := terminal u
  (width.comp e).prod ((height.comp e - (finish u).2.h • ordinate.comp e).prod
    (directionSum u fun _ => 1))

theorem constraints_iff (u : Row p) (ξ : Xi p) :
    constraints u ξ = (0, 0, 1) ↔
      (terminal u ξ).1 = 0 ∧ (terminal u ξ).2.2 = (finish u).2.h * (terminal u ξ).2.1 ∧
      ξ.1 + (∑ j, ξ.2 j) + (terminal u ξ).2.1 = 1 := by
  simp [constraints, width, height, ordinate, directionSum_apply, sub_eq_zero]

theorem finrank_ker (u : Row p) :
    Fintype.card (Trial p) - 2 ≤ Module.finrank ℝ (LinearMap.ker (constraints u)) :=
  ker_bound (constraints u)

structure Positive (u : Row p) (ξ : Xi p) : Prop where
  first : 0 < ξ.1
  jumps : ∀ j, 0 < ξ.2 j
  last : 0 < (terminal u ξ).2.1
  middle : ∀ i, i ≠ 0 → i ≠ Fin.last p.length → 0 < (propagate u i ξ).1

theorem Positive.near {u : Row p} {ξ : Xi p} (h : Positive u ξ) :
    ∀ᶠ ζ in 𝓝 ξ, Positive u ζ := by
  have first := (continuous_fst.tendsto ξ).eventually_const_lt h.first
  have jumps : ∀ᶠ ζ in 𝓝 ξ, ∀ j, 0 < ζ.2 j :=
    eventually_all.mpr fun j =>
      ((continuous_snd.tendsto ξ).apply_nhds j).eventually_const_lt (h.jumps j)
  have lim (i) := (continuous_propagate u i).tendsto ξ
  have last := (lim (Fin.last p.length)).snd_nhds.fst_nhds.eventually_const_lt h.last
  have mid : ∀ᶠ ζ in 𝓝 ξ, ∀ i, i ≠ 0 → i ≠ Fin.last p.length → 0 < (propagate u i ζ).1 :=
    eventually_all.mpr fun i => eventually_imp_distrib_left.mpr fun hi =>
      eventually_imp_distrib_left.mpr fun hj =>
        (lim i).fst_nhds.eventually_const_lt (h.middle i hi hj)
  filter_upwards [first, jumps, last, mid] with ζ ha hj hc hm
  exact ⟨ha, hj, hc, hm⟩

end JumpPropagation

open JumpPropagation
namespace ProjectedMaximum

variable {V : ℝ} {p : List Bool} {u : Row p}
    (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
include h

theorem jump_count (hV : 159 / 100 ≤ V) :
    1 ≤ Fintype.card (Trial p) ∧ faceCount (moves p u) = Fintype.card (Trial p) + 1 := by
  obtain ⟨m, hm, hl, hf⟩ := h.shortest.pattern hV
  have hc := trial_count u
  omega

theorem propagate_base (i : Fin (p.length + 1)) :
    propagate u i (base u) = (x (decode (u i)), y (decode (u i)), b (decode (u i))) := by
  induction i using Fin.induction with
  | zero =>
    rw [JumpPropagation.entry]
    change _ = (x (start u), y (start u), b (start u))
    simp [x, y, b, base, h.entry]
  | succ i ih =>
    obtain ⟨hm, hd⟩ := step_at h.path i
    cases hi : p[i] with
    | true =>
      rw [hi, step] at hm hd
      obtain ⟨_, _, _, hh, _⟩ := (h.shortest.move hm).1
      obtain ⟨hx, hy, hb⟩ := face_rotation (u i.castSucc).1 hh
      rw [face u _ i hi, ih, ← hd]
      exact Prod.ext hx.symm (Prod.ext hy.symm hb.symm)
    | false =>
      rw [hi, step] at hm
      have eqs := ClosedTrial.equations (h.shortest.move hm).1
      rw [trial u _ ⟨i, hi⟩]
      simp only [ih]
      exact Prod.ext eqs.width (Prod.ext (trial_ordinate _ _ _ _).symm eqs.height.symm)

theorem terminal_base :
    terminal u (base u) = (0, (finish u).1, (finish u).1 * (finish u).2.h) := by
  rw [terminal, h.propagate_base]
  change (x (finish u), y (finish u), b (finish u)) = _
  simp [x, y, b, h.exit]

theorem jump_constraints : constraints u (base u) = (0, 0, 1) := by
  rw [constraints_iff, h.terminal_base, sum_base]
  exact ⟨rfl, mul_comm .., (S_eq ..).symm.trans h.unit⟩

theorem jump_fiber (ξ : Xi p) :
    constraints u ξ = (0, 0, 1) ↔ ξ - base u ∈ LinearMap.ker (constraints u) := by
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, h.jump_constraints]

theorem jump_line {v : Xi p} (hv : v ∈ LinearMap.ker (constraints u)) (τ : ℝ) :
    constraints u (base u + τ • v) = (0, 0, 1) := by
  rw [h.jump_fiber, add_sub_cancel_left]
  exact Submodule.smul_mem _ _ hv

theorem jump_positive : Positive u (base u) := by
  refine ⟨h.cut_weight_pos 0, ?_, ?_, ?_⟩
  · intro j
    have hm := (step_at h.path j.1).1
    rw [j.2, step] at hm
    exact ClosedTrial.mu_pos (h.shortest.move hm).1 (h.shortest.trial_strict hm)
  · rw [h.terminal_base]
    exact h.cut_weight_pos (Fin.last p.length)
  · intro i hi hj
    rw [h.propagate_base]
    have hs := h.interior_at i hi hj
    exact mul_pos (h.cut_weight_pos i) (sin_pos_of_pos_of_lt_pi hs.2.2.1 hs.2.2.2.1)

theorem jump_line_near {v : Xi p} (hv : v ∈ LinearMap.ker (constraints u)) :
    ∀ᶠ τ : ℝ in 𝓝 0, constraints u (base u + τ • v) = (0, 0, 1) ∧
      Positive u (base u + τ • v) := by
  have lim : Tendsto (fun τ : ℝ => base u + τ • v) (𝓝 0) (𝓝 (base u)) := by
    simpa using (show Continuous (fun τ : ℝ => base u + τ • v) by fun_prop).tendsto 0
  filter_upwards [lim.eventually h.jump_positive.near] with τ hτ
  exact ⟨h.jump_line hv τ, hτ⟩

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
