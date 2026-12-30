import DelaunayDirect.MinimalFailure.JumpPolar
import DelaunayDirect.MinimalFailure.Variations
import DelaunayDirect.MinimalFailure.LocalFeasibility
import DelaunayDirect.MinimalFailure.JumpPropagation

namespace DelaunayDirect.MinimalFailure
open DirectModel Real Scaled Coordinates Filter
open scoped Topology
noncomputable section

namespace JumpPropagation

variable {p : List Bool} {u r : Row p} {ξ : Xi p}

def recover (u : Row p) (ξ : Xi p) : Row p :=
  fun i => polar (propagate u i ξ) (u i).2.1 (u i).2.2.2.1

theorem continuousAt_recover (hw : ∀ i, 0 < (recover u ξ i).1) :
    ContinuousAt (recover u) ξ := by
  refine continuousAt_pi.mpr fun i => ?_
  have hi : 0 < radius (propagate u i ξ) := hw i
  exact (continuousAt_polar hi _ _).comp (continuous_propagate u i).continuousAt

theorem recover_entry (ht : (start u).2.t = π) (hw : 0 < ξ.1) :
    start (recover u ξ) = (ξ.1, (start u).2) := by
  have he := polar_eq (ξ.1, (start u).2) hw ⟨pi_pos.le.trans_eq ht.symm, ht.le⟩
  simp only [toTriple, x, y, b, ht, sin_pi, cos_pi, mul_zero, mul_neg_one] at he
  rw [start, recover, entry]
  exact congrArg decode he

theorem recover_exit (ht : (finish u).2.t = 0) (hw : 0 < (terminal u ξ).2.1)
    (he : constraints u ξ = (0, 0, 1)) :
    finish (recover u ξ) = ((terminal u ξ).2.1, (finish u).2) := by
  obtain ⟨hx, hb, _⟩ := (constraints_iff u ξ).mp he
  have hd := polar_eq ((terminal u ξ).2.1, (finish u).2) hw
    ⟨ht.ge, ht.le.trans pi_pos.le⟩
  simp only [toTriple, x, y, b, ht, sin_zero, cos_zero, mul_zero, mul_one] at hd
  have eq : terminal u ξ =
      (0, (terminal u ξ).2.1, (terminal u ξ).2.1 * (finish u).2.h) :=
    Prod.ext hx (Prod.ext rfl (hb.trans (mul_comm ..)))
  change decode (polar (terminal u ξ) _ _) = _
  rw [eq]
  exact congrArg decode hd

theorem Positive.width_nonneg (hp : Positive u ξ) (he : constraints u ξ = (0, 0, 1))
    (i : Fin (p.length + 1)) : 0 ≤ (propagate u i ξ).1 := by
  by_cases hi : i = 0
  · rw [hi, entry]
  by_cases hj : i = Fin.last p.length
  · subst i
    exact ((constraints_iff u ξ).mp he).1.ge
  exact (hp.middle i hi hj).le

structure Reconstructed (u : Row p) (ξ : Xi p) (r : Row p) : Prop where
  affine : constraints u ξ = (0, 0, 1)
  positive : Positive u ξ
  bounds : Variations.OpenBounds p r
  orient : ∀ i, (r i).2.1 = (u i).2.1
  entry : start r = (ξ.1, (start u).2)
  exit : finish r = ((terminal u ξ).2.1, (finish u).2)
  scaled : ∀ i, toTriple (decode (r i)) = propagate u i ξ
  face : ∀ i : Fin p.length, p[i] = true →
    let a := decode (r i.castSucc)
    let c := decode (r i.succ)
    a.1 = c.1 ∧ a.2.h = c.2.h ∧ a.2.t - c.2.t = decrease u i ∧
      |c.2.φ - a.2.φ| ≤ a.2.t - c.2.t
  trial : ∀ j : Trial p, TrialData (decode (r j.1.castSucc)) (decode (r j.1.succ)) (ξ.2 j)

theorem Reconstructed.coordinates (hr : Reconstructed u ξ r) (i : Fin (p.length + 1)) :
    let d := propagate u i ξ
    let a := decode (r i)
    a.1 = radius d ∧ a.2.h = d.2.2 / a.1 ∧
      sin a.2.t = d.1 / a.1 ∧ cos a.2.t = d.2.1 / a.1 := by
  rw [← hr.scaled i]
  have hw : 0 < (decode (r i)).1 := hr.bounds.weight i
  constructor
  · simp only [radius, toTriple, norm_sq, sqrt_sq hw.le]
  · simp only [toTriple, b, x, y, mul_div_cancel_left₀ _ hw.ne', and_self]

theorem Reconstructed.base_eq (hr : Reconstructed u ξ r) : base r = ξ := by
  exact Prod.ext (congrArg (fun a : Endpoint => a.1) hr.entry) (funext fun j => (hr.trial j).jump)

theorem Reconstructed.moment_eq (hr : Reconstructed u ξ r) (f : ℝ → ℝ) :
    moment f (directions (start r) (moves p r) (finish r)) = directionSum u f ξ := by
  have hy : (terminal u (base r)).2.1 = (finish r).1 := by rw [hr.base_eq, hr.exit]
  rw [← directionSum_eq u r hr.orient hy, hr.base_eq]

theorem Reconstructed.unit (hr : Reconstructed u ξ r) :
    S (start r) (moves p r) (finish r) = 1 := by
  rw [S_eq, hr.entry, hr.exit, ← sum_base, hr.base_eq]
  exact ((constraints_iff u ξ).mp hr.affine).2.2

theorem Reconstructed.xiSq_eq (hr : Reconstructed u ξ r) :
    xiSq (start r) (moves p r) = sumSquares ξ := by
  rw [← sumSquares_base, hr.base_eq]

end JumpPropagation

open JumpPropagation
namespace ProjectedMaximum

variable {V : ℝ} {p : List Bool} {u : Row p}
  (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
include h

theorem recover_base : recover u (base u) = u := by
  funext i
  have hs : ClosedState (decode (u i)).2 := by
    rcases cut_eq p u i with e | ⟨m, hm, e⟩
    · rw [e]; exact h.ends.2.2
    · rw [e]; exact (h.path.move hm).ends.1.2
  rw [recover, h.propagate_base]
  exact polar_eq (decode (u i)) (h.cut_weight_pos i) ⟨hs.t₀, hs.tπ⟩

theorem recover_limit : Tendsto (recover u) (𝓝 (base u)) (𝓝 u) := by
  have hw : ∀ i, 0 < (recover u (base u) i).1 := by
    rw [h.recover_base]
    exact h.cut_weight_pos
  simpa only [h.recover_base] using (continuousAt_recover hw).tendsto

theorem decrease_near :
    ∀ᶠ ξ in 𝓝 (base u), ∀ i : Fin p.length,
      decrease (recover u ξ) i - decrease u i ∈ Set.Ioo (-(2 * π)) (2 * π) := by
  have lim (j) := (h.recover_limit.apply_nhds j).snd_nhds.snd_nhds.fst_nhds
  refine eventually_all.mpr fun i => ?_
  have hd : Tendsto (fun ξ => decrease (recover u ξ) i - decrease u i) (𝓝 (base u)) (𝓝 0) := by
    have ht : Tendsto (fun ξ => decrease (recover u ξ) i) (𝓝 (base u)) (𝓝 (decrease u i)) :=
      (lim i.castSucc).sub (lim i.succ)
    simpa only [sub_self] using ht.sub_const (decrease u i)
  exact hd.eventually_mem (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr two_pi_pos, two_pi_pos⟩)

theorem trial_cuts (j : Trial p) :
    j.1.castSucc ≠ 0 ∧ j.1.succ ≠ Fin.last p.length ∧
      (u j.1.castSucc).2.1 = (u j.1.succ).2.1 := by
  have hm := (step_at h.path j.1).1
  rw [j.2, step] at hm
  obtain ⟨_, _, _, _, hs, hr, hφ, _⟩ := (h.shortest.move hm).1
  refine ⟨?_, ?_, hφ⟩
  · intro e
    rw [e, show (decode (u 0)).2.t = π from h.entry, sin_pi] at hs
    exact lt_irrefl _ hs
  · intro e
    rw [e, show (decode (u (Fin.last p.length))).2.t = 0 from h.exit, sin_zero] at hr
    exact lt_irrefl _ hr

theorem reconstruction_near :
    ∀ᶠ ξ in 𝓝 (base u), constraints u ξ = (0, 0, 1) → Reconstructed u ξ (recover u ξ) := by
  filter_upwards [h.jump_positive.near, h.open_near h.recover_limit, h.decrease_near]
    with ξ hp ho hn he
  have eq (i) : toTriple (decode (recover u ξ i)) = propagate u i ξ :=
    toTriple_polar (hp.width_nonneg he i) (ho.weight i) _ _
  refine ⟨he, hp, ho, fun _ => rfl, recover_entry h.entry hp.first,
    recover_exit h.exit hp.last he, eq, ?_, ?_⟩
  · intro i hi a c
    have rot : toTriple c = (x a * cos (decrease u i) - y a * sin (decrease u i),
        x a * sin (decrease u i) + y a * cos (decrease u i), b a) := by
      dsimp only [a, c]
      rw [eq, face u ξ i hi, ← eq i.castSucc]
      rfl
    obtain ⟨hw, hh, hl⟩ := face_of_rotation (ho.weight _) (ho.weight _) rot (hn i)
    exact ⟨hw, hh, hl, (h.base_allowed.guard i hi).trans_eq hl.symm⟩
  · intro j
    obtain ⟨hi, hj, hφ⟩ := h.trial_cuts j
    have hs := ho.middle _ hi j.1.castSucc_ne_last
    have hr := ho.middle _ j.1.succ_ne_zero hj
    refine trial_of_jump (ho.weight _) ⟨hs.1, hs.2.1⟩ ⟨hr.1, hr.2.1⟩ hφ (hp.jumps j) ?_
    rw [eq, trial u ξ j, ← eq j.1.castSucc]
    rfl

theorem reconstruction_line {v : Xi p} (hv : v ∈ LinearMap.ker (constraints u)) :
    ∀ᶠ τ : ℝ in 𝓝 0, Reconstructed u (base u + τ • v) (recover u (base u + τ • v)) := by
  have lim : Tendsto (fun τ : ℝ => base u + τ • v) (𝓝 0) (𝓝 (base u)) := by
    simpa using (show Continuous (fun τ : ℝ => base u + τ • v) by fun_prop).tendsto 0
  filter_upwards [lim.eventually h.reconstruction_near] with τ ht
  exact ht (h.jump_line hv τ)

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
