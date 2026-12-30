import DelaunayDirect.SaturatedTrials.Balance

namespace DelaunayDirect.SaturatedTrials

open DirectModel Real Filter Topology FaceData

noncomputable section

variable {m : ℕ}

def InteriorBounds (φ t h : ℝ) : Prop :=
  t ∈ Set.Ioo 0 π ∧ cos (φ + t) < h ∧ h < cos (φ - t)

theorem InteriorBounds.interior {φ t h z : ℝ} (hb : InteriorBounds φ t h)
    (hd : φ ∈ Set.Ioo 0 π) (hz : |z| ≤ 1) :
    PhysState.IsInterior ⟨φ, t, z * sin t, h⟩ := by
  refine ⟨hd.1, hd.2, hb.1.1, hb.1.2, ?_, hb.2⟩
  have hs := sin_pos_of_mem_Ioo hb.1
  change |z * sin t| ≤ sin t
  rw [abs_mul, abs_of_pos hs]
  exact mul_le_of_le_one_left hs.le hz

private theorem eventually_interiorBounds {q : Variables m} {φ t h : Variables m → ℝ}
    (hd : ContinuousAt φ q) (ht : ContinuousAt t q) (hh : ContinuousAt h q)
    (hb : InteriorBounds (φ q) (t q) (h q)) :
    ∀ᶠ r in 𝓝 q, InteriorBounds (φ r) (t r) (h r) :=
  (ht.eventually_mem (Ioo_mem_nhds hb.1.1 hb.1.2)).and
    (((continuous_cos.continuousAt.comp (hd.add ht)).eventually_lt hh hb.2.1).and
      (hh.eventually_lt (continuous_cos.continuousAt.comp (hd.sub ht)) hb.2.2))

structure Variables.Regular (q : Variables m) (w₀ : ℝ) : Prop extends q.Balanced w₀ where
  weight_pos : ∀ f, 0 < q.weight w₀ f
  width : ∀ j : Fin m, 0 < q.weight w₀ j.castSucc * sin (q.B j.castSucc) ∧
    q.weight w₀ j.castSucc * sin (q.B j.castSucc) = q.weight w₀ j.succ * sin (q.A j.succ)
  direction : ∀ i, q.φ w₀ i ∈ Set.Ioo 0 π
  decrease : ∀ f, q.B f < q.A f
  increase : ∀ j : Fin m, q.B j.castSucc < q.A j.succ
  before : ∀ j : Fin m, InteriorBounds (q.φ w₀ j.castSucc.succ)
    (q.B j.castSucc) (q.height w₀ j.castSucc)
  after : ∀ j : Fin m, InteriorBounds (q.φ w₀ j.succ.castSucc)
    (q.A j.succ) (q.height w₀ j.succ)

namespace Pattern.Strict

variable {P : Pattern m}

theorem eventually_direction (h : P.Strict) :
    ∀ᶠ q in 𝓝 P.coords, ∀ i, q.φ (P 0).w i ∈ Set.Ioo 0 π := by
  refine eventually_all.mpr fun i => (h.continuousAt_φ i).eventually_mem ?_
  rw [h.coords_φ]
  exact Ioo_mem_nhds (h.direction_mem i).1 (h.direction_mem i).2

theorem eventually_decrease (h : P.Strict) :
    ∀ᶠ q in 𝓝 P.coords, ∀ f, q.B f < q.A f := by
  refine eventually_all.mpr fun f => (Variables.continuous_B f).continuousAt.eventually_lt
    (Variables.continuous_A f).continuousAt ?_
  rw [h.coords_B, h.coords_A]
  exact h.decrease f

theorem eventually_increase (h : P.Strict) :
    ∀ᶠ q in 𝓝 P.coords, ∀ j : Fin m, q.B j.castSucc < q.A j.succ := by
  refine eventually_all.mpr fun j =>
    (Variables.continuous_B j.castSucc).continuousAt.eventually_lt
      (Variables.continuous_A j.succ).continuousAt ?_
  rw [h.coords_B, h.coords_A]
  exact h.increase j

theorem eventually_before (h : P.Strict) :
    ∀ᶠ q in 𝓝 P.coords, ∀ j : Fin m, InteriorBounds (q.φ (P 0).w j.castSucc.succ)
      (q.B j.castSucc) (q.height (P 0).w j.castSucc) := by
  refine eventually_all.mpr fun j => eventually_interiorBounds (h.continuousAt_φ _)
    (Variables.continuous_B _).continuousAt (h.continuousAt_height _) ?_
  simp only [h.coords_φ, h.coords_B, h.coords_height, φ_succ, (h.faces j.castSucc).height]
  exact ⟨(h.trial_angles j).1, (h.interior j).1.2.2.2.2.2⟩

theorem eventually_after (h : P.Strict) :
    ∀ᶠ q in 𝓝 P.coords, ∀ j : Fin m, InteriorBounds (q.φ (P 0).w j.succ.castSucc)
      (q.A j.succ) (q.height (P 0).w j.succ) := by
  refine eventually_all.mpr fun j => eventually_interiorBounds (h.continuousAt_φ _)
    (Variables.continuous_A _).continuousAt (h.continuousAt_height _) ?_
  rw [h.coords_φ, h.coords_A, h.coords_height, h.φ_castSucc]
  exact ⟨(h.trial_angles j).2, (h.interior j).2.2.2.2.2.2⟩

theorem eventually_regular (h : P.Strict) :
    ∀ᶠ q in 𝓝 P.coords, q.Regular (P 0).w := by
  filter_upwards [h.eventually_balanced, h.eventually_weight_pos, h.eventually_width,
    h.eventually_direction, h.eventually_decrease, h.eventually_increase,
    h.eventually_before, h.eventually_after] with q hb hw hx hd hl ho hi hj
  exact ⟨hb, hw, hx, hd, hl, ho, hi, hj⟩

end Pattern.Strict

end

end DelaunayDirect.SaturatedTrials
