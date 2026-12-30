import DelaunayDirect.MinimalFailure.JumpSupport

namespace DelaunayDirect.MinimalFailure
open Real Scaled Coordinates Filter
open scoped Topology
noncomputable section

namespace JumpPropagation

variable {p : List Bool}

def residualMap (u : Row p) :
    LinearMap.ker (constraints u) →ₗ[ℝ] (FaceGroup u → ℝ) :=
  LinearMap.pi fun g => (residualDiff u g).domRestrict _

theorem exists_null_direction (u : Row p)
    (hd : Fintype.card (Saturated u) + 1 < Fintype.card (Trial p) - 2) :
    ∃ v : Xi p, v ≠ 0 ∧ v ∈ LinearMap.ker (constraints u) ∧
      ∀ g, residualDiff u g v = 0 := by
  have lt : Module.finrank ℝ (FaceGroup u → ℝ) <
      Module.finrank ℝ (LinearMap.ker (constraints u)) := by
    rw [Module.finrank_pi, group_count]
    exact hd.trans_le (finrank_ker u)
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := residualMap u) lt)
  exact ⟨v.val, fun e => hn (Subtype.ext e), v.property,
    fun g => congrFun (LinearMap.mem_ker.mp hv) g⟩

theorem eq_zero_of_sumSquares_le (ξ : Xi p) {v : Xi p}
    (h : ∀ᶠ τ : ℝ in 𝓝 0, sumSquares (ξ + τ • v) ≤ sumSquares ξ) : v = 0 := by
  by_contra hv
  have lim : Tendsto (fun τ : ℝ => -τ) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  have hn : ∀ᶠ τ : ℝ in 𝓝[≠] 0, τ ≠ 0 := self_mem_nhdsWithin
  obtain ⟨τ, hτ, ha, hb⟩ := (hn.and ((h.and (lim.eventually h)).filter_mono
    nhdsWithin_le_nhds)).exists
  rw [neg_smul, ← sub_eq_add_neg] at hb
  have hp := mul_pos (sq_pos_of_ne_zero hτ) (sumSquares_pos hv)
  linarith only [ha, hb, hp, sumSquares_average ξ v τ]

abbrev Exceptional (u : Row p) :=
  {j : Trial p // |(Variations.base p u).ratio j.1.castSucc| < 1}

end JumpPropagation

open JumpPropagation
namespace ProjectedMaximum

variable {V : ℝ} {p : List Bool} {u : Row p} {v : Xi p}
  (h : ProjectedMaximum V p (start u) (moves p u) (finish u)) (hV : 159 / 100 ≤ V)
include h hV

theorem common_tangent (hr : ∀ g, residualDiff u g v = 0) :
    ∃ d : ℝ, ∀ η, HasDerivAt (fun τ : ℝ => branch V u η (base u + τ • v)) d 0 ∧
      ∀ τ : ℝ, E V (start u) (moves p u) (finish u) + τ * d ≤
        branch V u η (base u + τ • v) := by
  let d := (∑ g, decreaseDiff u g v) - V * directionSum u sin v
  refine ⟨d, fun η => ?_⟩
  have hd : HasDerivAt (fun τ : ℝ => branch V u η (base u + τ • v)) d 0 := by
    simpa only [branchDiff_apply, hr, mul_zero, add_zero, d] using h.branch_deriv η v
  refine ⟨hd, fun τ => ?_⟩
  rw [← h.branch_base hV η, ← hd.deriv]
  exact h.branch_tangent η v τ

theorem tangent_bounds (hv : v ∈ LinearMap.ker (constraints u)) {d : ℝ}
    (hd : ∀ η, ∀ τ : ℝ, E V (start u) (moves p u) (finish u) + τ * d ≤
      branch V u η (base u + τ • v)) :
    ∀ᶠ τ : ℝ in 𝓝 0,
      let ξ := base u + τ • v
      let r := labeled u ξ
      let e₀ := E V (start u) (moves p u) (finish u)
      let e := E V (start r) (moves p r) (finish r)
      e₀ + τ * d ≤ e ∧ e ≤ e₀ ∧ (e = e₀ → sumSquares ξ ≤ sumSquares (base u)) := by
  have lim : Tendsto (fun τ : ℝ => base u + τ • v) (𝓝 0) (𝓝 (base u)) := by
    simpa using (show Continuous (fun τ : ℝ => base u + τ • v) by fun_prop).tendsto 0
  filter_upwards [lim.eventually (h.jump_minimum_near hV)] with τ hτ
  obtain ⟨hn, hs, _, ⟨⟨η, he⟩, _⟩⟩ := hτ (h.jump_line hv τ)
  refine ⟨(hd η τ).trans_eq he, h.maximal hn, fun eq => ?_⟩
  rw [sumSquares_base, ← hs]
  exact h.secondary hn eq

theorem jump_flat (hv : v ∈ LinearMap.ker (constraints u))
    (hr : ∀ g, residualDiff u g v = 0) :
    ∀ᶠ τ : ℝ in 𝓝 0,
      let ξ := base u + τ • v
      let r := labeled u ξ
      E V (start r) (moves p r) (finish r) = E V (start u) (moves p u) (finish u) ∧
        sumSquares ξ ≤ sumSquares (base u) := by
  obtain ⟨d, hd⟩ := h.common_tangent hV hr
  have bounds := h.tangent_bounds hV hv (fun η => (hd η).2)
  have hm : IsLocalMax (fun τ : ℝ => τ * d) 0 := by
    filter_upwards [bounds] with τ hτ
    change τ * d ≤ 0 * d
    rw [zero_mul]
    exact (add_le_iff_nonpos_right _).mp (hτ.1.trans hτ.2.1)
  have hz := hm.hasDerivAt_eq_zero (hasDerivAt_mul_const d)
  filter_upwards [bounds] with τ hτ
  have eq := hτ.2.1.antisymm (by simpa only [hz, mul_zero, add_zero] using hτ.1)
  exact ⟨eq, hτ.2.2 eq⟩

theorem jump_rank : Fintype.card (Trial p) - Fintype.card (Saturated u) ≤ 3 := by
  by_contra! lt
  obtain ⟨v, hn, hv, hr⟩ := exists_null_direction u (by omega)
  exact hn (eq_zero_of_sumSquares_le (base u) ((h.jump_flat hV hv hr).mono fun _ hτ => hτ.2))

theorem exceptional_count : Fintype.card (Exceptional u) ≤ 3 := by
  have hc : Fintype.card (Exceptional u) =
      Fintype.card (Trial p) - Fintype.card (Saturated u) := by
    rw [← Fintype.card_subtype_compl (fun j : Trial p =>
      |(Variations.base p u).ratio j.1.castSucc| = 1)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun j =>
      ⟨fun hj => hj.ne, (h.ratio_at _).1.lt_of_ne⟩)
  exact hc.trans_le (h.jump_rank hV)

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
