module

public import DelaunayDirect.WeakPrice.Equivalence.EqualSignIncrement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set Filter
open scoped Topology

variable {V σ τ a e b r : ℝ} {w : ℝ → ℝ → ℝ}

theorem sign_mul_mem (hσ : |σ| = 1) (hr : r ∈ Icc (-1 : ℝ) 1) :
    σ * r ∈ Icc (-1 : ℝ) 1 := by
  rw [mem_Icc, ← abs_le, abs_mul, hσ, one_mul]
  exact abs_le.mpr hr

theorem continuous_signed_markDistance {α : Type*} [TopologicalSpace α]
    {e b r s : α → ℝ} (σ τ : ℝ) (he : Continuous e) (hb : Continuous b)
    (hr : Continuous r) (hs : Continuous s) :
    Continuous (fun x => markDistance (Δ σ τ (e x) (b x)) (e x) (b x) (r x) (s x)) := by
  unfold markDistance Δ Z
  fun_prop

namespace Candidate

variable (hw : Candidate V w)
include hw

theorem continuousOn_J_position (ha : a ∈ Ioo 0 π) (hσ : |σ| = 1) :
    ContinuousOn (J w σ a) (Icc (-1) 1) := by
  have hm : MapsTo (fun r => σ * r) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ hr => sign_mul_mem hσ hr
  have h := (hw.lipschitzOnWith_position ha).continuousOn.comp'
    (continuous_id.const_mul σ).continuousOn hm
  exact (h.const_mul (sin a)).sub continuousOn_const

theorem pairComparison_of_interior (he : e ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π)
    (hσ : |σ| = 1) (hτ : |τ| = 1)
    (h : ∀ ⦃r s : ℝ⦄, r ∈ Ioo (-1 : ℝ) 1 → s ∈ Ioo (-1 : ℝ) 1 →
      J w σ e r - J w τ b s ≤ V * markDistance (Δ σ τ e b) e b r s) :
    PairComparison V w σ τ e b := by
  let U := Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  have hcl : closure U = Icc (-1) 1 ×ˢ Icc (-1) 1 := by
    unfold U
    rw [closure_prod_eq, closure_Ioo (neg_lt_self zero_lt_one).ne]
  let F := fun x : ℝ × ℝ => J w σ e x.1 - J w τ b x.2
  let G := fun x : ℝ × ℝ => V * markDistance (Δ σ τ e b) e b x.1 x.2
  have hF : ContinuousOn F (closure U) := by
    rw [hcl]
    exact ((hw.continuousOn_J_position he hσ).comp continuousOn_fst mapsTo_fst_prod).sub
      ((hw.continuousOn_J_position hb hτ).comp continuousOn_snd mapsTo_snd_prod)
  have hG : Continuous G := (continuous_signed_markDistance σ τ
    continuous_const continuous_const continuous_fst continuous_snd).const_mul V
  have hle : ∀ x ∈ U, F x ≤ G x := fun _ hx => h hx.1 hx.2
  intro r hr s hs
  exact le_on_closure hle hF hG.continuousOn (x := (r, s)) (by rw [hcl]; exact ⟨hr, hs⟩)

theorem tendstoUniformlyOn_sin_mul_at_tip (ha : sin a = 0) :
    TendstoUniformlyOn (fun t r => sin t * w t r) (fun _ => 0)
      (𝓝[Ioo 0 π] a) (Icc (-1) 1) := by
  have hlim : Tendsto (fun t => |sin t| * (1 + V)) (𝓝[Ioo 0 π] a) (𝓝 0) := by
    simpa only [ha, abs_zero, zero_mul] using
      ((continuous_sin.abs.mul_const (1 + V)).continuousWithinAt
        (x := a) (s := Ioo 0 π)).tendsto
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_mem_nhdsWithin, hlim.eventually_lt_const hε] with t ht htε
  intro r hr
  rw [dist_comm, Real.dist_eq, sub_zero, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hw.abs_le ht hr) (abs_nonneg _)).trans_lt htε

theorem tendsto_J_at_tip (ha : sin a = 0) (hσ : |σ| = 1) (hr : r ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun t => J w σ t r) (𝓝[Ioo 0 π] a) (𝓝 (J w σ a r)) := by
  have h := (hw.tendstoUniformlyOn_sin_mul_at_tip ha).tendsto_at (sign_mul_mem hσ hr)
  simpa only [J, ha, zero_mul, id_eq] using h.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)

theorem pairComparison_zero_of_eventually (hσ : |σ| = 1)
    (h : ∀ᶠ t in 𝓝[>] 0, PairComparison V w σ τ t b) : PairComparison V w σ τ 0 b := by
  intro r hr s hs
  have hj := hw.tendsto_J_at_tip sin_zero hσ hr
  rw [nhdsWithin_Ioo_eq_nhdsGT pi_pos] at hj
  have hd : Continuous (fun t => V * markDistance (Δ σ τ t b) t b r s) :=
    (continuous_signed_markDistance σ τ continuous_id continuous_const
      continuous_const continuous_const).const_mul V
  exact le_of_tendsto_of_tendsto (hj.sub_const (J w τ b s)) hd.continuousWithinAt
    (h.mono fun _ ht => ht r hr s hs)

theorem pairComparison_pi_of_eventually (hτ : |τ| = 1)
    (h : ∀ᶠ t in 𝓝[<] π, PairComparison V w σ τ e t) : PairComparison V w σ τ e π := by
  intro r hr s hs
  have hj := hw.tendsto_J_at_tip sin_pi hτ hs
  rw [nhdsWithin_Ioo_eq_nhdsLT pi_pos] at hj
  have hd : Continuous (fun t => V * markDistance (Δ σ τ e t) e t r s) :=
    (continuous_signed_markDistance σ τ continuous_const continuous_id
      continuous_const continuous_const).const_mul V
  exact le_of_tendsto_of_tendsto (hj.const_sub (J w σ e r)) hd.continuousWithinAt
    (h.mono fun _ ht => ht r hr s hs)

theorem equal_sign_of_interior_angles (hσ : |σ| = 1)
    (h : ∀ ⦃e b : ℝ⦄, 0 < e → e < b → b < π → PairComparison V w σ σ e b)
    (he : 0 ≤ e) (heb : e < b) (hb : b ≤ π) : PairComparison V w σ σ e b := by
  have left {t : ℝ} (het : e < t) (ht : t < π) : PairComparison V w σ σ e t := by
    rcases he.eq_or_lt with rfl | he'
    · apply hw.pairComparison_zero_of_eventually hσ
      filter_upwards [Ioo_mem_nhdsGT het] with u hu
      exact h hu.1 hu.2 ht
    · exact h he' het ht
  rcases hb.eq_or_lt with rfl | hb'
  · apply hw.pairComparison_pi_of_eventually hσ
    filter_upwards [Ioo_mem_nhdsLT heb] with t ht
    exact left ht.1 ht.2
  · exact left heb hb'

theorem pos_pos_of_differential (hD : Differential V w)
    (he : 0 ≤ e) (heb : e < b) (hb : b ≤ π) : PairComparison V w 1 1 e b := by
  refine hw.equal_sign_of_interior_angles abs_one ?_ he heb hb
  intro u v hu huv hv
  exact hw.pairComparison_of_interior ⟨hu, huv.trans hv⟩ ⟨hu.trans huv, hv⟩ abs_one abs_one
    (fun _ _ hr hs => hw.pos_pos_interior hD hu huv hv hr hs)

theorem differential_iff_pos_pos :
    Differential V w ↔
      ∀ ⦃e b : ℝ⦄, 0 ≤ e → e < b → b ≤ π → PairComparison V w 1 1 e b :=
  ⟨fun hD _ _ => hw.pos_pos_of_differential hD, fun h =>
    hw.differential_of_pos_pos fun _ _ he heb hb => h he.le heb hb.le⟩

end Candidate

end DelaunayDirect.SaturatedPrice
