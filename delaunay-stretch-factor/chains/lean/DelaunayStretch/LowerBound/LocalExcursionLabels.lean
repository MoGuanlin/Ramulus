module

public import DelaunayStretch.LowerBound.ExcursionLabels
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch
open Set Filter Real Asymptotics
open scoped Topology

theorem Disk.dist_eq_sinc_half_arcPos (O : Disk) (s : Side) {p q : Pt}
    (hp : p ∈ O.circle) (hq : q ∈ O.circle) :
    dist p q = sinc (|O.arcPos s p - O.arcPos s q| / 2) *
      |O.radius * (O.arcPos s p - O.arcPos s q)| := by
  have hd : dist p q = 2 * O.radius * sin (|O.arcPos s p - O.arcPos s q| / 2) := by
    rcases le_total (O.arcPos s p) (O.arcPos s q) with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact O.dist_eq_sin_half_arcPos s hp hq h
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact O.dist_eq_sin_half_arcPos s hq hp h
  have hs (x : ℝ) : sin x = sinc x * x := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]
  rw [hd, hs, abs_mul, abs_of_pos O.radius_pos]
  ring

namespace LowerBound.TwoWingChain

variable {R : ODERootData} (C : LowerNumericCertificate R) {n : ℕ} (hn : 0 < n)
  {i : Fin (wingCount R n + wingCount R n + 1)} {s : Side} {z w : Pt} {η : ℝ}

theorem dist_eq_sinc_mul_abs_excursionLabel_sub (hw : w ∈ arc C n i s)
    (hz : z ∈ arc C n i s) :
    let O := (twoWingChain C n).disk i
    dist w z = sinc (|O.arcPos s w - O.arcPos s z| / 2) *
      |excursionLabel C hn w - excursionLabel C hn z| := by
  have hΓ := (arc_subset_fullRail C i s).trans (fullRail_subset_railCurve C n s)
  rw [excursionLabel_eq_railLabel C hn (hΓ hw), excursionLabel_eq_railLabel C hn (hΓ hz),
    railLabel_sub C hn hz hw]
  exact Disk.dist_eq_sinc_half_arcPos _ s ((mem_arc_iff C).mp hw).1 ((mem_arc_iff C).mp hz).1

theorem tendsto_sinc_half_arcPos_sub (hz : z ∈ arc C n i s) :
    let O := (twoWingChain C n).disk i
    Tendsto (fun w => sinc (|O.arcPos s w - O.arcPos s z| / 2)) (𝓝[arc C n i s] z) (𝓝 1) := by
  let O := (twoWingChain C n).disk i
  have ht := (continuousOn_arcPos C i s z hz).tendsto
  have hθ : Tendsto (fun w => |O.arcPos s w - O.arcPos s z| / 2) (𝓝[arc C n i s] z) (𝓝 0) := by
    simpa only [O, sub_self, abs_zero, zero_div] using
      (ht.sub (tendsto_const_nhds (x := O.arcPos s z))).abs.div_const 2
  simpa only [Function.comp_def, sinc_zero] using (continuous_sinc.tendsto 0).comp hθ

theorem eventually_abs_excursionLabel_sub_le_arc (hz : z ∈ arc C n i s) (hη : 0 < η) :
    ∀ᶠ w in 𝓝[arc C n i s] z,
      |excursionLabel C hn w - excursionLabel C hn z| ≤ (1 + η) * dist w z := by
  have ht := (tendsto_sinc_half_arcPos_sub C hz).const_mul (1 + η)
  have hlt : 1 < (1 + η) * 1 := by
    rw [mul_one]
    exact lt_add_of_pos_right _ hη
  filter_upwards [eventually_mem_nhdsWithin, ht.eventually_const_lt hlt] with w hw hs
  rw [dist_eq_sinc_mul_abs_excursionLabel_sub C hn hw hz, ← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) hs.le

private theorem eventually_within_closed {A : Set Pt} {P : Pt → Prop} (hA : IsClosed A)
    (h : z ∈ A → ∀ᶠ w in 𝓝[A] z, P w) : ∀ᶠ w in 𝓝[A] z, P w := by
  rcases eq_or_ne (𝓝[A] z) ⊥ with he | he
  · rw [he]
    exact eventually_bot
  exact h (hA.mem_of_nhdsWithin_neBot ⟨he⟩)

theorem eventually_nhdsWithin_excursionSet_iff {P : Pt → Prop} :
    (∀ᶠ w in 𝓝[excursionSet C hn] z, P w) ↔
      (∀ i s, z ∈ arc C n i s → ∀ᶠ w in 𝓝[arc C n i s] z, P w) ∧
      (∀ a, z ∈ (twoWingChain C n).G a → ∀ᶠ w in 𝓝[(twoWingChain C n).G a] z, P w) ∧
      (∀ j, z ∈ truncatedRay C hn j → ∀ᶠ w in 𝓝[truncatedRay C hn j] z, P w) := by
  rw [excursionSet, railsAndGates, ← iUnion_arcs]
  simp only [nhdsWithin_union, nhdsWithin_iUnion, eventually_sup, eventually_iSup]
  constructor
  · rintro ⟨⟨ha, hg⟩, hr⟩
    exact ⟨fun i s _ => ha i s, fun a _ => hg a, fun j _ => hr j⟩
  · rintro ⟨ha, hg, hr⟩
    exact ⟨⟨fun i s => eventually_within_closed (isCompact_arc C i s).isClosed (ha i s),
      fun a => eventually_within_closed ((twoWingChain C n).isCompact_gate a).isClosed (hg a)⟩,
      fun j => eventually_within_closed (isCompact_truncatedRay C hn j).isClosed (hr j)⟩

theorem eventually_abs_excursionLabel_sub_le (z : Pt) (hη : 0 < η) :
    ∀ᶠ w in 𝓝[excursionSet C hn] z,
      |excursionLabel C hn w - excursionLabel C hn z| ≤ (1 + η) * dist w z := by
  refine (eventually_nhdsWithin_excursionSet_iff C hn).mpr
    ⟨fun _ _ hz => eventually_abs_excursionLabel_sub_le_arc C hn hz hη, ?_, ?_⟩
  · intro a hz
    filter_upwards [eventually_mem_nhdsWithin] with w hw
    rw [abs_excursionLabel_sub_eq_dist C hn hw hz]
    exact le_mul_of_one_le_left dist_nonneg (le_add_of_nonneg_right hη.le)
  · intro j hz
    filter_upwards [eventually_mem_nhdsWithin] with w hw
    rw [excursionLabel_of_mem_truncatedRay C hn hw, excursionLabel_of_mem_truncatedRay C hn hz,
      sub_self, abs_zero]
    exact mul_nonneg (add_nonneg zero_le_one hη.le) dist_nonneg

theorem exists_radius_abs_excursionLabel_sub_le (z : Pt) (hη : 0 < η) :
    ∃ δ > 0, ∀ w ∈ excursionSet C hn, dist w z < δ →
      |excursionLabel C hn w - excursionLabel C hn z| ≤ (1 + η) * dist w z := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.mp
    (eventually_abs_excursionLabel_sub_le C hn z hη)
  exact ⟨δ, hδ, fun _ hw hd => h ⟨hd, hw⟩⟩

end LowerBound.TwoWingChain
end DelaunayStretch
