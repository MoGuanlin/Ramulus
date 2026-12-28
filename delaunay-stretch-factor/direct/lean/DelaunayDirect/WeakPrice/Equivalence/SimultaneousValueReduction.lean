module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.SuccPred

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SimultaneousValue

open Filter Set Topology

variable {m k : ℕ}

section Padding

variable (hmk : m ≤ k) (G : Fin m → (Fin k → ℂ) → ℂ)

def pad (u : Fin k → ℂ) (j : Fin k) : ℂ :=
  Function.extend (Fin.castLE hmk) G 0 j u

@[simp] theorem pad_castLE (u : Fin k → ℂ) (i : Fin m) :
    pad hmk G u (i.castLE hmk) = G i u := by
  rw [pad, (Fin.castLE_injective hmk).extend_apply]

theorem pad_of_le (u : Fin k → ℂ) {j : Fin k} (hj : m ≤ j.val) :
    pad hmk G u j = 0 := by
  have h : j ∉ range (Fin.castLE hmk) := by
    rw [Fin.range_castLE]
    exact not_lt.mpr hj
  rw [pad, Function.extend_apply' _ _ _ h]
  rfl

theorem pad_eq_const_iff (u : Fin k → ℂ) (z : ℂ) :
    pad hmk G u = (fun _ => z) ↔ (∀ i, G i u = z) ∧ (m < k → z = 0) := by
  constructor
  · intro h
    refine ⟨fun i => (pad_castLE hmk G u i).symm.trans (congrFun h _), fun hlt => ?_⟩
    exact (congrFun h ⟨m, hlt⟩).symm.trans (pad_of_le hmk G u le_rfl)
  · rintro ⟨hG, hz⟩
    funext j
    rcases lt_or_ge j.val m with hj | hj
    · exact (pad_castLE hmk G u ⟨j.val, hj⟩).trans (hG _)
    · exact (pad_of_le hmk G u hj).trans (hz (hj.trans_lt j.isLt)).symm

@[simp] theorem pad_eq_zero_iff (u : Fin k → ℂ) :
    pad hmk G u = 0 ↔ ∀ i, G i u = 0 := by
  simpa only [Pi.zero_def, implies_true, and_true] using pad_eq_const_iff hmk G u 0

theorem analyticAt_pad {u : Fin k → ℂ} (ha : ∀ i, AnalyticAt ℂ (G i) u) :
    AnalyticAt ℂ (pad hmk G) u := by
  apply AnalyticAt.pi (f := Function.extend (Fin.castLE hmk) G 0)
  intro j
  by_cases hj : j ∈ range (Fin.castLE hmk)
  · obtain ⟨i, rfl⟩ := hj
    rw [(Fin.castLE_injective hmk).extend_apply]
    exact ha i
  · rw [Function.extend_apply' _ _ _ hj]
    exact analyticAt_const

end Padding

variable {F : (Fin k → ℂ) → Fin k → ℂ} {U : Set (Fin k → ℂ)}
    {hmk : m ≤ k} {G : Fin m → (Fin k → ℂ) → ℂ}

def HasLocalImage (F : (Fin k → ℂ) → Fin k → ℂ) : Prop :=
  ∀ U ∈ 𝓝 0, F '' U ∈ 𝓝 0

theorem eventually_diagonal_mem (hU : U ∈ 𝓝 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ (fun _ : Fin k => (t : ℂ)) ∈ U := by
  have h : Tendsto (fun t : ℝ => fun _ : Fin k => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    simpa only [Pi.zero_apply, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  exact eventually_mem_nhdsWithin.and (h hU)

theorem eq_of_image_mem_nhds (h : pad hmk G '' U ∈ 𝓝 0) : m = k := by
  obtain ⟨t, ht, u, _, hu⟩ := (eventually_diagonal_mem h).exists
  have hz := ((pad_eq_const_iff hmk G u t).mp hu).2
  exact hmk.antisymm (le_of_not_gt fun hlt => Complex.ofReal_ne_zero.mpr ht.ne' (hz hlt))

theorem eventually_diagonal_preimage (hk : 1 ≤ k) (h0 : F 0 = 0) (h : F '' U ∈ 𝓝 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ∃ u ∈ U, u ≠ 0 ∧ F u = (fun _ => (t : ℂ)) := by
  filter_upwards [eventually_diagonal_mem h] with t ht
  obtain ⟨ht, u, hu, he⟩ := ht
  refine ⟨ht, u, hu, ?_, he⟩
  rintro rfl
  exact Complex.ofReal_ne_zero.mpr ht.ne' (congrFun (he.symm.trans h0) ⟨0, hk⟩)

theorem HasLocalImage.frequently_positive (h : HasLocalImage F) (hk : 1 ≤ k)
    (h0 : F 0 = 0) :
    ∃ᶠ u in 𝓝[≠] 0, ∃ t : ℝ, 0 < t ∧ F u = (fun _ => (t : ℂ)) := by
  rw [frequently_nhdsWithin_iff, frequently_iff]
  intro U hU
  obtain ⟨t, ht, u, hu, hne, he⟩ := (eventually_diagonal_preimage hk h0 (h U hU)).exists
  exact ⟨u, hu, ⟨t, ht, he⟩, hne⟩

theorem of_nonisolated (h : ∃ᶠ u in 𝓝[≠] 0, ∀ i, G i u = 0) :
    ∃ᶠ u in 𝓝[≠] 0, ∃ t : ℝ, 0 ≤ t ∧ ∀ i, G i u = (t : ℂ) :=
  h.mono fun _ hu => ⟨0, le_rfl, by simpa only [Complex.ofReal_zero] using hu⟩

section Reduction

variable (hm : 1 ≤ m) (hmk : m ≤ k)
    (ha : ∀ i, AnalyticAt ℂ (G i) 0) (h0 : ∀ i, G i 0 = 0)
    (himage : AnalyticAt ℂ (pad hmk G) 0 → pad hmk G 0 = 0 →
      (∀ᶠ u in 𝓝[≠] 0, pad hmk G u ≠ 0) → HasLocalImage (pad hmk G))

include hm ha h0 himage

theorem of_isolated (hi : ∀ᶠ u in 𝓝[≠] 0, ¬ ∀ i, G i u = 0) :
    m = k ∧ ∃ᶠ u in 𝓝[≠] 0, ∃ t : ℝ, 0 < t ∧ ∀ i, G i u = (t : ℂ) := by
  have hz := (pad_eq_zero_iff hmk G 0).mpr h0
  have h := himage (analyticAt_pad hmk G ha) hz
    (hi.mono fun u hu => mt (pad_eq_zero_iff hmk G u).mp hu)
  refine ⟨eq_of_image_mem_nhds (h _ univ_mem), ?_⟩
  apply (h.frequently_positive (hm.trans hmk) hz).mono
  rintro u ⟨t, ht, he⟩
  exact ⟨t, ht, ((pad_eq_const_iff hmk G u t).mp he).1⟩

theorem frequently_nonneg_of_local_image :
    ∃ᶠ u in 𝓝[≠] 0, ∃ t : ℝ, 0 ≤ t ∧ ∀ i, G i u = (t : ℂ) := by
  by_cases h : ∃ᶠ u in 𝓝[≠] 0, ∀ i, G i u = 0
  · exact of_nonisolated h
  · apply (of_isolated hm hmk ha h0 himage (not_frequently.mp h)).2.mono
    rintro u ⟨t, ht, he⟩
    exact ⟨t, ht.le, he⟩

end Reduction

end DelaunayDirect.SaturatedPrice.SimultaneousValue
