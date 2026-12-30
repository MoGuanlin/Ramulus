module

public import DelaunayDirect.GPMotion.FixedTerminals
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open Filter
open scoped Topology

variable {ι : Type*}

private theorem exists_common_subseq {I : Set ι} (hI : I.Finite)
    (P : ι → (ℕ → ℕ) → Prop)
    (step : ∀ i ∈ I, ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ, StrictMono ψ ∧ P i (φ ∘ ψ))
    (keep : ∀ i (φ ψ : ℕ → ℕ), P i φ → StrictMono ψ → P i (φ ∘ ψ)) :
    ∃ φ, StrictMono φ ∧ ∀ i ∈ I, P i φ := by
  induction I, hI using Set.Finite.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i I _ _ ih =>
    rw [Set.forall_mem_insert] at step
    obtain ⟨φ, hφ, hprev⟩ := ih step.2
    obtain ⟨ψ, hψ, hi⟩ := step.1 φ hφ
    exact ⟨φ ∘ ψ, hφ.comp hψ, Set.forall_mem_insert.mpr
      ⟨hi, fun j hj => keep j φ ψ (hprev j hj) hψ⟩⟩

theorem exists_subseq_tendsto_or_escape (x : ℕ → Pt) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ a, Tendsto (x ∘ φ) atTop (𝓝 a)) ∨ Tendsto (fun n => ‖x (φ n)‖) atTop atTop) := by
  by_cases h : Tendsto (fun n => ‖x n‖) atTop atTop
  · exact ⟨id, strictMono_id, .inr h⟩
  rw [tendsto_atTop, not_forall] at h
  obtain ⟨R, hR⟩ := h
  have hball : ∃ᶠ n in atTop, x n ∈ Metric.closedBall (0 : Pt) R := by
    refine (not_eventually.mp hR).mono fun n hn => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (lt_of_not_ge hn).le
  obtain ⟨a, _, φ, hφ, ha⟩ := (isCompact_closedBall _ _).tendsto_subseq' hball
  exact ⟨φ, hφ, .inl ⟨a, ha⟩⟩

variable [Finite ι] {p : ℕ → ι → Pt} {s i j : ι} {a b : Pt}

theorem exists_site_subseq (p : ℕ → ι → Pt) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i,
      (∃ a, Tendsto (fun n => p (φ n) i) atTop (𝓝 a)) ∨
        Tendsto (fun n => ‖p (φ n) i‖) atTop atTop := by
  let P (i : ι) (φ : ℕ → ℕ) :=
    (∃ a, Tendsto (fun n => p (φ n) i) atTop (𝓝 a)) ∨
      Tendsto (fun n => ‖p (φ n) i‖) atTop atTop
  have step (i : ι) (_ : i ∈ Set.univ) (φ : ℕ → ℕ) (_ : StrictMono φ) :
      ∃ ψ, StrictMono ψ ∧ P i (φ ∘ ψ) :=
    exists_subseq_tendsto_or_escape (fun n => p (φ n) i)
  have keep (i : ι) (φ ψ : ℕ → ℕ) (hi : P i φ) (hψ : StrictMono ψ) : P i (φ ∘ ψ) := by
    rcases hi with ⟨a, ha⟩ | he
    · exact .inl ⟨a, ha.comp hψ.tendsto_atTop⟩
    · exact .inr (he.comp hψ.tendsto_atTop)
  obtain ⟨φ, hφ, hall⟩ := exists_common_subseq Set.finite_univ P step keep
  exact ⟨φ, hφ, fun i => hall i (Set.mem_univ _)⟩

theorem forcedDist_bounded_of_tendsto (hp : ∀ n, Function.Injective (p n))
    (hs : Tendsto (fun n => p n s) atTop (𝓝 a))
    (hi : Tendsto (fun n => p n i) atTop (𝓝 b)) :
    ∃ R, ∀ n, forcedDist (p n) s i ∈ Set.Icc 0 R := by
  obtain ⟨R, hR⟩ := ((hs.dist hi).const_mul (Nat.card ι - 1 : ℝ)).bddAbove_range
  refine ⟨R, fun n => ⟨dist_nonneg.trans (dist_le_forcedDist (hp n) s i), ?_⟩⟩
  exact (forcedDist_le_card_sub_one_mul_dist (hp n) s i).trans (hR (Set.mem_range_self n))

theorem exists_label_subseq (hp : ∀ n, Function.Injective (p n))
    (hs : Tendsto (fun n => p n s) atTop (𝓝 a)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, (∃ b, Tendsto (fun n => p n i) atTop (𝓝 b)) →
      ∃ r, Tendsto (fun n => forcedDist (p (φ n)) s i) atTop (𝓝 r) := by
  let I := {i | ∃ b, Tendsto (fun n => p n i) atTop (𝓝 b)}
  let P (i : ι) (φ : ℕ → ℕ) := ∃ r, Tendsto (fun n => forcedDist (p (φ n)) s i) atTop (𝓝 r)
  refine exists_common_subseq I.toFinite P ?_ ?_
  · rintro i ⟨b, hi⟩ φ _
    obtain ⟨R, hR⟩ := forcedDist_bounded_of_tendsto hp hs hi
    obtain ⟨r, _, ψ, hψ, hr⟩ := isCompact_Icc.tendsto_subseq
      (x := fun n => forcedDist (p (φ n)) s i) (fun n => hR (φ n))
    exact ⟨ψ, hψ, r, hr⟩
  · rintro i φ ψ ⟨r, hr⟩ hψ
    exact ⟨r, hr.comp hψ.tendsto_atTop⟩

structure SiteLimits (p : ℕ → ι → Pt) (s : ι) : Prop where
  injective : ∀ n, Function.Injective (p n)
  limits : ∀ i, (∃ a r, Tendsto (fun n => p n i) atTop (𝓝 a) ∧
    Tendsto (fun n => forcedDist (p n) s i) atTop (𝓝 r)) ∨
      Tendsto (fun n => ‖p n i‖) atTop atTop

theorem exists_siteLimits_subseq (hp : ∀ n, Function.Injective (p n))
    (hs : Tendsto (fun n => p n s) atTop (𝓝 a)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ SiteLimits (p ∘ φ) s := by
  obtain ⟨φ, hφ, hpos⟩ := exists_site_subseq p
  obtain ⟨ψ, hψ, hlab⟩ := exists_label_subseq (p := p ∘ φ) (fun n => hp (φ n))
    (hs.comp hφ.tendsto_atTop)
  refine ⟨φ ∘ ψ, hφ.comp hψ, fun n => hp (φ (ψ n)), fun i => ?_⟩
  rcases hpos i with ⟨b, hi⟩ | he
  · obtain ⟨r, hr⟩ := hlab i ⟨b, hi⟩
    exact .inl ⟨b, r, hi.comp hψ.tendsto_atTop, hr⟩
  · exact .inr (he.comp hψ.tendsto_atTop)

theorem abs_sub_le_of_forcedDist_tendsto (hp : ∀ n, Function.Injective (p n))
    (hi : Tendsto (fun n => p n i) atTop (𝓝 a))
    (hj : Tendsto (fun n => p n j) atTop (𝓝 b)) {u v : ℝ}
    (hu : Tendsto (fun n => forcedDist (p n) s i) atTop (𝓝 u))
    (hv : Tendsto (fun n => forcedDist (p n) s j) atTop (𝓝 v)) :
    |u - v| ≤ (Nat.card ι - 1 : ℝ) * dist a b :=
  le_of_tendsto_of_tendsto' (hu.sub hv).abs ((hi.dist hj).const_mul _)
    fun n => abs_forcedDist_sub_le_card_sub_one_mul_dist (hp n) s i j

theorem forcedLabel_eq_of_same_limit (hp : ∀ n, Function.Injective (p n))
    (hi : Tendsto (fun n => p n i) atTop (𝓝 a))
    (hj : Tendsto (fun n => p n j) atTop (𝓝 a)) {u v : ℝ}
    (hu : Tendsto (fun n => forcedDist (p n) s i) atTop (𝓝 u))
    (hv : Tendsto (fun n => forcedDist (p n) s j) atTop (𝓝 v)) : u = v := by
  have h := abs_sub_le_of_forcedDist_tendsto hp hi hj hu hv
  rwa [dist_self, mul_zero, abs_nonpos_iff, sub_eq_zero] at h

end DelaunayDirect.GPMotion
