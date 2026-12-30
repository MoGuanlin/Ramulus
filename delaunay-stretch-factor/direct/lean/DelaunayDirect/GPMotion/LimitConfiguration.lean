module

public import DelaunayDirect.GPMotion.SiteLimits

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open Filter
open scoped Topology

variable {ι : Type*} [Finite ι] {p : ℕ → ι → Pt} {s t i : ι}

theorem finite_site_limits (p : ℕ → ι → Pt) :
    {a : Pt | ∃ i, Tendsto (fun n => p n i) atTop (𝓝 a)}.Finite := by
  rw [Set.ofPred_exists]
  exact Set.finite_iUnion fun _ =>
    Set.Subsingleton.finite fun _ ha _ hb => tendsto_nhds_unique ha hb

def limitSites (p : ℕ → ι → Pt) : Finset Pt := (finite_site_limits p).toFinset

theorem mem_limitSites_iff {a : Pt} :
    a ∈ limitSites p ↔ ∃ i, Tendsto (fun n => p n i) atTop (𝓝 a) :=
  (finite_site_limits p).mem_toFinset

def limitIndex (a : limitSites p) : ι := (mem_limitSites_iff.mp a.property).choose

theorem tendsto_limitIndex (a : limitSites p) :
    Tendsto (fun n => p n (limitIndex a)) atTop (𝓝 a.val) :=
  (mem_limitSites_iff.mp a.property).choose_spec

theorem limitIndex_injective (p : ℕ → ι → Pt) :
    Function.Injective (limitIndex (p := p)) := by
  intro a b hab
  have ha := tendsto_limitIndex a
  rw [hab] at ha
  exact Subtype.ext (tendsto_nhds_unique ha (tendsto_limitIndex b))

theorem card_limitSites_le (p : ℕ → ι → Pt) :
    (limitSites p).card ≤ Nat.card ι := by
  have h := Nat.card_le_card_of_injective _ (limitIndex_injective p)
  rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at h

namespace SiteLimits

theorem tendsto_or_escape (h : SiteLimits p s) (i : ι) :
    (∃ a : limitSites p, Tendsto (fun n => p n i) atTop (𝓝 a.val)) ∨
      Tendsto (fun n => ‖p n i‖) atTop atTop := by
  rcases h.limits i with ⟨a, _, ha, _⟩ | he
  · exact .inl ⟨⟨a, mem_limitSites_iff.mpr ⟨i, ha⟩⟩, ha⟩
  · exact .inr he

omit [Finite ι] in
theorem exists_label_limit (h : SiteLimits p s) {a : Pt}
    (hi : Tendsto (fun n => p n i) atTop (𝓝 a)) :
    ∃ r, Tendsto (fun n => forcedDist (p n) s i) atTop (𝓝 r) := by
  rcases h.limits i with ⟨_, r, _, hr⟩ | he
  · exact ⟨r, hr⟩
  · exact (not_tendsto_atTop_of_tendsto_nhds hi.norm he).elim

variable (h : SiteLimits p s)

def label (a : limitSites p) : ℝ := (h.exists_label_limit (tendsto_limitIndex a)).choose

theorem label_eq_of_tendsto {a : limitSites p} {r : ℝ}
    (hi : Tendsto (fun n => p n i) atTop (𝓝 a.val))
    (hr : Tendsto (fun n => forcedDist (p n) s i) atTop (𝓝 r)) : h.label a = r :=
  forcedLabel_eq_of_same_limit h.injective (tendsto_limitIndex a) hi
    (h.exists_label_limit (tendsto_limitIndex a)).choose_spec hr

theorem tendsto_label {a : limitSites p} (hi : Tendsto (fun n => p n i) atTop (𝓝 a.val)) :
    Tendsto (fun n => forcedDist (p n) s i) atTop (𝓝 (h.label a)) := by
  obtain ⟨r, hr⟩ := h.exists_label_limit hi
  rwa [h.label_eq_of_tendsto hi hr]

theorem terminal_labels (hn : ∀ n, NormalizedSites s t (p n)) {r : ℝ}
    (hr : Tendsto (fun n => forcedDist (p n) s t) atTop (𝓝 r)) :
    ∃ a b : limitSites p, a.val = 0 ∧ b.val = !₂[1, 0] ∧ dist a b = 1 ∧
      h.label a = 0 ∧ h.label b = r := by
  have hs : Tendsto (fun n => p n s) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (hn n).source.symm
  have ht : Tendsto (fun n => p n t) atTop (𝓝 !₂[1, 0]) :=
    tendsto_const_nhds.congr fun n => (hn n).target.symm
  let a : limitSites p := ⟨0, mem_limitSites_iff.mpr ⟨s, hs⟩⟩
  let b : limitSites p := ⟨!₂[1, 0], mem_limitSites_iff.mpr ⟨t, ht⟩⟩
  refine ⟨a, b, rfl, rfl, ?_, h.label_eq_of_tendsto (a := a) hs ?_,
    h.label_eq_of_tendsto (a := b) ht hr⟩
  · rw [← sq_eq_sq₀ dist_nonneg zero_le_one, Subtype.dist_eq, dist_sq_coordinates]
    simp [a, b, x, y]
  · exact tendsto_const_nhds.congr fun n => (forcedDist_self (h.injective n) s).symm

end SiteLimits

theorem exists_normalized_siteLimits {N : ℕ} (hN : 4 ≤ N) :
    ∃ (m : ℕ) (s t : Fin m) (p : ℕ → Fin m → Pt) (h : SiteLimits p s),
      3 ≤ m ∧ m ≤ N ∧ s ≠ t ∧ (∀ n, NormalizedSites s t (p n)) ∧
      Monotone (fun n => forcedDist (p n) s t) ∧ (limitSites p).card ≤ N ∧
      ∃ a b : limitSites p, a.val = 0 ∧ b.val = !₂[1, 0] ∧ dist a b = 1 ∧
        h.label a = 0 ∧ h.label b = C_N N := by
  obtain ⟨m, s, t, p, hm, hmN, hne, hn, hmon, hlim⟩ := exists_fixed_normalized_seq hN
  have hs : Tendsto (fun n => p n s) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (hn n).source.symm
  obtain ⟨φ, hφ, h⟩ := exists_siteLimits_subseq (p := p) (fun n => (hn n).injective) hs
  refine ⟨m, s, t, p ∘ φ, h, hm, hmN, hne, fun n => hn (φ n), hmon.comp hφ.monotone,
    (card_limitSites_le _).trans ?_, h.terminal_labels (fun n => hn (φ n))
      (hlim.comp hφ.tendsto_atTop)⟩
  rwa [Nat.card_fin]

end DelaunayDirect.GPMotion
