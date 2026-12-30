module

public import DelaunayDirect.WeakPrice.IntegratedErrors.StripCompactness

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} [L.NeBot] {f : Params → ℝ} {V : ℝ}

theorem Secants.of_tendsto {G : ι → ℝ → ℝ} {g : ℝ → ℝ} {a b lo hi : ℝ} {u v : ι → ℝ}
    (hG : ∀ x ∈ Icc a b, Tendsto (fun i => G i x) L (𝓝 (g x)))
    (hu : Tendsto u L (𝓝 lo)) (hv : Tendsto v L (𝓝 hi))
    (hs : ∀ᶠ i in L, Secants (G i) a b (u i) (v i)) : Secants g a b lo hi := by
  intro x y hx hy hxy
  have hd := (hG y hy).sub (hG x hx)
  exact ⟨le_of_tendsto_of_tendsto (hu.mul_const (y - x)) hd
      (hs.mono fun _ h => (h hx hy hxy).1),
    le_of_tendsto_of_tendsto hd (hv.mul_const (y - x))
      (hs.mono fun _ h => (h hx hy hxy).2)⟩

variable {F : ι → Params → ℝ} {U : ι → ℝ}

theorem ReadingLaws.of_tendsto (hF : ∀ P ∈ Q, Tendsto (fun i => F i P) L (𝓝 (f P)))
    (hU : Tendsto U L (𝓝 V)) (h : ∀ᶠ i in L, ReadingLaws (F i) (U i)) :
    ReadingLaws f V where
  price := isClosed_Icc.mem_of_tendsto hU (h.mono fun _ hi => hi.price)
  left t k ht hk := tendsto_nhds_unique_of_eventuallyEq
    (hF (t, k, 0) ⟨ht, hk, left_mem_Icc.mpr zero_le_one⟩) tendsto_const_nhds
    (h.mono fun _ hi => hi.left ht hk)
  right t k ht hk := tendsto_nhds_unique_of_eventuallyEq
    (hF (t, k, 1) ⟨ht, hk, right_mem_Icc.mpr zero_le_one⟩) tendsto_const_nhds
    (h.mono fun _ hi => hi.right ht hk)
  reverse t k z hP := by
    have hr : (t, -k, 1 - z) ∈ Q :=
      ⟨hP.1, ⟨neg_le_neg hP.2.1.2, neg_le.mp hP.2.1.1⟩, Icc.one_sub_mem hP.2.2⟩
    exact tendsto_nhds_unique_of_eventuallyEq (hF _ hP) ((hF _ hr).const_add k)
      (h.mono fun _ hi => hi.reverse hP)
  k_secants t z ht hz := Secants.of_tendsto (G := fun i k => F i (t, k, z))
    (fun k hk => hF _ ⟨ht, hk, hz⟩) tendsto_const_nhds tendsto_const_nhds
    (h.mono fun _ hi => hi.k_secants ht hz)
  z_secants t k ht hk := Secants.of_tendsto (G := fun i z => F i (t, k, z))
    (fun z hz => hF _ ⟨ht, hk, hz⟩) hU.neg hU (h.mono fun _ hi => hi.z_secants ht hk)

def stripRepresentative (f : Params → ℝ) (P : Params) : ℝ :=
  f (if P.1 = 0 ∨ P.1 = 1 then 1 / 2 else P.1, P.2)

theorem stripRepresentative_eqOn (f : Params → ℝ) : EqOn (stripRepresentative f) f angularStrip := by
  intro P hP
  rw [stripRepresentative, ite_eq_right (not_or.mpr ⟨hP.1.1.ne', hP.1.2.ne⟩)]

theorem representative_angle_mem {t : ℝ} (ht : t ∈ Icc 0 1) :
    (if t = 0 ∨ t = 1 then 1 / 2 else t) ∈ Ioo (0 : ℝ) 1 := by
  split
  · norm_num
  · rename_i h
    exact ⟨ht.1.lt_of_ne (Ne.symm (not_or.mp h).1), ht.2.lt_of_ne (not_or.mp h).2⟩

theorem ReadingLaws.of_tendsto_on_angularStrip
    (hF : ∀ P ∈ angularStrip, Tendsto (fun i => F i P) L (𝓝 (f P)))
    (hU : Tendsto U L (𝓝 V)) (h : ∀ᶠ i in L, ReadingLaws (F i) (U i)) :
    ReadingLaws (stripRepresentative f) V := by
  refine ReadingLaws.of_tendsto (F := fun i => stripRepresentative (F i))
    (fun P hP => hF _ ⟨representative_angle_mem hP.1, hP.2⟩) hU ?_
  have ht {t : ℝ} (ht : t ∈ Icc 0 1) := Ioo_subset_Icc_self (representative_angle_mem ht)
  filter_upwards [h] with i hi
  exact ⟨hi.price, fun _ _ h₁ => hi.left (ht h₁), fun _ _ h₁ => hi.right (ht h₁),
    fun _ _ _ hP => hi.reverse ⟨ht hP.1, hP.2⟩,
    fun _ _ h₁ => hi.k_secants (ht h₁), fun _ _ h₁ => hi.z_secants (ht h₁)⟩

namespace Trial.Feasible

variable {m : ι → ℕ} {p : ∀ i, Trial (m i)}
  (hp : ∀ᶠ i in L, (p i).Feasible)
  (hA : Tendsto (fun i => A (p i).interpolant (p i).V) L (𝓝 0))
  (hf : TendstoLocallyUniformlyOn (fun i => (p i).interpolant) f L angularStrip)

include hp hA hf

variable {a b w₀ : ℝ} (hI : Icc a b ⊆ Ioo (0 : ℝ) 1)
  (hw₀ : 0 < w₀) (hw : ∀ t ∈ Icc a b, w₀ ≤ w t)

section Interval

include hI hw₀ hw

theorem abs_angular_increment_limit_le {t₁ t₂ : ℝ} {q : ℝ × ℝ}
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) (hq : q ∈ transverseBox) :
    |f (t₂, q) - f (t₁, q)| ≤ 8 / w₀ * |t₂ - t₁| := by
  have h₁ := hf.tendsto_at (a := (t₁, q)) ⟨hI ht₁, hq⟩
  have h₂ := hf.tendsto_at (a := (t₂, q)) ⟨hI ht₂, hq⟩
  have hc : Continuous (fun r : ℝ => 6 * r + 8 * |t₂ - t₁| / w₀) := by fun_prop
  have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (hc.tendsto 0)
  simp only [mul_zero, zero_add] at ht
  rw [div_mul_eq_mul_div]
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have hbound := (((hA.div_const (r ^ 2)).const_add (8 * |t₂ - t₁|)).div_const w₀).const_add (6 * r)
  simp only [zero_div, add_zero] at hbound
  exact le_of_tendsto_of_tendsto (h₂.sub h₁).abs hbound (hp.mono fun _ hi =>
    hi.abs_angular_increment_le hI hw₀ hw (Ioo_subset_Ioc_self hr) ht₁ ht₂ hq)

theorem lipschitzOnWith_limit_t {q : ℝ × ℝ} (hq : q ∈ transverseBox) :
    LipschitzOnWith (8 / w₀).toNNReal (fun t => f (t, q)) (Icc a b) := by
  refine LipschitzOnWith.of_dist_le' fun t ht u hu => ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_angular_increment_limit_le hp hA hf hI hw₀ hw hu ht hq

theorem lipschitzOnWith_limit (hl : ReadingLaws f V) :
    LipschitzOnWith ((8 / w₀).toNNReal + 1 + V.toNNReal) f (Icc a b ×ˢ transverseBox) :=
  hl.lipschitzOnWith_of_angular (hI.trans Ioo_subset_Icc_self)
    (fun _ _ hk hz => lipschitzOnWith_limit_t hp hA hf hI hw₀ hw ⟨hk, hz⟩)

end Interval

theorem locallyLipschitzOn_limit (hl : ReadingLaws f V) : LocallyLipschitzOn angularStrip f := by
  intro P hP
  obtain ⟨b, hb, hK⟩ := exists_closedStrip_mem_nhdsWithin hP
  exact ⟨_, closedStrip b, hK, lipschitzOnWith_limit hp hA hf
    (stripInterval_subset_Ioo hb) (w_strip_pos hb) (w_strip_le b) hl⟩

theorem exists_stripLimit (hV : Tendsto (fun i => (p i).V) L (𝓝 V)) :
    ∃ g, EqOn g f angularStrip ∧
      TendstoLocallyUniformlyOn (fun i => (p i).interpolant) g L angularStrip ∧
      ReadingLaws g V ∧ LocallyLipschitzOn angularStrip g := by
  have he := stripRepresentative_eqOn f
  have hg := hf.congr_right he.symm
  have hl := ReadingLaws.of_tendsto_on_angularStrip (fun _ hP => hf.tendsto_at hP) hV
    (hp.mono fun _ hi => hi.readingLaws)
  exact ⟨stripRepresentative f, he, hg, hl, locallyLipschitzOn_limit hp hA hg hl⟩

end Trial.Feasible

theorem Trial.Capped.exists_subseq_stripLimit {m : ℕ → ℕ} {p : ∀ i, Trial (m i)}
    (hm : Tendsto m atTop atTop) (hp : ∀ᶠ i in atTop, (p i).Capped)
    (hV : Tendsto (fun i => (p i).V) atTop (𝓝 V)) :
    ∃ (σ : ℕ → ℕ) (g : Params → ℝ), StrictMono σ ∧
      TendstoLocallyUniformlyOn (fun i => (p (σ i)).interpolant) g atTop angularStrip ∧
      ReadingLaws g V ∧ LocallyLipschitzOn angularStrip g := by
  obtain ⟨σ, f, hσ, hu⟩ := Trial.Capped.exists_subseq_tendstoUniformlyOn_closedStrip hm hp
  have hs := hσ.tendsto_atTop
  obtain ⟨g, -, hg⟩ := Trial.Feasible.exists_stripLimit (p := fun i => p (σ i))
    (hs.eventually (hp.mono fun _ hi => hi.toFeasible)) ((Trial.Capped.tendsto_A_zero hm hp).comp hs)
    (tendstoLocallyUniformlyOn_angularStrip_iff.mpr hu) (hV.comp hs)
  exact ⟨σ, g, hσ, hg⟩

end DelaunayDirect.WeakPrice.IntegratedErrors
