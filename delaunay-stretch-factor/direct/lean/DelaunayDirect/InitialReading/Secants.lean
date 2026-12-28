module

public import DelaunayDirect.InitialReading.NumericCert
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

noncomputable section

namespace DelaunayDirect.InitialReading

open Set Filter WeakPrice.IntegratedErrors
open scoped Topology

variable {τ k x y : ℝ}

namespace PolynomialData

private theorem hasDerivAt_rescaled (A : ℝ → ℝ → ℝ) (r : ℝ → ℝ) (v x : ℝ)
    (hA : Differentiable ℝ (fun p : ℝ × ℝ => A p.1 p.2))
    (hr : DifferentiableAt ℝ r v) (hne : r v ≠ 0) :
    let y := x / r v
    HasDerivAt (fun t => x * A t (x / r t))
      (y * (r v * deriv (fun t => A t y) v - y * deriv r v * deriv (A v) y)) v := by
  let y := x / r v
  let L := fderiv ℝ (fun p : ℝ × ℝ => A p.1 p.2) (v, y)
  have h := (hA (v, y)).hasFDerivAt
  have h₁ : HasDerivAt (fun t => A t y) (L (1, 0)) v :=
    h.comp_hasDerivAt_of_eq v ((hasDerivAt_id' v).prodMk (hasDerivAt_const v y)) rfl
  have h₂ : HasDerivAt (A v) (L (0, 1)) y :=
    h.comp_hasDerivAt_of_eq y ((hasDerivAt_const y v).prodMk (hasDerivAt_id' y)) rfl
  have hy : HasDerivAt (fun t => x / r t) (-y * deriv r v / r v) v := by
    refine ((hasDerivAt_const v x).fun_div hr.hasDerivAt hne).congr_deriv ?_
    dsimp [y]; field_simp; ring
  refine ((h.comp_hasDerivAt_of_eq v ((hasDerivAt_id' v).prodMk hy) rfl).const_mul x).congr_deriv ?_
  have he (b : ℝ) : ((1, b) : ℝ × ℝ) = (1, 0) + b • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [h₁.deriv, h₂.deriv, he, map_add, map_smul, smul_eq_mul]
  dsimp only [L, y]
  field_simp
  ring

variable (D : PolynomialData)

theorem hasDerivAt_f_tau (hR : R τ k ≠ 0) (x : ℝ) :
    HasDerivAt (fun t => D.f t k x) (x / R τ k * D.T τ k (x / R τ k)) τ := by
  refine hasDerivAt_rescaled (fun t => D.A t k) (fun t => R t k) τ x ?_ ?_ hR
  · exact (D.smooth_A.differentiable (by simp)).comp (f := fun p : ℝ × ℝ => (p.1, k, p.2))
      (by fun_prop)
  · unfold R bias; fun_prop

theorem hasDerivAt_f_k (hR : R τ k ≠ 0) (x : ℝ) :
    HasDerivAt (fun a => D.f τ a x) (x / R τ k * D.K τ k (x / R τ k)) k := by
  refine hasDerivAt_rescaled (D.A τ) (R τ) k x ?_ ?_ hR
  · exact (D.smooth_A.differentiable (by simp)).comp (f := fun p : ℝ × ℝ => (τ, p))
      (by fun_prop)
  · unfold R bias; fun_prop

theorem hasDerivAt_f_x (τ k x : ℝ) :
    HasDerivAt (D.f τ k) (D.u τ k (x / R τ k)) x := by
  have hA : Differentiable ℝ (D.A τ k) :=
    (D.smooth_A.differentiable (by simp)).comp (f := fun z : ℝ => (τ, k, z)) (by fun_prop)
  have ha := (hA (x / R τ k)).hasDerivAt.comp x ((hasDerivAt_id' x).div_const (R τ k))
  refine ((hasDerivAt_id' x).mul ha).congr_deriv ?_
  simp only [Function.comp_apply, u, Ay]
  ring

theorem hasDerivAt_rev_k (hR : R τ (-k) ≠ 0) (x : ℝ) :
    let y := (1 - x) / R τ (-k)
    HasDerivAt (fun a => a + D.f τ (-a) (1 - x)) (1 - y * D.K τ (-k) y) k := by
  have h := (D.hasDerivAt_f_k hR (1 - x)).comp_of_eq k (hasDerivAt_id' k).neg rfl
  exact ((hasDerivAt_id' k).add h).congr_deriv (by ring)

theorem hasDerivAt_rev_x (τ k x : ℝ) :
    HasDerivAt (fun z => k + D.f τ (-k) (1 - z))
      (-D.u τ (-k) ((1 - x) / R τ (-k))) x := by
  have h := (D.hasDerivAt_f_x τ (-k) (1 - x)).comp x ((hasDerivAt_id' x).const_sub 1)
  exact (h.const_add k).congr_deriv (by ring)

end PolynomialData

namespace InitialNumericCert

variable (C : InitialNumericCert)

theorem yK_mem (hq : (τ, k, y) ∈ Q) : y * C.K τ k y ∈ Ico 0 1 := by
  refine ⟨?_, sub_pos.mp (C.one_sub_fk_pos hq)⟩
  rw [C.K_eq]
  exact mul_nonneg hq.2.2.1 (mul_nonneg hq.1.1 (C.V_pos hq).le)

theorem abs_u_le (hq : (τ, k, y) ∈ Q) : |C.u τ k y| ≤ 639 / 400 := by
  have hR := R_pos hq.1 hq.2.1
  have hu := (le_add_of_nonneg_right (sq_nonneg _)).trans (C.fixed_cone hq).2
  rw [mul_pow, mul_comm ((639 / 400 : ℝ) ^ 2)] at hu
  exact abs_le_of_sq_le_sq (le_of_mul_le_mul_left hu (pow_pos hR _)) (by norm_num)

end InitialNumericCert

theorem selection_le {ι : Type*} [Finite ι] {g : ℝ → ℝ} {a b M : ℝ}
    (S : ι → Set ℝ) (F : ι → ℝ → ℝ) (hg : ContinuousOn g (Icc a b))
    (hc : ∀ i, IsClosed (S i)) (hcover : ∀ z ∈ Icc a b, ∃ i, z ∈ S i)
    (he : ∀ i z, z ∈ Icc a b → z ∈ S i → g z = F i z)
    (hd : ∀ i v, v ∈ Ico a b → v ∈ S i → ∃ d ≤ M, HasDerivWithinAt (F i) d (Ioi v) v)
    (hab : a ≤ b) : g b - g a ≤ M * (b - a) := by
  refine sub_le_iff_le_add.mpr (image_le_of_liminf_slope_right_le_deriv_boundary
    (B := fun z => M * (z - a) + g a) (B' := fun _ => M)
    hg (by simp) (by fun_prop) ?_ ?_ (right_mem_Icc.mpr hab))
  · intro v _
    have h := (((hasDerivAt_id' v).sub_const a).const_mul M).add_const (g a)
    simpa only [mul_one] using h.hasDerivWithinAt (s := Ici v)
  intro v hv r hr
  have hI : ∀ᶠ z in 𝓝[>] v, z ∈ Icc a b := Icc_mem_nhdsGT_of_mem hv
  obtain ⟨i, hi⟩ := frequently_exists.mp (hI.mono hcover).frequently
  have hvS : v ∈ S i := (hc i).closure_subset (hi.filter_mono nhdsWithin_le_nhds).mem_closure
  obtain ⟨d, hM, hdv⟩ := hd i v hv hvS
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl v)).mp hdv
  refine (hi.and_eventually (hI.and (hs.eventually (gt_mem_nhds (hM.trans_lt hr))))).mono ?_
  rintro z ⟨hzS, hz, hz'⟩
  rwa [slope_def_field, he i z hz hzS, he i v (Ico_subset_Icc_self hv) hvS, ← slope_def_field]

theorem secants_of_selection {ι : Type*} [Finite ι] {g : ℝ → ℝ} {a b lo hi : ℝ}
    (S : ι → Set ℝ) (F : ι → ℝ → ℝ) (hg : ContinuousOn g (Icc a b))
    (hc : ∀ i, IsClosed (S i)) (hcover : ∀ z ∈ Icc a b, ∃ i, z ∈ S i)
    (hactive : ∀ i z, z ∈ Icc a b → z ∈ S i →
      g z = F i z ∧ ∃ d ∈ Icc lo hi, HasDerivAt (F i) d z) :
    Secants g a b lo hi := by
  intro x y hx hy hxy
  have hsub := Icc_subset_Icc hx.1 hy.2
  have cover := fun z hz => hcover z (hsub hz)
  have he := fun i z hz hS => (hactive i z (hsub hz) hS).1
  constructor
  · have h := selection_le S (fun i => -F i) (M := -lo) (hg.mono hsub).neg hc cover
      (fun i z hz hS => congrArg Neg.neg (he i z hz hS)) (by
        intro i v hv hS
        obtain ⟨d, hd, hvd⟩ := (hactive i v (hsub (Ico_subset_Icc_self hv)) hS).2
        exact ⟨-d, neg_le_neg hd.1, hvd.neg.hasDerivWithinAt⟩) hxy
    simp only [Pi.neg_apply, neg_mul] at h
    linarith
  · refine selection_le S F (hg.mono hsub) hc cover he ?_ hxy
    intro i v hv hS
    obtain ⟨d, hd, hvd⟩ := (hactive i v (hsub (Ico_subset_Icc_self hv)) hS).2
    exact ⟨d, hd.2, hvd.hasDerivWithinAt⟩

private theorem secants_of_switch {g u v : ℝ → ℝ} {a b lo hi : ℝ}
    (F G : ℝ → ℝ) (hg : ContinuousOn g (Icc a b)) (hu : Continuous u) (hv : Continuous v)
    (hF : ∀ z ∈ Icc a b, u z ≤ v z → g z = F z ∧ ∃ d ∈ Icc lo hi, HasDerivAt F d z)
    (hG : ∀ z ∈ Icc a b, v z ≤ u z → g z = G z ∧ ∃ d ∈ Icc lo hi, HasDerivAt G d z) :
    Secants g a b lo hi := by
  refine secants_of_selection (fun i : Bool => cond i {z | u z ≤ v z} {z | v z ≤ u z})
    (fun i => cond i F G) hg ?_ ?_ ?_
  · rintro (_ | _)
    · exact isClosed_le hv hu
    · exact isClosed_le hu hv
  · intro z _
    exact (le_total (u z) (v z)).elim (fun h => ⟨true, h⟩) (fun h => ⟨false, h⟩)
  · rintro (_ | _)
    · exact hG
    · exact hF

theorem rescale_rev_mem (hτ : τ ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) (hx : x ∈ Icc 0 1)
    (hs : R τ k ≤ x) : (τ, -k, (1 - x) / R τ (-k)) ∈ Q := by
  refine rescale_mem hτ (neg_mem hk) ⟨sub_nonneg.mpr hx.2, ?_⟩
  rw [R_neg]
  exact sub_le_sub_left hs _

namespace InitialNumericCert

variable (C : InitialNumericCert)

theorem upper_k_secants (hτ : τ ∈ Icc 0 1) (hx : x ∈ Icc 0 1) :
    Secants (fun k => C.upper τ k x) (-1) 1 0 1 := by
  refine secants_of_switch (u := fun _ => x) (v := R τ)
    (fun a => C.f τ a x) (fun a => a + C.f τ (-a) (1 - x)) ?_
    continuous_const (by unfold R bias; fun_prop) ?_ ?_
  · exact C.continuousOn_upper.comp' (f := fun a => (τ, a, x)) (by fun_prop)
      (fun _ hk => ⟨hτ, hk, hx⟩)
  · intro k hk hs
    have hd := C.yK_mem (rescale_mem hτ hk ⟨hx.1, hs⟩)
    exact ⟨C.upper_of_le hs, _, Ico_subset_Icc_self hd, C.hasDerivAt_f_k (R_pos hτ hk).ne' x⟩
  · intro k hk hs
    have hd := C.yK_mem (rescale_rev_mem hτ hk hx hs)
    exact ⟨C.upper_of_ge hτ hk hs, _, ⟨sub_nonneg.mpr hd.2.le, sub_le_self _ hd.1⟩,
      C.hasDerivAt_rev_k (R_pos hτ (neg_mem hk)).ne' x⟩

theorem upper_z_secants (hτ : τ ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) :
    Secants (C.upper τ k) 0 1 (-(639 / 400)) (639 / 400) := by
  refine secants_of_switch (u := id) (v := fun _ => R τ k)
    (C.f τ k) (fun z => k + C.f τ (-k) (1 - z)) ?_ continuous_id continuous_const ?_ ?_
  · exact C.continuousOn_upper.comp' (f := fun z => (τ, k, z)) (by fun_prop)
      (fun _ hx => ⟨hτ, hk, hx⟩)
  · intro x hx hs
    have hd := C.abs_u_le (rescale_mem hτ hk ⟨hx.1, hs⟩)
    exact ⟨C.upper_of_le hs, _, abs_le.mp hd, C.hasDerivAt_f_x τ k x⟩
  · intro x hx hs
    have hd := C.abs_u_le (rescale_rev_mem hτ hk hx hs)
    exact ⟨C.upper_of_ge hτ hk hs, _, abs_le.mp ((abs_neg _).trans_le hd), C.hasDerivAt_rev_x τ k x⟩

theorem k_secants ⦃t z : ℝ⦄ (ht : t ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    Secants (fun k => C.g (t, k, z)) (-1) 1 0 1 := by
  intro a b ha hb hab
  dsimp only
  rcases le_total (1 / 2) t with h | h
  · rw [C.g_upper h, C.g_upper h]
    exact C.upper_k_secants (tau_mem ⟨h, ht.2⟩) hz ha hb hab
  · rw [C.g_lower h hb, C.g_lower h ha, neg_sub_neg]
    simpa only [neg_sub_neg] using C.upper_k_secants (tau_mem (reflect_mem ⟨ht.1, h⟩)) hz
      (neg_mem hb) (neg_mem ha) (neg_le_neg hab)

theorem z_secants ⦃t k : ℝ⦄ (ht : t ∈ Icc 0 1) (hk : k ∈ Icc (-1) 1) :
    Secants (fun z => C.g (t, k, z)) 0 1 (-(639 / 400)) (639 / 400) := by
  intro a b ha hb hab
  dsimp only
  rcases le_total (1 / 2) t with h | h
  · rw [C.g_upper h, C.g_upper h]
    exact C.upper_z_secants (tau_mem ⟨h, ht.2⟩) hk ha hb hab
  · rw [C.g_lower h hk, C.g_lower h hk, neg_sub_neg, mem_Icc, neg_mul, ← abs_le, abs_sub_comm]
    simpa only [mem_Icc, neg_mul, ← abs_le] using
      C.upper_z_secants (tau_mem (reflect_mem ⟨ht.1, h⟩)) (neg_mem hk) ha hb hab

theorem readingLaws : ReadingLaws C.g (639 / 400) :=
  ⟨price, C.left, C.right, C.reverse, C.k_secants, C.z_secants⟩

end InitialNumericCert

end DelaunayDirect.InitialReading
