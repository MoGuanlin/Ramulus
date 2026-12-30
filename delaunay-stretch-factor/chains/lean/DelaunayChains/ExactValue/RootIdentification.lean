import DelaunayChains.Interfaces
import DelaunayChains.ExactValue.RegularProfiles
import DelaunayChains.ExactValue.AngularEquations

namespace DelaunayChains.ExactValue

open ODEModel Interfaces Set Filter
open scoped Topology

variable (S : ShootingBounds) (fig : LimitFigureBounds)

theorem shooting_interior :
    |S.C - c0_center| < 1 / 10^8 ∧ |S.g_star - g0_center| < 1 / 10^6 ∧
    |S.q_star - q0_center| < 1 / 10^6 := by
  obtain ⟨hc, hg, hq, _⟩ := S.hroot.1
  exact ⟨lt_of_le_of_lt hc (by norm_num), lt_of_le_of_lt hg (by norm_num),
    lt_of_le_of_lt hq (by norm_num)⟩

theorem cosine_agree : S.H = fig.H := by
  have hm : StrictMonoOn (fun x => x - Real.cos x) (Icc (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [hy.2, Real.two_le_pi]) hxy.le
    exact (sub_lt_sub_right hxy _).trans_le (sub_le_sub_left hcos _)
  obtain ⟨hs, hs', es⟩ := S.hH_root
  obtain ⟨ha, ha', ea⟩ := fig.hH_root
  exact hm.injOn ⟨hs.le, hs'.le⟩ ⟨ha.le, ha'.le⟩ (by simp [es, ea])

private theorem angle_order {s r : ℝ} (h : (s, r) ∈ boxB) :
    r ∈ Ioo (0 : ℝ) 1 ∧ -S.H < j_arg fig.wfun s r ∧ j_arg fig.wfun s r < s ∧
    s ≤ g0_center + 1 / 10^6 := by
  have hs := abs_le.mp h.1
  have hr := abs_le.mp h.2
  have hu := fig.hstrip_u (s, r) h
  simp only [g0_center, q0_center] at hs hr
  unfold j_arg g0_center
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith [S.hH_lo, hu.1, hu.2]

theorem switch_agree {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : S.wfun r = fig.wfun r := by
  have hπ : r < Real.pi := by linarith [hr.2, Real.two_le_pi]
  have h := switch_dist hr.2 hr.2 (S.hwfun_spec r hr.1 hπ) (fig.hwfun_spec r hr.1 hπ)
  simpa using h

private theorem anchor_domain {x : ℝ} (hx : x ∈ J_anchor S.H) :
    x ∈ Ioo (-82 / 100 : ℝ) (31 / 100) ∧ x ∈ J_shoot ∧ k_corr x = 0 := by
  obtain ⟨hl, hu⟩ := hx
  unfold g0_center at hu
  have hlo : -82 / 100 < x := by linarith [S.hH_hi]
  exact ⟨⟨hlo, by linarith⟩, ⟨by linarith, by linarith⟩, k_corr_eq_zero hlo.le⟩

private theorem anchor_mem : -S.H ∈ J_anchor S.H :=
  ⟨le_rfl, by unfold g0_center; linarith [S.hH_lo]⟩

theorem profile_agree : EqOn S.T (fig.tFam S.C) (J_anchor S.H) := by
  have hc := (boxX_proj_mem_boxIB S.hroot.1).1
  have ha := fig.htFam_anchor S.C hc
  rw [← cosine_agree S fig] at ha
  have hp : IsRegularProfile S.C (J_anchor S.H) S.T := by
    intro x hx
    obtain ⟨h₀, h₁, hQ, hd⟩ := S.hroot.2.1 x (anchor_domain S hx).2.1
    exact ⟨h₀, h₁, hQ, hd.mono fun _ hy => (anchor_domain S hy).2.1⟩
  apply regularProfile_eqOn hc hp ha.1
  have hm := anchor_mem S
  obtain ⟨hp₀, hp₁, hpQ, _⟩ := hp _ hm
  obtain ⟨ha₀, ha₁, haQ, _⟩ := ha.1 _ hm
  apply (strictMonoOn_W_value hc (-S.H)).injOn ⟨⟨hp₀, hp₁⟩, hpQ⟩ ⟨⟨ha₀, ha₁⟩, haQ⟩
  simpa [W_of, V_of, (anchor_domain S hm).2.2] using S.hroot.2.2.2.1.trans ha.2.1.symm

include fig in
theorem shooting_anchor_bracket : S.T (-S.H) ∈ Ioo (8768 / 10000 : ℝ) (8769 / 10000) := by
  rw [profile_agree S fig (anchor_mem S), cosine_agree S fig]
  exact (fig.htFam_anchor S.C (boxX_proj_mem_boxIB S.hroot.1).1).2.2

theorem profile_at_shooting_angle : fig.tFam S.C S.g_star = S.t_star := by
  obtain ⟨_, hl, hj, hu⟩ := angle_order S fig (boxX_proj_mem_boxIB S.hroot.1).2
  exact (profile_agree S fig ⟨(hl.trans hj).le, hu⟩).symm.trans S.hroot.2.2.1

theorem phi_agree {s r : ℝ} (h : (s, r) ∈ boxB) :
    Phi_of S.C S.T k_corr S.wfun s r = Phi_of S.C (fig.tFam S.C) (fun _ => 0) fig.wfun s r := by
  obtain ⟨hr, hl, hj, hu⟩ := angle_order S fig h
  have hs : s ∈ J_anchor S.H := ⟨(hl.trans hj).le, hu⟩
  have hj' : j_arg fig.wfun s r ∈ J_anchor S.H := ⟨hl.le, hj.le.trans hu⟩
  unfold j_arg at hj'
  simp only [Phi_of, Z_of, W_of, V_of, rho_ratio, j_arg, switch_agree S fig hr]
  rw [profile_agree S fig hs, (anchor_domain S hs).2.2, profile_agree S fig hj',
    (anchor_domain S hj').2.2]

private theorem radius_nhds {x y : ℝ} (h : |x - y| < 1 / 10^6) :
    ∀ᶠ u in 𝓝 x, |u - y| ≤ 1 / 10^6 :=
  ((continuousAt_id.sub continuousAt_const).abs.eventually_lt continuousAt_const h).mono
    fun _ hu => hu.le

private theorem differentiable_V {p : ℝ → ℝ} {c x : ℝ} {J : Set ℝ}
    (hp : IsRegularProfile c J p) (hx : J ∈ 𝓝 x) :
    DifferentiableAt ℝ (V_of c p (fun _ => 0)) x := by
  obtain ⟨h₀, h₁, _, hd⟩ := hp x (mem_of_mem_nhds hx)
  have h := (hd.hasDerivAt hx).differentiableAt
  have hs : 0 < 1 - p x ^ 2 := by nlinarith
  have he : 0 < ell (p x) := Real.sqrt_pos.2 hs
  have hell : DifferentiableAt ℝ (fun u => ell (p u)) x :=
    ((h.pow 2).const_sub 1).sqrt hs.ne'
  unfold V_of V0_fun A_coef B_coef
  fun_prop (disch := positivity)

theorem shooting_isAnchored : IsAnchoredRoot fig.H fig.wfun fig.tFam S.C S.g_star S.q_star := by
  obtain ⟨hc, hb⟩ := boxX_proj_mem_boxIB S.hroot.1
  obtain ⟨_, hg, hq⟩ := shooting_interior S
  obtain ⟨hr, hl, hj, _⟩ := angle_order S fig hb
  have hu : S.g_star < g0_center + 1 / 10^6 := by linarith [(abs_lt.mp hg).2]
  have ha := fig.htFam_anchor S.C hc
  have hp := ha.1
  rw [← cosine_agree S fig] at hp
  have hVg := differentiable_V hp (Icc_mem_nhds (hl.trans hj) hu)
  have hVj := differentiable_V hp (Icc_mem_nhds hl (hj.trans hu))
  have hB : Differentiable ℝ (B_coef S.C) := by unfold B_coef; fun_prop
  have hz := ((hVg.sub_const 1).sub (hB _)).hasDerivAt
  have hw := ((hVj.add_const 1).add (hB _)).hasDerivAt
  obtain ⟨ds, dr⟩ := angular_partials fig.hwfun_spec hr
    (p := fig.tFam S.C) (k := fun _ => 0) (c := S.C) (s := S.g_star) hz hw
  obtain ⟨hval, hs₀, hr₀⟩ := S.hroot.2.2.2.2
  refine ⟨hc, hb, ha, (phi_agree S fig hb).symm.trans hval, ds.congr_deriv ?_, dr.congr_deriv ?_⟩
  · exact (ds.congr_of_eventuallyEq ((radius_nhds hg).mono fun _ hu' =>
      phi_agree S fig ⟨hu', hq.le⟩)).unique hs₀
  · exact (dr.congr_of_eventuallyEq ((radius_nhds hq).mono fun _ hu' =>
      phi_agree S fig ⟨hg.le, hu'⟩)).unique hr₀

theorem rootContract : RootContract S fig where
  roots_agree := fig.hrootA_unique _ _ _ (shooting_isAnchored S fig)
  profile_agree := fun _ hx => profile_agree S fig hx

include S in
theorem anchored_enclosure : C_lo18 < fig.C_star ∧ fig.C_star < C_hi18 := by
  rw [← (rootContract S fig).roots_agree.1]
  exact ⟨S.hC_lo, S.hC_hi⟩

end DelaunayChains.ExactValue
