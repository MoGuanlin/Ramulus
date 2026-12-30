import DelaunayDirect.EndRegions.PicardTube
import DelaunayDirect.EndRegions.ProfileEquation

noncomputable section
namespace DelaunayDirect.EndRegions

open DirectModel Function Metric Real Set

variable {a b c m R B K r v w : ℝ} {S J : Set ℝ}

lemma odeRHS_continuousOn (hv : ∀ q ∈ S, 0 < q) (hb : ∀ t ∈ J, 1 < c * sin t) :
    ContinuousOn (uncurry (odeRHS c)) (J ×ˢ S) := by
  intro p hp
  have hg : ContinuousAt (fun q : ℝ × ℝ => (c, q)) p := continuousAt_const.prodMk continuousAt_id
  exact ((odeRHS_contDiffAt (hv p.2 hp.2) (hb p.1 hp.1)).continuousAt.comp
    (f := fun q : ℝ × ℝ => (c, q)) hg).continuousWithinAt

lemma odeRHS_lipschitz_v (hs : Convex ℝ S) (hpos : ∀ q ∈ S, 0 < q) (hb : 1 < c * sin r)
    (hK : ∀ q ∈ S, |profileHv (odeP c r q)| ≤ K) (hv : v ∈ S) (hw : w ∈ S) :
    dist (odeRHS c r v) (odeRHS c r w) ≤ K * dist v w := by
  rw [dist_eq_norm, dist_eq_norm]
  exact hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun q hq => (odeRHS_hasDerivAt_v (hpos q hq) hb).hasDerivWithinAt)
    (fun q hq => (Real.norm_eq_abs _).trans_le (hK q hq)) hw hv

theorem odeRHS_picardTube (hab : a ≤ b) (hB₀ : 0 ≤ B) (hK₀ : 0 ≤ K)
    (hv : ∀ q ∈ closedBall m R, 0 < q) (hb : ∀ t ∈ Icc a b, 1 < c * sin t)
    (hB : ∀ t ∈ Icc a b, ∀ q ∈ closedBall m R, |odeRHS c t q| ≤ B)
    (hK : ∀ t ∈ Icc a b, ∀ q ∈ closedBall m R, |profileHv (odeP c t q)| ≤ K)
    (hshort : K * (b - a) < 1) : IsPicardTube (odeRHS c) a b m R B K where
  ordered := hab
  bound_nonneg := hB₀
  lip_nonneg := hK₀
  continuous := odeRHS_continuousOn hv hb
  bound := hB
  lip t ht _ hq _ hq' := odeRHS_lipschitz_v (convex_closedBall m R) hv (hb t ht) (hK t ht) hq hq'
  short := hshort

def profileRef : ℝ := 1.59349860184618

def profileCell (t : ℝ) := Icc t (t + 1 / 1024)

lemma profileRef_mem : profileRef ∈ boxI := by norm_num [profileRef, boxI]

lemma profile_entry_spread {x Z : ℝ → ℝ}
    (hd : ∀ d ∈ boxI, HasDerivWithinAt x (Z d) boxI d)
    (hz : ∀ d ∈ boxI, |Z d| ≤ 40) (hc : c ∈ boxI) :
    dist (x c) (x profileRef) ≤ 40 * |c - profileRef| := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun d h => (Real.norm_eq_abs _).trans_le (hz d h)) profileRef_mem hc

lemma profileHv_le_eleven {p : ℝ} (hp : p ∈ Ioo (0.05 : ℝ) 0.8) :
    |profileHv p| ≤ 11 := by
  have hp₀ : 0 < p := lt_trans (by norm_num) hp.1
  have hi : 1 / p ≤ 20 := (div_le_iff₀ hp₀).mpr (by linarith [hp.1])
  unfold profileHv
  rw [abs_of_pos (by positivity)]
  linarith [hp.2]

structure IsProfileMeshBox (t m ρ l u B : ℝ) : Prop where
  pos : ∀ q ∈ closedBall m (ρ + 0.0009), 0 < q
  lo : 0.05 < l
  ordered : l < u
  hi : u < 0.8
  signs : ∀ c ∈ boxI, ∀ r ∈ profileCell t, ∀ q ∈ closedBall m (ρ + 0.0009),
    profileHp q (c * cos r) (c * sin r) l < 0 ∧ 0 < profileHp q (c * cos r) (c * sin r) u
  bound_nonneg : 0 ≤ B
  bound : ∀ c ∈ boxI, ∀ r ∈ profileCell t, ∀ q ∈ closedBall m (ρ + 0.0009), ∀ p ∈ Icc l u,
    |profileH q (c * cos r) (c * sin r) p| ≤ B
  margin : ∀ c ∈ boxI, B * (1 / 1024) + 40 * |c - profileRef| < 0.0009

namespace IsProfileMeshBox

variable {t ρ l u : ℝ} (h : IsProfileMeshBox t m ρ l u B)

lemma regular (ha : IsCosineRoot a) (ht : t ∈ domExt a) (hc : c ∈ boxI)
    (hr : r ∈ profileCell t) : 1 < c * sin r := by
  apply lt_trans (by norm_num : (1 : ℝ) < 1.1)
  exact profile_b_lower ha hc ⟨ht.1.trans hr.1, hr.2.trans (add_le_add_left ht.2 _)⟩

include h

lemma bracket (ha : IsCosineRoot a) (ht : t ∈ domExt a) (hc : c ∈ boxI)
    (hr : r ∈ profileCell t) (hv : v ∈ closedBall m (ρ + 0.0009)) :
    odeP c r v ∈ Ioo l u := by
  have hl : l ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [h.lo, h.hi, h.ordered]
  have hu : u ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [h.lo, h.hi, h.ordered]
  exact (profileP_mem_Ioo_iff (h.pos v hv) (regular ha ht hc hr) hl hu).mpr
    (h.signs c hc r hr v hv)

theorem tube (ha : IsCosineRoot a) (ht : t ∈ domExt a) (hc : c ∈ boxI) :
    IsPicardTube (odeRHS c) t (t + 1 / 1024) m (ρ + 0.0009) B 11 := by
  apply odeRHS_picardTube (by linarith) h.bound_nonneg (by norm_num) h.pos
    (fun _ hr => regular ha ht hc hr) _ _ (by linarith)
  · intro r hr v hv
    rw [odeRHS_eq_profileH (h.pos v hv) (regular ha ht hc hr)]
    exact h.bound c hc r hr v hv _ (Ioo_subset_Icc_self (h.bracket ha ht hc hr hv))
  · intro r hr v hv
    exact profileHv_le_eleven (Ioo_subset_Ioo h.lo.le h.hi.le (h.bracket ha ht hc hr hv))

variable {x Z : ℝ → ℝ}

lemma entry_margin (hx : dist (x profileRef) m ≤ ρ)
    (hd : ∀ d ∈ boxI, HasDerivWithinAt x (Z d) boxI d)
    (hz : ∀ d ∈ boxI, |Z d| ≤ 40) (hc : c ∈ boxI) :
    dist (x c) m + B * (t + 1 / 1024 - t) < ρ + 0.0009 := by
  have he := (dist_triangle (x c) (x profileRef) m).trans
    (add_le_add (profile_entry_spread hd hz hc) hx)
  linarith only [he, h.margin c hc]

theorem exists_step (ha : IsCosineRoot a) (ht : t ∈ domExt a)
    (hx : dist (x profileRef) m ≤ ρ) (hd : ∀ d ∈ boxI, HasDerivWithinAt x (Z d) boxI d)
    (hz : ∀ d ∈ boxI, |Z d| ≤ 40) :
    ∃ V : ℝ → ℝ → ℝ, ∀ c ∈ boxI,
      V c t = x c ∧ IsIntegralCurveOn (V c) (odeRHS c) (profileCell t) ∧
      EqOn (V c) (ODE.picard (odeRHS c) t (x c) (V c)) (profileCell t) ∧
      (∀ r ∈ profileCell t, 0 < V c r ∧ |V c r - m| < ρ + 0.0009 ∧
        |V c r - x c| ≤ B * (r - t) ∧ odeP c r (V c r) ∈ Ioo l u) ∧
      ∀ W, W t = x c → IsIntegralCurveOn W (odeRHS c) (profileCell t) →
        EqOn (V c) W (profileCell t) := by
  have step (c : ℝ) (hc : c ∈ boxI) :=
    (h.tube ha ht hc).exists_solution (h.entry_margin hx hd hz hc)
  choose! V hV using step
  refine ⟨V, fun c hc => ?_⟩
  obtain ⟨he, hode, hint⟩ := hV c hc
  have hu := h.tube ha ht hc
  have hm := h.entry_margin hx hd hz hc
  rw [← he] at hm
  refine ⟨he, hode, hint, ?_, fun W hw hw' => hu.unique hode hw' hm (he.trans hw.symm)⟩
  intro r hr
  have hi := hu.solution_mem hode hm hr
  have hdv := hu.solution_displacement hode hm hr
  rw [he, Real.dist_eq] at hdv
  exact ⟨h.pos _ (ball_subset_closedBall hi), by simpa only [mem_ball, Real.dist_eq] using hi,
    hdv, h.bracket ha ht hc hr (ball_subset_closedBall hi)⟩

end IsProfileMeshBox

theorem IsProfileMeshBox.exists_initial_step {ρ l u : ℝ}
    (h : IsProfileMeshBox (r0_of a) m ρ l u B) (ha : IsCosineRoot a)
    (hx : dist (profileRef * cos (r0_of a) - 1) m ≤ ρ) :
    ∃ V : ℝ → ℝ → ℝ, ∀ c ∈ boxI, IsRegularODE a c (profileCell (r0_of a)) (V c) ∧
      ∀ W, IsRegularODE a c (profileCell (r0_of a)) W →
        EqOn (V c) W (profileCell (r0_of a)) := by
  have ht : r0_of a ∈ domExt a := by
    refine ⟨le_rfl, ?_⟩
    unfold r0_of P_pi2
    linarith [ha.1, pi_lt_four]
  have hd (d : ℝ) (_ : d ∈ boxI) :
      HasDerivWithinAt (fun y => y * cos (r0_of a) - 1) (cos (r0_of a)) boxI d :=
    (((hasDerivWithinAt_id d boxI).mul_const _).sub_const 1).congr_deriv (one_mul _)
  obtain ⟨V, hV⟩ := h.exists_step ha ht (x := fun y => y * cos (r0_of a) - 1)
    (Z := fun _ => cos (r0_of a)) hx hd (fun _ _ => (abs_cos_le_one _).trans (by norm_num))
  refine ⟨V, fun c hc => ?_⟩
  obtain ⟨he, hode, _, hb, hu⟩ := hV c hc
  exact ⟨⟨he, fun r hr => ⟨(hb r hr).1, hode r hr⟩⟩,
    fun W hW => hu W hW.1 (fun r hr => (hW.2 r hr).2)⟩

end DelaunayDirect.EndRegions
