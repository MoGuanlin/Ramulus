module

public import DelaunayDirect.WeakPrice.IntegratedErrors.StripIncrements
public import DelaunayDirect.WeakPrice.IntegratedErrors.VanishingErrors
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Set Filter
open scoped Topology

def closedStrip (b : ℕ) : Set Params :=
  Icc (1 / (b : ℝ)) (1 - 1 / (b : ℝ)) ×ˢ transverseBox

theorem isCompact_closedStrip (b : ℕ) : IsCompact (closedStrip b) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

variable {b : ℕ}

theorem stripInterval_subset_Ioo (hb : 3 ≤ b) :
    Icc (1 / (b : ℝ)) (1 - 1 / (b : ℝ)) ⊆ Ioo (0 : ℝ) 1 := by
  have h : 0 < 1 / (b : ℝ) := by positivity
  exact Icc_subset_Ioo h (sub_lt_self _ h)

theorem closedStrip_subset_angularStrip (hb : 3 ≤ b) : closedStrip b ⊆ angularStrip :=
  prod_mono (stripInterval_subset_Ioo hb) Subset.rfl

theorem w_strip_pos (hb : 3 ≤ b) : 0 < w (1 / (b : ℝ)) := by
  have h : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  exact w_pos ⟨by positivity, (div_lt_one (by positivity : 0 < (b : ℝ))).mpr h⟩

theorem w_strip_le (b : ℕ) (t : ℝ) (ht : t ∈ Icc (1 / (b : ℝ)) (1 - 1 / (b : ℝ))) :
    w (1 / (b : ℝ)) ≤ w t := by
  unfold w
  nlinarith only [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]

theorem exists_closedStrip_mem_nhdsWithin {P : Params} (hP : P ∈ angularStrip) :
    ∃ b : ℕ, 3 ≤ b ∧ closedStrip b ∈ 𝓝[angularStrip] P := by
  have ht : Tendsto (fun b : ℕ => 1 / (b : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨b, hb, hl, hr⟩ := ((eventually_ge_atTop 3).and
    ((ht.eventually (gt_mem_nhds hP.1.1)).and
      (ht.eventually (gt_mem_nhds (sub_pos.mpr hP.1.2))))).exists
  refine ⟨b, hb, mem_nhdsWithin_prod_iff.mpr ?_⟩
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hl (lt_sub_comm.mp hr)),
    _, self_mem_nhdsWithin, Subset.rfl⟩

theorem tendstoLocallyUniformlyOn_angularStrip_iff {ι : Type*} {L : Filter ι}
    {F : ι → Params → ℝ} {f : Params → ℝ} :
    TendstoLocallyUniformlyOn F f L angularStrip ↔
      ∀ b : ℕ, 3 ≤ b → TendstoUniformlyOn F f L (closedStrip b) := by
  constructor
  · intro h b hb
    exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedStrip b)).mp (h.mono (closedStrip_subset_angularStrip hb))
  · intro h u hu P hP
    obtain ⟨b, hb, hK⟩ := exists_closedStrip_mem_nhdsWithin hP
    exact ⟨_, hK, h b hb u hu⟩

private theorem exists_countable_strip_nets :
    ∃ S : Set Params, S.Countable ∧ S ⊆ angularStrip ∧
      ∀ b : ℕ, 3 ≤ b → ∀ δ : ℝ, 0 < δ →
        ∃ T : Set Params, T.Finite ∧ T ⊆ S ∩ closedStrip b ∧
          ∀ P ∈ closedStrip b, ∃ R ∈ T, dist P R < δ := by
  have h (b n : ℕ) := Metric.finite_approx_of_totallyBounded
    (isCompact_closedStrip b).totallyBounded (1 / ((n : ℝ) + 1)) (by positivity)
  choose T hsub hfin hcover using h
  refine ⟨⋃ b ≥ 3, ⋃ n, T b n, ?_, ?_, ?_⟩
  · exact countable_iUnion fun b => countable_iUnion fun _ =>
      countable_iUnion fun n => (hfin b n).countable
  · exact iUnion₂_subset fun b hb => iUnion_subset fun n =>
      (hsub b n).trans (closedStrip_subset_angularStrip hb)
  · intro b hb δ hδ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine ⟨T b n, hfin b n, ?_, ?_⟩
    · exact fun _ hR => ⟨mem_iUnion₂.mpr ⟨b, hb, mem_iUnion.mpr ⟨n, hR⟩⟩, hsub b n hR⟩
    · intro P hP
      obtain ⟨R, hR, hd⟩ := mem_iUnion₂.mp (hcover b n hP)
      exact ⟨R, hR, (Metric.mem_ball.mp hd).trans hn⟩

private theorem exists_subseq_cauchy_on_countable {S : Set Params} (hS : S.Countable)
    {F : ℕ → Params → ℝ} (hbound : ∀ᶠ i in atTop, ∀ P ∈ S, |F i P| ≤ 2) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ P ∈ S, CauchySeq fun i => F (σ i) P := by
  have := hS.to_subtype
  let G : ℕ → S → ℝ := fun i P => F i P
  have hg : ∀ᶠ i in atTop, G i ∈ Icc (fun _ => -2) (fun _ => 2) := by
    filter_upwards [hbound] with i hi
    exact ⟨fun P => (abs_le.mp (hi P P.property)).1, fun P => (abs_le.mp (hi P P.property)).2⟩
  obtain ⟨g, -, σ, hσ, ht⟩ := isCompact_Icc.tendsto_subseq' hg.frequently
  exact ⟨σ, hσ, fun P hP => (tendsto_pi_nhds.mp ht ⟨P, hP⟩).cauchySeq⟩

private theorem uniformCauchySeqOn_of_finite_nets {S K : Set Params} {F : ℕ → Params → ℝ}
    (hnets : ∀ δ : ℝ, 0 < δ → ∃ T : Set Params, T.Finite ∧ T ⊆ S ∩ K ∧
      ∀ P ∈ K, ∃ R ∈ T, dist P R < δ)
    (hc : ∀ R ∈ S, CauchySeq fun i => F i R)
    (hnear : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in atTop, ∀ P ∈ K, ∀ R ∈ K, dist P R < δ → dist (F i P) (F i R) < ε) :
    UniformCauchySeqOn F atTop K := by
  refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hclose⟩ := hnear _ he
  obtain ⟨T, hT, hsub, hcover⟩ := hnets δ hδ
  have hfin : UniformCauchySeqOn F atTop T := by
    intro u hu
    rw [prod_atTop_atTop_eq]
    exact hT.eventually_all.mpr fun R hR => cauchySeq_iff'.mp (hc R (hsub hR).1) u hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp hclose
  obtain ⟨M, hM⟩ := Metric.uniformCauchySeqOn_iff.mp hfin _ he
  refine ⟨max N M, fun i hi j hj P hP => ?_⟩
  obtain ⟨R, hR, hd⟩ := hcover P hP
  obtain ⟨hiN, hiM⟩ := max_le_iff.mp hi
  obtain ⟨hjN, hjM⟩ := max_le_iff.mp hj
  calc
    dist (F i P) (F j P) ≤ dist (F i P) (F i R) + dist (F j P) (F j R) +
        dist (F i R) (F j R) := dist_triangle4_right _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add
      (add_lt_add (hN i hiN P hP R (hsub hR).2 hd) (hN j hjN P hP R (hsub hR).2 hd))
      (hM i hiM j hjM R hR)
    _ = ε := add_thirds ε

namespace Trial

theorem Feasible.eventually_dist_lt_on_strip {ι : Type*} {L : Filter ι} {m : ι → ℕ}
    {p : ∀ i, Trial (m i)} (hp : ∀ᶠ i in L, (p i).Feasible)
    (hA : Tendsto (fun i => A (p i).interpolant (p i).V) L (𝓝 0))
    {a c w₀ : ℝ} (hI : Icc a c ⊆ Ioo (0 : ℝ) 1)
    (hw₀ : 0 < w₀) (hw : ∀ t ∈ Icc a c, w₀ ≤ w t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in L, ∀ P ∈ Icc a c ×ˢ transverseBox,
      ∀ R ∈ Icc a c ×ˢ transverseBox, dist P R < δ →
        dist ((p i).interpolant P) ((p i).interpolant R) < ε := by
  let r := min 1 (ε / 18)
  have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨by unfold r; positivity, min_le_left _ _⟩
  have hcost : 6 * r ≤ ε / 3 := by linarith only [show r ≤ ε / 18 from min_le_right _ _]
  have hsmall : Tendsto (fun i => A (p i).interpolant (p i).V / r ^ 2 / w₀) L (𝓝 0) := by
    simpa only [zero_div] using (hA.div_const (r ^ 2)).div_const w₀
  have hpos : 0 < 8 / w₀ + 3 := by positivity
  refine ⟨ε / 3 / (8 / w₀ + 3), by positivity, ?_⟩
  filter_upwards [hp, hsmall.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))] with i hi herror
  intro P hP R hR hd
  refine (hi.dist_strip_le hI hw₀ hw hr hP hR).trans_lt ?_
  exact (add_lt_add (add_lt_add_of_le_of_lt hcost herror)
    ((lt_div_iff₀' hpos).mp hd)).trans_eq (add_thirds ε)

variable {m : ℕ → ℕ} {p : ∀ i, Trial (m i)}

theorem Feasible.exists_subseq_tendstoUniformlyOn_closedStrip
    (hp : ∀ᶠ i in atTop, (p i).Feasible)
    (hA : Tendsto (fun i => A (p i).interpolant (p i).V) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (f : Params → ℝ), StrictMono σ ∧
      ∀ b : ℕ, 3 ≤ b → TendstoUniformlyOn (fun i => (p (σ i)).interpolant) f atTop
        (closedStrip b) := by
  obtain ⟨S, hS, hsub, hnets⟩ := exists_countable_strip_nets
  have hbound : ∀ᶠ i in atTop, ∀ P ∈ S, |(p i).interpolant P| ≤ 2 :=
    hp.mono fun _ hi _ hP => hi.readingLaws.abs_le_two
      ⟨Ioo_subset_Icc_self (hsub hP).1, (hsub hP).2⟩
  obtain ⟨σ, hσ, hc⟩ := exists_subseq_cauchy_on_countable hS hbound
  let F := fun i => (p (σ i)).interpolant
  refine ⟨σ, fun P => limUnder atTop (fun i => F i P), hσ, fun b hb => ?_⟩
  have hu : UniformCauchySeqOn F atTop (closedStrip b) := by
    refine uniformCauchySeqOn_of_finite_nets (hnets b hb) hc fun ε hε => ?_
    obtain ⟨δ, hδ, hnear⟩ := Feasible.eventually_dist_lt_on_strip hp hA
      (stripInterval_subset_Ioo hb) (w_strip_pos hb) (w_strip_le b) hε
    exact ⟨δ, hδ, hσ.tendsto_atTop.eventually hnear⟩
  exact hu.tendstoUniformlyOn_of_tendsto fun _ hP => (hu.cauchySeq hP).tendsto_limUnder

theorem Capped.exists_subseq_tendstoUniformlyOn_closedStrip (hm : Tendsto m atTop atTop)
    (hp : ∀ᶠ i in atTop, (p i).Capped) :
    ∃ (σ : ℕ → ℕ) (f : Params → ℝ), StrictMono σ ∧
      ∀ b : ℕ, 3 ≤ b → TendstoUniformlyOn (fun i => (p (σ i)).interpolant) f atTop
        (closedStrip b) :=
  Feasible.exists_subseq_tendstoUniformlyOn_closedStrip (hp.mono fun _ hi => hi.toFeasible)
    (Capped.tendsto_A_zero hm hp)

end Trial

end DelaunayDirect.WeakPrice.IntegratedErrors
