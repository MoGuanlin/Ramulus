module

public import DelaunayChains.LabelExtension.Mollifier
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Piecewise

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension

open Set Filter Bornology
open scoped NNReal Gradient Topology

def K₀ : ℝ≥0 := 13 / 10

theorem exists_smoothing_radius {Ω : Set Pt} (ho : IsOpen Ω) (hb : IsBounded Ω) :
    ∃ η : Pt → ℝ, ContDiff ℝ 1 η ∧ LipschitzWith (1 / 50) η ∧
      (∀ p ∈ Ω, η p ∈ Ioc (0 : ℝ) 1) ∧ ∀ p ∉ Ω, η p = 0 := by
  obtain ⟨g, hgs, hgd, hgr⟩ := ho.exists_contDiff_support_eq (n := 1)
  have hgc : HasCompactSupport g := by
    rw [hasCompactSupport_def, hgs]
    exact hb.isCompact_closure
  obtain ⟨C, hC⟩ := hgd.lipschitzWith_of_hasCompactSupport hgc (by simp)
  let a : ℝ := (1 / 50) / (C + 1 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ (by positivity : 0 < (C : ℝ) + 1)]
    linarith [C.coe_nonneg]
  have haC : a * C ≤ 1 / 50 := by
    calc
      _ ≤ a * (C + 1 : ℝ) := by gcongr; linarith
      _ = _ := div_mul_cancel₀ _ (by positivity)
  refine ⟨fun p => a • g p, hgd.const_smul a, .of_dist_le_mul fun p q => ?_, ?_, ?_⟩
  · rw [dist_smul₀, Real.norm_of_nonneg ha.le]
    refine (mul_le_mul_of_nonneg_left (hC.dist_le_mul p q) ha.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using haC) dist_nonneg
  · intro p hp
    have hne : g p ≠ 0 := Function.mem_support.mp (hgs.symm ▸ hp)
    have hg := hgr (mem_range_self p)
    exact ⟨mul_pos ha (lt_of_le_of_ne hg.1 hne.symm), (mul_le_of_le_one_left hg.1 ha₁).trans hg.2⟩
  · intro p hp
    have hg : g p = 0 := by
      by_contra hn
      exact hp (hgs ▸ Function.mem_support.mpr hn)
    simp [hg]

theorem exists_mollified_half {D Ω : Set Pt} {F : Pt → ℝ}
    (ho : IsOpen Ω) (hb : IsBounded Ω) (hd : Disjoint D Ω) (hF : LipschitzOnWith K₀ F D) :
    ∃ f : Pt → ℝ, EqOn f F D ∧ LipschitzWith (K₀ * (1 + 1 / 50)) f ∧ ContDiffOn ℝ 1 f Ω := by
  obtain ⟨U, hU, he⟩ := hF.extend_real
  obtain ⟨η, hη, hl, hp, hz⟩ := exists_smoothing_radius ho hb
  exact ⟨mollify U η, fun p h => (mollify_eq_of_radius_zero (hz p (disjoint_left.mp hd h))).trans
    (he h).symm, lipschitzWith_mollify hU hl, contDiffOn_mollify ho hU.continuous hη hp⟩

private theorem gradient_bound {f : Pt → ℝ} (hf : LipschitzWith (K₀ * (1 + 1 / 50)) f)
    (p : Pt) : ‖∇ f p‖ < Real.sqrt 2 := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  refine (norm_fderiv_le_of_lipschitz ℝ hf).trans_lt ?_
  rw [Real.lt_sqrt (by positivity)]
  norm_num [K₀]

def zeroData (Q G : Set Pt) := frontier Q ∪ ((Q \ G) ∩ {p | x p = 0})

def openParts (Q G : Set Pt) := (interior Q \ closure G) ∩ {p | x p ≠ 0}

private theorem continuous_x : Continuous x :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

theorem isOpen_openParts (Q G : Set Pt) : IsOpen (openParts Q G) :=
  (isOpen_interior.sdiff isClosed_closure).inter (isOpen_ne_fun continuous_x continuous_const)

theorem exists_mollified_extension {Q G : Set Pt} {F : Pt → ℝ} (hQ : IsCompact Q)
    (hz : EqOn F 0 (zeroData Q G))
    (hR : LipschitzOnWith K₀ F ((frontier G ∪ zeroData Q G) ∩ {p | 0 ≤ x p}))
    (hL : LipschitzOnWith K₀ F ((frontier G ∪ zeroData Q G) ∩ {p | x p ≤ 0})) :
    ∃ Fe : Pt → ℝ, ContinuousOn Fe (Q \ G) ∧ EqOn Fe F (frontier G) ∧
      EqOn Fe 0 (zeroData Q G) ∧ ContDiffOn ℝ 1 Fe (openParts Q G) ∧
      ∀ p ∈ openParts Q G, ‖∇ Fe p‖ < Real.sqrt 2 := by
  let D := frontier G ∪ zeroData Q G
  let V := interior Q \ closure G
  have ho : IsOpen V := isOpen_interior.sdiff isClosed_closure
  have hb : IsBounded V := hQ.isBounded.subset (sdiff_subset.trans interior_subset)
  have hax : ∀ p ∈ D, p ∈ V → x p = 0 := by
    rintro p (hg | hf | ha) hp
    · exact (hp.2 hg.1).elim
    · exact (hf.2 hp.1).elim
    · exact ha.2
  have oR := ho.inter (isOpen_lt continuous_const continuous_x (f := fun _ => (0 : ℝ)))
  have oL := ho.inter (isOpen_lt continuous_x continuous_const (g := fun _ => (0 : ℝ)))
  obtain ⟨r, er, lr, dr⟩ := exists_mollified_half (D := D ∩ {p | 0 ≤ x p}) oR
    (hb.subset inter_subset_left) (disjoint_left.mpr fun p hd hp => (ne_of_gt hp.2) (hax p hd.1 hp.1)) hR
  obtain ⟨l, el, ll, dl⟩ := exists_mollified_half (D := D ∩ {p | x p ≤ 0}) oL
    (hb.subset inter_subset_left) (disjoint_left.mpr fun p hd hp => (ne_of_lt hp.2) (hax p hd.1 hp.1)) hL
  let Fe := fun p => if 0 ≤ x p then r p else l p
  have he : EqOn Fe F D := by
    intro p hp
    unfold Fe
    split
    · exact er ⟨hp, by assumption⟩
    · exact el ⟨hp, le_of_not_ge (by assumption)⟩
  have hc : ContinuousOn Fe (Q \ G) := by
    refine ContinuousOn.if ?_ lr.continuous.continuousOn ll.continuous.continuousOn
    intro p hp
    have h : 0 = x p := frontier_le_subset_eq continuous_const continuous_x hp.2
    have hd : p ∈ D := Or.inr (Or.inr ⟨hp.1, h.symm⟩)
    exact (er ⟨hd, h.le⟩).trans (el ⟨hd, h.ge⟩).symm
  have hloc : ∀ p ∈ openParts Q G, ContDiffAt ℝ 1 Fe p ∧ ‖∇ Fe p‖ < Real.sqrt 2 := by
    intro p hp
    rcases lt_or_gt_of_ne hp.2 with h | h
    · have hn := oL.mem_nhds ⟨hp.1, h⟩
      have heq : Fe =ᶠ[𝓝 p] l := by
        filter_upwards [hn] with q hq using ite_eq_right (not_le.mpr hq.2)
      exact ⟨(dl.contDiffAt hn).congr_of_eventuallyEq heq, heq.gradient_eq ▸ gradient_bound ll p⟩
    · have hn := oR.mem_nhds ⟨hp.1, h⟩
      have heq : Fe =ᶠ[𝓝 p] r := by
        filter_upwards [hn] with q hq using ite_eq_left (le_of_lt hq.2)
      exact ⟨(dr.contDiffAt hn).congr_of_eventuallyEq heq, heq.gradient_eq ▸ gradient_bound lr p⟩
  exact ⟨Fe, hc, he.mono subset_union_left, (he.mono subset_union_right).trans hz,
    fun p hp => (hloc p hp).1.contDiffWithinAt, fun p hp => (hloc p hp).2⟩

end DelaunayChains.LabelExtension
