module

public import DelaunayDirect.LowerGP.ScaledLabels
public import DelaunayDirect.LowerGP.RationalPosition
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Filter Set Topology

variable {R : ODERootData} {K n : ℕ} {h ρ δ ξ : ℝ}

namespace RhombusSort

def placedRatio {m : ℕ} {S : CoreStrip m} (D : RhombusSort S)
    (x : D.Vertex → Point) (f : D.Vertex → ℝ) : ℝ :=
  (f D.rightTerminalIdx - f D.leftTerminalIdx) / dist (x D.rightTerminalIdx) (x D.leftTerminalIdx)

namespace Sorted

variable {w : List ℝ} {he : Even K} {F : FixedBlocks R h K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    {hr : F.last.precedingAngle < F.closingAngle} {D : RhombusSort (F.rightHalf he V hr)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem tendsto_placedRatio :
    Tendsto (fun z : (D.Vertex → Point) × (D.Vertex → ℝ) => D.placedRatio z.1 z.2)
      (𝓝 ((fun u => (D.site u).point), fun u => (D.site u).label)) (𝓝 F.terminalRatio) := by
  let a := ((fun u => (D.site u).point), fun u => (D.site u).label)
  have hx := tendsto_pi_nhds.mp (continuous_fst.tendsto a)
  have hf := tendsto_pi_nhds.mp (continuous_snd.tendsto a)
  rw [H.terminalRatio_eq, rightTerminal, leftTerminal, H.siteLabel_vertexEquiv,
    H.siteLabel_vertexEquiv, H.dist_vertexEquiv]
  exact ((hf D.rightTerminalIdx).sub (hf D.leftTerminalIdx)).div
    ((hx D.rightTerminalIdx).dist (hx D.leftTerminalIdx)) (dist_pos.mpr H.terminals_ne).ne'

theorem eventually_perturbedRatio (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) 1 ∧
      ∀ᶠ z in 𝓝 ((fun u => (D.site u).point), D.scaledLabel η),
        (∀ u, |z.2 u - (D.site u).label| < ξ) ∧
        F.terminalRatio - δ < D.placedRatio z.1 z.2 ∧
        ∀ (C : D.StrictCircles z.1) (L : LegalDelaunay (D.movedSites z.1)),
          StrictAdmissible L (C.movedLabel H.built z.2) := by
  let a := ((fun u => (D.site u).point), fun u => (D.site u).label)
  have hc : ∀ᶠ z in 𝓝 a, ∀ u, |z.2 u - (D.site u).label| < ξ := by
    filter_upwards [Metric.tendsto_nhds.mp (continuous_snd.tendsto a) ξ hξ] with z hz
    simpa only [Real.dist_eq] using (dist_pi_lt_iff hξ).mp hz
  have ht := (tendsto_const_nhds (x := a.1)).prodMk_nhds
    (D.continuous_scaledLabel.tendsto' 0 _ D.scaledLabel_zero)
  have hb := H.tendsto_placedRatio.eventually_const_lt (sub_lt_self _ hδ)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    (ht.mono_left nhdsWithin_le_nhds).eventually (hc.and hb).eventually_nhds] with η hη ha
  refine ⟨hη, ?_⟩
  filter_upwards [ha, H.eventually_strictAdmissible_movedLabel hη] with z hz hs
  exact ⟨hz.1, hz.2, hs⟩

theorem eventually_rational_placedRatio (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) 1 ∧ ∀ ρ : ℝ, 0 < ρ →
      ∃ x : D.Vertex → Point, (∀ u, dist (x u) (D.site u).point < ρ) ∧
        (∀ u, RationalPoint (x u)) ∧ GeneralPosition (D.movedSites x) ∧
        ∃ C : D.StrictCircles x, ∀ τ : ℝ, 0 < τ → ∃ q : D.Vertex → ℚ,
          (∀ u, |(q u : ℝ) - D.scaledLabel η u| < τ) ∧
          (∀ u, |(q u : ℝ) - (D.site u).label| < ξ) ∧
          F.terminalRatio - δ < D.placedRatio x (fun u => q u) ∧
          ∀ L : LegalDelaunay (D.movedSites x),
            StrictAdmissible L (C.movedLabel H.built (fun u => q u)) := by
  filter_upwards [H.eventually_perturbedRatio hδ hξ] with η hη
  obtain ⟨U, hU, W, hW, hsub⟩ := mem_nhds_prod_iff.mp hη.2
  refine ⟨hη.1, fun ρ hρ => ?_⟩
  obtain ⟨x, ⟨hx, hd⟩, _, hrat, hgp, C, _⟩ :=
    H.exists_rational_position (inter_mem hU (Metric.ball_mem_nhds _ hρ))
  refine ⟨x, (dist_pi_lt_iff hρ).mp hd, hrat, hgp, C, fun τ hτ => ?_⟩
  have hdense : DenseRange (Pi.map fun _ : D.Vertex => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨q, hq, he⟩ := hdense.mem_nhds (inter_mem hW (Metric.ball_mem_nhds _ hτ))
  obtain ⟨hclose, hgt, hs⟩ := hsub (show (x, fun u => (q u : ℝ)) ∈ U ×ˢ W from ⟨hx, hq⟩)
  refine ⟨q, ?_, hclose, hgt, hs C⟩
  simpa only [Real.dist_eq, Pi.map_apply] using (dist_pi_lt_iff hτ).mp he

end Sorted

end RhombusSort

structure RationalPerturbation {S : Finset Point} (T : LegalDelaunay S) (f : S → ℝ)
    (ρ ξ : ℝ) where
  sites : Finset Point
  move : S ≃ sites
  label : sites → ℚ
  rational : ∀ p : sites, RationalPoint p
  generalPosition : GeneralPosition sites
  legal : Unique (LegalDelaunay sites)
  displacement : ∀ p : S, dist (move p : Point) p < ρ
  label_error : ∀ p : S, |(label (move p) : ℝ) - f p| < ξ
  edges : T.graph ≤ legal.default.graph.comap move
  strict : StrictAdmissible legal.default (fun p => label p)

namespace RationalPerturbation

variable {S : Finset Point} {T : LegalDelaunay S} {f : S → ℝ}
    (P : RationalPerturbation T f ρ ξ)

def ratio (a b : S) : ℝ :=
  ((P.label (P.move a) : ℝ) - P.label (P.move b)) / dist (P.move a) (P.move b)

theorem ratio_le_stretch (a b : S) :
    P.ratio a b ≤ d_D P.legal.default (P.move a) (P.move b) / dist (P.move a) (P.move b) :=
  div_le_div_of_nonneg_right (le_of_abs_le (P.strict.admissible.le_d_D _ _)) dist_nonneg

end RationalPerturbation

namespace RhombusSort.Sorted

variable {w : List ℝ} {he : Even K} {F : FixedBlocks R h K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    {hr : F.last.precedingAngle < F.closingAngle} {D : RhombusSort (F.rightHalf he V hr)}
    (H : D.Sorted h (F.boundaryWord he V) w)

theorem exists_rational_perturbation (hρ : 0 < ρ) (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∃ P : RationalPerturbation H.legalDelaunay H.siteLabel ρ ξ,
      F.terminalRatio - δ < P.ratio H.rightTerminal H.leftTerminal := by
  obtain ⟨η, _, hη⟩ := (H.eventually_rational_placedRatio hδ hξ).exists
  obtain ⟨x, hx, hrat, hgp, C, hq⟩ := hη ρ hρ
  obtain ⟨q, _, herr, hgt, hs⟩ := hq ξ hξ
  let L := C.uniqueLegalDelaunay H.built hgp
  let e := H.vertexEquiv.symm.trans (C.vertexEquiv H.built)
  let g := fun p => q ((C.vertexEquiv H.built).symm p)
  have he (u : D.Vertex) : e (H.vertexEquiv u) = C.vertexEquiv H.built u := by
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
  have hg (u : D.Vertex) : g (C.vertexEquiv H.built u) = q u := by
    simp only [g, Equiv.symm_apply_apply]
  let P : RationalPerturbation H.legalDelaunay H.siteLabel ρ ξ :=
    { sites := D.movedSites x
      move := e
      label := g
      rational := by
        intro p
        obtain ⟨u, rfl⟩ := (C.vertexEquiv H.built).surjective p
        exact hrat u
      generalPosition := hgp
      legal := L
      displacement := by
        intro p
        obtain ⟨u, rfl⟩ := H.vertexEquiv.surjective p
        rw [he, H.coe_vertexEquiv, C.coe_vertexEquiv]
        exact hx u
      label_error := by
        intro p
        obtain ⟨u, rfl⟩ := H.vertexEquiv.surjective p
        rw [he, hg, H.siteLabel_vertexEquiv]
        exact herr u
      edges := by
        intro p r hpr
        obtain ⟨u, rfl⟩ := H.vertexEquiv.surjective p
        obtain ⟨v, rfl⟩ := H.vertexEquiv.surjective r
        rw [SimpleGraph.comap_adj, he, he]
        exact C.legal_adj_of_oldEdge H.built L.default (H.sideGraph_adj_iff_oldEdge.mp hpr)
      strict := hs L.default }
  refine ⟨P, ?_⟩
  dsimp only [RationalPerturbation.ratio, P, rightTerminal, leftTerminal]
  rw [he, he, hg, hg, C.dist_vertexEquiv]
  exact hgt

end RhombusSort.Sorted

theorem RhombusSort.Sorted.exists_dyadic_perturbation
    {w : List ℝ} {he : Even K} {F : FixedBlocks R (Dyadic.mesh n) K}
    {V : ClosingFan.Valid (Dyadic.mesh n) (dist F.last.path.P₀.A F.last.path.P₀.B)}
    {hr : F.last.precedingAngle < F.closingAngle} {D : RhombusSort (F.rightHalf he V hr)}
    (H : D.Sorted (Dyadic.mesh n) (F.boundaryWord he V) w)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hξ : 0 < ξ) :
    ∃ P : RationalPerturbation H.legalDelaunay H.siteLabel ρ ξ,
      let a := P.move H.rightTerminal
      let b := P.move H.leftTerminal
      Dyadic.ratio R K n - δ < P.ratio H.rightTerminal H.leftTerminal ∧
      Dyadic.ratio R K n - δ < d_D P.legal.default a b / dist a b := by
  obtain ⟨P, hp⟩ := H.exists_rational_perturbation hρ hδ hξ
  rw [Dyadic.ratio_eq F]
  exact ⟨P, hp, hp.trans_le (P.ratio_le_stretch _ _)⟩

namespace Dyadic

theorem eventually_rational_perturbation (C : DirectLowerNumericCert R) (he : Even K) (hK : 2 ≤ K) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧
      ∃ (S : Finset Point) (T : LegalDelaunay S) (a b : S) (f : S → ℝ),
        a ≠ b ∧ 0.88 < dist a b ∧ Admissible T f ∧ ratio R K n = (f a - f b) / dist a b ∧
        ∀ ρ δ ξ : ℝ, 0 < ρ → 0 < δ → 0 < ξ → ∃ P : RationalPerturbation T f ρ ξ,
          ratio R K n - δ < P.ratio a b ∧
          ratio R K n - δ <
            d_D P.legal.default (P.move a) (P.move b) / dist (P.move a) (P.move b) := by
  filter_upwards [tendsto_mesh.eventually (FixedBlocks.eventually_rhombusSort C he hK),
    eventually_terminal_bounds C he hK] with n hs ht
  obtain ⟨F, V, hr, w, D, H⟩ := hs
  obtain ⟨_, _, _, _, _, _, hd⟩ := ht.1
  refine ⟨mesh_mem_iff.mp F.mesh, D.sitePoints, H.legalDelaunay, H.rightTerminal,
    H.leftTerminal, H.siteLabel, H.terminals_ne, ?_, H.admissible_siteLabel,
    H.dyadic_ratio_eq, fun _ _ _ => H.exists_dyadic_perturbation⟩
  rw [Subtype.dist_eq, H.rightTerminal_spec.1, H.leftTerminal_spec.1]
  exact hd

end Dyadic

end DelaunayDirect.LowerGP
