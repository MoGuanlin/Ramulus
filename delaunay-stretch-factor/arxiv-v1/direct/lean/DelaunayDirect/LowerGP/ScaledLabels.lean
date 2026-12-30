module

public import DelaunayDirect.LowerGP.ChordLabels
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Filter Set Topology

def StrictAdmissible {S : Finset Point} (L : LegalDelaunay S) (f : S → ℝ) : Prop :=
  ∀ ⦃p q : S⦄, L.graph.Adj p q → |f p - f q| < dist p q

theorem StrictAdmissible.admissible {S : Finset Point} {L : LegalDelaunay S} {f : S → ℝ}
    (hf : StrictAdmissible L f) : Admissible L f :=
  fun _ _ e => (hf e).le

namespace RhombusSort

variable {n k : ℕ} {h η : ℝ} {w : List ℝ} {S : CoreStrip n} {D : RhombusSort S}
    {u v : D.Vertex}

def scaledLabel (D : RhombusSort S) (η : ℝ) (u : D.Vertex) : ℝ :=
  (1 - η) * (D.site u).label

@[simp] theorem scaledLabel_zero (D : RhombusSort S) :
    D.scaledLabel 0 = fun u => (D.site u).label := by
  ext u
  simp [scaledLabel]

theorem continuous_scaledLabel (D : RhombusSort S) : Continuous D.scaledLabel :=
  continuous_pi fun _ => (continuous_const.sub continuous_id).mul continuous_const

theorem scaledLabel_sub (D : RhombusSort S) (η : ℝ) (u v : D.Vertex) :
    D.scaledLabel η u - D.scaledLabel η v = (1 - η) * ((D.site u).label - (D.site v).label) :=
  (mul_sub ..).symm

theorem Built.abs_scaledLabel_sub_le (B : Built h k D) (hη : η ≤ 1)
    (hp : (u, v) ∈ D.candidatePairs h w) :
    |D.scaledLabel η u - D.scaledLabel η v| ≤
      (1 - η) * dist (D.site u).point (D.site v).point := by
  have hn := sub_nonneg.mpr hη
  rw [D.scaledLabel_sub, abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (B.edgeBound_of_mem_candidatePairs hp) hn

namespace StrictCircles

variable {x : D.Vertex → Point} (C : D.StrictCircles x) (B : Built h k D)

def movedLabel (f : D.Vertex → ℝ) (p : D.movedSites x) : ℝ :=
  f ((C.vertexEquiv B).symm p)

@[simp] theorem movedLabel_vertexEquiv (f : D.Vertex → ℝ) (u : D.Vertex) :
    C.movedLabel B f (C.vertexEquiv B u) = f u := by
  rw [movedLabel, Equiv.symm_apply_apply]

theorem strictAdmissible_movedLabel_iff (L : LegalDelaunay (D.movedSites x)) (f : D.Vertex → ℝ) :
    StrictAdmissible L (C.movedLabel B f) ↔ ∀ u v,
      L.graph.Adj (C.vertexEquiv B u) (C.vertexEquiv B v) → |f u - f v| < dist (x u) (x v) := by
  constructor
  · intro hf u v e
    simpa only [C.movedLabel_vertexEquiv, C.dist_vertexEquiv] using hf e
  · intro hf p q e
    obtain ⟨u, rfl⟩ := (C.vertexEquiv B).surjective p
    obtain ⟨v, rfl⟩ := (C.vertexEquiv B).surjective q
    rw [C.movedLabel_vertexEquiv, C.movedLabel_vertexEquiv, C.dist_vertexEquiv]
    exact hf u v e

end StrictCircles

namespace Sorted

variable {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w) (hη : η ∈ Ioo (0 : ℝ) 1)

include H hη

theorem abs_scaledLabel_sub_lt (hp : (u, v) ∈ D.candidatePairs h w) :
    |D.scaledLabel η u - D.scaledLabel η v| < dist (D.site u).point (D.site v).point :=
  (H.built.abs_scaledLabel_sub_le hη.2.le hp).trans_lt
    (mul_lt_of_lt_one_left (H.dist_pos_of_mem_candidatePairs hp) (sub_lt_self _ hη.1))

theorem eventually_abs_sub_lt_of_mem_candidatePairs :
    ∀ᶠ z in 𝓝 ((fun u => (D.site u).point), D.scaledLabel η), ∀ p ∈ D.candidatePairs h w,
      |z.2 p.1 - z.2 p.2| < dist (z.1 p.1) (z.1 p.2) := by
  let a := ((fun u => (D.site u).point), D.scaledLabel η)
  have hx := tendsto_pi_nhds.mp (continuous_fst.tendsto a)
  have hf := tendsto_pi_nhds.mp (continuous_snd.tendsto a)
  refine (D.finite_candidatePairs h w).eventually_all.mpr ?_
  rintro ⟨u, v⟩ hp
  exact ((hf u).sub (hf v)).abs.eventually_lt ((hx u).dist (hx v)) (H.abs_scaledLabel_sub_lt hη hp)

theorem eventually_strictAdmissible_movedLabel :
    ∀ᶠ z in 𝓝 ((fun u => (D.site u).point), D.scaledLabel η), ∀ (C : D.StrictCircles z.1)
      (L : LegalDelaunay (D.movedSites z.1)), StrictAdmissible L (C.movedLabel H.built z.2) := by
  filter_upwards [H.eventually_abs_sub_lt_of_mem_candidatePairs hη,
    H.eventually_legal_adj_mem_candidatePairs.prod_inl_nhds (D.scaledLabel η)] with z hb he C L
  exact (C.strictAdmissible_movedLabel_iff H.built L z.2).mpr fun u v e =>
    hb (u, v) (he C L u v e)

end Sorted

end RhombusSort

end DelaunayDirect.LowerGP
