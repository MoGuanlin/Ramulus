module

public import DelaunayChains.Basic
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open AffineMap Filter Set Topology

def planarDet (u v : Pt) : ℝ := x u * y v - y u * x v

private theorem solve_parameters {u v : Pt} (hd : planarDet u v ≠ 0) (w : Pt) (s t : ℝ) :
    s • u - t • v = w ↔
      s = planarDet w v / planarDet u v ∧ t = planarDet w u / planarDet u v := by
  constructor
  · rintro rfl
    rw [eq_div_iff hd, eq_div_iff hd]
    simp only [planarDet, x, y, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> ring
  · rintro ⟨rfl, rfl⟩
    refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · change planarDet w v / planarDet u v * x u - planarDet w u / planarDet u v * x v = x w
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hd]
      unfold planarDet
      ring
    · change planarDet w v / planarDet u v * y u - planarDet w u / planarDet u v * y v = y w
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hd]
      unfold planarDet
      ring

theorem lineMap_eq_iff_of_det_ne_zero {a b c d : Pt} (hd : planarDet (b - a) (d - c) ≠ 0)
    (s t : ℝ) : lineMap a b s = lineMap c d t ↔
      s = planarDet (c - a) (d - c) / planarDet (b - a) (d - c) ∧
      t = planarDet (c - a) (b - a) / planarDet (b - a) (d - c) := by
  rw [lineMap_apply_module', lineMap_apply_module', add_comm _ c, ← sub_eq_sub_iff_add_eq_add]
  exact solve_parameters hd _ s t

variable {ι : Type*} {l : Filter ι}

private theorem tendsto_planarDet {u v : ι → Pt} {u₀ v₀ : Pt}
    (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun k => planarDet (u k) (v k)) l (𝓝 (planarDet u₀ v₀)) := by
  have hx : Continuous x := PiLp.continuous_apply _ _ _
  have hy : Continuous y := PiLp.continuous_apply _ _ _
  exact (((hx.tendsto _).comp hu).mul ((hy.tendsto _).comp hv)).sub
    (((hy.tendsto _).comp hu).mul ((hx.tendsto _).comp hv))

theorem eventually_openSegment_inter {a b c d : ι → Pt} {a₀ b₀ c₀ d₀ p : Pt}
    (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hc : Tendsto c l (𝓝 c₀)) (hd : Tendsto d l (𝓝 d₀))
    (hne : planarDet (b₀ - a₀) (d₀ - c₀) ≠ 0)
    (hp : p ∈ openSegment ℝ a₀ b₀) (hq : p ∈ openSegment ℝ c₀ d₀) :
    ∀ᶠ k in l, (openSegment ℝ (a k) (b k) ∩ openSegment ℝ (c k) (d k)).Nonempty := by
  rw [openSegment_eq_image_lineMap] at hp hq
  obtain ⟨s, hs, hsp⟩ := hp
  obtain ⟨t, ht, htp⟩ := hq
  obtain ⟨es, et⟩ := (lineMap_eq_iff_of_det_ne_zero hne s t).mp (hsp.trans htp.symm)
  rw [es] at hs
  rw [et] at ht
  have hden := tendsto_planarDet (hb.sub ha) (hd.sub hc)
  have h₁ := (tendsto_planarDet (hc.sub ha) (hd.sub hc)).div hden hne
  have h₂ := (tendsto_planarDet (hc.sub ha) (hb.sub ha)).div hden hne
  filter_upwards [hden.eventually_ne hne, h₁.eventually_mem (Ioo_mem_nhds hs.1 hs.2),
    h₂.eventually_mem (Ioo_mem_nhds ht.1 ht.2)] with k hk hsk htk
  rw [openSegment_eq_image_lineMap, openSegment_eq_image_lineMap]
  exact ⟨_, ⟨_, hsk, (lineMap_eq_iff_of_det_ne_zero hk _ _).mpr ⟨rfl, rfl⟩⟩, _, htk, rfl⟩

end DelaunayChains.MaximalChain
