module

public import DelaunayDirect.WeakPrice.Equivalence.PolygonSplit
import Mathlib.Algebra.Order.Interval.Set.Instances
import Mathlib.Analysis.InnerProductSpace.Convex

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set AffineMap

variable {n : ℕ} {θ h : Fin (n + 1) → ℝ} {ρ x y z : ℝ} {R : SideReading}

section Reindex

variable {m : ℕ} {f : Fin (m + 1) → Fin (n + 1)} {a : Fin (m + 1)}

theorem mark_comp_of_add_one (ha : f (a + 1) = f a + 1) (c : ℂ) (ρ : ℝ)
    (θ : Fin (n + 1) → ℝ) : mark c ρ (θ ∘ f) a = mark c ρ θ (f a) := by
  funext z
  simp only [mark, Function.comp_apply, ha]

theorem oppositeAngle_comp_of_add_one (hf : StrictMono f) (ha : f (a + 1) = f a + 1)
    (θ : Fin (n + 1) → ℝ) : oppositeAngle (θ ∘ f) a = oppositeAngle θ (f a) := by
  rw [oppositeAngle, gap_comp_of_add_one hf ha, oppositeAngle]

theorem sideValue_comp_of_add_one (hf : StrictMono f) (ha : f (a + 1) = f a + 1)
    (R : SideReading) (ρ : ℝ) (θ h : Fin (n + 1) → ℝ) :
    sideValue R ρ (θ ∘ f) (h ∘ f) a = sideValue R ρ θ h (f a) := by
  funext φ z
  simp only [sideValue, gap_comp_of_add_one hf ha, Function.comp_apply, ha]

end Reindex

theorem mark_mem_closedBall (c : ℂ) (hρ : 0 ≤ ρ) (θ : Fin (n + 1) → ℝ)
    (a : Fin (n + 1)) (hx : x ∈ Icc 0 1) : mark c ρ θ a x ∈ Metric.closedBall c ρ :=
  (convex_closedBall c ρ).segment_subset (circleMap_mem_closedBall c hρ (θ a))
    (circleMap_mem_closedBall c hρ (θ (a + 1))) (lineMap_mem_segment ℝ _ _ hx)

theorem wOppSide_of_mem_segment {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : AffineSubspace ℝ V} {X A B Y : V} (ha : L.WOppSide X A)
    (hb : L.WOppSide X B) (hy : Y ∈ segment ℝ A B) : L.WOppSide X Y := by
  by_cases hx : X ∈ L
  · exact AffineSubspace.wOppSide_of_left_mem _ hx
  obtain ⟨p, hp⟩ := ha.nonempty
  exact (convex_wOppSide hx hp).segment_subset ha hb hy

namespace PolygonSplit

variable (s : PolygonSplit n)

section Separation

variable (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
include hθ hρ

theorem wOppSide_vertices (a : Fin (s.span + 1)) (b : Fin (n - s.span + 2)) :
    let v k := circleMap c ρ (θ k)
    line[ℝ, v s.i, v s.j].WOppSide (v (s.inside a)) (v (s.outside b)) := by
  let v k := circleMap c ρ (θ k)
  have onLine {k} (hk : k = s.i ∨ k = s.j) : v k ∈ line[ℝ, v s.i, v s.j] := by
    rcases hk with rfl | rfl
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _
  by_cases ha : s.inside a = s.i ∨ s.inside a = s.j
  · exact AffineSubspace.wOppSide_of_left_mem _ (onLine ha)
  by_cases hb : s.outside b = s.i ∨ s.outside b = s.j
  · exact AffineSubspace.wOppSide_of_right_mem _ (onLine hb)
  apply AffineSubspace.SOppSide.wOppSide
  apply hθ.sOppSide_of_oppositeArcs c hρ
  left
  obtain ⟨hi, hj⟩ := (s.mem_range_inside _).mp ⟨a, rfl⟩
  have ho := (s.mem_range_outside _).mp ⟨b, rfl⟩
  rw [uIoo_of_lt s.i_lt_j, uIcc_of_lt s.i_lt_j, mem_Ioo, mem_Icc]
  omega

theorem wOppSide_marks (a : Fin (s.span + 1)) (b : Fin (n - s.span + 2))
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    let v k := circleMap c ρ (θ k)
    line[ℝ, v s.i, v s.j].WOppSide
      (mark c ρ (θ ∘ s.inside) a x) (mark c ρ (θ ∘ s.outside) b y) := by
  let v k := circleMap c ρ (θ k)
  have hside (k : Fin (s.span + 1)) :
      line[ℝ, v s.i, v s.j].WOppSide (v (s.inside k)) (mark c ρ (θ ∘ s.outside) b y) :=
    wOppSide_of_mem_segment (s.wOppSide_vertices hθ c hρ k b)
      (s.wOppSide_vertices hθ c hρ k (b + 1)) (lineMap_mem_segment ℝ _ _ hy)
  exact (wOppSide_of_mem_segment (hside a).symm (hside (a + 1)).symm
    (lineMap_mem_segment ℝ _ _ hx)).symm

theorem exists_cut_mark (a : Fin (s.span + 1)) (b : Fin (n - s.span + 2))
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    ∃ Z ∈ segment ℝ (circleMap c ρ (θ s.i)) (circleMap c ρ (θ s.j)),
      Wbtw ℝ (mark c ρ (θ ∘ s.inside) a x) Z (mark c ρ (θ ∘ s.outside) b y) :=
  exists_chord_mark_of_wOppSide (circleMap_mem_sphere c hρ.le (θ s.i))
    (circleMap_mem_sphere c hρ.le (θ s.j)) ((hθ.vertices_injective c hρ).ne s.i_lt_j.ne)
    (s.wOppSide_marks hθ c hρ a b hx hy)
    (mark_mem_closedBall c hρ.le _ a hx) (mark_mem_closedBall c hρ.le _ b hy)

end Separation

theorem mark_insideCut_one_sub (c : ℂ) (ρ : ℝ) (θ : Fin (n + 1) → ℝ) (z : ℝ) :
    mark c ρ (θ ∘ s.inside) s.insideCut (1 - z) =
      mark c ρ (θ ∘ s.outside) s.outsideCut z := by
  simp only [mark, Function.comp_apply, inside_cut, inside_cut_add_one, outside_cut,
    outside_cut_add_one, lineMap_apply_one_sub]

theorem exists_cut_fraction (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ)
    (a : Fin (s.span + 1)) (b : Fin (n - s.span + 2)) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    ∃ z ∈ Icc (0 : ℝ) 1, 1 - z ∈ Icc (0 : ℝ) 1 ∧
      mark c ρ (θ ∘ s.inside) s.insideCut (1 - z) = mark c ρ (θ ∘ s.outside) s.outsideCut z ∧
      Wbtw ℝ (mark c ρ (θ ∘ s.inside) a x) (mark c ρ (θ ∘ s.outside) s.outsideCut z)
        (mark c ρ (θ ∘ s.outside) b y) := by
  obtain ⟨Z, hZ, hb⟩ := s.exists_cut_mark hθ c hρ a b hx hy
  have him := mark_image c ρ (θ ∘ s.outside) s.outsideCut
  simp only [Function.comp_apply, outside_cut, outside_cut_add_one] at him
  rw [← him] at hZ
  obtain ⟨z, hz, rfl⟩ := hZ
  exact ⟨z, hz, Icc.one_sub_mem hz, s.mark_insideCut_one_sub c ρ θ z, hb⟩

theorem chord_cut (ρ : ℝ) (θ : Fin (n + 1) → ℝ) :
    chord ρ (gap (θ ∘ s.inside) s.insideCut) = chord ρ (gap (θ ∘ s.outside) s.outsideCut) := by
  change 2 * ρ * sin (oppositeAngle (θ ∘ s.inside) s.insideCut) =
    2 * ρ * sin (oppositeAngle (θ ∘ s.outside) s.outsideCut)
  rw [eq_sub_of_add_eq (s.oppositeAngle_cut θ), sin_pi_sub]

variable (hθ : Ordered θ) (c : ℂ) (hρ : 0 < ρ) (hr : OrientationIndependent R)
  (hd : |h s.j - h s.i| ≤ dist (circleMap c ρ (θ s.i)) (circleMap c ρ (θ s.j)))
include hθ hρ hr hd

theorem sideValue_cut {φ : ℝ} (hφ : φ ∈ Ioo 0 π) (hz : z ∈ Icc 0 1) :
    sideValue R ρ (θ ∘ s.inside) (h ∘ s.inside) s.insideCut φ (1 - z) =
      sideValue R ρ (θ ∘ s.outside) (h ∘ s.outside) s.outsideCut φ z := by
  have he := (s.ordered_outside hθ).dist_eq_chord c hρ s.outsideCut
  simp only [Function.comp_apply, outside_cut, outside_cut_add_one] at he
  simp only [sideValue, Function.comp_apply, inside_cut, inside_cut_add_one, outside_cut,
    outside_cut_add_one, chord_cut]
  exact hr (chord_pos hρ ((s.ordered_outside hθ).gap_mem _)) (hd.trans_eq he) hφ hz

theorem cut_readings (hz : z ∈ Icc 0 1) :
    sideValue R ρ (θ ∘ s.inside) (h ∘ s.inside) s.insideCut
        (π - oppositeAngle (θ ∘ s.inside) s.insideCut) (1 - z) =
      sideValue R ρ (θ ∘ s.outside) (h ∘ s.outside) s.outsideCut
        (oppositeAngle (θ ∘ s.outside) s.outsideCut) z ∧
    sideValue R ρ (θ ∘ s.outside) (h ∘ s.outside) s.outsideCut
        (π - oppositeAngle (θ ∘ s.outside) s.outsideCut) z =
      sideValue R ρ (θ ∘ s.inside) (h ∘ s.inside) s.insideCut
        (oppositeAngle (θ ∘ s.inside) s.insideCut) (1 - z) := by
  have ha := (s.ordered_outside hθ).oppositeAngle_mem s.outsideCut
  rw [eq_sub_of_add_eq (s.oppositeAngle_cut θ), sub_sub_cancel]
  exact ⟨s.sideValue_cut hθ c hρ hr hd ha hz,
    (s.sideValue_cut hθ c hρ hr hd ⟨sub_pos.mpr ha.2, sub_lt_self _ ha.1⟩ hz).symm⟩

end PolygonSplit

end DelaunayDirect.TerminalRefinement
