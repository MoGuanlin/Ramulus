module

public import DelaunayDirect.WeakPrice.Bridge.FanExtension
public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.IntrinsicTravel

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.FanCap.Base

open AffineMap Polygon
open scoped InnerProductSpace

variable {b : ℕ} {X M : Type} [DecidableEq X] {F : FanCap b} {G : WeightedGraph X}
    (B : F.Base G) {P : Polygon X} (h : s(B.u, B.v) ∈ P.boundary)

def fanBaseEnd : (B.fanPolygon h).vertices :=
  B.fanOldVertex h ⟨B.v, (edge_vertices (P.boundary_subset_edges h)).2.2⟩

@[simp] theorem fanBaseEnd_val : (B.fanBaseEnd h).val = .inl B.v := rfl

def fanSpokeEnd (i : Fin F.J) : (B.fanPolygon h).vertices :=
  if hi : i.val < F.J - 1 then B.fanTip h ⟨i.val, hi⟩ else B.fanBaseEnd h

theorem fanSpokeEnd_tip (k : Fin (F.J - 1)) :
    B.fanSpokeEnd h ⟨k.val, by omega⟩ = B.fanTip h k := by
  rw [fanSpokeEnd, dite_eq_left k.isLt]

theorem fanSpokeEnd_last {i : ℕ} (hi : i + 1 = F.J) :
    B.fanSpokeEnd h ⟨i, hi.le⟩ = B.fanBaseEnd h := by
  rw [fanSpokeEnd, dite_eq_right (show ¬ i < F.J - 1 by omega)]

theorem fanSpokeEnd_next (k : Fin (F.J - 1)) :
    B.fanSpokeEnd h ⟨k.val + 1, by omega⟩ = B.fanNext h k := by
  apply Subtype.ext
  simp only [fanSpokeEnd, fanNext_val, nextRim]
  split <;> rfl

variable (φ : M → (B.fanPolygon h).vertices → ℝ)

def fanPolygonMark : F.WithMarks M → (B.fanPolygon h).vertices → ℝ
  | .inl x => φ x
  | .inr (k, z) => lineMap ((B.fanPolygon h).vertex (B.fanCenter h))
      ((B.fanPolygon h).vertex (B.fanTip h k)) z.val

@[simp] theorem fanPolygonMark_inl (x : M) :
    B.fanPolygonMark h φ (.inl x) = φ x := rfl

@[simp] theorem fanPolygonMark_inr (k : Fin (F.J - 1)) (z : Set.Ioc (0 : ℝ) 1) :
    B.fanPolygonMark h φ (.inr (k, z)) =
      lineMap ((B.fanPolygon h).vertex (B.fanCenter h))
        ((B.fanPolygon h).vertex (B.fanTip h k)) z.val := rfl

theorem fanPolygonMark_vertexMark (v : X → M)
    (hv : ∀ x : P.vertices, φ (v x.val) = (B.fanPolygon h).vertex (B.fanOldVertex h x))
    (x : (B.fanPolygon h).vertices) :
    B.fanPolygonMark h φ (F.vertexMark v x.val) = (B.fanPolygon h).vertex x := by
  rcases x with ⟨x | k, hx⟩
  · exact hv ⟨x, (B.inl_mem_fanPolygon_vertices h x).mp hx⟩
  · exact lineMap_apply_one ..

theorem fanPolygonMark_mem_realization (hφ : ∀ x, φ x ∈ (B.fanPolygon h).realization)
    (x : F.WithMarks M) : B.fanPolygonMark h φ x ∈ (B.fanPolygon h).realization := by
  rcases x with x | ⟨k, z⟩
  · exact hφ x
  · apply face_subset_realization (P := B.fanPolygon h) ⟨_, B.fanFace_mem_fanPolygon_faces h k⟩
    exact ((B.fanPolygon h).convex_simplex (B.fanFace k)).lineMap_mem
      (by simp [fanFace]) (by simp [fanFace]) (Set.Ioc_subset_Icc_self z.property)

variable {φ} {base : unitInterval → M}
    (hbase : ∀ z, φ (base z) = lineMap ((B.fanPolygon h).vertex (B.fanCenter h))
      ((B.fanPolygon h).vertex (B.fanBaseEnd h)) z.val)

section Spokes

include hbase

theorem fanPolygonMark_spokeMark {i : ℕ} (hi : i + 1 ≤ F.J) (z : unitInterval) :
    B.fanPolygonMark h φ (F.spokeMark base i z) =
      lineMap ((B.fanPolygon h).vertex (B.fanCenter h))
        ((B.fanPolygon h).vertex (B.fanSpokeEnd h ⟨i, hi⟩)) z.val := by
  by_cases h₀ : z = 0
  · simp [h₀, spokeMark, hbase]
  have hz : 0 < z.val := z.property.1.lt_of_ne fun he => h₀ (Subtype.ext he.symm)
  by_cases hk : i < F.J - 1
  · rw [spokeMark, dite_eq_left ⟨hk, hz⟩, fanPolygonMark_inr, B.fanSpokeEnd_tip h ⟨i, hk⟩]
  · rw [spokeMark, dite_eq_right (fun he => hk he.1), fanPolygonMark_inl, hbase,
      B.fanSpokeEnd_last h (show i + 1 = F.J by omega)]

theorem fanPolygonMark_mem_spoke {i : ℕ} (hi : i + 1 ≤ F.J) (z : unitInterval) :
    B.fanPolygonMark h φ (F.spokeMark base i z) ∈
      (B.fanPolygon h).simplex {(B.fanCenter h).val, (B.fanSpokeEnd h ⟨i, hi⟩).val} := by
  rw [B.fanPolygonMark_spokeMark h hbase hi]
  exact ((B.fanPolygon h).convex_simplex _).lineMap_mem (by simp) (by simp) z.property

theorem fanPolygonMark_mem_fanFace (k : Fin (F.J - 1)) {i : ℕ}
    (hi : i = k.val ∨ i = k.val + 1) (z : unitInterval) :
    B.fanPolygonMark h φ (F.spokeMark base i z) ∈ (B.fanPolygon h).simplex (B.fanFace k) := by
  refine (B.fanPolygon h).simplex_mono ?_
    (B.fanPolygonMark_mem_spoke h hbase (show i + 1 ≤ F.J by omega) z)
  rcases hi with rfl | rfl
  · rw [fanSpokeEnd_tip]
    simp [Finset.insert_subset_iff, fanFace]
  · rw [fanSpokeEnd_next]
    simp [Finset.insert_subset_iff, fanFace]

theorem fanLeg_common_face {i j : ℕ} (hij : j = i ∨ j = i + 1) (hj : j + 1 ≤ F.J)
    (z w : unitInterval) :
    ∃ f : (B.fanPolygon h).faces,
      B.fanPolygonMark h φ (F.spokeMark base i z) ∈ (B.fanPolygon h).simplex f.val ∧
      B.fanPolygonMark h φ (F.spokeMark base j w) ∈ (B.fanPolygon h).simplex f.val := by
  obtain ⟨k, hi', hj'⟩ : ∃ k : Fin (F.J - 1),
      (i = k.val ∨ i = k.val + 1) ∧ (j = k.val ∨ j = k.val + 1) := by
    by_cases hk : i < F.J - 1
    · exact ⟨⟨i, hk⟩, Or.inl rfl, hij⟩
    · have := F.lastRimIndex_spec
      exact ⟨F.lastRimIndex, Or.inr (by omega), Or.inr (by omega)⟩
  exact ⟨⟨_, B.fanFace_mem_fanPolygon_faces h k⟩, B.fanPolygonMark_mem_fanFace h hbase k hi' z,
    B.fanPolygonMark_mem_fanFace h hbase k hj' w⟩

end Spokes

private theorem dist_spoke_fractions {O A C U V : Point}
    (hc : Congruent ![O, A, C] ![0, U, V]) (z w : ℝ) :
    dist (lineMap O A z) (lineMap O C w) = dist (z • U) (w • V) := by
  have ha : dist A O = dist U 0 := hc.dist_eq 1 0
  have hc' : dist C O = dist V 0 := hc.dist_eq 2 0
  have hac : dist A C = dist U V := hc.dist_eq 1 2
  rw [dist_eq_norm, dist_zero_right] at ha hc'
  rw [dist_eq_norm, dist_eq_norm] at hac
  have he : ⟪A - O, C - O⟫_ℝ = ⟪U, V⟫_ℝ := by
    simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      sub_sub_sub_cancel_right, ha, hc', hac]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [lineMap_apply_module', lineMap_apply_module', dist_add_right]
  simp only [dist_eq_norm, norm_sub_sq_real, norm_smul, real_inner_smul_left,
    real_inner_smul_right, ha, hc', he]

variable {Y : (B.fanPolygon h).vertices → Point}
    (hY : (B.fanPolygon h).RealizesLengths B.attach.weight Y)

include hY in
theorem dist_fanSpokeEnd {i : ℕ} (hi : i + 1 ≤ F.J) :
    dist (Y (B.fanCenter h)) (Y (B.fanSpokeEnd h ⟨i, hi⟩)) =
      dist (0 : Point) (F.point (i + 1)) := by
  by_cases hk : i < F.J - 1
  · rw [B.fanSpokeEnd_tip h ⟨i, hk⟩]
    exact (B.fanFace_congruent h hY ⟨i, hk⟩).dist_eq 0 1
  · have he : i = F.lastRimIndex.val + 1 := by
      have := F.lastRimIndex_spec
      omega
    subst i
    rw [fanSpokeEnd_next]
    exact (B.fanFace_congruent h hY F.lastRimIndex).dist_eq 0 2

include hbase

theorem develop_fanPolygonMark_spokeMark (Y : (B.fanPolygon h).vertices → Point)
    {i : ℕ} (hi : i + 1 ≤ F.J) (z : unitInterval) :
    (B.fanPolygon h).develop Y (B.fanPolygonMark h φ (F.spokeMark base i z)) =
      lineMap (Y (B.fanCenter h)) (Y (B.fanSpokeEnd h ⟨i, hi⟩)) z.val := by
  rw [B.fanPolygonMark_spokeMark h hbase hi, develop_lineMap, develop_vertex, develop_vertex]

include hY

theorem dist_develop_fanLeg {i j : ℕ} (hij : j = i ∨ j = i + 1) (hj : j + 1 ≤ F.J)
    (z w : unitInterval) :
    dist ((B.fanPolygon h).develop Y (B.fanPolygonMark h φ (F.spokeMark base i z)))
      ((B.fanPolygon h).develop Y (B.fanPolygonMark h φ (F.spokeMark base j w))) =
      dist ((z : ℝ) • F.point (i + 1)) ((w : ℝ) • F.point (j + 1)) := by
  have hi : i + 1 ≤ F.J := by omega
  rw [B.develop_fanPolygonMark_spokeMark h hbase Y hi,
    B.develop_fanPolygonMark_spokeMark h hbase Y hj]
  rcases hij with he | he <;> subst j
  · rw [dist_lineMap_lineMap, B.dist_fanSpokeEnd h hY hi]
    simpa only [lineMap_apply_module, smul_zero, zero_add] using
      (dist_lineMap_lineMap (0 : Point) (F.point (i + 1)) z.val w.val).symm
  · let k : Fin (F.J - 1) := ⟨i, by omega⟩
    rw [B.fanSpokeEnd_tip h k, B.fanSpokeEnd_next h k]
    exact dist_spoke_fractions (B.fanFace_congruent h hY k) z.val w.val

theorem fanPolygonMark_leg {A : Faces M}
    (hold : ∀ ⦃x y d⦄, A.leg x y d →
      (∃ f : (B.fanPolygon h).faces, φ x ∈ (B.fanPolygon h).simplex f.val ∧
        φ y ∈ (B.fanPolygon h).simplex f.val) ∧
      dist ((B.fanPolygon h).develop Y (φ x)) ((B.fanPolygon h).develop Y (φ y)) = d)
    {p q : F.WithMarks M} {D : ℝ} (leg : F.Leg base A p q D) :
    (∃ f : (B.fanPolygon h).faces,
      B.fanPolygonMark h φ p ∈ (B.fanPolygon h).simplex f.val ∧
      B.fanPolygonMark h φ q ∈ (B.fanPolygon h).simplex f.val) ∧
    dist ((B.fanPolygon h).develop Y (B.fanPolygonMark h φ p))
      ((B.fanPolygon h).develop Y (B.fanPolygonMark h φ q)) = D := by
  cases leg with
  | old hl => exact hold hl
  | fan i j hij hj z w =>
    exact ⟨B.fanLeg_common_face h hbase hij hj z w, B.dist_develop_fanLeg h hbase hY hij hj z w⟩

end DelaunayDirect.WeakPrice.UnitPolygon.FanCap.Base
