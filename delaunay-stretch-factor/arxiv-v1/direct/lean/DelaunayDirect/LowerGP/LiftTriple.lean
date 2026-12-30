module

public import DelaunayDirect.LowerGP.LiftReduction
public import DelaunayDirect.LowerGP.FaceLift
import DelaunayDirect.LowerGP.CircleOrder

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP.LiftMinimum

open Set

variable {S : Finset Point} {x : Point} {w : S → ℝ} {a b c : S} {G : Face S}

def offSegments (S : Finset Point) : Set Point :=
  {x | ∀ a b : S, x ∉ segment ℝ (a : Point) (b : Point)}

def site (v : S) : Site := ⟨v, 0⟩

theorem mem_segment_of_positiveSites_subset (hw : w ∈ feasible S x)
    (hs : positiveSites w ⊆ {a, b}) : x ∈ segment ℝ (a : Point) (b : Point) := by
  rw [← convexHull_pair]
  refine mem_convexHull_of_positiveSites hw fun v hv => ?_
  simpa only [mem_insert_iff, mem_singleton_iff, Subtype.val_inj,
    Finset.mem_insert, Finset.mem_singleton] using hs hv

theorem three_le_card_positiveSites (hw : w ∈ feasible S x) (hoff : x ∈ offSegments S) :
    3 ≤ (positiveSites w).card := by
  by_contra! h
  have hp := Finset.card_pos.mpr (positiveSites_nonempty hw)
  rcases (show (positiveSites w).card = 1 ∨ (positiveSites w).card = 2 by omega) with h₁ | h₂
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h₁
    exact hoff a a (mem_segment_of_positiveSites_subset hw (by simp [ha]))
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp h₂
    exact hoff a b (mem_segment_of_positiveSites_subset hw hab.subset)

theorem card_positiveSites_weights_eq_three (hx : x ∈ convexHull ℝ (S : Set Point))
    (hoff : x ∈ offSegments S) : (positiveSites (weights hx)).card = 3 :=
  le_antisymm (card_positiveSites_weights_le_three hx)
    (three_le_card_positiveSites (weights_mem_feasible hx) hoff)

theorem orient_ne_zero_of_mem_positiveSites_weights (hx : x ∈ convexHull ℝ (S : Set Point))
    (ha : a ∈ positiveSites (weights hx)) (hb : b ∈ positiveSites (weights hx))
    (hc : c ∈ positiveSites (weights hx)) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    orient a b c ≠ 0 := by
  let i : Fin 3 → positiveSites (weights hx) := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩]
  have hi : Function.Injective i := by
    simp only [i, Matrix.vecCons, Fin.cons_injective_iff]
    simp [hab, hac, hbc, Function.Injective, eq_iff_true_of_subsingleton]
  have he : (fun v : positiveSites (weights hx) => (v.val : Point)) ∘ i =
      ![(a : Point), (b : Point), (c : Point)] := by
    simp [funext_iff, Fin.forall_fin_succ, i]
  rw [orient_ne_zero_iff_affineIndependent, ← he]
  exact (affineIndependent_positiveSites_weights hx).comp_embedding ⟨i, hi⟩

theorem exists_clockwise_positiveSites_weights (hx : x ∈ convexHull ℝ (S : Set Point))
    (hoff : x ∈ offSegments S) :
    ∃ G : Face S, positiveSites (weights hx) = {G.src, G.dst, G.apex} ∧ (G.map site).Clockwise := by
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ :=
    Finset.card_eq_three.mp (card_positiveSites_weights_eq_three hx hoff)
  have hn := orient_ne_zero_of_mem_positiveSites_weights hx
    (by simp [he]) (by simp [he]) (by simp [he]) hab hac hbc
  rcases hn.lt_or_gt with ho | ho
  · exact ⟨⟨a, b, c⟩, he, ho⟩
  · exact ⟨⟨b, a, c⟩, he.trans (Finset.insert_comm a b {c}),
      (orient_swap_left a b c).trans_lt (neg_neg_of_pos ho)⟩

theorem mem_hull_of_positiveSites_subset (hw : w ∈ feasible S x)
    (hs : positiveSites w ⊆ {G.src, G.dst, G.apex}) : x ∈ (G.map site).hull := by
  refine mem_convexHull_of_positiveSites hw fun v hv => ?_
  simpa only [Face.map, site, mem_insert_iff, mem_singleton_iff, Subtype.val_inj,
    Finset.mem_insert, Finset.mem_singleton] using hs hv

theorem mem_interior_hull_of_positiveSites_subset (hw : w ∈ feasible S x)
    (hs : positiveSites w ⊆ {G.src, G.dst, G.apex}) (hG : (G.map site).Clockwise)
    (hoff : x ∈ offSegments S) : x ∈ interior (G.map site).hull :=
  (mem_interior_triangle_iff_of_off hG (hoff G.src G.dst) (hoff G.dst G.apex)
    (hoff G.apex G.src)).mpr (mem_hull_of_positiveSites_subset hw hs)

def insertDirection (a b c y : S) : S → ℝ :=
  Pi.single y (orient a b c) -
    (Pi.single a (orient b c y) + Pi.single b (orient c a y) + Pi.single c (orient a b y))

theorem sum_insertDirection_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a b c y : S) (f : S → E) :
    ∑ v, insertDirection a b c y v • f v = orient a b c • f y -
      (orient b c y • f a + orient c a y • f b + orient a b y • f c) := by
  simp only [insertDirection, Pi.sub_apply, Pi.add_apply, sub_smul, add_smul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Fintype.sum_single_smul]

theorem sum_insertDirection (a b c y : S) : ∑ v, insertDirection a b c y v = 0 := by
  simpa only [smul_eq_mul, mul_one, orient_sum, sub_self] using
    sum_insertDirection_smul a b c y (fun _ => (1 : ℝ))

theorem barycenter_insertDirection (a b c y : S) :
    ∑ v, insertDirection a b c y v • (v : Point) = 0 := by
  rw [sum_insertDirection_smul a b c y (fun v => (v : Point)), orient_smul_sum, sub_self]

theorem insertDirection_of_notMem (y : S) {v : S} (hv : v ∉ ({a, b, c} : Finset S)) :
    insertDirection a b c y v = if v = y then orient a b c else 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  simp [insertDirection, Pi.single_apply, hv.1, hv.2.1, hv.2.2]

theorem positiveSites_insertDirection_subset (ho : orient a b c < 0) (y : S) :
    positiveSites (insertDirection a b c y) ⊆ {a, b, c} := by
  intro v hv
  by_contra hn
  have hp := mem_positiveSites.mp hv
  rw [insertDirection_of_notMem y hn] at hp
  split at hp
  · exact ho.not_gt hp
  · exact lt_irrefl _ hp

theorem cost_insertDirection (a b c y : S) (f : Point →ᴬ[ℝ] ℝ)
    (ha : f a = ‖(a : Point)‖ ^ 2) (hb : f b = ‖(b : Point)‖ ^ 2)
    (hc : f c = ‖(c : Point)‖ ^ 2) :
    cost (insertDirection a b c y) = orient a b c * (‖(y : Point)‖ ^ 2 - f y) := by
  rw [mul_sub, orient_mul_affine_apply, ha, hb, hc]
  simpa only [cost, smul_eq_mul] using
    sum_insertDirection_smul a b c y (fun v => ‖(v : Point)‖ ^ 2)

theorem heightPlane_le_norm_sq_of_mem_minimizers (hw : w ∈ minimizers S x)
    (hG : (G.map site).Clockwise) (hs : {G.src, G.dst, G.apex} ⊆ positiveSites w) (y : S) :
    (G.map site).heightPlane y ≤ ‖(y : Point)‖ ^ 2 := by
  have ho : orient G.src G.dst G.apex < 0 := hG
  have hsub := (positiveSites_insertDirection_subset ho y).trans hs
  have hcost := cost_nonpos_of_positiveSites_subset hw
    (sum_insertDirection G.src G.dst G.apex y) (barycenter_insertDirection G.src G.dst G.apex y) hsub
  rw [cost_insertDirection G.src G.dst G.apex y (G.map site).heightPlane
    (G.map site).heightPlane_src (G.map site).heightPlane_dst hG.heightPlane_apex] at hcost
  exact sub_nonneg.mp (nonneg_of_mul_nonpos_right hcost ho)

theorem exists_supporting_triangle (hx : x ∈ convexHull ℝ (S : Set Point))
    (hoff : x ∈ offSegments S) :
    ∃ G : Face S, positiveSites (weights hx) = {G.src, G.dst, G.apex} ∧
      (G.map site).Clockwise ∧ x ∈ interior (G.map site).hull ∧
      ∀ y : S, (G.map site).heightPlane y ≤ ‖(y : Point)‖ ^ 2 := by
  obtain ⟨G, hs, hG⟩ := exists_clockwise_positiveSites_weights hx hoff
  exact ⟨G, hs, hG, mem_interior_hull_of_positiveSites_subset
    (weights_mem_feasible hx) hs.subset hG hoff,
    heightPlane_le_norm_sq_of_mem_minimizers (weights_mem_minimizers hx) hG hs.symm.subset⟩

end DelaunayDirect.LowerGP.LiftMinimum
