module

public import DelaunayDirect.DelaunayCompletion.SortedTriangulation
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open scoped InnerProductSpace

variable {ι κ : Type*} [DecidableEq ι] {F G : Finset (ι × ι × ι)}
  {P Q : ι → Pt} {u v : ι → ℝ} {x y : ι}

namespace IndexedFaces

def Feasible (F : Finset (ι × ι × ι)) (P : ι → Pt) (u : ι → ℝ) : Prop :=
  ∀ ⦃x y⦄, {x, y} ∈ simplices F → |u x - u y| ≤ dist (P x) (P y)

theorem vertices_of_pair (h : {x, y} ∈ simplices F) : x ∈ vertices F ∧ y ∈ vertices F := by
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    subset_vertices_of_mem_simplices h

theorem feasible_iff_faceGraph :
    Feasible F P u ↔ ∀ i j : vertices F, (faceGraph F).Adj i j →
      |u i.val - u j.val| ≤ dist (P i.val) (P j.val) := by
  constructor
  · exact fun h i j e => h ((faceGraph_adj_iff_pair i j).mp e).2
  · intro h x y pair
    obtain ⟨hx, hy⟩ := vertices_of_pair pair
    rcases eq_or_ne x y with rfl | ne
    · simp
    · exact h ⟨x, hx⟩ ⟨y, hy⟩ ((faceGraph_adj_iff_pair _ _).mpr ⟨ne, pair⟩)

theorem Feasible.exposed (h : Feasible F P u) (e : Exposed F x y) :
    |u x - u y| ≤ dist (P x) (P y) :=
  h (e.subface_mem (Finset.Subset.refl _))

theorem Feasible.of_eqOn (h : Feasible F P u) (pos : Set.EqOn Q P (vertices F))
    (old : Set.EqOn v u (vertices F)) : Feasible F Q v := by
  intro x y pair
  obtain ⟨hx, hy⟩ := vertices_of_pair pair
  rw [old hx, old hy, pos hx, pos hy]
  exact h pair

theorem Feasible.union (h : Feasible F P u) (g : Feasible G P u) :
    Feasible (F ∪ G) P u := by
  intro x y pair
  rw [simplices_union, Finset.mem_union] at pair
  exact pair.elim (fun p => h p) (fun p => g p)

theorem Feasible.of_lipschitz {L : Pt → ℝ} (lip : LipschitzWith 1 L)
    (values : Set.EqOn u (L ∘ P) (vertices F)) : Feasible F P u := by
  intro x y pair
  obtain ⟨hx, hy⟩ := vertices_of_pair pair
  rw [values hx, values hy, ← Real.dist_eq]
  simpa only [Function.comp_apply, NNReal.coe_one, one_mul] using lip.dist_le_mul (P x) (P y)

end IndexedFaces

def capGradient (X Y : Pt) (a b : ℝ) : Pt :=
  ((b - a) / ‖Y - X‖ ^ 2) • (Y - X)

def capLabel (X Y : Pt) (a b : ℝ) : Pt →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Pt a + (innerₗ Pt (capGradient X Y a b)).toAffineMap.comp
    (AffineMap.id ℝ Pt - AffineMap.const ℝ Pt X)

section Base

variable {X Y : Pt} {a b : ℝ}

theorem capLabel_inner (X Y : Pt) (a b : ℝ) (p : Pt) :
    capLabel X Y a b p = a + ⟪capGradient X Y a b, p - X⟫_ℝ := rfl

theorem capLabel_apply (X Y : Pt) (a b : ℝ) (p : Pt) :
    capLabel X Y a b p = a + (b - a) * (⟪p - X, Y - X⟫_ℝ / ‖Y - X‖ ^ 2) := by
  rw [capLabel_inner, capGradient, real_inner_smul_left, real_inner_comm,
    div_mul_eq_mul_div, mul_div_assoc]

theorem capLabel_sub (X Y : Pt) (a b : ℝ) (p q : Pt) :
    capLabel X Y a b p - capLabel X Y a b q = ⟪capGradient X Y a b, p - q⟫_ℝ := by
  rw [capLabel_inner, capLabel_inner, add_sub_add_left_eq_sub, ← inner_sub_right,
    sub_sub_sub_cancel_right]

theorem capLabel_hasGradientAt (X Y : Pt) (a b : ℝ) (p : Pt) :
    HasGradientAt (capLabel X Y a b) (capGradient X Y a b) p := by
  rw [hasGradientAt_iff_isLittleO]
  simp only [capLabel_sub, sub_self]
  exact Asymptotics.isLittleO_zero _ _

theorem norm_capGradient (X Y : Pt) (a b : ℝ) :
    ‖capGradient X Y a b‖ = |a - b| / dist X Y := by
  rw [capGradient, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖Y - X‖),
    abs_sub_comm b a, dist_comm X Y, dist_eq_norm, sq, div_mul_eq_div_div]
  exact div_mul_cancel_of_imp (fun h => by rw [h, div_zero])

theorem capGradient_le_one (base : |a - b| ≤ dist X Y) : ‖capGradient X Y a b‖ ≤ 1 := by
  rw [norm_capGradient]
  exact div_le_one_of_le₀ base dist_nonneg

theorem capLabel_lipschitz (base : |a - b| ≤ dist X Y) : LipschitzWith 1 (capLabel X Y a b) := by
  apply LipschitzWith.mk_one
  intro p q
  rw [Real.dist_eq, capLabel_sub, dist_eq_norm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (capGradient_le_one base))

@[simp] theorem capLabel_left (X Y : Pt) (a b : ℝ) : capLabel X Y a b X = a := by
  simp [capLabel_inner]

theorem capLabel_right (base : |a - b| ≤ dist X Y) : capLabel X Y a b Y = b := by
  rcases eq_or_ne X Y with rfl | ne
  · rw [capLabel_left]
    simpa only [dist_self, abs_nonpos_iff, sub_eq_zero] using base
  · rw [capLabel_apply, real_inner_self_eq_norm_sq, div_self (EdgeFrame.scale_pos ne).ne',
      mul_one, add_sub_cancel]

theorem StraightCap.capLabel_apex (C : StraightCap) (a b : ℝ) :
    capLabel C.X C.Y a b C.Z = (a + b) / 2 := by
  have nz := (EdgeFrame.scale_pos (ne_of_orient_ne_zero C.orient_neg.ne)).ne'
  have offset : C.Z - C.X = (1 / 2 : ℝ) • (C.Y - C.X) -
      (Real.tan C.φ / 2) • J (C.Y - C.X) := by
    unfold StraightCap.Z
    module
  rw [capLabel_apply, offset, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, ← det₂_eq_inner_J, det₂_self, mul_zero, sub_zero,
    mul_div_cancel_right₀ _ nz]
  ring

end Base

open IndexedFaces CapIndex

namespace CapFamily

variable {S : Finset κ} {m : κ → ℕ} {f : κ → ℕ → ι} {i : κ}

def labelPlane (m : κ → ℕ) (f : κ → ℕ → ι) (Q : ι → Pt) (u : ι → ℝ) (i : κ) : Pt →ᵃ[ℝ] ℝ :=
  capLabel (Q (f i 0)) (Q (f i (2 * m i))) (u (f i 0)) (u (f i (2 * m i)))

theorem feasible_cap (c : CapFamily F S m f) (hu : Feasible F Q u) (hi : i ∈ S)
    (slots : ∀ s ≤ 2 * m i, v (f i s) = labelPlane m f Q u i (Q (f i s))) :
    Feasible (relabel (faces (m i)) (f i)) Q v := by
  apply Feasible.of_lipschitz (L := labelPlane m f Q u i)
    (capLabel_lipschitz (hu.exposed (c.exposed i hi)))
  rw [vertices_relabel, (faces_stage (c.pos i hi)).slots]
  intro x hx
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
  exact slots s (Finset.mem_Icc.mp hs).2

theorem extend_feasible (c : CapFamily F S m f) (keep : Set.EqOn Q P (vertices F))
    (hu : Feasible F P u) :
    ∃ v, Set.EqOn v u (vertices F) ∧ Feasible (capped F S m f) Q v ∧
      ∀ i ∈ S, ∀ s ≤ 2 * m i, v (f i s) = labelPlane m f Q u i (Q (f i s)) := by
  have atQ := hu.of_eqOn keep (Set.eqOn_refl u _)
  let g := fun i (_ : i ∈ S) s => labelPlane m f Q u i (Q (f i s))
  have ends (i : κ) (hi : i ∈ S) :
      g i hi 0 = u (f i 0) ∧ g i hi (2 * m i) = u (f i (2 * m i)) :=
    ⟨capLabel_left _ _ _ _, capLabel_right (atQ.exposed (c.exposed i hi))⟩
  obtain ⟨v, old, slots⟩ := c.extend_slots u g ends
  refine ⟨v, old, (hu.of_eqOn keep old).union ?_, slots⟩
  intro x y pair
  obtain ⟨t, ht, sub⟩ := mem_simplices.mp pair
  obtain ⟨i, hi, ht⟩ := Finset.mem_biUnion.mp ht
  exact c.feasible_cap atQ hi (slots i hi) (mem_simplices.mpr ⟨t, ht, sub⟩)

theorem Positioned.extend_feasible {b : ℕ} {D : CapBoundary b} {h : ℝ}
    {m : ℤ → ℕ} {φ : ℤ → ℝ} {ha : D.Admissible h m φ} {f : ℤ → ℕ → ι}
    (place : Positioned ha f Q) (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
    (keep : Set.EqOn Q P (vertices F)) (hu : Feasible F P u) :
    let s := cappedState F b m f Q
    ∃ v, Set.EqOn v u (vertices F) ∧ Feasible s.faces s.P v ∧
      ∀ i ∈ Finset.Ico (0 : ℤ) b, v (f i (m i)) = (u (f i 0) + u (f i (2 * m i))) / 2 := by
  intro s
  obtain ⟨v, old, hv, slots⟩ := c.extend_feasible keep hu
  refine ⟨v, old, hv, fun i hi => ?_⟩
  let C := ha.straightCap i (Q (f i 0)) (Q (f i (2 * m i))) (place.base_vector i hi)
  have le : m i ≤ 2 * m i := by omega
  have apex : Q (f i (m i)) = C.Z := (place.path i hi _ le).trans C.path_endpoints.2.1
  rw [slots i hi _ le, apex]
  exact C.capLabel_apex _ _

end CapFamily
end DelaunayDirect.DelaunayCompletion
