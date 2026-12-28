module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryNormalization
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryCell
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Geometry.Euclidean.Circumcenter
import DelaunayDirect.UpperDirect.TerminalCyclicAngles
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.DevelopedTriangle

open Real Set EuclideanGeometry TerminalRefinement SegmentNormalization

variable (t : Affine.Triangle ℝ ℂ)

def argument (i : Fin 3) : ℝ := (t.points i - t.circumcenter).arg

theorem circleMap_argument (i : Fin 3) :
    circleMap t.circumcenter t.circumradius (argument t i) = t.points i := by
  rw [← sub_left_inj (a := t.circumcenter), circleMap_sub_center,
    ← t.dist_circumcenter_eq_circumradius i, dist_eq_norm, argument, circleMap_zero_norm_arg]

theorem argument_injective : Function.Injective (argument t) := by
  intro i j h
  apply t.independent.injective
  rw [← circleMap_argument t i, ← circleMap_argument t j, h]

def perm : Equiv.Perm (Fin 3) := Tuple.sort (argument t)

def angles : Fin 3 → ℝ := argument t ∘ perm t

theorem ordered : Ordered (angles t) := by
  refine ⟨(Tuple.monotone_sort _).strictMono_of_injective
    ((argument_injective t).comp (perm t).injective), ?_⟩
  have hlo : -π < angles t 0 := Complex.neg_pi_lt_arg _
  have hhi : angles t (Fin.last 2) ≤ π := Complex.arg_le_pi _
  linarith only [hlo, hhi]

theorem circleMap_angles (r : Fin 3) :
    circleMap t.circumcenter t.circumradius (angles t r) = t.points (perm t r) :=
  circleMap_argument t _

theorem circleMap_angles_symm (i : Fin 3) :
    circleMap t.circumcenter t.circumradius (angles t ((perm t).symm i)) = t.points i := by
  rw [circleMap_angles, Equiv.apply_symm_apply]

variable {i j k : Fin 3}

def side (i j : Fin 3) : Fin 3 :=
  let a := (perm t).symm i
  let b := (perm t).symm j
  if a + 1 = b then a else b

private theorem step_iff {a b : Fin 3} (hab : a ≠ b) (r : Fin 3) :
    s(a, b) = s(r, r + 1) ↔ r = if a + 1 = b then a else b := by
  simp only [Sym2.eq_iff]
  decide +revert

private theorem step_ne : ∀ r : Fin 3, r ≠ r + 1 := by decide

theorem side_indices (hij : i ≠ j) :
    s((perm t).symm i, (perm t).symm j) = s(side t i j, side t i j + 1) :=
  (step_iff ((perm t).symm.injective.ne hij) _).mpr rfl

theorem side_iff (hij : i ≠ j) (r : Fin 3) :
    s(perm t r, perm t (r + 1)) = s(i, j) ↔ r = side t i j := by
  rw [eq_comm, ← (Sym2.map.injective (perm t).symm.injective).eq_iff,
    Sym2.map_mk, Sym2.map_mk, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact step_iff ((perm t).symm.injective.ne hij) _

theorem side_points_iff (hij : i ≠ j) (r : Fin 3) :
    s(t.points (perm t r), t.points (perm t (r + 1))) = s(t.points i, t.points j) ↔
      r = side t i j := by
  rw [← Sym2.map_mk t.points, ← Sym2.map_mk t.points,
    (Sym2.map.injective t.independent.injective).eq_iff, side_iff t hij]

theorem oppositeAngle_side (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    oppositeAngle (angles t) (side t i j) = ∠ (t.points i) (t.points k) (t.points j) := by
  rw [← (ordered t).angle_eq_oppositeAngle_of_pair t.circumcenter t.circumradius_pos
    (side_indices t hij) ((perm t).symm.injective.ne hki) ((perm t).symm.injective.ne hkj),
    circleMap_angles_symm, circleMap_angles_symm, circleMap_angles_symm]

theorem sideBounds_iff (h : Fin 3 → ℝ) :
    SideBounds t.circumradius (angles t) (h ∘ perm t) ↔
      ∀ i j : Fin 3, i ≠ j → |h j - h i| ≤ dist (t.points i) (t.points j) := by
  constructor
  · intro hh i j hij
    simpa only [circleMap_angles_symm, Function.comp_apply, Equiv.apply_symm_apply] using
      (ordered t).side_bound_of_pair t.circumcenter t.circumradius_pos hh (side_indices t hij)
  · intro hh
    apply ((ordered t).sideBounds_iff t.circumcenter t.circumradius_pos _).mpr
    intro r
    rw [circleMap_angles, circleMap_angles]
    exact hh _ _ ((perm t).injective.ne (step_ne r))

variable {S T A B : ℂ} {u : ℝ}

theorem normalized_vertex (S T : ℂ) (r : Fin 3) :
    circleMap (toUnit S T t.circumcenter) (t.circumradius / dist S T)
      (lifts S T (angles t) r) = toUnit S T (t.points (perm t r)) := by
  rw [lifts, ← toUnit_circleMap, circleMap_angles]

theorem normalized_oppositeAngle_side (S T : ℂ) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    oppositeAngle (lifts S T (angles t)) (side t i j) =
      ∠ (t.points i) (t.points k) (t.points j) := by
  rw [oppositeAngle_lifts, oppositeAngle_side t hij hki hkj]

def labels (S T : ℂ) (h : Fin 3 → ℝ) (r : Fin 3) : ℝ := h (perm t r) / dist S T

theorem normalized_sideBounds_iff (hST : S ≠ T) (h : Fin 3 → ℝ) :
    SideBounds (t.circumradius / dist S T) (lifts S T (angles t)) (labels t S T h) ↔
      ∀ i j : Fin 3, i ≠ j → |h j - h i| ≤ dist (t.points i) (t.points j) :=
  (sideBounds_lifts_iff hST _ _ (h ∘ perm t)).trans (sideBounds_iff t h)

theorem ne_of_crossing (p : TransverseCrossing S T A B u)
    (hp : s(t.points i, t.points j) = s(A, B)) : i ≠ j := by
  intro hij
  have h : A ≠ B := fun he => p.heights_ne (by rw [he])
  rw [hij] at hp
  rcases Sym2.eq_iff.mp hp with ⟨ha, hb⟩ | ⟨hb, ha⟩ <;> exact h (ha.symm.trans hb)

theorem separator_isSide_iff (p : TransverseCrossing S T A B u)
    (hp : s(t.points i, t.points j) = s(A, B)) (r : Fin 3) :
    p.separator.IsSide (toUnit S T t.circumcenter) (t.circumradius / dist S T)
      (lifts S T (angles t)) r ↔ r = side t i j := by
  rw [p.separator_isSide_iff, circleMap_angles, circleMap_angles, ← hp,
    side_points_iff t (ne_of_crossing t p hp)]

inductive Incidence (t : Affine.Triangle ℝ ℂ) (S T tip : ℂ) : Option Separator → Type where
  | terminal (i : Fin 3) (hi : t.points i = tip) : Incidence t S T tip none
  | crossed {A B : ℂ} {u : ℝ} (p : TransverseCrossing S T A B u) (i j : Fin 3)
      (hp : s(t.points i, t.points j) = s(A, B)) : Incidence t S T tip (some p.separator)

namespace Incidence

variable {t : Affine.Triangle ℝ ℂ} {tip : ℂ} {d : Option Separator}

def index : {d : Option Separator} → Incidence t S T tip d → Fin 3
  | _, .terminal i _ => (perm t).symm i
  | _, .crossed _ i j _ => side t i j

theorem normalized (e : Incidence t S T tip d) :
    d.elim (circleMap (toUnit S T t.circumcenter) (t.circumradius / dist S T)
      (lifts S T (angles t) e.index) = toUnit S T tip)
      (fun f => f.IsSide (toUnit S T t.circumcenter) (t.circumradius / dist S T)
        (lifts S T (angles t)) e.index) := by
  cases e with
  | terminal i hi =>
    rw [Option.elim_none, normalized_vertex, index, Equiv.apply_symm_apply, hi]
  | crossed p i j hp => exact (separator_isSide_iff t p hp _).mpr rfl

variable (e : Incidence t S T tip d)

theorem original_terminal (hd : d = none) (hi : t.points i = tip) :
    perm t e.index = i := by
  subst d
  cases e with
  | terminal j hj =>
    rw [index, Equiv.apply_symm_apply]
    exact t.independent.injective (hj.trans hi.symm)

variable (p : TransverseCrossing S T A B u) (hd : d = some p.separator)
  (hp : s(t.points i, t.points j) = s(A, B))
include hd hp

theorem index_of_crossing : e.index = side t i j := by
  subst d
  exact (separator_isSide_iff t p hp _).mp e.normalized

theorem original_pair : s(perm t e.index, perm t (e.index + 1)) = s(i, j) :=
  (side_iff t (ne_of_crossing t p hp) _).mpr (e.index_of_crossing p hd hp)

theorem oppositeAngle_of_crossing (hki : k ≠ i) (hkj : k ≠ j) :
    oppositeAngle (lifts S T (angles t)) e.index = ∠ (t.points i) (t.points k) (t.points j) := by
  rw [e.index_of_crossing p hd hp,
    normalized_oppositeAngle_side t S T (ne_of_crossing t p hp) hki hkj]

end Incidence

variable {a b : Option Separator} (hST : S ≠ T) (entry : Incidence t S T S a)
  (exit : Incidence t S T T b) (hlt : a.elim 0 Separator.u < b.elim 1 Separator.u)

def cell : AuxiliaryCell a b where
  n := 2
  size := le_rfl
  center := toUnit S T t.circumcenter
  radius := t.circumradius / dist S T
  radius_pos := radius_pos hST t.circumradius_pos
  θ := lifts S T (angles t)
  ordered := ordered_lifts S T (ordered t)
  entry := entry.index
  exit := exit.index
  entryAt := by simpa only [toUnit_source] using entry.normalized
  exitAt := by simpa only [toUnit_target hST] using exit.normalized
  lt := hlt

theorem cell_vertex (r : Fin 3) :
    (cell t hST entry exit hlt).vertex r = toUnit S T (t.points (perm t r)) :=
  normalized_vertex t S T r

end DelaunayDirect.SaturatedPrice.DevelopedTriangle
