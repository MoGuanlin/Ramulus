module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.GraphCap
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Set

structure Faces (X : Type) where
  leg : X → X → ℝ → Prop
  nonneg : ∀ ⦃x y D⦄, leg x y D → 0 ≤ D

namespace Faces

variable {X Y : Type} {A : Faces X} {B : Faces Y} {x y : X} {D : ℝ}

inductive Route (A : Faces X) (wall : X → X → Prop) : X → X → ℝ → Prop
  | refl (x : X) : Route A wall x x 0
  | single {x y : X} {D : ℝ} (h : A.leg x y D) (clear : ¬ wall x y) : Route A wall x y D
  | symm {x y : X} {D : ℝ} : Route A wall x y D → Route A wall y x D
  | join {x y z : X} {D E : ℝ} : Route A wall x y D → Route A wall y z E →
      ¬ wall y y → Route A wall x z (D + E)

theorem Route.map {W : X → X → Prop} {U : Y → Y → Prop} (r : A.Route W x y D)
    (f : X → Y) (leg : ∀ ⦃a b d⦄, A.leg a b d → B.leg (f a) (f b) d)
    (wall : ∀ ⦃a b⦄, U (f a) (f b) → W a b) : B.Route U (f x) (f y) D := by
  induction r with
  | refl => exact .refl _
  | single h hc => exact .single (leg h) (fun hw => hc (wall hw))
  | symm _ ih => exact ih.symm
  | join _ _ hc ih ik => exact ih.join ik (fun hw => hc (wall hw))

abbrev Travel (A : Faces X) := A.Route (fun _ _ => False)

theorem Route.travel {W : X → X → Prop} (r : A.Route W x y D) : A.Travel x y D :=
  r.map id (fun _ _ _ h => h) (fun _ _ h => False.elim h)

theorem travel_single (h : A.leg x y D) : A.Travel x y D := .single h id

theorem travel_nonneg (r : A.Travel x y D) : 0 ≤ D := by
  induction r with
  | refl => exact le_rfl
  | single h _ => exact A.nonneg h
  | symm _ ih => exact ih
  | join _ _ _ ih ik => exact add_nonneg ih ik

theorem contract (r : A.Travel x y D) (f : X → Y)
    (leg : ∀ ⦃a b d⦄, A.leg a b d → ∃ e, B.leg (f a) (f b) e ∧ e ≤ d) :
    ∃ E, B.Travel (f x) (f y) E ∧ E ≤ D := by
  induction r with
  | refl => exact ⟨0, .refl _, le_rfl⟩
  | single h _ =>
    obtain ⟨e, he, hle⟩ := leg h
    exact ⟨e, travel_single he, hle⟩
  | symm _ ih =>
    obtain ⟨e, he, hle⟩ := ih
    exact ⟨e, he.symm, hle⟩
  | join _ _ _ ih ik =>
    obtain ⟨e, he, hle⟩ := ih
    obtain ⟨d, hd, hld⟩ := ik
    exact ⟨_, he.join hd id, add_le_add hle hld⟩

def d_I (A : Faces X) (x y : X) : ℝ := sInf {d | A.Travel x y d}

theorem d_I_le (r : A.Travel x y D) : A.d_I x y ≤ D :=
  csInf_le ⟨0, fun _ h => travel_nonneg h⟩ r

theorem d_I_of_retraction (i : X → Y) (p : Y → X) (left : Function.LeftInverse p i)
    (incl : ∀ ⦃a b d⦄, A.leg a b d → B.leg (i a) (i b) d)
    (proj : ∀ ⦃a b d⦄, B.leg a b d → ∃ e, A.leg (p a) (p b) e ∧ e ≤ d)
    (x y : X) : B.d_I (i x) (i y) = A.d_I x y := by
  let s := {d | A.Travel x y d}
  let t := {d | B.Travel (i x) (i y) d}
  have sub : s ⊆ t := fun _ h => Route.map h i incl (fun _ _ h => h)
  have low : BddBelow (id '' t) := by
    rw [image_id]
    exact ⟨0, fun _ h => travel_nonneg h⟩
  have smaller (d) (h : d ∈ t) : ∃ e ∈ s, e ≤ d := by
    simpa only [s, mem_ofPred_eq, left x, left y] using contract h p proj
  simpa only [image_id, s, t, d_I] using
    (MonotoneOn.csInf_eq_of_subset_of_forall_exists_le low
      (monotone_id.monotoneOn t) sub smaller).symm

end Faces

namespace FanCap

variable {b : ℕ} {X V : Type} (F : FanCap b)

abbrev WithMarks (X : Type) := X ⊕ (Fin (F.J - 1) × Ioc (0 : ℝ) 1)

def vertexMark (v : V → X) : F.WithFan V → F.WithMarks X
  | .inl x => .inl (v x)
  | .inr i => .inr (i, ⟨1, zero_lt_one, le_rfl⟩)

variable (base : unitInterval → X)

def spokeMark (i : ℕ) (z : unitInterval) : F.WithMarks X :=
  if h : i < F.J - 1 ∧ 0 < (z : ℝ) then
    .inr (⟨i, h.1⟩, ⟨z, h.2, z.property.2⟩)
  else .inl (base z)

inductive Leg (A : Faces X) : F.WithMarks X → F.WithMarks X → ℝ → Prop
  | old {x y d} (h : A.leg x y d) : Leg A (.inl x) (.inl y) d
  | fan (i j : ℕ) (hij : j = i ∨ j = i + 1) (hj : j + 1 ≤ F.J)
      (z w : unitInterval) :
      Leg A (F.spokeMark base i z) (F.spokeMark base j w)
        (dist ((z : ℝ) • F.point (i + 1)) ((w : ℝ) • F.point (j + 1)))

def attachFaces (A : Faces X) : Faces (F.WithMarks X) where
  leg := F.Leg base A
  nonneg := by
    intro x y d h
    cases h with
    | old h => exact A.nonneg h
    | fan => exact dist_nonneg

def radial (p : Point) : unitInterval := projIcc 0 1 zero_le_one (dist p 0 / F.L)

theorem radial_base (z : unitInterval) : F.radial ((z : ℝ) • F.point F.J) = z := by
  have hn : ‖F.point F.J‖ = F.L := by simpa using F.dist_base
  rw [radial, dist_zero_right, norm_smul, hn, Real.norm_eq_abs, abs_of_nonneg z.property.1,
    mul_div_cancel_right₀ _ F.L_pos.ne', projIcc_val]

theorem radial_le (p q : Point) :
    dist (F.radial p : ℝ) (F.radial q : ℝ) * F.L ≤ dist p q := by
  have h := (LipschitzWith.projIcc (show (0 : ℝ) ≤ 1 from zero_le_one)).dist_le_mul
    (dist p 0 / F.L) (dist q 0 / F.L)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_div, abs_div, abs_of_pos F.L_pos] at h
  exact ((le_div_iff₀ F.L_pos).mp h).trans (abs_dist_sub_le p q 0)

def retract : F.WithMarks X → X
  | .inl x => x
  | .inr (i, z) => base (F.radial ((z : ℝ) • F.point (i.val + 1)))

theorem retract_spoke {i : ℕ} (hi : i + 1 ≤ F.J) (z : unitInterval) :
    F.retract base (F.spokeMark base i z) = base (F.radial ((z : ℝ) • F.point (i + 1))) := by
  by_cases hj : i + 1 = F.J
  · simp [spokeMark, show ¬ i < F.J - 1 by omega, retract, hj, radial_base]
  rcases z.property.1.eq_or_lt with hz | hz
  · have h0 : z = 0 := Subtype.ext hz.symm
    subst z
    simp [spokeMark, retract, radial, projIcc_left]
  · simp [spokeMark, show i < F.J - 1 by omega, hz, retract]

theorem d_I_inl (A : Faces X)
    (along : ∀ z w : unitInterval, A.leg (base z) (base w) (dist (z : ℝ) w * F.L))
    (x y : X) : (F.attachFaces base A).d_I (.inl x) (.inl y) = A.d_I x y := by
  refine Faces.d_I_of_retraction Sum.inl (F.retract base) (fun _ => rfl)
    (fun _ _ _ h => Leg.old h) ?_ x y
  intro a c d h
  cases h with
  | old h => exact ⟨_, h, le_rfl⟩
  | fan i j hij hj z w =>
    rw [F.retract_spoke base (by omega : i + 1 ≤ F.J), F.retract_spoke base hj]
    exact ⟨_, along _ _, F.radial_le _ _⟩

def wall (retained : X → X → Prop) : F.WithMarks X → F.WithMarks X → Prop
  | .inl x, .inl y => retained x y
  | .inl x, .inr (i, z) | .inr (i, z), .inl x =>
      (x = base 0 ∧ i.val = 0) ∨ (x = base 1 ∧ i.val + 2 = F.J ∧ z.val = 1)
  | .inr (i, z), .inr (j, w) =>
      (i.val = 0 ∧ j.val = 0) ∨
      (z.val = 1 ∧ w.val = 1 ∧ (i = j ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val))

end FanCap

namespace Core

variable {b n : ℕ} (C : Core b n)

abbrev Mark (n : ℕ) := Vertex n ⊕ (Fin (n + 1) × Ioo (0 : ℝ) 1)

def mark (j : Fin (n + 1)) (z : unitInterval) : Mark n :=
  if h : (z : ℝ) = 0 then .inl (C.endpoint j false)
  else if k : (z : ℝ) = 1 then .inl (C.endpoint j true)
  else .inr (j, ⟨z, z.property.1.lt_of_ne (Ne.symm h), z.property.2.lt_of_ne k⟩)

@[simp] theorem mark_zero (j : Fin (n + 1)) : C.mark j 0 = .inl (C.endpoint j false) := by
  simp [mark]

@[simp] theorem mark_one (j : Fin (n + 1)) : C.mark j 1 = .inl (C.endpoint j true) := by
  simp [mark]

def fromHeld (i : Fin n) (z : unitInterval) : ℝ :=
  if C.move i then z.val else 1 - z.val

def transit (i : Fin n) (z w : unitInterval) : ℝ :=
  dist (C.fromHeld i z • (C.face i).old) (C.fromHeld i w • (C.face i).fresh)

inductive Leg : Mark n → Mark n → ℝ → Prop
  | along (j : Fin (n + 1)) (z w : unitInterval) :
      Leg (C.mark j z) (C.mark j w) (dist (z : ℝ) w * C.L j)
  | across (i : Fin n) (z w : unitInterval) :
      Leg (C.mark i.castSucc z) (C.mark i.succ w) (C.transit i z w)

def faces : Faces (Mark n) where
  leg := C.Leg
  nonneg := by
    intro x y d h
    cases h with
    | along j => exact mul_nonneg dist_nonneg ((R_pos b).le.trans (C.hL j).1)
    | across => exact dist_nonneg

theorem travel_along (j : Fin (n + 1)) (z w : unitInterval) :
    C.faces.Travel (C.mark j z) (C.mark j w) (dist (z : ℝ) w * C.L j) :=
  Faces.travel_single (Leg.along j z w)

theorem travel_across (i : Fin n) (z w : unitInterval) :
    C.faces.Travel (C.mark i.castSucc z) (C.mark i.succ w) (C.transit i z w) :=
  Faces.travel_single (Leg.across i z w)

theorem travel_active (j : Fin (n + 1)) :
    C.faces.Travel (.inl (C.endpoint j false)) (.inl (C.endpoint j true)) (C.L j) := by
  simpa [Real.dist_eq] using C.travel_along j 0 1

theorem travel_unit (i : Fin n) :
    C.faces.Travel (.inl (C.moving i)) (.inl (.inr i)) 1 := by
  rw [← C.endpoint_move i, moving]
  cases h : C.move i
  · simpa [transit, fromHeld, h, (C.face i).exposed_edge.1] using C.travel_across i 0 0
  · simpa [transit, fromHeld, h, (C.face i).exposed_edge.1] using C.travel_across i 1 1

def d_I (x y : Vertex n) : ℝ := C.faces.d_I (.inl x) (.inl y)

theorem exists_travel (x y : Vertex n) : ∃ D, C.faces.Travel (.inl x) (.inl y) D := by
  have reach (j : Fin (n + 1)) (a : Bool) :
      ∃ D, C.faces.Travel (.inl (.inl false)) (.inl (C.endpoint j a)) D := by
    induction j using Fin.induction with
    | zero =>
      cases a
      · exact ⟨0, .refl _⟩
      · exact ⟨_, C.travel_active 0⟩
    | succ i ih =>
      rw [endpoint_succ]
      split
      · subst a
        obtain ⟨_, h⟩ := ih
        exact ⟨_, h.join (C.travel_unit i) id⟩
      · exact ih
  have all (v : Vertex n) : ∃ D, C.faces.Travel (.inl (.inl false)) (.inl v) D := by
    cases v with
    | inl a => exact reach 0 a
    | inr i => simpa using reach i.succ (C.move i)
  obtain ⟨_, hx⟩ := all x
  obtain ⟨_, hy⟩ := all y
  exact ⟨_, hx.symm.join hy id⟩

def retainedWall : Mark n → Mark n → Prop
  | .inl x, .inl y => x = y ∨ ∃ i, s(x, y) = C.unitEdge i
  | _, _ => False

def wall (x y : Mark n) : Prop :=
  C.retainedWall x y ∨ ∃ j, (j = 0 ∨ j = Fin.last n) ∧
    ∃ z w, x = C.mark j z ∧ y = C.mark j w

def InteriorLift (x y : Vertex n) (D : ℝ) : Prop :=
  x ≠ y ∧ C.d_I x y = D ∧ C.faces.Route C.wall (.inl x) (.inl y) D

variable (P : Core b (n + 1))

def initialFaces := P.initialCap.attachFaces (P.mark 0) P.faces

def finalMark (z : unitInterval) : P.initialCap.WithMarks (Mark (n + 1)) :=
  .inl (P.mark (Fin.last _) z)

abbrev CappedMark := P.finalCap.WithMarks (P.initialCap.WithMarks (Mark (n + 1)))

def cappedFaces : Faces P.CappedMark := P.finalCap.attachFaces P.finalMark P.initialFaces

def cappedMark : P.CappedVertex → P.CappedMark :=
  P.finalCap.vertexMark (P.initialCap.vertexMark Sum.inl)

def cappedWall : P.CappedMark → P.CappedMark → Prop :=
  P.finalCap.wall P.finalMark (P.initialCap.wall (P.mark 0) P.retainedWall)

theorem capped_d_I_marks (x y : Mark (n + 1)) :
    P.cappedFaces.d_I (.inl (.inl x)) (.inl (.inl y)) = P.faces.d_I x y := by
  have ha := P.initialCap.d_I_inl (P.mark 0) P.faces (fun z w => Leg.along 0 z w)
  have hf := P.finalCap.d_I_inl P.finalMark P.initialFaces
    (fun z w => FanCap.Leg.old (Leg.along (Fin.last _) z w))
  exact (hf (.inl x) (.inl y)).trans (ha x y)

def cappedDistance (x y : P.CappedVertex) : ℝ :=
  P.cappedFaces.d_I (P.cappedMark x) (P.cappedMark y)

theorem capped_d_I (x y : Vertex (n + 1)) :
    P.cappedDistance (P.oldVertex x) (P.oldVertex y) = P.d_I x y :=
  P.capped_d_I_marks (.inl x) (.inl y)

def CappedInteriorLift (x y : P.CappedVertex) (D : ℝ) : Prop :=
  x ≠ y ∧ P.cappedDistance x y = D ∧
    P.cappedFaces.Route P.cappedWall (P.cappedMark x) (P.cappedMark y) D

theorem capped_interiorLift {x y : Vertex (n + 1)} {D : ℝ} (h : P.InteriorLift x y D) :
    P.CappedInteriorLift (P.oldVertex x) (P.oldVertex y) D := by
  refine ⟨P.oldVertex_injective.ne h.1, (P.capped_d_I x y).trans h.2.1, ?_⟩
  exact h.2.2.map (B := P.cappedFaces) (U := P.cappedWall) (fun a => .inl (.inl a))
    (fun _ _ _ e => FanCap.Leg.old (FanCap.Leg.old e)) (fun _ _ hw => Or.inl hw)

def CappedScoreBound (b : ℕ) (V : ℝ) : Prop :=
  ∀ {n : ℕ} (P : Core b (n + 1)), Fintype.card P.CappedVertex ≤ vertexLimit b →
    ∀ (x y : P.CappedVertex) (D : ℝ), P.CappedInteriorLift x y D →
      R b / 100 ≤ D → P.cappedGraph.d_G x y / D ≤ V

theorem long_chord {V D : ℝ} (scores : CappedScoreBound b V) {x y : Vertex (n + 1)}
    (h : P.InteriorLift x y D) (hD : R b / 100 ≤ D) : P.d_G x y ≤ V * D := by
  have hd := (div_pos (R_pos b) (by norm_num : (0 : ℝ) < 100)).trans_le hD
  have hs := scores P P.card_cappedVertex_lt.le _ _ D (P.capped_interiorLift h) hD
  rw [P.capped_d_G, div_le_iff₀ hd] at hs
  exact hs

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
