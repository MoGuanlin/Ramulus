module

public import DelaunayDirect.WeakPrice.UnitPolygon.Core.PolygonDevelopment

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Polygon

open scoped unitInterval

variable {ι : Type*} [DecidableEq ι] {P : Polygon ι} {X : P.vertices → Point}
  {x y : P.vertices → ℝ} {n : ℕ}

def developedLength (X : P.vertices → Point) (q : Fin (n + 1) → P.vertices → ℝ) : ℝ :=
  ∑ i : Fin n, dist (P.develop X (q i.castSucc)) (P.develop X (q i.succ))

theorem continuous_developedLength (X : P.vertices → Point) :
    Continuous (developedLength (n := n) X) :=
  continuous_finsetSum _ fun i _ =>
    ((P.develop X).continuous.comp (continuous_apply i.castSucc)).dist
      ((P.develop X).continuous.comp (continuous_apply i.succ))

theorem developedLength_nonneg (X : P.vertices → Point) (q : Fin (n + 1) → P.vertices → ℝ) :
    0 ≤ developedLength X q :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

@[simp] theorem developedLength_const (X : P.vertices → Point) (x : P.vertices → ℝ) :
    developedLength X (fun _ : Fin (n + 1) => x) = 0 := by
  simp [developedLength]

@[simp] theorem developedLength_zero (X : P.vertices → Point) (q : Fin 1 → P.vertices → ℝ) :
    developedLength X q = 0 :=
  Fin.sum_univ_zero _

@[simp] theorem developedLength_one (X : P.vertices → Point) (q : Fin 2 → P.vertices → ℝ) :
    developedLength X q = dist (P.develop X (q 0)) (P.develop X (q 1)) := by
  rw [developedLength, Fin.sum_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one]

theorem developedLength_succ (X : P.vertices → Point) (q : Fin (n + 2) → P.vertices → ℝ) :
    developedLength X q = dist (P.develop X (q 0)) (P.develop X (q (Fin.succ 0))) +
      developedLength X (Fin.tail q) := by
  simp only [developedLength, Fin.sum_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ, Fin.tail]

theorem dist_develop_le_developedLength (X : P.vertices → Point)
    (q : Fin (n + 1) → P.vertices → ℝ) :
    dist (P.develop X (q 0)) (P.develop X (q (Fin.last n))) ≤ developedLength X q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [developedLength_succ]
    exact (dist_triangle _ _ _).trans (add_le_add le_rfl (ih (Fin.tail q)))

variable {u v : P.faces} {p : P.dual.Walk u v} {q : Fin (p.darts.length + 2) → P.vertices → ℝ}
  {z : Fin p.darts.length → P.vertices → ℝ}

theorem Facewise.developedLength_eq_zero_iff (hq : Facewise p q) (hX : P.Nondegenerate X) :
    developedLength X q = 0 ↔ ∀ i, q i = q 0 := by
  rw [developedLength, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => dist_nonneg]
  constructor
  · intro h i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      exact ((hq.develop_dist_eq_zero_iff hX i).mp (h i (Finset.mem_univ i))).symm.trans ih
  · intro h i _
    exact (hq.develop_dist_eq_zero_iff hX i).mpr ((h _).trans (h _).symm)

def walkMinLength (X : P.vertices → Point) (p : P.dual.Walk u v) (x y : P.vertices → ℝ) : ℝ :=
  sInf ((fun z => developedLength X (withEndpoints x z y)) '' hingeChoices p)

theorem isLeast_walkMinLength (X : P.vertices → Point) (p : P.dual.Walk u v)
    (x y : P.vertices → ℝ) :
    IsLeast ((fun z => developedLength X (withEndpoints x z y)) '' hingeChoices p)
      (walkMinLength X p x y) :=
  ((isCompact_hingeChoices p).image
    ((continuous_developedLength X).comp (continuous_withEndpoints x y))).isLeast_sInf
      ((hingeChoices_nonempty p).image _)

theorem walkMinLength_le_of_mem_hingeChoices (X : P.vertices → Point) (x y : P.vertices → ℝ)
    (hz : z ∈ hingeChoices p) :
    walkMinLength X p x y ≤ developedLength X (withEndpoints x z y) :=
  (isLeast_walkMinLength X p x y).2 ⟨z, hz, rfl⟩

theorem exists_minimizing_hingeChoices (X : P.vertices → Point) (p : P.dual.Walk u v)
    (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex v.val) :
    ∃ z ∈ hingeChoices p, Facewise p (withEndpoints x z y) ∧
      developedLength X (withEndpoints x z y) = walkMinLength X p x y ∧
      IsMinOn (fun w => developedLength X (withEndpoints x w y)) (hingeChoices p) z := by
  obtain ⟨z, hz, he⟩ := (isLeast_walkMinLength X p x y).1
  exact ⟨z, hz, facewise_withEndpoints hx hz hy, he, isMinOn_iff.mpr fun _ hw =>
    he.le.trans (walkMinLength_le_of_mem_hingeChoices X x y hw)⟩

theorem dist_develop_le_walkMinLength (X : P.vertices → Point) (p : P.dual.Walk u v)
    (x y : P.vertices → ℝ) :
    dist (P.develop X x) (P.develop X y) ≤ walkMinLength X p x y := by
  obtain ⟨z, _, he⟩ := (isLeast_walkMinLength X p x y).1
  simpa only [withEndpoints_zero, withEndpoints_last] using
    (dist_develop_le_developedLength X (withEndpoints x z y)).trans_eq he

theorem walkMinLength_nonneg (X : P.vertices → Point) (p : P.dual.Walk u v)
    (x y : P.vertices → ℝ) : 0 ≤ walkMinLength X p x y :=
  dist_nonneg.trans (dist_develop_le_walkMinLength X p x y)

theorem walkMinLength_pos_of_ne (hX : P.Nondegenerate X) (p : P.dual.Walk u v)
    (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex v.val) (hne : x ≠ y) :
    0 < walkMinLength X p x y := by
  obtain ⟨z, _, hq, he, _⟩ := exists_minimizing_hingeChoices X p hx hy
  refine (walkMinLength_nonneg X p x y).lt_of_ne fun h => hne ?_
  simpa only [withEndpoints_zero, withEndpoints_last] using
    ((hq.developedLength_eq_zero_iff hX).mp (he.trans h.symm) (Fin.last _)).symm

@[simp] theorem walkMinLength_nil (X : P.vertices → Point) (u : P.faces) (x y : P.vertices → ℝ) :
    walkMinLength X (.nil : P.dual.Walk u u) x y = dist (P.develop X x) (P.develop X y) := by
  obtain ⟨z, _, he⟩ := (isLeast_walkMinLength X (.nil : P.dual.Walk u u) x y).1
  exact he.symm.trans (developedLength_one X (withEndpoints x z y))

theorem withEndpoints_self {α : Type*} (a : Fin (n + 2) → α) :
    withEndpoints (a 0) (fun i : Fin n => a i.castSucc.succ) (a (Fin.last (n + 1))) = a := by
  change Fin.cons (a 0) (Fin.snoc (Fin.init (Fin.tail a)) (Fin.tail a (Fin.last n))) = a
  rw [Fin.snoc_init_self, Fin.cons_self_tail]

theorem Facewise.walkMinLength_le (hq : Facewise p q) (X : P.vertices → Point) :
    walkMinLength X p (q 0) (q (Fin.last (p.darts.length + 1))) ≤ developedLength X q := by
  have h := walkMinLength_le_of_mem_hingeChoices X (q 0) (q (Fin.last (p.darts.length + 1)))
    (facewise_iff.mp hq).2.1
  rwa [withEndpoints_self] at h

variable {γ : I → P.vertices → ℝ}

theorem walkMinLength_le_firstHitTimes (X : P.vertices → Point) (hp : p.IsPath)
    (hγ : Continuous γ) (hmem : ∀ t, γ t ∈ P.realization)
    (h₀ : γ 0 ∈ P.simplex u.val) (h₁ : γ 1 ∈ P.simplex v.val) :
    walkMinLength X p (γ 0) (γ 1) ≤ developedLength X (γ ∘ firstHitTimes p γ) := by
  simpa only [Function.comp_apply, firstHitTimes_zero, firstHitTimes_last] using
    (facewise_firstHitTimes hp hγ hmem h₀ h₁).walkMinLength_le X

theorem walkMinLength_self (X : P.vertices → Point) (hp : p.IsPath)
    (hu : x ∈ P.simplex u.val) (hv : x ∈ P.simplex v.val) :
    walkMinLength X p x x = 0 := by
  refine le_antisymm ?_ (walkMinLength_nonneg ..)
  simpa only [Function.comp_def, developedLength_const] using
    walkMinLength_le_firstHitTimes (γ := fun _ => x) X hp continuous_const
      (fun _ => face_subset_realization u hu) hu hv

theorem walkMinLength_eq_zero_iff (hX : P.Nondegenerate X) (hp : p.IsPath)
    (hx : x ∈ P.simplex u.val) (hy : y ∈ P.simplex v.val) :
    walkMinLength X p x y = 0 ↔ x = y := by
  refine ⟨fun h => of_not_not fun hne => (walkMinLength_pos_of_ne hX p hx hy hne).ne' h, ?_⟩
  rintro rfl
  exact walkMinLength_self X hp hx hy

end DelaunayDirect.WeakPrice.UnitPolygon.Polygon
