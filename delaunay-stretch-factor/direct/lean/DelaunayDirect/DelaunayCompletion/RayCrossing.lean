module

public import DelaunayDirect.DelaunayCompletion.BoundaryArea
public import DelaunayDirect.DelaunayCompletion.FoldSlopes
public import Mathlib.Basic.Sign.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open scoped InnerProductSpace

theorem det₂_eq_inner_J (d v : Pt) : det₂ d v = ⟪J d, v⟫_ℝ := by
  simp [inner_coordinates, det₂, J, x, y]
  ring

theorem det₂_swap (u v : Pt) : det₂ u v = -det₂ v u := by
  unfold det₂
  ring

@[simp] theorem det₂_self (u : Pt) : det₂ u u = 0 := by
  simp [det₂, mul_comm]

theorem exists_transverse_direction {S : Set Pt} (fin : S.Finite) (nz : ∀ v ∈ S, v ≠ 0) :
    ∃ d : Pt, d ≠ 0 ∧ ∀ v ∈ S, det₂ d v ≠ 0 := by
  obtain ⟨m, hm⟩ := (fin.image fun v => y v / x v).exists_notMem
  refine ⟨!₂[1, m], fun eq => ?_, fun v hv eq => ?_⟩
  · have := congrArg x eq
    simp [x] at this
  · change 1 * y v - m * x v = 0 at eq
    rw [one_mul, sub_eq_zero] at eq
    by_cases hx : x v = 0
    · have hy : y v = 0 := by rw [eq, hx, mul_zero]
      apply nz v hv
      ext i
      fin_cases i
      exacts [hx, hy]
    · exact hm ⟨v, hv, (div_eq_iff hx).mpr eq⟩

variable {p d A B q : Pt} {t u : ℝ}

theorem ne_point_on_line (ne : det₂ d (q - p) ≠ 0) (t : ℝ) : q ≠ t • d + p := by
  rintro rfl
  exact ne (by rw [add_sub_cancel_right, det₂_smul_right, det₂_self, mul_zero])

theorem orient_eq_zero_of_mem_segment (hq : q ∈ segment ℝ A B) : orient A B q = 0 := by
  rw [segment_eq_image_lineMap] at hq
  obtain ⟨s, _, rfl⟩ := hq
  rw [orient_eq_det₂, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    add_sub_cancel_right, det₂_smul_right, det₂_self, mul_zero]

theorem orient_along_hit (hit : t • d + p ∈ segment ℝ A B) (u : ℝ) :
    orient A B (u • d + p) = (t - u) * det₂ d (B - A) := by
  have eq := orient_along_sub A B p d u t
  rw [orient_eq_zero_of_mem_segment hit, sub_zero, det₂_swap, mul_neg, ← neg_mul, neg_sub] at eq
  exact eq

def RayHit (p d A B : Pt) : Prop := ∃ t : ℝ, 0 ≤ t ∧ t • d + p ∈ segment ℝ A B

theorem RayHit.symm (hit : RayHit p d A B) : RayHit p d B A := by
  unfold RayHit at *
  rwa [segment_symm]

open scoped Classical in
def rayCrossing (p d A B : Pt) : ℤ :=
  if RayHit p d A B then (SignType.sign (det₂ d (B - A)) : ℤ) else 0

theorem RayHit.crossing (hit : RayHit p d A B) :
    rayCrossing p d A B = (SignType.sign (det₂ d (B - A)) : ℤ) := by
  rw [rayCrossing, ite_eq_left hit]

theorem rayCrossing_of_miss (miss : ¬RayHit p d A B) : rayCrossing p d A B = 0 := by
  rw [rayCrossing, ite_eq_right miss]

theorem rayCrossing_of_parallel (par : det₂ d (B - A) = 0) : rayCrossing p d A B = 0 := by
  simp [rayCrossing, par]

theorem rayCrossing_reverse (p d A B : Pt) :
    rayCrossing p d A B = -rayCrossing p d B A := by
  by_cases hit : RayHit p d A B
  · have eq : det₂ d (B - A) = -det₂ d (A - B) := by
      rw [det₂_sub_right, det₂_sub_right, neg_sub]
    rw [hit.crossing, hit.symm.crossing, eq, Left.sign_neg, SignType.coe_neg]
  · rw [rayCrossing_of_miss hit, rayCrossing_of_miss (fun rev => hit rev.symm), neg_zero]

theorem rayCrossing_exit (ht : 0 ≤ t) (hit : t • d + p ∈ segment ℝ A B)
    (before : u < t) (left : 0 < orient A B (u • d + p)) : rayCrossing p d A B = 1 := by
  have h : RayHit p d A B := ⟨t, ht, hit⟩
  rw [orient_along_hit hit] at left
  rw [h.crossing, sign_pos (pos_of_mul_pos_right left (sub_nonneg.mpr before.le)), SignType.coe_one]

theorem rayCrossing_entry (ht : 0 ≤ t) (hit : t • d + p ∈ segment ℝ A B)
    (after : t < u) (left : 0 < orient A B (u • d + p)) : rayCrossing p d A B = -1 := by
  have h : RayHit p d A B := ⟨t, ht, hit⟩
  rw [orient_along_hit hit] at left
  rw [h.crossing, sign_neg (neg_of_mul_pos_right left (sub_nonpos.mpr after.le)),
    SignType.coe_neg_one]

structure TransverseSide (p d A B : Pt) : Prop where
  off : p ∉ segment ℝ A B
  transverse : det₂ d (B - A) ≠ 0
  tail : det₂ d (A - p) ≠ 0
  head : det₂ d (B - p) ≠ 0

namespace TransverseSide

variable (s : TransverseSide p d A B)
include s

theorem mem_open (hit : t • d + p ∈ segment ℝ A B) : t • d + p ∈ openSegment ℝ A B :=
  mem_openSegment_of_ne_left_right (ne_point_on_line s.tail t) (ne_point_on_line s.head t) hit

theorem param_pos (ht : 0 ≤ t) (hit : t • d + p ∈ segment ℝ A B) : 0 < t := by
  refine ht.lt_of_ne ?_
  rintro rfl
  exact s.off (by simpa using hit)

theorem miss_of_orient_eq_zero (col : orient A B p = 0) : ¬RayHit p d A B := by
  rintro ⟨t, ht, hit⟩
  have eq := orient_along_hit hit 0
  rw [zero_smul, zero_add, col, sub_zero] at eq
  exact mul_ne_zero (s.param_pos ht hit).ne' s.transverse eq.symm

theorem param_unique (ht : t • d + p ∈ segment ℝ A B) (hu : u • d + p ∈ segment ℝ A B) :
    t = u := by
  have eq := orient_along_hit ht u
  rw [orient_eq_zero_of_mem_segment hu, eq_comm, mul_eq_zero, or_iff_left s.transverse,
    sub_eq_zero] at eq
  exact eq

theorem hit_iff :
    RayHit p d A B ↔ ∃! t : ℝ, 0 < t ∧ t • d + p ∈ openSegment ℝ A B := by
  constructor
  · rintro ⟨t, ht, hit⟩
    exact ⟨t, ⟨s.param_pos ht hit, s.mem_open hit⟩, fun u hu =>
      s.param_unique (openSegment_subset_segment ℝ A B hu.2) hit⟩
  · rintro ⟨t, ⟨ht, hit⟩, _⟩
    exact ⟨t, ht.le, openSegment_subset_segment ℝ A B hit⟩

theorem crossing_ne_zero_iff : rayCrossing p d A B ≠ 0 ↔ RayHit p d A B := by
  refine ⟨fun hn => by_contra fun miss => hn (rayCrossing_of_miss miss), fun hit => ?_⟩
  rw [hit.crossing]
  rcases lt_or_gt_of_ne s.transverse with neg | pos
  · simp [sign_neg neg]
  · simp [sign_pos pos]

theorem step_param (hit : t • d + p ∈ segment ℝ A B) :
    ∃! v : ℝ, v ∈ Set.Ioo 0 1 ∧ AffineMap.lineMap A B v = t • d + p := by
  have ne : A ≠ B := by
    rintro rfl
    exact s.transverse (by rw [det₂_sub_right, sub_self])
  obtain ⟨v, hv, eq⟩ := (openSegment_eq_image_lineMap ℝ A B) ▸ s.mem_open hit
  exact ⟨v, ⟨hv, eq⟩, fun _ hw => AffineMap.lineMap_injective ℝ ne (hw.2.trans eq.symm)⟩

end TransverseSide

namespace IndexedFaces

variable {ι : Type*} {F : Finset (ι × ι × ι)} {P : ι → Pt} {M : ℕ} {V : ℤ → ι}

section Choice

variable [DecidableEq ι] {a b z : ι} {e : ι × ι}

theorem Incident.mem_directedSides (h : Incident F a b z) : (a, b) ∈ directedSides F :=
  IndexedFaces.mem_directedSides.mpr (exists_incident_iff.mp ⟨z, h⟩)

theorem exists_directedSide_of_vertex (ha : a ∈ vertices F) :
    ∃ b, (a, b) ∈ directedSides F := by
  obtain ⟨⟨i, j, k⟩, ht, hi⟩ := Finset.mem_biUnion.mp ha
  have inc : Incident F i j k := Or.inl ht
  simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨_, inc.mem_directedSides⟩
  · exact ⟨_, inc.rotate.mem_directedSides⟩
  · exact ⟨_, inc.rotate.rotate.mem_directedSides⟩

def OffEdges (F : Finset (ι × ι × ι)) (P : ι → Pt) (p : Pt) : Prop :=
  ∀ e ∈ directedSides F, p ∉ segment ℝ (P e.1) (P e.2)

theorem OffEdges.ne_vertex (off : OffEdges F P p) (ha : a ∈ vertices F) : P a ≠ p := by
  obtain ⟨b, he⟩ := exists_directedSide_of_vertex ha
  rintro rfl
  exact off (a, b) he (left_mem_segment ℝ _ _)

structure TransverseRay (F : Finset (ι × ι × ι)) (P : ι → Pt) (p d : Pt) : Prop where
  ne_zero : d ≠ 0
  off : OffEdges F P p
  transverse : ∀ e ∈ directedSides F, det₂ d (P e.2 - P e.1) ≠ 0
  vertex : ∀ i ∈ vertices F, det₂ d (P i - p) ≠ 0

theorem FaceSigns.exists_transverseRay (s : FaceSigns F P) (off : OffEdges F P p) :
    ∃ d, TransverseRay F P p d := by
  let sides := (fun e : ι × ι => P e.2 - P e.1) '' (directedSides F : Set (ι × ι))
  let sites := (fun i => P i - p) '' (vertices F : Set ι)
  have fin : (sides ∪ sites).Finite :=
    ((directedSides F).finite_toSet.image _).union ((vertices F).finite_toSet.image _)
  have nz : ∀ v ∈ sides ∪ sites, v ≠ 0 := by
    rintro _ (⟨e, he, rfl⟩ | ⟨i, hi, rfl⟩)
    · obtain ⟨z, hz⟩ := exists_incident_iff.mpr (mem_directedSides.mp he)
      exact sub_ne_zero.mpr (ne_of_orient_ne_zero (s.incident_pos hz).ne').symm
    · exact sub_ne_zero.mpr (off.ne_vertex hi)
  obtain ⟨d, ne, tr⟩ := exists_transverse_direction fin nz
  exact ⟨d, ne, off, fun e he => tr _ (Or.inl ⟨e, he, rfl⟩),
    fun i hi => tr _ (Or.inr ⟨i, hi, rfl⟩)⟩

namespace TransverseRay

variable (r : TransverseRay F P p d)
include r

theorem misses_vertices (t : ℝ) : t • d + p ∉ P '' (vertices F : Set ι) := by
  rintro ⟨i, hi, eq⟩
  exact ne_point_on_line (r.vertex i hi) t eq

theorem side (he : e ∈ directedSides F) : TransverseSide p d (P e.1) (P e.2) := by
  obtain ⟨z, hz⟩ := exists_incident_iff.mpr (mem_directedSides.mp he)
  obtain ⟨ha, hb, _⟩ := hz.mem_vertices
  exact ⟨r.off e he, r.transverse e he, r.vertex _ ha, r.vertex _ hb⟩

theorem face (ht : (a, b, z) ∈ F) :
    TransverseSide p d (P a) (P b) ∧ TransverseSide p d (P b) (P z) ∧
      TransverseSide p d (P z) (P a) := by
  have inc : Incident F a b z := Or.inl ht
  exact ⟨r.side inc.mem_directedSides, r.side inc.rotate.mem_directedSides,
    r.side inc.rotate.rotate.mem_directedSides⟩

theorem exposed (he : Exposed F a b) : TransverseSide p d (P a) (P b) :=
  r.side (e := (a, b)) (mem_directedSides.mpr he.unique.exists)

end TransverseRay
end Choice

def triangleCrossing (p d A B C : Pt) : ℤ :=
  rayCrossing p d A B + rayCrossing p d B C + rayCrossing p d C A

theorem CyclicBoundary.sum_rayCrossings (c : CyclicBoundary F M V) (s : FaceSigns F P)
    (p d : Pt) (r : ℤ) :
    ∑ i ∈ Finset.range M, rayCrossing p d (P (V (r + i))) (P (V (r + i + 1))) =
      ∑ f ∈ F, triangleCrossing p d (P f.1) (P f.2.1) (P f.2.2) :=
  c.sum_sides s (fun a b => rayCrossing p d (P a) (P b))
    (fun _ _ => rayCrossing_reverse _ _ _ _) r

theorem SortedDisk.exists_transverseRay [DecidableEq ι] {b : ℕ} {h : ℝ} {β : ℤ → ℝ}
    {s : ExchangeState ι} {rs : List ℤ} {ws : List ι} (disk : SortedDisk F P b M h β s rs ws)
    (off : OffEdges (s.run M rs ws).faces (s.run M rs ws).P p) :
    let t := s.run M rs ws
    ∃ d, TransverseRay t.faces t.P p d ∧ ∀ r : ℤ,
      ∑ i ∈ Finset.range M, rayCrossing p d (t.P (t.V (r + i))) (t.P (t.V (r + i + 1))) =
        ∑ f ∈ t.faces, triangleCrossing p d (t.P f.1) (t.P f.2.1) (t.P f.2.2) := by
  obtain ⟨d, ray⟩ := disk.signs.exists_transverseRay off
  exact ⟨d, ray, disk.disk.boundary.sum_rayCrossings disk.signs p d⟩

end IndexedFaces
end DelaunayDirect.DelaunayCompletion
