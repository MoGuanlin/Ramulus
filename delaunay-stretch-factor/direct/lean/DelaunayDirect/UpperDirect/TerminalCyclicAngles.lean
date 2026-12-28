module

public import DelaunayDirect.UpperDirect.TerminalCyclicTransfer
public import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

@[expose] public section

noncomputable section

namespace DelaunayDirect.TerminalRefinement

open Real Set EuclideanGeometry

section Arcs

variable {ι : Type*} [LinearOrder ι] {i j k l a b : ι}

def OppositeArcs (i j k l : ι) : Prop :=
  (k ∈ uIoo i j ∧ l ∉ uIcc i j) ∨ (l ∈ uIoo i j ∧ k ∉ uIcc i j)

namespace OppositeArcs

instance (i j k l : ι) : Decidable (OppositeArcs i j k l) := by
  unfold OppositeArcs uIoo uIcc
  infer_instance

theorem symm (ho : OppositeArcs i j k l) : OppositeArcs i j l k :=
  Or.symm ho

theorem swap (ho : OppositeArcs i j k l) : OppositeArcs j i k l := by
  rwa [OppositeArcs, uIoo_comm, uIcc_comm]

theorem of_pair (ho : OppositeArcs i j k l) (hs : s(i, j) = s(a, b)) :
    OppositeArcs a b k l := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ho
  · exact ho.swap

theorem distinct (ho : OppositeArcs i j k l) : i ≠ k ∧ i ≠ j ∧ k ≠ j := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [OppositeArcs] at ho

end OppositeArcs

end Arcs

theorem label_bound_of_pair {ι : Type*} {a b d e : ι} (v : ι → ℂ) {g : ι → ℝ}
    (hs : s(a, b) = s(d, e)) (hab : |g b - g a| ≤ dist (v a) (v b)) :
    |g e - g d| ≤ dist (v d) (v e) := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · rwa [abs_sub_comm, dist_comm]

variable {n : ℕ} {θ h : Fin (n + 1) → ℝ} {ρ : ℝ}
  {i j k l A B C D E F : Fin (n + 1)}

namespace Ordered

variable (hθ : Ordered θ)
include hθ

theorem subpolygon {m : ℕ} {f : Fin (m + 1) → Fin (n + 1)} (hf : StrictMono f) :
    Ordered (θ ∘ f) :=
  ⟨hθ.1.comp hf, (hθ.angle_mem (f (Fin.last m))).2.trans_le
    (add_le_add_left (hθ.angle_mem (f 0)).1 _)⟩

theorem triple (hij : i < j) (hjk : j < k) : Ordered (θ ∘ ![i, j, k]) := by
  apply hθ.subpolygon
  apply Fin.strictMono_iff_lt_succ.mpr
  intro t
  fin_cases t
  · exact hij
  · exact hjk

variable (c : ℂ) (hρ : 0 < ρ)
include hρ

theorem angle_of_outside (hij : i < j) (hk : k < i ∨ j < k) :
    ∠ (circleMap c ρ (θ i)) (circleMap c ρ (θ k)) (circleMap c ρ (θ j)) =
      (θ j - θ i) / 2 := by
  rcases hk with hki | hjk
  · exact (hθ.triple hki hij).angle_eq_oppositeAngle c hρ (i := 1) (j := 0)
      (by decide) (by decide)
  · exact (hθ.triple hij hjk).angle_eq_oppositeAngle c hρ (i := 0) (j := 2)
      (by decide) (by decide)

theorem angle_of_inside (hik : i < k) (hkj : k < j) :
    ∠ (circleMap c ρ (θ i)) (circleMap c ρ (θ k)) (circleMap c ρ (θ j)) =
      π - (θ j - θ i) / 2 := by
  rw [angle_comm]
  refine ((hθ.triple hik hkj).angle_eq_oppositeAngle c hρ (i := 2) (j := 1)
    (by decide) (by decide)).trans ?_
  change (θ i + 2 * π - θ j) / 2 = _
  ring

open scoped Classical in
theorem angle_chord (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∠ (circleMap c ρ (θ i)) (circleMap c ρ (θ k)) (circleMap c ρ (θ j)) =
      if k ∈ uIoo i j then π - |θ j - θ i| / 2 else |θ j - θ i| / 2 := by
  wlog hlt : i < j generalizing i j
  · rw [angle_comm, uIoo_comm, abs_sub_comm]
    exact this hij.symm hkj hki (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  rw [uIoo_of_lt hlt, abs_of_pos (sub_pos.mpr (hθ.1 hlt))]
  split
  next hk => exact hθ.angle_of_inside c hρ hk.1 hk.2
  next hk =>
    apply hθ.angle_of_outside c hρ hlt
    exact (lt_or_gt_of_ne hki).imp_right fun hik =>
      (lt_or_gt_of_ne hkj).resolve_left fun hkj' => hk ⟨hik, hkj'⟩

theorem inscribedAngle_mem (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    ∠ (circleMap c ρ (θ i)) (circleMap c ρ (θ k)) (circleMap c ρ (θ j)) ∈ Ioo 0 π := by
  have hlo := half_pos (abs_pos.mpr (sub_ne_zero.mpr (hθ.1.injective.ne hij.symm)))
  have hhi : |θ j - θ i| / 2 < π := by
    rw [div_lt_iff₀ two_pos, abs_sub_lt_iff]
    constructor <;> linarith only [(hθ.angle_mem i).1, (hθ.angle_mem i).2,
      (hθ.angle_mem j).1, (hθ.angle_mem j).2]
  rw [hθ.angle_chord c hρ hij hki hkj]
  split
  · exact ⟨sub_pos.mpr hhi, sub_lt_self _ hlo⟩
  · exact ⟨hlo, hhi⟩

theorem not_collinear (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) :
    let v t := circleMap c ρ (θ t)
    ¬ Collinear ℝ ({v A, v B, v C} : Set ℂ) := by
  have hv := hθ.vertices_injective c hρ
  have ht := hθ.inscribedAngle_mem c hρ hac hab.symm hbc
  dsimp only
  rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi]
  exact not_or_intro (hv.ne hab) (not_or_intro (hv.ne hbc.symm) (not_or_intro ht.1.ne' ht.2.ne))

theorem angle_at_succ (hi : i ≠ i + 1 + 1) :
    let v t := circleMap c ρ (θ t)
    ∠ (v i) (v (i + 1)) (v (i + 1 + 1)) = π - (gap θ i + gap θ (i + 1)) / 2 := by
  have h₁ : i + 1 ≠ i := fun e => hi (by rw [e, e])
  have h₂ : i + 1 + 1 ≠ i + 1 := fun e => h₁ (add_right_cancel e)
  have hs := angle_add_angle_add_angle_eq_pi (circleMap c ρ (θ (i + 1 + 1)))
    ((hθ.vertices_injective c hρ).ne h₁)
  dsimp only at hs ⊢
  rw [angle_comm _ (circleMap c ρ (θ (i + 1 + 1))), angle_comm _ (circleMap c ρ (θ i)),
    hθ.angle_eq_oppositeAngle c hρ hi.symm h₂,
    hθ.angle_eq_oppositeAngle c hρ h₁.symm hi] at hs
  unfold oppositeAngle at hs
  linarith only [hs]

theorem angle_add_angle_eq_pi (ho : OppositeArcs i j k l) :
    let v t := circleMap c ρ (θ t)
    ∠ (v i) (v k) (v j) + ∠ (v i) (v l) (v j) = π := by
  obtain ⟨hik, hij, hkj⟩ := ho.distinct
  obtain ⟨hil, _, hlj⟩ := ho.symm.distinct
  dsimp only
  rw [hθ.angle_chord c hρ hij hik.symm hkj, hθ.angle_chord c hρ hij hil.symm hlj]
  rcases ho with ⟨hk, hl⟩ | ⟨hl, hk⟩
  · rw [ite_eq_left hk, ite_eq_right (notMem_subset uIoo_subset_uIcc_self hl), sub_add_cancel]
  · rw [ite_eq_right (notMem_subset uIoo_subset_uIcc_self hk), ite_eq_left hl, add_sub_cancel]

theorem angle_add_angle_eq_pi_of_pair (hs : s(A, C) = s(D, E)) (ho : OppositeArcs A C B F) :
    let v t := circleMap c ρ (θ t)
    ∠ (v A) (v B) (v C) + ∠ (v D) (v F) (v E) = π := by
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hθ.angle_add_angle_eq_pi c hρ ho
  · dsimp only
    rw [angle_comm _ (circleMap c ρ (θ F))]
    exact hθ.angle_add_angle_eq_pi c hρ ho

variable [NeZero n] (hh : SideBounds ρ θ h)
include hh

theorem side_bound_of_pair (hi : s(A, B) = s(i, i + 1)) :
    |h B - h A| ≤ dist (circleMap c ρ (θ A)) (circleMap c ρ (θ B)) :=
  label_bound_of_pair (fun t => circleMap c ρ (θ t)) hi.symm ((hθ.sideBounds_iff c hρ h).mp hh i)

theorem comparison_two_faces_of_oppositeArcs {P x y : ℝ} {R : SideReading}
    (hr : OrientationIndependent R) (hc : TriangleComparison P R)
    (hi : s(A, B) = s(i, i + 1)) (hs : s(A, C) = s(D, E)) (hj : s(D, F) = s(j, j + 1))
    (ho : OppositeArcs A C B F)
    (hbc : |h C - h B| ≤ dist (circleMap c ρ (θ B)) (circleMap c ρ (θ C)))
    (hac : |h C - h A| ≤ dist (circleMap c ρ (θ A)) (circleMap c ρ (θ C)))
    (hef : |h F - h E| ≤ dist (circleMap c ρ (θ E)) (circleMap c ρ (θ F)))
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) {Z : ℂ}
    (hz : Z ∈ segment ℝ (circleMap c ρ (θ A)) (circleMap c ρ (θ C)))
    (hb : Wbtw ℝ (mark c ρ θ i x) Z (mark c ρ θ j y)) :
    sideValue R ρ θ h j (π - oppositeAngle θ j) y - sideValue R ρ θ h i (oppositeAngle θ i) x ≤
      P * dist (mark c ρ θ j y) (mark c ρ θ i x) := by
  let v t := circleMap c ρ (θ t)
  obtain ⟨hAB, hAC, hBC⟩ := ho.distinct
  obtain ⟨hDF, hDE, hFE⟩ := (ho.symm.of_pair hs).distinct
  have hu : TriangleBounds v h A B C :=
    ⟨hθ.not_collinear c hρ hAB hAC hBC, hθ.side_bound_of_pair c hρ hh hi, hbc, hac⟩
  have hv : TriangleBounds v h D E F :=
    ⟨hθ.not_collinear c hρ hDE hDF hFE.symm, label_bound_of_pair v hs hac, hef,
      hθ.side_bound_of_pair c hρ hh hj⟩
  exact hθ.comparison_two_faces c hρ hh hr hc hu hv hi hs hj
    (hθ.angle_add_angle_eq_pi_of_pair c hρ hs ho) hx hy hz hb

end Ordered

end DelaunayDirect.TerminalRefinement
