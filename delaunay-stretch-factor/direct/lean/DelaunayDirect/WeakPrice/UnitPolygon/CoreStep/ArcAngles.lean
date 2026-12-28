module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.ShortChords
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core

open Real FanCap Finset
open scoped EuclideanGeometry

variable {b n m : ℕ} (C : Core b n) {i j : Fin n}

def totalAngle (v : Vertex n) : ℝ :=
  ∑ k, ((if (Sum.inr k : Vertex n) = v then ∠ (0 : Point) (C.face k).fresh (C.face k).old
          else 0) +
        (if C.held k = v then ∠ (C.face k).old (0 : Point) (C.face k).fresh else 0) +
        (if C.moving k = v then ∠ (0 : Point) (C.face k).old (C.face k).fresh else 0))

theorem held_iff_between (h : C.moving j = .inr i) (k : Fin n) :
    C.held k = .inr i ↔ i < k ∧ k < j := by
  obtain ⟨hij, _, mid⟩ := C.consecutive_moves h
  refine ⟨fun hk => ⟨?_, ?_⟩, fun ⟨hl, hr⟩ => (mid k hl hr).2⟩
  · exact lt_of_not_ge fun hki =>
      C.fresh_ne (Fin.castSucc_le_castSucc_iff.mpr hki) _ hk
  · rcases lt_trichotomy k j with hkj | rfl | hjk
    · exact hkj
    · exact (C.held_ne_moving _ (hk.trans h.symm)).elim
    · have hs : (!C.move k) = C.move j :=
        (C.side_endpoint k.castSucc _).symm.trans
          ((congrArg C.side (hk.trans h.symm)).trans (C.side_moving j))
      have hb := C.birth_endpoint_mono (C.move j) (show j.succ ≤ k.castSucc from hjk)
      dsimp only at hb
      rw [endpoint_move, ← hs, show C.endpoint k.castSucc (!C.move k) = .inr i from hk] at hb
      exact (hij.not_ge (Nat.le_of_succ_le_succ hb)).elim

theorem totalAngle_eq (h : C.moving j = .inr i) :
    C.totalAngle (.inr i) = φ (C.t i) + (∑ k ∈ Ioo i j, (C.face k).δ) +
      (π - φ (C.t j) - (C.face j).δ) := by
  have hm (k : Fin n) : C.moving k = .inr i ↔ k = j := by
    rw [← h, C.moving_injective.eq_iff]
  have hf : univ.filter (fun k => C.held k = .inr i) = Ioo i j := by
    ext k
    simp [C.held_iff_between h]
  simp only [totalAngle, sum_add_distrib, CoreFace.triangle_angles, Sum.inr.injEq, hm,
    sum_ite_eq', mem_univ, ↓reduceIte, ← sum_filter, hf]
  rfl

private theorem sum_between (f : Fin (n + 1) → ℝ) (hij : i < j) :
    (∑ k ∈ Ioo i j, (f k.succ - f k.castSucc)) = f j.castSucc - f i.succ := by
  have h := Fin.sum_Icc_sub hij.le f
  rw [← insert_right_Ico hij.le, sum_insert right_notMem_Ico,
    ← insert_left_Ioo hij, sum_insert left_notMem_Ioo] at h
  linarith only [h]

theorem hinge_sum (hij : i < j) :
    φ (C.t j) ≤ φ (C.t i) + (C.face i).δ + ∑ k ∈ Ioo i j, (C.face k).δ := by
  let f : Fin (n + 1) → ℝ := Fin.snoc (fun k => φ (C.t k)) 0
  have hf (k : Fin n) : f k.castSucc = φ (C.t k) := Fin.snoc_castSucc _ _ _
  have step (k : Fin n) (hk : k < j) : f k.succ ≤ f k.castSucc + (C.face k).δ := by
    let l : Fin n := ⟨k.val + 1, lt_of_le_of_lt hk j.isLt⟩
    have e : k.succ = l.castSucc := rfl
    rw [e, hf, hf]
    exact C.hinge k l e
  have hs : f j.castSucc - f i.succ ≤ ∑ k ∈ Ioo i j, (C.face k).δ := by
    rw [← sum_between f hij]
    exact sum_le_sum fun k hk => sub_le_iff_le_add'.mpr (step k (mem_Ioo.mp hk).2)
  rw [← hf, ← hf]
  linarith only [hs, step i hij]

theorem totalAngle_ge (h : C.moving j = .inr i) :
    π - (C.face i).δ - (C.face j).δ ≤ C.totalAngle (.inr i) := by
  rw [C.totalAngle_eq h]
  linarith only [C.hinge_sum (C.consecutive_moves h).1]

theorem pi_sub_four_div_le_totalAngle (h : C.moving j = .inr i) :
    π - 4 / R b ≤ C.totalAngle (.inr i) := by
  calc
    π - 4 / R b = π - 2 / R b - 2 / R b := by ring
    _ ≤ π - (C.face i).δ - (C.face j).δ :=
      sub_le_sub (sub_le_sub_left (C.face i).angle_bounds.2.2.1 _) (C.face j).angle_bounds.2.2.1
    _ ≤ _ := C.totalAngle_ge h

def unitDirection (i : Fin n) : ℝ :=
  if C.move i then C.heading i.succ + φ (C.t i)
  else C.heading i.succ - φ (C.t i) + π

private theorem rotated_displacement (F : CoreFace b) (θ : ℝ) :
    CoreFace.outgoing F.L F.t • ray (θ + F.δ) - F.L • ray θ =
      ray (θ + (φ F.t + F.δ)) ∧
    F.L • ray θ - CoreFace.outgoing F.L F.t • ray (θ - F.δ) =
      ray (θ - (φ F.t + F.δ) + π) := by
  have hx := congrArg (fun p : Point => p 0) F.displacement
  have hy := congrArg (fun p : Point => p 1) F.displacement
  simp [CoreFace.fresh, CoreFace.old, ray] at hx hy
  constructor <;> ext k <;> fin_cases k <;>
    simp [ray, cos_add θ, cos_sub θ, sin_add θ, sin_sub θ, ← hx, ← hy] <;> ring

theorem develop_unit_sub (i : Fin n) :
    C.develop (.inr i) - C.develop (C.moving i) = ray (C.unitDirection i) := by
  have hd : C.develop (.inr i) - C.develop (C.moving i) =
      if C.move i then C.activeVector i.succ - C.activeVector i.castSucc
      else C.activeVector i.castSucc - C.activeVector i.succ := by
    rw [← C.endpoint_move i, moving, develop_endpoint, develop_endpoint]
    cases hm : C.move i <;> simp [position, origin, Fin.induction_succ, hm]
    abel
  have hr := rotated_displacement (C.face i) (C.heading i.castSucc)
  rw [hd, unitDirection, activeVector, activeVector, heading_succ, C.length_step]
  cases hm : C.move i
  · simp only [Bool.false_eq_true, ↓reduceIte, ← sub_add_eq_sub_sub, add_comm (C.face i).δ]
    exact hr.2
  · simp only [↓reduceIte, add_assoc, add_comm (C.face i).δ]
    exact hr.1

theorem heading_between (h : C.moving j = .inr i) :
    C.heading j.castSucc - C.heading i.succ =
      if C.move i then -(∑ k ∈ Ioo i j, (C.face k).δ) else ∑ k ∈ Ioo i j, (C.face k).δ := by
  obtain ⟨hij, _, mid⟩ := C.consecutive_moves h
  rw [← sum_between C.heading hij]
  calc
    _ = ∑ k ∈ Ioo i j, if C.move i then -(C.face k).δ else (C.face k).δ := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨hl, hr⟩ := mem_Ioo.mp hk
      rw [heading_succ, Bool.eq_not_of_ne (mid k hl hr).1]
      cases C.move i <;> simp
    _ = _ := by cases C.move i <;> simp [sum_neg_distrib]

theorem unitDirection_sub (h : C.moving j = .inr i) :
    C.unitDirection j - C.unitDirection i =
      if C.move i then π - C.totalAngle (.inr i) else C.totalAngle (.inr i) - π := by
  have hθ := C.heading_between h
  rw [unitDirection, unitDirection, C.heading_succ j, ← (C.consecutive_moves h).2.1,
    C.totalAngle_eq h]
  cases ha : C.move i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at hθ ⊢ <;>
    linarith only [hθ]

namespace BoundaryArc

variable {C} {x y : Vertex n} (A : C.BoundaryArc x y m)

def direction (k : Fin m) : ℝ := C.unitDirection (A.step k)

theorem develop_step (k : Fin m) :
    C.develop (A.vertex k.succ) - C.develop (A.vertex k.castSucc) = ray (A.direction k) := by
  rw [A.fresh, A.old, C.develop_unit_sub]
  rfl

private theorem sum_steps {G : Type*} [AddCommGroup G] (f : Fin (m + 1) → G) :
    (∑ k : Fin m, (f k.succ - f k.castSucc)) = f (Fin.last m) - f 0 := by
  rw [sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm _ (f 0), add_comm (f (Fin.last m)),
    ← Fin.sum_univ_succ, ← Fin.sum_univ_castSucc]

theorem sum_ray : (∑ k, ray (A.direction k)) = C.develop y - C.develop x := by
  simp_rw [← A.develop_step]
  simpa only [A.finish, A.start] using sum_steps (fun k => C.develop (A.vertex k))

theorem angle_bound {k l : Fin m} (h : k.succ = l.castSucc) :
    π - 4 / R b ≤ C.totalAngle (A.vertex k.succ) := by
  rw [A.fresh]
  exact C.pi_sub_four_div_le_totalAngle (A.consecutive h)

theorem direction_sub {k l : Fin m} (h : k.succ = l.castSucc) :
    A.direction l - A.direction k =
      if C.side x then π - C.totalAngle (A.vertex k.succ)
      else C.totalAngle (A.vertex k.succ) - π := by
  rw [A.fresh, ← A.move_step k]
  exact C.unitDirection_sub (A.consecutive h)

variable (B : C.BoundaryArc x y (m + 1))

def deficit (k : Fin m) : ℝ := π - C.totalAngle (B.vertex k.castSucc.succ)

theorem deficit_le (k : Fin m) : B.deficit k ≤ 4 / R b :=
  sub_le_comm.mp (B.angle_bound (Fin.succ_castSucc k))

theorem direction_succ_sub (k : Fin m) :
    B.direction k.succ - B.direction k.castSucc =
      if C.side x then B.deficit k else -B.deficit k := by
  rw [B.direction_sub (Fin.succ_castSucc k), deficit, neg_sub]

theorem sum_deficit :
    ∑ k, B.deficit k = if C.side x then B.direction (Fin.last m) - B.direction 0
      else B.direction 0 - B.direction (Fin.last m) := by
  have hs := sum_steps B.direction
  simp_rw [B.direction_succ_sub] at hs
  rw [sum_ite_irrel, sum_neg_distrib] at hs
  cases h : C.side x <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hs ⊢ <;>
    linarith only [hs]

end BoundaryArc

end DelaunayDirect.WeakPrice.UnitPolygon.Core
