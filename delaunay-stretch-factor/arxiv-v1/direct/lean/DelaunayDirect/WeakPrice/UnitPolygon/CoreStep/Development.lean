module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.IntrinsicTravel

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core

open Real FanCap

variable {b n : ℕ} (C : Core b n)

def heading : Fin (n + 1) → ℝ :=
  Fin.induction (motive := fun _ => ℝ) 0 fun i θ =>
    if C.move i then θ + (C.face i).δ else θ - (C.face i).δ

theorem heading_succ (i : Fin n) :
    C.heading i.succ = if C.move i then C.heading i.castSucc + (C.face i).δ
      else C.heading i.castSucc - (C.face i).δ := rfl

def activeVector (j : Fin (n + 1)) : Point := C.L j • ray (C.heading j)

theorem norm_activeVector (j : Fin (n + 1)) : ‖C.activeVector j‖ = C.L j := by
  rw [activeVector, norm_smul, norm_ray, mul_one, Real.norm_eq_abs,
    abs_of_pos ((R_pos b).trans_le (C.hL j).1)]

def origin : Fin (n + 1) → Point :=
  Fin.induction (motive := fun _ => Point) 0 fun i p =>
    if C.move i then p else p + C.activeVector i.castSucc - C.activeVector i.succ

def position (j : Fin (n + 1)) (a : Bool) : Point :=
  if a then C.origin j + C.activeVector j else C.origin j

def develop : Vertex n → Point :=
  Sum.elim (C.position 0) (fun i => C.position i.succ (C.move i))

theorem develop_endpoint (j : Fin (n + 1)) (a : Bool) :
    C.develop (C.endpoint j a) = C.position j a := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [endpoint_succ]
    split
    · subst a; rfl
    · rw [ih]
      cases a <;> cases hm : C.move i <;> simp_all [position, origin, Fin.induction_succ]

def developMark : Mark n → Point
  | .inl v => C.develop v
  | .inr (j, z) => C.origin j + z.val • C.activeVector j

theorem develop_mark (j : Fin (n + 1)) (z : unitInterval) :
    C.developMark (C.mark j z) = C.origin j + z.val • C.activeVector j := by
  by_cases h₀ : z = 0
  · simp [h₀, developMark, develop_endpoint, position]
  by_cases h₁ : z = 1
  · simp [h₁, developMark, develop_endpoint, position]
  simp [mark, h₀, h₁, developMark]

theorem dist_develop_along (j : Fin (n + 1)) (z w : unitInterval) :
    dist (C.developMark (C.mark j z)) (C.developMark (C.mark j w)) =
      dist (z : ℝ) w * C.L j := by
  rw [develop_mark, develop_mark, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul,
    norm_activeVector, dist_eq_norm]

theorem inner_ray (x y : ℝ) : inner ℝ (ray x) (ray y) = cos (y - x) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [ray, cos_sub, mul_comm]

private theorem dist_radial (i : Fin n) (u v : ℝ) :
    dist (u • C.activeVector i.castSucc) (v • C.activeVector i.succ) =
      dist (u • (C.face i).old) (v • (C.face i).fresh) := by
  have hc : cos (C.heading i.succ - C.heading i.castSucc) = cos (C.face i).δ := by
    rw [heading_succ]
    split <;> simp
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg]
  simp only [dist_eq_norm, norm_sub_sq_real, activeVector, CoreFace.old, CoreFace.fresh,
    norm_smul, norm_ray, real_inner_smul_left, real_inner_smul_right, inner_ray, hc, sub_zero,
    C.length_step]
  rfl

theorem dist_develop_across (i : Fin n) (z w : unitInterval) :
    dist (C.developMark (C.mark i.castSucc z)) (C.developMark (C.mark i.succ w)) =
      C.transit i z w := by
  rw [develop_mark, develop_mark, transit, ← C.dist_radial]
  cases hm : C.move i
  · have ho : C.origin i.succ =
        C.origin i.castSucc + C.activeVector i.castSucc - C.activeVector i.succ := by
      simp [origin, Fin.induction_succ, hm]
    rw [ho, ← dist_sub_left (C.origin i.castSucc + C.activeVector i.castSucc)]
    simp only [fromHeld, hm, Bool.false_eq_true, ↓reduceIte, sub_smul, one_smul]
    congr 1 <;> abel
  · have ho : C.origin i.succ = C.origin i.castSucc := by
      simp [origin, Fin.induction_succ, hm]
    simp [ho, dist_add_left, fromHeld, hm]

theorem dist_develop_le_travel {p q : Mark n} {D : ℝ} (h : C.faces.Travel p q D) :
    dist (C.developMark p) (C.developMark q) ≤ D := by
  induction h with
  | refl => exact (dist_self _).le
  | single h _ =>
    cases h with
    | along j z w => exact (C.dist_develop_along j z w).le
    | across i z w => exact (C.dist_develop_across i z w).le
  | symm _ ih => rw [dist_comm]; exact ih
  | join _ _ _ ih ik => exact (dist_triangle _ _ _).trans (add_le_add ih ik)

theorem vertex_dist_le_travel {x y : Vertex n} {D : ℝ}
    (r : C.faces.Travel (.inl x) (.inl y) D) : dist (C.develop x) (C.develop y) ≤ D := by
  simpa only [developMark] using C.dist_develop_le_travel r

theorem dist_develop_unit (i : Fin n) : dist (C.develop (C.moving i)) (C.develop (.inr i)) = 1 := by
  rw [← C.endpoint_move i, moving]
  cases h : C.move i
  · simpa [developMark, transit, fromHeld, h, (C.face i).exposed_edge.1] using
      C.dist_develop_across i 0 0
  · simpa [developMark, transit, fromHeld, h, (C.face i).exposed_edge.1] using
      C.dist_develop_across i 1 1

theorem dist_develop_adj {x y : Vertex n} (h : C.graph.Adj x y) :
    dist (C.develop x) (C.develop y) = C.weight s(x, y) := by
  have he : s(x, y) ∈ C.graph.edgeSet := h
  rw [edgeSet] at he
  rcases he with ⟨j, hj⟩ | ⟨i, hi⟩
  · rw [← hj, weight_active]
    have hd : dist (C.develop (C.endpoint j false)) (C.develop (C.endpoint j true)) = C.L j := by
      simpa [developMark, Real.dist_eq] using C.dist_develop_along j 0 1
    rcases Sym2.eq_iff.mp hj.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd
    · exact (dist_comm _ _).trans hd
  · rw [← hi, weight_unit]
    rcases Sym2.eq_iff.mp hi.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact C.dist_develop_unit i
    · exact (dist_comm _ _).trans (C.dist_develop_unit i)

theorem single_edge {x y : Vertex n} {V D : ℝ} (hV : 1 ≤ V) (h : C.graph.Adj x y)
    (r : C.faces.Travel (.inl x) (.inl y) D) : C.d_G x y ≤ V * D := by
  calc
    C.d_G x y ≤ C.weight s(x, y) := C.weighted.d_G_le_weight h
    _ = dist (C.develop x) (C.develop y) := (C.dist_develop_adj h).symm
    _ ≤ D := C.vertex_dist_le_travel r
    _ ≤ V * D := le_mul_of_one_le_left (Faces.travel_nonneg r) hV

end DelaunayDirect.WeakPrice.UnitPolygon.Core
