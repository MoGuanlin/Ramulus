module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.FanCap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon

open Real Set
open scoped EuclideanGeometry

structure CoreFace (b : ℕ) where
  L : ℝ
  t : ℝ
  hb : 32 ≤ b
  hL : R b ≤ L
  ht : t ∈ Icc (s b / 8) (1 - s b / 8)

namespace CoreFace

open FanCap InnerProductGeometry

variable {b : ℕ} (F : CoreFace b)

def outgoing (L t : ℝ) : ℝ := L * sin (φ t + d L⁻¹ t) / sin (φ t)

def δ : ℝ := d F.L⁻¹ F.t

theorem L_pos : 0 < F.L := (R_pos b).trans_le F.hL

theorem angle_bounds :
    0 < φ F.t ∧ 0 < F.δ ∧ F.δ ≤ 2 / R b ∧ φ F.t + F.δ < π := by
  obtain ⟨hl, hu, hd, hd', hs⟩ := core_angle_bounds F.hb F.hL F.ht
  exact ⟨by linarith only [hl, s_pos b], hd, hd', by
    unfold δ
    linarith only [hu, hd', hs, s_pos b]⟩

theorem acute : F.δ ∈ Ioo 0 (π / 2) :=
  ⟨F.angle_bounds.2.1, F.angle_bounds.2.2.1.trans_lt
    ((two_div_R_lt F.hb).trans (by linarith only [s_le_one b, pi_gt_three]))⟩

theorem sin_φ_pos : 0 < sin (φ F.t) := by
  obtain ⟨hp, hd, _, hu⟩ := F.angle_bounds
  exact sin_pos_of_pos_of_lt_pi hp (by linarith only [hd, hu])

theorem sin_δ : sin F.δ = F.L⁻¹ * ℓ F.t := by
  have hx : 0 < ℓ F.t := F.sin_φ_pos.trans_eq (sin_φ _)
  have hL : 1 ≤ F.L := by linarith only [F.hL, large_R F.hb]
  exact sin_arcsin ((neg_nonpos.mpr zero_le_one).trans (mul_pos (inv_pos.mpr F.L_pos) hx).le)
    ((mul_le_of_le_one_right (inv_pos.mpr F.L_pos).le (ℓ_le_one _)).trans
      (inv_le_one_of_one_le₀ hL))

theorem sin_δ_le : sin F.δ ≤ 1 / R b := by
  rw [F.sin_δ, ← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_right (ℓ_le_one _) F.L_pos.le).trans
    (div_le_div_of_nonneg_left zero_le_one (R_pos b) F.hL)

theorem outgoing_pos : 0 < outgoing F.L F.t := by
  obtain ⟨hp, hd, _, hu⟩ := F.angle_bounds
  exact div_pos (mul_pos F.L_pos (sin_pos_of_pos_of_lt_pi (add_pos hp hd) hu)) F.sin_φ_pos

theorem outgoing_eq_Aplus {σ : ℝ} (hσ : exp σ = F.L) :
    outgoing F.L F.t = F.L * Aplus σ F.t := by
  have hp := F.sin_φ_pos
  rw [outgoing, sin_add, Aplus, stepSize, exp_neg, hσ, ← cos_φ,
    show sin (d F.L⁻¹ F.t) = F.L⁻¹ * ℓ F.t from F.sin_δ, ← sin_φ]
  have := F.L_pos
  field_simp

def old : Point := F.L • ray 0

def fresh : Point := outgoing F.L F.t • ray F.δ

theorem dist_old : dist F.old 0 = F.L := by
  rw [old, dist_zero_right, norm_smul, norm_ray, mul_one, Real.norm_eq_abs, abs_of_pos F.L_pos]

theorem dist_fresh : dist F.fresh 0 = outgoing F.L F.t := by
  rw [fresh, dist_zero_right, norm_smul, norm_ray, mul_one, Real.norm_eq_abs,
    abs_of_pos F.outgoing_pos]

theorem displacement : F.fresh - F.old = ray (φ F.t + F.δ) := by
  have hs : F.L * sin F.δ = sin (φ F.t) := by
    rw [F.sin_δ, mul_inv_cancel_left₀ F.L_pos.ne', sin_φ]
  have hy : outgoing F.L F.t * sin F.δ = sin (φ F.t + F.δ) := by
    rw [outgoing, div_mul_eq_mul_div, mul_right_comm, hs, mul_comm,
      mul_div_cancel_right₀ _ F.sin_φ_pos.ne']
    rfl
  have hx : outgoing F.L F.t * cos F.δ - F.L = cos (φ F.t + F.δ) := by
    have h := sin_sub (φ F.t + F.δ) F.δ
    rw [add_sub_cancel_right] at h
    apply mul_right_cancel₀ (show sin F.δ ≠ 0 from
      (sin_pos_of_pos_of_lt_pi F.acute.1 (by linarith only [F.acute.2, pi_pos])).ne')
    rw [sub_mul, mul_right_comm, hy, hs]
    linarith only [h]
  ext i
  fin_cases i <;> simp [fresh, old, ray, hx, hy]

theorem triangle_angles :
    ∠ F.old (0 : Point) F.fresh = F.δ ∧
    ∠ (0 : Point) F.old F.fresh = π - φ F.t - F.δ ∧
    ∠ (0 : Point) F.fresh F.old = φ F.t := by
  obtain ⟨hp, hd, _, hu⟩ := F.angle_bounds
  simp only [EuclideanGeometry.angle, vsub_eq_sub, sub_zero, zero_sub]
  refine ⟨?_, ?_, ?_⟩
  · rw [old, fresh, angle_smul_left_of_pos _ _ F.L_pos, angle_smul_right_of_pos _ _ F.outgoing_pos]
    exact angle_ray ⟨hd.le, by linarith only [hu, hp]⟩ (sub_zero _)
  · rw [F.displacement, angle_neg_left, old, angle_smul_left_of_pos _ _ F.L_pos,
      angle_ray ⟨(add_pos hp hd).le, hu.le⟩ (sub_zero _), sub_add_eq_sub_sub]
  · rw [← neg_sub F.fresh F.old, F.displacement, angle_neg_neg, fresh,
      angle_smul_left_of_pos _ _ F.outgoing_pos]
    exact angle_ray ⟨hp.le, by linarith only [hu, hd]⟩ (add_sub_cancel_right _ _)

theorem noncollinear : ¬ Collinear ℝ ({F.old, 0, F.fresh} : Set Point) := by
  rw [EuclideanGeometry.collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi, F.triangle_angles.1]
  simp [dist_pos.mp (F.L_pos.trans_eq F.dist_old.symm),
    dist_pos.mp (F.outgoing_pos.trans_eq F.dist_fresh.symm), F.acute.1.ne',
    show F.δ ≠ π by linarith only [F.acute.2, pi_pos]]

theorem exposed_edge :
    let a := ∠ F.old (0 : Point) F.fresh
    dist F.old F.fresh = 1 ∧ a ∈ Ioo 0 (π / 2) ∧ sin a ≤ 1 / R b := by
  rw [F.triangle_angles.1, dist_comm, dist_eq_norm, F.displacement, norm_ray]
  exact ⟨rfl, F.acute, F.sin_δ_le⟩

theorem hinge_iff (G : CoreFace b) :
    ∠ (0 : Point) F.old F.fresh + ∠ (0 : Point) G.fresh G.old ≤ π ↔
      φ G.t ≤ φ F.t + F.δ := by
  rw [F.triangle_angles.2.1, G.triangle_angles.2.2]
  constructor <;> intro h <;> linarith only [h]

end CoreFace

structure Core (b n : ℕ) where
  hb : 32 ≤ b
  hn : n ≤ stepLimit b
  move : Fin n → Bool
  t : Fin n → ℝ
  L : Fin (n + 1) → ℝ
  ht : ∀ i, t i ∈ Icc (s b / 8) (1 - s b / 8)
  hL : ∀ j, L j ∈ Icc (R b) (R b ^ 5)
  length_step : ∀ i : Fin n, L i.succ = CoreFace.outgoing (L i.castSucc) (t i)
  hinge : ∀ i j : Fin n, i.succ = j.castSucc →
    φ (t j) ≤ φ (t i) + d (L i.castSucc)⁻¹ (t i)

namespace Core

variable {b n : ℕ} (C : Core b n)

def stop (hb : 32 ≤ b) {L : ℝ} (hL : L ∈ Icc (R b) (R b ^ 5)) : Core b 0 where
  hb := hb
  hn := Nat.zero_le _
  move := Fin.elim0
  t := Fin.elim0
  L := fun _ => L
  ht := fun i => i.elim0
  hL := fun _ => hL
  length_step := fun i => i.elim0
  hinge := fun i => i.elim0

def face (i : Fin n) : CoreFace b :=
  ⟨C.L i.castSucc, C.t i, C.hb, (C.hL _).1, C.ht i⟩

theorem face_lengths (i : Fin n) :
    dist (C.face i).old 0 = C.L i.castSucc ∧ dist (C.face i).fresh 0 = C.L i.succ :=
  ⟨(C.face i).dist_old, (C.face i).dist_fresh.trans (C.length_step i).symm⟩

theorem shared_side {i j : Fin n} (h : i.succ = j.castSucc) :
    dist (C.face i).fresh 0 = dist (C.face j).old 0 ∧
    ∠ (0 : Point) (C.face i).old (C.face i).fresh +
      ∠ (0 : Point) (C.face j).fresh (C.face j).old ≤ π := by
  rw [(C.face_lengths i).2, (C.face_lengths j).1, h]
  exact ⟨rfl, ((C.face i).hinge_iff (C.face j)).mpr (C.hinge i j h)⟩

abbrev Vertex (n : ℕ) := Bool ⊕ Fin n

@[simp] theorem card_vertex : Fintype.card (Vertex n) = 2 + n := by
  simp [Vertex]

def birth : Vertex n → ℕ := Sum.elim (fun _ => 0) (fun i => i.val + 1)

def endpoint : Fin (n + 1) → Bool → Vertex n :=
  Fin.induction (motive := fun _ => Bool → Vertex n) Sum.inl fun i prev a =>
    if a = C.move i then .inr i else prev a

@[simp] theorem endpoint_zero (a : Bool) : C.endpoint 0 a = .inl a := rfl

theorem endpoint_succ (i : Fin n) (a : Bool) :
    C.endpoint i.succ a = if a = C.move i then .inr i else C.endpoint i.castSucc a := rfl

def held (i : Fin n) := C.endpoint i.castSucc (!C.move i)
def moving (i : Fin n) := C.endpoint i.castSucc (C.move i)

@[simp] theorem endpoint_move (i : Fin n) : C.endpoint i.succ (C.move i) = .inr i := by
  simp [endpoint_succ]

@[simp] theorem endpoint_hold (i : Fin n) : C.endpoint i.succ (!C.move i) = C.held i := by
  simp [endpoint_succ, held]

theorem birth_endpoint_le (j : Fin (n + 1)) (a : Bool) : birth (C.endpoint j a) ≤ j.val := by
  induction j using Fin.induction with
  | zero => exact le_rfl
  | succ i ih =>
    rw [endpoint_succ]
    split
    · exact le_rfl
    · exact ih.trans (Nat.le_succ _)

theorem fresh_ne {i : Fin n} {j : Fin (n + 1)} (hj : j ≤ i.castSucc) (a : Bool) :
    C.endpoint j a ≠ .inr i := by
  intro he
  have h := (C.birth_endpoint_le j a).trans (Fin.le_def.mp hj)
  rw [he] at h
  exact (Nat.not_succ_le_self i.val) h

theorem endpoint_injective (j : Fin (n + 1)) : Function.Injective (C.endpoint j) := by
  induction j using Fin.induction with
  | zero => exact Sum.inl_injective
  | succ i ih =>
    intro a c he
    rw [endpoint_succ, endpoint_succ] at he
    split_ifs at he with ha hc
    · exact ha.trans hc.symm
    · exact (C.fresh_ne le_rfl c he.symm).elim
    · exact (C.fresh_ne le_rfl a he).elim
    · exact ih he

theorem held_ne_moving (i : Fin n) : C.held i ≠ C.moving i :=
  (C.endpoint_injective i.castSucc).ne (by simp)

def activeEdge (j : Fin (n + 1)) : Sym2 (Vertex n) :=
  s(C.endpoint j false, C.endpoint j true)

def unitEdge (i : Fin n) : Sym2 (Vertex n) := s(C.moving i, .inr i)

theorem activeEdge_eq (j : Fin (n + 1)) (a : Bool) :
    C.activeEdge j = s(C.endpoint j (!a), C.endpoint j a) := by
  cases a
  · exact Sym2.eq_swap
  · rfl

theorem activeEdge_castSucc (i : Fin n) :
    C.activeEdge i.castSucc = s(C.held i, C.moving i) :=
  C.activeEdge_eq _ (C.move i)

theorem activeEdge_succ (i : Fin n) :
    C.activeEdge i.succ = s(C.held i, .inr i) := by
  rw [C.activeEdge_eq _ (C.move i), endpoint_hold, endpoint_move]

def edgeBirth : Sym2 (Vertex n) → ℕ :=
  Sym2.lift ⟨fun x y => max (birth x) (birth y), fun _ _ => max_comm _ _⟩

@[simp] theorem edgeBirth_active (j : Fin (n + 1)) : edgeBirth (C.activeEdge j) = j.val := by
  cases j using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [activeEdge_succ]
    exact max_eq_right ((C.birth_endpoint_le i.castSucc (!C.move i)).trans (Nat.le_succ _))

@[simp] theorem edgeBirth_unit (i : Fin n) : edgeBirth (C.unitEdge i) = i.val + 1 :=
  max_eq_right ((C.birth_endpoint_le i.castSucc (C.move i)).trans (Nat.le_succ _))

theorem activeEdge_injective : Function.Injective C.activeEdge := by
  intro i j h
  exact Fin.ext (by simpa using congrArg edgeBirth h)

theorem unitEdge_injective : Function.Injective C.unitEdge := by
  intro i j h
  exact Fin.ext (by simpa using congrArg edgeBirth h)

theorem activeEdge_ne_unitEdge (j : Fin (n + 1)) (i : Fin n) :
    C.activeEdge j ≠ C.unitEdge i := by
  intro he
  have hj : j = i.succ := Fin.ext (by simpa using congrArg edgeBirth he)
  rw [hj, activeEdge_succ, unitEdge, Sym2.congr_left] at he
  exact C.held_ne_moving i he

def Incident (e : Sym2 (Vertex n)) (i : Fin n) : Prop :=
  e = C.activeEdge i.castSucc ∨ e = C.activeEdge i.succ ∨ e = C.unitEdge i

theorem activeEdge_incident (j : Fin (n + 1)) (i : Fin n) :
    C.Incident (C.activeEdge j) i ↔ j = i.castSucc ∨ j = i.succ := by
  simp [Incident, C.activeEdge_ne_unitEdge, C.activeEdge_injective.eq_iff]

theorem unitEdge_incident (i j : Fin n) : C.Incident (C.unitEdge i) j ↔ i = j := by
  simp [Incident, fun k => (C.activeEdge_ne_unitEdge k i).symm, C.unitEdge_injective.eq_iff]

theorem unitEdge_exposed (i : Fin n) : ∃! j, C.Incident (C.unitEdge i) j := by
  simp only [unitEdge_incident]
  exact ⟨i, rfl, fun _ h => h.symm⟩

theorem activeEdge_boundary_iff (hn : 0 < n) (j : Fin (n + 1)) :
    (∃! i, C.Incident (C.activeEdge j) i) ↔ j = 0 ∨ j = Fin.last n := by
  simp only [activeEdge_incident, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero,
    Fin.val_last]
  constructor
  · rintro ⟨i, _, hu⟩
    by_contra! h
    have hl := congrArg Fin.val (hu ⟨j.val - 1, by omega⟩ (Or.inr (by dsimp; omega)))
    have hr := congrArg Fin.val (hu ⟨j.val, by omega⟩ (Or.inl rfl))
    dsimp at hl hr
    omega
  · rintro (hj | hj)
    · exact ⟨⟨0, hn⟩, Or.inl hj, fun i hi => Fin.ext (by dsimp; omega)⟩
    · exact ⟨⟨n - 1, by omega⟩, Or.inr (by dsimp; omega), fun i hi => Fin.ext (by dsimp; omega)⟩

def graph : SimpleGraph (Vertex n) :=
  SimpleGraph.fromEdgeSet (range C.activeEdge ∪ range C.unitEdge)

theorem adj_active (j : Fin (n + 1)) :
    C.graph.Adj (C.endpoint j false) (C.endpoint j true) :=
  ⟨Or.inl ⟨j, rfl⟩, (C.endpoint_injective j).ne (by decide)⟩

theorem adj_unit (i : Fin n) : C.graph.Adj (C.moving i) (.inr i) :=
  ⟨Or.inr ⟨i, rfl⟩, C.fresh_ne le_rfl _⟩

theorem edgeSet : C.graph.edgeSet = range C.activeEdge ∪ range C.unitEdge := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [graph, SimpleGraph.edgeSet_fromEdgeSet]
    exact fun _ h => h.1
  · rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact C.adj_active j
    · exact C.adj_unit i

theorem connected : C.graph.Connected := by
  have hr (j : Fin (n + 1)) (a : Bool) : C.graph.Reachable (.inl false) (C.endpoint j a) := by
    induction j using Fin.induction with
    | zero =>
      cases a
      · exact .rfl
      · exact (C.adj_active 0).reachable
    | succ i ih =>
      rw [endpoint_succ]
      split
      · subst a
        exact ih.trans (C.adj_unit i).reachable
      · exact ih
  apply C.graph.connected_iff_exists_forall_reachable.mpr
  refine ⟨.inl false, ?_⟩
  rintro (a | i)
  · exact hr 0 a
  · simpa using hr i.succ (C.move i)

def weight : Sym2 (Vertex n) → ℝ := Function.extend C.activeEdge C.L (fun _ => 1)

@[simp] theorem weight_active (j : Fin (n + 1)) : C.weight (C.activeEdge j) = C.L j :=
  C.activeEdge_injective.extend_apply _ _ _

@[simp] theorem weight_unit (i : Fin n) : C.weight (C.unitEdge i) = 1 :=
  Function.extend_apply' _ _ _ (fun ⟨j, h⟩ => C.activeEdge_ne_unitEdge j i h)

theorem one_le_weight (e : Sym2 (Vertex n)) : 1 ≤ C.weight e := by
  by_cases h : ∃ j, C.activeEdge j = e
  · obtain ⟨j, rfl⟩ := h
    rw [weight_active]
    linarith only [(C.hL j).1, large_R C.hb]
  · exact (Function.extend_apply' C.L (fun _ => (1 : ℝ)) e h).ge

theorem face_weights (i : Fin n) :
    C.weight s(C.held i, C.moving i) = dist (C.face i).old 0 ∧
    C.weight s(C.held i, .inr i) = dist (C.face i).fresh 0 ∧
    C.weight s(C.moving i, .inr i) = dist (C.face i).old (C.face i).fresh := by
  rw [← C.activeEdge_castSucc i, ← C.activeEdge_succ i, weight_active, weight_active,
    (C.face_lengths i).1, (C.face_lengths i).2, (C.face i).exposed_edge.1]
  exact ⟨rfl, rfl, C.weight_unit i⟩

variable (P : Core b (n + 1))

def initialCap : FanCap b := ⟨P.L 0, P.hb, P.hL _⟩
def finalCap : FanCap b := ⟨P.L (Fin.last _), P.hb, P.hL _⟩

theorem cap_fits :
    let A := P.initialCap
    let B := P.finalCap
    let F := P.face 0
    let G := P.face (Fin.last n)
    dist (A.point A.J) 0 = dist F.old 0 ∧
    dist (B.point B.J) 0 = dist G.fresh 0 ∧
    ∠ (0 : Point) (A.point (A.J - 1)) (A.point A.J) + ∠ (0 : Point) F.fresh F.old < π ∧
    ∠ (0 : Point) (B.point (B.J - 1)) (B.point B.J) + ∠ (0 : Point) G.old G.fresh < π := by
  dsimp only
  rw [FanCap.dist_base, FanCap.dist_base, (P.face_lengths 0).1, (P.face_lengths _).2,
    FanCap.base_opposite, FanCap.base_opposite, (P.face 0).triangle_angles.2.2,
    (P.face (Fin.last n)).triangle_angles.2.1]
  exact ⟨rfl, rfl, (P.initialCap.core_hinges (P.face 0).hL (P.face 0).ht).1,
    (P.finalCap.core_hinges (P.face (Fin.last n)).hL (P.face (Fin.last n)).ht).2⟩

theorem capped_vertex_count_lt :
    Fintype.card (Vertex (n + 1)) + (P.initialCap.J - 1) + (P.finalCap.J - 1) < vertexLimit b := by
  rw [card_vertex]
  exact P.initialCap.capped_vertex_count_lt P.finalCap P.hn

end Core

end DelaunayDirect.WeakPrice.UnitPolygon
