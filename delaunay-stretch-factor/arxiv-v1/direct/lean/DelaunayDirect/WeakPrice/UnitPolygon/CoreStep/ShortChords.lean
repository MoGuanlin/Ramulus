module

public import DelaunayDirect.WeakPrice.UnitPolygon.CoreStep.Development

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Core

open SimpleGraph

variable {b n m : ℕ} (C : Core b n) {x y : Vertex n}

def LiftBound (b : ℕ) : Prop :=
  ∀ {n : ℕ} (C : Core b n) (x y : Vertex n) (D : ℝ),
    C.InteriorLift x y D → C.d_G x y ≤ 2 * D

def side : Vertex n → Bool := Sum.elim id C.move

@[simp] theorem side_endpoint (j : Fin (n + 1)) (a : Bool) : C.side (C.endpoint j a) = a := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [endpoint_succ]
    split
    · subst a; rfl
    · exact ih

@[simp] theorem side_moving (i : Fin n) : C.side (C.moving i) = C.move i :=
  C.side_endpoint _ _

theorem birth_moving_lt (i : Fin n) : birth (C.moving i) < i.val + 1 :=
  Nat.lt_succ_of_le (C.birth_endpoint_le i.castSucc (C.move i))

theorem birth_endpoint_mono (a : Bool) : Monotone (fun j => birth (C.endpoint j a)) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  rw [endpoint_succ]
  split
  · exact (C.birth_endpoint_le i.castSucc a).trans (Nat.le_succ _)
  · exact le_rfl

private theorem birth_after_move {i j : Fin n} (hij : i < j) (h : C.move i = C.move j) :
    i.val + 1 ≤ birth (C.moving j) := by
  have hle := C.birth_endpoint_mono (C.move i) (show i.succ ≤ j.castSucc from hij)
  dsimp only at hle
  rw [endpoint_move, h] at hle
  exact hle

theorem moving_injective : Function.Injective C.moving := by
  have ne {i j : Fin n} (hij : i < j) (he : C.moving i = C.moving j) : False := by
    have hs : C.move i = C.move j := by simpa only [side_moving] using congrArg C.side he
    have hb := C.birth_after_move hij hs
    rw [← he] at hb
    exact (C.birth_moving_lt i).not_ge hb
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => ne h he.symm) (le_of_not_gt fun h => ne h he)

theorem consecutive_moves {i j : Fin n} (h : C.moving j = .inr i) :
    i < j ∧ C.move i = C.move j ∧
      ∀ k, i < k → k < j → C.move k ≠ C.move i ∧ C.held k = .inr i := by
  have hs : C.move i = C.move j := (congrArg C.side h).symm.trans (C.side_moving j)
  have hb := C.birth_moving_lt j
  rw [h] at hb
  refine ⟨Nat.lt_of_succ_lt_succ hb, hs, ?_⟩
  intro k hik hkj
  have hn : C.move k ≠ C.move i := by
    intro he
    have hk := C.birth_after_move hkj (he.trans hs)
    rw [h] at hk
    exact hik.not_ge (Nat.le_of_succ_le_succ hk)
  have he : (!C.move k) = C.move i := (show ∀ a c : Bool, a ≠ c → (!a) = c by decide) _ _ hn
  have lo := C.birth_endpoint_mono (C.move i) (show i.succ ≤ k.castSucc from hik)
  have hi := C.birth_endpoint_mono (C.move j) (Fin.strictMono_castSucc hkj).le
  dsimp only at lo hi
  rw [endpoint_move] at lo
  rw [show C.endpoint j.castSucc (C.move j) = .inr i from h, ← hs] at hi
  refine ⟨hn, ?_⟩
  rw [held, he]
  have eq := le_antisymm hi lo
  generalize C.endpoint k.castSucc (C.move i) = v at eq ⊢
  cases v with
  | inl => simp [birth] at eq
  | inr l => simpa [birth, Fin.ext_iff] using eq

structure BoundaryArc (x y : Vertex n) (m : ℕ) where
  vertex : Fin (m + 1) → Vertex n
  step : Fin m → Fin n
  start : vertex 0 = x
  finish : vertex (Fin.last m) = y
  old : ∀ k, vertex k.castSucc = C.moving (step k)
  fresh : ∀ k, vertex k.succ = .inr (step k)

namespace BoundaryArc

variable {C} (A : C.BoundaryArc x y m)

theorem side_vertex (k : Fin (m + 1)) : C.side (A.vertex k) = C.side x := by
  induction k using Fin.induction with
  | zero => rw [A.start]
  | succ k ih =>
    rw [A.old, side_moving] at ih
    rw [A.fresh]
    exact ih

theorem move_step (k : Fin m) : C.move (A.step k) = C.side x := by
  rw [← C.side_moving, ← A.old, A.side_vertex]

theorem birth_strictMono : StrictMono (fun k => birth (A.vertex k)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro k
  rw [A.old, A.fresh]
  exact C.birth_moving_lt _

theorem step_strictMono : StrictMono A.step := by
  intro i j hij
  have h := A.birth_strictMono (Fin.strictMono_succ hij)
  dsimp only at h
  rw [A.fresh, A.fresh] at h
  exact Nat.lt_of_succ_lt_succ h

theorem consecutive {k l : Fin m} (h : k.succ = l.castSucc) :
    C.moving (A.step l) = .inr (A.step k) := by
  rw [← A.old, ← h, A.fresh]

theorem adj_one (U : C.BoundaryArc x y 1) : C.graph.Adj x y := by
  have h := C.adj_unit (U.step 0)
  rw [← U.old, ← U.fresh] at h
  change C.graph.Adj (U.vertex 0) (U.vertex (Fin.last 1)) at h
  rwa [U.start, U.finish] at h

end BoundaryArc

theorem short_walk_unit (w : C.graph.Walk x y) (hw : C.walkLength w < R b) :
    ∀ e ∈ w.edges, ∃ i, e = C.unitEdge i := by
  intro e he
  have h : e ∈ C.graph.edgeSet := w.edges_subset_edgeSet he
  rw [edgeSet] at h
  rcases h with ⟨j, rfl⟩ | ⟨i, rfl⟩
  · have hle : C.weight (C.activeEdge j) ≤ C.walkLength w := by
      apply List.single_le_sum _ _ (List.mem_map_of_mem he)
      intro a ha
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp ha
      exact C.weighted.nonneg f
    rw [weight_active] at hle
    exact (hw.not_ge ((C.hL j).1.trans hle)).elim
  · exact ⟨i, rfl⟩

theorem unit_walkLength (w : C.graph.Walk x y)
    (hu : ∀ e ∈ w.edges, ∃ i, e = C.unitEdge i) : C.walkLength w = w.length := by
  change (w.edges.map C.weight).sum = _
  rw [List.sum_eq_length_nsmul _ 1, List.length_map, w.length_edges, nsmul_eq_mul, mul_one]
  intro a ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨i, rfl⟩ := hu e he
  exact C.weight_unit i

def TracesArc (w : C.graph.Walk x y) : Prop :=
  ∃ A : C.BoundaryArc x y w.length, ∀ k, A.vertex k = w.getVert k.val

private def Forward (x y : Vertex n) : Prop := ∃ i, x = C.moving i ∧ y = .inr i

private theorem arc_of_forward (w : C.graph.Walk x y)
    (h : ∀ k < w.length, C.Forward (w.getVert k) (w.getVert (k + 1))) :
    C.TracesArc w := by
  choose step hstep using fun k : Fin w.length => h k.val k.isLt
  exact ⟨⟨fun k => w.getVert k.val, step, w.getVert_zero, w.getVert_length,
    fun k => (hstep k).1, fun k => (hstep k).2⟩, fun _ => rfl⟩

theorem unit_path_arc (w : C.graph.Walk x y) (hp : w.IsPath)
    (hu : ∀ e ∈ w.edges, ∃ i, e = C.unitEdge i) :
    C.TracesArc w ∨ C.TracesArc w.reverse := by
  let f (k : ℕ) := C.Forward (w.getVert k) (w.getVert (k + 1))
  have step (k) (hk : k < w.length) : f k ∨ C.Forward (w.getVert (k + 1)) (w.getVert k) := by
    obtain ⟨i, hi⟩ := hu _ (w.mk_mem_edges_iff_exists.mpr ⟨k, hk, rfl⟩)
    rcases Sym2.eq_iff.mp hi with h | h
    · exact Or.inl ⟨i, h⟩
    · exact Or.inr ⟨i, h.2, h.1⟩
  have same (k) (hk : k + 1 < w.length) : f (k + 1) ↔ f k := by
    have ne : w.getVert k ≠ w.getVert (k + 2) := by
      intro he
      have := hp.getVert_injOn (show k ≤ w.length by omega) (show k + 2 ≤ w.length from hk) he
      omega
    constructor
    · rintro ⟨i, hi, hi'⟩
      refine (step k (by omega)).resolve_right ?_
      rintro ⟨j, hj, hj'⟩
      obtain rfl := C.moving_injective (hi.symm.trans hj)
      exact ne (hj'.trans hi'.symm)
    · rintro ⟨i, hi, hi'⟩
      refine (step _ hk).resolve_right ?_
      rintro ⟨j, hj, hj'⟩
      obtain rfl := Sum.inr.inj (hi'.symm.trans hj')
      exact ne (hi.trans hj.symm)
  have uniform (k) (hk : k < w.length) : f k ↔ f 0 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (same k hk).trans (ih (by omega))
  by_cases h : f 0
  · exact Or.inl (C.arc_of_forward w fun k hk => (uniform k hk).mpr h)
  right
  apply C.arc_of_forward w.reverse
  intro k hk
  rw [Walk.length_reverse] at hk
  rw [Walk.getVert_reverse, Walk.getVert_reverse]
  have hl : w.length - (k + 1) < w.length := by omega
  rw [show w.length - k = w.length - (k + 1) + 1 by omega]
  exact (step _ hl).resolve_left (fun hf => h ((uniform _ hl).mp hf))

theorem short_chord_arc (bound : LiftBound b) {D : ℝ} (h : C.InteriorLift x y D)
    (hD : D < R b / 100) :
    ∃ m : ℕ, 0 < m ∧ C.d_G x y = m ∧ (m : ℝ) ≤ 2 * D ∧
      (Nonempty (C.BoundaryArc x y m) ∨ Nonempty (C.BoundaryArc y x m)) := by
  obtain ⟨w, hw⟩ := C.exists_shortest_path x y
  have hle := bound C x y D h
  have hu := C.short_walk_unit w.val (hw.trans_lt (by linarith only [hle, hD, R_pos b]))
  have hm := hw.symm.trans (C.unit_walkLength w.val hu)
  refine ⟨w.val.length, Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne h.1),
    hm, hm.ge.trans hle, ?_⟩
  rcases C.unit_path_arc w.val w.property hu with ⟨A, _⟩ | ⟨A, _⟩
  · exact Or.inl ⟨A⟩
  · right
    rw [← w.val.length_reverse]
    exact ⟨A⟩

theorem d_I_comm (x y : Vertex n) : C.d_I x y = C.d_I y x := by
  unfold d_I Faces.d_I
  apply congrArg sInf
  ext D
  exact ⟨fun r => Faces.Route.symm r, fun r => Faces.Route.symm r⟩

theorem InteriorLift.symm {C : Core b n} {D : ℝ} (h : C.InteriorLift x y D) :
    C.InteriorLift y x D :=
  ⟨h.1.symm, (C.d_I_comm y x).trans h.2.1, h.2.2.symm⟩

theorem short_chord_cases (bound : LiftBound b) {V D : ℝ} (hV : 1 ≤ V)
    (h : C.InteriorLift x y D) (hD : D < R b / 100) :
    C.d_G x y ≤ V * D ∨
      ∃ (u v : Vertex n) (m : ℕ), s(u, v) = s(x, y) ∧ C.InteriorLift u v D ∧
        ¬ C.graph.Adj u v ∧ 2 ≤ m ∧ C.d_G x y = m ∧ (m : ℝ) ≤ 2 * D ∧
        Nonempty (C.BoundaryArc u v m) := by
  by_cases ha : C.graph.Adj x y
  · exact Or.inl (C.single_edge hV ha h.2.2.travel)
  right
  obtain ⟨m, hm, hg, hle, arcs⟩ := C.short_chord_arc bound h hD
  have htwo : 2 ≤ m := by
    by_contra! hlt
    obtain rfl : m = 1 := by omega
    rcases arcs with ⟨⟨A⟩⟩ | ⟨⟨A⟩⟩
    · exact ha A.adj_one
    · exact ha A.adj_one.symm
  rcases arcs with a | a
  · exact ⟨x, y, m, rfl, h, ha, htwo, hg, hle, a⟩
  · exact ⟨y, x, m, Sym2.eq_swap, h.symm, fun e => ha e.symm, htwo, hg, hle, a⟩

end DelaunayDirect.WeakPrice.UnitPolygon.Core
