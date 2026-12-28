module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryTriangle
public import DelaunayDirect.WeakPrice.Equivalence.AuxiliarySupremum

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Real Set EuclideanGeometry DevelopedTriangle SegmentNormalization

variable {S T : ℂ} {n : ℕ}

structure TrianglePath (S T : ℂ) (n : ℕ) where
  ne : S ≠ T
  face : Fin (n + 1) → Affine.Triangle ℝ ℂ
  start : Fin 3
  finish : Fin 3
  source : (face 0).points start = S
  target : (face (Fin.last n)).points finish = T
  exitOrder : Fin n → Equiv.Perm (Fin 3)
  entryOrder : Fin n → Equiv.Perm (Fin 3)
  shared : ∀ j k, k ≠ 2 →
    (face j.succ).points (entryOrder j k) = (face j.castSucc).points (exitOrder j k)
  u : Fin n → ℝ
  ordered : StrictMono u
  crossing : ∀ j, TransverseCrossing S T ((face j.castSucc).points (exitOrder j 0))
    ((face j.castSucc).points (exitOrder j 1)) (u j)

namespace TrianglePath

variable (P : TrianglePath S T n)

def hingeAngle (t : Affine.Triangle ℝ ℂ) (e : Equiv.Perm (Fin 3)) : ℝ :=
  ∠ (t.points (e 0)) (t.points (e 2)) (t.points (e 1))

def Legal : Prop := ∀ j, hingeAngle (P.face j.castSucc) (P.exitOrder j) +
  hingeAngle (P.face j.succ) (P.entryOrder j) ≤ π

theorem shared_pair (j : Fin n) :
    s((P.face j.succ).points (P.entryOrder j 0), (P.face j.succ).points (P.entryOrder j 1)) =
    s((P.face j.castSucc).points (P.exitOrder j 0),
      (P.face j.castSucc).points (P.exitOrder j 1)) := by
  rw [P.shared j 0 (by decide), P.shared j 1 (by decide)]

def cut : Fin (n + 2) → Option Separator :=
  Fin.cons (α := fun _ => Option Separator) none
    (Fin.snoc (α := fun _ => Option Separator) (fun j => some (P.crossing j).separator) none)

@[simp] theorem cut_zero : P.cut 0 = none := by rw [cut, Fin.cons_zero]

@[simp] theorem cut_last : P.cut (Fin.last _) = none := by
  rw [cut, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

theorem cut_internal (j : Fin n) :
    P.cut j.castSucc.succ = some (P.crossing j).separator := by
  rw [cut, Fin.cons_succ, Fin.snoc_castSucc]

theorem cut_none_iff (a : Fin (n + 2)) :
    P.cut a = none ↔ a = 0 ∨ a = Fin.last _ := by
  cases a using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp [Fin.succ_last]
    | cast j => simp only [P.cut_internal, Fin.succ_ne_zero, Fin.succ_eq_last_succ,
        Fin.castSucc_ne_last, reduceCtorEq, or_self]

theorem cut_lt (i : Fin (n + 1)) :
    (P.cut i.castSucc).elim 0 Separator.u < (P.cut i.succ).elim 1 Separator.u := by
  cases i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, P.cut_zero, Option.elim_none]
    cases P.cut (0 : Fin (n + 1)).succ with
    | none => exact zero_lt_one
    | some d => exact d.interior.1
  | succ j =>
    rw [← Fin.succ_castSucc, P.cut_internal, Option.elim_some, TransverseCrossing.separator_u]
    rcases Fin.eq_castSucc_or_eq_last j.succ with ⟨k, hk⟩ | hk
    · rw [hk, P.cut_internal, Option.elim_some, TransverseCrossing.separator_u]
      exact P.ordered (Fin.succ_le_castSucc_iff.mp hk.le)
    · rw [hk, Fin.succ_last, P.cut_last, Option.elim_none]
      exact (P.crossing j).interior.2

def entry (i : Fin (n + 1)) : Incidence (P.face i) S T S (P.cut i.castSucc) := by
  cases i using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, P.cut_zero]
    exact .terminal P.start P.source
  | succ j =>
    rw [← Fin.succ_castSucc, P.cut_internal]
    exact .crossed (P.crossing j) _ _ (P.shared_pair j)

def exit (i : Fin (n + 1)) : Incidence (P.face i) S T T (P.cut i.succ) := by
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, P.cut_last]
    exact .terminal P.finish P.target
  | cast j =>
    rw [P.cut_internal]
    exact .crossed (P.crossing j) (P.exitOrder j 0) (P.exitOrder j 1) rfl

def development : AuxiliaryDevelopment n where
  d := P.cut
  none_iff := P.cut_none_iff
  cell i := DevelopedTriangle.cell (P.face i) P.ne (P.entry i) (P.exit i) (P.cut_lt i)

theorem cell_vertex (i : Fin (n + 1)) (r : Fin 3) :
    (P.development.cell i).vertex r = toUnit S T ((P.face i).points (perm (P.face i) r)) :=
  DevelopedTriangle.cell_vertex _ P.ne (P.entry i) (P.exit i) (P.cut_lt i) r

theorem exitAngle (j : Fin n) :
    P.development.exitAngle j = hingeAngle (P.face j.castSucc) (P.exitOrder j) :=
  (P.exit j.castSucc).oppositeAngle_of_crossing (P.crossing j) (P.cut_internal j)
    (i := P.exitOrder j 0) (j := P.exitOrder j 1) (k := P.exitOrder j 2) rfl
    ((P.exitOrder j).injective.ne (by decide)) ((P.exitOrder j).injective.ne (by decide))

theorem entryAngle (j : Fin n) :
    P.development.entryAngle j = hingeAngle (P.face j.succ) (P.entryOrder j) :=
  (P.entry j.succ).oppositeAngle_of_crossing (P.crossing j) (P.cut_internal j)
    (P.shared_pair j) (k := P.entryOrder j 2)
    ((P.entryOrder j).injective.ne (by decide)) ((P.entryOrder j).injective.ne (by decide))

theorem weaklyLegal_iff : P.development.WeaklyLegal ↔ P.Legal := by
  simp only [AuxiliaryDevelopment.WeaklyLegal, P.exitAngle, P.entryAngle, Legal]

theorem Legal.weaklyLegal {P : TrianglePath S T n} (h : P.Legal) :
    P.development.WeaklyLegal :=
  P.weaklyLegal_iff.mpr h

def vertex (i : Fin (n + 1)) (k : Fin 3) : P.development.boundary.Vertex :=
  P.development.vertexMap i ((perm (P.face i)).symm k)

theorem vertex_injective (i : Fin (n + 1)) : Function.Injective (P.vertex i) :=
  (P.development.vertexMap_injective i).comp (perm (P.face i)).symm.injective

@[simp] theorem vertex_perm (i : Fin (n + 1)) (r : Fin 3) :
    P.vertex i (perm (P.face i) r) = P.development.vertexMap i r := by
  rw [vertex, Equiv.symm_apply_apply]

theorem exists_vertex (x : P.development.boundary.Vertex) : ∃ i k, P.vertex i k = x := by
  obtain ⟨i, r, hr⟩ := P.development.exists_vertexMap x
  exact ⟨i, perm (P.face i) r, (P.vertex_perm i r).trans hr⟩

@[simp] theorem develop_vertex (i : Fin (n + 1)) (k : Fin 3) :
    P.development.develop (P.vertex i k) = toUnit S T ((P.face i).points k) := by
  refine (P.development.develop_vertexMap i _).trans
    ((P.cell_vertex i ((perm (P.face i)).symm k)).trans ?_)
  rw [Equiv.apply_symm_apply]

@[simp] theorem vertex_start : P.vertex 0 P.start = P.development.boundary.source := by
  rw [← (P.entry 0).original_terminal P.development.d_zero P.source, P.vertex_perm]
  exact P.development.vertexMap_source

@[simp] theorem vertex_finish :
    P.vertex (Fin.last n) P.finish = P.development.boundary.target := by
  rw [← (P.exit (Fin.last n)).original_terminal P.development.d_last P.target, P.vertex_perm]
  exact P.development.vertexMap_target

theorem vertex_exit_pair (j : Fin n) :
    s(P.vertex j.castSucc (P.exitOrder j 0), P.vertex j.castSucc (P.exitOrder j 1)) =
      P.development.boundary.joiningSide j := by
  rw [← Sym2.map_mk (P.vertex j.castSucc),
    ← (P.exit j.castSucc).original_pair (P.crossing j) (P.cut_internal j)
      (i := P.exitOrder j 0) (j := P.exitOrder j 1) rfl,
    Sym2.map_mk, P.vertex_perm, P.vertex_perm]
  exact P.development.sideMap_exit j

theorem vertex_entry_pair (j : Fin n) :
    s(P.vertex j.succ (P.entryOrder j 0), P.vertex j.succ (P.entryOrder j 1)) =
      P.development.boundary.joiningSide j := by
  rw [← Sym2.map_mk (P.vertex j.succ),
    ← (P.entry j.succ).original_pair (P.crossing j) (P.cut_internal j) (P.shared_pair j),
    Sym2.map_mk, P.vertex_perm, P.vertex_perm]
  exact P.development.sideMap_entry j

theorem vertex_shared (j : Fin n) (k : Fin 3) (hk : k ≠ 2) :
    P.vertex j.succ (P.entryOrder j k) = P.vertex j.castSucc (P.exitOrder j k) := by
  have h := (P.vertex_entry_pair j).trans (P.vertex_exit_pair j).symm
  rcases Sym2.eq_iff.mp h with ⟨h₀, h₁⟩ | ⟨hs, _⟩
  · have hcase : k = 0 ∨ k = 1 := by omega
    rcases hcase with rfl | rfl
    · exact h₀
    · exact h₁
  · have he := congrArg P.development.develop hs
    rw [P.develop_vertex, P.develop_vertex, P.shared j 0 (by decide)] at he
    have hne := (P.exitOrder j).injective.ne (by decide : (0 : Fin 3) ≠ 1)
    exact (hne ((P.face j.castSucc).independent.injective (toUnit_injective P.ne he))).elim

end TrianglePath

namespace AuxiliaryDevelopment

variable (D : AuxiliaryDevelopment n)

theorem sum_separatorCount :
    ∑ i : Fin (n + 1), AuxiliaryCell.separatorCount (D.d i.castSucc) (D.d i.succ) = 2 * n := by
  simp only [AuxiliaryCell.separatorCount, Finset.sum_add_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i : Fin (n + 1) => (D.d i.succ).isSome.toNat)]
  simp only [Fin.castSucc_zero, Fin.succ_last, ← Fin.succ_castSucc, D.d_zero, D.d_last,
    D.d_internal]
  simp [two_mul]

theorem sum_cell_sizes :
    ∑ i, ((D.cell i).n + 1) = D.boundary.L + D.boundary.U + 2 * n := by
  simp only [← AuxiliaryCell.steps_total, Finset.sum_add_distrib, D.sum_separatorCount]

theorem size_of_triangles (ht : ∀ i, (D.cell i).n = 2) :
    D.boundary.L + D.boundary.U = n + 3 := by
  have h := D.sum_cell_sizes
  simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  omega

end AuxiliaryDevelopment

theorem TrianglePath.boundary_size (P : TrianglePath S T n) :
    P.development.boundary.L + P.development.boundary.U = n + 3 :=
  P.development.size_of_triangles fun _ => rfl

end DelaunayDirect.SaturatedPrice
