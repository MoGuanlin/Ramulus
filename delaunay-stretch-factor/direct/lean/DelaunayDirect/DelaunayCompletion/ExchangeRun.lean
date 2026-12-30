module

public import DelaunayDirect.DelaunayCompletion.ExchangeBoundary

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

open PeriodicSwap SortingRun

variable {ι : Type*} {M : ℕ} {h : ℝ} {β : ℤ → ℝ} {r : ℤ} {w : ι}
  {rs xs ys : List ℤ} {ws us vs : List ι}

namespace IndexedFaces

structure ExchangeState (ι : Type*) where
  faces : Finset (ι × ι × ι)
  V : ℤ → ι
  P : ι → Pt

variable [DecidableEq ι] {s : ExchangeState ι}
  {F G H : Finset (ι × ι × ι)} {P Q R : ι → Pt}

namespace ExchangeState

def attach (s : ExchangeState ι) (M : ℕ) (r : ℤ) (w : ι) : ExchangeState ι where
  faces := s.faces ∪ RhombusAttachment.faces (s.V r) (s.V (r + 1)) (s.V (r + 2)) w
  V := replaceVertex M r w s.V
  P := LiftedBoundary.placeVertex r w s.V s.P

def run (s : ExchangeState ι) (M : ℕ) (rs : List ℤ) (ws : List ι) : ExchangeState ι :=
  (rs.zip ws).foldl (fun t p => t.attach M p.1 p.2) s

@[simp] theorem run_nil : s.run M [] [] = s := rfl

theorem run_cons :
    s.run M (r :: rs) (w :: ws) = (s.attach M r w).run M rs ws := rfl

theorem run_append (len : us.length = xs.length) :
    s.run M (xs ++ ys) (us ++ vs) = (s.run M xs us).run M ys vs := by
  rw [run, List.zip_append len.symm, List.foldl_append]
  rfl

end ExchangeState

structure Retains (G : Finset (ι × ι × ι)) (Q : ι → Pt)
    (F : Finset (ι × ι × ι)) (P : ι → Pt) : Prop where
  subset : F ⊆ G
  positions : Set.EqOn Q P (vertices F)
  old_simplex_iff : ∀ a ⊆ vertices F, a ∈ simplices G ↔ a ∈ simplices F

namespace Retains

theorem refl (F : Finset (ι × ι × ι)) (P : ι → Pt) : Retains F P F P :=
  ⟨Finset.Subset.refl _, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

theorem vertices_subset (e : Retains G Q F P) : vertices F ⊆ vertices G :=
  Finset.biUnion_subset_biUnion_of_subset_left corners e.subset

theorem trans (d : Retains H R G Q) (e : Retains G Q F P) : Retains H R F P :=
  ⟨e.subset.trans d.subset,
    (d.positions.mono (Finset.coe_subset.mpr e.vertices_subset)).trans e.positions,
    fun a ha => (d.old_simplex_iff a (ha.trans e.vertices_subset)).trans (e.old_simplex_iff a ha)⟩

end Retains

structure FreshIndices (F : Finset (ι × ι × ι)) (rs : List ℤ) (ws : List ι) : Prop where
  length_eq : ws.length = rs.length
  nodup : ws.Nodup
  outside : ∀ i ∈ ws, i ∉ vertices F

theorem exists_freshIndices [Infinite ι] (F : Finset (ι × ι × ι)) (rs : List ℤ) :
    ∃ ws, FreshIndices F rs ws := by
  obtain ⟨t, ht, hc⟩ := (vertices F).finite_toSet.infinite_compl.exists_subset_card_eq rs.length
  exact ⟨t.toList, t.length_toList.trans hc, t.nodup_toList,
    fun _ hi => ht (Finset.mem_toList.mp hi)⟩

structure ExchangeRun (s : ExchangeState ι) (M : ℕ) (h : ℝ) (β : ℤ → ℝ)
    (rs : List ℤ) (ws : List ι) : Prop where
  initial : LiftedBoundary s.faces M s.V s.P h β
  strict : Strict M β rs
  fresh : FreshIndices s.faces rs ws

namespace ExchangeRun

theorem attachment (e : ExchangeRun s M h β (r :: rs) (w :: ws)) :
    RhombusAttachment s.faces (s.V r) (s.V (r + 1)) (s.V (r + 2)) w :=
  e.initial.boundary.attachment (e.fresh.outside w List.mem_cons_self) r

theorem tail (e : ExchangeRun s M h β (r :: rs) (w :: ws)) :
    ExchangeRun (s.attach M r w) M h (exchange M r β) rs ws := by
  obtain ⟨hi, ht⟩ := strict_cons.mp e.strict
  obtain ⟨hn, hd⟩ := List.nodup_cons.mp e.fresh.nodup
  refine ⟨(e.initial.attach_fresh hi e.attachment.fresh).2, ht,
    Nat.succ.inj e.fresh.length_eq, hd, ?_⟩
  intro i hmem
  rw [ExchangeState.attach, e.attachment.vertices_union_faces, Finset.mem_insert]
  exact not_or.mpr ⟨fun he => hn (he ▸ hmem), e.fresh.outside i (List.mem_cons_of_mem w hmem)⟩

section Iteration

variable (e : ExchangeRun s M h β rs ws)
include e

theorem attach_induction {A : ExchangeState ι → (ℤ → ℝ) → Prop}
    (base : A s β)
    (step : ∀ (t : ExchangeState ι) (γ : ℤ → ℝ) (k : ℤ) (i : ι),
      LiftedBoundary t.faces M t.V t.P h γ → Inversion γ k (k + 1) →
      RhombusAttachment t.faces (t.V k) (t.V (k + 1)) (t.V (k + 2)) i →
      A t γ → A (t.attach M k i) (exchange M k γ)) :
    A (s.run M rs ws) (replay M β rs) := by
  induction rs generalizing s β ws with
  | nil =>
    have hw : ws = [] := List.length_eq_zero_iff.mp e.fresh.length_eq
    subst ws
    exact base
  | cons r rs ih =>
    cases ws with
    | nil => exact (Nat.succ_ne_zero _ e.fresh.length_eq.symm).elim
    | cons w ws =>
      exact ih e.tail (step s β r w e.initial (strict_cons.mp e.strict).1 e.attachment base)

theorem liftedBoundary :
    let t := s.run M rs ws
    LiftedBoundary t.faces M t.V t.P h (replay M β rs) :=
  e.attach_induction (A := fun t γ => LiftedBoundary t.faces M t.V t.P h γ)
    e.initial fun _ _ _ _ c hi a _ => (c.attach_fresh hi a.fresh).2

theorem retains : Retains (s.run M rs ws).faces (s.run M rs ws).P s.faces s.P := by
  apply e.attach_induction (A := fun t _ => Retains t.faces t.P s.faces s.P) (Retains.refl _ _)
  intro t γ k i c hi a prev
  exact Retains.trans ⟨a.retain_faces.1, (c.attach_fresh hi a.fresh).1,
    fun _ ha => a.old_simplex_iff ha⟩ prev

theorem counts :
    let t := s.run M rs ws
    vertices t.faces = vertices s.faces ∪ ws.toFinset ∧
      (vertices t.faces).card = (vertices s.faces).card + rs.length ∧
      t.faces.card = s.faces.card + 2 * rs.length := by
  induction rs generalizing s β ws with
  | nil =>
    have hw : ws = [] := List.length_eq_zero_iff.mp e.fresh.length_eq
    simp [hw]
  | cons r rs ih =>
    cases ws with
    | nil => exact (Nat.succ_ne_zero _ e.fresh.length_eq.symm).elim
    | cons w ws =>
      obtain ⟨hv, hn, hf⟩ := ih e.tail
      dsimp only
      rw [ExchangeState.run_cons, hn, hv, hf, ExchangeState.attach,
        e.attachment.card_vertices_union_faces, e.attachment.vertices_union_faces,
        e.attachment.card_union_faces, List.toFinset_cons, Finset.insert_union_comm,
        List.length_cons]
      exact ⟨rfl, by omega, by omega⟩

theorem ncard_exposed :
    {p : ι × ι | Exposed (s.run M rs ws).faces p.1 p.2}.ncard = M := by
  rw [← e.liftedBoundary.boundary.sides.ncard_eq, Set.ncard_coe_finset, Int.card_Ico]
  simp

end Iteration

theorem split (e : ExchangeRun s M h β (xs ++ ys) (us ++ vs)) (len : us.length = xs.length) :
    ExchangeRun s M h β xs us ∧
      ExchangeRun (s.run M xs us) M h (replay M β xs) ys vs := by
  obtain ⟨hx, hy⟩ := strict_append.mp e.strict
  obtain ⟨hu, hv, hd⟩ := List.nodup_append.mp e.fresh.nodup
  have first : ExchangeRun s M h β xs us :=
    ⟨e.initial, hx, len, hu, fun i hi => e.fresh.outside i (List.mem_append_left _ hi)⟩
  have hlen := e.fresh.length_eq
  rw [List.length_append, List.length_append, len, Nat.add_right_inj] at hlen
  refine ⟨first, first.liftedBoundary, hy, hlen, hv, ?_⟩
  intro i hi
  rw [first.counts.1, Finset.mem_union, List.mem_toFinset]
  exact not_or.mpr ⟨e.fresh.outside i (List.mem_append_right _ hi), fun hu => hd i hu i hi rfl⟩

theorem retains_prefix (e : ExchangeRun s M h β (xs ++ ys) (us ++ vs))
    (len : us.length = xs.length) :
    let t := s.run M (xs ++ ys) (us ++ vs)
    let u := s.run M xs us
    Retains t.faces t.P u.faces u.P := by
  dsimp only
  rw [ExchangeState.run_append len]
  exact (e.split len).2.retains

theorem placed (e : ExchangeRun s M h β (xs ++ r :: ys) (us ++ w :: vs))
    (len : us.length = xs.length) :
    let t := s.run M (xs ++ r :: ys) (us ++ w :: vs)
    let V := (s.run M xs us).V
    RhombusAttachment.faces (V r) (V (r + 1)) (V (r + 2)) w ⊆ t.faces ∧
      t.P w = t.P (V r) + t.P (V (r + 2)) - t.P (V (r + 1)) := by
  intro t V
  let u := s.run M xs us
  let v := u.attach M r w
  have rest := (e.split len).2
  have keep : Retains t.faces t.P v.faces v.P := by
    dsimp only [t]
    rw [ExchangeState.run_append len, ExchangeState.run_cons]
    exact rest.tail.retains
  have a := rest.attachment
  have hw : w ∈ vertices v.faces := by
    dsimp only [v, u, ExchangeState.attach]
    rw [a.vertices_union_faces]
    exact Finset.mem_insert_self _ _
  have old := (e.retains_prefix len).positions
  refine ⟨Finset.subset_union_right.trans keep.subset, ?_⟩
  rw [keep.positions hw, old a.first.ends.1, old a.second.ends.2, old a.first.ends.2]
  exact Function.update_self _ _ _

end ExchangeRun

structure SortedBoundary (F : Finset (ι × ι × ι)) (P : ι → Pt) (b M : ℕ)
    (h : ℝ) (β : ℤ → ℝ) (rs : List ℤ) (t : ExchangeState ι) : Prop where
  lifted : LiftedBoundary t.faces M t.V t.P h (replay M β rs)
  monotone : Monotone (replay M β rs)
  retains : Retains t.faces t.P F P
  boundary_size : {p : ι × ι | Exposed t.faces p.1 p.2}.ncard = M
  vertex_count : (vertices t.faces).card = (vertices F).card + M - b + (Inversion.classes M β).ncard
  vertex_bound : (vertices t.faces).card ≤ (vertices F).card + M + M ^ 2

end IndexedFaces

open IndexedFaces

namespace CapFamily

variable [DecidableEq ι] {F : Finset (ι × ι × ι)} {P : ι → Pt}
  {b : ℕ} {D : CapBoundary b} {m : ℤ → ℕ} {φ : ℤ → ℝ} {ha : D.Admissible h m φ}
  {f : ℤ → ℕ → ι}

def cappedState (F : Finset (ι × ι × ι)) (b : ℕ) (m : ℤ → ℕ) (f : ℤ → ℕ → ι)
    (P : ι → Pt) : ExchangeState ι :=
  ⟨capped F (Finset.Ico (0 : ℤ) b) m f, boundaryVertex b m f, P⟩

namespace Positioned

variable (place : Positioned ha f P) (join : MatchingEndpoints b m f)
  (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
  (cover : ∀ x y, Exposed F x y → (x, y) ∈ (Finset.Ico (0 : ℤ) b).image (base m f))
include place join c cover

theorem exchangeRun (strict : Strict (start m b) (initialArg b m D.α φ) rs)
    (fresh : FreshIndices (capped F (Finset.Ico (0 : ℤ) b) m f) rs ws) :
    ExchangeRun (cappedState F b m f P) (start m b) h (initialArg b m D.α φ) rs ws :=
  ⟨place.liftedBoundary join c cover, strict, fresh⟩

theorem formula_five (done : Complete (start m b) (initialArg b m D.α φ) rs)
    (fresh : FreshIndices (capped F (Finset.Ico (0 : ℤ) b) m f) rs ws) :
    let M := start m b
    let I := (Inversion.classes M (initialArg b m D.α φ)).ncard
    let t := (cappedState F b m f P).run M rs ws
    (vertices t.faces).card = (vertices F).card + M - b + I ∧
      (vertices t.faces).card ≤ (vertices F).card + M + M ^ 2 := by
  intro M I t
  have hb : 2 * b ≤ M := by simpa [M, start, Int.card_Ico] using c.two_mul_card_le
  have hi : I ≤ M ^ 2 := by
    rw [sq]
    exact ha.initial_inversion_count.2.trans (Nat.mul_le_mul_left M (Nat.sub_le M 1))
  have caps : (vertices (cappedState F b m f P).faces).card = (vertices F).card + (M - b) :=
    (c.one_period cover).2
  have inc := (place.exchangeRun join c cover done.strict fresh).counts.2.1
  rw [caps, done.length_eq, ← Nat.add_sub_assoc (show b ≤ M by omega)] at inc
  exact ⟨inc, inc.le.trans (Nat.add_le_add (Nat.sub_le _ _) hi)⟩

theorem sorted_boundary (done : Complete (start m b) (initialArg b m D.α φ) rs)
    (fresh : FreshIndices (capped F (Finset.Ico (0 : ℤ) b) m f) rs ws) :
    let M := start m b
    SortedBoundary F P b M h (initialArg b m D.α φ) rs ((cappedState F b m f P).run M rs ws) := by
  have e := place.exchangeRun join c cover done.strict fresh
  have keep : Retains (cappedState F b m f P).faces P F P :=
    ⟨subset_capped, fun _ _ => rfl, fun _ hs => c.old_simplex_capped_iff (Finset.Subset.refl _) hs⟩
  obtain ⟨he, hl⟩ := place.formula_five join c cover done fresh
  exact ⟨e.liftedBoundary, done.monotone, e.retains.trans keep, e.ncard_exposed, he, hl⟩

theorem scan_sorted_boundary [Infinite ι] :
    let M := start m b
    let β := initialArg b m D.α φ
    let rs := scanSlots M β (M * (M - 1))
    let s := cappedState F b m f P
    ∃ ws, FreshIndices s.faces rs ws ∧ SortedBoundary F P b M h β rs (s.run M rs ws) := by
  intro M β rs s
  obtain ⟨ws, fresh⟩ := exists_freshIndices s.faces rs
  exact ⟨ws, fresh, place.sorted_boundary join c cover ha.sorting_run.2.1 fresh⟩

end Positioned
end CapFamily
end DelaunayDirect.DelaunayCompletion
