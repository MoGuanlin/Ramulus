module

public import DelaunayDirect.DelaunayCompletion.ExchangeRunSigns
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces

variable {ι A : Type*} {F : Finset (ι × ι × ι)} {t : ι × ι × ι}
  {M : ℕ} {V : ℤ → ι} {P : ι → Pt} {h : ℝ} {β : ℤ → ℝ}

theorem CyclicBoundary.sum_steps [AddCommGroup A] (c : CyclicBoundary F M V)
    (p : ι → A) (r : ℤ) :
    ∑ i ∈ Finset.range M, (p (V (r + i + 1)) - p (V (r + i))) = 0 := by
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc,
    c.periodic r, sub_self] using Finset.sum_range_sub (fun i : ℕ => p (V (r + i))) M

theorem LiftedBoundary.sum_vectors (c : LiftedBoundary F M V P h β) (r : ℤ) :
    ∑ i ∈ Finset.range M, h • unitDir (β (r + i)) = 0 := by
  simpa only [c.vector] using c.boundary.sum_steps P r

theorem LiftedBoundary.sum_unitDir (c : LiftedBoundary F M V P h β) (r : ℤ) :
    ∑ i ∈ Finset.range M, unitDir (β (r + i)) = 0 := by
  have hs := c.sum_vectors r
  rw [← Finset.smul_sum, smul_eq_zero] at hs
  exact hs.resolve_left c.step_pos.ne'

theorem FaceSigns.incident_ne {a b z : ι} (s : FaceSigns F P) (hz : Incident F a b z) :
    a ≠ b := fun he => ne_of_orient_ne_zero (s.incident_pos hz).ne' (congrArg P he)

section Sides

variable [DecidableEq ι] {e : ι × ι}

def faceSides (t : ι × ι × ι) : Finset (ι × ι) :=
  {(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)}

def directedSides (F : Finset (ι × ι × ι)) : Finset (ι × ι) := F.biUnion faceSides

theorem mem_faceSides : e ∈ faceSides t ↔ Traverses t e.1 e.2 := by
  obtain ⟨a, b⟩ := e
  simp only [faceSides, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Traverses, eq_comm]

theorem mem_directedSides : e ∈ directedSides F ↔ ∃ t ∈ F, Traverses t e.1 e.2 := by
  simp only [directedSides, Finset.mem_biUnion, mem_faceSides]

theorem UniqueTraversals.disjoint_faceSides (u : UniqueTraversals F) :
    (F : Set (ι × ι × ι)).PairwiseDisjoint faceSides := by
  intro t ht v hv hne
  exact Finset.disjoint_left.mpr fun _ he he' =>
    hne (u ht hv (mem_faceSides.mp he) (mem_faceSides.mp he'))

theorem UniqueTraversals.exposed_iff_mem (u : UniqueTraversals F) (e : ι × ι) :
    Exposed F e.1 e.2 ↔ e ∈ directedSides F ∧ e.swap ∉ directedSides F := by
  rw [mem_directedSides, mem_directedSides]
  constructor
  · intro ex
    exact ⟨ex.unique.exists, fun ⟨t, ht, he⟩ => ex.no_reverse t ht he⟩
  · rintro ⟨⟨t, ht, he⟩, hn⟩
    exact ⟨⟨t, ⟨ht, he⟩, fun _ hv => u hv.1 ht hv.2 he⟩, fun v hv hr => hn ⟨v, hv, hr⟩⟩

theorem FaceSigns.sum_directedSides [AddCommMonoid A] (s : FaceSigns F P) (f : ι → ι → A) :
    ∑ e ∈ directedSides F, f e.1 e.2 =
      ∑ t ∈ F, (f t.1 t.2.1 + f t.2.1 t.2.2 + f t.2.2 t.1) := by
  rw [directedSides, Finset.sum_biUnion s.unique.disjoint_faceSides]
  refine Finset.sum_congr rfl ?_
  rintro ⟨a, b, z⟩ ht
  have hz : Incident F a b z := Or.inl ht
  simp [faceSides, s.incident_ne hz, s.incident_ne hz.rotate,
    (s.incident_ne hz.rotate.rotate).symm, add_assoc]

theorem FaceSigns.sum_internal [AddCommGroup A] (s : FaceSigns F P) (f : ι → ι → A)
    (rev : ∀ a b, f a b = -f b a) :
    ∑ e ∈ directedSides F with e.swap ∈ directedSides F, f e.1 e.2 = 0 := by
  refine Finset.sum_involution (fun e _ => e.swap) ?_ ?_ ?_ (fun e _ => e.swap_swap)
  · intro e _
    exact eq_neg_iff_add_eq_zero.mp (rev e.1 e.2)
  · intro e he _ heq
    obtain ⟨v, hv, tr⟩ := mem_directedSides.mp (Finset.mem_filter.mp he).1
    obtain ⟨_, hz⟩ := tr.incident hv
    exact s.incident_ne hz (congrArg Prod.snd heq)
  · intro e he
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨h₂, by rwa [Prod.swap_swap]⟩

theorem CyclicBoundary.sum_unpaired [AddCommMonoid A] (c : CyclicBoundary F M V)
    (u : UniqueTraversals F) (f : ι → ι → A) (r : ℤ) :
    ∑ i ∈ Finset.range M, f (V (r + i)) (V (r + i + 1)) =
      ∑ e ∈ directedSides F with e.swap ∉ directedSides F, f e.1 e.2 := by
  have eq : (↑((directedSides F).filter fun e => e.swap ∉ directedSides F) : Set (ι × ι)) =
      {e | Exposed F e.1 e.2} := by
    ext e
    exact Finset.mem_filter.trans (u.exposed_iff_mem e).symm
  have bij : Set.BijOn (fun i : ℕ => (V (r + i), V (r + i + 1))) (Finset.range M)
      ((directedSides F).filter fun e => e.swap ∉ directedSides F) := by
    rw [eq, Finset.coe_range]
    simpa only [offset, Nat.cast_add, Nat.cast_one, ← add_assoc] using c.offset_steps r
  exact Finset.sum_nbij _ bij.mapsTo bij.injOn bij.surjOn (fun _ _ => rfl)

end Sides

namespace CyclicBoundary

variable (c : CyclicBoundary F M V) (s : FaceSigns F P)
include c s

theorem sum_sides [AddCommGroup A] (f : ι → ι → A) (rev : ∀ a b, f a b = -f b a) (r : ℤ) :
    ∑ i ∈ Finset.range M, f (V (r + i)) (V (r + i + 1)) =
      ∑ t ∈ F, (f t.1 t.2.1 + f t.2.1 t.2.2 + f t.2.2 t.1) := by
  classical
  rw [← s.sum_directedSides f, ← Finset.sum_filter_add_sum_filter_not (directedSides F)
    (fun e => e.swap ∈ directedSides F), s.sum_internal f rev, zero_add]
  exact c.sum_unpaired s.unique f r

theorem sum_orient (O : Pt) (r : ℤ) :
    ∑ i ∈ Finset.range M, orient O (P (V (r + i))) (P (V (r + i + 1))) =
      ∑ t ∈ F, orient (P t.1) (P t.2.1) (P t.2.2) := by
  rw [c.sum_sides s (fun a b => orient O (P a) (P b)) (fun _ _ => orient_swap _ _ _) r]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold orient
  ring

theorem sum_det (r : ℤ) :
    ∑ i ∈ Finset.range M, det₂ (P (V (r + i))) (P (V (r + i + 1))) =
      ∑ t ∈ F, orient (P t.1) (P t.2.1) (P t.2.2) := by
  simpa only [orient_eq_det₂ 0, sub_zero] using c.sum_orient s 0 r

theorem signed_area (r : ℤ) :
    (∑ i ∈ Finset.range M, det₂ (P (V (r + i))) (P (V (r + i + 1)))) / 2 =
      ∑ t ∈ F, orient (P t.1) (P t.2.1) (P t.2.2) / 2 := by
  rw [c.sum_det s r, Finset.sum_div]

theorem sum_det_pos (r : ℤ) :
    0 < ∑ i ∈ Finset.range M, det₂ (P (V (r + i))) (P (V (r + i + 1))) := by
  obtain ⟨t, ht, _⟩ := (c.exposed r).unique.exists
  rw [c.sum_det s r]
  exact Finset.sum_pos s.positive ⟨t, ht⟩

theorem exists_left (O : Pt) (r : ℤ) :
    ∃ i < M, 0 < orient O (P (V (r + i))) (P (V (r + i + 1))) := by
  have pos := c.sum_det_pos s r
  rw [c.sum_det s r, ← c.sum_orient s O r] at pos
  by_contra hn
  exact pos.not_ge (Finset.sum_nonpos fun i hi =>
    le_of_not_gt fun hp => hn ⟨i, Finset.mem_range.mp hi, hp⟩)

theorem noncollinear : ¬Collinear ℝ (Set.range (P ∘ V)) := by
  intro col
  obtain ⟨i, _, hp⟩ := c.exists_left s (P (V 0)) 0
  apply hp.ne'
  apply orient_eq_zero_of_collinear
  apply col.subset
  rw [Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨⟨0, rfl⟩, ⟨0 + i, rfl⟩, ⟨0 + i + 1, rfl⟩⟩

theorem noncollinear_period (r : ℤ) :
    ¬Collinear ℝ ((fun i : ℕ => P (V (r + i))) '' Set.Iio M) := by
  intro col
  apply c.noncollinear s
  apply col.subset
  rintro _ ⟨k, rfl⟩
  obtain ⟨i, hi, he⟩ := (c.offset_steps r).surjOn
    (show (V k, V (k + 1)) ∈ {e | Exposed F e.1 e.2} from c.exposed k)
  exact ⟨i, hi, congrArg P (Prod.mk.inj he).1⟩

end CyclicBoundary

open SortingRun

theorem SortedDisk.boundary_area [DecidableEq ι] {b : ℕ} {s : ExchangeState ι}
    {rs : List ℤ} {ws : List ι} (d : SortedDisk F P b M h β s rs ws) (r : ℤ) :
    let t := s.run M rs ws
    let area₂ := ∑ i ∈ Finset.range M, det₂ (t.P (t.V (r + i))) (t.P (t.V (r + i + 1)))
    (∑ i ∈ Finset.range M, h • unitDir (replay M β rs (r + i))) = 0 ∧
      area₂ = (∑ v ∈ t.faces, orient (t.P v.1) (t.P v.2.1) (t.P v.2.2)) ∧
      0 < area₂ ∧ ¬Collinear ℝ (Set.range (t.P ∘ t.V)) :=
  ⟨d.lifted.sum_vectors r, d.disk.boundary.sum_det d.signs r,
    d.disk.boundary.sum_det_pos d.signs r, d.disk.boundary.noncollinear d.signs⟩

end DelaunayDirect.DelaunayCompletion.IndexedFaces
