module

public import DelaunayDirect.DelaunayCompletion.CapFamilyDisk
public import DelaunayDirect.DelaunayCompletion.ExchangeRun

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open CapFamily PeriodicSwap SortingRun

variable {ι : Type*} [DecidableEq ι] {F : Finset (ι × ι × ι)} {M : ℕ} {V : ℤ → ι}
  {r : ℤ} {w : ι} {h : ℝ} {β : ℤ → ℝ} {rs xs ys : List ℤ} {ws us vs : List ι}

namespace IndexedFaces

theorem CyclicBoundary.basisVertex_mem_boundary_iff (c : CyclicBoundary F M V) (x : ι) :
    basisVertex x ∈ sideRealization (Exposed F) ↔ x ∈ Set.range V := by
  constructor
  · rintro ⟨a, b, e, hx⟩
    obtain ⟨i, _, he⟩ := c.sides.surjOn (show (a, b) ∈ {p | Exposed F p.1 p.2} from e)
    obtain ⟨ha, hb⟩ := Prod.mk.inj he
    rcases basisVertex_mem_segment.mp hx with rfl | rfl
    · exact ⟨i, ha⟩
    · exact ⟨i + 1, hb⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, _, c.exposed i, left_mem_segment ℝ _ _⟩

namespace DiskCircuit

variable (d : DiskCircuit F M V)
include d

theorem vertex_eq_iff_residue (i j : ℤ) :
    V i = V j ↔ slotResidue M i = slotResidue M j :=
  (d.boundary.vertex_eq_iff d.simple i j).trans (slotResidue_eq_iff d.boundary.pos).symm

theorem replaceVertex_eq_swap (r : ℤ) (hw : w ∉ vertices F) (k : ℤ) :
    replaceVertex M r w V k = Equiv.swap (V (r + 1)) w (V k) := by
  have hn : V k ≠ w := fun he => hw (he ▸ (d.boundary.exposed k).ends.1)
  simp only [replaceVertex, ← d.vertex_eq_iff_residue]
  split
  · rw [‹V k = V (r + 1)›, Equiv.swap_apply_left]
  · exact (Equiv.swap_apply_of_ne_of_ne ‹_› hn).symm

theorem replaceVertex_injOn (r : ℤ) (hw : w ∉ vertices F) :
    Set.InjOn (replaceVertex M r w V) (Finset.Ico (0 : ℤ) M) := by
  intro i hi j hj he
  rw [d.replaceVertex_eq_swap r hw, d.replaceVertex_eq_swap r hw] at he
  exact d.simple hi hj ((Equiv.swap _ _).injective he)

theorem replaceVertex_seam (w : ι) {k : ℤ} (hk : k ∈ Finset.Ico (0 : ℤ) M) :
    replaceVertex M ((M : ℤ) - 1) w V k = if k = 0 then w else V k := by
  have hz : (0 : ℤ) ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨le_rfl, Int.natCast_pos.mpr d.boundary.pos⟩
  have hv := d.boundary.periodic 0
  rw [zero_add] at hv
  simp only [replaceVertex, sub_add_cancel, ← d.vertex_eq_iff_residue, hv,
    d.simple.eq_iff hk hz]

theorem attach_rhombus (r : ℤ) (hw : w ∉ vertices F) :
    DiskCircuit (F ∪ RhombusAttachment.faces (V r) (V (r + 1)) (V (r + 2)) w)
      M (replaceVertex M r w V) :=
  ⟨d.boundary.attach hw r, d.replaceVertex_injOn r hw, d.three_le,
    d.boundary.attach_rhombus d.simple d.three_le d.disk r hw⟩

end DiskCircuit

namespace ExchangeRun

variable {s : ExchangeState ι}

theorem diskCircuit (e : ExchangeRun s M h β rs ws) (d : DiskCircuit s.faces M s.V) :
    let t := s.run M rs ws
    DiskCircuit t.faces M t.V :=
  e.attach_induction (A := fun t _ => DiskCircuit t.faces M t.V) d
    fun _ _ k _ _ _ a prev => prev.attach_rhombus k a.fresh

theorem diskCircuit_prefix (e : ExchangeRun s M h β (xs ++ ys) (us ++ vs))
    (d : DiskCircuit s.faces M s.V) (len : us.length = xs.length) :
    let u := s.run M xs us
    DiskCircuit u.faces M u.V ∧ ExchangeRun u M h (replay M β xs) ys vs := by
  obtain ⟨first, rest⟩ := e.split len
  exact ⟨first.diskCircuit d, rest⟩

theorem diskCircuit_take (e : ExchangeRun s M h β rs ws) (d : DiskCircuit s.faces M s.V)
    (n : ℕ) :
    let u := s.run M (rs.take n) (ws.take n)
    DiskCircuit u.faces M u.V := by
  have cut : ExchangeRun s M h β (rs.take n ++ rs.drop n) (ws.take n ++ ws.drop n) := by
    simpa only [List.take_append_drop] using e
  exact (cut.diskCircuit_prefix d (by rw [List.length_take, List.length_take,
    e.fresh.length_eq])).1

theorem old_vertex_iff (e : ExchangeRun s M h β rs ws) {x : ι} (hx : x ∈ vertices s.faces)
    (k : ℤ) :
    (s.run M rs ws).V k = x ↔
      s.V k = x ∧ ∀ r ∈ rs, slotResidue M k ≠ slotResidue M (r + 1) := by
  induction rs generalizing s β ws with
  | nil =>
    have hw : ws = [] := List.length_eq_zero_iff.mp e.fresh.length_eq
    simp [hw]
  | cons r rs ih =>
    cases ws with
    | nil => exact (Nat.succ_ne_zero _ e.fresh.length_eq.symm).elim
    | cons w ws =>
      have hn : w ≠ x := fun he => e.attachment.fresh (he.symm ▸ hx)
      have hx' : x ∈ vertices (s.attach M r w).faces := by
        rw [ExchangeState.attach, e.attachment.vertices_union_faces]
        exact Finset.mem_insert_of_mem hx
      rw [ExchangeState.run_cons, ih e.tail hx', List.forall_mem_cons]
      by_cases he : slotResidue M k = slotResidue M (r + 1) <;>
        simp [ExchangeState.attach, replaceVertex, he, hn]

theorem vertex_mem_boundary_iff (e : ExchangeRun s M h β rs ws)
    (d : DiskCircuit s.faces M s.V) (k : ℤ) :
    basisVertex (s.V k) ∈ sideRealization (Exposed (s.run M rs ws).faces) ↔
      ∀ r ∈ rs, slotResidue M k ≠ slotResidue M (r + 1) := by
  rw [e.liftedBoundary.boundary.basisVertex_mem_boundary_iff]
  have hx := (d.boundary.exposed k).ends.1
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨he, keep⟩ := (e.old_vertex_iff hx j).mp hj
    rw [d.vertex_eq_iff_residue] at he
    rwa [he] at keep
  · exact fun keep => ⟨k, (e.old_vertex_iff hx k).mpr ⟨rfl, keep⟩⟩

theorem middle_vertices (e : ExchangeRun s M h β (xs ++ r :: ys) (us ++ w :: vs))
    (d : DiskCircuit s.faces M s.V) (len : us.length = xs.length) :
    let t := s.run M (xs ++ r :: ys) (us ++ w :: vs)
    let Y := (s.run M xs us).V (r + 1)
    basisVertex Y ∈ realization t.faces \ sideRealization (Exposed t.faces) ∧
      (basisVertex w ∈ sideRealization (Exposed t.faces) ↔
        ∀ k ∈ ys, slotResidue M (r + 1) ≠ slotResidue M (k + 1)) := by
  obtain ⟨prev, rest⟩ := e.diskCircuit_prefix d len
  have keep := (e.retains_prefix len).vertices_subset (prev.boundary.exposed r).ends.2
  refine ⟨⟨basisVertex_mem_realization.mpr keep, ?_⟩, ?_⟩
  · rw [ExchangeState.run_append len, rest.vertex_mem_boundary_iff prev]
    exact fun h => h r List.mem_cons_self rfl
  · have next := prev.attach_rhombus r rest.attachment.fresh
    have hw := rest.tail.vertex_mem_boundary_iff next (r + 1)
    rw [ExchangeState.run_append len, ExchangeState.run_cons]
    simpa only [ExchangeState.attach, replaceVertex, ite_true] using hw

end ExchangeRun
end IndexedFaces

open IndexedFaces

namespace CapFamily.Positioned

variable {P : ι → Pt} {b : ℕ} {D : CapBoundary b} {m : ℤ → ℕ} {φ : ℤ → ℝ}
  {ha : D.Admissible h m φ} {f : ℤ → ℕ → ι}
  (place : Positioned ha f P) (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
  (d : DiskCircuit F b V)
  (ends : ∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (V i, V (i + 1)))
include place c d ends

theorem run_diskCircuit (strict : Strict (start m b) (initialArg b m D.α φ) rs)
    (fresh : FreshIndices (capped F (Finset.Ico (0 : ℤ) b) m f) rs ws) :
    let M := start m b
    let t := (cappedState F b m f P).run M rs ws
    DiskCircuit t.faces M t.V := by
  obtain ⟨cover, join⟩ := cover_and_match d.boundary ends
  exact (place.exchangeRun join c cover strict fresh).diskCircuit (c.diskCircuit d ends)

theorem sorted_disk (done : Complete (start m b) (initialArg b m D.α φ) rs)
    (fresh : FreshIndices (capped F (Finset.Ico (0 : ℤ) b) m f) rs ws) :
    let M := start m b
    let t := (cappedState F b m f P).run M rs ws
    DiskCircuit t.faces M t.V ∧ SortedBoundary F P b M h (initialArg b m D.α φ) rs t := by
  obtain ⟨cover, join⟩ := cover_and_match d.boundary ends
  exact ⟨place.run_diskCircuit c d ends done.strict fresh,
    place.sorted_boundary join c cover done fresh⟩

theorem scan_sorted_disk [Infinite ι] :
    let M := start m b
    let β := initialArg b m D.α φ
    let rs := scanSlots M β (M * (M - 1))
    let s := cappedState F b m f P
    ∃ ws, FreshIndices s.faces rs ws ∧
      DiskCircuit (s.run M rs ws).faces M (s.run M rs ws).V ∧
      SortedBoundary F P b M h β rs (s.run M rs ws) := by
  intro M β rs s
  obtain ⟨ws, fresh⟩ := exists_freshIndices s.faces rs
  exact ⟨ws, fresh, place.sorted_disk c d ends ha.sorting_run.2.1 fresh⟩

end CapFamily.Positioned
end DelaunayDirect.DelaunayCompletion
