module

public import DelaunayDirect.DelaunayCompletion.RhombusGluingSigns

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open CapFamily SortingRun

variable {ι : Type*} [DecidableEq ι] {F G : Finset (ι × ι × ι)} {P Q : ι → Pt}
  {b M : ℕ} {h : ℝ} {β : ℤ → ℝ} {x y w : ι} {r : ℤ}
  {rs xs ys : List ℤ} {ws us vs : List ι}

namespace IndexedFaces

theorem Retains.strictFold (keep : Retains G Q F P) (fold : StrictFold F P x y) :
    StrictFold G Q x y := by
  obtain ⟨z, v, hz, hv, lt⟩ := fold
  refine ⟨z, v, hz.mono keep.subset, hv.mono keep.subset, ?_⟩
  rwa [hz.angle_eq_of_eqOn keep.positions, hv.angle_eq_of_eqOn keep.positions]

variable {s : ExchangeState ι}

theorem CappedDisk.strictFold (cap : CappedDisk F P b M h β s) (side : Exposed F x y) :
    StrictFold s.faces s.P x y := by
  obtain ⟨z, v, hz, hv, lt⟩ := cap.strict_base side
  exact ⟨z, v, hz.mono cap.retains.subset, hv, lt⟩

namespace ExchangeRun

theorem signs (e : ExchangeRun s M h β rs ws) (pos : FaceSigns s.faces s.P)
    (acute : BoundaryAcute s.faces s.P) :
    let t := s.run M rs ws
    FaceSigns t.faces t.P ∧ BoundaryAcute t.faces t.P :=
  e.attach_induction (A := fun t _ => FaceSigns t.faces t.P ∧ BoundaryAcute t.faces t.P)
    ⟨pos, acute⟩ fun t _ _ _ c hi a prev => t.attach_signs c hi a.fresh prev.1 prev.2

theorem strict_folds (e : ExchangeRun s M h β (xs ++ r :: ys) (us ++ w :: vs))
    (pos : FaceSigns s.faces s.P) (acute : BoundaryAcute s.faces s.P)
    (len : us.length = xs.length) :
    let t := s.run M (xs ++ r :: ys) (us ++ w :: vs)
    let V := (s.run M xs us).V
    StrictFold t.faces t.P (V r) (V (r + 1)) ∧
      StrictFold t.faces t.P (V (r + 1)) (V (r + 2)) ∧
      StrictFold t.faces t.P (V (r + 1)) w := by
  obtain ⟨first, rest⟩ := e.split len
  have before := (first.signs pos acute).2
  obtain ⟨left, right, diag⟩ := (s.run M xs us).attach_strict_folds rest.initial
    (strict_cons.mp rest.strict).1 rest.attachment.fresh before
  have keep := rest.tail.retains
  dsimp only
  rw [ExchangeState.run_append len, ExchangeState.run_cons]
  exact ⟨keep.strictFold left, keep.strictFold right, keep.strictFold diag⟩

end ExchangeRun

structure RunSigns (F : Finset (ι × ι × ι)) (s : ExchangeState ι) (M : ℕ)
    (rs : List ℤ) (ws : List ι) : Prop where
  signs : FaceSigns (s.run M rs ws).faces (s.run M rs ws).P
  acute : BoundaryAcute (s.run M rs ws).faces (s.run M rs ws).P
  strict_base : ∀ ⦃x y⦄, Exposed F x y → StrictFold (s.run M rs ws).faces (s.run M rs ws).P x y
  strict_exchange : ∀ ⦃xs r ys us w vs⦄, rs = xs ++ r :: ys → ws = us ++ w :: vs →
    us.length = xs.length →
      let t := s.run M rs ws
      let V := (s.run M xs us).V
      StrictFold t.faces t.P (V r) (V (r + 1)) ∧
        StrictFold t.faces t.P (V (r + 1)) (V (r + 2)) ∧
        StrictFold t.faces t.P (V (r + 1)) w

namespace ExchangeRun

theorem run_signs (e : ExchangeRun s M h β rs ws) (cap : CappedDisk F P b M h β s) :
    RunSigns F s M rs ws := by
  obtain ⟨pos, acute⟩ := e.signs cap.signs cap.acute
  refine ⟨pos, acute, fun _ _ side => e.retains.strictFold (cap.strictFold side), ?_⟩
  rintro xs r ys us w vs rfl rfl len
  exact e.strict_folds cap.signs cap.acute len

theorem signs_prefix (e : ExchangeRun s M h β (xs ++ ys) (us ++ vs))
    (cap : CappedDisk F P b M h β s) (len : us.length = xs.length) :
    RunSigns F s M xs us ∧ ExchangeRun (s.run M xs us) M h (replay M β xs) ys vs := by
  obtain ⟨first, rest⟩ := e.split len
  exact ⟨first.run_signs cap, rest⟩

theorem signs_take (e : ExchangeRun s M h β rs ws) (cap : CappedDisk F P b M h β s) (n : ℕ) :
    RunSigns F s M (rs.take n) (ws.take n) := by
  have cut : ExchangeRun s M h β (rs.take n ++ rs.drop n) (ws.take n ++ ws.drop n) := by
    simpa only [List.take_append_drop] using e
  exact (cut.signs_prefix cap (by rw [List.length_take, List.length_take, e.fresh.length_eq])).1

end ExchangeRun

structure SortedDisk (F : Finset (ι × ι × ι)) (P : ι → Pt) (b M : ℕ)
    (h : ℝ) (β : ℤ → ℝ) (s : ExchangeState ι) (rs : List ℤ) (ws : List ι) : Prop
    extends SortedBoundary F P b M h β rs (s.run M rs ws), RunSigns F s M rs ws where
  disk : DiskCircuit (s.run M rs ws).faces M (s.run M rs ws).V
  capped : CappedDisk F P b M h β s
  complete : Complete M β rs
  run : ExchangeRun s M h β rs ws

theorem SortedDisk.no_exchanges (d : SortedDisk F P b M h β s rs ws) (mono : Monotone β) :
    rs = [] ∧ ws = [] ∧ s.run M rs ws = s := by
  have len := d.complete.length_eq
  rw [(Inversion.classes_eq_empty_iff M).mpr mono, Set.ncard_empty] at len
  have slots := List.length_eq_zero_iff.mp len
  have labels := List.length_eq_zero_iff.mp (d.run.fresh.length_eq.trans len)
  exact ⟨slots, labels, by rw [slots, labels, ExchangeState.run_nil]⟩

end IndexedFaces

open IndexedFaces

variable {V : ℤ → ι} {D : CapBoundary b} {m : ℤ → ℕ} {φ : ℤ → ℝ} {f : ℤ → ℕ → ι}

theorem CapFamily.Positioned.sorted_disk_signs {ha : D.Admissible h m φ} (place : Positioned ha f Q)
    (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f) (d : DiskCircuit F b V)
    (ends : ∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (V i, V (i + 1)))
    (cap : CappedDisk F P b (start m b) h (initialArg b m D.α φ) (cappedState F b m f Q))
    (done : Complete (start m b) (initialArg b m D.α φ) rs)
    (fresh : FreshIndices (capped F (Finset.Ico (0 : ℤ) b) m f) rs ws) :
    SortedDisk F P b (start m b) h (initialArg b m D.α φ) (cappedState F b m f Q) rs ws := by
  have e : ExchangeRun (cappedState F b m f Q) (start m b) h (initialArg b m D.α φ) rs ws :=
    ⟨cap.lifted, done.strict, fresh⟩
  obtain ⟨disk, sorted⟩ := place.sorted_disk c d ends done fresh
  exact ⟨sorted.of_eqOn cap.retains.positions, e.run_signs cap, disk, cap, done, e⟩

namespace IndexedFaces.DiskCircuit

variable [Infinite ι] (d : DiskCircuit F b V) (ha : D.Admissible h m φ)
  (vec : ∀ i ∈ Finset.Ico (0 : ℤ) b, P (V (i + 1)) - P (V i) = D.L i • unitDir (D.α i))
  (pos : FaceSigns F P) (angles : BoundaryAngles F V P D)
include d ha vec pos angles

theorem exists_sorted_disk (done : Complete (start m b) (initialArg b m D.α φ) rs) :
    ∃ f Q ws, CapFamily F (Finset.Ico (0 : ℤ) b) m f ∧
      (∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (V i, V (i + 1))) ∧ Positioned ha f Q ∧
      SortedDisk F P b (start m b) h (initialArg b m D.α φ) (cappedState F b m f Q) rs ws := by
  obtain ⟨f, Q, c, ends, place, cap⟩ := d.exists_capped_disk ha vec pos angles
  obtain ⟨ws, fresh⟩ := exists_freshIndices (cappedState F b m f Q).faces rs
  exact ⟨f, Q, ws, c, ends, place, place.sorted_disk_signs c d ends cap done fresh⟩

theorem scan_sorted_disk_signs :
    let M := start m b
    let β := initialArg b m D.α φ
    let rs := scanSlots M β (M * (M - 1))
    Scanned M β rs ∧
      ∃ f Q ws, CapFamily F (Finset.Ico (0 : ℤ) b) m f ∧
        (∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (V i, V (i + 1))) ∧ Positioned ha f Q ∧
        SortedDisk F P b M h β (cappedState F b m f Q) rs ws :=
  ⟨ha.sorting_run.1, d.exists_sorted_disk ha vec pos angles ha.sorting_run.2.1⟩

end IndexedFaces.DiskCircuit
end DelaunayDirect.DelaunayCompletion
