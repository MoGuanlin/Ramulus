module

public import DelaunayDirect.DelaunayCompletion.CapAllocation
public import DelaunayDirect.DelaunayCompletion.CapGluingSigns

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open Real CapFamily
open scoped EuclideanGeometry

variable {ι : Type*} {F : Finset (ι × ι × ι)} {P Q : ι → Pt} {x y z w : ι}
  {b : ℕ} {V : ℤ → ι} {D : CapBoundary b} {h : ℝ} {m : ℤ → ℕ} {φ : ℤ → ℝ}
  {ha : D.Admissible h m φ} {f : ℤ → ℕ → ι} {T : Finset ℤ} {i : ℤ}

namespace IndexedFaces

def BoundaryAngles (F : Finset (ι × ι × ι)) (V : ℤ → ι) (P : ι → Pt)
    (D : CapBoundary b) : Prop :=
  ∀ i ∈ Finset.Ico (0 : ℤ) b, ∀ ⦃z⦄, Incident F (V i) (V (i + 1)) z →
    ∠ (P (V i)) (P z) (P (V (i + 1))) = D.ω i

theorem BoundaryAngles.of_witnesses (u : UniqueTraversals F)
    (angles : ∀ i ∈ Finset.Ico (0 : ℤ) b, ∃ z, Incident F (V i) (V (i + 1)) z ∧
      ∠ (P (V i)) (P z) (P (V (i + 1))) = D.ω i) :
    BoundaryAngles F V P D := by
  intro i hi z hz
  obtain ⟨w, hw, he⟩ := angles i hi
  rwa [hz.unique hw u]

theorem BoundaryAngles.acute (angles : BoundaryAngles F V P D)
    (old : CyclicBoundary F b V) : BoundaryAcute F P := by
  intro x y z side hz
  obtain ⟨i, hi, he⟩ := old.sides.surjOn (show (x, y) ∈ {p | Exposed F p.1 p.2} from side)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rw [angles i hi hz]
  exact D.acute i

theorem BoundaryAngles.base_angle (angles : BoundaryAngles F V P D)
    (ends : ∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (V i, V (i + 1)))
    (hi : i ∈ Finset.Ico (0 : ℤ) b) (hz : Incident F (f i 0) (f i (2 * m i)) z) :
    ∠ (P (f i 0)) (P z) (P (f i (2 * m i))) = D.ω i := by
  obtain ⟨hx, hy⟩ := Prod.mk.inj (ends i hi)
  rw [hx, hy] at hz ⊢
  exact angles i hi hz

variable [DecidableEq ι]

theorem Incident.angle_eq_of_eqOn (hz : Incident F x y z) (keep : Set.EqOn Q P (vertices F)) :
    ∠ (Q x) (Q z) (Q y) = ∠ (P x) (P z) (P y) := by
  obtain ⟨hx, hy, hz⟩ := hz.mem_vertices
  rw [keep hx, keep hy, keep hz]

theorem FaceSigns.of_eqOn (s : FaceSigns F P) (keep : Set.EqOn Q P (vertices F)) :
    FaceSigns F Q where
  unique := s.unique
  positive t ht := by
    obtain ⟨hx, hy, hz⟩ := face_vertices ht
    rw [keep hx, keep hy, keep hz]
    exact s.positive t ht
  fold := by
    intro x y z w hz hw
    rw [hz.angle_eq_of_eqOn keep, hw.angle_eq_of_eqOn keep]
    exact s.fold hz hw

theorem BoundaryAcute.of_eqOn (acute : BoundaryAcute F P) (keep : Set.EqOn Q P (vertices F)) :
    BoundaryAcute F Q := by
  intro x y z side hz
  rw [hz.angle_eq_of_eqOn keep]
  exact acute side hz

theorem BoundaryAngles.of_eqOn (angles : BoundaryAngles F V P D)
    (keep : Set.EqOn Q P (vertices F)) : BoundaryAngles F V Q D := by
  intro i hi z hz
  exact (hz.angle_eq_of_eqOn keep).trans (angles i hi hz)

structure CappedDisk (F : Finset (ι × ι × ι)) (P : ι → Pt) (b M : ℕ)
    (h : ℝ) (β : ℤ → ℝ) (s : ExchangeState ι) : Prop where
  disk : DiskCircuit s.faces M s.V
  lifted : LiftedBoundary s.faces M s.V s.P h β
  signs : FaceSigns s.faces s.P
  acute : BoundaryAcute s.faces s.P
  retains : Retains s.faces s.P F P
  strict_base : ∀ ⦃x y⦄, Exposed F x y → ∃ z w, Incident F x y z ∧ Incident s.faces y x w ∧
    ∠ (s.P x) (s.P z) (s.P y) + ∠ (s.P y) (s.P w) (s.P x) < π
  boundary_size : {p : ι × ι | Exposed s.faces p.1 p.2}.ncard = M
  vertex_count : (vertices s.faces).card = (vertices F).card + (M - b)

end IndexedFaces

open IndexedFaces

variable [DecidableEq ι]

namespace CapFamily.Positioned

variable (place : Positioned ha f Q) (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
  (old : CyclicBoundary F b V)
  (ends : ∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (V i, V (i + 1)))
  (s : FaceSigns F P) (angles : BoundaryAngles F V P D) (keep : Set.EqOn Q P (vertices F))
include place c ends s angles keep

section Subsets

include old

theorem capped_signs (hT : T ⊆ Finset.Ico (0 : ℤ) b) :
    FaceSigns (capped F T m f) Q ∧ BoundaryAcute (capped F T m f) Q := by
  have atQ := angles.of_eqOn keep
  induction T, hT using c.attach_induction with
  | start =>
    rw [capped_empty]
    exact ⟨s.of_eqOn keep, atQ.acute old⟩
  | step i U hi hU hiU _ _ ih =>
    exact place.attach_pending_signs c hi hU hiU ih.1 ih.2 (fun _ => atQ.base_angle ends hi)

theorem processed_base_strict (hT : T ⊆ Finset.Ico (0 : ℤ) b) (hi : i ∈ T)
    (hz : Incident (capped F T m f) (f i 0) (f i (2 * m i)) z)
    (hw : Incident (capped F T m f) (f i (2 * m i)) (f i 0) w) :
    ∠ (Q (f i 0)) (Q z) (Q (f i (2 * m i))) + ∠ (Q (f i (2 * m i))) (Q w) (Q (f i 0)) < π := by
  have hU := (Finset.erase_subset i T).trans hT
  have before := (place.capped_signs c old ends s angles keep hU).1
  have e := (c.pending hU (hT hi) (Finset.notMem_erase i T)).1
  rw [← Finset.insert_erase hi, capped_insert] at hz hw
  refine place.base_strict_fold c (hT hi) e ?_ hz hw
  intro v hv
  have orig := ((c.exposed i (hT hi)).incident_iff_of_subset subset_capped before.unique).mp hv
  exact (angles.of_eqOn keep).base_angle ends (hT hi) orig

end Subsets

theorem capped_disk (d : DiskCircuit F b V) :
    CappedDisk F P b (start m b) h (initialArg b m D.α φ) (cappedState F b m f Q) := by
  obtain ⟨cover, join⟩ := cover_and_match d.boundary ends
  have all := Finset.Subset.refl (Finset.Ico (0 : ℤ) b)
  obtain ⟨signs, acute⟩ := place.capped_signs c d.boundary ends s angles keep all
  refine ⟨c.diskCircuit d ends, place.liftedBoundary join c cover, signs, acute,
    ⟨subset_capped, keep, fun _ hs => c.old_simplex_capped_iff all hs⟩,
    ?_, c.ncard_exposed cover, (c.one_period cover).2⟩
  intro x y side
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (cover x y side)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨z, hz⟩ := side.exists_incident
  obtain ⟨w, hw⟩ := exists_incident_iff.mpr (c.paired_of_mem all hi).2.exists
  exact ⟨z, w, hz, hw, place.processed_base_strict c d.boundary ends s angles keep all hi
    (hz.mono subset_capped) hw⟩

end CapFamily.Positioned

theorem IndexedFaces.DiskCircuit.exists_capped_disk [Infinite ι] (d : DiskCircuit F b V)
    (ha : D.Admissible h m φ)
    (vec : ∀ i ∈ Finset.Ico (0 : ℤ) b, P (V (i + 1)) - P (V i) = D.L i • unitDir (D.α i))
    (s : FaceSigns F P) (angles : BoundaryAngles F V P D) :
    ∃ f Q, CapFamily F (Finset.Ico (0 : ℤ) b) m f ∧
      (∀ i ∈ Finset.Ico (0 : ℤ) b, base m f i = (V i, V (i + 1))) ∧
      Positioned ha f Q ∧
      CappedDisk F P b (start m b) h (initialArg b m D.α φ) (cappedState F b m f Q) := by
  obtain ⟨f, Q, c, ends, keep, place⟩ := d.exists_positioned_family ha vec
  exact ⟨f, Q, c, ends, place, place.capped_disk c ends s angles keep d⟩

end DelaunayDirect.DelaunayCompletion
