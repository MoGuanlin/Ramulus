import DelaunayDirect.StripConstruction.WordDoubleCircuit
import DelaunayDirect.StripConstruction.PositiveBoundary

noncomputable section
namespace DelaunayDirect.StripConstruction.GroupWord

open scoped EuclideanGeometry

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)

theorem slot_val (i : ℤ) : ((w.slot i).val : ℤ) = i % w.circuit.length :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr w.circuit_length_pos.ne'))

theorem slot_get (i : Fin w.circuit.length) : w.slot i.val = i := by
  apply Fin.ext
  rw [← Int.natCast_inj, w.slot_val]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast i.isLt)

theorem slot_period : Function.Periodic w.slot w.circuit.length := by
  intro i
  exact Fin.ext (congrArg Int.toNat (Int.add_emod_right ..))

theorem finRotate_slot (i : ℤ) : finRotate _ (w.slot i) = w.slot (i + 1) := by
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← Int.natCast_inj,
    Int.natCast_emod, Int.natCast_add, Int.natCast_one, w.slot_val, w.slot_val,
    Int.emod_add_emod]

def positiveTriple (i : ℤ) : SideTriple w.indexedHalf.Vertex :=
  SideTriple.mapRev id (w.circuitTriple (w.slot ((w.circuit.length : ℤ) - 1 - i)))

def positiveVertex (i : ℤ) : w.indexedHalf.Vertex := (w.positiveTriple i).1

def positiveOpposite (i : ℤ) : w.indexedHalf.Vertex := (w.positiveTriple i).2.2

theorem positiveTriple_period : Function.Periodic w.positiveTriple w.circuit.length :=
  (w.slot_period.const_sub (w.circuit.length - 1 : ℤ)).comp (SideTriple.mapRev id ∘ w.circuitTriple)

theorem positiveVertex_period : Function.Periodic w.positiveVertex w.circuit.length :=
  w.positiveTriple_period.comp Prod.fst

theorem positiveOpposite_period : Function.Periodic w.positiveOpposite w.circuit.length :=
  w.positiveTriple_period.comp (fun t => t.2.2)

theorem positiveVertex_eq (i : ℤ) : w.positiveVertex i = w.circuitVertex (w.slot (-i)) := by
  change (w.circuitTriple (w.slot ((w.circuit.length : ℤ) - 1 - i))).2.1 = _
  rw [(w.circuitTriple_endpoints _).2, w.finRotate_slot,
    show (w.circuit.length : ℤ) - 1 - i + 1 = w.circuit.length - i by omega,
    w.slot_period.sub_eq']

theorem positiveTriple_eq (i : ℤ) :
    w.positiveTriple i = (w.positiveVertex i, w.positiveVertex (i + 1), w.positiveOpposite i) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change (w.circuitTriple (w.slot ((w.circuit.length : ℤ) - 1 - i))).1 = w.positiveVertex (i + 1)
  rw [(w.circuitTriple_endpoints _).1, w.positiveVertex_eq, ← w.slot_period.sub_eq',
    sub_sub, add_comm 1 i]

theorem positiveVertex_zero : w.positiveVertex 0 = w.indexedHalf.right (.fan 0) := by
  rw [w.positiveVertex_eq, neg_zero, ← w.circuitVertex_zero]
  exact congrArg w.circuitVertex (w.slot_get ⟨0, w.circuit_length_pos⟩)

theorem positiveVertex_half :
    w.positiveVertex w.rightHalf.length = w.indexedHalf.right .base := by
  have hh : (w.circuit.length : ℤ) - w.rightHalf.length = w.rightHalf.length := by
    rw [w.circuit_length, w.rightHalf_length]
    omega
  rw [w.positiveVertex_eq, ← w.slot_period.sub_eq', hh, ← w.circuitVertex_half]
  exact congrArg w.circuitVertex
    (w.slot_get ⟨w.rightHalf.length, by rw [w.circuit_length, w.rightHalf_length]; omega⟩)

theorem positiveTriple_get (i : Fin w.circuit.length) :
    w.positiveTriple i.val = SideTriple.mapRev id (w.circuitTriple i.rev) := by
  have hi : (w.circuit.length : ℤ) - 1 - i.val = i.rev.val := by
    rw [Fin.val_rev]
    omega
  rw [positiveTriple, hi, w.slot_get]

theorem positive_indices_get (i : Fin w.circuit.length) :
    w.positiveVertex i.val = w.circuitVertex (finRotate _ i.rev) ∧
    w.positiveVertex (i.val + 1) = w.circuitVertex i.rev ∧
    w.positiveOpposite i.val = (w.circuitTriple i.rev).2.2 := by
  have ht := w.positiveTriple_get i
  rw [w.positiveTriple_eq] at ht
  simpa only [SideTriple.mapRev, id_eq, (w.circuitTriple_endpoints i.rev).1,
    (w.circuitTriple_endpoints i.rev).2, Prod.mk.injEq] using ht

theorem positiveVertex_bijective :
    Function.Bijective (fun i : Fin w.circuit.length => w.positiveVertex i.val) := by
  have he : (fun i : Fin w.circuit.length => w.positiveVertex i.val) =
      w.circuitVertex ∘ finRotate _ ∘ Fin.rev := funext fun i => (w.positive_indices_get i).1
  rw [he]
  exact w.circuitVertex.bijective.comp ((finRotate _).bijective.comp Fin.rev_bijective)

theorem positiveVertex_eq_iff (i j : ℤ) :
    w.positiveVertex i = w.positiveVertex j ↔ i ≡ j [ZMOD (w.circuit.length : ℤ)] := by
  rw [w.positiveVertex_eq, w.positiveVertex_eq, w.circuitVertex.injective.eq_iff,
    Fin.ext_iff, ← Int.natCast_inj, w.slot_val, w.slot_val]
  exact Int.neg_modEq_neg

theorem positiveVertex_ne {i j : ℤ} (hij : i < j) (hj : j < i + w.circuit.length) :
    w.positiveVertex i ≠ w.positiveVertex j := by
  intro he
  have := Int.le_of_dvd (sub_pos.mpr hij) ((w.positiveVertex_eq_iff i j).mp he).dvd
  omega

theorem positive_incidence (i : ℤ) :
    w.DoubledBoundarySide (w.positiveVertex i, w.positiveVertex (i + 1)) (w.positiveOpposite i) := by
  have ht : w.DoubledBoundarySide ((w.positiveTriple i).1, (w.positiveTriple i).2.1)
      (w.positiveTriple i).2.2 :=
    (w.circuitTriple_entry (w.slot ((w.circuit.length : ℤ) - 1 - i))).1
  rw [w.positiveTriple_eq] at ht
  exact ht

theorem positive_incident_face (i : ℤ) :
    ∃! f, f ∈ w.doubledFaces ∧
      IndexedFace.Cyclic f (w.positiveVertex i, w.positiveVertex (i + 1)) (w.positiveOpposite i) := by
  obtain ⟨f, hf, ht⟩ := (w.positive_incidence i).1
  exact ⟨f, ⟨hf, ht⟩, fun _ hg => (w.doubledFace_side_unique hg.1 hg.2 hf ht).1⟩

theorem doubledBoundarySide_iff_positiveVertex (u v o : w.indexedHalf.Vertex) :
    w.DoubledBoundarySide (u, v) o ↔ ∃! i : Fin w.circuit.length,
      w.positiveVertex i.val = u ∧ w.positiveVertex (i.val + 1) = v ∧
        w.positiveOpposite i.val = o := by
  rw [w.doubledBoundarySide_iff_circuitVertex]
  symm
  apply Fin.revPerm.existsUnique_congr
  intro i
  obtain ⟨ha, hb, ho⟩ := w.positive_indices_get i
  rw [Fin.revPerm_apply, ha, hb, ho, and_left_comm]

theorem doubled_boundaryEdge_iff_positiveVertex (u v : w.indexedHalf.Vertex) :
    BoundaryEdge w.doubledFaces (u, v) ↔ ∃! i : Fin w.circuit.length,
      w.positiveVertex i.val = u ∧ w.positiveVertex (i.val + 1) = v := by
  rw [w.doubled_boundaryEdge_iff]
  constructor
  · rintro ⟨o, ho⟩
    obtain ⟨i, ⟨ha, hb, _⟩, _⟩ := (w.doubledBoundarySide_iff_positiveVertex u v o).mp ho
    exact ⟨i, ⟨ha, hb⟩, fun _ hj => w.positiveVertex_bijective.1 (hj.1.trans ha.symm)⟩
  · rintro ⟨i, ⟨rfl, rfl⟩, _⟩
    exact ⟨_, w.positive_incidence i.val⟩

theorem positiveTriple_points (i : ℤ) :
    SideTriple.map w.indexedHalf.doubledPoint (w.positiveTriple i) =
      (w.positivePoint i, w.positivePoint (i + 1), (w.reversedEntry i).opp) := by
  rw [w.positivePoint_succ]
  exact congrArg (SideTriple.mapRev id)
    (w.circuitTriple_points (w.slot ((w.circuit.length : ℤ) - 1 - i)))

theorem positiveVertex_point (i : ℤ) :
    w.indexedHalf.doubledPoint (w.positiveVertex i) = w.positivePoint i :=
  congrArg Prod.fst (w.positiveTriple_points i)

theorem positiveOpposite_point (i : ℤ) :
    w.indexedHalf.doubledPoint (w.positiveOpposite i) = (w.reversedEntry i).opp :=
  congrArg (fun t => t.2.2) (w.positiveTriple_points i)

theorem positive_incident_angle (i : ℤ) {o : w.indexedHalf.Vertex}
    (ho : w.DoubledIncident (w.positiveVertex i, w.positiveVertex (i + 1)) o) :
    ∠ (w.indexedHalf.doubledPoint (w.positiveVertex i)) (w.indexedHalf.doubledPoint o)
      (w.indexedHalf.doubledPoint (w.positiveVertex (i + 1))) = (w.reversedEntry i).ω := by
  rw [ho.unique (w.positive_incidence i).1, w.positiveVertex_point, w.positiveOpposite_point,
    w.positiveVertex_point, w.positive_angle]

theorem ClockwiseLifts.indexedPositiveBoundary {w : GroupWord p n k} (h : w.ClockwiseLifts) :
    PositiveBoundary w.circuit.length (w.indexedHalf.doubledPoint ∘ w.positiveVertex)
      (w.indexedHalf.doubledPoint ∘ w.positiveOpposite)
      (fun i => (w.reversedEntry i).len) w.positiveArg (fun i => (w.reversedEntry i).ω) := by
  rw [show w.indexedHalf.doubledPoint ∘ w.positiveVertex = w.positivePoint from
        funext w.positiveVertex_point,
      show w.indexedHalf.doubledPoint ∘ w.positiveOpposite = fun i => (w.reversedEntry i).opp from
        funext w.positiveOpposite_point]
  exact h.positiveBoundary

end DelaunayDirect.StripConstruction.GroupWord
