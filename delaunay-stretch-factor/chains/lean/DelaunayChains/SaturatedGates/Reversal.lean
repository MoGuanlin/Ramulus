module

public import DelaunayChains.SaturatedGates.ArcBranch
public import DelaunayChains.SaturatedGates.LadderSymmetry
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side
open scoped ComplexConjugate

def verticalPoint (p : Pt) : Pt := !₂[-x p, y p]

@[simp] theorem x_verticalPoint (p : Pt) : x (verticalPoint p) = -x p := rfl
@[simp] theorem y_verticalPoint (p : Pt) : y (verticalPoint p) = y p := rfl

theorem verticalPoint_inv : Function.Involutive verticalPoint := by
  intro p
  exact PiLp.ext (Fin.forall_fin_two.mpr ⟨neg_neg (x p), rfl⟩)

@[simp] theorem dist_verticalPoint (p q : Pt) :
    dist (verticalPoint p) (verticalPoint q) = dist p q := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_sq_coordinates, x_verticalPoint, y_verticalPoint, neg_sub_neg, sub_sq_comm (x q)]

theorem verticalPoint_mem_openSegment {p a b : Pt} (h : p ∈ openSegment ℝ a b) :
    verticalPoint p ∈ openSegment ℝ (verticalPoint a) (verticalPoint b) := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := h
  refine ⟨u, v, hu, hv, huv, PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, rfl⟩)⟩
  change u * -x a + v * -x b = -(u * x a + v * x b)
  rw [mul_neg, mul_neg, neg_add]

def verticalDisk (O : Disk) : Disk := ⟨verticalPoint O.center, O.radius, O.radius_pos⟩

@[simp] theorem verticalPoint_mem_circle (O : Disk) (p : Pt) :
    verticalPoint p ∈ (verticalDisk O).circle ↔ p ∈ O.circle := by
  simp only [Disk.mem_circle, verticalDisk, dist_verticalPoint]

theorem vertical_radial (O : Disk) (s : Side) (p : Pt) :
    (verticalDisk O).radial s (verticalPoint p) = conj (O.radial s p) := by
  apply Complex.ext <;> simp only [Disk.radial, verticalDisk, x_verticalPoint, y_verticalPoint,
    Complex.conj_re, Complex.conj_im, neg_sub_neg, neg_sub]

theorem vertical_arcPos {O : Disk} {s : Side} {p : Pt}
    (h : O.radial s p ∈ Complex.slitPlane) :
    (verticalDisk O).arcPos s (verticalPoint p) = -O.arcPos s p := by
  rw [Disk.arcPos, vertical_radial, Complex.arg_conj, ite_eq_right (Complex.slitPlane_arg_ne_pi h)]
  rfl

variable {n : ℕ}

theorem rev_gate_column (j : Fin n) : j.castSucc.succ.rev = j.rev.castSucc.succ := by
  rw [Fin.rev_succ, Fin.rev_castSucc, Fin.castSucc_succ]

def reverseTag : Tag n → Tag n
  | .source => .sink
  | .gate j s => .gate j.rev s
  | .sink => .source

def reverseEdge : Edge n → Edge n
  | .rail i s => .rail i.rev s
  | .rung j => .rung j.rev

@[simp] theorem reverseTag_tag (k : Fin (n + 2)) (s : Side) :
    reverseTag (tag k s) = tag k.rev s := by
  cases k using Fin.cases with
  | zero => rw [Fin.rev_zero, tag_last, tag_zero]; rfl
  | succ k =>
    cases k using Fin.lastCases with
    | last => rw [Fin.succ_last, Fin.rev_last, tag_last, tag_zero]; rfl
    | cast j => rw [rev_gate_column, tag_gate, tag_gate]; rfl

def verticalSymmetry (n : ℕ) : LadderSymmetry n where
  onTag := reverseTag
  onEdge := reverseEdge
  tag_inv := by intro v; cases v <;> simp [reverseTag]
  edge_inv := by intro e; cases e <;> simp [reverseEdge]
  incident := by
    rintro v (⟨i, s⟩ | j) (rfl | rfl)
    · right
      rw [Edge.left, reverseTag_tag, Fin.rev_castSucc]
      rfl
    · left
      rw [Edge.right, reverseTag_tag, Fin.rev_succ]
      rfl
    · exact .inl rfl
    · exact .inr rfl
  ends := .inr ⟨rfl, rfl⟩

@[simp] theorem reverseTag_reverseTag (v : Tag n) : reverseTag (reverseTag v) = v :=
  (verticalSymmetry n).tag_inv v

@[simp] theorem reverseEdge_reverseEdge (e : Edge n) : reverseEdge (reverseEdge e) = e :=
  (verticalSymmetry n).edge_inv e

variable (C : DiskChain n)

def reverseChain : DiskChain n where
  disk i := verticalDisk (C.disk i.rev)
  pos v := verticalPoint (C.pos (reverseTag v))
  contact k := verticalPoint (C.contact k.rev)
  start := by rw [Fin.rev_zero, C.finish]; rfl
  finish := by rw [Fin.rev_last, C.start]; rfl
  axis k := C.axis k.rev
  source_on := by rw [Fin.rev_zero, verticalPoint_mem_circle]; exact C.sink_on
  sink_on := by rw [Fin.rev_last, verticalPoint_mem_circle]; exact C.source_on
  crossing j := by
    ext p
    obtain ⟨q, rfl⟩ := verticalPoint_inv.surjective p
    rw [Fin.rev_castSucc, Fin.rev_succ, Set.mem_inter_iff, verticalPoint_mem_circle,
      verticalPoint_mem_circle, ← Set.mem_inter_iff, Set.inter_comm, C.crossing]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, verticalPoint_inv.injective.eq_iff,
      reverseTag]
  straddle j := C.straddle j.rev
  contact_mem j := by
    rw [rev_gate_column]
    exact verticalPoint_mem_openSegment (C.contact_mem j.rev)
  centers := fun _ _ h => neg_lt_neg (C.centers (Fin.rev_lt_rev.mpr h))
  contacts := fun _ _ h => neg_lt_neg (C.contacts (Fin.rev_lt_rev.mpr h))
  ordered i s := by
    rw [reverseTag_tag, reverseTag_tag, Fin.rev_castSucc, Fin.rev_succ,
      vertical_arcPos (exit_mem_slitPlane C i.rev s),
      vertical_arcPos (entrance_mem_slitPlane C i.rev s)]
    exact neg_le_neg (C.ordered i.rev s)

@[simp] theorem reverseChain_reverseChain : reverseChain (reverseChain C) = C := by
  have disks (O : Disk) : verticalDisk (verticalDisk O) = O := by
    simp only [verticalDisk, verticalPoint_inv O.center]
  have points (p : Pt) : verticalPoint (verticalPoint p) = p := verticalPoint_inv p
  simp only [reverseChain, disks, reverseTag_reverseTag, Fin.rev_rev, points]

@[simp] theorem reverseChain_pos_tag (k : Fin (n + 2)) (s : Side) :
    (reverseChain C).pos (tag k s) = verticalPoint (C.pos (tag k.rev s)) := by
  simp only [reverseChain, reverseTag_tag]

@[simp] theorem reverseChain_rail (i : Fin (n + 1)) (s : Side) :
    (reverseChain C).rail i s = C.rail i.rev s := by
  simp only [DiskChain.rail, reverseChain, reverseTag_tag, Fin.rev_castSucc, Fin.rev_succ]
  rw [vertical_arcPos (entrance_mem_slitPlane C i.rev s),
    vertical_arcPos (exit_mem_slitPlane C i.rev s), neg_sub_neg]
  rfl

@[simp] theorem reverseChain_g (k : Fin (n + 2)) : (reverseChain C).g k = C.g k.rev := by
  rw [DiskChain.g, reverseChain_pos_tag, reverseChain_pos_tag, dist_verticalPoint, DiskChain.g]

@[simp] theorem reverseChain_h (k : Fin (n + 2)) : (reverseChain C).h k = C.h k.rev := by
  rw [DiskChain.h, reverseChain_g, DiskChain.h]

@[simp] theorem reverseChain_L : (reverseChain C).L = C.L :=
  (dist_verticalPoint (C.pos .sink) (C.pos .source)).trans (dist_comm _ _)

@[simp] theorem reverseChain_weight (e : Edge n) :
    (reverseChain C).weight e = C.weight (reverseEdge e) := by
  cases e with
  | rail i s => exact reverseChain_rail C i s
  | rung j => rw [DiskChain.weight, reverseChain_g, rev_gate_column]; rfl

theorem reverseChain_weight_map (e : Edge n) :
    (reverseChain C).weight (reverseEdge e) = C.weight e := by
  rw [reverseChain_weight, reverseEdge_reverseEdge]

theorem walkCost_reverseChain {a b : Node n} (p : (graph n).Walk a b) :
    walkCost (cost (reverseChain C).weight) (p.map (verticalSymmetry n).hom) =
      walkCost (cost C.weight) p :=
  (verticalSymmetry n).walkCost_map (reverseChain_weight_map C) p

@[simp] theorem reverseChain_P : (reverseChain C).P = C.P :=
  (verticalSymmetry n).P_eq (reverseChain_weight_map C)

@[simp] theorem reverseChain_critical_iff (e : Edge n) :
    Critical (reverseChain C).weight e ↔ Critical C.weight (reverseEdge e) :=
  ((verticalSymmetry n).critical_iff (fun a => (reverseChain_weight C a).symm) e).symm

theorem reverseChain_railSum (s : Side) (k : Fin (n + 2)) :
    railSum (reverseChain C).weight s k =
      railSum C.weight s (Fin.last (n + 1)) - railSum C.weight s k.rev := by
  unfold railSum
  induction k using Fin.induction with
  | zero => rw [Fin.rev_zero, Fin.partialSum_zero, sub_self]
  | succ i ih =>
    rw [Fin.partialSum_succ, ih, Fin.rev_castSucc, Fin.rev_succ, Fin.partialSum_succ,
      reverseChain_weight, reverseEdge]
    ring

theorem reverseChain_d (k : Fin (n + 2)) :
    (reverseChain C).d k = C.d (Fin.last (n + 1)) - C.d k.rev := by
  simp only [DiskChain.d, reverseChain_railSum]
  ring

end DelaunayChains.SaturatedGates
