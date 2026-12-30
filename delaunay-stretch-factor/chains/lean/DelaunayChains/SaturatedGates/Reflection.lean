module

public import DelaunayChains.SaturatedGates.LadderSymmetry
public import DelaunayChains.SaturatedGates.Wedge

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side

def reflectPoint (p : Pt) : Pt := !₂[x p, -y p]

@[simp] theorem x_reflectPoint (p : Pt) : x (reflectPoint p) = x p := rfl
@[simp] theorem y_reflectPoint (p : Pt) : y (reflectPoint p) = -y p := rfl

theorem reflectPoint_inv : Function.Involutive reflectPoint := by
  intro p
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, ?_⟩)
  exact neg_neg (y p)

@[simp] theorem dist_reflectPoint (p q : Pt) : dist (reflectPoint p) (reflectPoint q) = dist p q := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp only [dist_sq_coordinates, x_reflectPoint, y_reflectPoint, neg_sub_neg, sub_sq_comm (y q)]

theorem reflectPoint_mem_openSegment {p a b : Pt} (h : p ∈ openSegment ℝ a b) :
    reflectPoint p ∈ openSegment ℝ (reflectPoint a) (reflectPoint b) := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := h
  refine ⟨u, v, hu, hv, huv, PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, ?_⟩)⟩
  change u * -y a + v * -y b = -(u * y a + v * y b)
  rw [mul_neg, mul_neg, neg_add]

def reflectDisk (O : Disk) : Disk := ⟨reflectPoint O.center, O.radius, O.radius_pos⟩

@[simp] theorem reflectPoint_mem_circle (O : Disk) (p : Pt) :
    reflectPoint p ∈ (reflectDisk O).circle ↔ p ∈ O.circle := by
  simp only [Disk.mem_circle, reflectDisk, dist_reflectPoint]

theorem reflect_radial (O : Disk) (s : Side) (p : Pt) :
    (reflectDisk O).radial s (reflectPoint p) = O.radial (opposite s) p := by
  cases s <;> simp only [Disk.radial, reflectDisk, opposite, x_reflectPoint, y_reflectPoint,
    neg_sub_neg]

@[simp] theorem reflect_arcPos (O : Disk) (s : Side) (p : Pt) :
    (reflectDisk O).arcPos s (reflectPoint p) = O.arcPos (opposite s) p :=
  congrArg Complex.arg (reflect_radial O s p)

variable {n : ℕ}

@[simp] theorem opposite_opposite (s : Side) : opposite (opposite s) = s := by cases s <;> rfl

def reflectTag : Tag n → Tag n
  | .source => .source
  | .gate j s => .gate j (opposite s)
  | .sink => .sink

def reflectEdge : Edge n → Edge n
  | .rail i s => .rail i (opposite s)
  | .rung j => .rung j

@[simp] theorem reflectTag_tag (k : Fin (n + 2)) (s : Side) :
    reflectTag (tag k s) = tag k (opposite s) := by
  cases k using Fin.cases with
  | zero => rfl
  | succ k =>
    cases k using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last, tag_last]; rfl
    | cast j => rw [tag_gate, tag_gate]; rfl

def horizontalSymmetry (n : ℕ) : LadderSymmetry n where
  onTag := reflectTag
  onEdge := reflectEdge
  tag_inv := by intro v; cases v <;> simp [reflectTag]
  edge_inv := by intro e; cases e <;> simp [reflectEdge]
  incident := by
    rintro v (⟨i, s⟩ | j) (rfl | rfl)
    · exact .inl (reflectTag_tag _ _)
    · exact .inr (reflectTag_tag _ _)
    · exact .inr rfl
    · exact .inl rfl
  ends := .inl ⟨rfl, rfl⟩

@[simp] theorem reflectTag_reflectTag (v : Tag n) : reflectTag (reflectTag v) = v :=
  (horizontalSymmetry n).tag_inv v

@[simp] theorem reflectEdge_reflectEdge (e : Edge n) : reflectEdge (reflectEdge e) = e :=
  (horizontalSymmetry n).edge_inv e

variable (C : DiskChain n)

def reflect : DiskChain n where
  disk i := reflectDisk (C.disk i)
  pos v := reflectPoint (C.pos (reflectTag v))
  contact k := reflectPoint (C.contact k)
  start := congrArg reflectPoint C.start
  finish := congrArg reflectPoint C.finish
  axis k := by rw [y_reflectPoint, C.axis, neg_zero]
  source_on := (reflectPoint_mem_circle _ _).mpr C.source_on
  sink_on := (reflectPoint_mem_circle _ _).mpr C.sink_on
  crossing j := by
    ext p
    obtain ⟨q, rfl⟩ := reflectPoint_inv.surjective p
    rw [Set.mem_inter_iff, reflectPoint_mem_circle, reflectPoint_mem_circle,
      ← Set.mem_inter_iff, C.crossing]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, reflectPoint_inv.injective.eq_iff,
      reflectTag, opposite, or_comm]
  straddle j := ⟨neg_pos.mpr (C.straddle j).2, neg_neg_of_pos (C.straddle j).1⟩
  contact_mem j := by
    rw [openSegment_symm]
    exact reflectPoint_mem_openSegment (C.contact_mem j)
  centers := C.centers
  contacts := C.contacts
  ordered i s := by
    rw [reflectTag_tag, reflectTag_tag, reflect_arcPos, reflect_arcPos]
    exact C.ordered i (opposite s)

@[simp] theorem reflect_reflect : reflect (reflect C) = C := by
  have disks (O : Disk) : reflectDisk (reflectDisk O) = O := by
    simp only [reflectDisk, reflectPoint_inv O.center]
  have points (p : Pt) : reflectPoint (reflectPoint p) = p := reflectPoint_inv p
  simp only [reflect, disks, reflectTag_reflectTag, points]

@[simp] theorem reflect_pos_tag (k : Fin (n + 2)) (s : Side) :
    (reflect C).pos (tag k s) = reflectPoint (C.pos (tag k (opposite s))) := by
  simp only [reflect, reflectTag_tag]

@[simp] theorem reflect_rail (i : Fin (n + 1)) (s : Side) :
    (reflect C).rail i s = C.rail i (opposite s) := by
  simp only [DiskChain.rail, reflect, reflectTag_tag, reflect_arcPos]
  rfl

@[simp] theorem reflect_g (k : Fin (n + 2)) : (reflect C).g k = C.g k := by
  rw [DiskChain.g, reflect_pos_tag, reflect_pos_tag, dist_reflectPoint]
  exact dist_comm _ _

@[simp] theorem reflect_h (k : Fin (n + 2)) : (reflect C).h k = C.h k := by
  rw [DiskChain.h, reflect_g, DiskChain.h]

@[simp] theorem reflect_L : (reflect C).L = C.L := dist_reflectPoint _ _

@[simp] theorem reflect_weight (e : Edge n) : (reflect C).weight e = C.weight (reflectEdge e) := by
  cases e with
  | rail i s => exact reflect_rail C i s
  | rung j => exact reflect_g C j.castSucc.succ

@[simp] theorem reflect_railSum (s : Side) (k : Fin (n + 2)) :
    railSum (reflect C).weight s k = railSum C.weight (opposite s) k := by
  simp only [railSum, reflect_weight, reflectEdge]

@[simp] theorem reflect_d (k : Fin (n + 2)) : (reflect C).d k = -C.d k := by
  simp only [DiskChain.d, reflect_railSum, opposite, neg_sub]

theorem reflect_weight_map (e : Edge n) : (reflect C).weight (reflectEdge e) = C.weight e := by
  rw [reflect_weight, reflectEdge_reflectEdge]

theorem walkCost_reflect {a b : Node n} (p : (graph n).Walk a b) :
    walkCost (cost (reflect C).weight) (p.map (horizontalSymmetry n).hom) =
      walkCost (cost C.weight) p :=
  (horizontalSymmetry n).walkCost_map (reflect_weight_map C) p

@[simp] theorem reflect_P : (reflect C).P = C.P :=
  (horizontalSymmetry n).P_eq (reflect_weight_map C)

@[simp] theorem reflect_critical_iff (e : Edge n) :
    Critical (reflect C).weight e ↔ Critical C.weight (reflectEdge e) :=
  ((horizontalSymmetry n).critical_iff (fun a => (reflect_weight C a).symm) e).symm

end DelaunayChains.SaturatedGates
