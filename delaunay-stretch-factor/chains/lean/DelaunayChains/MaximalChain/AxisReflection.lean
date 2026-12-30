module

public import DelaunayChains.MaximalChain.DirectAlignment
public import DelaunayChains.MaximalChain.Normalization

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Side

variable {n : ℕ}

def oppositeSide : Side → Side
  | upper => lower
  | lower => upper

def reflectTag : Tag n → Tag n
  | .source => .source
  | .sink => .sink
  | .gate j b => .gate j (oppositeSide b)

theorem reflectTag_tag (i : Fin (n + 2)) (b : Side) :
    reflectTag (tag i b) = tag i (oppositeSide b) := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last, tag_last]; rfl
    | cast j => rw [tag_gate, tag_gate]; rfl

def axisReflection : Pt ≃ᵃⁱ[ℝ] Pt :=
  (ℝ ∙ (!₂[1, 0] : Pt)).reflection.toAffineIsometryEquiv

theorem axisReflection_apply (p : Pt) : axisReflection p = !₂[x p, -y p] := by
  change (ℝ ∙ (!₂[1, 0] : Pt)).reflection p = _
  rw [Submodule.reflection_singleton_apply]
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    simp [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_two, two_smul, x, y]

theorem x_axisReflection (p : Pt) : x (axisReflection p) = x p := by
  rw [axisReflection_apply]; rfl

theorem y_axisReflection (p : Pt) : y (axisReflection p) = -y p := by
  rw [axisReflection_apply]; rfl

theorem axisReflection_fixed {p : Pt} (hp : y p = 0) : axisReflection p = p := by
  refine PiLp.ext (Fin.forall_fin_two.mpr ⟨x_axisReflection p, ?_⟩)
  change y (axisReflection p) = y p
  rw [y_axisReflection, hp, neg_zero]

theorem arcPos_axisReflection (O : Disk) (b : Side) (p : Pt) :
    (O.map axisReflection).arcPos b (axisReflection p) = O.arcPos (oppositeSide b) p := by
  cases b <;> simp [Disk.arcPos, Disk.radial, Disk.map, oppositeSide,
    x_axisReflection, y_axisReflection, neg_add_eq_sub]

variable (C : DiskChain n)

def reflectedChain : DiskChain n where
  disk i := (C.disk i).map axisReflection
  pos a := axisReflection (C.pos (reflectTag a))
  contact i := axisReflection (C.contact i)
  start := congrArg axisReflection C.start
  finish := congrArg axisReflection C.finish
  axis i := by rw [y_axisReflection, C.axis, neg_zero]
  source_on := (Disk.mem_circle_map _ _ _).mpr C.source_on
  sink_on := (Disk.mem_circle_map _ _ _).mpr C.sink_on
  crossing j := (map_crossing C j axisReflection).trans (Set.pair_comm _ _)
  straddle j := by
    rw [y_axisReflection, y_axisReflection]
    exact ⟨neg_pos.mpr (C.straddle j).2, neg_neg_of_pos (C.straddle j).1⟩
  contact_mem j := by
    rw [openSegment_symm]
    exact (image_openSegment ℝ axisReflection.toAffineEquiv.toAffineMap _ _).subset
      (Set.mem_image_of_mem _ (C.contact_mem j))
  centers i a h := by
    simp only [Disk.map, x_axisReflection]
    exact C.centers h
  contacts i a h := by
    simp only [x_axisReflection]
    exact C.contacts h
  ordered i b := by
    rw [reflectTag_tag, reflectTag_tag, arcPos_axisReflection, arcPos_axisReflection]
    exact C.ordered i _

theorem reflectedChain_isNormalized {C : DiskChain n} (hn : IsNormalized C) :
    IsNormalized (reflectedChain C) :=
  ⟨(axisReflection_fixed C.source_axis).trans hn.source,
    (axisReflection_fixed C.sink_axis).trans hn.sink⟩

theorem reflectedChain_rail (i : Fin (n + 1)) (b : Side) :
    (reflectedChain C).rail i b = C.rail i (oppositeSide b) := by
  simp only [DiskChain.rail, reflectedChain, reflectTag_tag, arcPos_axisReflection]
  rfl

theorem reflectedChain_g (i : Fin (n + 2)) : (reflectedChain C).g i = C.g i := by
  simp only [DiskChain.g, reflectedChain, reflectTag_tag, axisReflection.dist_map]
  exact dist_comm _ _

end DelaunayChains.MaximalChain
