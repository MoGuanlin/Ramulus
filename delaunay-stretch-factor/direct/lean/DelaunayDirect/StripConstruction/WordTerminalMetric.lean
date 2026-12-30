import DelaunayDirect.StripConstruction.WordPositiveBoundary
import DelaunayDirect.StripConstruction.BoundaryLifts

noncomputable section
namespace DelaunayDirect.StripConstruction

open Real
open scoped EuclideanGeometry

namespace GroupWord

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)

def leftTerminal : w.indexedHalf.Vertex := w.indexedHalf.left w.terminal

def rightTerminal : w.indexedHalf.Vertex := w.indexedHalf.right w.terminal

theorem terminal_indices_ne : w.leftTerminal ≠ w.rightTerminal := by
  intro he
  have hs := ((w.indexedHalf.left_eq_right_iff _ _).mp he).2
  change w.terminal = .fan 0 ∨ w.terminal = .base at hs
  simp [w.terminal_eq] at hs

theorem terminal_points :
    w.indexedHalf.doubledPoint w.leftTerminal = reflectPt (toOriginal k w.finish.A) ∧
    w.indexedHalf.doubledPoint w.rightTerminal = toOriginal k w.finish.A := by
  rw [leftTerminal, w.indexedHalf.doubledPoint_left]
  exact ⟨congrArg reflectPt w.terminal_point, w.terminal_point⟩

theorem terminal_coordinates :
    x (w.indexedHalf.doubledPoint w.leftTerminal) = -x w.finish.A ∧
    x (w.indexedHalf.doubledPoint w.rightTerminal) = x w.finish.A ∧
    y (w.indexedHalf.doubledPoint w.leftTerminal) =
      y (w.indexedHalf.doubledPoint w.rightTerminal) := by
  rw [w.terminal_points.1, w.terminal_points.2]
  refine ⟨congrArg Neg.neg (toOriginal_x k w.finish.A), toOriginal_x k w.finish.A, ?_⟩
  simp [reflectPt, conjPt, y]

theorem terminal_labels :
    w.indexedHalf.signedLabel w.leftTerminal = -w.finish.L ∧
    w.indexedHalf.signedLabel w.rightTerminal = w.finish.L := by
  rw [leftTerminal, w.indexedHalf.signedLabel_left]
  exact ⟨congrArg Neg.neg w.terminal_label, w.terminal_label⟩

theorem label_eq_min_pathDist (v : WordIndex n k) :
    w.label v = min (pathDist w.halfGraph w.indexedHalf.weight (.fan 0) v)
      (pathDist w.halfGraph w.indexedHalf.weight .base v) :=
  w.indexedHalf.label_eq_min_pathDist v

theorem terminal_label_eq_min :
    w.finish.L = min (pathDist w.halfGraph w.indexedHalf.weight (.fan 0) w.terminal)
      (pathDist w.halfGraph w.indexedHalf.weight .base w.terminal) :=
  w.terminal_label.symm.trans (w.label_eq_min_pathDist w.terminal)

theorem doubled_connected : w.indexedHalf.doubled.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    ⟨w.indexedHalf.right (.fan 0), fun v => ?_⟩
  have hv : v ∈ Set.range w.indexedHalf.right ∪ Set.range w.indexedHalf.left := by
    rw [w.indexedHalf.range_right_union_left]
    exact Set.mem_univ v
  rcases hv with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact (w.indexedHalf.seam_reachable (.inl rfl) u).map w.indexedHalf.rightHom
  · rw [← w.left_seam.1]
    exact (w.indexedHalf.seam_reachable (.inl rfl) u).map w.indexedHalf.leftHom

theorem doubledFace_signed_feasible {f : IndexedFace w.indexedHalf.Vertex}
    (hf : f ∈ w.doubledFaces) {u v : w.indexedHalf.Vertex}
    (ht : f.Traverses (u, v) ∨ f.Traverses (v, u)) :
    |w.indexedHalf.signedLabel v - w.indexedHalf.signedLabel u| ≤
      dist (w.indexedHalf.doubledPoint u) (w.indexedHalf.doubledPoint v) :=
  w.indexedHalf.signed_feasible u v ((w.doubled_adj_iff_traverses u v).mpr ⟨f, hf, ht⟩)

theorem terminal_walk_lower (q : w.indexedHalf.doubled.Walk w.leftTerminal w.rightTerminal) :
    2 * w.finish.L ≤ walkCost w.indexedHalf.doubledWeight q := by
  rw [← w.terminal_label]
  exact w.indexedHalf.terminal_walk_lower q

theorem terminal_walk :
    ∃ q : w.indexedHalf.doubled.Walk w.leftTerminal w.rightTerminal,
      walkCost w.indexedHalf.doubledWeight q = 2 * w.finish.L := by
  rw [← w.terminal_label]
  exact w.indexedHalf.terminal_walk w.terminal

theorem terminal_pathDist :
    pathDist w.indexedHalf.doubled w.indexedHalf.doubledWeight w.leftTerminal w.rightTerminal =
      2 * w.finish.L := by
  rw [← w.terminal_label]
  exact w.indexedHalf.terminal_pathDist w.terminal

theorem terminal_separation_abs :
    dist (w.indexedHalf.doubledPoint w.leftTerminal) (w.indexedHalf.doubledPoint w.rightTerminal) =
      2 * |x w.finish.A| := by
  rw [w.terminal_points.1, w.terminal_points.2, reflectPt_separation, toOriginal_x]

variable (hx : 0 < x w.finish.A)

include hx

theorem terminal_separation :
    dist (w.indexedHalf.doubledPoint w.leftTerminal) (w.indexedHalf.doubledPoint w.rightTerminal) =
      2 * x w.finish.A := by
  rw [w.terminal_separation_abs, abs_of_pos hx]

theorem terminal_points_ne :
    w.indexedHalf.doubledPoint w.leftTerminal ≠ w.indexedHalf.doubledPoint w.rightTerminal :=
  w.indexedHalf.terminal_points_ne (v := w.terminal) (w.terminal_x.symm ▸ hx)

theorem terminal_ratio :
    pathDist w.indexedHalf.doubled w.indexedHalf.doubledWeight w.leftTerminal w.rightTerminal /
      dist (w.indexedHalf.doubledPoint w.leftTerminal) (w.indexedHalf.doubledPoint w.rightTerminal) =
        w.finish.L / x w.finish.A := by
  rw [w.terminal_pathDist, w.terminal_separation hx, mul_div_mul_left _ _ two_ne_zero]

end GroupWord

structure IsLiftedDisk {V : Type*} (G : SimpleGraph V) (P : V → Pt)
    (F : Set (IndexedFace V)) (b : ℕ) (U O : ℤ → V) (L α ω : ℤ → ℝ) : Prop where
  assembly : DiskAssembly Set.univ F
  connected : G.Connected
  edges : ∀ u v, G.Adj u v ↔ ∃ f ∈ F, f.Traverses (u, v) ∨ f.Traverses (v, u)
  positive : ∀ f ∈ F, PositiveFace (P f.1.1) (P f.1.2) (P f.2)
  unique : ∀ {f g s o q}, f ∈ F → IndexedFace.Cyclic f s o →
    g ∈ F → IndexedFace.Cyclic g s q → f = g ∧ o = q
  interior : ∀ {s : V × V} {o q : V}, (∃ f ∈ F, f.Cyclic s o) → (∃ g ∈ F, g.Cyclic s.swap q) →
    ∠ (P s.1) (P o) (P s.2) + ∠ (P s.2) (P q) (P s.1) ≤ π
  vertex_period : Function.Periodic U b
  opposite_period : Function.Periodic O b
  vertices : Function.Bijective (fun i : Fin b => U i.val)
  boundary : ∀ u v, BoundaryEdge F (u, v) ↔ ∃! i : Fin b, U i.val = u ∧ U (i.val + 1) = v
  incident : ∀ i, ∃! f, f ∈ F ∧ f.Cyclic (U i, U (i + 1)) (O i)
  lifts : PositiveBoundary b (P ∘ U) (P ∘ O) L α ω

namespace GroupWord

variable {p : GroupProfile} {n k : ℕ} (w : GroupWord p n k)

abbrev HasLiftedDisk : Prop :=
  IsLiftedDisk w.indexedHalf.doubled w.indexedHalf.doubledPoint w.doubledFaces
    w.circuit.length w.positiveVertex w.positiveOpposite (fun i => (w.reversedEntry i).len)
    w.positiveArg (fun i => (w.reversedEntry i).ω)

theorem liftedDisk (hi : w.InteriorSums) (hw : w.ClockwiseLifts) : w.HasLiftedDisk where
  assembly := w.doubledDisk
  connected := w.doubled_connected
  edges := w.doubled_adj_iff_traverses
  positive _ := w.doubledFaces_positive
  unique := w.doubledFace_side_unique
  interior := hi.doubled_incident_angle_sum_le
  vertex_period := w.positiveVertex_period
  opposite_period := w.positiveOpposite_period
  vertices := w.positiveVertex_bijective
  boundary := w.doubled_boundaryEdge_iff_positiveVertex
  incident := w.positive_incident_face
  lifts := hw.indexedPositiveBoundary

theorem exists_indexedCore_ofMatch (M : MatchingRootBounds) (h : MatchAngleBounds M)
    (hs : (GroupProfile.ofMatch M).SumBounds) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m l : ℕ) (u : GroupWord (GroupProfile.ofMatch M) m l),
      u.HasLiftedDisk ∧ 9 / 10 < x u.finish.A ∧
      u.indexedHalf.doubledPoint u.leftTerminal ≠ u.indexedHalf.doubledPoint u.rightTerminal ∧
      M.C_circ - ε <
        pathDist u.indexedHalf.doubled u.indexedHalf.doubledWeight u.leftTerminal u.rightTerminal /
          dist (u.indexedHalf.doubledPoint u.leftTerminal)
            (u.indexedHalf.doubledPoint u.rightTerminal) := by
  obtain ⟨m, l, u, hi, hw, hx, hr⟩ := exists_word_ofMatch M h hs hε
  have hx₀ := lt_trans (by norm_num : (0 : ℝ) < 9 / 10) hx
  refine ⟨m, l, u, u.liftedDisk hi hw, hx, u.terminal_points_ne hx₀, ?_⟩
  rw [u.terminal_ratio hx₀]
  exact hr

end GroupWord

end DelaunayDirect.StripConstruction
