module

public import DelaunayStretch.Shape.OutwardWedgeRails

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Side SignedCircleCosts
open scoped Topology

theorem Disk.map_injective (e : Pt ≃ᵃⁱ[ℝ] Pt) : Function.Injective (fun O : Disk => O.map e) := by
  rintro ⟨p, r, hr⟩ ⟨q, s, hs⟩
  simp [Disk.map, e.map_eq_iff]

namespace DiskChain

variable {n : ℕ} (C D : DiskChain n) (σ : Symmetry) (e : Pt ≃ᵃⁱ[ℝ] Pt)

theorem symmetryMap_reverse_linear (v : Pt) :
    (C.symmetryMap .reverse).linearIsometryEquiv v = -v := rfl

theorem symmetryMap_linear_symm :
    (C.symmetryMap σ).linear = (D.symmetryMap σ).linear.symm := by
  apply LinearEquiv.ext
  intro v
  apply (D.symmetryMap σ).linear.injective
  rw [LinearEquiv.apply_symm_apply]
  cases σ with
  | reflect => exact C.symmetryMap_symmetryMap .reflect v
  | reverse => exact neg_neg v

def outwardFrame : Pt ≃ᵃⁱ[ℝ] Pt :=
  ((C.symmetryMap σ).trans e).trans (D.symmetryMap σ)

theorem outwardFrame_apply (p : Pt) :
    C.outwardFrame D σ e p = D.symmetryMap σ (e (C.symmetryMap σ p)) := rfl

theorem det_outwardFrame :
    LinearEquiv.det (C.outwardFrame D σ e).linear = LinearEquiv.det e.linear := by
  change LinearEquiv.det (((C.symmetryMap σ).linear.trans e.linear).trans
    (D.symmetryMap σ).linear) = _
  rw [C.symmetryMap_linear_symm D σ, LinearEquiv.det_conj]

theorem outwardFrame_direct {e : Pt ≃ᵃⁱ[ℝ] Pt} (he : LinearEquiv.det e.linear = 1) :
    LinearEquiv.det (C.outwardFrame D σ e).linear = 1 :=
  (C.det_outwardFrame D σ e).trans he

@[simp] theorem outwardFrame_reverse_linear :
    (C.outwardFrame D .reverse e).linearIsometryEquiv = e.linearIsometryEquiv := by
  apply LinearIsometryEquiv.ext
  intro v
  change (D.symmetryMap .reverse).linearIsometryEquiv
    (e.linearIsometryEquiv ((C.symmetryMap .reverse).linearIsometryEquiv v)) = _
  rw [C.symmetryMap_reverse_linear, D.symmetryMap_reverse_linear, map_neg, neg_neg]

theorem outwardFrame_reflect_linear :
    (C.outwardFrame D .reflect e).linearIsometryEquiv =
      (((C.symmetryMap .reflect).linearIsometryEquiv.trans e.linearIsometryEquiv).trans
        (D.symmetryMap .reflect).linearIsometryEquiv) := rfl

theorem outwardFrame_pos_iff (a : Tag n) (p : Pt) :
    (D.symmetry σ).pos a = C.outwardFrame D σ e p ↔
      D.pos (σ.tagPerm a) = e (C.symmetryMap σ p) := by
  rw [D.symmetry_pos, C.outwardFrame_apply, (D.symmetryMap σ).map_eq_iff]

theorem outwardFrame_tag_iff (k : Fin (n + 2)) (s : Side) (p : Pt) :
    (D.symmetry σ).pos (tag k s) = C.outwardFrame D σ e p ↔
      D.pos (tag (σ.index k) s.opposite) = e (C.symmetryMap σ p) := by
  rw [C.outwardFrame_pos_iff, σ.tagPerm_tag]

theorem map_outwardFrame (O : Disk) :
    O.map (C.outwardFrame D σ e) =
      ((O.map (C.symmetryMap σ)).map e).map (D.symmetryMap σ) := rfl

theorem outwardFrame_disk_iff (i : Fin (n + 1)) (O : Disk) :
    (D.symmetry σ).disk i = O.map (C.outwardFrame D σ e) ↔
      D.disk (σ.index i) = (O.map (C.symmetryMap σ)).map e := by
  rw [D.symmetry_disk, C.map_outwardFrame]
  exact (Disk.map_injective (D.symmetryMap σ)).eq_iff

namespace Motion

variable {C} {T : Type*} [TopologicalSpace T] [Zero T] (M : C.Motion T) {t : T}
  (ha : M.Admissible t)

theorem outwardFrame_tag_iff (k : Fin (n + 2)) (s : Side) (p : Pt) :
    ((M.chain ha).symmetry σ).pos (tag k s) =
        C.outwardFrame (M.chain ha) σ (M.axis t) p ↔
      M.pos t (tag (σ.index k) s.opposite) = C.symmetryMap σ p := by
  rw [C.outwardFrame_tag_iff, M.chain_pos, alignedPos, (M.axis t).map_eq_iff]

theorem outwardFrame_disk_iff (i : Fin (n + 1)) (O : Disk) :
    ((M.chain ha).symmetry σ).disk i =
        O.map (C.outwardFrame (M.chain ha) σ (M.axis t)) ↔
      M.disk t (σ.index i) = O.map (C.symmetryMap σ) := by
  rw [C.outwardFrame_disk_iff, M.chain_disk, alignedDisk]
  exact (Disk.map_injective (M.axis t)).eq_iff

end Motion

namespace OutwardVariation

variable {C} {l : Fin (n + 2)}

theorem realizes_outwardFrame_reflect_iff (W : (C.symmetry .reflect).OutwardVariation l)
    (hc : C.HasPureLabels) (t : ℝ) :
    W.unreflect.Realizes D t e.linearIsometryEquiv ↔
      W.Realizes (D.symmetry .reflect) t (C.outwardFrame D .reflect e).linearIsometryEquiv := by
  rw [C.outwardFrame_reflect_linear]
  exact W.realizes_unreflect_iff hc D t e.linearIsometryEquiv

end OutwardVariation

end DiskChain
end DelaunayStretch
