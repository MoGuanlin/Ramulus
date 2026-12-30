module

public import DelaunayStretch.Shape.OutwardFrames

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Ladder Side SignedCircleCosts

variable {n : ℕ} {T : Type*} [TopologicalSpace T] [Zero T] (C : DiskChain n)

section View

variable (σ : Symmetry) (M : (C.symmetry σ).Motion T) (t : T)

def motionFromView : C.Motion T where
  pos t a := C.symmetryMap σ (M.pos t (σ.tagPerm a))
  disk t i := (M.disk t (σ.index i)).map (C.symmetryMap σ)
  pos_zero a := by
    simp only [M.pos_zero, C.symmetry_pos, σ.tagPerm_tagPerm, C.symmetryMap_symmetryMap]
  disk_zero i := by
    simp only [M.disk_zero, C.symmetry_disk, σ.index_index, Disk.map, C.symmetryMap_symmetryMap]
  continuousAt_pos a :=
    (C.symmetryMap σ).continuous.continuousAt.comp (M.continuousAt_pos (σ.tagPerm a))
  continuousAt_center i :=
    (C.symmetryMap σ).continuous.continuousAt.comp (M.continuousAt_center (σ.index i))

theorem motionFromView_tag (k : Fin (n + 2)) (s : Side) :
    (C.motionFromView σ M).pos t (tag (σ.index k) s.opposite) =
      C.symmetryMap σ (M.pos t (tag k s)) := by
  rw [← σ.tagPerm_tag]
  simp only [motionFromView, σ.tagPerm_tagPerm]

theorem motionFromView_disk (i : Fin (n + 1)) :
    (C.motionFromView σ M).disk t (σ.index i) = (M.disk t i).map (C.symmetryMap σ) := by
  simp only [motionFromView, σ.index_index]

theorem motionFromView_fixed_gate {k : Fin (n + 2)}
    (h : M.MovesGate t (σ.index k) (AffineIsometryEquiv.refl ℝ Pt)) :
    (C.motionFromView σ M).MovesGate t k (AffineIsometryEquiv.refl ℝ Pt) := by
  intro s
  simp only [motionFromView, σ.tagPerm_tag, h s.opposite, AffineIsometryEquiv.coe_refl, id_eq,
    C.symmetry_pos, σ.index_index, opposite_opposite, C.symmetryMap_symmetryMap]

end View

section Gluing

variable (l : Fin (n + 2)) (L : (C.symmetry .reverse).Motion ℝ) (R : C.Motion ℝ)
  (q : ℝ × ℝ)

def glueOutward : C.Motion (ℝ × ℝ) where
  pos q a := if a.level < l then (C.motionFromView .reverse L).pos q.1 a else R.pos q.2 a
  disk q i := if i.succ ≤ l then (C.motionFromView .reverse L).disk q.1 i else R.disk q.2 i
  pos_zero a := by simp
  disk_zero i := by simp
  continuousAt_pos a := by
    by_cases h : a.level < l
    · simp only [ite_eq_left h]
      exact ((C.motionFromView .reverse L).continuousAt_pos a).comp_of_eq continuousAt_fst rfl
    · simp only [ite_eq_right h]
      exact (R.continuousAt_pos a).comp_of_eq continuousAt_snd rfl
  continuousAt_center i := by
    by_cases h : i.succ ≤ l
    · simp only [ite_eq_left h]
      exact ((C.motionFromView .reverse L).continuousAt_center i).comp_of_eq continuousAt_fst rfl
    · simp only [ite_eq_right h]
      exact (R.continuousAt_center i).comp_of_eq continuousAt_snd rfl

theorem glueOutward_pos_before {a : Tag n} (ha : a.level < l) :
    (C.glueOutward l L R).pos q a = (C.motionFromView .reverse L).pos q.1 a :=
  ite_eq_left ha

theorem glueOutward_pos_right {a : Tag n} (ha : l ≤ a.level) :
    (C.glueOutward l L R).pos q a = R.pos q.2 a :=
  ite_eq_right ha.not_gt

theorem glueOutward_tag_right {k : Fin (n + 2)} (hk : l ≤ k) (s : Side) :
    (C.glueOutward l L R).pos q (tag k s) = R.pos q.2 (tag k s) :=
  C.glueOutward_pos_right l L R q (by rwa [level_tag])

theorem glueOutward_disk_right {i : Fin (n + 1)} (hi : l < i.succ) :
    (C.glueOutward l L R).disk q i = R.disk q.2 i :=
  ite_eq_right hi.not_ge

theorem glueOutward_disk_before {i : Fin (n + 1)} (hi : i.succ ≤ l) :
    (C.glueOutward l L R).disk q i = (C.motionFromView .reverse L).disk q.1 i :=
  ite_eq_left hi

theorem glueOutward_disk_left {i : Fin (n + 1)} (hi : l.rev < i.succ) :
    (C.glueOutward l L R).disk q i.rev = (L.disk q.1 i).map (C.symmetryMap .reverse) := by
  have h : i.rev.succ ≤ l := by
    rw [← Fin.rev_castSucc, Fin.rev_le_iff, Fin.le_castSucc_iff]
    exact hi
  exact (C.glueOutward_disk_before l L R q h).trans (C.motionFromView_disk .reverse L q.1 i)

variable (hl : L.MovesGate q.1 l.rev (AffineIsometryEquiv.refl ℝ Pt))
  (hr : R.MovesGate q.2 l (AffineIsometryEquiv.refl ℝ Pt))

include hl hr

theorem glueOutward_gate_agreement (s : Side) :
    R.pos q.2 (tag l s) = (C.motionFromView .reverse L).pos q.1 (tag l s) :=
  (hr s).trans (C.motionFromView_fixed_gate .reverse L q.1 (k := l) hl s).symm

theorem glueOutward_tag_before {k : Fin (n + 2)} (hk : k ≤ l) (s : Side) :
    (C.glueOutward l L R).pos q (tag k s) =
      (C.motionFromView .reverse L).pos q.1 (tag k s) := by
  rcases hk.eq_or_lt with rfl | h
  · exact (C.glueOutward_tag_right _ L R q le_rfl s).trans
      (C.glueOutward_gate_agreement _ L R q hl hr s)
  · exact C.glueOutward_pos_before l L R q (by rwa [level_tag])

theorem glueOutward_tag_left {k : Fin (n + 2)} (hk : l.rev ≤ k) (s : Side) :
    (C.glueOutward l L R).pos q (tag k.rev s.opposite) =
      C.symmetryMap .reverse (L.pos q.1 (tag k s)) :=
  (C.glueOutward_tag_before l L R q hl hr (Fin.rev_le_iff.mpr hk) _).trans
    (C.motionFromView_tag .reverse L q.1 k s)

end Gluing

namespace Motion

variable {C} {D : DiskChain n} {l : Fin (n + 2)} {e : Pt ≃ᵃⁱ[ℝ] Pt} {t : T}

structure AlignedOutward (M : C.Motion T) (t : T) (l : Fin (n + 2))
    (D : DiskChain n) (e : Pt ≃ᵃⁱ[ℝ] Pt) : Prop where
  direct : LinearEquiv.det e.linear = 1
  pos : ∀ k, l ≤ k → ∀ s, D.pos (tag k s) = e (M.pos t (tag k s))
  disk : ∀ i : Fin (n + 1), l < i.succ → D.disk i = (M.disk t i).map e

namespace AlignedOutward

section

variable {M : C.Motion T} (h : M.AlignedOutward t l D e)
include h

theorem fixed_gate (hg : M.MovesGate t l (AffineIsometryEquiv.refl ℝ Pt)) (s : Side) :
    D.pos (tag l s) = e (C.pos (tag l s)) :=
  (h.pos l le_rfl s).trans (congrArg e (hg s))

theorem outwardSimilarity {k : Fin (n + 2)} {S : DirectSimilarity} (hk : l ≤ k)
    (hs : M.CarriesExterior t k S) : C.OutwardSimilarity D k S e := by
  refine ⟨h.direct, fun j hj s => ?_, fun i hi => ?_⟩
  · rw [h.pos _ (hk.trans hj), hs.pos _ hj]
  · rw [h.disk _ (hk.trans_lt hi), hs.disk _ hi]

end

theorem reflect {M : (C.symmetry .reflect).Motion T}
    (h : (C.motionFromView .reflect M).AlignedOutward t l D e) :
    M.AlignedOutward t l (D.symmetry .reflect) (C.outwardFrame D .reflect e) := by
  refine ⟨C.outwardFrame_direct D .reflect h.direct, fun k hk s => ?_, fun i hi => ?_⟩
  · rw [C.outwardFrame_tag_iff, h.pos (Symmetry.reflect.index k) hk, C.motionFromView_tag]
  · rw [C.outwardFrame_disk_iff, h.disk (Symmetry.reflect.index i) hi, C.motionFromView_disk]

variable {i : Fin (n + 1)} {δ : ℝ}

theorem outwardMarkTranslation {he : C.Eligible i}
    (h : he.translation.AlignedOutward δ i.castSucc D e) :
    C.OutwardMarkTranslation D i δ e := by
  refine ⟨h.direct, h.fixed_gate (he.translation_fixed_gate δ le_rfl),
    fun k hk s => ?_, fun j hj => ?_⟩
  · rw [h.pos _ hk.le, he.translation_shifted_gate δ hk s]
  · rw [h.disk j (Fin.castSucc_lt_succ_iff.mpr hj.le)]
    simp only [Eligible.translation, ite_eq_right hj.ne', ite_eq_right hj.not_gt]
    rfl

variable {M : C.Motion T} (h : M.AlignedOutward t i.castSucc D e)
  (hin : M.MovesGate t i.castSucc (AffineIsometryEquiv.refl ℝ Pt))
include h hin

theorem outwardStumpRedraw {a : ℝ}
    (hd : M.disk t i = (C.stumpSimilarity i a).disk (C.disk i))
    (hs : M.CarriesExterior t i.succ (C.stumpSimilarity i a)) :
    C.OutwardStumpRedraw D i a e :=
  ⟨h.fixed_gate hin, by rw [h.disk i i.castSucc_lt_succ, hd],
    h.outwardSimilarity i.castSucc_lt_succ.le hs⟩

theorem outwardWedgeRedraw {W : C.WedgeOpening i} {a : ℝ}
    (hd : M.disk t i = W.redraw a) (hs : M.CarriesExterior t i.succ (W.similarity a)) :
    W.AlignedRedraw D a e :=
  ⟨h.fixed_gate hin, by rw [h.disk i i.castSucc_lt_succ, hd],
    h.outwardSimilarity i.castSucc_lt_succ.le hs⟩

end AlignedOutward
end Motion

variable (l : Fin (n + 2)) (L : (C.symmetry .reverse).Motion ℝ) (R : C.Motion ℝ)
  {q : ℝ × ℝ}

theorem glueOutward_aligned_right (ha : (C.glueOutward l L R).Admissible q) :
    R.AlignedOutward q.2 l ((C.glueOutward l L R).chain ha) ((C.glueOutward l L R).axis q) := by
  let M := C.glueOutward l L R
  exact ⟨M.det_axis q, fun _ hk s => congrArg (M.axis q) (C.glueOutward_tag_right l L R q hk s),
    fun _ hi => congrArg (fun O : Disk => O.map (M.axis q)) (C.glueOutward_disk_right l L R q hi)⟩

theorem glueOutward_aligned_left
    (hl : L.MovesGate q.1 l.rev (AffineIsometryEquiv.refl ℝ Pt))
    (hr : R.MovesGate q.2 l (AffineIsometryEquiv.refl ℝ Pt))
    (ha : (C.glueOutward l L R).Admissible q) :
    L.AlignedOutward q.1 l.rev (((C.glueOutward l L R).chain ha).symmetry .reverse)
      (C.outwardFrame ((C.glueOutward l L R).chain ha) .reverse ((C.glueOutward l L R).axis q)) := by
  let M := C.glueOutward l L R
  refine ⟨C.outwardFrame_direct _ .reverse (M.det_axis q), fun k hk s => ?_, fun i hi => ?_⟩
  · exact (M.outwardFrame_tag_iff .reverse ha k s _).mpr
      (C.glueOutward_tag_left l L R q hl hr hk s)
  · exact (M.outwardFrame_disk_iff .reverse ha i _).mpr (C.glueOutward_disk_left l L R q hi)

end DelaunayStretch.DiskChain
