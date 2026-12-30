module

public import DelaunayStretch.Shape.OutwardGluing

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Ladder Side
open scoped Real Topology

variable {m n : ℕ} {C : DiskChain n} {marks : Finset (Fin (n + 1))}
  {i : Fin (n + 1)} {l : Fin (n + 2)} {T : Type*} [TopologicalSpace T] [Zero T]

namespace Motion

structure DiskConditions (M : C.Motion T) (t : T) (marks : Finset (Fin (n + 1)))
    (i : Fin (n + 1)) : Prop where
  incident : ∀ s, M.pos t (tag i.castSucc s) ∈ (M.disk t i).circle ∧
    M.pos t (tag i.succ s) ∈ (M.disk t i).circle
  preserves_tie : ∀ s, C.rail i s = 0 → M.pos t (tag i.castSucc s) = M.pos t (tag i.succ s)
  formalChord_eq : i ∈ marks → formalChord (M.pos t) i.castSucc = formalChord (M.pos t) i.succ

structure OutwardConditions (M : C.Motion T) (t : T) (l : Fin (n + 2))
    (marks : Finset (Fin (n + 1))) : Prop where
  fixed : M.MovesGate t l (AffineIsometryEquiv.refl ℝ Pt)
  disk : ∀ i : Fin (n + 1), l < i.succ → M.DiskConditions t marks i

variable {M : C.Motion T} {t : T}

theorem DiskConditions.congr {U : Type*} [TopologicalSpace U] [Zero U]
    {N : C.Motion U} {u : U} (h : M.DiskConditions t marks i)
    (hd : N.disk u i = M.disk t i)
    (ha : ∀ s, N.pos u (tag i.castSucc s) = M.pos t (tag i.castSucc s))
    (hb : ∀ s, N.pos u (tag i.succ s) = M.pos t (tag i.succ s)) :
    N.DiskConditions u marks i := by
  refine ⟨fun s => ?_, fun s hz => ?_, fun hi => ?_⟩
  · rw [hd, ha, hb]
    exact h.incident s
  · rw [ha, hb, h.preserves_tie s hz]
  · simpa only [formalChord, ha, hb] using h.formalChord_eq hi

theorem CarriesExterior.diskConditions {S : DirectSimilarity} (hs : M.CarriesExterior t l S)
    (hb : C.Admissible m marks) (hi : l < i.succ) : M.DiskConditions t marks i :=
  ⟨hs.incident hi, hs.preserves_tie hi, fun hm => hs.formalChord_eq hi (hb.eligible i hm)⟩

theorem CarriesExterior.outwardConditions {S : DirectSimilarity}
    (hs : M.CarriesExterior t i.succ S) (hb : C.Admissible m marks)
    (hf : M.MovesGate t i.castSucc (AffineIsometryEquiv.refl ℝ Pt))
    (hi : M.DiskConditions t marks i) : M.OutwardConditions t i.castSucc marks := by
  refine ⟨hf, fun j hj => ?_⟩
  rcases (Fin.castSucc_lt_succ_iff.mp hj).eq_or_lt with rfl | h
  · exact hi
  · exact hs.diskConditions hb (Fin.succ_lt_succ_iff.mpr h)

theorem CarriesExterior.stump_outwardConditions {a : ℝ}
    (hs : M.CarriesExterior t i.succ (C.stumpSimilarity i a))
    (hb : C.Admissible m marks) (hi : i ≠ 0) (ho : i ∉ marks) (hp : C.IsStump i)
    (hf : M.MovesGate t i.castSucc (AffineIsometryEquiv.refl ℝ Pt))
    (hd : M.disk t i = (C.stumpSimilarity i a).disk (C.disk i)) (ha : a ∈ Set.Ioo 0 π) :
    M.OutwardConditions t i.castSucc marks :=
  hs.outwardConditions hb hf ⟨hs.stump_incident hf hd hi ha,
    fun s hz => ((hp s).ne' hz).elim, fun hm => (ho hm).elim⟩

theorem CarriesExterior.wedge_outwardConditions {W : C.WedgeOpening i} {a : ℝ}
    (hs : M.CarriesExterior t i.succ (W.similarity a)) (hb : C.Admissible m marks)
    (hf : M.MovesGate t i.castSucc (AffineIsometryEquiv.refl ℝ Pt))
    (hd : M.disk t i = W.redraw a) (ha : W.angle a ∈ Set.Ioo 0 π) :
    M.OutwardConditions t i.castSucc marks :=
  hs.outwardConditions hb hf ⟨hs.wedge_incident hf hd ha, hs.wedge_preserves_tie hf,
    fun hm => (hb.ordinary_of_wedge W.wedge hm).elim⟩

end Motion

section View

variable (C) (σ : Symmetry) (M : (C.symmetry σ).Motion T) (t : T)

theorem motionFromView_formalChord (k : Fin (n + 2)) :
    formalChord ((C.motionFromView σ M).pos t) k =
      (C.symmetryMap σ).linearIsometryEquiv (-formalChord (M.pos t) (σ.index k)) := by
  simp only [formalChord, motionFromView, σ.tagPerm_tag, opposite_upper, opposite_lower, neg_sub]
  exact ((C.symmetryMap σ).map_vsub _ _).symm

theorem motionFromView_diskConditions
    (h : M.DiskConditions t (σ.mapMarks marks) (σ.index i)) :
    (C.motionFromView σ M).DiskConditions t marks i := by
  refine ⟨fun s => ?_, fun s hz => ?_, fun hi => ?_⟩
  · have hon := h.incident s.opposite
    simp only [motionFromView, σ.tagPerm_tag, Disk.mem_circle_map]
    cases σ with
    | reflect => exact hon
    | reverse =>
      simp only [Symmetry.reverse_index, Fin.rev_castSucc, Fin.rev_succ]
      exact hon.symm
  · have he := h.preserves_tie s.opposite ((C.symmetry_rail_index σ i s).trans hz)
    simp only [motionFromView, σ.tagPerm_tag, (C.symmetryMap σ).map_eq_iff]
    cases σ with
    | reflect => exact he
    | reverse =>
      simp only [Symmetry.reverse_index, Fin.rev_castSucc, Fin.rev_succ]
      exact he.symm
  · have he := h.formalChord_eq ((σ.index_mem_mapMarks marks i).mpr hi)
    rw [C.motionFromView_formalChord, C.motionFromView_formalChord,
      (C.symmetryMap σ).linearIsometryEquiv.injective.eq_iff, neg_inj]
    cases σ with
    | reflect => exact he
    | reverse =>
      simp only [Symmetry.reverse_index, Fin.rev_castSucc, Fin.rev_succ]
      exact he.symm

end View

theorem Motion.OutwardConditions.unreflect {M : (C.symmetry .reflect).Motion T} {t : T}
    (h : M.OutwardConditions t l marks) :
    (C.motionFromView .reflect M).OutwardConditions t l marks := by
  refine ⟨C.motionFromView_fixed_gate .reflect M t h.fixed, fun i hi => ?_⟩
  apply C.motionFromView_diskConditions .reflect M t
  rw [Symmetry.reflect_mapMarks]
  exact h.disk i hi

section Gluing

variable (C l) (L : (C.symmetry .reverse).Motion ℝ) (R : C.Motion ℝ)

section Pointwise

variable {q : ℝ × ℝ}
  (hl : L.OutwardConditions q.1 l.rev (Symmetry.reverse.mapMarks marks))
  (hr : R.OutwardConditions q.2 l marks)
include hl hr

theorem glueOutward_diskConditions (i : Fin (n + 1)) :
    (C.glueOutward l L R).DiskConditions q marks i := by
  rcases le_or_gt i.succ l with hi | hi
  · have hi' : l.rev < i.rev.succ := by
      rwa [← Fin.rev_castSucc, Fin.rev_lt_rev, Fin.castSucc_lt_iff_succ_le]
    have h := C.motionFromView_diskConditions .reverse L q.1 (i := i) (hl.disk i.rev hi')
    exact h.congr (C.glueOutward_disk_before l L R q hi)
      (C.glueOutward_tag_before l L R q hl.fixed hr.fixed (i.castSucc_lt_succ.le.trans hi))
      (C.glueOutward_tag_before l L R q hl.fixed hr.fixed hi)
  · exact (hr.disk i hi).congr (C.glueOutward_disk_right l L R q hi)
      (C.glueOutward_tag_right l L R q (Fin.le_castSucc_iff.mpr hi))
      (C.glueOutward_tag_right l L R q hi.le)

theorem glueOutward_incident : (C.glueOutward l L R).Incident q :=
  fun i => (C.glueOutward_diskConditions l L R hl hr i).incident

theorem glueOutward_preserves_tie (i : Fin (n + 1)) (s : Side) (hz : C.rail i s = 0) :
    (C.glueOutward l L R).pos q (tag i.castSucc s) =
      (C.glueOutward l L R).pos q (tag i.succ s) :=
  (C.glueOutward_diskConditions l L R hl hr i).preserves_tie s hz

theorem glueOutward_respectsTies : (C.glueOutward l L R).RespectsTies q :=
  fun i s hz => Or.inl (C.glueOutward_preserves_tie l L R hl hr i s hz)

theorem glueOutward_preservesMarks : (C.glueOutward l L R).PreservesMarks q marks :=
  fun i => (C.glueOutward_diskConditions l L R hl hr i).formalChord_eq

end Pointwise

variable (hl : ∀ᶠ t in 𝓝 0, L.OutwardConditions t l.rev (Symmetry.reverse.mapMarks marks))
  (hr : ∀ᶠ t in 𝓝 0, R.OutwardConditions t l marks)
include hl hr

theorem eventually_admissible_glueOutward :
    ∀ᶠ q in 𝓝 0, (C.glueOutward l L R).Admissible q := by
  filter_upwards [(C.glueOutward l L R).eventually_admissible, hl.prod_nhds hr] with q ha h
  exact ha (C.glueOutward_incident l L R h.1 h.2) (C.glueOutward_respectsTies l L R h.1 h.2)

theorem eventually_glueOutward_preservesMarks :
    ∀ᶠ q in 𝓝 0, (C.glueOutward l L R).PreservesMarks q marks :=
  (hl.prod_nhds hr).mono fun _ h => C.glueOutward_preservesMarks l L R h.1 h.2

end Gluing

namespace OutwardVariation

def RealizedBy (V : C.OutwardVariation l) (M : C.Motion ℝ)
    (marks : Finset (Fin (n + 1))) : Prop :=
  ∀ᶠ t in 𝓝 0, M.OutwardConditions t l marks ∧
    ∀ (D : DiskChain n) (e : Pt ≃ᵃⁱ[ℝ] Pt), M.AlignedOutward t l D e →
      V.Realizes D (V.base + t) e.linearIsometryEquiv

theorem RealizedBy.unreflect {V : (C.symmetry .reflect).OutwardVariation l}
    {M : (C.symmetry .reflect).Motion ℝ} (h : V.RealizedBy M marks) (hc : C.HasPureLabels) :
    V.unreflect.RealizedBy (C.motionFromView .reflect M) marks := by
  unfold RealizedBy at h ⊢
  filter_upwards [h] with t ht
  refine ⟨ht.1.unreflect, fun D e ha => ?_⟩
  exact (V.realizes_outwardFrame_reflect_iff D e hc _).mpr (ht.2 _ _ ha.reflect)

theorem RealizedBy.jointlyAdmissible
    {A : (C.symmetry .reverse).OutwardVariation l.rev} {B : C.OutwardVariation l}
    {L : (C.symmetry .reverse).Motion ℝ} {R : C.Motion ℝ}
    (hl : A.RealizedBy L (Symmetry.reverse.mapMarks marks)) (hr : B.RealizedBy R marks)
    (hb : C.Admissible m marks) : JointlyAdmissible m A B := by
  unfold RealizedBy at hl hr
  have hL := hl.mono fun _ h => h.1
  have hR := hr.mono fun _ h => h.1
  apply (C.glueOutward l L R).jointlyAdmissible hb
    (C.eventually_admissible_glueOutward l L R hL hR)
    (C.eventually_glueOutward_preservesMarks l L R hL hR)
  · filter_upwards [hl.prod_nhds hR] with q h ha
    obtain ⟨⟨hl', hreal⟩, hr'⟩ := h
    have he := C.glueOutward_aligned_left l L R hl'.fixed hr'.fixed ha
    simpa only [C.outwardFrame_reverse_linear] using hreal _ _ he
  · filter_upwards [(continuous_snd.tendsto (0 : ℝ × ℝ)).eventually hr] with q h ha
    exact h.2 _ _ (C.glueOutward_aligned_right l L R ha)

end OutwardVariation

namespace Eligible

variable (he : C.Eligible i)

theorem translation_outwardConditions (hb : C.Admissible m marks) (δ : ℝ) :
    he.translation.OutwardConditions δ i.castSucc marks := by
  refine ⟨he.translation_fixed_gate δ le_rfl, fun j _ => ?_⟩
  have hm := he.translation_preservesMarks δ hb j
  by_cases hj : j = i
  · subst j
    exact ⟨(he.translation_translatesMark δ).incident, fun s hz => ((he.isStump s).ne' hz).elim, hm⟩
  · obtain ⟨_, hr⟩ := he.translation_rigidExcept δ j hj
    exact ⟨hr.incident, hr.preserves_tie, hm⟩

theorem outwardMark_realizedBy (hb : C.Admissible m marks) (hc : C.HasPureLabels) :
    he.outwardMark.RealizedBy he.translation marks := by
  unfold OutwardVariation.RealizedBy
  filter_upwards [he.eventually_separated] with δ hp
  exact ⟨he.translation_outwardConditions hb δ, fun _ _ ha =>
    ha.outwardMarkTranslation.realizes he (hc.fractionTurns.outwardTurns _) hp⟩

end Eligible

end DelaunayStretch.DiskChain
