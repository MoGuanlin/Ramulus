import DelaunayChains.LabelExtension.PieceJoins

noncomputable section

namespace DelaunayChains.LabelExtension

open Real Set

structure PieceLabel (S : Set Pt) where
  val : Pt → ℝ
  compact : IsCompact S
  continuousOn : ContinuousOn val S

namespace PieceLabel

section Param

variable {α : Type*} [TopologicalSpace α] [T2Space α] {I : Set α} {p : α → Pt}

theorem continuousOn_image {F : Pt → ℝ} (hF : ContinuousOn (F ∘ p) I)
    (hI : IsCompact I) (hp : ContinuousOn p I) : ContinuousOn F (p '' I) := by
  refine continuousOn_iff_isClosed.mpr fun t ht => ?_
  refine ⟨F ⁻¹' t ∩ p '' I, ?_, (inter_eq_left.mpr inter_subset_right).symm⟩
  rw [inter_comm, ← image_inter_preimage, ← preimage_comp]
  have hc := hI.of_isClosed_subset (hF.preimage_isClosed_of_isClosed hI.isClosed ht)
    inter_subset_left
  exact (hc.image_of_continuousOn (hp.mono inter_subset_left)).isClosed

variable [Nonempty α] {f : α → ℝ} (hI : IsCompact I) (hp : ContinuousOn p I)
  (hi : InjOn p I) (hf : ContinuousOn f I)

def ofParam : PieceLabel (p '' I) where
  val := f ∘ Function.invFunOn p I
  compact := hI.image_of_continuousOn hp
  continuousOn := continuousOn_image (hf.congr fun _ ht =>
    congrArg f (hi.leftInvOn_invFunOn ht)) hI hp

theorem ofParam_apply {t : α} (ht : t ∈ I) : (ofParam hI hp hi hf).val (p t) = f t :=
  congrArg f (hi.leftInvOn_invFunOn ht)

end Param

section Glue

open Classical

variable {S T U : Set Pt} (F : PieceLabel S) (G : PieceLabel T)
  (h : EqOn F.val G.val (S ∩ T)) (hu : U = S ∪ T)

include h in
private theorem piecewise_right : EqOn (S.piecewise F.val G.val) G.val T :=
  (eqOn_piecewise S).mpr ⟨by rw [inter_comm]; exact h, eqOn_refl ..⟩

def glue : PieceLabel U where
  val := S.piecewise F.val G.val
  compact := hu.symm ▸ F.compact.union G.compact
  continuousOn := by
    rw [hu]
    exact (F.continuousOn.congr (piecewise_eqOn ..)).union_of_isClosed
      (G.continuousOn.congr (piecewise_right F G h)) F.compact.isClosed G.compact.isClosed

theorem glue_left : EqOn (F.glue G h hu).val F.val S := piecewise_eqOn ..

theorem glue_right : EqOn (F.glue G h hu).val G.val T := piecewise_right F G h

end Glue

variable {S : Set Pt} (F : PieceLabel S) {a : Pt} (ha : a ∉ S)

def withApex : PieceLabel (insert a S) :=
  let G : PieceLabel {a} := ⟨fun _ => 0, isCompact_singleton, continuousOn_const⟩
  G.glue F (by rintro _ ⟨rfl, hx⟩; exact (ha hx).elim) singleton_union.symm

theorem withApex_apex : (F.withApex ha).val a = 0 := by
  unfold withApex
  apply glue_left
  exact mem_singleton a

theorem withApex_eq : EqOn (F.withApex ha).val F.val S := by
  unfold withApex
  apply glue_right

end PieceLabel

namespace PositiveRun

variable (R : PositiveRun)

theorem continuousOn_site (i : RunSite) : ContinuousOn (R.site i) (Icc R.a R.g) :=
  fun t ht => (R.site_deriv i t ht).continuousWithinAt

theorem sites_eq_union :
    R.sites = R.site .short '' Icc R.a R.g ∪ R.site .long '' Icc R.a R.g := by
  ext X
  rw [sites, mem_iUnion]
  constructor
  · rintro ⟨(_ | _), hx⟩
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact ⟨.short, hx⟩
    · exact ⟨.long, hx⟩

structure ShortLabel (initial : ℝ) where
  value : ℝ → ℝ
  start : value R.a = initial
  deriv : ∀ t ∈ Icc R.a R.g, HasDerivWithinAt value
    ((R.disk t).radius * (1 / cos (arcsin (R.t t)) - 1)) (Icc R.a R.g) t

namespace ShortLabel

variable {R} {b t : ℝ} (F : R.ShortLabel b)

def along : RunSite → ℝ → ℝ
  | .short => F.value
  | .long => fun s => F.value s - 2 * ((R.disk s).radius * R.t s)

theorem along_sub (ht : t ∈ Icc R.a R.g) :
    F.along .short t - F.along .long t = dist (R.site .short t) (R.site .long t) := by
  rw [along, along, sub_sub_cancel, R.site_dist ht]

theorem continuousOn_along (i : RunSite) : ContinuousOn (F.along i) (Icc R.a R.g) := by
  have hA : ContinuousOn F.value (Icc R.a R.g) := fun s hs => (F.deriv s hs).continuousWithinAt
  cases i with
  | short => exact hA
  | long =>
    refine (hA.sub ((R.continuousOn_site .short).sub (R.continuousOn_site .long)).norm).congr ?_
    intro s hs
    simp only [along, Pi.sub_apply, ← dist_eq_norm, R.site_dist hs]

def curve (i : RunSite) : PieceLabel (R.site i '' Icc R.a R.g) :=
  PieceLabel.ofParam isCompact_Icc (R.continuousOn_site i) (R.site_injOn i)
    (F.continuousOn_along i)

theorem curve_site (i : RunSite) (ht : t ∈ Icc R.a R.g) :
    (F.curve i).val (R.site i t) = F.along i t :=
  PieceLabel.ofParam_apply _ _ _ _ ht

def onSites : PieceLabel R.sites :=
  (F.curve .short).glue (F.curve .long) (by
    rintro _ ⟨⟨s, hs, he⟩, t, ht, rfl⟩
    cases ((R.site_eq_site_iff hs ht).mp he).1) R.sites_eq_union

theorem onSites_site (i : RunSite) (ht : t ∈ Icc R.a R.g) :
    F.onSites.val (R.site i t) = F.along i t := by
  refine Eq.trans ?_ (F.curve_site i ht)
  unfold onSites
  cases i
  · apply PieceLabel.glue_left
    exact mem_image_of_mem _ ht
  · apply PieceLabel.glue_right
    exact mem_image_of_mem _ ht

end ShortLabel
end PositiveRun
end DelaunayChains.LabelExtension
