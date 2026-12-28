module

public import DelaunayDirect.LowerGP.StrictCircles
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Baire.Lemmas

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Set Filter Topology EuclideanGeometry

def RationalPoint (p : Point) : Prop := ∀ i, ∃ q : ℚ, (q : ℝ) = p i

theorem dense_rationalPoint : Dense {p : Point | RationalPoint p} := by
  let e := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm
  have hd : DenseRange (Pi.map fun _ : Fin 2 => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  refine Dense.mono ?_ (e.surjective.denseRange.comp hd e.continuous)
  rintro _ ⟨q, rfl⟩ i
  exact ⟨q i, rfl⟩

theorem isOpen_dense_not_collinear {a b : Point} (hab : a ≠ b) :
    IsOpen {p : Point | ¬ Collinear ℝ {a, b, p}} ∧ Dense {p : Point | ¬ Collinear ℝ {a, b, p}} := by
  have he : {p : Point | ¬ Collinear ℝ {a, b, p}} = {p | orient a b p = 0}ᶜ :=
    Set.ext fun _ => not_congr orient_eq_zero_iff_collinear.symm
  rw [he]
  refine ⟨(isClosed_eq (continuous_orient a b) continuous_const).isOpen_compl,
    interior_eq_empty_iff_dense_compl.mp (Set.not_nonempty_iff_eq_empty.mp ?_)⟩
  intro hi
  obtain ⟨p, hp, hn⟩ := exists_mem_interior_orient_ne hi hab
  exact hn (interior_subset hp)

private theorem isOpen_dense_off_circle {a b c : Point} (ho : orient a b c < 0) :
    IsOpen {p : Point | ¬ Cospherical {a, b, c, p}} ∧
    Dense {p : Point | ¬ Cospherical {a, b, c, p}} := by
  let G : Face Site := ⟨⟨a, 0⟩, ⟨b, 0⟩, ⟨c, 0⟩⟩
  have hG : G.Clockwise := ho
  have he : {p : Point | ¬ Cospherical {a, b, c, p}} =
      (Metric.sphere G.circumcenter G.circumcircle.radius)ᶜ :=
    Set.ext fun p => not_congr (hG.cospherical_iff_mem_circumcircle p)
  rw [he]
  exact ⟨Metric.isClosed_sphere.isOpen_compl, interior_eq_empty_iff_dense_compl.mp
    (interior_sphere' _ _)⟩

theorem isOpen_dense_not_cospherical {a b c : Point} (h : ¬ Collinear ℝ {a, b, c}) :
    IsOpen {p : Point | ¬ Cospherical {a, b, c, p}} ∧
    Dense {p : Point | ¬ Cospherical {a, b, c, p}} := by
  rcases lt_or_gt_of_ne (mt orient_eq_zero_iff_collinear.mp h) with hn | hp
  · exact isOpen_dense_off_circle hn
  simp only [Set.insert_comm a b]
  exact isOpen_dense_off_circle ((orient_swap_left a b c).trans_lt (neg_neg_of_pos hp))

private theorem isOpen_dense_forall {α : Sort*} [Finite α] {P : α → Point → Prop}
    (h : ∀ i, IsOpen {p | P i p} ∧ Dense {p | P i p}) :
    IsOpen {p | ∀ i, P i p} ∧ Dense {p | ∀ i, P i p} := by
  rw [ofPred_forall, ← sInter_range]
  have ho := forall_mem_range.mpr fun i => (h i).1
  exact ⟨(finite_range _).isOpen_sInter ho,
    (finite_range _).dense_sInter ho (forall_mem_range.mpr fun i => (h i).2)⟩

def freshPoints (s : Set Point) : Set Point :=
  {p | (∀ a b : s, (a : Point) ≠ b → ¬ Collinear ℝ {↑a, ↑b, p}) ∧
    ∀ a b c : s, ¬ Collinear ℝ ({↑a, ↑b, ↑c} : Set Point) → ¬ Cospherical {↑a, ↑b, ↑c, p}} \ s

theorem isOpen_dense_freshPoints {s : Set Point} (hs : s.Finite) :
    IsOpen (freshPoints s) ∧ Dense (freshPoints s) := by
  have := hs.to_subtype
  let L := {p : Point | ∀ a b : s, (a : Point) ≠ b → ¬ Collinear ℝ {↑a, ↑b, p}}
  let C := {p : Point | ∀ a b c : s,
    ¬ Collinear ℝ ({↑a, ↑b, ↑c} : Set Point) → ¬ Cospherical {↑a, ↑b, ↑c, p}}
  have hl : IsOpen L ∧ Dense L := by
    refine isOpen_dense_forall fun a => isOpen_dense_forall fun b => ?_
    exact isOpen_dense_forall fun hab => isOpen_dense_not_collinear hab
  have hc : IsOpen C ∧ Dense C := by
    refine isOpen_dense_forall fun a => isOpen_dense_forall fun b => isOpen_dense_forall fun c => ?_
    exact isOpen_dense_forall fun habc => isOpen_dense_not_cospherical habc
  exact ⟨(hl.1.inter hc.1).sdiff hs.isClosed, (hl.2.inter_of_isOpen_left hc.2 hl.1).sdiff_finite hs⟩

theorem exists_rational_freshPoint {s U : Set Point} (hs : s.Finite) (ho : IsOpen U)
    (hne : U.Nonempty) : ∃ p ∈ U, RationalPoint p ∧ p ∈ freshPoints s := by
  obtain ⟨hop, hd⟩ := isOpen_dense_freshPoints hs
  obtain ⟨p, hp, hu, hf⟩ := dense_rationalPoint.exists_mem_open (ho.inter hop)
    (hd.inter_open_nonempty U ho hne)
  exact ⟨p, hu, hp, hf⟩

theorem generalPosition_insert {s : Set Point} (hs : s.Finite) (hg : GeneralPosition hs.toFinset)
    {p : Point} (hp : p ∈ freshPoints s) : GeneralPosition (hs.insert p).toFinset := by
  obtain ⟨hl, hcircle⟩ := hp.1
  simp only [Subtype.forall] at hl hcircle
  have h₃ := hg.no_three
  have h₄ := hg.no_four
  simp only [Subtype.forall, ne_eq, Subtype.mk.injEq, Set.Finite.mem_toFinset] at h₃ h₄
  have hq (a : Point) (ha : a ∈ s) (b : Point) (hb : b ∈ s) (c : Point) (hc : c ∈ s)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :=
    hcircle a ha b hb c hc (h₃ a ha b hb c hc hab hac hbc)
  constructor
  · simp only [Subtype.forall, ne_eq, Subtype.mk.injEq, Set.Finite.mem_toFinset, mem_insert_iff]
    intro a ha b hb c hc hab hac hbc
    rcases ha with rfl | ha
    · rw [Set.insert_comm a b, Set.pair_comm a c]
      exact hl b (hb.resolve_left (Ne.symm hab)) c (hc.resolve_left (Ne.symm hac)) hbc
    rcases hb with rfl | hb
    · rw [Set.pair_comm b c]
      exact hl a ha c (hc.resolve_left (Ne.symm hbc)) hac
    rcases hc with rfl | hc
    · exact hl a ha b hb hab
    exact h₃ a ha b hb c hc hab hac hbc
  · simp only [Subtype.forall, ne_eq, Subtype.mk.injEq, Set.Finite.mem_toFinset, mem_insert_iff]
    intro a ha b hb c hc d hd hab hac had hbc hbd hcd
    rcases ha with rfl | ha
    · rw [Set.insert_comm a b, Set.insert_comm a c, Set.pair_comm a d]
      exact hq b (hb.resolve_left (Ne.symm hab)) c (hc.resolve_left (Ne.symm hac)) d
        (hd.resolve_left (Ne.symm had)) hbc hbd hcd
    rcases hb with rfl | hb
    · rw [Set.insert_comm b c, Set.pair_comm b d]
      exact hq a ha c (hc.resolve_left (Ne.symm hbc)) d (hd.resolve_left (Ne.symm hbd)) hac had hcd
    rcases hc with rfl | hc
    · rw [Set.pair_comm c d]
      exact hq a ha b hb d (hd.resolve_left (Ne.symm hcd)) hab had hbd
    rcases hd with rfl | hd
    · exact hq a ha b hb c hc hab hac hbc
    exact h₄ a ha b hb c hc d hd hab hac had hbc hbd hcd

variable {ι : Type*} {U : Set (ι → Point)}

theorem exists_rational_injOn {s : Set ι} (hs : s.Finite) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, InjOn x s ∧ (∀ i ∈ s, RationalPoint (x i)) ∧
      GeneralPosition (hs.image x).toFinset := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, injOn_empty _, by simp, ?_⟩
    constructor <;> simp
  | @insert i s hi hs ih =>
    obtain ⟨x, hx, hinj, hr, hg⟩ := ih
    have hc : Continuous (Function.update x i) := continuous_const.update i continuous_id
    have hn : (Function.update x i ⁻¹' U).Nonempty :=
      ⟨x i, by rwa [mem_preimage, Function.update_eq_self]⟩
    obtain ⟨p, hu, hp, hf⟩ := exists_rational_freshPoint (hs.image x) (ho.preimage hc) hn
    have he : EqOn (Function.update x i p) x s :=
      fun j hj => Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) _ _
    refine ⟨_, hu, (injOn_insert hi).mpr ⟨hinj.congr he.symm, ?_⟩, ?_, ?_⟩
    · rw [Function.update_self, he.image_eq]
      exact hf.2
    · rintro j (rfl | hj)
      · rwa [Function.update_self]
      · rw [he hj]
        exact hr j hj
    · have him : ((hs.insert i).image (Function.update x i p)).toFinset =
          ((hs.image x).insert p).toFinset := by
        rw [Set.Finite.toFinset_inj, image_insert_eq, Function.update_self, he.image_eq]
      rw [him]
      exact generalPosition_insert (hs.image x) hg hf

theorem exists_rational_generalPosition [Finite ι] (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, Function.Injective x ∧ (∀ i, RationalPoint (x i)) ∧
      GeneralPosition (Set.finite_range x).toFinset := by
  obtain ⟨x, hx, hi, hr, hg⟩ := exists_rational_injOn Set.finite_univ ho hne
  refine ⟨x, hx, injOn_univ.mp hi, fun i => hr i (mem_univ _), ?_⟩
  rwa [Set.Finite.toFinset_inj.mpr (image_univ (f := x))] at hg

namespace RhombusSort.Sorted

variable {n : ℕ} {h : ℝ} {S : CoreStrip n} {D : RhombusSort S}
    {w : List ℝ} {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) w)

include H

theorem exists_rational_position {U : Set (D.Vertex → Point)}
    (hU : U ∈ 𝓝 (fun u => (D.site u).point)) :
    ∃ x ∈ U, Function.Injective x ∧ (∀ u, RationalPoint (x u)) ∧
      GeneralPosition (Set.finite_range x).toFinset ∧
      D.StrictCircles x ∧ ∀ i, D.CircleOrder i x := by
  obtain ⟨W, ho, hw, hm, hp⟩ := H.exists_open_motion_strictCircles hU
  obtain ⟨e, he⟩ := hm.exists
  obtain ⟨x, hx, hi, hr, hg⟩ := exists_rational_generalPosition ho ⟨_, he⟩
  exact ⟨x, hw hx, hi, hr, hg, hp x hx⟩

end RhombusSort.Sorted

end DelaunayDirect.LowerGP
