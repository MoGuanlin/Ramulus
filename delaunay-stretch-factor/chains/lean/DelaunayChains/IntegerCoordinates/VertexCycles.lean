import DelaunayChains.IntegerCoordinates.FaceCycles
import DelaunayChains.IntegerCoordinates.IncidentFans

noncomputable section
namespace DelaunayChains.IntegerCoordinates
open Equiv Finset
open scoped Classical

variable {X : Finset Pt} {DX : DelaunayTriangulation X}
  {a b c : Option X} {f g : Triangle ⊕ Sym2 X} {u v w : X}

theorem OrientedFace.sameCycle_rotation (h : OrientedFace DX f a b c) :
    (exteriorRotation DX).SameCycle h.dart.symm h.cyclic.dart := by
  rw [← h.rotation_eq]
  exact (Perm.SameCycle.refl _ _).apply_right

private def faceInCycle (d : (exteriorGraph DX).Dart) (f : Triangle ⊕ Sym2 X) : Prop :=
  ∀ b ∈ exteriorFaceVertices f, ∀ h : (exteriorGraph DX).Adj d.fst b,
    (exteriorRotation DX).SameCycle d ⟨(d.fst, b), h⟩

private theorem faceInCycle_of_mem {d : (exteriorGraph DX).Dart}
    (hf : f ∈ exteriorEdgeFaces DX d.fst d.snd) : faceInCycle d f := by
  intro b hb h
  by_cases he : b = d.snd
  · subst b
    exact .rfl
  rcases orientedFace_or_reverse DX d.fst_ne_snd hf ⟨hb, h.ne.symm, he⟩ with ho | ho
  · exact ho.cyclic.cyclic.sameCycle_rotation.symm
  exact ho.sameCycle_rotation

private theorem faceInCycle_next {d : (exteriorGraph DX).Dart} (hf : faceInCycle d f)
    (hg : g ∈ exteriorFaces DX) (ha : d.fst ∈ exteriorFaceVertices g)
    (hne : d.fst ≠ b) (hb : b ∈ exteriorFaceVertices f) (hb' : b ∈ exteriorFaceVertices g) :
    faceInCycle d g := by
  have h := exteriorGraph_adj_of_mem_face DX hg ha hb' hne
  have hnext : faceInCycle (DX := DX) ⟨(d.fst, b), h⟩ g :=
    faceInCycle_of_mem (mem_filter.mpr ⟨hg, ha, hb'⟩)
  exact fun c hc hc' => (hf b hb h).trans (hnext c hc hc')

variable (DX)

theorem sameCycle_rotation_bounded (huv : DX.graph.Adj u v) (huw : DX.graph.Adj u w) :
    (exteriorRotation DX).SameCycle ⟨(some u, some v), huv⟩ ⟨(some u, some w), huw⟩ := by
  let d : (exteriorGraph DX).Dart := ⟨(some u, some v), huv⟩
  obtain ⟨T, ht, hut, hvt⟩ := huv.2
  obtain ⟨U, hu, huu, hwu⟩ := huw.2
  have hT : faceInCycle d (.inl T) := faceInCycle_of_mem (mem_filter.mpr
    ⟨(inl_mem_exteriorFaces DX).mpr ht, some_mem_exteriorFaceVertices_inl.mpr hut,
      some_mem_exteriorFaceVertices_inl.mpr hvt⟩)
  have hU : faceInCycle d (.inl U) := by
    refine incidentFaces_induction DX (u := u) (P := fun A => faceInCycle d (.inl A))
      ((mem_incidentFaces DX).mpr ⟨ht, hut⟩) ((mem_incidentFaces DX).mpr ⟨hu, huu⟩) hT ?_
    intro A _ B hb x hux hxa hxb hA
    obtain ⟨hb, hub⟩ := (mem_incidentFaces DX).mp hb
    exact faceInCycle_next hA ((inl_mem_exteriorFaces DX).mpr hb)
      (some_mem_exteriorFaceVertices_inl.mpr hub) (mt Option.some.inj hux)
      (some_mem_exteriorFaceVertices_inl.mpr hxa) (some_mem_exteriorFaceVertices_inl.mpr hxb)
  exact hU (some w) (some_mem_exteriorFaceVertices_inl.mpr hwu) huw

theorem CCWStep.ends_mem_hullSites (h : CCWStep u v) :
    u.val ∈ hullSites X ∧ v.val ∈ hullSites X :=
  ⟨hullSite_of_mem_boundaryEdge (mem_boundaryEdges.mpr h.1) (Sym2.mem_mk_left ..),
    hullSite_of_mem_boundaryEdge (mem_boundaryEdges.mpr h.1) (Sym2.mem_mk_right ..)⟩

theorem rotation_boundary (huv : CCWStep u v) (hwu : CCWStep w u) :
    exteriorRotation DX ⟨(some u, some v), boundaryGraph_le DX huv.1⟩ =
      ⟨(some u, none), huv.ends_mem_hullSites.1⟩ ∧
    exteriorRotation DX ⟨(some u, none), huv.ends_mem_hullSites.1⟩ =
      ⟨(some u, some w), boundaryGraph_le DX hwu.1.symm⟩ := by
  have h := (orientedFace_apex_iff DX (f := .inr s(v, u))).mpr ⟨rfl, huv⟩
  have k := (orientedFace_apex_iff DX (f := .inr s(u, w))).mpr ⟨rfl, hwu⟩
  exact ⟨h.rotation_eq, k.cyclic.cyclic.rotation_eq⟩

private theorem rotation_to_site (h : (exteriorGraph DX).Adj (some u) b) :
    ∃ v : X, ∃ hv : DX.graph.Adj u v,
      (exteriorRotation DX).SameCycle ⟨(some u, b), h⟩ ⟨(some u, some v), hv⟩ := by
  cases b with
  | some v => exact ⟨v, h, .rfl⟩
  | none =>
    obtain ⟨hs, hp⟩ := existsUnique_ccwSteps DX (u := u) h
    obtain ⟨v, hv⟩ := hs.exists
    obtain ⟨w, hw⟩ := hp.exists
    refine ⟨w, boundaryGraph_le DX hw.1.symm, ?_⟩
    rw [← (rotation_boundary DX hv hw).2]
    exact (Perm.SameCycle.refl _ _).apply_right

theorem sameCycle_rotation_site (hb : (exteriorGraph DX).Adj (some u) b)
    (hc : (exteriorGraph DX).Adj (some u) c) :
    (exteriorRotation DX).SameCycle ⟨(some u, b), hb⟩ ⟨(some u, c), hc⟩ := by
  obtain ⟨v, hv, hv'⟩ := rotation_to_site DX hb
  obtain ⟨w, hw, hw'⟩ := rotation_to_site DX hc
  exact hv'.trans ((sameCycle_rotation_bounded DX hv hw).trans hw'.symm)

theorem rotation_apex (huv : CCWStep u v) :
    exteriorRotation DX ⟨(none, some u), huv.ends_mem_hullSites.1⟩ =
      ⟨(none, some v), huv.ends_mem_hullSites.2⟩ :=
  ((orientedFace_apex_iff DX (f := .inr s(v, u))).mpr ⟨rfl, huv⟩).cyclic.rotation_eq

theorem sameCycle_rotation_apex (hu : u.val ∈ hullSites X) (hv : v.val ∈ hullSites X) :
    (exteriorRotation DX).SameCycle ⟨(none, some u), hu⟩ ⟨(none, some v), hv⟩ := by
  let d : (exteriorGraph DX).Dart := ⟨(none, some u), hu⟩
  obtain ⟨x, hx⟩ := (existsUnique_ccwSteps DX hu).1.exists
  obtain ⟨y, hy⟩ := (existsUnique_ccwSteps DX hv).1.exists
  have he := mem_boundaryEdges.mpr hx.1
  have he' := mem_boundaryEdges.mpr hy.1
  have hT : faceInCycle d (.inr s(u, x)) := faceInCycle_of_mem (mem_filter.mpr
    ⟨(inr_mem_exteriorFaces DX).mpr he, none_mem_exteriorFaceVertices_inr,
      some_mem_exteriorFaceVertices_inr.mpr (Sym2.mem_mk_left ..)⟩)
  have hU : faceInCycle d (.inr s(v, y)) := by
    refine boundaryEdges_induction DX he he' (P := fun e => faceInCycle d (.inr e)) hT ?_
    intro A _ B hb z hza hzb hA
    exact faceInCycle_next hA ((inr_mem_exteriorFaces DX).mpr hb)
      none_mem_exteriorFaceVertices_inr (show none ≠ some z by simp)
      (some_mem_exteriorFaceVertices_inr.mpr hza) (some_mem_exteriorFaceVertices_inr.mpr hzb)
  exact hU (some v) (some_mem_exteriorFaceVertices_inr.mpr (Sym2.mem_mk_left ..)) hv

theorem sameCycle_rotation_iff (d e : (exteriorGraph DX).Dart) :
    (exteriorRotation DX).SameCycle d e ↔ d.fst = e.fst := by
  refine ⟨fst_eq_of_sameCycle_rotation DX, ?_⟩
  obtain ⟨⟨a, b⟩, hb⟩ := d
  obtain ⟨⟨a', c⟩, hc⟩ := e
  change a = a' → _
  rintro rfl
  cases a with
  | some u => exact sameCycle_rotation_site DX hb hc
  | none =>
    rcases b with _ | u
    · exact (hb.ne rfl).elim
    rcases c with _ | v
    · exact (hc.ne rfl).elim
    exact sameCycle_rotation_apex DX (u := u) (v := v) hb hc

theorem exteriorDart_fst_surjective :
    Function.Surjective (fun d : (exteriorGraph DX).Dart => d.fst) := by
  obtain ⟨u, _⟩ := exists_hullSite DX
  have : Nonempty X := ⟨u⟩
  intro a
  have ha : a ∈ (exteriorGraph DX).support := by
    rw [(exteriorGraph_connected DX).preconnected.support_eq_univ]
    exact Set.mem_univ _
  obtain ⟨b, hb⟩ := (SimpleGraph.mem_support _).mp ha
  exact ⟨⟨(a, b), hb⟩, rfl⟩

def rotationCycleEquiv : Quotient (Perm.SameCycle.setoid (exteriorRotation DX)) ≃ Option X :=
  cycleEquivOfSurjective _ _ (exteriorDart_fst_surjective DX) (sameCycle_rotation_iff DX)

@[simp] theorem rotationCycleEquiv_mk (d : (exteriorGraph DX).Dart) :
    rotationCycleEquiv DX (Quotient.mk _ d) = d.fst := rfl

theorem cycleCount_exteriorRotation : cycleCount (exteriorRotation DX) = X.card + 1 := by
  rw [cycleCount, Nat.card_congr (rotationCycleEquiv DX), Nat.card_eq_fintype_card,
    card_exteriorVertices]

theorem exterior_euler_perms :
    2 * (cycleCount (exteriorRotation DX) +
      cycleCount (exteriorRotation DX * dartReversal (exteriorGraph DX))) =
      Nat.card (exteriorGraph DX).Dart + 4 := by
  rw [cycleCount_exteriorRotation, ← card_exteriorVertices, ← Nat.card_eq_fintype_card]
  exact exterior_euler_darts DX

end DelaunayChains.IntegerCoordinates
