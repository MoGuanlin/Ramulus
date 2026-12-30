import DelaunayDirect.GPMotion.OptionalRank
import DelaunayDirect.GPMotion.TriangleRetention
import DelaunayDirect.RetentionBridge

namespace DelaunayDirect.GPBridge

open Filter GPMotion DelaunayCompletion
open scoped Topology

theorem triangulate (S X : Finset Pt) (e : S ≃ X) (h3 : 3 ≤ X.card)
    (hg : GeneralPosition X) :
    ∃ DX : DelaunayTriangulation X, ∀ i j k : S,
      EmptyTriple (fun l => (e l).val) i j k → DX.graph.Adj (e i) (e j) := by
  classical
  let DX := (uniqueDelaunayTriangulation hg h3).default
  refine ⟨DX, ?_⟩
  rintro i j k ⟨hij, hik, hjk, O, hi, hj, hk, hempty⟩
  have hinj : Function.Injective (fun l => (e l).val) :=
    Subtype.val_injective.comp e.injective
  let T : Triangle := ⟨{(e i).val, (e j).val, (e k).val},
    Finset.card_eq_three.mpr ⟨_, _, _, hinj.ne hij, hinj.ne hik, hinj.ne hjk, rfl⟩,
    O, by
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
      exact Set.insert_subset hi (Set.pair_subset hj hk)⟩
  have hT : T ∈ DX.triangles := by
    refine (mem_triangles_iff_of_generalPosition hg DX).mpr ⟨?_, ?_⟩
    · exact Finset.insert_subset (e i).property (Finset.insert_subset (e j).property
        (Finset.singleton_subset_iff.mpr (e k).property))
    · intro p hp
      obtain ⟨l, hl⟩ := e.surjective ⟨p, hp⟩
      simpa only [hl] using hempty l
  exact ⟨e.injective.ne hij, T, hT, by simp [T], by simp [T]⟩

theorem motion_eq_parabolaMotion {ι : Type*} {m : ℕ} (e : ι ≃ Fin m)
    (p w : ι → Pt) (τ : ℝ) :
    motion p w (e.toEmbedding.trans Fin.valEmbedding) τ = parabolaMotion e p w τ := by
  funext i
  rw [parabolaMotion_apply, parabolaSites, siteLabel, Nat.cast_add, Nat.cast_one]
  rfl

theorem strictTests_of_nonzeroDeterminants {ι : Type*} {p : ι → Pt}
    (h : NonzeroDeterminants p) : StrictTests p := by
  have area {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      orient (p i) (p j) (p k) ≠ 0 :=
    mt (orientDet_eq_zero_iff_collinear _ _ _).mp (h.not_collinear hij hik hjk)
  refine ⟨fun _ _ _ => area, ?_⟩
  intro i j k l hij hik hil hjk hjl hkl
  obtain ⟨O, hi, hj, hk⟩ := exists_circumdisk (area hij hik hjk)
  rw [liftDet_eq_neg_power hi hj hk]
  refine mul_ne_zero (neg_ne_zero.mpr (area hij hik hjk)) ?_
  exact fun hz => h.not_cocircular O hij hik hil hjk hjl hkl
    ⟨hi, hj, hk, (O.power_eq_zero_iff _).mp hz⟩

theorem emptyTriple_of_retained {S : Finset Pt} {D : DelaunayTriangulation S}
    {q : S → Pt} {E : DelaunayTriangulation (siteImage q)} (hr : RetainsTriangles D E)
    {T : Triangle} (hT : T ∈ D.triangles) {a b c : S}
    (hv : T.vertices = {a.val, b.val, c.val}) : EmptyTriple q a b c := by
  obtain ⟨X, hX, hx⟩ := hr T hT
  rw [hv, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
    movedVertices_triple] at hx
  have hn := X.noncollinear
  have hc := X.on_circle
  rw [hx] at hn hc
  exact ⟨ne_of_apply_ne q (ne₁₂_of_not_collinear hn),
    ne_of_apply_ne q (ne₁₃_of_not_collinear hn), ne_of_apply_ne q (ne₂₃_of_not_collinear hn),
    X.circumdisk, hc (by simp), hc (by simp), hc (by simp),
    fun i => E.empty_disk X hX _ (mem_siteImage q i)⟩

theorem strictMotion (S : Finset Pt) (D : DelaunayTriangulation S) :
    ∃ (w : S → Pt) (index : S ↪ ℕ),
      (∀ᶠ τ in 𝓝[>] (0 : ℝ), StrictTests (motion Subtype.val w index τ)) ∧
      (∀ T ∈ D.triangles, ∀ a b c : S, T.vertices = {a.val, b.val, c.val} →
        ∀ᶠ τ in 𝓝[>] (0 : ℝ), EmptyTriple (motion Subtype.val w index τ) a b c) := by
  obtain ⟨w, hw⟩ := exists_strictAngleDirection D
  let e := S.equivFin
  refine ⟨w, e.toEmbedding.trans Fin.valEmbedding, ?_, ?_⟩
  · filter_upwards [eventually_nonzeroDeterminants_parabolaMotion e Subtype.val w] with τ h
    rw [motion_eq_parabolaMotion]
    exact strictTests_of_nonzeroDeterminants h
  · intro T hT a b c hv
    filter_upwards [hw.eventually_triangleRetention_parabolaMotion e] with τ h
    obtain ⟨E, hr⟩ := h.2.2.exists
    rw [motion_eq_parabolaMotion]
    exact emptyTriple_of_retained hr hT hv

theorem gpContract : Interfaces.GPContract :=
  RetentionBridge.gpContract_of_motion triangulate strictMotion

theorem exists_rational_gp_witness {U : ℝ} (hw : DelaunayWitnesses U)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (X : Finset Pt) (DX : DelaunayTriangulation X) (x y : X),
      GeneralPosition X ∧ RationalSites X ∧ x ≠ y ∧ U - ε < d_D DX x y / dist x y :=
  RetentionBridge.exists_rational_gp_witness_of_motion triangulate strictMotion hw ε hε

end DelaunayDirect.GPBridge
