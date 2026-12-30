import DelaunayDirect.GPMotion.MotionGeneralPosition
import DelaunayDirect.GPMotion.OptionalDiagonal

noncomputable section

namespace DelaunayDirect.GPMotion

open Filter
open scoped Topology

section Orientations

variable {ι : Type*} {p q : ι → Pt} {i j k : ι}

def PreservesOrientations (p q : ι → Pt) : Prop :=
  ∀ i j k, orientDet (p i) (p j) (p k) ≠ 0 →
    SignType.sign (orientDet (q i) (q j) (q k)) = SignType.sign (orientDet (p i) (p j) (p k))

theorem eventually_preservesOrientations [Finite ι] (p : ι → Pt) :
    ∀ᶠ q in 𝓝 p, PreservesOrientations p q := by
  simp only [PreservesOrientations, eventually_all]
  intro i j k hn
  have hc : ContinuousAt (fun q : ι → Pt => orientDet (q i) (q j) (q k)) p := by
    unfold orientDet planeCross x y
    fun_prop
  have ht := ((continuousAt_sign_of_ne_zero hn).comp_of_eq hc rfl).tendsto
  rw [nhds_discrete SignType, tendsto_pure] at ht
  exact ht

theorem eventually_preservesOrientations_parabolaMotion {m : ℕ} (e : ι ≃ Fin m) (p w : ι → Pt) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), PreservesOrientations p (parabolaMotion e p w τ) := by
  let _ := Fintype.ofEquiv (Fin m) e.symm
  exact (tendsto_parabolaMotion e p w).eventually (eventually_preservesOrientations p)

theorem PreservesOrientations.not_collinear (h : PreservesOrientations p q)
    (hn : ¬Collinear ℝ ({p i, p j, p k} : Set Pt)) :
    ¬Collinear ℝ ({q i, q j, q k} : Set Pt) := by
  rw [← orientDet_eq_zero_iff_collinear] at hn ⊢
  rw [← sign_eq_zero_iff, h i j k hn, sign_eq_zero_iff]
  exact hn

end Orientations

variable {a b c d : Pt} {L : LiftPlane}

def chordFunctional (a b : Pt) : Pt →ₗ[ℝ] ℝ where
  toFun := planeCross (b - a)
  map_add' := by intros; simp [planeCross, x, y]; ring
  map_smul' := by intros; simp [planeCross, x, y]; ring

theorem orientDet_eq_sub (a b z : Pt) :
    orientDet a b z = chordFunctional a b z - chordFunctional a b a :=
  map_sub (chordFunctional a b) z a

theorem orientDet_swap (a b z : Pt) : orientDet b a z = -orientDet a b z := by
  simp [orientDet, planeCross, x, y]
  ring

theorem orientDet_eq_zero_iff_mem_line (hab : a ≠ b) (z : Pt) :
    orientDet a b z = 0 ↔ z ∈ line[ℝ, a, b] := by
  rw [orientDet_eq_zero_iff_collinear]
  exact ⟨fun h => h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab,
    fun hz => collinear_triple_of_mem_affineSpan_pair (left_mem_affineSpan_pair ℝ a b)
      (right_mem_affineSpan_pair ℝ a b) hz⟩

theorem chordFunctional_eq_iff (hab : a ≠ b) (z : Pt) :
    chordFunctional a b z = chordFunctional a b a ↔ z ∈ line[ℝ, a, b] := by
  rw [← sub_eq_zero, ← orientDet_eq_sub, orientDet_eq_zero_iff_mem_line hab]

theorem sOppSide_iff_orientDet (hab : a ≠ b) :
    (line[ℝ, a, b]).SOppSide c d ↔
      (orientDet a b c < 0 ∧ 0 < orientDet a b d) ∨
      (0 < orientDet a b c ∧ orientDet a b d < 0) := by
  let f := chordFunctional a b
  have hf := chordFunctional_eq_iff hab
  simp only [orientDet_eq_sub, sub_neg, sub_pos]
  constructor
  · intro hop
    obtain ⟨z, hz, hw⟩ := hop.exists_sbtw
    have he := (hf z).mpr hz
    have hc : f c ≠ f a := mt (hf c).mp hop.left_notMem
    have hd : f d ≠ f a := mt (hf d).mp hop.right_notMem
    rcases hc.lt_or_gt with h | h <;> rcases hd.lt_or_gt with k | k
    · exact (he.not_lt ((convex_halfSpace_lt f.isLinear (f a)).mem_of_wbtw hw.wbtw h k)).elim
    · exact .inl ⟨h, k⟩
    · exact .inr ⟨h, k⟩
    · exact (he.not_gt ((convex_halfSpace_gt f.isLinear (f a)).mem_of_wbtw hw.wbtw h k)).elim
  · rintro (⟨hc, hd⟩ | ⟨hc, hd⟩)
    · exact sOppSide_of_lt_of_lt hf hc hd
    · exact (sOppSide_of_lt_of_lt hf hd hc).symm

def StrictlyLeft (V : Set Pt) (a b : Pt) : Prop :=
  ∀ z ∈ V, z ≠ a → z ≠ b → 0 < orientDet a b z

namespace LiftPlane

variable {S : Set Pt}

theorem isSide_iff_orientDet (hL : L ∈ polygonPlanes S)
    (ha : a ∈ L.contacts S) (hb : b ∈ L.contacts S) (hab : a ≠ b) :
    L.IsSide S a b ↔ (∀ z ∈ L.contacts S, orientDet a b z ≤ 0) ∨
      (∀ z ∈ L.contacts S, 0 ≤ orientDet a b z) := by
  rw [isSide_iff_halfPlane hL ha hb hab (chordFunctional_eq_iff hab)]
  simp only [orientDet_eq_sub, sub_nonpos, sub_nonneg]

theorem strictlyLeft_iff (hL : L.Below S) (ha : a ∈ L.contacts S) (hb : b ∈ L.contacts S)
    (hab : a ≠ b) :
    StrictlyLeft (L.contacts S) a b ↔ ∀ z ∈ L.contacts S, 0 ≤ orientDet a b z := by
  constructor
  · intro h z hz
    by_cases hza : z = a
    · rw [hza, orientDet_eq_sub, sub_self]
    by_cases hzb : z = b
    · rw [hzb, (orientDet_eq_zero_iff_mem_line hab b).mpr (right_mem_affineSpan_pair ℝ a b)]
    exact (h z hz hza hzb).le
  · intro h z hz hza hzb
    exact (h z hz).lt_of_ne (Ne.symm (mt (orientDet_eq_zero_iff_collinear _ _ _).mp
      (triple_noncollinear hL ha hb hz hab hza.symm hzb.symm)))

theorem isSide_iff_strictlyLeft (hL : L ∈ polygonPlanes S)
    (ha : a ∈ L.contacts S) (hb : b ∈ L.contacts S) (hab : a ≠ b) :
    L.IsSide S a b ↔ StrictlyLeft (L.contacts S) a b ∨ StrictlyLeft (L.contacts S) b a := by
  rw [isSide_iff_orientDet hL ha hb hab, strictlyLeft_iff hL.1 ha hb hab,
    strictlyLeft_iff hL.1 hb ha hab.symm, or_comm]
  simp only [orientDet_swap a b, neg_nonneg]

end LiftPlane

theorem convexHull_inter_exposed {A V F : Set Pt} (hA : A ⊆ V)
    (hF : IsExposed ℝ (convexHull ℝ V) F) :
    convexHull ℝ A ∩ F = convexHull ℝ (A ∩ F) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_min Set.inter_subset_right (hF.convex (convex_convexHull ℝ _))))
  suffices convexHull ℝ A ⊆ {x ∈ convexHull ℝ V | x ∈ F → x ∈ convexHull ℝ (A ∩ F)} from
    fun _ hx => (this hx.1).2 hx.2
  refine convexHull_min (fun x hx => ⟨subset_convexHull ℝ _ (hA hx),
    fun hf => subset_convexHull ℝ _ ⟨hx, hf⟩⟩) (convex_iff_forall_pos.mpr ?_)
  intro x hx y hy s t hs ht hst
  have hseg : s • x + t • y ∈ openSegment ℝ x y := ⟨s, t, hs, ht, hst, rfl⟩
  refine ⟨convex_convexHull ℝ _ hx.1 hy.1 hs.le ht.le hst, fun hf => ?_⟩
  exact convex_convexHull ℝ _ (hx.2 (hF.isExtreme.left_mem_of_mem_openSegment hx.1 hy.1 hf hseg))
    (hy.2 (hF.isExtreme.right_mem_of_mem_openSegment hx.1 hy.1 hf hseg)) hs.le ht.le hst

theorem StrictlyLeft.isExposed {V : Set Pt} (h : StrictlyLeft V a b)
    (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) :
    IsExposed ℝ (convexHull ℝ V) (segment ℝ a b) := by
  let f := chordFunctional a b
  have hmin (z) (hz : z ∈ V) : f a ≤ f z ∧ (f z = f a ↔ z ∈ ({a, b} : Set Pt)) := by
    by_cases hp : z ∈ ({a, b} : Set Pt)
    · have he := (chordFunctional_eq_iff hab z).mpr (subset_affineSpan ℝ _ hp)
      exact ⟨he.ge, iff_of_true he hp⟩
    have hlt : f a < f z := by
      rw [← sub_pos]
      obtain ⟨hza, hzb⟩ := not_or.mp hp
      exact (orientDet_eq_sub a b z) ▸ h z hz hza hzb
    exact ⟨hlt.le, iff_of_false hlt.ne' hp⟩
  let F := {z ∈ convexHull ℝ V | f z = f a}
  have hf : IsExposed ℝ (convexHull ℝ V) F := by
    have bound : ∀ z ∈ convexHull ℝ V, f a ≤ f z := fun _ hz =>
      convexHull_min (fun z hz => (hmin z hz).1) (convex_halfSpace_ge f.isLinear (f a)) hz
    refine fun _ => ⟨-f.toContinuousLinearMap, Set.ext fun z => and_congr_right fun hz => ?_⟩
    change f z = f a ↔ ∀ y ∈ convexHull ℝ V, -f y ≤ -f z
    simp only [neg_le_neg_iff]
    exact ⟨fun he y hy => he.trans_le (bound y hy),
      fun hm => (hm a (subset_convexHull ℝ _ ha)).antisymm (bound z hz)⟩
  have hpair : V ∩ F = {a, b} := by
    refine Set.Subset.antisymm (fun z hz => (hmin z hz.1).2.mp hz.2.2) fun z hz => ?_
    have hv := Set.pair_subset ha hb hz
    exact ⟨hv, subset_convexHull ℝ _ hv, (hmin z hv).2.mpr hz⟩
  have he := convexHull_inter_exposed (Set.Subset.refl V) hf
  rw [Set.inter_eq_right.mpr hf.subset, hpair, convexHull_pair] at he
  exact he ▸ hf

theorem not_isExposed_segment_of_sOppSide {V : Set Pt} (hc : c ∈ V) (hd : d ∈ V)
    (hop : (line[ℝ, a, b]).SOppSide c d) :
    ¬IsExposed ℝ (convexHull ℝ V) (segment ℝ a b) := by
  intro he
  obtain ⟨f, hf⟩ := he ⟨a, left_mem_segment ℝ a b⟩
  have ha := hf.subset (left_mem_segment ℝ a b)
  have hb := hf.subset (right_mem_segment ℝ a b)
  have hconst : Set.EqOn f.toLinearMap.toAffineMap (AffineMap.const ℝ Pt (f a)) {a, b} := by
    have hba : f b = f a := (ha.2 b hb.1).antisymm (hb.2 a ha.1)
    rintro _ (rfl | rfl)
    · rfl
    · exact hba
  obtain ⟨z, hz, hw⟩ := hop.exists_sbtw
  have hc' := subset_convexHull ℝ V hc
  have hd' := subset_convexHull ℝ V hd
  have heq : f z = f a := AffineMap.eqOn_affineSpan hconst hz
  have hz' := hf.symm.subset ⟨(convex_convexHull ℝ V).mem_of_wbtw hw.wbtw hc' hd',
    fun y hy => (ha.2 y hy).trans_eq heq.symm⟩
  have hcd := mem_openSegment_of_ne_left_right hw.ne_left.symm hw.ne_right.symm hw.wbtw.mem_segment
  have hm := he.isExtreme.left_mem_of_mem_openSegment hc' hd' hz' hcd
  exact hop.left_notMem (mem_segment_iff_wbtw.mp hm).mem_affineSpan

variable {S : Finset Pt} {q : S → Pt} {i j k l : S}

def movedVertices (q : S → Pt) (V : Set Pt) : Set Pt :=
  q '' {i : S | i.val ∈ V}

theorem mem_movedVertices (q : S → Pt) {V : Set Pt} (hi : i.val ∈ V) :
    q i ∈ movedVertices q V := ⟨i, hi, rfl⟩

namespace PreservesOrientations

variable (h : PreservesOrientations (Subtype.val : S → Pt) q)

include h

theorem injective_of_polygon (hL : L ∈ polygonPlanes S) : Function.Injective q := by
  intro i j he
  by_contra hij
  have hall (z : Pt) (hz : z ∈ L.contacts S) : z ∈ line[ℝ, i.val, j.val] := by
    rw [← orientDet_eq_zero_iff_mem_line (Subtype.val_injective.ne hij),
      orientDet_eq_zero_iff_collinear]
    by_contra hn
    exact ne₁₂_of_not_collinear (h.not_collinear (i := i) (j := j) (k := ⟨z, hz.1⟩) hn) he
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hL.2
  exact LiftPlane.triple_noncollinear hL.1 ha hb hc hab hac hbc
    (collinear_triple_of_mem_affineSpan_pair (hall _ ha) (hall _ hb) (hall _ hc))

theorem not_collinear_of_contacts (hL : L.Below S)
    (hi : i.val ∈ L.contacts S) (hj : j.val ∈ L.contacts S) (hk : k.val ∈ L.contacts S)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬Collinear ℝ ({q i, q j, q k} : Set Pt) :=
  h.not_collinear (LiftPlane.triple_noncollinear hL hi hj hk (Subtype.val_injective.ne hij)
    (Subtype.val_injective.ne hik) (Subtype.val_injective.ne hjk))

theorem sign_of_contacts (hL : L.Below S)
    (hi : i.val ∈ L.contacts S) (hj : j.val ∈ L.contacts S) (hk : k.val ∈ L.contacts S) :
    SignType.sign (orientDet (q i) (q j) (q k)) = SignType.sign (orientDet i j k) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [orientDet, planeCross, x, y]
  rcases eq_or_ne i k with rfl | hik
  · simp [orientDet, planeCross, x, y]
  rcases eq_or_ne j k with rfl | hjk
  · simp [orientDet, planeCross, x, y, mul_comm]
  exact h i j k (mt (orientDet_eq_zero_iff_collinear _ _ _).mp
    (LiftPlane.triple_noncollinear hL hi hj hk (Subtype.val_injective.ne hij)
      (Subtype.val_injective.ne hik) (Subtype.val_injective.ne hjk)))

theorem strictlyLeft_iff (hL : L ∈ polygonPlanes S)
    (hi : i.val ∈ L.contacts S) (hj : j.val ∈ L.contacts S) :
    StrictlyLeft (movedVertices q (L.contacts S)) (q i) (q j) ↔
      StrictlyLeft (L.contacts S) i j := by
  constructor
  · intro hm z hz hzi hzj
    let k : S := ⟨z, hz.1⟩
    have hq := h.injective_of_polygon hL
    have hp := hm (q k) (mem_movedVertices q hz) (hq.ne (ne_of_apply_ne Subtype.val hzi))
      (hq.ne (ne_of_apply_ne Subtype.val hzj))
    rw [← sign_eq_one_iff, h.sign_of_contacts hL.1 hi hj hz, sign_eq_one_iff] at hp
    exact hp
  · rintro ho _ ⟨k, hk, rfl⟩ hki hkj
    rw [← sign_eq_one_iff, h.sign_of_contacts hL.1 hi hj hk, sign_eq_one_iff]
    exact ho _ hk (Subtype.val_injective.ne (ne_of_apply_ne q hki))
      (Subtype.val_injective.ne (ne_of_apply_ne q hkj))

theorem isSide_iff (hL : L ∈ polygonPlanes S)
    (hi : i.val ∈ L.contacts S) (hj : j.val ∈ L.contacts S) (hij : i ≠ j) :
    L.IsSide S i j ↔ StrictlyLeft (movedVertices q (L.contacts S)) (q i) (q j) ∨
      StrictlyLeft (movedVertices q (L.contacts S)) (q j) (q i) := by
  rw [h.strictlyLeft_iff hL hi hj, h.strictlyLeft_iff hL hj hi]
  exact LiftPlane.isSide_iff_strictlyLeft hL hi hj (Subtype.val_injective.ne hij)

theorem sOppSide_iff (hL : L ∈ polygonPlanes S)
    (hi : i.val ∈ L.contacts S) (hj : j.val ∈ L.contacts S) (hij : i ≠ j)
    (hk : k.val ∈ L.contacts S) (hl : l.val ∈ L.contacts S) :
    (line[ℝ, q i, q j]).SOppSide (q k) (q l) ↔
      (line[ℝ, i.val, j.val]).SOppSide k.val l.val := by
  rw [sOppSide_iff_orientDet ((h.injective_of_polygon hL).ne hij),
    sOppSide_iff_orientDet (Subtype.val_injective.ne hij)]
  simp only [← sign_eq_neg_one_iff, ← sign_eq_one_iff, h.sign_of_contacts hL.1 hi hj hk,
    h.sign_of_contacts hL.1 hi hj hl]

theorem isDiagonal_iff (hL : L ∈ polygonPlanes S)
    (hi : i.val ∈ L.contacts S) (hj : j.val ∈ L.contacts S) (hij : i ≠ j) :
    L.IsDiagonal S i j ↔ ∃ c ∈ movedVertices q (L.contacts S),
      ∃ d ∈ movedVertices q (L.contacts S), (line[ℝ, q i, q j]).SOppSide c d := by
  constructor
  · intro hd
    obtain ⟨c, hc, d, hd', hop⟩ := hd.separates
    let k : S := ⟨c, hc.1⟩
    let l : S := ⟨d, hd'.1⟩
    exact ⟨q k, mem_movedVertices q hc, q l, mem_movedVertices q hd',
      (h.sOppSide_iff hL hi hj hij (k := k) (l := l) hc hd').mpr hop⟩
  · rintro ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, hop⟩
    exact ⟨hL, Subtype.val_injective.ne hij, hi, hj, k, hk, l, hl,
      (h.sOppSide_iff hL hi hj hij hk hl).mp hop⟩

theorem isSide_iff_isExposed (hL : L ∈ polygonPlanes S)
    (hi : i.val ∈ L.contacts S) (hj : j.val ∈ L.contacts S) (hij : i ≠ j) :
    L.IsSide S i j ↔ IsExposed ℝ (convexHull ℝ (movedVertices q (L.contacts S)))
      (segment ℝ (q i) (q j)) := by
  have hne := (h.injective_of_polygon hL).ne hij
  constructor
  · intro hs
    rcases (h.isSide_iff hL hi hj hij).mp hs with hleft | hright
    · exact hleft.isExposed (mem_movedVertices q hi) (mem_movedVertices q hj) hne
    · rw [segment_symm]
      exact hright.isExposed (mem_movedVertices q hj) (mem_movedVertices q hi) hne.symm
  · intro he
    by_contra hs
    have hd := (LiftPlane.isDiagonal_iff_not_isSide hL hi hj (Subtype.val_injective.ne hij)).mpr hs
    obtain ⟨_, hc, _, hd', hop⟩ := (h.isDiagonal_iff hL hi hj hij).mp hd
    exact not_isExposed_segment_of_sOppSide hc hd' hop he

end PreservesOrientations

theorem eventually_polygonOrientations_parabolaMotion {m : ℕ} (e : S ≃ Fin m) (w : S → Pt) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ L ∈ polygonPlanes S, ∀ i j k : S,
      i.val ∈ L.contacts S → j.val ∈ L.contacts S → k.val ∈ L.contacts S →
      i ≠ j → i ≠ k → j ≠ k →
      let q := parabolaMotion e Subtype.val w τ
      ¬Collinear ℝ ({q i, q j, q k} : Set Pt) ∧
        SignType.sign (orientDet (q i) (q j) (q k)) = SignType.sign (orientDet i j k) := by
  filter_upwards [eventually_preservesOrientations_parabolaMotion e Subtype.val w] with τ h
  intro L hL i j k hi hj hk hij hik hjk
  exact ⟨h.not_collinear_of_contacts hL.1 hi hj hk hij hik hjk, h.sign_of_contacts hL.1 hi hj hk⟩

end DelaunayDirect.GPMotion
