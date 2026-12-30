module

public import DelaunayDirect.GPMotion.BudgetBounds

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion

open Filter
open scoped Topology

def complexCoord : Pt ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

variable {a b : Pt}

theorem complexCoord_sub_ne_zero (hab : a ≠ b) : complexCoord (b - a) ≠ 0 := by
  rw [map_sub]
  exact sub_ne_zero.mpr (complexCoord.injective.ne hab.symm)

def terminalSimilarity (hab : a ≠ b) : Pt ≃ᵃ[ℝ] Pt :=
  let u := Units.mk0 (complexCoord (b - a)) (complexCoord_sub_ne_zero hab)
  let L := complexCoord.toLinearEquiv.trans
    ((Units.mulRightLinearEquiv ℝ u⁻¹).trans complexCoord.symm.toLinearEquiv)
  (AffineEquiv.vaddConst ℝ a).symm.trans L.toAffineEquiv

theorem terminalSimilarity_apply (hab : a ≠ b) (z : Pt) :
    terminalSimilarity hab z = complexCoord.symm (complexCoord (z - a) / complexCoord (b - a)) := by
  rw [div_eq_mul_inv]
  rfl

@[simp] theorem terminalSimilarity_left (hab : a ≠ b) : terminalSimilarity hab a = 0 := by
  rw [terminalSimilarity_apply, sub_self, map_zero, zero_div, map_zero]

@[simp] theorem terminalSimilarity_right (hab : a ≠ b) :
    terminalSimilarity hab b = !₂[1, 0] := by
  rw [terminalSimilarity_apply, div_self (complexCoord_sub_ne_zero hab)]
  rfl

theorem terminalSimilarity_dist (hab : a ≠ b) (z w : Pt) :
    dist (terminalSimilarity hab z) (terminalSimilarity hab w) = dist z w / dist a b := by
  rw [terminalSimilarity_apply, terminalSimilarity_apply, LinearIsometryEquiv.dist_map,
    dist_eq_norm, ← sub_div, norm_div, ← map_sub, sub_sub_sub_cancel_right,
    complexCoord.norm_map, complexCoord.norm_map, ← dist_eq_norm, ← dist_eq_norm, dist_comm b a]

variable {ι : Type*} {p : ι → Pt} {i j : ι}

theorem not_collinear_range_comp (e : Pt ≃ᵃ[ℝ] Pt) (hp : ¬Collinear ℝ (Set.range p)) :
    ¬Collinear ℝ (Set.range (e ∘ p)) := by
  intro h
  obtain ⟨c, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  apply hp
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨e.symm c, e.symm.linear v, ?_⟩
  rintro _ ⟨k, rfl⟩
  obtain ⟨r, hr⟩ := hv _ (Set.mem_range_self k)
  exact ⟨r, by rw [← map_smul, ← AffineEquiv.map_vadd, ← hr, Function.comp_apply,
    e.symm_apply_apply]⟩

theorem exactTie_iff {c : Pt} : ExactTie p i j c ↔ i ≠ j ∧ dist (p i) c = dist (p j) c ∧
    ∀ k, k ≠ i → k ≠ j → dist (p i) c < dist (p k) c :=
  ⟨fun h => ⟨h.ne, h.eq, h.gap⟩, fun ⟨hne, he, hg⟩ => ⟨hne, he, hg⟩⟩

theorem exactTie_terminalSimilarity_iff (hab : a ≠ b) {c : Pt} :
    ExactTie (terminalSimilarity hab ∘ p) i j (terminalSimilarity hab c) ↔ ExactTie p i j c := by
  have hd := dist_pos.mpr hab
  simp only [exactTie_iff, Function.comp_apply, terminalSimilarity_dist,
    div_left_inj₀ hd.ne', div_lt_div_iff_of_pos_right hd]

theorem forcedGraph_terminalSimilarity [Finite ι] (hab : a ≠ b) (hp : Function.Injective p) :
    forcedGraph (terminalSimilarity hab ∘ p) = forcedGraph p := by
  ext i j
  rw [forcedGraph_adj_iff ((terminalSimilarity hab).injective.comp hp), forcedGraph_adj_iff hp,
    (terminalSimilarity hab).surjective.exists]
  exact exists_congr fun _ => exactTie_terminalSimilarity_iff hab

theorem walkCost_div {G : SimpleGraph ι} (w : ι → ι → ℝ) (r : ℝ) (q : G.Walk i j) :
    walkCost (fun u v => w u v / r) q = walkCost w q / r := by
  induction q with
  | nil => simp
  | cons _ _ ih => rw [walkCost_cons, walkCost_cons, ih, add_div]

theorem pathDist_div [Finite ι] {G : SimpleGraph ι} (w : ι → ι → ℝ)
    (hw : ∀ u v, 0 ≤ w u v) {r : ℝ} (hr : 0 < r) (h : G.Reachable i j) :
    pathDist G (fun u v => w u v / r) i j = pathDist G w i j / r := by
  have hw' (u v : ι) : 0 ≤ w u v / r := div_nonneg (hw u v) hr.le
  obtain ⟨q, hq⟩ := exists_shortest_path w hw h
  obtain ⟨q', hq'⟩ := exists_shortest_path _ hw' h
  apply le_antisymm
  · rw [← hq, ← walkCost_div]
    exact pathDist_le_walkCost _ hw' _
  · rw [← hq', walkCost_div]
    exact div_le_div_of_nonneg_right (pathDist_le_walkCost w hw _) hr.le

theorem forcedDist_terminalSimilarity [Finite ι] (hab : a ≠ b) (hp : Function.Injective p)
    (i j : ι) :
    forcedDist (terminalSimilarity hab ∘ p) i j = forcedDist p i j / dist a b := by
  unfold forcedDist
  rw [forcedGraph_terminalSimilarity hab hp]
  simp only [Function.comp_apply, terminalSimilarity_dist]
  exact pathDist_div _ (fun _ _ => dist_nonneg) (dist_pos.mpr hab) (forcedGraph_preconnected hp i j)

structure NormalizedSites (s t : ι) (p : ι → Pt) : Prop where
  injective : Function.Injective p
  noncollinear : ¬Collinear ℝ (Set.range p)
  source : p s = 0
  target : p t = !₂[1, 0]

variable {N : ℕ}

namespace ForcedQuery

variable (q : ForcedQuery N)

def normalized : q.sites → Pt :=
  terminalSimilarity (Subtype.val_injective.ne q.ne) ∘ Subtype.val

theorem normalized_sites : NormalizedSites q.s q.t q.normalized where
  injective := (terminalSimilarity _).injective.comp Subtype.val_injective
  noncollinear := not_collinear_range_comp _ (by rw [Subtype.range_val]; exact q.noncollinear)
  source := terminalSimilarity_left _
  target := terminalSimilarity_right _

theorem forcedGraph_normalized : forcedGraph q.normalized = forcedGraph (Subtype.val : q.sites → Pt) :=
  forcedGraph_terminalSimilarity _ Subtype.val_injective

theorem forcedDist_normalized (i j : q.sites) :
    forcedDist q.normalized i j = forcedDist Subtype.val i j / dist q.s q.t :=
  forcedDist_terminalSimilarity _ Subtype.val_injective i j

theorem forcedDist_normalized_st : forcedDist q.normalized q.s q.t = q.ratio :=
  q.forcedDist_normalized q.s q.t

end ForcedQuery

theorem exists_normalized_forcedQuery_seq (hN : 4 ≤ N) :
    ∃ q : ℕ → ForcedQuery N,
      Monotone (fun n => forcedDist (q n).normalized (q n).s (q n).t) ∧
      Tendsto (fun n => forcedDist (q n).normalized (q n).s (q n).t) atTop (𝓝 (C_N N)) := by
  simpa only [ForcedQuery.forcedDist_normalized_st] using exists_forcedQuery_seq hN

end DelaunayDirect.GPMotion
