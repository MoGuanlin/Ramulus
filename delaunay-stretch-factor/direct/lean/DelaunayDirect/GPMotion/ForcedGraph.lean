module

public import DelaunayDirect.GPMotion.QuadraticLift
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayDirect.GPMotion
open Filter LiftPlane
open scoped InnerProductSpace Topology

variable {ι : Type*}

def cell (p : ι → Pt) (i : ι) : Set Pt := {c | ∀ k, dist (p i) c ≤ dist (p k) c}

def forcedGraph (p : ι → Pt) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ c d : Pt, c ≠ d ∧ segment ℝ c d ⊆ cell p i ∩ cell p j
  symm := ⟨by
    rintro i j ⟨hne, c, d, hcd, h⟩
    exact ⟨hne.symm, c, d, hcd, by rwa [Set.inter_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

structure ExactTie (p : ι → Pt) (i j : ι) (c : Pt) : Prop where
  ne : i ≠ j
  eq : dist (p i) c = dist (p j) c
  gap : ∀ k, k ≠ i → k ≠ j → dist (p i) c < dist (p k) c

variable {p : ι → Pt} {i j : ι} {c d : Pt}

theorem ExactTie.mem_cells (h : ExactTie p i j c) : c ∈ cell p i ∩ cell p j := by
  have hi : c ∈ cell p i := by
    intro k
    by_cases hki : k = i
    · exact hki ▸ le_rfl
    by_cases hkj : k = j
    · exact hkj.symm ▸ h.eq.le
    exact (h.gap k hki hkj).le
  exact ⟨hi, fun k => h.eq.ge.trans (hi k)⟩

private theorem tangent_le (a b z : Pt) :
    (radial b 0).eval z ≤ (radial a 0).eval z ↔ dist a z ≤ dist b z := by
  rw [← sub_le_sub_iff_left (height z), radial_slack, radial_slack,
    sub_le_sub_iff_right, sq_le_sq₀ dist_nonneg dist_nonneg, dist_comm z a, dist_comm z b]

theorem convex_cell (p : ι → Pt) (i : ι) : Convex ℝ (cell p i) := by
  intro u hu v hv s t hs ht hst k
  exact (tangent_le _ _ _).mp (combo_le ((tangent_le _ _ _).mpr (hu k))
    ((tangent_le _ _ _).mpr (hv k)) hs ht hst)

theorem exactTie_midpoint (hp : Function.Injective p) (hij : i ≠ j) (hcd : c ≠ d)
    (hc : c ∈ cell p i ∩ cell p j) (hd : d ∈ cell p i ∩ cell p j) :
    ExactTie p i j (midpoint ℝ c d) := by
  have hm := ((convex_cell p i).inter (convex_cell p j)).midpoint_mem hc hd
  refine ⟨hij, (hm.1 j).antisymm (hm.2 i), fun k hki hkj => ?_⟩
  refine (hm.1 k).lt_of_ne fun he => ?_
  have he' := ((tangent_le _ _ _).mpr he.le).antisymm ((tangent_le _ _ _).mpr he.ge)
  rw [midpoint_eq_smul_add, smul_add] at he'
  have hh : (0 : ℝ) < ⅟2 := by rw [invOf_eq_inv]; exact inv_pos.mpr zero_lt_two
  obtain ⟨ec, ed⟩ := eq_of_combo_eq ((tangent_le _ _ _).mpr (hc.1 k))
    ((tangent_le _ _ _).mpr (hd.1 k)) hh hh invOf_two_add_invOf_two he'
  have ekc := ((tangent_le _ _ _).mp ec.ge).antisymm (hc.1 k)
  have ekd := ((tangent_le _ _ _).mp ed.ge).antisymm (hd.1 k)
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      finrank_euclideanSpace_fin hcd (hp.ne hij) rfl ((hc.2 i).antisymm (hc.1 j)) ekc
      rfl ((hd.2 i).antisymm (hd.1 j)) ekd with h | h
  · exact hki (hp h)
  · exact hkj (hp h)

theorem exactTie_of_adj (hp : Function.Injective p) (h : (forcedGraph p).Adj i j) :
    ∃ c, ExactTie p i j c := by
  obtain ⟨hij, c, d, hcd, hseg⟩ := h
  exact ⟨_, exactTie_midpoint hp hij hcd (hseg (left_mem_segment ℝ c d))
    (hseg (right_mem_segment ℝ c d))⟩

theorem ExactTie.eventually_gap [Finite ι] (h : ExactTie p i j c)
    {α : Type*} {l : Filter α} {q : α → ι → Pt} {z : α → Pt}
    (hq : ∀ k, Tendsto (fun t => q t k) l (𝓝 (p k))) (hz : Tendsto z l (𝓝 c)) :
    ∀ᶠ t in l, ∀ k, k ≠ i → k ≠ j → dist (q t i) (z t) < dist (q t k) (z t) := by
  refine eventually_all.mpr fun k => eventually_all.mpr fun hki => eventually_all.mpr fun hkj => ?_
  exact ((hq i).dist hz).eventually_lt ((hq k).dist hz) (h.gap k hki hkj)

theorem dist_sq_diff_shift (a b z v : Pt) (t : ℝ) :
    dist a (z + t • v) ^ 2 - dist b (z + t • v) ^ 2 =
      dist a z ^ 2 - dist b z ^ 2 - t * (2 * ⟪a - b, v⟫_ℝ) := by
  simp only [dist_eq_norm, norm_sub_sq_real, inner_add_right, real_inner_smul_right,
    inner_sub_left]
  ring

private theorem exists_perpendicular {u : Pt} (hu : u ≠ 0) :
    ∃ v : Pt, v ≠ 0 ∧ ⟪u, v⟫_ℝ = 0 := by
  let v : Pt := !₂[-y u, x u]
  refine ⟨v, ?_, ?_⟩
  · intro h
    apply hu
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    exact ⟨congrArg y h, neg_eq_zero.mp (show -y u = 0 from congrArg x h)⟩
  · simp [v, PiLp.inner_apply, Fin.sum_univ_two, x, y]
    ring

theorem ExactTie.adj [Finite ι] (h : ExactTie p i j c) (hp : Function.Injective p) :
    (forcedGraph p).Adj i j := by
  obtain ⟨v, hv, hperp⟩ := exists_perpendicular (sub_ne_zero.mpr (hp.ne h.ne))
  let z := fun t : ℝ => c + t • v
  have hz : Tendsto z (𝓝[>] 0) (𝓝 c) := by
    have hc : ContinuousAt z 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    simpa [z] using hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have hgap := h.eventually_gap (q := fun _ => p) (fun _ => tendsto_const_nhds) hz
  obtain ⟨t, ht, hg⟩ := (eventually_mem_nhdsWithin.and hgap).exists
  have he : dist (p i) (z t) = dist (p j) (z t) := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← sub_eq_zero]
    simp [z, dist_sq_diff_shift, h.eq, hperp]
  have htie : ExactTie p i j (z t) := ⟨h.ne, he, hg⟩
  refine ⟨h.ne, c, z t, ?_, ((convex_cell p i).inter (convex_cell p j)).segment_subset
    h.mem_cells htie.mem_cells⟩
  exact fun e => smul_ne_zero (show 0 < t from ht).ne' hv (left_eq_add.mp e)

theorem forcedGraph_adj_iff [Finite ι] (hp : Function.Injective p) :
    (forcedGraph p).Adj i j ↔ ∃ c, ExactTie p i j c :=
  ⟨exactTie_of_adj hp, fun ⟨_, h⟩ => h.adj hp⟩

theorem ExactTie.two_contacts (h : ExactTie p i j c) :
    let L := radial c (dist (p i) c)
    L.Below (Set.range p) ∧ L.contacts (Set.range p) = {p i, p j} := by
  refine ⟨(radial_below_iff _ _ dist_nonneg).mpr ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact h.mem_cells.1 k
  · ext z
    rw [mem_radial_contacts _ _ dist_nonneg, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨k, rfl⟩, he⟩
      by_cases hki : k = i
      · exact Or.inl (congrArg p hki)
      by_cases hkj : k = j
      · exact Or.inr (congrArg p hkj)
      exact ((h.gap k hki hkj).ne' he).elim
    · rintro (rfl | rfl)
      · exact ⟨Set.mem_range_self _, rfl⟩
      · exact ⟨Set.mem_range_self _, h.eq.symm⟩

private theorem left_mem_of_midpoint {A : Set Pt} {a b : Pt} (hab : a ≠ b)
    (hm : midpoint ℝ a b ∈ convexHull ℝ (A ∩ {a, b})) : a ∈ A := by
  by_contra ha
  have hsub : A ∩ {a, b} ⊆ ({b} : Set Pt) := fun z hz =>
    Set.mem_of_mem_insert_of_ne hz.2 (fun h => ha (h ▸ hz.1))
  have h := convexHull_mono (𝕜 := ℝ) hsub hm
  rw [convexHull_singleton, Set.mem_singleton_iff, midpoint_eq_right_iff] at h
  exact hab h

theorem LiftPlane.midpoint_mem_of_two_contacts {S : Set Pt} {M : LiftPlane} {a b : Pt}
    (hpair : M.contacts S = {a, b}) : midpoint ℝ a b ∈ convexHull ℝ (M.contacts S) := by
  rw [hpair, convexHull_pair]
  exact midpoint_mem_segment _ _

theorem LiftPlane.inter_contacts_eq_pair_of_midpoint {S A : Set Pt} {L M : LiftPlane}
    {a b : Pt} (hL : L.Below S) (hM : M.Below S) (hA : A ⊆ L.contacts S)
    (hab : a ≠ b) (hpair : M.contacts S = {a, b}) (hm : midpoint ℝ a b ∈ convexHull ℝ A) :
    A ∩ M.contacts S = {a, b} := by
  have hface := (hull_inter_contacts hL hM hA).subset ⟨hm, midpoint_mem_of_two_contacts hpair⟩
  rw [hpair] at hface ⊢
  refine Set.inter_eq_right.mpr (Set.pair_subset (left_mem_of_midpoint hab hface) ?_)
  rw [midpoint_comm, Set.pair_comm] at hface
  exact left_mem_of_midpoint hab.symm hface

theorem ExactTie.forces (h : ExactTie p i j c) (hp : Function.Injective p)
    {S : Finset Pt} (hS : Set.range p = (S : Set Pt)) (D : DelaunayTriangulation S) :
    ∃ T ∈ D.triangles, p i ∈ T.vertices ∧ p j ∈ T.vertices := by
  obtain ⟨hL, hpair⟩ := h.two_contacts
  rw [hS] at hL hpair
  have hm := midpoint_mem_of_two_contacts hpair
  obtain ⟨T, hT, ht⟩ := D.cover _ (convexHull_mono (contacts_subset _ _) hm)
  obtain ⟨hM, hsub⟩ := triangle_support D hT
  have he := inter_contacts_eq_pair_of_midpoint hM hL hsub (hp.ne h.ne) hpair ht
  obtain ⟨hi, hj⟩ := Set.pair_subset_iff.mp he.symm.subset
  exact ⟨T, hT, hi.1, hj.1⟩

theorem forcedGraph_le {S : Finset Pt} (D : DelaunayTriangulation S) :
    forcedGraph (Subtype.val : S → Pt) ≤ D.graph := by
  intro i j hij
  obtain ⟨_, h⟩ := exactTie_of_adj Subtype.val_injective hij
  exact ⟨h.ne, h.forces Subtype.val_injective Subtype.range_val D⟩

private def projectCenter (z a b : Pt) : Pt :=
  z + ((dist a z ^ 2 - dist b z ^ 2) / (2 * ‖a - b‖ ^ 2)) • (a - b)

private theorem projectCenter_eq (z : Pt) {a b : Pt} (hab : a ≠ b) :
    dist a (projectCenter z a b) = dist b (projectCenter z a b) := by
  have hne : 2 * ‖a - b‖ ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab)))
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, ← sub_eq_zero, projectCenter, dist_sq_diff_shift,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hne, sub_self]

theorem ExactTie.eventually [Finite ι] (h : ExactTie p i j c) (hp : Function.Injective p) :
    ∀ᶠ q in 𝓝 p, ∃ z, ExactTie q i j z := by
  let z := fun q : ι → Pt => projectCenter c (q i) (q j)
  have hi := continuousAt_apply i p
  have hj := continuousAt_apply j p
  have hne := hp.ne h.ne
  have hden : 2 * ‖p i - p j‖ ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  have hz : ContinuousAt z p := by
    unfold z projectCenter
    fun_prop (disch := exact hden)
  have hz' : Tendsto z (𝓝 p) (𝓝 c) := by
    have he : z p = c := by simp [z, projectCenter, h.eq]
    exact he ▸ hz.tendsto
  have hg := h.eventually_gap (q := id) (fun k => (continuousAt_apply k p).tendsto) hz'
  exact ((hi.ne_iff_eventually_ne hj).mp hne |>.and hg).mono fun q hq =>
    ⟨z q, h.ne, projectCenter_eq c hq.1, hq.2⟩

theorem eventually_forcedGraph_le [Finite ι] (hp : Function.Injective p) :
    ∀ᶠ q in 𝓝 p, Function.Injective q ∧ forcedGraph p ≤ forcedGraph q := by
  have hinj : ∀ᶠ q in 𝓝 p, Function.Injective q := by
    suffices ∀ᶠ q in 𝓝 p, ∀ a b, a ≠ b → q a ≠ q b from
      this.mono fun _ h _ _ he => by_contra fun hne => h _ _ hne he
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun hab => ?_
    exact ((continuousAt_apply a p).ne_iff_eventually_ne (continuousAt_apply b p)).mp (hp.ne hab)
  refine hinj.and ?_
  simp only [SimpleGraph.le_iff_adj, eventually_all]
  intro a b hab
  obtain ⟨_, h⟩ := exactTie_of_adj hp hab
  exact (hinj.and (h.eventually hp)).mono fun _ hq => (forcedGraph_adj_iff hq.1).mpr hq.2

theorem eventually_forced_edges [Finite ι] (hp : Function.Injective p) :
    ∀ᶠ q in 𝓝 p, ∀ (S : Finset Pt), Set.range q = (S : Set Pt) →
      ∀ (D : DelaunayTriangulation S) (i j : ι), (forcedGraph p).Adj i j →
        ∃ T ∈ D.triangles, q i ∈ T.vertices ∧ q j ∈ T.vertices := by
  refine (eventually_forcedGraph_le hp).mono fun q hq S hS D i j hij => ?_
  obtain ⟨_, htie⟩ := exactTie_of_adj hq.1 (hq.2 hij)
  exact htie.forces hq.1 hS D

end DelaunayDirect.GPMotion
