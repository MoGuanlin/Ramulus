import DelaunayDirect.WordTransfer.CapNodes
import Mathlib.Topology.ContinuousMap.Compact

namespace DelaunayDirect.WordTransfer.Cap

open DirectModel Set

noncomputable section

variable {S : Finset Pt} {D : DelaunayTriangulation S} {F : QueryFrame}

abbrev Cell := AffineBasis (Fin 3) ℝ Pt

def region (b : Cell) : Set Pt := convexHull ℝ (range b)

structure Subdivision (D : DelaunayTriangulation S) (F : QueryFrame) where
  pieces : Finset Cell
  cover : ∀ P ∈ convexHull ℝ (S : Set Pt), ∃ b : pieces, P ∈ region b.val
  sites : ∀ p : S, ∃ b : pieces, p.val ∈ range b.val
  common : ∀ b c : pieces, region b.val ∩ region c.val ⊆
    convexHull ℝ (range b.val ∩ range c.val)
  newNode : ∀ P, (∃ b : pieces, P ∈ range b.val) → P ∉ S → EdgeNode D F P

namespace Subdivision

variable (M : Subdivision D F) {P : Pt} {f g : S → ℝ} {H : ℝ → ℝ → ℝ → ℝ → ℝ}

def nodal (H : ℝ → ℝ → ℝ → ℝ → ℝ) (f : S → ℝ)
    (hP : ∃ b : M.pieces, P ∈ range b.val) : ℝ := by
  classical
  exact if hp : P ∈ S then tilted F f ⟨P, hp⟩ else (M.newNode P hP hp).value H f

def piece (H : ℝ → ℝ → ℝ → ℝ → ℝ) (f : S → ℝ) (b : M.pieces) : Pt →ᵃ[ℝ] ℝ :=
  (∑ i, M.nodal H f (P := b.val i) ⟨b, i, rfl⟩ • b.val.coord i) + U0_cap • F.X

theorem piece_apply (H : ℝ → ℝ → ℝ → ℝ → ℝ) (f : S → ℝ) (b : M.pieces) (P : Pt) :
    M.piece H f b P =
      (∑ i, b.val.coord i P • M.nodal H f (P := b.val i) ⟨b, i, rfl⟩) + U0_cap * F.X P := by
  simp only [piece, add_apply, sum_apply, smul_apply, smul_eq_mul]
  exact congrArg (· + U0_cap * F.X P) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem piece_vertex (H : ℝ → ℝ → ℝ → ℝ → ℝ) (f : S → ℝ) (b : M.pieces)
    (hp : P ∈ range b.val) :
    M.piece H f b P = M.nodal H f ⟨b, hp⟩ + U0_cap * F.X P := by
  obtain ⟨i, rfl⟩ := hp
  rw [piece_apply]
  simp [AffineBasis.coord_apply]

theorem agree (H : ℝ → ℝ → ℝ → ℝ → ℝ) (f : S → ℝ) (b c : M.pieces) :
    EqOn (M.piece H f b) (M.piece H f c) (region b.val ∩ region c.val) := by
  have hv : EqOn (M.piece H f b) (M.piece H f c) (range b.val ∩ range c.val) := by
    intro p hp
    rw [M.piece_vertex H f b hp.1, M.piece_vertex H f c hp.2]
  exact (AffineMap.eqOn_affineSpan hv).mono
    ((M.common b c).trans (convexHull_subset_affineSpan _))

def extension (H : ℝ → ℝ → ℝ → ℝ → ℝ) (f : S → ℝ) (P : Pt) : ℝ := by
  classical
  exact if h : ∃ b : M.pieces, P ∈ region b.val then M.piece H f h.choose P else 0

theorem eqOn_piece (H : ℝ → ℝ → ℝ → ℝ → ℝ) (f : S → ℝ) (b : M.pieces) :
    EqOn (M.extension H f) (M.piece H f b) (region b.val) := by
  intro p hp
  have h : ∃ c : M.pieces, p ∈ region c.val := ⟨b, hp⟩
  rw [extension, dite_eq_left h]
  exact M.agree H f h.choose b ⟨h.choose_spec, hp⟩

theorem continuousOn_extension (H : ℝ → ℝ → ℝ → ℝ → ℝ) (f : S → ℝ) :
    ContinuousOn (M.extension H f) (convexHull ℝ (S : Set Pt)) := by
  have hc (b : M.pieces) : ContinuousOn (M.extension H f) (region b.val) :=
    (M.piece H f b).continuous_of_finiteDimensional.continuousOn.congr (M.eqOn_piece H f b)
  exact ((locallyFinite_of_finite (fun b : M.pieces => region b.val)).continuousOn_iUnion
    (fun b => (finite_range b.val).isClosed_convexHull ℝ) hc).mono
      (fun p hp => mem_iUnion.mpr (M.cover p hp))

@[simp] theorem extension_site (H : ℝ → ℝ → ℝ → ℝ → ℝ) (f : S → ℝ) (p : S) :
    M.extension H f p.val = f p := by
  obtain ⟨b, hb⟩ := M.sites p
  rw [M.eqOn_piece H f b (subset_convexHull ℝ _ hb), M.piece_vertex H f b hb,
    nodal, dite_eq_left p.property, tilted, sub_add_cancel]

variable {l r : ℝ}

theorem nodal_change_mem (h1 : H1 H) (hf : EdgeLabels D f) (hg : EdgeLabels D g)
    (hd : ∀ p, g p - f p ∈ Icc l r) (hP : ∃ b : M.pieces, P ∈ range b.val) :
    M.nodal H g hP - M.nodal H f hP ∈ Icc l r := by
  by_cases hp : P ∈ S
  · rw [nodal, nodal, dite_eq_left hp, dite_eq_left hp, tilted, tilted, sub_sub_sub_cancel_right]
    exact hd _
  · rw [nodal, nodal, dite_eq_right hp, dite_eq_right hp]
    let n := M.newNode P hP hp
    have h := n.change_mem h1 hf hg
    exact ⟨(le_min (hd n.A).1 (hd n.B).1).trans h.1,
      h.2.trans (max_le (hd n.A).2 (hd n.B).2)⟩

theorem piece_change_mem (h1 : H1 H) (hf : EdgeLabels D f) (hg : EdgeLabels D g)
    (hd : ∀ p, g p - f p ∈ Icc l r) (b : M.pieces) (hp : P ∈ region b.val) :
    M.piece H g b P - M.piece H f b P ∈ Icc l r := by
  rw [region, b.val.convexHull_eq_nonneg_coord] at hp
  rw [piece_apply, piece_apply, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  exact (convex_Icc l r).sum_mem (fun i _ => hp i) (b.val.sum_coord_apply_eq_one P)
    (fun _ _ => M.nodal_change_mem h1 hf hg hd _)

theorem change_mem (h1 : H1 H) (hf : EdgeLabels D f) (hg : EdgeLabels D g)
    (hd : ∀ p, g p - f p ∈ Icc l r) (hp : P ∈ convexHull ℝ (S : Set Pt)) :
    M.extension H g P - M.extension H f P ∈ Icc l r := by
  obtain ⟨b, hb⟩ := M.cover P hp
  rw [M.eqOn_piece H g b hb, M.eqOn_piece H f b hb]
  exact M.piece_change_mem h1 hf hg hd b hb

private theorem nonempty (D : DelaunayTriangulation S) : (Finset.univ : Finset S).Nonempty := by
  obtain ⟨T, hT⟩ := D.nonempty
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < T.vertices.card by rw [T.card_vertices]; decide)
  exact ⟨⟨p, D.vertices_subset T hT hp⟩, Finset.mem_univ _⟩

theorem change_bounds (h1 : H1 H) (hf : EdgeLabels D f) (hg : EdgeLabels D g)
    (hp : P ∈ convexHull ℝ (S : Set Pt)) :
    M.extension H g P - M.extension H f P ∈
      Icc (Finset.univ.inf' (nonempty D) (g - f)) (Finset.univ.sup' (nonempty D) (g - f)) :=
  M.change_mem h1 hf hg (fun p =>
    ⟨Finset.inf'_le (g - f) (Finset.mem_univ p), Finset.le_sup' (g - f) (Finset.mem_univ p)⟩) hp

theorem extension_mono (h1 : H1 H) (hf : EdgeLabels D f) (hg : EdgeLabels D g)
    (hle : f ≤ g) (hp : P ∈ convexHull ℝ (S : Set Pt)) :
    M.extension H f P ≤ M.extension H g P := by
  apply sub_nonneg.mp
  exact (Finset.le_inf' (nonempty D) (g - f) (fun p _ => sub_nonneg.mpr (hle p))).trans
    (M.change_bounds h1 hf hg hp).1

theorem extension_add_const (h1 : H1 H) (hf : EdgeLabels D f) (c : ℝ)
    (hp : P ∈ convexHull ℝ (S : Set Pt)) :
    M.extension H (fun p => f p + c) P = M.extension H f P + c := by
  have h := M.change_mem h1 hf (hf.add_const c) (l := c) (r := c) (by simp) hp
  exact sub_eq_iff_eq_add'.mp (le_antisymm h.2 h.1)

theorem abs_sub_le (h1 : H1 H) (hf : EdgeLabels D f) (hg : EdgeLabels D g)
    (hp : P ∈ convexHull ℝ (S : Set Pt)) :
    |M.extension H g P - M.extension H f P| ≤ ‖g - f‖ := by
  refine abs_le.mpr (M.change_mem h1 hf hg (fun p => abs_le.mp ?_) hp)
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (g - f) p

theorem uniform_error (h1 : H1 H) (hf : EdgeLabels D f) (hg : EdgeLabels D g) :
    IsGreatest ((fun P => |M.extension H g P - M.extension H f P|) ''
      convexHull ℝ (S : Set Pt)) ‖g - f‖ := by
  obtain ⟨p, _, hmax⟩ := Finset.univ.exists_max_image (fun p => ‖(g - f) p‖) (nonempty D)
  refine ⟨⟨p.val, subset_convexHull ℝ _ p.property, ?_⟩, ?_⟩
  · simp only [M.extension_site, ← Real.norm_eq_abs]
    exact le_antisymm (norm_le_pi_norm (g - f) p)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun q => hmax q (Finset.mem_univ _))
  · rintro _ ⟨P, hp, rfl⟩
    exact M.abs_sub_le h1 hf hg hp

def extensionMap (H : ℝ → ℝ → ℝ → ℝ → ℝ) (f : S → ℝ) :
    C(↥(convexHull ℝ (S : Set Pt)), ℝ) :=
  ⟨_, continuousOn_iff_continuous_domRestrict.mp (M.continuousOn_extension H f)⟩

scoped instance compactHull (S : Finset Pt) : CompactSpace ↥(convexHull ℝ (S : Set Pt)) :=
  isCompact_iff_compactSpace.mp (S.finite_toSet.isCompact_convexHull ℝ)

theorem norm_sub_extensionMap (h1 : H1 H) (hf : EdgeLabels D f) (hg : EdgeLabels D g) :
    ‖M.extensionMap H g - M.extensionMap H f‖ = ‖g - f‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun p => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact M.abs_sub_le h1 hf hg p.property
  · obtain ⟨P, hp, he⟩ := (M.uniform_error h1 hf hg).1
    have h := (M.extensionMap H g - M.extensionMap H f).norm_coe_le_norm ⟨P, hp⟩
    rw [Real.norm_eq_abs] at h
    rw [← he]
    exact h

end Subdivision
end
end DelaunayDirect.WordTransfer.Cap
