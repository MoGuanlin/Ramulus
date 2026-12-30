module

public import DelaunayDirect.DelaunayCompletion.ExchangeBoundary
public import DelaunayDirect.DelaunayCompletion.RhombusDisk

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion.IndexedFaces.CyclicBoundary

open CapFamily CapIndex

variable {ι : Type*} {F : Finset (ι × ι × ι)} {M k : ℕ} {V : ℤ → ι}

def offset (V : ℤ → ι) (r : ℤ) (i : ℕ) : ι := V (r + i)

private theorem eq_of_short_translate {i j : ℕ} {r : ℤ}
    (hi : i < j + M) (hj : j < i + M) (he : ∃ q : ℤ, r + i = r + j + q * M) : i = j := by
  obtain ⟨q, hq⟩ := he
  have hd : (M : ℤ) ∣ (i : ℤ) - j := ⟨q, by rw [mul_comm]; omega⟩
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

variable (c : CyclicBoundary F M V)
include c

theorem offset_period (r : ℤ) : offset V r M = offset V r 0 := by
  simp [offset, c.periodic r]

theorem offset_add_mul (r q : ℤ) : offset V (r + q * M) = offset V r := by
  funext i
  rw [offset, add_right_comm, offset]
  exact c.periodic.int_mul q _

theorem offset_steps (r : ℤ) :
    Set.BijOn (fun i : ℕ => (offset V r i, offset V r (i + 1))) (Set.Iio M)
      {p | Exposed F p.1 p.2} := by
  have step (i : ℕ) : offset V r (i + 1) = V (r + i + 1) := by simp [offset, add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    simp only [step]
    exact c.exposed (r + i)
  · intro i hi j hj he
    change i < M at hi
    change j < M at hj
    simp only [step] at he
    exact eq_of_short_translate (by omega) (by omega) ((c.step_eq_iff (r + i) (r + j)).mp he)
  · intro p hp
    obtain ⟨s, _, rfl⟩ := c.sides.surjOn hp
    refine ⟨slotResidue M (s - r), slotResidue_lt c.pos _, ?_⟩
    simp only [step]
    symm
    apply (c.step_eq_iff s (r + slotResidue M (s - r))).mpr
    have := slotResidue_add_div_mul c.pos (s - r)
    exact ⟨(s - r) / M, by omega⟩

variable [DecidableEq ι]

theorem labeledPath_sides (r : ℤ) (hk : k ≤ M) :
    labeledPath (offset V r) k M = sideRealization (fun x y =>
      Exposed F x y ∧ ∀ i < k, (x, y) ≠ (offset V r i, offset V r (i + 1))) := by
  have b := c.offset_steps r
  ext p
  rw [mem_labeledPath]
  constructor
  · rintro ⟨i, ⟨hki, hi⟩, hp⟩
    exact ⟨_, _, ⟨b.mapsTo hi, fun j hj he =>
      (hj.trans_le hki).ne (b.injOn hi (hj.trans_le hk) he).symm⟩, hp⟩
  · rintro ⟨x, y, ⟨e, hn⟩, hp⟩
    obtain ⟨i, hi, he⟩ := b.surjOn (show (x, y) ∈ {p | Exposed F p.1 p.2} from e)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨i, ⟨le_of_not_gt fun h => hn i h rfl, hi⟩, hp⟩

theorem boundary_split (r : ℤ) (hk : k ≤ M) :
    sideRealization (Exposed F) =
      labeledPath (offset V r) 0 k ∪ labeledPath (offset V r) k M := by
  rw [← labeledPath_split _ (Nat.zero_le k) hk, c.labeledPath_sides r (Nat.zero_le M)]
  simp

theorem edge_rim (r : ℤ) :
    labeledPath (offset V r) 1 M =
      sideRealization (fun x y => Exposed F x y ∧ (x, y) ≠ (V r, V (r + 1))) := by
  simpa [offset] using c.labeledPath_sides r c.pos

theorem twoSide_rim (hM : 2 ≤ M) (r : ℤ) :
    labeledPath (offset V r) 2 M = sideRealization (fun x y =>
      Exposed F x y ∧ (x, y) ≠ (V r, V (r + 1)) ∧ (x, y) ≠ (V (r + 1), V (r + 2))) := by
  rw [c.labeledPath_sides r hM]
  simp only [Nat.forall_lt_succ_right]
  simp [offset]

theorem last_rim (r : ℤ) (hk : k + 1 = M) :
    labeledPath (offset V r) k M = segment ℝ (basisVertex (V r)) (basisVertex (V (r + k))) := by
  rw [← hk, labeledPath_single, hk, c.offset_period, segment_symm]
  simp [offset]

theorem edge_boundary (r : ℤ) :
    sideRealization (Exposed F) =
      segment ℝ (basisVertex (V r)) (basisVertex (V (r + 1))) ∪ labeledPath (offset V r) 1 M := by
  have h := c.boundary_split r c.pos
  rw [labeledPath_single _ 0] at h
  simpa [offset] using h

theorem twoSide_boundary (hM : 2 ≤ M) (r : ℤ) :
    sideRealization (Exposed F) =
      twoSides (V r) (V (r + 1)) (V (r + 2)) ∪ labeledPath (offset V r) 2 M := by
  simpa [labeledPath_one, offset] using c.boundary_split r hM

omit [DecidableEq ι] in
theorem exposed_next (r : ℤ) : Exposed F (V (r + 1)) (V (r + 2)) := by
  simpa only [show r + 1 + 1 = r + 2 by omega] using c.exposed (r + 1)

omit [DecidableEq ι] in
theorem two_steps_ne (r : ℤ) : V r ≠ V (r + 2) := by
  intro he
  apply (c.exposed r).asymm
  rw [he]
  exact c.exposed_next r

variable (simple : Set.InjOn V (Finset.Ico (0 : ℤ) M))
include simple

omit [DecidableEq ι] in
theorem vertex_eq_iff (i j : ℤ) : V i = V j ↔ ∃ q : ℤ, i = j + q * M := by
  have mem (s : ℤ) : (slotResidue M s : ℤ) ∈ Finset.Ico (0 : ℤ) M :=
    Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (slotResidue_lt c.pos s)⟩
  rw [(Prod.mk.inj (c.step_residue i)).1, (Prod.mk.inj (c.step_residue j)).1,
    ← slotResidue_eq_iff c.pos]
  simpa using simple.eq_iff (mem i) (mem j)

omit [DecidableEq ι] in
theorem offset_injOn (r : ℤ) {l u : ℕ} (hu : u < l + M) :
    Set.InjOn (offset V r) (Set.Icc l u) := by
  rintro i ⟨hli, hi⟩ j ⟨hlj, hj⟩ he
  exact eq_of_short_translate (by omega) (by omega) ((c.vertex_eq_iff simple (r + i) (r + j)).mp he)

theorem rim_param (r : ℤ) (hk : 0 < k) (hkM : k < M) :
    ∃ rim : unitInterval ≃ₜ labeledPath (offset V r) k M,
      (rim 0).val = basisVertex (V r) ∧ (rim 1).val = basisVertex (offset V r k) := by
  obtain ⟨p, hp₀, hp₁⟩ := labeledPath_param hkM (c.offset_injOn simple r (by omega))
  refine ⟨unitInterval.symmHomeomorph.trans p, ?_, ?_⟩
  · simp [hp₁, offset, c.periodic r]
  · simp [hp₀]

variable (hM : 3 ≤ M)
include hM

theorem cut_inter (r : ℤ) (hk : 0 < k) (hkM : k < M) :
    labeledPath (offset V r) 0 k ∩ labeledPath (offset V r) k M =
      {basisVertex (offset V r 0), basisVertex (offset V r k)} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro p ⟨ha, hb⟩
    obtain ⟨i, ⟨_, hi⟩, hp⟩ := mem_labeledPath.mp ha
    obtain ⟨j, ⟨hj, hjM⟩, hq⟩ := mem_labeledPath.mp hb
    by_cases hi₀ : 0 < i
    · have he := labeledPath_inter hi hkM (c.offset_injOn simple r (by omega))
      exact Or.inr (he.subset ⟨mem_labeledPath.mpr ⟨i, ⟨le_rfl, hi⟩, hp⟩, hb⟩)
    by_cases hj₁ : j + 1 < M
    · have he := labeledPath_inter hk (Nat.lt_succ_of_le hj) (c.offset_injOn simple r (by omega))
      exact Or.inr (he.subset ⟨ha, mem_labeledPath.mpr ⟨j, ⟨hj, Nat.lt_succ_self _⟩, hq⟩⟩)
    have hinj := c.offset_injOn simple r (l := 0) (u := j) (by omega)
    have hne : offset V r j ≠ offset V r 1 :=
      (hinj.ne_iff ⟨Nat.zero_le _, le_rfl⟩ ⟨by omega, by omega⟩).mpr (by omega)
    rw [show i = 0 by omega] at hp
    rw [show j + 1 = M by omega, c.offset_period] at hq
    exact Or.inl ((consecutive_inter _ hne).subset ⟨hq, hp⟩)
  · rw [Set.pair_subset_iff]
    simp only [Set.mem_inter_iff, basisVertex_mem_labeledPath hk, basisVertex_mem_labeledPath hkM]
    exact ⟨⟨⟨0, ⟨le_rfl, hk.le⟩, rfl⟩, ⟨M, ⟨hkM.le, le_rfl⟩, c.offset_period r⟩⟩,
      ⟨⟨k, ⟨hk.le, le_rfl⟩, rfl⟩, ⟨k, ⟨le_rfl, hkM.le⟩, rfl⟩⟩⟩

theorem edge_arcs (r : ℤ) :
    ∃ rim : unitInterval ≃ₜ labeledPath (offset V r) 1 M,
      BoundaryArcs (edgeParam (c.exposed r).ne) rim := by
  obtain ⟨rim, h₀, h₁⟩ := c.rim_param simple r Nat.one_pos (by omega)
  refine ⟨rim, BoundaryArcs.of_inter (by simp [h₀]) (by simp [h₁, offset]) ?_⟩
  have hi := c.cut_inter simple hM r Nat.one_pos (by omega)
  rw [labeledPath_single _ 0] at hi
  simpa [offset] using hi.subset

theorem twoSide_arcs (r : ℤ) :
    ∃ rim : unitInterval ≃ₜ labeledPath (offset V r) 2 M,
      BoundaryArcs (twoSideParam (c.two_steps_ne r) (c.exposed r).ne (c.exposed_next r).ne.symm)
        rim := by
  obtain ⟨rim, h₀, h₁⟩ := c.rim_param simple r (show 0 < 2 by decide) hM
  refine ⟨rim, BoundaryArcs.of_inter (by simp [h₀]) (by simp [h₁, offset]) ?_⟩
  simpa [labeledPath_one, offset] using (c.cut_inter simple hM r (show 0 < 2 by decide) hM).subset

variable (hd : IsDiskWithBoundary (realization F) (sideRealization (Exposed F)))
include hd

theorem diskAtEdge {x y : ι} (e : Exposed F x y) :
    Nonempty (DiskAtEdge F x y (sideRealization (fun i j => Exposed F i j ∧ (i, j) ≠ (x, y)))) := by
  obtain ⟨r, _, he⟩ := c.sides.surjOn (show (x, y) ∈ {p | Exposed F p.1 p.2} from e)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  obtain ⟨rim, ha⟩ := c.edge_arcs simple hM r
  rw [← c.edge_rim r]
  rw [c.edge_boundary r] at hd
  exact ⟨⟨e, rim, ha, hd⟩⟩

theorem attach_cap {m : ℕ} {f : ℕ → ι} (e : Exposed F (f 0) (f (2 * m))) (hm : 0 < m)
    (hf : Set.InjOn f (Set.Icc 0 (2 * m))) (hn : ∀ i ∈ fresh m, f i ∉ vertices F) :
    IsDiskWithBoundary (realization (F ∪ relabel (faces m) f))
      (sideRealization (Exposed (F ∪ relabel (faces m) f))) := by
  obtain ⟨d⟩ := c.diskAtEdge simple hM hd e
  exact d.attach_cap_exposed hm hf hn rfl

theorem attach_rhombus (r : ℤ) {w : ι} (hw : w ∉ vertices F) :
    let G := F ∪ RhombusAttachment.faces (V r) (V (r + 1)) (V (r + 2)) w
    IsDiskWithBoundary (realization G) (sideRealization (Exposed G)) := by
  obtain ⟨rim, ha⟩ := c.twoSide_arcs simple hM r
  rw [c.twoSide_boundary (by omega) r] at hd
  exact (c.attachment hw r).disk_union_faces_exposed ha hd (c.twoSide_rim (by omega) r)

end DelaunayDirect.DelaunayCompletion.IndexedFaces.CyclicBoundary
