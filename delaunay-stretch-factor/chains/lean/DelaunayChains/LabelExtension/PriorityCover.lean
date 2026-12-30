module

public import DelaunayChains.LabelExtension.OrientedSquare

@[expose] public noncomputable section

namespace DelaunayChains.LabelExtension.OrientedSquare

open Set TopologicalSpace Function
open scoped Gradient

theorem exists_adapted_cover {Ω : Set Pt} {F : Pt → ℝ} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    (hf : ContDiffOn ℝ 1 F Ω) (hg : ∀ p ∈ Ω, ‖∇ F p‖ < Real.sqrt 2) :
    ∃ B : ℕ → OrientedSquare, (∀ i, (B i).Adapted F Ω) ∧ Ω ⊆ ⋃ i, (B i).region := by
  choose A _ ha had using fun p : Ω => exists_adapted ho hf p.property (hg p p.property)
  obtain ⟨T, ht, he⟩ := isOpen_iUnion_countable (fun i => (A i).region)
    (fun i => (A i).isOpen_region)
  have hc : ∀ p ∈ Ω, ∃ i ∈ T, p ∈ (A i).region := by
    intro p hp
    have h : p ∈ ⋃ i, (A i).region := mem_iUnion.mpr ⟨⟨p, hp⟩, ha ⟨p, hp⟩⟩
    simpa only [← he, mem_iUnion, exists_prop] using h
  obtain ⟨p, hp⟩ := hne
  obtain ⟨i, hi, _⟩ := hc p hp
  obtain ⟨u, hu⟩ := ht.exists_eq_range ⟨i, hi⟩
  refine ⟨fun n => A (u n), fun n => had _, fun q hq => ?_⟩
  obtain ⟨j, hj, h⟩ := hc q hq
  obtain ⟨n, rfl⟩ := hu ▸ hj
  exact mem_iUnion.mpr ⟨n, h⟩

variable (B : ℕ → OrientedSquare)

def earlier (i : ℕ) := ⋃ j ∈ Iio i, closure (B j).region

def patch (i : ℕ) := (B i).region \ earlier B i

theorem isClosed_earlier (i : ℕ) : IsClosed (earlier B i) :=
  (finite_Iio i).isClosed_biUnion fun _ _ => isClosed_closure

theorem isOpen_patch (i : ℕ) : IsOpen (patch B i) :=
  (B i).isOpen_region.sdiff (isClosed_earlier B i)

theorem pairwise_disjoint_patch : Pairwise (Disjoint on patch B) :=
  (pairwise_disjoint_on _).mpr fun i _ hij => disjoint_left.mpr fun _ hi hj =>
    hj.2 (mem_iUnion₂.mpr ⟨i, hij, subset_closure hi.1⟩)

theorem priority {p : Pt} (hp : p ∈ ⋃ i, (B i).region) :
    ∃ i, p ∉ earlier B i ∧ p ∈ closure (patch B i) ∧
      (p ∈ patch B i ∨ ∃ j s, p ∈ (B i).side j s) := by
  classical
  obtain ⟨n, hn⟩ := mem_iUnion.mp hp
  have h : ∃ i, p ∈ closure (B i).region := ⟨n, subset_closure hn⟩
  have hx : p ∉ earlier B (Nat.find h) := by
    intro he
    obtain ⟨j, hj, hjp⟩ := mem_iUnion₂.mp he
    exact Nat.find_min h hj hjp
  refine ⟨Nat.find h, hx, closure_sdiff ⟨Nat.find_spec h, ?_⟩, ?_⟩
  · rwa [(isClosed_earlier B _).closure_eq]
  · exact (em _).imp (fun hmem => ⟨hmem, hx⟩) ((B _).mem_side (Nat.find_spec h))

end DelaunayChains.LabelExtension.OrientedSquare
