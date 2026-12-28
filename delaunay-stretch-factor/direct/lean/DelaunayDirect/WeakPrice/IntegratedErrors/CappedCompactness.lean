module

public import DelaunayDirect.WeakPrice.IntegratedErrors.Recovery
import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice.IntegratedErrors

open Filter Set
open scoped Topology

variable {n m : ℕ} {ι : Type*} {L : Filter ι}

namespace Grid

theorem continuous_kSlope (i : Fin (n + 1)) (j : Fin n) (h : Fin (n + 1)) :
    Continuous (fun G : Node n → ℝ => kSlope G i j h) := by
  unfold kSlope forwardSlope
  fun_prop

theorem continuous_zSlope (i j : Fin (n + 1)) (h : Fin n) :
    Continuous (fun G : Node n → ℝ => zSlope G i j h) := by
  unfold zSlope forwardSlope
  fun_prop

theorem continuous_cellT (C : Cell n) (b : EdgeChoice) :
    Continuous (fun G : Node n → ℝ => cellT G C b) := by
  unfold cellT tSlope forwardSlope
  fun_prop

theorem continuous_sampledTest (C : Cell n) (u : TestChoice n) :
    Continuous (fun x : ℝ × (Node n → ℝ) => sampledTest x.2 x.1 C u) := by
  rcases u with ⟨a, b, d, e, r⟩
  simp only [sampledTest, H, angular, cellT, cellK, cellZ, tSlope, kSlope, zSlope, forwardSlope]
  fun_prop

end Grid

open Grid

theorem NodalLaws.of_tendsto [L.NeBot] {G : ι → Node n → ℝ} {F : Node n → ℝ}
    {U : ι → ℝ} {V : ℝ} (hG : Tendsto G L (𝓝 F)) (hU : Tendsto U L (𝓝 V))
    (h : ∀ᶠ i in L, NodalLaws (G i) (U i)) : NodalLaws F V where
  price := isClosed_Icc.mem_of_tendsto hU (h.mono fun _ hi => hi.price)
  left i j := tendsto_nhds_unique_of_eventuallyEq (hG.apply_nhds (i, j, 0))
    tendsto_const_nhds (h.mono fun _ hi => hi.left i j)
  right i j := tendsto_nhds_unique_of_eventuallyEq (hG.apply_nhds (i, j, Fin.last n))
    tendsto_const_nhds (h.mono fun _ hi => hi.right i j)
  reverse i j k := tendsto_nhds_unique_of_eventuallyEq (hG.apply_nhds (i, j, k))
    ((hG.apply_nhds (i, j.rev, k.rev)).const_add (labelNode j))
    (h.mono fun _ hi => hi.reverse i j k)
  k_slope i j k := isClosed_Icc.mem_of_tendsto
    (((continuous_kSlope i j k).tendsto F).comp hG) (h.mono fun _ hi => hi.k_slope i j k)
  z_slope i j k := by
    have hz := ((continuous_zSlope i j k).tendsto F).comp hG
    exact ⟨le_of_tendsto_of_tendsto hU.neg hz (h.mono fun _ hi => (hi.z_slope i j k).1),
      le_of_tendsto_of_tendsto hz hU (h.mono fun _ hi => (hi.z_slope i j k).2)⟩

namespace Trial

abbrev Coords (m : ℕ) :=
  ℝ × (Node (m ^ 2) → ℝ) × (Cell (m ^ 2) → ℝ) × (Cell (m ^ 2) → ℝ)

def coordEquiv (m : ℕ) : Trial m ≃ Coords m where
  toFun p := (p.V, p.values, p.s, p.monoSlack)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {p : Trial m} {q : ι → Trial m}

theorem tendsto_J (hs : Tendsto (fun i => (q i).s) L (𝓝 p.s))
    (ht : Tendsto (fun i => (q i).monoSlack) L (𝓝 p.monoSlack)) :
    Tendsto (fun i => (q i).J) L (𝓝 p.J) := by
  unfold J
  exact tendsto_finsetSum _ fun C _ =>
    ((hs.apply_nhds C).add (ht.apply_nhds C)).const_mul (cellVolume (m ^ 2))

theorem Feasible.of_tendsto [L.NeBot]
    (hlim : Tendsto (fun i => coordEquiv m (q i)) L (𝓝 (coordEquiv m p)))
    (h : ∀ᶠ i in L, (q i).Feasible) : p.Feasible := by
  have hV := hlim.fst_nhds
  have hF := hlim.snd_nhds.fst_nhds
  have hs := hlim.snd_nhds.snd_nhds.fst_nhds
  have ht := hlim.snd_nhds.snd_nhds.snd_nhds
  refine ⟨NodalLaws.of_tendsto hF hV (h.mono fun _ hi => hi.toNodalLaws),
    h.exists.elim (fun _ hi => hi.level), ?_, ?_, ?_, ?_⟩
  · exact fun C => ge_of_tendsto (hs.apply_nhds C) (h.mono fun _ hi => hi.s_nonneg C)
  · exact fun C => ge_of_tendsto (ht.apply_nhds C) (h.mono fun _ hi => hi.monoSlack_nonneg C)
  · intro C b
    exact le_of_tendsto_of_tendsto (((continuous_cellT C b).tendsto _).comp hF).neg
      (ht.apply_nhds C) (h.mono fun _ hi => hi.neg_t_le C b)
  · intro C a b d e r
    have htest := ((continuous_sampledTest C (a, b, d, e, r)).tendsto _).comp
      (hV.prodMk_nhds hF)
    exact le_of_tendsto_of_tendsto htest (hs.apply_nhds C) (h.mono fun _ hi => hi.test C a b d e r)

theorem Capped.of_tendsto [L.NeBot]
    (hlim : Tendsto (fun i => coordEquiv m (q i)) L (𝓝 (coordEquiv m p)))
    (h : ∀ᶠ i in L, (q i).Capped) : p.Capped where
  toFeasible := Feasible.of_tendsto hlim (h.mono fun _ hi => hi.toFeasible)
  cap := le_of_tendsto (tendsto_J (q := q) (p := p)
    hlim.snd_nhds.snd_nhds.fst_nhds hlim.snd_nhds.snd_nhds.snd_nhds) (h.mono fun _ hi => hi.cap)

def cappedSet (m : ℕ) : Set (Coords m) := {x | ((coordEquiv m).symm x).Capped}

theorem isClosed_cappedSet (m : ℕ) : IsClosed (cappedSet m) := by
  refine isClosed_iff_forall_filter.mpr fun x L _ hL hx => ?_
  exact Capped.of_tendsto (q := (coordEquiv m).symm) (p := (coordEquiv m).symm x)
    (tendsto_id'.mpr hx) (le_principal_iff.mp hL)

theorem Capped.slack_bounds (hp : p.Capped) (C : Cell (m ^ 2)) :
    p.s C ≤ (10 ^ 4 / (m : ℝ)) / cellVolume (m ^ 2) ∧
    p.monoSlack C ≤ (10 ^ 4 / (m : ℝ)) / cellVolume (m ^ 2) :=
  ⟨(le_add_of_nonneg_right (hp.monoSlack_nonneg C)).trans (hp.slack_sum_le C),
   (le_add_of_nonneg_left (hp.s_nonneg C)).trans (hp.slack_sum_le C)⟩

def cappedBox (m : ℕ) : Set (Coords m) :=
  let B := (10 ^ 4 / (m : ℝ)) / cellVolume (m ^ 2)
  Icc (1, fun _ => -2, 0, 0) (2, fun _ => 2, fun _ => B, fun _ => B)

theorem Capped.mem_cappedBox (hp : p.Capped) : coordEquiv m p ∈ cappedBox m := by
  have hF (a) := abs_le.mp (hp.toNodalLaws.abs_le_two hp.toFeasible.grid_pos a)
  exact ⟨⟨hp.price.1, fun a => (hF a).1, hp.s_nonneg, hp.monoSlack_nonneg⟩,
    ⟨hp.price.2, fun a => (hF a).2, fun C => (hp.slack_bounds C).1,
      fun C => (hp.slack_bounds C).2⟩⟩

theorem cappedSet_subset_cappedBox (m : ℕ) : cappedSet m ⊆ cappedBox m :=
  fun x hx => Capped.mem_cappedBox (p := (coordEquiv m).symm x) hx

theorem isCompact_cappedBox (m : ℕ) : IsCompact (cappedBox m) := isCompact_Icc

theorem isCompact_cappedSet (m : ℕ) : IsCompact (cappedSet m) :=
  (isCompact_cappedBox m).of_isClosed_subset (isClosed_cappedSet m) (cappedSet_subset_cappedBox m)

end Trial

theorem cappedPrices_eq_image (m : ℕ) :
    cappedPrices m = Prod.fst '' Trial.cappedSet m := by
  ext V
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨Trial.coordEquiv m p, hp, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(Trial.coordEquiv m).symm x, hx, rfl⟩

theorem isCompact_cappedPrices (m : ℕ) : IsCompact (cappedPrices m) := by
  rw [cappedPrices_eq_image]
  exact (Trial.isCompact_cappedSet m).image continuous_fst

theorem weakPrices_subset_cappedPrices (hm : 2 ≤ m) : weakPrices ⊆ cappedPrices m := by
  rintro V ⟨f, hf⟩
  exact hf.assertion_two hm

variable {U₀ : ℝ} (hW : ∃ f, IsWeakReading f U₀) (hm : 2 ≤ m)

include hW hm

theorem cappedPrices_nonempty : (cappedPrices m).Nonempty :=
  ⟨U₀, weakPrices_subset_cappedPrices hm hW⟩

theorem isLeast_ν : IsLeast (cappedPrices m) (ν m) :=
  (isCompact_cappedPrices m).isLeast_sInf (cappedPrices_nonempty hW hm)

theorem ν_mem_cappedPrices : ν m ∈ cappedPrices m :=
  (isLeast_ν hW hm).1

theorem ν_le_V_W : ν m ≤ V_W :=
  csInf_le_csInf ⟨1, one_mem_lowerBounds_cappedPrices m⟩ ⟨U₀, hW⟩
    (weakPrices_subset_cappedPrices hm)

end DelaunayDirect.WeakPrice.IntegratedErrors
