module

public import DelaunayChains.MaximalChain.TurnBlocks
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side

variable {n : ℕ} {m z u v : Fin (n + 1) → ℝ} {h : Fin (n + 2) → ℝ}
  {p q : Fin (n + 2)} {i j : Fin (n + 1)}

theorem midpoint_pairedTurn (z : Fin (n + 1) → ℝ) (i j : Fin (n + 1)) (t : ℝ) :
    midpoint ℝ (pairedTurn z i j t) (pairedTurn z i j (-t)) = z := by
  have hs : pairedTurn z i j t + pairedTurn z i j (-t) = z + z := by
    funext k
    simp only [Pi.add_apply, pairedTurn]
    split_ifs <;> abel
  rw [midpoint_eq_smul_add, hs, ← midpoint_eq_smul_add, midpoint_self]

theorem TurnBlock.not_extremePoint_of_pair (B : TurnBlock h z p q) (hij : i < j)
    (hi : i ∈ strictBlockDisks m z p q) (hj : j ∈ strictBlockDisks m z p q) :
    z ∉ (turnPolytope m h).extremePoints ℝ := by
  intro hv
  have hf := B.eventually_pairedTurn_mem hv.1 hij hi hj
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have both := (hf.and (hneg.eventually hf)).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  obtain ⟨t, ⟨ht, ht'⟩, hne⟩ := (both.and eventually_mem_nhdsWithin).exists
  have hm := midpoint_mem_openSegment (𝕜 := ℝ) (pairedTurn z i j t) (pairedTurn z i j (-t))
  rw [midpoint_pairedTurn] at hm
  have he := congrFun ((mem_extremePoints.mp hv).2 _ ht _ ht' hm).1 i
  exact hne (by simpa [pairedTurn, hij.ne] using he)

private theorem eq_of_tight_abs {a b c r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) (hc : |c| = r)
    (hs : c ∈ openSegment ℝ a b) : a = c ∧ b = c := by
  have hr := (abs_nonneg a).trans ha
  have he : c ∈ (Set.Icc (-r) r).extremePoints ℝ := by
    rw [Set.extremePoints_Icc (neg_le_self hr)]
    exact ((abs_eq hr).mp hc).symm
  exact (mem_extremePoints.mp he).2 _ (abs_le.mp ha) _ (abs_le.mp hb) hs

theorem TurnCut.partialSum_eq (hc : TurnCut h z p) (hz : z ∈ turnPolytope m h)
    (hu : u ∈ turnPolytope m h) (hv : v ∈ turnPolytope m h) (hs : z ∈ openSegment ℝ u v) :
    Fin.partialSum u p = Fin.partialSum z p ∧ Fin.partialSum v p = Fin.partialSum z p := by
  cases p using Fin.cases with
  | zero => simp
  | succ k =>
    cases k using Fin.lastCases with
    | last => simp only [Fin.succ_last, hu.2.2, hv.2.2, hz.2.2, and_self]
    | cast l =>
      rcases hc with h0 | hn | he
      · exact (Fin.succ_ne_zero _ h0).elim
      · exact (l.succ.castSucc_lt_last.ne hn).elim
      refine eq_of_tight_abs (hu.2.1 l) (hv.2.1 l) he ?_
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hs
      refine ⟨a, b, ha, hb, hab, ?_⟩
      simp only [partialSum_eq_sum_stripDisks, Pi.add_apply, Pi.smul_apply,
        Finset.sum_add_distrib, Finset.smul_sum]

theorem eq_of_turnBlock_data (hz : z ∈ turnPolytope m h)
    (hs : ∀ ⦃p q⦄, TurnBlock h z p q → (strictBlockDisks m z p q).Subsingleton)
    (hbox : ∀ i, |z i| = m i → u i = z i)
    (hcut : ∀ l, TurnCut h z l → Fin.partialSum u l = Fin.partialSum z l) : u = z := by
  funext i
  rcases (hz.1 i).eq_or_lt with he | hi
  · exact hbox i he
  obtain ⟨p, q, B, hmem⟩ := exists_turnBlock h z i
  have hsum : ∑ j ∈ stripDisks p q, u j = ∑ j ∈ stripDisks p q, z j := by
    rw [sum_stripDisks u B.lt.le, sum_stripDisks z B.lt.le, hcut _ B.left, hcut _ B.right]
  have hrest : ∑ j ∈ (stripDisks p q).erase i, u j = ∑ j ∈ (stripDisks p q).erase i, z j := by
    refine Finset.sum_congr rfl fun j hj => hbox j ?_
    obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
    by_contra he
    exact hne (hs B ⟨hj', (hz.1 j).lt_of_ne he⟩ ⟨hmem, hi⟩)
  rw [← Finset.sum_erase_add _ u hmem, ← Finset.sum_erase_add _ z hmem, hrest] at hsum
  exact add_left_cancel hsum

theorem vertexCriterion (hz : z ∈ turnPolytope m h) :
    z ∈ (turnPolytope m h).extremePoints ℝ ↔
      ∀ ⦃p q⦄, TurnBlock h z p q → (strictBlockDisks m z p q).Subsingleton := by
  constructor
  · intro he p q B i hi j hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact B.not_extremePoint_of_pair hij hi hj he
    · exact B.not_extremePoint_of_pair hji hj hi he
  · intro hB
    refine mem_extremePoints.mpr ⟨hz, ?_⟩
    intro u hu v hv hs
    have hbox (i) (he : |z i| = m i) : u i = z i ∧ v i = z i := by
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hs
      exact eq_of_tight_abs (hu.1 i) (hv.1 i) he ⟨a, b, ha, hb, hab, congrFun heq i⟩
    have hcut (l) (hc : TurnCut h z l) := hc.partialSum_eq hz hu hv hs
    exact ⟨eq_of_turnBlock_data hz hB (fun i he => (hbox i he).1) (fun l hc => (hcut l hc).1),
      eq_of_turnBlock_data hz hB (fun i he => (hbox i he).2) (fun l hc => (hcut l hc).2)⟩

theorem abs_railHalfDiff_lt_iff (C : DiskChain n) (i : Fin (n + 1)) :
    |railHalfDiff C i| < railMean C i ↔ ∀ s, 0 < C.rail i s := by
  rw [railHalfDiff, railMean, abs_lt]
  constructor
  · rintro ⟨hu, hl⟩ s
    cases s <;> linarith only [hu, hl]
  · intro hp
    constructor <;> linarith only [hp upper, hp lower]

theorem railHalfDiff_vertex_iff {C : DiskChain n}
    (hz : railHalfDiff C ∈ turnPolytope (railMean C) C.h) :
    railHalfDiff C ∈ (turnPolytope (railMean C) C.h).extremePoints ℝ ↔
      ∀ ⦃p q⦄, TurnBlock C.h (railHalfDiff C) p q →
        {i | i ∈ stripDisks p q ∧ ∀ s, 0 < C.rail i s}.Subsingleton := by
  simpa only [strictBlockDisks, abs_railHalfDiff_lt_iff] using vertexCriterion hz

end DelaunayChains.MaximalChain
