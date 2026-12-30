module

public import DelaunayChains.MaximalChain.PairedRotation
public import DelaunayChains.MaximalChain.VertexCriterion
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Filter Topology Ladder Side

variable {n : ℕ}

theorem TendstoVariation.mono_left {ι : Type*} {l l' : Filter ι} {C : DiskChain n}
    {D : ι → VariationData n} (h : TendstoVariation D l C) (hl : l' ≤ l) :
    TendstoVariation D l' C where
  disk i := ⟨(h.disk i).center.mono_left hl, (h.disk i).radius.mono_left hl⟩
  pos z := (h.pos z).mono_left hl

namespace pairedRotation

structure Realizes (C : DiskChain n) (i j : Fin (n + 1)) (t : ℝ) (B : DiskChain n) : Prop where
  disk : B.disk = (pairedRotation C i j t).align.disk
  pos : B.pos = (pairedRotation C i j t).align.pos
  weight : B.weight = (pairedRotation C i j t).weight
  L : B.L = ‖displacement C i j t‖
  mean : railMean B = railMean C
  h : B.h = C.h
  halfDiff : railHalfDiff B = pairedTurn (railHalfDiff C) i j t

variable {C : DiskChain n} {i j : Fin (n + 1)} (hij : i < j)
include hij

theorem eventually_orderedAtTies (C : DiskChain n) :
    ∀ᶠ t in 𝓝 0, (0 < t → 0 < C.rail i lower ∧ 0 < C.rail j upper) →
      (t < 0 → 0 < C.rail i upper ∧ 0 < C.rail j lower) →
      (pairedRotation C i j t).OrderedAtTies C := by
  filter_upwards [eventually_rail C hij] with t hr hp hm k s hz _
  rw [hr, hz]
  by_cases hi : k = i
  · subst k
    cases s
    · have ht : 0 ≤ t := le_of_not_gt fun h => (hm h).1.ne' hz
      simpa [rotationSign, hij.ne] using ht
    · have ht : t ≤ 0 := le_of_not_gt fun h => (hp h).1.ne' hz
      simpa [rotationSign, hij.ne] using ht
  by_cases hj : k = j
  · subst k
    cases s
    · have ht : t ≤ 0 := le_of_not_gt fun h => (hp h).2.ne' hz
      simpa [rotationSign, hi] using ht
    · have ht : 0 ≤ t := le_of_not_gt fun h => (hm h).2.ne' hz
      simpa [rotationSign, hi] using ht
  simp [hi, hj]

variable (hn : IsNormalized C)
include hn

theorem eventually_realizes_of_orderedAtTies {l : Filter ℝ} (hl : l ≤ 𝓝 0)
    (ht : ∀ᶠ t in l, (pairedRotation C i j t).OrderedAtTies C) :
    ∀ᶠ t in l, ∃ B, Realizes C i j t B := by
  have hv := (tendstoVariation C i j).mono_left hl
  filter_upwards [hv.eventually_aligned_chain hn (.of_forall (incident C hij)) ht,
    (eventually_rail C hij).filter_mono hl] with t hB hr
  obtain ⟨B, hd, hp, hw, hL⟩ := hB
  have he (k s) : B.rail k s = (pairedRotation C i j t).rail k s := congrFun hw (.rail k s)
  refine ⟨B, hd, hp, hw, ?_, ?_, ?_, ?_⟩
  · rw [hL, source, sink, dist_eq_norm']
    rfl
  · funext k
    simp only [railMean, he, hr, rotationSign]
    ring
  · funext l
    rw [DiskChain.h, DiskChain.g, hp, VariationData.align_dist, gate_length]
    rfl
  · funext k
    simp only [pairedTurn, railHalfDiff, he, hr, rotationSign]
    ring

theorem eventually_realizes_pos (hi : 0 < C.rail i lower) (hj : 0 < C.rail j upper) :
    ∀ᶠ t in 𝓝[>] 0, ∃ B, Realizes C i j t B := by
  apply eventually_realizes_of_orderedAtTies hij hn nhdsWithin_le_nhds
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_orderedAtTies hij C] with t ht hp
  exact ht (fun _ => ⟨hi, hj⟩) (fun hm => (lt_asymm hp hm).elim)

theorem eventually_realizes_neg (hi : 0 < C.rail i upper) (hj : 0 < C.rail j lower) :
    ∀ᶠ t in 𝓝[<] 0, ∃ B, Realizes C i j t B := by
  apply eventually_realizes_of_orderedAtTies hij hn nhdsWithin_le_nhds
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_orderedAtTies hij C] with t ht hm
  exact ht (fun hp => (lt_asymm hp hm).elim) (fun _ => ⟨hi, hj⟩)

theorem eventually_realizes (hi : ∀ s, 0 < C.rail i s) (hj : ∀ s, 0 < C.rail j s) :
    ∀ᶠ t in 𝓝 0, ∃ B, Realizes C i j t B := by
  apply eventually_realizes_of_orderedAtTies hij hn le_rfl
  filter_upwards [eventually_orderedAtTies hij C] with t ht
  exact ht (fun _ => ⟨hi lower, hj upper⟩) (fun _ => ⟨hi upper, hj lower⟩)

variable {p q : Fin (n + 2)} (block : TurnBlock C.h (railHalfDiff C) p q)
  (hi : i ∈ strictBlockDisks (railMean C) (railHalfDiff C) p q)
  (hj : j ∈ strictBlockDisks (railMean C) (railHalfDiff C) p q)
include block hi hj

theorem eventually_P_eq (hz : railHalfDiff C ∈ turnPolytope (railMean C) C.h) :
    ∀ᶠ t in 𝓝 0, ∃ B, Realizes C i j t B ∧ B.P = C.P := by
  have hr := eventually_realizes hij hn ((abs_railHalfDiff_lt_iff C i).mp hi.2)
    ((abs_railHalfDiff_lt_iff C j).mp hj.2)
  filter_upwards [hr, block.eventually_pairedTurn_mem hz hij hi hj] with t ht he
  obtain ⟨B, hB⟩ := ht
  have hz' : railHalfDiff B ∈ turnPolytope (railMean B) B.h := by
    rw [hB.halfDiff, hB.mean, hB.h]
    exact he
  exact ⟨B, hB, by rw [P_eq_sum_railMean hz', hB.mean, P_eq_sum_railMean hz]⟩

theorem isLocalMin_separation {k : ℕ} (hk : n + 1 ≤ k) (hmax : C.P = R_n k) :
    IsLocalMin (fun t => ‖displacement C i j t‖) 0 := by
  have hz := railHalfDiff_mem_of_maximizer hk
    (show C.P = R_n k * C.L by rw [hn.L_eq_one, mul_one, hmax])
  have h0 : ‖displacement C i j 0‖ = 1 := by
    rw [displacement, zero_div, zero_div, rotateAbout_zero, rotateAbout_zero,
      ← dist_eq_norm', ← DiskChain.L, hn.L_eq_one]
  filter_upwards [eventually_P_eq hij hn block hi hj hz] with t ht
  obtain ⟨B, hB, he⟩ := ht
  have hu := P_le_R_mul_L B hk
  rw [he, hmax, hB.L] at hu
  apply le_of_mul_le_mul_left _ (R_pos (le_trans (Nat.succ_pos n) hk))
  rwa [h0, mul_one]

end pairedRotation
end DelaunayChains.MaximalChain
