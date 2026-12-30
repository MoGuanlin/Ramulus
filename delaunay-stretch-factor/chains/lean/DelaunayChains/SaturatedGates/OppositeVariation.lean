import DelaunayChains.SaturatedGates.OppositeRedraw
import DelaunayChains.SaturatedGates.StripSimilarity
import DelaunayChains.SaturatedGates.SuffixRotation

noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

variable {n : ℕ} (C : DiskChain n) (j : Fin n) (z : ℂ × ℂ)

def oppositeVariation : GateData n where
  disk i :=
    if i.val < j.val then similarityDisk (C.pos (.gate j upper)) z.1 (C.disk i)
    else if j.val + 2 ≤ i.val then similarityDisk (C.pos (.gate j lower)) z.2 (C.disk i)
    else if i = j.castSucc then oppositeLeftDisk C j z else oppositeRightDisk C j z
  pos v :=
    if column v ≤ j.val then similarityAt (C.pos (.gate j upper)) z.1 (C.pos v)
    else if j.val + 2 ≤ column v then similarityAt (C.pos (.gate j lower)) z.2 (C.pos v)
    else C.pos v

namespace oppositeVariation

private theorem disk_cases (i : Fin (n + 1)) :
    i.val < j.val ∨ i = j.castSucc ∨ i = j.succ ∨ j.val + 2 ≤ i.val := by
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  omega

theorem prefix_disk {i : Fin (n + 1)} (hi : i.val < j.val) :
    (oppositeVariation C j z).disk i = similarityDisk (C.pos (.gate j upper)) z.1 (C.disk i) :=
  ite_eq_left hi

theorem suffix_disk {i : Fin (n + 1)} (hi : j.val + 2 ≤ i.val) :
    (oppositeVariation C j z).disk i = similarityDisk (C.pos (.gate j lower)) z.2 (C.disk i) := by
  simp only [oppositeVariation, ite_eq_right (show ¬i.val < j.val by omega), ite_eq_left hi]

@[simp] theorem left_disk :
    (oppositeVariation C j z).disk j.castSucc = oppositeLeftDisk C j z := by
  simp [oppositeVariation]

@[simp] theorem right_disk :
    (oppositeVariation C j z).disk j.succ = oppositeRightDisk C j z := by
  simp [oppositeVariation, j.castSucc_lt_succ.ne']

theorem left_pos {v : Tag n} (hv : column v ≤ j.val) :
    (oppositeVariation C j z).pos v = similarityAt (C.pos (.gate j upper)) z.1 (C.pos v) :=
  ite_eq_left hv

theorem right_pos {v : Tag n} (hv : j.val + 2 ≤ column v) :
    (oppositeVariation C j z).pos v = similarityAt (C.pos (.gate j lower)) z.2 (C.pos v) := by
  simp only [oppositeVariation, ite_eq_right (show ¬column v ≤ j.val by omega), ite_eq_left hv]

@[simp] theorem middle (s : Side) :
    (oppositeVariation C j z).pos (.gate j s) = C.pos (.gate j s) := by
  simp [oppositeVariation, column]

@[simp] theorem source : (oppositeVariation C j z).pos .source =
    similarityAt (C.pos (.gate j upper)) z.1 (C.pos .source) :=
  left_pos C j z (Nat.zero_le _)

@[simp] theorem sink : (oppositeVariation C j z).pos .sink =
    similarityAt (C.pos (.gate j lower)) z.2 (C.pos .sink) :=
  right_pos C j z (Nat.succ_le_succ j.isLt)

theorem left_strip : (oppositeVariation C j z).TransportsStrip C
    (similarityAt (C.pos (.gate j upper)) z.1) 0 j.val := by
  refine ⟨fun _ _ hv => left_pos C j z hv, fun i _ hi => ?_⟩
  rw [prefix_disk C j z hi]
  rfl

theorem right_strip : (oppositeVariation C j z).TransportsStrip C
    (similarityAt (C.pos (.gate j lower)) z.2) (j.val + 2) (n + 1) := by
  refine ⟨fun _ hv _ => right_pos C j z hv, fun i hi _ => ?_⟩
  rw [suffix_disk C j z hi]
  rfl

theorem eventually_nonzero : ∀ᶠ z in 𝓝 ((1, 1) : ℂ × ℂ), z.1 ≠ 0 ∧ z.2 ≠ 0 :=
  ((continuous_fst.tendsto _).eventually_ne one_ne_zero).and
    ((continuous_snd.tendsto _).eventually_ne one_ne_zero)

@[simp] theorem left_end :
    (oppositeVariation C j z).pos (tag j.castSucc.castSucc lower) = oppositeLeftEnd C j z :=
  left_pos C j z (by simp)

@[simp] theorem right_end :
    (oppositeVariation C j z).pos (tag j.succ.succ upper) = oppositeRightEnd C j z :=
  right_pos C j z (by simp)

variable {C j} (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ lower)

include hl in
theorem left_apex :
    (oppositeVariation C j z).pos (tag j.castSucc.castSucc upper) = C.pos (.gate j upper) := by
  rw [left_pos C j z (by simp), hl.apex_eq, tag_gate, similarityAt_self]

include hr in
theorem right_apex :
    (oppositeVariation C j z).pos (tag j.succ.succ lower) = C.pos (.gate j lower) := by
  rw [right_pos C j z (by simp), ← hr.apex_eq, Fin.castSucc_succ, tag_gate, similarityAt_self]

include hl hr

theorem initial : oppositeVariation C j (1, 1) = GateData.ofChain C := by
  unfold oppositeVariation GateData.ofChain
  congr 1
  · funext i
    change (oppositeVariation C j (1, 1)).disk i = C.disk i
    rcases disk_cases j i with hi | rfl | rfl | hi
    · rw [prefix_disk C j _ hi, similarityDisk_one]
    · rw [left_disk, hl.oppositeLeft_initial]
    · rw [right_disk, hr.oppositeRight_initial]
    · rw [suffix_disk C j _ hi, similarityDisk_one]
  · funext v
    simp

theorem tendsto : GateTendsto (oppositeVariation C j) (𝓝 (1, 1)) C := by
  have hl' := continuous_fst.tendsto ((1, 1) : ℂ × ℂ)
  have hr' := continuous_snd.tendsto ((1, 1) : ℂ × ℂ)
  constructor
  · intro i
    rcases disk_cases j i with hi | rfl | rfl | hi
    · simp only [prefix_disk C j _ hi]
      exact tendsto_similarityDisk hl' _ _
    · simp only [left_disk]
      exact hl.oppositeLeft_spec.1
    · simp only [right_disk]
      exact hr.oppositeRight_spec.1
    · simp only [suffix_disk C j _ hi]
      exact tendsto_similarityDisk hr' _ _
  · intro v
    simp only [oppositeVariation]
    split_ifs
    · exact tendsto_similarityAt hl' _ _
    · exact tendsto_similarityAt hr' _ _
    · exact tendsto_const_nhds

theorem eventually_incidence :
    ∀ᶠ z in 𝓝 (1, 1), GateIncidence (oppositeVariation C j z) := by
  filter_upwards [eventually_nonzero, hl.oppositeLeft_spec.2, hr.oppositeRight_spec.2]
    with z hz hL hR
  have hon (i : Fin (n + 1)) (s : Side) :
      (oppositeVariation C j z).pos (tag i.castSucc s) ∈ ((oppositeVariation C j z).disk i).circle ∧
      (oppositeVariation C j z).pos (tag i.succ s) ∈ ((oppositeVariation C j z).disk i).circle := by
    rcases disk_cases j i with hi | rfl | rfl | hi
    · rw [prefix_disk C j z hi, similarityDisk_eq _ _ hz.1,
        left_pos C j z (v := tag i.castSucc s) (by simpa using hi.le),
        left_pos C j z (v := tag i.succ s) (by simpa using Nat.succ_le_of_lt hi),
        IsDirectSimilarity.mem_circle, IsDirectSimilarity.mem_circle]
      exact ⟨C.entrance_on i s, C.exit_on i s⟩
    · rw [left_disk, tag_gate, middle]
      cases s
      · rw [left_apex z hl]
        exact ⟨hL.apex, hL.apex⟩
      · rw [left_end]
        exact ⟨hL.moving, hL.fixed⟩
    · rw [right_disk, Fin.castSucc_succ, tag_gate, middle]
      cases s
      · rw [right_end]
        exact ⟨hR.fixed, hR.moving⟩
      · rw [right_apex z hr]
        exact ⟨hR.apex, hR.apex⟩
    · rw [suffix_disk C j z hi, similarityDisk_eq _ _ hz.2,
        right_pos C j z (v := tag i.castSucc s) (by simpa using hi),
        right_pos C j z (v := tag i.succ s) (by simpa using Nat.le_succ_of_le hi),
        IsDirectSimilarity.mem_circle, IsDirectSimilarity.mem_circle]
      exact ⟨C.entrance_on i s, C.exit_on i s⟩
  exact GateIncidence.of_endpoints (fun i s => (hon i s).1) (fun i s => (hon i s).2)

theorem eventually_intersections :
    ∀ᶠ z in 𝓝 (1, 1), ∀ k : Fin n,
      let G := oppositeVariation C j z
      (G.disk k.castSucc).circle ∩ (G.disk k.succ).circle =
        {G.pos (.gate k upper), G.pos (.gate k lower)} := by
  have ht := tendsto hl hr
  filter_upwards [eventually_incidence hl hr, ht.eventually_centers, ht.eventually_straddle]
    with z hon hc hs
  intro k
  exact circle_inter_prescribed (fun he => (hc k.castSucc_lt_succ).ne (congrArg x he))
    (fun he => ((hs k).2.trans (hs k).1).ne' (congrArg y he))
    (hon.gate_on k upper) (hon.gate_on k lower)

theorem keepsZeros : (oppositeVariation C j z).KeepsZeros C := by
  intro i s hz
  rcases disk_cases j i with hi | rfl | rfl | hi
  · exact ((left_strip C j z).edge (e := .rail i s) (Nat.zero_le _)
      (by simpa [Edge.right] using Nat.succ_le_of_lt hi)).coincident hz
  · cases s
    · rw [left_apex z hl, tag_gate, middle]
    · exact (hl.pos.ne' hz).elim
  · cases s
    · exact (hr.pos.ne' hz).elim
    · rw [right_apex z hr, Fin.castSucc_succ, tag_gate, middle]
  · exact ((right_strip C j z).edge (e := .rail i s)
      (by simpa [Edge.left] using hi)
      (by simpa [Edge.right] using Nat.succ_le_of_lt i.isLt)).coincident hz

theorem eventually_isChain :
    ∀ᶠ z in 𝓝 (1, 1), ((oppositeVariation C j z).aligned (C.pos .source)).IsChain :=
  (tendsto hl hr).eventually_aligned_isChain (eventually_incidence hl hr)
    (Eventually.of_forall fun z => keepsZeros z hl hr)

end oppositeVariation
end DelaunayChains.SaturatedGates
