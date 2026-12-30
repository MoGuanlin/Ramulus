module

public import DelaunayChains.SaturatedGates.RadialRedraw
public import DelaunayChains.SaturatedGates.SuffixRotation

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

variable {n : ℕ} (C : DiskChain n) (j : Fin n) (t : ℝ)

def radialVariation : GateData n where
  disk k := if k = j.castSucc then radialLeftDisk C j t
    else if k = j.succ then radialRightDisk C j t else C.disk k
  pos w := if w = .gate j lower then radialEnd C j t else C.pos w

namespace radialVariation

@[simp] theorem left_disk :
    (radialVariation C j t).disk j.castSucc = radialLeftDisk C j t := by
  simp [radialVariation]

@[simp] theorem right_disk :
    (radialVariation C j t).disk j.succ = radialRightDisk C j t := by
  simp [radialVariation, j.castSucc_lt_succ.ne']

@[simp] theorem moving :
    (radialVariation C j t).pos (.gate j lower) = radialEnd C j t := by
  simp [radialVariation]

@[simp] theorem apex :
    (radialVariation C j t).pos (.gate j upper) = C.pos (.gate j upper) := by
  simp [radialVariation]

variable {j}

theorem disk_of_ne {k : Fin (n + 1)} (hl : k ≠ j.castSucc) (hr : k ≠ j.succ) :
    (radialVariation C j t).disk k = C.disk k := by
  simp only [radialVariation, ite_eq_right hl, ite_eq_right hr]

theorem pos_of_ne {k : Fin (n + 2)} (hk : k ≠ j.castSucc.succ) (s : Side) :
    (radialVariation C j t).pos (tag k s) = C.pos (tag k s) := by
  cases k using Fin.cases with
  | zero => rfl
  | succ k =>
    cases k using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last]; rfl
    | cast i =>
      have hi : i ≠ j := fun h => hk (congrArg (fun a : Fin n => a.castSucc.succ) h)
      simp [radialVariation, hi]

theorem upper_pos (j : Fin n) (k : Fin (n + 2)) :
    (radialVariation C j t).pos (tag k upper) = C.pos (tag k upper) := by
  rcases eq_or_ne k j.castSucc.succ with rfl | hk
  · rw [tag_gate, apex]
  · exact pos_of_ne C t hk upper

theorem entrance_of_ne {k : Fin (n + 1)} (hk : k ≠ j.succ) (s : Side) :
    (radialVariation C j t).pos (tag k.castSucc s) = C.pos (tag k.castSucc s) := by
  apply pos_of_ne
  rw [← Fin.castSucc_succ]
  exact (Fin.castSucc_injective _).ne hk

theorem exit_of_ne {k : Fin (n + 1)} (hk : k ≠ j.castSucc) (s : Side) :
    (radialVariation C j t).pos (tag k.succ s) = C.pos (tag k.succ s) :=
  pos_of_ne C t ((Fin.succ_injective _).ne hk) s

variable {C} (hl : Wedge C j.castSucc upper) (hr : Wedge C j.succ upper)
include hl hr

theorem initial : radialVariation C j (C.g j.castSucc.succ) = GateData.ofChain C := by
  unfold radialVariation GateData.ofChain
  congr 1
  · funext k
    split_ifs with h h
    · rw [h, hl.radialLeft_initial]
    · rw [h, hr.radialRight_initial]
    · rfl
  · funext w
    split_ifs with h
    · rw [h, radialEnd_initial]
    · rfl

theorem tendsto : GateTendsto (radialVariation C j) (𝓝 (C.g j.castSucc.succ)) C := by
  constructor
  · intro k
    rcases eq_or_ne k j.castSucc with rfl | h₁
    · simp only [left_disk]
      exact hl.radialLeft_spec.1
    rcases eq_or_ne k j.succ with rfl | h₂
    · simp only [right_disk]
      exact hr.radialRight_spec.1
    simp only [disk_of_ne C _ h₁ h₂]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  · intro w
    rcases eq_or_ne w (.gate j lower) with rfl | hw
    · simp only [moving]
      exact tendsto_radialEnd C j
    simp only [radialVariation, ite_eq_right hw]
    exact tendsto_const_nhds

theorem eventually_incidence :
    ∀ᶠ t in 𝓝 (C.g j.castSucc.succ), GateIncidence (radialVariation C j t) := by
  filter_upwards [hl.radialLeft_spec.2, hr.radialRight_spec.2] with t hL hR
  apply GateIncidence.of_endpoints
  · intro k s
    rcases eq_or_ne k j.succ with rfl | h₂
    · rw [right_disk, Fin.castSucc_succ, tag_gate]
      cases s
      · rw [apex]; exact hR.apex
      · rw [moving]; exact hR.moving
    rw [entrance_of_ne C t h₂]
    rcases eq_or_ne k j.castSucc with rfl | h₁
    · rw [left_disk]
      cases s
      · rw [hl.apex_eq, tag_gate]; exact hL.apex
      · exact hL.fixed
    rw [disk_of_ne C t h₁ h₂]
    exact C.entrance_on k s
  · intro k s
    rcases eq_or_ne k j.castSucc with rfl | h₁
    · rw [left_disk, tag_gate]
      cases s
      · rw [apex]; exact hL.apex
      · rw [moving]; exact hL.moving
    rw [exit_of_ne C t h₁]
    rcases eq_or_ne k j.succ with rfl | h₂
    · rw [right_disk]
      cases s
      · rw [← hr.apex_eq, Fin.castSucc_succ, tag_gate]; exact hR.apex
      · exact hR.fixed
    rw [disk_of_ne C t h₁ h₂]
    exact C.exit_on k s

theorem eventually_gates :
    ∀ᶠ t in 𝓝 (C.g j.castSucc.succ), GateOrder (radialVariation C j t) ∧
      (radialVariation C j t).contact = C.contact ∧
      (radialVariation C j t).g j.castSucc.succ = t := by
  filter_upwards [(tendsto hl hr).eventually_centers, eventually_radialEnd C j]
    with t ho ⟨_, hy, hd, hx⟩
  have hc : (radialVariation C j t).contact = C.contact := by
    funext k
    rcases eq_or_ne k j.castSucc.succ with rfl | hk
    · rw [GateData.contact_gate, apex, moving, hx]
    rw [GateData.contact, pos_of_ne C t hk, pos_of_ne C t hk, contact_eq_axisCrossing]
  refine ⟨⟨C.source_axis, C.sink_axis, fun i => ?_, ho, by rw [hc]; exact C.contacts⟩, hc, ?_⟩
  · rcases eq_or_ne i j with rfl | hi
    · rw [apex, moving]
      exact ⟨(C.straddle i).1, hy⟩
    simpa [radialVariation, hi] using C.straddle i
  · rw [GateData.g, tag_gate, tag_gate, apex, moving, hd]

theorem keepsZeros : (radialVariation C j t).KeepsZeros C := by
  intro k s hz
  have he := (rail_eq_zero_iff C k s).mp hz
  cases s with
  | upper => rw [upper_pos, upper_pos, he]
  | lower =>
    have h₁ : k ≠ j.castSucc := by rintro rfl; exact hl.pos.ne' hz
    have h₂ : k ≠ j.succ := by rintro rfl; exact hr.pos.ne' hz
    rw [entrance_of_ne C t h₂, exit_of_ne C t h₁, he]

theorem eventually_isChain :
    ∀ᶠ t in 𝓝 (C.g j.castSucc.succ), (radialVariation C j t).IsChain := by
  filter_upwards [eventually_incidence hl hr, eventually_gates hl hr,
    (tendsto hl hr).eventually_strict_order] with t hi hg hs
  refine ⟨hi, hg.1, fun k s => ?_⟩
  rcases (show 0 ≤ C.rail k s from C.weight_nonneg (.rail k s)).eq_or_lt with he | hp
  · rw [keepsZeros t hl hr k s he.symm]
  · exact (hs k s hp).le

end radialVariation
end DelaunayChains.SaturatedGates
