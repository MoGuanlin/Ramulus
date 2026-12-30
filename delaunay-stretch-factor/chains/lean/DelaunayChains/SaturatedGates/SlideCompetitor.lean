module

public import DelaunayChains.SaturatedGates.SlideVariation
public import DelaunayChains.SaturatedGates.SuffixRotation
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

variable {n : ℕ} (C : DiskChain n) (l j : Fin n) (t : ℝ)

def slideOmega : ℝ := slideAngle C l j t - normalAngle C l

def slideF : ℝ := ((slideDisk C l t).radius - (C.disk j.succ).radius) * slideOmega C l j t

structure SlideCompetitor (A : DiskChain n) : Prop where
  adjacent : l.succ = j.castSucc
  left : Wedge C j.castSucc upper
  disk : A.disk = (slideGates C l t).disk
  fixed : ∀ k s, k ≠ j.castSucc.succ ∨ s = upper → A.pos (tag k s) = C.pos (tag k s)
  turn : A.pos (.gate j lower) = rotateAt (C.disk j.succ).center
    (2 * (slideAngle C l j t - normalAngle C j)) (C.pos (.gate j lower))
  zeros : ∀ k s, A.rail k s = 0 ↔ C.rail k s = 0
  right_rail : A.rail j.succ lower = C.rail j.succ lower -
    2 * (C.disk j.succ).radius * (slideAngle C l j t - normalAngle C j)

variable {C l j t} {A : DiskChain n}

theorem slideOmega_zero (hl : l.succ = j.castSucc) :
    slideOmega C l j 0 = normalAngle C j - normalAngle C l := by
  rw [slideOmega, slideAngle_zero hl]

theorem Wedge.exists_slide_competitors (hw : Wedge C j.castSucc upper)
    (hr : PositivePair C j.succ) :
    ∃ l : Fin n, l.succ = j.castSucc ∧ ∃ A : ℝ → DiskChain n, A 0 = C ∧
      (∀ e, Tendsto (fun t => (A t).weight e) (𝓝 0) (𝓝 (C.weight e))) ∧
      ∀ᶠ t in 𝓝 0, SlideCompetitor C l j t (A t) := by
  obtain ⟨l, hl⟩ := Fin.exists_succ_eq.mpr hw.internal.1
  obtain ⟨A, ht, ha⟩ := (slideGates.tendsto C l).exists_aligned_chains
    (slideGates.eventually_incidence C hl) (slideGates.eventually_keepsZeros hl hw hr)
  obtain ⟨hd, hp, _⟩ := ha.self_of_nhds
  refine ⟨l, hl, A, GateData.eq_chain_of_initial (slideGates.initial C l) hd hp, ht, ?_⟩
  filter_upwards [ha, slideGates.eventually_fixed hl hw, hw.eventually_slide_exit hl,
    slideGates.eventually_right_rail hl hw] with t ⟨hd, hp, _, _, hz⟩ hf he hb
  rw [slideGates.aligned] at hd hp
  refine ⟨hl, hw, hd, ?_, ?_, hz, ?_⟩
  · rw [hp]
    exact hf
  · rw [hp, slideGates.exit C t hl, he.2]
  · rw [DiskChain.rail, hd, hp]
    exact hb

namespace SlideCompetitor

variable (h : SlideCompetitor C l j t A)
include h

theorem terminals : A.pos .source = C.pos .source ∧ A.pos .sink = C.pos .sink := by
  have hv := h.fixed (Fin.last (n + 1)) upper (.inr rfl)
  rw [tag_last] at hv
  exact ⟨h.fixed 0 upper (.inr rfl), hv⟩

theorem separation : A.L = C.L := by
  rw [DiskChain.L, h.terminals.1, h.terminals.2, DiskChain.L]

theorem moving_disk : A.disk j.castSucc = slideDisk C l t := by
  rw [h.disk, ← h.adjacent, slideGates.disk_self]

theorem disk_of_ne {k : Fin (n + 1)} (hk : k ≠ j.castSucc) : A.disk k = C.disk k := by
  rw [h.disk, slideGates.disk_of_ne C t (show k ≠ l.succ by rw [h.adjacent]; exact hk)]

theorem wedge : Wedge A j.castSucc upper :=
  (wedge_iff A _ _).mpr ((h.zeros _ _).mpr h.left.zero)

theorem entrance_angle : normalAngle A l = normalAngle C l := by
  have hk : l.castSucc.succ ≠ j.castSucc.succ := by
    rw [← Fin.castSucc_succ, h.adjacent]
    exact j.castSucc.castSucc_lt_succ.ne
  rw [normalAngle_eq_iff A l (normalAngle_mem C l), ← gate_normal]
  simp only [DiskChain.normal, DiskChain.g, h.fixed _ _ (.inl hk)]

theorem exit_angle : normalAngle A j = slideAngle C l j t := by
  rw [normalAngle, h.moving_disk, h.disk_of_ne j.castSucc_lt_succ.ne', slideAngle]

theorem lower_rail : A.rail j.castSucc lower = 2 * (slideDisk C l t).radius * slideOmega C l j t := by
  rw [h.wedge.lower_rail_eq_normalAngle_sub h.adjacent rfl, h.moving_disk,
    h.entrance_angle, h.exit_angle, slideOmega]

theorem lower_pair_change :
    (A.rail j.castSucc lower + A.rail j.succ lower) -
      (C.rail j.castSucc lower + C.rail j.succ lower) =
        2 * (slideF C l j t - slideF C l j 0) := by
  rw [h.lower_rail, h.right_rail, h.left.lower_rail_eq_normalAngle_sub h.adjacent rfl,
    slideF, slideF, slideOmega_zero h.adjacent, slideDisk_zero, h.adjacent, slideOmega]
  ring

theorem upper_rail (k : Fin (n + 1)) : A.rail k upper = C.rail k upper := by
  rcases eq_or_ne k j.castSucc with rfl | hk
  · exact h.wedge.zero.trans h.left.zero.symm
  rw [DiskChain.rail, h.disk_of_ne hk, h.fixed _ _ (.inr rfl), h.fixed _ _ (.inr rfl),
    DiskChain.rail]

theorem lower_of_ne (k : Fin (n + 1)) (hl : k ≠ j.castSucc) (hr : k ≠ j.succ) :
    A.rail k lower = C.rail k lower := by
  have hi : k.castSucc ≠ j.castSucc.succ := by
    rw [← Fin.castSucc_succ]
    exact (Fin.castSucc_injective _).ne hr
  rw [DiskChain.rail, h.disk_of_ne hl, h.fixed _ _ (.inl ((Fin.succ_injective _).ne hl)),
    h.fixed _ _ (.inl hi), DiskChain.rail]

theorem weight_eq (e : Edge n) (hl : e ≠ .rail j.castSucc lower)
    (hr : e ≠ .rail j.succ lower) (hg : e ≠ .rung j) : A.weight e = C.weight e := by
  cases e with
  | rung i =>
    have hi : i ≠ j := fun he => hg (congrArg Edge.rung he)
    have hk := (Fin.succ_injective _).ne ((Fin.castSucc_injective _).ne hi)
    simp only [DiskChain.weight, DiskChain.g, h.fixed _ _ (.inl hk)]
  | rail k s =>
    cases s with
    | upper => exact h.upper_rail k
    | lower =>
      simp only [ne_eq, Edge.rail.injEq, and_true] at hl hr
      exact h.lower_of_ne k hl hr

end SlideCompetitor
end DelaunayChains.SaturatedGates
