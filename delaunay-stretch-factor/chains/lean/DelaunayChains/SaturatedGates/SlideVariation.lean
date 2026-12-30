module

public import DelaunayChains.SaturatedGates.WedgeSlide
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

variable {n : ℕ} (C : DiskChain n) (l : Fin n) (t : ℝ)

def slideGates : GateData n :=
  GateData.ofDisks (Function.update C.disk l.succ (slideDisk C l t))
    (C.pos .source) (C.pos .sink)

namespace slideGates

@[simp] theorem initial : slideGates C l 0 = GateData.ofChain C := by
  rw [slideGates, slideDisk_zero, Function.update_eq_self]
  unfold GateData.ofDisks GateData.ofChain
  congr 1
  funext w
  cases w with
  | source | sink => rfl
  | gate j s => exact circlePoint_initial C j s

@[simp] theorem aligned : (slideGates C l t).aligned (C.pos .source) = slideGates C l t := by
  have hu : (slideGates C l t).pos .source = C.pos .source := rfl
  have hv : (slideGates C l t).pos .sink = C.pos .sink := rfl
  simp only [GateData.aligned, hu, hv, realign_initial, Disk.map,
    AffineIsometryEquiv.coe_refl, id_eq]

@[simp] theorem disk_self : (slideGates C l t).disk l.succ = slideDisk C l t :=
  Function.update_self _ _ _

theorem disk_of_ne {l : Fin n} {k : Fin (n + 1)} (hk : k ≠ l.succ) :
    (slideGates C l t).disk k = C.disk k :=
  Function.update_of_ne hk _ _

theorem gate (i : Fin n) (s : Side) :
    (slideGates C l t).pos (.gate i s) =
      circlePoint ((slideGates C l t).disk i.castSucc) ((slideGates C l t).disk i.succ) s := rfl

theorem tendsto : GateTendsto (slideGates C l) (𝓝 0) C := by
  refine GateTendsto.ofDisks (D := fun t => (slideGates C l t).disk)
    (u := fun _ => C.pos .source) (v := fun _ => C.pos .sink)
    (fun k => ?_) tendsto_const_nhds tendsto_const_nhds
  rcases eq_or_ne k l.succ with rfl | hk
  · simp only [disk_self]
    exact tendsto_slideDisk C l
  · simp only [disk_of_ne C _ hk]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

variable {l} {j : Fin n} (hl : l.succ = j.castSucc)
include hl

theorem exit (s : Side) : (slideGates C l t).pos (.gate j s) =
    circlePoint (slideDisk C l t) (C.disk j.succ) s := by
  rw [gate, disk_of_ne C t (show j.succ ≠ l.succ by rw [hl]; exact j.castSucc_lt_succ.ne'),
    ← hl, disk_self]

theorem eventually_incidence : ∀ᶠ t in 𝓝 0, GateIncidence (slideGates C l t) := by
  refine eventually_ofDisks_incidence C (D := fun t => (slideGates C l t).disk)
    (u := fun _ => C.pos .source) (v := fun _ => C.pos .sink)
    (tendsto C l).disk (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_)
  · rw [disk_of_ne C t l.succ_ne_zero.symm]
    exact C.source_on
  · rw [disk_of_ne C t (show Fin.last n ≠ l.succ by rw [hl]; exact j.castSucc_ne_last.symm)]
    exact C.sink_on

variable {C} (hw : Wedge C j.castSucc upper)
include hw

theorem eventually_fixed :
    ∀ᶠ t in 𝓝 0, ∀ k s, k ≠ j.castSucc.succ ∨ s = upper →
      (slideGates C l t).pos (tag k s) = C.pos (tag k s) := by
  filter_upwards [eventually_slide_entrance C l, hw.eventually_slide_exit hl]
    with t hin hout k s hk
  cases k using Fin.cases with
  | zero => rfl
  | succ k =>
    cases k using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last]; rfl
    | cast i =>
      rw [tag_gate]
      rcases eq_or_ne i j with rfl | hj
      · rw [exit C t hl, hk.resolve_left (not_not.mpr rfl), hout.1]
      rw [gate]
      rcases eq_or_ne i l with rfl | hi
      · rw [disk_of_ne C t i.castSucc_lt_succ.ne, disk_self, hin]
      have hi' : i.castSucc ≠ l.succ := by rw [hl]; exact (Fin.castSucc_injective _).ne hj
      rw [disk_of_ne C t hi', disk_of_ne C t ((Fin.succ_injective _).ne hi), circlePoint_initial]

theorem eventually_keepsZeros (hr : PositivePair C j.succ) :
    ∀ᶠ t in 𝓝 0, (slideGates C l t).KeepsZeros C := by
  filter_upwards [eventually_fixed hl hw] with t hf k s hz
  have he := (rail_eq_zero_iff C k s).mp hz
  cases s with
  | upper => rw [hf _ _ (.inr rfl), hf _ _ (.inr rfl), he]
  | lower =>
    have h₁ : k ≠ j.castSucc := by rintro rfl; exact hw.pos.ne' hz
    have h₂ : k ≠ j.succ := by rintro rfl; exact (hr lower).ne' hz
    have hin : k.castSucc ≠ j.castSucc.succ := by
      rw [← Fin.castSucc_succ]
      exact (Fin.castSucc_injective _).ne h₂
    rw [hf _ _ (.inl hin), hf _ _ (.inl ((Fin.succ_injective _).ne h₁)), he]

theorem eventually_right_rail :
    ∀ᶠ t in 𝓝 0, (slideGates C l t).rail j.succ lower =
      C.rail j.succ lower - 2 * (C.disk j.succ).radius * (slideAngle C l j t - normalAngle C j) := by
  filter_upwards [eventually_fixed hl hw, hw.eventually_slide_arcPos hl] with t hf ha
  have hk : j.succ ≠ l.succ := by rw [hl]; exact j.castSucc_lt_succ.ne'
  have he := hf j.succ.succ lower (.inl ((Fin.succ_injective _).ne j.castSucc_lt_succ.ne'))
  rw [GateData.rail, DiskChain.rail, disk_of_ne C t hk, he, Fin.castSucc_succ, tag_gate,
    exit C t hl, ha]
  ring

end slideGates
end DelaunayChains.SaturatedGates
