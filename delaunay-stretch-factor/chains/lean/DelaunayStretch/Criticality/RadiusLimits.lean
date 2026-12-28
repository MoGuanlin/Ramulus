module

public import DelaunayStretch.Criticality.MaximizingSequence
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Sequences

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Set Side
open scoped Topology

theorem Disk.radius_sub_abs_y_center_eq (O : Disk) (h : |y O.center| ≤ O.radius) :
    O.radius - |y O.center| =
      ((O.axialRight - O.axialLeft) ^ 2 / 4) / (O.radius + |y O.center|) := by
  rw [eq_div_iff (add_pos_of_pos_of_nonneg O.radius_pos (abs_nonneg _)).ne',
    mul_comm, ← sq_sub_sq, sq_abs, (O.center_coordinates h).2, sub_sub_cancel]

theorem Disk.shortSide_eq_of_height_neg (O : Disk) {s : Side} (h : s.height O.center < 0) :
    O.shortSide = s := by
  cases s with
  | upper => exact ite_eq_left (show y O.center ≤ 0 from h.le)
  | lower => exact ite_eq_right (neg_neg_iff_pos.mp h).not_ge

namespace DiskChain

variable {n : ℕ} {C : ℕ → DiskChain n} {A : AxialData n} {φ : ℕ → ℕ}
  {i : Fin (n + 1)} {r : ℝ} {o : Pt} {s : Side}

structure FiniteDiskLimit (C : ℕ → DiskChain n) (A : AxialData n) (i : Fin (n + 1))
    (r : ℝ) (o : Pt) : Prop where
  tendsto_radius : Tendsto (fun k => ((C k).disk i).radius) atTop (𝓝 r)
  tendsto_center : Tendsto (fun k => ((C k).disk i).center) atTop (𝓝 o)
  centerX : x o = A.centerX i
  centerY_sq : y o ^ 2 = r ^ 2 - (A.right i - A.left i) ^ 2 / 4

namespace FiniteDiskLimit

variable (h : FiniteDiskLimit C A i r o)
include h

theorem subseq (hφ : StrictMono φ) : FiniteDiskLimit (C ∘ φ) A i r o :=
  ⟨h.tendsto_radius.comp hφ.tendsto_atTop, h.tendsto_center.comp hφ.tendsto_atTop,
    h.centerX, h.centerY_sq⟩

theorem radius_nonneg : 0 ≤ r :=
  ge_of_tendsto' h.tendsto_radius fun k => ((C k).disk i).radius_pos.le

theorem not_tendsto_radius_atTop : ¬Tendsto (fun k => ((C k).disk i).radius) atTop atTop :=
  h.tendsto_radius.not_tendsto (disjoint_nhds_atTop r)

end FiniteDiskLimit

namespace HasAxialLimit

variable (h : HasAxialLimit C A)
include h

theorem tendsto_radius_of_tendsto_y_center (i : Fin (n + 1)) {Y : ℝ}
    (hy : Tendsto (fun k => y ((C k).disk i).center) atTop (𝓝 Y)) :
    Tendsto (fun k => ((C k).disk i).radius) atTop
      (𝓝 (Real.sqrt (Y ^ 2 + (A.right i - A.left i) ^ 2 / 4))) := by
  have hw := (((h.tendsto_right i).sub (h.tendsto_left i)).pow 2).div_const 4
  refine ((hy.pow 2).add hw).sqrt.congr fun k => ?_
  rw [(((C k).disk i).center_coordinates ((C k).abs_y_center_lt_radius i).le).2,
    sub_add_cancel, Real.sqrt_sq ((C k).disk i).radius_pos.le]

theorem finiteDiskLimit_of_tendsto_y_center (i : Fin (n + 1)) {Y : ℝ}
    (hy : Tendsto (fun k => y ((C k).disk i).center) atTop (𝓝 Y)) :
    FiniteDiskLimit C A i (Real.sqrt (Y ^ 2 + (A.right i - A.left i) ^ 2 / 4))
      !₂[A.centerX i, Y] := by
  have hr := h.tendsto_radius_of_tendsto_y_center i hy
  exact ⟨hr, tendsto_pt_iff.mpr ⟨h.tendsto_centerX i, hy⟩, rfl,
    tendsto_nhds_unique (hy.pow 2) (h.tendsto_y_center_sq i hr)⟩

end HasAxialLimit

structure DivergentDiskLimit (C : ℕ → DiskChain n) (i : Fin (n + 1)) (s : Side) : Prop where
  tendsto_radius : Tendsto (fun k => ((C k).disk i).radius) atTop atTop
  tendsto_height : Tendsto (fun k => s.height ((C k).disk i).center) atTop atBot
  tendsto_gap : Tendsto (fun k => ((C k).disk i).radius - |y ((C k).disk i).center|)
    atTop (𝓝 0)

namespace HasAxialLimit

variable (h : HasAxialLimit C A)
include h

theorem tendsto_radius_sub_abs_y_center (i : Fin (n + 1))
    (hr : Tendsto (fun k => ((C k).disk i).radius) atTop atTop) :
    Tendsto (fun k => ((C k).disk i).radius - |y ((C k).disk i).center|) atTop (𝓝 0) := by
  have hd : Tendsto (fun k => ((C k).disk i).radius + |y ((C k).disk i).center|) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (abs_nonneg _)) hr
  have hw := (((h.tendsto_right i).sub (h.tendsto_left i)).pow 2).div_const 4
  exact (hw.div_atTop hd).congr fun k =>
    (((C k).disk i).radius_sub_abs_y_center_eq ((C k).abs_y_center_lt_radius i).le).symm

theorem divergentDiskLimit_of_tendsto_height (i : Fin (n + 1)) (s : Side)
    (hy : Tendsto (fun k => s.height ((C k).disk i).center) atTop atBot) :
    DivergentDiskLimit C i s := by
  have ha : Tendsto (fun k => |y ((C k).disk i).center|) atTop atTop := by
    refine (tendsto_abs_atBot_atTop.comp hy).congr fun k => ?_
    cases s <;> simp [height]
  have hr := tendsto_atTop_mono (fun k => ((C k).abs_y_center_lt_radius i).le) ha
  exact ⟨hr, hy, h.tendsto_radius_sub_abs_y_center i hr⟩

end HasAxialLimit

namespace DivergentDiskLimit

variable (h : DivergentDiskLimit C i s)
include h

theorem subseq (hφ : StrictMono φ) : DivergentDiskLimit (C ∘ φ) i s :=
  ⟨h.tendsto_radius.comp hφ.tendsto_atTop, h.tendsto_height.comp hφ.tendsto_atTop,
    h.tendsto_gap.comp hφ.tendsto_atTop⟩

theorem eventually_shortSide :
    ∀ᶠ k in atTop, s.height ((C k).disk i).center < 0 ∧ ((C k).disk i).shortSide = s :=
  (h.tendsto_height.eventually_lt_atBot 0).mono fun k hk =>
    ⟨hk, ((C k).disk i).shortSide_eq_of_height_neg hk⟩

theorem shortSide_bounds {p : ℕ → Pt}
    (hp : ∀ᶠ k in atTop, p k ∈ ((C k).disk i).closedDisk ∧ 0 ≤ s.height (p k)) :
    (∀ᶠ k in atTop, x (p k) ∈ Icc ((C k).disk i).axialLeft ((C k).disk i).axialRight) ∧
      Tendsto (fun k => y (p k)) atTop (𝓝 0) := by
  have hb := (h.eventually_shortSide.and hp).mono fun k hk =>
    ((C k).disk i).shortSide_bounds hk.2.1 (by rw [hk.1.2]; exact hk.2.2)
  refine ⟨hb.mono fun _ hk => hk.1, ?_⟩
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (hb.mono fun _ hk => hk.2)
    h.tendsto_gap

end DivergentDiskLimit

def HasRadiusLimits (C : ℕ → DiskChain n) (A : AxialData n) : Prop :=
  ∀ i, (∃ r o, FiniteDiskLimit C A i r o) ∨ ∃ s, DivergentDiskLimit C i s

namespace HasRadiusLimits

variable (h : HasRadiusLimits C A)
include h

theorem finite_iff (i : Fin (n + 1)) :
    (∃ r o, FiniteDiskLimit C A i r o) ↔
      ¬Tendsto (fun k => ((C k).disk i).radius) atTop atTop :=
  ⟨fun ⟨_, _, hf⟩ => hf.not_tendsto_radius_atTop,
    fun hn => (h i).resolve_right fun ⟨_, hd⟩ => hn hd.tendsto_radius⟩

end HasRadiusLimits

theorem HasAxialLimit.exists_radiusLimits_subseq (h : HasAxialLimit C A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ HasRadiusLimits (C ∘ φ) A := by
  obtain ⟨Y, φ, hφ, ht⟩ := SeqCompactSpace.tendsto_subseq
    (fun (k : ℕ) (i : Fin (n + 1)) => (y ((C k).disk i).center : EReal))
  refine ⟨φ, hφ, fun i => ?_⟩
  have hi : Tendsto (fun k => (y (((C ∘ φ) k).disk i).center : EReal)) atTop (𝓝 (Y i)) :=
    tendsto_pi_nhds.mp ht i
  generalize Y i = z at hi
  cases z with
  | bot =>
    exact Or.inr ⟨upper, (h.subseq hφ).divergentDiskLimit_of_tendsto_height i upper
      (EReal.tendsto_coe_nhds_bot_iff.mp hi)⟩
  | coe a =>
    exact Or.inl ⟨_, _, (h.subseq hφ).finiteDiskLimit_of_tendsto_y_center i
      (EReal.tendsto_coe.mp hi)⟩
  | top =>
    exact Or.inr ⟨lower, (h.subseq hφ).divergentDiskLimit_of_tendsto_height i lower
      (tendsto_neg_atBot_iff.mpr (EReal.tendsto_coe_nhds_top_iff.mp hi))⟩

end DiskChain
end DelaunayStretch
