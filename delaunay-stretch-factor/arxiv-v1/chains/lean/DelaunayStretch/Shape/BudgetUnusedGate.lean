module

public import DelaunayStretch.Shape.BudgetPurePrefixes

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Ladder Side
open scoped Topology

variable {m n : ℕ} {C : DiskChain n} {marks : Finset (Fin (n + 1))} {j : Fin n}
  {T : Type*} [TopologicalSpace T] [Zero T] {M : C.Motion T} {t : T}

namespace Motion

def RigidOffGate (M : C.Motion T) (t : T) (j : Fin n) : Prop :=
  ∀ i, i ≠ j.castSucc → i ≠ j.succ → ∃ e, M.RigidAt t i e

namespace RigidOffGate

variable (hr : M.RigidOffGate t j)
include hr

theorem preservesMarks (hb : C.Admissible m marks) (h₁ : j.castSucc ∉ marks)
    (h₂ : j.succ ∉ marks) : M.PreservesMarks t marks :=
  M.preservesMarks_of_rigid hb fun i hi =>
    hr i (fun he => h₁ (he ▸ hi)) (fun he => h₂ (he ▸ hi))

theorem chain_admissible (hb : C.Admissible m marks) (h₁ : j.castSucc ∉ marks)
    (h₂ : j.succ ∉ marks) (ha : M.Admissible t) :
    (M.chain ha).Admissible m marks :=
  (M.chain_admissible_iff ha hb).mpr (hr.preservesMarks hb h₁ h₂)

theorem agreeOffGate (ha : M.Admissible t) : AgreeOffGate C.weight (M.weight t) j :=
  M.agreeOffGate_of_rigid ha hr

end RigidOffGate
end Motion

namespace HasPureLabels

variable (h : C.HasPureLabels)
include h

theorem critical_rail (i : Fin (n + 1)) (s : Side) : Critical C.weight (.rail i s) :=
  C.critical_rails_iff_pure_labels.mpr h i s

theorem hasPureLabels_iff_throughLength_sub {D : DiskChain n}
    (he : AgreeOffGate C.weight D.weight j) :
    D.HasPureLabels ↔ ∀ s, throughLength D.weight j s - throughLength C.weight j s = D.P - C.P := by
  rw [D.hasPureLabels_iff_active_purePaths]
  apply forall_congr'
  intro s
  rw [(h.active_purePath s).active_iff, pathIncrement_purePath he]
  rfl

variable {l : Filter T} (hn : ¬ Critical C.weight (.rung j)) (hl : l ≤ 𝓝 0)
  (ha : ∀ᶠ t in l, M.Admissible t) (hr : ∀ᶠ t in l, M.RigidOffGate t j)
include hn hl ha hr

theorem eventuallyEq_P_sub_of_unused_gate :
    (fun t => M.P t - C.P) =ᶠ[l] fun t =>
      min (M.throughIncrement t j upper) (M.throughIncrement t j lower) :=
  Ladder.eventuallyEq_P_sub_of_unused_gate (M.tendsto_weight_of_admissible hl ha)
    C.weight_nonneg (M.eventually_weight_nonneg ha) hn (h.critical_rail j.castSucc)
    ((hr.and ha).mono fun _ ht => ht.1.agreeOffGate ht.2)

end HasPureLabels

namespace IsBudgetMaximizer

variable (h : C.IsBudgetMaximizer m marks) {l : Filter T}
  (hn : ¬ Critical C.weight (.rung j)) (hl : l ≤ 𝓝 0)
  (ha : ∀ᶠ t in l, M.Admissible t) (hr : ∀ᶠ t in l, M.RigidOffGate t j)
  (h₁ : j.castSucc ∉ marks) (h₂ : j.succ ∉ marks)
include h hn hl ha hr h₁ h₂

theorem eventually_throughIncrement_cases :
    ∀ᶠ t in l, (∃ s, M.throughIncrement t j s < B_m m * (M.span t - C.L)) ∨
      ∀ s, M.throughIncrement t j s = B_m m * (M.span t - C.L) := by
  filter_upwards [h.pure_labels.eventuallyEq_P_sub_of_unused_gate hn hl ha hr, ha, hr]
    with t hp ht he
  have hd := he.chain_admissible h.admissible h₁ h₂ ht
  rcases (h.P_sub_P_le hd).lt_or_eq with hlt | heq
  · left
    rw [M.chain_P, M.chain_L, hp] at hlt
    rcases min_lt_iff.mp hlt with hu | hlower
    · exact ⟨upper, hu⟩
    · exact ⟨lower, hlower⟩
  · right
    have hm := (h.competitor_iff hd).mpr heq
    have hw : AgreeOffGate C.weight (M.chain ht).weight j := by
      rw [M.chain_weight]
      exact he.agreeOffGate ht
    have hs := (h.pure_labels.hasPureLabels_iff_throughLength_sub hw).mp hm.pure_labels
    simpa only [M.chain_weight, M.chain_L, Motion.throughIncrement] using
      fun s => (hs s).trans heq

theorem eventually_throughIncrement_nonpos (s : Side) (hL : ∀ᶠ t in l, M.span t = C.L)
    (hs : ∀ᶠ t in l, M.throughIncrement t j s = 0) :
    ∀ᶠ t in l, M.throughIncrement t j s.opposite ≤ 0 := by
  filter_upwards [h.eventually_throughIncrement_cases hn hl ha hr h₁ h₂, hL, hs] with t ht he hz
  rw [he, sub_self, mul_zero] at ht
  rcases ht with ⟨u, hu⟩ | hu
  · rcases u.eq_or_eq_opposite s with rfl | rfl
    · exact (hu.ne hz).elim
    · exact hu.le
  · exact (hu _).le

theorem isMaxFilter_throughLength (s : Side) (hL : ∀ᶠ t in l, M.span t = C.L)
    (hs : ∀ᶠ t in l, throughLength (M.weight t) j s = throughLength C.weight j s) :
    IsMaxFilter (fun t => throughLength (M.weight t) j s.opposite) l 0 := by
  simp only [IsMaxFilter, M.weight_zero]
  exact (h.eventually_throughIncrement_nonpos hn hl ha hr h₁ h₂ s hL
    (hs.mono fun _ ht => sub_eq_zero.mpr ht)).mono fun _ ht => sub_nonpos.mp ht

theorem isMinFilter_span_of_throughIncrement_nonneg
    (h₀ : ∀ᶠ t in l, ∀ s, 0 ≤ M.throughIncrement t j s) : IsMinFilter M.span l 0 := by
  unfold IsMinFilter
  filter_upwards [h.eventually_throughIncrement_cases hn hl ha hr h₁ h₂, h₀] with t ht hz
  rw [M.span_zero, ← sub_nonneg, ← mul_nonneg_iff_of_pos_left (B_m_pos h.one_le_budget)]
  rcases ht with ⟨s, hs⟩ | he
  · exact (hz s).trans hs.le
  · exact (hz upper).trans_eq (he upper)

theorem isMinFilter_span_of_fixed_throughLengths
    (h₀ : ∀ᶠ t in l, ∀ s, throughLength (M.weight t) j s = throughLength C.weight j s) :
    IsMinFilter M.span l 0 :=
  h.isMinFilter_span_of_throughIncrement_nonneg hn hl ha hr h₁ h₂
    (h₀.mono fun _ ht s => (sub_eq_zero.mpr (ht s)).ge)

end IsBudgetMaximizer
end DelaunayStretch.DiskChain
