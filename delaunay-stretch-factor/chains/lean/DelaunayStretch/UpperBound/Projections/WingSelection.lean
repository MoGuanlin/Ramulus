module

public import DelaunayStretch.UpperBound.Projections.AlignedMotion
import Mathlib.Order.Minimal

@[expose] public noncomputable section

namespace DelaunayStretch.UpperClosure
open SignedCircleCosts Real Set Side

variable {n : ℕ} {A : DiskChain n} {i j c : Fin (n + 1)}
  {m : ℕ} {marks : Finset (Fin (n + 1))}

def TwoAcuteContraction (A : DiskChain n) : Prop :=
  ∀ (k : Fin n) ⦃b a φ : ℝ⦄,
    GateAt A k.castSucc.succ (A.disk k.castSucc) b φ →
    GateAt A k.castSucc.succ (A.disk k.succ) a φ →
    π - b < π / 2 → a < π / 2 →
      (A.rail k.castSucc upper = 0 ∨ A.rail k.castSucc lower = 0) ∧
        A.h k.castSucc.castSucc < 2 * A.h k.castSucc.succ / 3 ∨
      (A.rail k.succ upper = 0 ∨ A.rail k.succ lower = 0) ∧
        A.h k.succ.succ < 2 * A.h k.castSucc.succ / 3

theorem TwoAcuteContraction.adjacent (h : TwoAcuteContraction A) (k : Fin n) :
    LeftWingDisk A k.castSucc ∨ RightWingDisk A k.succ := by
  apply (adjacent_wingDisk_iff A k).mpr
  intro hm
  obtain ⟨b, a, φ, gl, gr⟩ := exists_adjacent_gates A k
  obtain ⟨hl, hr⟩ := (gl.two_acute_iff gr).mpr hm
  exact (h k gl gr hl hr).imp (fun t => ⟨t.1, t.2.le⟩) (fun t => ⟨t.1, t.2.le⟩)

theorem TwoAcuteContraction.right_of_not_left (h : TwoAcuteContraction A)
    (hi : ¬ LeftWingDisk A i) (hij : i < j) : RightWingDisk A j := by
  induction j using Fin.induction with
  | zero => exact ((Fin.zero_le i).not_gt hij).elim
  | succ k ih =>
    apply (h.adjacent k).resolve_left
    rcases (Fin.le_castSucc_iff.mpr hij).eq_or_lt with he | hl
    · exact he ▸ hi
    · exact fun hk => hk.width_lt.asymm (ih hl).width_lt

theorem TwoAcuteContraction.left_of_not_right (h : TwoAcuteContraction A)
    (hj : ¬ RightWingDisk A j) (hij : i < j) : LeftWingDisk A i :=
  by_contra fun hi => hj (h.right_of_not_left hi hij)

structure WingCenter (A : DiskChain n) (c : Fin (n + 1)) : Prop where
  left : ∀ i, i < c → LeftWingDisk A i
  right : ∀ i, c < i → RightWingDisk A i

theorem not_right_first (A : DiskChain n) : ¬ RightWingDisk A 0 := by
  intro hr
  exact (levelWidth_nonneg A _).not_gt (hr.width_lt.trans_eq (by simp [DiskChain.h]))

theorem not_left_last (A : DiskChain n) : ¬ LeftWingDisk A (Fin.last n) := by
  intro hl
  exact (levelWidth_nonneg A _).not_gt (hl.width_lt.trans_eq (by simp [DiskChain.h]))

theorem TwoAcuteContraction.exists_center (h : TwoAcuteContraction A) :
    ∃ c, WingCenter A c ∧ ¬ LeftWingDisk A c := by
  obtain ⟨c, hc⟩ := exists_minimal_of_wellFoundedLT (fun i => ¬ LeftWingDisk A i)
    ⟨Fin.last n, not_left_last A⟩
  exact ⟨c, ⟨fun _ hi => by_contra fun hn => hc.not_lt hn hi,
    fun _ hi => h.right_of_not_left hc.prop hi⟩, hc.prop⟩

theorem TwoAcuteContraction.center_of_failure (h : TwoAcuteContraction A)
    (hl : ¬ LeftWingDisk A c) (hr : ¬ RightWingDisk A c) : WingCenter A c :=
  ⟨fun _ hi => h.left_of_not_right hr hi, fun _ hi => h.right_of_not_left hl hi⟩

theorem TwoAcuteContraction.center_of_tie (h : TwoAcuteContraction A)
    (hw : A.h c.castSucc = A.h c.succ) : WingCenter A c :=
  h.center_of_failure (fun hl => hl.width_lt.ne hw) (fun hr => hr.width_lt.ne hw.symm)

namespace WingCenter

variable (hc : WingCenter A c)
include hc

theorem eq_of_tie (hw : A.h i.castSucc = A.h i.succ) : c = i := by
  rcases lt_trichotomy i c with hi | hi | hi
  · exact ((hc.left i hi).width_lt.ne hw).elim
  · exact hi.symm
  · exact ((hc.right i hi).width_lt.ne hw.symm).elim

theorem marks_subset (ha : A.Admissible m marks) : marks ⊆ {c} := by
  intro i hi
  exact Finset.mem_singleton.mpr (hc.eq_of_tie (ha.eligible i hi).2.2.1).symm

theorem increasing : StrictMonoOn A.h (Iio c.succ) :=
  strictMonoOn_left_widths fun i hi => (hc.left i (Fin.succ_lt_succ_iff.mp hi)).width_lt

theorem decreasing : StrictAntiOn A.h (Ioi c.castSucc) :=
  strictAntiOn_right_widths fun i hi => (hc.right i (Fin.castSucc_lt_castSucc_iff.mp hi)).width_lt

theorem max_width_iff (j : Fin (n + 2)) :
    (∀ k, A.h k ≤ A.h j) ↔
      j = c.castSucc ∧ A.h c.succ ≤ A.h c.castSucc ∨
      j = c.succ ∧ A.h c.castSucc ≤ A.h c.succ := by
  have hs := c.castSucc_lt_succ
  constructor
  · intro hm
    rcases j.succ_le_or_le_castSucc c with hj | hj
    · have he : c.succ = j := hj.eq_of_not_lt fun h =>
        (hm _).not_gt (hc.decreasing hs (hs.trans h) h)
      subst j
      exact .inr ⟨rfl, hm _⟩
    · have he : j = c.castSucc := hj.eq_of_not_lt fun h =>
        (hm _).not_gt (hc.increasing (h.trans hs) hs h)
      subst j
      exact .inl ⟨rfl, hm _⟩
  · have bound (k : Fin (n + 2)) : A.h k ≤ A.h c.castSucc ∨ A.h k ≤ A.h c.succ := by
      rcases k.succ_le_or_le_castSucc c with hk | hk
      · exact .inr (hc.decreasing.antitoneOn hs (hs.trans_le hk) hk)
      · exact .inl (hc.increasing.monotoneOn (hk.trans_lt hs) hs hk)
    rintro (⟨rfl, hw⟩ | ⟨rfl, hw⟩) k
    · exact (bound k).elim id (·.trans hw)
    · exact (bound k).elim (·.trans hw) id

end WingCenter

theorem TwoAcuteContraction.card_marks_le_one (h : TwoAcuteContraction A)
    (ha : A.Admissible m marks) : marks.card ≤ 1 := by
  obtain ⟨c, hc, _⟩ := h.exists_center
  simpa only [Finset.card_singleton] using Finset.card_le_card (hc.marks_subset ha)

theorem TwoAcuteContraction.peak_or_center (h : TwoAcuteContraction A) :
    (∃ k : Fin n, (∀ i, i ≤ k.castSucc → LeftWingDisk A i) ∧
      ∀ i, k.succ ≤ i → RightWingDisk A i) ∨
    ∃ c, WingCenter A c ∧ ¬ LeftWingDisk A c ∧ ¬ RightWingDisk A c := by
  obtain ⟨c, hc, hl⟩ := h.exists_center
  by_cases hr : RightWingDisk A c
  · have hne : c ≠ 0 := fun he => not_right_first A (he ▸ hr)
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hne
    refine .inl ⟨k, fun i hi => hc.left i (Fin.le_castSucc_iff.mp hi), ?_⟩
    intro i hi
    exact hi.eq_or_lt.elim (fun he => he ▸ hr) (hc.right i)
  · exact .inr ⟨c, hc, hl, hr⟩

variable {R : ODERootData} (C : UpperNumericCertificate R)
include C

theorem strict_chain_of_two_acute (hs : A.IsSigned) (h : TwoAcuteContraction A) :
    A.P < R.U_star * A.L := by
  rcases h.peak_or_center with ⟨k, hl, hr⟩ | ⟨c, hc, _, _⟩
  · exact strict_chain_of_peak C hs k hl hr
  · exact strict_chain_of_center C hs c hc.left hc.right

theorem budget_lt_of_maximizer (ha : A.Admissible m marks)
    (hmax : A.P / A.L = B_m m) (hend : A.d (Fin.last (n + 1)) = 0)
    (hg : ∀ j : Fin n, |A.d j.castSucc.succ| ≤ A.g j.castSucc.succ)
    (hs : ∀ j : Fin n, j.castSucc ∉ marks → j.succ ∉ marks →
      |A.d j.castSucc.succ| = A.g j.castSucc.succ)
    (h : TwoAcuteContraction A) : B_m m < R.U_star := by
  have signed := MarkReduction.isSigned_of_budget ha (h.card_marks_le_one ha) hmax hend hg hs
  rw [← hmax, div_lt_iff₀ A.L_pos]
  exact strict_chain_of_two_acute C signed h

end DelaunayStretch.UpperClosure
