module

public import DelaunayStretch.Shape.BudgetMerge

@[expose] public noncomputable section

namespace DelaunayStretch
open Ladder Side

variable {m n r k : ℕ}

namespace DiskChain
variable {marks : Finset (Fin (n + 1))}

namespace WeakChain
variable {W : WeakChain n} {V : WeakChain r}

theorem DeletesTo.exists_eligible_embedding (h : W.DeletesTo V)
    (hd : StrictMono fun i => x (W.disk i).center) :
    ∃ d : Fin (r + 1) → Fin (n + 1), StrictMono d ∧ V.disk = W.disk ∘ d ∧
      d 0 = 0 ∧ d (Fin.last r) = Fin.last n ∧ ∀ i, V.Eligible i ↔ W.Eligible (d i) := by
  obtain ⟨d, hmono, he, hp, _⟩ := h.exists_disk_embedding
  have hinj : Function.Injective W.disk := fun _ _ e =>
    hd.injective (congrArg (fun D : Disk => x D.center) e)
  have h₀ : d 0 = 0 := hinj ((congrFun he 0).symm.trans h.end_disks.1)
  have h₁ : d (Fin.last r) = Fin.last n :=
    hinj ((congrFun he (Fin.last r)).symm.trans h.end_disks.2)
  refine ⟨d, hmono, he, h₀, h₁, fun i => ?_⟩
  have hfirst : d i = 0 ↔ i = 0 := by rw [← h₀, hmono.injective.eq_iff]
  have hlast : d i = Fin.last n ↔ i = Fin.last r := by rw [← h₁, hmono.injective.eq_iff]
  simp only [Eligible, ne_eq, hfirst, hlast, formalChord, (hp i upper).1, (hp i lower).1,
    (hp i upper).2.1, (hp i lower).2.1]

theorem DeletesTo.exists_admissible (h : W.DeletesTo V)
    (hd : StrictMono fun i => x (W.disk i).center) (ha : W.Admissible m marks) :
    ∃ kept, V.Admissible m kept ∧ keptᶜ.card ≤ marksᶜ.card ∧ kept.card ≤ marks.card ∧
      ∀ i, i ∈ kept ↔ ∀ j, W.disk j = V.disk i → j ∈ marks := by
  obtain ⟨d, hmono, he, _, _, hel⟩ := h.exists_eligible_embedding hd
  let kept := Finset.univ.filter fun i => d i ∈ marks
  have hmem (i) : d i ∈ marks ↔ i ∈ kept := by simp [kept]
  obtain ⟨ho, hm⟩ := mark_counts_le_of_injective hmono.injective hmem
  refine ⟨kept, ⟨fun i hi => (hel i).mpr (ha.eligible _ ((hmem i).mpr hi)),
    ho.trans ha.ordinary, hm.trans ha.marked⟩, ho, hm, fun i => ?_⟩
  rw [← hmem, he, Function.comp_apply]
  refine ⟨fun hi j hj => ?_, fun hall => hall (d i) rfl⟩
  have hji : j = d i := hd.injective (congrArg (fun D : Disk => x D.center) hj)
  exact hji.symm ▸ hi

namespace Admissible
variable (ha : W.Admissible m marks)
include ha

theorem exists_strict_recovery :
    ∃ r ≤ n, ∃ (D : DiskChain r) (kept : Finset (Fin (r + 1))),
      D.IsNormalized ∧ D.Admissible m kept ∧ W.P ≤ D.P ∧
      (r = n ↔ StrictMono (fun i => x (W.disk i).center) ∧
        StrictMono (fun l => x (W.contact l))) ∧
      (∀ s, ∑ i, D.rail i s = ∑ i, W.rail i s) ∧
      keptᶜ.card ≤ marksᶜ.card ∧ kept.card ≤ marks.card ∧
      Set.range D.disk ⊆ Set.range W.disk ∧
      ∀ i, i ∈ kept ↔ ∀ j, W.disk j = D.disk i → j ∈ marks := by
  obtain ⟨k, V, hm, hd⟩ := W.exists_mergesTo_strict
  obtain ⟨merged, hV, ho, hb, hall⟩ := hm.exists_admissible ha
  obtain ⟨r, U, hr, hc⟩ := V.exists_deletesTo_strict hd
  obtain ⟨kept, hU, ho', hb', hkeep⟩ := hr.exists_admissible hd hV
  have hd' := hr.strictMono_centers hd
  have hsub : Set.range U.disk ⊆ Set.range W.disk := by
    rw [← hm.range_disk, hr.range_disk hd hc]
    exact Set.image_subset_range _ _
  exact ⟨r, hr.count_le.trans hm.count_le, U.chain hd' hc, kept,
    U.chain_isNormalized hd' hc, (U.chain_admissible_iff hd' hc).mpr hU,
    (hm.P_le.trans hr.P_le).trans_eq (U.chain_P hd' hc).symm,
    hm.count_eq_iff_of_deletesTo hd hr hc, fun s => (hr.sum_rail s).trans (hm.sum_rail s),
    ho'.trans ho, hb'.trans hb, hsub, fun i => (hkeep i).trans (hall (U.disk i))⟩

theorem P_le_cappedBudget (hk : n + 1 ≤ k) : W.P ≤ cappedBudget m k := by
  obtain ⟨r, hr, D, _, hD, hadm, hp, _⟩ := ha.exists_strict_recovery
  have h := hadm.P_le_cappedBudget_mul_L ((Nat.succ_le_succ hr).trans hk)
  rw [hD.L_eq_one, mul_one] at h
  exact hp.trans h

theorem P_le_B_m : W.P ≤ B_m m :=
  (ha.P_le_cappedBudget le_rfl).trans (cappedBudget_le_B_m m _)

theorem strict_orders_of_le_P (hcap : n + 1 ≤ budgetCap m) (hp : B_m m ≤ W.P) :
    StrictMono (fun i => x (W.disk i).center) ∧ StrictMono (fun l => x (W.contact l)) := by
  obtain ⟨r, hr, D, _, hD, hadm, hle, hcount, _⟩ := ha.exists_strict_recovery
  have hmin : budgetCap m ≤ r + 1 := hadm.budgetCap_le_count (by
    rw [hD.L_eq_one, div_one]
    exact hp.trans hle)
  exact hcount.mp (hr.antisymm (Nat.le_of_succ_le_succ (hcap.trans hmin)))

theorem attains (hcap : n + 1 ≤ budgetCap m) (hp : B_m m ≤ W.P) :
    ∃ D : DiskChain n, D.IsNormalized ∧ D.Admissible m marks ∧ D.disk = W.disk ∧
      D.pos = W.pos ∧ D.P / D.L = B_m m := by
  obtain ⟨hd, hc⟩ := ha.strict_orders_of_le_P hcap hp
  refine ⟨W.chain hd hc, W.chain_isNormalized hd hc,
    (W.chain_admissible_iff hd hc).mpr ha, rfl, rfl, ?_⟩
  rw [chain_P, chain_L, div_one]
  exact ha.P_le_B_m.antisymm hp

end Admissible
end WeakChain

variable {C : ℕ → DiskChain n} {A : AxialData n} {O : Fin (n + 1) → Disk} {p : Tag n → Pt}

theorem HasEndpointLimits.budget_attains (h : HasEndpointLimits C A O p)
    (hC : IsBudgetMaximizing C m marks) :
    ∃ D : DiskChain n, D.IsNormalized ∧ D.Admissible m marks ∧ D.disk = O ∧ D.pos = p ∧
      D.contact = (fun l => !₂[A.contact l, 0]) ∧ D.weight = formalWeight O p ∧
      D.P / D.L = B_m m := by
  have ha := h.weakChain_admissible hC.admissible
  obtain ⟨D, hD, hadm, hd, he, hr⟩ :=
    ha.attains hC.count_eq_budgetCap.le (h.P_eq_B_m hC).ge
  rw [h.weakChain_disk] at hd
  rw [h.weakChain_pos] at he
  refine ⟨D, hD, hadm, hd, he, ?_, ?_, hr⟩
  · rw [← formalContact_eq_contact, he, h.formalContact_eq]
  · rw [← formalWeight_eq_weight, hd, he]

theorem IsBudgetMaximizing.exists_attaining_subseq (hC : IsBudgetMaximizing C m marks)
    (hn : 0 < n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (A : AxialData n) (D : DiskChain n), D.IsNormalized ∧
      D.Admissible m marks ∧ D.P / D.L = B_m m ∧ HasEndpointLimits (C ∘ φ) A D.disk D.pos := by
  obtain ⟨φ, hφ, hC', A, O, p, h, _⟩ := hC.exists_ladder_subseq hn
  obtain ⟨D, hD, ha, hd, he, _, _, hr⟩ := h.budget_attains hC'
  refine ⟨φ, hφ, A, D, hD, ha, hr, ?_⟩
  rw [hd, he]
  exact h

theorem exists_attaining_at_budgetCap (hm : 1 ≤ m) (hcap : n + 1 = budgetCap m) :
    ∃ (D : DiskChain n) (marks : Finset (Fin (n + 1))), D.IsNormalized ∧
      D.Admissible m marks ∧ D.P / D.L = B_m m := by
  cases n with
  | zero =>
    refine ⟨unitDiameter.normalized, ∅, unitDiameter.isNormalized_normalized,
      unitDiameter.normalized.admissible_empty.mono hm, ?_⟩
    rw [normalized_ratio, unitDiameter_P, unitDiameter_L, ← cappedBudget_one hm,
      cappedBudget_eq_B_m_iff.mpr hcap.ge]
  | succ n =>
    obtain ⟨C, marks, hC⟩ := exists_normalized_budget_maximizing hm hcap
    obtain ⟨_, _, _, D, hD, ha, hr, _⟩ := hC.exists_attaining_subseq (Nat.succ_pos n)
    exact ⟨D, marks, hD, ha, hr⟩

end DiskChain

theorem budgetCap_pos (hm : 1 ≤ m) : 0 < budgetCap m := by
  apply cappedBudget_lt_B_m_iff.mp
  rw [cappedBudget_zero]
  exact (R_n_pos hm).trans_le (R_n_le_B_m hm)

end DelaunayStretch
