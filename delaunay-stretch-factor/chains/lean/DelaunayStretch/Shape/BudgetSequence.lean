module

public import DelaunayStretch.Shape.BudgetDetour
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Bases

@[expose] public noncomputable section

namespace DelaunayStretch.DiskChain
open Filter Set
open scoped Topology

variable {m n : ℕ} {marks : Finset (Fin (n + 1))}

theorem normalized_normal (C : DiskChain n) (l : Fin (n + 2)) :
    C.normalized.normal l = C.normal l := by
  have scale (a b : ℝ) : (!₂[C.L⁻¹ * a, C.L⁻¹ * b] : Pt) = C.L⁻¹ • !₂[a, b] :=
    PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  simp only [normal, C.normalized_g, C.normalized_pos, C.y_normalizePoint, C.x_normalizePoint,
    ← mul_sub, sub_sub_sub_cancel_right, scale, smul_smul, mul_inv_rev, inv_inv,
    mul_assoc, mul_inv_cancel₀ C.L_pos.ne', mul_one]

theorem eligible_normalized_iff (C : DiskChain n) (i : Fin (n + 1)) :
    C.normalized.Eligible i ↔ C.Eligible i := by
  rw [Eligible, Eligible, C.normalized_normal, C.normalized_normal, C.normalized_h,
    C.normalized_h, mul_right_inj' (inv_pos.mpr C.L_pos).ne']

theorem admissible_normalized_iff (C : DiskChain n) :
    C.normalized.Admissible m marks ↔ C.Admissible m marks :=
  ⟨fun h => ⟨fun i hi => (C.eligible_normalized_iff i).mp (h.eligible i hi), h.ordinary, h.marked⟩,
   fun h => ⟨fun i hi => (C.eligible_normalized_iff i).mpr (h.eligible i hi), h.ordinary, h.marked⟩⟩

theorem Admissible.normalized {C : DiskChain n} (ha : C.Admissible m marks) :
    C.normalized.Admissible m marks :=
  C.admissible_normalized_iff.mpr ha

structure IsBudgetMaximizing (C : ℕ → DiskChain n) (m : ℕ)
    (marks : Finset (Fin (n + 1))) : Prop where
  normalized : ∀ k, (C k).IsNormalized
  admissible : ∀ k, (C k).Admissible m marks
  above : ∀ k, cappedBudget m n < (C k).P
  monotone_P : Monotone fun k => (C k).P
  tendsto_P : Tendsto (fun k => (C k).P) atTop (𝓝 (B_m m))

variable {C : ℕ → DiskChain n} {A : AxialData n} {φ : ℕ → ℕ}

namespace IsBudgetMaximizing

variable (hC : IsBudgetMaximizing C m marks)
include hC

theorem P_le_B_m (k : ℕ) : (C k).P ≤ B_m m := by
  simpa only [(hC.normalized k).L_eq_one, mul_one] using (hC.admissible k).P_le_B_m_mul_L

theorem gap : cappedBudget m n < B_m m :=
  (hC.above 0).trans_le (hC.P_le_B_m 0)

theorem count_eq_budgetCap : n + 1 = budgetCap m := by
  refine le_antisymm (cappedBudget_lt_B_m_iff.mp hC.gap) (cappedBudget_eq_B_m_iff.mp ?_)
  refine (cappedBudget_le_B_m m _).antisymm (le_of_tendsto' hC.tendsto_P fun k => ?_)
  simpa only [(hC.normalized k).L_eq_one, mul_one] using
    (hC.admissible k).P_le_cappedBudget_mul_L le_rfl

theorem subseq (hφ : StrictMono φ) : IsBudgetMaximizing (C ∘ φ) m marks :=
  ⟨fun k => hC.normalized (φ k), fun k => hC.admissible (φ k), fun k => hC.above (φ k),
    hC.monotone_P.comp hφ.monotone, hC.tendsto_P.comp hφ.tendsto_atTop⟩

theorem exists_limits_subseq :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : AxialData n,
      IsBudgetMaximizing (C ∘ φ) m marks ∧ HasAxialLimit (C ∘ φ) A ∧ HasRadiusLimits (C ∘ φ) A := by
  obtain ⟨ψ, hψ, A, hA⟩ := exists_axialLimit_subseq hC.normalized
  obtain ⟨χ, hχ, hR⟩ := hA.exists_radiusLimits_subseq
  exact ⟨ψ ∘ χ, hψ.comp hχ, A, hC.subseq (hψ.comp hχ), hA.subseq hχ, hR⟩

end IsBudgetMaximizing

theorem exists_fixed_marks_subseq (M : ℕ → Finset (Fin (n + 1))) :
    ∃ marks, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, M (φ k) = marks := by
  have hf : ∃ᶠ k in atTop, ∃ marks, M k = marks :=
    (Eventually.of_forall fun k => ⟨M k, rfl⟩).frequently
  obtain ⟨marks, hm⟩ := frequently_exists.mp hf
  exact ⟨marks, extraction_of_frequently_atTop hm⟩

theorem exists_normalized_budget_maximizing (hm : 1 ≤ m) (hcap : n + 1 = budgetCap m) :
    ∃ (C : ℕ → DiskChain n) (marks : Finset (Fin (n + 1))), IsBudgetMaximizing C m marks := by
  obtain ⟨D, M, ha, hb, hmono, ht⟩ := exists_budget_maximizing hm hcap
  obtain ⟨marks, φ, hφ, hfix⟩ := exists_fixed_marks_subseq M
  refine ⟨fun k => (D (φ k)).normalized, marks, fun k => (D (φ k)).isNormalized_normalized,
    ?_, ?_, ?_, ?_⟩
  · intro k
    rw [← hfix k]
    exact (ha (φ k)).normalized
  · exact fun k => (hb (φ k)).trans_eq (D (φ k)).normalized_P.symm
  · simpa only [normalized_P, Function.comp_def] using hmono.comp hφ.monotone
  · simpa only [normalized_P, Function.comp_def] using ht.comp hφ.tendsto_atTop

namespace IsBudgetMaximizing

variable (hC : IsBudgetMaximizing C m marks) (hA : HasAxialLimit C A)
  {j : Fin n} {s : Side} {p : Pt} {t : ℝ}
include hC hA

theorem B_m_le_endpointDetour
    (hp : MapClusterPt p atTop (fun k => (C k).pos (.gate j s))) :
    B_m m ≤ cappedBudget m n *
      endpointDetour (A.contact j.castSucc.castSucc) (A.contact j.succ.succ) p := by
  obtain ⟨φ, hφ, ht⟩ := hp.tendsto_subseq
  have hd := (hA.subseq hφ).tendsto_brokenLength_update_contact j ht
  refine le_of_tendsto_of_tendsto' (hC.subseq hφ).tendsto_P (hd.const_mul _) fun k => ?_
  have hz := (C (φ k)).update_contact_mem_fixedVisits j s
  exact (hC.admissible (φ k)).detour_inequality hz.1 ⟨j, (C (φ k)).fixed_mem_endpointVisits hz⟩

theorem one_lt_endpointDetour
    (hp : MapClusterPt p atTop (fun k => (C k).pos (.gate j s))) :
    1 < endpointDetour (A.contact j.castSucc.castSucc) (A.contact j.succ.succ) p := by
  have h := hC.gap.trans_le (hC.B_m_le_endpointDetour hA hp)
  exact lt_of_not_ge fun he => h.not_ge (mul_le_of_le_one_right (cappedBudget_nonneg m n) he)

theorem endpoint_limit_notMem
    (hp : MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (.gate j s))) :
    t ∉ Icc (A.contact j.castSucc.castSucc) (A.contact j.succ.succ) := by
  have ho := hA.contact_neighbors j
  exact fun ht => (hC.one_lt_endpointDetour hA hp).ne'
    ((endpointDetour_eq_one_iff (ho.1.trans ho.2)).mpr ht)

theorem endpoint_limit_cases
    (hp : MapClusterPt (!₂[t, 0] : Pt) atTop (fun k => (C k).pos (.gate j s))) :
    t < A.contact j.castSucc.castSucc ∨ A.contact j.succ.succ < t :=
  or_iff_not_imp_left.mpr fun hl => lt_of_not_ge fun hr =>
    hC.endpoint_limit_notMem hA hp ⟨le_of_not_gt hl, hr⟩

end IsBudgetMaximizing
end DelaunayStretch.DiskChain
