import DelaunayChains.SaturatedGates.BlockPerturbation
import DelaunayChains.SaturatedGates.BlockSums

noncomputable section
namespace DelaunayChains.SaturatedGates

theorem eq_of_tight_abs {x y z r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r)
    (hz : |z| = r) (hs : z ∈ openSegment ℝ x y) : x = z ∧ y = z := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := hs
  have hsum : a * x + b * y = a * z + b * z := by
    rw [← add_mul, hab, one_mul]
    exact he
  rw [abs_le] at hx hy
  refine And.imp (mul_left_cancel₀ ha.ne') (mul_left_cancel₀ hb.ne') ?_
  rcases eq_or_eq_neg_of_abs_eq hz with h | h <;> rw [h] at hsum ⊢
  · exact (add_eq_add_iff_eq_and_eq (mul_le_mul_of_nonneg_left hx.2 ha.le)
      (mul_le_mul_of_nonneg_left hy.2 hb.le)).mp hsum
  · exact ((add_eq_add_iff_eq_and_eq (mul_le_mul_of_nonneg_left hx.1 ha.le)
      (mul_le_mul_of_nonneg_left hy.1 hb.le)).mp hsum.symm).imp Eq.symm Eq.symm

variable {n : ℕ} {C : DiskChain n} {x y : Fin (n + 1) → ℝ}

theorem eq_of_tight_box (hx : x ∈ balancePolytope (railMean C) C.h)
    (hy : y ∈ balancePolytope (railMean C) C.h)
    (hs : railImbalance C ∈ openSegment ℝ x y) {i : Fin (n + 1)} (hi : ¬StrictBox C i) :
    x i = railImbalance C i ∧ y i = railImbalance C i := by
  have ht : |railImbalance C i| = railMean C i :=
    le_antisymm (abs_railImbalance_le C i) (le_of_not_gt hi)
  obtain ⟨a, b, ha, hb, hab, he⟩ := hs
  exact eq_of_tight_abs (hx.1 i) (hy.1 i) ht ⟨a, b, ha, hb, hab, congrFun he i⟩

theorem IsCut.partialSum_eq {k : Fin (n + 2)} (hk : IsCut C k)
    (hx : x ∈ balancePolytope (railMean C) C.h)
    (hy : y ∈ balancePolytope (railMean C) C.h)
    (hs : railImbalance C ∈ openSegment ℝ x y) :
    Fin.partialSum x k = Fin.partialSum (railImbalance C) k ∧
    Fin.partialSum y k = Fin.partialSum (railImbalance C) k := by
  obtain ⟨a, b, ha, hb, hab, he⟩ := hs
  cases k using Fin.cases with
  | zero => simp
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp [← he, partialSum_smul_add, hx.2.2, hy.2.2]
    | cast j =>
      have ht := (hk.resolve_left (Fin.succ_pos _).ne').resolve_left j.succ.castSucc_lt_last.ne
      refine eq_of_tight_abs (hx.2.1 j) (hy.2.1 j) ?_ ⟨a, b, ha, hb, hab, ?_⟩
      · rw [partialSum_railImbalance, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
          ht, DiskChain.h]
      · rw [← he, partialSum_smul_add, smul_eq_mul, smul_eq_mul]

theorem BlockCondition.eq_of_tight_constraints (hb : BlockCondition C)
    (hbox : ∀ i, ¬StrictBox C i → x i = railImbalance C i)
    (hcut : ∀ k, IsCut C k → Fin.partialSum x k = Fin.partialSum (railImbalance C) k) :
    x = railImbalance C := by
  funext i
  by_cases hi : StrictBox C i
  · obtain ⟨p, q, hpq, hp, hq⟩ := disk_in_block C i
    refine eq_of_cut_sums_of_eq_except hp hq (hcut p hpq.left) (hcut q hpq.right) ?_
    intro j hpj hjq hji
    exact hbox j fun hj => hji (hb p q hpq ⟨hpj, hjq, hj⟩ ⟨hp, hq, hi⟩)
  · exact hbox i hi

theorem extremePoint_of_blockCondition (h : Balanced C) (hb : BlockCondition C) :
    railImbalance C ∈ (balancePolytope (railMean C) C.h).extremePoints ℝ := by
  refine mem_extremePoints.mpr ⟨(railImbalance_mem_iff C).mpr h, ?_⟩
  intro x hx y hy hs
  exact ⟨hb.eq_of_tight_constraints (fun _ hi => (eq_of_tight_box hx hy hs hi).1)
      (fun _ hk => (hk.partialSum_eq hx hy hs).1),
    hb.eq_of_tight_constraints (fun _ hi => (eq_of_tight_box hx hy hs hi).2)
      (fun _ hk => (hk.partialSum_eq hx hy hs).2)⟩

theorem Balanced.extremePoint_iff_blockCondition (h : Balanced C) :
    railImbalance C ∈ (balancePolytope (railMean C) C.h).extremePoints ℝ ↔
      BlockCondition C :=
  ⟨blockCondition_of_extremePoint, extremePoint_of_blockCondition h⟩

end DelaunayChains.SaturatedGates
