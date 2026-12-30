module

public import DelaunayDirect.WeakPrice.Repair.Recovery

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair.Level

open Set

variable (l : Level) {n : ℕ} {a y : ℝ} {i : Fin n}

theorem exists_mem_gridInterval (hn : 0 < n)
    (hy : y ∈ Icc a (l.gridCoord a (Fin.last n))) : ∃ j : Fin n, y ∈ l.gridInterval a j := by
  induction n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n ih =>
    by_cases h : a + n * l.h ≤ y
    · exact ⟨Fin.last n, h, hy.2⟩
    have hn' : 0 < n := Nat.pos_of_ne_zero (by
      intro hz
      apply h
      simpa [hz] using hy.1)
    obtain ⟨j, hj⟩ := ih hn' ⟨hy.1, le_of_not_ge h⟩
    exact ⟨j.castSucc, hj⟩

def gridParam (a : ℝ) (i : Fin n) (y : ℝ) := (y - l.gridCoord a i.castSucc) / l.h

theorem gridParam_mem (hy : y ∈ l.gridInterval a i) : l.gridParam a i y ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hy.1) l.h_pos.le, (div_le_one l.h_pos).mpr
    ((sub_le_sub hy.2 le_rfl).trans_eq (l.gridCoord_succ_sub a i))⟩

def gridBlend (a : ℝ) (i : Fin n) (y : ℝ) (f : Bool → ℝ) :=
  (1 - l.gridParam a i y) * f false + l.gridParam a i y * f true

theorem gridBlend_mem (hy : y ∈ l.gridInterval a i) {s : Set ℝ} (hs : Convex ℝ s)
    {f : Bool → ℝ} (hf : ∀ b, f b ∈ s) : l.gridBlend a i y f ∈ s := by
  obtain ⟨h₀, h₁⟩ := l.gridParam_mem hy
  exact hs (hf false) (hf true) (sub_nonneg.mpr h₁) h₀ (sub_add_cancel _ _)

theorem hasDerivAt_gridBlend (a : ℝ) (i : Fin n) (f : Bool → ℝ) (y : ℝ) :
    HasDerivAt (fun t => l.gridBlend a i t f) ((f true - f false) / l.h) y := by
  have hd := ((hasDerivAt_id' y).sub_const (l.gridCoord a i.castSucc)).div_const l.h
  exact (((hd.const_sub 1).mul_const (f false)).add (hd.mul_const (f true))).congr_deriv
    (by ring)

theorem hasDerivAt_gridBlend_entries (a : ℝ) (i : Fin n) (y : ℝ)
    {f : ℝ → Bool → ℝ} {g : Bool → ℝ} {z : ℝ}
    (hd : ∀ b, HasDerivAt (fun t => f t b) (g b) z) :
    HasDerivAt (fun t => l.gridBlend a i y (f t)) (l.gridBlend a i y g) z :=
  ((hd false).const_mul _).add ((hd true).const_mul _)

theorem gridBlend_slope (a : ℝ) (i : Fin n) (y : ℝ) (f g : Bool → ℝ) :
    (l.gridBlend a i y f - l.gridBlend a i y g) / l.h =
      l.gridBlend a i y (fun b => (f b - g b) / l.h) := by
  unfold gridBlend
  ring

def gridHat (a : ℝ) (j : Fin (n + 1)) (y : ℝ) :=
  max (1 - |y - l.gridCoord a j| / l.h) 0

def gridInterp (a y : ℝ) (f : Fin (n + 1) → ℝ) := ∑ j, l.gridHat a j y * f j

private theorem gridHat_zero {j : Fin (n + 1)} (hd : l.h ≤ |y - l.gridCoord a j|) :
    l.gridHat a j y = 0 :=
  max_eq_right (sub_nonpos.mpr ((one_le_div l.h_pos).mpr hd))

private theorem gridCoord_sep (a : ℝ) {j k : Fin (n + 1)} (h : j < k) :
    l.gridCoord a j + l.h ≤ l.gridCoord a k := by
  have hc : (j.val : ℝ) + 1 ≤ k.val := by
    rw [← Nat.cast_add_one]
    exact Nat.cast_le.mpr h
  unfold gridCoord
  linarith only [mul_le_mul_of_nonneg_right hc l.h_pos.le]

theorem gridInterp_node (a : ℝ) (j : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    l.gridInterp a (l.gridCoord a j) f = f j := by
  rw [gridInterp, Fintype.sum_eq_single j]
  · simp [gridHat]
  · intro k hk
    refine mul_eq_zero_of_left (l.gridHat_zero ?_) _
    rcases lt_or_gt_of_ne hk with h | h
    · exact (le_sub_iff_add_le'.mpr (l.gridCoord_sep a h)).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (le_sub_iff_add_le'.mpr (l.gridCoord_sep a h)).trans (le_abs_self _)

theorem gridInterp_eq_gridBlend (hy : y ∈ l.gridInterval a i) (f : Fin (n + 1) → ℝ) :
    l.gridInterp a y f = l.gridBlend a i y (fun b => f (corner i b)) := by
  have hsum : ∑ j ∈ ({i.castSucc, i.succ} : Finset (Fin (n + 1))), l.gridHat a j y * f j =
      l.gridInterp a y f := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    refine mul_eq_zero_of_left (l.gridHat_zero ?_) _
    have h : j < i.castSucc ∨ i.succ < j := by
      simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hj ⊢
      omega
    rcases h with h | h
    · exact (le_sub_iff_add_le'.mpr ((l.gridCoord_sep a h).trans hy.1)).trans (le_abs_self _)
    · rw [abs_sub_comm]
      exact (le_sub_iff_add_le'.mpr ((add_le_add hy.2 le_rfl).trans
        (l.gridCoord_sep a h))).trans (le_abs_self _)
  obtain ⟨h₀, h₁⟩ := l.gridParam_mem hy
  have hright : 1 - -(y - l.gridCoord a i.succ) / l.h = l.gridParam a i y := by
    unfold gridParam
    field_simp [l.h_pos.ne']
    linarith only [l.gridCoord_succ_sub a i]
  unfold gridParam at h₁
  rw [← hsum, Finset.sum_pair Fin.castSucc_lt_succ.ne, gridHat, gridHat,
    abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonpos (sub_nonpos.mpr hy.2), hright,
    max_eq_left h₀, max_eq_left (sub_nonneg.mpr h₁)]
  rfl

theorem gridInterp_reflect (hlen : (n : ℝ) * l.h = 2 * a) (y : ℝ) (f : Fin (n + 1) → ℝ) :
    l.gridInterp (-a) (-y) f = l.gridInterp (-a) y (fun j => f j.rev) := by
  unfold gridInterp
  rw [← Equiv.sum_comp Fin.revPerm]
  simp only [Fin.revPerm_apply, gridHat, l.gridCoord_rev _ hlen, neg_sub_neg, abs_sub_comm _ y]

theorem gridInterp_neg (a y : ℝ) (f : Fin (n + 1) → ℝ) :
    l.gridInterp a y (fun j => -f j) = -l.gridInterp a y f := by
  simp only [gridInterp, mul_neg, Finset.sum_neg_distrib]

end DelaunayDirect.WeakPrice.Repair.Level
