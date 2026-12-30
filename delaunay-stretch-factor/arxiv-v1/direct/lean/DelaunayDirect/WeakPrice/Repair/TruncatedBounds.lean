module

public import DelaunayDirect.WeakPrice.Repair.TruncatedBox

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Real Set
open scoped NNReal

variable {l : Level} {R : Rounding l} {F : Nodal l} {i : Cell l} {X : Triple}
variable {V A k r σ : ℝ}

theorem Level.abs_div_scaling_le (l : Level) (v : ℝ) : |v / (1 + 2 * l.ρ)| ≤ |v| := by
  rw [abs_div, abs_of_pos l.scaling_divisor_pos]
  exact div_le_self (abs_nonneg _) (le_add_of_nonneg_right (mul_pos two_pos l.ρ_pos).le)

theorem Feasible.abs_scaledP_le (hF : Feasible R F V) (hX : X ∈ l.programBox) :
    |onTriple (scaledP F) X| ≤ 4 :=
  (l.abs_div_scaling_le (onTriple (trilinear F) X)).trans (hF.abs_trilinear_le hX)

theorem Feasible.abs_d₁_cellE_le (hF : Feasible R F V) (h : (A, k, r) ∈ l.truncatedBox)
    (hi : (w A, k, u r) ∈ cellBox i) : |(jet (cellE F i) A k r).d₁| ≤ l.B := by
  have hr := (abs_le.mpr h.2.2).trans_lt (tanh_lt_one l.T)
  have hw := l.w_mem h.1
  have hd : |d r| ≤ 1 := by
    rw [abs_of_pos (d_pos hr), d]
    exact sub_le_self _ (sq_nonneg _)
  have hw' : |(1 + w A ^ 2) / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [pow_le_one₀ (n := 2) (l.s_pos.le.trans hw.1) hw.2]
  rw [(hasJet_cellE F i h.1 k hr).jet_eq]
  simp only [centeredJet, Level.scaleJet, abs_mul]
  have hcoeff := (mul_le_of_le_one_left (abs_nonneg _) hd).trans hw'
  exact (mul_le_of_le_one_left (abs_nonneg _) hcoeff).trans
    ((l.abs_div_scaling_le _).trans (hF.cellJet_bounds hi).2.1)

theorem IsSign.abs_sub_mul_eq (hσ : IsSign σ) {b : ℝ} (hr : |r| ≤ b) :
    |r - σ * b| = b - σ * r := by
  rcases hσ with rfl | rfl
  · rw [neg_one_mul, neg_one_mul, abs_of_nonneg (sub_nonneg.mpr (abs_le.mp hr).1)]
    ring
  · rw [one_mul, one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (abs_le.mp hr).2)]

theorem rebuild_endpoint_le (P : Reading) (A k : ℝ) (hr : |r| < 1) (hσ : IsSign σ) :
    |rebuild P A k r - σ * k| ≤
      (1 - σ * r) * (|k| + (1 + σ * r) * |P (w A) k (u r)|) := by
  have he : |r - σ| = 1 - σ * r := by simpa only [mul_one] using hσ.abs_sub_mul_eq hr.le
  have hd : d r = (1 - σ * r) * (1 + σ * r) := by
    unfold d
    rcases hσ with rfl | rfl <;> ring
  rw [rebuild, add_sub_right_comm, ← sub_mul]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_mul, abs_mul, he, abs_of_pos (d_pos hr), hd, mul_assoc, ← mul_add]

theorem Feasible.truncatedE_endpoint (hF : Feasible R F V) (h : (A, k, r) ∈ l.truncatedBox)
    (hσ : IsSign σ) : |truncatedE F A k r - σ * k| ≤ 9 * (1 - σ * r) := by
  have hr : |r| < 1 := (abs_le.mpr h.2.2).trans_lt (tanh_lt_one l.T)
  have hp := hF.abs_scaledP_le (l.mem_programBox_of_mem_truncatedBox h)
  dsimp only [onTriple] at hp
  have hs : 1 + σ * r ≤ 2 := by linarith only [sign_gap hσ hr]
  refine (rebuild_endpoint_le (scaledP F) A k hr hσ).trans ?_
  rw [mul_comm (9 : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (sign_gap hσ hr).le
  exact (add_le_add (abs_le.mpr h.2.1) (mul_le_mul hs hp (abs_nonneg _) zero_le_two)).trans
    (by norm_num)

theorem Level.lipschitzOnWith_of_grid (l : Level) {n : ℕ} {a : ℝ} {K : ℝ≥0}
    {f g : ℝ → ℝ} {S : Set ℝ} (hn : 0 < n) (hS : Convex ℝ S)
    (hc : ContinuousOn g S) (hm : MonotoneOn g S)
    (hg : MapsTo g S (Icc a (l.gridCoord a (Fin.last n))))
    (hp : ∀ j : Fin n, LipschitzOnWith K f (S ∩ g ⁻¹' l.gridInterval a j)) :
    LipschitzOnWith K f S := by
  change 1 ≤ n at hn
  induction n, hn using Nat.le_induction generalizing S with
  | base =>
    refine (hp (Fin.last 0)).mono fun y hy => ⟨hy, ?_, (hg hy).2⟩
    simpa [gridCoord] using (hg hy).1
  | succ n _ ih =>
    let cut := l.gridCoord a (Fin.last n)
    have hsub : S ∩ {y | g y ≤ cut} ⊆ S := inter_subset_left
    refine lipschitzOnWith_of_split hS hc cut ?_ ?_
    · refine ih (hm.convex_le hS cut) (hc.mono hsub) (hm.mono hsub)
        (fun _ hy => ⟨(hg hy.1).1, hy.2⟩) ?_
      exact fun j => (hp j.castSucc).mono fun _ hy => ⟨hy.1.1, hy.2⟩
    · exact (hp (Fin.last n)).mono fun _ hy => ⟨hy.1, hy.2, (hg hy.1).2⟩

theorem Level.monotoneOn_u (l : Level) : MonotoneOn u (Icc (-tanh l.T) (tanh l.T)) :=
  strictMonoOn_artanh.monotoneOn.mono fun _ hr =>
    abs_lt.mp ((abs_le.mpr hr).trans_lt (tanh_lt_one l.T))

theorem Level.continuousOn_u (l : Level) : ContinuousOn u (Icc (-tanh l.T) (tanh l.T)) :=
  fun _ hr =>
    (hasDerivAt_u ((abs_le.mpr hr).trans_lt (tanh_lt_one l.T))).continuousAt.continuousWithinAt

theorem Level.convex_radialPiece (l : Level) (j : Fin l.nu) :
    Convex ℝ (Icc (-tanh l.T) (tanh l.T) ∩ u ⁻¹' l.gridInterval (-l.T) j) := by
  obtain ⟨I, hI, he⟩ := (show (l.gridInterval (-l.T) j).OrdConnected from
    ordConnected_Icc).preimage_monotoneOn l.monotoneOn_u
  rw [he]
  exact (convex_Icc _ _).inter hI.convex

theorem Feasible.lipschitzOnWith_truncatedE_piece (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (i : Cell l)
    (hw : w A ∈ l.gridInterval l.s i.1) (hk : k ∈ l.gridInterval (-1) i.2.1) :
    LipschitzOnWith (V + l.ε).toNNReal (truncatedE F A k)
      (Icc (-tanh l.T) (tanh l.T) ∩ u ⁻¹' l.gridInterval (-l.T) i.2.2) := by
  let I := Icc (-tanh l.T) (tanh l.T) ∩ u ⁻¹' l.gridInterval (-l.T) i.2.2
  have hi (r : ℝ) (hr : r ∈ I) : (w A, k, u r) ∈ cellBox i := ⟨hw, hk, hr.2⟩
  have ht (r : ℝ) (hr : r ∈ I) :=
    (hF.truncated_tests (show (A, k, r) ∈ l.truncatedBox from
      ⟨ha, (cellBox_subset_programBox i (hi r hr)).2.1, hr.1⟩)).2 i (hi r hr)
  have hcell : LipschitzOnWith (V + l.ε).toNNReal (cellE F i A k) I := by
    apply (l.convex_radialPiece i.2.2).lipschitzOnWith_of_nnNorm_deriv_le
    · exact fun r hr => (ht r hr).2.1.third.differentiableAt
    · intro r hr
      obtain ⟨_, _, hv, _⟩ := (ht r hr).2.2
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact hv.trans (Real.le_coe_toNNReal _)
  intro r hr t ht'
  rw [(ht r hr).1, (ht t ht').1]
  exact hcell hr ht'

theorem Feasible.lipschitzOnWith_truncatedE (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hk : |k| ≤ 1) :
    LipschitzOnWith (V + l.ε).toNNReal (truncatedE F A k) (Icc (-tanh l.T) (tanh l.T)) := by
  obtain ⟨p, hp⟩ := l.exists_mem_gridInterval l.nw_pos (a := l.s) (y := w A)
    (by rw [l.gridCoord_last_w]; exact l.w_mem ha)
  obtain ⟨q, hq⟩ := l.exists_mem_gridInterval l.nk_pos (a := -1) (y := k)
    (by rw [l.gridCoord_last_k]; exact abs_le.mp hk)
  refine l.lipschitzOnWith_of_grid (a := -l.T) l.nu_pos (convex_Icc _ _)
    l.continuousOn_u l.monotoneOn_u ?_ ?_
  · rw [l.gridCoord_last_u]
    exact fun _ hr => l.u_mem (abs_le.mpr hr)
  · exact fun j => hF.lipschitzOnWith_truncatedE_piece ha (p, q, j) hp hq

theorem Feasible.truncatedE_position (hF : Feasible R F V)
    (ha : A ∈ Icc l.aₛ (π / 2)) (hk : |k| ≤ 1) {t : ℝ} (hr : |r| ≤ tanh l.T)
    (ht : |t| ≤ tanh l.T) :
    |truncatedE F A k r - truncatedE F A k t| ≤ (V + l.ε) * |r - t| := by
  have hp : 0 ≤ V + l.ε := by linarith only [hF.price.1, l.ε_pos]
  simpa only [Real.dist_eq, Real.coe_toNNReal _ hp] using
    (hF.lipschitzOnWith_truncatedE ha hk).dist_le_mul r (abs_le.mp hr) t (abs_le.mp ht)

theorem Feasible.truncatedE_endpoint_from_cut (hF : Feasible R F V)
    (h : (A, k, r) ∈ l.truncatedBox) (hσ : IsSign σ) :
    |truncatedE F A k r - σ * k| ≤
      9 * (1 - tanh l.T) + (V + l.ε) * (tanh l.T - σ * r) := by
  have hr : |r| ≤ tanh l.T := abs_le.mpr h.2.2
  have hcut : |σ * tanh l.T| ≤ tanh l.T := by
    rw [abs_mul, hσ.abs_eq_one, one_mul, abs_of_nonneg ((abs_nonneg _).trans hr)]
  have he := hF.truncatedE_endpoint (show (A, k, σ * tanh l.T) ∈ l.truncatedBox from
    ⟨h.1, h.2.1, abs_le.mp hcut⟩) hσ
  have hp := hF.truncatedE_position h.1 (abs_le.mpr h.2.1) hr hcut
  rw [hσ.abs_sub_mul_eq hr] at hp
  rw [show σ * (σ * tanh l.T) = tanh l.T by rcases hσ with rfl | rfl <;> simp] at he
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add hp he)

end DelaunayDirect.WeakPrice.Repair
