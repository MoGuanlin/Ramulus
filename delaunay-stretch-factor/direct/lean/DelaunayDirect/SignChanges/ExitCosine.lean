import DelaunayDirect.SignChanges.ProfileRounding

namespace DelaunayDirect.SignChanges

open Real Set ExitInterval

noncomputable section

namespace TrigPoint

open SmallSC

private def Acc (I : ExitInterval) : Prop :=
  I.AbsBound (129 / 128) ∧ 127 / 128 ≤ I.lo

variable {I D : ExitInterval} {p : SinCos} {x : ℝ}

private theorem acc_update (hd : D.AbsBound (1 / 256)) (hi : Acc I)
    {n : ℕ} (hn : 0 < n) : Acc (SmallSC.update D I n) := by
  have h := (hi.1.mono (show (129 : ℝ) / 128 ≤ 2 by norm_num)).product hd
    (by norm_num [down, grid])
  have hdv {a : ℝ} (ha : |a| ≤ 2 * (1 / 256)) : |a / n| ≤ 1 / 128 := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast hn : (1 : ℝ) ≤ n)).trans
      (ha.trans (by norm_num))
  have hb : ((I.roundedMul D).divNat n).AbsBound (1 / 128) :=
    AbsBound.round ⟨hdv h.1, hdv h.2⟩ (by norm_num [down, grid])
  have h₁ : (point 1).AbsBound 1 := by norm_num [AbsBound, point]
  exact ⟨(h₁.add hb).mono (by norm_num),
    le_trans (by norm_num) (add_le_add (le_refl (1 : ℝ)) (abs_le.mp hb.1).1)⟩

private theorem acc_loop (hd : D.AbsBound (1 / 256)) (n : ℕ) (hs : Acc p.s) (hc : Acc p.c) :
    Acc (loop D n p).s ∧ Acc (loop D n p).c := by
  induction n generalizing p with
  | zero => exact ⟨hs, hc⟩
  | succ n ih =>
    rw [loop]
    exact ih (acc_update hd hs (by positivity)) (acc_update hd hc (by
      apply Nat.mul_pos <;> omega))

private structure Envelope (p : SinCos) (x s l u : ℝ) : Prop where
  exactValue : p.Contains x
  sine : p.s.AbsBound s
  lower : l ≤ p.c.lo
  upper : p.c.hi ≤ u

private theorem seed {n : ℕ} (hx : |x| ≤ 7 / 128) (hp : (smallsc (point x) n).Contains x) :
    Envelope (smallsc (point x) n) x (1 / 16) (63 / 64) (65 / 64) := by
  have h : (point x).AbsBound (7 / 128) := ⟨hx, hx⟩
  have hq := (h.square le_rfl (by norm_num [down, grid])).mono
    (show ((7 : ℝ) / 128) ^ 2 ≤ 1 / 256 by norm_num)
  have hd : (point x).square.neg.AbsBound (1 / 256) := by
    simpa only [AbsBound, ExitInterval.neg, abs_neg] using And.intro hq.2 hq.1
  have h₁ : Acc (point 1) := by norm_num [Acc, AbsBound, point]
  obtain ⟨hs, hc⟩ := acc_loop hd n (p := ⟨point 1, point 1⟩) h₁ h₁
  have hw : (sym (grid 1)).AbsBound (1 / 1024) := by norm_num [AbsBound, sym, grid]
  have ha := h.product hs.1 (by norm_num [down, grid])
  refine ⟨hp, (ha.add hw).mono (by norm_num), ?_, ?_⟩
  · exact le_trans (by norm_num) (add_le_add hc.2 (abs_le.mp hw.1).1)
  · exact (abs_le.mp ((hc.1.add hw).mono (show (129 : ℝ) / 128 + 1 / 1024 ≤
      65 / 64 by norm_num)).2).2

variable {s l u : ℝ}

private theorem Envelope.step (h : Envelope p x s l u) (a b c : ℝ)
    (checks : 0 ≤ l ∧ down (-((s + s) * u)) = -((s + s) * u) ∧
      down (-(s ^ 2)) = -(s ^ 2) ∧ down (-(u ^ 2)) = -(u ^ 2) ∧
      (s + s) * u ≤ a ∧ b ≤ down (l ^ 2) - s ^ 2 ∧ u ^ 2 ≤ c) :
    Envelope p.double (2 * x) a b c := by
  obtain ⟨hl, hd, hs, hu, ha, hb, hc⟩ := checks
  have ho := h.exactValue.2.1.trans h.exactValue.2.2
  have h₀ := hl.trans h.lower
  have hcos : p.c.AbsBound u := by
    rw [AbsBound, abs_of_nonneg h₀, abs_of_nonneg (h₀.trans ho)]
    exact ⟨ho.trans h.upper, h.upper⟩
  have hsq := h.sine.square (h.exactValue.1.1.trans h.exactValue.1.2) hs
  have hcq := hcos.square ho hu
  exact ⟨h.exactValue.double, ((h.sine.add h.sine).product hcos hd).mono ha,
    hb.trans (sub_le_sub (square_lo hl h.lower) (abs_le.mp hsq.2).2),
    (sub_le_self _ (square_lo_nonneg _)).trans ((abs_le.mp hcq.2).2.trans hc)⟩

private theorem table_bounds {j : ℤ} (hj : j ∈ Icc 0 112) :
    Envelope (tabtrig smallsc j) ((j : ℝ) / 128) (345 / 256) (61 / 256) (343 / 256) := by
  have hx : |(j : ℝ) / 2048| ≤ 7 / 128 := by
    rw [abs_of_nonneg (div_nonneg (Int.cast_nonneg hj.1) (by norm_num))]
    linarith only [show (j : ℝ) ≤ 112 by exact_mod_cast hj.2]
  have h := seed hx (smallsc_bounds.table _ (hx.trans (by norm_num)))
  have h₁ := h.step (33 / 256) (247 / 256) (265 / 256) (by norm_num [down, grid])
  have h₂ := h₁.step (69 / 256) (234 / 256) (275 / 256) (by norm_num [down, grid])
  have h₃ := h₂.step (149 / 256) (195 / 256) (296 / 256) (by norm_num [down, grid])
  rw [tabtrig, tableInput_eq, show (j : ℝ) / 128 = 2 * (2 * (2 * (2 * (j / 2048)))) by ring]
  exact h₃.step _ _ _ (by norm_num [down, grid])

theorem scpt_exit {m : ℤ} (hm : |grid m| ≤ 7 / 8) :
    (scpt smallsc m).Contains (grid m) ∧ 0 ≤ (scpt smallsc m).c.lo := by
  have hu : |m| ≤ 7 * 2 ^ 41 := by
    rw [grid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 44),
      div_le_iff₀ (by positivity), ← Int.cast_abs] at hm
    norm_num at hm ⊢
    exact_mod_cast hm
  refine ⟨mem_scpt (hu.trans (by norm_num)), ?_⟩
  have hj : index |m| ∈ Icc 0 112 := by
    have := abs_nonneg m
    norm_num [index, step, mem_Icc] at hu ⊢
    omega
  have h := table_bounds hj
  have hr := residual_abs_le |m|
  have q := seed (hr.trans (by norm_num)) (smallsc_bounds.residual _ hr)
  have hl := roundedMul_lo (h.exactValue.2.1.trans h.exactValue.2.2)
    (q.exactValue.2.1.trans q.exactValue.2.2) (by norm_num) (by norm_num) h.lower q.lower
  have hs := h.sine.product q.sine (by norm_num [down, grid])
  have hpos := le_trans (show (0 : ℝ) ≤ down (61 / 256 * (63 / 64)) - 345 / 256 * (1 / 16)
    by norm_num [down, grid]) (sub_le_sub hl (abs_le.mp hs.2).2)
  dsimp only [scpt]
  split <;> exact hpos

end TrigPoint

theorem ExitInterval.OnGrid.exit_divisor {I : ExitInterval} (hg : I.OnGrid)
    (hl : 0 ≤ I.lo) (ho : I.lo ≤ I.hi) (hu : I.hi ≤ 7 / 8) :
    0 < 1 + I.cs.lo := by
  have hm := (mid_spec ho).1
  have h₀ := hl.trans hm.1
  have hx : |grid (units I.mid)| ≤ 7 / 8 := by
    rw [hg.mid_eq, abs_of_nonneg h₀]
    exact hm.2.trans hu
  obtain ⟨hp, hc⟩ := TrigPoint.scpt_exit hx
  rw [hg.mid_eq] at hp
  let p := TrigPoint.scpt TrigPoint.smallsc (units I.mid)
  let r := I.hi - I.mid
  have hr : 0 ≤ r := sub_nonneg.mpr hm.2
  have hr' : r ≤ 7 / 8 := (sub_le_self _ h₀).trans hu
  unfold cs trig sc
  split
  · exact add_pos_of_pos_of_nonneg zero_lt_one hc
  · have hb : sin I.mid ∈ (p.widenClip r).s.carrier :=
      (hp.widenClip (by rw [sub_self, abs_zero]; exact hr)).1
    have hlo : -1 ≤ (p.widenClip r).s.lo := le_max_right _ _
    have hhi : (p.widenClip r).s.hi ≤ 1 := min_le_right _ _
    have horder := hb.1.trans hb.2
    have hs : (p.widenClip r).s.AbsBound 1 :=
      ⟨abs_le.mpr ⟨hlo, horder.trans hhi⟩, abs_le.mpr ⟨hlo.trans horder, hhi⟩⟩
    have hsym : (sym r).AbsBound (7 / 8) := by
      simpa only [AbsBound, sym, abs_neg, abs_of_nonneg hr] using And.intro hr' hr'
    have hd := (abs_le.mp (hs.product hsym (by norm_num [down, grid])).1).1
    have h : -(1 * (7 / 8)) ≤ (p.centered r).c.lo :=
      hd.trans ((le_add_of_nonneg_left hc).trans (le_max_left _ _))
    exact lt_of_lt_of_le (by norm_num) (add_le_add (le_refl 1) h)

end

end DelaunayDirect.SignChanges
