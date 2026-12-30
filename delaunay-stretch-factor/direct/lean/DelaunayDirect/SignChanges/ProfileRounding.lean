import DelaunayDirect.SignChanges.ProfileSlope
import DelaunayDirect.SignChanges.TrigInterval

namespace DelaunayDirect.SignChanges

open Real Set ExitInterval

noncomputable section

namespace ExitInterval

def OnGrid (I : ExitInterval) : Prop := ∃ l h : ℤ, I = raw l h
def units (x : ℝ) := ⌊x * 2 ^ 44⌋
def widthUnits (I : ExitInterval) := units I.hi - units I.lo

theorem units_grid (z : ℤ) : units (grid z) = z := by
  rw [units, grid, div_mul_cancel₀ _ (by positivity), Int.floor_intCast]

variable {I J : ExitInterval}

theorem OnGrid.outward (I : ExitInterval) : I.outward.OnGrid := by
  refine ⟨units I.lo, -units (-I.hi), ?_⟩
  rw [raw, grid_neg]
  rfl

theorem OnGrid.add (h : I.OnGrid) (k : J.OnGrid) : (I.add J).OnGrid := by
  obtain ⟨l, u, rfl⟩ := h
  obtain ⟨a, b, rfl⟩ := k
  exact ⟨_, _, add_raw l u a b⟩

theorem OnGrid.sub (h : I.OnGrid) (k : J.OnGrid) : (I.sub J).OnGrid := by
  obtain ⟨l, u, rfl⟩ := h
  obtain ⟨a, b, rfl⟩ := k
  exact ⟨_, _, sub_raw l u a b⟩

theorem OnGrid.width_eq (h : I.OnGrid) : grid I.widthUnits = I.hi - I.lo := by
  obtain ⟨l, u, rfl⟩ := h
  simp only [widthUnits, raw, units_grid, grid_sub]

theorem OnGrid.mid_eq (h : I.OnGrid) : grid (units I.mid) = I.mid := by
  obtain ⟨l, u, rfl⟩ := h
  rw [mid_raw, units_grid]

theorem OnGrid.arctan (X : ExitInterval) (n : ℕ) : (arctansmall X n).OnGrid := by
  have hs : (sym (grid 1)).OnGrid := ⟨-1, 1, by rw [raw, grid_neg]; rfl⟩
  exact (OnGrid.outward _).add hs

theorem OnGrid.angle (X : ExitInterval) : (ProfileAngle.eval X).OnGrid := by
  have hb := (OnGrid.arctan (rat 1 2) 26).add (OnGrid.arctan (ProfileAngle.residual X) 9)
  exact hb.add hb

def trig (I : ExitInterval) := I.sc (TrigPoint.scpt TrigPoint.smallsc (units I.mid))
def sn (I : ExitInterval) := I.trig.s
def cs (I : ExitInterval) := I.trig.c

theorem OnGrid.trig_contains (h : I.OnGrid) (hm : |I.mid| ≤ 8) {x : ℝ} (hx : x ∈ I.carrier) :
    I.trig.Contains x := by
  have hg := h.mid_eq
  have hu : |units I.mid| ≤ 8 * 2 ^ 44 := by
    rw [← hg, grid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 44),
      div_le_iff₀ (by positivity), ← Int.cast_abs] at hm
    exact_mod_cast hm
  have hp := TrigPoint.mem_scpt hu
  rw [hg] at hp
  exact mem_sc hp hx

theorem OnGrid.mem_sn (h : I.OnGrid) (hm : |I.mid| ≤ 8) {x : ℝ} (hx : x ∈ I.carrier) :
    sin x ∈ I.sn.carrier := (h.trig_contains hm hx).1

theorem OnGrid.mem_cs (h : I.OnGrid) (hm : |I.mid| ≤ 8) {x : ℝ} (hx : x ∈ I.carrier) :
    cos x ∈ I.cs.carrier := (h.trig_contains hm hx).2

def AbsBound (I : ExitInterval) (r : ℝ) := |I.lo| ≤ r ∧ |I.hi| ≤ r

variable {r s : ℝ}

theorem AbsBound.add (hi : AbsBound I r) (hj : AbsBound J s) : AbsBound (I.add J) (r + s) :=
  ⟨(abs_add_le _ _).trans (add_le_add hi.1 hj.1), (abs_add_le _ _).trans (add_le_add hi.2 hj.2)⟩

theorem AbsBound.round (h : AbsBound I r) (hr : down (-r) = -r) : AbsBound I.outward r := by
  have aux {x : ℝ} (hx : |x| ≤ r) : |down x| ≤ r := by
    obtain ⟨hl, hu⟩ := abs_le.mp hx
    exact abs_le.mpr ⟨hr.ge.trans (down_mono hl), (down_le _).trans hu⟩
  have hh : |-I.hi| ≤ r := by rw [abs_neg]; exact h.2
  exact ⟨aux h.1, by simpa only [outward, abs_neg] using aux hh⟩

theorem AbsBound.product (hi : AbsBound I r) (hj : AbsBound J s)
    (hrs : down (-(r * s)) = -(r * s)) : AbsBound (I.roundedMul J) (r * s) := by
  have hull {A B : ExitInterval} (ha : AbsBound A (r * s)) (hb : AbsBound B (r * s)) :
      AbsBound (A.hull B) (r * s) := by
    unfold AbsBound ExitInterval.hull
    dsimp only
    exact ⟨(min_choice A.lo B.lo).elim (fun e => e.symm ▸ ha.1) (fun e => e.symm ▸ hb.1),
      (max_choice A.hi B.hi).elim (fun e => e.symm ▸ ha.2) (fun e => e.symm ▸ hb.2)⟩
  have prod {x y : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ s) : AbsBound (point (x * y)) (r * s) := by
    have h := mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
    rw [← abs_mul] at h
    exact ⟨h, h⟩
  exact AbsBound.round (hull (hull (prod hi.1 hj.1) (prod hi.1 hj.2))
    (hull (prod hi.2 hj.1) (prod hi.2 hj.2))) hrs

theorem AbsBound.mono (hi : AbsBound I r) (h : r ≤ s) : AbsBound I s :=
  ⟨hi.1.trans h, hi.2.trans h⟩

theorem AbsBound.square (hi : AbsBound I r) (ho : I.lo ≤ I.hi) (hr : down (-(r ^ 2)) = -(r ^ 2)) :
    AbsBound I.square (r ^ 2) := by
  have hl := abs_le.mp hi.1
  have hh := abs_le.mp hi.2
  have h₀ := (abs_nonneg _).trans hi.1
  have hm : I.absI.lo ≤ r := max_le (max_le h₀ hl.2) (neg_le.mpr hh.1)
  have hu : I.mag ≤ r := max_le (neg_le.mpr hl.1) hh.2
  have h (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ r) : |x ^ 2| ≤ r ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hx hy _
  exact AbsBound.round ⟨h _ ((le_max_left _ _).trans (le_max_left _ _)) hm,
    h _ ((abs_nonneg _).trans (abs_le_mag (I := I) (left_mem_Icc.mpr ho))) hu⟩ hr

end ExitInterval

namespace ProfileAngle

variable {I J : ExitInterval}

private theorem loop_bound (hs : AbsBound I (1 / 4)) (j : ℕ) (hj : AbsBound J 2) :
    AbsBound (ArctanSmall.loop I j J) 2 := by
  induction j generalizing J with
  | zero => exact hj
  | succ j ih =>
    have hq : AbsBound (rat 1 (2 * j + 1)) 1 := by
      have hu : |(1 : ℝ) / ↑(2 * j + 1 : ℕ)| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        simp
      apply AbsBound.round _ (by norm_num [down, grid])
      simpa only [AbsBound, point, Int.cast_one] using And.intro hu hu
    have hp := hs.product hj (by norm_num [down, grid])
    apply ih
    exact ⟨(abs_sub _ _).trans ((add_le_add hq.1 hp.2).trans (by norm_num)),
      (abs_sub _ _).trans ((add_le_add hq.2 hp.1).trans (by norm_num))⟩

private theorem arctan_bound (ho : I.lo ≤ I.hi) (hm : I.mag ≤ 1 / 2) (n : ℕ) :
    AbsBound (arctansmall I n) 2 := by
  have h : AbsBound I (1 / 2) :=
    ⟨(abs_le_mag (I := I) (left_mem_Icc.mpr ho)).trans hm,
      (abs_le_mag (I := I) (right_mem_Icc.mpr ho)).trans hm⟩
  have hs : AbsBound I.square (1 / 4) :=
    (h.square ho (by norm_num [down, grid])).mono (by norm_num)
  have hl := loop_bound hs (n + 1) (J := point 0) (by norm_num [AbsBound, point])
  have hp := hl.product h (by norm_num [down, grid])
  have hw : AbsBound (sym (grid 1)) 1 := by norm_num [AbsBound, sym, grid]
  simpa only [arctansmall, ArctanSmall.polynomial, widen,
    show (2 : ℝ) * (1 / 2) + 1 = 2 by norm_num] using hp.add hw

theorem mid_bound (ho : (residual I).lo ≤ (residual I).hi) (hm : (residual I).mag ≤ 1 / 5)
    (hb : (eval I).lo ≤ (eval I).hi) : |(eval I).mid| ≤ 8 := by
  have ha : AbsBound arctanhalf 2 := by
    apply arctan_bound <;> rw [rat_raw _ (by decide)] <;> norm_num [raw, mag, grid]
  have h := ha.add (arctan_bound ho (hm.trans (by norm_num)) 9)
  have ht : AbsBound (eval I) 8 := by
    simpa only [eval, show (2 : ℝ) + 2 + (2 + 2) = 8 by norm_num] using h.add h
  have hx := (mid_spec hb).1
  exact abs_le.mpr ⟨(abs_le.mp ht.1).1.trans hx.1, hx.2.trans (abs_le.mp ht.2).2⟩

end ProfileAngle

end

end DelaunayDirect.SignChanges
