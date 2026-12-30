module

public import DelaunayDirect.SignChanges.ExitInterval

@[expose] public section
namespace DelaunayDirect.SignChanges.ExitInterval

noncomputable section

def grid (z : ℤ) : ℝ := (z : ℝ) / 2 ^ 44
def raw (l h : ℤ) : ExitInterval := ⟨grid l, grid h⟩

def down (x : ℝ) := grid ⌊x * 2 ^ 44⌋

theorem down_le (x : ℝ) : down x ≤ x :=
  (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 44)).mpr (Int.floor_le _)

theorem down_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ down x :=
  div_nonneg (Int.cast_nonneg (Int.floor_nonneg.mpr (by positivity))) (by positivity)

theorem grid_add (a b : ℤ) : grid (a + b) = grid a + grid b := by
  simp only [grid, Int.cast_add, add_div]

theorem grid_sub (a b : ℤ) : grid (a - b) = grid a - grid b := by
  simp only [grid, Int.cast_sub, sub_div]

theorem down_grid_div (z n : ℤ) (hn : 0 < n) : down (grid z / n) = grid (z / n) := by
  unfold down
  rw [div_mul_eq_mul_div, show grid z * 2 ^ 44 = (z : ℝ) from
    div_mul_cancel₀ _ (by positivity), Int.floor_div_cast_of_nonneg hn.le, Int.floor_intCast]

def outward (I : ExitInterval) : ExitInterval := ⟨down I.lo, -down (-I.hi)⟩

theorem outward_covers (I : ExitInterval) : I.outward.Covers I :=
  ⟨down_le _, by simpa only [outward, neg_neg] using neg_le_neg (down_le (-I.hi))⟩

theorem Covers.add_left {I J : ExitInterval} (h : I.Covers J) (K : ExitInterval) :
    (K.add I).Covers (K.add J) :=
  ⟨add_le_add le_rfl h.1, add_le_add le_rfl h.2⟩

def mid (I : ExitInterval) := I.lo + down ((I.hi - I.lo) / 2)
def mag (I : ExitInterval) := max (-I.lo) I.hi
def radius (I : ExitInterval) (m : ℝ) := max (m - I.lo) (I.hi - m)
def sym (r : ℝ) : ExitInterval := ⟨-r, r⟩
def widen (I : ExitInterval) (r : ℝ) := I.add (sym r)
def absI (I : ExitInterval) : ExitInterval := ⟨max (max 0 I.lo) (-I.hi), I.mag⟩
def square (I : ExitInterval) : ExitInterval := outward ⟨I.absI.lo ^ 2, I.absI.hi ^ 2⟩
def half (I : ExitInterval) : ExitInterval := outward ⟨I.lo / 2, I.hi / 2⟩
def roundedMul (I J : ExitInterval) := (I.mul J).outward

variable {I J : ExitInterval} {x y r : ℝ}

theorem mid_raw (l h : ℤ) : (raw l h).mid = grid (l + (h - l) / 2) := by
  have hd := down_grid_div (h - l) 2 (by norm_num)
  rw [Int.cast_ofNat] at hd
  change grid l + down ((grid h - grid l) / 2) = _
  rw [← grid_sub, hd, grid_add]

theorem mid_point (m : ℝ) : (point m).mid = m := by
  simp [mid, point, down, grid]

theorem mid_spec (hne : I.lo ≤ I.hi) :
    I.mid ∈ I.carrier ∧ I.radius I.mid = I.hi - I.mid := by
  have hl := down_nonneg (div_nonneg (sub_nonneg.mpr hne) (by norm_num : (0 : ℝ) ≤ 2))
  have hu := down_le ((I.hi - I.lo) / 2)
  unfold radius mid
  exact ⟨⟨le_add_of_nonneg_right hl, by linarith⟩, max_eq_right (by linarith)⟩

theorem abs_sub_le_radius (hx : x ∈ I.carrier) (m : ℝ) : |x - m| ≤ I.radius m := by
  rw [abs_eq_max_neg, neg_sub]
  exact max_le ((sub_le_sub_right hx.2 m).trans (le_max_right _ _))
    ((sub_le_sub_left hx.1 m).trans (le_max_left _ _))

theorem abs_le_mag (hx : x ∈ I.carrier) : |x| ≤ I.mag := by
  rw [abs_eq_max_neg]
  exact max_le (hx.2.trans (le_max_right _ _)) ((neg_le_neg hx.1).trans (le_max_left _ _))

theorem mem_sym (hx : |x| ≤ r) : x ∈ (sym r).carrier := abs_le.mp hx

theorem mem_widen (hx : x ∈ I.carrier) (hy : |y - x| ≤ r) : y ∈ (I.widen r).carrier := by
  simpa only [widen, add_sub_cancel] using mem_add hx (mem_sym hy)

theorem mem_absI (hx : x ∈ I.carrier) : |x| ∈ I.absI.carrier :=
  ⟨max_le (max_le (abs_nonneg _) (hx.1.trans (le_abs_self _)))
    ((neg_le_neg hx.2).trans (neg_le_abs _)), abs_le_mag hx⟩

theorem square_lo_nonneg (I : ExitInterval) : 0 ≤ I.square.lo := down_nonneg (sq_nonneg _)

theorem mem_square (hx : x ∈ I.carrier) : x ^ 2 ∈ I.square.carrier := by
  have h := mem_absI hx
  have hl : 0 ≤ I.absI.lo := (le_max_left _ _).trans (le_max_left _ _)
  apply (outward_covers _).subset
  rw [← sq_abs x]
  exact ⟨pow_le_pow_left₀ hl h.1 _, pow_le_pow_left₀ (abs_nonneg _) h.2 _⟩

theorem mem_half (hx : x ∈ I.carrier) : x / 2 ∈ I.half.carrier :=
  (outward_covers _).subset
    ⟨div_le_div_of_nonneg_right hx.1 (by norm_num), div_le_div_of_nonneg_right hx.2 (by norm_num)⟩

theorem mem_roundedMul (hx : x ∈ I.carrier) (hy : y ∈ J.carrier) :
    x * y ∈ (I.roundedMul J).carrier :=
  (outward_covers _).subset (mem_mul hx hy)

end

end DelaunayDirect.SignChanges.ExitInterval
