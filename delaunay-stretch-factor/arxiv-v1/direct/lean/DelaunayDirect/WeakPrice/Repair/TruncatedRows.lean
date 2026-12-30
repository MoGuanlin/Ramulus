module

public import DelaunayDirect.WeakPrice.Repair.Trilinear
import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

variable {l : Level} {R : Rounding l} {F : Nodal l} {V : ℝ} {i : Cell l} {X : Triple}

theorem UpperUnit.parametrize {m n : ℝ} (hmn : UpperUnit m n) :
    |m / (1 + n)| ≤ 1 ∧ (l₁ (m / (1 + n)), l₂ (m / (1 + n))) = (m, n) := by
  have hn : 0 < 1 + n := add_pos_of_pos_of_nonneg zero_lt_one hmn.1
  have hd : 1 + (m / (1 + n)) ^ 2 = 2 / (1 + n) := by
    field_simp
    linarith only [hmn.2]
  refine ⟨?_, Prod.ext ?_ ?_⟩
  · rw [abs_div, abs_of_pos hn, div_le_one hn]
    exact hmn.abs_bounds.1.trans (le_add_of_nonneg_right hmn.1)
  · change l₁ (m / (1 + n)) = m
    rw [l₁, hd]
    field_simp
  · change l₂ (m / (1 + n)) = n
    rw [l₂, show 1 - (m / (1 + n)) ^ 2 = 2 - (1 + (m / (1 + n)) ^ 2) by ring, hd]
    field_simp
    ring

theorem exists_lattice_approx {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    ∃ j : ℤ, |j * δ| ≤ |y| ∧ dist (j * δ) y < δ := by
  have pos (a : ℝ) (ha : 0 ≤ a) : ∃ j : ℤ, |j * δ| ≤ |a| ∧ dist (j * δ) a < δ := by
    have hj := Int.floor_nonneg.mpr (div_nonneg ha hδ.le)
    have h := Int.sub_floor_div_mul_nonneg a hδ
    refine ⟨⌊a / δ⌋, ?_, ?_⟩
    · rw [abs_of_nonneg (by positivity : 0 ≤ (⌊a / δ⌋ : ℝ) * δ), abs_of_nonneg ha]
      exact sub_nonneg.mp h
    · rw [dist_comm, Real.dist_eq, abs_of_nonneg h]
      exact Int.sub_floor_div_mul_lt a hδ
  rcases le_total 0 y with hy | hy
  · exact pos y hy
  obtain ⟨j, hj, hd⟩ := pos (-y) (neg_nonneg.mpr hy)
  rw [← dist_neg_neg, neg_neg] at hd
  refine ⟨-j, ?_⟩
  simpa only [Int.cast_neg, neg_mul, abs_neg] using And.intro hj hd

theorem Level.exists_direction_near (l : Level) {q : ℝ} (hq : |q| ≤ 1) :
    ∃ q' : ℝ, Direction l q' ∧ dist q' q < l.ε ^ 20 := by
  obtain ⟨j, hj, hd⟩ := exists_lattice_approx (pow_pos l.ε_pos 20) q
  exact ⟨j * l.ε ^ 20, ⟨hj.trans hq, j, rfl⟩, hd⟩

theorem lipschitzWith_direction : LipschitzWith 2 (fun q => (l₁ q, l₂ q)) := by
  change LipschitzWith 2 (fun q => (x q, c q))
  simpa only [max_self] using lipschitzWith_x.prodMk lipschitzWith_c

theorem UpperUnit.exists_direction {m n : ℝ} (hmn : UpperUnit m n) (l : Level) :
    ∃ q, Direction l q ∧ dist (l₁ q, l₂ q) (m, n) ≤ 2 * l.ε ^ 20 := by
  obtain ⟨hp, he⟩ := hmn.parametrize
  obtain ⟨q, hq, hd⟩ := l.exists_direction_near hp
  refine ⟨q, hq, ?_⟩
  rw [← he]
  simpa only [NNReal.coe_two] using (lipschitzWith_direction.dist_le_mul q (m / (1 + n))).trans
    (mul_le_mul_of_nonneg_left hd.le (by positivity))

theorem Rounding.dist_rowCoefficients_le_of_mem_cellBox (R : Rounding l) (hX : X ∈ cellBox i) :
    dist ((center i).1, (center i).2.1, R.rhat i) (X.1, X.2.1, Real.tanh X.2.2) ≤
      2 * l.h := by
  have hd := (Repair.dist_rowCoefficients_le X (center i)).trans (dist_center_le_of_mem_cellBox hX)
  rw [dist_comm, two_mul]
  exact (dist_triangle _ _ _).trans
    (add_le_add (hd.trans (half_le_self l.h_pos.le)) (R.dist_rowCoefficients_le i))

theorem Level.truncated_cost_eq (l : Level) :
    100 * l.B * l.h + 34 * l.B * l.ε ^ 20 = (100 * l.ε ^ 30 + 34 * l.ε ^ 2) * l.ρ := by
  have he := l.ε_pos
  rw [B, h, ρ]
  field_simp

theorem Level.truncated_cost_lt (l : Level) :
    100 * l.B * l.h + 34 * l.B * l.ε ^ 20 < l.ρ := by
  have he (n : ℕ) (hn : n ≠ 0) : l.ε ^ n ≤ l.ε :=
    pow_le_of_le_one l.ε_pos.le (by linarith only [l.ε_lt_half]) hn
  rw [l.truncated_cost_eq]
  apply mul_lt_of_lt_one_left l.ρ_pos
  linarith only [he 30 (by decide), he 2 (by decide), l.ε_le]

theorem Rounding.rows_le_of_mem_cellBox (R : Rounding l) (hX : X ∈ cellBox i)
    {τ m n e : ℝ} {Y : Jet} (hτ : IsSign τ) (hV : |V| ≤ 2) (hmn : UpperUnit m n)
    (hY : Y.size ≤ l.B) (hrows : ∀ q, Direction l q →
      extendedRows τ V (l₁ q) (l₂ q) (center i).1 (center i).2.1 (R.rhat i) Y ≤ (e, e)) :
    let e' := e + (100 * l.B * l.h + 34 * l.B * l.ε ^ 20)
    extendedRows τ V m n X.1 X.2.1 (Real.tanh X.2.2) Y ≤ (e', e') := by
  obtain ⟨q, hq, hd⟩ := hmn.exists_direction l
  exact (R.rowDomain i).rows_le_of_change
    (l.rowDomain_of_mem_programBox (cellBox_subset_programBox i hX)) hτ hV hmn hY
    (R.dist_rowCoefficients_le_of_mem_cellBox hX) (dist_self _).le hd (hrows q hq)
    (by apply le_of_eq; ring)

theorem extendedRows_le_forall_iff {W k r τ p e : ℝ} {Y : Jet} (hW : W ≤ 1) :
    (∀ m n, UpperUnit m n → extendedRows τ p m n W k r Y ≤ (e, e)) ↔
      -e ≤ G τ r Y ∧ cone (x W * v k r Y) (C τ W k r Y) ≤ x W * p + e := by
  simp only [extendedRows_le_iff hW, mul_assoc, cone_le_iff_forall]
  constructor
  · intro h
    exact ⟨(h 0 1 (by norm_num [UpperUnit])).1, fun m n hmn => (h m n hmn).2⟩
  · exact fun h m n hmn => ⟨h.1, h.2 m n hmn⟩

theorem Feasible.cellJet_true_rows (hF : Feasible R F V) (hX : X ∈ cellBox i)
    {τ m n : ℝ} (hτ : IsSign τ) (hmn : UpperUnit m n) :
    extendedRows τ V m n X.1 X.2.1 (Real.tanh X.2.2) (cellJet F i X) ≤
      (2 * l.ρ, 2 * l.ρ) := by
  have hV : |V| ≤ 2 := abs_le.mpr
    ⟨by linarith only [hF.price.1], by linarith only [hF.price.2]⟩
  have hr := R.rows_le_of_mem_cellBox hX hτ hV hmn (hF.cellJet_size_le hX)
    (fun _ hq => hF.cellJet_rows hX hτ hq)
  have he := (add_le_add le_rfl l.truncated_cost_lt.le).trans_eq (two_mul l.ρ).symm
  exact hr.trans ⟨he, he⟩

theorem Feasible.cellJet_true_tests (hF : Feasible R F V) (hX : X ∈ cellBox i)
    {τ : ℝ} (hτ : IsSign τ) :
    let r := Real.tanh X.2.2
    let Y := cellJet F i X
    (-(2 * l.ρ) ≤ G τ r Y) ∧
      cone (x X.1 * v X.2.1 r Y) (C τ X.1 X.2.1 r Y) ≤ x X.1 * V + 2 * l.ρ :=
  (extendedRows_le_forall_iff (cellBox_subset_programBox i hX).1.2).mp
    fun _ _ hmn => hF.cellJet_true_rows hX hτ hmn

end DelaunayDirect.WeakPrice.Repair
