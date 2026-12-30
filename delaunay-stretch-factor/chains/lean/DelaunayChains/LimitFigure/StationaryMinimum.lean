import DelaunayChains.LimitFigure.AnchoredOpt

namespace DelaunayChains.LimitFigure

open ODEModel Set

noncomputable section

theorem isCompact_boxB : IsCompact boxB := by
  rw [boxB_eq_prod]
  exact isCompact_Icc.prod isCompact_Icc

variable (fig : LimitFigureBounds) {C C' a : ℝ} {y : ℝ × ℝ}

theorem existsUnique_isMinOn_D (hC : C ∈ boxI) :
    ∃! y, y ∈ boxB ∧ IsMinOn (D fig C) boxB y := by
  obtain ⟨p, hp, hmin⟩ := isCompact_boxB.exists_isMinOn ⟨centerAngles, centerAngles_mem_boxB⟩
    (differentiableOn_D fig hC).continuousOn
  refine ⟨p, ⟨hp, hmin⟩, ?_⟩
  rintro y ⟨hy, hymin⟩
  exact (strictConvexOn_D fig hC).eq_of_isMinOn hymin hmin hy hp

def minAngles (hC : C ∈ boxI) : ℝ × ℝ :=
  (existsUnique_isMinOn_D fig hC).exists.choose

theorem minAngles_mem_boxB (hC : C ∈ boxI) : minAngles fig hC ∈ boxB :=
  (existsUnique_isMinOn_D fig hC).exists.choose_spec.1

theorem isMinOn_minAngles (hC : C ∈ boxI) :
    IsMinOn (D fig C) boxB (minAngles fig hC) :=
  (existsUnique_isMinOn_D fig hC).exists.choose_spec.2

theorem isMinOn_D_iff (hC : C ∈ boxI) (hy : y ∈ boxB) :
    IsMinOn (D fig C) boxB y ↔ y = minAngles fig hC := by
  constructor
  · intro h
    exact (existsUnique_isMinOn_D fig hC).unique ⟨hy, h⟩
      ⟨minAngles_mem_boxB fig hC, isMinOn_minAngles fig hC⟩
  · rintro rfl
    exact isMinOn_minAngles fig hC

def m (C : ℝ) : ℝ := sInf (D fig C '' boxB)

theorem D_minAngles (hC : C ∈ boxI) : D fig C (minAngles fig hC) = m fig C := by
  have h : IsLeast (D fig C '' boxB) (D fig C (minAngles fig hC)) := by
    refine ⟨mem_image_of_mem _ (minAngles_mem_boxB fig hC), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact isMinOn_minAngles fig hC hy
  exact h.csInf_eq.symm

theorem m_le_D (hC : C ∈ boxI) (hy : y ∈ boxB) : m fig C ≤ D fig C y := by
  rw [← D_minAngles fig hC]
  exact isMinOn_minAngles fig hC hy

theorem D_eq_m_iff (hC : C ∈ boxI) (hy : y ∈ boxB) :
    D fig C y = m fig C ↔ y = minAngles fig hC := by
  constructor
  · intro he
    apply (isMinOn_D_iff fig hC hy).mp
    exact isMinOn_iff.mpr fun _ hz => he.le.trans (m_le_D fig hC hz)
  · rintro rfl
    exact D_minAngles fig hC

theorem m_lt_D_iff (hC : C ∈ boxI) (hy : y ∈ boxB) :
    m fig C < D fig C y ↔ y ≠ minAngles fig hC := by
  rw [lt_iff_le_and_ne, and_iff_right (m_le_D fig hC hy), ne_comm, Ne, D_eq_m_iff fig hC hy]

theorem existsUnique_D_eq_m (hC : C ∈ boxI) :
    ∃! y, y ∈ boxB ∧ D fig C y = m fig C := by
  refine ⟨_, ⟨minAngles_mem_boxB fig hC, D_minAngles fig hC⟩, ?_⟩
  rintro y ⟨hy, he⟩
  exact (D_eq_m_iff fig hC hy).mp he

theorem le_m_iff (hC : C ∈ boxI) :
    a ≤ m fig C ↔ ∀ y ∈ boxB, a ≤ D fig C y := by
  refine ⟨fun h _ hy => h.trans (m_le_D fig hC hy), fun h => ?_⟩
  rw [← D_minAngles fig hC]
  exact h _ (minAngles_mem_boxB fig hC)

theorem lt_m_iff (hC : C ∈ boxI) :
    a < m fig C ↔ ∀ y ∈ boxB, a < D fig C y := by
  refine ⟨fun h _ hy => h.trans_le (m_le_D fig hC hy), fun h => ?_⟩
  rw [← D_minAngles fig hC]
  exact h _ (minAngles_mem_boxB fig hC)

theorem m_lt_iff (hC : C ∈ boxI) :
    m fig C < a ↔ ∃ y ∈ boxB, D fig C y < a := by
  constructor
  · intro h
    exact ⟨_, minAngles_mem_boxB fig hC, (D_minAngles fig hC).trans_lt h⟩
  · rintro ⟨y, hy, h⟩
    exact (m_le_D fig hC hy).trans_lt h

theorem D_level_growth (hC : C ∈ boxI) (hC' : C' ∈ boxI) (hlt : C < C') (hy : y ∈ boxB) :
    2 * (C' - C) < D fig C' y - D fig C y ∧
      D fig C' y - D fig C y < 3 * (C' - C) := by
  have hs : Icc C C' ⊆ boxI := Icc_subset_Icc hC.1 hC'.2
  have hd : DifferentiableOn ℝ (fun c => D fig c y) (Icc C C') :=
    fun _ hc => (differentiableAt_D_level fig (hs hc) hy).differentiableWithinAt
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope _ hlt hd.continuousOn (hd.mono Ioo_subset_Icc_self)
  have hb : 2 < D_C fig c y ∧ D_C fig c y < 3 :=
    fig.hD_C_bounds c (hs (Ioo_subset_Icc_self hc)) y hy
  rw [D_C, he] at hb
  exact ⟨(lt_div_iff₀ (sub_pos.mpr hlt)).mp hb.1, (div_lt_iff₀ (sub_pos.mpr hlt)).mp hb.2⟩

theorem m_growth (hC : C ∈ boxI) (hC' : C' ∈ boxI) (hlt : C < C') :
    2 * (C' - C) < m fig C' - m fig C ∧
      m fig C' - m fig C < 3 * (C' - C) := by
  have hy := minAngles_mem_boxB fig hC
  have hy' := minAngles_mem_boxB fig hC'
  constructor
  · calc
      _ < D fig C' (minAngles fig hC') - D fig C (minAngles fig hC') :=
        (D_level_growth fig hC hC' hlt hy').1
      _ ≤ _ := sub_le_sub (D_minAngles fig hC').le (m_le_D fig hC hy')
  · calc
      _ ≤ D fig C' (minAngles fig hC) - D fig C (minAngles fig hC) :=
        sub_le_sub (m_le_D fig hC' hy) (D_minAngles fig hC).le
      _ < _ := (D_level_growth fig hC hC' hlt hy).2

theorem strictMonoOn_m : StrictMonoOn (m fig) boxI := by
  intro C hC C' hC' hlt
  exact sub_pos.mp ((mul_pos zero_lt_two (sub_pos.mpr hlt)).trans (m_growth fig hC hC' hlt).1)

theorem dist_m_bounds (hC : C ∈ boxI) (hC' : C' ∈ boxI) (hne : C ≠ C') :
    2 * dist C C' < dist (m fig C) (m fig C') ∧
      dist (m fig C) (m fig C') < 3 * dist C C' := by
  wlog hlt : C' < C generalizing C C'
  · rw [dist_comm C C', dist_comm (m fig C) (m fig C')]
    exact this hC' hC hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne)
  rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hlt),
    abs_of_pos (sub_pos.mpr (strictMonoOn_m fig hC' hC hlt))]
  exact m_growth fig hC' hC hlt

theorem lipschitzOnWith_m : LipschitzOnWith 3 (m fig) boxI := by
  refine LipschitzOnWith.of_dist_le_mul fun C hC C' hC' => ?_
  rcases eq_or_ne C C' with rfl | hne
  · simp
  rw [NNReal.coe_ofNat]
  exact (dist_m_bounds fig hC hC' hne).2.le

theorem continuousOn_m : ContinuousOn (m fig) boxI :=
  (lipschitzOnWith_m fig).continuousOn

end

end DelaunayChains.LimitFigure
