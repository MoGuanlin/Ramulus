module

public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.SamplingCell
public import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.UnitPolygon.Recovery

open Real Set Metric AddSubgroup

variable {b : ℕ} {V q r τ : ℝ} {Q : ℝ → ℝ → ℝ → ℝ → ℝ} {p : StripPoint}

theorem cellRowError_eq (b : ℕ) :
    cellRowError b = ρ b * (ε b ^ 2 + 120 * ε b ^ 3 + 240 * ε b ^ 9 + 50 * ε b ^ 30) := by
  have := ε_pos b
  unfold cellRowError ρ B α h₀
  field_simp

private theorem ε_le_one_div_32 (hb : 32 ≤ b) : ε b ≤ 1 / 32 := by
  rw [ε_eq_inv_pow, one_div, inv_le_inv₀ (by positivity) (by norm_num)]
  exact (by norm_num : (32 : ℝ) ≤ 2 ^ 5).trans (pow_le_pow_right₀ one_le_two (by omega))

theorem cellRowError_lt_ρ (hb : 32 ≤ b) : cellRowError b < ρ b := by
  have h (n : ℕ) (hn : 2 ≤ n) : ε b ^ n ≤ (1 / 32) ^ 2 :=
    (pow_le_pow_of_le_one (ε_pos b).le (ε_le_one b) hn).trans
      (pow_le_pow_left₀ (ε_pos b).le (ε_le_one_div_32 hb) 2)
  rw [cellRowError_eq]
  apply mul_lt_of_lt_one_right (show 0 < ρ b from pow_pos (ε_pos b) _)
  linarith only [h 2 le_rfl, h 3 (by decide), h 9 (by decide), h 30 (by decide)]

def gridAxis (h a d : ℝ) : Set ℝ := Icc a d ∩ (zmultiples h : Set ℝ)

theorem gridAxis_neg {h a x : ℝ} (hx : x ∈ gridAxis h (-a) a) : -x ∈ gridAxis h (-a) a :=
  ⟨abs_le.mp (by rw [abs_neg]; exact abs_le.mpr hx.1), (zmultiples h).neg_mem hx.2⟩

def gridNodes (b : ℕ) : Set StripPoint :=
  gridAxis (h₀ b) (s b) 1 ×ˢ gridAxis (h₀ b) (-1) 1 ×ˢ gridAxis (h₀ b) (-T b) (T b)

theorem gridNodes_subset_programBox (b : ℕ) : gridNodes b ⊆ programBox b :=
  fun _ hp => ⟨hp.1.1, hp.2.1.1, hp.2.2.1⟩

theorem corners_subset_gridNodes (b : ℕ) :
    {s b, 1} ×ˢ {(-1 : ℝ), 1} ×ˢ {-T b, T b} ⊆ gridNodes b := by
  have hm (n : ℕ) : (ε b)⁻¹ ^ n * h₀ b ∈ zmultiples (h₀ b) := by
    rw [ε_eq_inv_pow, inv_inv]
    simpa only [Int.cast_pow, Int.cast_ofNat] using
      intCast_mul_mem_zmultiples (h₀ b) (((2 : ℤ) ^ b) ^ n)
  have := ε_pos b
  have hs : (ε b)⁻¹ ^ 43 * h₀ b = s b := by unfold h₀ s; field_simp
  have ho : (ε b)⁻¹ ^ 48 * h₀ b = 1 := by unfold h₀; field_simp
  have ht : (ε b)⁻¹ ^ 51 * h₀ b = T b := by unfold h₀ T; field_simp
  have hk : 1 ∈ gridAxis (h₀ b) (-1) 1 :=
    ⟨right_mem_Icc.mpr (by norm_num), ho ▸ hm 48⟩
  have hu : T b ∈ gridAxis (h₀ b) (-T b) (T b) :=
    ⟨right_mem_Icc.mpr (neg_le_self (T_pos b).le), ht ▸ hm 51⟩
  exact prod_mono (pair_subset_iff.mpr
    ⟨⟨left_mem_Icc.mpr (s_le_one b), hs ▸ hm 43⟩, ⟨right_mem_Icc.mpr (s_le_one b), hk.2⟩⟩)
    (prod_mono (pair_subset_iff.mpr ⟨gridAxis_neg hk, hk⟩)
      (pair_subset_iff.mpr ⟨gridAxis_neg hu, hu⟩))

def cellVertices (b : ℕ) (p : StripPoint) : Set StripPoint :=
  {p.1 - h₀ b / 2, p.1 + h₀ b / 2} ×ˢ {p.2.1 - h₀ b / 2, p.2.1 + h₀ b / 2} ×ˢ
    {p.2.2 - h₀ b / 2, p.2.2 + h₀ b / 2}

def gridCenters (b : ℕ) : Set StripPoint := {p | cellVertices b p ⊆ gridNodes b}

theorem mem_gridCenters_iff : p ∈ gridCenters b ↔
    (p.1 - h₀ b / 2, p.2.1 - h₀ b / 2, p.2.2 - h₀ b / 2) ∈ gridNodes b ∧
    (p.1 + h₀ b / 2, p.2.1 + h₀ b / 2, p.2.2 + h₀ b / 2) ∈ gridNodes b := by
  constructor
  · intro hp
    exact ⟨hp (by simp [cellVertices]), hp (by simp [cellVertices])⟩
  · rintro ⟨hl, hu⟩
    exact prod_mono (pair_subset_iff.mpr ⟨hl.1, hu.1⟩)
      (prod_mono (pair_subset_iff.mpr ⟨hl.2.1, hu.2.1⟩) (pair_subset_iff.mpr ⟨hl.2.2, hu.2.2⟩))

theorem gridCenters_subset_programBox (b : ℕ) : gridCenters b ⊆ programBox b := by
  intro p hp
  have hl := gridNodes_subset_programBox b (mem_gridCenters_iff.mp hp).1
  have hu := gridNodes_subset_programBox b (mem_gridCenters_iff.mp hp).2
  have hh := (half_pos (h₀_pos b)).le
  exact ⟨⟨hl.1.1.trans (sub_le_self _ hh), (le_add_of_nonneg_right hh).trans hu.1.2⟩,
    ⟨hl.2.1.1.trans (sub_le_self _ hh), (le_add_of_nonneg_right hh).trans hu.2.1.2⟩,
    hl.2.2.1.trans (sub_le_self _ hh), (le_add_of_nonneg_right hh).trans hu.2.2.2⟩

theorem cellVertices_subset_closedBall (b : ℕ) (p : StripPoint) :
    cellVertices b p ⊆ closedBall p (h₀ b / 2) := by
  have h (x : ℝ) : {x - h₀ b / 2, x + h₀ b / 2} ⊆ closedBall x (h₀ b / 2) := by
    have hx : x - h₀ b / 2 ≤ x + h₀ b / 2 := by linarith only [h₀_pos b]
    rw [Real.closedBall_eq_Icc, pair_subset_iff]
    exact ⟨left_mem_Icc.mpr hx, right_mem_Icc.mpr hx⟩
  obtain ⟨w, k, u⟩ := p
  rw [← closedBall_prod_same, ← closedBall_prod_same]
  exact prod_mono (h w) (prod_mono (h k) (h u))

def allowedRoundings (b : ℕ) (p : StripPoint) : Set ℝ :=
  gridAxis (h₀ b / 4) (-1) 1 ∩ {r | |r - tanh p.2.2| ≤ h₀ b}

abbrev GridRounding (b : ℕ) := (p : gridCenters b) → ↥(allowedRoundings b p)

def testParameters (b : ℕ) : Set ℝ := gridAxis (ε b ^ 20) (-1) 1

theorem testDirection_mem_semicircle (hq : q ∈ testParameters b) :
    stripX q ^ 2 + stripC q ^ 2 = 1 ∧ 0 ≤ stripC q := by
  have h : q ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one q).mpr (abs_le.mpr hq.1)
  unfold stripX stripC
  refine ⟨?_, div_nonneg (sub_nonneg.mpr h) (by positivity)⟩
  field_simp
  ring

abbrev NodalArray (b : ℕ) := gridNodes b → ℝ

def nodalExtension (P : NodalArray b) : StripPoint → ℝ :=
  Function.extend (Subtype.val : gridNodes b → StripPoint) P 0

theorem nodalExtension_apply (P : NodalArray b) (hp : p ∈ gridNodes b) :
    nodalExtension P p = P ⟨p, hp⟩ :=
  Subtype.val_injective.extend_apply P 0 ⟨p, hp⟩

def programRows (b : ℕ) (V : ℝ) (p : StripPoint) (r τ q : ℝ) (D : RowData) : Prop :=
  -rowG τ r D ≤ ρ b ∧
    stripX q * stripX p.1 * rowV p.2.1 r D + stripC q * rowC τ p.1 (stripC p.1) p.2.1 r D -
      stripX p.1 * V ≤ ρ b

structure FeasibleArray (b : ℕ) (V : ℝ) (P : NodalArray b) (rounding : GridRounding b) : Prop where
  price : V ∈ Icc (3 / 2) (8 / 5)
  bound : ∀ p, |P p| ≤ 4
  reverse : ∀ ⦃w k u⦄, (w, k, u) ∈ gridNodes b →
    nodalExtension P (w, -k, -u) = nodalExtension P (w, k, u)
  reflect_one : ∀ ⦃k u⦄, (1, k, u) ∈ gridNodes b →
    nodalExtension P (1, -k, u) = -nodalExtension P (1, k, u)
  edge : ∀ ⦃p v⦄, p ∈ gridNodes b → p + h₀ b • v ∈ gridNodes b →
    (v = (1, 0, 0) ∨ v = (0, 1, 0) ∨ v = (0, 0, 1)) →
    |forwardSlope b (nodalExtension P) p v| ≤ B b ∧
      (v = (1, 0, 0) → forwardSlope b (nodalExtension P) p v ≤ 0)
  rows : ∀ (p : gridCenters b) ⦃c : CellSelection⦄, c.LiesIn b (cellVertices b p) →
    ∀ ⦃τ q⦄, |τ| = 1 → q ∈ testParameters b →
      programRows b V p (rounding p) τ q (c.data b (nodalExtension P))

def sampledArray (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) : NodalArray b :=
  (gridNodes b).domRestrict (sampledValue b Q)

theorem nodalExtension_sampledArray (b : ℕ) (Q : ℝ → ℝ → ℝ → ℝ → ℝ) :
    EqOn (nodalExtension (sampledArray b Q)) (sampledValue b Q) (gridNodes b) :=
  fun _ hp => nodalExtension_apply _ hp

theorem sampledArray_rows (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 2) (hp : p ∈ gridCenters b)
    {c : CellSelection} (hc : c.LiesIn b (cellVertices b p)) (hr : r ∈ allowedRoundings b p)
    (hτ : |τ| = 1) (ht : q ∈ testParameters b) :
    programRows b V p r τ q (c.data b (nodalExtension (sampledArray b Q))) := by
  have hs : cellVertices b p ⊆ gridNodes b := hp
  rw [(hc.mono hs).data_congr (nodalExtension_sampledArray b Q)]
  have hnear := (cellVertices_subset_closedBall b p).trans
    (closedBall_subset_closedBall (half_le_self (h₀_pos b).le))
  have hd := hc.mono (subset_inter (hs.trans (gridNodes_subset_programBox b)) hnear)
  obtain ⟨hl, hl₂⟩ := testDirection_mem_semicircle ht
  obtain ⟨hg, hv⟩ := cellData_rows_le hq hb hV₀ hV (gridCenters_subset_programBox b hp) hd
    hr.1.1 hr.2 hτ hl hl₂
  exact ⟨hg.trans (cellRowError_lt_ρ hb).le, hv.trans (cellRowError_lt_ρ hb).le⟩

theorem sampledArray_feasible (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 8 / 5) (rounding : GridRounding b) :
    FeasibleArray b V (sampledArray b Q) rounding := by
  have hV' : V ≤ 2 := hV.trans (by norm_num)
  have hs := gridNodes_subset_programBox b
  have he := nodalExtension_sampledArray b Q
  refine ⟨⟨hV₀, hV⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact (abs_sampledValue_le_three hq hb hV₀ hV' (hs p.property)).trans (by norm_num)
  · intro w k u hp
    have hp' : (w, -k, -u) ∈ gridNodes b := ⟨hp.1, gridAxis_neg hp.2.1, gridAxis_neg hp.2.2⟩
    rw [he hp', he hp]
    exact sampledValue_reverse hq hb (hs hp)
  · intro k u hp
    have hp' : (1, -k, u) ∈ gridNodes b := ⟨hp.1, gridAxis_neg hp.2.1, hp.2.2⟩
    rw [he hp', he hp]
    exact sampledValue_reflect_one b Q k u
  · intro p v hp hp' hv
    unfold forwardSlope
    rw [he hp', he hp]
    exact sampledValue_edge_bounds hq hb hV₀ hV' (h₀_pos b) (hs hp) (hs hp') hv
  · intro p c hc τ q hτ ht
    exact sampledArray_rows hq hb hV₀ hV' p.property hc (rounding p).property hτ ht

theorem exists_feasibleArray_of_coreValueSpec (hq : CoreValueSpec b V Q) (hb : 32 ≤ b)
    (hV₀ : 3 / 2 ≤ V) (hV : V ≤ 8 / 5) :
    ∃ P : NodalArray b, ∀ rounding : GridRounding b, FeasibleArray b V P rounding :=
  ⟨sampledArray b Q, sampledArray_feasible hq hb hV₀ hV⟩

theorem unitPolygon_bracket {W_b L_b V_W : ℝ} (hb : 32 ≤ b) (rounding : GridRounding b)
    (hW : W_b ≤ V_W)
    (hcore : ∀ V ∈ Icc (3 / 2) (8 / 5), W_b ≤ V → ∃ Q, CoreValueSpec b V Q)
    (hmin : ∀ ⦃V P⦄, FeasibleArray b V P rounding → L_b ≤ V)
    (hrepair : V_W ≤ L_b + 3 * ε b)
    (hgap : 3 / 2 + 3 * ε b < V_W) (hupper : V_W ≤ 8 / 5) :
    (L_b ≤ W_b ∧ W_b ≤ V_W ∧ V_W ≤ L_b + 3 * ε b) ∧
      (W_b ≤ V_W ∧ V_W ≤ W_b + 3 * ε b) := by
  have hv : max (3 / 2) W_b ∈ Icc (3 / 2) (8 / 5) :=
    ⟨le_max_left _ _, max_le (by norm_num) (hW.trans hupper)⟩
  obtain ⟨Q, hq⟩ := hcore _ hv (le_max_right _ _)
  obtain ⟨P, hP⟩ := exists_feasibleArray_of_coreValueSpec hq hb hv.1 hv.2
  have hL := hmin (hP rounding)
  have hlo : 3 / 2 < L_b := lt_of_add_lt_add_right (hgap.trans_le hrepair)
  have hLW : L_b ≤ W_b := (le_max_iff.mp hL).resolve_left hlo.not_ge
  exact ⟨⟨hLW, hW, hrepair⟩, hW, hrepair.trans (add_le_add_left hLW _)⟩

end DelaunayDirect.WeakPrice.UnitPolygon.Recovery
