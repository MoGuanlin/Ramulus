module

public import DelaunayChains.MaximalChain.Stationarity

@[expose] public noncomputable section

namespace DelaunayChains.MaximalChain
open Ladder Set NormedSpace
open scoped InnerProductSpace

variable {n : ℕ} {p q a b : Fin (n + 2)} {C : DiskChain n} {s t : Side}
  {v : Fin (n + 2) → Pt}

@[simp] theorem stripLength_self (a : Fin (n + 2)) (v : Fin (n + 2) → Pt) :
    stripLength a a v = 0 :=
  left_eq_add.mp (stripLength_split (le_refl a) (le_refl a) v)

theorem stripDisks_nonempty (hab : a < b) : (stripDisks a b).Nonempty := by
  cases a using Fin.lastCases with
  | last => exact (hab.not_ge (Fin.le_last _)).elim
  | cast i => exact ⟨i, (mem_stripDisks ..).mpr ⟨le_rfl, Fin.castSucc_lt_iff_succ_le.mp hab⟩⟩

theorem stripDisks_subset (ha : p ≤ a) (hb : b ≤ q) : stripDisks a b ⊆ stripDisks p q := by
  intro i hi
  obtain ⟨hl, hr⟩ := (mem_stripDisks ..).mp hi
  exact (mem_stripDisks ..).mpr ⟨ha.trans hl, hr.trans hb⟩

private theorem displacement_of_direction {d : Pt}
    (hd : ∀ i ∈ stripDisks p q, normalize (visitStep v i) = d)
    (ha : p ≤ a) (hab : a ≤ b) (hb : b ≤ q) :
    v b - v a = stripLength a b v • d := by
  induction b using Fin.induction with
  | zero =>
    obtain rfl := hab.antisymm (Fin.zero_le _)
    simp
  | succ i ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    have hi := Fin.le_castSucc_iff.mpr hlt
    have he := hd i ((mem_stripDisks ..).mpr ⟨ha.trans hi, hb⟩)
    rw [stripLength_split hi i.castSucc_lt_succ.le, stripLength_one, add_smul,
      ← ih hi (i.castSucc_lt_succ.le.trans hb), ← he, dist_eq_norm']
    rw [visitStep, norm_smul_normalize, add_comm (v i.castSucc - v a), sub_add_sub_cancel]

namespace InteriorStripMin

variable (h : InteriorStripMin p q C s t v)
include h

theorem unitStep_eq_of_le {i k : Fin (n + 1)} (hi : i ∈ stripDisks p q)
    (hk : k ∈ stripDisks p q) (hik : i ≤ k) :
    normalize (visitStep v i) = normalize (visitStep v k) := by
  induction k using Fin.induction with
  | zero =>
    obtain rfl := hik.antisymm (Fin.zero_le _)
    rfl
  | succ j ih =>
    rcases hik.eq_or_lt with rfl | hlt
    · rfl
    have hj : j.castSucc.succ ∈ Ioo p q :=
      ⟨((mem_stripDisks ..).mp hi).1.trans_lt (Fin.strictMono_castSucc hlt),
        j.succ.castSucc_lt_succ.trans_le ((mem_stripDisks ..).mp hk).2⟩
    exact (ih (stripDisks_at_gate hj).1 (Fin.le_castSucc_iff.mpr hlt)).trans (h.unitStep_eq hj)

variable (hk : 2 ≤ q.val - p.val)
include hk

theorem stripLength_pos (ha : p ≤ a) (hab : a < b) (hb : b ≤ q) :
    0 < stripLength a b v := by
  refine Finset.sum_pos (fun i hi => ?_) (stripDisks_nonempty hab)
  rw [dist_eq_norm']
  exact norm_pos_iff.mpr (h.visitStep_ne_zero hk (stripDisks_subset ha hb hi))

theorem straight :
    ‖normalize (v q - v p)‖ = 1 ∧
    ∀ i ∈ stripDisks p q, normalize (visitStep v i) = normalize (v q - v p) := by
  have hpq : p < q := by omega
  let i := (stripDisks p q).min' (stripDisks_nonempty hpq)
  have hi : i ∈ stripDisks p q := Finset.min'_mem _ _
  let d := normalize (visitStep v i)
  have hu : ‖d‖ = 1 := norm_normalize (h.visitStep_ne_zero hk hi)
  have hd : ∀ k ∈ stripDisks p q, normalize (visitStep v k) = d :=
    fun k hmem => (h.unitStep_eq_of_le hi hmem (Finset.min'_le _ _ hmem)).symm
  rw [displacement_of_direction hd le_rfl hpq.le le_rfl,
    normalize_smul_of_pos (h.stripLength_pos hk le_rfl hpq le_rfl),
    normalize_eq_self_of_norm_eq_one hu]
  exact ⟨hu, hd⟩

theorem displacement (ha : p ≤ a) (hab : a ≤ b) (hb : b ≤ q) :
    v b - v a = stripLength a b v • normalize (v q - v p) :=
  displacement_of_direction (h.straight hk).2 ha hab hb

theorem stripLength_eq_dist (ha : p ≤ a) (hab : a ≤ b) (hb : b ≤ q) :
    stripLength a b v = dist (v a) (v b) := by
  rw [dist_eq_norm', h.displacement hk ha hab hb, norm_smul,
    Real.norm_of_nonneg (stripLength_nonneg a b v), (h.straight hk).1, mul_one]

theorem crossings_strictMonoOn :
    StrictMonoOn (fun k => dist (v p) (v k)) (Icc p q) := by
  intro a ha b hb hab
  change dist (v p) (v a) < dist (v p) (v b)
  rw [← h.stripLength_eq_dist hk le_rfl ha.1 ha.2,
    ← h.stripLength_eq_dist hk le_rfl hb.1 hb.2, stripLength_split ha.1 hab.le]
  exact lt_add_of_pos_right _ (h.stripLength_pos hk ha.1 hab hb.2)

theorem visit_eq_lineMap (ha : a ∈ Icc p q) :
    v a = AffineMap.lineMap (v p) (v q) (dist (v p) (v a) / dist (v p) (v q)) := by
  have hd := h.displacement hk le_rfl ha.1 ha.2
  rw [h.stripLength_eq_dist hk le_rfl ha.1 ha.2, NormedSpace.normalize,
    smul_smul, ← div_eq_mul_inv, ← dist_eq_norm'] at hd
  rw [AffineMap.lineMap_apply_module']
  exact sub_eq_iff_eq_add.mp hd

theorem visit_mem_openSegment (ha : a ∈ Ioo p q) :
    v a ∈ openSegment ℝ (v p) (v q) := by
  have hpq := (ha.1.trans ha.2).le
  have ha' : a ∈ Icc p q := ⟨ha.1.le, ha.2.le⟩
  have hm := h.crossings_strictMonoOn hk
  have hl : dist (v p) (v p) < dist (v p) (v a) := hm (left_mem_Icc.mpr hpq) ha' ha.1
  have hr : dist (v p) (v a) < dist (v p) (v q) := hm ha' (right_mem_Icc.mpr hpq) ha.2
  rw [dist_self] at hl
  rw [h.visit_eq_lineMap hk ha']
  exact lineMap_mem_openSegment ℝ _ _ ⟨div_pos hl (hl.trans hr), (div_lt_one (hl.trans hr)).mpr hr⟩

theorem forward_direction {j : Fin n} (hj : j.castSucc.succ ∈ Ioo p q) :
    0 < ⟪(C.disk j.succ).center - (C.disk j.castSucc).center, normalize (v q - v p)⟫_ℝ := by
  rw [← (h.straight hk).2 _ (stripDisks_at_gate hj).1]
  exact inner_normalize_pos (h.incidentSteps_ne_zero hj).1 (h.forward hj).1

theorem stripMin_eq_dist :
    stripMin p q C s t = dist (C.pos (tag p s)) (C.pos (tag q t)) := by
  rw [← h.length_eq, h.stripLength_eq_dist hk le_rfl (by omega) le_rfl,
    h.visits.2.1, h.visits.2.2]

theorem boundary_ne : C.pos (tag p s) ≠ C.pos (tag q t) := by
  apply dist_pos.mp
  rw [← h.stripMin_eq_dist hk, ← h.length_eq]
  exact h.stripLength_pos hk le_rfl (by omega) le_rfl

end InteriorStripMin

theorem hasEndpointMin_of_coincident (hk : 2 ≤ q.val - p.val)
    (he : C.pos (tag p s) = C.pos (tag q t)) : HasEndpointMin p q C s t := by
  by_contra hno
  obtain ⟨_, h⟩ := exists_interiorStripMin (by omega) hno
  exact h.boundary_ne hk he

end DelaunayChains.MaximalChain
