module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliarySeparatorContacts
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Fin.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice.SeparatorLimits

open Set AffineMap TerminalRefinement

variable {M B n : ℕ} {r₀ : ℝ} (D : SeparatorLimits M B r₀ n) {i j f l h : Fin n}

private def Horizontal (i : Fin n) : Prop := (D.L i).im = (D.U i).im

private def leftEnd (i : Fin n) : ℝ := min (D.L i).re (D.U i).re

private def rightEnd (i : Fin n) : ℝ := max (D.L i).re (D.U i).re

private theorem re_ne (hi : D.Horizontal i) : (D.L i).re ≠ (D.U i).re :=
  fun e => D.ne i (Complex.ext e hi)

private theorem endpoints (hi : D.Horizontal i) :
    ((D.leftEnd i : ℂ) = D.L i ∧ (D.rightEnd i : ℂ) = D.U i) ∨
    ((D.leftEnd i : ℂ) = D.U i ∧ (D.rightEnd i : ℂ) = D.L i) := by
  have hl : (D.L i).im = 0 := le_antisymm (D.lower i) ((D.upper i).trans_eq hi.symm)
  have hu : (D.U i).im = 0 := hi.symm.trans hl
  unfold leftEnd rightEnd
  rcases le_total (D.L i).re (D.U i).re with he | he
  · rw [min_eq_left he, max_eq_right he]
    exact .inl ⟨Complex.ext rfl hl.symm, Complex.ext rfl hu.symm⟩
  · rw [min_eq_right he, max_eq_left he]
    exact .inr ⟨Complex.ext rfl hu.symm, Complex.ext rfl hl.symm⟩

private theorem intervals (hi : D.Horizontal i) :
    Complex.ofReal '' Ioo (D.leftEnd i) (D.rightEnd i) = openSegment ℝ (D.L i) (D.U i) ∧
    Complex.ofReal '' Icc (D.leftEnd i) (D.rightEnd i) = segment ℝ (D.L i) (D.U i) := by
  have hab : D.leftEnd i < D.rightEnd i := min_lt_max.mpr (D.re_ne hi)
  rw [ofReal_image_Ioo_eq_openSegment hab, ofReal_image_Icc_eq_segment hab.le]
  rcases D.endpoints hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
    exact ⟨rfl, rfl⟩
  · rw [ha, hb]
    exact ⟨openSegment_symm _ _ _, segment_symm _ _ _⟩

private theorem mark_mem (hi : D.Horizontal i) :
    D.u i ∈ Ioo (D.leftEnd i) (D.rightEnd i) := by
  apply Complex.isometry_ofReal.injective.mem_set_image.mp
  rw [(D.intervals hi).1]
  exact D.onSide i

private theorem rightEnd_lt_one (hi : D.Horizontal i) (ha : D.leftEnd i < 0) :
    D.rightEnd i < 1 := by
  obtain ⟨hl, hu⟩ := D.mark_mem hi
  have hp := (D.product_mem i).2
  have hprod : dist (D.leftEnd i : ℂ) (D.u i) * dist (D.rightEnd i : ℂ) (D.u i) ≤
      D.u i * (1 - D.u i) := by
    rcases D.endpoints hi with ⟨he, he'⟩ | ⟨he, he'⟩
    · rwa [he, he', mul_comm]
    · rwa [he, he']
  rw [dist_comm (D.leftEnd i : ℂ), Complex.isometry_ofReal.dist_eq,
    Complex.isometry_ofReal.dist_eq, Real.dist_eq, Real.dist_eq,
    abs_of_pos (sub_pos.mpr hl), abs_of_pos (sub_pos.mpr hu)] at hprod
  have hlt : D.u i < D.u i - D.leftEnd i := lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ ha)
  have hs := (mul_lt_mul_of_pos_right hlt (sub_pos.mpr hu)).trans_le hprod
  exact (sub_lt_sub_iff_right _).mp ((mul_lt_mul_iff_right₀ (D.interior i).1).mp hs)

private theorem horizontal_iff_of_inter {X : ℂ} (hij : i.succ = j.castSucc)
    (hi : X ∈ openSegment ℝ (D.L i) (D.U i)) (hj : X ∈ openSegment ℝ (D.L j) (D.U j)) :
    D.Horizontal i ↔ D.Horizontal j := by
  have hd := D.transitDet_eq_zero_of_inter hij hi hj
  simp only [transitDet, Complex.sub_re, Complex.sub_im] at hd
  unfold Horizontal
  constructor
  · intro he
    rw [he, sub_self, zero_mul, sub_zero] at hd
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr
      (D.re_ne he).symm))).symm
  · intro he
    rw [he, sub_self, mul_zero, zero_sub, neg_eq_zero] at hd
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr
      (D.re_ne he).symm))).symm

private theorem preceding_le (hij : i.succ = j.castSucc)
    (hi : ¬ D.Horizontal i) (hj : D.Horizontal j) : D.u i ≤ D.leftEnd j := by
  by_contra! hlt
  have hu := D.monotone_u (Fin.succ_le_castSucc_iff.mp hij.le).le
  apply hi
  refine (D.horizontal_iff_of_inter hij (D.onSide i) ?_).mpr hj
  rw [← (D.intervals hj).1]
  exact ⟨_, ⟨hlt, hu.trans_lt (D.mark_mem hj).2⟩, rfl⟩

private theorem le_following (hij : i.succ = j.castSucc)
    (hi : D.Horizontal i) (hj : ¬ D.Horizontal j) : D.rightEnd i ≤ D.u j := by
  by_contra! hlt
  have hu := D.monotone_u (Fin.succ_le_castSucc_iff.mp hij.le).le
  apply hj
  refine (D.horizontal_iff_of_inter hij ?_ (D.onSide j)).mp hi
  rw [← (D.intervals hi).1]
  exact ⟨_, ⟨(D.mark_mem hi).1.trans_le hu, hlt⟩, rfl⟩

private theorem le_of_lt_next {k : Fin n} (hij : i.succ = j.castSucc) (hk : k < j) : k ≤ i :=
  Fin.succ_le_succ_iff.mp ((Fin.succ_le_castSucc_iff.mpr hk).trans_eq hij.symm)

private theorem maximal_block {P : Fin n → Prop} (hex : ∃ i, P i) :
    ∃ f l : Fin n, f ≤ l ∧ (∀ i ∈ Icc f l, P i) ∧
      (∀ i : Fin n, i.succ = f.castSucc → ¬ P i) ∧
      (∀ j : Fin n, l.succ = j.castSucc → ¬ P j) := by
  obtain ⟨f, hf, hmin⟩ := Set.exists_min_image {i | P i} id (toFinite _) hex
  let ends := {l : Fin n | f ≤ l ∧ ∀ i ∈ Icc f l, P i}
  have hf' : f ∈ ends := ⟨le_rfl, by simpa using (show P f from hf)⟩
  obtain ⟨l, ⟨hfl, hb⟩, hmax⟩ := Set.exists_max_image ends id (toFinite _) ⟨f, hf'⟩
  refine ⟨f, l, hfl, hb, ?_, ?_⟩
  · exact fun i hi hp => (Fin.succ_le_castSucc_iff.mp hi.le).not_ge (hmin i hp)
  · intro j hj hp
    have hlj := Fin.succ_le_castSucc_iff.mp hj.le
    apply hlj.not_ge
    refine hmax j ⟨hfl.trans hlj.le, ?_⟩
    rintro i ⟨hfi, hij⟩
    rcases hij.eq_or_lt with rfl | hlt
    · exact hp
    · exact hb i ⟨hfi, le_of_lt_next hj hlt⟩

private theorem monotone_of_adjacent {x : Fin n → ℝ}
    (hx : ∀ i j : Fin n, i.succ = j.castSucc → x i ≤ x j) : Monotone x := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n => exact Fin.monotone_iff_le_succ.mpr fun i => hx _ _ (Fin.succ_castSucc i)

private theorem no_left_contact (hfh : f ≤ h)
    (hb : ∀ i ∈ Icc f h, D.Horizontal i)
    (hprev : ∀ i : Fin n, i.succ = f.castSucc → ¬ D.Horizontal i)
    (ha : 0 ≤ D.leftEnd h) (hfirst : ∀ i ∈ Ico f h, D.leftEnd i < 0) : False := by
  have hle (i) (hi : i ∈ Icc f h) : D.leftEnd i ≤ D.leftEnd h := by
    rcases hi.2.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hfirst i ⟨hi.1, hlt⟩).le.trans ha
  let x (i : Fin n) := if i ∈ Icc f h then min (D.u i) (D.leftEnd h) else D.u i
  have hx : Monotone x := by
    apply monotone_of_adjacent
    intro i j hij
    have hij' := Fin.succ_le_castSucc_iff.mp hij.le
    have hu := D.monotone_u hij'.le
    dsimp only [x]
    by_cases hj : j ∈ Icc f h
    · rw [ite_eq_left hj]
      split
      · exact min_le_min hu le_rfl
      · rename_i hi
        have he : j = f := le_antisymm (le_of_not_gt fun hfj =>
          hi ⟨le_of_lt_next hij hfj, hij'.le.trans hj.2⟩) hj.1
        subst j
        exact le_min hu ((D.preceding_le hij (hprev i hij) (hb f hj)).trans (hle f hj))
    · rw [ite_eq_right hj]
      split
      · exact (min_le_left _ _).trans hu
      · exact hu
  have hs (i) : x i ∈ Icc 0 1 ∧ (x i : ℂ) ∈ segment ℝ (D.L i) (D.U i) := by
    dsimp only [x]
    split
    · rename_i hi
      obtain ⟨hl, hu⟩ := D.mark_mem (hb i hi)
      rw [← (D.intervals (hb i hi)).2]
      exact ⟨⟨le_min (D.interior i).1.le ha, (min_le_left _ _).trans (D.interior i).2.le⟩,
        ⟨_, ⟨le_min hl.le (hle i hi), (min_le_left _ _).trans hu.le⟩, rfl⟩⟩
    · exact ⟨Ioo_subset_Icc_self (D.interior i), (D.sbtw i).wbtw.mem_segment⟩
  have hh := hb h (right_mem_Icc.mpr hfh)
  apply not_or.mpr (D.ne_endpoints_of_monotone hx (fun i => (hs i).1) (fun i => (hs i).2) h)
  dsimp only [x]
  rw [ite_eq_left (right_mem_Icc.mpr hfh), min_eq_right (D.mark_mem hh).1.le]
  exact (D.endpoints hh).imp And.left And.left

private theorem no_right_contact (hl : D.Horizontal l)
    (hnext : ∀ j : Fin n, l.succ = j.castSucc → ¬ D.Horizontal j)
    (ha : D.leftEnd l < 0) : False := by
  let x (i : Fin n) := if i = l then D.rightEnd l else D.u i
  have hu := (D.mark_mem hl).2
  have hx : Monotone x := by
    apply monotone_of_adjacent
    intro i j hij
    have hij' := Fin.succ_le_castSucc_iff.mp hij.le
    dsimp only [x]
    by_cases hi : i = l
    · subst i
      rw [ite_eq_left rfl, ite_eq_right hij'.ne']
      exact D.le_following hij hl (hnext j hij)
    · rw [ite_eq_right hi]
      split
      · rename_i hj
        subst j
        exact (D.monotone_u hij'.le).trans hu.le
      · exact D.monotone_u hij'.le
  have hs (i) : x i ∈ Icc 0 1 ∧ (x i : ℂ) ∈ segment ℝ (D.L i) (D.U i) := by
    dsimp only [x]
    split
    · rename_i hi
      subst i
      rw [← (D.intervals hl).2]
      exact ⟨⟨((D.interior l).1.trans hu).le, (D.rightEnd_lt_one hl ha).le⟩,
        ⟨_, right_mem_Icc.mpr ((D.mark_mem hl).1.trans hu).le, rfl⟩⟩
    · exact ⟨Ioo_subset_Icc_self (D.interior i), (D.sbtw i).wbtw.mem_segment⟩
  apply not_or.mpr (D.ne_endpoints_of_monotone hx (fun i => (hs i).1) (fun i => (hs i).2) l)
  dsimp only [x]
  rw [ite_eq_left rfl]
  exact (D.endpoints hl).symm.imp And.right And.right

theorem nonhorizontal (i : Fin n) : (D.L i).im ≠ (D.U i).im := by
  intro hi
  obtain ⟨f, l, hfl, hb, hprev, hnext⟩ := maximal_block (P := D.Horizontal) ⟨i, hi⟩
  let s := {j ∈ Icc f l | 0 ≤ D.leftEnd j}
  by_cases hs : s.Nonempty
  · obtain ⟨h, ⟨hh, ha⟩, hmin⟩ := Set.exists_min_image s id (toFinite _) hs
    apply D.no_left_contact hh.1 (fun j hj => hb j ⟨hj.1, hj.2.trans hh.2⟩) hprev ha
    rintro j ⟨hfj, hjh⟩
    exact lt_of_not_ge fun hj => hjh.not_ge (hmin j ⟨⟨hfj, hjh.le.trans hh.2⟩, hj⟩)
  · exact D.no_right_contact (hb l (right_mem_Icc.mpr hfl)) hnext
      (lt_of_not_ge fun ha => hs ⟨l, right_mem_Icc.mpr hfl, ha⟩)

theorem heights (i : Fin n) : (D.L i).im < 0 ∧ 0 < (D.U i).im := by
  obtain ⟨d, ⟨hp, _⟩, _⟩ := Separator.existsUnique_of_crossing
    (D.interior i) (D.onSide i) (D.nonhorizontal i)
  rcases Sym2.eq_iff.mp hp with ⟨hl, hu⟩ | ⟨hl, _⟩
  · rw [← hl, ← hu]
    exact ⟨d.lower, d.upper⟩
  · exact (d.lower.not_ge (hl.symm ▸ D.upper i)).elim

theorem height_pos (i : Fin n) : 0 < (D.U i).im - (D.L i).im :=
  sub_pos.mpr ((D.heights i).1.trans (D.heights i).2)

def separator (i : Fin n) : Separator where
  L := D.L i
  U := D.U i
  u := D.u i
  lower := (D.heights i).1
  upper := (D.heights i).2
  interior := D.interior i
  onSide := D.onSide i

end DelaunayDirect.SaturatedPrice.SeparatorLimits
