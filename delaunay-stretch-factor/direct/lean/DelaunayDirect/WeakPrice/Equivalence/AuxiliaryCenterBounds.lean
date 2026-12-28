module

public import DelaunayDirect.WeakPrice.Equivalence.AuxiliaryHorizontalBlock
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

noncomputable section

namespace DelaunayDirect.SaturatedPrice

open Set Filter
open scoped ComplexConjugate Topology

variable {M B n : ℕ} {r₀ : ℝ}

namespace AuxiliaryDevelopment

theorem exists_incident_separator (hn : 0 < n) (i : Fin (n + 1)) :
    ∃ j : Fin n, i = j.castSucc ∨ i = j.succ := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact ⟨⟨0, hn⟩, .inl rfl⟩
  · exact ⟨j, .inr rfl⟩

variable (D : AuxiliaryDevelopment n) {i : Fin (n + 1)} {j : Fin n}

theorem separator_vertices (h : i = j.castSucc ∨ i = j.succ) :
    (D.separator j).L ∈ range (D.cell i).vertex ∧
      (D.separator j).U ∈ range (D.cell i).vertex := by
  rcases h with rfl | rfl
  · exact ⟨⟨_, (D.exit_endpoints j).1⟩, ⟨_, (D.exit_endpoints j).2⟩⟩
  · exact ⟨⟨_, (D.entry_endpoints j).2⟩, ⟨_, (D.entry_endpoints j).1⟩⟩

theorem center_equation (h : i = j.castSucc ∨ i = j.succ) :
    2 * (conj (D.cell i).center * ((D.separator j).U - (D.separator j).L)).re =
      ‖(D.separator j).U‖ ^ 2 - ‖(D.separator j).L‖ ^ 2 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := D.separator_vertices h
  rw [← (D.cell i).interpolant_sub, ← ha, ← hb, (D.cell i).interpolant_vertex,
    (D.cell i).interpolant_vertex]

theorem separator_dist_center (h : i = j.castSucc ∨ i = j.succ) :
    dist (D.separator j).L (D.cell i).center = (D.cell i).radius ∧
      dist (D.separator j).U (D.cell i).center = (D.cell i).radius := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := D.separator_vertices h
  rw [← ha, ← hb]
  exact ⟨(D.cell i).dist_vertex_center a, (D.cell i).dist_vertex_center b⟩

end AuxiliaryDevelopment

namespace Separator

variable (d : Separator)

def centerImBound : ℝ :=
  (|(‖d.U‖ ^ 2 - ‖d.L‖ ^ 2) / 2| + |d.U.re - d.L.re|) / (d.U.im - d.L.im)

theorem abs_center_im_le {o : ℂ} (hr : o.re ∈ Icc (0 : ℝ) 1)
    (he : 2 * (conj o * (d.U - d.L)).re = ‖d.U‖ ^ 2 - ‖d.L‖ ^ 2) :
    |o.im| ≤ d.centerImBound := by
  have him : o.im * (d.U.im - d.L.im) =
      (‖d.U‖ ^ 2 - ‖d.L‖ ^ 2) / 2 - o.re * (d.U.re - d.L.re) := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im] at he
    linarith only [he]
  rw [centerImBound, le_div_iff₀ d.height_pos, ← abs_of_pos d.height_pos, ← abs_mul, him]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_nonneg hr.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hr.2

end Separator

theorem IsAuxiliaryThreshold.radius_mem (hr : IsAuxiliaryThreshold M B r₀)
    (hw : weakPrices.Nonempty) (hM : 3 ≤ M) {T : AuxiliaryTest n}
    (hT : ⟨n, T⟩ ∈ thresholdFamily M B r₀) (i : Fin (n + 1)) :
    (T.cell i).radius ∈ Icc (separatorClearance M B r₀)
      (1 + 1 / (4 * separatorClearance M B r₀) + ‖(T.cell i).center‖) := by
  obtain ⟨j, hj⟩ := AuxiliaryDevelopment.exists_incident_separator
    (Nat.lt_of_succ_lt_succ (hr.two_le_cells hT)) i
  obtain ⟨hl, hu⟩ := T.separator_dist_center hj
  constructor
  · have h := (hr.separator_length_mem hw hM hT j).1.trans
      (dist_triangle_right _ _ (T.cell i).center)
    rw [hl, hu, ← two_mul] at h
    exact (mul_le_mul_iff_right₀ two_pos).mp h
  · rw [← hl]
    exact (dist_le_norm_add_norm _ _).trans
      (add_le_add (hr.separator_norm_le hw hM hT j).1 le_rfl)

namespace SeparatorLimits

variable (D : SeparatorLimits M B r₀ n)

theorem tendsto_centerImBound (j : Fin n) :
    Tendsto (fun k => ((D.test k).separator j).centerImBound) atTop
      (𝓝 (D.separator j).centerImBound) := by
  have hu := D.tendsto_U j
  have hl := D.tendsto_L j
  have hs := ((hu.norm.pow 2).sub (hl.norm.pow 2)).div_const 2
  exact (hs.abs.add (hu.re.sub hl.re).abs).div (hu.im.sub hl.im) (D.height_pos j).ne'

theorem exists_center_im_bound :
    ∃ A : ℝ, ∀ k i, |((D.test k).cell i).center.im| ≤ A := by
  choose b hb using fun j => (D.tendsto_centerImBound j).bddAbove_range
  obtain ⟨A, hA⟩ := Finite.exists_le b
  refine ⟨A, fun k i => ?_⟩
  obtain ⟨j, hj⟩ := AuxiliaryDevelopment.exists_incident_separator D.pos i
  have hr := (D.test k).center_re_mem (fun r => ((D.test k).strictlyLegal r).le) i
  have hi := ((D.test k).separator j).abs_center_im_le hr ((D.test k).center_equation hj)
  exact hi.trans ((hb j (mem_range_self k)).trans (hA j))

theorem exists_center_norm_bound :
    ∃ A : ℝ, ∀ k i, ‖((D.test k).cell i).center‖ ≤ A := by
  obtain ⟨A, hA⟩ := D.exists_center_im_bound
  refine ⟨1 + A, fun k i => ?_⟩
  have hr := (D.test k).center_re_mem (fun r => ((D.test k).strictlyLegal r).le) i
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ (hA k i))
  exact (abs_of_nonneg hr.1).trans_le hr.2

theorem exists_circle_bounds :
    ∃ R : ℝ, 0 < R ∧ ∀ k,
      (∀ i, ‖((D.test k).cell i).center‖ ≤ R ∧
        ((D.test k).cell i).radius ∈ Icc (separatorClearance M B r₀) R ∧
        ∀ z ∈ ((D.test k).cell i).hull, ‖z‖ ≤ R) ∧
      ∀ v, ‖(D.test k).develop v‖ ≤ R := by
  obtain ⟨A, hA⟩ := D.exists_center_norm_bound
  let R := 1 + 1 / (4 * separatorClearance M B r₀) + A
  have ha := (norm_nonneg _).trans (hA 0 0)
  have hR : 0 < R := by
    have hc := D.clearance_pos
    unfold R
    positivity
  refine ⟨A + R, add_pos_of_nonneg_of_pos ha hR, fun k => ?_⟩
  have hr (i) : ((D.test k).cell i).radius ∈ Icc (separatorClearance M B r₀) R :=
    Icc_subset_Icc le_rfl (add_le_add le_rfl (hA k i))
      (D.threshold.radius_mem D.prices D.reserve (D.mem k) i)
  have hull (i) (z) (hz : z ∈ ((D.test k).cell i).hull) : ‖z‖ ≤ A + R :=
    (norm_le_of_mem_closedBall (((D.test k).cell i).hull_subset_closedBall hz)).trans
      (add_le_add (hA k i) (hr i).2)
  refine ⟨fun i => ⟨(hA k i).trans (le_add_of_nonneg_right hR.le),
    ⟨(hr i).1, (hr i).2.trans (le_add_of_nonneg_left ha)⟩, hull i⟩, fun v => ?_⟩
  obtain ⟨i, a, rfl⟩ := (D.test k).exists_vertexMap v
  rw [(D.test k).develop_vertexMap]
  exact hull i _ (((D.test k).cell i).vertex_mem a)

end SeparatorLimits

end DelaunayDirect.SaturatedPrice
