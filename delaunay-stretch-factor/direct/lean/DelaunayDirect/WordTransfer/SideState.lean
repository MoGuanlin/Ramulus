import DelaunayDirect.WordTransfer.SideParameters
import DelaunayDirect.WordTransfer.Supremum

namespace DelaunayDirect.WordTransfer.QueryFrame

open DirectModel Real

noncomputable section

def incidenceValue (F : QueryFrame) (C : ℝ) (T : Triangle) (fA fB : ℝ) (p : PhysState) : ℝ :=
  (fA + fB) / 2 - C * F.X T.circumdisk.center + T.circumdisk.radius * H C p

namespace CrossedSide

variable {F : QueryFrame} (s : F.CrossedSide)

def z (fA fB : ℝ) : ℝ := (fA - fB) / (2 * s.x)
def a : ℝ := F.Y s.W / s.x

theorem abs_z_le {fA fB : ℝ} (hf : |fA - fB| ≤ dist s.A s.B) : |s.z fA fB| ≤ 1 := by
  have hx := mul_pos zero_lt_two s.x_pos
  rw [z, abs_div, abs_of_pos hx, div_le_one hx, s.two_mul_x]
  exact hf

theorem abs_a_lt : |s.a| < sin s.φ := by
  rw [a, abs_div, abs_of_pos s.x_pos, div_lt_iff₀ s.x_pos, mul_comm]
  exact s.midpoint_bound

def state (T : Triangle) (fA fB : ℝ) : PhysState :=
  ⟨s.φ, s.t T, (fA - fB) / (2 * T.circumdisk.radius), F.Y T.circumdisk.center / T.circumdisk.radius⟩

def value (C : ℝ) (T : Triangle) (fA fB : ℝ) : ℝ :=
  F.incidenceValue C T fA fB (s.state T fA fB)

theorem weight_mul_e (T : Triangle) (fA fB : ℝ) :
    T.circumdisk.radius * (s.state T fA fB).e = (fA - fB) / 2 := by
  simp only [state, ← div_div, mul_div_cancel₀ _ T.circumdisk.radius_pos.ne']

namespace Incident

variable {s} {T : Triangle} (h : s.Incident T)

include h

theorem weight_mul_height_residual (fA fB : ℝ) :
    T.circumdisk.radius * ((s.state T fA fB).h - cos s.φ * cos (s.t T)) = F.Y s.W := by
  simp only [state, mul_sub, mul_div_cancel₀ _ T.circumdisk.radius_pos.ne']
  rw [h.center_Y, mul_left_comm T.circumdisk.radius, h.angle.2.1]
  ring

theorem e_eq (fA fB : ℝ) :
    (s.state T fA fB).e = s.z fA fB * sin (s.t T) := by
  apply mul_left_cancel₀ T.circumdisk.radius_pos.ne'
  rw [s.weight_mul_e, mul_left_comm T.circumdisk.radius, h.angle.2.2, z, ← div_div,
    div_mul_cancel₀ _ s.x_pos.ne']

theorem height_eq (fA fB : ℝ) :
    (s.state T fA fB).h = cos s.φ * cos (s.t T) + s.a * sin (s.t T) := by
  rw [← sub_eq_iff_eq_add']
  apply mul_left_cancel₀ T.circumdisk.radius_pos.ne'
  rw [h.weight_mul_height_residual, mul_left_comm T.circumdisk.radius, h.angle.2.2, a,
    div_mul_cancel₀ _ s.x_pos.ne']

theorem state_isInterior {fA fB : ℝ} (hf : |fA - fB| ≤ dist s.A s.B) :
    (s.state T fA fB).IsInterior := by
  have hs := sin_pos_of_pos_of_lt_pi h.angle.1.1 h.angle.1.2
  refine ⟨s.direction.1.1, s.direction.1.2, h.angle.1.1, h.angle.1.2, ?_, ?_⟩
  · rw [h.e_eq, abs_mul, abs_of_pos hs]
    exact mul_le_of_le_one_left hs.le (s.abs_z_le hf)
  · obtain ⟨hlo, hhi⟩ := abs_lt.mp s.abs_a_lt
    rw [h.height_eq, cos_add, cos_sub]
    change cos s.φ * cos (s.t T) - sin s.φ * sin (s.t T) < _ ∧
      _ < cos s.φ * cos (s.t T) + sin s.φ * sin (s.t T)
    rw [sub_eq_add_neg, ← neg_mul]
    exact ⟨by gcongr, by gcongr⟩

theorem state_isInterior_of_edgeLabels {S : Finset Pt} {D : DelaunayTriangulation S}
    {f : S → ℝ} (hT : T ∈ D.triangles) (hf : EdgeLabels D f) :
    let A : S := ⟨s.A, D.vertices_subset T hT h.upper⟩
    let B : S := ⟨s.B, D.vertices_subset T hT h.lower⟩
    (s.state T (f A) (f B)).IsInterior := by
  intro A B
  exact h.state_isInterior (hf.on_triangle hT (A := A) (B := B) h.upper h.lower)

end Incident

end CrossedSide

end

end DelaunayDirect.WordTransfer.QueryFrame
