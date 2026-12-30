import DelaunayDirect.WordTransfer.CapMonotonicity
import DelaunayDirect.WordTransfer.SideParameters

namespace DelaunayDirect.WordTransfer

open DirectModel Real Set

noncomputable section

variable {S : Finset Pt} {D : DelaunayTriangulation S} {f g : S → ℝ}

theorem EdgeLabels.add_const (hf : EdgeLabels D f) (c : ℝ) :
    EdgeLabels D (fun p => f p + c) := by
  intro A B h
  rw [add_sub_add_right_eq_sub]
  exact hf A B h

namespace Cap

variable {H : ℝ → ℝ → ℝ → ℝ → ℝ} {F : QueryFrame} {P : Pt}

def H1 (H : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ γ φ θ ψ₁ ψ₂, Omega γ φ θ → |H γ φ θ ψ₂ - H γ φ θ ψ₁| ≤ |ψ₂ - ψ₁|

theorem FaceBounds.h1 (hf : FaceBounds H) : H1 H :=
  fun _ _ _ _ _ hd => hf.lip _ _ _ _ _ hd.1 hd.2

theorem TrialParams.expr_change {φ z a θ : ℝ} (p : TrialParams φ z a)
    (ht : θ ∈ Ioo 0 π) (h1 : H1 H) (z' : ℝ) :
    |expr H φ z' a θ - expr H φ z a θ| ≤ |z' - z| := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hd : Omega (arcsin (argument φ a θ)) φ θ := p.curve_mem_domain ht
  have h := h1 _ _ _ (φ + z' * sin θ) (φ + z * sin θ) hd
  rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, abs_of_pos hs, abs_sub_comm z z'] at h
  simp only [expr, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  exact h

def tilted (F : QueryFrame) (f : S → ℝ) (p : S) : ℝ := f p - U0_cap * F.X p.val

structure EdgeNode (D : DelaunayTriangulation S) (F : QueryFrame) (P : Pt) where
  A : S
  B : S
  edge : D.graph.Adj A B
  inside : Sbtw ℝ B.val P A.val
  ordered : F.Y B.val < F.Y A.val
  θ : ℝ
  trial : θ ∈ Ioo 0 π

namespace EdgeNode

variable (n : EdgeNode D F P)

def φ : ℝ := arccos ((F.X n.A.val - F.X n.B.val) / dist n.A n.B) - π / 2
def w : ℝ := (F.Y P - F.Y n.B.val) / (F.Y n.A.val - F.Y n.B.val)
def a : ℝ := (1 - 2 * n.w) * cos n.φ
def z (f : S → ℝ) : ℝ := (f n.A - f n.B) / dist n.A n.B

theorem length_pos : 0 < dist n.A n.B := dist_pos.mpr n.edge.1

theorem direction :
    n.φ ∈ Ioo (-(π / 2)) (π / 2) ∧
    F.X n.A.val - F.X n.B.val = dist n.A n.B * (-sin n.φ) ∧
    F.Y n.A.val - F.Y n.B.val = dist n.A n.B * cos n.φ := by
  obtain ⟨⟨hl, hu⟩, hx, hy⟩ := QueryFrame.upper_semicircle n.length_pos
    (sub_pos.mpr n.ordered) (F.dist_sq n.A.val n.B.val)
  rw [φ, sin_sub_pi_div_two, neg_neg, cos_sub_pi_div_two]
  exact ⟨⟨by linarith, by linarith⟩, hx.symm, hy.symm⟩

theorem weight : n.w ∈ Ioo (0 : ℝ) 1 ∧ P = AffineMap.lineMap n.B.val n.A.val n.w := by
  obtain ⟨t, ht, he⟩ := n.inside.mem_image_Ioo
  have hw : n.w = t := by
    rw [w, div_eq_iff (sub_pos.mpr n.ordered).ne', ← congrArg F.Y he, F.Y_lineMap]
    ring
  rw [hw]
  exact ⟨ht, he.symm⟩

theorem params (hf : EdgeLabels D f) : TrialParams n.φ (n.z f) n.a := by
  refine ⟨n.direction.1, ?_, ?_⟩
  · rw [z, abs_div, abs_of_pos n.length_pos, div_le_one n.length_pos]
    exact hf _ _ n.edge
  · have hc := cos_pos_of_mem_Ioo n.direction.1
    rw [a, abs_mul, abs_of_pos hc]
    apply mul_lt_of_lt_one_left hc
    obtain ⟨hl, hu⟩ := n.weight.1
    rw [abs_lt]
    constructor <;> linarith

def value (H : ℝ → ℝ → ℝ → ℝ → ℝ) (f : S → ℝ) : ℝ :=
  (tilted F f n.A + tilted F f n.B) / 2 +
    dist n.A n.B / 2 * expr H n.φ (n.z f) n.a n.θ

theorem value_eq (H : ℝ → ℝ → ℝ → ℝ → ℝ) (f : S → ℝ) :
    let γ := arcsin (argument n.φ n.a n.θ)
    let ψ := n.φ + n.z f * sin n.θ
    let R := dist n.A n.B / (2 * sin n.θ)
    n.value H f = (tilted F f n.A + tilted F f n.B) / 2 +
      R * (P_pi2 - n.θ - U0_cap * cos n.θ * cos n.φ - H γ n.φ n.θ ψ) := by
  simp only [value, expr, argument]
  ring

theorem abs_change (h1 : H1 H) (hf : EdgeLabels D f) (g : S → ℝ) :
    let δ := fun p => g p - f p
    |n.value H g - n.value H f - (δ n.A + δ n.B) / 2| ≤ |δ n.A - δ n.B| / 2 := by
  intro δ
  have hp := half_pos n.length_pos
  calc
    _ = |dist n.A n.B / 2 *
          (expr H n.φ (n.z g) n.a n.θ - expr H n.φ (n.z f) n.a n.θ)| := by
      unfold value tilted δ
      congr 1
      ring
    _ ≤ dist n.A n.B / 2 * |n.z g - n.z f| := by
      rw [abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left ((n.params hf).expr_change n.trial h1 _) hp.le
    _ = _ := by
      rw [z, z, ← sub_div, abs_div, abs_of_pos n.length_pos,
        show g n.A - g n.B - (f n.A - f n.B) = δ n.A - δ n.B by unfold δ; ring]
      field_simp [n.length_pos.ne']

private theorem change_le_max (h1 : H1 H) (hf : EdgeLabels D f) (g : S → ℝ) :
    n.value H g - n.value H f ≤ max (g n.A - f n.A) (g n.B - f n.B) := by
  have h := (abs_le.mp (n.abs_change h1 hf g)).2
  rcases le_total (g n.A - f n.A) (g n.B - f n.B) with hle | hle
  · rw [max_eq_right hle]
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
    linarith only [h]
  · rw [max_eq_left hle]
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
    linarith only [h]

theorem change_mem (h1 : H1 H) (hf : EdgeLabels D f) (hg : EdgeLabels D g) :
    let δ := fun p => g p - f p
    n.value H g - n.value H f ∈ Icc (min (δ n.A) (δ n.B)) (max (δ n.A) (δ n.B)) := by
  refine ⟨?_, n.change_le_max h1 hf g⟩
  have h := n.change_le_max h1 hg f
  rwa [← neg_sub (n.value H g), ← neg_sub (g n.A), ← neg_sub (g n.B),
    max_neg_neg, neg_le_neg_iff] at h

end EdgeNode
end Cap
end
end DelaunayDirect.WordTransfer
