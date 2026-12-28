module

public import DelaunayDirect.NumericInterface.UpperWallCapContact
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect

open Set

namespace WallCap

def contactNode (a : ℝ) (i : ℕ) : ℝ := a + (i : ℝ) / 16000

theorem contactNode_zero (a : ℝ) : contactNode a 0 = a := by simp [contactNode]

theorem contactNode_x_last : contactNode xLo 16 = 1 := by norm_num [contactNode, xLo]

theorem contactNode_y_last : contactNode yLo 32 = yHi := by norm_num [contactNode, yLo, yHi]

theorem strictMono_contactNode (a : ℝ) : StrictMono (contactNode a) :=
  fun _ _ h => add_lt_add_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr h) (by norm_num)) _

variable {n : ℕ}

def contactInterval (a : ℝ) (i : Fin n) : Set ℝ :=
  Icc (contactNode a i.val) (contactNode a (i.val + 1))

theorem iUnion_contactInterval (a : ℝ) (m : ℕ) :
    (⋃ i : Fin (m + 1), contactInterval a i) = Icc a (contactNode a (m + 1)) := by
  induction m with
  | zero =>
    rw [iUnion_fin_add_one_eq_iUnion_castSucc, iUnion_of_empty, empty_union]
    change Icc (contactNode a 0) (contactNode a 1) = _
    rw [contactNode_zero]
  | succ m ih =>
    rw [iUnion_fin_add_one_eq_iUnion_castSucc]
    change (⋃ i : Fin (m + 1), contactInterval a i) ∪
      Icc (contactNode a (m + 1)) (contactNode a (m + 1 + 1)) = _
    rw [ih]
    have hm := (strictMono_contactNode a).monotone
    exact Icc_union_Icc_eq_Icc ((contactNode_zero a).symm.le.trans (hm (Nat.zero_le _)))
      (hm (Nat.le_succ _))

abbrev ContactIndex := Fin 16 × Fin 32

def contactCell (k : ContactIndex) : Set (ℝ × ℝ) :=
  contactInterval xLo k.1 ×ˢ contactInterval yLo k.2

theorem contactGrid_eq : (⋃ k, contactCell k) = contactRect := by
  unfold contactCell contactRect
  rw [iUnion_prod (contactInterval xLo) (contactInterval yLo), iUnion_contactInterval xLo 15,
    iUnion_contactInterval yLo 31, contactNode_x_last, contactNode_y_last]

theorem contactCell_subset (k : ContactIndex) : contactCell k ⊆ contactRect := by
  rw [← contactGrid_eq]
  exact subset_iUnion contactCell k

end WallCap

open WallCap

namespace ODERootData

variable (R : ODERootData)

def wallCapContactCell (k : ContactIndex) : Set (ℝ × ℝ) :=
  Prod.map R.wallCapPhase R.wallCapPhase '' contactCell k

theorem wallCapContactGrid_eq : (⋃ k, R.wallCapContactCell k) = R.wallCapContact := by
  rw [wallCapContact, ← contactGrid_eq, image_iUnion]
  rfl

theorem wallCapContactGrid_iff (F : ℝ → ℝ → Prop) :
    (∀ k x y, (x, y) ∈ contactCell k → F (R.wallCapPhase x) (R.wallCapPhase y)) ↔
      ∀ θ ξ, (θ, ξ) ∈ R.wallCapContact → F θ ξ := by
  constructor
  · intro h θ ξ hz
    rw [← R.wallCapContactGrid_eq] at hz
    obtain ⟨k, ⟨x, y⟩, hxy, he⟩ := mem_iUnion.mp hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact h k x y hxy
  · intro h k x y hxy
    exact h _ _ (R.wallCapPhase_mem_contact_iff.mpr (contactCell_subset k hxy))

def wallCapNormalized (x y : ℝ) : ℝ := R.wallCap (R.wallCapPhase x) (R.wallCapPhase y)

def wallCapX (x y : ℝ) : ℝ :=
  (R.p + 3 / 4) * R.wallCapTheta (R.wallCapPhase x) (R.wallCapPhase y)

def wallCapY (x y : ℝ) : ℝ :=
  (R.p + 3 / 4) * R.wallCapXi (R.wallCapPhase x) (R.wallCapPhase y)

def wallCapXX (x y : ℝ) : ℝ :=
  (R.p + 3 / 4) ^ 2 * R.wallCapThetaTheta (R.wallCapPhase x) (R.wallCapPhase y)

def wallCapXY (x y : ℝ) : ℝ :=
  (R.p + 3 / 4) ^ 2 * R.wallCapThetaXi (R.wallCapPhase x) (R.wallCapPhase y)

def wallCapYY (x y : ℝ) : ℝ :=
  (R.p + 3 / 4) ^ 2 * R.wallCapXiXi (R.wallCapPhase x) (R.wallCapPhase y)

def wallCapNormalizedDet (x y : ℝ) : ℝ :=
  R.wallCapXX x y * R.wallCapYY x y - R.wallCapXY x y ^ 2

variable {X Y : ℝ → ℝ} {r u v x y θ ξ : ℝ}

theorem hasDerivAt_wallCapPhase_comp (hX : HasDerivAt X u r) :
    HasDerivAt (fun t => R.wallCapPhase (X t)) ((R.p + 3 / 4) * u) r :=
  (hX.const_mul (R.p + 3 / 4)).const_add (-3 / 4)

theorem hasDerivAt_wallCapNormalized (hX : HasDerivAt X u r) (hY : HasDerivAt Y v r)
    (hθ : R.wallCapPhase (X r) ∈ Icc (-R.D) R.p)
    (hξ : R.wallCapPhase (Y r) ∈ Icc (-R.D) R.p)
    (hL : -R.wallCapPhase (X r) - R.wallCapPhase (Y r) ∈ Ioc 0 1.1) :
    HasDerivAt (fun t => R.wallCapNormalized (X t) (Y t))
      (R.wallCapX (X r) (Y r) * u + R.wallCapY (X r) (Y r) * v) r := by
  refine (R.hasDerivAt_wallCap (R.hasDerivAt_wallCapPhase_comp hX)
    (R.hasDerivAt_wallCapPhase_comp hY) hθ hξ hL).congr_deriv ?_
  rw [wallCapSlope, wallCapX, wallCapY]
  ring

theorem wallCapNormalizedDet_eq (x y : ℝ) :
    R.wallCapNormalizedDet x y =
      (R.p + 3 / 4) ^ 4 * R.wallCapDet (R.wallCapPhase x) (R.wallCapPhase y) := by
  rw [wallCapNormalizedDet, wallCapXX, wallCapXY, wallCapYY, wallCapDet]
  ring

theorem wallCapXX_neg_iff (x y : ℝ) :
    R.wallCapXX x y < 0 ↔ R.wallCapThetaTheta (R.wallCapPhase x) (R.wallCapPhase y) < 0 := by
  rw [wallCapXX, ← not_le, mul_nonneg_iff_of_pos_left (pow_pos R.wallCapPhase_scale_pos 2), not_le]

theorem wallCapNormalizedDet_pos_iff (x y : ℝ) :
    0 < R.wallCapNormalizedDet x y ↔ 0 < R.wallCapDet (R.wallCapPhase x) (R.wallCapPhase y) := by
  rw [R.wallCapNormalizedDet_eq, mul_pos_iff_of_pos_left (pow_pos R.wallCapPhase_scale_pos 4)]

theorem wallCapXX_neg_on_cells_iff :
    (∀ k x y, (x, y) ∈ contactCell k → R.wallCapXX x y < 0) ↔
      ∀ θ ξ, (θ, ξ) ∈ R.wallCapContact → R.wallCapThetaTheta θ ξ < 0 := by
  simp_rw [R.wallCapXX_neg_iff]
  exact R.wallCapContactGrid_iff (fun θ ξ => R.wallCapThetaTheta θ ξ < 0)

theorem wallCapNormalizedDet_pos_on_cells_iff :
    (∀ k x y, (x, y) ∈ contactCell k → 0 < R.wallCapNormalizedDet x y) ↔
      ∀ θ ξ, (θ, ξ) ∈ R.wallCapContact → 0 < R.wallCapDet θ ξ := by
  simp_rw [R.wallCapNormalizedDet_pos_iff]
  exact R.wallCapContactGrid_iff (fun θ ξ => 0 < R.wallCapDet θ ξ)

variable (h₁₁ : ∀ k x y, (x, y) ∈ contactCell k → R.wallCapXX x y < 0)
  (hdet : ∀ k x y, (x, y) ∈ contactCell k → 0 < R.wallCapNormalizedDet x y)
include h₁₁ hdet

theorem wallCap_nonpos_of_contactGrid (hz : (θ, ξ) ∈ R.wallCapContact) : R.wallCap θ ξ ≤ 0 :=
  R.wallCap_nonpos_on_contact (R.wallCapXX_neg_on_cells_iff.mp h₁₁)
    (R.wallCapNormalizedDet_pos_on_cells_iff.mp hdet) hz

theorem wallCapNormalized_nonpos_on_contact (hz : (x, y) ∈ contactRect) :
    R.wallCapNormalized x y ≤ 0 :=
  R.wallCap_nonpos_of_contactGrid h₁₁ hdet (R.wallCapPhase_mem_contact_iff.mpr hz)

end ODERootData

end DelaunayDirect
