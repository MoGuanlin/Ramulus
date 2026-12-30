module

public import DelaunayDirect.WeakPrice.Repair.AveragingBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set Metric
open scoped ENNReal

variable {l : Level} {f : Reading} {p : ℝ}

namespace Level

theorem h_pos (l : Level) : 0 < l.h := pow_pos l.ε_pos _

theorem nw_pos (l : Level) : 0 < l.nw := by
  have := l.large
  exact Nat.sub_pos_of_lt (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ))
    (by omega : 43 * l.b < 48 * l.b))

theorem nk_pos (l : Level) : 0 < l.nk := by unfold nk; positivity

theorem nu_pos (l : Level) : 0 < l.nu := by unfold nu; positivity

private theorem pow_mul_h (l : Level) : (2 : ℝ) ^ (48 * l.b) * l.h = 1 := by
  rw [Nat.mul_comm 48, pow_mul, h, ε, inv_pow, mul_inv_cancel₀ (by positivity)]

theorem nw_mul_h (l : Level) : (l.nw : ℝ) * l.h = 1 - l.s := by
  have hle : 2 ^ (43 * l.b) ≤ (2 : ℕ) ^ (48 * l.b) :=
    pow_le_pow_right₀ (by decide) (by omega)
  rw [nw, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, sub_mul, l.pow_mul_h]
  congr 1
  rw [Nat.mul_comm 43, pow_mul, h, s, ε]
  field_simp

theorem nk_mul_h (l : Level) : (l.nk : ℝ) * l.h = 2 := by
  rw [nk, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, l.pow_mul_h, mul_one]

theorem nu_mul_h (l : Level) : (l.nu : ℝ) * l.h = 2 * l.T := by
  rw [nu, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc,
    show 51 * l.b = 3 * l.b + 48 * l.b by omega, pow_add, mul_assoc, l.pow_mul_h, mul_one,
    l.T_eq_pow]

variable {n : ℕ}

def gridCoord (l : Level) (a : ℝ) (j : Fin (n + 1)) : ℝ := a + j.val * l.h

theorem gridCoord_mem (l : Level) (a : ℝ) (j : Fin (n + 1)) :
    l.gridCoord a j ∈ Icc a (l.gridCoord a (Fin.last n)) := by
  rw [gridCoord, gridCoord, Fin.val_last]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) l.h_pos.le),
    add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.is_le) l.h_pos.le) _⟩

theorem gridCoord_last_w (l : Level) : l.gridCoord l.s (Fin.last l.nw) = 1 := by
  rw [gridCoord, Fin.val_last, l.nw_mul_h, add_sub_cancel]

theorem gridCoord_last_k (l : Level) : l.gridCoord (-1) (Fin.last l.nk) = 1 := by
  rw [gridCoord, Fin.val_last, l.nk_mul_h]
  norm_num

theorem gridCoord_last_u (l : Level) : l.gridCoord (-l.T) (Fin.last l.nu) = l.T := by
  rw [gridCoord, Fin.val_last, l.nu_mul_h]
  ring

theorem gridCoord_rev (l : Level) {a : ℝ} (j : Fin (n + 1)) (hlen : (n : ℝ) * l.h = 2 * a) :
    l.gridCoord (-a) j.rev = -l.gridCoord (-a) j := by
  rw [gridCoord, gridCoord, Fin.val_rev, Nat.succ_sub_succ_eq_sub, Nat.cast_sub j.is_le,
    sub_mul, hlen]
  ring

theorem gridCoord_rev_k (l : Level) (j : Fin (l.nk + 1)) :
    l.gridCoord (-1) j.rev = -l.gridCoord (-1) j :=
  l.gridCoord_rev j (by rw [l.nk_mul_h, mul_one])

theorem gridCoord_rev_u (l : Level) (j : Fin (l.nu + 1)) :
    l.gridCoord (-l.T) j.rev = -l.gridCoord (-l.T) j :=
  l.gridCoord_rev j l.nu_mul_h

end Level

def nodePoint (j : Node l) : Triple :=
  (l.gridCoord l.s j.1, l.gridCoord (-1) j.2.1, l.gridCoord (-l.T) j.2.2)

theorem nodePoint_mem_programBox (j : Node l) : nodePoint j ∈ l.programBox := by
  have hw := l.gridCoord_mem l.s j.1
  have hk := l.gridCoord_mem (-1) j.2.1
  have hu := l.gridCoord_mem (-l.T) j.2.2
  rw [l.gridCoord_last_w] at hw
  rw [l.gridCoord_last_k] at hk
  rw [l.gridCoord_last_u] at hu
  exact ⟨hw, hk, hu⟩

def Level.tiltedNodal (l : Level) (f : Reading) : Nodal l :=
  fun j => onTriple (l.tiltedP f) (nodePoint j)

theorem Input.tiltedNodal_bound (hf : Input f p) (l : Level) (j : Node l) :
    |l.tiltedNodal f j| ≤ 4 :=
  (hf.abs_tiltedP_lt_four l (nodePoint_mem_programBox j)).le

theorem Input.tiltedNodal_reverse (hf : Input f p) (l : Level)
    (i : Fin (l.nw + 1)) (j : Fin (l.nk + 1)) (k : Fin (l.nu + 1)) :
    l.tiltedNodal f (i, j.rev, k.rev) = l.tiltedNodal f (i, j, k) := by
  simp only [Level.tiltedNodal, onTriple, nodePoint, l.gridCoord_rev_k, l.gridCoord_rev_u]
  exact hf.tiltedP_reverse l (nodePoint_mem_programBox (l := l) (i, j, k))

theorem Level.tiltedNodal_odd (l : Level) (f : Reading)
    (j : Fin (l.nk + 1)) (k : Fin (l.nu + 1)) :
    l.tiltedNodal f (Fin.last l.nw, j.rev, k) = -l.tiltedNodal f (Fin.last l.nw, j, k) := by
  simp only [tiltedNodal, onTriple, nodePoint, l.gridCoord_last_w, l.gridCoord_rev_k,
    l.tiltedP_odd]

namespace Level

variable {n : ℕ}

def gridInterval (l : Level) (a : ℝ) (i : Fin n) : Set ℝ :=
  Icc (l.gridCoord a i.castSucc) (l.gridCoord a i.succ)

theorem gridCoord_succ_sub (l : Level) (a : ℝ) (i : Fin n) :
    l.gridCoord a i.succ - l.gridCoord a i.castSucc = l.h := by
  simp only [gridCoord, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

theorem gridCoord_lt (l : Level) (a : ℝ) (i : Fin n) :
    l.gridCoord a i.castSucc < l.gridCoord a i.succ :=
  sub_pos.mp (l.h_pos.trans_eq (l.gridCoord_succ_sub a i).symm)

theorem gridCoord_corner_mem (l : Level) (a : ℝ) (i : Fin n) (b : Bool) :
    l.gridCoord a (corner i b) ∈ l.gridInterval a i := by
  have h := (l.gridCoord_lt a i).le
  cases b
  · exact ⟨le_rfl, h⟩
  · exact ⟨h, le_rfl⟩

theorem gridInterval_eq_closedBall (l : Level) (a : ℝ) (i : Fin n) :
    l.gridInterval a i = closedBall (a + (i.val + 1/2 : ℝ) * l.h) (l.h / 2) := by
  simp only [gridInterval, gridCoord, Real.closedBall_eq_Icc, Fin.val_castSucc, Fin.val_succ,
    Nat.cast_add, Nat.cast_one]
  congr 1 <;> ring

end Level

def cellBox (i : Cell l) : Set Triple :=
  l.gridInterval l.s i.1 ×ˢ l.gridInterval (-1) i.2.1 ×ˢ l.gridInterval (-l.T) i.2.2

def cellVertex (i : Cell l) (a : Bool × Bool × Bool) : Node l :=
  (corner i.1 a.1, corner i.2.1 a.2.1, corner i.2.2 a.2.2)

theorem nodePoint_cellVertex_mem (i : Cell l) (a : Bool × Bool × Bool) :
    nodePoint (cellVertex i a) ∈ cellBox i :=
  ⟨l.gridCoord_corner_mem _ _ _, l.gridCoord_corner_mem _ _ _, l.gridCoord_corner_mem _ _ _⟩

theorem sample_val (F : Nodal l) (i : Cell l) (a : Bool × Bool × Bool) (b e g : Bool × Bool) :
    (sample F i a b e g).val = F (cellVertex i a) := rfl

theorem cellBox_subset_programBox (i : Cell l) : cellBox i ⊆ l.programBox := by
  have hlo := nodePoint_mem_programBox (cellVertex i (false, false, false))
  have hhi := nodePoint_mem_programBox (cellVertex i (true, true, true))
  exact Set.prod_mono (Icc_subset_Icc hlo.1.1 hhi.1.2)
    (Set.prod_mono (Icc_subset_Icc hlo.2.1.1 hhi.2.1.2) (Icc_subset_Icc hlo.2.2.1 hhi.2.2.2))

theorem cellBox_eq_closedBall (i : Cell l) : cellBox i = closedBall (center i) (l.h / 2) := by
  simp only [cellBox, l.gridInterval_eq_closedBall, closedBall_triple_eq_prod, center]

theorem center_mem_cellBox (i : Cell l) : center i ∈ cellBox i := by
  rw [cellBox_eq_closedBall]
  exact mem_closedBall_self (half_pos l.h_pos).le

theorem center_mem_programBox (i : Cell l) : center i ∈ l.programBox :=
  cellBox_subset_programBox i (center_mem_cellBox i)

theorem dist_center_le_of_mem_cellBox {X : Triple} {i : Cell l} (hX : X ∈ cellBox i) :
    dist X (center i) ≤ l.h / 2 :=
  mem_closedBall.mp (cellBox_eq_closedBall i ▸ hX)

theorem Level.exists_grid_deriv (l : Level) {n : ℕ} (a : ℝ) (i : Fin n) (g g' : ℝ → ℝ)
    (hd : ∀ y ∈ l.gridInterval a i, HasDerivAt g (g' y) y) :
    ∃ y ∈ interior (l.gridInterval a i),
      (g (l.gridCoord a i.succ) - g (l.gridCoord a i.castSucc)) / l.h = g' y := by
  obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope g g' (l.gridCoord_lt a i)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx))
  rw [l.gridCoord_succ_sub] at he
  rw [gridInterval, interior_Icc]
  exact ⟨y, hy, he.symm⟩

def wEdge (i : Cell l) (b : Bool × Bool) (W : ℝ) : Triple :=
  (W, l.gridCoord (-1) (corner i.2.1 b.1), l.gridCoord (-l.T) (corner i.2.2 b.2))

def kEdge (i : Cell l) (e : Bool × Bool) (k : ℝ) : Triple :=
  (l.gridCoord l.s (corner i.1 e.1), k, l.gridCoord (-l.T) (corner i.2.2 e.2))

def uEdge (i : Cell l) (g : Bool × Bool) (U : ℝ) : Triple :=
  (l.gridCoord l.s (corner i.1 g.1), l.gridCoord (-1) (corner i.2.1 g.2), U)

theorem wEdge_mapsTo (i : Cell l) (b : Bool × Bool) :
    MapsTo (wEdge i b) (l.gridInterval l.s i.1) (cellBox i) :=
  fun _ hy => ⟨hy, l.gridCoord_corner_mem _ _ _, l.gridCoord_corner_mem _ _ _⟩

theorem kEdge_mapsTo (i : Cell l) (e : Bool × Bool) :
    MapsTo (kEdge i e) (l.gridInterval (-1) i.2.1) (cellBox i) :=
  fun _ hy => ⟨l.gridCoord_corner_mem _ _ _, hy, l.gridCoord_corner_mem _ _ _⟩

theorem uEdge_mapsTo (i : Cell l) (g : Bool × Bool) :
    MapsTo (uEdge i g) (l.gridInterval (-l.T) i.2.2) (cellBox i) :=
  fun _ hy => ⟨l.gridCoord_corner_mem _ _ _, l.gridCoord_corner_mem _ _ _, hy⟩

private theorem Input.hasJet_tiltedP_of_mem_cellBox (hf : Input f p) {i : Cell l} {X : Triple}
    (hX : X ∈ cellBox i) :
    HasJet (l.tiltedP f) X.1 X.2.1 X.2.2 (jetAt (l.tiltedP f) X) := by
  have hx := cellBox_subset_programBox i hX
  rw [hf.jetAt_tiltedP l hx]
  exact hf.hasJet_tiltedP l hx

theorem Input.tiltedNodal_sample_edges (hf : Input f p) (i : Cell l)
    (a : Bool × Bool × Bool) (b e g : Bool × Bool) :
    let J := sample (l.tiltedNodal f) i a b e g
    (∃ W ∈ interior (l.gridInterval l.s i.1),
      J.d₁ = (jetAt (l.tiltedP f) (wEdge i b W)).d₁) ∧
    (∃ k ∈ interior (l.gridInterval (-1) i.2.1),
      J.d₂ = (jetAt (l.tiltedP f) (kEdge i e k)).d₂) ∧
    (∃ U ∈ interior (l.gridInterval (-l.T) i.2.2),
      J.d₃ = (jetAt (l.tiltedP f) (uEdge i g U)).d₃) := by
  refine ⟨l.exists_grid_deriv l.s i.1 (onTriple (l.tiltedP f) ∘ wEdge i b)
    (fun W => (jetAt (l.tiltedP f) (wEdge i b W)).d₁) ?_,
    l.exists_grid_deriv (-1) i.2.1 (onTriple (l.tiltedP f) ∘ kEdge i e)
      (fun k => (jetAt (l.tiltedP f) (kEdge i e k)).d₂) ?_,
    l.exists_grid_deriv (-l.T) i.2.2 (onTriple (l.tiltedP f) ∘ uEdge i g)
      (fun U => (jetAt (l.tiltedP f) (uEdge i g U)).d₃) ?_⟩
  · exact fun _ hy => (hf.hasJet_tiltedP_of_mem_cellBox (wEdge_mapsTo i b hy)).first
  · exact fun _ hy => (hf.hasJet_tiltedP_of_mem_cellBox (kEdge_mapsTo i e hy)).second
  · exact fun _ hy => (hf.hasJet_tiltedP_of_mem_cellBox (uEdge_mapsTo i g hy)).third

theorem Input.tiltedNodal_sample_partials (hf : Input f p) (i : Cell l)
    (a : Bool × Bool × Bool) (b e g : Bool × Bool) :
    let J := sample (l.tiltedNodal f) i a b e g
    ∃ X ∈ cellBox i, ∃ Y ∈ cellBox i, ∃ Z ∈ cellBox i,
      J.d₁ = (jetAt (l.tiltedP f) X).d₁ ∧ J.d₂ = (jetAt (l.tiltedP f) Y).d₂ ∧
      J.d₃ = (jetAt (l.tiltedP f) Z).d₃ := by
  obtain ⟨⟨W, hW, hw⟩, ⟨k, hk, he⟩, ⟨U, hU, hu⟩⟩ := hf.tiltedNodal_sample_edges i a b e g
  exact ⟨_, wEdge_mapsTo i b (interior_subset hW), _, kEdge_mapsTo i e (interior_subset hk),
    _, uEdge_mapsTo i g (interior_subset hU), hw, he, hu⟩

theorem Input.tiltedNodal_sample_slopes (hf : Input f p) (l : Level)
    (hA : A f p ≤ ENNReal.ofReal ((2 : ℝ) ^ (-16 * l.T))) (i : Cell l)
    (a : Bool × Bool × Bool) (b e g : Bool × Bool) :
    let J := sample (l.tiltedNodal f) i a b e g
    |J.d₁| ≤ l.B ∧ J.d₁ ≤ 0 ∧ |J.d₂| ≤ l.B ∧ |J.d₃| ≤ l.B := by
  obtain ⟨X, hX, Y, hY, Z, hZ, hw, hk, hu⟩ := hf.tiltedNodal_sample_partials i a b e g
  have h₁ := hf.tiltedP_partial_bounds l hA (cellBox_subset_programBox i hX)
  have h₂ := hf.tiltedP_partial_bounds l hA (cellBox_subset_programBox i hY)
  have h₃ := hf.tiltedP_partial_bounds l hA (cellBox_subset_programBox i hZ)
  dsimp only
  rw [hw, hk, hu]
  exact ⟨h₁.1, h₁.2.1, h₂.2.2.1, h₃.2.2.2⟩

end DelaunayDirect.WeakPrice.Repair
