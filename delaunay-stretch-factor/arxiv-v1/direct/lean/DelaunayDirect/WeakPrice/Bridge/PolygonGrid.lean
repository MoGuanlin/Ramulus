module

public import DelaunayDirect.WeakPrice.Repair.RationalGrid
public import DelaunayDirect.WeakPrice.UnitPolygon.Recovery.SamplingBracket

@[expose] public section
noncomputable section

namespace DelaunayDirect.WeakPrice.Repair

open Set AddSubgroup UnitPolygon.Recovery

variable {l : Level} {n : ℕ}

namespace Level

theorem polygon_ε (l : Level) : UnitPolygon.ε l.b = l.ε :=
  UnitPolygon.ε_eq_inv_pow _

theorem polygon_s (l : Level) : UnitPolygon.s l.b = l.s := by
  rw [UnitPolygon.s, l.polygon_ε, s]

theorem polygon_T (l : Level) : UnitPolygon.T l.b = l.T := by
  rw [UnitPolygon.T, l.polygon_ε, inv_pow, T]

theorem polygon_h₀ (l : Level) : UnitPolygon.h₀ l.b = l.h := by
  rw [UnitPolygon.h₀, l.polygon_ε, h]

theorem polygon_B (l : Level) : UnitPolygon.B l.b = l.B := by
  rw [UnitPolygon.B, l.polygon_ε, inv_pow, B]

theorem polygon_ρ (l : Level) : UnitPolygon.ρ l.b = l.ρ := by
  rw [UnitPolygon.ρ, l.polygon_ε, ρ]

theorem gridCoord_injective (l : Level) (a : ℝ) :
    Function.Injective (l.gridCoord (n := n) a) := by
  intro i j hij
  have he : (i.val : ℝ) * l.h = j.val * l.h := add_left_cancel hij
  exact Fin.ext (Nat.cast_inj.mp (mul_right_cancel₀ l.h_pos.ne' he))

theorem range_gridCoord (l : Level) {a d : ℝ} (ha : a ∈ zmultiples l.h)
    (hd : l.gridCoord a (Fin.last n) = d) :
    range (l.gridCoord (n := n) a) = gridAxis l.h a d := by
  subst d
  ext y
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨l.gridCoord_mem a j, (zmultiples l.h).add_mem ha ?_⟩
    rw [← nsmul_eq_mul]
    exact nsmul_mem_zmultiples _ _
  · rintro ⟨⟨hlo, hhi⟩, hy⟩
    obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp ((zmultiples l.h).sub_mem hy ha)
    rw [zsmul_eq_mul] at hk
    have hk₀ : 0 ≤ (k : ℝ) :=
      nonneg_of_mul_nonneg_left (hk.symm ▸ sub_nonneg.mpr hlo) l.h_pos
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by exact_mod_cast hk₀)
    rw [Int.cast_natCast] at hk
    have hj : (j : ℝ) ≤ n := by
      rw [← mul_le_mul_iff_left₀ l.h_pos, hk, sub_le_iff_le_add']
      exact hhi
    exact ⟨⟨j, Nat.lt_succ_of_le (Nat.cast_le.mp hj)⟩, by
      change a + (j : ℝ) * l.h = y
      rw [hk, add_sub_cancel]⟩

end Level

theorem nodePoint_injective (l : Level) : Function.Injective (nodePoint (l := l)) :=
  (l.gridCoord_injective (n := l.nw) l.s).prodMap
    ((l.gridCoord_injective (n := l.nk) (-1)).prodMap (l.gridCoord_injective (n := l.nu) (-l.T)))

theorem range_nodePoint (l : Level) : range (nodePoint (l := l)) = gridNodes l.b := by
  have h : (UnitPolygon.s l.b, -1, -UnitPolygon.T l.b) ∈ gridNodes l.b :=
    corners_subset_gridNodes l.b (by simp)
  rw [gridNodes, l.polygon_s, l.polygon_T, l.polygon_h₀] at h ⊢
  change range (Prod.map (l.gridCoord (n := l.nw) l.s)
    (Prod.map (l.gridCoord (n := l.nk) (-1)) (l.gridCoord (n := l.nu) (-l.T)))) = _
  rw [range_prodMap, range_prodMap, l.range_gridCoord h.1.2 l.gridCoord_last_w,
    l.range_gridCoord h.2.1.2 l.gridCoord_last_k, l.range_gridCoord h.2.2.2 l.gridCoord_last_u]

theorem nodePoint_mem_gridNodes (j : Node l) : nodePoint j ∈ gridNodes l.b :=
  range_nodePoint l ▸ mem_range_self j

def Level.nodeEquiv (l : Level) : Node l ≃ gridNodes l.b :=
  (Equiv.ofInjective _ (nodePoint_injective l)).trans (Set.equivOfEq (range_nodePoint l))

@[simp] theorem Level.nodeEquiv_val (l : Level) (j : Node l) :
    (l.nodeEquiv j).val = nodePoint j := rfl

private def midCoord (l : Level) (a : ℝ) (i : Fin n) : ℝ :=
  a + (i.val + 1/2 : ℝ) * l.h

private theorem midCoord_sub (l : Level) (a : ℝ) (i : Fin n) :
    midCoord l a i - l.h / 2 = l.gridCoord a i.castSucc := by
  simp only [midCoord, Level.gridCoord, Fin.val_castSucc]
  ring

private theorem midCoord_add (l : Level) (a : ℝ) (i : Fin n) :
    midCoord l a i + l.h / 2 = l.gridCoord a i.succ := by
  simp only [midCoord, Level.gridCoord, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

private theorem range_corner (l : Level) (a : ℝ) (i : Fin n) :
    range (l.gridCoord a ∘ corner i) = {midCoord l a i - l.h / 2, midCoord l a i + l.h / 2} := by
  ext y
  rw [midCoord_sub, midCoord_add, mem_range, Bool.exists_bool, mem_insert_iff, mem_singleton_iff]
  exact or_congr eq_comm eq_comm

theorem range_nodePoint_cellVertex (i : Cell l) :
    range (nodePoint ∘ cellVertex i) = cellVertices l.b (center i) := by
  change range (Prod.map (l.gridCoord l.s ∘ corner i.1)
    (Prod.map (l.gridCoord (-1) ∘ corner i.2.1) (l.gridCoord (-l.T) ∘ corner i.2.2))) = _
  rw [range_prodMap, range_prodMap, range_corner, range_corner, range_corner,
    cellVertices, l.polygon_h₀]
  rfl

theorem nodePoint_cellVertex_mem_cellVertices (i : Cell l) (a : Bool × Bool × Bool) :
    nodePoint (cellVertex i a) ∈ cellVertices l.b (center i) := by
  rw [← range_nodePoint_cellVertex]
  exact ⟨a, rfl⟩

theorem center_mem_gridCenters (i : Cell l) : center i ∈ gridCenters l.b := by
  change cellVertices l.b (center i) ⊆ gridNodes l.b
  rw [← range_nodePoint_cellVertex]
  exact range_subset_iff.mpr fun a => nodePoint_mem_gridNodes (cellVertex i a)

private theorem midCoord_injective (l : Level) (a : ℝ) :
    Function.Injective (midCoord (n := n) l a) := by
  intro i j hij
  apply Fin.castSucc_injective n
  apply l.gridCoord_injective a
  rw [← midCoord_sub, ← midCoord_sub, hij]

theorem center_injective (l : Level) : Function.Injective (center (l := l)) :=
  (midCoord_injective (n := l.nw) l l.s).prodMap
    ((midCoord_injective (n := l.nk) l (-1)).prodMap (midCoord_injective (n := l.nu) l (-l.T)))

private theorem exists_midCoord {a y : ℝ} {j k : Fin (n + 1)}
    (hj : l.gridCoord a j = y - l.h / 2) (hk : l.gridCoord a k = y + l.h / 2) :
    ∃ i : Fin n, midCoord l a i = y := by
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
  · rw [← midCoord_sub] at hj
    exact ⟨i, sub_left_inj.mp hj⟩
  · have h := (l.gridCoord_mem a k).2
    rw [hk, hj] at h
    linarith only [h, l.h_pos]

theorem range_center (l : Level) : range (center (l := l)) = gridCenters l.b := by
  refine Subset.antisymm (range_subset_iff.mpr center_mem_gridCenters) ?_
  intro p hp
  rw [mem_gridCenters_iff, ← range_nodePoint, l.polygon_h₀] at hp
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := hp
  simp only [nodePoint, Prod.mk.injEq] at hj hk
  obtain ⟨iw, hw⟩ := exists_midCoord hj.1 hk.1
  obtain ⟨ik, hl⟩ := exists_midCoord hj.2.1 hk.2.1
  obtain ⟨iu, hu⟩ := exists_midCoord hj.2.2 hk.2.2
  exact ⟨(iw, ik, iu), Prod.ext hw (Prod.ext hl hu)⟩

def Level.centerEquiv (l : Level) : Cell l ≃ gridCenters l.b :=
  (Equiv.ofInjective _ (center_injective l)).trans (Set.equivOfEq (range_center l))

@[simp] theorem Level.centerEquiv_val (l : Level) (i : Cell l) :
    (l.centerEquiv i).val = center i := rfl

private theorem mem_unit_gridAxis_iff (h y : ℝ) :
    y ∈ gridAxis h (-1) 1 ↔ |y| ≤ 1 ∧ ∃ j : ℤ, y = j * h := by
  rw [gridAxis, mem_inter_iff, mem_Icc, ← abs_le, SetLike.mem_coe, mem_zmultiples_iff]
  exact and_congr_right fun _ => exists_congr fun j => by rw [zsmul_eq_mul, eq_comm]

theorem mem_allowedRoundings_iff (l : Level) (p : Triple) (r : ℝ) :
    r ∈ allowedRoundings l.b p ↔
      |r| ≤ 1 ∧ (∃ j : ℤ, r = j * (l.h / 4)) ∧ |r - Real.tanh p.2.2| ≤ l.h := by
  rw [allowedRoundings, mem_inter_iff, mem_unit_gridAxis_iff, mem_ofPred_eq, l.polygon_h₀,
    and_assoc]

def Level.roundingEquiv (l : Level) : GridRounding l.b ≃ Rounding l where
  toFun R :=
    let h (i : Cell l) :=
      (mem_allowedRoundings_iff l (center i) _).mp (R (l.centerEquiv i)).property
    ⟨fun i => (R (l.centerEquiv i)).val, fun i => (h i).1,
      fun i => (h i).2.1, fun i => (h i).2.2⟩
  invFun R p := ⟨R.rhat (l.centerEquiv.symm p), by
    obtain ⟨i, rfl⟩ := l.centerEquiv.surjective p
    rw [Equiv.symm_apply_apply]
    exact (mem_allowedRoundings_iff l (center i) _).mpr ⟨R.bound i, R.lattice i, R.close i⟩⟩
  left_inv R := by
    funext p
    apply Subtype.ext
    change (R (l.centerEquiv (l.centerEquiv.symm p))).val = (R p).val
    rw [Equiv.apply_symm_apply]
  right_inv R := by
    apply Rounding.ext
    funext i
    change R.rhat (l.centerEquiv.symm (l.centerEquiv i)) = R.rhat i
    rw [Equiv.symm_apply_apply]

@[simp] theorem Level.roundingEquiv_rhat (l : Level) (R : GridRounding l.b) (i : Cell l) :
    (l.roundingEquiv R).rhat i = (R (l.centerEquiv i)).val := rfl

@[simp] theorem Level.roundingEquiv_symm_val (l : Level) (R : Rounding l) (p : gridCenters l.b) :
    (l.roundingEquiv.symm R p).val = R.rhat (l.centerEquiv.symm p) := rfl

theorem mem_testParameters_iff (l : Level) (q : ℝ) :
    q ∈ testParameters l.b ↔ Direction l q := by
  rw [testParameters, l.polygon_ε, mem_unit_gridAxis_iff, Direction]

end DelaunayDirect.WeakPrice.Repair
