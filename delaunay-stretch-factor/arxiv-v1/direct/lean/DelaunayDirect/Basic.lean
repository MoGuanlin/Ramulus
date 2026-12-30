module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Geometry.Euclidean.Sphere.Power
public import Mathlib.Geometry.Euclidean.Triangle

@[expose] public section

noncomputable section

namespace DelaunayDirect

open EuclideanGeometry

abbrev Point := EuclideanSpace ℝ (Fin 2)

structure GeneralPosition (S : Finset Point) : Prop where
  no_three : ∀ x y z : S, x ≠ y → x ≠ z → y ≠ z →
    ¬ Collinear ℝ ({↑x, ↑y, ↑z} : Set Point)
  no_four : ∀ x y z w : S, x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
    ¬ Cospherical ({↑x, ↑y, ↑z, ↑w} : Set Point)

variable {S : Finset Point}

def Consecutive (x y : S) : Prop :=
  x ≠ y ∧ ∀ z : S, ¬ Sbtw ℝ (x : Point) (z : Point) (y : Point)

def Compatible (G : SimpleGraph S) (x y : S) : Prop :=
  ∀ ⦃u v : S⦄, G.Adj u v → ∀ ⦃z : Point⦄,
    Sbtw ℝ (x : Point) z (y : Point) → Sbtw ℝ (u : Point) z (v : Point) →
    s(x, y) = s(u, v)

def EmptyCircle (S : Finset Point) (c : Sphere Point) : Prop :=
  ∀ z : S, c.radius ≤ dist (z : Point) c.center

structure LegalDelaunay (S : Finset Point) where
  card_ge : 2 ≤ S.card
  graph : SimpleGraph S
  clear : ∀ ⦃x y⦄, graph.Adj x y → Consecutive x y
  noncrossing : ∀ ⦃x y⦄, graph.Adj x y → Compatible graph x y
  maximal : ∀ ⦃x y⦄, Consecutive x y → Compatible graph x y → graph.Adj x y
  empty_circle : ∀ ⦃x y⦄, graph.Adj x y →
    ∃ c : Sphere Point, (x : Point) ∈ c ∧ (y : Point) ∈ c ∧ EmptyCircle S c

def powerDifference (c d : Sphere Point) : Point →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun x => c.power x - d.power x)
    ((2 : ℝ) • innerₗ Point (d.center - c.center)) 0 fun x => by
      simp only [Sphere.power, dist_eq_norm, norm_sub_sq_real, vsub_eq_sub, sub_zero,
        LinearMap.smul_apply, innerₗ_apply_apply, smul_eq_mul, vadd_eq_add, inner_sub_left,
        real_inner_comm, inner_zero_left, norm_zero]
      ring

@[simp] theorem powerDifference_apply (c d : Sphere Point) (x : Point) :
    powerDifference c d x = c.power x - d.power x := rfl

namespace EmptyCircle

theorem consecutive {c : Sphere Point} (hc : EmptyCircle S c) {x y : S} (hxy : x ≠ y)
    (hx : (x : Point) ∈ c) (hy : (y : Point) ∈ c) : Consecutive x y := by
  refine ⟨hxy, fun z hz => ?_⟩
  exact (c.dist_center_lt_radius_of_sbtw hx hy hz).not_ge ((hc z).trans_eq (dist_comm _ _))

private theorem compare_chord {c d : Sphere Point} {a b z : Point}
    (ha : a ∈ c) (hb : b ∈ c) (hz : Sbtw ℝ a z b)
    (hda : 0 ≤ d.power a) (hdb : 0 ≤ d.power b) :
    c.power z ≤ d.power z ∧ (d.power z ≤ c.power z → d.power a = 0 ∧ d.power b = 0) := by
  obtain ⟨r, ⟨hr, hr'⟩, rfl⟩ := hz.mem_image_Ioo
  have he : d.power (AffineMap.lineMap a b r) - c.power (AffineMap.lineMap a b r) =
      (1 - r) * (d.power a - c.power a) + r * (d.power b - c.power b) := by
    simpa only [powerDifference_apply, AffineMap.lineMap_apply_ring] using
      (powerDifference d c).apply_lineMap a b r
  have hc {p : Point} : c.power p = 0 ↔ p ∈ c :=
    Sphere.power_eq_zero_iff_mem_sphere (Sphere.radius_nonneg_of_mem ha)
  rw [hc.mpr ha, hc.mpr hb, sub_zero, sub_zero] at he
  have h₁ := mul_nonneg (sub_nonneg.mpr hr'.le) hda
  have h₂ := mul_nonneg hr.le hdb
  refine ⟨sub_nonneg.mp (he.symm ▸ add_nonneg h₁ h₂), fun h => ?_⟩
  have hzero := sub_nonpos.mpr h
  rw [he] at hzero
  exact ⟨(mul_eq_zero.mp (le_antisymm (by linarith) h₁)).resolve_left (sub_pos.mpr hr').ne',
    (mul_eq_zero.mp (le_antisymm (by linarith) h₂)).resolve_left hr.ne'⟩

theorem mem_of_chord_intersection {c d : Sphere Point} (hc : EmptyCircle S c)
    (hd : EmptyCircle S d) {x y u v : S} {z : Point}
    (hx : (x : Point) ∈ c) (hy : (y : Point) ∈ c)
    (hu : (u : Point) ∈ d) (hv : (v : Point) ∈ d)
    (hxy : Sbtw ℝ (x : Point) z (y : Point)) (huv : Sbtw ℝ (u : Point) z (v : Point)) :
    (u : Point) ∈ c ∧ (v : Point) ∈ c := by
  have hr := Sphere.radius_nonneg_of_mem hx
  have hp (w : S) := (Sphere.power_nonneg_iff_radius_le_dist_center hr).mpr (hc w)
  have hq (w : S) := (Sphere.power_nonneg_iff_radius_le_dist_center
    (Sphere.radius_nonneg_of_mem hu)).mpr (hd w)
  have hle := (compare_chord hx hy hxy (hq x) (hq y)).1
  simp only [← Sphere.power_eq_zero_iff_mem_sphere hr]
  exact (compare_chord hu hv huv (hp u) (hp v)).2 hle

end EmptyCircle

namespace LegalDelaunay

variable (D : LegalDelaunay S) {x y : S}

theorem adj_of_strict_empty_circle (hxy : x ≠ y) {c : Sphere Point}
    (hx : (x : Point) ∈ c) (hy : (y : Point) ∈ c)
    (hout : ∀ z : S, z ≠ x → z ≠ y → c.radius < dist (z : Point) c.center) :
    D.graph.Adj x y := by
  have hc : EmptyCircle S c := by
    intro z
    by_cases hzx : z = x
    · exact hzx.symm ▸ (mem_sphere.mp hx).ge
    by_cases hzy : z = y
    · exact hzy.symm ▸ (mem_sphere.mp hy).ge
    exact (hout z hzx hzy).le
  have only_endpoints (z : S) (hz : (z : Point) ∈ c) : z = x ∨ z = y := by
    by_contra! h
    exact (hout z h.1 h.2).not_ge (mem_sphere.mp hz).le
  refine D.maximal (hc.consecutive hxy hx hy) ?_
  intro u v huv z hxy' huv'
  obtain ⟨d, hu, hv, hd⟩ := D.empty_circle huv
  obtain ⟨hu', hv'⟩ := hc.mem_of_chord_intersection hd hx hy hu hv hxy' huv'
  have hne := huv.ne
  rw [Sym2.eq_iff]
  grind [only_endpoints u hu', only_endpoints v hv']

theorem exists_in_diameter (hxy : x ≠ y) (hn : ¬ D.graph.Adj x y) :
    ∃ z : S, z ≠ x ∧ z ≠ y ∧
      dist (z : Point) (midpoint ℝ (x : Point) (y : Point)) ≤ dist x y / 2 := by
  by_contra! h
  have hd := Sphere.isDiameter_ofDiameter (x : Point) (y : Point)
  exact hn (D.adj_of_strict_empty_circle hxy hd.left_mem hd.right_mem h)

theorem pair_induction (P : S → S → Prop) (refl : ∀ x, P x x)
    (edge : ∀ x y, D.graph.Adj x y → P x y)
    (split : ∀ x y z : S, x ≠ y → z ≠ x → z ≠ y →
      dist (z : Point) (midpoint ℝ (x : Point) (y : Point)) ≤ dist x y / 2 →
      P x z → P z y → P x y) (p q : S) : P p q := by
  by_contra hpq
  let T := {r : S × S // ¬ P r.1 r.2}
  have : Nonempty T := ⟨⟨(p, q), hpq⟩⟩
  obtain ⟨⟨⟨x, y⟩, hbad⟩, hmin⟩ := Finite.exists_min (fun r : T => dist r.val.1 r.val.2)
  have ih (a b : S) (hlt : dist a b < dist x y) : P a b := by
    by_contra hab
    exact hlt.not_ge (hmin ⟨(a, b), hab⟩)
  have hxy : x ≠ y := fun e => hbad (e ▸ refl x)
  obtain ⟨z, hzx, hzy, hz⟩ := D.exists_in_diameter hxy (fun h => hbad (edge x y h))
  have h := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    (z : Point) (x : Point) (y : Point)
  change dist z x ^ 2 + dist z y ^ 2 = 2 * (_ + (dist x y / 2) ^ 2) at h
  have hsq := (sq_le_sq₀ dist_nonneg (div_nonneg dist_nonneg zero_le_two)).mpr hz
  apply hbad
  refine split x y z hxy hzx hzy hz (ih x z ?_) (ih z y ?_)
  · rw [dist_comm x z]
    apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    nlinarith only [h, hsq, sq_pos_of_pos (dist_pos.mpr hzy)]
  · apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
    nlinarith only [h, hsq, sq_pos_of_pos (dist_pos.mpr hzx)]

theorem preconnected : D.graph.Preconnected :=
  D.pair_induction D.graph.Reachable SimpleGraph.Reachable.refl (fun _ _ h => h.reachable)
    (fun _ _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂)

end LegalDelaunay

def Admissible (D : LegalDelaunay S) (h : S → ℝ) : Prop :=
  ∀ ⦃x y : S⦄, D.graph.Adj x y → |h x - h y| ≤ dist x y

def edgeLength : Sym2 S → ℝ := Sym2.lift ⟨dist, dist_comm⟩

def walkLength {G : SimpleGraph S} {x y : S} (w : G.Walk x y) : ℝ :=
  (w.edges.map edgeLength).sum

section Walk

variable {G : SimpleGraph S} {x y z : S}

@[simp] theorem walkLength_nil (x : S) : walkLength (G := G) (.nil : G.Walk x x) = 0 := rfl

@[simp] theorem walkLength_cons (h : G.Adj x y) (w : G.Walk y z) :
    walkLength (w.cons h) = dist x y + walkLength w := rfl

@[simp] theorem walkLength_append (w : G.Walk x y) (v : G.Walk y z) :
    walkLength (w.append v) = walkLength w + walkLength v := by
  simp [walkLength, SimpleGraph.Walk.edges_append]

@[simp] theorem walkLength_reverse (w : G.Walk x y) :
    walkLength w.reverse = walkLength w := by
  simp [walkLength, SimpleGraph.Walk.edges_reverse]

theorem walkLength_bypass_le [DecidableEq S] (w : G.Walk x y) :
    walkLength w.bypass ≤ walkLength w := by
  apply (w.edges_bypass_sublist_edges.map edgeLength).sum_le_sum
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact Sym2.inductionOn e fun a b => (dist_nonneg : 0 ≤ dist a b)

end Walk

def d_D (D : LegalDelaunay S) (x y : S) : ℝ :=
  sInf (Set.range fun w : D.graph.Walk x y => walkLength w)

section Distance

variable {D : LegalDelaunay S} {x y : S} {h : S → ℝ}

theorem Admissible.le_walkLength (hh : Admissible D h) (w : D.graph.Walk x y) :
    |h x - h y| ≤ walkLength w := by
  induction w with
  | nil => simp
  | cons e _ ih => exact (abs_sub_le _ _ _).trans (add_le_add (hh e) ih)

theorem Admissible.dist_right (D : LegalDelaunay S) (z : S) :
    Admissible D (fun x => dist x z) :=
  fun _ _ _ => abs_dist_sub_le _ _ _

theorem d_D_le_walkLength (w : D.graph.Walk x y) : d_D D x y ≤ walkLength w := by
  refine csInf_le ⟨dist x y, ?_⟩ ⟨w, rfl⟩
  rintro _ ⟨v, rfl⟩
  simpa [abs_of_nonneg dist_nonneg] using (Admissible.dist_right D y).le_walkLength v

theorem exists_shortest_path (D : LegalDelaunay S) (x y : S) :
    ∃ w : D.graph.Path x y, walkLength w.val = d_D D x y := by
  classical
  obtain ⟨v⟩ := D.preconnected x y
  have : Nonempty (D.graph.Path x y) := ⟨v.toPath⟩
  obtain ⟨w, hw⟩ := Finite.exists_min (fun p : D.graph.Path x y => walkLength p.val)
  refine ⟨w, le_antisymm (le_csInf ⟨_, v, rfl⟩ ?_) (d_D_le_walkLength w.val)⟩
  rintro _ ⟨u, rfl⟩
  exact (hw u.toPath).trans (walkLength_bypass_le u)

theorem Admissible.le_d_D (hh : Admissible D h) (x y : S) :
    |h x - h y| ≤ d_D D x y := by
  obtain ⟨w, hw⟩ := exists_shortest_path D x y
  exact (hh.le_walkLength w.val).trans_eq hw

theorem dist_le_d_D (D : LegalDelaunay S) (x y : S) : dist x y ≤ d_D D x y := by
  simpa [abs_of_nonneg dist_nonneg] using (Admissible.dist_right D y).le_d_D x y

theorem d_D_nonneg (D : LegalDelaunay S) (x y : S) : 0 ≤ d_D D x y :=
  dist_nonneg.trans (dist_le_d_D D x y)

@[simp] theorem d_D_self (D : LegalDelaunay S) (x : S) : d_D D x x = 0 :=
  le_antisymm (d_D_le_walkLength (D := D) (.nil : D.graph.Walk x x)) (d_D_nonneg D x x)

theorem d_D_eq_dist_of_adj (hxy : D.graph.Adj x y) : d_D D x y = dist x y := by
  refine le_antisymm ?_ (dist_le_d_D D x y)
  simpa [SimpleGraph.Adj.toWalk] using d_D_le_walkLength hxy.toWalk

theorem d_D_comm (D : LegalDelaunay S) (x y : S) : d_D D x y = d_D D y x := by
  have aux (a b : S) : d_D D a b ≤ d_D D b a := by
    obtain ⟨w, hw⟩ := exists_shortest_path D b a
    simpa [hw] using d_D_le_walkLength w.val.reverse
  exact le_antisymm (aux x y) (aux y x)

theorem d_D_triangle (D : LegalDelaunay S) (x y z : S) :
    d_D D x z ≤ d_D D x y + d_D D y z := by
  obtain ⟨w, hw⟩ := exists_shortest_path D x y
  obtain ⟨v, hv⟩ := exists_shortest_path D y z
  simpa [hw, hv] using d_D_le_walkLength (w.val.append v.val)

theorem admissible_d_D (D : LegalDelaunay S) (p : S) : Admissible D (d_D D p) := by
  intro x y e
  rw [← d_D_eq_dist_of_adj e, abs_sub_le_iff]
  have h := d_D_triangle D p y x
  rw [d_D_comm D y x] at h
  constructor <;> linarith [d_D_triangle D p x y]

end Distance

def stretchSet (P : Finset Point → Prop) : Set ℝ :=
  {r | ∃ (S : Finset Point) (D : LegalDelaunay S) (x y : S),
    P S ∧ x ≠ y ∧ d_D D x y / dist x y = r}

def C_D : ℝ := sSup (stretchSet fun _ => True)

def C_D_gp : ℝ := sSup (stretchSet GeneralPosition)

theorem stretchSet_gp_subset : stretchSet GeneralPosition ⊆ stretchSet (fun _ => True) := by
  rintro r ⟨S, D, x, y, _, hxy, hr⟩
  exact ⟨S, D, x, y, trivial, hxy, hr⟩

theorem one_le_of_mem_stretchSet {P : Finset Point → Prop} {r : ℝ} (hr : r ∈ stretchSet P) :
    1 ≤ r := by
  obtain ⟨S, D, x, y, _, hxy, rfl⟩ := hr
  rw [le_div_iff₀ (dist_pos.mpr hxy), one_mul]
  exact dist_le_d_D D x y

private theorem eq_or_eq_of_card_two (hc : S.card = 2) {x y : S} (hxy : x ≠ y) (z : S) :
    z = x ∨ z = y := by
  classical
  have h : ({x, y} : Finset S) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hxy, Fintype.card_coe, hc])
  have hz : z ∈ ({x, y} : Finset S) := h.symm ▸ Finset.mem_univ z
  simpa using hz

theorem GeneralPosition.of_card_two (hc : S.card = 2) : GeneralPosition S := by
  have h (x y z : S) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False :=
    (eq_or_eq_of_card_two hc hxy z).elim hxz.symm hyz.symm
  exact ⟨fun x y z hxy hxz hyz => (h x y z hxy hxz hyz).elim,
    fun x y z _ hxy hxz _ hyz => (h x y z hxy hxz hyz).elim⟩

def LegalDelaunay.of_card_two (hc : S.card = 2) : LegalDelaunay S where
  card_ge := hc.ge
  graph := ⊤
  clear := by
    intro x y e
    refine ⟨e.ne, fun z hz => ?_⟩
    rcases eq_or_eq_of_card_two hc e.ne z with rfl | rfl
    · exact hz.ne_left rfl
    · exact hz.ne_right rfl
  noncrossing := by
    intro x y e u v f _ _ _
    have hne := f.ne
    rw [Sym2.eq_iff]
    grind [eq_or_eq_of_card_two hc e.ne u, eq_or_eq_of_card_two hc e.ne v]
  maximal := fun _ _ h _ => (SimpleGraph.top_adj _ _).mpr h.1
  empty_circle := by
    intro x y e
    have hd := Sphere.isDiameter_ofDiameter (x : Point) (y : Point)
    refine ⟨_, hd.left_mem, hd.right_mem, fun z => ?_⟩
    rcases eq_or_eq_of_card_two hc e.ne z with rfl | rfl
    · exact (mem_sphere.mp hd.left_mem).ge
    · exact (mem_sphere.mp hd.right_mem).ge

theorem one_mem_stretchSet_gp : 1 ∈ stretchSet GeneralPosition := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne Point
  let S : Finset Point := {a, b}
  have hc : S.card = 2 := Finset.card_pair hab
  let x : S := ⟨a, by simp [S]⟩
  let y : S := ⟨b, by simp [S]⟩
  have hxy : x ≠ y := fun h => hab (congrArg Subtype.val h)
  let D := LegalDelaunay.of_card_two hc
  have e : D.graph.Adj x y := (SimpleGraph.top_adj _ _).mpr hxy
  exact ⟨S, D, x, y, .of_card_two hc, hxy, by
    rw [d_D_eq_dist_of_adj e, div_self (dist_pos.mpr hxy).ne']⟩

theorem mem_upperBounds_stretchSet_iff {P : Finset Point → Prop} {U : ℝ} :
    U ∈ upperBounds (stretchSet P) ↔
      ∀ {S : Finset Point} (D : LegalDelaunay S), P S → ∀ x y : S, d_D D x y ≤ U * dist x y := by
  constructor
  · intro h S D hS x y
    by_cases hxy : x = y
    · simp [hxy]
    exact (div_le_iff₀ (dist_pos.mpr hxy)).mp (h ⟨S, D, x, y, hS, hxy, rfl⟩)
  · rintro h _ ⟨S, D, x, y, hS, hxy, rfl⟩
    exact (div_le_iff₀ (dist_pos.mpr hxy)).mpr (h D hS x y)

theorem C_D_le {U : ℝ}
    (h : ∀ {S : Finset Point} (D : LegalDelaunay S) (x y : S), d_D D x y ≤ U * dist x y) :
    C_D ≤ U :=
  csSup_le ⟨1, stretchSet_gp_subset one_mem_stretchSet_gp⟩
    (fun _ hr => (mem_upperBounds_stretchSet_iff.mpr (fun D _ => h D)) hr)

theorem C_D_gp_le_C_D (hb : BddAbove (stretchSet fun _ => True)) : C_D_gp ≤ C_D :=
  csSup_le_csSup hb ⟨1, one_mem_stretchSet_gp⟩ stretchSet_gp_subset

theorem le_C_D_gp_of_witnesses {U : ℝ} (hb : BddAbove (stretchSet GeneralPosition))
    (hw : ∀ ε : ℝ, 0 < ε → ∃ r ∈ stretchSet GeneralPosition, U - ε < r) :
    U ≤ C_D_gp := by
  apply le_of_forall_pos_lt_add
  intro ε hε
  obtain ⟨r, hr, hlt⟩ := hw ε hε
  exact sub_lt_iff_lt_add.mp (hlt.trans_le (le_csSup hb hr))

end DelaunayDirect
