module

public import DelaunayDirect.DelaunayCompletion.CornerHeights
public import Mathlib.Analysis.Convex.Exposed
import Mathlib.Data.Nat.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace DelaunayDirect.DelaunayCompletion

def edgeFunctional (A B : Pt) : StrongDual ℝ Pt :=
  y (B - A) • EuclideanSpace.proj 0 - x (B - A) • EuclideanSpace.proj 1

theorem edgeFunctional_apply (A B q : Pt) :
    edgeFunctional A B q = -det₂ (B - A) q := by
  change y (B - A) * x q - x (B - A) * y q = _
  exact (neg_sub _ _).symm

theorem orient_eq_edgeFunctional (A B q : Pt) :
    orient A B q = edgeFunctional A B A - edgeFunctional A B q := by
  rw [orient_eq_det₂, det₂_sub_right, edgeFunctional_apply, edgeFunctional_apply, neg_sub_neg]

theorem convex_leftHalfPlane (A B : Pt) : Convex ℝ {q | 0 ≤ orient A B q} := by
  simp_rw [orient_eq_edgeFunctional, sub_nonneg]
  exact convex_halfSpace_le (edgeFunctional A B).toLinearMap.isLinear _

theorem exposed_supporting_line {H : Set Pt} {A B : Pt} (hA : A ∈ H)
    (left : ∀ q ∈ H, 0 ≤ orient A B q) :
    IsExposed ℝ H (H ∩ {q | orient A B q = 0}) := by
  have le (q : Pt) (hq : q ∈ H) : edgeFunctional A B q ≤ edgeFunctional A B A :=
    sub_nonneg.mp ((orient_eq_edgeFunctional A B q) ▸ left q hq)
  intro _
  refine ⟨edgeFunctional A B, ?_⟩
  ext q
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, orient_eq_edgeFunctional, sub_eq_zero]
  exact and_congr_right fun hq =>
    ⟨fun eq z hz => (le z hz).trans_eq eq, fun hmax => (hmax A hA).antisymm (le q hq)⟩

theorem convexHull_inter_exposed {S H E : Set Pt} (sub : S ⊆ H) (cv : Convex ℝ H)
    (face : IsExposed ℝ H E) :
    convexHull ℝ S ∩ E = convexHull ℝ (S ∩ E) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono Set.inter_subset_left)
    (convexHull_min Set.inter_subset_right (face.convex cv)))
  let T := {q ∈ H | q ∈ E → q ∈ convexHull ℝ (S ∩ E)}
  have gen : S ⊆ T := fun _ hq => ⟨sub hq, fun he => subset_convexHull ℝ _ ⟨hq, he⟩⟩
  have stable : Convex ℝ T := by
    refine convex_iff_openSegment_subset.mpr ?_
    rintro u ⟨hu, iu⟩ v ⟨hv, iv⟩ q hq
    refine ⟨cv.openSegment_subset hu hv hq, fun he => ?_⟩
    exact (convex_convexHull ℝ _).openSegment_subset
      (iu (face.isExtreme.left_mem_of_mem_openSegment hu hv he hq))
      (iv (face.isExtreme.right_mem_of_mem_openSegment hu hv he hq)) hq
  exact fun _ hq => (convexHull_min gen stable hq.1).2 hq.2

theorem exposed_eq_convexHull_inter {S E : Set Pt} (face : IsExposed ℝ (convexHull ℝ S) E) :
    E = convexHull ℝ (S ∩ E) := by
  simpa only [Set.inter_eq_right.mpr face.subset] using
    convexHull_inter_exposed (subset_convexHull ℝ S) (convex_convexHull ℝ _) face

theorem orient_resolve (A B C q : Pt) :
    orient A B C • (B - q) = orient A B q • (B - C) + orient B C q • (B - A) := by
  ext i
  fin_cases i <;> simp [orient, x, y] <;> ring

theorem exposed_at_turn {H S : Set Pt} {A B C : Pt} (pos : 0 < orient A B C)
    (hA : A ∈ H) (hC : C ∈ H) (ab : ∀ q ∈ H, 0 ≤ orient A B q)
    (bc : ∀ q ∈ H, 0 ≤ orient B C q) (face : IsExposed ℝ H S) (hB : B ∈ S) :
    let L := H ∩ {q | orient A B q = 0}
    let R := H ∩ {q | orient B C q = 0}
    S = H ∨ S = L ∨ S = R ∨ S = L ∩ R := by
  obtain ⟨f, hf⟩ := face ⟨B, hB⟩
  rw [hf] at hB
  have mem {q : Pt} (hq : q ∈ H) : q ∈ S ↔ f B - f q = 0 := by
    rw [hf, Set.mem_ofPred_eq, and_iff_right hq, sub_eq_zero]
    exact ⟨fun h => (h B hB.1).antisymm (hB.2 q hq), fun eq z hz => (hB.2 z hz).trans_eq eq⟩
  have test (q : Pt) : q ∈ S ↔ q ∈ H ∧
      (orient A B q = 0 ∨ C ∈ S) ∧ (orient B C q = 0 ∨ A ∈ S) := by
    by_cases hq : q ∈ H
    · have eq := congrArg f (orient_resolve A B C q)
      simp only [map_add, map_smul, map_sub, smul_eq_mul] at eq
      rw [and_iff_right hq, mem hq, ← mul_eq_zero_iff_left pos.ne', eq,
        add_eq_zero_iff_of_nonneg (mul_nonneg (ab q hq) (sub_nonneg.mpr (hB.2 C hC)))
          (mul_nonneg (bc q hq) (sub_nonneg.mpr (hB.2 A hA))),
        mul_eq_zero, mul_eq_zero, mem hC, mem hA]
    · exact iff_of_false (fun hs => hq (face.subset hs)) (fun hs => hq hs.1)
  dsimp only
  by_cases a : A ∈ S <;> by_cases c : C ∈ S
  · left
    ext q
    simp [test q, a, c]
  · right; left
    ext q
    simp [test q, a, c]
  · right; right; left
    ext q
    simp [test q, a, c]
  · right; right; right
    ext q
    simp [test q, a, c, and_assoc, and_left_comm, and_comm]

namespace IndexedFaces

def cornerEdge (p : ℕ → Pt) (i : ℕ) : Set Pt := segment ℝ (p i) (p (i + 1))

variable {ι : Type*} {F : Finset (ι × ι × ι)} {M n : ℕ}
  {V : ℤ → ι} {P : ι → Pt} {h : ℝ} {β : ℤ → ℝ} {a : ℕ → ℤ}

namespace DirectionBlocks

local notation "p" => (fun i => P (V (a i)))
local notation "H" => convexHull ℝ (Set.range p)
local notation "E" => cornerEdge p

variable (b : DirectionBlocks M β n a) (c : LiftedBoundary F M V P h β)
include b c

theorem compact_cornerHull : IsCompact H := by
  rw [← b.corner_image c 0]
  exact ((Set.finite_Ico _ _).image _).isCompact_convexHull ℝ

theorem hull_left (i : ℕ) : ∀ q ∈ H, 0 ≤ orient (p i) (p (i + 1)) q := by
  suffices H ⊆ {q | 0 ≤ orient (p i) (p (i + 1)) q} from fun _ hq => this hq
  refine convexHull_min ?_ (convex_leftHalfPlane _ _)
  intro q hq
  change 0 ≤ orient (p i) (p (i + 1)) q
  by_cases tail : q = p i
  · simp [tail, orient]
  by_cases head : q = p (i + 1)
  · rw [head]
    exact le_of_eq (by unfold orient; ring)
  exact (b.corner_left_of_ne c i hq tail head).le

theorem corners_inter_line (i : ℕ) :
    Set.range p ∩ {q | orient (p i) (p (i + 1)) q = 0} = {p i, p (i + 1)} := by
  refine Set.Subset.antisymm ?_ (Set.pair_subset_iff.mpr ?_)
  · rintro q ⟨hq, eq⟩
    by_contra miss
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at miss
    exact (b.corner_left_of_ne c i hq miss.1 miss.2).ne' eq
  · refine ⟨⟨Set.mem_range_self _, ?_⟩, ⟨Set.mem_range_self _, ?_⟩⟩ <;>
      simp only [Set.mem_ofPred_eq, orient] <;> ring

theorem hull_inter_line (i : ℕ) :
    H ∩ {q | orient (p i) (p (i + 1)) q = 0} = E i := by
  have sub : Set.range p ⊆ H := subset_convexHull ℝ _
  have face := exposed_supporting_line (sub (Set.mem_range_self i)) (b.hull_left c i)
  rw [exposed_eq_convexHull_inter face, ← Set.inter_assoc, Set.inter_eq_left.mpr sub,
    b.corners_inter_line c i, convexHull_pair]
  rfl

theorem edge_exposed (i : ℕ) : IsExposed ℝ H (E i) := by
  rw [← b.hull_inter_line c i]
  exact exposed_supporting_line (subset_convexHull ℝ _ (Set.mem_range_self i)) (b.hull_left c i)

theorem corners_inter_edge (i : ℕ) : Set.range p ∩ E i = {p i, p (i + 1)} := by
  rw [← b.hull_inter_line c i, ← Set.inter_assoc, Set.inter_eq_left.mpr (subset_convexHull ℝ _),
    b.corners_inter_line c i]

theorem edge_inter (i j : ℕ) :
    E i ∩ E j = convexHull ℝ ({p i, p (i + 1)} ∩ {p j, p (j + 1)}) := by
  have sub : {p i, p (i + 1)} ⊆ Set.range p :=
    Set.pair_subset_iff.mpr ⟨Set.mem_range_self _, Set.mem_range_self _⟩
  rw [← b.corners_inter_edge c j, ← Set.inter_assoc, Set.inter_eq_left.mpr sub,
    ← convexHull_inter_exposed (sub.trans (subset_convexHull ℝ _)) (convex_convexHull ℝ _)
      (b.edge_exposed c j), convexHull_pair]
  rfl

theorem edge_nontrivial (i : ℕ) : (E i).Nontrivial := by
  have hn := b.three_le
  exact ⟨p i, left_mem_segment ℝ _ _, p (i + 1), right_mem_segment ℝ _ _,
    b.corner_ne c (Nat.lt_succ_self i) (by omega)⟩

theorem edge_proper (i : ℕ) : E i ≠ H := by
  have hn := b.three_le
  have pos := b.corner_left c (i := i) (j := i + 2) (by omega) (by omega)
  intro eq
  have mem : p (i + 2) ∈ E i := eq.symm ▸ subset_convexHull ℝ _ (Set.mem_range_self _)
  rw [← b.hull_inter_line c i] at mem
  exact pos.ne' mem.2

theorem edge_periodic : Function.Periodic E n := by
  intro i
  have per := b.corner_periodic c
  simp only [cornerEdge, show i + n + 1 = i + 1 + n by omega, per i, per (i + 1)]

theorem edge_inter_next (i : ℕ) : E i ∩ E (i + 1) = {p (i + 1)} := by
  have hn := b.three_le
  have inj := b.corner_injOn c i
  have miss : p i ∉ ({p (i + 1), p (i + 2)} : Set Pt) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    have ne {j : ℕ} (lo : i < j) (hi : j < i + n) : p i ≠ p j :=
      fun eq => lo.ne (inj ⟨le_rfl, by omega⟩ ⟨lo.le, hi⟩ eq)
    exact ⟨ne (by omega) (by omega), ne (by omega) (by omega)⟩
  rw [b.edge_inter c, Set.insert_inter_of_notMem miss, Set.singleton_inter_of_mem
    (Set.mem_insert _ _), convexHull_singleton]

theorem edge_ne_next (i : ℕ) : E i ≠ E (i + 1) := by
  intro eq
  have meet := b.edge_inter_next c i
  rw [← eq, Set.inter_self] at meet
  exact (b.edge_nontrivial c i).ne_singleton meet

theorem incident_edges (i : ℕ) :
    E (i + n - 1) ≠ E i ∧ E (i + n - 1) ∩ E i = {p i} := by
  have hn := b.three_le
  have next : i + n - 1 + 1 = i + n := by omega
  have ne := b.edge_ne_next c (i + n - 1)
  have meet := b.edge_inter_next c (i + n - 1)
  rw [next, b.edge_periodic c i] at ne meet
  rw [b.corner_periodic c i] at meet
  exact ⟨ne, meet⟩

theorem corner_exposed (i : ℕ) : IsExposed ℝ H {p i} := by
  rw [← (b.incident_edges c i).2]
  exact (b.edge_exposed c _).inter (b.edge_exposed c _)

theorem extremePoints_cornerHull : (H).extremePoints ℝ = Set.range p := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i, rfl⟩
  exact (b.corner_exposed c i).isExtreme.mem_extremePoints

theorem exposed_at_head (i : ℕ) {S : Set Pt} (face : IsExposed ℝ H S)
    (many : S.Nontrivial) (proper : S ≠ H) (mem : p (i + 1) ∈ S) :
    S = E i ∨ S = E (i + 1) := by
  have hn := b.three_le
  have sub (j : ℕ) : p j ∈ H := subset_convexHull ℝ _ (Set.mem_range_self j)
  have cases := exposed_at_turn (b.corner_left c (i := i) (j := i + 2) (by omega) (by omega))
    (sub i) (sub (i + 2)) (b.hull_left c i) (b.hull_left c (i + 1)) face mem
  dsimp only at cases
  rw [b.hull_inter_line c i, b.hull_inter_line c (i + 1), b.edge_inter_next c i] at cases
  exact (cases.resolve_left proper).imp_right fun h => h.resolve_right many.ne_singleton

theorem exposed_incident_iff (i : ℕ) {S : Set Pt} (face : IsExposed ℝ H S)
    (many : S.Nontrivial) (proper : S ≠ H) :
    p i ∈ S ↔ S = E (i + n - 1) ∨ S = E i := by
  constructor
  · intro mem
    have hn := b.three_le
    have next : i + n - 1 + 1 = i + n := by omega
    have atHead : p (i + n - 1 + 1) ∈ S := by rwa [next, b.corner_periodic c i]
    have alt := b.exposed_at_head c _ face many proper atHead
    rwa [next, b.edge_periodic c i] at alt
  · have meet : p i ∈ E (i + n - 1) ∩ E i := by rw [(b.incident_edges c i).2]; rfl
    rintro (rfl | rfl)
    exacts [meet.1, meet.2]

theorem exposed_edge_iff {S : Set Pt} :
    IsExposed ℝ H S ∧ S.Nontrivial ∧ S ≠ H ↔ ∃ i < n, S = E i := by
  constructor
  · rintro ⟨face, many, proper⟩
    have hit := many.nonempty
    rw [exposed_eq_convexHull_inter face, convexHull_nonempty_iff] at hit
    obtain ⟨_, ⟨i, rfl⟩, mem⟩ := hit
    have reduce (j : ℕ) (eq : S = E j) : ∃ k < n, S = E k :=
      ⟨j % n, Nat.mod_lt _ (by have := b.three_le; omega),
        eq.trans ((b.edge_periodic c).map_mod_nat j).symm⟩
    exact ((b.exposed_incident_iff c i face many proper).mp mem).elim (reduce _) (reduce _)
  · rintro ⟨i, _, rfl⟩
    exact ⟨b.edge_exposed c i, b.edge_nontrivial c i, b.edge_proper c i⟩

end DirectionBlocks

theorem SortedDisk.corner_hull [DecidableEq ι] {b : ℕ} {s : ExchangeState ι}
    {rs : List ℤ} {ws : List ι} (d : SortedDisk F P b M h β s rs ws) :
    let t := s.run M rs ws
    let γ := SortingRun.replay M β rs
    ∃ n a, a 0 ∈ Set.Ico (0 : ℤ) M ∧ DirectionBlocks M γ n a ∧
      let p := fun i => t.P (t.V (a i))
      let H := convexHull ℝ (Set.range p)
      let E := cornerEdge p
      IsCompact H ∧ H.extremePoints ℝ = Set.range p ∧
      (∀ i, (∀ q ∈ H, 0 ≤ orient (p i) (p (i + 1)) q) ∧
        H ∩ {q | orient (p i) (p (i + 1)) q = 0} = E i ∧ IsExposed ℝ H (E i)) ∧
      (∀ i, E (i + n - 1) ≠ E i ∧ E (i + n - 1) ∩ E i = {p i}) ∧
      ∀ S, IsExposed ℝ H S ∧ S.Nontrivial ∧ S ≠ H ↔ ∃ i < n, S = E i := by
  obtain ⟨n, a, start, blocks⟩ := d.directionBlocks
  exact ⟨n, a, start, blocks, blocks.compact_cornerHull d.lifted,
    blocks.extremePoints_cornerHull d.lifted, fun i => ⟨blocks.hull_left d.lifted i,
      blocks.hull_inter_line d.lifted i, blocks.edge_exposed d.lifted i⟩,
    blocks.incident_edges d.lifted, fun _ => blocks.exposed_edge_iff d.lifted⟩

end IndexedFaces
end DelaunayDirect.DelaunayCompletion
