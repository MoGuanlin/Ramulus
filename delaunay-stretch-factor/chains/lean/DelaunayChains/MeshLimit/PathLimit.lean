module

public import DelaunayChains.MeshLimit.WalkPath
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith

@[expose] public section

namespace DelaunayChains.MeshLimit

open Set Filter
open scoped Topology

variable {Q : Set Pt} {x y : Pt} {T : ℝ}

theorem exists_uniform_subseq {I : Set ℝ} (hI : IsCompact I) (hQ : IsCompact Q)
    (F : ℕ → ℝ → Pt) (hbox : ∀ n, MapsTo (F n) I Q)
    (hspeed : ∀ n, LipschitzOnWith 1 (F n) I) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ γ : ℝ → Pt,
      TendstoUniformlyOn (F ∘ k) γ atTop I ∧ MapsTo γ I Q ∧ LipschitzOnWith 1 γ I := by
  obtain ⟨E, hc, hE, hdense⟩ := TopologicalSpace.exists_countable_dense_subset I
  have := hc.to_subtype
  let sample (n : ℕ) (i : E) := F n i
  have hprod : IsCompact (univ.pi (fun _ : E => Q)) := isCompact_univ_pi fun _ => hQ
  obtain ⟨z, _, k, hk, hz⟩ := hprod.tendsto_subseq (x := sample)
    (fun n i _ => hbox n (hE i.property))
  have cauchy : UniformCauchySeqOn (F ∘ k) atTop I := by
    refine Metric.uniformCauchySeqOn_iff.mpr fun ε hε => ?_
    have hδ : 0 < ε / 3 := by positivity
    have cover : I ⊆ ⋃ i : E, Metric.ball i.val (ε / 3) := by
      intro t ht
      obtain ⟨s, hs, hts⟩ := Metric.mem_closure_iff.mp (hdense ht) _ hδ
      exact mem_iUnion.mpr ⟨⟨s, hs⟩, hts⟩
    obtain ⟨J, hJ⟩ := hI.elim_finite_subcover _ (fun _ => Metric.isOpen_ball) cover
    have small (i : E) : ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        dist (F (k m) i) (F (k n) i) < ε / 3 :=
      Metric.cauchySeq_iff.mp (tendsto_pi_nhds.mp hz i).cauchySeq _ hδ
    choose N hN using small
    obtain ⟨M, hM⟩ := (J.image N).exists_le
    refine ⟨M, fun m hm n hn t ht => ?_⟩
    obtain ⟨i, hi, hti⟩ := mem_iUnion₂.mp (hJ ht)
    have hiM := hM (N i) (Finset.mem_image_of_mem N hi)
    have near (j : ℕ) : dist (F j t) (F j i) < ε / 3 := by
      apply lt_of_le_of_lt ((hspeed j).dist_le_mul _ ht _ (hE i.property))
      simpa only [NNReal.coe_one, one_mul] using (Metric.mem_ball.mp hti)
    refine (dist_triangle4_right _ _ (F (k m) i) (F (k n) i)).trans_lt ?_
    simp only [Function.comp_apply]
    linarith only [near (k m), near (k n), hN i m (hiM.trans hm) n (hiM.trans hn)]
  let γ (t : ℝ) := limUnder atTop (fun n => F (k n) t)
  have hγ (t) (ht : t ∈ I) : Tendsto (fun n => F (k n) t) atTop (𝓝 (γ t)) :=
    (cauchy.cauchySeq ht).tendsto_limUnder
  refine ⟨k, hk, γ, cauchy.tendstoUniformlyOn_of_tendsto hγ, ?_, ?_⟩
  · exact fun t ht => hQ.isClosed.mem_of_tendsto (hγ t ht)
      (Eventually.of_forall fun n => hbox (k n) ht)
  · exact LipschitzOnWith.of_dist_le_mul fun t ht s hs =>
      le_of_tendsto' ((hγ t ht).dist (hγ s hs)) fun n => (hspeed (k n)).dist_le_mul t ht s hs

structure PathLimit (Q : Set Pt) (x y : Pt) (T : ℝ) (ℓ : ℕ → ℝ) (F : ℕ → ℝ → Pt) where
  index : ℕ → ℕ
  strictMono : StrictMono index
  a : ℝ
  time_mem : a ∈ Icc 0 T
  lengths : Tendsto (ℓ ∘ index) atTop (𝓝 a)
  γ : ℝ → Pt
  uniform : TendstoUniformlyOn (F ∘ index) γ atTop (Icc 0 T)
  in_box : MapsTo γ (Icc 0 T) Q
  speed : LipschitzOnWith 1 γ (Icc 0 T)
  start : γ 0 = x
  finish : γ a = y

variable {ℓ : ℕ → ℝ} {F : ℕ → ℝ → Pt}

theorem PathLimit.dist_le_time (P : PathLimit Q x y T ℓ F) : dist x y ≤ P.a := by
  have h0 := left_mem_Icc.mpr (P.time_mem.1.trans P.time_mem.2)
  have h := P.speed.dist_le_mul P.a P.time_mem 0 h0
  rw [P.start, P.finish, dist_comm y x, Real.dist_eq, sub_zero, abs_of_nonneg P.time_mem.1] at h
  simpa using h

theorem PathLimit.time_le (P : PathLimit Q x y T ℓ F) {B : ℝ} (h : ∀ m, ℓ m ≤ B) :
    P.a ≤ B :=
  le_of_tendsto' P.lengths fun n => h (P.index n)

theorem exists_walk_limit {S : ℕ → Finset Pt} {G : ∀ m, SimpleGraph (S m)}
    (hQ : IsCompact Q) (hconv : Convex ℝ Q) (hS : ∀ m, (S m : Set Pt) ⊆ Q)
    (hx : ∀ m, x ∈ S m) (hy : ∀ m, y ∈ S m)
    (p : ∀ m, (G m).Walk ⟨x, hx m⟩ ⟨y, hy m⟩)
    (hbound : ∀ m, walkCost dist (p m) ≤ T) :
    Nonempty (PathLimit Q x y T (fun m => walkCost dist (p m)) (fun m => walkPoint (p m))) := by
  have htime (m) : walkCost dist (p m) ∈ Icc 0 T := ⟨walkCost_dist_nonneg _, hbound m⟩
  obtain ⟨a, ha, j, hj, hlen⟩ := isCompact_Icc.tendsto_subseq htime
  obtain ⟨k, hk, γ, hγ, hbox, hspeed⟩ := exists_uniform_subseq
    (I := Icc 0 T) isCompact_Icc hQ (fun n => walkPoint (p (j n)))
    (fun n _ ht => walkPoint_mem hconv (hS (j n)) _ ht.1)
    (fun n => (walkPoint_speed (p (j n))).lipschitzOnWith)
  have hlim := hlen.comp hk.tendsto_atTop
  refine ⟨⟨j ∘ k, hj.comp hk, a, ha, hlim, γ, hγ, hbox, hspeed, ?_, ?_⟩⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hγ.tendsto_at (left_mem_Icc.mpr (ha.1.trans ha.2)))
      tendsto_const_nhds (Eventually.of_forall fun _ => walkPoint_zero _)
  · have hwithin := tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall fun n => htime (j (k n))⟩
    exact tendsto_nhds_unique_of_eventuallyEq (hγ.tendsto_comp (hspeed.continuousOn a ha) hwithin)
      tendsto_const_nhds (Eventually.of_forall fun _ => walkPoint_stop _ le_rfl)

theorem exists_short_path_limit {S : ℕ → Finset Pt} (D : ∀ m, DelaunayTriangulation (S m))
    (hQ : IsCompact Q) (hconv : Convex ℝ Q) (hS : ∀ m, (S m : Set Pt) ⊆ Q)
    (hx : ∀ m, x ∈ S m) (hy : ∀ m, y ∈ S m) (hxy : x ≠ y) {δ : ℝ} (hδ : 0 < δ)
    (hshort : ∃ᶠ m in atTop, d_D (D m) ⟨x, hx m⟩ ⟨y, hy m⟩ ≤ T - δ) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∃ p : ∀ n, (D (j n)).graph.Path ⟨x, hx (j n)⟩ ⟨y, hy (j n)⟩,
        (∀ n, walkCost dist (p n).val = d_D (D (j n)) ⟨x, hx (j n)⟩ ⟨y, hy (j n)⟩) ∧
        ∃ P : PathLimit Q x y T (fun n => walkCost dist (p n).val)
            (fun n => walkPoint (p n).val),
          0 < P.a ∧ dist x y ≤ P.a ∧ P.a ≤ T - δ := by
  obtain ⟨j, hj, hdist⟩ := extraction_of_frequently_atTop hshort
  choose p hp using fun n => exists_shortest_d_D (D (j n)) ⟨x, hx (j n)⟩ ⟨y, hy (j n)⟩
  have hcost (n) : walkCost dist (p n).val ≤ T - δ := (hp n).trans_le (hdist n)
  obtain ⟨P⟩ := exists_walk_limit (S := S ∘ j) (G := fun n => (D (j n)).graph)
    hQ hconv (fun n => hS (j n)) (fun n => hx (j n)) (fun n => hy (j n))
    (fun n => (p n).val) (fun n => (hcost n).trans (sub_le_self _ hδ.le))
  exact ⟨j, hj, p, hp, P, (dist_pos.mpr hxy).trans_le P.dist_le_time,
    P.dist_le_time, P.time_le hcost⟩

end DelaunayChains.MeshLimit
