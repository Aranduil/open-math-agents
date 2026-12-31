import OMAStatements.S_arxiv_1810_05317_c2
import Mathlib

/-!
Proof for arxiv-1810.05317-c2: the graphs whose independence polynomial equals that of the
odd cycle `C_n` are `C_n`, `D_n`, and for `n = 9` and `n = 15` the ten graphs of the lists.
This is Ng's theorem (Boon Leong Ng, Independence equivalence classes of cycles,
Discrete Math. 344 (12) (2021) 112605, Theorem 6 of arXiv 2104.10080). Ng cites M. R. Oboudi
(Discuss. Math. Graph Theory 38 (2018)) for the connected graphs of the class; here that case
comes out of the same argument as the rest (a single component, step 5). Even cycles are the earlier work of
Beaton, Brown and Cameron (Independence equivalence classes of paths and cycles, arXiv
1810.05317), whose Proposition 2.5 is the parent statement. The proof follows Ng's plan; some
steps are done differently, as noted below. No outside Lean library is used.

1. Models (`pm_`): independence polynomials of paths `Pp m`, cycles and `D_m` (`Lc m`, the
   Lucas polynomials), and of the unicyclic shapes `E_{a,b}` (`eG`), `A_{a,b}` (`aG`) and
   `B_{c,p,q}` (`bG`), by deleting one vertex at a time.
2. Algebra of `Lc n`, `n` odd (`al_`): with `x = -z/(1+z)^2`, `(1+z)^m Lc m(x) = 1 + z^m`.
   A transform turns every factor of `Lc n` in `ℕ[X]` into a product of cyclotomic
   polynomials `Φ_(2d)`, `d ∣ n`, and the functional `2 c2 + c1 - c1^2`, which vanishes on
   each of them, gives the relation that makes every component unicyclic (`al_unicyc`); `1+z^n`
   is separable, so `(1+3x)^2` does not divide `Lc n` and at most one component is `C_3`.
3. Counts (`ct_`, `fb_`): coefficients 1, 2, 3 of an independence polynomial in terms of
   vertices, edges, triangles and degrees; the additive functional `3 c3 - 3 c1 c2 + c1^3`
   gives that the sum over components of (sum of C(d-1,2) minus triangles) is zero.
4. Shapes (`st_`, `fz_shape0`, `fz_shape1`): a connected graph with as many edges as vertices
   and that defect 0 is `C_m` or `D_m`; with defect 1 it is `E_{a,b}`, `A_{a,b}` or
   `B_{c,p,q}`; `C_3` has defect -1.
5. Equations (`dp_`): instead of Ng's comparison of coefficients, the identity
   `Lc 3 * ∏ Lc (m_j) * I_X = Lc n` is evaluated at `x = -1/4` and `x = -2/9` (the points
   `z = 1` and `z = 2`), which leaves only `n = 9` and `n = 15` with the listed parameters;
   without a `C_3` component the value at `-1/4` forces a single component.
6. Isomorphisms (`ni_`, `fa_`): the decomposition of a graph into its components, explicit
   isomorphisms of the list members with sums of models, and invariants that tell the listed
   graphs apart.
-/


namespace OMA.P1810
open Finset Classical Polynomial OMA.S_arxiv_1810_05317_c2

noncomputable section Found

variable {V : Type} [Fintype V]

/-- `S` is independent in `G`. -/
def IndepIn (G : SimpleGraph V) (S : Finset V) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

/-- The independence polynomial of the subgraph induced on `U`. -/
def ipU (G : SimpleGraph V) (U : Finset V) : ℕ[X] :=
  ∑ S ∈ U.powerset.filter (IndepIn G), X ^ S.card

lemma indepPoly_eq_ipU (G : SimpleGraph V) : indepPoly G = ipU G univ := by
  unfold indepPoly ipU
  rw [powerset_univ]
  refine sum_congr ?_ fun _ _ => rfl
  ext S; simp [IndepIn]

lemma ipU_empty (G : SimpleGraph V) : ipU G ∅ = 1 := by
  unfold ipU
  rw [powerset_empty]
  have : (({∅} : Finset (Finset V)).filter (IndepIn G)) = {∅} := by
    ext S; simp only [mem_filter, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, fun u hu => by simp at hu⟩
  rw [this, sum_singleton, card_empty, pow_zero]

lemma ipU_coeff (G : SimpleGraph V) (U : Finset V) (k : ℕ) :
    (ipU G U).coeff k = ((U.powerset.filter (IndepIn G)).filter (fun S => S.card = k)).card := by
  unfold ipU
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [card_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : S.card = k
  · simp [h]
  · have h' : k ≠ S.card := fun e => h e.symm
    simp [h, h']

/-- Deleting a vertex `v ∈ U`: `I(U) = I(U - v) + x I(U - N[v])`. -/
lemma ipU_delete (G : SimpleGraph V) (U : Finset V) (v : V) (hv : v ∈ U) :
    ipU G U = ipU G (U.erase v) + X * ipU G (U.filter fun w => w ≠ v ∧ ¬ G.Adj v w) := by
  unfold ipU
  rw [← sum_filter_add_sum_filter_not _ (fun S => v ∈ S)]
  rw [add_comm]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun x hx => mem_erase.2 ⟨fun e => h3 (e ▸ hx), h1 hx⟩, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun x hx => (mem_erase.1 (h1 hx)).2, h2⟩, fun h => (mem_erase.1 (h1 h)).1 rfl⟩
  · rw [mul_sum]
    refine sum_nbij' (fun S => S.erase v) (fun S => insert v S) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter] at hS ⊢
      refine ⟨fun w hw => ?_, fun a ha b hb => hS.1.2 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩
      have hw' := mem_erase.1 hw
      exact mem_filter.2 ⟨hS.1.1 hw'.2, hw'.1, hS.1.2 v hS.2 w hw'.2⟩
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter] at hS ⊢
      refine ⟨⟨insert_subset hv fun w hw => (mem_filter.1 (hS.1 hw)).1, ?_⟩, mem_insert_self _ _⟩
      intro a ha b hb
      by_cases hav : a = v
      · subst hav
        by_cases hbv : b = a
        · subst hbv; exact G.irrefl
        · have hb' : b ∈ S := (mem_insert.1 hb).resolve_left hbv
          exact (mem_filter.1 (hS.1 hb')).2.2
      · have ha' : a ∈ S := (mem_insert.1 ha).resolve_left hav
        by_cases hbv : b = v
        · subst hbv; exact fun h => (mem_filter.1 (hS.1 ha')).2.2 h.symm
        · have hb' : b ∈ S := (mem_insert.1 hb).resolve_left hbv
          exact hS.2 a ha' b hb'
    · intro S hS
      simp only [mem_filter] at hS
      exact insert_erase hS.2
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter] at hS
      apply erase_insert
      intro h
      exact (mem_filter.1 (hS.1 h)).2.1 rfl
    · intro S hS
      simp only [mem_filter] at hS
      rw [← pow_succ', card_erase_add_one hS.2]

/-- Two vertex sets with no edges between them. -/
lemma ipU_union (G : SimpleGraph V) (A B : Finset V) (hd : Disjoint A B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) : ipU G (A ∪ B) = ipU G A * ipU G B := by
  unfold ipU
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine sum_nbij' (fun S => (S ∩ A, S ∩ B)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powerset, mem_product] at hS ⊢
    exact ⟨⟨inter_subset_right, fun a ha b hb => hS.2 a (mem_inter.1 ha).1 b (mem_inter.1 hb).1⟩,
      ⟨inter_subset_right, fun a ha b hb => hS.2 a (mem_inter.1 ha).1 b (mem_inter.1 hb).1⟩⟩
  · intro p hp
    simp only [mem_filter, mem_powerset, mem_product] at hp ⊢
    refine ⟨union_subset_union hp.1.1 hp.2.1, fun a ha b hb => ?_⟩
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact hp.1.2 a ha b hb
    · exact hno a (hp.1.1 ha) b (hp.2.1 hb)
    · exact fun h => hno b (hp.1.1 hb) a (hp.2.1 ha) h.symm
    · exact hp.2.2 a ha b hb
  · intro S hS
    simp only [mem_filter, mem_powerset, coe_filter] at hS
    rw [← inter_union_distrib_left, inter_eq_left.2 hS.1]
  · intro p hp
    simp only [mem_filter, mem_powerset, mem_product] at hp
    have h1 : p.1 ∩ B = ∅ := disjoint_iff_inter_eq_empty.1 (hd.mono_left hp.1.1)
    have h2 : p.2 ∩ A = ∅ := disjoint_iff_inter_eq_empty.1 (hd.symm.mono_left hp.2.1)
    ext x <;> simp only [union_inter_distrib_right, inter_eq_left.2 hp.1.1, inter_eq_left.2 hp.2.1,
      h1, h2, union_empty, empty_union]
  · intro S hS
    simp only [mem_filter, mem_powerset, coe_filter] at hS
    rw [← pow_add, ← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right hd)), ← inter_union_distrib_left,
      inter_eq_left.2 hS.1]

/-- `ipU` only depends on the adjacency inside `U`. -/
lemma ipU_congr {W : Type} [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) (U : Finset V)
    (U' : Finset W) (e : V ≃ W) (hU : ∀ v, v ∈ U ↔ e v ∈ U')
    (hadj : ∀ u ∈ U, ∀ v ∈ U, (G.Adj u v ↔ H.Adj (e u) (e v))) : ipU H U' = ipU G U := by
  unfold ipU
  refine sum_nbij' (fun S => S.map e.symm.toEmbedding) (fun S => S.map e.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powerset, coe_filter] at hS ⊢
    refine ⟨fun x hx => ?_, fun a ha b hb => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      exact (hU _).2 (by simpa using hS.1 hy)
    · obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
      have h1 := (hU (e.symm a')).2 (by simpa using hS.1 ha')
      have h2 := (hU (e.symm b')).2 (by simpa using hS.1 hb')
      simp only [Equiv.coe_toEmbedding]
      rw [hadj _ h1 _ h2]
      simpa using hS.2 a' ha' b' hb'
  · intro S hS
    simp only [mem_filter, mem_powerset, coe_filter] at hS ⊢
    refine ⟨fun x hx => ?_, fun a ha b hb => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
      exact (hU _).1 (hS.1 hy)
    · obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
      simp only [Equiv.coe_toEmbedding]
      rw [← hadj _ (hS.1 ha') _ (hS.1 hb')]
      exact hS.2 a' ha' b' hb'
  · intro S _
    ext x; simp
  · intro S _
    ext x; simp
  · intro S _
    simp

lemma ipU_iso {W : Type} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    indepPoly H = indepPoly G := by
  rw [indepPoly_eq_ipU, indepPoly_eq_ipU]
  exact ipU_congr G H univ univ φ.toEquiv (by simp) fun u _ v _ => φ.map_adj_iff.symm

lemma indepPoly_induce (G : SimpleGraph V) (U : Finset V) :
    indepPoly (G.induce (U : Set V)) = ipU G U := by
  rw [indepPoly_eq_ipU]
  unfold ipU
  refine sum_nbij' (fun S => S.map (Function.Embedding.subtype _))
    (fun S => univ.filter fun x => x.1 ∈ S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and, mem_powerset] at hS ⊢
    refine ⟨fun x hx => ?_, fun a ha b hb => ?_⟩
    · obtain ⟨y, _, rfl⟩ := mem_map.1 hx
      exact y.2
    · obtain ⟨a', ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := mem_map.1 hb
      exact hS.2 a' ha' b' hb'
  · intro S hS
    simp only [mem_filter, mem_univ, true_and, mem_powerset] at hS ⊢
    refine ⟨subset_univ _, fun a ha b hb => ?_⟩
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact hS.2 _ ha _ hb
  · intro S _
    ext x; simp
  · intro S hS
    simp only [mem_filter, mem_univ, true_and, mem_powerset] at hS
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, by simpa using hS.1 hx⟩, hx, rfl⟩
  · intro S _
    rw [card_map]

/-- Path polynomials: `I(P_m)`. -/
def Pp : ℕ → ℕ[X]
  | 0 => 1
  | 1 => 1 + X
  | m + 2 => Pp (m + 1) + X * Pp m

/-- Lucas polynomials: `I(C_m)` for `m ≥ 3`, with `Lc 2 = I(P_2)`. -/
def Lc : ℕ → ℕ[X]
  | 0 => C 2
  | 1 => 1
  | m + 2 => Lc (m + 1) + X * Lc m

lemma Pp_succ_succ (m : ℕ) : Pp (m + 2) = Pp (m + 1) + X * Pp m := rfl
lemma Lc_succ_succ (m : ℕ) : Lc (m + 2) = Lc (m + 1) + X * Lc m := rfl

/-- `E_{a,b}`: the path `0 - 1 - ... - (a+2+b)` plus the edge `0 - (a+2)`, i.e. the cycle on
`0, ..., a+2` with a pendant path of `b` vertices at `a+2`. `eG 0 b` is `D_(b+3)`. -/
def eG (a b : ℕ) : SimpleGraph (Fin (a + 3 + b)) :=
  SimpleGraph.fromRel fun u v => v.val = u.val + 1 ∨ (u.val = 0 ∧ v.val = a + 2)

/-- `A_{a,b}`: the path `0 - 1 - ... - (a+b+1)` plus a vertex `a+b+2` adjacent to `a` and `a+1`
(a triangle with pendant paths of `a` and `b` vertices at two corners). -/
def aG (a b : ℕ) : SimpleGraph (Fin (a + b + 3)) :=
  SimpleGraph.fromRel fun u v => (v.val = u.val + 1 ∧ v.val ≤ a + b + 1) ∨
    (v.val = a + b + 2 ∧ (u.val = a ∨ u.val = a + 1))

/-- `B_{c,p,q}`: the path `0 - ... - (p+c+2)` (the branch `u_p, ..., u_1`, the fork `p`, the
vertices `v_c, ..., v_1`, then the triangle corners `p+c+1`, `p+c+2`), a vertex `p+c+3` adjacent to
`p+c+1` and `p+c+2`, and the branch `p - (p+c+4) - ... - (p+c+3+q)` at the fork. -/
def bG (c p q : ℕ) : SimpleGraph (Fin (p + c + q + 4)) :=
  SimpleGraph.fromRel fun u v => (v.val = u.val + 1 ∧ v.val ≤ p + c + 2) ∨
    (v.val = p + c + 3 ∧ (u.val = p + c + 1 ∨ u.val = p + c + 2)) ∨
    (u.val = p ∧ v.val = p + c + 4) ∨ (p + c + 4 ≤ u.val ∧ v.val = u.val + 1)

/-- The independence polynomial is the product over the connected components. -/
lemma ipU_biUnion (G : SimpleGraph V) (s : Finset G.ConnectedComponent) :
    ipU G (s.biUnion fun c => c.supp.toFinset) = ∏ c ∈ s, ipU G c.supp.toFinset := by
  induction s using Finset.induction_on with
  | empty => simp [ipU_empty]
  | insert c s hc ih =>
    rw [biUnion_insert, prod_insert hc, ← ih]
    apply ipU_union
    · rw [disjoint_biUnion_right]
      intro d hd
      rw [Set.disjoint_toFinset]
      exact SimpleGraph.pairwise_disjoint_supp_connectedComponent G
        (fun h => hc (h ▸ hd))
    · intro a ha b hb hab
      simp only [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at ha
      simp only [mem_biUnion, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff] at hb
      obtain ⟨d, hd, rfl⟩ := hb
      apply hc
      rw [← ha, SimpleGraph.ConnectedComponent.eq.2 hab.reachable]
      exact hd

lemma indepPoly_prod_comp (G : SimpleGraph V) :
    indepPoly G = ∏ c : G.ConnectedComponent, ipU G c.supp.toFinset := by
  rw [indepPoly_eq_ipU, ← ipU_biUnion]
  congr 1
  ext v
  simp only [mem_univ, mem_biUnion, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
    true_and]
  exact ⟨fun _ => ⟨_, rfl⟩, fun _ => trivial⟩

end Found
end OMA.P1810

namespace OMA.P1810
open Finset Classical Polynomial OMA.S_arxiv_1810_05317_c2

noncomputable section PolyModels

/-- The vertices of `Fin N` with value in `[o, o + k)`. -/
def pm_sg (N o k : ℕ) : Finset (Fin N) := univ.filter fun i => o ≤ i.val ∧ i.val < o + k

lemma pm_mem_sg {N o k : ℕ} (i : Fin N) : i ∈ pm_sg N o k ↔ (o ≤ i.val ∧ i.val < o + k) := by
  simp [pm_sg]

lemma pm_Pp_step (k : ℕ) : Pp (k + 1) = Pp k + X * Pp (k - 1) := by
  rcases k with _ | k
  · simp [Pp]
  · exact Pp_succ_succ k

lemma pm_Lc3 (k : ℕ) : Lc (k + 3) = Pp (k + 2) + X * Pp k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | _ | k
  · simp [Lc, Pp] ; ring
  · simp [Lc, Pp] ; ring
  · have e1 : Lc (k + 4) = Pp (k + 3) + X * Pp (k + 1) := ih (k + 1) (by omega)
    have e2 : Lc (k + 3) = Pp (k + 2) + X * Pp k := ih k (by omega)
    have e3 : Lc (k + 5) = Lc (k + 4) + X * Lc (k + 3) := Lc_succ_succ (k + 3)
    have e4 : Pp (k + 4) = Pp (k + 3) + X * Pp (k + 2) := Pp_succ_succ (k + 2)
    have e5 : Pp (k + 2) = Pp (k + 1) + X * Pp k := Pp_succ_succ k
    show Lc (k + 5) = Pp (k + 4) + X * Pp (k + 2)
    rw [e3, e1, e2, e4, e5]
    ring

lemma pm_Lc (k : ℕ) (hk : 1 ≤ k) : Lc (k + 1) = Pp k + X * Pp (k - 2) := by
  rcases k with _ | _ | k
  · omega
  · simp [Lc, Pp] ; ring
  · exact pm_Lc3 k

/-- Deleting a vertex, with the two smaller sets given by membership. -/
lemma pm_del {V : Type} [Fintype V] (G : SimpleGraph V) (U A B : Finset V) (v : V) (hv : v ∈ U)
    (hA : ∀ w, w ∈ A ↔ (w ∈ U ∧ w ≠ v))
    (hB : ∀ w, w ∈ B ↔ (w ∈ U ∧ w ≠ v ∧ ¬ G.Adj v w)) :
    ipU G U = ipU G A + X * ipU G B := by
  rw [ipU_delete G U v hv]
  congr 1
  · congr 1
    ext w
    rw [mem_erase, hA]
    exact and_comm
  · congr 2
    ext w
    rw [mem_filter, hB]

lemma pm_un {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (hd : ∀ x, x ∈ A → x ∈ B → False) (hno : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) :
    ipU G (A ∪ B) = ipU G A * ipU G B := by
  convert ipU_union G A B (disjoint_left.2 fun x h1 h2 => hd x h1 h2) hno using 2
  ext x
  simp only [mem_union]

lemma pm_un_sg {N : ℕ} (G : SimpleGraph (Fin N)) (o1 k1 o2 k2 : ℕ) (hd : o1 + k1 ≤ o2)
    (hno : ∀ x y : Fin N, o1 ≤ x.val → x.val < o1 + k1 → o2 ≤ y.val → y.val < o2 + k2 →
      ¬ G.Adj x y) :
    ipU G (pm_sg N o1 k1 ∪ pm_sg N o2 k2) = ipU G (pm_sg N o1 k1) * ipU G (pm_sg N o2 k2) :=
  pm_un G _ _ (fun x h1 h2 => by simp only [pm_mem_sg] at h1 h2; omega)
    (fun x hx y hy => by
      simp only [pm_mem_sg] at hx hy
      exact hno x y hx.1 hx.2 hy.1 hy.2)

/-- An induced path on consecutive values has the path polynomial. -/
lemma pm_seg {N : ℕ} (G : SimpleGraph (Fin N)) (o K : ℕ) (hK : o + K ≤ N)
    (hadj : ∀ i j : Fin N, o ≤ i.val → i.val < o + K → o ≤ j.val → j.val < o + K →
      (G.Adj i j ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val))) :
    ∀ k, k ≤ K → ipU G (pm_sg N o k) = Pp k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  rcases k with _ | k
  · have he : pm_sg N o 0 = ∅ := by
      ext w
      rw [pm_mem_sg]
      constructor
      · intro h
        omega
      · intro h
        simp at h
    rw [he, ipU_empty]
    rfl
  · obtain ⟨v, hv⟩ : ∃ v : Fin N, v.val = o + k := ⟨⟨o + k, by omega⟩, rfl⟩
    have hvU : v ∈ pm_sg N o (k + 1) := by
      rw [pm_mem_sg]
      omega
    have hA : ∀ w, w ∈ pm_sg N o k ↔ (w ∈ pm_sg N o (k + 1) ∧ w ≠ v) := by
      intro w
      rw [pm_mem_sg, pm_mem_sg, ne_eq, Fin.ext_iff]
      omega
    have hB : ∀ w, w ∈ pm_sg N o (k - 1) ↔
        (w ∈ pm_sg N o (k + 1) ∧ w ≠ v ∧ ¬ G.Adj v w) := by
      intro w
      rw [pm_mem_sg, pm_mem_sg, ne_eq, Fin.ext_iff]
      constructor
      · intro h
        rw [hadj v w (by omega) (by omega) h.1 (by omega)]
        omega
      · rintro ⟨h1, h2, h3⟩
        rw [hadj v w (by omega) (by omega) h1.1 (by omega)] at h3
        omega
    rw [pm_del G _ _ _ v hvU hA hB, pm_Pp_step, ih k (by omega) (by omega),
      ih (k - 1) (by omega) (by omega)]

/-- An induced path of `k ≥ 1` vertices plus a vertex `t` joined to its last two vertices
(to the single vertex when `k = 1`) has polynomial `Lc (k + 1)`. -/
lemma pm_tri {N : ℕ} (G : SimpleGraph (Fin N)) (o k : ℕ) (t : Fin N) (hk1 : 1 ≤ k)
    (hk : o + k ≤ N) (ht : t.val < o ∨ o + k ≤ t.val)
    (hadj : ∀ i j : Fin N, o ≤ i.val → i.val < o + k → o ≤ j.val → j.val < o + k →
      (G.Adj i j ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)))
    (htadj : ∀ i : Fin N, o ≤ i.val → i.val < o + k → (G.Adj t i ↔ o + k ≤ i.val + 2)) :
    ipU G (insert t (pm_sg N o k)) = Lc (k + 1) := by
  have htU : t ∈ insert t (pm_sg N o k) := mem_insert_self t _
  have hA : ∀ w, w ∈ pm_sg N o k ↔ (w ∈ insert t (pm_sg N o k) ∧ w ≠ t) := by
    intro w
    rw [mem_insert, pm_mem_sg, ne_eq, Fin.ext_iff]
    omega
  have hB : ∀ w, w ∈ pm_sg N o (k - 2) ↔
      (w ∈ insert t (pm_sg N o k) ∧ w ≠ t ∧ ¬ G.Adj t w) := by
    intro w
    rw [mem_insert, pm_mem_sg, pm_mem_sg, ne_eq, Fin.ext_iff]
    constructor
    · intro h
      rw [htadj w h.1 (by omega)]
      omega
    · rintro ⟨h1, h2, h3⟩
      have hw : o ≤ w.val ∧ w.val < o + k := by omega
      rw [htadj w hw.1 hw.2] at h3
      omega
  rw [pm_del G _ _ _ t htU hA hB, pm_seg G o k hk hadj k le_rfl,
    pm_seg G o k hk hadj (k - 2) (by omega), pm_Lc k hk1]

lemma pm_mod (x m : ℕ) (h : x < 2 * m) : (x < m ∧ x % m = x) ∨ (m ≤ x ∧ x % m = x - m) := by
  by_cases hx : x < m
  · exact Or.inl ⟨hx, Nat.mod_eq_of_lt hx⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma pm_cyc_adj {m : ℕ} (hm : 2 ≤ m) (u v : Fin m) :
    (SimpleGraph.cycleGraph m).Adj u v ↔ (u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
      (u.val = 0 ∧ v.val + 1 = m) ∨ (v.val = 0 ∧ u.val + 1 = m)) := by
  rw [SimpleGraph.cycleGraph_adj', Fin.val_sub, Fin.val_sub]
  have hu := u.isLt
  have hv := v.isLt
  rcases pm_mod (m - v.val + u.val) m (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases pm_mod (m - u.val + v.val) m (by omega) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
  rw [h2, h4] <;> omega

lemma pm_dG_adj (n : ℕ) (i j : Fin n) : (dGraph n).Adj i j ↔ (i.val ≠ j.val ∧
    ((i.val < 3 ∧ j.val < 3) ∨ (2 ≤ i.val ∧ j.val = i.val + 1) ∨ (2 ≤ j.val ∧ i.val = j.val + 1))) := by
  simp only [dGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  omega

lemma pm_eG_adj (a b : ℕ) (i j : Fin (a + 3 + b)) : (eG a b).Adj i j ↔ (i.val ≠ j.val ∧
    (j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = a + 2) ∨ i.val = j.val + 1 ∨
      (j.val = 0 ∧ i.val = a + 2))) := by
  simp only [eG, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  omega

lemma pm_aG_adj (a b : ℕ) (i j : Fin (a + b + 3)) : (aG a b).Adj i j ↔ (i.val ≠ j.val ∧
    ((j.val = i.val + 1 ∧ j.val ≤ a + b + 1) ∨ (j.val = a + b + 2 ∧ (i.val = a ∨ i.val = a + 1)) ∨
      (i.val = j.val + 1 ∧ i.val ≤ a + b + 1) ∨
      (i.val = a + b + 2 ∧ (j.val = a ∨ j.val = a + 1)))) := by
  simp only [aG, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  omega

lemma pm_bG_adj (c p q : ℕ) (i j : Fin (p + c + q + 4)) : (bG c p q).Adj i j ↔ (¬ i.val = j.val ∧
    (((j.val = i.val + 1 ∧ j.val ≤ p + c + 2) ∨
      (j.val = p + c + 3 ∧ (i.val = p + c + 1 ∨ i.val = p + c + 2)) ∨
      (i.val = p ∧ j.val = p + c + 4) ∨ (p + c + 4 ≤ i.val ∧ j.val = i.val + 1)) ∨
     ((i.val = j.val + 1 ∧ i.val ≤ p + c + 2) ∨
      (i.val = p + c + 3 ∧ (j.val = p + c + 1 ∨ j.val = p + c + 2)) ∨
      (j.val = p ∧ i.val = p + c + 4) ∨ (p + c + 4 ≤ j.val ∧ i.val = j.val + 1)))) := by
  simp only [bG, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]

theorem pm_path (m : ℕ) : indepPoly (SimpleGraph.pathGraph m) = Pp m := by
  have hu : (univ : Finset (Fin m)) = pm_sg m 0 m := by
    ext w
    rw [pm_mem_sg]
    have := w.isLt
    simp only [mem_univ, true_iff]
    omega
  rw [indepPoly_eq_ipU, hu]
  exact pm_seg _ 0 m (by omega) (fun i j _ _ _ _ => SimpleGraph.pathGraph_adj) m le_rfl

theorem pm_cycle (m : ℕ) (hm : 3 ≤ m) : indepPoly (SimpleGraph.cycleGraph m) = Lc m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin (k + 3), v.val = k + 2 := ⟨⟨k + 2, by omega⟩, rfl⟩
  have hA : ∀ w : Fin (k + 3), w ∈ pm_sg _ 0 (k + 2) ↔ (w ∈ univ ∧ w ≠ v) := by
    intro w
    simp only [pm_mem_sg, mem_univ, true_and, ne_eq, Fin.ext_iff]
    have := w.isLt
    omega
  have hB : ∀ w : Fin (k + 3), w ∈ pm_sg _ 1 k ↔
      (w ∈ univ ∧ w ≠ v ∧ ¬ (SimpleGraph.cycleGraph (k + 3)).Adj v w) := by
    intro w
    simp only [pm_mem_sg, mem_univ, true_and, ne_eq, Fin.ext_iff, pm_cyc_adj (show 2 ≤ k + 3 by omega)]
    have := w.isLt
    omega
  rw [indepPoly_eq_ipU, pm_del _ univ _ _ v (mem_univ v) hA hB,
    pm_seg (SimpleGraph.cycleGraph (k + 3)) 0 (k + 2) (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_cyc_adj (by omega)]; omega) (k + 2) le_rfl,
    pm_seg (SimpleGraph.cycleGraph (k + 3)) 1 k (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_cyc_adj (by omega)]; omega) k le_rfl, pm_Lc3]

theorem pm_dG (m : ℕ) (hm : 3 ≤ m) : indepPoly (dGraph m) = Lc m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin (k + 3), v.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hA : ∀ w : Fin (k + 3), w ∈ pm_sg _ 1 (k + 2) ↔ (w ∈ univ ∧ w ≠ v) := by
    intro w
    simp only [pm_mem_sg, mem_univ, true_and, ne_eq, Fin.ext_iff]
    have := w.isLt
    omega
  have hB : ∀ w : Fin (k + 3), w ∈ pm_sg _ 3 k ↔
      (w ∈ univ ∧ w ≠ v ∧ ¬ (dGraph (k + 3)).Adj v w) := by
    intro w
    simp only [pm_mem_sg, mem_univ, true_and, ne_eq, Fin.ext_iff, pm_dG_adj]
    have := w.isLt
    omega
  rw [indepPoly_eq_ipU, pm_del _ univ _ _ v (mem_univ v) hA hB,
    pm_seg (dGraph (k + 3)) 1 (k + 2) (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_dG_adj]; omega) (k + 2) le_rfl,
    pm_seg (dGraph (k + 3)) 3 k (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_dG_adj]; omega) k le_rfl, pm_Lc3]

theorem pm_eG (a b : ℕ) (hb : 1 ≤ b) :
    indepPoly (eG a b) = Pp (a + 2) * Pp b + X * Pp a * Pp (b - 1) := by
  obtain ⟨v, hv⟩ : ∃ v : Fin (a + 3 + b), v.val = a + 2 := ⟨⟨a + 2, by omega⟩, rfl⟩
  have hA : ∀ w : Fin (a + 3 + b), w ∈ pm_sg _ 0 (a + 2) ∪ pm_sg _ (a + 3) b ↔
      (w ∈ univ ∧ w ≠ v) := by
    intro w
    simp only [mem_union, pm_mem_sg, mem_univ, true_and, ne_eq, Fin.ext_iff]
    have := w.isLt
    omega
  have hB : ∀ w : Fin (a + 3 + b), w ∈ pm_sg _ 1 a ∪ pm_sg _ (a + 4) (b - 1) ↔
      (w ∈ univ ∧ w ≠ v ∧ ¬ (eG a b).Adj v w) := by
    intro w
    simp only [mem_union, pm_mem_sg, mem_univ, true_and, ne_eq, Fin.ext_iff, pm_eG_adj]
    have := w.isLt
    omega
  rw [indepPoly_eq_ipU, pm_del _ univ _ _ v (mem_univ v) hA hB,
    pm_un_sg (eG a b) 0 (a + 2) (a + 3) b (by omega)
      (fun x y h1 h2 h3 h4 => by rw [pm_eG_adj]; omega),
    pm_un_sg (eG a b) 1 a (a + 4) (b - 1) (by omega)
      (fun x y h1 h2 h3 h4 => by rw [pm_eG_adj]; omega),
    pm_seg (eG a b) 0 (a + 2) (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_eG_adj]; omega) (a + 2) le_rfl,
    pm_seg (eG a b) (a + 3) b (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_eG_adj]; omega) b le_rfl,
    pm_seg (eG a b) 1 a (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_eG_adj]; omega) a le_rfl,
    pm_seg (eG a b) (a + 4) (b - 1) (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_eG_adj]; omega) (b - 1) le_rfl]
  ring

theorem pm_eG0 (b : ℕ) : indepPoly (eG 0 b) = Lc (b + 3) := by
  obtain ⟨v, hv⟩ : ∃ v : Fin (0 + 3 + b), v.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hA : ∀ w : Fin (0 + 3 + b), w ∈ pm_sg _ 1 (b + 2) ↔ (w ∈ univ ∧ w ≠ v) := by
    intro w
    simp only [pm_mem_sg, mem_univ, true_and, ne_eq, Fin.ext_iff]
    have := w.isLt
    omega
  have hB : ∀ w : Fin (0 + 3 + b), w ∈ pm_sg _ 3 b ↔
      (w ∈ univ ∧ w ≠ v ∧ ¬ (eG 0 b).Adj v w) := by
    intro w
    simp only [pm_mem_sg, mem_univ, true_and, ne_eq, Fin.ext_iff, pm_eG_adj]
    have := w.isLt
    omega
  rw [indepPoly_eq_ipU, pm_del _ univ _ _ v (mem_univ v) hA hB,
    pm_seg (eG 0 b) 1 (b + 2) (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_eG_adj]; omega) (b + 2) le_rfl,
    pm_seg (eG 0 b) 3 b (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_eG_adj]; omega) b le_rfl, pm_Lc3]

theorem pm_aG (a b : ℕ) : indepPoly (aG a b) = Pp (a + b + 2) + X * Pp a * Pp b := by
  obtain ⟨v, hv⟩ : ∃ v : Fin (a + b + 3), v.val = a + b + 2 := ⟨⟨a + b + 2, by omega⟩, rfl⟩
  have hA : ∀ w : Fin (a + b + 3), w ∈ pm_sg _ 0 (a + b + 2) ↔ (w ∈ univ ∧ w ≠ v) := by
    intro w
    simp only [pm_mem_sg, mem_univ, true_and, ne_eq, Fin.ext_iff]
    have := w.isLt
    omega
  have hB : ∀ w : Fin (a + b + 3), w ∈ pm_sg _ 0 a ∪ pm_sg _ (a + 2) b ↔
      (w ∈ univ ∧ w ≠ v ∧ ¬ (aG a b).Adj v w) := by
    intro w
    simp only [mem_union, pm_mem_sg, mem_univ, true_and, ne_eq, Fin.ext_iff, pm_aG_adj]
    have := w.isLt
    omega
  rw [indepPoly_eq_ipU, pm_del _ univ _ _ v (mem_univ v) hA hB,
    pm_un_sg (aG a b) 0 a (a + 2) b (by omega)
      (fun x y h1 h2 h3 h4 => by rw [pm_aG_adj]; omega),
    pm_seg (aG a b) 0 (a + b + 2) (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_aG_adj]; omega) (a + b + 2) le_rfl,
    pm_seg (aG a b) 0 a (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_aG_adj]; omega) a le_rfl,
    pm_seg (aG a b) (a + 2) b (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_aG_adj]; omega) b le_rfl]
  ring

theorem pm_bG (c p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    indepPoly (bG c p q) =
      Lc (c + 3) * Pp p * Pp q + X * Lc (c + 2) * Pp (p - 1) * Pp (q - 1) := by
  obtain ⟨v, hv⟩ : ∃ v : Fin (p + c + q + 4), v.val = p := ⟨⟨p, by omega⟩, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (p + c + q + 4), t.val = p + c + 3 := ⟨⟨p + c + 3, by omega⟩, rfl⟩
  have hA : ∀ w : Fin (p + c + q + 4), w ∈ pm_sg _ 0 p ∪
      (insert t (pm_sg _ (p + 1) (c + 2)) ∪ pm_sg _ (p + c + 4) q) ↔ (w ∈ univ ∧ w ≠ v) := by
    intro w
    simp only [mem_union, mem_insert, pm_mem_sg, mem_univ, true_and, ne_eq, Fin.ext_iff]
    have := w.isLt
    omega
  have hB : ∀ w : Fin (p + c + q + 4), w ∈ pm_sg _ 0 (p - 1) ∪
      (insert t (pm_sg _ (p + 2) (c + 1)) ∪ pm_sg _ (p + c + 5) (q - 1)) ↔
      (w ∈ univ ∧ w ≠ v ∧ ¬ (bG c p q).Adj v w) := by
    intro w
    simp only [mem_union, mem_insert, pm_mem_sg, mem_univ, true_and, ne_eq, Fin.ext_iff,
      pm_bG_adj]
    have := w.isLt
    omega
  have hm1 : ipU (bG c p q) (insert t (pm_sg _ (p + 1) (c + 2))) = Lc (c + 3) :=
    pm_tri (bG c p q) (p + 1) (c + 2) t (by omega) (by omega) (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_bG_adj]; omega)
      (fun i h1 h2 => by rw [pm_bG_adj]; omega)
  have hm2 : ipU (bG c p q) (insert t (pm_sg _ (p + 2) (c + 1))) = Lc (c + 2) :=
    pm_tri (bG c p q) (p + 2) (c + 1) t (by omega) (by omega) (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_bG_adj]; omega)
      (fun i h1 h2 => by rw [pm_bG_adj]; omega)
  rw [indepPoly_eq_ipU, pm_del _ univ _ _ v (mem_univ v) hA hB]
  rw [pm_un (bG c p q) _ _
      (fun x h1 h2 => by
        simp only [mem_union, mem_insert, pm_mem_sg, Fin.ext_iff] at h1 h2
        omega)
      (fun x hx y hy => by
        simp only [mem_union, mem_insert, pm_mem_sg, Fin.ext_iff] at hx hy
        rw [pm_bG_adj]
        omega),
    pm_un (bG c p q) _ _
      (fun x h1 h2 => by
        simp only [mem_insert, pm_mem_sg, Fin.ext_iff] at h1 h2
        omega)
      (fun x hx y hy => by
        simp only [mem_insert, pm_mem_sg, Fin.ext_iff] at hx hy
        rw [pm_bG_adj]
        omega),
    pm_un (bG c p q) (pm_sg _ 0 (p - 1)) _
      (fun x h1 h2 => by
        simp only [mem_union, mem_insert, pm_mem_sg, Fin.ext_iff] at h1 h2
        omega)
      (fun x hx y hy => by
        simp only [mem_union, mem_insert, pm_mem_sg, Fin.ext_iff] at hx hy
        rw [pm_bG_adj]
        omega),
    pm_un (bG c p q) (insert t (pm_sg _ (p + 2) (c + 1))) _
      (fun x h1 h2 => by
        simp only [mem_insert, pm_mem_sg, Fin.ext_iff] at h1 h2
        omega)
      (fun x hx y hy => by
        simp only [mem_insert, pm_mem_sg, Fin.ext_iff] at hx hy
        rw [pm_bG_adj]
        omega),
    hm1, hm2,
    pm_seg (bG c p q) 0 p (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_bG_adj]; omega) p le_rfl,
    pm_seg (bG c p q) (p + c + 4) q (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_bG_adj]; omega) q le_rfl,
    pm_seg (bG c p q) 0 (p - 1) (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_bG_adj]; omega) (p - 1) le_rfl,
    pm_seg (bG c p q) (p + c + 5) (q - 1) (by omega)
      (fun i j h1 h2 h3 h4 => by rw [pm_bG_adj]; omega) (q - 1) le_rfl]
  ring

end PolyModels
end OMA.P1810

namespace OMA.P1810

open Finset Classical Polynomial OMA.S_arxiv_1810_05317_c2

noncomputable section AlgLc

/-- Evaluation of the Lucas polynomials at x = -z/(1+z)^2. -/
lemma al_evalL {K : Type*} [Field K] (z : K) (hz : 1 + z ≠ 0) (m : ℕ) :
    (1 + z) ^ m * aeval (-z / (1 + z) ^ 2) (Lc m) = 1 + z ^ m := by
  have hx : (1 + z) ^ 2 * (-z / (1 + z) ^ 2) = -z := by field_simp
  suffices H : ∀ m, (1 + z) ^ m * aeval (-z / (1 + z) ^ 2) (Lc m) = 1 + z ^ m ∧
      (1 + z) ^ (m + 1) * aeval (-z / (1 + z) ^ 2) (Lc (m + 1)) = 1 + z ^ (m + 1) from (H m).1
  intro m
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [Lc, pow_zero, one_mul, pow_zero, aeval_C]
      simp; norm_num
    · simp [Lc]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show k + 1 + 1 = k + 2 by ring, Lc_succ_succ, map_add, map_mul, aeval_X]
    linear_combination (1 + z) * ih.2 +
      ((1 + z) ^ k * aeval (-z / (1 + z) ^ 2) (Lc k)) * hx - z * ih.1

/-- Evaluation of the path polynomials at x = -z/(1+z)^2. -/
lemma al_evalP {K : Type*} [Field K] (z : K) (hz : 1 + z ≠ 0) (m : ℕ) :
    (1 - z) * (1 + z) ^ (m + 1) * aeval (-z / (1 + z) ^ 2) (Pp m) = 1 - z ^ (m + 2) := by
  have hx : (1 + z) ^ 2 * (-z / (1 + z) ^ 2) = -z := by field_simp
  suffices H : ∀ m, (1 - z) * (1 + z) ^ (m + 1) * aeval (-z / (1 + z) ^ 2) (Pp m)
      = 1 - z ^ (m + 2) ∧ (1 - z) * (1 + z) ^ (m + 2) * aeval (-z / (1 + z) ^ 2) (Pp (m + 1))
      = 1 - z ^ (m + 3) from (H m).1
  intro m
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [Pp]; ring
    · simp only [Pp, map_add, map_one, aeval_X]
      linear_combination (1 - z) * hx
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show k + 1 + 1 = k + 2 by ring, Pp_succ_succ, map_add, map_mul, aeval_X]
    linear_combination (1 + z) * ih.2 +
      ((1 - z) * (1 + z) ^ (k + 1) * aeval (-z / (1 + z) ^ 2) (Pp k)) * hx - z * ih.1

lemma al_degL (m : ℕ) : (Lc m).natDegree ≤ m := by
  suffices H : ∀ m, (Lc m).natDegree ≤ m ∧ (Lc (m + 1)).natDegree ≤ m + 1 from (H m).1
  intro m
  induction m with
  | zero => exact ⟨by simp [Lc], by simp [Lc]⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [show k + 1 + 1 = k + 2 by ring, Lc_succ_succ]
    refine natDegree_add_le_of_degree_le (ih.2.trans (by omega)) ?_
    refine natDegree_mul_le.trans ?_
    have := ih.1
    have : (X : ℕ[X]).natDegree ≤ 1 := natDegree_X_le
    omega

lemma al_L0 (m : ℕ) : (Lc (m + 1)).coeff 0 = 1 := by
  induction m with
  | zero => simp [Lc]
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 by ring, Lc_succ_succ, coeff_add, coeff_X_mul_zero, ih]
    rfl

/-- The transform used to compare factors of Lc n with factors of 1 + Z^n. -/
def alH (D : ℕ) (p : ℕ[X]) : ℚ[X] :=
  ∑ k ∈ range (D + 1), C (p.coeff k : ℚ) * (-X) ^ k * (1 + X) ^ (2 * (D - k))

lemma al_evalH (D : ℕ) (p : ℕ[X]) (hp : p.natDegree ≤ D) (z : ℚ) (hz : 1 + z ≠ 0) :
    (alH D p).eval z = (1 + z) ^ (2 * D) * aeval (-z / (1 + z) ^ 2) p := by
  rw [aeval_eq_sum_range' (n := D + 1) (by omega), alH, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk : k ≤ D := by simp at hk; omega
  obtain ⟨j, rfl⟩ : ∃ j, D = k + j := ⟨D - k, by omega⟩
  rw [show k + j - k = j by omega, nsmul_eq_mul]
  simp only [eval_mul, eval_C, eval_pow, eval_neg, eval_X, eval_add, eval_one]
  have h2 : (1 + z) ^ (2 * k) ≠ 0 := pow_ne_zero _ hz
  rw [div_pow, ← pow_mul, show 2 * (k + j) = 2 * k + 2 * j by ring, pow_add]
  field_simp

lemma al_infinite : Set.Infinite {z : ℚ | 1 + z ≠ 0} := by
  refine Set.Infinite.mono ?_ (Set.finite_singleton (-1 : ℚ)).infinite_compl
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
  simp only [Set.mem_ofPred_eq]
  intro h
  exact hz (by linarith)

lemma al_Hmul (D1 D2 : ℕ) (p q : ℕ[X]) (hp : p.natDegree ≤ D1) (hq : q.natDegree ≤ D2) :
    alH (D1 + D2) (p * q) = alH D1 p * alH D2 q := by
  refine eq_of_infinite_eval_eq _ _ (al_infinite.mono fun z hz => ?_)
  simp only [Set.mem_ofPred_eq] at hz ⊢
  rw [eval_mul, al_evalH _ _ (natDegree_mul_le.trans (add_le_add hp hq)) z hz,
    al_evalH _ _ hp z hz, al_evalH _ _ hq z hz, map_mul]
  ring

lemma al_HL (n D : ℕ) (hD : n ≤ 4 * D) (hdeg : (Lc n).natDegree ≤ 2 * D) :
    alH (2 * D) (Lc n) = (1 + X) ^ (4 * D - n) * (1 + X ^ n) := by
  refine eq_of_infinite_eval_eq _ _ (al_infinite.mono fun z hz => ?_)
  simp only [Set.mem_ofPred_eq] at hz ⊢
  rw [al_evalH _ _ hdeg z hz]
  simp only [eval_mul, eval_pow, eval_add, eval_one, eval_X]
  rw [← al_evalL z hz n]
  rw [show 2 * (2 * D) = (4 * D - n) + n by omega, pow_add]
  ring

lemma al_tcoeff (a : ℚ) (k m j : ℕ) :
    (C a * (-X) ^ k * (1 + X) ^ m : ℚ[X]).coeff j =
      if k ≤ j then a * (-1) ^ k * (m.choose (j - k) : ℚ) else 0 := by
  have e : (C a * (-X) ^ k * (1 + X) ^ m : ℚ[X]) = C (a * (-1) ^ k) * (X ^ k * (1 + X) ^ m) := by
    simp only [map_mul, map_pow, map_neg, map_one]; ring
  rw [e, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp [coeff_one_add_X_pow]

/-- An additive functional on polynomials with constant term 1. -/
def alN (P : ℚ[X]) : ℚ := 2 * P.coeff 2 + P.coeff 1 - P.coeff 1 ^ 2

lemma al_NH (E : ℕ) (p : ℕ[X]) (hp0 : p.coeff 0 = 1) :
    (alH (E + 2) p).coeff 0 = 1 ∧
      alN (alH (E + 2) p) = 2 * p.coeff 2 + 3 * p.coeff 1 - (p.coeff 1 : ℚ) ^ 2 := by
  have hc : ∀ j, j ≤ 2 → (alH (E + 2) p).coeff j = ∑ k ∈ range 3,
      if k ≤ j then (p.coeff k : ℚ) * (-1) ^ k * ((2 * (E + 2 - k)).choose (j - k) : ℚ)
      else 0 := by
    intro j hj
    rw [alH, finsetSum_coeff, show E + 2 + 1 = 3 + E by ring, sum_range_add]
    simp only [al_tcoeff]
    rw [sum_eq_zero (s := range E) fun k _ => if_neg (by omega), add_zero]
  have c0 := hc 0 (by norm_num)
  have c1 := hc 1 (by norm_num)
  have c2 := hc 2 (by norm_num)
  simp only [sum_range_succ, sum_range_zero] at c0 c1 c2
  norm_num at c0 c1 c2
  refine ⟨by rw [c0, hp0]; simp, ?_⟩
  rw [alN, c1, c2, hp0]
  rw [Nat.cast_choose_two]
  push_cast
  ring

lemma al_Nmul (P Q : ℚ[X]) (hP : P.coeff 0 = 1) (hQ : Q.coeff 0 = 1) :
    (P * Q).coeff 0 = 1 ∧ alN (P * Q) = alN P + alN Q := by
  refine ⟨by rw [mul_coeff_zero, hP, hQ, one_mul], ?_⟩
  simp only [alN, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_zero]
  simp only [hP, hQ]
  norm_num
  ring

lemma al_Nprod {ι : Type*} (s : Finset ι) (f : ι → ℚ[X]) (hf : ∀ i ∈ s, (f i).coeff 0 = 1) :
    (∏ i ∈ s, f i).coeff 0 = 1 ∧ alN (∏ i ∈ s, f i) = ∑ i ∈ s, alN (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [alN, coeff_one]
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have h1 := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have h2 := al_Nmul _ _ (hf a (mem_insert_self a s)) h1.1
    exact ⟨h2.1, by rw [h2.2, h1.2]⟩

lemma al_cyc (e : ℕ) (he : Odd e) :
    ∏ f ∈ Nat.divisors e, cyclotomic (f * 2) ℚ = X ^ e + 1 := by
  have hpos : 0 < e := he.pos
  have h2 : ∀ f ∈ Nat.divisors e, ¬ 2 ∣ f := fun f hf h =>
    (Nat.not_even_iff_odd.2 (Odd.of_dvd_nat he (Nat.dvd_of_mem_divisors hf)))
      (even_iff_two_dvd.2 h)
  have hex : expand ℚ 2 (X ^ e - 1) =
      ∏ f ∈ Nat.divisors e, (cyclotomic (f * 2) ℚ * cyclotomic f ℚ) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hpos, map_prod]
    exact prod_congr rfl fun f hf => cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two (h2 f hf) ℚ
  rw [prod_mul_distrib, prod_cyclotomic_eq_X_pow_sub_one hpos] at hex
  simp only [map_sub, map_pow, expand_X, map_one] at hex
  have hne : (X ^ e - 1 : ℚ[X]) ≠ 0 := fun h0 => by
    have := congrArg (eval 0) h0
    simp [hpos.ne'] at this
  refine mul_right_cancel₀ hne ?_
  linear_combination -hex

lemma al_NX (e : ℕ) (he : Odd e) : alN (X ^ e + 1) = 0 := by
  rcases he with ⟨k, rfl⟩
  rcases k with _ | k
  · simp [alN, coeff_X, coeff_one]
  · have h1 : (X ^ (2 * (k + 1) + 1) + 1 : ℚ[X]).coeff 1 = 0 := by
      rw [coeff_add, coeff_X_pow, coeff_one]; simp
    have h2 : (X ^ (2 * (k + 1) + 1) + 1 : ℚ[X]).coeff 2 = 0 := by
      rw [coeff_add, coeff_X_pow, coeff_one]; simp
    simp [alN, h1, h2]

lemma al_Ncyc (e : ℕ) (he : Odd e) : alN (cyclotomic (e * 2) ℚ) = 0 := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  have hpos := he.pos
  have hall : ∀ f ∈ Nat.divisors e, (cyclotomic (f * 2) ℚ).coeff 0 = 1 := fun f hf =>
    cyclotomic_coeff_zero ℚ (by have := Nat.pos_of_mem_divisors hf; omega)
  have h := (al_Nprod _ _ hall).2
  rw [al_cyc e he, ← Nat.insert_self_properDivisors hpos.ne',
    sum_insert Nat.self_notMem_properDivisors] at h
  rw [sum_eq_zero fun f hf => ih f (Nat.mem_properDivisors.1 hf).2
    (Odd.of_dvd_nat he (Nat.mem_properDivisors.1 hf).1), al_NX e he] at h
  linarith

lemma al_divN (n a : ℕ) (hn : Odd n) (d : ℕ) : ∀ P : ℚ[X], P.natDegree = d →
    P ∣ (X ^ n + 1) ^ a → P.coeff 0 = 1 → alN P = 0 := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro P h hP h0
  have hP0 : P ≠ 0 := fun h' => by simp [h'] at h0
  by_cases hu : IsUnit P
  · have : P = 1 := by
      rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu), h0, map_one]
    subst this
    simp [alN, coeff_one]
  · obtain ⟨π, hπ, hπP⟩ := WfDvdMonoid.exists_irreducible_factor hu hP0
    have hπn : π ∣ X ^ n + 1 := hπ.prime.dvd_of_dvd_pow (hπP.trans hP)
    rw [← al_cyc n hn] at hπn
    obtain ⟨f, hf, hπf⟩ := (Prime.dvd_finsetProd_iff hπ.prime _).1 hπn
    have hfpos : 0 < f := Nat.pos_of_mem_divisors hf
    have hirr := cyclotomic.irreducible_rat (n := f * 2) (by omega)
    have hdvd : cyclotomic (f * 2) ℚ ∣ P :=
      (hπ.associated_of_dvd hirr hπf).symm.dvd.trans hπP
    obtain ⟨P', rfl⟩ := hdvd
    have hc0 : (cyclotomic (f * 2) ℚ).coeff 0 = 1 := cyclotomic_coeff_zero ℚ (by omega)
    have hP'0 : P'.coeff 0 = 1 := by rw [mul_coeff_zero, hc0, one_mul] at h0; exact h0
    have hP'ne : P' ≠ 0 := fun h' => by simp [h'] at hP'0
    have hdeg : (cyclotomic (f * 2) ℚ * P').natDegree =
        (cyclotomic (f * 2) ℚ).natDegree + P'.natDegree :=
      natDegree_mul (cyclotomic_ne_zero _ _) hP'ne
    have hcd : 0 < (cyclotomic (f * 2) ℚ).natDegree := by
      rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 (by omega)
    have hlt : P'.natDegree < d := by omega
    have e1 := ih _ hlt P' rfl (dvd_trans (dvd_mul_left _ _) hP) hP'0
    rw [(al_Nmul _ _ hc0 hP'0).2, e1,
      al_Ncyc f (Odd.of_dvd_nat hn (Nat.dvd_of_mem_divisors hf))]
    ring

lemma al_Lne {n : ℕ} (hn : 1 ≤ n) : Lc n ≠ 0 := by
  intro h'
  have := al_L0 (n - 1)
  rw [show n - 1 + 1 = n by omega, h'] at this
  simp at this

lemma al_unicyc {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) (p q : ℕ[X]) (h : p * q = Lc n)
    (hp0 : p.coeff 0 = 1) : 2 * p.coeff 2 + 3 * p.coeff 1 = p.coeff 1 ^ 2 := by
  have hL0 := al_Lne (n := n) (by omega)
  have hdp : p.natDegree ≤ n :=
    (natDegree_le_of_dvd ⟨q, h.symm⟩ hL0).trans (al_degL n)
  have hdq : q.natDegree ≤ n :=
    (natDegree_le_of_dvd ⟨p, by rw [← h, mul_comm]⟩ hL0).trans (al_degL n)
  have hmul := al_Hmul n n p q hdp hdq
  rw [h, show n + n = 2 * n by ring, al_HL n n (by omega) (by have := al_degL n; omega)] at hmul
  have h1 : (1 + X : ℚ[X]) ∣ X ^ n + 1 := by
    have := Odd.add_dvd_pow_add_pow (X : ℚ[X]) 1 hn
    rw [one_pow, add_comm X 1] at this
    exact this
  have hdiv : alH n p ∣ (X ^ n + 1) ^ (4 * n - n + 1) := by
    refine (Dvd.intro _ hmul.symm).trans ?_
    rw [pow_succ, add_comm (1 : ℚ[X]) (X ^ n)]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd h1 _) dvd_rfl
  obtain ⟨E, rfl⟩ : ∃ E, n = E + 2 := ⟨n - 2, by omega⟩
  obtain ⟨hc0, hN⟩ := al_NH E p hp0
  have key := al_divN (E + 2) _ hn _ _ rfl hdiv hc0
  rw [hN] at key
  have : ((2 * p.coeff 2 + 3 * p.coeff 1 : ℕ) : ℚ) = ((p.coeff 1 ^ 2 : ℕ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast this

lemma al_H3 : alH 1 (1 + 3 * X) = 1 - X + X ^ 2 := by
  have hd : (1 + 3 * X : ℕ[X]).natDegree ≤ 1 := by compute_degree
  refine eq_of_infinite_eval_eq _ _ (al_infinite.mono fun z hz => ?_)
  simp only [Set.mem_ofPred_eq] at hz ⊢
  rw [al_evalH _ _ hd z hz]
  simp only [map_add, map_one, map_mul, aeval_X, map_ofNat, eval_add, eval_sub, eval_one,
    eval_X, eval_pow]
  field_simp
  ring

lemma al_sq {n : ℕ} (hn : Odd n) (q : ℕ[X]) : (1 + 3 * X) * (1 + 3 * X) * q ≠ Lc n := by
  intro h
  have hL0 := al_Lne (n := n) hn.pos
  have hdq : q.natDegree ≤ 2 * n :=
    (natDegree_le_of_dvd ⟨(1 + 3 * X) * (1 + 3 * X), by rw [← h]; ring⟩ hL0).trans
      (by have := al_degL n; omega)
  have hd1 : (1 + 3 * X : ℕ[X]).natDegree ≤ 1 := by compute_degree
  have hm2 := al_Hmul 1 (2 * n) _ _ hd1 hdq
  have hm1 := al_Hmul 1 (1 + 2 * n) _ _ hd1
    ((natDegree_mul_le (p := (1 + 3 * X : ℕ[X])) (q := q)).trans (by omega))
  rw [hm2, ← mul_assoc (1 + 3 * X) (1 + 3 * X) q, h,
    show 1 + (1 + 2 * n) = 2 * (n + 1) by ring,
    al_HL n (n + 1) (by omega) (by have := al_degL n; omega), al_H3] at hm1
  have hT : IsCoprime (1 - X + X ^ 2 : ℚ[X]) (1 + X) := by
    refine ⟨C (1 / 3), -(C (1 / 3)) * (X - 2), ?_⟩
    have h3 : (C (1 / 3 : ℚ) : ℚ[X]) * 3 = 1 := by
      rw [show (3 : ℚ[X]) = C 3 from (map_ofNat C 3).symm, ← C_mul]; norm_num
    linear_combination h3
  have hd : (1 - X + X ^ 2 : ℚ[X]) * (1 - X + X ^ 2) ∣
      (1 + X) ^ (4 * (n + 1) - n) * (X ^ n + 1) := by
    refine Dvd.intro (alH (2 * n) q) ?_
    rw [add_comm (X ^ n) 1, hm1]
    ring
  have hsq := ((hT.mul_left hT).pow_right).dvd_of_dvd_mul_left hd
  have hsep : (X ^ n + 1 : ℚ[X]).Separable := by
    have := separable_X_pow_sub_C (-1 : ℚ) (n := n) (by exact_mod_cast hn.pos.ne') (by norm_num)
    simpa [sub_eq_add_neg] using this
  have hu := hsep.squarefree _ hsq
  rcases Polynomial.isUnit_iff.1 hu with ⟨r, -, hr⟩
  have := congrArg (fun P => P.coeff 2) hr
  simp [coeff_X_pow, coeff_X, coeff_one] at this

lemma al_odd_cycle {n : ℕ} (hn : Odd n) (m : ℕ) (hm : 3 ≤ m) (q : ℕ[X])
    (h : Lc m * q = Lc n) : Odd m := by
  by_contra hodd
  have hev : Even m := Nat.not_odd_iff_even.1 hodd
  obtain ⟨ζ, hprim⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (2 * m) :=
    ⟨_, Complex.isPrimitiveRoot_exp (2 * m) (by omega)⟩
  have hm1 : ζ ^ m = -1 := by
    have h1 : ζ ^ m * ζ ^ m = 1 := by rw [← pow_add, ← two_mul]; exact hprim.pow_eq_one
    exact (mul_self_eq_one_iff.1 h1).resolve_left
      (hprim.pow_ne_one_of_pos_of_lt (by omega) (by omega))
  have hz : 1 + ζ ≠ 0 := by
    intro h0
    have h2 : ζ ^ 2 = 1 := by rw [show ζ = -1 by linear_combination h0]; norm_num
    have := Nat.le_of_dvd (by norm_num) ((hprim.pow_eq_one_iff_dvd 2).1 h2)
    omega
  have eL := al_evalL ζ hz m
  rw [hm1, add_neg_cancel] at eL
  have hA : aeval (-ζ / (1 + ζ) ^ 2) (Lc m) = 0 :=
    (mul_eq_zero.1 eL).resolve_left (pow_ne_zero _ hz)
  have eN := al_evalL ζ hz n
  rw [← h, map_mul, hA, zero_mul, mul_zero] at eN
  have hn1 : ζ ^ (2 * n) = 1 := by
    rw [pow_mul', show ζ ^ n = -1 by linear_combination -eN]; norm_num
  have hmn : m ∣ n := Nat.dvd_of_mul_dvd_mul_left two_pos ((hprim.pow_eq_one_iff_dvd _).1 hn1)
  exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 ((even_iff_two_dvd.1 hev).trans hmn))

end AlgLc

end OMA.P1810

namespace OMA.P1810
open Finset Classical Polynomial OMA.S_arxiv_1810_05317_c2

noncomputable section CountMod

variable {V : Type} [Fintype V]

/-! ### Coefficients of `indepPoly` as sums over `k`-subsets -/

lemma ct_coeff_sum (G : SimpleGraph V) (k : ℕ) :
    (indepPoly G).coeff k =
      ∑ S ∈ (univ : Finset V).powersetCard k, if IndepIn G S then 1 else 0 := by
  rw [indepPoly_eq_ipU, ipU_coeff, ← card_filter]
  congr 1
  ext S
  simp only [mem_filter, mem_powerset, mem_powersetCard, subset_univ, true_and]
  tauto

lemma ct_ext_sum (S : Finset V) (f : V → ℕ) :
    ∑ v ∈ S, f v = ∑ v, if v ∈ S then f v else 0 := by
  simp

/-- The number of `(k+2)`-subsets containing two given distinct vertices. -/
lemma ct_pair_count (u w : V) (h : u ≠ w) (k : ℕ) :
    #(((univ : Finset V).powersetCard (k + 2)).filter (fun S => u ∈ S ∧ w ∈ S)) =
      (Fintype.card V - 2).choose k := by
  have hsub : ({u, w} : Finset V) ⊆ univ := subset_univ _
  have hc : #((univ : Finset V) \ {u, w}) = Fintype.card V - 2 := by
    rw [card_sdiff_of_subset hsub, card_univ, card_pair h]
  rw [← hc, ← card_powersetCard]
  refine card_nbij' (fun S => S \ {u, w}) (fun T => T ∪ {u, w}) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS ⊢
    obtain ⟨⟨-, hS3⟩, hu, hw⟩ := hS
    have huw : ({u, w} : Finset V) ⊆ S := insert_subset_iff.2 ⟨hu, singleton_subset_iff.2 hw⟩
    refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
    rw [card_sdiff_of_subset huw, hS3, card_pair h]
    omega
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard] at hT ⊢
    have hd : Disjoint T {u, w} := disjoint_of_subset_left hT.1 sdiff_disjoint
    refine ⟨⟨subset_univ _, ?_⟩, by simp, by simp⟩
    rw [card_union_of_disjoint hd, hT.2, card_pair h]
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS
    exact sdiff_union_of_subset (insert_subset_iff.2 ⟨hS.2.1, singleton_subset_iff.2 hS.2.2⟩)
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    exact union_sdiff_cancel_right (disjoint_of_subset_left hT.1 sdiff_disjoint)

/-- The number of `3`-subsets in which `v` is adjacent to the two other vertices. -/
lemma ct_centre_count (G : SimpleGraph V) (v : V) :
    #(((univ : Finset V).powersetCard 3).filter
        (fun S => v ∈ S ∧ ∀ w ∈ S, w ≠ v → G.Adj v w)) = (G.degree v).choose 2 := by
  rw [← G.card_neighborFinset_eq_degree, ← card_powersetCard]
  have hnv : v ∉ G.neighborFinset v := fun hv => G.irrefl ((G.mem_neighborFinset _ _).1 hv)
  refine card_nbij' (fun S => S.erase v) (fun T => insert v T) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS ⊢
    obtain ⟨⟨-, h3⟩, hv, ha⟩ := hS
    refine ⟨fun w hw => ?_, by rw [card_erase_of_mem hv, h3]⟩
    rw [mem_erase] at hw
    exact (G.mem_neighborFinset _ _).2 (ha w hw.2 hw.1)
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard] at hT ⊢
    have hvT : v ∉ T := fun hv => hnv (hT.1 hv)
    refine ⟨⟨subset_univ _, by rw [card_insert_of_notMem hvT, hT.2]⟩, mem_insert_self _ _,
      fun w hw hne => ?_⟩
    rw [mem_insert] at hw
    rcases hw with hw | hw
    · exact absurd hw hne
    · exact (G.mem_neighborFinset _ _).1 (hT.1 hw)
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS
    exact insert_erase hS.2.1
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    exact erase_insert (fun hv => hnv (hT.1 hv))

/-- Summing the ordered adjacent pairs inside all `(k+2)`-subsets. -/
lemma ct_adj_total (G : SimpleGraph V) (k : ℕ) :
    ∑ S ∈ (univ : Finset V).powersetCard (k + 2),
        ∑ u ∈ S, ∑ w ∈ S, (if G.Adj u w then 1 else 0) =
      2 * #G.edgeFinset * (Fintype.card V - 2).choose k := by
  have h1 : ∀ S : Finset V, ∑ u ∈ S, ∑ w ∈ S, (if G.Adj u w then 1 else 0) =
      ∑ u, ∑ w, (if u ∈ S ∧ w ∈ S ∧ G.Adj u w then 1 else 0) := by
    intro S
    rw [ct_ext_sum]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ S
    · simp only [hu, if_true, true_and]
      rw [ct_ext_sum]
      refine sum_congr rfl fun w _ => ?_
      by_cases hw : w ∈ S <;> simp [hw]
    · simp [hu]
  have h2 : ∀ u w : V, ∑ S ∈ (univ : Finset V).powersetCard (k + 2),
      (if u ∈ S ∧ w ∈ S ∧ G.Adj u w then 1 else 0) =
        if G.Adj u w then (Fintype.card V - 2).choose k else 0 := by
    intro u w
    by_cases hA : G.Adj u w
    · simp only [hA, and_true, if_true]
      rw [← ct_pair_count u w (G.ne_of_adj hA) k, card_filter]
    · simp [hA]
  simp_rw [h1]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun u _ => sum_comm) ?_
  simp_rw [h2]
  have h3 : ∀ u : V, ∑ w, (if G.Adj u w then (Fintype.card V - 2).choose k else 0) =
      G.degree u * (Fintype.card V - 2).choose k := by
    intro u
    rw [← sum_filter, sum_const, smul_eq_mul, ← G.card_neighborFinset_eq_degree,
      G.neighborFinset_eq_filter]
  simp_rw [h3]
  rw [← sum_mul, G.sum_degrees_eq_twice_card_edges]

/-- Summing the centres over all `3`-subsets. -/
lemma ct_cen_total (G : SimpleGraph V) :
    ∑ S ∈ (univ : Finset V).powersetCard 3,
        ∑ v ∈ S, (if ∀ w ∈ S, w ≠ v → G.Adj v w then 1 else 0) =
      ∑ v, (G.degree v).choose 2 := by
  have h1 : ∀ S : Finset V, ∑ v ∈ S, (if ∀ w ∈ S, w ≠ v → G.Adj v w then 1 else 0) =
      ∑ v, (if v ∈ S ∧ ∀ w ∈ S, w ≠ v → G.Adj v w then 1 else 0) := by
    intro S
    rw [ct_ext_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ S <;> simp [hv]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← ct_centre_count G v, card_filter]

/-! ### Local identities on small subsets -/

lemma ct_local1 (G : SimpleGraph V) (S : Finset V) (hS : #S = 1) :
    (if IndepIn G S then 1 else 0) = 1 := by
  obtain ⟨a, rfl⟩ := card_eq_one.1 hS
  have : IndepIn G {a} := by
    intro u hu w hw
    rw [mem_singleton] at hu hw
    subst hu; subst hw
    exact G.irrefl
  simp [this]

lemma ct_local2 (G : SimpleGraph V) (S : Finset V) (hS : #S = 2) :
    2 * (if IndepIn G S then 1 else 0) +
      ∑ u ∈ S, ∑ w ∈ S, (if G.Adj u w then 1 else 0) = 2 := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hS
  have hI : IndepIn G {a, b} ↔ ¬ G.Adj a b := by
    constructor
    · intro h; exact h a (by simp) b (by simp)
    · intro h u hu w hw
      simp only [mem_insert, mem_singleton] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact G.irrefl
      · exact h
      · exact fun h' => h h'.symm
      · exact G.irrefl
  rw [sum_pair hab, sum_pair hab, sum_pair hab]
  by_cases hA : G.Adj a b
  · simp [hI, hA, hA.symm]
  · have hA' : ¬ G.Adj b a := fun h => hA h.symm
    simp [hI, hA, hA']

lemma ct_local3 (G : SimpleGraph V) (S : Finset V) (hS : #S = 3) :
    2 * (if IndepIn G S then 1 else 0) +
      ∑ u ∈ S, ∑ w ∈ S, (if G.Adj u w then 1 else 0) +
      2 * (if G.IsNClique 3 S then 1 else 0) =
      2 + 2 * ∑ v ∈ S, (if ∀ w ∈ S, w ≠ v → G.Adj v w then 1 else 0) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hS
  have hI : IndepIn G {a, b, c} ↔ ¬ G.Adj a b ∧ ¬ G.Adj a c ∧ ¬ G.Adj b c := by
    constructor
    · intro h; exact ⟨h a (by simp) b (by simp), h a (by simp) c (by simp),
        h b (by simp) c (by simp)⟩
    · rintro ⟨h1, h2, h3⟩ u hu w hw
      simp only [mem_insert, mem_singleton] at hu hw
      rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
      · exact G.irrefl
      · exact h1
      · exact h2
      · exact fun h' => h1 h'.symm
      · exact G.irrefl
      · exact h3
      · exact fun h' => h2 h'.symm
      · exact fun h' => h3 h'.symm
      · exact G.irrefl
  have hab' : b ≠ a := fun h => hab h.symm
  have hac' : c ≠ a := fun h => hac h.symm
  have hbc' : c ≠ b := fun h => hbc h.symm
  have ha : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset V) := by simp [hbc]
  simp only [sum_insert ha, sum_insert hb, sum_singleton, SimpleGraph.is3Clique_triple_iff]
  by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c <;>
    simp [hI, h1, h2, h3,
      G.adj_comm b a, G.adj_comm c a, G.adj_comm c b, hab, hac, hbc, hab', hac', hbc']

/-! ### The coefficient identities -/

lemma ct_c1 (G : SimpleGraph V) : (indepPoly G).coeff 1 = Fintype.card V := by
  rw [ct_coeff_sum]
  rw [sum_congr rfl fun S hS => ct_local1 G S (mem_powersetCard.1 hS).2]
  simp

lemma ct_c2 (G : SimpleGraph V) :
    (indepPoly G).coeff 2 + #G.edgeFinset = (Fintype.card V).choose 2 := by
  have h := sum_congr (rfl : (univ : Finset V).powersetCard 2 = _)
    fun S hS => ct_local2 G S (mem_powersetCard.1 hS).2
  rw [sum_add_distrib, ← mul_sum, ← ct_coeff_sum, ct_adj_total G 0] at h
  simp only [sum_const, card_powersetCard, card_univ, smul_eq_mul, Nat.choose_zero_right,
    mul_one] at h
  omega

lemma ct_c3 (G : SimpleGraph V) :
    (indepPoly G).coeff 3 + #G.edgeFinset * (Fintype.card V - 2) + #(G.cliqueFinset 3) =
      (Fintype.card V).choose 3 + ∑ v, (G.degree v).choose 2 := by
  have h := sum_congr (rfl : (univ : Finset V).powersetCard 3 = _)
    fun S hS => ct_local3 G S (mem_powersetCard.1 hS).2
  have hT : ∑ S ∈ (univ : Finset V).powersetCard 3, (if G.IsNClique 3 S then 1 else 0) =
      #(G.cliqueFinset 3) := by
    rw [← card_filter]
    congr 1
    ext S
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and,
      SimpleGraph.mem_cliqueFinset_iff]
    exact ⟨fun h => h.2, fun h => ⟨h.card_eq, h⟩⟩
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← ct_coeff_sum, hT, ct_cen_total, ct_adj_total G 1] at h
  simp only [sum_const, card_powersetCard, card_univ, smul_eq_mul, Nat.choose_one_right] at h
  rw [mul_assoc 2] at h
  generalize (indepPoly G).coeff 3 = x at h ⊢
  generalize #G.edgeFinset * (Fintype.card V - 2) = y at h ⊢
  generalize #(G.cliqueFinset 3) = t at h ⊢
  generalize (Fintype.card V).choose 3 = z at h ⊢
  generalize ∑ v, (G.degree v).choose 2 = d at h ⊢
  omega

/-! ### Coefficients of the Lucas polynomials -/

lemma ct_Lc_coeff_zero (m : ℕ) : (Lc (m + 2)).coeff 0 = (Lc (m + 1)).coeff 0 := by
  rw [Lc_succ_succ, coeff_add, coeff_X_mul_zero, add_zero]

lemma ct_Lc_coeff_succ (m k : ℕ) :
    (Lc (m + 2)).coeff (k + 1) = (Lc (m + 1)).coeff (k + 1) + (Lc m).coeff k := by
  rw [Lc_succ_succ, coeff_add, coeff_X_mul]

lemma ct_L0_aux (m : ℕ) : (Lc (m + 1)).coeff 0 = 1 := by
  induction m with
  | zero => simp [Lc, coeff_one, coeff_C, coeff_X]
  | succ m ih => rw [ct_Lc_coeff_zero, ih]

lemma ct_L1_aux (m : ℕ) : (Lc (m + 2)).coeff 1 = m + 2 := by
  induction m with
  | zero =>
    rw [ct_Lc_coeff_succ]
    simp [Lc, coeff_one, coeff_C, coeff_X]
  | succ m ih =>
    rw [ct_Lc_coeff_succ, ih, ct_L0_aux]

lemma ct_L2_aux (m : ℕ) : 2 * (Lc (m + 3)).coeff 2 + 3 * (m + 3) = (m + 3) ^ 2 := by
  induction m with
  | zero =>
    rw [ct_Lc_coeff_succ, ct_Lc_coeff_succ]
    simp [Lc, coeff_one, coeff_C, coeff_X]
  | succ m ih =>
    rw [ct_Lc_coeff_succ, ct_L1_aux]
    rw [show m + 1 + 2 = m + 3 by ring]
    nlinarith [ih]

lemma ct_L3_aux (m : ℕ) :
    6 * (Lc (m + 4)).coeff 3 + 9 * (m + 4) ^ 2 = (m + 4) ^ 3 + 20 * (m + 4) := by
  induction m with
  | zero =>
    rw [ct_Lc_coeff_succ, ct_Lc_coeff_succ, ct_Lc_coeff_succ]
    simp [Lc, coeff_one, coeff_C, coeff_X]
  | succ m ih =>
    have e : (Lc (m + 1 + 4)).coeff 3 = (Lc (m + 4)).coeff 3 + (Lc (m + 3)).coeff 2 :=
      ct_Lc_coeff_succ (m + 3) 2
    have h2 := ct_L2_aux m
    rw [e]
    nlinarith [ih, h2]

lemma ct_L0 (n : ℕ) (hn : 1 ≤ n) : (Lc n).coeff 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ct_L0_aux m

lemma ct_L1 (n : ℕ) (hn : 2 ≤ n) : (Lc n).coeff 1 = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ct_L1_aux m

lemma ct_L2 (n : ℕ) (hn : 3 ≤ n) : 2 * (Lc n).coeff 2 + 3 * n = n ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ct_L2_aux m

lemma ct_L3 (n : ℕ) (hn : 4 ≤ n) : 6 * (Lc n).coeff 3 + 9 * n ^ 2 = n ^ 3 + 20 * n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ct_L3_aux m

lemma ct_L3_sub (n : ℕ) (hn : 4 ≤ n) : 6 * (Lc n).coeff 3 = n * (n - 4) * (n - 5) := by
  have h := ct_L3 n hn
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · have : n = 4 := by omega
    subst this
    norm_num at h ⊢
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h5
    rw [show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
    nlinarith [h]

end CountMod
end OMA.P1810

namespace OMA.P1810
open Finset Classical Polynomial OMA.S_arxiv_1810_05317_c2

noncomputable section Struct

lemma st_card_compl {V : Type} [Fintype V] (v : V) :
    Fintype.card ↥({v}ᶜ : Set V) + 1 = Fintype.card V := by
  rw [Fintype.card_compl_set]
  have h1 : Fintype.card ↥({v} : Set V) = 1 := by simp
  have h2 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

lemma st_two_le {V : Type} [Fintype V] (G : SimpleGraph V) {x y z : V} (hy : G.Adj x y)
    (hz : G.Adj x z) (hyz : y ≠ z) : 2 ≤ G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : ({y, z} : Finset V) ⊆ G.neighborFinset x := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;> simpa
  calc 2 = #({y, z} : Finset V) := (card_pair hyz).symm
    _ ≤ _ := card_le_card this

lemma st_three_le {V : Type} [Fintype V] (G : SimpleGraph V) {x y z t : V} (hy : G.Adj x y)
    (hz : G.Adj x z) (ht : G.Adj x t) (hyz : y ≠ z) (hyt : y ≠ t) (hzt : z ≠ t) :
    3 ≤ G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : ({y, z, t} : Finset V) ⊆ G.neighborFinset x := by
    intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> simpa
  calc 3 = #({y, z, t} : Finset V) := (card_eq_three.mpr ⟨y, z, t, hyz, hyt, hzt, rfl⟩).symm
    _ ≤ _ := card_le_card this

lemma st_le_one {V : Type} [Fintype V] (G : SimpleGraph V) {x z : V}
    (h : ∀ y, G.Adj x y → y = z) : G.degree x ≤ 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  calc _ ≤ #({z} : Finset V) := card_le_card (fun y hy => by
          rw [SimpleGraph.mem_neighborFinset] at hy
          simp [h y hy])
    _ = 1 := card_singleton z

lemma st_deg_induce {V : Type} [Fintype V] (H : SimpleGraph V) (v x : V)
    (hx : x ∈ ({v}ᶜ : Set V)) :
    (H.induce ({v}ᶜ : Set V)).degree ⟨x, hx⟩ + (if H.Adj x v then 1 else 0) = H.degree x := by
  have hm := H.map_neighborFinset_induce (s := ({v}ᶜ : Set V)) ⟨x, hx⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← card_map (Function.Embedding.subtype _)]
  rw [hm, Set.toFinset_compl, Set.toFinset_singleton, ← Finset.sdiff_eq_inter_compl,
    Finset.sdiff_singleton_eq_erase]
  split_ifs with h
  · have h1 : v ∈ H.neighborFinset x := by simpa using h
    rw [card_erase_of_mem h1]
    have := card_pos.mpr ⟨v, h1⟩
    omega
  · rw [erase_eq_of_notMem (by simpa using h)]
    rfl

lemma st_ext {V V' : Type} [Fintype V] [Fintype V'] {n : ℕ} (H : SimpleGraph V)
    (G : SimpleGraph V') (M : SimpleGraph (Fin n)) (v u : V) (hvu : ∀ x, H.Adj v x ↔ x = u)
    (huv : u ∈ ({v}ᶜ : Set V)) (φ : H.induce ({v}ᶜ : Set V) ≃g M) (w : V') (e : Fin n → V')
    (he : Function.Injective e) (hew : ∀ i, e i ≠ w) (hcard : Fintype.card V' = n + 1)
    (hGe : ∀ i j, G.Adj (e i) (e j) ↔ M.Adj i j) (hw : ∀ y, G.Adj w y ↔ y = e (φ ⟨u, huv⟩)) :
    ∃ ψ : H ≃g G, ψ v = w := by
  let ψ : V → V' := fun x => if h : x = v then w else e (φ ⟨x, h⟩)
  have hinj : Function.Injective ψ := by
    intro x y hxy
    simp only [ψ] at hxy
    split_ifs at hxy with hx hy hy
    · rw [hx, hy]
    · exact absurd hxy.symm (hew _)
    · exact absurd hxy (hew _)
    · exact congrArg Subtype.val (φ.injective (he hxy))
  have hc1 := st_card_compl v
  have hc2 : Fintype.card ↥({v}ᶜ : Set V) = n := by
    rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
  have hbij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hinj, by omega⟩
  refine ⟨⟨Equiv.ofBijective ψ hbij, ?_⟩, ?_⟩
  · intro x y
    simp only [Equiv.ofBijective_apply, ψ]
    split_ifs with hx hy hy
    · rw [hx, hy]
      exact ⟨fun h => (G.irrefl h).elim, fun h => (H.irrefl h).elim⟩
    · rw [hw, hx, hvu]
      constructor
      · intro h
        exact congrArg Subtype.val (φ.injective (he h))
      · intro h
        subst h
        rfl
    · rw [G.adj_comm, hw, hy, H.adj_comm, hvu]
      constructor
      · intro h
        exact congrArg Subtype.val (φ.injective (he h))
      · intro h
        subst h
        rfl
    · rw [hGe, φ.map_rel_iff]
      rfl
  · simp [ψ]

lemma st_ext_fin {V : Type} [Fintype V] {n N : ℕ} (H : SimpleGraph V) (G : SimpleGraph (Fin N))
    (M : SimpleGraph (Fin n)) (v u : V) (hvu : ∀ x, H.Adj v x ↔ x = u)
    (huv : u ∈ ({v}ᶜ : Set V)) (φ : H.induce ({v}ᶜ : Set V) ≃g M) (w : ℕ) (f : ℕ → ℕ)
    (hN : N = n + 1) (hwN : w < N) (hf : ∀ i < n, f i < N)
    (hfi : ∀ i < n, ∀ j < n, f i = f j → i = j) (hfw : ∀ i < n, f i ≠ w)
    (hGe : ∀ i j : Fin n, G.Adj ⟨f i, hf i i.2⟩ ⟨f j, hf j j.2⟩ ↔ M.Adj i j)
    (hw : ∀ y : Fin N, G.Adj ⟨w, hwN⟩ y ↔ y.val = f (φ ⟨u, huv⟩).val) : Nonempty (H ≃g G) := by
  obtain ⟨ψ, -⟩ := st_ext H G M v u hvu huv φ ⟨w, hwN⟩ (fun i => ⟨f i, hf i i.2⟩)
    (fun i j h => Fin.ext (hfi i i.2 j j.2 (congrArg Fin.val h)))
    (fun i h => hfw i i.2 (congrArg Fin.val h)) (by simp [hN]) hGe
    (fun y => by rw [hw, Fin.ext_iff])
  exact ⟨ψ⟩

lemma st_path (n : ℕ) : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = n + 1 →
    G.Connected → (∀ x, G.degree x ≤ 2) → ∀ s, G.degree s ≤ 1 →
    ∃ φ : G ≃g SimpleGraph.pathGraph (n + 1), φ s = 0 := by
  induction n with
  | zero =>
    intro V _ G hV _ _ s _
    have hsub : ∀ x y : V, x = y := fun x y => Fintype.card_le_one_iff.mp (by omega) x y
    refine ⟨⟨Fintype.equivFinOfCardEq hV, ?_⟩, Fin.fin_one_eq_zero _⟩
    intro x y
    rw [hsub x y]
    exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
  | succ n ih =>
    intro V _ G hV hc hd s hs
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hs1 : G.degree s = 1 := le_antisymm hs (hc.preconnected.degree_pos_of_nontrivial s)
    obtain ⟨u, hsu, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hs1
    have hvu : ∀ x, G.Adj s x ↔ x = u := fun x => ⟨fun h => hu x h, fun h => h ▸ hsu⟩
    have huv : u ∈ ({s}ᶜ : Set V) := hsu.ne'
    have hc' := hc.induce_compl_singleton_of_degree_eq_one hs1
    have hV' : Fintype.card ↥({s}ᶜ : Set V) = n + 1 := by
      have := st_card_compl s
      omega
    have hd' : ∀ x, (G.induce ({s}ᶜ : Set V)).degree x ≤ 2 := by
      intro ⟨x, hx⟩
      have h1 := st_deg_induce G s x hx
      have h2 := hd x
      omega
    have hu' : (G.induce ({s}ᶜ : Set V)).degree ⟨u, huv⟩ ≤ 1 := by
      have h1 := st_deg_induce G s u huv
      have h2 := hd u
      rw [if_pos hsu.symm] at h1
      omega
    obtain ⟨φ, hφ⟩ := ih _ _ hV' hc' hd' ⟨u, huv⟩ hu'
    obtain ⟨ψ, hψ⟩ := st_ext G (SimpleGraph.pathGraph (n + 2)) (SimpleGraph.pathGraph (n + 1)) s u
      hvu huv φ 0 Fin.succ (Fin.succ_injective _) (fun i => Fin.succ_ne_zero i) (by simp)
      (fun i j => by
        rw [SimpleGraph.pathGraph_adj, SimpleGraph.pathGraph_adj, Fin.val_succ, Fin.val_succ]
        omega)
      (fun y => by
        rw [hφ, SimpleGraph.pathGraph_adj, Fin.ext_iff, Fin.val_succ]
        simp only [Fin.val_zero]
        omega)
    exact ⟨ψ, hψ⟩

lemma st_path_end (n : ℕ) (x : Fin (n + 1)) (hx : (SimpleGraph.pathGraph (n + 1)).degree x ≤ 1)
    (h0 : x.val ≠ 0) : x.val = n := by
  by_contra h
  have hl := x.isLt
  have := st_two_le (SimpleGraph.pathGraph (n + 1)) (x := x) (y := ⟨x.val - 1, by omega⟩)
    (z := ⟨x.val + 1, by omega⟩) (by rw [SimpleGraph.pathGraph_adj]; simp only; omega)
    (by rw [SimpleGraph.pathGraph_adj]; exact Or.inl rfl) (by simp only [ne_eq, Fin.mk.injEq]; omega)
  omega

lemma st_mod (k x : ℕ) (hx : x < 2 * k) : x % k = 1 ↔ (x = 1 ∧ 1 < k) ∨ x = k + 1 := by
  rcases lt_or_ge x k with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    omega

lemma st_cyc_adj (m : ℕ) (i j : Fin (m + 3)) : (SimpleGraph.cycleGraph (m + 3)).Adj i j ↔
    (j.val = i.val + 1 ∨ i.val = j.val + 1 ∨ (i.val = 0 ∧ j.val = m + 2) ∨
      (j.val = 0 ∧ i.val = m + 2)) := by
  have hi := i.isLt
  have hj := j.isLt
  rw [SimpleGraph.cycleGraph_adj', Fin.val_sub, Fin.val_sub, st_mod _ _ (by omega),
    st_mod _ _ (by omega)]
  omega

def st_rot (m : ℕ) (c : Fin (m + 3)) :
    SimpleGraph.cycleGraph (m + 3) ≃g SimpleGraph.cycleGraph (m + 3) :=
  ⟨Equiv.addRight c, by
    intro a b
    simp only [Equiv.coe_addRight, SimpleGraph.cycleGraph_adj', add_sub_add_right_eq_sub]⟩

lemma st_card3 {V : Type} [Fintype V] (H : SimpleGraph V) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card V) : 3 ≤ Fintype.card V := by
  have h1 := H.card_edgeFinset_le_card_choose_two
  have h2 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hc.nonempty
  rw [he] at h1
  generalize Fintype.card V = k at h1 h2
  by_contra h
  interval_cases k <;> norm_num [Nat.choose] at h1

lemma st_tri_nb {V : Type} (K : SimpleGraph V) {a b c : V} (hab : K.Adj a b) (hbc : K.Adj b c)
    (hac : K.Adj a c) : ¬ K.IsBridge s(a, b) := by
  rw [SimpleGraph.isBridge_iff, not_not]
  have h1 : (K.deleteEdges {s(a, b)}).Adj a c := by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hac, ?_⟩
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hbc.ne h.symm
    · exact hab.ne h
  have h2 : (K.deleteEdges {s(a, b)}).Adj c b := by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hbc.symm, ?_⟩
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hac.ne h.symm
    · exact hbc.ne h.symm
  exact h1.reachable.trans h2.reachable

lemma st_tree_of_del {V : Type} [Fintype V] (H : SimpleGraph V) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card V) {x y : V} (hxy : H.Adj x y)
    (hb : ¬ H.IsBridge s(x, y)) : (H.deleteEdges {s(x, y)}).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hc.connected_delete_edge_of_not_isBridge hb, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  have h1 : (H.deleteEdges {s(x, y)}).edgeFinset = H.edgeFinset.erase s(x, y) := by
    ext e
    simp [SimpleGraph.edgeSet_deleteEdges, and_comm]
  have h2 : s(x, y) ∈ H.edgeFinset := by simpa using hxy
  rw [h1, card_erase_of_mem h2]
  have := card_pos.mpr ⟨_, h2⟩
  omega

lemma st_acyc_tri {V : Type} (K : SimpleGraph V) (hK : K.IsAcyclic) {a b c : V}
    (hab : K.Adj a b) (hbc : K.Adj b c) (hac : K.Adj a c) : False :=
  st_tri_nb K hab hbc hac (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hK hab)

lemma st_two_tri {V : Type} [Fintype V] (H : SimpleGraph V) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card V) {a b c d e f : V} (hab : H.Adj a b) (hbc : H.Adj b c)
    (hac : H.Adj a c) (hde : H.Adj d e) (hef : H.Adj e f) (hdf : H.Adj d f)
    (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) : False := by
  have hT := st_tree_of_del H hc he hab (st_tri_nb H hab hbc hac)
  have key : ∀ {p q : V}, H.Adj p q → a ≠ p → a ≠ q → (H.deleteEdges {s(a, b)}).Adj p q := by
    intro p q hpq hap haq
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    refine ⟨hpq, ?_⟩
    rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact hap h.symm
    · exact haq h.symm
  exact st_acyc_tri _ hT.isAcyclic (key hde had hae) (key hef hae haf) (key hdf had haf)

/-- A connected graph with as many edges as vertices has at most one triangle. -/
theorem st_tri_le_one {W : Type} [Fintype W] (H : SimpleGraph W) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card W) : #(H.cliqueFinset 3) ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨S, hS, T, hT, hST⟩ := Finset.one_lt_card.mp hlt
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hS hT
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hS
  obtain ⟨d, e, f, hde, hdf, hef, rfl⟩ := hT
  have h3 : #({a, b, c} : Finset W) = 3 := card_eq_three.mpr ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩
  by_cases hsub : ({a, b, c} : Finset W) ⊆ {d, e, f}
  · exact hST (eq_of_subset_of_card_le hsub (h3 ▸ card_le_three))
  · rw [not_subset] at hsub
    obtain ⟨x, hx, hxn⟩ := hsub
    simp only [mem_insert, mem_singleton, not_or] at hx hxn
    obtain ⟨h1, h2, h4⟩ := hxn
    rcases hx with rfl | rfl | rfl
    · exact st_two_tri H hc he hab hbc hac hde hef hdf h1 h2 h4
    · exact st_two_tri H hc he hab.symm hac hbc hde hef hdf h1 h2 h4
    · exact st_two_tri H hc he hac.symm hab hbc.symm hde hef hdf h1 h2 h4

lemma st_nbr_of_two {V : Type} [Fintype V] (G : SimpleGraph V) {x p q y : V} (hp : G.Adj x p)
    (hq : G.Adj x q) (hpq : p ≠ q) (hd : G.degree x ≤ 2) (hy : G.Adj x y) : y = p ∨ y = q := by
  by_contra h
  push Not at h
  have := st_three_le G hp hq hy hpq h.1.symm h.2.symm
  omega

lemma st_walk_closed {V : Type} (G : SimpleGraph V) (S : Set V)
    (hS : ∀ u ∈ S, ∀ y, G.Adj u y → y ∈ S) : ∀ {x y : V} (_ : G.Walk x y), x ∈ S → y ∈ S
  | _, _, .nil, hx => hx
  | _, _, .cons h p, hx => st_walk_closed G S hS p (hS _ hx _ h)

/-- In a connected graph of maximum degree three that has a triangle and is not the triangle
itself, some vertex has degree three. -/
theorem st_tri_deg {W : Type} [Fintype W] (H : SimpleGraph W) (hc : H.Connected)
    (hd : ∀ v, H.degree v ≤ 3) (hT : 0 < #(H.cliqueFinset 3)) (hn : Fintype.card W ≠ 3) :
    ∃ v, H.degree v = 3 := by
  obtain ⟨S, hS⟩ := card_pos.mp hT
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hS
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hS
  by_contra hno
  push Not at hno
  have h2 : ∀ x, H.degree x ≤ 2 := fun x => by have := hd x; have := hno x; omega
  have hcl : ∀ x ∈ ({a, b, c} : Set W), ∀ y, H.Adj x y → y ∈ ({a, b, c} : Set W) := by
    intro x hx y hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · rcases st_nbr_of_two H hab hac hbc.ne (h2 _) hxy with h | h <;> simp [h]
    · rcases st_nbr_of_two H hab.symm hbc hac.ne (h2 _) hxy with h | h <;> simp [h]
    · rcases st_nbr_of_two H hac.symm hbc.symm hab.ne (h2 _) hxy with h | h <;> simp [h]
  have hall : ∀ y, y ∈ ({a, b, c} : Finset W) := by
    intro y
    obtain ⟨p⟩ := hc.preconnected a y
    have := st_walk_closed H _ hcl p (by simp)
    simpa using this
  have h3 : #({a, b, c} : Finset W) = 3 := card_eq_three.mpr ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩
  have h4 : Fintype.card W ≤ 3 := by
    rw [← card_univ, ← h3]
    exact card_le_card (fun y _ => hall y)
  have h5 : 3 ≤ Fintype.card W := by
    rw [← card_univ, ← h3]
    exact card_le_card (subset_univ _)
  omega

lemma st_deg_del {V : Type} [Fintype V] (H : SimpleGraph V) (x y z : V) :
    (H.deleteEdges {s(x, y)}).degree z ≤ H.degree z := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  apply card_le_card
  intro t ht
  simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj] at ht ⊢
  exact ht.1

lemma st_deg_del_end {V : Type} [Fintype V] (H : SimpleGraph V) (x y : V) (hxy : H.Adj x y) :
    (H.deleteEdges {s(x, y)}).degree x + 1 ≤ H.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hy : y ∈ H.neighborFinset x := by simpa using hxy
  have hsub : (H.deleteEdges {s(x, y)}).neighborFinset x ⊆ (H.neighborFinset x).erase y := by
    intro t ht
    simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      mem_erase] at ht ⊢
    refine ⟨?_, ht.1⟩
    rintro rfl
    exact ht.2 rfl
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hy] at h1
  have := card_pos.mpr ⟨y, hy⟩
  omega

lemma st_cycle_gen {V : Type} [Fintype V] (H : SimpleGraph V) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card V) (hd : ∀ v, H.degree v ≤ 2) (m : ℕ)
    (hm : Fintype.card V = m + 3) : Nonempty (H ≃g SimpleGraph.cycleGraph (m + 3)) := by
  have hsum := H.sum_degrees_eq_twice_card_edges
  have h2 : ∀ v, H.degree v = 2 := by
    by_contra hne
    push Not at hne
    obtain ⟨v, hv⟩ := hne
    have hlt : ∑ x, H.degree x < ∑ _x : V, 2 :=
      Finset.sum_lt_sum (fun x _ => hd x) ⟨v, mem_univ _, by have := hd v; omega⟩
    simp only [sum_const, card_univ, smul_eq_mul] at hlt
    omega
  have hna : ¬ H.IsAcyclic := by
    intro hac
    have := (⟨hc, hac⟩ : H.IsTree).card_edgeFinset
    omega
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge] at hna
  push Not at hna
  obtain ⟨x, y, hxy, hb⟩ := hna
  have hT := st_tree_of_del H hc he hxy hb
  have hdx : (H.deleteEdges {s(x, y)}).degree x ≤ 1 := by
    have := st_deg_del_end H x y hxy
    have := h2 x
    omega
  have hdy : (H.deleteEdges {s(x, y)}).degree y ≤ 1 := by
    have h1 := st_deg_del_end H y x hxy.symm
    have := h2 y
    rw [Sym2.eq_swap] at h1
    omega
  have hdK : ∀ z, (H.deleteEdges {s(x, y)}).degree z ≤ 2 :=
    fun z => (st_deg_del H x y z).trans (hd z)
  obtain ⟨P, hP⟩ := st_path (m + 2) V _ hm hT.connected
    (fun z => by convert hdK z) x (by convert hdx)
  have hPy : (P y).val = m + 2 := by
    apply st_path_end
    · rw [SimpleGraph.Iso.degree_eq]
      convert hdy
    · intro h0
      have : P y = P x := by
        rw [hP]
        exact Fin.ext h0
      exact hxy.ne (P.injective this).symm
  have hK : ∀ a b, H.Adj a b ↔ (H.deleteEdges {s(x, y)}).Adj a b ∨ (a = x ∧ b = y) ∨
      (a = y ∧ b = x) := by
    intro a b
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · intro h
      by_cases h' : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
      · exact Or.inr h'
      · exact Or.inl ⟨h, h'⟩
    · rintro (⟨h, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h
      · exact hxy
      · exact hxy.symm
  have hx0 : ∀ a, (P a).val = 0 ↔ a = x := fun a => by
    rw [← P.injective.eq_iff, hP, Fin.ext_iff, Fin.val_zero]
  have hym : ∀ a, (P a).val = m + 2 ↔ a = y := fun a => by
    rw [← P.injective.eq_iff, Fin.ext_iff, hPy]
  refine ⟨⟨P.toEquiv, ?_⟩⟩
  intro a b
  change (SimpleGraph.cycleGraph (m + 3)).Adj (P a) (P b) ↔ H.Adj a b
  rw [st_cyc_adj, hK, ← P.map_rel_iff, SimpleGraph.pathGraph_adj, ← hx0 a, ← hx0 b, ← hym a,
    ← hym b]
  have := (P a).isLt
  have := (P b).isLt
  omega

lemma st_cycle_at {V : Type} [Fintype V] (H : SimpleGraph V) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card V) (hd : ∀ v, H.degree v ≤ 2) (m : ℕ)
    (hm : Fintype.card V = m + 3) (x : V) (t : Fin (m + 3)) :
    ∃ φ : H ≃g SimpleGraph.cycleGraph (m + 3), φ x = t := by
  obtain ⟨φ⟩ := st_cycle_gen H hc he hd m hm
  refine ⟨φ.trans (st_rot m (t - φ x)), ?_⟩
  show φ x + (t - φ x) = t
  abel

/-- A connected graph with as many edges as vertices and maximum degree two is a cycle. -/
theorem st_cycle {W : Type} [Fintype W] (H : SimpleGraph W) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card W) (hd : ∀ v, H.degree v ≤ 2) :
    Nonempty (H ≃g SimpleGraph.cycleGraph (Fintype.card W)) := by
  have h3 := st_card3 H hc he
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card W = m + 3 := ⟨Fintype.card W - 3, by omega⟩
  rw [hm]
  exact st_cycle_gen H hc he hd m hm

lemma st_eG_adj (a b i j : ℕ) (hi : i < a + 3 + b) (hj : j < a + 3 + b) :
    (eG a b).Adj ⟨i, hi⟩ ⟨j, hj⟩ ↔
      (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j = a + 2) ∨ (j = 0 ∧ i = a + 2)) := by
  simp only [eG, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  omega

lemma st_aG_adj (a b i j : ℕ) (hi : i < a + b + 3) (hj : j < a + b + 3) :
    (aG a b).Adj ⟨i, hi⟩ ⟨j, hj⟩ ↔ i ≠ j ∧
      (((j = i + 1 ∧ j ≤ a + b + 1) ∨ (j = a + b + 2 ∧ (i = a ∨ i = a + 1))) ∨
        ((i = j + 1 ∧ i ≤ a + b + 1) ∨ (i = a + b + 2 ∧ (j = a ∨ j = a + 1)))) := by
  simp only [aG, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]

lemma st_bG_adj (c p q i j : ℕ) (hi : i < p + c + q + 4) (hj : j < p + c + q + 4) :
    (bG c p q).Adj ⟨i, hi⟩ ⟨j, hj⟩ ↔ i ≠ j ∧
      (((j = i + 1 ∧ j ≤ p + c + 2) ∨ (j = p + c + 3 ∧ (i = p + c + 1 ∨ i = p + c + 2)) ∨
          (i = p ∧ j = p + c + 4) ∨ (p + c + 4 ≤ i ∧ j = i + 1)) ∨
        ((i = j + 1 ∧ i ≤ p + c + 2) ∨ (i = p + c + 3 ∧ (j = p + c + 1 ∨ j = p + c + 2)) ∨
          (j = p ∧ i = p + c + 4) ∨ (p + c + 4 ≤ j ∧ i = j + 1))) := by
  simp only [bG, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]

def st_bR (c p i j : ℕ) : Prop :=
  (j = i + 1 ∧ j ≤ p + c + 2) ∨ (j = p + c + 3 ∧ (i = p + c + 1 ∨ i = p + c + 2)) ∨
    (i = p ∧ j = p + c + 4) ∨ (p + c + 4 ≤ i ∧ j = i + 1)

lemma st_bG_adjR (c p q i j : ℕ) (hi : i < p + c + q + 4) (hj : j < p + c + q + 4) :
    (bG c p q).Adj ⟨i, hi⟩ ⟨j, hj⟩ ↔ i ≠ j ∧ (st_bR c p i j ∨ st_bR c p j i) := by
  simp only [bG, st_bR, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]

lemma st_bR_shift (c p i j : ℕ) : st_bR c (p + 1) (i + 1) (j + 1) ↔ st_bR c p i j := by
  unfold st_bR
  omega

lemma st_bG_shift (c p q i j : ℕ) (hi : i < p + c + q + 4) (hj : j < p + c + q + 4)
    (hi' : i + 1 < p + 1 + c + q + 4) (hj' : j + 1 < p + 1 + c + q + 4) :
    (bG c (p + 1) q).Adj ⟨i + 1, hi'⟩ ⟨j + 1, hj'⟩ ↔ (bG c p q).Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [st_bG_adjR, st_bG_adjR, st_bR_shift, st_bR_shift, ne_eq, ne_eq, Nat.add_right_cancel_iff]

lemma st_two_le_fin {N : ℕ} (G : SimpleGraph (Fin N)) (x : Fin N) (y z : ℕ) (hy : y < N)
    (hz : z < N) (hyz : y ≠ z) (h1 : G.Adj x ⟨y, hy⟩) (h2 : G.Adj x ⟨z, hz⟩) : 2 ≤ G.degree x :=
  st_two_le G h1 h2 (by simp [Fin.ext_iff, hyz])

lemma st_eG_leaf (a b : ℕ) (x : Fin (a + 3 + b)) (hx : (eG a b).degree x ≤ 1) :
    x.val = a + 2 + b ∧ 1 ≤ b := by
  have hl := x.isLt
  by_contra h
  rcases Nat.lt_or_ge x.val (a + 2 + b) with h1 | h1
  · rcases Nat.eq_zero_or_pos x.val with h0 | h0
    · have := st_two_le_fin (eG a b) x 1 (a + 2) (by omega) (by omega) (by omega)
        (by rw [st_eG_adj]; omega) (by rw [st_eG_adj]; omega)
      omega
    · have := st_two_le_fin (eG a b) x (x.val - 1) (x.val + 1) (by omega) (by omega) (by omega)
        (by rw [st_eG_adj]; omega) (by rw [st_eG_adj]; omega)
      omega
  · have := st_two_le_fin (eG a b) x (a + 1) 0 (by omega) (by omega) (by omega)
      (by rw [st_eG_adj]; omega) (by rw [st_eG_adj]; omega)
    omega

lemma st_eG0_two (b : ℕ) (hb : 1 ≤ b) (x : Fin (0 + 3 + b)) (hx : (eG 0 b).degree x = 2) :
    x.val ≤ 1 ∨ (3 ≤ x.val ∧ x.val ≤ b + 1) := by
  by_contra h
  have hl := x.isLt
  rcases (by omega : x.val = 2 ∨ x.val = b + 2) with h2 | h2
  · have := st_three_le (eG 0 b) (x := x) (y := ⟨0, by omega⟩) (z := ⟨1, by omega⟩)
      (t := (⟨3, by omega⟩ : Fin (0 + 3 + b))) (by rw [st_eG_adj]; omega) (by rw [st_eG_adj]; omega)
      (by rw [st_eG_adj]; omega) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff])
    omega
  · have := st_le_one (eG 0 b) (x := x) (z := ⟨b + 1, by omega⟩) (fun y hy => by
      rw [st_eG_adj] at hy
      have := y.isLt
      exact Fin.ext (show y.val = b + 1 by omega))
    omega

lemma st_aG_leaf (a b : ℕ) (hb : 1 ≤ b) (x : Fin (a + b + 3))
    (hx : (aG a b).degree x ≤ 1) : x.val = 0 ∨ x.val = a + b + 1 := by
  have hl := x.isLt
  by_contra h
  rcases (by omega : x.val = a + b + 2 ∨ (1 ≤ x.val ∧ x.val ≤ a + b)) with h1 | h1
  · have := st_two_le_fin (aG a b) x a (a + 1) (by omega) (by omega) (by omega)
      (by rw [st_aG_adj]; omega) (by rw [st_aG_adj]; omega)
    omega
  · have := st_two_le_fin (aG a b) x (x.val - 1) (x.val + 1) (by omega) (by omega) (by omega)
      (by rw [st_aG_adj]; omega) (by rw [st_aG_adj]; omega)
    omega

lemma st_bG_leaf (c p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (x : Fin (p + c + q + 4))
    (hx : (bG c p q).degree x ≤ 1) : x.val = 0 ∨ x.val = p + c + q + 3 := by
  have hl := x.isLt
  by_contra h
  rcases (by omega : x.val = p + c + 2 ∨ x.val = p + c + 3 ∨ x.val = p + c + 4 ∨
    (1 ≤ x.val ∧ x.val ≤ p + c + 1) ∨ (p + c + 5 ≤ x.val ∧ x.val ≤ p + c + q + 2)) with
    h1 | h1 | h1 | h1 | h1
  · have := st_two_le_fin (bG c p q) x (p + c + 1) (p + c + 3) (by omega) (by omega) (by omega)
      (by rw [st_bG_adj]; omega) (by rw [st_bG_adj]; omega)
    omega
  · have := st_two_le_fin (bG c p q) x (p + c + 1) (p + c + 2) (by omega) (by omega) (by omega)
      (by rw [st_bG_adj]; omega) (by rw [st_bG_adj]; omega)
    omega
  · have := st_two_le_fin (bG c p q) x p (x.val + 1) (by omega) (by omega) (by omega)
      (by rw [st_bG_adj]; omega) (by rw [st_bG_adj]; omega)
    omega
  · have := st_two_le_fin (bG c p q) x (x.val - 1) (x.val + 1) (by omega) (by omega) (by omega)
      (by rw [st_bG_adj]; omega) (by rw [st_bG_adj]; omega)
    omega
  · have := st_two_le_fin (bG c p q) x (x.val - 1) (x.val + 1) (by omega) (by omega) (by omega)
      (by rw [st_bG_adj]; omega) (by rw [st_bG_adj]; omega)
    omega

lemma st_eG_tri (a b : ℕ) (i j k : Fin (a + 3 + b)) (hij : (eG a b).Adj i j)
    (hjk : (eG a b).Adj j k) (hik : (eG a b).Adj i k) : a = 0 := by
  rw [st_eG_adj] at hij hjk hik
  omega

/-- The graph `eG a b` has a triangle exactly when `a = 0`, and then exactly one. -/
theorem st_eG_clique (a b : ℕ) : #((eG a b).cliqueFinset 3) = if a = 0 then 1 else 0 := by
  split_ifs with ha
  · subst ha
    rw [card_eq_one]
    refine ⟨{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}, ?_⟩
    ext S
    rw [SimpleGraph.mem_cliqueFinset_iff, mem_singleton, SimpleGraph.is3Clique_iff]
    constructor
    · rintro ⟨i, j, k, hij, hik, hjk, rfl⟩
      rw [st_eG_adj] at hij hik hjk
      ext t
      simp only [mem_insert, mem_singleton, Fin.ext_iff]
      omega
    · rintro rfl
      refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_, rfl⟩ <;>
        rw [st_eG_adj] <;> omega
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro S hS
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hS
    obtain ⟨i, j, k, hij, hik, hjk, -⟩ := hS
    exact ha (st_eG_tri a b i j k hij hjk hik)

lemma st_leaf_exists {V : Type} [Fintype V] (H : SimpleGraph V) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card V) (w : V)
    (hw : H.degree w = 3) : ∃ v, H.degree v = 1 := by
  by_contra hno
  push Not at hno
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by
    have := st_card3 H hc he
    omega)
  have hpos : ∀ v, 0 < H.degree v := fun v => hc.preconnected.degree_pos_of_nontrivial v
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hlt : ∑ _x : V, 2 < ∑ x, H.degree x :=
    Finset.sum_lt_sum (fun x _ => by have := hno x; have := hpos x; omega)
      ⟨w, mem_univ _, by omega⟩
  simp only [sum_const, card_univ, smul_eq_mul] at hlt
  omega

lemma st_leaf_pkg {V : Type} [Fintype V] (H : SimpleGraph V) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card V) (v : V) (hv : H.degree v = 1) :
    ∃ u, (∀ x, H.Adj v x ↔ x = u) ∧ ∃ huv : u ∈ ({v}ᶜ : Set V),
      (H.induce ({v}ᶜ : Set V)).Connected ∧
      #(H.induce ({v}ᶜ : Set V)).edgeFinset = Fintype.card ↥({v}ᶜ : Set V) ∧
      Fintype.card ↥({v}ᶜ : Set V) + 1 = Fintype.card V ∧
      (H.induce ({v}ᶜ : Set V)).degree ⟨u, huv⟩ + 1 = H.degree u ∧
      ∀ x (hx : x ∈ ({v}ᶜ : Set V)), x ≠ u →
        (H.induce ({v}ᶜ : Set V)).degree ⟨x, hx⟩ = H.degree x := by
  obtain ⟨u, hvu1, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv
  have hvu : ∀ x, H.Adj v x ↔ x = u := fun x => ⟨fun h => hu x h, fun h => h ▸ hvu1⟩
  have huv : u ∈ ({v}ᶜ : Set V) := hvu1.ne'
  have hcard := st_card_compl v
  refine ⟨u, hvu, huv, hc.induce_compl_singleton_of_degree_eq_one hv, ?_, hcard, ?_, ?_⟩
  · have h1 := H.card_edgeFinset_induce_compl_singleton v
    rw [H.card_edgeFinset_deleteIncidenceSet v, hv, he] at h1
    omega
  · have h1 := st_deg_induce H v u huv
    rw [if_pos hvu1.symm] at h1
    exact h1
  · intro x hx hxu
    have h1 := st_deg_induce H v x hx
    rw [if_neg (fun h => hxu ((hvu x).mp h.symm))] at h1
    exact h1

lemma st_one_aux (n : ℕ) : ∀ (V : Type) [Fintype V] (H : SimpleGraph V), Fintype.card V = n →
    H.Connected → #H.edgeFinset = n → (∀ v, H.degree v ≤ 3) →
    (∃ w, ∀ x, H.degree x = 3 ↔ x = w) →
    ∃ a b, 1 ≤ b ∧ a + 3 + b = n ∧ Nonempty (H ≃g eG a b) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ H hV hc he hd ⟨w, hw⟩
  have he' : #H.edgeFinset = Fintype.card V := by omega
  obtain ⟨v, hv⟩ := st_leaf_exists H hc he' w ((hw w).mpr rfl)
  obtain ⟨u, hvu, huv, hc', he'', hV', hdu, hdx⟩ := st_leaf_pkg H hc he' v hv
  have hd' : ∀ x, (H.induce ({v}ᶜ : Set V)).degree x ≤ 3 := by
    intro ⟨x, hx⟩
    have := st_deg_induce H v x hx
    have := hd x
    omega
  have h3 := st_card3 _ hc' he''
  by_cases hu3 : H.degree u = 3
  · have hd2 : ∀ x, (H.induce ({v}ᶜ : Set V)).degree x ≤ 2 := by
      intro ⟨x, hx⟩
      by_cases hxu : x = u
      · subst hxu
        omega
      · rw [hdx x hx hxu]
        have h1 := hd x
        have h2 : H.degree x ≠ 3 := fun h => hxu (((hw x).mp h).trans ((hw u).mp hu3).symm)
        omega
    obtain ⟨φ, hφ⟩ := st_cycle_at _ hc' he'' hd2 (n - 4) (by omega) ⟨u, huv⟩
      ⟨n - 2, by omega⟩
    refine ⟨n - 4, 1, le_refl _, by omega, ?_⟩
    exact st_ext_fin H (eG (n - 4) 1) (SimpleGraph.cycleGraph (n - 4 + 3)) v u hvu huv φ
      (n - 1) (fun i => i) (by omega) (by omega) (fun i hi => by omega) (fun i _ j _ h => h)
      (fun i hi => by omega)
      (fun i j => by
        have := i.isLt
        have := j.isLt
        rw [st_eG_adj, st_cyc_adj])
      (fun y => by
        rw [hφ]
        show (eG (n - 4) 1).Adj ⟨n - 1, _⟩ y ↔ y.val = n - 2
        have := y.isLt
        rw [st_eG_adj]
        omega)
  · have hwv : w ∈ ({v}ᶜ : Set V) := by
      intro h
      rw [Set.mem_singleton_iff] at h
      have := (hw w).mpr rfl
      rw [h] at this
      omega
    have hw' : ∃ w', ∀ x, (H.induce ({v}ᶜ : Set V)).degree x = 3 ↔ x = w' := by
      refine ⟨⟨w, hwv⟩, ?_⟩
      intro ⟨x, hx⟩
      by_cases hxu : x = u
      · subst hxu
        constructor
        · intro h
          have := hd x
          omega
        · intro h
          exact absurd ((hw x).mpr (congrArg Subtype.val h)) hu3
      · rw [hdx x hx hxu, hw x, Subtype.ext_iff]
    obtain ⟨a, b, hb, hab, ⟨φ⟩⟩ := ih (n - 1) (by omega) _ _ (by omega) hc'
      (by rw [show n - 1 = Fintype.card ↥({v}ᶜ : Set V) by omega]; convert he'') hd' hw'
    have hu1 : (eG a b).degree (φ ⟨u, huv⟩) ≤ 1 := by
      have h1 := SimpleGraph.Iso.degree_eq φ ⟨u, huv⟩
      have h2 := hd u
      omega
    obtain ⟨hpos, -⟩ := st_eG_leaf a b _ hu1
    refine ⟨a, b + 1, by omega, by omega, ?_⟩
    exact st_ext_fin H (eG a (b + 1)) (eG a b) v u hvu huv φ (a + 3 + b) (fun i => i) rfl
      (by omega) (fun i hi => by omega) (fun i _ j _ h => h) (fun i hi => by omega)
      (fun i j => by rw [st_eG_adj, st_eG_adj])
      (fun y => by
        rw [hpos]
        have := y.isLt
        rw [st_eG_adj]
        omega)

/-- A connected graph with as many edges as vertices, maximum degree three and exactly one
vertex of degree three is a cycle with a pendant path: `eG a b` with `b ≥ 1`. -/
theorem st_one {W : Type} [Fintype W] (H : SimpleGraph W) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card W) (hd : ∀ v, H.degree v ≤ 3)
    (h1 : #(univ.filter fun v => H.degree v = 3) = 1) :
    ∃ a b, 1 ≤ b ∧ a + 3 + b = Fintype.card W ∧ Nonempty (H ≃g eG a b) := by
  obtain ⟨w, hw⟩ := card_eq_one.mp h1
  refine st_one_aux _ W H rfl hc he hd ⟨w, fun x => ?_⟩
  have := Finset.ext_iff.mp hw x
  simpa only [mem_filter, mem_univ, true_and, mem_singleton] using this

lemma st_baseA (b k i j : ℕ) (hk : k ≤ 1) (hi : i < 0 + 3 + b) (hj : j < 0 + 3 + b)
    (hfi : (if i = k then 1 else if i < 2 then b + 3 else i) < 1 + b + 3)
    (hfj : (if j = k then 1 else if j < 2 then b + 3 else j) < 1 + b + 3) :
    (aG 1 b).Adj ⟨if i = k then 1 else if i < 2 then b + 3 else i, hfi⟩
      ⟨if j = k then 1 else if j < 2 then b + 3 else j, hfj⟩ ↔ (eG 0 b).Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [st_aG_adj, st_eG_adj]
  split_ifs <;> omega

set_option maxHeartbeats 1000000 in
lemma st_baseB (c p i j : ℕ) (hi : i < 0 + 3 + (p + c + 1)) (hj : j < 0 + 3 + (p + c + 1))
    (hfi : (if i = 0 then p + c + 3 else p + c + 3 - i) < p + c + 1 + 4)
    (hfj : (if j = 0 then p + c + 3 else p + c + 3 - j) < p + c + 1 + 4) :
    (bG c p 1).Adj ⟨if i = 0 then p + c + 3 else p + c + 3 - i, hfi⟩
      ⟨if j = 0 then p + c + 3 else p + c + 3 - j, hfj⟩ ↔
      (eG 0 (p + c + 1)).Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [st_bG_adjR, st_eG_adj]
  unfold st_bR
  split_ifs <;> omega

lemma st_two_aux (n : ℕ) : ∀ (V : Type) [Fintype V] (H : SimpleGraph V), Fintype.card V = n →
    H.Connected → #H.edgeFinset = n → (∀ v, H.degree v ≤ 3) →
    (∃ w1 w2, w1 ≠ w2 ∧ ∀ x, H.degree x = 3 ↔ (x = w1 ∨ x = w2)) →
    (∃ x y z, H.Adj x y ∧ H.Adj y z ∧ H.Adj x z) →
    (∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a + b + 3 = n ∧ Nonempty (H ≃g aG a b)) ∨
    (∃ c p q, 1 ≤ p ∧ 1 ≤ q ∧ p + c + q + 4 = n ∧ Nonempty (H ≃g bG c p q)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ H hV hc he hd ⟨w1, w2, hw12, hw⟩ ⟨x0, y0, z0, hxy, hyz, hxz⟩
  have he' : #H.edgeFinset = Fintype.card V := by omega
  obtain ⟨v, hv⟩ := st_leaf_exists H hc he' w1 ((hw w1).mpr (Or.inl rfl))
  obtain ⟨u, hvu, huv, hc', he'', hV', hdu, hdx⟩ := st_leaf_pkg H hc he' v hv
  have hd' : ∀ x, (H.induce ({v}ᶜ : Set V)).degree x ≤ 3 := by
    intro ⟨x, hx⟩
    have := st_deg_induce H v x hx
    have := hd x
    omega
  have hE : #(H.induce ({v}ᶜ : Set V)).edgeFinset = n - 1 := by
    rw [show n - 1 = Fintype.card ↥({v}ᶜ : Set V) by omega]
    convert he''
  have hnv : ∀ t p q, H.Adj t p → H.Adj t q → p ≠ q → t ∈ ({v}ᶜ : Set V) := by
    intro t p q hp hq hpq h
    rw [Set.mem_singleton_iff] at h
    have := st_two_le H hp hq hpq
    rw [h] at this
    omega
  have hx0 := hnv x0 y0 z0 hxy hxz hyz.ne
  have hy0 := hnv y0 x0 z0 hxy.symm hyz hxz.ne
  have hz0 := hnv z0 x0 y0 hxz.symm hyz.symm hxy.ne
  have htri : ∃ x y z, (H.induce ({v}ᶜ : Set V)).Adj x y ∧ (H.induce ({v}ᶜ : Set V)).Adj y z ∧
      (H.induce ({v}ᶜ : Set V)).Adj x z := ⟨⟨x0, hx0⟩, ⟨y0, hy0⟩, ⟨z0, hz0⟩, hxy, hyz, hxz⟩
  have h3v : ∀ x, H.degree x = 3 → x ∈ ({v}ᶜ : Set V) := by
    intro x hx h
    rw [Set.mem_singleton_iff] at h
    rw [h] at hx
    omega
  by_cases hu3 : H.degree u = 3
  · obtain ⟨w, hwo, hwu⟩ : ∃ w, (∀ x, H.degree x = 3 ↔ (x = u ∨ x = w)) ∧ w ≠ u := by
      rcases (hw u).mp hu3 with rfl | rfl
      · exact ⟨w2, hw, hw12.symm⟩
      · exact ⟨w1, fun x => by rw [hw x]; tauto, hw12⟩
    have hwv := h3v w ((hwo w).mpr (Or.inr rfl))
    have hw' : ∃ w', ∀ x, (H.induce ({v}ᶜ : Set V)).degree x = 3 ↔ x = w' := by
      refine ⟨⟨w, hwv⟩, ?_⟩
      intro ⟨x, hx⟩
      by_cases hxu : x = u
      · subst hxu
        constructor
        · intro h
          omega
        · intro h
          exact absurd (congrArg Subtype.val h).symm hwu
      · rw [hdx x hx hxu, hwo x, Subtype.ext_iff]
        simp [hxu]
    obtain ⟨a, b, hb, hab, ⟨φ⟩⟩ := st_one_aux (n - 1) _ _ (by omega) hc' hE hd' hw'
    obtain ⟨X, Y, Z, hXY, hYZ, hXZ⟩ := htri
    have ha : a = 0 := st_eG_tri a b _ _ _ (φ.map_rel_iff.mpr hXY) (φ.map_rel_iff.mpr hYZ)
      (φ.map_rel_iff.mpr hXZ)
    subst ha
    have hu2 : (eG 0 b).degree (φ ⟨u, huv⟩) = 2 := by
      have h1 := SimpleGraph.Iso.degree_eq φ ⟨u, huv⟩
      omega
    obtain ⟨k, hk⟩ : ∃ k, (φ ⟨u, huv⟩).val = k := ⟨_, rfl⟩
    rcases st_eG0_two b hb _ hu2 with hk1 | hk1
    · left
      rw [hk] at hk1
      refine ⟨1, b, le_refl _, hb, by omega, ?_⟩
      exact st_ext_fin H (aG 1 b) (eG 0 b) v u hvu huv φ 0
        (fun i => if i = k then 1 else if i < 2 then b + 3 else i) (by omega) (by omega)
        (fun i hi => by split_ifs <;> omega) (fun i _ j _ h => by split_ifs at h <;> omega)
        (fun i hi => by split_ifs <;> omega)
        (fun i j => st_baseA b k _ _ hk1 i.2 j.2 _ _)
        (fun y => by
          rw [hk]
          have := y.isLt
          rw [st_aG_adj]
          rw [if_pos rfl]
          omega)
    · right
      rw [hk] at hk1
      obtain ⟨c, p, rfl, rfl⟩ : ∃ c p, k = c + 3 ∧ b = p + c + 1 :=
        ⟨k - 3, b + 2 - k, by omega, by omega⟩
      refine ⟨c, p, 1, by omega, le_refl _, by omega, ?_⟩
      exact st_ext_fin H (bG c p 1) (eG 0 (p + c + 1)) v u hvu huv φ (p + c + 4)
        (fun i => if i = 0 then p + c + 3 else p + c + 3 - i) (by omega) (by omega)
        (fun i hi => by split_ifs <;> omega) (fun i _ j _ h => by split_ifs at h <;> omega)
        (fun i hi => by split_ifs <;> omega)
        (fun i j => st_baseB c p _ _ i.2 j.2 _ _)
        (fun y => by
          rw [hk]
          have := y.isLt
          rw [st_bG_adj]
          rw [if_neg (show c + 3 ≠ 0 by omega)]
          omega)
  · have hw' : ∃ w1' w2', w1' ≠ w2' ∧
        ∀ x, (H.induce ({v}ᶜ : Set V)).degree x = 3 ↔ (x = w1' ∨ x = w2') := by
      refine ⟨⟨w1, h3v w1 ((hw w1).mpr (Or.inl rfl))⟩, ⟨w2, h3v w2 ((hw w2).mpr (Or.inr rfl))⟩,
        fun h => hw12 (congrArg Subtype.val h), ?_⟩
      intro ⟨x, hx⟩
      by_cases hxu : x = u
      · subst hxu
        constructor
        · intro h
          have := hd x
          omega
        · intro h
          exact absurd ((hw x).mpr (by
            rcases h with h | h
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr (congrArg Subtype.val h))) hu3
      · rw [hdx x hx hxu, hw x, Subtype.ext_iff, Subtype.ext_iff]
    have hu1 : ∀ {N : ℕ} (M : SimpleGraph (Fin N)) (φ : H.induce ({v}ᶜ : Set V) ≃g M),
        M.degree (φ ⟨u, huv⟩) ≤ 1 := by
      intro N M φ
      have h1 := SimpleGraph.Iso.degree_eq φ ⟨u, huv⟩
      have h2 := hd u
      omega
    rcases ih (n - 1) (by omega) _ _ (by omega) hc' hE hd' hw' htri with
      ⟨a, b, ha, hb, hab, ⟨φ⟩⟩ | ⟨c, p, q, hp, hq, hpcq, ⟨φ⟩⟩
    · rcases st_aG_leaf a b hb _ (hu1 _ φ) with h0 | h0
      · left
        refine ⟨a + 1, b, by omega, hb, by omega, ?_⟩
        exact st_ext_fin H (aG (a + 1) b) (aG a b) v u hvu huv φ 0 (fun i => i + 1) (by omega)
          (by omega) (fun i hi => by omega) (fun i _ j _ h => by omega) (fun i _ => by omega)
          (fun i j => by
            rw [st_aG_adj, st_aG_adj]
            omega)
          (fun y => by
            rw [h0]
            have := y.isLt
            rw [st_aG_adj]
            omega)
      · left
        refine ⟨a, b + 1, ha, by omega, by omega, ?_⟩
        exact st_ext_fin H (aG a (b + 1)) (aG a b) v u hvu huv φ (a + b + 2)
          (fun i => if i = a + b + 2 then a + b + 3 else i) (by omega) (by omega)
          (fun i hi => by split_ifs <;> omega) (fun i _ j _ h => by split_ifs at h <;> omega)
          (fun i hi => by split_ifs <;> omega)
          (fun i j => by
            have := i.isLt
            have := j.isLt
            rw [st_aG_adj, st_aG_adj]
            split_ifs <;> omega)
          (fun y => by
            rw [h0]
            have := y.isLt
            rw [st_aG_adj]
            split_ifs <;> omega)
    · rcases st_bG_leaf c p q hp hq _ (hu1 _ φ) with h0 | h0
      · right
        refine ⟨c, p + 1, q, by omega, hq, by omega, ?_⟩
        exact st_ext_fin H (bG c (p + 1) q) (bG c p q) v u hvu huv φ 0 (fun i => i + 1)
          (by omega) (by omega) (fun i hi => by omega) (fun i _ j _ h => by omega)
          (fun i _ => by omega)
          (fun i j => st_bG_shift c p q i j i.2 j.2 _ _)
          (fun y => by
            rw [h0]
            have := y.isLt
            rw [st_bG_adj]
            omega)
      · right
        refine ⟨c, p, q + 1, hp, by omega, by omega, ?_⟩
        exact st_ext_fin H (bG c p (q + 1)) (bG c p q) v u hvu huv φ (p + c + q + 4)
          (fun i => i) (by omega) (by omega) (fun i hi => by omega) (fun i _ j _ h => h)
          (fun i hi => by omega)
          (fun i j => by rw [st_bG_adj, st_bG_adj])
          (fun y => by
            rw [h0]
            have := y.isLt
            rw [st_bG_adj]
            omega)

/-- A connected graph with as many edges as vertices, maximum degree three, a triangle and
exactly two vertices of degree three is `aG a b` or `bG c p q`. -/
theorem st_two {W : Type} [Fintype W] (H : SimpleGraph W) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card W) (hd : ∀ v, H.degree v ≤ 3)
    (h2 : #(univ.filter fun v => H.degree v = 3) = 2) (hT : 0 < #(H.cliqueFinset 3)) :
    (∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a + b + 3 = Fintype.card W ∧ Nonempty (H ≃g aG a b)) ∨
    (∃ c p q, 1 ≤ p ∧ 1 ≤ q ∧ p + c + q + 4 = Fintype.card W ∧ Nonempty (H ≃g bG c p q)) := by
  obtain ⟨w1, w2, hw12, hw⟩ := card_eq_two.mp h2
  obtain ⟨S, hS⟩ := card_pos.mp hT
  rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_iff] at hS
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hS
  refine st_two_aux _ W H rfl hc he hd ⟨w1, w2, hw12, fun x => ?_⟩ ⟨a, b, c, hab, hbc, hac⟩
  have := Finset.ext_iff.mp hw x
  simpa only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton] using this

end Struct
end OMA.P1810

namespace OMA.P1810
open Finset Classical Polynomial OMA.S_arxiv_1810_05317_c2

noncomputable section DiophLemmas

/-! Diophantine part. Every identity `Lc 3 * (∏ Lc (m j)) * I = Lc n` is evaluated at
`x = -1/4` and at `x = -2/9`. With `x = -z/(1+z)^2` these are the points `z = 1` and `z = 2`,
where the path and Lucas polynomials have closed forms. -/

lemma dp_L4 : ∀ m : ℕ, (2:ℚ) ^ m * aeval (-1/4 : ℚ) (Lc m) = 2
  | 0 => by simp [Lc, map_ofNat]
  | 1 => by simp [Lc]
  | m + 2 => by
    have h1 := dp_L4 (m + 1)
    have h0 := dp_L4 m
    rw [Lc_succ_succ, map_add, map_mul, aeval_X]
    linear_combination 2 * h1 - h0

lemma dp_P4 : ∀ m : ℕ, (2:ℚ) ^ (m + 1) * aeval (-1/4 : ℚ) (Pp m) = m + 2
  | 0 => by norm_num [Pp]
  | 1 => by norm_num [Pp]
  | m + 2 => by
    have h1 := dp_P4 (m + 1)
    have h0 := dp_P4 m
    rw [Pp_succ_succ, map_add, map_mul, aeval_X]
    push_cast at h1 h0 ⊢
    linear_combination 2 * h1 - h0

lemma dp_L9 : ∀ m : ℕ, (3:ℚ) ^ m * aeval (-2/9 : ℚ) (Lc m) = 1 + 2 ^ m
  | 0 => by norm_num [Lc, map_ofNat]
  | 1 => by norm_num [Lc]
  | m + 2 => by
    have h1 := dp_L9 (m + 1)
    have h0 := dp_L9 m
    rw [Lc_succ_succ, map_add, map_mul, aeval_X]
    linear_combination 3 * h1 - 2 * h0

lemma dp_P9 : ∀ m : ℕ, (3:ℚ) ^ (m + 1) * aeval (-2/9 : ℚ) (Pp m) = 2 ^ (m + 2) - 1
  | 0 => by norm_num [Pp]
  | 1 => by norm_num [Pp]
  | m + 2 => by
    have h1 := dp_P9 (m + 1)
    have h0 := dp_P9 m
    rw [Pp_succ_succ, map_add, map_mul, aeval_X]
    linear_combination 3 * h1 - 2 * h0

lemma dp_prod4 {s : ℕ} (m : Fin s → ℕ) :
    (2:ℚ) ^ (∑ j, m j) * ∏ j, aeval (-1/4 : ℚ) (Lc (m j)) = 2 ^ s := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  simp [dp_L4]

lemma dp_pow_cases {s : ℕ} {w : ℤ} (h : (2:ℚ) ^ s * (w : ℚ) = 2) :
    (s = 0 ∧ w = 2) ∨ (s = 1 ∧ w = 1) := by
  rcases s with _ | _ | k
  · left; refine ⟨rfl, ?_⟩; simp at h; exact_mod_cast h
  · right; refine ⟨rfl, ?_⟩
    have h2 : (((2 * w) : ℤ) : ℚ) = 2 := by push_cast; linear_combination h
    have : 2 * w = (2 : ℤ) := by exact_mod_cast h2
    omega
  · exfalso
    have h4 : (((4 * (2 ^ k * w)) : ℤ) : ℚ) = 2 := by
      push_cast; linear_combination h
    have : 4 * (2 ^ k * w) = (2 : ℤ) := by exact_mod_cast h4
    omega

lemma dp_two_pow_eq {k e : ℕ} (h : (2:ℚ) ^ k = 2 ^ e) : k = e := by
  have : (2:ℕ) ^ k = 2 ^ e := by exact_mod_cast h
  exact Nat.pow_right_injective (le_refl 2) this

lemma dp_ab_two {a b : ℕ} (h : a * b = 2) : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  have ha : a ≤ 2 := Nat.le_of_dvd (by norm_num) (Dvd.intro b h)
  interval_cases a <;> omega

lemma dp_ab_three {a b : ℕ} (h : a * b = 3) : (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
  have ha : a ≤ 3 := Nat.le_of_dvd (by norm_num) (Dvd.intro b h)
  interval_cases a <;> omega

/-- The case of one extra cycle: the point `x = -2/9` pins its length to `5`. -/
lemma dp_five (M : ℕ) (Q : ℕ[X]) (hQ : aeval (-2/9 : ℚ) Q = 331 / 6561)
    (h : Lc 3 * Lc M * Q = Lc (M + 10)) : M = 5 := by
  have h' := congrArg (aeval (-2/9 : ℚ)) h
  rw [map_mul, map_mul, hQ] at h'
  have e3 : aeval (-2/9 : ℚ) (Lc 3) = 1 / 3 := by norm_num [Lc, map_ofNat]
  rw [e3] at h'
  have eM := dp_L9 M
  have eN := dp_L9 (M + 10)
  rw [pow_add, pow_add] at eN
  have ht : (2:ℚ) ^ M = 2 ^ 5 := by
    linear_combination (-59049 * (3:ℚ) ^ M / 31) * h' + (993 / 31) * eM - (1 / 31) * eN
  exact dp_two_pow_eq ht

/-- The value `2 ^ s * (4 - a * b) = 2` at `x = -1/4`, from the `A` form. -/
lemma dp_keyA {s a b : ℕ} (m : Fin s → ℕ)
    (h : Lc 3 * (∏ j, Lc (m j)) * (Pp (a + b + 2) + X * Pp a * Pp b) =
      Lc (3 + ∑ j, m j + (a + b + 3))) :
    (2:ℚ) ^ s * (((4 - ((a * b : ℕ) : ℤ)) : ℤ) : ℚ) = 2 := by
  have h' := congrArg (aeval (-1/4 : ℚ)) h
  simp only [map_mul, map_add, aeval_X, map_prod] at h'
  have e3 : aeval (-1/4 : ℚ) (Lc 3) = 1 / 4 := by norm_num [Lc, map_ofNat]
  have hP := dp_prod4 m
  have en := dp_L4 (3 + ∑ j, m j + (a + b + 3))
  have eP := dp_P4 (a + b + 2)
  have eA := dp_P4 a
  have eB := dp_P4 b
  push_cast at eP eA eB
  have hI : (2:ℚ) ^ (a + b + 3) * (aeval (-1/4 : ℚ) (Pp (a + b + 2)) +
      -1/4 * aeval (-1/4 : ℚ) (Pp a) * aeval (-1/4 : ℚ) (Pp b)) = (4 - a * b) / 2 := by
    linear_combination eP - (1/2) * (((2:ℚ) ^ (b + 1) * aeval (-1/4 : ℚ) (Pp b)) * eA +
      ((a:ℚ) + 2) * eB)
  rw [e3] at h'
  have step : (2:ℚ) ^ (3 + ∑ j, m j + (a + b + 3)) * aeval (-1/4 : ℚ) (Lc (3 + ∑ j, m j + (a + b + 3)))
      = 2 * ((2:ℚ) ^ (∑ j, m j) * ∏ j, aeval (-1/4 : ℚ) (Lc (m j))) *
        ((2:ℚ) ^ (a + b + 3) * (aeval (-1/4 : ℚ) (Pp (a + b + 2)) +
          -1/4 * aeval (-1/4 : ℚ) (Pp a) * aeval (-1/4 : ℚ) (Pp b))) := by
    rw [← h']; ring
  rw [en, hP, hI] at step
  push_cast
  linear_combination -step

/-- The value `2 ^ s * (4 - a * b) = 2` at `x = -1/4`, from the `E` form. -/
lemma dp_keyE {s a b : ℕ} (m : Fin s → ℕ) (hb : 1 ≤ b)
    (h : Lc 3 * (∏ j, Lc (m j)) * (Pp (a + 2) * Pp b + X * Pp a * Pp (b - 1)) =
      Lc (3 + ∑ j, m j + (a + 3 + b))) :
    (2:ℚ) ^ s * (((4 - ((a * b : ℕ) : ℤ)) : ℤ) : ℚ) = 2 := by
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have h' := congrArg (aeval (-1/4 : ℚ)) h
  simp only [map_mul, map_add, aeval_X, map_prod] at h'
  have e3 : aeval (-1/4 : ℚ) (Lc 3) = 1 / 4 := by norm_num [Lc, map_ofNat]
  have hP := dp_prod4 m
  have en := dp_L4 (3 + ∑ j, m j + (a + 3 + (b + 1)))
  have eA := dp_P4 (a + 2)
  have eB := dp_P4 (b + 1)
  have eC := dp_P4 a
  have eD := dp_P4 b
  push_cast at eA eB eC eD
  have hI : (2:ℚ) ^ (a + b + 4) * (aeval (-1/4 : ℚ) (Pp (a + 2)) * aeval (-1/4 : ℚ) (Pp (b + 1)) +
      -1/4 * aeval (-1/4 : ℚ) (Pp a) * aeval (-1/4 : ℚ) (Pp b)) = (4 - a * (b + 1)) / 2 := by
    linear_combination (1/2) * (((2:ℚ) ^ (b + 1 + 1) * aeval (-1/4 : ℚ) (Pp (b + 1))) * eA +
      ((a:ℚ) + 2 + 2) * eB) - (((2:ℚ) ^ (b + 1) * aeval (-1/4 : ℚ) (Pp b)) * eC +
      ((a:ℚ) + 2) * eD)
  rw [e3] at h'
  have step : (2:ℚ) ^ (3 + ∑ j, m j + (a + 3 + (b + 1))) *
      aeval (-1/4 : ℚ) (Lc (3 + ∑ j, m j + (a + 3 + (b + 1))))
      = 2 * ((2:ℚ) ^ (∑ j, m j) * ∏ j, aeval (-1/4 : ℚ) (Lc (m j))) *
        ((2:ℚ) ^ (a + b + 4) * (aeval (-1/4 : ℚ) (Pp (a + 2)) * aeval (-1/4 : ℚ) (Pp (b + 1)) +
          -1/4 * aeval (-1/4 : ℚ) (Pp a) * aeval (-1/4 : ℚ) (Pp b))) := by
    rw [← h']; ring
  rw [en, hP, hI] at step
  push_cast
  linear_combination -step

/-- The value `2 ^ s * 2 * (2 - p * q) = 2` at `x = -1/4`, from the `B` form. -/
lemma dp_keyB {s c p q : ℕ} (m : Fin s → ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : Lc 3 * (∏ j, Lc (m j)) *
      (Lc (c + 3) * Pp p * Pp q + X * Lc (c + 2) * Pp (p - 1) * Pp (q - 1)) =
      Lc (3 + ∑ j, m j + (p + c + q + 4))) :
    (2:ℚ) ^ s * (((2 * (2 - ((p * q : ℕ) : ℤ))) : ℤ) : ℚ) = 2 := by
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  have h' := congrArg (aeval (-1/4 : ℚ)) h
  simp only [map_mul, map_add, aeval_X, map_prod] at h'
  have e3 : aeval (-1/4 : ℚ) (Lc 3) = 1 / 4 := by norm_num [Lc, map_ofNat]
  have hP := dp_prod4 m
  have en := dp_L4 (3 + ∑ j, m j + (p + 1 + c + (q + 1) + 4))
  have f1 := dp_L4 (c + 3)
  have f2 := dp_L4 (c + 2)
  have g1 := dp_P4 (p + 1)
  have g0 := dp_P4 p
  have k1 := dp_P4 (q + 1)
  have k0 := dp_P4 q
  push_cast at g1 g0 k1 k0
  have hI : (2:ℚ) ^ (c + p + q + 6) *
      (aeval (-1/4 : ℚ) (Lc (c + 3)) * aeval (-1/4 : ℚ) (Pp (p + 1)) * aeval (-1/4 : ℚ) (Pp (q + 1)) +
      -1/4 * aeval (-1/4 : ℚ) (Lc (c + 2)) * aeval (-1/4 : ℚ) (Pp p) * aeval (-1/4 : ℚ) (Pp q)) =
      2 - (p + 1) * (q + 1) := by
    linear_combination (1/2) * (((2:ℚ) ^ (p + 1 + 1) * aeval (-1/4 : ℚ) (Pp (p + 1))) *
        ((2:ℚ) ^ (q + 1 + 1) * aeval (-1/4 : ℚ) (Pp (q + 1))) * f1 +
      2 * ((2:ℚ) ^ (q + 1 + 1) * aeval (-1/4 : ℚ) (Pp (q + 1))) * g1 +
      2 * ((p:ℚ) + 1 + 2) * k1) -
      (((2:ℚ) ^ (p + 1) * aeval (-1/4 : ℚ) (Pp p)) * ((2:ℚ) ^ (q + 1) * aeval (-1/4 : ℚ) (Pp q)) * f2 +
      2 * ((2:ℚ) ^ (q + 1) * aeval (-1/4 : ℚ) (Pp q)) * g0 +
      2 * ((p:ℚ) + 2) * k0)
  rw [e3] at h'
  have step : (2:ℚ) ^ (3 + ∑ j, m j + (p + 1 + c + (q + 1) + 4)) *
      aeval (-1/4 : ℚ) (Lc (3 + ∑ j, m j + (p + 1 + c + (q + 1) + 4)))
      = 2 * ((2:ℚ) ^ (∑ j, m j) * ∏ j, aeval (-1/4 : ℚ) (Lc (m j))) *
        ((2:ℚ) ^ (c + p + q + 6) *
      (aeval (-1/4 : ℚ) (Lc (c + 3)) * aeval (-1/4 : ℚ) (Pp (p + 1)) * aeval (-1/4 : ℚ) (Pp (q + 1)) +
      -1/4 * aeval (-1/4 : ℚ) (Lc (c + 2)) * aeval (-1/4 : ℚ) (Pp p) * aeval (-1/4 : ℚ) (Pp q))) := by
    rw [← h']; ring
  rw [en, hP, hI] at step
  push_cast
  linear_combination -step

/-- The `B` case with no extra cycle and `p = q = 1`: the point `x = -2/9` forces `c = 0`. -/
lemma dp_cB (c N : ℕ) (hN : N = c + 9)
    (h : Lc 3 * (Lc (c + 3) * Pp 1 * Pp 1 + X * Lc (c + 2) * Pp (1 - 1) * Pp (1 - 1)) = Lc N) :
    c = 0 := by
  subst hN
  have h' := congrArg (aeval (-2/9 : ℚ)) h
  simp only [map_mul, map_add, aeval_X, Nat.sub_self] at h'
  have e3 : aeval (-2/9 : ℚ) (Lc 3) = 1 / 3 := by norm_num [Lc, map_ofNat]
  have p1 : aeval (-2/9 : ℚ) (Pp 1) = 7 / 9 := by norm_num [Pp]
  have p0 : aeval (-2/9 : ℚ) (Pp 0) = 1 := by simp [Pp]
  rw [e3, p1, p0] at h'
  have e3' := dp_L9 (c + 3)
  have e2' := dp_L9 (c + 2)
  have en := dp_L9 (c + 9)
  have ht : (2:ℚ) ^ c = 2 ^ 0 := by
    linear_combination (19683 * (3:ℚ) ^ c / 16) * h' - (147 / 16) * e3' + (81 / 8) * e2' +
      (1 / 16) * en
  exact dp_two_pow_eq ht

/-- A product of Lucas polynomials whose lengths add up to `n` equals `Lc n` only for one factor. -/
theorem dp_one {r n : ℕ} (m : Fin r → ℕ) (_hm : ∀ j, 3 ≤ m j)
    (h : ∏ j, Lc (m j) = Lc n) (hs : ∑ j, m j = n) : r = 1 := by
  have h' := congrArg (aeval (-1/4 : ℚ)) h
  rw [map_prod] at h'
  have hP := dp_prod4 m
  rw [h', hs, dp_L4] at hP
  exact dp_two_pow_eq (e := 1) (by rw [← hP]; norm_num)

/-- The `E` case. -/
theorem dp_E {s n a b : ℕ} (m : Fin s → ℕ) (_hm : ∀ j, 4 ≤ m j) (_ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : n = 3 + ∑ j, m j + (a + 3 + b))
    (h : Lc 3 * (∏ j, Lc (m j)) * (Pp (a + 2) * Pp b + X * Pp a * Pp (b - 1)) = Lc n) :
    (s = 0 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))) ∨
      (s = 1 ∧ (∀ j, m j = 5) ∧ ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1))) := by
  subst hn
  rcases dp_pow_cases (dp_keyE m hb h) with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · left
    exact ⟨rfl, dp_ab_two (by exact_mod_cast (by linarith : ((a * b : ℕ) : ℤ) = 2))⟩
  · right
    have hab := dp_ab_three (by exact_mod_cast (by linarith : ((a * b : ℕ) : ℤ) = 3))
    refine ⟨rfl, ?_, hab⟩
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [Fin.prod_univ_one, Fin.sum_univ_one] at h
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact dp_five (m 0) _ (by norm_num [Pp]) (h.trans (congrArg Lc (by omega)))
    · exact dp_five (m 0) _ (by norm_num [Pp]) (h.trans (congrArg Lc (by omega)))

/-- The `A` case. -/
theorem dp_A {s n a b : ℕ} (m : Fin s → ℕ) (_hm : ∀ j, 4 ≤ m j) (_ha : 1 ≤ a) (_hb : 1 ≤ b)
    (hn : n = 3 + ∑ j, m j + (a + b + 3))
    (h : Lc 3 * (∏ j, Lc (m j)) * (Pp (a + b + 2) + X * Pp a * Pp b) = Lc n) :
    (s = 0 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))) ∨
      (s = 1 ∧ (∀ j, m j = 5) ∧ ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1))) := by
  subst hn
  rcases dp_pow_cases (dp_keyA m h) with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · left
    exact ⟨rfl, dp_ab_two (by exact_mod_cast (by linarith : ((a * b : ℕ) : ℤ) = 2))⟩
  · right
    have hab := dp_ab_three (by exact_mod_cast (by linarith : ((a * b : ℕ) : ℤ) = 3))
    refine ⟨rfl, ?_, hab⟩
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp only [Fin.prod_univ_one, Fin.sum_univ_one] at h
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact dp_five (m 0) _ (by norm_num [Pp]) (h.trans (congrArg Lc (by omega)))
    · exact dp_five (m 0) _ (by norm_num [Pp]) (h.trans (congrArg Lc (by omega)))

/-- The `B` case. -/
theorem dp_B {s n c p q : ℕ} (m : Fin s → ℕ) (_hm : ∀ j, 4 ≤ m j) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hn : n = 3 + ∑ j, m j + (p + c + q + 4))
    (h : Lc 3 * (∏ j, Lc (m j)) *
      (Lc (c + 3) * Pp p * Pp q + X * Lc (c + 2) * Pp (p - 1) * Pp (q - 1)) = Lc n) :
    s = 0 ∧ c = 0 ∧ p = 1 ∧ q = 1 := by
  subst hn
  rcases dp_pow_cases (dp_keyB m hp hq h) with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · have hpq : p * q = 1 := by
      have : ((p * q : ℕ) : ℤ) = 1 := by linarith
      exact_mod_cast this
    obtain ⟨rfl, rfl⟩ := mul_eq_one.mp hpq
    simp only [Fin.prod_univ_zero, Fin.sum_univ_zero, mul_one] at h
    exact ⟨rfl, dp_cB c _ (by omega) h, rfl, rfl⟩
  · exfalso
    generalize ((p * q : ℕ) : ℤ) = w at hw
    omega

end DiophLemmas
end OMA.P1810

namespace OMA.P1810
open Finset Classical Polynomial OMA.S_arxiv_1810_05317_c2

noncomputable section NonIsoSec

instance ni_decD (m : ℕ) : DecidableRel (dGraph m).Adj := by
  delta dGraph; infer_instance

instance ni_decO (m : ℕ) (L : List (ℕ × ℕ)) : DecidableRel (ofEdges m L).Adj := by
  delta ofEdges; infer_instance

instance ni_decE (a b : ℕ) : DecidableRel (eG a b).Adj := by
  delta eG; infer_instance

instance ni_decA (a b : ℕ) : DecidableRel (aG a b).Adj := by
  delta aG; infer_instance

instance ni_decB (c p q : ℕ) : DecidableRel (bG c p q).Adj := by
  delta bG; infer_instance

instance ni_decSum {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (G.Adj a b))
  | .inr a, .inr b => inferInstanceAs (Decidable (H.Adj a b))
  | .inl _, .inr _ => isFalse (by simp)
  | .inr _, .inl _ => isFalse (by simp)

section Inv
variable {n : ℕ}

/-- Degree, computed from a decidable adjacency. -/
def ni_dg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) : ℕ :=
  (univ.filter (G.Adj v)).card

/-- A list of vertex counts that are invariant under graph isomorphism. -/
def ni_inv (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List ℕ :=
  [(univ.filter fun v => ni_dg G v = 1).card,
   (univ.filter fun v => ni_dg G v = 3).card,
   (univ.filter fun v => ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b).card,
   (univ.filter fun v => ni_dg G v = 1 ∧ ∃ w, G.Adj v w ∧ ni_dg G w = 3).card,
   (univ.filter fun v => ni_dg G v = 2 ∧ ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
      ni_dg G a = 2 ∧ ni_dg G b = 2).card,
   (univ.filter fun v => ni_dg G v = 3 ∧ ∃ w, G.Adj v w ∧ ni_dg G w = 3).card]

variable {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]

lemma ni_dg_iso (φ : G ≃g H) (v : Fin n) : ni_dg H (φ v) = ni_dg G v := by
  unfold ni_dg
  refine (card_equiv φ.toEquiv (fun w => ?_)).symm
  simp only [mem_filter, mem_univ, true_and]
  exact φ.map_adj_iff.symm

lemma ni_cnt (φ : G ≃g H) (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ v, P v ↔ Q (φ v)) : (univ.filter P).card = (univ.filter Q).card :=
  card_equiv φ.toEquiv (fun v => by simpa using h v)

lemma ni_fw1 (φ : G ≃g H) {v : Fin n} (h : ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) :
    ∃ a b, H.Adj (φ v) a ∧ H.Adj (φ v) b ∧ H.Adj a b := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  exact ⟨φ a, φ b, φ.map_adj_iff.mpr h1, φ.map_adj_iff.mpr h2, φ.map_adj_iff.mpr h3⟩

lemma ni_fw2 (φ : G ≃g H) {v : Fin n} (k : ℕ) (h : ∃ w, G.Adj v w ∧ ni_dg G w = k) :
    ∃ w, H.Adj (φ v) w ∧ ni_dg H w = k := by
  obtain ⟨w, h1, h2⟩ := h
  exact ⟨φ w, φ.map_adj_iff.mpr h1, by rw [ni_dg_iso]; exact h2⟩

lemma ni_fw3 (φ : G ≃g H) {v : Fin n} (h : ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
      ni_dg G a = 2 ∧ ni_dg G b = 2) : ∃ a b, H.Adj (φ v) a ∧ H.Adj (φ v) b ∧ H.Adj a b ∧
      ni_dg H a = 2 ∧ ni_dg H b = 2 := by
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := h
  exact ⟨φ a, φ b, φ.map_adj_iff.mpr h1, φ.map_adj_iff.mpr h2, φ.map_adj_iff.mpr h3,
    by rw [ni_dg_iso]; exact h4, by rw [ni_dg_iso]; exact h5⟩

lemma ni_if1 (φ : G ≃g H) (v : Fin n) : (∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) ↔
    ∃ a b, H.Adj (φ v) a ∧ H.Adj (φ v) b ∧ H.Adj a b :=
  ⟨ni_fw1 φ, fun h => by have := ni_fw1 φ.symm h; rwa [RelIso.symm_apply_apply] at this⟩

lemma ni_if2 (φ : G ≃g H) (v : Fin n) (k : ℕ) : (∃ w, G.Adj v w ∧ ni_dg G w = k) ↔
    ∃ w, H.Adj (φ v) w ∧ ni_dg H w = k :=
  ⟨ni_fw2 φ k, fun h => by have := ni_fw2 φ.symm k h; rwa [RelIso.symm_apply_apply] at this⟩

lemma ni_if3 (φ : G ≃g H) (v : Fin n) : (∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
      ni_dg G a = 2 ∧ ni_dg G b = 2) ↔ ∃ a b, H.Adj (φ v) a ∧ H.Adj (φ v) b ∧ H.Adj a b ∧
      ni_dg H a = 2 ∧ ni_dg H b = 2 :=
  ⟨ni_fw3 φ, fun h => by have := ni_fw3 φ.symm h; rwa [RelIso.symm_apply_apply] at this⟩

lemma ni_inv_iso (φ : G ≃g H) : ni_inv G = ni_inv H := by
  unfold ni_inv
  simp only [List.cons.injEq]
  exact ⟨ni_cnt φ _ _ (fun v => by rw [ni_dg_iso]), ni_cnt φ _ _ (fun v => by rw [ni_dg_iso]),
    ni_cnt φ _ _ (fun v => ni_if1 φ v),
    ni_cnt φ _ _ (fun v => by rw [ni_dg_iso, ni_if2 φ v]),
    ni_cnt φ _ _ (fun v => by rw [ni_dg_iso, ni_if3 φ v]),
    ni_cnt φ _ _ (fun v => by rw [ni_dg_iso, ni_if2 φ v]), trivial⟩

lemma ni_ne (h : ni_inv G ≠ ni_inv H) : IsEmpty (G ≃g H) :=
  ⟨fun φ => h (ni_inv_iso φ)⟩

end Inv

theorem ni_9 : (SimpleGraph.cycleGraph 9 :: dGraph 9 :: extra9).Pairwise
    (fun G H => IsEmpty (G ≃g H)) := by
  simp only [extra9, List.pairwise_cons, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
    or_false, forall_eq, IsEmpty.forall_iff, List.Pairwise.nil, and_true, implies_true]
  and_intros
  all_goals apply ni_ne; decide +kernel

theorem ni_15 : (SimpleGraph.cycleGraph 15 :: dGraph 15 :: extra15).Pairwise
    (fun G H => IsEmpty (G ≃g H)) := by
  simp only [extra15, List.pairwise_cons, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
    or_false, forall_eq, IsEmpty.forall_iff, List.Pairwise.nil, and_true, implies_true]
  and_intros
  all_goals apply ni_ne; decide +kernel

/-! The cycle has no vertex with three distinct neighbours, the graph `dGraph` has one. -/

lemma ni_cyc_nb (m : ℕ) (u a : Fin (m + 2)) (h : (SimpleGraph.cycleGraph (m + 2)).Adj u a) :
    a = u + 1 ∨ a = u - 1 := by
  rw [SimpleGraph.cycleGraph_adj] at h
  rcases h with h | h
  · exact Or.inr (eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp h).symm)
  · exact Or.inl (sub_eq_iff_eq_add'.mp h)

lemma ni_cyc3 (m : ℕ) (u a b c : Fin (m + 2)) (ha : (SimpleGraph.cycleGraph (m + 2)).Adj u a)
    (hb : (SimpleGraph.cycleGraph (m + 2)).Adj u b) (hc : (SimpleGraph.cycleGraph (m + 2)).Adj u c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  rcases ni_cyc_nb m u a ha with rfl | rfl <;> rcases ni_cyc_nb m u b hb with rfl | rfl <;>
    rcases ni_cyc_nb m u c hc with rfl | rfl <;>
    first | exact hab rfl | exact hac rfl | exact hbc rfl

theorem ni_CD4 : ∀ n, 4 ≤ n → IsEmpty (SimpleGraph.cycleGraph n ≃g dGraph n) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  refine ⟨fun φ => ?_⟩
  have key : ∀ x y : Fin (m + 4), (dGraph (m + 4)).Adj x y →
      (SimpleGraph.cycleGraph (m + 2 + 2)).Adj (φ.symm x) (φ.symm y) :=
    fun x y h => φ.symm.map_adj_iff.mpr h
  have h0 : (dGraph (m + 4)).Adj ⟨2, by omega⟩ ⟨0, by omega⟩ := by
    simp [dGraph, SimpleGraph.fromRel_adj]
  have h1 : (dGraph (m + 4)).Adj ⟨2, by omega⟩ ⟨1, by omega⟩ := by
    simp [dGraph, SimpleGraph.fromRel_adj]
  have h3 : (dGraph (m + 4)).Adj ⟨2, by omega⟩ ⟨3, by omega⟩ := by
    simp [dGraph, SimpleGraph.fromRel_adj]
  have inj : ∀ x y : Fin (m + 4), x ≠ y → φ.symm x ≠ φ.symm y :=
    fun x y hxy h => hxy (φ.symm.injective h)
  exact ni_cyc3 (m + 2) _ _ _ _ (key _ _ h0) (key _ _ h1) (key _ _ h3)
    (inj _ _ (by simp)) (inj _ _ (by simp)) (inj _ _ (by simp))

theorem ni_CD : ∀ n, Odd n → 5 ≤ n → IsEmpty (SimpleGraph.cycleGraph n ≃g dGraph n) :=
  fun n _ hn => ni_CD4 n (by omega)

/-! Splitting off a union of components, and independence polynomials of sums. -/

/-- A graph with no edges between `U` and its complement is the sum of the two induced graphs. -/
def ni_split {V : Type} [Fintype V] (G : SimpleGraph V) (U : Finset V)
    (h : ∀ u ∈ U, ∀ v ∉ U, ¬ G.Adj u v) :
    G ≃g (G.induce (U : Set V) ⊕g G.induce ((Uᶜ : Finset V) : Set V)) where
  toFun x := if hx : x ∈ U then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, by simpa using hx⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv x := by by_cases hx : x ∈ U <;> simp [hx]
  right_inv y := by
    rcases y with ⟨y, hy⟩ | ⟨y, hy⟩
    · have hy' : y ∈ U := by simpa using hy
      simp [hy']
    · have hy' : y ∉ U := by simpa using hy
      simp [hy']
  map_rel_iff' := by
    intro a b
    by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp only [ha, hb, dite_true, dite_false,
      Equiv.coe_fn_mk, SimpleGraph.sum_adj_inl, SimpleGraph.sum_adj_inr, SimpleGraph.comap_adj]
    · simp
    · exact ⟨fun h' => by simp at h', fun h' => (h a ha b hb h').elim⟩
    · exact ⟨fun h' => by simp at h', fun h' => (h b hb a ha (G.adj_symm h')).elim⟩
    · simp

lemma ni_ind_map {V W : Type} (G : SimpleGraph V) (G' : SimpleGraph W)
    (f : V ↪ W) (hadj : ∀ u v, G'.Adj (f u) (f v) ↔ G.Adj u v) (S : Finset V) :
    IndepIn G' (S.map f) ↔ IndepIn G S := by
  simp [IndepIn, hadj]

lemma ni_ipU_map {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (G' : SimpleGraph W)
    (f : V ↪ W) (hadj : ∀ u v, G'.Adj (f u) (f v) ↔ G.Adj u v) (U : Finset V) :
    ipU G' (U.map f) = ipU G U := by
  unfold ipU
  have hs : (U.map f).powerset.filter (IndepIn G') =
      (U.powerset.filter (IndepIn G)).map (Finset.mapEmbedding f).toEmbedding := by
    ext T
    simp only [mem_filter, mem_powerset, mem_map, Finset.mapEmbedding_apply]
    constructor
    · rintro ⟨hT, hI⟩
      obtain ⟨S, hS, rfl⟩ := Finset.subset_map_iff.mp hT
      exact ⟨S, ⟨hS, (ni_ind_map G G' f hadj S).mp hI⟩, rfl⟩
    · rintro ⟨S, ⟨hS, hI⟩, rfl⟩
      exact ⟨Finset.map_subset_map.mpr hS, (ni_ind_map G G' f hadj S).mpr hI⟩
  rw [hs, Finset.sum_map]
  exact Finset.sum_congr rfl (fun S _ => by simp)

theorem ni_ip_sum {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    indepPoly (G ⊕g H) = indepPoly G * indepPoly H := by
  rw [indepPoly_eq_ipU, indepPoly_eq_ipU, indepPoly_eq_ipU,
    ← ni_ipU_map G (G ⊕g H) Function.Embedding.inl (fun u v => by simp) univ,
    ← ni_ipU_map H (G ⊕g H) Function.Embedding.inr (fun u v => by simp) univ,
    ← ipU_union _ _ _ (Finset.disjoint_left.mpr (by simp)) (by simp)]
  congr 1
  ext x
  cases x <;> simp

/-! The exceptional graphs as disjoint sums of models. -/

/-- Vertex bijection for member 0 of extra9. -/
def ni_e9a : Fin 9 ≃ Fin 3 ⊕ Fin 6 where
  toFun := ![.inl 0, .inl 1, .inl 2, .inr 1, .inr 2, .inr 5, .inr 0, .inr 3, .inr 4]
  invFun := Sum.elim ![0, 1, 2] ![6, 3, 4, 7, 8, 5]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by rintro (x | x) <;> fin_cases x <;> rfl

/-- Member 0 of extra9 as a disjoint sum. -/
def ni_i9a : ofEdges 9 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (3, 6), (4, 7), (7, 8)] ≃g
    SimpleGraph.cycleGraph 3 ⊕g aG 1 2 :=
  ⟨ni_e9a, by decide +kernel⟩

/-- Vertex bijection for member 1 of extra9. -/
def ni_e9b : Fin 9 ≃ Fin 3 ⊕ Fin 6 where
  toFun := ![.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]
  invFun := Sum.elim ![0, 1, 2] ![3, 4, 5, 6, 7, 8]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by rintro (x | x) <;> fin_cases x <;> rfl

/-- Member 1 of extra9 as a disjoint sum. -/
def ni_i9b : ofEdges 9 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (5, 6), (6, 3), (6, 7), (7, 8)] ≃g
    SimpleGraph.cycleGraph 3 ⊕g eG 1 2 :=
  ⟨ni_e9b, by decide +kernel⟩

/-- Vertex bijection for member 2 of extra9. -/
def ni_e9c : Fin 9 ≃ Fin 3 ⊕ Fin 6 where
  toFun := ![.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]
  invFun := Sum.elim ![0, 1, 2] ![3, 4, 5, 6, 7, 8]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by rintro (x | x) <;> fin_cases x <;> rfl

/-- Member 2 of extra9 as a disjoint sum. -/
def ni_i9c : ofEdges 9 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (5, 6), (6, 7), (7, 3), (7, 8)] ≃g
    SimpleGraph.cycleGraph 3 ⊕g eG 2 1 :=
  ⟨ni_e9c, by decide +kernel⟩

/-- Vertex bijection for member 3 of extra9. -/
def ni_e9d : Fin 9 ≃ Fin 3 ⊕ Fin 6 where
  toFun := ![.inl 0, .inl 1, .inl 2, .inr 3, .inr 4, .inr 2, .inr 1, .inr 0, .inr 5]
  invFun := Sum.elim ![0, 1, 2] ![7, 6, 5, 3, 4, 8]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by rintro (x | x) <;> fin_cases x <;> rfl

/-- Member 3 of extra9 as a disjoint sum. -/
def ni_i9d : ofEdges 9 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (5, 6), (6, 7), (6, 8)] ≃g
    SimpleGraph.cycleGraph 3 ⊕g bG 0 1 1 :=
  ⟨ni_e9d, by decide +kernel⟩

/-- Vertex bijection for member 0 of extra15. -/
def ni_e15a : Fin 15 ≃ (Fin 3 ⊕ Fin 5) ⊕ Fin 7 where
  toFun := ![.inl (.inl 0), .inl (.inl 1), .inl (.inl 2), .inl (.inr 0), .inl (.inr 1),
    .inl (.inr 2), .inl (.inr 3), .inl (.inr 4), .inr 1, .inr 2,
    .inr 6, .inr 0, .inr 3, .inr 4, .inr 5]
  invFun := Sum.elim (Sum.elim ![0, 1, 2] ![3, 4, 5, 6, 7]) ![11, 8, 9, 12, 13, 14, 10]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by rintro ((x | x) | x) <;> fin_cases x <;> rfl

/-- Member 0 of extra15 as a disjoint sum. -/
def ni_i15a : ofEdges 15 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (5, 6), (6, 7), (7, 3),
    (8, 9), (9, 10), (8, 10), (8, 11), (9, 12), (12, 13), (13, 14)] ≃g
    SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 5 ⊕g aG 1 3 :=
  ⟨ni_e15a, by decide +kernel⟩

/-- Vertex bijection for member 1 of extra15. -/
def ni_e15b : Fin 15 ≃ (Fin 3 ⊕ Fin 5) ⊕ Fin 7 where
  toFun := ![.inl (.inl 0), .inl (.inl 1), .inl (.inl 2), .inl (.inr 0), .inl (.inr 1),
    .inl (.inr 2), .inl (.inr 3), .inl (.inr 4), .inr 1, .inr 2,
    .inr 6, .inr 0, .inr 3, .inr 4, .inr 5]
  invFun := Sum.elim (Sum.elim ![0, 1, 2] ![3, 4, 5, 6, 7]) ![11, 8, 9, 12, 13, 14, 10]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by rintro ((x | x) | x) <;> fin_cases x <;> rfl

/-- Member 1 of extra15 as a disjoint sum. -/
def ni_i15b : ofEdges 15 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (5, 6), (6, 7),
    (8, 9), (9, 10), (8, 10), (8, 11), (9, 12), (12, 13), (13, 14)] ≃g
    SimpleGraph.cycleGraph 3 ⊕g eG 0 2 ⊕g aG 1 3 :=
  ⟨ni_e15b, by decide +kernel⟩

/-- Vertex bijection for member 2 of extra15. -/
def ni_e15c : Fin 15 ≃ (Fin 3 ⊕ Fin 5) ⊕ Fin 7 where
  toFun := ![.inl (.inl 0), .inl (.inl 1), .inl (.inl 2), .inl (.inr 0), .inl (.inr 1),
    .inl (.inr 2), .inl (.inr 3), .inl (.inr 4), .inr 0, .inr 1,
    .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]
  invFun := Sum.elim (Sum.elim ![0, 1, 2] ![3, 4, 5, 6, 7]) ![8, 9, 10, 11, 12, 13, 14]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by rintro ((x | x) | x) <;> fin_cases x <;> rfl

/-- Member 2 of extra15 as a disjoint sum. -/
def ni_i15c : ofEdges 15 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (5, 6), (6, 7), (7, 3),
    (8, 9), (9, 10), (10, 11), (11, 8), (11, 12), (12, 13), (13, 14)] ≃g
    SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 5 ⊕g eG 1 3 :=
  ⟨ni_e15c, by decide +kernel⟩

/-- Vertex bijection for member 3 of extra15. -/
def ni_e15d : Fin 15 ≃ (Fin 3 ⊕ Fin 5) ⊕ Fin 7 where
  toFun := ![.inl (.inl 0), .inl (.inl 1), .inl (.inl 2), .inl (.inr 0), .inl (.inr 1),
    .inl (.inr 2), .inl (.inr 3), .inl (.inr 4), .inr 0, .inr 1,
    .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]
  invFun := Sum.elim (Sum.elim ![0, 1, 2] ![3, 4, 5, 6, 7]) ![8, 9, 10, 11, 12, 13, 14]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by rintro ((x | x) | x) <;> fin_cases x <;> rfl

/-- Member 3 of extra15 as a disjoint sum. -/
def ni_i15d : ofEdges 15 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (5, 6), (6, 7),
    (8, 9), (9, 10), (10, 11), (11, 8), (11, 12), (12, 13), (13, 14)] ≃g
    SimpleGraph.cycleGraph 3 ⊕g eG 0 2 ⊕g eG 1 3 :=
  ⟨ni_e15d, by decide +kernel⟩

/-- Vertex bijection for member 4 of extra15. -/
def ni_e15e : Fin 15 ≃ (Fin 3 ⊕ Fin 5) ⊕ Fin 7 where
  toFun := ![.inl (.inl 0), .inl (.inl 1), .inl (.inl 2), .inl (.inr 0), .inl (.inr 1),
    .inl (.inr 2), .inl (.inr 3), .inl (.inr 4), .inr 0, .inr 1,
    .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]
  invFun := Sum.elim (Sum.elim ![0, 1, 2] ![3, 4, 5, 6, 7]) ![8, 9, 10, 11, 12, 13, 14]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by rintro ((x | x) | x) <;> fin_cases x <;> rfl

/-- Member 4 of extra15 as a disjoint sum. -/
def ni_i15e : ofEdges 15 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (5, 6), (6, 7), (7, 3),
    (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 8), (13, 14)] ≃g
    SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 5 ⊕g eG 3 1 :=
  ⟨ni_e15e, by decide +kernel⟩

/-- Vertex bijection for member 5 of extra15. -/
def ni_e15f : Fin 15 ≃ (Fin 3 ⊕ Fin 5) ⊕ Fin 7 where
  toFun := ![.inl (.inl 0), .inl (.inl 1), .inl (.inl 2), .inl (.inr 0), .inl (.inr 1),
    .inl (.inr 2), .inl (.inr 3), .inl (.inr 4), .inr 0, .inr 1,
    .inr 2, .inr 3, .inr 4, .inr 5, .inr 6]
  invFun := Sum.elim (Sum.elim ![0, 1, 2] ![3, 4, 5, 6, 7]) ![8, 9, 10, 11, 12, 13, 14]
  left_inv := by intro x; fin_cases x <;> rfl
  right_inv := by rintro ((x | x) | x) <;> fin_cases x <;> rfl

/-- Member 5 of extra15 as a disjoint sum. -/
def ni_i15f : ofEdges 15 [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5), (5, 6), (6, 7),
    (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 8), (13, 14)] ≃g
    SimpleGraph.cycleGraph 3 ⊕g eG 0 2 ⊕g eG 3 1 :=
  ⟨ni_e15f, by decide +kernel⟩

theorem ni_m9 : (∃ H ∈ extra9, Nonempty (H ≃g SimpleGraph.cycleGraph 3 ⊕g aG 1 2)) ∧
    (∃ H ∈ extra9, Nonempty (H ≃g SimpleGraph.cycleGraph 3 ⊕g eG 1 2)) ∧
    (∃ H ∈ extra9, Nonempty (H ≃g SimpleGraph.cycleGraph 3 ⊕g eG 2 1)) ∧
    (∃ H ∈ extra9, Nonempty (H ≃g SimpleGraph.cycleGraph 3 ⊕g bG 0 1 1)) :=
  ⟨⟨_, by simp [extra9], ⟨ni_i9a⟩⟩, ⟨_, by simp [extra9], ⟨ni_i9b⟩⟩,
    ⟨_, by simp [extra9], ⟨ni_i9c⟩⟩, ⟨_, by simp [extra9], ⟨ni_i9d⟩⟩⟩

theorem ni_m15 :
    (∃ H ∈ extra15, Nonempty (H ≃g
      SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 5 ⊕g aG 1 3)) ∧
    (∃ H ∈ extra15, Nonempty (H ≃g SimpleGraph.cycleGraph 3 ⊕g eG 0 2 ⊕g aG 1 3)) ∧
    (∃ H ∈ extra15, Nonempty (H ≃g
      SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 5 ⊕g eG 1 3)) ∧
    (∃ H ∈ extra15, Nonempty (H ≃g SimpleGraph.cycleGraph 3 ⊕g eG 0 2 ⊕g eG 1 3)) ∧
    (∃ H ∈ extra15, Nonempty (H ≃g
      SimpleGraph.cycleGraph 3 ⊕g SimpleGraph.cycleGraph 5 ⊕g eG 3 1)) ∧
    (∃ H ∈ extra15, Nonempty (H ≃g SimpleGraph.cycleGraph 3 ⊕g eG 0 2 ⊕g eG 3 1)) :=
  ⟨⟨_, by simp [extra15], ⟨ni_i15a⟩⟩, ⟨_, by simp [extra15], ⟨ni_i15b⟩⟩,
    ⟨_, by simp [extra15], ⟨ni_i15c⟩⟩, ⟨_, by simp [extra15], ⟨ni_i15d⟩⟩,
    ⟨_, by simp [extra15], ⟨ni_i15e⟩⟩, ⟨_, by simp [extra15], ⟨ni_i15f⟩⟩⟩

/-! Independence polynomials of the exceptional graphs. -/

theorem ni_poly9 : ∀ H ∈ extra9, indepPoly H = Lc 9 := by
  intro H hH
  simp only [extra9, List.mem_cons, List.not_mem_nil, or_false] at hH
  have h3 := pm_cycle 3 (by norm_num)
  rcases hH with rfl | rfl | rfl | rfl
  · rw [← ipU_iso ni_i9a, ni_ip_sum, h3, pm_aG]
    simp only [Nat.reduceSub, Nat.reduceAdd]; simp only [Lc, Pp, map_ofNat]; ring
  · rw [← ipU_iso ni_i9b, ni_ip_sum, h3, pm_eG 1 2 (by norm_num)]
    simp only [Nat.reduceSub, Nat.reduceAdd]; simp only [Lc, Pp, map_ofNat]; ring
  · rw [← ipU_iso ni_i9c, ni_ip_sum, h3, pm_eG 2 1 (by norm_num)]
    simp only [Nat.reduceSub, Nat.reduceAdd]; simp only [Lc, Pp, map_ofNat]; ring
  · rw [← ipU_iso ni_i9d, ni_ip_sum, h3, pm_bG 0 1 1 (by norm_num) (by norm_num)]
    simp only [Nat.reduceSub, Nat.reduceAdd]; simp only [Lc, Pp, map_ofNat]; ring

theorem ni_poly15 : ∀ H ∈ extra15, indepPoly H = Lc 15 := by
  intro H hH
  simp only [extra15, List.mem_cons, List.not_mem_nil, or_false] at hH
  have h3 := pm_cycle 3 (by norm_num)
  have h5 := pm_cycle 5 (by norm_num)
  have d5 := pm_eG0 2
  rcases hH with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [← ipU_iso ni_i15a, ni_ip_sum, ni_ip_sum, h3, h5, pm_aG]
    simp only [Nat.reduceSub, Nat.reduceAdd]; simp only [Lc, Pp, map_ofNat]; ring
  · rw [← ipU_iso ni_i15b, ni_ip_sum, ni_ip_sum, h3, d5, pm_aG]
    simp only [Nat.reduceSub, Nat.reduceAdd]; simp only [Lc, Pp, map_ofNat]; ring
  · rw [← ipU_iso ni_i15c, ni_ip_sum, ni_ip_sum, h3, h5, pm_eG 1 3 (by norm_num)]
    simp only [Nat.reduceSub, Nat.reduceAdd]; simp only [Lc, Pp, map_ofNat]; ring
  · rw [← ipU_iso ni_i15d, ni_ip_sum, ni_ip_sum, h3, d5, pm_eG 1 3 (by norm_num)]
    simp only [Nat.reduceSub, Nat.reduceAdd]; simp only [Lc, Pp, map_ofNat]; ring
  · rw [← ipU_iso ni_i15e, ni_ip_sum, ni_ip_sum, h3, h5, pm_eG 3 1 (by norm_num)]
    simp only [Nat.reduceSub, Nat.reduceAdd]; simp only [Lc, Pp, map_ofNat]; ring
  · rw [← ipU_iso ni_i15f, ni_ip_sum, ni_ip_sum, h3, d5, pm_eG 3 1 (by norm_num)]
    simp only [Nat.reduceSub, Nat.reduceAdd]; simp only [Lc, Pp, map_ofNat]; ring

end NonIsoSec

end OMA.P1810

namespace OMA.P1810
open Finset Classical Polynomial OMA.S_arxiv_1810_05317_c2

noncomputable section FinStub

/-- The graph of a component, induced on the finset of its vertices. -/
abbrev fcG {V : Type} [Fintype V] (G : SimpleGraph V) (c : G.ConnectedComponent) :
    SimpleGraph ((c.supp.toFinset : Finset V) : Set V) :=
  G.induce ((c.supp.toFinset : Finset V) : Set V)

/-- Defect of a graph: sum of C(d-1,2) over vertices minus the number of triangles. -/
def fq {W : Type} [Fintype W] (H : SimpleGraph W) : ℤ :=
  (∑ v, (((H.degree v - 1).choose 2 : ℕ) : ℤ)) - (#(H.cliqueFinset 3) : ℤ)

end FinStub
end OMA.P1810

namespace OMA.P1810
open Finset Classical Polynomial OMA.S_arxiv_1810_05317_c2

noncomputable section FinA

/-- Induced graphs on equal sets are isomorphic. -/
def fa_setIso {V : Type} (G : SimpleGraph V) {s t : Set V} (h : s = t) :
    G.induce s ≃g G.induce t where
  toEquiv := Equiv.setCongr h
  map_rel_iff' := Iff.rfl

lemma fa_mem {V : Type} [Fintype V] (G : SimpleGraph V) (c : G.ConnectedComponent) (x : V) :
    x ∈ ((c.supp.toFinset : Finset V) : Set V) ↔ G.connectedComponentMk x = c := by
  simp [SimpleGraph.ConnectedComponent.mem_supp_iff]

theorem fa_conn {V : Type} [Fintype V] (G : SimpleGraph V) (c : G.ConnectedComponent) :
    (fcG G c).Connected :=
  (fa_setIso G (Set.coe_toFinset c.supp).symm).connected_iff.1 c.connected_toSimpleGraph

theorem fa_prod {V : Type} [Fintype V] (G : SimpleGraph V) :
    indepPoly G = ∏ c : G.ConnectedComponent, indepPoly (fcG G c) := by
  rw [indepPoly_prod_comp]
  exact Finset.prod_congr rfl fun c _ => (indepPoly_induce G _).symm

theorem fa_tri_iso {W W' : Type} [Fintype W] [Fintype W'] {H : SimpleGraph W}
    {H' : SimpleGraph W'} (e : H ≃g H') : #(H.cliqueFinset 3) = #(H'.cliqueFinset 3) := by
  have hm : H.map e.toEquiv.toEmbedding = H' := by
    ext x y
    simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨a, b, hab, rfl, rfl⟩
      exact (e.map_adj_iff).2 hab
    · intro hxy
      refine ⟨e.symm x, e.symm y, ?_, by simp, by simp⟩
      have := (e.symm.map_adj_iff (v := x) (w := y)).2 hxy
      exact this
  have h2 := congrArg Finset.card (SimpleGraph.cliqueFinset_map_of_equiv H e.toEquiv 3)
  rw [card_map] at h2
  rw [← h2]
  have hm2 : SimpleGraph.map (⇑e.toEquiv) H = H' := hm
  congr 1
  convert rfl
  exact hm2.symm

lemma fa_noadj {V : Type} [Fintype V] (G : SimpleGraph V) (c d : G.ConnectedComponent)
    (hcd : c ≠ d) (u v : V) (hu : G.connectedComponentMk u = c)
    (hv : G.connectedComponentMk v = d) : ¬ G.Adj u v := by
  intro h
  apply hcd
  rw [← hu, ← hv]
  exact SimpleGraph.ConnectedComponent.eq.2 h.reachable

/-- Splitting an induced graph along two parts with no edges between them. -/
def fa_sp {V : Type} (G : SimpleGraph V) (S s t : Set V)
    (hS : ∀ x, x ∈ S ↔ x ∈ s ∨ x ∈ t) (hd : ∀ x, x ∈ s → x ∉ t)
    (hadj : ∀ u ∈ s, ∀ v ∈ t, ¬ G.Adj u v) :
    G.induce S ≃g (G.induce s ⊕g G.induce t) where
  toFun x := if hx : x.1 ∈ s then Sum.inl ⟨x.1, hx⟩
    else Sum.inr ⟨x.1, ((hS x.1).1 x.2).resolve_left hx⟩
  invFun := Sum.elim (fun y => ⟨y.1, (hS _).2 (Or.inl y.2)⟩)
    (fun y => ⟨y.1, (hS _).2 (Or.inr y.2)⟩)
  left_inv x := by
    by_cases hx : x.1 ∈ s <;> simp [hx]
  right_inv y := by
    rcases y with ⟨y, hy⟩ | ⟨y, hy⟩
    · simp [hy]
    · simp [hd y |>.mt (not_not.2 hy)]
  map_rel_iff' := by
    intro a b
    by_cases ha : a.1 ∈ s <;> by_cases hb : b.1 ∈ s <;>
      simp only [ha, hb, dite_true, dite_false, Equiv.coe_fn_mk, SimpleGraph.sum_adj_inl,
        SimpleGraph.sum_adj_inr, SimpleGraph.comap_adj]
    · simp
    · refine ⟨fun h' => by simp at h', fun h' => (hadj a.1 ha b.1 ?_ h').elim⟩
      exact ((hS b.1).1 b.2).resolve_left hb
    · refine ⟨fun h' => by simp at h', fun h' => (hadj b.1 hb a.1 ?_ (G.adj_symm h')).elim⟩
      exact ((hS a.1).1 a.2).resolve_left ha
    · simp

theorem fa_one {V : Type} [Fintype V] (G : SimpleGraph V) (c : G.ConnectedComponent)
    (h : ∀ d : G.ConnectedComponent, d = c) : Nonempty (G ≃g fcG G c) := by
  have hu : (Set.univ : Set V) = ((c.supp.toFinset : Finset V) : Set V) := by
    ext x
    rw [fa_mem]
    simp [h (G.connectedComponentMk x)]
  exact ⟨G.induceUnivIso.symm.trans (fa_setIso G hu)⟩

theorem fa_two {V : Type} [Fintype V] (G : SimpleGraph V) (c d : G.ConnectedComponent)
    (hcd : c ≠ d) (h : ∀ e : G.ConnectedComponent, e = c ∨ e = d) :
    Nonempty (G ≃g (fcG G c ⊕g fcG G d)) := by
  refine ⟨G.induceUnivIso.symm.trans (fa_sp G _ _ _ ?_ ?_ ?_)⟩
  · intro x
    simp only [Set.mem_univ, true_iff, fa_mem]
    exact h _
  · intro x hx hx'
    rw [fa_mem] at hx hx'
    exact hcd (hx.symm.trans hx')
  · intro u hu v hv
    rw [fa_mem] at hu hv
    exact fa_noadj G c d hcd u v hu hv

theorem fa_three {V : Type} [Fintype V] (G : SimpleGraph V) (c d e : G.ConnectedComponent)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h : ∀ x : G.ConnectedComponent, x = c ∨ x = d ∨ x = e) :
    Nonempty (G ≃g ((fcG G c ⊕g fcG G d) ⊕g fcG G e)) := by
  let S : Set V := {x | G.connectedComponentMk x = c ∨ G.connectedComponentMk x = d}
  have e1 : G.induce S ≃g (fcG G c ⊕g fcG G d) := by
    refine fa_sp G _ _ _ ?_ ?_ ?_
    · intro x
      simp only [fa_mem]
      rfl
    · intro x hx hx'
      rw [fa_mem] at hx hx'
      exact hcd (hx.symm.trans hx')
    · intro u hu v hv
      rw [fa_mem] at hu hv
      exact fa_noadj G c d hcd u v hu hv
  have e2 : G.induce Set.univ ≃g (G.induce S ⊕g fcG G e) := by
    refine fa_sp G _ _ _ ?_ ?_ ?_
    · intro x
      simp only [Set.mem_univ, true_iff, fa_mem]
      rcases h (G.connectedComponentMk x) with hx | hx | hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
    · intro x hx hx'
      rw [fa_mem] at hx'
      rcases hx with hx | hx
      · exact hce (hx.symm.trans hx')
      · exact hde (hx.symm.trans hx')
    · intro u hu v hv
      rw [fa_mem] at hv
      rcases hu with hu | hu
      · exact fa_noadj G c e hce u v hu hv
      · exact fa_noadj G d e hde u v hu hv
  exact ⟨(G.induceUnivIso.symm.trans e2).trans (e1.sumCongr SimpleGraph.Iso.refl)⟩

/-- `eG 0 b` is the graph `D_{b+3}`. -/
def fa_eD (b : ℕ) : eG 0 b ≃g dGraph (b + 3) where
  toEquiv := finCongr (by omega)
  map_rel_iff' := by
    intro u v
    simp only [eG, dGraph, SimpleGraph.fromRel_adj, finCongr_apply, ne_eq, Fin.ext_iff,
      Fin.val_cast]
    omega

end FinA
end OMA.P1810

namespace OMA.P1810
open Finset Classical Polynomial OMA.S_arxiv_1810_05317_c2

noncomputable section FinB

/-- The cubic functional `3 c3 - 3 c1 c2 + c1^3`, additive under products. -/
def fbF (P : ℕ[X]) : ℤ :=
  3 * (P.coeff 3 : ℤ) - 3 * (P.coeff 1 : ℤ) * (P.coeff 2 : ℤ) + (P.coeff 1 : ℤ) ^ 3

lemma fb_ch2 (v : ℕ) : 2 * v.choose 2 + v = v * v := by
  induction v with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    ring_nf
    ring_nf at ih
    omega

lemma fb_ch2z (v : ℕ) : (2 * (v.choose 2 : ℤ)) = (v : ℤ) * ((v : ℤ) - 1) := by
  have h := fb_ch2 v
  have h' : ((2 * v.choose 2 + v : ℕ) : ℤ) = ((v * v : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  linear_combination h'

lemma fb_ch3z (v : ℕ) :
    (6 * (v.choose 3 : ℤ)) = (v : ℤ) * ((v : ℤ) - 1) * ((v : ℤ) - 2) := by
  induction v with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    push_cast
    linear_combination ih + 3 * fb_ch2z k

lemma fb_mul0 (P Q : ℕ[X]) : (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by
  simp [coeff_mul]

lemma fb_mul1 (P Q : ℕ[X]) :
    (P * Q).coeff 1 = P.coeff 0 * Q.coeff 1 + P.coeff 1 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma fb_mul2 (P Q : ℕ[X]) :
    (P * Q).coeff 2 = P.coeff 0 * Q.coeff 2 + P.coeff 1 * Q.coeff 1 + P.coeff 2 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma fb_mul3 (P Q : ℕ[X]) :
    (P * Q).coeff 3 = P.coeff 0 * Q.coeff 3 + P.coeff 1 * Q.coeff 2 + P.coeff 2 * Q.coeff 1 +
      P.coeff 3 * Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

lemma fb_Fmul (P Q : ℕ[X]) (hP : P.coeff 0 = 1) (hQ : Q.coeff 0 = 1) :
    fbF (P * Q) = fbF P + fbF Q := by
  unfold fbF
  rw [fb_mul1, fb_mul2, fb_mul3, hP, hQ]
  push_cast
  ring

lemma fb_prodF {ι : Type} (s : Finset ι) (f : ι → ℕ[X]) (h0 : ∀ i ∈ s, (f i).coeff 0 = 1) :
    (∏ i ∈ s, f i).coeff 0 = 1 ∧ fbF (∏ i ∈ s, f i) = ∑ i ∈ s, fbF (f i) ∧
      (∏ i ∈ s, f i).coeff 1 = ∑ i ∈ s, (f i).coeff 1 := by
  induction s using Finset.induction_on with
  | empty => simp [fbF, coeff_one]
  | insert a s ha ih =>
    have h0' : ∀ i ∈ s, (f i).coeff 0 = 1 := fun i hi => h0 i (mem_insert_of_mem hi)
    obtain ⟨i0, iF, i1⟩ := ih h0'
    have hfa := h0 a (mem_insert_self a s)
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    refine ⟨?_, ?_, ?_⟩
    · rw [fb_mul0, hfa, i0]
    · rw [fb_Fmul _ _ hfa i0, iF]
    · rw [fb_mul1, hfa, i0, i1]
      ring

lemma fb_c0 {W : Type} [Fintype W] (H : SimpleGraph W) : (indepPoly H).coeff 0 = 1 := by
  rw [ct_coeff_sum]
  simp only [powersetCard_zero, sum_singleton]
  rw [if_pos]
  intro u hu
  simp at hu

theorem fb_e {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) {W : Type} [Fintype W] (H : SimpleGraph W)
    (q : ℕ[X]) (h : indepPoly H * q = Lc n) : #H.edgeFinset = Fintype.card W := by
  have hu := al_unicyc hn h3 (indepPoly H) q h (fb_c0 H)
  rw [ct_c1] at hu
  have h2 := ct_c2 H
  have h4 := fb_ch2 (Fintype.card W)
  rw [sq] at hu
  generalize Fintype.card W * Fintype.card W = w at *
  omega

lemma fb_Lc (n : ℕ) (hn : 4 ≤ n) : fbF (Lc n) = 10 * (n : ℤ) := by
  have h1 := ct_L1 n (by omega)
  have h2 := ct_L2 n (by omega)
  have h3 := ct_L3 n hn
  unfold fbF
  rw [h1]
  have h2' : ((2 * (Lc n).coeff 2 + 3 * n : ℕ) : ℤ) = ((n ^ 2 : ℕ) : ℤ) := by rw [h2]
  have h3' : ((6 * (Lc n).coeff 3 + 9 * n ^ 2 : ℕ) : ℤ) = ((n ^ 3 + 20 * n : ℕ) : ℤ) := by
    rw [h3]
  push_cast at h2' h3'
  have key : 2 * (3 * ((Lc n).coeff 3 : ℤ) - 3 * (n : ℤ) * ((Lc n).coeff 2 : ℤ) + (n : ℤ) ^ 3) =
      2 * (10 * (n : ℤ)) := by
    linear_combination h3' - 3 * (n : ℤ) * h2'
  linarith

lemma fb_pascal (d : ℕ) : d.choose 2 = (d - 1).choose 2 + (d - 1) := by
  cases d with
  | zero => simp
  | succ k =>
    have h : (k + 1).choose 2 = k + k.choose 2 := by
      simpa using Nat.choose_succ_succ' k 1
    simp only [Nat.add_sub_cancel]
    rw [h]
    omega

lemma fb_comp {W : Type} [Fintype W] (H : SimpleGraph W) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card W) :
    fbF (indepPoly H) = 10 * (Fintype.card W : ℤ) + 3 * fq H := by
  have hv3 : 3 ≤ Fintype.card W := st_card3 H hc he
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : ∀ w, 0 < H.degree w := fun w => hc.preconnected.degree_pos_of_nontrivial w
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hD : ∑ w, (H.degree w).choose 2 =
      ∑ w, (H.degree w - 1).choose 2 + ∑ w, (H.degree w - 1) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun w _ => fb_pascal _
  have hR : ∑ w, (H.degree w - 1) + Fintype.card W = ∑ w, H.degree w := by
    rw [← card_univ, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => Nat.sub_add_cancel (hpos w)
  have c1 := ct_c1 H
  have c2 := ct_c2 H
  have c3 := ct_c3 H
  unfold fbF fq
  rw [c1]
  set v := Fintype.card W with hv
  set D := ∑ w, (H.degree w).choose 2
  set S := ∑ w, (H.degree w - 1).choose 2
  set R := ∑ w, (H.degree w - 1)
  set T := #(H.cliqueFinset 3)
  rw [he] at c2 c3 hsum
  have E1 : (((indepPoly H).coeff 3 : ℕ) : ℤ) + (v : ℤ) * ((v : ℤ) - 2) + (T : ℤ) =
      (v.choose 3 : ℤ) + (D : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) c3
    push_cast [Nat.cast_sub (show 2 ≤ v by omega)] at this
    linarith
  have E2 : (((indepPoly H).coeff 2 : ℕ) : ℤ) + (v : ℤ) = (v.choose 2 : ℤ) := by
    exact_mod_cast c2
  have E3 : (D : ℤ) = (S : ℤ) + (R : ℤ) := by exact_mod_cast hD
  have E4 : (R : ℤ) + (v : ℤ) = 2 * (v : ℤ) := by
    have : R + v = 2 * v := by rw [hR, hsum]
    exact_mod_cast this
  have E5 := fb_ch2z v
  have E6 := fb_ch3z v
  have key : 2 * (3 * (((indepPoly H).coeff 3 : ℕ) : ℤ) - 3 * (v : ℤ) * (((indepPoly H).coeff 2 : ℕ) : ℤ)
      + (v : ℤ) ^ 3) = 2 * (10 * (v : ℤ) + 3 * ((S : ℤ) - (T : ℤ))) := by
    linear_combination 6 * E1 - 6 * (v : ℤ) * E2 + 6 * E3 + 6 * E4 + E6 - 3 * (v : ℤ) * E5
  rw [← Nat.cast_sum]
  linarith

theorem fb_prod {V : Type} [Fintype V] (G : SimpleGraph V) :
    indepPoly G = ∏ c : G.ConnectedComponent, indepPoly (fcG G c) := by
  rw [indepPoly_prod_comp]
  exact prod_congr rfl fun c _ => (indepPoly_induce G c.supp.toFinset).symm

theorem fb_conn {V : Type} [Fintype V] (G : SimpleGraph V) (c : G.ConnectedComponent) :
    (fcG G c).Connected := by
  have h : ((c.supp.toFinset : Finset V) : Set V) = c.supp := Set.coe_toFinset _
  show (G.induce ((c.supp.toFinset : Finset V) : Set V)).Connected
  rw [h]
  exact c.connected_toSimpleGraph

theorem fb_sum {V : Type} [Fintype V] {n : ℕ} (hn : Odd n) (h4 : 4 ≤ n) (G : SimpleGraph V)
    (hG : indepPoly G = Lc n) : ∑ c : G.ConnectedComponent, fq (fcG G c) = 0 := by
  have hP := fb_prod G
  have he : ∀ c : G.ConnectedComponent,
      #(fcG G c).edgeFinset = Fintype.card ((c.supp.toFinset : Finset V) : Set V) := by
    intro c
    refine fb_e hn (by omega) (fcG G c)
      (∏ d ∈ univ.erase c, indepPoly (fcG G d)) ?_
    have hm := Finset.mul_prod_erase univ (fun d => indepPoly (fcG G d)) (mem_univ c)
    rw [hm, ← hP, hG]
  have hcomp : ∀ c : G.ConnectedComponent, fbF (indepPoly (fcG G c)) =
      10 * (Fintype.card ((c.supp.toFinset : Finset V) : Set V) : ℤ) + 3 * fq (fcG G c) :=
    fun c => fb_comp (fcG G c) (fb_conn G c) (he c)
  obtain ⟨-, hF, h1⟩ := fb_prodF (univ : Finset G.ConnectedComponent)
    (fun c => indepPoly (fcG G c)) (fun c _ => fb_c0 _)
  rw [← hP, hG, fb_Lc n h4] at hF
  rw [← hP, hG, ct_L1 n (by omega)] at h1
  simp only [ct_c1] at h1
  rw [sum_congr rfl fun c _ => hcomp c, sum_add_distrib, ← mul_sum, ← mul_sum] at hF
  have h1' : (n : ℤ) = ∑ c : G.ConnectedComponent,
      (Fintype.card ((c.supp.toFinset : Finset V) : Set V) : ℤ) := by
    rw [h1]; push_cast; rfl
  rw [← h1'] at hF
  linarith

end FinB
end OMA.P1810

namespace OMA.P1810
open Finset Classical Polynomial OMA.S_arxiv_1810_05317_c2

noncomputable section FinZ

lemma fz_L3 : Lc 3 = 1 + 3 * X := by
  rw [Lc_succ_succ, Lc_succ_succ]
  simp only [Lc, map_ofNat]
  ring

lemma fz_deg3 {W : Type} [Fintype W] (H : SimpleGraph W) (h : ∀ v, H.degree v ≤ 3) :
    ∑ v, (H.degree v - 1).choose 2 = #(univ.filter fun v => H.degree v = 3) := by
  rw [card_filter]
  refine sum_congr rfl fun v _ => ?_
  have hv := h v
  generalize H.degree v = d at hv ⊢
  interval_cases d <;> simp

lemma fz_degle {W : Type} [Fintype W] (H : SimpleGraph W)
    (hD : ∑ v, (H.degree v - 1).choose 2 ≤ 2) : ∀ v, H.degree v ≤ 3 := by
  intro v
  by_contra hv
  have h1 : (H.degree v - 1).choose 2 ≤ ∑ w, (H.degree w - 1).choose 2 :=
    single_le_sum (f := fun w => (H.degree w - 1).choose 2) (fun _ _ => Nat.zero_le _)
      (mem_univ v)
  have h2 : (3 : ℕ).choose 2 ≤ (H.degree v - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
  simp at h2
  omega

lemma fz_nonneg {W : Type} [Fintype W] (H : SimpleGraph W) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card W) (h3 : Fintype.card W ≠ 3) :
    #(H.cliqueFinset 3) ≤ ∑ v, (H.degree v - 1).choose 2 := by
  have hT := st_tri_le_one H hc he
  rcases Nat.eq_zero_or_pos #(H.cliqueFinset 3) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  by_cases hd : ∃ v, 3 ≤ H.degree v
  · obtain ⟨v, hv⟩ := hd
    have h1 : (H.degree v - 1).choose 2 ≤ ∑ w, (H.degree w - 1).choose 2 :=
      single_le_sum (f := fun w => (H.degree w - 1).choose 2) (fun _ _ => Nat.zero_le _)
        (mem_univ v)
    have h2 : (2 : ℕ).choose 2 ≤ (H.degree v - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
    simp at h2
    omega
  · push Not at hd
    obtain ⟨v, hv⟩ := st_tri_deg H hc (fun v => by have := hd v; omega) hpos h3
    have := hd v
    omega

lemma fz_fq {W : Type} [Fintype W] (H : SimpleGraph W) :
    fq H = ((∑ v, (H.degree v - 1).choose 2 : ℕ) : ℤ) - (#(H.cliqueFinset 3) : ℤ) := by
  simp [fq]

lemma fz_shape0 {W : Type} [Fintype W] (H : SimpleGraph W) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card W) (h3 : Fintype.card W ≠ 3)
    (hD : ∑ v, (H.degree v - 1).choose 2 = #(H.cliqueFinset 3)) :
    4 ≤ Fintype.card W ∧ indepPoly H = Lc (Fintype.card W) ∧
      (Nonempty (H ≃g SimpleGraph.cycleGraph (Fintype.card W)) ∨
        ∃ b, 1 ≤ b ∧ b + 3 = Fintype.card W ∧ Nonempty (H ≃g eG 0 b)) := by
  have hc3 := st_card3 H hc he
  have hT := st_tri_le_one H hc he
  have hd := fz_degle H (by omega)
  rw [fz_deg3 H hd] at hD
  refine ⟨by omega, ?_⟩
  rcases Nat.lt_or_ge #(H.cliqueFinset 3) 1 with h0 | h1
  · have hd2 : ∀ v, H.degree v ≤ 2 := by
      intro v
      have hv := hd v
      by_contra hne
      have : v ∈ univ.filter fun v => H.degree v = 3 := by simp; omega
      have := card_pos.mpr ⟨v, this⟩
      omega
    obtain ⟨φ⟩ := st_cycle H hc he hd2
    refine ⟨?_, Or.inl ⟨φ⟩⟩
    rw [← ipU_iso φ]
    exact pm_cycle _ hc3
  · obtain ⟨a, b, hb, hab, ⟨φ⟩⟩ := st_one H hc he hd (by omega)
    have ht : #(H.cliqueFinset 3) = if a = 0 then 1 else 0 := by
      rw [fa_tri_iso φ]; convert st_eG_clique a b
    have ha : a = 0 := by
      by_contra ha
      rw [if_neg ha] at ht
      omega
    subst ha
    refine ⟨?_, Or.inr ⟨b, hb, by omega, ⟨φ⟩⟩⟩
    rw [← ipU_iso φ, pm_eG0]
    congr 1
    omega

lemma fz_shape1 {W : Type} [Fintype W] (H : SimpleGraph W) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card W)
    (hD : ∑ v, (H.degree v - 1).choose 2 = #(H.cliqueFinset 3) + 1) :
    (∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a + 3 + b = Fintype.card W ∧ Nonempty (H ≃g eG a b)) ∨
    (∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a + b + 3 = Fintype.card W ∧ Nonempty (H ≃g aG a b)) ∨
    (∃ c p q, 1 ≤ p ∧ 1 ≤ q ∧ p + c + q + 4 = Fintype.card W ∧
      Nonempty (H ≃g bG c p q)) := by
  have hT := st_tri_le_one H hc he
  have hd := fz_degle H (by omega)
  rw [fz_deg3 H hd] at hD
  rcases Nat.lt_or_ge #(H.cliqueFinset 3) 1 with h0 | h1
  · obtain ⟨a, b, hb, hab, ⟨φ⟩⟩ := st_one H hc he hd (by omega)
    have ht : #(H.cliqueFinset 3) = if a = 0 then 1 else 0 := by
      rw [fa_tri_iso φ]; convert st_eG_clique a b
    have ha : a ≠ 0 := by
      intro ha
      rw [if_pos ha] at ht
      omega
    exact Or.inl ⟨a, b, by omega, hb, hab, ⟨φ⟩⟩
  · exact Or.inr (st_two H hc he hd (by omega) (by omega))

lemma fz_c3 {W : Type} [Fintype W] (H : SimpleGraph W) (hc : H.Connected)
    (he : #H.edgeFinset = Fintype.card W) (h3 : Fintype.card W = 3) :
    Nonempty (H ≃g SimpleGraph.cycleGraph 3) ∧ indepPoly H = Lc 3 ∧ fq H = -1 := by
  have hd2 : ∀ v, H.degree v ≤ 2 := fun v => by
    have := H.degree_lt_card_verts v
    omega
  obtain ⟨φ⟩ := st_cycle H hc he hd2
  rw [h3] at φ
  have hT := st_tri_le_one H hc he
  have hcl : (SimpleGraph.cycleGraph 3).IsNClique 3 (univ : Finset (Fin 3)) := by
    rw [SimpleGraph.isNClique_iff]
    refine ⟨?_, by simp⟩
    intro u _ v _ huv
    rw [pm_cyc_adj (by norm_num)]
    fin_cases u <;> fin_cases v <;> simp_all
  have h1 : 1 ≤ #((SimpleGraph.cycleGraph 3).cliqueFinset 3) :=
    card_pos.mpr ⟨univ, (SimpleGraph.mem_cliqueFinset_iff).mpr hcl⟩
  have h1' : 1 ≤ #(H.cliqueFinset 3) := by rw [fa_tri_iso φ]; convert h1
  refine ⟨⟨φ⟩, ?_, ?_⟩
  · rw [← ipU_iso φ]
    exact pm_cycle 3 le_rfl
  · rw [fz_fq]
    have h0 : ∑ v, (H.degree v - 1).choose 2 = 0 := by
      refine sum_eq_zero fun v _ => Nat.choose_eq_zero_of_lt ?_
      have := hd2 v
      omega
    rw [h0]
    have : #(H.cliqueFinset 3) = 1 := by omega
    clear h1
    rw [this]
    norm_num

def fz_sw12 : aG 2 1 ≃g aG 1 2 where
  toFun := ![4, 3, 2, 1, 0, 5]
  invFun := ![4, 3, 2, 1, 0, 5]
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro u v
    revert u v
    decide

def fz_sw13 : aG 3 1 ≃g aG 1 3 where
  toFun := ![5, 4, 3, 2, 1, 0, 6]
  invFun := ![5, 4, 3, 2, 1, 0, 6]
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro u v
    revert u v
    decide

lemma fz_end9 {V : Type} [Fintype V] (G : SimpleGraph V) (c0 cX : G.ConnectedComponent)
    (hne : c0 ≠ cX) (hR : ∀ x : G.ConnectedComponent, x = c0 ∨ x = cX)
    (φ0 : Nonempty (fcG G c0 ≃g SimpleGraph.cycleGraph 3)) {W' : Type} {M : SimpleGraph W'}
    (φX : Nonempty (fcG G cX ≃g M))
    (hM : ∃ H ∈ extra9, Nonempty (H ≃g SimpleGraph.cycleGraph 3 ⊕g M)) :
    ∃ H ∈ extra9, Nonempty (G ≃g H) := by
  obtain ⟨ψ⟩ := fa_two G c0 cX hne hR
  obtain ⟨H, hH, ⟨χ⟩⟩ := hM
  obtain ⟨a⟩ := φ0
  obtain ⟨b⟩ := φX
  exact ⟨H, hH, ⟨ψ.trans ((SimpleGraph.Iso.sumCongr a b).trans χ.symm)⟩⟩

lemma fz_end15 {V : Type} [Fintype V] (G : SimpleGraph V) (c0 c1 cX : G.ConnectedComponent)
    (h01 : c0 ≠ c1) (h0X : c0 ≠ cX) (h1X : c1 ≠ cX)
    (hR : ∀ x : G.ConnectedComponent, x = c0 ∨ x = c1 ∨ x = cX)
    (φ0 : Nonempty (fcG G c0 ≃g SimpleGraph.cycleGraph 3)) {W1 : Type} {Y : SimpleGraph W1}
    (φ1 : Nonempty (fcG G c1 ≃g Y)) {W' : Type} {M : SimpleGraph W'}
    (φX : Nonempty (fcG G cX ≃g M))
    (hM : ∃ H ∈ extra15, Nonempty (H ≃g SimpleGraph.cycleGraph 3 ⊕g Y ⊕g M)) :
    ∃ H ∈ extra15, Nonempty (G ≃g H) := by
  obtain ⟨ψ⟩ := fa_three G c0 c1 cX h01 h0X h1X hR
  obtain ⟨H, hH, ⟨χ⟩⟩ := hM
  obtain ⟨a⟩ := φ0
  obtain ⟨b⟩ := φ1
  obtain ⟨c⟩ := φX
  exact ⟨H, hH, ⟨ψ.trans ((SimpleGraph.Iso.sumCongr (SimpleGraph.Iso.sumCongr a b) c).trans
    χ.symm)⟩⟩

lemma fz_reidx {α : Type} (R : Finset α) (f : α → ℕ) :
    ∃ m : Fin #R → ℕ, (∀ j, ∃ c ∈ R, m j = f c) ∧
      (∏ c ∈ R, Lc (f c) = ∏ j, Lc (m j)) ∧ (∑ c ∈ R, f c = ∑ j, m j) ∧
      (∀ c ∈ R, #R = 1 → ∀ j, m j = f c) := by
  refine ⟨fun j => f (R.equivFin.symm j), fun j => ⟨_, (R.equivFin.symm j).2, rfl⟩, ?_, ?_, ?_⟩
  · rw [← Finset.prod_coe_sort R (fun c => Lc (f c))]
    exact (Fintype.prod_equiv R.equivFin.symm _ _ (fun _ => rfl)).symm
  · rw [← Finset.sum_coe_sort R f]
    exact (Fintype.sum_equiv R.equivFin.symm _ _ (fun _ => rfl)).symm
  · intro c hc h1 j
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h1
    have h1 : (R.equivFin.symm j : α) ∈ R := (R.equivFin.symm j).2
    show f (R.equivFin.symm j : α) = f c
    generalize (R.equivFin.symm j : α) = x at h1 ⊢
    rw [hd, mem_singleton] at h1 hc
    rw [h1, hc]

theorem fz_fwd (n : ℕ) (hn : Odd n) (h3 : 3 ≤ n) {V : Type} [Fintype V] (G : SimpleGraph V)
    (hI : indepPoly G = Lc n) :
    Nonempty (G ≃g SimpleGraph.cycleGraph n) ∨ Nonempty (G ≃g dGraph n) ∨
      (n = 9 ∧ ∃ H ∈ extra9, Nonempty (G ≃g H)) ∨
      (n = 15 ∧ ∃ H ∈ extra15, Nonempty (G ≃g H)) := by
  have hprod : ∏ c : G.ConnectedComponent, indepPoly (fcG G c) = Lc n := by rw [← hI, fa_prod]
  have he : ∀ c : G.ConnectedComponent, #(fcG G c).edgeFinset =
      Fintype.card ((c.supp.toFinset : Finset V) : Set V) := by
    intro c
    refine fb_e hn h3 (fcG G c) (∏ d ∈ univ.erase c, indepPoly (fcG G d)) ?_
    rw [← hprod]
    exact Finset.mul_prod_erase univ (fun d => indepPoly (fcG G d)) (mem_univ c)
  have hconn := fa_conn G
  have hk3 : ∀ c : G.ConnectedComponent,
      3 ≤ Fintype.card ((c.supp.toFinset : Finset V) : Set V) :=
    fun c => st_card3 _ (hconn c) (he c)
  have hsum : ∑ c : G.ConnectedComponent,
      Fintype.card ((c.supp.toFinset : Finset V) : Set V) = n := by
    have h1 := (fb_prodF univ (fun c => indepPoly (fcG G c)) (fun c _ => fb_c0 _)).2.2
    rw [hprod, ct_L1 n (by omega)] at h1
    rw [h1]
    exact sum_congr rfl fun c _ => (ct_c1 _).symm
  rcases Nat.lt_or_ge n 4 with hn3 | hn4
  · have hn3' : n = 3 := by omega
    subst hn3'
    obtain ⟨c0⟩ : Nonempty G.ConnectedComponent := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      rw [Finset.univ_eq_empty, sum_empty] at hsum
      omega
    have hall : ∀ d, d = c0 := by
      intro d
      by_contra hd
      have h1 := Finset.sum_le_sum_of_subset
        (f := fun c : G.ConnectedComponent => Fintype.card ((c.supp.toFinset : Finset V) : Set V))
        (subset_univ {c0, d})
      rw [sum_pair (Ne.symm hd)] at h1
      have := hk3 c0
      have := hk3 d
      omega
    obtain ⟨ψ⟩ := fa_one G c0 hall
    have hk : Fintype.card ((c0.supp.toFinset : Finset V) : Set V) = 3 := by
      rw [← hsum, Fintype.sum_eq_single c0 (fun d hd => absurd (hall d) hd)]
    obtain ⟨⟨φ⟩, -, -⟩ := fz_c3 _ (hconn c0) (he c0) hk
    exact Or.inl ⟨ψ.trans φ⟩
  have hfq := fb_sum hn hn4 G hI
  have hK : ∀ c d : G.ConnectedComponent, Fintype.card ((c.supp.toFinset : Finset V) : Set V) = 3 →
      Fintype.card ((d.supp.toFinset : Finset V) : Set V) = 3 → c = d := by
    intro c d hc hd
    by_contra hcd
    have Ic := (fz_c3 _ (hconn c) (he c) hc).2.1
    have Id := (fz_c3 _ (hconn d) (he d) hd).2.1
    apply al_sq hn (∏ x ∈ (univ.erase c).erase d, indepPoly (fcG G x))
    rw [← hprod, ← Finset.mul_prod_erase univ (fun x => indepPoly (fcG G x)) (mem_univ c),
      ← Finset.mul_prod_erase (univ.erase c) (fun x => indepPoly (fcG G x))
        (mem_erase.mpr ⟨Ne.symm hcd, mem_univ d⟩)]
    rw [Ic, Id, fz_L3]
    ring
  have hnn : ∀ c : G.ConnectedComponent,
      Fintype.card ((c.supp.toFinset : Finset V) : Set V) ≠ 3 → 0 ≤ fq (fcG G c) := by
    intro c hc
    rw [fz_fq]
    have := fz_nonneg _ (hconn c) (he c) hc
    omega
  have h0 := fun (c : G.ConnectedComponent)
      (hc : Fintype.card ((c.supp.toFinset : Finset V) : Set V) ≠ 3)
      (h : fq (fcG G c) = 0) =>
    fz_shape0 _ (hconn c) (he c) hc (by rw [fz_fq] at h; omega)
  obtain ⟨m9a, m9b, m9c, m9d⟩ := ni_m9
  obtain ⟨m15a, m15b, m15c, m15d, m15e, m15f⟩ := ni_m15
  by_cases hex : ∃ c0 : G.ConnectedComponent,
      Fintype.card ((c0.supp.toFinset : Finset V) : Set V) = 3
  swap
  · push Not at hex
    have hz : ∀ c, fq (fcG G c) = 0 := by
      have := (sum_eq_zero_iff_of_nonneg (fun c _ => hnn c (hex c))).mp hfq
      exact fun c => this c (mem_univ c)
    have hsh := fun c => h0 c (hex c) (hz c)
    obtain ⟨m, hm, hmP, hmS, -⟩ := fz_reidx univ
      (fun c : G.ConnectedComponent => Fintype.card ((c.supp.toFinset : Finset V) : Set V))
    have hr := dp_one m (fun j => by
        obtain ⟨c, -, h⟩ := hm j
        rw [h]
        exact hk3 c)
      (by
        rw [← hmP, ← hprod]
        exact prod_congr rfl fun c _ => ((hsh c).2.1).symm)
      (by rw [← hmS]; exact hsum)
    obtain ⟨c0, hc0⟩ := card_eq_one.mp hr
    have hall : ∀ d, d = c0 := fun d => by
      have := mem_univ d
      rw [hc0] at this
      simpa using this
    obtain ⟨ψ⟩ := fa_one G c0 hall
    have hk : Fintype.card ((c0.supp.toFinset : Finset V) : Set V) = n := by
      rw [← hsum, Fintype.sum_eq_single c0 (fun d hd => absurd (hall d) hd)]
    rcases (hsh c0).2.2 with hφ | ⟨b, hb, hb3, ⟨φ⟩⟩
    · obtain ⟨φ⟩ := hφ
      rw [hk] at φ
      exact Or.inl ⟨ψ.trans φ⟩
    · right; left
      rw [← hk, ← hb3]
      exact ⟨(ψ.trans φ).trans (fa_eD b)⟩
  obtain ⟨c0, hc0⟩ := hex
  obtain ⟨φ0, hI0, hq0⟩ := fz_c3 _ (hconn c0) (he c0) hc0
  have hne3 : ∀ c, c ≠ c0 → Fintype.card ((c.supp.toFinset : Finset V) : Set V) ≠ 3 :=
    fun c hc h => hc (hK c c0 h hc0)
  have hs1 : ∑ c ∈ univ.erase c0, fq (fcG G c) = 1 := by
    rw [← Finset.add_sum_erase univ _ (mem_univ c0), hq0] at hfq
    linarith
  have hnn' : ∀ c ∈ univ.erase c0, 0 ≤ fq (fcG G c) :=
    fun c hc => hnn c (hne3 c (ne_of_mem_erase hc))
  obtain ⟨cX, hcX, hqX⟩ : ∃ cX ∈ univ.erase c0, fq (fcG G cX) ≠ 0 := by
    by_contra h
    push Not at h
    rw [sum_eq_zero h] at hs1
    norm_num at hs1
  have hsplit := Finset.add_sum_erase (univ.erase c0) (fun c => fq (fcG G c)) hcX
  rw [hs1] at hsplit
  have hrest : 0 ≤ ∑ c ∈ (univ.erase c0).erase cX, fq (fcG G c) :=
    sum_nonneg fun c hc => hnn' c (mem_of_mem_erase hc)
  have hX1 : fq (fcG G cX) = 1 := by
    have := hnn' cX hcX
    omega
  have hrest0 : ∑ c ∈ (univ.erase c0).erase cX, fq (fcG G c) = 0 := by
    linarith
  have hR0 := (sum_eq_zero_iff_of_nonneg (fun c hc => hnn' c (mem_of_mem_erase hc))).mp hrest0
  have hcX0 : cX ≠ c0 := ne_of_mem_erase hcX
  have hRsh := fun c (hc : c ∈ (univ.erase c0).erase cX) =>
    h0 c (hne3 c (ne_of_mem_erase (mem_of_mem_erase hc))) (hR0 c hc)
  have hP : Lc 3 * (indepPoly (fcG G cX) * ∏ c ∈ (univ.erase c0).erase cX,
      Lc (Fintype.card ((c.supp.toFinset : Finset V) : Set V))) = Lc n := by
    rw [← hprod, ← Finset.mul_prod_erase univ (fun x => indepPoly (fcG G x)) (mem_univ c0),
      ← Finset.mul_prod_erase (univ.erase c0) (fun x => indepPoly (fcG G x)) hcX, ← hI0]
    congr 2
    exact prod_congr rfl fun c hc => ((hRsh c hc).2.1).symm
  have hS : 3 + (Fintype.card ((cX.supp.toFinset : Finset V) : Set V) +
      ∑ c ∈ (univ.erase c0).erase cX, Fintype.card ((c.supp.toFinset : Finset V) : Set V)) = n := by
    rw [← hsum, ← Finset.add_sum_erase univ _ (mem_univ c0),
      ← Finset.add_sum_erase (univ.erase c0) _ hcX, hc0]
  obtain ⟨m, hm, hmP, hmS, hm1⟩ := fz_reidx ((univ.erase c0).erase cX)
    (fun c : G.ConnectedComponent => Fintype.card ((c.supp.toFinset : Finset V) : Set V))
  have hS' := hS
  rw [hmP] at hP
  rw [hmS] at hS'
  have hm4 : ∀ j, 4 ≤ m j := fun j => by
    obtain ⟨c, hc, h⟩ := hm j
    rw [h]
    exact (hRsh c hc).1
  have hcomp0 : #((univ.erase c0).erase cX) = 0 → ∀ x, x = c0 ∨ x = cX := by
    intro h x
    by_contra hx
    push Not at hx
    have hx' : x ∈ (univ.erase c0).erase cX := mem_erase.mpr ⟨hx.2, mem_erase.mpr ⟨hx.1, mem_univ x⟩⟩
    rw [card_eq_zero] at h
    rw [h] at hx'
    simp at hx'
  have hmid : #((univ.erase c0).erase cX) = 1 → (∀ j, m j = 5) →
      ∃ c1, c0 ≠ c1 ∧ c1 ≠ cX ∧ (∀ x, x = c0 ∨ x = c1 ∨ x = cX) ∧
        (Nonempty (fcG G c1 ≃g SimpleGraph.cycleGraph 5) ∨ Nonempty (fcG G c1 ≃g eG 0 2)) := by
    intro h h5
    obtain ⟨c1, hc1⟩ := card_eq_one.mp h
    have hc1R : c1 ∈ (univ.erase c0).erase cX := by rw [hc1]; exact mem_singleton_self _
    refine ⟨c1, fun e => (ne_of_mem_erase (mem_of_mem_erase hc1R)) e.symm,
      ne_of_mem_erase hc1R, fun x => ?_, ?_⟩
    · by_cases hx0 : x = c0
      · exact Or.inl hx0
      by_cases hxX : x = cX
      · exact Or.inr (Or.inr hxX)
      have hx' : x ∈ (univ.erase c0).erase cX :=
        mem_erase.mpr ⟨hxX, mem_erase.mpr ⟨hx0, mem_univ x⟩⟩
      rw [hc1, mem_singleton] at hx'
      exact Or.inr (Or.inl hx')
    · have hk5 : Fintype.card ((c1.supp.toFinset : Finset V) : Set V) = 5 := by
        have := hm1 c1 hc1R h ⟨0, by omega⟩
        rw [h5] at this
        exact this.symm
      rcases (hRsh c1 hc1R).2.2 with hφ | ⟨b, hb, hb3, ⟨φ⟩⟩
      · left
        obtain ⟨φ⟩ := hφ
        rw [hk5] at φ
        exact ⟨φ⟩
      · right
        have hb2 : b = 2 := by omega
        subst hb2
        exact ⟨φ⟩
  have hsum0 : #((univ.erase c0).erase cX) = 0 →
      ∑ c ∈ (univ.erase c0).erase cX, Fintype.card ((c.supp.toFinset : Finset V) : Set V) = 0 := by
    intro h
    rw [card_eq_zero] at h
    rw [h, sum_empty]
  have hsum1 : #((univ.erase c0).erase cX) = 1 → (∀ j, m j = 5) →
      ∑ c ∈ (univ.erase c0).erase cX, Fintype.card ((c.supp.toFinset : Finset V) : Set V) = 5 := by
    intro h h5
    rw [hmS]
    simp only [h5, sum_const, card_univ, Fintype.card_fin, h, smul_eq_mul, mul_one]
  rcases fz_shape1 _ (hconn cX) (he cX) (by rw [fz_fq] at hX1; omega) with
    ⟨a, b, ha, hb, hab, ⟨φX⟩⟩ | ⟨a, b, ha, hb, hab, ⟨φX⟩⟩ | ⟨c, p, q, hp, hq, hpq, ⟨φX⟩⟩
  · have hIX : indepPoly (fcG G cX) = Pp (a + 2) * Pp b + X * Pp a * Pp (b - 1) := by
      rw [← ipU_iso φX]
      exact pm_eG a b hb
    rcases dp_E (n := n) m hm4 ha hb (by omega) (by rw [← hP, hIX]; ring) with
      ⟨hs, hab'⟩ | ⟨hs, h5, hab'⟩
    · have := hsum0 hs
      right; right; left
      refine ⟨by omega, fz_end9 G c0 cX (Ne.symm hcX0) (hcomp0 hs) φ0 ⟨φX⟩ ?_⟩
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact m9b
      · exact m9c
    · have := hsum1 hs h5
      right; right; right
      obtain ⟨c1, h01, h1X, hall, hY⟩ := hmid hs h5
      refine ⟨by omega, ?_⟩
      rcases hY with hY | hY <;> rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fz_end15 G c0 c1 cX h01 (Ne.symm hcX0) h1X hall φ0 hY ⟨φX⟩ m15c
      · exact fz_end15 G c0 c1 cX h01 (Ne.symm hcX0) h1X hall φ0 hY ⟨φX⟩ m15e
      · exact fz_end15 G c0 c1 cX h01 (Ne.symm hcX0) h1X hall φ0 hY ⟨φX⟩ m15d
      · exact fz_end15 G c0 c1 cX h01 (Ne.symm hcX0) h1X hall φ0 hY ⟨φX⟩ m15f
  · have hIX : indepPoly (fcG G cX) = Pp (a + b + 2) + X * Pp a * Pp b := by
      rw [← ipU_iso φX]
      exact pm_aG a b
    rcases dp_A (n := n) m hm4 ha hb (by omega) (by rw [← hP, hIX]; ring) with
      ⟨hs, hab'⟩ | ⟨hs, h5, hab'⟩
    · have := hsum0 hs
      right; right; left
      rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by omega, fz_end9 G c0 cX (Ne.symm hcX0) (hcomp0 hs) φ0 ⟨φX⟩ m9a⟩
      · exact ⟨by omega, fz_end9 G c0 cX (Ne.symm hcX0) (hcomp0 hs) φ0 ⟨φX.trans fz_sw12⟩ m9a⟩
    · have := hsum1 hs h5
      right; right; right
      obtain ⟨c1, h01, h1X, hall, hY⟩ := hmid hs h5
      refine ⟨by omega, ?_⟩
      rcases hY with hY | hY <;> rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fz_end15 G c0 c1 cX h01 (Ne.symm hcX0) h1X hall φ0 hY ⟨φX⟩ m15a
      · exact fz_end15 G c0 c1 cX h01 (Ne.symm hcX0) h1X hall φ0 hY ⟨φX.trans fz_sw13⟩ m15a
      · exact fz_end15 G c0 c1 cX h01 (Ne.symm hcX0) h1X hall φ0 hY ⟨φX⟩ m15b
      · exact fz_end15 G c0 c1 cX h01 (Ne.symm hcX0) h1X hall φ0 hY ⟨φX.trans fz_sw13⟩ m15b
  · have hIX : indepPoly (fcG G cX) =
        Lc (c + 3) * Pp p * Pp q + X * Lc (c + 2) * Pp (p - 1) * Pp (q - 1) := by
      rw [← ipU_iso φX]
      exact pm_bG c p q hp hq
    obtain ⟨hs, rfl, rfl, rfl⟩ := dp_B (n := n) (c := c) m hm4 hp hq (by omega) (by rw [← hP, hIX]; ring)
    have := hsum0 hs
    right; right; left
    exact ⟨by omega, fz_end9 G c0 cX (Ne.symm hcX0) (hcomp0 hs) φ0 ⟨φX⟩ m9d⟩

theorem fz_all :
    (∀ n : ℕ, Odd n → 3 ≤ n → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      indepPoly G = indepPoly (SimpleGraph.cycleGraph n) ↔
        Nonempty (G ≃g SimpleGraph.cycleGraph n) ∨ Nonempty (G ≃g dGraph n) ∨
        (n = 9 ∧ ∃ H ∈ extra9, Nonempty (G ≃g H)) ∨
        (n = 15 ∧ ∃ H ∈ extra15, Nonempty (G ≃g H))) ∧
    (∀ n : ℕ, Odd n → 5 ≤ n → IsEmpty (SimpleGraph.cycleGraph n ≃g dGraph n)) ∧
    (SimpleGraph.cycleGraph 9 :: dGraph 9 :: extra9).Pairwise (fun G H => IsEmpty (G ≃g H)) ∧
    (SimpleGraph.cycleGraph 15 :: dGraph 15 :: extra15).Pairwise
      (fun G H => IsEmpty (G ≃g H)) := by
  refine ⟨?_, ni_CD, ni_9, ni_15⟩
  intro n hn h3 V _ G
  rw [pm_cycle n h3]
  constructor
  · exact fz_fwd n hn h3 G
  · rintro (⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩ | ⟨rfl, H, hH, ⟨φ⟩⟩ | ⟨rfl, H, hH, ⟨φ⟩⟩)
    · rw [← ipU_iso φ]
      exact pm_cycle n h3
    · rw [← ipU_iso φ]
      exact pm_dG n h3
    · rw [← ipU_iso φ]
      exact ni_poly9 H hH
    · rw [← ipU_iso φ]
      exact ni_poly15 H hH

end FinZ
end OMA.P1810


theorem OMA.solution : type_of% @OMA.S_arxiv_1810_05317_c2.main := OMA.P1810.fz_all
