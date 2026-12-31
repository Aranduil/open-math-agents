import FormalConjectures.ErdosProblems.«128»
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Ordinary maximum degree six: the two local Ramsey shells and the unrestricted tail

Every graph of maximum degree at most six and order at least 30 has a true
floor-half spanning at most n²/50 edges, without assuming triangle-freeness.
At orders 24–29 our fully checked vertex exchanges convert two fixed ten-set
Ramsey patterns and the independent-eight-set bound into actual sparse halves.
All 128 and 32 labelled subgraphs of the fixed patterns are kernel checked.
This leaves the bounded orders ≤23, the **explicit** finite Ramsey existence
inputs, and the general complementary graphs of maximum degree ≥7. It is not
a proof of unrestricted Erdős #128 or a theorem on arbitrary weighted blowups.

Credit: @damred's independent boundary exchanges and joined formalization;
the degree-cap extension inequality follows A. Razborov, “More about sparse
halves in triangle-free graphs”, arXiv:2104.09406 §4.6 (25)–(27).
Our fixed-size sampling proof adapts @iskamag / @damred's sparse-seed averaging.
The two external Ramsey bounds are from G. Brinkmann, J. Goedgebeur and
J.-C. Schlage-Puchta, “Ramsey numbers R(K₃,G) for graphs of order 10”, EJC
19 (2012), P36, DOI 10.37236/2548, published graph6 entries IEl~v~~~w
(R=23) and IUzv~~~~w (R=26). R(3,8)=28 is due to McKay and Zhang (1992),
DOI 10.1002/jgt.3190160111. These published inputs are named residual hypotheses, not claimed
Lean certifications of the Ramsey tables. No priority claim is made.
-/
namespace OMA.R_Erdos128_erdos_128_R34

/-! Exact fixed-size sampling without replacement. The combinatorial binomial
counts adapt the already merged @iskamag / @damred sparse-seed averaging route;
this version is independent of the induced density or independence of the seed,
so that a degree cap can certify imperfect sparse seeds in every supergraph. -/
namespace DegreeSeedMean32
open Finset SimpleGraph
set_option maxHeartbeats 6000000 in
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

set_option maxHeartbeats 6000000 in
lemma card_powersetCard_mem {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {w : V} (hw : w ∈ R) (hr : 1 ≤ r) :
    #((R.powersetCard r).filter (w ∈ ·)) = (#R - 1).choose (r - 1) := by
  have hbij : #((R.powersetCard r).filter (w ∈ ·)) = #((R.erase w).powersetCard (r - 1)) := by
    refine Finset.card_bij (fun S _ => S.erase w) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.erase_subset_erase w hS.1.1, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert w T, ?_, Finset.erase_insert hwT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset hw (hT.1.trans (Finset.erase_subset _ _)), ?_⟩
      rw [Finset.card_insert_of_notMem hwT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hw]

set_option maxHeartbeats 6000000 in
lemma card_powersetCard_mem_pair {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {u v : V}
    (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) (hr : 2 ≤ r) :
    #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) = (#R - 2).choose (r - 2) := by
  have hv' : v ∈ R.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hbij : #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
      #(((R.erase u).erase v).powersetCard (r - 2)) := by
    refine Finset.card_bij (fun S _ => (S.erase u).erase v) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      have hvS : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩
      refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hS.1.1), ?_⟩
      rw [Finset.card_erase_of_mem hvS, Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have hv1 : v ∈ S₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₁.2.2⟩
      have hv2 : v ∈ S₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₂.2.2⟩
      have heq1 : S₁.erase u = S₂.erase u := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq1]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have huT : u ∉ insert v T := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact huv rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h')).2).1 rfl
      refine ⟨insert u (insert v T), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, or_true, and_true]
        refine ⟨Finset.insert_subset hu (Finset.insert_subset hv
          (hT.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))), ?_⟩
        rw [Finset.card_insert_of_notMem huT, Finset.card_insert_of_notMem hvT, hT.2]
        omega
      · rw [Finset.erase_insert huT, Finset.erase_insert hvT]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu,
    show #R - 1 - 1 = #R - 2 by omega]

set_option maxHeartbeats 6000000 in
lemma meanLower {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T ≤ (2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)))) :
    T * #R * (#R - 1) ≤
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hsum_le : (#R).choose r * T ≤
      ∑ S ∈ R.powersetCard r, (2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u))) := by
    calc (#R).choose r * T
        = ∑ _S ∈ R.powersetCard r, T := by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hbound
  have hsum_eq : ∑ S ∈ R.powersetCard r, (2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u))) =
      2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      (if 2 ≤ r then (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u))) else 0) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · have h1 : ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w)) =
          ∑ w ∈ R, #((R.powersetCard r).filter (w ∈ ·)) * #(I.filter (G.Adj w)) := by
        calc ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w))
            = ∑ S ∈ R.powersetCard r, ∑ w ∈ R, if w ∈ S then #(I.filter (G.Adj w)) else 0 := by
              apply Finset.sum_congr rfl
              intro S hS
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
          _ = ∑ w ∈ R, ∑ S ∈ R.powersetCard r, if w ∈ S then #(I.filter (G.Adj w)) else 0 := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl
              intro w _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [h1, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [card_powersetCard_mem R hw hr1]
    · by_cases hr2 : 2 ≤ r
      · rw [if_pos hr2]
        have h2 : ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u)) =
            ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) := by
          calc ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u))
              = ∑ S ∈ R.powersetCard r, ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro S hS
                have hSR := (Finset.mem_powersetCard.mp hS).1
                calc ∑ u ∈ S, #(S.filter (G.Adj u))
                    = ∑ u ∈ R, if u ∈ S then #(S.filter (G.Adj u)) else 0 := by
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSR]
                  _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), if u ∈ S ∧ v ∈ S then 1 else 0 := by
                      apply Finset.sum_congr rfl
                      intro u _
                      by_cases hu : u ∈ S
                      · simp only [hu, true_and, if_true, ← Finset.card_filter]
                        congr 1
                        ext v
                        simp only [Finset.mem_filter]
                        exact ⟨fun ⟨hv, hadj⟩ => ⟨⟨hSR hv, hadj⟩, hv⟩, fun ⟨⟨_, hadj⟩, hv⟩ => ⟨hv, hadj⟩⟩
                      · simp [hu]
            _ = ∑ u ∈ R, ∑ S ∈ R.powersetCard r, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), ∑ S ∈ R.powersetCard r,
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro u _
                exact Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl
                intro u _
                apply Finset.sum_congr rfl
                intro v _
                rw [← Finset.card_filter]
        rw [h2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        have hinner : ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
            ∑ _v ∈ R.filter (G.Adj u), (#R - 2).choose (r - 2) := by
          apply Finset.sum_congr rfl
          intro v hv
          have hv' := Finset.mem_filter.mp hv
          exact card_powersetCard_mem_pair R hu hv'.1 (G.ne_of_adj hv'.2) hr2
        rw [hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      · rw [if_neg hr2]
        have hr_eq : r = 1 := by omega
        apply Finset.sum_eq_zero
        intro S hS
        have hScard : #S = 1 := by rw [(Finset.mem_powersetCard.mp hS).2, hr_eq]
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hScard
        simp
  rw [hsum_eq] at hsum_le
  have hpos : 0 < (#R).choose r := Nat.choose_pos hrR
  have hc1 : (#R).choose r * r = #R * (#R - 1).choose (r - 1) := by
    have := Nat.add_one_mul_choose_eq (#R - 1) (r - 1)
    rw [show #R - 1 + 1 = #R by omega, show r - 1 + 1 = r by omega] at this
    linarith
  have hc2 : 2 ≤ r → (#R).choose r * r * (r - 1) = #R * (#R - 1) * (#R - 2).choose (r - 2) := by
    intro hr2
    have hstep1 : (#R - 1).choose (r - 1) * (r - 1) = (#R - 1) * (#R - 2).choose (r - 2) := by
      have := Nat.add_one_mul_choose_eq (#R - 2) (r - 2)
      rw [show #R - 2 + 1 = #R - 1 by omega, show r - 2 + 1 = r - 1 by omega] at this
      linarith
    calc (#R).choose r * r * (r - 1)
        = (#R * (#R - 1).choose (r - 1)) * (r - 1) := by rw [hc1]
      _ = #R * ((#R - 1).choose (r - 1) * (r - 1)) := by ring
      _ = #R * ((#R - 1) * (#R - 2).choose (r - 2)) := by rw [hstep1]
      _ = #R * (#R - 1) * (#R - 2).choose (r - 2) := by ring
  have hmul := Nat.mul_le_mul_left (#R * (#R - 1)) hsum_le
  by_cases hr2 : 2 ≤ r
  · rw [if_pos hr2] at hmul
    have hkey : (#R).choose r * (T * #R * (#R - 1)) ≤
        (#R).choose r * (2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose r * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose r * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
              (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (r - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            (#R * (#R - 1) * (#R - 2).choose (r - 2)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by ring
        _ = 2 * ((#R).choose r * r) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            ((#R).choose r * r * (r - 1)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by rw [← hc1, ← hc2 hr2]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hkey hpos
  · rw [if_neg hr2, add_zero] at hmul
    have hr_eq : r = 1 := by omega
    subst hr_eq
    have hkey : (#R).choose 1 * (T * #R * (#R - 1)) ≤
        (#R).choose 1 * (2 * 1 * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          1 * (1 - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose 1 * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose 1 * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (1 - 1) * (∑ w ∈ R, #(I.filter (G.Adj w)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (1 - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by ring
        _ = 2 * ((#R).choose 1 * 1) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by rw [← hc1]
        _ = _ := by simp; ring
    exact Nat.le_of_mul_le_mul_left hkey hpos


end DegreeSeedMean32

/-! Exact fixed-size induced-edge sampling with a bounded graph degree.
The seed is allowed to have edges; both the cap and the conclusion concern
the input graph, not its maximal triangle-free extension. -/
namespace DegreeSeedCap32
open Finset SimpleGraph
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
private def cnt (A B : Finset V) : ℕ := ∑ x ∈ A, #(B.filter (G.Adj x))
omit [DecidableEq V] in
theorem cnt_comm (A B : Finset V) : cnt G A B = cnt G B A := by
  classical
  unfold cnt
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases hab : G.Adj a b
  · simp [hab,hab.symm]
  · have hba : ¬ G.Adj b a := fun h => hab h.symm
    simp [hab,hba]
theorem cnt_union {A B : Finset V} (h : Disjoint A B) (C : Finset V) :
    cnt G (A∪B) C = cnt G A C + cnt G B C := by
  classical
  unfold cnt
  rw [Finset.sum_union h]
theorem cnt_square {A B : Finset V} (h : Disjoint A B) :
    cnt G (A∪B) (A∪B) = cnt G A A + 2 * cnt G B A + cnt G B B := by
  rw [cnt_union G h, cnt_comm G A (A ∪ B), cnt_comm G B (A ∪ B), cnt_union G h,
    cnt_union G h, cnt_comm G A B]
  omega
omit [DecidableEq V] in
theorem cnt_cap [Fintype V] {d : ℕ}
    (hd : ∀u : V, #(univ.filter (G.Adj u)) ≤ d) (A : Finset V) :
    cnt G A univ ≤ d * A.card := by
  classical
  unfold cnt
  calc ∑ u ∈ A, #(univ.filter (G.Adj u)) ≤ ∑ _u ∈ A, d := by
         apply Finset.sum_le_sum
         intro u _
         exact hd u
       _ = _ := by simp [Nat.mul_comm]
theorem capProfile [Fintype V] {d n t h k : ℕ} (I : Finset V)
    (hn : Fintype.card V = n) (hI : I.card=t) (hth:t< h)
    (hhn:h≤ n) (hn2:t+2≤ n)
    (hd : ∀u : V, #(univ.filter (G.Adj u)) ≤ d)
    (hbad : ∀S : Finset V, S.card=h → k < (G.induce (S:Set V)).edgeSet.ncard) :
    ∃ a b c : ℕ, a = 2*(G.induce (I:Set V)).edgeSet.ncard ∧
      a+b ≤ d*t ∧ a+2*b+c ≤ d*n ∧
      (2*(k+1)-a)*(n-t)*(n-t-1) ≤
        2*(h-t)*(n-t-1)*b+(h-t)*(h-t-1)*c := by
  classical
  let R : Finset V := Iᶜ
  have dis : Disjoint I R := disjoint_compl_right
  have uni : I∪R = univ := Finset.union_compl I
  have rc : R.card=n-t := by
    have hh := Finset.card_union_of_disjoint dis
    rw [uni,Finset.card_univ,hn,hI] at hh
    omega
  have htotal := cnt_cap G hd univ
  rw [← uni, cnt_square G dis, uni, Finset.card_univ,hn] at htotal
  have hi := cnt_cap G hd I
  rw [← uni, cnt_comm G I (I ∪ R), cnt_union G dis,hI] at hi
  refine ⟨cnt G I I, cnt G R I, cnt G R R, (DegreeSeedMean32.two_mul_induce_edgeSet_ncard G I).symm,hi,htotal,?_⟩
  let r := h-t
  have hr : 1≤ r := by dsimp [r];omega
  have hrR : r ≤ R.card := by dsimp [r];omega
  have h2 : 2 ≤ R.card := by omega
  have hh := DegreeSeedMean32.meanLower G (I:=I) (R:=R) (r:=r)
    (T:=2*(k+1)-cnt G I I) hr hrR h2 (by
      intro S hS
      have hs := Finset.mem_powersetCard.mp hS
      have ds : Disjoint I S := dis.mono_right hs.1
      have sz : (I∪S).card=h := by rw [Finset.card_union_of_disjoint ds,hI,hs.2];dsimp [r];omega
      have hb := hbad (I∪S) sz
      have he := DegreeSeedMean32.two_mul_induce_edgeSet_ncard G (I∪S)
      change 2*(G.induce (↑(I∪S):Set V)).edgeSet.ncard = cnt G (I∪S) (I∪S) at he
      rw [cnt_square G ds] at he
      change 2*(k+1)-cnt G I I ≤ 2*cnt G S I + cnt G S S
      omega)
  simpa only [r,rc,cnt] using hh
end DegreeSeedCap32

/-! Exact single-vertex and two-vertex exchanges of sparse induced seeds. -/
namespace DegreeSetExchange32
open Finset SimpleGraph
variable {V:Type} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
private noncomputable abbrev E (S:Finset V):ℕ := (G.induce (S:Set V)).edgeSet.ncard
private def D (S:Finset V) (x:V):ℕ := #(S.filter (G.Adj x))
theorem deg_insert (S:Finset V) (x a:V) (ha:a∉S):
    D G (insert a S) x = D G S x + if G.Adj x a then 1 else 0 := by
  classical
  by_cases h:G.Adj x a
  · simp [D,Finset.filter_insert,h,ha]
  · simp [D,Finset.filter_insert,h]
theorem deg_erase (S:Finset V) (x a:V) (ha:a∈S):
    D G (S.erase a) x+(if G.Adj x a then 1 else 0)=D G S x:=by
  have H:=deg_insert G (S.erase a) x a (by simp)
  rw [Finset.insert_erase ha] at H
  exact H.symm
theorem edge_insert (S:Finset V) (x:V) (hx:x∉S): E G (insert x S)=E G S+D G S x:=by
  classical
  have hu : S ∪ {x} = insert x S :=by ext a;simp
  have hs : Disjoint S {x}:=by simpa using hx
  have h:=DegreeSeedCap32.cnt_square G hs
  rw [hu] at h
  have h1:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G (insert x S)
  have h2:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G S
  change 2*E G (insert x S)=DegreeSeedCap32.cnt G (insert x S) (insert x S) at h1
  change 2*E G S=DegreeSeedCap32.cnt G S S at h2
  have h3:DegreeSeedCap32.cnt G {x} S=D G S x:=by simp [DegreeSeedCap32.cnt,D]
  have h4:DegreeSeedCap32.cnt G {x} {x}=0:=by simp [DegreeSeedCap32.cnt]
  omega
theorem edge_erase (S:Finset V) (a:V) (ha:a∈S):
    E G (S.erase a)+D G S a=E G S:=by
  have h:=edge_insert G (S.erase a) a (by simp)
  rw [Finset.insert_erase ha] at h
  have h':=deg_erase G S a a ha
  simp at h'
  omega
theorem edge_two (S:Finset V) (x y:V) (hx:x∉S) (hy:y∉S) (hxy:x≠y):
    E G (insert x (insert y S))=E G S+D G S x+D G S y+(if G.Adj x y then 1 else 0):=by
  rw [edge_insert G (insert y S) x (by simpa using And.intro hxy hx),edge_insert G S y hy,deg_insert G S x y hy]
  omega
theorem cnt_erased (A B:Finset V) (a:V) (ha:a∈A):
    DegreeSeedCap32.cnt G (A.erase a) B + D G B a=DegreeSeedCap32.cnt G A B:=by
  exact Finset.sum_erase_add _ _ ha
end DegreeSetExchange32

namespace DegreeRamseyCode32
open Finset SimpleGraph DegreeSetExchange32
private abbrev Site:=Fin 10
private def mat {m:ℕ}(p:Fin m→Site×Site)(z:Fin m→Bool)(i j:Site):Bool:=
  (List.finRange m).any fun k=> z k && decide (p k=(i,j) ∨ p k=(j,i))
theorem iff_mat {m:ℕ}(p:Fin m→Site×Site)(z:Fin m→Bool)(i j:Site):
    mat p z i j=true ↔ ∃k,z k=true ∧ (p k=(i,j) ∨ p k=(j,i)):=by
  simp [mat]
private def row (A:Site→Site→Bool)(i:Site):ℕ:=#(univ.filter fun j=> A i j=true)
private def ordered (A:Site→Site→Bool):ℕ:=∑i,row A i
variable {V:Type} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
private def has {m:ℕ}(p:Fin m→Site×Site)(f:Site↪V):Prop:=
  ∀i j,G.Adj (f i) (f j) → ∃k,p k=(i,j) ∨ p k=(j,i)
omit [DecidableEq V] in
theorem realize {m:ℕ}(p:Fin m→Site×Site)(f:Site↪V)(hf:has G p f):
    ∃z:Fin m→Bool,∀i j,G.Adj (f i) (f j) ↔ mat p z i j=true:=by
  let z:= fun k:Fin m=> decide (G.Adj (f (p k).1) (f (p k).2))
  refine ⟨z,fun i j=>?_⟩
  rw [iff_mat]
  constructor
  · intro h
    obtain ⟨k,hk⟩:=hf i j h
    refine ⟨k,?_,hk⟩
    rcases hk with e|e
    · simp [z,e,h]
    · simp [z,e,h.symm]
  · rintro ⟨k,hk,e|e⟩
    · simpa [z,e] using hk
    · exact (show G.Adj (f j) (f i) by simpa [z,e] using hk).symm
omit [DecidableEq V] in
theorem mapD {A:Site→Site→Bool}(f:Site↪V)(rel:∀i j,G.Adj (f i) (f j) ↔ A i j=true)(i:Site):
    D G (univ.map f) (f i)=row A i:=by
  unfold D row
  rw [Finset.filter_map,Finset.card_map]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact rel i j
theorem mapE {A:Site→Site→Bool}(f:Site↪V)(rel:∀i j,G.Adj (f i) (f j) ↔ A i j=true):
    2*E G (univ.map f)=ordered A:=by
  rw [DegreeSeedMean32.two_mul_induce_edgeSet_ncard,Finset.sum_map]
  exact Finset.sum_congr rfl fun i _=> mapD G f rel i
end DegreeRamseyCode32

/-!
Both fixed patterns are complements of the published ten-site Ramsey graphs.
The following kernel calculation checks only the 128/32 possible edge masks,
not the external Ramsey numbers.  No SAT solver or external data is trusted.
-/
namespace DegreeRamseyTables32
open Finset DegreeRamseyCode32
private def p24:Fin 7→Site×Site:=![(0,1),(0,2),(1,2),(2,3),(1,4),(0,5),(5,6)]
private def p26:Fin 5→Site×Site:=![(0,1),(1,2),(2,3),(3,4),(4,5)]
private def contract26 (z:Fin 5→Bool):Prop:=
  let M:=mat p26 z
  ordered M≤10 ∧ (ordered M=10 → M 1 2=true ∧ row M 1=2 ∧ row M 2=2)
private def contract24 (z:Fin 7→Bool):Prop:=
  let M:=mat p24 z
  ¬(M 0 1=true ∧ M 0 2=true ∧ M 1 2=true) →
    ordered M≤10 ∨ (ordered M=12 ∧ (
    (row M 2=3 ∧ M 0 5=true ∧ row M 0=2 ∧ row M 5=2) ∨
    (row M 1=3 ∧ M 0 5=true ∧ row M 0=2 ∧ row M 5=2) ∨
    (row M 0=3 ∧ M 0 1=true ∧ M 0 2=true ∧ M 0 5=true ∧ row M 1=2 ∧ row M 2=2 ∧ row M 5=2)))
set_option maxRecDepth 8192 in
theorem table26:∀z:Fin 5→Bool,contract26 z:=by
  unfold contract26
  decide +kernel
set_option maxRecDepth 8192 in
theorem table24:∀z:Fin 7→Bool,contract24 z:=by
  unfold contract24
  decide +kernel
end DegreeRamseyTables32

/-!
The exchange obstruction at an internal vertex of a candidate seed.
Two exterior neighbours with a cheap replacement would form a sparse
larger seed.  Their common neighbour makes the added pair nonadjacent.
-/
namespace DegreeBoundary32
open Finset SimpleGraph DegreeSetExchange32
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
private def small (I:Finset V)(a:V)(d:ℕ):Finset V:= Iᶜ.filter (fun x=> D G I x=d ∧ G.Adj x a)
theorem unique {I:Finset V}{a:V}{d k:ℕ}(tri:G.CliqueFree 3)(ha:a∈I)
    (bound:E G I+2*d≤ k+D G I a+2)
    (bad:∀S:Finset V,S.card=I.card+1→k< E G S):
    (small G I a d).card≤1:=by
  classical
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra nxy
  have xh:=Finset.mem_filter.mp hx
  have yh:=Finset.mem_filter.mp hy
  change x∈Iᶜ ∧ D G I x=d ∧ G.Adj x a at xh
  change y∈Iᶜ ∧ D G I y=d ∧ G.Adj y a at yh
  have nx:x∉I:=Finset.mem_compl.mp xh.1
  have ny:y∉I:=Finset.mem_compl.mp yh.1
  have na:¬G.Adj x y:=fun h=> tri {a,x,y} (is3Clique_triple_iff.mpr ⟨xh.2.2.symm,yh.2.2.symm,h⟩)
  let J:=I.erase a
  have nx':x∉J:=fun h=> nx (Finset.mem_of_mem_erase h)
  have ny':y∉J:=fun h=> ny (Finset.mem_of_mem_erase h)
  have nx'':x∉insert y J:=by simpa using And.intro nxy nx'
  have sa:=Finset.card_erase_add_one ha
  have rr:(insert x (insert y J)).card=I.card+1:=by
    rw [Finset.card_insert_of_notMem nx'',Finset.card_insert_of_notMem ny']
    dsimp[J]; omega
  have lower:=bad _ rr
  have exactE:=edge_two G J x y nx' ny' nxy
  rw [if_neg na] at exactE
  have ea:=edge_erase G I a ha
  have dx:=deg_erase G I x a ha
  have dy:=deg_erase G I y a ha
  rw [if_pos xh.2.2,xh.2.1] at dx
  rw [if_pos yh.2.2,yh.2.1] at dy
  change E G J+D G I a=E G I at ea
  change D G J x+1=d at dx
  change D G J y+1=d at dy
  omega
omit [Fintype V] in
theorem lowerOne {I:Finset V} {k:ℕ} (bad:∀S:Finset V,S.card=I.card+1 → k< E G S)
    {x:V}(hx:x∉I):k< E G I+D G I x:=by
  have h:=bad (insert x I) (Finset.card_insert_of_notMem hx)
  rwa[edge_insert G I x hx] at h
theorem cnt_complement (A I:Finset V):
    DegreeSeedCap32.cnt G A I+DegreeSeedCap32.cnt G Iᶜ A=DegreeSeedCap32.cnt G A univ:=by
  have h:=DegreeSeedCap32.cnt_union G (show Disjoint I Iᶜ from disjoint_compl_right) A
  rw [Finset.union_compl,DegreeSeedCap32.cnt_comm G univ A,DegreeSeedCap32.cnt_comm G I A] at h
  exact h.symm
end DegreeBoundary32

namespace DegreeBoundaryTriple32
open Finset SimpleGraph DegreeSetExchange32 DegreeBoundary32
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
private def rare (J A:Finset V):Finset V:=Jᶜ.filter fun x=> D G J x=4 ∧ D G A x=3
omit [Fintype V] in
theorem deg_parts {J A:Finset V}(hA:A⊆J)(x:V):
    D G J x=D G A x+D G (J\A) x:=by
  classical
  have uni:A∪(J\A)=J:=Finset.union_sdiff_of_subset hA
  have dis:Disjoint A (J\A):=Finset.disjoint_sdiff
  unfold D
  conv_lhs => rw [←uni,Finset.filter_union]
  rw[Finset.card_union_of_disjoint (dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
theorem sum_small (J A:Finset V)(d:ℕ):
    ∑a∈A,(small G J a d).card = ∑x∈Jᶜ,if D G J x=d then D G A x else 0:=by
  classical
  simp only [small,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases eq:D G J x=d
  · rw [if_pos eq]
    calc (∑a∈A,if D G J x=d ∧ G.Adj x a then 1 else 0) = ∑a∈A,if G.Adj x a then 1 else 0:=by
           apply Finset.sum_congr rfl
           intro a _
           by_cases ad:G.Adj x a <;> simp [eq,ad]
         _ = D G A x:=(Finset.card_filter _ _).symm
  · simp [eq]
theorem bound {J A:Finset V} (hA:A⊆J)(ca:A.card=3)(lo:∀x∈Jᶜ,3≤ D G J x):
    6*Jᶜ.card ≤ DegreeSeedCap32.cnt G Jᶜ J+DegreeSeedCap32.cnt G Jᶜ (J\A)+
      (∑a∈A,(small G J a 3).card)+(rare G J A).card:=by
  classical
  let R:=Jᶜ
  let B:=J\A
  let U:=rare G J A
  have row:∀x∈R,6≤ D G J x+D G B x+(if D G J x=3 then D G A x else 0)+(if x∈U then 1 else 0):=by
    intro x hx
    have low:=lo x hx
    have split:=deg_parts G hA x
    change D G J x=D G A x+D G B x at split
    have cap:D G A x≤3:=(Finset.card_filter_le _ _).trans (by omega)
    have mem : x∈U ↔ D G J x=4 ∧ D G A x=3:=by
      change x∈Jᶜ.filter _ ↔ _
      simp [show x∈Jᶜ from hx]
    by_cases three:D G J x=3
    · rw [if_pos three];omega
    · rw [if_neg three]
      by_cases both:D G J x=4 ∧ D G A x=3
      · rw [if_pos (mem.mpr both)];omega
      · omega
  have all:=Finset.sum_le_sum row
  have us:(∑x∈R,if x∈U then 1 else 0)=U.card:=by
    rw [←Finset.card_filter]
    congr 1;ext x
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=> Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,h⟩⟩
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,us] at all
  rw [sum_small G J A 3,Nat.mul_comm 6]
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at all
  dsimp only [R,B,U,D,DegreeSeedCap32.cnt] at all ⊢
  exact all
end DegreeBoundaryTriple32

namespace DegreeBoundaryPair32
open Finset SimpleGraph DegreeSetExchange32 DegreeBoundary32
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
theorem bound {I:Finset V}{a b:V}{d:ℕ}(tri:G.CliqueFree 3)(ha:a∈I)(hb:b∈I)(ab:G.Adj a b)
    (low:∀x∈Iᶜ,d≤ D G I x):
    d*Iᶜ.card ≤ DegreeSeedCap32.cnt G Iᶜ ((I.erase a).erase b)+(small G I a d).card+(small G I b d).card:=by
  classical
  let R:=Iᶜ
  let W:=(I.erase a).erase b
  let A:=small G I a d
  let B:=small G I b d
  have ba:b∈I.erase a:=Finset.mem_erase.mpr ⟨ab.ne.symm,hb⟩
  have cv:(∀x∈R,d≤ D G W x+(if x∈A then 1 else 0)+(if x∈B then 1 else 0)):=by
    intro x hx
    have la:=low x hx
    have ca:=deg_erase G I x a ha
    have cb:=deg_erase G (I.erase a) x b ba
    change D G W x+(if G.Adj x b then 1 else 0)= D G (I.erase a) x at cb
    have ia : x∈A ↔ D G I x=d ∧ G.Adj x a := by
      change x∈Iᶜ.filter _ ↔ _
      simp [show x∈Iᶜ from hx]
    have ib : x∈B ↔ D G I x=d ∧ G.Adj x b := by
      change x∈Iᶜ.filter _ ↔ _
      simp [show x∈Iᶜ from hx]
    by_cases xa:G.Adj x a <;> by_cases xb:G.Adj x b
    · exact (tri {x,a,b} (is3Clique_triple_iff.mpr ⟨xa,xb,ab⟩)).elim
    · by_cases eq:D G I x=d
      · rw [if_pos (ia.mpr ⟨eq,xa⟩)];rw [if_pos xa] at ca;rw [if_neg xb] at cb;omega
      · rw [if_pos xa] at ca;rw [if_neg xb] at cb;omega
    · by_cases eq:D G I x=d
      · rw [if_pos (ib.mpr ⟨eq,xb⟩)];rw [if_neg xa] at ca;rw [if_pos xb] at cb;omega
      · rw [if_neg xa] at ca;rw [if_pos xb] at cb;omega
    · rw [if_neg xa] at ca;rw [if_neg xb] at cb;omega
  have sum:=Finset.sum_le_sum cv
  have cs (S:Finset V) (hs:S⊆R):
      (∑x∈R,if x∈S then 1 else 0)=S.card:=by
    rw [← Finset.card_filter]
    congr 1
    ext x; exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=> Finset.mem_filter.mpr ⟨hs h,h⟩⟩
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,cs A (Finset.filter_subset _ _),
    cs B (Finset.filter_subset _ _)] at sum
  simp only [Finset.sum_const, nsmul_eq_mul] at sum
  rw [Nat.mul_comm d]
  exact sum
end DegreeBoundaryPair32

/-! Shell exchange shared by both saturated six-edge order-24 seed shapes. -/
namespace DegreeRamsey24Common
open Finset SimpleGraph DegreeSetExchange32 DegreeBoundary32
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
theorem uniqueR {I:Finset V}{c a:V}(tri:G.CliqueFree 3)(hi:I.card=10)(ei:E G I=6)
    (hc:c∈I)(dc:D G I c=3)(ha:a∈I.erase c)(da:D G I a=2)
    (bad10:∀S:Finset V,S.card=10 → 5< E G S)
    (bad11:∀S:Finset V,S.card=11 → 8< E G S): (small G (I.erase c) a 3).card≤2:=by
  let J:=I.erase c
  have hj:J.card=9:=by have hh:=Finset.card_erase_add_one hc; dsimp[J]; omega
  have e:=edge_erase G I c hc
  change E G J+_=E G I at e
  have d:=deg_erase G I a c hc
  change D G J a+_=D G I a at d
  by_cases ac:G.Adj a c
  · have uI:=unique G (I:=I) (d:=3) tri (Finset.mem_of_mem_erase ha)
      (show E G I+2*3≤8+D G I a+2 by omega) (by simpa [hi] using bad11)
    have sub:small G J a 3⊆insert c (small G I a 3):=by
      intro x hx
      by_cases xc:x=c
      · simp[xc]
      apply Finset.mem_insert_of_mem
      have hh:=Finset.mem_filter.mp hx
      change x∈Jᶜ ∧ D G J x=3 ∧ G.Adj x a at hh
      have ni:x∉I:=fun h=> Finset.mem_compl.mp hh.1 (Finset.mem_erase.mpr ⟨xc,h⟩)
      have nac:¬G.Adj x c:=fun h=> tri {a,x,c} (is3Clique_triple_iff.mpr ⟨hh.2.2.symm,ac,h⟩)
      have rd:=deg_erase G I x c hc
      rw [if_neg nac,Nat.add_zero] at rd
      exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr ni,rd ▸ hh.2.1,hh.2.2⟩
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by omega))
  · rw [if_neg ac,Nat.add_zero] at d
    have uJ:=unique G (I:=J) (d:=3) tri ha
      (show E G J+2*3≤5+D G J a+2 by omega) (by simpa [hj] using bad10)
    exact uJ.trans (by decide)
theorem pairImpossible {I:Finset V}{c a b:V}(hm:24≤ Fintype.card V)(tri:G.CliqueFree 3)
    (hd:∀u:V,#(univ.filter (G.Adj u))≤6)(hi:I.card=10)(ei:E G I=6)
    (hc:c∈I)(dc:D G I c=3)(ha:a∈I.erase c)(hb:b∈I.erase c)
    (ab:G.Adj a b)(da:D G I a=2)(db:D G I b=2)
    (bad10:∀S:Finset V,S.card=10 → 5< E G S)
    (bad11:∀S:Finset V,S.card=11 → 8< E G S):False:=by
  let J:=I.erase c
  let W:=(J.erase a).erase b
  have hj:J.card=9:=by have hh:=Finset.card_erase_add_one hc;dsimp[J];omega
  have e:=edge_erase G I c hc
  change E G J+_=E G I at e
  have jlow:∀x∈Jᶜ,3≤ D G J x:=by
    intro x hx
    have h:=lowerOne G (I:=J) (k:=5) (by simpa [hj] using bad10) (Finset.mem_compl.mp hx)
    omega
  have ua:=uniqueR G tri hi ei hc dc ha da bad10 bad11
  have ub:=uniqueR G tri hi ei hc dc hb db bad10 bad11
  have ll:=DegreeBoundaryPair32.bound G tri ha hb ab jlow
  have b':b∈J.erase a:=Finset.mem_erase.mpr ⟨ab.ne.symm,hb⟩
  have ca:=Finset.card_erase_add_one ha
  have cb:=Finset.card_erase_add_one b'
  change (J.erase a).card+1=J.card at ca
  have wc:W.card=7:=by dsimp[W];omega
  have ra:=cnt_erased G J J a ha
  have rb:=cnt_erased G (J.erase a) J b b'
  change DegreeSeedCap32.cnt G W J+D G J b=_ at rb
  have a':=deg_erase G I a c hc
  have b'':=deg_erase G I b c hc
  change D G J a+_=D G I a at a'
  change D G J b+_=D G I b at b''
  have zz:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G J
  change 2*E G J=DegreeSeedCap32.cnt G J J at zz
  have cc:=cnt_complement G W J
  have cap:=DegreeSeedCap32.cnt_cap G hd W
  have rc : 15≤ Jᶜ.card := by rw[Finset.card_compl,hj];omega
  change 3*Jᶜ.card≤ DegreeSeedCap32.cnt G Jᶜ W+(small G J a 3).card+(small G J b 3).card at ll
  change (small G J a 3).card≤2 at ua
  change (small G J b 3).card≤2 at ub
  omega
end DegreeRamsey24Common

namespace DegreeRamsey24Triple
open Finset SimpleGraph DegreeSetExchange32 DegreeBoundary32 DegreeBoundaryTriple32
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
theorem rareProps {J A:Finset V}{c x:V}(tri:G.CliqueFree 3)(hA:A⊆J)(ca:A.card=3)
    (hc:c∉J)(dc:D G J c=3)(touch:∀a∈A,G.Adj c a)(hx:x∈rare G J A):
    x∉insert c (J\A) ∧ D G (insert c (J\A)) x=1 ∧ ∀a∈A,G.Adj x a:=by
  obtain ⟨ox,rx,ax⟩:=Finset.mem_filter.mp hx
  change x∈Jᶜ at ox
  change D G J x=4 at rx
  change D G A x=3 at ax
  have xc:x≠c:=by intro h;subst x;omega
  have nj:=Finset.mem_compl.mp ox
  have eq:A.filter (G.Adj x)=A:=Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    (by change A.card≤ D G A x;omega)
  have inh:∀a∈A,G.Adj x a:=by
    intro a ha
    have hh:a∈A.filter (G.Adj x):=by rw [eq]; exact ha
    exact (Finset.mem_filter.mp hh).2
  obtain ⟨a,ma⟩:=Finset.card_pos.mp (show 0< A.card by omega)
  have ac:=touch a ma
  have xa:=inh a ma
  have nxc:¬G.Adj x c:=fun h=> tri {a,x,c} (is3Clique_triple_iff.mpr ⟨xa.symm,ac.symm,h⟩)
  have t:=deg_parts G hA x
  have add:=deg_insert G (J\A) x c (fun h=> hc (Finset.mem_sdiff.mp h).1)
  rw [if_neg nxc] at add
  exact ⟨fun h=> (Finset.mem_insert.mp h).elim xc (fun b=> nj (Finset.mem_sdiff.mp b).1),by omega,inh⟩
theorem rareBound {J A:Finset V}{c:V}(tri:G.CliqueFree 3)(hA:A⊆J)(hj:J.card=9)(ca:A.card=3)
    (hc:c∉J)(dc:D G J c=3)(touch:∀a∈A,G.Adj c a)
    (empty:E G (insert c (J\A))=0)(bad9:∀S:Finset V,S.card=9 → 2< E G S):
    (rare G J A).card≤1:=by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra ne
  obtain ⟨nx,dx,mx⟩:=rareProps G tri hA ca hc dc touch hx
  obtain ⟨ny,dy,my⟩:=rareProps G tri hA ca hc dc touch hy
  obtain ⟨a,ma⟩:=Finset.card_pos.mp (show 0< A.card by omega)
  have nxy:¬G.Adj x y:=fun h=> tri {a,x,y} (is3Clique_triple_iff.mpr ⟨(mx a ma).symm,(my a ma).symm,h⟩)
  let K:=insert c (J\A)
  have nb:c∉J\A:=fun m=> hc (Finset.mem_sdiff.mp m).1
  have k7:K.card=7:=by rw[show K=insert c (J\A) from rfl,Finset.card_insert_of_notMem nb,Finset.card_sdiff_of_subset hA,hj,ca]
  have nx':x∉insert y K:=fun h=>(Finset.mem_insert.mp h).elim ne nx
  have nine:(insert x (insert y K)).card=9:=by rw[Finset.card_insert_of_notMem nx',Finset.card_insert_of_notMem ny,k7]
  have h:=bad9 _ nine
  have e:=edge_two G K x y nx ny ne
  rw [if_neg nxy] at e
  change E G K=0 at empty
  change D G K x=1 at dx
  change D G K y=1 at dy
  omega
end DegreeRamsey24Triple

namespace DegreeRamsey24Empty
open Finset SimpleGraph DegreeSetExchange32 DegreeBoundary32
variable {V:Type} [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
theorem complement (I A:Finset V)(c:V)(tri:G.CliqueFree 3)(sub:A⊆I)(ca:A.card=3)
    (touch:∀a∈A,G.Adj c a)(deg:∀a∈A,D G I a=2)(ei:E G I=6):E G (I\A)=0:=by
  classical
  have aa:DegreeSeedCap32.cnt G A A=0:=by
    unfold DegreeSeedCap32.cnt
    apply Finset.sum_eq_zero
    intro x hx
    have empty:A.filter (G.Adj x)=∅:=by
      apply Finset.filter_eq_empty_iff.mpr
      intro y hy H
      exact tri {c,x,y} (is3Clique_triple_iff.mpr ⟨touch x hx,touch y hy,H⟩)
    simp [empty]
  have ai:DegreeSeedCap32.cnt G A I=6:=by
    change (∑a∈A,D G I a)=6
    calc (∑a∈A,D G I a) = ∑_a∈A,2:=Finset.sum_congr rfl deg
         _ = _ :=by simp [ca]
  have ds:Disjoint A (I\A):=Finset.disjoint_sdiff
  have uni:A∪(I\A)=I:=Finset.union_sdiff_of_subset sub
  have cs:=DegreeSeedCap32.cnt_union G ds A
  rw [uni,DegreeSeedCap32.cnt_comm G I A] at cs
  have sq:=DegreeSeedCap32.cnt_square G ds
  rw [uni] at sq
  have z:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G I
  change 2*E G I=DegreeSeedCap32.cnt G I I at z
  have z':=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G (I\A)
  change 2*E G (I\A)=DegreeSeedCap32.cnt G (I\A) (I\A) at z'
  omega
end DegreeRamsey24Empty

namespace DegreeRamsey24Aggregate
open Finset SimpleGraph DegreeSetExchange32 DegreeBoundary32 DegreeBoundaryTriple32
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
theorem impossible {I A:Finset V}{c:V}(hm:24≤ Fintype.card V)(tri:G.CliqueFree 3)
    (hd:∀u:V,#(univ.filter (G.Adj u))≤6)(hi:I.card=10)(ei:E G I=6)
    (hc:c∈I)(dc:D G I c=3)(sub:A⊆I.erase c)(ca:A.card=3)
    (touch:∀a∈A,G.Adj c a)(deg:∀a∈A,D G I a=2)
    (bad9:∀S:Finset V,S.card=9→2< E G S)
    (bad10:∀S:Finset V,S.card=10→5< E G S)
    (bad11:∀S:Finset V,S.card=11→8< E G S):False:=by
  let J:=I.erase c
  let B:=J\A
  have sj:A⊆J:=sub
  have subI:A⊆I:=sj.trans (Finset.erase_subset _ _)
  have nc:c∉J:=Finset.notMem_erase _ _
  have nA:c∉A:=fun m=> nc (sj m)
  have hj:J.card=9:=by have hh:=Finset.card_erase_add_one hc;dsimp[J]; omega
  have bc:B.card=6:=by dsimp[B]; rw [Finset.card_sdiff_of_subset sj,hj,ca]
  have z:=edge_erase G I c hc
  change E G J+_=E G I at z
  have core:E G J=3:=by omega
  have d0:=deg_erase G I c c hc
  change D G J c+_=D G I c at d0
  have dj:D G J c=3:=by simpa [dc] using d0
  have dA:∀a∈A,D G J a=1:=by
    intro a ma
    have d:=deg_erase G I a c hc
    change D G J a+_=D G I a at d
    rw [if_pos (touch a ma).symm,deg a ma] at d
    omega
  have K:insert c B=I\A:=by
    ext x;by_cases xc:x=c
    · simp [xc,hc,nA]
    · simp [B,J,xc]
  have empty:=DegreeRamsey24Empty.complement G I A c tri subI ca touch deg ei
  rw [←K] at empty
  have ur:=DegreeRamsey24Triple.rareBound G tri sj hj ca nc dj touch empty bad9
  have jlow:∀x∈Jᶜ,3≤ D G J x:=by
    intro x hx
    have h:=lowerOne G (I:=J) (k:=5) (by simpa [hj] using bad10) (Finset.mem_compl.mp hx)
    omega
  have ll:=DegreeBoundaryTriple32.bound G sj ca jlow
  have capP: (∑a∈A,(small G J a 3).card)≤6:=by
    calc (∑a∈A,(small G J a 3).card) ≤ ∑_a∈A,2:=by
           apply Finset.sum_le_sum
           intro a ma
           exact DegreeRamsey24Common.uniqueR G tri hi ei hc dc (sj ma) (deg a ma) bad10 bad11
         _ = _ :=by simp [ca]
  have aj:DegreeSeedCap32.cnt G A J=3:=by
    change (∑a∈A,D G J a)=3
    calc (∑a∈A,D G J a)=∑_a∈A,1:=Finset.sum_congr rfl dA
         _ = _ :=by simp [ca]
  have uni:A∪B=J:=Finset.union_sdiff_of_subset sj
  have dis:Disjoint A B:=Finset.disjoint_sdiff
  have plus:=DegreeSeedCap32.cnt_union G dis J
  rw[uni] at plus
  have jj:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G J
  change 2*E G J=DegreeSeedCap32.cnt G J J at jj
  have compJ:=cnt_complement G J J
  have compB:=cnt_complement G B J
  have capJ:=DegreeSeedCap32.cnt_cap G hd J
  have capB:=DegreeSeedCap32.cnt_cap G hd B
  have rc : 15≤ Jᶜ.card := by rw[Finset.card_compl,hj];omega
  change 6*Jᶜ.card≤ DegreeSeedCap32.cnt G Jᶜ J+DegreeSeedCap32.cnt G Jᶜ B+_+_ at ll
  omega
end DegreeRamsey24Aggregate

/-! # Exact discrete sparse-seed extension in the two order-24/26 cases.
Source of the degree-cap greedy recurrence: Razborov, More about sparse halves
in triangle-free graphs, arXiv:2104.09406, §4.6, (25)–(27). We specialize
this published recurrence to the two nontrivial ordinary maximum-degree-six
orders, using genuine induced-edge counts rather than assuming a triangle-free
supergraph retains the same degree bound. -/
namespace DegreeGreedySeeds32
open Finset SimpleGraph
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
theorem step24x11 (hn:Fintype.card V=24)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=11)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤8):
    ∃ S:Finset V,S.card=12 ∧ (G.induce (S:Set V)).edgeSet.ncard≤11:=by
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,hc,hm⟩:=DegreeSeedCap32.capProfile G (k:=11) (h:=12) I hn hi
    (by decide) (by decide) (by decide) hd hbad
  norm_num at hb hc hm
  omega
theorem seed24x11 (hn:Fintype.card V=24)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=11)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤8):
    ∃ S:Finset V,S.card=12 ∧ (G.induce (S:Set V)).edgeSet.ncard≤11:=by
  exact step24x11 G hn hd I hi he
theorem step24x10 (hn:Fintype.card V=24)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=10)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤5):
    ∃ S:Finset V,S.card=11 ∧ (G.induce (S:Set V)).edgeSet.ncard≤8:=by
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,hc,hm⟩:=DegreeSeedCap32.capProfile G (k:=8) (h:=11) I hn hi
    (by decide) (by decide) (by decide) hd hbad
  norm_num at hb hc hm
  omega
theorem seed24x10 (hn:Fintype.card V=24)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=10)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤5):
    ∃ S:Finset V,S.card=12 ∧ (G.induce (S:Set V)).edgeSet.ncard≤11:=by
  obtain ⟨J,hj,se⟩:=step24x10 G hn hd I hi he
  exact seed24x11 G hn hd J hj se
theorem step24x9 (hn:Fintype.card V=24)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=9)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤2):
    ∃ S:Finset V,S.card=10 ∧ (G.induce (S:Set V)).edgeSet.ncard≤5:=by
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,hc,hm⟩:=DegreeSeedCap32.capProfile G (k:=5) (h:=10) I hn hi
    (by decide) (by decide) (by decide) hd hbad
  norm_num at hb hc hm
  omega
theorem seed24x9 (hn:Fintype.card V=24)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=9)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤2):
    ∃ S:Finset V,S.card=12 ∧ (G.induce (S:Set V)).edgeSet.ncard≤11:=by
  obtain ⟨J,hj,se⟩:=step24x9 G hn hd I hi he
  exact seed24x10 G hn hd J hj se
theorem step26x12 (hn:Fintype.card V=26)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=12)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤10):
    ∃ S:Finset V,S.card=13 ∧ (G.induce (S:Set V)).edgeSet.ncard≤13:=by
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,hc,hm⟩:=DegreeSeedCap32.capProfile G (k:=13) (h:=13) I hn hi
    (by decide) (by decide) (by decide) hd hbad
  norm_num at hb hc hm
  omega
theorem seed26x12 (hn:Fintype.card V=26)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=12)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤10):
    ∃ S:Finset V,S.card=13 ∧ (G.induce (S:Set V)).edgeSet.ncard≤13:=by
  exact step26x12 G hn hd I hi he
theorem step26x11 (hn:Fintype.card V=26)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=11)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤7):
    ∃ S:Finset V,S.card=12 ∧ (G.induce (S:Set V)).edgeSet.ncard≤10:=by
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,hc,hm⟩:=DegreeSeedCap32.capProfile G (k:=10) (h:=12) I hn hi
    (by decide) (by decide) (by decide) hd hbad
  norm_num at hb hc hm
  omega
theorem seed26x11 (hn:Fintype.card V=26)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=11)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤7):
    ∃ S:Finset V,S.card=13 ∧ (G.induce (S:Set V)).edgeSet.ncard≤13:=by
  obtain ⟨J,hj,se⟩:=step26x11 G hn hd I hi he
  exact seed26x12 G hn hd J hj se
theorem step26x10 (hn:Fintype.card V=26)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=10)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤4):
    ∃ S:Finset V,S.card=11 ∧ (G.induce (S:Set V)).edgeSet.ncard≤7:=by
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,hc,hm⟩:=DegreeSeedCap32.capProfile G (k:=7) (h:=11) I hn hi
    (by decide) (by decide) (by decide) hd hbad
  norm_num at hb hc hm
  omega
theorem seed26x10 (hn:Fintype.card V=26)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=10)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤4):
    ∃ S:Finset V,S.card=13 ∧ (G.induce (S:Set V)).edgeSet.ncard≤13:=by
  obtain ⟨J,hj,se⟩:=step26x10 G hn hd I hi he
  exact seed26x11 G hn hd J hj se
theorem step26x9 (hn:Fintype.card V=26)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=9)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤2):
    ∃ S:Finset V,S.card=10 ∧ (G.induce (S:Set V)).edgeSet.ncard≤4:=by
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,hc,hm⟩:=DegreeSeedCap32.capProfile G (k:=4) (h:=10) I hn hi
    (by decide) (by decide) (by decide) hd hbad
  norm_num at hb hc hm
  omega
theorem seed26x9 (hn:Fintype.card V=26)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=9)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤2):
    ∃ S:Finset V,S.card=13 ∧ (G.induce (S:Set V)).edgeSet.ncard≤13:=by
  obtain ⟨J,hj,se⟩:=step26x9 G hn hd I hi he
  exact seed26x10 G hn hd J hj se
theorem step26x8 (hn:Fintype.card V=26)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=8)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤0):
    ∃ S:Finset V,S.card=9 ∧ (G.induce (S:Set V)).edgeSet.ncard≤2:=by
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,hc,hm⟩:=DegreeSeedCap32.capProfile G (k:=2) (h:=9) I hn hi
    (by decide) (by decide) (by decide) hd hbad
  norm_num at hb hc hm
  omega
theorem seed26x8 (hn:Fintype.card V=26)(hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=8)
    (he:(G.induce (I:Set V)).edgeSet.ncard≤0):
    ∃ S:Finset V,S.card=13 ∧ (G.induce (S:Set V)).edgeSet.ncard≤13:=by
  obtain ⟨J,hj,se⟩:=step26x8 G hn hd I hi he
  exact seed26x9 G hn hd J hj se
end DegreeGreedySeeds32

namespace DegreeRamsey24Shapes
open Finset SimpleGraph DegreeSetExchange32 DegreeBoundary32
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
private def Shape (I:Finset V):Prop:=∃c∈I,D G I c=3 ∧
  ((∃a∈I.erase c,∃b∈I.erase c,G.Adj a b ∧ D G I a=2 ∧ D G I b=2) ∨
   (∃A:Finset V,A⊆I.erase c ∧ A.card=3 ∧ (∀a∈A,G.Adj c a) ∧ ∀a∈A,D G I a=2))
theorem seeds (hm:24≤ Fintype.card V)(tri:G.CliqueFree 3)
    (hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=10)(he:E G I≤6)
    (shape:E G I=6→Shape G I):
    (∃S:Finset V,S.card=9 ∧ E G S≤2) ∨ (∃S:Finset V,S.card=10 ∧ E G S≤5) ∨
    (∃S:Finset V,S.card=11 ∧ E G S≤8):=by
  by_contra! h
  obtain ⟨h9,h10,h11⟩:=h
  have eq:E G I=6:=by have hs:=h10 I hi;omega
  obtain ⟨c,hc,dc,hs⟩:=shape eq
  rcases hs with ⟨a,ha,b,hb,ab,da,db⟩|⟨A,sub,ca,touch,deg⟩
  · exact DegreeRamsey24Common.pairImpossible G hm tri hd hi eq hc dc ha hb ab da db h10 h11
  · exact DegreeRamsey24Aggregate.impossible G hm tri hd hi eq hc dc sub ca touch deg h9 h10 h11
theorem sparse (hn:Fintype.card V=24)(tri:G.CliqueFree 3)
    (hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=10)(he:E G I≤6)
    (shape:E G I=6→Shape G I):∃S:Finset V,S.card=12 ∧ 50*E G S≤24^2:=by
  rcases seeds G (by omega) tri hd I hi he shape with ⟨S,hs,se⟩|⟨S,hs,se⟩|⟨S,hs,se⟩
  · obtain ⟨J,c,e⟩:=DegreeGreedySeeds32.seed24x9 G hn hd S hs se
    exact ⟨J,c,by change 50*(G.induce (J:Set V)).edgeSet.ncard≤24^2;omega⟩
  · obtain ⟨J,c,e⟩:=DegreeGreedySeeds32.seed24x10 G hn hd S hs se
    exact ⟨J,c,by change 50*(G.induce (J:Set V)).edgeSet.ncard≤24^2;omega⟩
  · obtain ⟨J,c,e⟩:=DegreeGreedySeeds32.seed24x11 G hn hd S hs se
    exact ⟨J,c,by change 50*(G.induce (J:Set V)).edgeSet.ncard≤24^2;omega⟩
end DegreeRamsey24Shapes

/-!
The local obstruction at order 26 is a ten-set inducing at most five
edges and, in the tight case, an adjacent pair of internal degree two.
The path-on-six Ramsey pattern of Brinkmann–Goedgebeur–Schlage-Puchta
qualifies. The finite Ramsey existence claim is not an implicit axiom.
-/
namespace DegreeRamsey26
open Finset SimpleGraph DegreeSetExchange32 DegreeBoundary32
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
theorem seeds (hm:26≤ Fintype.card V)(tri:G.CliqueFree 3)
    (hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=10)(he:E G I≤5)
    (shape:E G I=5 → ∃a∈I,∃b∈I,G.Adj a b ∧ D G I a=2 ∧ D G I b=2):
    (∃S:Finset V,S.card=10 ∧ E G S≤4) ∨ (∃S:Finset V,S.card=11 ∧ E G S≤7):=by
  by_cases q:E G I≤4
  · exact Or.inl ⟨I,hi,q⟩
  right
  have eq:E G I=5:=by omega
  obtain ⟨a,ha,b,hb,ab,da,db⟩:=shape eq
  by_contra! hh
  have bad:∀S:Finset V,S.card=I.card+1→7< E G S:=by simpa [hi] using hh
  have lo:∀x∈Iᶜ,3≤ D G I x:=by
    intro x hx
    have H:=lowerOne G bad (Finset.mem_compl.mp hx)
    omega
  have ua:=unique G (I:=I) (d:=3) tri ha (show E G I+2*3 ≤ 7+D G I a+2 by omega) bad
  have ub:=unique G (I:=I) (d:=3) tri hb (show E G I+2*3 ≤ 7+D G I b+2 by omega) bad
  have ll:=DegreeBoundaryPair32.bound G tri ha hb ab lo
  let W:=(I.erase a).erase b
  have ha':b∈I.erase a:=Finset.mem_erase.mpr ⟨ab.ne.symm,hb⟩
  have ca:=Finset.card_erase_add_one ha
  have cb:=Finset.card_erase_add_one ha'
  have wc:W.card=8:=by dsimp[W];omega
  have ra:=cnt_erased G I I a ha
  have rb:=cnt_erased G (I.erase a) I b ha'
  have zz:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G I
  change 2*E G I=DegreeSeedCap32.cnt G I I at zz
  have cc:=cnt_complement G W I
  have cap:=DegreeSeedCap32.cnt_cap G hd W
  have rc : 16≤ Iᶜ.card := by rw[Finset.card_compl,hi];omega
  change DegreeSeedCap32.cnt G W I+D G I b=_ at rb
  change 3*Iᶜ.card≤ DegreeSeedCap32.cnt G Iᶜ W+_+_ at ll
  omega
theorem sparse (hn:Fintype.card V=26)(tri:G.CliqueFree 3)
    (hd:∀u:V,#(univ.filter (G.Adj u))≤6)(I:Finset V)(hi:I.card=10)(he:E G I≤5)
    (shape:E G I=5 → ∃a∈I,∃b∈I,G.Adj a b ∧ D G I a=2 ∧ D G I b=2):
    ∃S:Finset V,S.card=13 ∧ 50*E G S≤26^2:=by
  rcases seeds G (by omega) tri hd I hi he shape with ⟨S,hs,se⟩|⟨S,hs,se⟩
  · obtain ⟨J,c,e⟩:=DegreeGreedySeeds32.seed26x10 G hn hd S hs se
    exact ⟨J,c,by change 50*(G.induce (J:Set V)).edgeSet.ncard≤26^2;omega⟩
  · obtain ⟨J,c,e⟩:=DegreeGreedySeeds32.seed26x11 G hn hd S hs se
    exact ⟨J,c,by change 50*(G.induce (J:Set V)).edgeSet.ncard≤26^2;omega⟩
end DegreeRamsey26

namespace DegreeRamseyPhysical32
open Finset SimpleGraph DegreeSetExchange32 DegreeRamseyCode32 DegreeRamseyTables32
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
omit [Fintype V] in
theorem decode26 (f:Site↪V)(hf:has G p26 f):
    ∃I:Finset V,I.card=10 ∧ E G I≤5 ∧
    (E G I=5 → ∃a∈I,∃b∈I,G.Adj a b ∧ D G I a=2 ∧ D G I b=2):=by
  obtain ⟨z,rel⟩:=realize G p26 f hf
  let I:Finset V:=univ.map f
  have inside (i:Site):f i∈I:=Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have sz:I.card=10:=by simp [I,Site]
  have en:=mapE G f rel
  change 2*E G I=_ at en
  obtain ⟨le10,five⟩:=table26 z
  refine ⟨I,sz,by omega,?_⟩
  intro eq
  obtain ⟨ab,da,db⟩:=five (by omega)
  exact ⟨f 1,inside 1,f 2,inside 2,(rel 1 2).mpr ab,(mapD G f rel 1).trans da,(mapD G f rel 2).trans db⟩
omit [Fintype V] in
theorem decode24 (tri:G.CliqueFree 3)(f:Site↪V)(hf:has G p24 f):
    ∃I:Finset V,I.card=10 ∧ E G I≤6 ∧ (E G I=6→ DegreeRamsey24Shapes.Shape G I):=by
  obtain ⟨z,rel⟩:=realize G p24 f hf
  let M:=mat p24 z
  let I:Finset V:=univ.map f
  have inside (i:Site):f i∈I:=Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have outside {i j:Site}(ne:i≠j):f i∈I.erase (f j):=Finset.mem_erase.mpr ⟨f.injective.ne ne,inside i⟩
  have sz:I.card=10:=by simp [I,Site]
  have en:=mapE G f rel
  change 2*E G I=ordered M at en
  have d:∀i:Site,D G I (f i)=row M i:=fun i=> mapD G f rel i
  have no:¬(M 0 1=true ∧ M 0 2=true ∧ M 1 2=true):=fun h=> tri {f 0,f 1,f 2}
    (is3Clique_triple_iff.mpr ⟨(rel 0 1).mpr h.1,(rel 0 2).mpr h.2.1,(rel 1 2).mpr h.2.2⟩)
  rcases table24 z no with few | ⟨six,h⟩
  · change ordered M≤10 at few
    exact ⟨I,sz,by omega,by omega⟩
  change ordered M=12 at six
  refine ⟨I,sz,by omega,fun _=>?_⟩
  rcases h with ⟨dc,adj,da,db⟩|⟨dc,adj,da,db⟩|⟨dc,e1,e2,e5,d1,d2,d5⟩
  · exact ⟨f 2,inside 2,(d 2).trans dc,Or.inl ⟨f 0,outside (by decide),f 5,outside (by decide),
      (rel 0 5).mpr adj,(d 0).trans da,(d 5).trans db⟩⟩
  · exact ⟨f 1,inside 1,(d 1).trans dc,Or.inl ⟨f 0,outside (by decide),f 5,outside (by decide),
      (rel 0 5).mpr adj,(d 0).trans da,(d 5).trans db⟩⟩
  · let B:Finset Site:={1,2,5}
    let A:=B.map f
    have mem {x:V}(hx:x∈A): x=f 1 ∨ x=f 2 ∨ x=f 5:=by
      obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hx
      rcases (show i=1 ∨ i=2 ∨ i=5 by simpa [B] using hi) with rfl|rfl|rfl <;> simp
    have sub:A⊆I.erase (f 0):=by
      intro x hx
      rcases mem hx with rfl|rfl|rfl <;> exact outside (by decide)
    have ca:A.card=3:=by rw [show A=B.map f from rfl,Finset.card_map];decide
    refine ⟨f 0,inside 0,(d 0).trans dc,Or.inr ⟨A,sub,ca,?_,?_⟩⟩
    · intro x hx;rcases mem hx with rfl|rfl|rfl
      · exact (rel 0 1).mpr e1
      · exact (rel 0 2).mpr e2
      · exact (rel 0 5).mpr e5
    · intro x hx;rcases mem hx with rfl|rfl|rfl
      · exact (d 1).trans d1
      · exact (d 2).trans d2
      · exact (d 5).trans d5
end DegreeRamseyPhysical32

/-!
A one-step exact integral form of the sparse-seed extension in
A. Razborov, "More about sparse halves in triangle-free graphs", §4.6.
The hypothesis is a finite integer comparison, not a graph oracle.
-/
namespace DegreeGreedyAny32
open Finset SimpleGraph
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
theorem one {n t d k l:ℕ} (hn:Fintype.card V=n) (ht:t+2≤ n)
    (hd:∀u:V,#(univ.filter (G.Adj u))≤ d)
    (hc:∀ e:Fin (k+1), 2*(d*t-2*(e:ℕ)) < (2*(l+1)-2*(e:ℕ))*(n-t))
    (hI:∃I:Finset V,I.card=t ∧ (G.induce (I:Set V)).edgeSet.ncard≤ k):
    ∃J:Finset V,J.card=t+1 ∧ (G.induce (J:Set V)).edgeSet.ncard≤ l:=by
  obtain ⟨I,hi,he⟩:=hI
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,_hc,hm⟩:=DegreeSeedCap32.capProfile G
    (k:=l) (h:=t+1) I hn hi (by omega) (by omega) ht hd hbad
  let e:= (G.induce (I:Set V)).edgeSet.ncard
  change a=2*e at ha
  have hh:= hc ⟨e,by dsimp[e];omega⟩
  change 2*(d*t-2*e)< (2*(l+1)-2*e)*(n-t) at hh
  have hur:t+1-t=1:=by omega
  rw [hur] at hm
  simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_mul, Nat.add_zero] at hm
  rw [show 2*1*(n-t-1)*b = (2*b)*(n-t-1) by ring] at hm
  have h := Nat.le_of_mul_le_mul_right hm (by omega)
  rw [ha] at h hb
  have bx : b ≤ d*t-2*e := by omega
  omega
end DegreeGreedyAny32

/-! Explicit all-orders tail for ordinary maximum degree six.
For 30–37 use the integer recurrence; beyond this a single exact random
half expectation suffices. No triangle-free hypothesis is needed. -/
namespace DegreeGreedyFar32
open Finset SimpleGraph
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
theorem at28 (hn:Fintype.card V=28)(hd:∀u:V,#(univ.filter (G.Adj u))≤6) (h8:∃I:Finset V,I.card=8 ∧ (G.induce (I:Set V)).edgeSet.ncard≤0):
    ∃S:Finset V,S.card=14 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤28^2:=by
  have h9:=DegreeGreedyAny32.one G (t:=8) (k:=0) (l:=2) hn (by decide) hd (by decide +kernel) h8
  have h10:=DegreeGreedyAny32.one G (t:=9) (k:=2) (l:=4) hn (by decide) hd (by decide +kernel) h9
  have h11:=DegreeGreedyAny32.one G (t:=10) (k:=4) (l:=6) hn (by decide) hd (by decide +kernel) h10
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=6) (l:=9) hn (by decide) hd (by decide +kernel) h11
  have h13:=DegreeGreedyAny32.one G (t:=12) (k:=9) (l:=12) hn (by decide) hd (by decide +kernel) h12
  have h14:=DegreeGreedyAny32.one G (t:=13) (k:=12) (l:=15) hn (by decide) hd (by decide +kernel) h13
  obtain ⟨S,hS,hE⟩:=h14
  exact ⟨S,hS,by omega⟩
theorem at29 (hn:Fintype.card V=29)(hd:∀u:V,#(univ.filter (G.Adj u))≤6) (h8:∃I:Finset V,I.card=8 ∧ (G.induce (I:Set V)).edgeSet.ncard≤0):
    ∃S:Finset V,S.card=14 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤29^2:=by
  have h9:=DegreeGreedyAny32.one G (t:=8) (k:=0) (l:=2) hn (by decide) hd (by decide +kernel) h8
  have h10:=DegreeGreedyAny32.one G (t:=9) (k:=2) (l:=4) hn (by decide) hd (by decide +kernel) h9
  have h11:=DegreeGreedyAny32.one G (t:=10) (k:=4) (l:=6) hn (by decide) hd (by decide +kernel) h10
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=6) (l:=9) hn (by decide) hd (by decide +kernel) h11
  have h13:=DegreeGreedyAny32.one G (t:=12) (k:=9) (l:=12) hn (by decide) hd (by decide +kernel) h12
  have h14:=DegreeGreedyAny32.one G (t:=13) (k:=12) (l:=15) hn (by decide) hd (by decide +kernel) h13
  obtain ⟨S,hS,hE⟩:=h14
  exact ⟨S,hS,by omega⟩
theorem at30 (hn:Fintype.card V=30)(hd:∀u:V,#(univ.filter (G.Adj u))≤6):
    ∃S:Finset V,S.card=15 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤30^2:=by
  have h0:∃I:Finset V,I.card=0 ∧ (G.induce (I:Set V)).edgeSet.ncard≤0:=by
    refine ⟨∅,rfl,?_⟩; have ee:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G (∅:Finset V); simp only [Finset.sum_empty] at ee; omega
  have h1:=DegreeGreedyAny32.one G (t:=0) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h0
  have h2:=DegreeGreedyAny32.one G (t:=1) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h1
  have h3:=DegreeGreedyAny32.one G (t:=2) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h2
  have h4:=DegreeGreedyAny32.one G (t:=3) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h3
  have h5:=DegreeGreedyAny32.one G (t:=4) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h4
  have h6:=DegreeGreedyAny32.one G (t:=5) (k:=0) (l:=1) hn (by decide) hd (by decide +kernel) h5
  have h7:=DegreeGreedyAny32.one G (t:=6) (k:=1) (l:=2) hn (by decide) hd (by decide +kernel) h6
  have h8:=DegreeGreedyAny32.one G (t:=7) (k:=2) (l:=3) hn (by decide) hd (by decide +kernel) h7
  have h9:=DegreeGreedyAny32.one G (t:=8) (k:=3) (l:=4) hn (by decide) hd (by decide +kernel) h8
  have h10:=DegreeGreedyAny32.one G (t:=9) (k:=4) (l:=6) hn (by decide) hd (by decide +kernel) h9
  have h11:=DegreeGreedyAny32.one G (t:=10) (k:=6) (l:=8) hn (by decide) hd (by decide +kernel) h10
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=8) (l:=10) hn (by decide) hd (by decide +kernel) h11
  have h13:=DegreeGreedyAny32.one G (t:=12) (k:=10) (l:=12) hn (by decide) hd (by decide +kernel) h12
  have h14:=DegreeGreedyAny32.one G (t:=13) (k:=12) (l:=15) hn (by decide) hd (by decide +kernel) h13
  have h15:=DegreeGreedyAny32.one G (t:=14) (k:=15) (l:=18) hn (by decide) hd (by decide +kernel) h14
  obtain ⟨S,hS,hE⟩:=h15
  exact ⟨S,hS,by omega⟩
theorem at31 (hn:Fintype.card V=31)(hd:∀u:V,#(univ.filter (G.Adj u))≤6):
    ∃S:Finset V,S.card=15 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤31^2:=by
  have h0:∃I:Finset V,I.card=0 ∧ (G.induce (I:Set V)).edgeSet.ncard≤0:=by
    refine ⟨∅,rfl,?_⟩; have ee:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G (∅:Finset V); simp only [Finset.sum_empty] at ee; omega
  have h1:=DegreeGreedyAny32.one G (t:=0) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h0
  have h2:=DegreeGreedyAny32.one G (t:=1) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h1
  have h3:=DegreeGreedyAny32.one G (t:=2) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h2
  have h4:=DegreeGreedyAny32.one G (t:=3) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h3
  have h5:=DegreeGreedyAny32.one G (t:=4) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h4
  have h6:=DegreeGreedyAny32.one G (t:=5) (k:=0) (l:=1) hn (by decide) hd (by decide +kernel) h5
  have h7:=DegreeGreedyAny32.one G (t:=6) (k:=1) (l:=2) hn (by decide) hd (by decide +kernel) h6
  have h8:=DegreeGreedyAny32.one G (t:=7) (k:=2) (l:=3) hn (by decide) hd (by decide +kernel) h7
  have h9:=DegreeGreedyAny32.one G (t:=8) (k:=3) (l:=4) hn (by decide) hd (by decide +kernel) h8
  have h10:=DegreeGreedyAny32.one G (t:=9) (k:=4) (l:=6) hn (by decide) hd (by decide +kernel) h9
  have h11:=DegreeGreedyAny32.one G (t:=10) (k:=6) (l:=8) hn (by decide) hd (by decide +kernel) h10
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=8) (l:=10) hn (by decide) hd (by decide +kernel) h11
  have h13:=DegreeGreedyAny32.one G (t:=12) (k:=10) (l:=12) hn (by decide) hd (by decide +kernel) h12
  have h14:=DegreeGreedyAny32.one G (t:=13) (k:=12) (l:=15) hn (by decide) hd (by decide +kernel) h13
  have h15:=DegreeGreedyAny32.one G (t:=14) (k:=15) (l:=18) hn (by decide) hd (by decide +kernel) h14
  obtain ⟨S,hS,hE⟩:=h15
  exact ⟨S,hS,by omega⟩
theorem at32 (hn:Fintype.card V=32)(hd:∀u:V,#(univ.filter (G.Adj u))≤6):
    ∃S:Finset V,S.card=16 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤32^2:=by
  have h0:∃I:Finset V,I.card=0 ∧ (G.induce (I:Set V)).edgeSet.ncard≤0:=by
    refine ⟨∅,rfl,?_⟩; have ee:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G (∅:Finset V); simp only [Finset.sum_empty] at ee; omega
  have h1:=DegreeGreedyAny32.one G (t:=0) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h0
  have h2:=DegreeGreedyAny32.one G (t:=1) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h1
  have h3:=DegreeGreedyAny32.one G (t:=2) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h2
  have h4:=DegreeGreedyAny32.one G (t:=3) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h3
  have h5:=DegreeGreedyAny32.one G (t:=4) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h4
  have h6:=DegreeGreedyAny32.one G (t:=5) (k:=0) (l:=1) hn (by decide) hd (by decide +kernel) h5
  have h7:=DegreeGreedyAny32.one G (t:=6) (k:=1) (l:=2) hn (by decide) hd (by decide +kernel) h6
  have h8:=DegreeGreedyAny32.one G (t:=7) (k:=2) (l:=3) hn (by decide) hd (by decide +kernel) h7
  have h9:=DegreeGreedyAny32.one G (t:=8) (k:=3) (l:=4) hn (by decide) hd (by decide +kernel) h8
  have h10:=DegreeGreedyAny32.one G (t:=9) (k:=4) (l:=6) hn (by decide) hd (by decide +kernel) h9
  have h11:=DegreeGreedyAny32.one G (t:=10) (k:=6) (l:=8) hn (by decide) hd (by decide +kernel) h10
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=8) (l:=10) hn (by decide) hd (by decide +kernel) h11
  have h13:=DegreeGreedyAny32.one G (t:=12) (k:=10) (l:=12) hn (by decide) hd (by decide +kernel) h12
  have h14:=DegreeGreedyAny32.one G (t:=13) (k:=12) (l:=14) hn (by decide) hd (by decide +kernel) h13
  have h15:=DegreeGreedyAny32.one G (t:=14) (k:=14) (l:=17) hn (by decide) hd (by decide +kernel) h14
  have h16:=DegreeGreedyAny32.one G (t:=15) (k:=17) (l:=20) hn (by decide) hd (by decide +kernel) h15
  obtain ⟨S,hS,hE⟩:=h16
  exact ⟨S,hS,by omega⟩
theorem at33 (hn:Fintype.card V=33)(hd:∀u:V,#(univ.filter (G.Adj u))≤6):
    ∃S:Finset V,S.card=16 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤33^2:=by
  have h0:∃I:Finset V,I.card=0 ∧ (G.induce (I:Set V)).edgeSet.ncard≤0:=by
    refine ⟨∅,rfl,?_⟩; have ee:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G (∅:Finset V); simp only [Finset.sum_empty] at ee; omega
  have h1:=DegreeGreedyAny32.one G (t:=0) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h0
  have h2:=DegreeGreedyAny32.one G (t:=1) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h1
  have h3:=DegreeGreedyAny32.one G (t:=2) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h2
  have h4:=DegreeGreedyAny32.one G (t:=3) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h3
  have h5:=DegreeGreedyAny32.one G (t:=4) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h4
  have h6:=DegreeGreedyAny32.one G (t:=5) (k:=0) (l:=1) hn (by decide) hd (by decide +kernel) h5
  have h7:=DegreeGreedyAny32.one G (t:=6) (k:=1) (l:=2) hn (by decide) hd (by decide +kernel) h6
  have h8:=DegreeGreedyAny32.one G (t:=7) (k:=2) (l:=3) hn (by decide) hd (by decide +kernel) h7
  have h9:=DegreeGreedyAny32.one G (t:=8) (k:=3) (l:=4) hn (by decide) hd (by decide +kernel) h8
  have h10:=DegreeGreedyAny32.one G (t:=9) (k:=4) (l:=5) hn (by decide) hd (by decide +kernel) h9
  have h11:=DegreeGreedyAny32.one G (t:=10) (k:=5) (l:=7) hn (by decide) hd (by decide +kernel) h10
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=7) (l:=9) hn (by decide) hd (by decide +kernel) h11
  have h13:=DegreeGreedyAny32.one G (t:=12) (k:=9) (l:=11) hn (by decide) hd (by decide +kernel) h12
  have h14:=DegreeGreedyAny32.one G (t:=13) (k:=11) (l:=13) hn (by decide) hd (by decide +kernel) h13
  have h15:=DegreeGreedyAny32.one G (t:=14) (k:=13) (l:=16) hn (by decide) hd (by decide +kernel) h14
  have h16:=DegreeGreedyAny32.one G (t:=15) (k:=16) (l:=19) hn (by decide) hd (by decide +kernel) h15
  obtain ⟨S,hS,hE⟩:=h16
  exact ⟨S,hS,by omega⟩
theorem at34 (hn:Fintype.card V=34)(hd:∀u:V,#(univ.filter (G.Adj u))≤6):
    ∃S:Finset V,S.card=17 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤34^2:=by
  have h0:∃I:Finset V,I.card=0 ∧ (G.induce (I:Set V)).edgeSet.ncard≤0:=by
    refine ⟨∅,rfl,?_⟩; have ee:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G (∅:Finset V); simp only [Finset.sum_empty] at ee; omega
  have h1:=DegreeGreedyAny32.one G (t:=0) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h0
  have h2:=DegreeGreedyAny32.one G (t:=1) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h1
  have h3:=DegreeGreedyAny32.one G (t:=2) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h2
  have h4:=DegreeGreedyAny32.one G (t:=3) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h3
  have h5:=DegreeGreedyAny32.one G (t:=4) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h4
  have h6:=DegreeGreedyAny32.one G (t:=5) (k:=0) (l:=1) hn (by decide) hd (by decide +kernel) h5
  have h7:=DegreeGreedyAny32.one G (t:=6) (k:=1) (l:=2) hn (by decide) hd (by decide +kernel) h6
  have h8:=DegreeGreedyAny32.one G (t:=7) (k:=2) (l:=3) hn (by decide) hd (by decide +kernel) h7
  have h9:=DegreeGreedyAny32.one G (t:=8) (k:=3) (l:=4) hn (by decide) hd (by decide +kernel) h8
  have h10:=DegreeGreedyAny32.one G (t:=9) (k:=4) (l:=5) hn (by decide) hd (by decide +kernel) h9
  have h11:=DegreeGreedyAny32.one G (t:=10) (k:=5) (l:=7) hn (by decide) hd (by decide +kernel) h10
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=7) (l:=9) hn (by decide) hd (by decide +kernel) h11
  have h13:=DegreeGreedyAny32.one G (t:=12) (k:=9) (l:=11) hn (by decide) hd (by decide +kernel) h12
  have h14:=DegreeGreedyAny32.one G (t:=13) (k:=11) (l:=13) hn (by decide) hd (by decide +kernel) h13
  have h15:=DegreeGreedyAny32.one G (t:=14) (k:=13) (l:=15) hn (by decide) hd (by decide +kernel) h14
  have h16:=DegreeGreedyAny32.one G (t:=15) (k:=15) (l:=18) hn (by decide) hd (by decide +kernel) h15
  have h17:=DegreeGreedyAny32.one G (t:=16) (k:=18) (l:=21) hn (by decide) hd (by decide +kernel) h16
  obtain ⟨S,hS,hE⟩:=h17
  exact ⟨S,hS,by omega⟩
theorem at35 (hn:Fintype.card V=35)(hd:∀u:V,#(univ.filter (G.Adj u))≤6):
    ∃S:Finset V,S.card=17 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤35^2:=by
  have h0:∃I:Finset V,I.card=0 ∧ (G.induce (I:Set V)).edgeSet.ncard≤0:=by
    refine ⟨∅,rfl,?_⟩; have ee:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G (∅:Finset V); simp only [Finset.sum_empty] at ee; omega
  have h1:=DegreeGreedyAny32.one G (t:=0) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h0
  have h2:=DegreeGreedyAny32.one G (t:=1) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h1
  have h3:=DegreeGreedyAny32.one G (t:=2) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h2
  have h4:=DegreeGreedyAny32.one G (t:=3) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h3
  have h5:=DegreeGreedyAny32.one G (t:=4) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h4
  have h6:=DegreeGreedyAny32.one G (t:=5) (k:=0) (l:=1) hn (by decide) hd (by decide +kernel) h5
  have h7:=DegreeGreedyAny32.one G (t:=6) (k:=1) (l:=2) hn (by decide) hd (by decide +kernel) h6
  have h8:=DegreeGreedyAny32.one G (t:=7) (k:=2) (l:=3) hn (by decide) hd (by decide +kernel) h7
  have h9:=DegreeGreedyAny32.one G (t:=8) (k:=3) (l:=4) hn (by decide) hd (by decide +kernel) h8
  have h10:=DegreeGreedyAny32.one G (t:=9) (k:=4) (l:=5) hn (by decide) hd (by decide +kernel) h9
  have h11:=DegreeGreedyAny32.one G (t:=10) (k:=5) (l:=7) hn (by decide) hd (by decide +kernel) h10
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=7) (l:=9) hn (by decide) hd (by decide +kernel) h11
  have h13:=DegreeGreedyAny32.one G (t:=12) (k:=9) (l:=11) hn (by decide) hd (by decide +kernel) h12
  have h14:=DegreeGreedyAny32.one G (t:=13) (k:=11) (l:=13) hn (by decide) hd (by decide +kernel) h13
  have h15:=DegreeGreedyAny32.one G (t:=14) (k:=13) (l:=15) hn (by decide) hd (by decide +kernel) h14
  have h16:=DegreeGreedyAny32.one G (t:=15) (k:=15) (l:=18) hn (by decide) hd (by decide +kernel) h15
  have h17:=DegreeGreedyAny32.one G (t:=16) (k:=18) (l:=21) hn (by decide) hd (by decide +kernel) h16
  obtain ⟨S,hS,hE⟩:=h17
  exact ⟨S,hS,by omega⟩
theorem at36 (hn:Fintype.card V=36)(hd:∀u:V,#(univ.filter (G.Adj u))≤6):
    ∃S:Finset V,S.card=18 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤36^2:=by
  have h0:∃I:Finset V,I.card=0 ∧ (G.induce (I:Set V)).edgeSet.ncard≤0:=by
    refine ⟨∅,rfl,?_⟩; have ee:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G (∅:Finset V); simp only [Finset.sum_empty] at ee; omega
  have h1:=DegreeGreedyAny32.one G (t:=0) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h0
  have h2:=DegreeGreedyAny32.one G (t:=1) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h1
  have h3:=DegreeGreedyAny32.one G (t:=2) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h2
  have h4:=DegreeGreedyAny32.one G (t:=3) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h3
  have h5:=DegreeGreedyAny32.one G (t:=4) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h4
  have h6:=DegreeGreedyAny32.one G (t:=5) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h5
  have h7:=DegreeGreedyAny32.one G (t:=6) (k:=0) (l:=1) hn (by decide) hd (by decide +kernel) h6
  have h8:=DegreeGreedyAny32.one G (t:=7) (k:=1) (l:=2) hn (by decide) hd (by decide +kernel) h7
  have h9:=DegreeGreedyAny32.one G (t:=8) (k:=2) (l:=3) hn (by decide) hd (by decide +kernel) h8
  have h10:=DegreeGreedyAny32.one G (t:=9) (k:=3) (l:=4) hn (by decide) hd (by decide +kernel) h9
  have h11:=DegreeGreedyAny32.one G (t:=10) (k:=4) (l:=6) hn (by decide) hd (by decide +kernel) h10
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=6) (l:=8) hn (by decide) hd (by decide +kernel) h11
  have h13:=DegreeGreedyAny32.one G (t:=12) (k:=8) (l:=10) hn (by decide) hd (by decide +kernel) h12
  have h14:=DegreeGreedyAny32.one G (t:=13) (k:=10) (l:=12) hn (by decide) hd (by decide +kernel) h13
  have h15:=DegreeGreedyAny32.one G (t:=14) (k:=12) (l:=14) hn (by decide) hd (by decide +kernel) h14
  have h16:=DegreeGreedyAny32.one G (t:=15) (k:=14) (l:=16) hn (by decide) hd (by decide +kernel) h15
  have h17:=DegreeGreedyAny32.one G (t:=16) (k:=16) (l:=19) hn (by decide) hd (by decide +kernel) h16
  have h18:=DegreeGreedyAny32.one G (t:=17) (k:=19) (l:=22) hn (by decide) hd (by decide +kernel) h17
  obtain ⟨S,hS,hE⟩:=h18
  exact ⟨S,hS,by omega⟩
theorem at37 (hn:Fintype.card V=37)(hd:∀u:V,#(univ.filter (G.Adj u))≤6):
    ∃S:Finset V,S.card=18 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤37^2:=by
  have h0:∃I:Finset V,I.card=0 ∧ (G.induce (I:Set V)).edgeSet.ncard≤0:=by
    refine ⟨∅,rfl,?_⟩; have ee:=DegreeSeedMean32.two_mul_induce_edgeSet_ncard G (∅:Finset V); simp only [Finset.sum_empty] at ee; omega
  have h1:=DegreeGreedyAny32.one G (t:=0) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h0
  have h2:=DegreeGreedyAny32.one G (t:=1) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h1
  have h3:=DegreeGreedyAny32.one G (t:=2) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h2
  have h4:=DegreeGreedyAny32.one G (t:=3) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h3
  have h5:=DegreeGreedyAny32.one G (t:=4) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h4
  have h6:=DegreeGreedyAny32.one G (t:=5) (k:=0) (l:=0) hn (by decide) hd (by decide +kernel) h5
  have h7:=DegreeGreedyAny32.one G (t:=6) (k:=0) (l:=1) hn (by decide) hd (by decide +kernel) h6
  have h8:=DegreeGreedyAny32.one G (t:=7) (k:=1) (l:=2) hn (by decide) hd (by decide +kernel) h7
  have h9:=DegreeGreedyAny32.one G (t:=8) (k:=2) (l:=3) hn (by decide) hd (by decide +kernel) h8
  have h10:=DegreeGreedyAny32.one G (t:=9) (k:=3) (l:=4) hn (by decide) hd (by decide +kernel) h9
  have h11:=DegreeGreedyAny32.one G (t:=10) (k:=4) (l:=5) hn (by decide) hd (by decide +kernel) h10
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=5) (l:=7) hn (by decide) hd (by decide +kernel) h11
  have h13:=DegreeGreedyAny32.one G (t:=12) (k:=7) (l:=9) hn (by decide) hd (by decide +kernel) h12
  have h14:=DegreeGreedyAny32.one G (t:=13) (k:=9) (l:=11) hn (by decide) hd (by decide +kernel) h13
  have h15:=DegreeGreedyAny32.one G (t:=14) (k:=11) (l:=13) hn (by decide) hd (by decide +kernel) h14
  have h16:=DegreeGreedyAny32.one G (t:=15) (k:=13) (l:=15) hn (by decide) hd (by decide +kernel) h15
  have h17:=DegreeGreedyAny32.one G (t:=16) (k:=15) (l:=18) hn (by decide) hd (by decide +kernel) h16
  have h18:=DegreeGreedyAny32.one G (t:=17) (k:=18) (l:=21) hn (by decide) hd (by decide +kernel) h17
  obtain ⟨S,hS,hE⟩:=h18
  exact ⟨S,hS,by omega⟩
theorem large {n:ℕ} (hn:Fintype.card V=n) (hnn:38≤ n) (hd:∀u:V,#(univ.filter (G.Adj u))≤6):
    ∃S:Finset V,S.card=n/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤ n^2:=by
  by_contra! hbad
  let k:= n^2/50
  let h:= n/2
  have hh:∀S:Finset V,S.card=h → k<(G.induce (S:Set V)).edgeSet.ncard:=by
    intro S hS
    have H:=hbad S hS
    dsimp[k]
    omega
  obtain ⟨a,b,c,ha,hb,hc,hm⟩:=DegreeSeedCap32.capProfile G (k:=k) (h:=h) (t:=0) ∅ hn rfl
    (by dsimp[h];omega) (by dsimp[h];omega) (by omega) hd hh
  have aa:a=0:=by omega
  have bb:b=0:=by omega
  simp only [aa,bb,Nat.sub_zero,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hc hm
  have z₁:2*h≤ n:=by dsimp[h];omega
  have z₂:2*(h-1)≤ n-1:=by dsimp[h];omega
  have z₃:= Nat.mul_le_mul z₁ z₂
  have z₄:= Nat.mul_le_mul z₃ hc
  have zz : (8*(k+1))*(n*(n-1)) ≤ (6*n)*(n*(n-1)) := by
    calc (8*(k+1))*(n*(n-1)) = 4*((2*(k+1))*n*(n-1)):=by ring
         _ ≤ 4*((h*(h-1))*c):=Nat.mul_le_mul_left 4 hm
         _ = ((2*h)*(2*(h-1)))*c:=by ring
         _ ≤ (n*(n-1))*(6*n):=z₄
         _ = _ :=by ring
  have zu:= Nat.le_of_mul_le_mul_right zz (Nat.mul_pos (by omega) (by omega))
  have kl:n^2 < 50*(k+1):=by dsimp[k];omega
  have zn:300*n≤8*n^2:=by nlinarith only [Nat.mul_le_mul_right n (show 300≤8*n by omega)]
  omega
end DegreeGreedyFar32

namespace DegreeSixRanges32
open Finset SimpleGraph DegreeSetExchange32 DegreeRamseyCode32 DegreeRamseyTables32
variable {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
theorem seed25x9 (hn:Fintype.card V=25)(hd:∀u:V,#(univ.filter (G.Adj u))≤6) (h9:∃I:Finset V,I.card=9 ∧ E G I≤2):∃S:Finset V,S.card=12 ∧ 50*E G S≤25^2:=by
  have h10:=DegreeGreedyAny32.one G (t:=9) (k:=2) (l:=5) hn (by decide) hd (by decide +kernel) h9
  have h11:=DegreeGreedyAny32.one G (t:=10) (k:=5) (l:=8) hn (by decide) hd (by decide +kernel) h10
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=8) (l:=11) hn (by decide) hd (by decide +kernel) h11
  obtain ⟨S,sz,se⟩:=h12
  exact ⟨S,sz,by change 50*(G.induce (S:Set V)).edgeSet.ncard≤25^2;omega⟩
theorem seed25x10 (hn:Fintype.card V=25)(hd:∀u:V,#(univ.filter (G.Adj u))≤6) (h10:∃I:Finset V,I.card=10 ∧ E G I≤5):∃S:Finset V,S.card=12 ∧ 50*E G S≤25^2:=by
  have h11:=DegreeGreedyAny32.one G (t:=10) (k:=5) (l:=8) hn (by decide) hd (by decide +kernel) h10
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=8) (l:=11) hn (by decide) hd (by decide +kernel) h11
  obtain ⟨S,sz,se⟩:=h12
  exact ⟨S,sz,by change 50*(G.induce (S:Set V)).edgeSet.ncard≤25^2;omega⟩
theorem seed25x11 (hn:Fintype.card V=25)(hd:∀u:V,#(univ.filter (G.Adj u))≤6) (h11:∃I:Finset V,I.card=11 ∧ E G I≤8):∃S:Finset V,S.card=12 ∧ 50*E G S≤25^2:=by
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=8) (l:=11) hn (by decide) hd (by decide +kernel) h11
  obtain ⟨S,sz,se⟩:=h12
  exact ⟨S,sz,by change 50*(G.induce (S:Set V)).edgeSet.ncard≤25^2;omega⟩
theorem seed27x10 (hn:Fintype.card V=27)(hd:∀u:V,#(univ.filter (G.Adj u))≤6) (h10:∃I:Finset V,I.card=10 ∧ E G I≤4):∃S:Finset V,S.card=13 ∧ 50*E G S≤27^2:=by
  have h11:=DegreeGreedyAny32.one G (t:=10) (k:=4) (l:=7) hn (by decide) hd (by decide +kernel) h10
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=7) (l:=10) hn (by decide) hd (by decide +kernel) h11
  have h13:=DegreeGreedyAny32.one G (t:=12) (k:=10) (l:=13) hn (by decide) hd (by decide +kernel) h12
  obtain ⟨S,sz,se⟩:=h13
  exact ⟨S,sz,by change 50*(G.induce (S:Set V)).edgeSet.ncard≤27^2;omega⟩
theorem seed27x11 (hn:Fintype.card V=27)(hd:∀u:V,#(univ.filter (G.Adj u))≤6) (h11:∃I:Finset V,I.card=11 ∧ E G I≤7):∃S:Finset V,S.card=13 ∧ 50*E G S≤27^2:=by
  have h12:=DegreeGreedyAny32.one G (t:=11) (k:=7) (l:=10) hn (by decide) hd (by decide +kernel) h11
  have h13:=DegreeGreedyAny32.one G (t:=12) (k:=10) (l:=13) hn (by decide) hd (by decide +kernel) h12
  obtain ⟨S,sz,se⟩:=h13
  exact ⟨S,sz,by change 50*(G.induce (S:Set V)).edgeSet.ncard≤27^2;omega⟩
theorem through29 {n:ℕ}(hn:Fintype.card V=n)(lo:24≤ n)(up:n≤29)(tri:G.CliqueFree 3)
    (hd:∀u:V,#(univ.filter (G.Adj u))≤6)
    (r24:n≤25 → ∃f:Site↪V,has G p24 f)(r26:26≤ n → n≤27 → ∃f:Site↪V,has G p26 f)
    (r28:28≤ n → ∃I:Finset V,I.card=8 ∧ E G I≤0):
    ∃S:Finset V,S.card=n/2 ∧ 50*E G S≤ n^2:=by
  rcases (show n=24 ∨ n=25 ∨ n=26 ∨ n=27 ∨ n=28 ∨ n=29 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨f,hf⟩:=r24 (by decide)
    obtain ⟨I,hi,he,shape⟩:=DegreeRamseyPhysical32.decode24 G tri f hf
    exact DegreeRamsey24Shapes.sparse G hn tri hd I hi he shape
  · obtain ⟨f,hf⟩:=r24 (by decide)
    obtain ⟨I,hi,he,shape⟩:=DegreeRamseyPhysical32.decode24 G tri f hf
    rcases DegreeRamsey24Shapes.seeds G (by omega) tri hd I hi he shape with h|h|h
    · exact seed25x9 G hn hd h
    · exact seed25x10 G hn hd h
    · exact seed25x11 G hn hd h
  · obtain ⟨f,hf⟩:=r26 (by decide) (by decide)
    obtain ⟨I,hi,he,shape⟩:=DegreeRamseyPhysical32.decode26 G f hf
    exact DegreeRamsey26.sparse G hn tri hd I hi he shape
  · obtain ⟨f,hf⟩:=r26 (by decide) (by decide)
    obtain ⟨I,hi,he,shape⟩:=DegreeRamseyPhysical32.decode26 G f hf
    rcases DegreeRamsey26.seeds G (by omega) tri hd I hi he shape with h|h
    · exact seed27x10 G hn hd h
    · exact seed27x11 G hn hd h
  · exact DegreeGreedyFar32.at28 G hn hd (r28 (by decide))
  · exact DegreeGreedyFar32.at29 G hn hd (r28 (by decide))
theorem tailBound {n:ℕ}(hn:Fintype.card V=n)(lo:30≤ n)(hd:∀u:V,#(univ.filter (G.Adj u))≤6):
    ∃S:Finset V,S.card=n/2 ∧ 50*E G S≤ n^2:=by
  by_cases large:38≤ n
  · exact DegreeGreedyFar32.large G hn large hd
  rcases (show n=30 ∨ n=31 ∨ n=32 ∨ n=33 ∨ n=34 ∨ n=35 ∨ n=36 ∨ n=37 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact DegreeGreedyFar32.at30 G hn hd
  · exact DegreeGreedyFar32.at31 G hn hd
  · exact DegreeGreedyFar32.at32 G hn hd
  · exact DegreeGreedyFar32.at33 G hn hd
  · exact DegreeGreedyFar32.at34 G hn hd
  · exact DegreeGreedyFar32.at35 G hn hd
  · exact DegreeGreedyFar32.at36 G hn hd
  · exact DegreeGreedyFar32.at37 G hn hd
end DegreeSixRanges32

open Finset SimpleGraph DegreeSetExchange32 DegreeRamseyCode32 DegreeRamseyTables32
/-- Ordinary graph degree, not the degree of a homomorphic target. -/
private def MaxSix {V:Type} (G:SimpleGraph V):Prop:=∀u:V,(G.neighborSet u).ncard≤6
private def Sparse {V:Type} [Fintype V] (G:SimpleGraph V):Prop:=∃S:Set V,
  2*S.ncard+1≥ Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤(Fintype.card V)^2
/-- The finite orders below the two nontrivial Ramsey-shell exchanges. -/
def H1 : Prop := ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3→MaxSix G→
  Fintype.card V≤23→Sparse G
/-- Precisely the two published ten-order Ramsey inputs, and R(3,8) ≤ 28.
No Ramsey table is introduced as a new axiom. An edge of the arbitrary 
triangle-free graph on the labelled ten-set is allowed only on a listed pair. -/
def H2 : Prop := 
  (∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3→24≤ Fintype.card V→Fintype.card V≤25→
    ∃f:Site↪V,has G p24 f) ∧
  (∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3→26≤ Fintype.card V→Fintype.card V≤27→
    ∃f:Site↪V,has G p26 f) ∧
  (∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3→28≤ Fintype.card V→Fintype.card V≤29→
    ∃I:Finset V,I.card=8 ∧ (G.induce (I:Set V)).edgeSet.ncard=0)
/-- The unrestricted, potentially large-order residual is ordinary maximum
degree at least seven. No saturation or template assumption is imposed. -/
def H3 : Prop := ∀(V:Type)[Fintype V](G:SimpleGraph V),G.CliqueFree 3→
  (∃u:V,7≤(G.neighborSet u).ncard)→Sparse G
theorem maxSix (small:H1)(ramsey:H2){V:Type}[Fintype V](G:SimpleGraph V)
    (tri:G.CliqueFree 3)(cap:MaxSix G):Sparse G:=by
  classical
  by_cases low:Fintype.card V≤23
  · exact small V G tri cap low
  have hd:∀u:V,#(univ.filter (G.Adj u))≤6:=by
    intro u
    have eq:((univ.filter (G.Adj u):Finset V):Set V)=G.neighborSet u:=by ext v;simp
    have H:=cap u
    rwa [←eq,Set.ncard_coe_finset] at H
  have fin:∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*E G S≤(Fintype.card V)^2:=by
    by_cases large:30≤ Fintype.card V
    · exact DegreeSixRanges32.tailBound G rfl large hd
    apply DegreeSixRanges32.through29 G rfl (by omega) (by omega) tri hd
    · exact ramsey.1 V G tri (by omega)
    · exact ramsey.2.1 V G tri
    · intro l
      obtain ⟨I,ic,ee⟩:=ramsey.2.2 V G tri l (by omega)
      exact ⟨I,ic,by change (G.induce (I:Set V)).edgeSet.ncard≤0;omega⟩
  obtain ⟨S,sz,e⟩:=fin
  exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,sz];omega,e⟩
theorem main : H1 → H2 → H3 → type_of% @Erdos128.erdos_128 :=by
  intro small ramsey high V fi G bad tri
  classical
  by_cases h:MaxSix G
  · obtain ⟨S,c,e⟩:=maxSix small ramsey G tri h
    exact (not_lt_of_ge e) (bad S c)
  · have H:∃u:V,7≤(G.neighborSet u).ncard:=by
      by_contra! no
      exact h (fun u=>(by have hu:=no u;omega))
    obtain ⟨S,c,e⟩:=high V G tri H
    exact (not_lt_of_ge e) (bad S c)

end OMA.R_Erdos128_erdos_128_R34
