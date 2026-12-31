import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Three-cube wing flag-algebra density bound for square-free hypercubes.

Sample ordered triples of distinct directions at each vertex of Q_n. Across
all twenty-four darts of the embedded three-cube, nine integer wing weight
vectors certify a pointwise bound of 93204480000 over scale 153600000000
(at most 1517 / 2500 = 0.6068) on all 2902 square-free subgraphs of Q_3.
Summing over Q_n uses square nonnegativity of each wing sum per root dart,
with an O(1/n) diagonal correction absorbed into the additive constant 18000.
-/
open SimpleGraph Finset
open scoped Classical

namespace OMA.P_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1

private abbrev V (n : ℕ) := Fin n → Bool
private abbrev E (n : ℕ) := V n → Fin n → Bool
private abbrev Wing := Bool × Bool × Bool

private def v00 : Wing → ℤ
  | (false, false, false) => -45
  | (true,  false, false) => -153
  | (false, true,  false) => -153
  | (true,  true,  false) => 165
  | (false, false, true)  => 117
  | (true,  false, true)  => 75
  | (false, true,  true)  => 75
  | (true,  true,  true)  => -100

private def v01 : Wing → ℤ
  | (false, false, false) => -14916
  | (true,  false, false) => -12146
  | (false, true,  false) => -12146
  | (true,  true,  false) => 5810
  | (false, false, true)  => -20263
  | (true,  false, true)  => -8087
  | (false, true,  true)  => -8087
  | (true,  true,  true)  => 17481

private def v02 : Wing → ℤ
  | (false, false, false) => 0
  | (true,  false, false) => -18139
  | (false, true,  false) => 18139
  | (true,  true,  false) => 0
  | (false, false, true)  => 0
  | (true,  false, true)  => 27576
  | (false, true,  true)  => -27576
  | (true,  true,  true)  => 0

private def v03 : Wing → ℤ
  | (false, false, false) => -60506
  | (true,  false, false) => 49953
  | (false, true,  false) => 49953
  | (true,  true,  false) => 65397
  | (false, false, true)  => -26373
  | (true,  false, true)  => 24911
  | (false, true,  true)  => 24911
  | (true,  true,  true)  => -11471

private def v04 : Wing → ℤ
  | (false, false, false) => 0
  | (true,  false, false) => 97843
  | (false, true,  false) => -97843
  | (true,  true,  false) => 0
  | (false, false, true)  => 0
  | (true,  false, true)  => 64360
  | (false, true,  true)  => -64360
  | (true,  true,  true)  => 0

private def v10 : Wing → ℤ
  | (false, false, false) => 0
  | (true,  false, false) => 5816
  | (false, true,  false) => -5816
  | (true,  true,  false) => 0
  | (false, false, true)  => 0
  | (true,  false, true)  => -14482
  | (false, true,  true)  => 14482
  | (true,  true,  true)  => 0

private def v11 : Wing → ℤ
  | (false, false, false) => -1519
  | (true,  false, false) => -515
  | (false, true,  false) => -515
  | (true,  true,  false) => -1850
  | (false, false, true)  => -38659
  | (true,  false, true)  => 1910
  | (false, true,  true)  => 1910
  | (true,  true,  true)  => 0

private def v12 : Wing → ℤ
  | (false, false, false) => 0
  | (true,  false, false) => -72401
  | (false, true,  false) => 72401
  | (true,  true,  false) => 0
  | (false, false, true)  => 0
  | (true,  false, true)  => -29075
  | (false, true,  true)  => 29075
  | (true,  true,  true)  => 0

private def v13 : Wing → ℤ
  | (false, false, false) => -103547
  | (true,  false, false) => -17540
  | (false, true,  false) => -17540
  | (true,  true,  false) => 74935
  | (false, false, true)  => -1446
  | (true,  false, true)  => -24235
  | (false, true,  true)  => -24235
  | (true,  true,  true)  => 0

private def quad : Bool → Wing → Wing → ℤ
  | false, w1, w2 =>
      v00 w1 * v00 w2 + v01 w1 * v01 w2 + v02 w1 * v02 w2 + v03 w1 * v03 w2 + v04 w1 * v04 w2
  | true, w1, w2 =>
      v10 w1 * v10 w2 + v11 w1 * v11 w2 + v12 w1 * v12 w2 + v13 w1 * v13 w2

private theorem diag_bound (r : Bool) (w : Wing) : quad r w w ≤ 15000000000 := by
  cases r <;> rcases w with ⟨b0, b1, b2⟩ <;> cases b0 <;> cases b1 <;> cases b2 <;> decide

private structure Cube3 where
  d0 : Bool → Bool → Bool
  d1 : Bool → Bool → Bool
  d2 : Bool → Bool → Bool

private def cEdge (c : Cube3) (u0 u1 u2 : Bool) : Fin 3 → Bool
  | 0 => c.d0 u1 u2
  | 1 => c.d1 u0 u2
  | 2 => c.d2 u0 u1

private def f3 (u0 u1 u2 : Bool) : Fin 3 → Bool × Bool × Bool
  | 0 => (!u0, u1, u2)
  | 1 => (u0, !u1, u2)
  | 2 => (u0, u1, !u2)

private def faceBad (c : Cube3) (u0 u1 u2 : Bool) (a b : Fin 3) : Bool :=
  let va := f3 u0 u1 u2 a
  let vb := f3 u0 u1 u2 b
  cEdge c u0 u1 u2 a && cEdge c u0 u1 u2 b &&
    cEdge c va.1 va.2.1 va.2.2 b && cEdge c vb.1 vb.2.1 vb.2.2 a

private def validCube (c : Cube3) : Bool :=
  !(faceBad c false false false 0 1) && !(faceBad c false false true 0 1) &&
  !(faceBad c false false false 0 2) && !(faceBad c false true false 0 2) &&
  !(faceBad c false false false 1 2) && !(faceBad c true false false 1 2)

private def nextDir : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

private def prevDir : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

private def dartScore (c : Cube3) (u0 u1 u2 : Bool) (d : Fin 3) : ℤ :=
  let da := nextDir d
  let db := prevDir d
  let vd := f3 u0 u1 u2 d
  let va := f3 u0 u1 u2 da
  let vb := f3 u0 u1 u2 db
  let r := cEdge c u0 u1 u2 d
  let w1 : Wing := (cEdge c u0 u1 u2 da, cEdge c vd.1 vd.2.1 vd.2.2 da, cEdge c va.1 va.2.1 va.2.2 d)
  let w2 : Wing := (cEdge c u0 u1 u2 db, cEdge c vd.1 vd.2.1 vd.2.2 db, cEdge c vb.1 vb.2.1 vb.2.2 d)
  (if r then 6400000000 else 0) + quad r w1 w2

private def vertexScore (c : Cube3) (u0 u1 u2 : Bool) : ℤ :=
  dartScore c u0 u1 u2 0 + dartScore c u0 u1 u2 1 + dartScore c u0 u1 u2 2

private def cubeScore (c : Cube3) : ℤ :=
  vertexScore c false false false + vertexScore c false false true +
  vertexScore c false true  false + vertexScore c false true  true +
  vertexScore c true  false false + vertexScore c true  false true +
  vertexScore c true  true  false + vertexScore c true  true  true

private def sel4 (b00 b01 b10 b11 : Bool) (x y : Bool) : Bool :=
  match x, y with
  | false, false => b00
  | false, true  => b01
  | true,  false => b10
  | true,  true  => b11

private def mkCube (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Bool) : Cube3 where
  d0 := sel4 a0 a1 a2 a3
  d1 := sel4 b0 b1 b2 b3
  d2 := sel4 c0 c1 c2 c3

private def checkLeaf (c : Cube3) : Bool :=
  !(validCube c) || decide (cubeScore c ≤ 93204480000)

private def forAllB (p : Bool → Bool) : Bool := p false && p true

private lemma forAllB_apply {p : Bool → Bool} (h : forAllB p = true) (b : Bool) :
    p b = true := by
  unfold forAllB at h
  rw [Bool.and_eq_true] at h
  cases b
  · exact h.1
  · exact h.2

private def check9 (a0 a1 a2 : Bool) : Bool :=
  forAllB fun a3 => forAllB fun b0 => forAllB fun b1 =>
  forAllB fun b2 => forAllB fun b3 => forAllB fun c0 =>
  forAllB fun c1 => forAllB fun c2 => forAllB fun c3 =>
    checkLeaf (mkCube a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3)

private theorem chk_000 : check9 false false false = true := by decide +kernel
private theorem chk_001 : check9 false false true  = true := by decide +kernel
private theorem chk_010 : check9 false true  false = true := by decide +kernel
private theorem chk_011 : check9 false true  true  = true := by decide +kernel
private theorem chk_100 : check9 true  false false = true := by decide +kernel
private theorem chk_101 : check9 true  false true  = true := by decide +kernel
private theorem chk_110 : check9 true  true  false = true := by decide +kernel
private theorem chk_111 : check9 true  true  true  = true := by decide +kernel

private theorem cube_bound (c : Cube3) (hv : validCube c = true) :
    cubeScore c ≤ 93204480000 := by
  have heq : c = mkCube
      (c.d0 false false) (c.d0 false true) (c.d0 true false) (c.d0 true true)
      (c.d1 false false) (c.d1 false true) (c.d1 true false) (c.d1 true true)
      (c.d2 false false) (c.d2 false true) (c.d2 true false) (c.d2 true true) := by
    cases c
    congr <;> (funext x y; cases x <;> cases y <;> rfl)
  have h9 : check9 (c.d0 false false) (c.d0 false true) (c.d0 true false) = true := by
    cases h0 : c.d0 false false <;> cases h1 : c.d0 false true <;> cases h2 : c.d0 true false
    · exact chk_000
    · exact chk_001
    · exact chk_010
    · exact chk_011
    · exact chk_100
    · exact chk_101
    · exact chk_110
    · exact chk_111
  unfold check9 at h9
  have z1 := forAllB_apply h9 (c.d0 true true)
  have z2 := forAllB_apply z1 (c.d1 false false)
  have z3 := forAllB_apply z2 (c.d1 false true)
  have z4 := forAllB_apply z3 (c.d1 true false)
  have z5 := forAllB_apply z4 (c.d1 true true)
  have z6 := forAllB_apply z5 (c.d2 false false)
  have z7 := forAllB_apply z6 (c.d2 false true)
  have z8 := forAllB_apply z7 (c.d2 true false)
  have z9 : checkLeaf (mkCube
      (c.d0 false false) (c.d0 false true) (c.d0 true false) (c.d0 true true)
      (c.d1 false false) (c.d1 false true) (c.d1 true false) (c.d1 true true)
      (c.d2 false false) (c.d2 false true) (c.d2 true false) (c.d2 true true)) = true :=
    forAllB_apply z8 (c.d2 true true)
  rw [← heq] at z9
  unfold checkLeaf at z9
  rw [hv] at z9
  simpa using z9

private def turn {n : ℕ} (x : V n) (i : Fin n) : V n :=
  Function.update x i (!x i)

private theorem turn_at {n : ℕ} (x : V n) (i : Fin n) : turn x i i = !x i := by
  simp [turn]

private theorem turn_away {n : ℕ} (x : V n) {i j : Fin n} (h : j ≠ i) : turn x i j = x j := by
  simp [turn, h]

private theorem turn_twice {n : ℕ} (x : V n) (i : Fin n) : turn (turn x i) i = x := by
  funext k
  by_cases h : k = i
  · subst k; simp [turn_at]
  · rw [turn_away _ h, turn_away _ h]

private theorem turn_comm {n : ℕ} (x : V n) {i j : Fin n} (h : i ≠ j) :
    turn (turn x i) j = turn (turn x j) i := by
  funext k
  by_cases hi : k = i
  · subst k; simp [turn_at, turn_away, h]
  · by_cases hj : k = j
    · subst k; simp [turn_at, turn_away, h.symm]
    · simp [turn_away, hi, hj]

private theorem turn_invol {n : ℕ} (i : Fin n) : Function.Involutive (fun x : V n => turn x i) :=
  fun x => turn_twice x i

private theorem sum_turn {n : ℕ} (i : Fin n) (f : V n → ℤ) :
    (∑ x : V n, f (turn x i)) = ∑ x : V n, f x :=
  Equiv.sum_comp (turn_invol i).toPerm f

private def cflip {n : ℕ} (x : V n) (i : Fin n) (b : Bool) : V n :=
  if b then turn x i else x

private theorem cflip_comm {n : ℕ} (x : V n) {i j : Fin n} (h : i ≠ j) (a b : Bool) :
    cflip (cflip x i a) j b = cflip (cflip x j b) i a := by
  cases a <;> cases b <;> simp [cflip, turn_comm _ h]

private theorem turn_cflip {n : ℕ} (x : V n) (i : Fin n) (b : Bool) :
    turn (cflip x i b) i = cflip x i (!b) := by
  cases b <;> simp [cflip, turn_twice]

private theorem sum_cflip {n : ℕ} (i : Fin n) (b : Bool) (f : V n → ℤ) :
    (∑ x : V n, f (cflip x i b)) = ∑ x : V n, f x := by
  cases b
  · rfl
  · exact sum_turn i f

private def emb {n : ℕ} (x : V n) (i0 i1 i2 : Fin n) (u0 u1 u2 : Bool) : V n :=
  cflip (cflip (cflip x i0 u0) i1 u1) i2 u2

private theorem sum_emb {n : ℕ} (i0 i1 i2 : Fin n) (u0 u1 u2 : Bool) (f : V n → ℤ) :
    (∑ x : V n, f (emb x i0 i1 i2 u0 u1 u2)) = ∑ x : V n, f x := by
  dsimp only [emb]
  rw [sum_cflip i0 u0 (fun z => f (cflip (cflip z i1 u1) i2 u2)),
      sum_cflip i1 u1 (fun z => f (cflip z i2 u2)),
      sum_cflip i2 u2 f]

private theorem turn_emb_2 {n : ℕ} (x : V n) (i0 i1 i2 : Fin n) (u0 u1 u2 : Bool) :
    turn (emb x i0 i1 i2 u0 u1 u2) i2 = emb x i0 i1 i2 u0 u1 (!u2) := by
  dsimp only [emb]
  rw [turn_cflip]

private theorem turn_emb_1 {n : ℕ} (x : V n) {i0 i1 i2 : Fin n} (h12 : i1 ≠ i2) (u0 u1 u2 : Bool) :
    turn (emb x i0 i1 i2 u0 u1 u2) i1 = emb x i0 i1 i2 u0 (!u1) u2 := by
  dsimp only [emb]
  change cflip (cflip (cflip (cflip x i0 u0) i1 u1) i2 u2) i1 true = _
  rw [cflip_comm _ h12.symm u2 true]
  change cflip (turn (cflip (cflip x i0 u0) i1 u1) i1) i2 u2 = _
  rw [turn_cflip]

private theorem turn_emb_0 {n : ℕ} (x : V n) {i0 i1 i2 : Fin n} (h01 : i0 ≠ i1) (h02 : i0 ≠ i2)
    (u0 u1 u2 : Bool) :
    turn (emb x i0 i1 i2 u0 u1 u2) i0 = emb x i0 i1 i2 (!u0) u1 u2 := by
  dsimp only [emb]
  change cflip (cflip (cflip (cflip x i0 u0) i1 u1) i2 u2) i0 true = _
  rw [cflip_comm _ h02.symm u2 true, cflip_comm _ h01.symm u1 true]
  change cflip (cflip (turn (cflip x i0 u0) i0) i1 u1) i2 u2 = _
  rw [turn_cflip]

private noncomputable def present {n : ℕ} (G : SimpleGraph (V n)) : E n :=
  fun x i => decide (G.Adj x (turn x i))

private def Legal {n : ℕ} (a : E n) : Prop :=
  (∀ x i, a (turn x i) i = a x i) ∧
  ∀ x i j, i ≠ j →
    ¬(a x i = true ∧ a x j = true ∧ a (turn x i) j = true ∧ a (turn x j) i = true)

private theorem square_copy {n : ℕ} {G : SimpleGraph (V n)} {x : V n} {i j : Fin n} (hij : i ≠ j)
    (hi : G.Adj x (turn x i)) (hj : G.Adj x (turn x j))
    (ha : G.Adj (turn x i) (turn (turn x i) j))
    (hb : G.Adj (turn x j) (turn (turn x j) i)) :
    cycleGraph 4 ⊑ G := by
  let f : Fin 4 → V n := ![x, turn x i, turn (turn x i) j, turn x j]
  have hb' : G.Adj (turn x j) (turn (turn x i) j) := by rwa [turn_comm x hij]
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro u v huv
    rw [cycleGraph_adj (n := 2)] at huv
    fin_cases u <;> fin_cases v <;> first
      | exact hi | exact hi.symm | exact hj | exact hj.symm
      | exact ha | exact ha.symm | exact hb' | exact hb'.symm
      | exact False.elim ((by decide : ¬(_ ∨ _)) huv)
  · intro u v huv
    fin_cases u <;> fin_cases v <;> try rfl
    all_goals
      exfalso
      have ei := congrFun huv i
      have ej := congrFun huv j
      simp [f, turn_at, turn_away, hij, hij.symm] at ei ej

private theorem legal_present {n : ℕ} {G : SimpleGraph (V n)} (hfree : ¬cycleGraph 4 ⊑ G) :
    Legal (present G) := by
  refine ⟨?_, ?_⟩
  · intro x i
    simp [present, turn_twice, G.adj_comm]
  · rintro x i j hij ⟨h1, h2, h3, h4⟩
    simp only [present, decide_eq_true_eq] at h1 h2 h3 h4
    exact hfree (square_copy hij h1 h2 h3 h4)

private theorem count_present {n : ℕ} (G : SimpleGraph (V n)) (hsub : G ≤ hypercube n) :
    (∑ x : V n, ∑ i : Fin n, if present G x i then (1 : ℤ) else 0) =
      2 * (G.edgeSet.ncard : ℤ) := by
  have hdeg (x : V n) : (∑ i : Fin n, if present G x i then (1 : ℕ) else 0) = G.degree x := by
    have hinj : Function.Injective (turn x) := by
      intro i j he
      by_contra hij
      have hh := congrFun he i
      rw [turn_at, turn_away _ hij] at hh
      cases x i <;> simp at hh
    have himg : (univ.filter (fun i => G.Adj x (turn x i))).image (turn x) = G.neighborFinset x := by
      ext w
      simp only [mem_image, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hw
        obtain ⟨i, hi⟩ := card_eq_one.mp (hypercube_adj.mp (hsub hw))
        have he : w = turn x i := by
          funext k
          by_cases hk : k = i
          · subst k
            have hm : i ∈ univ.filter (fun j => x j ≠ w j) := by simp [hi]
            have hn := (mem_filter.mp hm).2
            rw [turn_at]
            cases hxi : x i <;> cases hwi : w i <;> simp_all
          · rw [turn_away _ hk]
            by_contra hn
            have hm : k ∈ univ.filter (fun j => x j ≠ w j) :=
              mem_filter.mpr ⟨mem_univ _, Ne.symm hn⟩
            rw [hi, mem_singleton] at hm
            exact hk hm
        refine ⟨i, ?_, he.symm⟩
        rwa [← he]
    simp only [present, decide_eq_true_eq]
    rw [← card_filter, ← G.card_neighborFinset_eq_degree, ← himg, card_image_of_injective _ hinj]
  have hsum : (∑ x : V n, ∑ i : Fin n, if present G x i then (1 : ℕ) else 0) =
      2 * G.edgeSet.ncard := by
    simp_rw [hdeg]
    rw [G.sum_degrees_eq_twice_card_edges, G.edgeFinset_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  exact_mod_cast hsum

private def localCube {n : ℕ} (a : E n) (x : V n) (i0 i1 i2 : Fin n) : Cube3 where
  d0 u1 u2 := a (emb x i0 i1 i2 false u1 u2) i0
  d1 u0 u2 := a (emb x i0 i1 i2 u0 false u2) i1
  d2 u0 u1 := a (emb x i0 i1 i2 u0 u1 false) i2

private theorem cEdge_0 {n : ℕ} {a : E n} (ha : Legal a) (x : V n) {i0 i1 i2 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (u0 u1 u2 : Bool) :
    cEdge (localCube a x i0 i1 i2) u0 u1 u2 0 = a (emb x i0 i1 i2 u0 u1 u2) i0 := by
  cases u0
  · rfl
  · have ht := turn_emb_0 x h01 h02 false u1 u2
    dsimp only [cEdge, localCube]
    rw [← ha.1 (emb x i0 i1 i2 false u1 u2) i0, ht]
    rfl

private theorem cEdge_1 {n : ℕ} {a : E n} (ha : Legal a) (x : V n) {i0 i1 i2 : Fin n}
    (h12 : i1 ≠ i2) (u0 u1 u2 : Bool) :
    cEdge (localCube a x i0 i1 i2) u0 u1 u2 1 = a (emb x i0 i1 i2 u0 u1 u2) i1 := by
  cases u1
  · rfl
  · have ht := turn_emb_1 x (i0 := i0) h12 u0 false u2
    dsimp only [cEdge, localCube]
    rw [← ha.1 (emb x i0 i1 i2 u0 false u2) i1, ht]
    rfl

private theorem cEdge_2 {n : ℕ} {a : E n} (ha : Legal a) (x : V n) (i0 i1 i2 : Fin n)
    (u0 u1 u2 : Bool) :
    cEdge (localCube a x i0 i1 i2) u0 u1 u2 2 = a (emb x i0 i1 i2 u0 u1 u2) i2 := by
  cases u2
  · rfl
  · have ht := turn_emb_2 x i0 i1 i2 u0 u1 false
    dsimp only [cEdge, localCube]
    rw [← ha.1 (emb x i0 i1 i2 u0 u1 false) i2, ht]
    rfl

private theorem valid_local {n : ℕ} {a : E n} (ha : Legal a) (x : V n) {i0 i1 i2 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    validCube (localCube a x i0 i1 i2) = true := by
  have no01 (u0 u1 u2 : Bool) : faceBad (localCube a x i0 i1 i2) u0 u1 u2 0 1 = false := by
    by_contra h
    simp only [Bool.not_eq_false, faceBad, f3, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩
    rw [cEdge_0 ha x h01 h02] at e1 e4
    rw [cEdge_1 ha x h12] at e2 e3
    rw [← turn_emb_0 x h01 h02] at e3
    rw [← turn_emb_1 x h12] at e4
    exact ha.2 _ i0 i1 h01 ⟨e1, e2, e3, e4⟩
  have no02 (u0 u1 u2 : Bool) : faceBad (localCube a x i0 i1 i2) u0 u1 u2 0 2 = false := by
    by_contra h
    simp only [Bool.not_eq_false, faceBad, f3, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩
    rw [cEdge_0 ha x h01 h02] at e1 e4
    rw [cEdge_2 ha x] at e2 e3
    rw [← turn_emb_0 x h01 h02] at e3
    rw [← turn_emb_2 x] at e4
    exact ha.2 _ i0 i2 h02 ⟨e1, e2, e3, e4⟩
  have no12 (u0 u1 u2 : Bool) : faceBad (localCube a x i0 i1 i2) u0 u1 u2 1 2 = false := by
    by_contra h
    simp only [Bool.not_eq_false, faceBad, f3, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩
    rw [cEdge_1 ha x h12] at e1 e4
    rw [cEdge_2 ha x] at e2 e3
    rw [← turn_emb_1 x h12] at e3
    rw [← turn_emb_2 x] at e4
    exact ha.2 _ i1 i2 h12 ⟨e1, e2, e3, e4⟩
  simp [validCube, no01, no02, no12]

private def rawWing {n : ℕ} (a : E n) (y : V n) (i j : Fin n) : Wing :=
  (a y j, a (turn y i) j, a (turn y j) i)

private def rawDart {n : ℕ} (a : E n) (y : V n) (i j1 j2 : Fin n) : ℤ :=
  (if a y i then 6400000000 else 0) + quad (a y i) (rawWing a y i j1) (rawWing a y i j2)

private theorem dart_local_0 {n : ℕ} {a : E n} (ha : Legal a) (x : V n) {i0 i1 i2 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) (u0 u1 u2 : Bool) :
    dartScore (localCube a x i0 i1 i2) u0 u1 u2 0 =
      rawDart a (emb x i0 i1 i2 u0 u1 u2) i0 i1 i2 := by
  dsimp only [dartScore, nextDir, prevDir, f3, rawDart, rawWing]
  rw [cEdge_0 ha x h01 h02, cEdge_1 ha x h12, cEdge_1 ha x h12, cEdge_0 ha x h01 h02,
      cEdge_2 ha x, cEdge_2 ha x, cEdge_0 ha x h01 h02,
      ← turn_emb_0 x h01 h02, ← turn_emb_1 x h12, ← turn_emb_2 x]

private theorem dart_local_1 {n : ℕ} {a : E n} (ha : Legal a) (x : V n) {i0 i1 i2 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) (u0 u1 u2 : Bool) :
    dartScore (localCube a x i0 i1 i2) u0 u1 u2 1 =
      rawDart a (emb x i0 i1 i2 u0 u1 u2) i1 i2 i0 := by
  dsimp only [dartScore, nextDir, prevDir, f3, rawDart, rawWing]
  rw [cEdge_1 ha x h12, cEdge_2 ha x, cEdge_2 ha x, cEdge_1 ha x h12,
      cEdge_0 ha x h01 h02, cEdge_0 ha x h01 h02, cEdge_1 ha x h12,
      ← turn_emb_1 x h12, ← turn_emb_2 x, ← turn_emb_0 x h01 h02]

private theorem dart_local_2 {n : ℕ} {a : E n} (ha : Legal a) (x : V n) {i0 i1 i2 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) (u0 u1 u2 : Bool) :
    dartScore (localCube a x i0 i1 i2) u0 u1 u2 2 =
      rawDart a (emb x i0 i1 i2 u0 u1 u2) i2 i0 i1 := by
  dsimp only [dartScore, nextDir, prevDir, f3, rawDart, rawWing]
  rw [cEdge_2 ha x, cEdge_0 ha x h01 h02, cEdge_0 ha x h01 h02, cEdge_2 ha x,
      cEdge_1 ha x h12, cEdge_1 ha x h12, cEdge_2 ha x,
      ← turn_emb_2 x, ← turn_emb_0 x h01 h02, ← turn_emb_1 x h12]

private theorem sum_vertex_local {n : ℕ} {a : E n} (ha : Legal a) {i0 i1 i2 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) (u0 u1 u2 : Bool) :
    (∑ x : V n, vertexScore (localCube a x i0 i1 i2) u0 u1 u2) =
      (∑ x : V n, rawDart a x i0 i1 i2) +
      (∑ x : V n, rawDart a x i1 i2 i0) +
      (∑ x : V n, rawDart a x i2 i0 i1) := by
  simp only [vertexScore, sum_add_distrib,
    dart_local_0 ha _ h01 h02 h12, dart_local_1 ha _ h01 h02 h12, dart_local_2 ha _ h01 h02 h12]
  rw [sum_emb i0 i1 i2 u0 u1 u2 (fun z => rawDart a z i0 i1 i2),
      sum_emb i0 i1 i2 u0 u1 u2 (fun z => rawDart a z i1 i2 i0),
      sum_emb i0 i1 i2 u0 u1 u2 (fun z => rawDart a z i2 i0 i1)]

private theorem sum_cube_local {n : ℕ} {a : E n} (ha : Legal a) {i0 i1 i2 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) :
    (∑ x : V n, cubeScore (localCube a x i0 i1 i2)) =
      8 * (∑ x : V n, rawDart a x i0 i1 i2) +
      8 * (∑ x : V n, rawDart a x i1 i2 i0) +
      8 * (∑ x : V n, rawDart a x i2 i0 i1) := by
  simp only [cubeScore, sum_add_distrib, sum_vertex_local ha h01 h02 h12]
  ring

private lemma quad_offdiag_lb {α : Type*} [DecidableEq α] (s : Finset α) (r : Bool) (w : α → Wing) :
    -(s.card : ℤ) * 15000000000 ≤
      ∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then quad r (w j1) (w j2) else 0 := by
  have off_Vec (f : Wing → ℤ) :
      0 ≤ (∑ j ∈ s, f (w j) * f (w j)) +
        ∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then f (w j1) * f (w j2) else 0 := by
    have hsq : 0 ≤ (∑ j ∈ s, f (w j)) * (∑ j ∈ s, f (w j)) := mul_self_nonneg _
    rw [sum_mul] at hsq
    simp_rw [mul_sum] at hsq
    have hsplit (j1 : α) :
        (∑ j2 ∈ s, f (w j1) * f (w j2)) =
          (∑ j2 ∈ s, if j2 = j1 then f (w j1) * f (w j1) else 0) +
          (∑ j2 ∈ s, if j1 ≠ j2 then f (w j1) * f (w j2) else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j2 _
      by_cases h : j1 = j2
      · subst h; simp
      · simp [h, Ne.symm h]
    have hdiag : (∑ j1 ∈ s, ∑ j2 ∈ s, if j2 = j1 then f (w j1) * f (w j1) else 0) =
        ∑ j1 ∈ s, f (w j1) * f (w j1) := by
      apply sum_congr rfl
      intro j1 hj1
      simp [hj1]
    simp_rw [hsplit] at hsq
    rw [sum_add_distrib, hdiag] at hsq
    exact hsq
  have hq : 0 ≤ (∑ j ∈ s, quad r (w j) (w j)) +
      ∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then quad r (w j1) (w j2) else 0 := by
    cases r
    · have a0 := off_Vec v00; have a1 := off_Vec v01; have a2 := off_Vec v02
      have a3 := off_Vec v03; have a4 := off_Vec v04
      have eq1 : (∑ j ∈ s, quad false (w j) (w j)) =
          (∑ j ∈ s, v00 (w j) * v00 (w j)) + (∑ j ∈ s, v01 (w j) * v01 (w j)) +
          (∑ j ∈ s, v02 (w j) * v02 (w j)) + (∑ j ∈ s, v03 (w j) * v03 (w j)) +
          (∑ j ∈ s, v04 (w j) * v04 (w j)) := by
        simp only [quad, sum_add_distrib]
      have eq2 : (∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then quad false (w j1) (w j2) else 0) =
          (∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then v00 (w j1) * v00 (w j2) else 0) +
          (∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then v01 (w j1) * v01 (w j2) else 0) +
          (∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then v02 (w j1) * v02 (w j2) else 0) +
          (∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then v03 (w j1) * v03 (w j2) else 0) +
          (∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then v04 (w j1) * v04 (w j2) else 0) := by
        simp only [quad, ite_add_zero, sum_add_distrib]
      linarith
    · have a0 := off_Vec v10; have a1 := off_Vec v11
      have a2 := off_Vec v12; have a3 := off_Vec v13
      have eq1 : (∑ j ∈ s, quad true (w j) (w j)) =
          (∑ j ∈ s, v10 (w j) * v10 (w j)) + (∑ j ∈ s, v11 (w j) * v11 (w j)) +
          (∑ j ∈ s, v12 (w j) * v12 (w j)) + (∑ j ∈ s, v13 (w j) * v13 (w j)) := by
        simp only [quad, sum_add_distrib]
      have eq2 : (∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then quad true (w j1) (w j2) else 0) =
          (∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then v10 (w j1) * v10 (w j2) else 0) +
          (∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then v11 (w j1) * v11 (w j2) else 0) +
          (∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then v12 (w j1) * v12 (w j2) else 0) +
          (∑ j1 ∈ s, ∑ j2 ∈ s, if j1 ≠ j2 then v13 (w j1) * v13 (w j2) else 0) := by
        simp only [quad, ite_add_zero, sum_add_distrib]
      linarith
  have hd : (∑ j ∈ s, quad r (w j) (w j)) ≤ (s.card : ℤ) * 15000000000 := by
    calc (∑ j ∈ s, quad r (w j) (w j))
        ≤ ∑ _j ∈ s, (15000000000 : ℤ) := sum_le_sum (fun j _ => diag_bound r (w j))
      _ = (s.card : ℤ) * 15000000000 := by simp [sum_const]
  linarith

private lemma pairs_erase_sum {n : ℕ} (i0 : Fin n) (F : Fin n → Fin n → ℤ) :
    (∑ i1 : Fin n, ∑ i2 : Fin n,
        if i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 then F i1 i2 else 0) =
      ∑ i1 ∈ univ.erase i0, ∑ i2 ∈ univ.erase i0, if i1 ≠ i2 then F i1 i2 else 0 := by
  rw [← sum_subset (subset_univ (univ.erase i0))]
  · apply sum_congr rfl
    intro i1 hi1
    have h01 : i0 ≠ i1 := (mem_erase.mp hi1).1.symm
    rw [← sum_subset (subset_univ (univ.erase i0))]
    · apply sum_congr rfl
      intro i2 hi2
      have h02 : i0 ≠ i2 := (mem_erase.mp hi2).1.symm
      simp [h01, h02]
    · intro i2 _ hi2
      have : i2 = i0 := by simpa [mem_erase] using hi2
      subst this
      simp
  · intro i1 _ hi1
    have : i1 = i0 := by simpa [mem_erase] using hi1
    subst this
    simp

private lemma pairs_erase_card {n : ℕ} (hn : 3 ≤ n) (i0 : Fin n) :
    (∑ i1 ∈ univ.erase i0, ∑ i2 ∈ univ.erase i0, if i1 ≠ i2 then (1 : ℤ) else 0) =
      ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) := by
  have hc1 : (univ.erase i0).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
  have hinner (i1 : Fin n) (hi1 : i1 ∈ univ.erase i0) :
      (∑ i2 ∈ univ.erase i0, if i1 ≠ i2 then (1 : ℤ) else 0) = ((n - 2 : ℕ) : ℤ) := by
    have hsub : ((univ.erase i0).erase i1) ⊆ univ.erase i0 := erase_subset i1 _
    rw [← sum_subset hsub]
    · have hcongr : (∑ i2 ∈ (univ.erase i0).erase i1, if i1 ≠ i2 then (1 : ℤ) else 0) =
          ∑ _i2 ∈ (univ.erase i0).erase i1, (1 : ℤ) := by
        apply sum_congr rfl
        intro i2 hi2
        have hne : i1 ≠ i2 := (mem_erase.mp hi2).1.symm
        simp [hne]
      rw [hcongr, sum_const, card_erase_of_mem hi1, hc1, nsmul_eq_mul, mul_one]
      have hsub2 : n - 1 - 1 = n - 2 := by omega
      rw [hsub2]
    · intro i2 _ hi2
      by_cases heq : i1 = i2
      · simp [heq]
      · exfalso
        exact hi2 (mem_erase.mpr ⟨Ne.symm heq, ‹_›⟩)
  rw [sum_congr rfl hinner, sum_const, hc1, nsmul_eq_mul]

private theorem main_int_bound {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (V n))
    (hsub : G ≤ hypercube n) (hfree : ¬cycleGraph 4 ⊑ G) :
    153600000000 * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 * (G.edgeSet.ncard : ℤ)) -
      360000000000 * (n : ℤ) * ((n - 1 : ℕ) : ℤ) * (2 : ℤ) ^ n ≤
      93204480000 * (n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n := by
  let a := present G
  have ha : Legal a := legal_present hfree
  let D (i0 i1 i2 : Fin n) : Prop := i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2
  have hpoint (i0 i1 i2 : Fin n) :
      (if D i0 i1 i2 then
        8 * (∑ x : V n, rawDart a x i0 i1 i2) +
        8 * (∑ x : V n, rawDart a x i1 i2 i0) +
        8 * (∑ x : V n, rawDart a x i2 i0 i1) else 0) ≤
      (if D i0 i1 i2 then (2 : ℤ) ^ n * 93204480000 else 0) := by
    by_cases hd : D i0 i1 i2
    · rcases hd with ⟨h01, h02, h12⟩
      have hhd : D i0 i1 i2 := ⟨h01, h02, h12⟩
      simp only [hhd, ↓reduceIte, ← sum_cube_local ha h01 h02 h12]
      calc (∑ x : V n, cubeScore (localCube a x i0 i1 i2))
          ≤ ∑ _x : V n, (93204480000 : ℤ) :=
            sum_le_sum (fun x _ => cube_bound _ (valid_local ha x h01 h02 h12))
        _ = (2 : ℤ) ^ n * 93204480000 := by
            simp [sum_const, Fintype.card_bool, Fintype.card_fin]
    · simp [hd]
  have htot := sum_le_sum (s := (univ : Finset (Fin n))) fun i0 _ =>
    sum_le_sum (s := (univ : Finset (Fin n))) fun i1 _ =>
      sum_le_sum (s := (univ : Finset (Fin n))) fun i2 _ => hpoint i0 i1 i2
  have hrot1 :
      (∑ i0 : Fin n, ∑ i1 : Fin n, ∑ i2 : Fin n,
        if D i0 i1 i2 then 8 * (∑ x : V n, rawDart a x i1 i2 i0) else 0) =
      (∑ i0 : Fin n, ∑ i1 : Fin n, ∑ i2 : Fin n,
        if D i0 i1 i2 then 8 * (∑ x : V n, rawDart a x i0 i1 i2) else 0) := by
    conv_lhs =>
      rw [sum_comm]
      arg 2; ext i1
      rw [sum_comm]
    refine sum_congr rfl fun a0 _ => sum_congr rfl fun a1 _ => sum_congr rfl fun a2 _ => ?_
    have heq : D a2 a0 a1 ↔ D a0 a1 a2 := by
      dsimp only [D]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1.symm, h2.symm⟩,
                             fun ⟨h1, h2, h3⟩ => ⟨h2.symm, h3.symm, h1⟩⟩
    by_cases h : D a0 a1 a2
    · rw [if_pos (heq.mpr h), if_pos h]
    · rw [if_neg (mt heq.mp h), if_neg h]
  have hrot2 :
      (∑ i0 : Fin n, ∑ i1 : Fin n, ∑ i2 : Fin n,
        if D i0 i1 i2 then 8 * (∑ x : V n, rawDart a x i2 i0 i1) else 0) =
      (∑ i0 : Fin n, ∑ i1 : Fin n, ∑ i2 : Fin n,
        if D i0 i1 i2 then 8 * (∑ x : V n, rawDart a x i0 i1 i2) else 0) := by
    conv_lhs =>
      arg 2; ext i0
      rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun a0 _ => sum_congr rfl fun a1 _ => sum_congr rfl fun a2 _ => ?_
    have heq : D a1 a2 a0 ↔ D a0 a1 a2 := by
      dsimp only [D]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2.symm, h3.symm, h1⟩,
                             fun ⟨h1, h2, h3⟩ => ⟨h3, h1.symm, h2.symm⟩⟩
    by_cases h : D a0 a1 a2
    · rw [if_pos (heq.mpr h), if_pos h]
    · rw [if_neg (mt heq.mp h), if_neg h]
  have hlhs_split :
      (∑ i0 : Fin n, ∑ i1 : Fin n, ∑ i2 : Fin n,
        if D i0 i1 i2 then
          8 * (∑ x : V n, rawDart a x i0 i1 i2) +
          8 * (∑ x : V n, rawDart a x i1 i2 i0) +
          8 * (∑ x : V n, rawDart a x i2 i0 i1) else 0) =
      24 * (∑ i0 : Fin n, ∑ i1 : Fin n, ∑ i2 : Fin n,
        if D i0 i1 i2 then (∑ x : V n, rawDart a x i0 i1 i2) else 0) := by
    have hite (i0 i1 i2 : Fin n) :
        (if D i0 i1 i2 then
          8 * (∑ x : V n, rawDart a x i0 i1 i2) +
          8 * (∑ x : V n, rawDart a x i1 i2 i0) +
          8 * (∑ x : V n, rawDart a x i2 i0 i1) else 0) =
        (if D i0 i1 i2 then 8 * (∑ x : V n, rawDart a x i0 i1 i2) else 0) +
        (if D i0 i1 i2 then 8 * (∑ x : V n, rawDart a x i1 i2 i0) else 0) +
        (if D i0 i1 i2 then 8 * (∑ x : V n, rawDart a x i2 i0 i1) else 0) := by
      by_cases h : D i0 i1 i2 <;> simp [h]
    simp_rw [hite, sum_add_distrib, hrot1, hrot2]
    have h8 (i0 i1 i2 : Fin n) :
        (if D i0 i1 i2 then 8 * (∑ x : V n, rawDart a x i0 i1 i2) else 0) =
        8 * (if D i0 i1 i2 then (∑ x : V n, rawDart a x i0 i1 i2) else 0) := by
      by_cases h : D i0 i1 i2 <;> simp [h]
    simp_rw [h8, ← mul_sum]
    ring
  rw [hlhs_split] at htot
  have hrhs :
      (∑ i0 : Fin n, ∑ i1 : Fin n, ∑ i2 : Fin n,
        if D i0 i1 i2 then (2 : ℤ) ^ n * 93204480000 else 0) =
      93204480000 * (n : ℤ) * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (2 : ℤ) ^ n := by
    have hi0 (i0 : Fin n) :
        (∑ i1 : Fin n, ∑ i2 : Fin n,
          if D i0 i1 i2 then (2 : ℤ) ^ n * 93204480000 else 0) =
        ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * ((2 : ℤ) ^ n * 93204480000) := by
      dsimp only [D]
      rw [pairs_erase_sum i0]
      have hmul :
          (∑ i1 ∈ univ.erase i0, ∑ i2 ∈ univ.erase i0,
            if i1 ≠ i2 then (2 : ℤ) ^ n * 93204480000 else 0) =
          (∑ i1 ∈ univ.erase i0, ∑ i2 ∈ univ.erase i0, if i1 ≠ i2 then (1 : ℤ) else 0) *
            ((2 : ℤ) ^ n * 93204480000) := by
        rw [sum_mul]
        apply sum_congr rfl fun i1 _ => ?_
        rw [sum_mul]
        apply sum_congr rfl fun i2 _ => ?_
        by_cases h : i1 ≠ i2 <;> simp [h]
      rw [hmul, pairs_erase_card hn i0]
    simp_rw [hi0, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hrhs] at htot
  have hinner_lb (i0 : Fin n) :
      6400000000 * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) *
          (∑ x : V n, if a x i0 then (1 : ℤ) else 0) -
        15000000000 * ((n - 1 : ℕ) : ℤ) * (2 : ℤ) ^ n ≤
      ∑ i1 : Fin n, ∑ i2 : Fin n,
        if D i0 i1 i2 then (∑ x : V n, rawDart a x i0 i1 i2) else 0 := by
    have hswap :
        (∑ i1 : Fin n, ∑ i2 : Fin n,
          if D i0 i1 i2 then (∑ x : V n, rawDart a x i0 i1 i2) else 0) =
        ∑ x : V n, ∑ i1 ∈ univ.erase i0, ∑ i2 ∈ univ.erase i0,
          if i1 ≠ i2 then rawDart a x i0 i1 i2 else 0 := by
      dsimp only [D]
      rw [pairs_erase_sum i0]
      have hpull (i1 i2 : Fin n) :
          (if i1 ≠ i2 then (∑ x : V n, rawDart a x i0 i1 i2) else 0) =
          ∑ x : V n, if i1 ≠ i2 then rawDart a x i0 i1 i2 else 0 := by
        by_cases h : i1 ≠ i2 <;> simp [h]
      simp_rw [hpull]
      conv_lhs => arg 2; ext i1; rw [sum_comm]
      rw [sum_comm]
    rw [hswap]
    have hx_lb (x : V n) :
        6400000000 * ((n - 1 : ℕ) : ℤ) * ((n - 2 : ℕ) : ℤ) * (if a x i0 then (1 : ℤ) else 0) -
          15000000000 * ((n - 1 : ℕ) : ℤ) ≤
        ∑ i1 ∈ univ.erase i0, ∑ i2 ∈ univ.erase i0,
          if i1 ≠ i2 then rawDart a x i0 i1 i2 else 0 := by
      have hsplit (i1 i2 : Fin n) :
          (if i1 ≠ i2 then rawDart a x i0 i1 i2 else 0) =
          (if i1 ≠ i2 then (1 : ℤ) else 0) * (6400000000 * (if a x i0 then (1 : ℤ) else 0)) +
          (if i1 ≠ i2 then quad (a x i0) (rawWing a x i0 i1) (rawWing a x i0 i2) else 0) := by
        by_cases h : i1 ≠ i2 <;> cases ha0 : a x i0 <;> simp [rawDart, h, ha0]
      simp_rw [hsplit, sum_add_distrib, ← sum_mul, pairs_erase_card hn i0]
      have hq := quad_offdiag_lb (univ.erase i0) (a x i0) (fun j => rawWing a x i0 j)
      have hc1 : ((univ.erase i0).card : ℤ) = ((n - 1 : ℕ) : ℤ) := by
        rw [card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]
      rw [hc1] at hq
      linarith
    have hsumx := sum_le_sum (s := (univ : Finset (V n))) fun x _ => hx_lb x
    simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul] at hsumx
    push_cast at hsumx
    linarith
  have hsum_i0 := sum_le_sum (s := (univ : Finset (Fin n))) fun i0 _ => hinner_lb i0
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum_i0
  have hcnt : (∑ i0 : Fin n, ∑ x : V n, if a x i0 then (1 : ℤ) else 0) =
      2 * (G.edgeSet.ncard : ℤ) := by
    rw [sum_comm]
    exact count_present G hsub
  rw [hcnt] at hsum_i0
  linarith

theorem solution : OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro n G ⟨hsub, hfree⟩
  change 2500 * (2 * (G.edgeSet.ncard : ℝ) / 2 ^ n) ≤ 1517 * (n : ℝ) + 18000
  by_cases hn : 3 ≤ n
  · have hint := main_int_bound hn G hsub hfree
    have hreal :
        153600000000 * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (2 * (G.edgeSet.ncard : ℝ)) -
          360000000000 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
        93204480000 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (2 : ℝ) ^ n := by
      exact_mod_cast hint
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 0 < n - 1 := by omega
      exact_mod_cast this
    have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by
      have : 0 < n - 2 := by omega
      exact_mod_cast this
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hn_le : (n : ℝ) ≤ 3 * ((n - 2 : ℕ) : ℝ) := by
      have : n ≤ 3 * (n - 2) := by omega
      exact_mod_cast this
    have herr :
        360000000000 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
        61440000 * 18000 * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (2 : ℝ) ^ n := by
      have h1 : 360000000000 * (n : ℝ) ≤ 61440000 * 18000 * ((n - 2 : ℕ) : ℝ) := by
        linarith
      have hfac : 0 ≤ ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ n := by positivity
      nlinarith
    have hcomb :
        61440000 * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (2500 * (2 * (G.edgeSet.ncard : ℝ))) ≤
        61440000 * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) *
          ((1517 * (n : ℝ) + 18000) * (2 : ℝ) ^ n) := by
      linarith
    have hden_pos : 0 < 61440000 * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by positivity
    have hstep := le_of_mul_le_mul_left hcomb hden_pos
    rw [← mul_div_assoc, div_le_iff₀ h2_pos]
    exact hstep
  · have hcnt := count_present G hsub
    have htriv : 2 * (G.edgeSet.ncard : ℤ) ≤ (2 : ℤ) ^ n * (n : ℤ) := by
      rw [← hcnt]
      calc (∑ x : V n, ∑ i : Fin n, if present G x i then (1 : ℤ) else 0)
          ≤ ∑ _x : V n, ∑ _i : Fin n, (1 : ℤ) :=
            sum_le_sum fun x _ => sum_le_sum fun i _ => by split_ifs <;> decide
        _ = (2 : ℤ) ^ n * (n : ℤ) := by
            simp [sum_const, Fintype.card_bool, Fintype.card_fin]
    have hreal : 2 * (G.edgeSet.ncard : ℝ) ≤ (2 : ℝ) ^ n * (n : ℝ) := by
      exact_mod_cast htriv
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmean : 2 * (G.edgeSet.ncard : ℝ) / (2 : ℝ) ^ n ≤ (n : ℝ) := by
      rw [div_le_iff₀ h2_pos]
      linarith
    have hn_le : (n : ℝ) ≤ 2 := by
      have : n ≤ 2 := by omega
      exact_mod_cast this
    linarith

end OMA.P_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OMA.P_Erdos86_erdos_86_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1.solution
