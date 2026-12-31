import OMAReductions.R_oeis_a389335_R2

-- Credit: @kent234535 (Lean adaptations and reductions), vinnor (three-color cycle Ramsey proof, MIT).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6068a52703e29e4c991a26eb397333ab9baff6c1/proofs/Erdos556.erdos_556.R3.H1.lean
-- 偶数長の閉路に関する同じ命題を使い、importと結論の名前を変更した。
-- Midの検査では、表の各接頭部分の上界を共有するように変更した。


/-
本文件改编自 vinnor 编写并发布的三色圈 Ramsey 数上界 Lean 证明。
https://github.com/vinnor/proof-ledger/tree/76eb2acc6d9888f388fe8d6e65523c21ba123f00/erdos/erdos-556/lean
MIT License

Copyright (c) 2026 vinnor

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Spec
section
namespace Erdos556

abbrev Vertex (m : Nat) := Fin m
abbrev Color := Fin 3

structure Coloring (m : Nat) where
  color : Vertex m → Vertex m → Color
  symm : ∀ x y, color x y = color y x

def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def HasMonoCycle {m : Nat} (c : Coloring m) (n : Nat) : Prop :=
  ∃ (f : Fin n → Vertex m) (k : Color),
    (∀ i j, f i = f j → i = j) ∧
    ∀ i, c.color (f i) (f (next i)) = k

def RamseyCycle (n m : Nat) : Prop :=
  ∀ c : Coloring m, HasMonoCycle c n

def Statement : Prop :=
  ∀ n : Nat, 4 ≤ n → RamseyCycle n (4 * n - 3)

end Erdos556
end

-- Foundation
section
namespace Erdos556
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.symmetric {m : Nat} (c : Coloring m) (x y : Vertex m) :
    c.color x y = c.color y x :=
  c.symm x y

variable {n : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_lt {i : Fin n} (h : i.val + 1 < n) :
    (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_val_of_last {i : Fin n} (h : i.val + 1 = n) :
    (next i).val = 0 := by
  change (i.val + 1) % n = 0
  rw [h, Nat.mod_self]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_ne_self (hn : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [next_val_of_lt hi] at he
    omega
  · have hl : i.val + 1 = n := by omega
    rw [next_val_of_last hl] at he
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem statement_iff_int :
    Statement ↔ ∀ z : Int, 4 ≤ z → RamseyCycle z.toNat (4 * z - 3).toNat := by
  constructor
  · intro h z hz
    have hm : (4 * z - 3).toNat = 4 * z.toNat - 3 := by omega
    rw [hm]
    exact h z.toNat (by omega)
  · intro h n hn
    have hm : (4 * (n : Int) - 3).toNat = 4 * n - 3 := by omega
    have hc := h n (by omega)
    rw [hm, Int.toNat_natCast] at hc
    exact hc

end Erdos556
end

-- GraphBridge
section
namespace Erdos556

variable {n : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem next_eq_add_one (hn : 2 ≤ n) [NeZero n] (i : Fin n) : next i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n from hn)]
  rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cycleGraph_adj_iff_next (hn : 2 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).Adj a b ↔ a = next b ∨ b = next a := by
  match n with
  | 0 | 1 => omega
  | t + 2 =>
    rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add',
      next_eq_add_one hn b, next_eq_add_one hn a]

variable {m : Nat}

def Coloring.colourGraph (c : Coloring m) (k : Color) : SimpleGraph (Vertex m) where
  Adj x y := x ≠ y ∧ c.color x y = k
  symm := ⟨fun x y h => ⟨Ne.symm h.1, (c.symm y x).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance Coloring.decidableColourGraph (c : Coloring m) (k : Color) :
    DecidableRel (c.colourGraph k).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ c.color x y = k))

end Erdos556
end

-- GraphPartition
section
namespace Erdos556

variable {m : Nat}

def IsCompletePartition (G : Color → SimpleGraph (Vertex m)) : Prop :=
  ⊤ = (⨆ k, G k) ∧ Pairwise (fun k l => Disjoint (G k) (G l))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.isCompletePartition (c : Coloring m) : IsCompletePartition c.colourGraph := by
  constructor
  · apply SimpleGraph.ext
    funext x y
    apply propext
    rw [SimpleGraph.top_adj, SimpleGraph.iSup_adj]
    exact ⟨fun h => ⟨c.color x y, h, rfl⟩, fun ⟨_, h⟩ => h.1⟩
  · intro k l hkl
    apply SimpleGraph.disjoint_left.mpr
    intro x y hk hl
    exact hkl (hk.2.symm.trans hl.2)

end Erdos556
end

-- ColourCount
section
namespace Erdos556

variable {m B : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Coloring.sum_colour_edges (c : Coloring m) :
    (∑ k : Color, (c.colourGraph k).edgeFinset.card) = m.choose 2 := by
  let E := fun k => (c.colourGraph k).edgeFinset
  obtain ⟨cover, separated⟩ := c.isCompletePartition
  have hd : (↑(Finset.univ : Finset Color) : Set Color).PairwiseDisjoint E := by
    intro k _ l _ hkl
    exact SimpleGraph.disjoint_edgeFinset.mpr (separated hkl)
  have hu : Finset.univ.biUnion E = (⊤ : SimpleGraph (Vertex m)).edgeFinset := by
    apply Finset.ext
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, E,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      rw [cover, SimpleGraph.iSup_adj]
  calc
    _ = (Finset.univ.biUnion E).card := (Finset.card_biUnion hd).symm
    _ = m.choose 2 := by
      rw [hu, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem exists_colour_above (c : Coloring m) (hB : 3 * B < m.choose 2) :
    ∃ k, B < (c.colourGraph k).edgeFinset.card := by
  by_contra h
  apply (not_le.mpr hB)
  rw [← c.sum_colour_edges]
  calc
    _ ≤ ∑ _k : Color, B := Finset.sum_le_sum fun k _ => le_of_not_gt fun hk => h ⟨k, hk⟩
    _ = 3 * B := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Erdos556
end

-- Four
section
namespace Erdos556.Four

open Finset SimpleGraph

private abbrev V := Vertex 13
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem square {c : Coloring 13} {k : Color} {x y a b : V}
    (hxy : x ≠ y) (hab : a ≠ b)
    (hax : (c.colourGraph k).Adj a x) (hay : (c.colourGraph k).Adj a y)
    (hbx : (c.colourGraph k).Adj b x) (hby : (c.colourGraph k).Adj b y) :
    HasMonoCycle c 4 := by
  let f : Fin 4 → V := fun i =>
    if i = 0 then x else if i = 1 then a else if i = 2 then y else b
  refine ⟨f, k, ?_, ?_⟩
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    simp [f, hxy, hab, hax.ne, hay.ne, hbx.ne, hby.ne,
      Ne.symm hxy, Ne.symm hab, hax.ne.symm, hay.ne.symm, hbx.ne.symm, hby.ne.symm]
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
      Fin.forall_fin_succ]
    exact ⟨hax.symm.2, hay.2, hby.symm.2, hbx.2, fun i => i.elim0⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def edge (x y : V) : Nat := if G.Adj x y then 1 else 0

private def common (x y : V) : Nat := ∑ a, edge G a x * edge G a y
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem row_sum (x : V) : ∑ y, edge G x y = G.degree x := by
  unfold edge
  rw [← card_filter, ← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem common_le_one {c : Coloring 13} (h : ¬HasMonoCycle c 4)
    (k : Color) {x y : V} (hxy : x ≠ y) : common (c.colourGraph k) x y ≤ 1 := by
  unfold common edge
  simp_rw [ite_mul, one_mul, zero_mul, ← ite_and]
  rw [← card_filter, card_le_one]
  intro a ha b hb
  obtain ⟨hax, hay⟩ := (mem_filter.mp ha).2
  obtain ⟨hbx, hby⟩ := (mem_filter.mp hb).2
  by_contra hab
  exact h (square hxy hab hax hay hbx hby)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem common_diag (x : V) : common G x x = G.degree x := by
  rw [← row_sum]
  apply sum_congr rfl
  intro a _
  simp [edge, G.adj_comm (v := a)]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem total_common :
    (∑ x, ∑ y, common G x y) = ∑ a, G.degree a * G.degree a := by
  unfold common
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  simp_rw [← mul_sum, row_sum]
  rw [sum_comm]
  simp_rw [← sum_mul, row_sum]

private def cap (x y : V) : Nat := if x = y then G.degree x else 1
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem total_cap :
    (∑ x, ∑ y, cap G x y) = 2 * G.edgeFinset.card + 156 := by
  have row (x : V) : (∑ y, cap G x y) = G.degree x + 12 := by
    have h (y : V) : cap G x y + (if x = y then 1 else 0) =
        (if x = y then G.degree x else 0) + 1 := by
      by_cases he : x = y <;> simp [cap, he]
    have hs := sum_congr (s₁ := univ) rfl (fun y _ => h y)
    rw [sum_add_distrib, sum_add_distrib, Fintype.sum_ite_eq, Fintype.sum_ite_eq,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
    omega
  simp_rw [row]
  rw [sum_add_distrib, G.sum_degrees_eq_twice_card_edges]
  simp [V, Vertex]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem tangent (d : Nat) : 8 * d ≤ d * d + 16 := by
  by_cases h : 4 ≤ d
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_mul, Nat.mul_add t]
    omega
  · have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd with rfl | rfl | rfl | rfl <;> decide
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem saturated (he : 25 < G.edgeFinset.card)
    (h : ∀ x y, x ≠ y → common G x y ≤ 1) :
    G.edgeFinset.card = 26 ∧ ∀ x y, x ≠ y → common G x y = 1 := by
  have hpt (x y : V) : common G x y ≤ cap G x y := by
    by_cases hxy : x = y
    · subst y
      simp [cap, common_diag]
    · simpa [cap, hxy] using h x y hxy
  have hr (x : V) (_ : x ∈ univ) : (∑ y, common G x y) ≤ ∑ y, cap G x y :=
    sum_le_sum (fun y _ => hpt x y)
  have hu := sum_le_sum hr
  have hl : (∑ x, 8 * G.degree x) ≤ ∑ x, (G.degree x * G.degree x + 16) :=
    sum_le_sum (fun x _ => tangent (G.degree x))
  rw [← mul_sum, G.sum_degrees_eq_twice_card_edges, sum_add_distrib,
    ← total_common, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hl
  have hc := total_cap G
  have ht : (∑ x, ∑ y, common G x y) = ∑ x, ∑ y, cap G x y := by omega
  refine ⟨by omega, ?_⟩
  intro x y hxy
  have hx := (sum_eq_sum_iff_of_le hr).mp ht x (mem_univ x)
  have hxy' := (sum_eq_sum_iff_of_le (fun y _ => hpt x y)).mp hx y (mem_univ y)
  simpa [cap, hxy] using hxy'

private def triangle (x y z : V) : Nat := edge G x y * (edge G z x * edge G z y)

private def rooted (x y z : V) : Nat :=
  if x < y ∧ x < z then triangle G x y z else 0
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem rotate (x y z : V) : triangle G y z x = triangle G x y z := by
  unfold triangle edge
  simp only [G.adj_comm (u := x) (v := z), G.adj_comm (u := y) (v := z)]
  ac_rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem split_triangle (x y z : V) :
    triangle G x y z = rooted G x y z + rooted G y z x + rooted G z x y := by
  unfold rooted
  rw [rotate G y z x, rotate G x y z]
  by_cases hxy : x = y
  · subst y
    simp [triangle, edge]
  by_cases hyz : y = z
  · subst z
    simp [triangle, edge]
  by_cases hxz : x = z
  · subst z
    simp [triangle, edge]
  have key : (x < y ∧ x < z) ∨ (y < z ∧ y < x) ∨ (z < x ∧ z < y) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · rcases lt_or_gt_of_ne hxz with g | g
      · exact Or.inl ⟨h, g⟩
      · exact Or.inr (Or.inr ⟨g, g.trans h⟩)
    · rcases lt_or_gt_of_ne hyz with g | g
      · exact Or.inr (Or.inl ⟨g, h⟩)
      · exact Or.inr (Or.inr ⟨g.trans h, g⟩)
  rcases key with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, a.not_gt, b.not_gt]

private def total (f : V → V → V → Nat) : Nat := ∑ x, ∑ y, ∑ z, f x y z
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem total_rotate (f : V → V → V → Nat) :
    total (fun x y z => f y z x) = total f := by
  unfold total
  rw [sum_comm]
  apply sum_congr rfl
  intro _ _
  rw [sum_comm]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem count_triangles : total (triangle G) = 3 * total (rooted G) := by
  have h : total (triangle G) = total (rooted G) + total (fun x y z => rooted G y z x)
      + total (fun x y z => rooted G z x y) := by
    unfold total
    simp_rw [split_triangle, sum_add_distrib]
  have h' := total_rotate (fun x y z => rooted G y z x)
  rw [total_rotate (rooted G)] at h'
  rw [h, total_rotate (rooted G), h']
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem total_eq_twice_edges (h : ∀ x y, x ≠ y → common G x y = 1) :
    total (triangle G) = 2 * G.edgeFinset.card := by
  have pair (x y : V) : (∑ z, triangle G x y z) = edge G x y := by
    unfold triangle
    rw [← mul_sum]
    change edge G x y * common G x y = edge G x y
    by_cases hxy : x = y
    · subst y
      simp [edge]
    · rw [h x y hxy, mul_one]
  unfold total
  simp_rw [pair, row_sum]
  exact G.sum_degrees_eq_twice_card_edges
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ramsey_four : RamseyCycle 4 13 := by
  intro c
  obtain ⟨k, he⟩ := exists_colour_above (B := 25) c (by decide)
  by_contra h
  obtain ⟨hc, hs⟩ := saturated (c.colourGraph k) he (fun _ _ => common_le_one h k)
  have ht := count_triangles (c.colourGraph k)
  rw [total_eq_twice_edges _ hs, hc] at ht
  omega

end Erdos556.Four
end

-- OrderFoundation
section
namespace Erdos556

def OrderBound (n : Nat) : Prop := RamseyCycle n (4 * n - 3)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem order_four : OrderBound 4 := Four.ramsey_four

end Erdos556
end

-- PPDCExist
section
namespace Erdos556.PPDC.Dual
open Finset
variable {V : Type}

structure Price (V : Type) where
  b : V → ℤ
  e : V → V → ℤ
  symm : ∀ u v, e u v = e v u

variable (P : Price V)

def term (f : V → ℤ) (o : Option V) : ℤ := o.elim 0 f

def links (e : V → V → ℤ) : List V → ℤ
  | [] => 0
  | x :: l => term (e x) l.head? + links e l

def value (p : List V) : ℤ :=
  term P.b p.head? + links P.e p + term P.b p.getLast?

def wing (v : V) (p : List V) : ℤ :=
  term (P.e v) p.head? + links P.e p + P.b (p.getLast?.getD v)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma links_snoc (l : List V) (v : V) :
    links P.e (l ++ [v]) = links P.e l + term (P.e v) l.getLast? := by
  induction l with
  | nil => simp [links, term]
  | cons a l ih =>
    cases l with
    | nil => simp [links, term, P.symm a v]
    | cons b l =>
      rw [List.cons_append, links, ih, links.eq_2 P.e a (b :: l)]
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma links_reverse (l : List V) : links P.e l.reverse = links P.e l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, links_snoc, ih, List.getLast?_reverse, links, add_comm]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma links_split (a b : List V) (v : V) :
    links P.e (a ++ v :: b) = links P.e a + term (P.e v) a.getLast? + links P.e (v :: b) := by
  induction a with
  | nil => simp [links, term]
  | cons x a ih =>
    cases a with
    | nil => simp [links, term, P.symm x v]
    | cons y a =>
      rw [List.cons_append, links, ih, links.eq_2 P.e x (y :: a)]
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma split_value (a b : List V) (v : V) :
    value P (a.reverse ++ v :: b) = wing P v a + wing P v b := by
  unfold value wing
  rw [links_split, links_reverse, List.getLast?_reverse, links.eq_2 P.e v b]
  have h : term P.b (a.reverse ++ v :: b).head? = P.b (a.getLast?.getD v) := by
    rw [List.head?_append, List.head?_reverse]; cases a.getLast? <;> rfl
  have k : term P.b (a.reverse ++ v :: b).getLast? = P.b (b.getLast?.getD v) := by
    simp [List.getLast?_append, List.getLast?_cons, term]
  rw [h,k]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma value_reverse (l : List V) : value P l.reverse = value P l := by
  unfold value
  rw [links_reverse, List.head?_reverse, List.getLast?_reverse]; omega

variable (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]

def gain (v x : V) : ℤ := if G.Adj v x then max 0 (P.b v + P.e v x - P.b x) else 0

def shift (v : V) : Price V where
  b x := 2 * P.b x + gain P G v x
  e x y := 2 * P.e x y - (if x = v then gain P G v y else 0) -
    (if y = v then gain P G v x else 0)
  symm x y := by rw [P.symm x y]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma links_shift (v : V) {p : List V} (h : v ∉ p) :
    links (shift P G v).e p = 2 * links P.e p := by
  induction p with
  | nil => simp [links]
  | cons a p ih =>
    simp only [List.mem_cons, not_or] at h
    rw [links, links, ih h.2]
    cases p with
    | nil => simp [term]
    | cons b p =>
      have ha : a ≠ v := Ne.symm h.1
      have hb : b ≠ v := fun t => h.2 (by simp [t])
      simp only [List.head?_cons, term, Option.elim_some, shift, if_neg ha, if_neg hb]
      omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma wing_shift (v : V) (a : List V) (h : v ∉ a) (c : (v :: a).IsChain G.Adj) :
    ∃ z : List V, z.Perm a ∧ (v :: z).IsChain G.Adj ∧
      wing (shift P G v) v a ≤ 2 * wing P v z := by
  cases a with
  | nil =>
    refine ⟨[], .refl _, c, ?_⟩
    simp [wing, shift, gain, links, term]
  | cons x l =>
    let y := (l.getLast?).getD x
    have hx : x ≠ v := fun e => h (by simp [e])
    have eq : wing (shift P G v) v (x :: l) =
        2 * wing P v (x :: l) + gain P G v y - gain P G v x := by
      unfold wing
      rw [links_shift P G v h]
      simp only [List.head?_cons, List.getLast?_cons, Option.getD_some, term, Option.elim_some,
        shift, if_neg hx]
      dsimp [y]; omega
    by_cases d : gain P G v y ≤ gain P G v x
    · exact ⟨x :: l, .refl _, c, by omega⟩
    have hp : G.Adj v y := by
      by_contra hh
      simp only [gain, if_neg hh, if_pos c.rel] at d
      omega
    have e : wing P v (x :: l).reverse =
        wing P v (x :: l) + (P.b v + P.e v y - P.b y) - (P.b v + P.e v x - P.b x) := by
      unfold wing
      rw [links_reverse, List.getLast?_reverse, List.head?_reverse]
      simp only [List.getLast?_cons, List.head?_cons, Option.getD_some, term, Option.elim_some]
      dsimp [y]; omega
    refine ⟨(x :: l).reverse, List.reverse_perm _, ?_, ?_⟩
    · apply List.IsChain.cons
      · rw [List.isChain_reverse]
        exact List.IsChain.imp (fun {_ _} h' => h'.symm) (List.isChain_cons_cons.mp c).2
      · simpa [List.head?_reverse, List.getLast?_cons, y] using hp
    · simp only [gain, if_pos hp, if_pos c.rel] at d eq
      omega

def capped (L : ℤ) := ∀ p : List V, p.Nodup → p.IsChain G.Adj → value P p ≤ L
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] [DecidableEq V] in
lemma split_chain (a b : List V) (v : V) :
    (a.reverse ++ v :: b).IsChain G.Adj ↔
      (v :: a).IsChain G.Adj ∧ (v :: b).IsChain G.Adj := by
  rw [List.isChain_append, List.isChain_reverse, List.getLast?_reverse, List.head?_cons]
  constructor
  · rintro ⟨ha,hb,e⟩
    refine ⟨List.IsChain.cons (ha.imp (fun {_ _} k => k.symm)) ?_,hb⟩
    exact fun y hy => (e y hy v rfl).symm
  · rintro ⟨ha,hb⟩
    refine ⟨List.IsChain.imp (fun {_ _} k => k.symm)
      (show a.IsChain G.Adj from ha.tail), hb, ?_⟩
    intro x hx y hy
    change some v = some y at hy
    obtain rfl := Option.some.inj hy
    cases a with
    | nil => contradiction
    | cons z l =>
      change some z = some x at hx
      obtain rfl := Option.some.inj hx
      exact ha.rel.symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
lemma first_gain (v : V) {L : ℤ} (hb : capped P G L) (l : List V)
    (nd : l.Nodup) (hc : l.IsChain G.Adj) (hf : v ∉ l) :
    value P l + term (gain P G v) l.head? ≤ L := by
  have old := hb l nd hc
  cases l with
  | nil => simpa [term] using old
  | cons x xs =>
    by_cases adj : G.Adj v x
    · have he := hb (v :: x :: xs) (List.nodup_cons.mpr ⟨hf,nd⟩)
        (List.isChain_cons_cons.mpr ⟨adj,hc⟩)
      unfold value at he old ⊢
      rw [links] at he
      simp only [List.head?_cons, List.getLast?_cons_cons, term, Option.elim_some, gain,
        if_pos adj] at he old ⊢
      omega
    · simpa [gain, term, adj] using old
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma cap_shift (v : V) {L : ℤ} (hb : capped P G L) :
    capped (shift P G v) G (2 * L) := by
  intro p nd hc
  by_cases hv : v ∈ p
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem hv
    rw [← List.reverse_reverse a] at nd hc ⊢
    have ha := (List.nodup_append.mp nd).2.2
    have h1 : v ∉ a.reverse := fun h => ha v (by simpa using h) v (by simp) rfl
    have h2 : v ∉ b := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    obtain ⟨c,d⟩ := (split_chain G a.reverse b v).mp hc
    obtain ⟨x,hx,cx,ex⟩ := wing_shift P G v a.reverse h1 c
    obtain ⟨y,hy,cy,ey⟩ := wing_shift P G v b h2 d
    have perm : (x.reverse ++ v :: y).Perm (a.reverse.reverse ++ v :: b) :=
      ((List.reverse_perm x).trans (hx.trans (List.reverse_perm a.reverse).symm)).append (hy.cons v)
    have h := hb _ (perm.nodup_iff.mpr nd) ((split_chain G x y v).mpr ⟨cx,cy⟩)
    rw [split_value] at h ⊢
    omega
  · have first := first_gain P G v hb p nd hc hv
    have last := first_gain P G v hb p.reverse (List.nodup_reverse.mpr nd)
      (List.isChain_reverse.mpr (hc.imp (fun {_ _} k => k.symm)))
      (by simpa using hv)
    rw [value_reverse, List.head?_reverse] at last
    have mult (o : Option V) : term (shift P G v).b o =
        2 * term P.b o + term (gain P G v) o := by
      cases o <;> simp [term,shift]
    unfold value at first last ⊢
    rw [mult,mult,links_shift P G v hv]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma edge_drop {v w : V} (h : G.Adj v w) :
    (shift (shift P G v) G w).e v w ≤ 0 := by
  have e := P.symm v w
  have hv := h.ne
  have hw := hv.symm
  simp only [shift, gain, if_pos h, if_pos h.symm, if_neg hv, if_neg hw,
    G.loopless.irrefl, ↓reduceIte]
  omega

variable [Fintype V]
def score : ℤ := (∑ x, 2 * P.b x) + ∑ x, ∑ y, if G.Adj x y then P.e x y else 0
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma score_shift (v : V) : score (shift P G v) G = 2 * score P G := by
  have id (x y : V) : (if G.Adj x y then (shift P G v).e x y else 0) =
      2 * (if G.Adj x y then P.e x y else 0) -
        (if x = v then gain P G v y else 0) -
        (if y = v then gain P G v x else 0) := by
    by_cases h : G.Adj x y
    · simp [shift,h]
    by_cases a : x = v
    · subst x; simp [gain,h]
    by_cases b : y = v
    · subst y
      have hn : ¬G.Adj v x := fun t => h t.symm
      simp [gain,h,hn,a]
    simp [h,a,b]
  have su : (∑ x, ∑ y, if x = v then gain P G v y else 0) =
      ∑ x, gain P G v x := by rw [sum_comm]; simp
  have st : (∑ x, ∑ y, if y = v then gain P G v x else 0) =
      ∑ x, gain P G v x := by simp
  unfold score
  simp only [id, sum_sub_distrib, su, st, ← mul_sum]
  simp only [shift, sum_add_distrib, ← mul_sum]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
lemma score_delete {v w : V} (h : P.e v w ≤ 0)
    [DecidableRel (G.deleteEdges {s(v,w)}).Adj] :
    score P G ≤ score P (G.deleteEdges {s(v,w)}) := by
  unfold score
  apply add_le_add_right
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases a : G.Adj x y
  · rw [if_pos a]
    split
    · exact le_rfl
    · rename_i no
      have bad : s(x,y) = s(v,w) := by
        by_contra ne
        exact no (SimpleGraph.deleteEdges_adj.mpr ⟨a,ne⟩)
      rcases Sym2.eq_iff.mp bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · rw [P.symm]; exact h
  · simp [a]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma dual_bound (L : ℤ) (hb : capped P G L) :
    score P G ≤ L * Fintype.card V := by
  classical
  induction hk : G.edgeFinset.card using Nat.strongRecOn generalizing G P L with
  | ind k ih =>
    by_cases he : ∃ v w, G.Adj v w
    · obtain ⟨v,w,h⟩ := he
      let H := G.deleteEdges {s(v,w)}
      have hl : H < G := by
        refine lt_of_le_not_ge (SimpleGraph.deleteEdges_le _) (fun rev => ?_)
        exact (SimpleGraph.deleteEdges_adj.mp (rev h)).2 rfl
      have sh : H.edgeFinset.card < k := by
        rw [← hk]
        exact Finset.card_lt_card (SimpleGraph.edgeFinset_ssubset_edgeFinset.mpr hl)
      let Q := shift (shift P G v) G w
      have cap : capped Q H (2 * (2 * L)) := by
        intro p nd ch
        exact cap_shift _ G w (cap_shift P G v hb) p nd
          (ch.imp (fun {_ _} t => hl.le t))
      have step := ih H.edgeFinset.card sh Q H _ cap rfl
      have le := score_delete Q G (edge_drop P G h)
      change score Q G ≤ score Q H at le
      have eq : score Q G = 2 * (2 * score P G) := by
        unfold Q
        rw [score_shift, score_shift]
      rw [mul_assoc, mul_assoc] at step
      omega
    · have no (a b : V) : ¬ G.Adj a b := fun t => he ⟨_,_,t⟩
      have hv (a : V) : 2 * P.b a ≤ L := by
        have := hb [a] (by simp) (by simp)
        simpa [value, links, term, two_mul] using this
      simp only [score, if_neg (no _ _), Finset.sum_const_zero, add_zero]
      calc
        _ ≤ ∑ _ : V, L := Finset.sum_le_sum fun a _ => hv a
        _ = _ := by simp [mul_comm]

def pricing (w : V → ℕ) : Price V where
  b x := w x
  e x y := (w x : ℤ) + w y
  symm _ _ := add_comm _ _
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] [Fintype V] in
lemma value_pricing (w : V → ℕ) (p : List V) :
    value (pricing w) p = 2 * ((p.map w).sum : ℤ) := by
  induction p with
  | nil => simp [value, links, term]
  | cons a p ih =>
    cases p with
    | nil => simp [value, links, term, pricing, two_mul]
    | cons b p =>
      unfold value at ih ⊢
      rw [links]
      simp only [List.head?_cons, List.getLast?_cons_cons, term, Option.elim_some, pricing,
        List.map_cons, List.sum_cons, Nat.cast_add] at ih ⊢
      omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
lemma score_pricing (w : V → ℕ) :
    score (pricing w) G = 2 * ((∑ x, w x * (G.degree x + 1)) : ℕ) := by
  have sym :
      (∑ x, ∑ y, if G.Adj x y then (w y : ℤ) else 0) =
      (∑ x, ∑ y, if G.Adj x y then (w x : ℤ) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      if_congr (G.adj_comm y x) rfl rfl
  have rows (x : V) : (∑ y, if G.Adj x y then (w x : ℤ) else 0) =
      (w x : ℤ) * (G.degree x : ℤ) := by
    rw [← Finset.sum_filter, ← G.neighborFinset_eq_filter, Finset.sum_const,
      SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_comm]
  have spl (x y : V) :
      (if G.Adj x y then (pricing w).e x y else 0) =
      (if G.Adj x y then (w x : ℤ) else 0) + (if G.Adj x y then (w y : ℤ) else 0) := by
    split <;> simp [pricing]
  unfold score
  simp only [spl, Finset.sum_add_distrib, sym, rows]
  simp only [Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_add, mul_add, mul_one, ← Finset.mul_sum, pricing]
  omega

end Erdos556.PPDC.Dual

namespace Erdos556.PPDC
open Dual
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem weighted_bound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℕ) (l : ℕ)
    (budget : ∀ p : List V, p.Nodup → p.IsChain G.Adj → (p.map w).sum ≤ l) :
    (∑ x, w x * (G.degree x + 1)) ≤ l * Fintype.card V := by
  classical
  have hb : capped (pricing w) G (2 * (l : ℤ)) := by
    intro p nd ch
    rw [value_pricing]
    have := budget p nd ch
    omega
  have bound := dual_bound (pricing w) G _ hb
  rw [score_pricing, mul_assoc, ← Nat.cast_mul] at bound
  omega

end Erdos556.PPDC
end

-- SixBase
section
namespace Erdos556.Six
open Finset

variable {V : Type}

def NoSix (G : SimpleGraph V) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, ∀ e ∈ U, ∀ f ∈ U,
    [a,b,c,d,e,f].Nodup → G.Adj a b → G.Adj b c → G.Adj c d →
      G.Adj d e → G.Adj e f → G.Adj f a → False

def NoFive (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A,
    [a,b,c,d,e].Nodup → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → False

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def N (U : Finset V) (v : V) := U.filter (G.Adj v)
def d (U : Finset V) (v : V) : ℕ := (N G U v).card

def Protected (A T : Finset V) : Prop :=
  T ⊆ A ∧ (∑ x ∈ A, d G A x) ≤ 2 * A.card + T.card ∧
  (∀ x ∈ T, N G A x ⊆ T) ∧
  (∀ x ∈ T, d G A x ≤ 3) ∧
  ∀ x ∈ T, ∀ y ∈ A, x ≠ y → ∃ a ∈ A, ∃ b ∈ A,
    [x,y,a,b].Nodup ∧ G.Adj x a ∧ (G.Adj a b ∨ G.Adj y b)

def H (A B : Finset V) := B.filter fun y => 2 ≤ d G A y
def excess (A B : Finset V) := ∑ y ∈ H G A B, (d G A y - 2)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sum_cross_weighted (L R : Finset V) (w : V → ℕ) :
    ∑ x ∈ L, ∑ y ∈ N G R x, w y = ∑ y ∈ R, d G L y * w y := by
  simp only [N, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  change _ = (L.filter (G.Adj y)).card * w y
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun x _ => if_congr (G.adj_comm _ _) rfl rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sum_cross (L R : Finset V) :
    ∑ x ∈ L, d G R x = ∑ y ∈ R, d G L y := by
  simpa [d] using sum_cross_weighted G L R (fun _ => 1)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem five_free {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {v : V}
    (hv : v ∈ U) (h : NoSix G U) : NoFive G (N G U v) := by
  intro a ha b hb c hc d hd e he nd ab bc cd de
  simp only [N, mem_filter] at ha hb hc hd he
  refine h v hv a ha.1 b hb.1 c hc.1 d hd.1 e he.1 ?_ ha.2 ab bc cd de he.2.symm
  exact List.nodup_cons.mpr ⟨by simp [ha.2.ne, hb.2.ne, hc.2.ne, hd.2.ne, he.2.ne], nd⟩

variable [DecidableEq V]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem d_union (L R : Finset V) (x : V) (h : Disjoint L R) :
    d G (L ∪ R) x = d G L x + d G R x := by
  unfold d N
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem d_cut (U T : Finset V) (x : V) (h : T ⊆ U) :
    d G U x = d G (U \ T) x + d G T x := by
  rw [← d_union _ _ _ _ disjoint_sdiff.symm, sdiff_union_of_subset h]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem degrees_cut (G : SimpleGraph V) [DecidableRel G.Adj] (U T : Finset V) (h : T ⊆ U) :
    ∑ x ∈ U, d G U x = ∑ x ∈ U \ T, d G (U \ T) x + ∑ x ∈ T, d G T x +
      2 * ∑ x ∈ T, d G (U \ T) x := by
  rw [← sum_sdiff h]
  simp only [d_cut G U T _ h, sum_add_distrib]
  rw [sum_cross G (U \ T) T]
  omega

end Erdos556.Six
end

-- SixCore
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V]

structure Around (G : SimpleGraph V) [DecidableRel G.Adj] (U A B T : Finset V)
    (v : V) : Prop where
  center : v ∈ U
  near : A = N G U v
  far : B = U \ insert v A
  guard : Protected G A T
  free : NoSix G U

namespace Around
variable {G : SimpleGraph V} [DecidableRel G.Adj] {U A B T : Finset V} {v : V}
    (s : Around G U A B T v)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem part : insert v A ⊆ U ∧ v ∉ A ∧ Disjoint (insert v A) B ∧ insert v A ∪ B = U := by
  have h : insert v A ⊆ U := insert_subset s.center (s.near ▸ filter_subset _ _)
  rw [s.far]
  exact ⟨h, by simp [s.near, N], disjoint_sdiff, union_sdiff_of_subset h⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cost :
    ∑ x ∈ A, d G U x ≤ 3 * A.card + T.card + B.card + (H G A B).card + excess G A B := by
  have h : H G A B ⊆ B := filter_subset _ _
  have lo : ∑ y ∈ B \ H G A B, d G A y ≤ (B \ H G A B).card := by
    rw [← mul_one (B \ H G A B).card, ← smul_eq_mul]
    apply sum_le_card_nsmul
    intro y hy
    obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
    exact Nat.le_of_lt_succ (lt_of_not_ge fun hd => hn (mem_filter.mpr ⟨hy, hd⟩))
  have hi : ∑ y ∈ H G A B, d G A y = 2 * (H G A B).card + excess G A B := by
    unfold excess
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun y hy => (Nat.add_sub_of_le (mem_filter.mp hy).2).symm
  have eq : ∑ x ∈ A, d G U x =
      A.card + ∑ x ∈ A, d G A x + ∑ y ∈ B, d G A y := by
    rw [← s.part.2.2.2, ← sum_cross G A B]
    conv => rhs; lhs; lhs; rw [← mul_one A.card, ← smul_eq_mul, ← sum_const]
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have av : G.Adj x v := ((mem_filter.mp (s.near ▸ hx : x ∈ N G U v)).2).symm
    rw [d_union _ _ _ _ s.part.2.2.1]
    simp [d, N, filter_insert, av, s.part.2.1, Nat.add_comm]
  have := card_sdiff_add_card_eq_card h
  have := sum_sdiff (f := d G A) h
  have := s.guard.2.1
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fromA {x : V} (hx : x ∈ A) : x ∈ U ∧ G.Adj v x :=
  mem_filter.mp (s.near ▸ hx : x ∈ N G U v)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fromB {r : V} (hr : r ∈ B) :
    r ∈ U ∧ r ≠ v ∧ ∀ x ∈ A, r ≠ x := by
  rw [s.far] at hr
  obtain ⟨hu, h⟩ := mem_sdiff.mp hr
  exact ⟨hu, fun e => h (mem_insert.mpr (.inl e)),
    fun x hx e => h (mem_insert.mpr (.inr (e ▸ hx)))⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem avoid {r : V} (hr : r ∈ H G A B) : N G A r ⊆ A \ T := by
  obtain ⟨rb, two⟩ := mem_filter.mp hr
  obtain ⟨ru, rv, ra⟩ := s.fromB rb
  intro x hx
  obtain ⟨xa, rx⟩ := mem_filter.mp hx
  refine mem_sdiff.mpr ⟨xa, fun xt => ?_⟩
  obtain ⟨y, hy, yx⟩ := exists_mem_ne (s := N G A r) two x
  obtain ⟨ya, ry⟩ := mem_filter.mp hy
  obtain ⟨a, ha, b, hb, nd, xa', ab⟩ := s.guard.2.2.2.2 x xt y ya yx.symm
  obtain ⟨au, va⟩ := s.fromA ha
  obtain ⟨bu, vb⟩ := s.fromA hb
  obtain ⟨xu, vx⟩ := s.fromA xa
  obtain ⟨yu, vy⟩ := s.fromA ya
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at nd
  obtain ⟨⟨xy, xaa, xb⟩, ⟨ya', yb⟩, ab'⟩ := nd
  rcases ab with ab | yb'
  · refine s.free v s.center y yu r ru x xu a au b bu ?_ vy ry.symm rx xa' ab vb.symm
    simp [vx.ne, vy.ne, va.ne, vb.ne, rv.symm, yx, ry.ne.symm, ya', yb,
      ra _ ha, ra _ hb, rx.ne, xaa, xb, ab']
  · refine s.free v s.center a au x xu r ru y yu b bu ?_ va xa'.symm rx.symm ry yb' vb.symm
    simp [vx.ne, vy.ne, va.ne, vb.ne, rv.symm, (Ne.symm xaa), (ra _ ha).symm,
      (Ne.symm ya'), ab', rx.ne.symm, xy, xb, ry.ne, ra _ hb, yb]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem separate {r q : V} (hr : r ∈ H G A B) (hq : q ∈ H G A B)
    (rq : r ≠ q) (three : 2 < d G A r) : Disjoint (N G A r) (N G A q) := by
  obtain ⟨ru, rv, ra⟩ := s.fromB (mem_filter.mp hr).1
  obtain ⟨qu, qv, qa⟩ := s.fromB (mem_filter.mp hq).1
  apply disjoint_left.mpr
  intro x hx hx'
  obtain ⟨xa, rx⟩ := mem_filter.mp hx
  have qx := (mem_filter.mp hx').2
  obtain ⟨y, hy, yx⟩ := exists_mem_ne (s := N G A q) (mem_filter.mp hq).2 x
  obtain ⟨ya, qy⟩ := mem_filter.mp hy
  obtain ⟨z, hz, hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := {x,y}) (t := N G A r) (card_le_two.trans_lt three)
  obtain ⟨za, rz⟩ := mem_filter.mp hz
  simp only [mem_insert, mem_singleton, not_or] at hn
  obtain ⟨xu, vx⟩ := s.fromA xa
  obtain ⟨yu, vy⟩ := s.fromA ya
  obtain ⟨zu, vz⟩ := s.fromA za
  refine s.free v s.center z zu r ru x xu q qu y yu ?_ vz rz.symm rx qx.symm qy vy.symm
  simp [vz.ne, vx.ne, vy.ne, rv.symm, qv.symm, rz.ne.symm, hn.1, (qa _ za).symm,
    hn.2, rx.ne, rq, ra _ ya, qx.ne.symm, yx.symm, qy.ne]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem spend (S : Finset V) (hs : S ⊆ H G A B) (ne : S.Nonempty) :
    2 + ∑ r ∈ S, (d G A r - 2) ≤ (S.biUnion (N G A)).card := by
  induction S using strongInductionOn with
  | _ S ih =>
    by_cases pos : ∃ r ∈ S, 2 < d G A r
    · obtain ⟨r, hr, rd⟩ := pos
      have sub := (erase_subset r S).trans hs
      have dis : Disjoint (N G A r) ((S.erase r).biUnion (N G A)) := by
        rw [disjoint_biUnion_right]
        exact fun q hq => s.separate (hs hr) (sub hq) (mem_erase.mp hq).1.symm rd
      have hu : S.biUnion (N G A) = N G A r ∪ (S.erase r).biUnion (N G A) := by
        rw [← biUnion_insert, insert_erase hr]
      rw [hu, card_union_of_disjoint dis, ← add_sum_erase _ _ hr]
      change _ ≤ d G A r + _
      by_cases rem : (S.erase r).Nonempty
      · have := ih _ (erase_ssubset hr) sub rem
        omega
      · rw [not_nonempty_iff_eq_empty.mp rem, sum_empty]
        omega
    · obtain ⟨r, hr⟩ := ne
      have h0 : ∑ q ∈ S, (d G A q - 2) = 0 :=
        sum_eq_zero fun q hq => Nat.sub_eq_zero_of_le (le_of_not_gt fun h => pos ⟨q,hq,h⟩)
      rw [h0, add_zero]
      exact (mem_filter.mp (hs hr)).2.trans (card_le_card (subset_biUnion_of_mem _ hr))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem oneCap (h : (H G A B).card = 1) : 2 + excess G A B + T.card ≤ A.card := by
  have hs := s.spend (H G A B) (Subset.refl _) (card_pos.mp (by omega))
  have sub : (H G A B).biUnion (N G A) ⊆ A \ T :=
    biUnion_subset_iff_forall_subset.mpr fun _ hr => s.avoid hr
  exact (Nat.add_le_add_right (hs.trans (card_le_card sub)) _).trans_eq
    (card_sdiff_add_card_eq_card s.guard.1)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem manyCap (h : 2 ≤ (H G A B).card) (p : 0 < excess G A B) :
    4 + excess G A B + T.card ≤ A.card := by
  obtain ⟨r,hr,rd⟩ : ∃ r ∈ H G A B, 2 < d G A r := by
    by_contra hn
    exact p.ne' (sum_eq_zero fun q hq =>
      Nat.sub_eq_zero_of_le (le_of_not_gt fun hd => hn ⟨q,hq,hd⟩))
  let S := (H G A B).erase r
  have sub : S ⊆ H G A B := erase_subset _ _
  have hs := s.spend S sub (card_pos.mp (by unfold S; rw [card_erase_of_mem hr]; omega))
  have dis : Disjoint (N G A r) (S.biUnion (N G A)) := by
    rw [disjoint_biUnion_right]
    exact fun q hq => s.separate hr (sub hq) (mem_erase.mp hq).1.symm rd
  have inc : N G A r ∪ S.biUnion (N G A) ⊆ A \ T :=
    union_subset (s.avoid hr) (biUnion_subset_iff_forall_subset.mpr fun _ hq => s.avoid (sub hq))
  have le := card_le_card inc
  rw [card_union_of_disjoint dis] at le
  change d G A r + _ ≤ _ at le
  have := card_sdiff_add_card_eq_card s.guard.1
  unfold excess
  rw [← add_sum_erase _ _ hr]
  unfold S at *
  omega

end Around
end Erdos556.Six
end

-- P5
section
namespace Erdos556.Six
open Finset

variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {A : Finset V}

private def Square (G : SimpleGraph V) (A : Finset V) (x : V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, [x,a,b,c].Nodup ∧
    G.Adj x a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c x
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem Square.lift {R : Finset V} {x : V} (h : Square G R x) (sub : R ⊆ A) :
    Square G A x := by
  obtain ⟨a,ha,b,hb,c,hc,edges⟩ := h
  exact ⟨a,sub ha,b,sub hb,c,sub hc,edges⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem NoFive.restrict {R : Finset V} (h : NoFive G A) (sub : R ⊆ A) : NoFive G R :=
  fun a ha b hb c hc d hd e he => h a (sub ha) b (sub hb) c (sub hc) d (sub hd) e (sub he)

variable [DecidableEq V]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem closed {x : V} (free : NoFive G A) (hx : x ∈ A) (sq : Square G A x) :
    (∀ y ∈ N G A x, Square G A y) ∧ d G A x ≤ 3 := by
  obtain ⟨a,ha,b,hb,c,hc,nd,xa,ab,bc,cx⟩ := sq
  have sub : N G A x ⊆ {a,b,c} := by
    intro y hy
    obtain ⟨hy, xy⟩ := mem_filter.mp hy
    by_contra hn
    simp only [mem_insert, mem_singleton, not_or] at hn
    refine free y hy x hx a ha b hb c hc (List.nodup_cons.mpr ⟨?_,nd⟩) xy.symm xa ab bc
    simp [xy.ne.symm, hn.1, hn.2.1, hn.2.2]
  refine ⟨?_, (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_le_two _))⟩
  intro y hy
  have hy' := sub hy
  simp only [mem_insert, mem_singleton] at hy'
  have xb : x ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have ac : a ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
  rcases hy' with rfl | rfl | rfl
  · exact ⟨b,hb,c,hc,x,hx,by simp [ab.ne,ac,xa.ne.symm,bc.ne,xb.symm,cx.ne],
      ab,bc,cx,xa⟩
  · exact ⟨c,hc,x,hx,a,ha,by simp [bc.ne,xb.symm,ab.ne.symm,cx.ne,ac.symm,xa.ne],
      bc,cx,xa,ab⟩
  · exact ⟨x,hx,a,ha,b,hb,by simp [cx.ne,ac.symm,bc.ne.symm,xa.ne,xb,ab.ne],
      cx,xa,ab,bc⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem guard_pair {x y : V} (sq : Square G A x) (xy : x ≠ y) :
    ∃ a ∈ A, ∃ b ∈ A, [x,y,a,b].Nodup ∧ G.Adj x a ∧ (G.Adj a b ∨ G.Adj y b) := by
  obtain ⟨a,ha,b,hb,c,hc,nd,xa,ab,bc,cx⟩ := sq
  have xb : x ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have ac : a ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [e])
  by_cases ya : y = a
  · subst y
    exact ⟨c,hc,b,hb,by simp [xa.ne, cx.ne.symm, xb, ac, ab.ne, bc.ne.symm],
      cx.symm, .inl bc.symm⟩
  by_cases yb : y = b
  · subst y
    exact ⟨a,ha,c,hc,by simp [xb,xa.ne,cx.ne.symm,ab.ne.symm,bc.ne,ac],xa,.inr bc⟩
  exact ⟨a,ha,b,hb,by simp [xy,xa.ne,xb,ya,yb,ab.ne],xa,.inl ab⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem lowCore (free : NoFive G A) (none : ∀ x ∈ A, ¬ Square G A x)
    (lo : ∀ x ∈ A, 2 ≤ d G A x) (x : V) (hx : x ∈ A) : d G A x ≤ 2 := by
  by_contra! big
  obtain ⟨a,ha⟩ := (card_pos (s := N G A x)).mp (by exact lt_trans (by decide : 0 < 2) big)
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  obtain ⟨b,hb,bx⟩ := exists_mem_ne (s := N G A a) (lo a ha) x
  obtain ⟨hb,ab⟩ := mem_filter.mp hb
  obtain ⟨c,hc,hn⟩ := exists_mem_notMem_of_card_lt_card
    (s := {a,b}) (t := N G A x) (card_le_two.trans_lt big)
  obtain ⟨hc,xc⟩ := mem_filter.mp hc
  simp only [mem_insert,mem_singleton,not_or] at hn
  have nb : ¬ G.Adj b c := fun bc => none x hx ⟨a,ha,b,hb,c,hc,
    by simp [xa.ne,bx.symm,xc.ne,ab.ne,Ne.symm hn.1,Ne.symm hn.2],xa,ab,bc,xc.symm⟩
  have xb : G.Adj x b := by
    obtain ⟨z,hz,za⟩ := exists_mem_ne (s := N G A b) (lo b hb) a
    obtain ⟨hz,bz⟩ := mem_filter.mp hz
    by_cases zx : z = x
    · exact zx ▸ bz.symm
    have zc : z ≠ c := fun e => nb (e ▸ bz)
    exact False.elim (free z hz b hb a ha x hx c hc
      (by simp [bz.ne.symm,za,zx,zc,ab.ne.symm,bx,Ne.symm hn.2,xa.ne.symm,Ne.symm hn.1,xc.ne])
      bz.symm ab.symm xa.symm xc)
  obtain ⟨z,hz,zx⟩ := exists_mem_ne (s := N G A c) (lo c hc) x
  obtain ⟨hz,cz⟩ := mem_filter.mp hz
  by_cases za : z = a
  · subst z
    exact none x hx ⟨b,hb,a,ha,c,hc,
      by simp [xb.ne,xa.ne,xc.ne,ab.ne.symm,Ne.symm hn.2,Ne.symm hn.1],xb,ab.symm,cz.symm,xc.symm⟩
  have zb : z ≠ b := fun e => nb (e ▸ cz.symm)
  exact free z hz c hc x hx a ha b hb
    (by simp [cz.ne.symm,zx,za,zb,xc.ne.symm,hn.1,hn.2,xa.ne,xb.ne,ab.ne])
    cz.symm xc.symm xa ab
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem forestCost (free : NoFive G A) (none : ∀ x ∈ A, ¬ Square G A x) :
    ∑ x ∈ A, d G A x ≤ 2 * A.card := by
  induction A using strongInductionOn with
  | _ A ih =>
    by_cases lo : ∀ x ∈ A, 2 ≤ d G A x
    · rw [mul_comm, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ (lowCore free none lo)
    push Not at lo
    obtain ⟨x,hx,small⟩ := lo
    have sub : ({x} : Finset V) ⊆ A := singleton_subset_iff.mpr hx
    have cut := degrees_cut G A _ sub
    have css := card_sdiff_add_card_eq_card sub
    have ss : A \ {x} ⊂ A := by
      refine ⟨sdiff_subset, fun h => ?_⟩
      exact (mem_sdiff.mp (h hx)).2 (mem_singleton_self x)
    have cost := ih _ ss (free.restrict ss.1) fun y hy sq => none y (ss.1 hy) (sq.lift ss.1)
    have eq := d_cut G A _ x sub
    have iso : d G {x} x = 0 := by simp [d,N]
    rw [sum_singleton, sum_singleton] at cut
    rw [card_singleton] at css
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem p5_bound (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (free : NoFive G A) : ∃ T, Protected G A T := by
  classical
  let T := A.filter (Square G A)
  have sub : T ⊆ A := filter_subset _ _
  have enclosed : ∀ x ∈ T, N G A x ⊆ T := by
    intro x hx y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,
      (closed free (sub hx) (mem_filter.mp hx).2).1 y hy⟩
  have bound : ∀ x ∈ T, d G A x ≤ 3 := fun _ hx =>
    (closed free (sub hx) (mem_filter.mp hx).2).2
  refine ⟨T,sub,?_,enclosed,bound,fun _ hx _ _ h => guard_pair (mem_filter.mp hx).2 h⟩
  have cost := forestCost (free.restrict (show A \ T ⊆ A from sdiff_subset)) (by
    intro x hx sq
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, sq.lift sdiff_subset⟩))
  have zero : ∑ x ∈ T, d G (A \ T) x = 0 := by
    refine sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_of_forall_notMem fun y hy => ?_)
    obtain ⟨hy,xy⟩ := mem_filter.mp hy
    exact (mem_sdiff.mp hy).2 (enclosed x hx (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,xy⟩))
  have le : ∑ x ∈ T, d G T x ≤ T.card * 3 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    have h := bound x hx
    rw [d_cut G A T x sub] at h
    omega
  have := card_sdiff_add_card_eq_card sub
  rw [degrees_cut _ _ _ sub,zero]
  omega

end Erdos556.Six
end

-- SixLocal
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U A B T : Finset V} {v : V}

namespace Around
variable (s : Around G U A B T v)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem sparseB {u : V} (hu : u ∈ B) : d G (H G A B) u ≤ 1 := by
  apply card_le_one.mpr
  intro r hr q hq
  by_contra rq
  obtain ⟨hr,ur⟩ := mem_filter.mp hr
  obtain ⟨hq,uq⟩ := mem_filter.mp hq
  obtain ⟨rb,r2⟩ := mem_filter.mp hr
  obtain ⟨qb,q2⟩ := mem_filter.mp hq
  obtain ⟨x,hx,_⟩ := exists_mem_ne (s := N G A r) r2 v
  obtain ⟨y,hy,yx⟩ := exists_mem_ne (s := N G A q) q2 x
  obtain ⟨xa,rx⟩ := mem_filter.mp hx
  obtain ⟨ya,qy⟩ := mem_filter.mp hy
  obtain ⟨xu,vx⟩ := mem_filter.mp (s.near ▸ xa : x ∈ N G U v)
  obtain ⟨yu,vy⟩ := mem_filter.mp (s.near ▸ ya : y ∈ N G U v)
  have diff : ∀ z ∈ B, z ≠ v ∧ z ≠ x ∧ z ≠ y := by
    intro z hz
    have nh := (mem_sdiff.mp (s.far ▸ hz : z ∈ U \ insert v A)).2
    exact ⟨fun e => nh (mem_insert.mpr (.inl e)), fun e => nh (mem_insert.mpr (.inr (e ▸ xa))),
      fun e => nh (mem_insert.mpr (.inr (e ▸ ya)))⟩
  have sub : B ⊆ U := s.far ▸ sdiff_subset
  obtain ⟨rv,_,ry⟩ := diff r rb
  obtain ⟨qv,qx,_⟩ := diff q qb
  obtain ⟨uv,ux,uy⟩ := diff u hu
  refine s.free v s.center x xu r (sub rb) u (sub hu) q (sub qb) y yu ?_
    vx rx.symm ur.symm uq qy vy.symm
  simp [vx.ne,rv.symm,uv.symm,qv.symm,vy.ne,rx.ne.symm,ux.symm,qx.symm,yx.symm,
    ur.ne.symm,rq,ry,uq.ne,uy,qy.ne]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem heavy (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x) :
    k * (H G A B).card ≤ B.card + excess G A B := by
  have budget : ∑ r ∈ H G A B, d G B r ≤ B.card := by
    rw [sum_cross, ← mul_one B.card, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun _ hu => s.sparseB hu
  have h : k * (H G A B).card ≤ ∑ r ∈ H G A B, (d G B r + (d G A r - 2)) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro r hr
    obtain ⟨ru,rn⟩ := mem_sdiff.mp (s.far ▸ (mem_filter.mp hr).1 : r ∈ U \ insert v A)
    have rv : ¬ G.Adj r v := fun e => rn (mem_insert.mpr (.inr
      (s.near.symm ▸ (mem_filter.mpr ⟨ru,e.symm⟩ : r ∈ N G U v))))
    have kk := lo r ru
    rw [← s.part.2.2.2, d_union _ _ _ _ s.part.2.2.1] at kk
    have eq : d G (insert v A) r = d G A r := by simp [d,N,filter_insert,rv]
    omega
  rw [sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_right budget _)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem localBudget :
    ∑ x ∈ A, d G U x ≤ 3 * A.card + B.card + (H G A B).card + A.card ∧
    ((H G A B).card ≤ 1 ∨
      (excess G A B = 0 ∧ 2 + T.card ≤ A.card) ∨ 4 + excess G A B + T.card ≤ A.card) := by
  have le := s.cost
  have t := card_le_card s.guard.1
  rcases Nat.eq_zero_or_pos (H G A B).card with z|pos
  · have eq : excess G A B = 0 := by simp [excess,card_eq_zero.mp z]
    omega
  by_cases one : (H G A B).card = 1
  · have := s.oneCap one
    omega
  by_cases zero : excess G A B = 0
  · obtain ⟨r,hr⟩ := card_pos.mp pos
    have h : 2 ≤ (A \ T).card := (mem_filter.mp hr).2.trans (card_le_card (s.avoid hr))
    have := card_sdiff_add_card_eq_card s.guard.1
    omega
  have := s.manyCap (by omega) (by omega)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem balance (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x)
    (regime : (k = 2 ∧ U.card ≤ 20) ∨ (k = 3 ∧ U.card = 21)) :
    (k = 2 → 2 * (∑ x ∈ A, d G U x) + 21 * A.card ≤ 2 * (A.card * A.card) + 137) ∧
    (k = 3 → 3 * (∑ x ∈ A, d G U x) + 31 * A.card ≤ 3 * (A.card * A.card) + 200) := by
  have eq := card_sdiff_add_card_eq_card s.part.1
  rw [← s.far, card_insert_of_notMem s.part.2.1] at eq
  have h := s.heavy k lo
  have le := s.cost
  obtain ⟨basic,alt⟩ := s.localBudget
  have tan (a m : ℕ) : (2 * m + 1) * a ≤ a * a + m * (m + 1) := by
    rcases le_or_gt a m with p|p
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le p
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_comm b a]
      omega
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ a from p)
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
      rw [Nat.mul_comm b m]
      omega
  have six := tan A.card 6
  have seven := tan A.card 7
  rcases regime with ⟨r,n⟩|⟨r,n⟩ <;> subst k <;> omega

end Around
end Erdos556.Six
end

-- Six
section
namespace Erdos556.Six
open Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
private theorem cancelSquares (k p q : ℕ)
    (pt : ∀ v ∈ U, k * (∑ x ∈ N G U v, d G U x) + p * d G U v ≤
      k * (d G U v * d G U v) + q) :
    p * (∑ x ∈ U, d G U x) ≤ U.card * q := by
  have h := sum_le_sum pt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_cross_weighted, sum_const, smul_eq_mul] at h
  exact Nat.le_of_add_le_add_left h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem coreEstimate (free : NoSix G U) (k : ℕ) (lo : ∀ x ∈ U, k + 2 ≤ d G U x)
    (regime : (k = 2 ∧ U.card ≤ 20) ∨ (k = 3 ∧ U.card = 21)) :
    (k = 2 → 21 * (∑ x ∈ U, d G U x) ≤ U.card * 137) ∧
    (k = 3 → 31 * (∑ x ∈ U, d G U x) ≤ U.card * 200) := by
  have pt (v : V) (hv : v ∈ U) :
      (k = 2 → 2 * (∑ x ∈ N G U v, d G U x) + 21 * d G U v ≤
        2 * (d G U v * d G U v) + 137) ∧
      (k = 3 → 3 * (∑ x ∈ N G U v, d G U x) + 31 * d G U v ≤
        3 * (d G U v * d G U v) + 200) := by
    obtain ⟨T,ht⟩ := p5_bound G _ (five_free hv free)
    exact (Around.mk hv rfl rfl ht free).balance k lo regime
  exact ⟨fun e => cancelSquares 2 _ _ fun v hv => (pt v hv).1 e,
    fun e => cancelSquares 3 _ _ fun v hv => (pt v hv).2 e⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem peel {v : V} (hv : v ∈ U) :
    (∑ x ∈ U, d G U x) = (∑ x ∈ U \ {v}, d G (U \ {v}) x) + 2 * d G U v := by
  have sub := singleton_subset_iff.mpr hv
  have iso : d G {v} v = 0 := by simp [d,N]
  rw [degrees_cut _ _ _ sub, sum_singleton, sum_singleton, d_cut G U {v} v sub, iso,
    add_zero, add_zero]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem restrictSix (free : NoSix G U) {S : Finset V} (sub : S ⊆ U) : NoSix G S :=
  fun a ha b hb c hc d hd e he f hf =>
    free a (sub ha) b (sub hb) c (sub hc) d (sub hd) e (sub he) f (sub hf)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem smallWindow (free : NoSix G U) (order : U.card ≤ 20) :
    ∑ x ∈ U, d G U x < 6 * U.card + 12 := by
  induction U using strongInductionOn with
  | _ U ih =>
    by_cases lo : ∀ x ∈ U, 2 + 2 ≤ d G U x
    · have := (coreEstimate free 2 lo (.inl ⟨rfl,order⟩)).1 rfl
      omega
    push Not at lo
    obtain ⟨v,hv,small⟩ := lo
    have eq := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hv)
    rw [card_singleton] at eq
    have ss : U \ {v} ⊂ U := ⟨sdiff_subset,
      fun h => (mem_sdiff.mp (h hv)).2 (mem_singleton_self v)⟩
    have := ih _ ss (restrictSix free ss.1) (by omega)
    rw [peel (G := G) hv]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cap21 (free : NoSix G U) (order : U.card = 21) :
    ∑ x ∈ U, d G U x < 140 := by
  by_cases lo : ∀ x ∈ U, 3 + 2 ≤ d G U x
  · have := (coreEstimate free 3 lo (.inr ⟨rfl,order⟩)).2 rfl
    omega
  push Not at lo
  obtain ⟨v,hv,small⟩ := lo
  have eq := card_sdiff_add_card_eq_card (singleton_subset_iff.mpr hv)
  rw [card_singleton] at eq
  have := smallWindow (restrictSix free (show U \ {v} ⊆ U from sdiff_subset)) (by omega)
  rw [peel (G := G) hv]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem avoidColour (c : Coloring 21) (h : ¬ HasMonoCycle c 6) (k : Color) :
    NoSix (c.colourGraph k) univ := by
  intro a _ b _ x _ y _ z _ w _ nd ab bx xy yz zw wa
  apply h
  refine ⟨[a,b,x,y,z,w].get,k,fun _ _ e => nd.get_inj_iff.mp e,?_⟩
  intro i
  fin_cases i
  · exact ab.2
  · exact bx.2
  · exact xy.2
  · exact yz.2
  · exact zw.2
  · exact wa.2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ramsey_six : RamseyCycle 6 21 := by
  intro c
  by_contra h
  obtain ⟨k,large⟩ := exists_colour_above (B := 69) c (by decide)
  let F := c.colourGraph k
  have small := cap21 (avoidColour c h k) (by simp [Vertex])
  have eq (v : Vertex 21) : d F univ v = F.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rfl
  change ∑ v, d F univ v < 140 at small
  simp only [eq, SimpleGraph.sum_degrees_eq_twice_card_edges] at small
  change 69 < F.edgeFinset.card at large
  omega

end Erdos556.Six
end

-- LevelsArithmetic
section
namespace Erdos556.Levels

def pairs (m : ℕ) : ℕ := m * (m - 1) / 2

private def entry (data i : ℕ) : ℕ := (data / 1000^i) % 1000

def p6 : ℕ → ℕ := entry
  257248240232224216208201193185178171163156149142135129122116109103097091085079073068062057052047042038033029025021017014010006003001000000

def p8 : ℕ → ℕ := entry
  292281270260250240231221211202193184176167159151142135128120113106098092086080074069062057052049043038033029025022021015010006003001000000

def p10 : ℕ → ℕ := entry
  299289279270260249240230220211203196187177169160151144137131123115109102095088083081073064058053048044039037036028021015010006003001000000

def p12 : ℕ → ℕ := entry
  316305296287277267257248238227217208201194184174167160154145136128123121111100092086080074069063058056055045036028021015010006003001000000

def allTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n + 1 => f (n + 1) && allTo f n
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem extract {f : ℕ → Bool} {m i : ℕ} (h : allTo f m = true) (le : i ≤ m) :
    f i = true := by
  induction m with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h
  | succ m ih =>
    rw [allTo, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact h.1
    · exact ih h.2 (by omega)

private def baseCheck (m : ℕ) : Bool :=
  let x := p6 m + 1
  decide (pairs m < x) ||
    (decide (22 * m ≤ 20 * x) &&
      decide (22 * m * x + 12 * (m - 1) * m * m < 20 * x * x))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem baseTable : allTo baseCheck 45 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem baseBound (m e : ℕ) (hm : m ≤ 45) (he : e ≤ pairs m)
    (quad : 20 * e * e ≤ 22 * m * e + 12 * (m - 1) * m * m) : e ≤ p6 m := by
  have tab := extract baseTable hm
  simp only [baseCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at tab
  by_contra bad
  let x := p6 m + 1
  have inc : x ≤ e := by omega
  rcases tab with trivial | ⟨slope, gap⟩
  · omega
  · have right := Nat.mul_le_mul_right e (Nat.mul_le_mul_left 20 inc)
    have left := Nat.mul_le_mul_right (e - x) slope
    rw [Nat.mul_sub, Nat.mul_sub] at left
    have a := Nat.mul_le_mul_left (22 * m) inc
    have b := Nat.mul_le_mul_left (20 * x) inc
    unfold x at *
    omega

def nearCheck (l : ℕ) (p q : ℕ → ℕ) (M : ℕ) : Bool :=
  if M < l + 2 then decide (pairs M ≤ p M) else
  let m := M - l
  decide (q M ≤ p M) &&
    decide (pairs l + p (m - 1) + l + m - 1 ≤ p M) &&
    allTo (fun u => decide (pairs l + p u + 2 * m ≤ p M + u)) m

def cut (budget target a d sub one zh : ℕ) : Bool :=
  decide (budget + sub + 2 * one + zh + (d + 1) * a < (d + 2) * (target + 1)) ||
  decide (budget + sub + one + d * a < (d + 1) * (target + 1)) ||
  (decide (1 ≤ d) && decide (budget + sub + (d - 1) * a < d * (target + 1)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cutSound {budget target a d sub one zh E A : ℕ}
    (ha : A ≤ a) (h0 : d * E + A ≤ budget + sub)
    (h1 : (d + 1) * E + A ≤ budget + sub + one)
    (h2 : (d + 2) * E + A ≤ budget + sub + 2 * one + zh)
    (hc : cut budget target a d sub one zh = true) : E + A ≤ target := by
  by_contra bad
  have inc : target + 1 ≤ E + A := by omega
  simp only [cut, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ((c | c) | ⟨hd, c⟩)
  · have u := Nat.mul_le_mul_left (d + 2) inc
    have v := Nat.mul_le_mul_left (d + 1) ha
    rw [Nat.mul_add _ E A, Nat.add_mul _ _ A] at u
    rw [Nat.add_mul _ _ A] at v
    omega
  · have u := Nat.mul_le_mul_left (d + 1) inc
    have v := Nat.mul_le_mul_left d ha
    rw [Nat.mul_add _ E A, Nat.add_mul _ _ A] at u
    omega
  · have u := Nat.mul_le_mul_left d inc
    have v := Nat.mul_le_mul_left (d - 1) ha
    rw [Nat.mul_add _ E A] at u
    rw [Nat.sub_mul _ _ A] at v
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem near8 : allTo (nearCheck 6 p8 p6) 45 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem near10 : allTo (nearCheck 8 p10 p8) 45 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem near12 : allTo (nearCheck 10 p12 p10) 45 = true := by decide +kernel

def tailCheck (budget target a one zh step : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, d, sub => cut budget target a d sub one zh
  | r + 1, d, sub =>
    cut budget target a d sub one zh ||
      tailCheck budget target a one zh step r (d + 1) (sub + step)

def tree (p : ℕ → ℕ) (l m target low tail z h : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, alpha, d, sub =>
    let a := alpha + tail
    decide (p m + a ≤ target) ||
      tailCheck (l * m) target a (p z + z * (m - z - h)) (z * h) (p (m - 1)) tail d sub
  | r + 1, top, alpha, d, sub =>
    let a := alpha + (r + 1) * top + tail
    decide (p m + a ≤ target) ||
      cut (l * m) target a d sub (p z + z * (m - z - h)) (z * h) ||
      allTo (fun t => decide (t < low) ||
        tree p l m target low tail z h r t (alpha + t) (d + 1) (sub + p (m - t))) top

def profileCheck (l : ℕ) (p : ℕ → ℕ) (M : ℕ) : Bool :=
  if M < l + 2 then true else
  let m := M - l
  let target := p M - (pairs l - (l - 4))
  allTo (fun b =>
    if b = 1 ∨ l / 2 < b then
      let low := if b = 1 then 0 else 1
      let cap := min (l / 2) (l + 1 - b)
      let tail := b - cap
      allTo (fun y =>
        decide (y < low) || decide (cap * y + tail + p m ≤ target) ||
        if cap = 1 then
          tree p l m target low tail (m - y) 1 0 y y 0 0
        else
          allTo (fun x => decide (x < low) ||
            tree p l m target low tail (m - y) x (cap - 2) x (y + x) 1 (p (m - x))) y) m
    else true) l
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem checkedSucc {f : ℕ → Bool} {m : ℕ} (x : f (m + 1) = true)
    (xs : allTo f m = true) : allTo f (m + 1) = true := by
  rw [allTo, x, xs]; rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profiles8_45 : allTo (profileCheck 6 p8) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profiles10_45 : allTo (profileCheck 8 p10) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profiles12_45 : allTo (profileCheck 10 p12) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel

end Erdos556.Levels
end

-- LevelsBridge
section
namespace Erdos556.Levels

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 => prefixSum f d + f (d+1)

def cost (p H : Nat → Nat) (m : Nat) := prefixSum (fun i => p (m-H i))

structure Profile (p H L : Nat → Nat) (l m E A b c t low : Nat) : Prop where
  sentinel : b = 1 ∨ l/2 < b
  ceiling : b ≤ l
  cap : c = min (l/2) (l+1-b)
  tail : t = b-c
  lower : low = if b = 1 then 0 else 1
  size : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  floorH : ∀ i, i < c → low ≤ H i
  ones : ∀ i, c ≤ i → i < c+t → H i = 1
  area : A = H 0 + prefixSum H (c-1) + t
  outside : E ≤ p m
  first : E ≤ L 0 + (p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1))
  twice : 2*E ≤ L 0 + 2*(p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1)) + (m-H 0)*H 1
  levels : ∀ i, 1 ≤ i → i < c+t → E ≤ L i + p (m-H i)
  budget : A + L 0 + prefixSum L (c+t-1) ≤ l*m

variable {p H L : Nat → Nat} {l m E A b c t low : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem sumMono (f : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    prefixSum f i ≤ prefixSum f j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    · rw [prefixSum]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem levelSum (a : Profile p H L l m E A b c t low) {d : Nat} (hd : d < c+t) :
    d*E ≤ prefixSum L d + cost p H m d := by
  induction d with
  | zero => simp
  | succ i ih =>
    have h := ih (by omega)
    have h' := a.levels (i+1) (by omega) hd
    rw [Nat.succ_mul, prefixSum, show cost p H m (i+1) = cost p H m i + p (m-H (i+1)) from rfl]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profilePrune (a : Profile p H L l m E A b c t low)
    {d bound T : Nat} (hd : d < c+t) (ha : A ≤ bound)
    (hc : cut (l*m) T bound d (cost p H m d)
      (p (m-H 0)+(m-H 0)*(m-(m-H 0)-H 1)) ((m-H 0)*H 1) = true) :
    E+A ≤ T := by
  have r := levelSum a hd
  have u := sumMono L (show d ≤ c+t-1 by omega)
  have v := a.budget
  have w := a.first
  have x := a.twice
  apply cutSound ha _ _ _ hc
  · omega
  · rw [Nat.succ_mul]; omega
  · rw [Nat.succ_mul, Nat.succ_mul]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem tailSound (a : Profile p H L l m E A b c t low)
    {d n T : Nat} (hd : d+1+n = c+t) (hstart : c ≤ d+1)
    (hc : tailCheck (l*m) T A (p (m-H 0)+(m-H 0)*(m-(m-H 0)-H 1))
       ((m-H 0)*H 1) (p (m-1)) n d (cost p H m d) = true) : E+A ≤ T := by
  induction n generalizing d with
  | zero => exact profilePrune a (d := d) (by omega) (Nat.le_refl A) (by simpa [tailCheck] using hc)
  | succ n ih =>
    rw [tailCheck, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · exact profilePrune a (d := d) (by omega) (Nat.le_refl A) hc
    · have he : cost p H m (d+1) = cost p H m d + p (m-1) := by
        change cost p H m d + p (m-H (d+1)) = _
        rw [a.ones _ hstart (by omega)]
      apply ih (d := d+1) (by omega) (by omega)
      rw [he]; exact hc
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem areaBound (a : Profile p H L l m E A b c t low)
    {d n : Nat} (hd : d+n+1 = c) :
    A ≤ H 0 + prefixSum H d + n * H d + t := by
  induction n generalizing d with
  | zero =>
    have hu : c-1 = d := by omega
    simp only [a.area, hu, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | succ n ih =>
    have h := ih (d := d+1) (by omega)
    rw [prefixSum] at h
    have r := a.mono d
    have u := Nat.mul_le_mul_left n r
    rw [Nat.succ_mul]
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem treeSound (a : Profile p H L l m E A b c t low)
    {d n T : Nat} (hd : d+n+1 = c)
    (hc : tree p l m T low t (m-H 0) (H 1) n (H d) (H 0 + prefixSum H d)
      d (cost p H m d) = true) : E+A ≤ T := by
  have hA := areaBound a hd
  have hE := a.outside
  induction n generalizing d with
  | zero =>
    have he : c-1 = d := by omega
    have he' := a.area
    rw [he] at he'
    rw [tree, Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · rw [decide_eq_true_eq] at hc; omega
    · rw [← he'] at hc
      exact tailSound a (d := d) (n := t) (by omega) (by omega) hc
  | succ n ih =>
    simp only [tree, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with (hc | hc) | hc
    · omega
    · exact profilePrune a (d := d) (by omega) hA hc
    · have u := extract hc (a.mono d)
      rw [Bool.or_eq_true, decide_eq_true_eq] at u
      rcases u with u | u
      · have := a.floorH (d+1) (by omega); omega
      · have hd' : (d+1)+n+1 = c := by omega
        apply ih hd' _ (areaBound a hd')
        rw [prefixSum, ← Nat.add_assoc]
        exact u
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem profileBound (a : Profile p H L l m E A b c t low) (hl : 6 ≤ l) (hm : 2 ≤ m)
    (hc : profileCheck l p (l+m) = true) :
    E+A ≤ p (l+m) - (pairs l - (l-4)) := by
  simp only [profileCheck, if_neg (show ¬ l+m < l+2 by omega),
    Nat.add_sub_cancel_left] at hc
  have u := extract hc a.ceiling
  simp only [if_pos a.sentinel, ← a.lower, ← a.cap, ← a.tail] at u
  have v := extract u a.size
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at v
  have hb := a.ceiling
  have hcap := a.cap
  have htail := a.tail
  have hsent := a.sentinel
  have hcpos : 1 ≤ c := by omega
  rcases v with (v | v) | v
  · have := a.floorH 0 hcpos; omega
  · have r := areaBound a (d := 0) (n := c-1) (by omega)
    have e : c * H 0 = (c-1)*H 0 + H 0 := by
      simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel hcpos] using Nat.succ_mul (c-1) (H 0)
    rw [prefixSum] at r
    have := a.outside
    omega
  · split at v
    next he =>
      have h1 := a.ones 1 (by omega) (by omega)
      rw [← h1] at v
      exact treeSound a (d := 0) (n := 0) (by omega) v
    next he =>
      have w := extract v (a.mono 0)
      rw [Bool.or_eq_true, decide_eq_true_eq] at w
      rcases w with w | w
      · have := a.floorH (0+1) (by omega); omega
      · apply treeSound a (d := 1) (n := c-2) (by omega)
        simpa [prefixSum, cost] using w
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem stepBound {q : Nat → Nat} {G : Nat} (hl : 6 ≤ l) (hm : 2 ≤ m)
    (hn : nearCheck l p q (l+m) = true) (hc : profileCheck l p (l+m) = true)
    (branches : G ≤ q (l+m) ∨
      G ≤ pairs l + p (m-1) + l + m - 1 ∨
      (∃ u ≤ m, G ≤ pairs l + p u + 2*m - u) ∨
      (∃ H L E A b c t low, Profile p H L l m E A b c t low ∧
         G ≤ pairs l - (l-4) + (E+A))) : G ≤ p (l+m) := by
  simp only [nearCheck, if_neg (show ¬ l+m < l+2 by omega),
    Nat.add_sub_cancel_left, Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨hq, hu⟩, hall⟩ := hn
  rcases branches with h | h | ⟨u, hum, h⟩ | ⟨H', L', E', A', b', c', t', low', r, h⟩
  · omega
  · omega
  · have e := extract hall hum
    rw [decide_eq_true_eq] at e; omega
  · have e := profileBound r hl hm hc
    omega

def Cases (l m : Nat) (p q : Nat → Nat) (G : Nat) : Prop :=
  G ≤ q (l+m) ∨
      G ≤ pairs l + p (m-1) + l + m - 1 ∨
      (∃ u ≤ m, G ≤ pairs l + p u + 2*m - u) ∨
      (∃ H L E A b c t low, Profile p H L l m E A b c t low ∧
         G ≤ pairs l - (l-4) + (E+A))

def Reduction (l : Nat) (p q : Nat → Nat) (F : Nat → Nat → Prop) : Prop :=
  (∀ M G, F M G → G ≤ pairs M) ∧
  (∀ m G, 2 ≤ m → l+m ≤ 45 → F (l+m) G →
     (∀ u e, u ≤ m → F u e → e ≤ p u) → Cases l m p q G)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem familyBound {F : Nat → Nat → Prop} {q : Nat → Nat}
    (hl : 6 ≤ l) (hn : allTo (nearCheck l p q) 45 = true)
    (hc : allTo (profileCheck l p) 45 = true) (hr : Reduction l p q F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p M := by
  induction M using Nat.strongRecOn generalizing G with
  | ind M ih =>
    by_cases hs : M < l+2
    · have h := extract hn hm
      simp only [nearCheck, if_pos hs, decide_eq_true_eq] at h
      exact Nat.le_trans (hr.1 M G hg) h
    · let x := M-l
      have he : M = l+x := by omega
      have hmx : l+x ≤ 45 := by omega
      have hx : 2 ≤ x := by omega
      rw [he] at hg ⊢
      apply stepBound hl hx (extract hn hmx) (extract hc hmx)
      exact hr.2 x G hx hmx hg fun u e hu hu' => ih u (by omega) e (by omega) hu'
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem family8 {F : Nat → Nat → Prop} (hr : Reduction 6 p8 p6 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p8 M :=
  familyBound (by decide) near8 profiles8_45 hr M G hm hg
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem family10 {F : Nat → Nat → Prop} (hr : Reduction 8 p10 p8 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p10 M :=
  familyBound (by decide) near10 profiles10_45 hr M G hm hg
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem family12 {F : Nat → Nat → Prop} (hr : Reduction 10 p12 p10 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p12 M :=
  familyBound (by decide) near12 profiles12_45 hr M G hm hg

end Erdos556.Levels
end

-- LevelsGraph
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def edges (U : Finset V) := (∑ x ∈ U, d G U x) / 2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem hand (U : Finset V) : ∑ x ∈ U, d G U x = 2 * edges G U := by
  unfold edges
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    have e := degrees_cut G (insert a U) {a} (by simp)
    have s : insert a U \ {a} = U := by ext x; simp; grind
    have z : d G {a} a = 0 := by simp [d,N]
    rw [s, sum_singleton, z] at e
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bound_edges (U : Finset V) : edges G U ≤ pairs #U := by
  have h : (∑ x ∈ U, d G U x) ≤ ∑ _ ∈ U, (#U - 1) := by
    refine sum_le_sum fun x hx => ?_
    rw [← card_erase_of_mem hx]
    apply card_le_card
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨hxy.ne.symm,hy⟩
  rw [hand,sum_const] at h; change 2 * edges G U ≤ #U * (#U - 1) at h
  unfold pairs
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem split_edges {U Q : Finset V} (hq : Q ⊆ U) :
    edges G U = edges G (U \ Q) + edges G Q + ∑ x ∈ Q, d G (U \ Q) x := by
  have he := degrees_cut G U Q hq
  rw [hand, hand, hand] at he
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem split_d {U Q : Finset V} (hq : Q ⊆ U) (x : V) :
    d G U x = d G Q x + d G (U \ Q) x := by
  have h : N G U x = N G Q x ∪ N G (U \ Q) x := by
    simp only [N,← filter_union,union_sdiff_of_subset hq]
  unfold d
  rw [h]; apply card_union_of_disjoint; exact disjoint_sdiff.mono (filter_subset ..) (filter_subset ..)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem cross_bound (A B : Finset V) :
    (∑ x ∈ A, d G B x) ≤ #B * #A := by
  have h : (∑ x ∈ A, d G B x) ≤ ∑ _ ∈ A, #B :=
    sum_le_sum fun _ _ => card_le_card (filter_subset ..)
  simpa [Nat.mul_comm] using h

def level (U : Finset V) (a : V → Nat) (i : Nat) := U.filter fun x => i < a x

def retained (G : SimpleGraph V) (a : V → Nat) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ 2 ≤ a x + a y
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Nat.add_comm]; exact h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

instance (a : V → Nat) : DecidableRel (retained G a).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ 2 ≤ a x + a y))

def charge (U : Finset V) (a : V → Nat) (i : Nat) :=
  ∑ x ∈ level U a i, d (retained G a) U x

variable {U : Finset V} {a : V → Nat} {p : Nat → Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem levelSub {i j : Nat} (h : i ≤ j) : level U a j ⊆ level U a i :=
  filter_subset_filter _ (Subset.refl _) |>.trans (by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_le_of_lt h (mem_filter.mp hx).2⟩)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem high_charge (ih : ∀ T ⊆ U, edges G T ≤ p #T) (i : Nat) (hi : 1 ≤ i) :
    edges G U ≤ charge G U a i + p (#U - #(level U a i)) := by
  let Q := level U a i
  have hq : Q ⊆ U := filter_subset ..
  have h := ih _ (sdiff_subset (s:=U) (t:=Q))
  rw [card_sdiff_of_subset hq] at h
  have e : charge G U a i = ∑ x ∈ Q, (d G Q x + d G (U \ Q) x) := by
    refine sum_congr rfl fun x hx => ?_
    rw [← split_d G hq x]
    have hx' : i < a x := (mem_filter.mp hx).2
    unfold d
    congr 1
    ext y
    simp only [N,mem_filter]; change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2, by omega⟩⟩
  rw [sum_add_distrib,hand] at e
  rw [split_edges G hq,e]
  change _ ≤ _ + p (#U - #Q)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem low_charge (ih : ∀ T ⊆ U, edges G T ≤ p #T) (a : V → Nat) :
    let z := #U - #(level U a 0)
    let h := #(level U a 1)
    let B := p z + z * (#U-z-h)
    edges G U ≤ charge G U a 0 + B ∧
    2 * edges G U ≤ charge G U a 0 + 2*B + z*h := by
  let P := level U a 0
  let R := level U a 1
  let Z := U \ P
  let S := P \ R
  have hp : P ⊆ U := filter_subset ..
  have hr : R ⊆ P := levelSub (by decide)
  have hs : #S = #P - #R := card_sdiff_of_subset hr
  have hz : #Z = #U - #P := card_sdiff_of_subset hp
  have hu : #U - (#U - #P) = #P := by have := card_le_card hp; omega
  have h := ih Z sdiff_subset
  have eq : edges G U = edges G Z + edges G P +
      ((∑ x ∈ R, d G Z x) + ∑ x ∈ S, d G Z x) := by
    rw [split_edges G hp,← sum_union disjoint_sdiff,union_sdiff_of_subset hr]
  have sum0 : charge G U a 0 =
      (∑ x ∈ P, (d G P x + if x ∈ R then d G Z x else 0)) := by
    refine sum_congr rfl fun x hx => ?_
    have hx' : 0 < a x := (mem_filter.mp hx).2
    by_cases hxR : x ∈ R
    · have hx'' : 1 < a x := (mem_filter.mp hxR).2
      rw [if_pos hxR]
      unfold Z
      rw [← split_d G hp x]
      unfold d
      congr 1
      ext y
      simp only [N,mem_filter]
      change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by omega⟩⟩
    · have hx'' : ¬ 1 < a x := fun h' => hxR (mem_filter.mpr ⟨hp hx,h'⟩)
      rw [if_neg hxR,Nat.add_zero]
      unfold d
      congr 1
      ext y
      simp only [N,mem_filter,P,level]
      change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
      grind
  have eqR : P.filter (· ∈ R) = R := by ext x; simp; exact fun h => hr h
  rw [sum_add_distrib,hand,← sum_filter,eqR] at sum0
  have cs := cross_bound G S Z
  have cr := cross_bound G R Z
  rw [hs] at cs
  change edges G U ≤ charge G U a 0 + (p (#U-#P) + (#U-#P)*(#U-(#U-#P)-#R)) ∧
    2 * edges G U ≤ charge G U a 0 + 2*(p (#U-#P) + (#U-#P)*(#U-(#U-#P)-#R)) + (#U-#P)*#R
  rw [hu,←hz]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem prefix_eq (f : Nat → Nat) (n : Nat) (hn : 1 ≤ n) :
    ∑ i ∈ range n, f i = f 0 + prefixSum f (n-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.succ_sub_one,Nat.succ_sub_one,prefixSum,add_assoc]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem level_measure (w : V → Nat) {n : Nat} (hn : 1 ≤ n)
    (ha : ∀ x ∈ U, a x ≤ n) :
    (∑ x ∈ U, a x * w x) =
      (∑ x ∈ level U a 0, w x) +
        prefixSum (fun i => ∑ x ∈ level U a i, w x) (n-1) := by
  rw [← prefix_eq (fun i => ∑ x ∈ level U a i, w x) n hn]
  simp only [level,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter]
  have e : (range n).filter (fun i => i < a x) = range (a x) := by
    ext i
    simp only [mem_filter,mem_range]
    have := ha x hx
    omega
  rw [e,sum_const,card_range]
  rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem level_area {n : Nat} (hn : 1 ≤ n) (ha : ∀ x ∈ U, a x ≤ n) :
    (∑ x ∈ U, a x) =
      #(level U a 0) + prefixSum (fun i => #(level U a i)) (n-1) := by
  simpa using (level_measure (fun _ => 1) hn ha)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem tail_area {c t : Nat} (hc : 1 ≤ c)
    (ones : ∀ i, c ≤ i → i < c+t → #(level U a i) = 1) :
    prefixSum (fun i => #(level U a i)) (c+t-1) =
      prefixSum (fun i => #(level U a i)) (c-1) + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show c+t.succ-1 = (c+t-1)+1 by omega,prefixSum,ih (by
        intro i h hi; exact ones i h (by omega)),ones _ (by omega) (by omega)]
    omega

def Budget (U : Finset V) (a : V → Nat) (l : Nat) : Prop :=
  (∑ x ∈ U, a x * (d (retained G a) U x + 1)) ≤ l * #U
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem realize {l : Nat} (hl : 6 ≤ l) (heven : l % 2 = 0)
    (cap : ∀ x ∈ U, a x ≤ l)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ l+1)
    (budget : Budget G U a l) (ih : ∀ T ⊆ U, edges G T ≤ p #T) :
    ∃ b c t low, Profile p (fun i => #(level U a i)) (charge G U a)
      l #U (edges G U) (∑ x ∈ U, a x) b c t low := by
  obtain ⟨b,hs,hb,hbig,hrest⟩ : ∃ b : Nat, (b = 1 ∨ l/2 < b) ∧ b ≤ l ∧
      (b ≠ 1 → ∃ x ∈ U, a x = b ∧ ∀ y ∈ U, y ≠ x → a y ≤ min (l/2) (l+1-b)) ∧
      (b = 1 → ∀ x ∈ U, a x ≤ l/2) := by
    by_cases ex : ∃ x ∈ U, l/2 < a x
    · obtain ⟨x,hx,h⟩ := ex
      refine ⟨a x,Or.inr h,cap _ hx,fun _ => ⟨x,hx,rfl,?_⟩,by omega⟩
      intro y hy ne
      have := pair y hy x hx ne
      apply le_min <;> omega
    · exact ⟨1,Or.inl rfl,by omega,by simp,fun _ x hx =>
        le_of_not_gt fun h => ex ⟨x,hx,h⟩⟩
  let c := min (l/2) (l+1-b)
  let t := b-c
  have hc : 1 ≤ c := by unfold c; omega
  have hn : 1 ≤ c+t := by omega
  have all : ∀ x ∈ U, a x ≤ c+t := by
    intro x hx
    by_cases he : b = 1
    · have := hrest he x hx; unfold c; omega
    · obtain ⟨y,_,hy,hh⟩ := hbig he
      by_cases heq : x = y
      · subst x; unfold t; omega
      · exact le_trans (hh x hx heq) (Nat.le_add_right ..)
  have tail : ∀ i, c ≤ i → i < c+t → #(level U a i) = 1 := by
    intro i hi hi'
    have he : b ≠ 1 := by unfold t at hi'; omega
    obtain ⟨x,hx,hxa,hother⟩ := hbig he
    have eq : level U a i = {x} := by
      ext y
      simp only [level,mem_filter,mem_singleton]
      constructor
      · intro h
        by_contra ne
        exact not_lt_of_ge (le_trans (hother y h.1 ne) hi) h.2
      · rintro rfl
        exact ⟨hx,by unfold t at hi';omega⟩
    rw [eq,card_singleton]
  have hlow := low_charge G ih a
  refine ⟨b,c,t,if b = 1 then 0 else 1,hs,hb,rfl,rfl,rfl,card_le_card (filter_subset ..),
    fun i => card_le_card (levelSub (Nat.le_succ i)),?_,tail,?_,ih U (Subset.refl _),
    hlow.1,hlow.2,fun i hi _ => high_charge G ih i hi,?_⟩
  · intro i hi
    split
    · omega
    next he =>
      obtain ⟨x,hx,hxa,_⟩ := hbig he
      have ib : i < b := lt_trans (lt_of_lt_of_le hi (min_le_left _ _)) (hs.resolve_left he)
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hxa.symm ▸ ib⟩⟩
  · rw [level_area hn all,tail_area hc tail,add_assoc]
  · unfold Budget at budget
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at budget
    rw [level_measure (d (retained G a) U) hn all] at budget
    unfold charge
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem meanSq (f : V → Nat) (S : Finset V) :
    (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ≤ #S * (∑ x ∈ S, f x * f x) := by
  have am (x y : Nat) : x*y+x*y ≤ x*x+y*y := by
    have z := mul_self_nonneg ((x : Int) - y)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (y : Int) x] at z
    simp only [← Int.natCast_mul] at z
    omega
  have h : (∑ x ∈ S, ∑ y ∈ S, (f x * f y + f x * f y)) ≤
      ∑ x ∈ S, ∑ y ∈ S, (f x * f x + f y * f y) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => am _ _
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at h
  simp only [← mul_sum,← sum_mul] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_local (hf : NoSix G U) (x : V) (hx : x ∈ U) :
    ∑ y ∈ N G U x, d G U y ≤ 2 * d G U x + 2*(#U-1) := by
  let A := N G U x
  let B := U \ insert x A
  obtain ⟨T,ht⟩ := p5_bound G A (five_free hx hf)
  have r : Around G U A B T x := ⟨hx,rfl,rfl,ht,hf⟩
  obtain ⟨_,nv,dj,un⟩ := r.part
  have sz := congrArg Finset.card un
  rw [card_union_of_disjoint dj,card_insert_of_notMem nv] at sz
  have hsub : #(H G A B) ≤ #B := card_le_card (filter_subset ..)
  have hex : #T + excess G A B ≤ #A := by
    have tsub := card_le_card ht.1
    by_cases e : #(H G A B) = 0
    · simp [excess,card_eq_zero.mp e,tsub]
    by_cases e' : #(H G A B) = 1
    · have := r.oneCap e'; omega
    by_cases ex : 0 < excess G A B
    · have := r.manyCap (by omega) ex; omega
    omega
  have cost := r.cost
  change (∑ y ∈ A, d G U y) ≤ 2 * #A + 2*(#U-1)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_quadratic (hf : NoSix G U) :
    4*edges G U*edges G U ≤ 4*#U*edges G U + 2*(#U-1)*#U*#U := by
  have h := sum_le_sum (six_local G hf)
  rw [sum_cross_weighted,sum_add_distrib,← mul_sum,hand,sum_const] at h
  have cs := meanSq (d G U) U
  rw [hand] at cs
  have e := le_trans cs (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_add, Nat.mul_mul_mul_comm] at e
  rw [show 2*2 = (4:Nat) by decide,smul_eq_mul,← Nat.mul_assoc 2 2,show 2*2 = (4:Nat) by decide] at e
  simp only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] at e ⊢
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_bound (hf : NoSix G U) (hm : #U ≤ 45) : edges G U ≤ p6 #U := by
  apply baseBound _ _ hm (bound_edges G U)
  have e := six_quadratic G hf
  simp only [Nat.mul_assoc] at e ⊢
  omega

end Erdos556.Levels
end

-- NearComplete
section
namespace Erdos556.Levels
open Finset SimpleGraph Six

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U : Finset V} {a : V → Nat} {p : Nat → Nat} {l : Nat}

structure Shape (G : SimpleGraph V) (U : Finset V) (a : V → Nat) : Prop where
  two : ∀ x ∈ level U a 1, ∀ y ∈ level U a 1, x ≠ y → a x = 2
  zero : ∀ x ∈ level U a 1, ∀ y ∈ U, G.Adj x y → a y = 0
  sep : ∀ x ∈ level U a 1, ∀ y ∈ level U a 1, x ≠ y →
    ∀ z ∈ U, G.Adj x z → G.Adj y z → False
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem one_heavy (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    (cho : Shape G U a) (cap : ∀ x ∈ U, a x ≤ l) (cnt : #(level U a 1) = 1) :
    edges G U + (∑ x ∈ U, a x) + 1 ≤ p (#U-1) + l + #U := by
  obtain ⟨x,hx⟩ := card_eq_one.mp cnt
  have hx' : x ∈ level U a 1 := by simp [hx]
  have xu : x ∈ U := (mem_filter.mp hx').1
  have B : ({x} : Finset V) ⊆ U := singleton_subset_iff.mpr xu
  have E := split_edges G B
  have E0 : edges G {x} = 0 := Nat.eq_zero_of_le_zero (by simpa [pairs] using bound_edges G {x})
  rw [E0,sum_singleton] at E
  have R := ih (U \ {x}) sdiff_subset
  rw [card_sdiff_of_subset B,card_singleton] at R
  have cost : ∑ y ∈ U \ {x}, (a y + if G.Adj x y then 1 else 0) ≤
      ∑ _ ∈ U \ {x}, 1 := by
    refine sum_le_sum fun y hy => ?_
    have yu := (mem_sdiff.mp hy).1
    split
    next e => rw [cho.zero x hx' y yu e]
    next _ =>
      have hle : ¬ 1 < a y := fun h =>
        (mem_sdiff.mp hy).2 (hx ▸ (mem_filter.mpr ⟨yu,h⟩ : y ∈ level U a 1))
      omega
  rw [sum_add_distrib,← sum_filter] at cost
  simp only [sum_const,smul_eq_mul,mul_one, card_sdiff_of_subset B,card_singleton] at cost
  have eq := sum_sdiff B (f:=a)
  rw [sum_singleton] at eq
  have := cap _ xu
  have : 0 < #U := card_pos.mpr ⟨_,xu⟩
  change (∑ y ∈ U \ {x}, a y) + d G (U \ {x}) x ≤ #U - 1 at cost
  omega

def isolated (U : Finset V) (a : V → Nat) :=
  (level U a 1).filter fun x => d G U x = 0
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem isolate_delete (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    {I : Finset V} (hi : I ⊆ U) (hz : ∀ x ∈ I, d G U x = 0) :
    edges G U ≤ p (#U-#I) := by
  have e : (∑ x ∈ I, d G U x) = 0 := sum_eq_zero hz
  have split : (∑ x ∈ I, d G U x) =
      ∑ x ∈ I, (d G I x + d G (U \ I) x) :=
    sum_congr rfl fun x _ => split_d G hi x
  rw [sum_add_distrib,hand] at split
  have h := ih _ (sdiff_subset (s:=U) (t:=I))
  rw [card_sdiff_of_subset hi] at h
  rw [split_edges G hi]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem distinct_zeros (cho : Shape G U a) :
    #(level U a 1) ≤ #(U \ level U a 0) + #(isolated G U a) := by
  let D := level U a 1
  let I := isolated G U a
  have hI : I ⊆ D := filter_subset ..
  have sub : (D \ I).biUnion (N G U) ⊆ U \ level U a 0 := by
    intro z hz
    obtain ⟨x,hx,hzx⟩ := mem_biUnion.mp hz
    obtain ⟨zu,xz⟩ := mem_filter.mp hzx
    have h := cho.zero x (mem_sdiff.mp hx).1 z zu xz
    exact mem_sdiff.mpr ⟨zu,by simp [level,h]⟩
  have disj : (↑(D \ I) : Set V).PairwiseDisjoint (N G U) := by
    intro x hx y hy hxy
    refine disjoint_left.mpr fun z hz hz' =>
      cho.sep x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hxy z
        (mem_filter.mp hz).1 (mem_filter.mp hz).2 (mem_filter.mp hz').2
  have b := card_le_card sub
  rw [card_biUnion disj] at b
  have c : (∑ _ ∈ D \ I, 1) ≤ ∑ x ∈ D \ I, #(N G U x) := by
    refine sum_le_sum fun x hx => ?_
    have e : d G U x ≠ 0 := fun e =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,e⟩)
    exact Nat.one_le_iff_ne_zero.mpr e
  simp only [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset hI] at c
  change #D ≤ _ + #I
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem near_delete (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    (cho : Shape G U a) (cap : ∀ x ∈ U, a x ≤ l) :
    edges G U + (∑ x ∈ U, a x) + 1 ≤ p (#U-1) + l + #U ∨
    ∃ u ≤ #U, edges G U + (∑ x ∈ U, a x) + u ≤ p u + 2*#U := by
  by_cases cnt : #(level U a 1) = 1
  · exact Or.inl (one_heavy G ih cho cap cnt)
  have card : ∀ x ∈ U, a x ≤ 2 := by
    intro x hx
    by_contra h
    have h1 : x ∈ level U a 1 := mem_filter.mpr ⟨hx,by omega⟩
    have pos := card_pos.mpr ⟨x,h1⟩
    obtain ⟨y,hy,hne⟩ := exists_mem_ne (s := level U a 1) (by omega) x
    exact h (cho.two x h1 y hy hne.symm).le
  have A := level_area (by decide : 1 ≤ 2) card
  simp only [Nat.reduceSub,prefixSum,Nat.zero_add] at A
  have zeros := distinct_zeros G cho
  have h0 : level U a 0 ⊆ U := filter_subset ..
  rw [card_sdiff_of_subset h0] at zeros
  have := card_le_card h0
  have sub : isolated G U a ⊆ U :=
    Subset.trans (filter_subset ..) (filter_subset ..)
  have cardI := card_le_card sub
  have E := isolate_delete G ih sub (fun _ hx => (mem_filter.mp hx).2)
  exact Or.inr ⟨#U-#(isolated G U a),Nat.sub_le _ _,by omega⟩

end Erdos556.Levels
end

-- EvenFinite
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Occurs (S : Finset V) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f (next i))

def Family (n M E : Nat) : Prop :=
  ∃ S : Finset V, #S = M ∧ edges G S = E ∧ ¬ Occurs G S n

def Upper (n : Nat) (p : Nat → Nat) : Prop :=
  ∀ S : Finset V, #S ≤ 45 → ¬ Occurs G S n → edges G S ≤ p #S
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_upper : Upper G 6 p6 := by
  intro S hs h
  refine six_bound G ?_ hs
  intro a ha b hb c hc e he f hf g hg hn ab bc ce ef fg ga
  let L := [a,b,c,e,f,g]
  let q : Fin 6 → V := fun i => L.get ⟨i.val,by exact i.isLt⟩
  refine h ⟨q,?_,?_,?_⟩
  · intro x y eq
    exact Fin.ext (congrArg Fin.val (List.nodup_iff_injective_get.mp hn eq))
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact he
    · exact hf
    · exact hg
  · intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact ce
    · exact ef
    · exact fg
    · exact ga

def Geometry (l : Nat) : Prop :=
  ∀ S C : Finset V, #S ≤ 45 → C ⊆ S → #C = l → 2 ≤ #(S \ C) →
    Occurs G C l → ¬ Occurs G S (l+2) →
    let a := d G C
    let U := S \ C
    (pairs l - (l-4) < edges G C → Shape G U a) ∧
      (edges G C ≤ pairs l - (l-4) →
        (∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ l+1) ∧ Budget G U a l)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem reduce_graph {l : Nat} {p q : Nat → Nat} (hl : 6 ≤ l)
    (even : l % 2 = 0) (prev : Upper G l q) (geo : Geometry G l) :
    Reduction l p q (Family G (l+2)) := by
  constructor
  · rintro _ _ ⟨S,rfl,rfl,_⟩
    exact bound_edges G S
  intro m E hm hm' hF ih
  obtain ⟨S,hS,rfl,hfree⟩ := hF
  have size := le_trans hS.le hm'
  by_cases hL : Occurs G S l
  · obtain ⟨f,inj,mem,adj⟩ := hL
    let C := univ.image f
    have sub : C ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem i
    have hC : #C = l := by simp [C,card_image_of_injective _ inj]
    have cycle : Occurs G C l := ⟨f,inj,fun i => mem_image_of_mem _ (mem_univ i),adj⟩
    let U := S \ C
    have hu : #U = m := by rw [show U = S \ C from rfl,card_sdiff_of_subset sub,hC,hS];omega
    have hu' : 2 ≤ #U := by omega
    have hgeo := geo S C size sub hC hu' cycle hfree
    let a := d G C
    have hc : ∀ x ∈ U, a x ≤ l := fun x _ =>
      (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans hC.le
    have hih : ∀ T ⊆ U, edges G T ≤ p #T := by
      intro T ht
      refine ih _ _ (le_trans (card_le_card ht) hu.le) ⟨T,rfl,rfl,?_⟩
      rintro ⟨v,vi,vm,va⟩
      exact hfree ⟨v,vi,fun i => (mem_sdiff.mp (ht (vm i))).1,va⟩
    have eq : edges G S = edges G U + edges G C + ∑ x ∈ U, a x := by
      have e := split_edges G sub
      have r : (∑ x ∈ C, d G U x) = ∑ x ∈ U, a x := by
        simpa only [a,d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
      rw [e,r]
    have ec := bound_edges G C
    rw [hC] at ec
    by_cases lo : edges G C ≤ pairs l - (l-4)
    · obtain ⟨pair,budget⟩ := hgeo.2 lo
      obtain ⟨b,c,t,low,profile⟩ := realize G hl even hc pair budget hih
      rw [hu] at profile
      exact Or.inr (Or.inr (Or.inr ⟨_,_,_,_,b,c,t,low,profile,by omega⟩))
    · unfold a at eq
      rcases near_delete G hih (hgeo.1 (by omega)) hc with h | ⟨u,um,h⟩
      · rw [hu] at h
        exact Or.inr (Or.inl (by omega))
      · rw [hu] at h um
        exact Or.inr (Or.inr (Or.inl ⟨u,um,by omega⟩))
  · exact Or.inl (by rw [← hS]; exact prev S size hL)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem upper8 (g6 : Geometry G 6) : Upper G 8 p8 := by
  intro S hs h
  exact family8 (reduce_graph G (by decide) (by decide) (six_upper G) g6)
    _ _ hs ⟨S,rfl,rfl,h⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem upper10 (g6 : Geometry G 6) (g8 : Geometry G 8) : Upper G 10 p10 := by
  intro S hs h
  exact family10 (reduce_graph G (by decide) (by decide) (upper8 G g6) g8)
    _ _ hs ⟨S,rfl,rfl,h⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem upper12 (g6 : Geometry G 6) (g8 : Geometry G 8) (g10 : Geometry G 10) :
    Upper G 12 p12 := by
  intro S hs h
  exact family12 (reduce_graph G (by decide) (by decide) (upper10 G g6 g8) g10)
    _ _ hs ⟨S,rfl,rfl,h⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ramsey_of_upper {n m : Nat} {p : Nat → Nat}
    (hm : m ≤ 45) (hp : 3*p m < m.choose 2)
    (upper : ∀ (c : Coloring m) (k : Color), Upper (c.colourGraph k) n p) : RamseyCycle n m := by
  intro c
  obtain ⟨k,hk⟩ := exists_colour_above c hp
  let g := c.colourGraph k
  by_contra no
  have f : ¬Occurs g univ n := by
    rintro ⟨v,inj,_,adj⟩
    exact no ⟨v,k,fun _ _ e => inj e,fun i => (adj i).2⟩
  have card : #(univ : Finset (Vertex m)) = m := by simp
  have h := upper c k univ (le_trans card.le hm) f
  have eq (v : Vertex m) : d g univ v = g.degree v := by
    simp [d,N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have hs := hand g univ
  simp only [eq,SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  change edges g univ ≤ _ at h
  change p m < g.edgeFinset.card at hk
  rw [card] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ten_of_geometry
    (geo : ∀ (c : Coloring 37) (k : Color), Geometry (c.colourGraph k) 6 ∧
       Geometry (c.colourGraph k) 8) : RamseyCycle 10 37 :=
  ramsey_of_upper (p:=p10) (by decide) (by decide) fun c k =>
    upper10 _ (geo c k).1 (geo c k).2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem twelve_of_geometry
    (geo : ∀ (c : Coloring 45) (k : Color), Geometry (c.colourGraph k) 6 ∧
       Geometry (c.colourGraph k) 8 ∧ Geometry (c.colourGraph k) 10) : RamseyCycle 12 45 :=
  ramsey_of_upper (p:=p12) (by decide) (by decide) fun c k =>
    upper12 _ (geo c k).1 (geo c k).2.1 (geo c k).2.2

end Erdos556.Levels
end

-- LevelsPair
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {S C : Finset V} {l : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem occurs_nat {w : Nat → V} (hin : ∀ i, i < l → w i ∈ S)
    (hinj : ∀ i j, i < l → j < l → w i = w j → i = j)
    (step : ∀ i, i+1 < l → G.Adj (w i) (w (i+1))) (close : G.Adj (w (l-1)) (w 0)) :
    Occurs G S l := by
  refine ⟨fun i => w i,fun i j e => Fin.ext (hinj i j i.isLt j.isLt e),
    fun i => hin i i.isLt,?_⟩
  intro i
  change G.Adj (w i.val) (w (next i).val)
  have h := i.isLt
  by_cases e : i.val+1 < l
  · rw [next_val_of_lt e]; exact step i e
  · rw [next_val_of_last (by omega),show i.val = l-1 by omega]
    exact close
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem splice {x y : V} {v : Nat → V} {i j : Nat}
    (sub : C ⊆ S) (xc : x ∈ S \ C) (yc : y ∈ S \ C) (xy : x ≠ y)
    (inside : ∀ t, t < l → v t ∈ C)
    (inj : ∀ r s, r < l → s < l → v r = v s → r = s)
    (step : ∀ t, t < l → G.Adj (v t) (v (t+1))) (per : v l = v 0)
    (ij : i < j) (jl : j < l)
    (xi : G.Adj x (v i)) (xj : G.Adj x (v j))
    (yi : G.Adj y (v (i+1))) (yj : G.Adj y (v (j+1))) :
    Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp xc
  obtain ⟨ys,yn⟩ := mem_sdiff.mp yc
  let k := fun t : Nat => if t ≤ i then t else if t ≤ j+1 then i+j+2-t else t-2
  let w := fun t => if t = i+1 then x else if t = j+2 then y else v (k t)
  have lt (t : Nat) (ht : t < l+2) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : k t < l := by
    unfold k; split_ifs <;> omega
  have ev (t : Nat) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : w t = v (k t) := by
    simp [w,t1,t2]
  have ex (t : Nat) (ht : t < l+2) (t1 : t ≠ i+1) (t2 : t ≠ j+2) : w t ∈ C := by
    rw [ev t t1 t2]
    exact inside _ (lt t ht t1 t2)
  have wx : w (i+1) = x := by simp [w]
  have wy : w (j+2) = y := by simp [w,show j+2 ≠ i+1 by omega]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t ht
    by_cases e : t = i+1
    · rw [e,wx]; exact xs
    by_cases e' : t = j+2
    · rw [e',wy]; exact ys
    exact sub (ex t ht e e')
  · intro r s hr hs h
    have wx' (t : Nat) (ht : t < l+2) (e : w t = x) : t = i+1 := by
      by_contra n
      by_cases n' : t = j+2
      · rw [n',wy] at e; exact xy e.symm
      exact xn (e ▸ ex t ht n n')
    have wy' (t : Nat) (ht : t < l+2) (e : w t = y) : t = j+2 := by
      by_contra n
      by_cases n' : t = i+1
      · rw [n',wx] at e; exact xy e
      exact yn (e ▸ ex t ht n' n)
    by_cases a : r = i+1
    · rw [a,wx] at h; exact a.trans (wx' s hs h.symm).symm
    by_cases b : r = j+2
    · rw [b,wy] at h; exact b.trans (wy' s hs h.symm).symm
    have c : s ≠ i+1 := by intro e; rw [e,wx] at h; exact a (wx' r hr h)
    have d' : s ≠ j+2 := by intro e; rw [e,wy] at h; exact b (wy' r hr h)
    rw [ev _ a b,ev _ c d'] at h
    have hh := inj _ _ (lt r hr a b) (lt s hs c d') h
    unfold k at hh; split_ifs at hh <;> omega
  · intro t ht
    by_cases t0 : t = i
    · rw [t0,wx,ev _ (by omega) (by omega),show k i = i by simp [k]]
      exact xi.symm
    by_cases t1 : t = i+1
    · rw [t1,wx,ev _ (by omega) (by omega),show k (i+1+1) = j by unfold k; split_ifs <;> omega]
      exact xj
    by_cases t2 : t = j+1
    · rw [t2,wy,ev _ (by omega) (by omega),show k (j+1) = i+1 by unfold k; split_ifs <;> omega]
      exact yi.symm
    by_cases t3 : t = j+2
    · rw [t3,wy,ev _ (by omega) (by omega),show k (j+2+1) = j+1 by unfold k; split_ifs <;> omega]
      exact yj
    have h : k t < l := lt t (by omega) t1 t3
    have h' : k (t+1) < l := lt _ ht (by omega) (by omega)
    have adj : k t+1 = k (t+1) ∨ k (t+1)+1 = k t := by
      unfold k; split_ifs <;> omega
    rw [ev _ t1 t3,ev _ (by omega) (by omega)]
    rcases adj with e | e
    · rw [← e]; exact step _ h
    · rw [← e]; exact (step _ h').symm
  · rw [ev 0 (by omega) (by omega),show k 0 = 0 by simp [k]]
    by_cases eq : j+1 = l
    · rw [eq,per] at yj
      rw [show l+2-1 = j+2 by omega,wy]
      exact yj
    · rw [ev _ (by omega) (by omega),show k (l+2-1) = l-1 by unfold k; split_ifs <;> omega]
      have hh := step (l-1) (by omega)
      rw [show l-1+1=l by omega,per] at hh
      exact hh
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem occurs_iff_induce (hl : 2 ≤ l) :
    Occurs G C l ↔ cycleGraph l ⊑ G.induce (C : Set V) := by
  constructor
  · rintro ⟨f,inj,mem,adj⟩
    let v := fun i => (⟨f i,mem i⟩ : ↥(C : Set V))
    refine ⟨⟨⟨v,?_⟩,fun {_ _} e => inj (congrArg Subtype.val e)⟩⟩
    intro i j hij
    rcases (cycleGraph_adj_iff_next hl i j).mp hij with rfl|rfl
    · exact (adj j).symm
    · exact adj i
  · rintro ⟨f⟩
    refine ⟨fun i => (f i).val,fun _ _ e => f.injective (Subtype.ext e),
      fun i => (f i).property,fun i => ?_⟩
    exact f.toHom.map_adj ((cycleGraph_adj_iff_next hl i (next i)).mpr (Or.inr rfl))

variable [DecidableRel G.Adj]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pair_cap (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (x : V) (hx : x ∈ S \ C) (y : V) (hy : y ∈ S \ C) (xy : x ≠ y) :
    d G C x + d G C y ≤ l+1 := by
  obtain ⟨f,fi,fm,adj⟩ := cycle
  have ni : Function.Injective (@next l) := by
    intro i j eq
    have e := congrArg Fin.val eq
    have i' := i.isLt
    have j' := j.isLt
    apply Fin.ext
    by_cases a : i.val+1 < l
    · rw [next_val_of_lt a] at e
      by_cases b : j.val+1 < l
      · rw [next_val_of_lt b] at e; omega
      · rw [next_val_of_last (by omega)] at e; omega
    · rw [next_val_of_last (by omega)] at e
      by_cases b : j.val+1 < l
      · rw [next_val_of_lt b] at e; omega
      · omega
  have cnt (g : Fin l → V) (ginj : Function.Injective g) (gm : ∀ i, g i ∈ C) (v : V) :
      d G C v = #(univ.filter fun i => G.Adj v (g i)) := by
    have subg : univ.image g ⊆ C := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact gm i
    have eq : C = univ.image g := (eq_of_subset_of_card_le subg (by
      rw [card_image_of_injective _ ginj,card_univ,Fintype.card_fin,hC])).symm
    unfold d N
    rw [eq,filter_image,card_image_of_injective _ ginj]
  let A := univ.filter fun i => G.Adj x (f i)
  let B := univ.filter fun i => G.Adj y (f (next i))
  have pos : 0 < l := by omega
  let v := fun t : Nat => f ⟨t%l,Nat.mod_lt _ pos⟩
  have no (i : Fin l) (hi : i ∈ A ∩ B) (j : Fin l) (hj : j ∈ A ∩ B) (ij : i < j) :
      False := by
    have e (u : Fin l) : v u.val = f u := by simp [v,Nat.mod_eq_of_lt u.isLt]
    have act (u : Fin l) (h : u ∈ A ∩ B) :
        G.Adj x (v u.val) ∧ G.Adj y (v (u.val+1)) := by
      obtain ⟨hu,hv⟩ := mem_inter.mp h
      rw [e]
      exact ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩
    refine avoid (splice G (i:=i.val) (j:=j.val) (v:=v) sub hx hy xy
      (fun _ _ => fm _) ?_ ?_ (by simp [v]) ij j.isLt
      (act i hi).1 (act j hj).1 (act i hi).2 (act j hj).2)
    · intro r s hr hs he
      have he' := congrArg Fin.val (fi he)
      change r%l = s%l at he'
      simpa only [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] using he'
    · intro t ht
      rw [show v t = f ⟨t,ht⟩ from e ⟨t,ht⟩]
      exact adj ⟨t,ht⟩
  have one : #(A ∩ B) ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (no i hi j hj h)
    · exact h
    · exact False.elim (no j hj i hi h)
  have h := card_union_add_card_inter A B
  have b := card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at b
  rw [cnt f fi fm x,cnt (f ∘ next) (fi.comp ni) (fun _ => fm _) y]
  change #A + #B ≤ l + 1
  omega

end Erdos556.Levels
end

-- EvenCore
section
namespace Erdos556.EvenCore
open Finset SimpleGraph Six Levels
variable {V : Type} {l : ℕ} {S C : Finset V} (G : SimpleGraph V)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma ofAdd [NeZero l] (i j : ℕ) : Fin.ofNat l (i+j) = Fin.ofNat l i + Fin.ofNat l j := by
  apply Fin.ext
  change (i+j)%l = (i%l + j%l)%l
  exact Nat.add_mod _ _ _
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma ofSucc [NeZero l] (_hl : 2 ≤ l) (i : ℕ) : Fin.ofNat l (i+1) = Fin.ofNat l i + 1 :=
  ofAdd i 1
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma detour [DecidableEq V] [NeZero l] (hl : 2 ≤ l) (sub : C ⊆ S)
    {f : Fin l → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    {x : ℕ → V} {q : ℕ} (pos : 0 < q) (le : q ≤ l)
    (xm : ∀ i, i ≤ q → x i ∈ S \ C)
    (xi : ∀ i j, i ≤ q → j ≤ q → x i = x j → i = j)
    (xe : ∀ i, i < q → G.Adj (x i) (x (i+1)))
    {a : Fin l} (left : G.Adj (x 0) (f a)) (right : G.Adj (x q) (f (a + Fin.ofNat l q))) :
    Occurs G S (l+2) := by
  let w := fun i : ℕ => if i ≤ q then x i else f (a + Fin.ofNat l (i-1))
  have sep (i : ℕ) (hi : i ≤ q) (j : Fin l) : x i ≠ f j :=
    fun h => (mem_sdiff.mp (xm i hi)).2 (h.symm ▸ fm j)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi; unfold w; split
    · exact (mem_sdiff.mp (xm i (by omega))).1
    · exact sub (fm _)
  · intro i j hi hj eq
    unfold w at eq
    split at eq <;> split at eq
    · exact xi _ _ (by omega) (by omega) eq
    · exact False.elim (sep i (by omega) _ eq)
    · exact False.elim (sep j (by omega) _ eq.symm)
    · have e := congrArg Fin.val (add_left_cancel (fi eq))
      change (i-1)%l = (j-1)%l at e
      have md (s : ℕ) (hs : s ≤ l) : s % l = if s = l then 0 else s := by
        split
        · subst s; exact Nat.mod_self _
        · exact Nat.mod_eq_of_lt (by omega)
      rw [md _ (by omega), md _ (by omega)] at e
      split at e <;> split at e <;> omega
  · intro i hi
    by_cases a1 : i < q
    · simpa [w,show i ≤ q by omega,show i+1 ≤ q by omega] using xe i a1
    by_cases a2 : i = q
    · subst i; simpa [w] using right
    have e := fe (a + Fin.ofNat l (i-1))
    rw [next_eq_add_one hl, add_assoc, ← ofSucc hl, show i-1+1 = i by omega] at e
    simpa [w,show ¬i ≤ q by omega,show ¬i+1 ≤ q by omega] using e
  · simp [w,show ¬ l+1 ≤ q by omega, left.symm]

variable [DecidableEq V] [DecidableRel G.Adj]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
lemma row [NeZero l] (hC : #C = l) {f : Fin l → V}
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (x : V) (i : ℕ) :
    d G C x = ∑ a : Fin l, if G.Adj x (f (a + Fin.ofNat l i)) then 1 else 0 := by
  let g := fun a : Fin l => f (a + Fin.ofNat l i)
  have gi : Function.Injective g := fun _ _ e => add_right_cancel (fi e)
  classical
  have eq : univ.image g = C := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨a,_,rfl⟩ := mem_image.mp hy
      exact fm _
    · rw [card_image_of_injective _ gi, card_univ, Fintype.card_fin, hC]
  unfold d N
  rw [Finset.card_filter, ← eq, sum_image gi.injOn]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma window [NeZero l] (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {x : ℕ → V} {r : ℕ} (le : r ≤ l+1)
    (xm : ∀ i, i < r → x i ∈ S \ C)
    (xi : ∀ i j, i < r → j < r → x i = x j → i = j)
    (xe : ∀ i, i+1 < r → G.Adj (x i) (x (i+1))) :
    (∑ i ∈ range r, d G C (x i)) ≤ l := by
  obtain ⟨f,fi,fm,fe⟩ := cycle
  have collision (a : Fin l) (i j : ℕ) (ij : i < j) (hj : j < r)
      (u : G.Adj (x i) (f (a+Fin.ofNat l i))) (v : G.Adj (x j) (f (a+Fin.ofNat l j))) : False := by
    apply avoid
    apply detour G hl sub fi fm fe (x:=fun t => x (i+t)) (q:=j-i)
      (by omega) (by omega) _ _ _ (a:=a+Fin.ofNat l i)
    · simpa using u
    · rw [add_assoc, ← ofAdd, show i+(j-i) = j by omega]
      exact v
    · intro t ht; exact xm _ (by omega)
    · intro s t hs ht h; exact Nat.add_left_cancel (xi _ _ (by omega) (by omega) h)
    · intro t ht; exact xe _ (by omega)
  calc
    _ = ∑ i ∈ range r, ∑ a : Fin l, if G.Adj (x i) (f (a+Fin.ofNat l i)) then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => row G hC fi fm _ i
    _ ≤ ∑ _ : Fin l, 1 := by
      rw [sum_comm]
      refine sum_le_sum fun a _ => ?_
      rw [← Finset.card_filter]
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨i1,i2⟩ := mem_filter.mp hi
      obtain ⟨j1,j2⟩ := mem_filter.mp hj
      rcases lt_trichotomy i j with e | e | e
      · exact False.elim (collision a i j e (mem_range.mp j1) i2 j2)
      · exact e
      · exact False.elim (collision a j i e (mem_range.mp i1) j2 i2)
    _ = _ := by simp
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma zero_first (w : ℕ → ℕ) (cap : (∑ i ∈ range (l+1), w i) ≤ l)
    (pair : ∀ i, i < l → 2 ≤ w i + w (i+1)) : w 0 = 0 := by
  have e : (∑ _ ∈ range l, 2) ≤ ∑ i ∈ range l, (w i + w (i+1)) :=
    sum_le_sum fun i hi => pair i (mem_range.mp hi)
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib] at e
  have e1 := sum_range_succ w l
  have e2 := sum_range_succ' w l
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma sum_list {A : Type} (p : List A) (w : A → ℕ) (y : ℕ → A)
    (hy : ∀ i, (h : i < p.length) → y i = p[i]) :
    (p.map w).sum = ∑ i ∈ range p.length, w (y i) := by
  induction p generalizing y with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, sum_range_succ']
    have head : y 0 = a := hy 0 (by simp)
    rw [head, ih (fun i => y (i+1)) (fun i hi => hy (i+1) (by simpa)), Nat.add_comm]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma retained_path (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (p : List ↥(S \ C)) (nd : p.Nodup)
    (ch : p.IsChain ((retained G (d G C)).induce (↑(S \ C) : Set V)).Adj) :
    (p.map fun i => d G C i.val).sum ≤ l := by
  let _ : NeZero l := ⟨by omega⟩
  by_cases hp : p = []
  · simp [hp]
  let y := fun i : ℕ => p[i]?.getD (p.head hp)
  have hy (i : ℕ) (h : i < p.length) : y i = p[i] := by
    simp [y, List.getElem?_eq_getElem h]
  let f := fun i => d G C (y i).val
  have step (i : ℕ) (h : i+1 < p.length) :
      G.Adj (y i).val (y (i+1)).val ∧ 2 ≤ f i + f (i+1) := by
    unfold f; rw [hy _ (by omega), hy _ h]
    exact ch.getElem i h
  have bound (s r : ℕ) (sr : s+r ≤ p.length) (len : r ≤ l+1) :
      (∑ i ∈ range r, f (s+i)) ≤ l := by
    refine window G hl hC sub cycle avoid (x:=fun i => (y (s+i)).val) len
      (fun i _ => (y (s+i)).property) ?_ (fun i hi => (step (s+i) (by omega)).1)
    intro i j hi hj eq
    have e : y (s+i) = y (s+j) := Subtype.ext eq
    rw [hy _ (by omega),hy _ (by omega)] at e
    exact Nat.add_left_cancel (nd.getElem_inj_iff.mp e)
  have len : p.length ≤ l+1 := by
    by_contra h
    have z (s : ℕ) (hs : s ≤ 1) : f (s+0) = 0 :=
      zero_first (fun i => f (s+i)) (bound s (l+1) (by omega) le_rfl)
        (fun i hi => (step (s+i) (by omega)).2)
    have a : f 0 = 0 := z 0 (by decide)
    have b : f 1 = 0 := z 1 (by decide)
    have c : 2 ≤ f 0 + f 1 := (step 0 (by omega)).2
    omega
  rw [sum_list p _ y hy]
  simpa [f] using bound 0 p.length (by omega) len
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
lemma degree_in (T : Finset V) (x : ↥T) :
    (G.induce (T : Set V)).degree x = d G T x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  change (∑ y : ↥T, if G.Adj x.val y.val then 1 else 0) = _
  rw [Finset.sum_coe_sort T (fun y => if G.Adj x.val y then 1 else 0)]
  exact (Finset.card_filter (G.Adj x.val) T).symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem charge (hl : 2 ≤ l) (_he : l % 2 = 0) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    (∑ x ∈ S \ C, d G C x * (d (retained G (d G C)) (S \ C) x + 1)) ≤ l * #(S \ C) := by
  let U := S \ C
  let H := retained G (d G C)
  have h := PPDC.weighted_bound (H.induce (U : Set V)) (fun x => d G C x.val) l
    (retained_path G hl hC sub cycle avoid)
  change (∑ x : ↥U, d G C x.val * ((H.induce (U : Set V)).degree x + 1)) ≤
    l * Fintype.card ↥U at h
  simp only [degree_in, Fintype.card_coe] at h
  rw [sum_coe_sort U (fun x => d G C x * (d H U x + 1))] at h
  exact h

end Erdos556.EvenCore
end

-- LevelsBudget
section
namespace Erdos556.Levels
open Finset SimpleGraph Six

def NearShape : Prop :=
  ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S C : Finset V) {l : Nat}, 6 ≤ l → C ⊆ S → #C = l →
      ¬ Occurs G S (l+2) → pairs l - (l-4) < edges G C →
      Shape G (S \ C) (d G C)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem geometry_of_near (near : NearShape) {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {l : Nat} (hl : 6 ≤ l) (even : l % 2 = 0) :
    Geometry G l := by
  intro S C _ sub hc _ cycle avoid
  exact ⟨near G S C hl sub hc avoid, fun _ =>
    ⟨pair_cap G (by omega) hc sub cycle avoid,
     EvenCore.charge G (by omega) even hc sub cycle avoid⟩⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ten_of_near (near : NearShape) : RamseyCycle 10 37 :=
  ten_of_geometry fun _ _ => ⟨geometry_of_near near _ (by decide) (by decide),
    geometry_of_near near _ (by decide) (by decide)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem twelve_of_near (near : NearShape) : RamseyCycle 12 45 :=
  twelve_of_geometry fun _ _ => ⟨geometry_of_near near _ (by decide) (by decide),
    geometry_of_near near _ (by decide) (by decide),
    geometry_of_near near _ (by decide) (by decide)⟩

end Erdos556.Levels
end

-- LevelsClosure
section
namespace Erdos556.Levels
open Finset SimpleGraph Six

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {C S : Finset V} {n : Nat}

def Loose (C S : Finset V) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
    ∀ i, G.Adj (f i) (f (next i)) ∨ (f i ∈ C ∧ f (next i) ∈ C)

def allowed (T : Finset (V × V)) (x y : V) :=
  G.Adj x y ∨ (x,y) ∈ T ∨ (y,x) ∈ T
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem allows_symm {T : Finset (V × V)} {x y : V} (h : allowed G T x y) :
    allowed G T y x := h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

private def flipAt (i : Fin n) (k : Fin n) : Fin n :=
  ⟨if k.val ≤ i.val then k.val else i.val + n - k.val, by split <;> omega⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem flipInj (i : Fin n) : Function.Injective (flipAt i) := by
  intro k j e
  have h := congrArg Fin.val e
  simp only [flipAt] at h
  apply Fin.ext
  split_ifs at h <;> omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem next_inj : Function.Injective (@next n) := by
  intro i j eq
  have e := congrArg Fin.val eq
  apply Fin.ext
  by_cases a : i.val+1 < n
  · rw [next_val_of_lt a] at e
    by_cases b : j.val+1 < n
    · rw [next_val_of_lt b] at e; omega
    · rw [next_val_of_last (by omega)] at e; omega
  · rw [next_val_of_last (by omega)] at e
    by_cases b : j.val+1 < n
    · rw [next_val_of_lt b] at e; omega
    · omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
private theorem flipCycle (T : Finset (V × V)) (v : Fin n → V)
    (a b i : Fin n) (ha : a.val = 0) (hb : b.val+1 = n)
    (hi : i.val+1 < n)
    (p : ∀ j, j.val+1 < n → allowed G T (v j) (v (next j)))
    (ib : G.Adj (v i) (v b)) (ai : G.Adj (v a) (v (next i))) :
    ∀ j, allowed G T (v (flipAt i j)) (v (flipAt i (next j))) := by
  intro j
  by_cases hj : j.val+1 < n
  · have nj := next_val_of_lt hj
    rcases lt_trichotomy j.val i.val with h|h|h
    · rw [show flipAt i j = j by apply Fin.ext; simp only [flipAt]; split <;> omega,
          show flipAt i (next j) = next j by apply Fin.ext; simp only [flipAt]; split <;> omega]
      exact p _ hj
    · have e := Fin.ext h
      rw [show flipAt i j = i by apply Fin.ext; simp only [flipAt]; split <;> omega,
          show flipAt i (next j) = b by apply Fin.ext; simp only [flipAt]; split <;> omega]
      exact Or.inl ib
    · have h' : (flipAt i (next j)).val + 1 < n := by
        simp only [flipAt]; split <;> omega
      have eq : flipAt i j = next (flipAt i (next j)) := by
        apply Fin.ext
        rw [next_val_of_lt h']
        simp only [flipAt]; split_ifs <;> omega
      rw [eq]
      exact allows_symm G (p _ h')
  · have nj := next_val_of_last (show j.val+1=n by omega)
    rw [show flipAt i j = next i by
          apply Fin.ext; rw [next_val_of_lt hi]; simp only [flipAt]; split <;> omega,
        show flipAt i (next j) = a by apply Fin.ext; simp only [flipAt]; split <;> omega]
    exact Or.inl ai.symm

variable [DecidableRel G.Adj]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem count_indices (x : V) (f : Fin n → V) (inj : Function.Injective f)
    (mem : ∀ i, f i ∈ S) (size : #S = n) :
    #(univ.filter fun i => G.Adj x (f i)) = d G S x := by
  have sub : univ.image f ⊆ S := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem i
  have eq : S = univ.image f := (eq_of_subset_of_card_le sub (by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,size])).symm
  unfold d N
  rw [eq,filter_image,card_image_of_injective _ inj]

def Ore (C S : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬ G.Adj x y →
    #S ≤ d G C x + d G C y ∨
      (∃ z ∈ S, z ∉ C ∧ (∀ w ∈ C, ¬ G.Adj z w) ∧ #S ≤ d G C x + d G C y + 2)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem count_core (x : V) (f : Fin n → V) (inj : Function.Injective f)
    (mem : ∀ i, f i ∈ S) (size : #S = n) (sub : C ⊆ S) :
    #(univ.filter fun i => f i ∈ C ∧ G.Adj x (f i)) = d G C x := by
  have subf : univ.image f ⊆ S := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem i
  have eq : S = univ.image f := (eq_of_subset_of_card_le subf (by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,size])).symm
  have eq' : N G C x = S.filter (fun u => u ∈ C ∧ G.Adj x u) := by
    ext u
    simp only [N,mem_filter]
    exact ⟨fun h => ⟨sub h.1,h⟩,fun h => h.2⟩
  unfold d
  rw [eq',eq,filter_image,card_image_of_injective _ inj]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem pivot (v : Fin n → V) (vi : Function.Injective v)
    (vm : ∀ i, v i ∈ S) (size : #S = n) (sub : C ⊆ S)
    (ore : Ore G C S) (hn : 2 ≤ n) (a b : Fin n)
    (ha : a.val = 0) (hb : b.val+1 = n)
    (va : v a ∈ C) (vb : v b ∈ C) (no : ¬ G.Adj (v b) (v a))
    (step : ∀ j, G.Adj (v j) (v (next j)) ∨ (v j ∈ C ∧ v (next j) ∈ C)) :
    ∃ i : Fin n, i.val+1 < n ∧ G.Adj (v i) (v b) ∧ G.Adj (v a) (v (next i)) := by
  let A := univ.filter fun i => v i ∈ C ∧ G.Adj (v b) (v i)
  let B := univ.filter fun i => v (next i) ∈ C ∧ G.Adj (v a) (v (next i))
  have cntA : #A = d G C (v b) := count_core G _ v vi vm size sub
  have cntB : #B = d G C (v a) :=
    count_core G _ (v ∘ next) (vi.comp next_inj) (fun _ => vm _) size sub
  have endpt : next b = a := Fin.ext ((next_val_of_last hb).trans ha.symm)
  have bn : b ∉ A ∪ B := by simp [A,B,endpt]
  by_cases some : (A ∩ B).Nonempty
  · obtain ⟨i,hi⟩ := some
    obtain ⟨ai,bi⟩ := mem_inter.mp hi
    have ib : i ≠ b := fun h => bn (h ▸ mem_union_left B ai)
    exact ⟨i,by omega,(mem_filter.mp ai).2.2.symm,(mem_filter.mp bi).2.2⟩
  have eq := card_union_add_card_inter A B
  rw [not_nonempty_iff_eq_empty.mp some,card_empty,cntA,cntB] at eq
  have bsize := card_le_univ (insert b (A ∪ B))
  rw [card_insert_of_notMem bn,Fintype.card_fin] at bsize
  have ne : v b ≠ v a := fun h => (show b ≠ a by omega) (vi h)
  rcases ore _ vb _ va ne no with bound|⟨z,zs,zc,isol,bound⟩
  · omega
  have f : univ.image v = S := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ vi,card_univ,
      Fintype.card_fin,size])
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact vm _
  rw [← f] at zs
  obtain ⟨k,_,rfl⟩ := mem_image.mp zs
  have nk : v (next k) ∉ C := by
    intro h
    rcases step k with t|t
    · exact isol _ h t
    · exact zc t.1
  have bij := (Fintype.bijective_iff_injective_and_card (@next n)).mpr ⟨next_inj,rfl⟩
  obtain ⟨j,hj⟩ := bij.2 k
  have nj : v j ∉ C := by
    intro h
    have q := step j
    rw [hj] at q
    rcases q with t|t
    · exact isol _ h t.symm
    · exact zc t.2
  have kn : k ∉ insert b (A ∪ B) := by
    have kb : k ≠ b := by intro h; rw [h] at zc; contradiction
    simp [kb,A,B,zc,nk]
  have jn : j ∉ insert k (insert b (A ∪ B)) := by
    have jb : j ≠ b := by intro h; rw [h] at nj; contradiction
    have jk : j ≠ k := by intro h; subst k; exact next_ne_self hn j h.symm
    simp [jb,jk,A,B,nj,hj,zc]
  have csize := card_le_univ (insert j (insert k (insert b (A ∪ B))))
  rw [card_insert_of_notMem jn,card_insert_of_notMem kn,card_insert_of_notMem bn,
    Fintype.card_fin] at csize
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem close_loose (size : #S = n) (sub : C ⊆ S) (ore : Ore G C S) (hn : 3 ≤ n)
    (seed : Loose G C S n) : Occurs G S n := by
  have : NeZero n := ⟨by omega⟩
  suffices ∀ T ⊆ C ×ˢ C, ∀ f : Fin n → V, Function.Injective f →
      (∀ i, f i ∈ S) → (∀ i, allowed G T (f i) (f (next i))) → Occurs G S n by
    obtain ⟨f,inj,mem,adj⟩ := seed
    exact this _ (Subset.refl _) f inj mem fun i =>
      (adj i).imp_right fun e => Or.inl (mem_product.mpr e)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro ct f fi fm adj
    by_cases trueCycle : ∀ i, G.Adj (f i) (f (next i))
    · exact ⟨f,fi,fm,trueCycle⟩
    obtain ⟨k,hk⟩ := not_forall.mp trueCycle
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨n-1,by omega⟩
    have ha : a.val = 0 := rfl
    have hb : b.val+1 = n := by simp [b]; omega
    let v := fun i : Fin n => f (next k + i)
    have vi : Function.Injective v := fun _ _ e => add_left_cancel (fi e)
    have vm : ∀ i, v i ∈ S := fun i => fm _
    have vx : v b = f k := by
      have q : next k + b = k := by
        rw [next_eq_add_one (by omega),add_assoc]
        have e : (1:Fin n)+b = 0 := by
          apply Fin.ext
          rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega)]
          rw [show 1+b.val=n by omega,Nat.mod_self,Fin.val_zero]
        rw [e,add_zero]
      exact congrArg f q
    have vy : v a = f (next k) := by
      have e : a = 0 := Fin.ext ha
      simp [v,e]
    have vn : ¬ G.Adj (v b) (v a) := by rwa [vx,vy]
    have va : ∀ i, allowed G T (v i) (v (next i)) := by
      intro i
      have h := adj (next k + i)
      rw [next_eq_add_one (by omega) (next k + i),add_assoc,
        ← next_eq_add_one (by omega)] at h
      exact h
    have step (i : Fin n) : G.Adj (v i) (v (next i)) ∨
        (v i ∈ C ∧ v (next i) ∈ C) := by
      rcases va i with h|h|h
      · exact .inl h
      · exact .inr (mem_product.mp (ct h))
      · exact .inr (mem_product.mp (ct h)).symm
    have last : next b = a := Fin.ext ((next_val_of_last hb).trans ha.symm)
    have h := step b
    rw [last] at h
    obtain ⟨vb,vc⟩ := h.resolve_left vn
    obtain ⟨i,hi,ib,ai⟩ := pivot G v vi vm size sub ore (by omega) a b ha hb vc vb vn step
    let R := T.filter fun e => ¬ (e = (v b,v a) ∨ e = (v a,v b))
    have rs : R ⊆ T := filter_subset ..
    have proper : R ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨rs,?_⟩
      intro e
      have h := va b
      rw [last] at h
      rcases h.resolve_left vn with h|h
      · rw [← e] at h
        exact (mem_filter.mp h).2 (Or.inl rfl)
      · rw [← e] at h
        exact (mem_filter.mp h).2 (Or.inr rfl)
    have path (j : Fin n) (hj : j.val+1 < n) : allowed G R (v j) (v (next j)) := by
      have jb : v j ≠ v b := fun e => (show j ≠ b by omega) (vi e)
      have jn : v (next j) = v b → v j ≠ v a := by
        intro e e2
        have e1 := congrArg Fin.val (vi e)
        have e3 := congrArg Fin.val (vi e2)
        rw [next_val_of_lt hj] at e1; omega
      rcases va j with h|h|h
      · exact .inl h
      · refine .inr (.inl (mem_filter.mpr ⟨h,?_⟩))
        simp only [Prod.mk.injEq]
        grind
      · refine .inr (.inr (mem_filter.mpr ⟨h,?_⟩))
        simp only [Prod.mk.injEq]
        grind
    exact ih _ proper (rs.trans ct) (v ∘ flipAt i) (vi.comp (flipInj i))
      (fun _ => vm _) (flipCycle G R v a b i ha hb hi path ib ai)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pairs_succ (m : Nat) : pairs (m+1) = pairs m + m := by
  unfold pairs
  rw [← Nat.choose_two_right,← Nat.choose_two_right,Nat.choose_succ_succ,Nat.choose_one_right]
  change m + m.choose 2 = m.choose 2 + m; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem edge_remove {x : V} (hx : x ∈ C) :
    edges G C ≤ edges G (C.erase x) + d G C x := by
  have h := split_edges G (singleton_subset_iff.mpr hx)
  have e := bound_edges G {x}
  have z : edges G {x} = 0 := Nat.eq_zero_of_le_zero (by simpa [pairs] using e)
  rw [z,sum_singleton,sdiff_singleton_eq_erase] at h
  have hi : d G (C.erase x) x ≤ d G C x :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem core_sum {l : Nat} (hl : 6 ≤ l) (hC : #C = l)
    (dense : pairs l - (l-4) < edges G C)
    (x : V) (hx : x ∈ C) (y : V) (hy : y ∈ C) (xy : x ≠ y) :
    l+2 ≤ d G C x + d G C y := by
  have h1 := edge_remove G hx
  have hy' : y ∈ C.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  have h2 := edge_remove G hy'
  have hi : d G (C.erase x) y ≤ d G C y :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  have b := bound_edges G ((C.erase x).erase y)
  rw [card_erase_of_mem hy',card_erase_of_mem hx,hC] at b
  have pe : pairs l = pairs (l-1-1) + (l-1-1) + (l-1) := by
    rw [← pairs_succ,show l-1-1+1=l-1 by omega,← pairs_succ,show l-1+1=l by omega]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem close_two {l : Nat} (hl : 6 ≤ l) (hC : #C = l)
    (dense : pairs l - (l-4) < edges G C)
    (sub : C ⊆ S) {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    (seed : Loose G C (insert x (insert y C)) (l+2)) : Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  have size : #(insert x (insert y C)) = l+2 := by
    rw [card_insert_of_notMem (by simp [xy,xn]),card_insert_of_notMem yn,hC]
  have ore : Ore G C (insert x (insert y C)) := by
    intro r hr s hs ne _
    rw [size]; exact Or.inl (core_sum G hl hC dense r hr s hs ne)
  obtain ⟨f,fi,fm,fa⟩ := close_loose G size
    (Subset.trans (subset_insert ..) (subset_insert ..)) ore (by omega) seed
  exact ⟨f,fi,fun i => (insert_subset xs (insert_subset ys sub)) (fm i),fa⟩

def joins (C : Finset V) (x y : V) := G.Adj x y ∨ (x ∈ C ∧ y ∈ C)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem order_list (L : List V) (nd : L.Nodup) (pos : L ≠ [])
    (mem : ∀ x ∈ L, x ∈ S) (path : L.IsChain (joins G C))
    (first : L.head pos ∈ C) (last : L.getLast pos ∈ C) :
    Loose G C S L.length := by
  refine ⟨L.get,List.nodup_iff_injective_get.mp nd,
    fun i => mem _ (List.get_mem L i),?_⟩
  intro i
  change joins G C (L.get i) (L.get (next i))
  by_cases e : i.val+1 < L.length
  · have h : next i = ⟨i.val+1,e⟩ := Fin.ext (next_val_of_lt e)
    rw [h]
    exact path.getElem _ e
  · have ni := next_val_of_last (show i.val+1 = L.length by omega)
    have ein : L.get i = L.getLast pos := by
      rw [List.getLast_eq_getElem, List.get_eq_getElem]
      congr 1;omega
    have enz : L.get (next i) = L.head pos := by
      rw [List.head_eq_getElem,List.get_eq_getElem]
      congr 1
    rw [ein,enz]
    exact Or.inr ⟨last,first⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
theorem loose_of_prefix (L : List V) (nd : L.Nodup) (pos : L ≠ [])
    (path : L.IsChain (joins G C)) (first : L.head pos ∈ C) (last : L.getLast pos ∈ C)
    (support : C ∪ L.toFinset = S) (sz : #S = n) : Loose G C S n := by
  let T := (C \ L.toFinset).toList
  have tm : ∀ x ∈ T, x ∈ C := fun x hx => (mem_sdiff.mp (mem_toList.mp hx)).1
  have all : (L ++ T).toFinset = S := by
    rw [List.toFinset_append,show T.toFinset=C \ L.toFinset from toList_toFinset _,← support]
    ext x
    simp
    grind
  have no : (L ++ T).Nodup := List.nodup_append.mpr ⟨nd,nodup_toList _,by
    intro x hx y hy eq
    subst y
    exact (mem_sdiff.mp (mem_toList.mp hy)).2 (List.mem_toFinset.mpr hx)⟩
  have non : L ++ T ≠ [] := by simp [pos]
  have len : (L ++ T).length = n := by rwa [← List.toFinset_card_of_nodup no,all]
  rw [← len]
  refine order_list G _ no non (fun x hx => all ▸ List.mem_toFinset.mpr hx) ?_ ?_ ?_
  · refine path.append ?_ ?_
    · exact List.isChain_iff_getElem.mpr fun i _ =>
        Or.inr ⟨tm _ (List.getElem_mem _),tm _ (List.getElem_mem _)⟩
    · intro x hx y hy
      have ex : x = L.getLast pos := by symm;simpa [List.getLast?_eq_getLast_of_ne_nil pos] using hx
      exact Or.inr ⟨ex.symm ▸ last,tm _ (List.mem_of_mem_head? hy)⟩
  · rw [List.head_append_of_ne_nil pos];exact first
  · by_cases he : T = []
    · simpa [he] using last
    · rw [List.getLast_append_of_ne_nil _ he]; exact tm _ (List.getLast_mem he)
end Erdos556.Levels
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {C S : Finset V} {l : Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem heavy_limit (hl : 6 ≤ l) (hC : #C = l) (dense : pairs l - (l-4) < edges G C)
    (sub : C ⊆ S) (avoid : ¬ Occurs G S (l+2))
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    (dx : 1 < d G C x) (dy : 1 < d G C y) : d G C x = 2 := by
  by_contra ne
  have hn : x ∉ C := (mem_sdiff.mp hx).2
  have yn : y ∉ C := (mem_sdiff.mp hy).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(N G C y) from Nat.lt_trans (by decide) dy)
  obtain ⟨b,hb,ba⟩ := exists_mem_ne (s:=N G C y) dy a
  obtain ⟨c,hc,cn⟩ := exists_mem_notMem_of_card_lt_card
    (show (#{b,a} : Nat) < #(N G C x) from (card_pair ba).trans_lt (by change 2 < d G C x;omega))
  obtain ⟨d',hd,dc⟩ := exists_mem_ne (s:=N G C x) dx c
  obtain ⟨ca,ya⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  obtain ⟨cc,xc⟩ := mem_filter.mp hc
  obtain ⟨cd,xd⟩ := mem_filter.mp hd
  simp at cn
  apply avoid
  apply close_two G hl hC dense sub hx hy xy
  have sz : #(insert x (insert y C)) = l+2 := by
    rw [card_insert_of_notMem (by simp [xy,hn]),card_insert_of_notMem yn,hC]
  by_cases eq : d' = a
  · subst d'
    refine loose_of_prefix G [c,x,a,y,b] (by simp;grind) (by simp) ?_ cc cb ?_ sz
    · simp [joins,xc.symm,xd,ya.symm,yb]
    · ext u; simp; grind
  by_cases eq' : d' = b
  · subst d'
    refine loose_of_prefix G [c,x,b,y,a] (by simp;grind) (by simp) ?_ cc ca ?_ sz
    · simp [joins,xc.symm,xd,yb.symm,ya]
    · ext u; simp; grind
  refine loose_of_prefix G [c,x,d',a,y,b] (by simp;grind) (by simp) ?_ cc cb ?_ sz
  · simp [joins,xc.symm,xd,cd,ca,ya.symm,yb]
  · ext u; simp; grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem heavy_zero (hl : 6 ≤ l) (hC : #C = l) (dense : pairs l - (l-4) < edges G C)
    (sub : C ⊆ S) (avoid : ¬ Occurs G S (l+2))
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C)
    (dx : 1 < d G C x) (adj : G.Adj x y) : d G C y = 0 := by
  by_contra ne
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero ne : 0 < #(N G C y))
  obtain ⟨a,ha,ab⟩ := exists_mem_ne (s:=N G C x) dx b
  obtain ⟨ca,xa⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  have hn : x ∉ C := (mem_sdiff.mp hx).2
  have yn : y ∉ C := (mem_sdiff.mp hy).2
  have xy := adj.ne
  apply avoid
  apply close_two G hl hC dense sub hx hy xy
  have sz : #(insert x (insert y C)) = l+2 := by
    rw [card_insert_of_notMem (by simp [xy,hn]),card_insert_of_notMem yn,hC]
  refine loose_of_prefix G [a,x,y,b] (by simp;grind) (by simp) ?_ ca cb ?_ sz
  · simp [joins,xa.symm,adj,yb]
  · ext u; simp; grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem heavy_sep (hl : 6 ≤ l) (hC : #C = l) (dense : pairs l - (l-4) < edges G C)
    (sub : C ⊆ S) (avoid : ¬ Occurs G S (l+2))
    {x y z : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (dx : 1 < d G C x) (dy : 1 < d G C y)
    (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(N G C y) from Nat.lt_trans (by decide) dy)
  obtain ⟨a,ha,ab⟩ := exists_mem_ne (s:=N G C x) dx b
  obtain ⟨ca,xa⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  obtain ⟨w,hw,wn⟩ := exists_mem_notMem_of_card_lt_card
    (show (#{a,b} : Nat) < #C from (card_pair ab).trans_lt (by omega))
  simp at wn
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  obtain ⟨zs,zn⟩ := mem_sdiff.mp hz
  have nx := xz.ne
  have ny := yz.ne
  let D := C.erase w
  let T := insert x (insert y (insert z D))
  have ds : D ⊆ C := erase_subset ..
  have as : a ∈ D := mem_erase.mpr ⟨Ne.symm wn.1,ca⟩
  have bs : b ∈ D := mem_erase.mpr ⟨Ne.symm wn.2,cb⟩
  have xD : x ∉ D := fun h => xn (ds h)
  have yD : y ∉ D := fun h => yn (ds h)
  have zD : z ∉ D := fun h => zn (ds h)
  have ts : T ⊆ S := insert_subset xs (insert_subset ys (insert_subset zs (ds.trans sub)))
  have sz : #T = l+2 := by
    unfold T
    rw [card_insert_of_notMem (by simp [xy,nx,xD]),card_insert_of_notMem (by simp [ny,yD]),
      card_insert_of_notMem zD,show #D = #C-1 from card_erase_of_mem hw,hC]
    omega
  let J : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ (u = z → v ∉ C) ∧ (v = z → u ∉ C)
    symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
    loopless := ⟨fun _ e => e.1.ne rfl⟩ }
  let : DecidableRel J.Adj := fun u v => inferInstanceAs
    (Decidable (G.Adj u v ∧ (u = z → v ∉ C) ∧ (v = z → u ∉ C)))
  have lower (u : V) (hu : u ∈ D) : d G C u ≤ d J D u + 1 := by
    have ss : N G C u ⊆ insert w (N J D u) := by
      intro v hv
      obtain ⟨cv,uv⟩ := mem_filter.mp hv
      by_cases eq : v = w
      · exact mem_insert.mpr (.inl eq)
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨eq,cv⟩,uv,
        fun h => False.elim (zD (h ▸ hu)),fun h => False.elim (zn (h ▸ cv))⟩))
    exact (card_le_card ss).trans (card_insert_le ..)
  have ore : Ore J D T := by
    intro u hu v hv ne _
    refine Or.inr ⟨z,by simp [T],zD,fun s hs e => e.2.1 rfl (ds hs),?_⟩
    have core := core_sum G hl hC dense u (ds hu) v (ds hv) ne
    have t1 := lower u hu
    have t2 := lower v hv
    omega
  have seed : Loose J D T (l+2) := by
    have t1 : J.Adj a x := ⟨xa.symm,fun _ => xn,fun h => False.elim (nx h)⟩
    have t2 : J.Adj x z := ⟨xz,fun h => False.elim (nx h),fun _ => xn⟩
    have t3 : J.Adj z y := ⟨yz.symm,fun _ => yn,fun h => False.elim (ny h)⟩
    have t4 : J.Adj y b := ⟨yb,fun h => False.elim (ny h),fun _ => yn⟩
    refine loose_of_prefix J [a,x,z,y,b] (by simp;grind) (by simp) ?_ as bs ?_ sz
    · simp [joins,t1,t2,t3,t4]
    · ext u; simp [T];grind
  have dt : D ⊆ T := by intro u hu; simp [T,hu]
  obtain ⟨v,vi,vm,va⟩ := close_loose J sz dt ore (by omega) seed
  exact avoid ⟨v,vi,fun i => ts (vm i),fun i => (va i).1⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem near_shape : NearShape := by
  intro W inst H instH T D k hk sub hd avoid dense
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy xy
    obtain ⟨hx,dx⟩ := mem_filter.mp hx
    obtain ⟨hy,dy⟩ := mem_filter.mp hy
    exact heavy_limit H hk hd dense sub avoid hx hy xy dx dy
  · intro x hx y hy adj
    obtain ⟨hx,dx⟩ := mem_filter.mp hx
    exact heavy_zero H hk hd dense sub avoid hx hy dx adj
  · intro x hx y hy xy z hz xz yz
    obtain ⟨hx,dx⟩ := mem_filter.mp hx
    obtain ⟨hy,dy⟩ := mem_filter.mp hy
    exact heavy_sep H hk hd dense sub avoid hx hy hz xy dx dy xz yz
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ramsey_ten : RamseyCycle 10 37 := ten_of_near near_shape
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem ramsey_twelve : RamseyCycle 12 45 := twelve_of_near near_shape

end Erdos556.Levels
end

-- EvenDeletion
section
namespace Erdos556.EvenCore
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C : Finset V} {T l : ℕ}

def tight (S : Finset V) (T : ℕ) : Prop :=
  S.Nonempty ∧ T * #S ≤ 6 * edges G S ∧
    ∀ U : Finset V, U ⊂ S → U.Nonempty → 6 * edges G U < T * #U
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
lemma minimal (hs : S.Nonempty) (hd : T * #S ≤ 6 * edges G S) :
    ∃ U ⊆ S, tight G U T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ U ⊂ S, U.Nonempty ∧ T * #U ≤ 6 * edges G U
    · obtain ⟨U,hu,ne,den⟩ := h
      obtain ⟨Y,hy,ht⟩ := ih U hu ne den
      exact ⟨Y,hy.trans hu.1,ht⟩
    exact ⟨S,Subset.rfl,hs,hd,fun U hu ne =>
      Nat.lt_of_not_ge (fun le => h ⟨U,hu,ne,le⟩)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma tight_min (ht : tight G S T) (hT : 0 < T) (x : V) (hx : x ∈ S) :
    T < 6 * d G S x := by
  have hd := ht.2.1
  have hv : S \ {x} = S.erase x := sdiff_singleton_eq_erase x S
  have e := split_edges G (singleton_subset_iff.mpr hx)
  have one : edges G {x} = 0 := by
    have := bound_edges G {x}
    simpa [pairs] using this
  have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
  rw [hv,one, sum_singleton] at e
  rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one] at hd
  by_cases ne : (S.erase x).Nonempty
  · have := ht.2.2 _ (erase_ssubset hx) ne
    omega
  · have nil := not_nonempty_iff_eq_empty.mp ne
    simp [nil,edges,d,N] at e hd
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma peel {U X : Finset V} (sub : X ⊆ U) :
    edges G U ≤ edges G (U \ X) + ∑ x ∈ X, d G U x := by
  rw [split_edges G sub]
  have sp : (∑ x ∈ X, d G U x) = ∑ x ∈ X, (d G X x + d G (U \ X) x) :=
    sum_congr rfl (fun x _ => split_d G sub x)
  rw [sp,sum_add_distrib,hand]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma raw_delete (neC : C.Nonempty) (ht : tight G S T) (sub : C ⊆ S)
    {X : Finset V} (xs : X ⊆ S \ C) :
    T * (#C + #X) ≤
      6 * (edges G C + (∑ x ∈ S \ C, d G C x) + (∑ x ∈ X, d G (S \ C) x)) := by
  let U := S \ C
  let Y := U \ X
  have e : edges G S = edges G U + edges G C + ∑ x ∈ U, d G C x := by
    have eq : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,eq]
  have pe := peel G xs
  have hd := ht.2.1
  have card : #S = #Y + (#C + #X) := by
    have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
    have b : #Y + #X = #U := card_sdiff_add_card_eq_card xs
    omega
  have := card_pos.mpr neC
  have ys : Y ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset.trans sdiff_subset,
    fun e' => by rw [e'] at card; omega⟩
  have dens : 6 * edges G Y ≤ T * #Y := by
    by_cases ne : Y.Nonempty
    · exact (ht.2.2 Y ys ne).le
    · simp [not_nonempty_iff_eq_empty.mp ne,edges]
  rw [card,Nat.mul_add] at hd
  unfold Y U at *; omega

def remove (T a b : ℕ) := 2 ≤ a ∧ 6*a ≤ T+6 ∧ 6*b < T
instance (T a b : ℕ) : Decidable (remove T a b) :=
  inferInstanceAs (Decidable (2 ≤ a ∧ 6*a ≤ T+6 ∧ 6*b < T))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma vertex (T l a b r : ℕ) (ha : a ≤ l) (hr : 2 ≤ a → b = r) :
    (T+6)*6*(a + if remove T a b then b else 0) ≤
      (if remove T a b then (T+6)*T else 0) +
      (if 1 ≤ a then (T+6)*6 else 0) + (if T+6 < 6*a then (T+6)*6*l else 0) +
      36*(a*(r+1)) := by
  by_cases h : remove T a b
  · have ⟨h1,h2,h3⟩ := h
    have k := Nat.mul_le_mul_left (T - 6*b) h2
    have m1 := Nat.sub_add_cancel h3.le
    have m2 := congrArg (fun s => s*(6*a)) m1
    have m3 := congrArg (fun s => s*(T+6)) m1
    rw [← hr h1,if_pos h,if_pos h]
    grind
  rw [if_neg h,if_neg h,Nat.add_zero]
  by_cases hi : T+6 < 6*a
  · rw [if_pos hi]
    simp only [Nat.add_zero]
    have := Nat.mul_le_mul_left ((T+6)*6) ha
    omega
  by_cases big : 2 ≤ a
  · have hb : T ≤ 6*b := Nat.le_of_not_gt (fun k => h ⟨big,by omega,k⟩)
    have m := Nat.mul_le_mul_left (6*a) (Nat.add_le_add_right hb 6)
    rw [← hr big]
    grind
  have aa : a = 0 ∨ a = 1 := by omega
  rcases aa with rfl | rfl <;> simp
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma charge_delete (ht : tight G S T) (hl : 2 ≤ l) (he : l % 2 = 0)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (hT : 3*(l+1) ≤ T+6) :
    (T+6)*T*l ≤ (T+6)*6*(pairs l + l + #((S \ C).filter (fun x => 1 ≤ d G C x))) +
      36*(l * #(S \ C)) := by
  let U := S \ C
  let a := d G C
  let b := d G U
  let r := d (retained G a) U
  let X := U.filter (fun x => remove T (a x) (b x))
  let E := U.filter (fun x => T+6 < 6*a x)
  let P := U.filter (fun x => 1 ≤ a x)
  have single : #E ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    by_contra xy
    have cap := pair_cap G hl hC sub cycle avoid x hx y hy xy
    unfold a at *; omega
  have cost := Nat.mul_le_mul_left ((T+6)*6*l) single
  have rh (x : V) (h : 2 ≤ a x) : b x = r x := by
    unfold r b d
    congr 1
    ext y
    simp only [N,mem_filter]
    change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y)
    exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩
  have ha (x : V) : a x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
  have sum := sum_le_sum (s:=U) fun x _ => vertex T l (a x) (b x) (r x) (ha x) (rh x)
  simp only [← mul_sum, sum_add_distrib, ← sum_filter, sum_const,smul_eq_mul] at sum
  change (T+6)*6*((∑ x ∈ U, a x) + (∑ x ∈ X, b x)) ≤
      (T+6)*(#X*T) + (T+6)*(#P*6) + (T+6)*6*(#E*l) + 36*(∑ x ∈ U, a x*(r x+1)) at sum
  have del := raw_delete G (card_pos.mp (by omega)) ht sub (X:=X) (filter_subset ..)
  rw [hC] at del
  have raw := Nat.mul_le_mul_left (T+6) del
  have ec := bound_edges G C
  rw [hC] at ec
  have bc := Nat.mul_le_mul_left ((T+6)*6) ec
  have ch : (∑ x ∈ U, a x * (r x+1)) ≤ l * #U := charge G hl he hC sub cycle avoid
  change (T+6)*T*l ≤ (T+6)*6*(pairs l + l + #P) + 36*(l * #U)
  change (T+6) * (T * (l + #X)) ≤
    (T+6)*(6*(edges G C + (∑ x ∈ U, a x) + (∑ x ∈ X, b x))) at raw
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma positive_saving (ht : tight G S T) (hT : 0 < T) (hn : #S ≤ T+1)
    (hl : 2 ≤ l) (he : l % 2 = 0)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) :
    6 * #((S \ C).filter (fun x => 1 ≤ d G C x)) + T + 6 ≤ 6 * (T + 1 + l) := by
  let U := S \ C
  let P := U.filter (fun x => 1 ≤ d G C x)
  have ps : P ⊆ U := filter_subset ..
  have card : #U + l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have cP : #(U \ P) + #P = #U := card_sdiff_add_card_eq_card ps
  change 6 * #P + T + 6 ≤ _
  by_cases ne : P.Nonempty
  · have pos := card_pos.mpr ne
    have eq : (C ∪ P) \ C = P := by
      ext x
      have sep : x ∈ P → x ∉ C := fun hx => (mem_sdiff.mp (ps hx)).2
      simp; grind
    have av : ¬ Occurs G (C ∪ P) (l+2) := by
      rintro ⟨f,fi,fm,fa⟩
      exact avoid ⟨f, fi, fun i => union_subset sub (ps.trans sdiff_subset) (fm i), fa⟩
    have ch := charge G hl he hC (subset_union_left (s₁:=C) (s₂:=P)) cycle av
    rw [eq] at ch
    by_contra bad
    have low : (∑ _x ∈ P, (l+1)) ≤ ∑ x ∈ P,
        d G C x * (d (retained G (d G C)) P x + 1) := by
      apply sum_le_sum
      intro x hx
      have a := (mem_filter.mp hx).2
      have b := tight_min G ht hT x (mem_sdiff.mp (ps hx)).1
      have sp : d G S x = d G C x + d G P x + d G (U \ P) x := by
        rw [split_d G sub, Nat.add_assoc, ← split_d G ps]
      have ll : d G C x ≤ l := (card_le_card (filter_subset ..)).trans hC.le
      have mm : d G (U \ P) x ≤ #(U \ P) := card_le_card (filter_subset ..)
      have rr : d (retained G (d G C)) P x = d G P x := by
        change #(N (retained G (d G C)) P x) = #(N G P x); congr 1
        ext y
        simp only [N,mem_filter]
        change (y ∈ P ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y) ↔ _
        refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
        have yy : 1 ≤ d G C y := (mem_filter.mp h.1).2
        omega
      rw [rr]
      exact Nat.le_trans (show l+1 ≤ d G P x + 1 by omega) (Nat.le_mul_of_pos_left _ a)
    rw [sum_const,smul_eq_mul,Nat.mul_add, Nat.mul_one,Nat.mul_comm] at low
    omega
  · have z := not_nonempty_iff_eq_empty.mp ne
    rw [z,card_empty]; omega

end Erdos556.EvenCore
end

-- Marked
section
namespace Erdos556.Eight
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cycle_eight {v a b c d e f g : V}
    (nd : [v,a,b,c,d,e,f,g].Nodup)
    (va : G.Adj v a) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (de : G.Adj d e) (ef : G.Adj e f) (fg : G.Adj f g) (gv : G.Adj g v) :
    cycleGraph 8 ⊑ G := by
  let w : Fin 8 → V := [v,a,b,c,d,e,f,g].get
  have step : ∀ i : Fin 8, G.Adj (w i) (w (next i)) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨va, ab, bc, cd, de, ef, fg, gv, fun i => Fin.elim0 i⟩
  refine ⟨⟨⟨w,?_⟩,fun {_ _} eq => nd.get_inj_iff.mp eq⟩⟩
  intro i j ij
  rcases (cycleGraph_adj_iff_next (by decide : 2 ≤ 8) i j).mp ij with rfl | rfl
  · exact (step j).symm
  · exact step i

variable [DecidableEq V] [DecidableRel G.Adj]

def common (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (a b : V) :=
  B.filter (fun z => G.Adj a z ∧ G.Adj b z)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pick {B : Finset V} {a b : V} (mark : 3 ≤ (common G B a b).card) (u w : V) :
    ∃ z ∈ B, G.Adj a z ∧ G.Adj b z ∧ z ≠ u ∧ z ≠ w := by
  have sm := card_insert_le u ({w} : Finset V)
  rw [card_singleton] at sm
  obtain ⟨z,hz,ne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,w} : Finset V).card < (common G B a b).card by omega)
  obtain ⟨hz,az,bz⟩ := mem_filter.mp hz
  simp at ne
  exact ⟨z,hz,az,bz,ne⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem marked_no_path {v : V} {A B : Finset V}
    (free : ¬ cycleGraph 8 ⊑ G) (star : ∀ a ∈ A, G.Adj v a)
    (sep : Disjoint A B) (out : v ∉ B)
    {a b c d : V} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (nd : [a,b,c,d].Nodup)
    (ab : 3 ≤ (common G B a b).card)
    (bc : 3 ≤ (common G B b c).card)
    (cd : 3 ≤ (common G B c d).card) : False := by
  obtain ⟨x,hx,ax,bx,_,_⟩ := pick ab v v
  obtain ⟨y,hy,by',cy,yx,_⟩ := pick bc x x
  obtain ⟨z,hz,cz,dz,zx,zy⟩ := pick cd x y
  have av := (star a ha).ne
  have bv := (star b hb).ne
  have cv := (star c hc).ne
  have dv := (star d hd).ne
  have aB := disjoint_left.mp sep ha
  have bB := disjoint_left.mp sep hb
  have cB := disjoint_left.mp sep hc
  have dB := disjoint_left.mp sep hd
  apply free
  apply cycle_eight _ (star a ha) ax bx.symm by' cy.symm cz dz.symm (star d hd).symm
  simp at nd ⊢
  grind (splits := 64)

end Erdos556.Eight
end

-- EightStart
section
namespace Erdos556.EvenLarge
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem marked_contradiction (d b E : Rat) (hd : 33 ≤ d) (hb : b < 5 * d)
    (he : d * (d - 6) ≤ E) (hu : E * (E - 3 * b) ≤ 2 * d * (d - 1) * b) : False := by
  have dp : 0 < d := by grind
  have u : d * (d - 21) ≤ E - 3 * b := by grind
  have v : 0 ≤ d * (d - 21) := Rat.mul_nonneg (by grind) (by grind)
  have hL := Rat.mul_le_mul_of_nonneg_right he v
  have hM := Rat.mul_le_mul_of_nonneg_left u (show 0 ≤ E by grind)
  have hR := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hb)
    (show 0 ≤ 2 * d * (d - 1) from Rat.mul_nonneg (by grind) (by grind))
  have gap : 10 * (d - 1) < (d - 6) * (d - 21) := by
    have sq : 0 ≤ (d - 33) * (d - 33) := Rat.mul_nonneg (by grind) (by grind)
    grind
  have final := Rat.mul_lt_mul_of_pos_left gap (Rat.mul_pos dp dp)
  grind

end Erdos556.EvenLarge
end

-- EightSeed
section
namespace Erdos556.Eight
open SimpleGraph Finset Six
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem peel {S : Finset V} {x : V} (hx : x ∈ S) {k : ℕ}
    (low : 2*d G S x ≤ k) (ih : (∑ y ∈ S.erase x, d G (S.erase x) y) ≤ k*#(S.erase x)) :
    (∑ y ∈ S, d G S y) ≤ k*#S := by
  have h := degrees_cut G S {x} (singleton_subset_iff.mpr hx)
  have e : d G {x} x = 0 := by simp [d,N]
  simp only [sdiff_singleton_eq_erase,sum_singleton,e] at h
  have m : d G (S.erase x) x ≤ d G S x :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  rw [← card_erase_add_one hx,Nat.mul_add,Nat.mul_one]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem sparse_four (S : Finset V)
    (free : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, [a,b,c,e].Nodup →
      G.Adj a b → G.Adj b c → G.Adj c e → False) :
    (∑ x ∈ S, d G S x) ≤ 2*#S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ x ∈ S, d G S x ≤ 1
    · obtain ⟨x,hx,lo⟩ := h
      apply peel hx (by omega)
      apply ih _ (erase_ssubset hx)
      exact fun a ha b hb c hc e he => free a (mem_of_mem_erase ha)
        b (mem_of_mem_erase hb) c (mem_of_mem_erase hc) e (mem_of_mem_erase he)
    apply le_trans _ (show (∑ _ ∈ S, 2 : ℕ) ≤ 2*#S by simp [Nat.mul_comm])
    apply sum_le_sum
    intro x hx
    by_contra! big
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(N G S x) from lt_trans (by decide) big)
    obtain ⟨bs,xb⟩ := mem_filter.mp hb
    have lb : 1 < #(N G S b) := Nat.lt_of_not_ge (fun e => h ⟨b,bs,e⟩)
    obtain ⟨a,ha,ax⟩ := exists_mem_notMem_of_card_lt_card
      (show #({x} : Finset V) < #(N G S b) by simpa)
    obtain ⟨as',ba⟩ := mem_filter.mp ha
    obtain ⟨c,hc,cn⟩ := exists_mem_notMem_of_card_lt_card
      (show #({a,b} : Finset V) < #(N G S x) from
        lt_of_le_of_lt (by simpa using card_insert_le a ({b} : Finset V)) big)
    obtain ⟨cs,xc⟩ := mem_filter.mp hc
    have := xb.ne
    have := ba.ne
    have := xc.ne
    exact free a as' b bs x hx c cs (by simp at ax cn ⊢; grind) ba.symm xb.symm xc

def marked (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ 3 ≤ #(common G B a b)
  symm := ⟨fun a b h => ⟨Ne.symm h.1, by
    rw [show common G B b a = common G B a b by ext z; simp [common,and_comm]]
    exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (B : Finset V) : DecidableRel (marked G B).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ 3 ≤ #(common G B a b)))

def light (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (a b : V) :=
  a ≠ b ∧ #(common G B a b) ≤ 2

instance (B : Finset V) : DecidableRel (light G B) := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ #(common G B a b) ≤ 2))

def lightCount (G : SimpleGraph V) [DecidableRel G.Adj] (B S : Finset V) :=
  ∑ a ∈ S, #(S.filter (light G B a))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem splitPairs (B S : Finset V) :
    #S * #S = #S + (∑ a ∈ S, d (marked G B) S a) + lightCount G B S := by
  unfold lightCount
  have h : ∀ a ∈ S, #S = 1 + d (marked G B) S a + #(S.filter (light G B a)) := by
    intro a ha
    have part : (S.erase a) =
        N (marked G B) S a ∪ S.filter (light G B a) := by
      ext b
      simp only [N,mem_erase,mem_union,mem_filter,light,marked]
      grind
    have dj : Disjoint (N (marked G B) S a) (S.filter (light G B a)) := by
      rw [Finset.disjoint_left]
      intro b hb he
      have h1 := (mem_filter.mp hb).2.2
      have h2 := (mem_filter.mp he).2.2
      omega
    have t := card_erase_add_one ha
    rw [part,card_union_of_disjoint dj] at t
    unfold d
    omega
  have e := sum_congr (s₁:=S) (s₂:=S) rfl h
  simpa only [sum_const_nat,sum_add_distrib,Nat.mul_one] using e
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem lightTotal (A B : Finset V) :
    (∑ y ∈ B, lightCount G B (N G A y)) ≤ #A * (#A-1) * 2 := by
  have reorder : (∑ y ∈ B, lightCount G B (N G A y)) =
      ∑ a ∈ A, ∑ b ∈ A.filter (light G B a), #(common G B a b) := by
    simp only [lightCount, N, common, card_filter, sum_filter]
    simp only [ite_sum_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro y _
    have ay := G.adj_comm (v:=a) (u:=y)
    have by' := G.adj_comm (v:=b) (u:=y)
    split_ifs <;> grind
  rw [reorder]
  have aux (a : V) (ha : a ∈ A) :
      (∑ b ∈ A.filter (light G B a), #(common G B a b)) ≤ (#A-1)*2 := by
    have sub : A.filter (light G B a) ⊆ A.erase a := fun b hb =>
      mem_erase.mpr ⟨Ne.symm (mem_filter.mp hb).2.1, (mem_filter.mp hb).1⟩
    have le := card_le_card sub
    rw [card_erase_of_mem ha] at le
    exact le_trans (sum_le_sum (fun _ hb => (mem_filter.mp hb).2.2))
      (by simpa using Nat.mul_le_mul_right 2 le)
  exact le_trans (sum_le_sum aux) (by simp [Nat.mul_assoc])
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
private theorem squareMean (S : Finset V) (f : V → ℕ) :
    (∑ x ∈ S, f x)*(∑ x ∈ S, f x) ≤ #S*(∑ x ∈ S, f x*f x) := by
  have sq (a b : ℕ) : 2*(a*b) ≤ a*a + b*b := by
    have h := mul_self_nonneg ((a : ℤ) - b)
    rw [Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_comm (b : ℤ) a] at h
    simp only [← Int.natCast_mul] at h
    omega
  have h : (∑ x ∈ S, ∑ y ∈ S, 2*(f x*f y)) ≤
      ∑ x ∈ S, ∑ y ∈ S, (f x*f x + f y*f y) :=
    sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => sq _ _))
  simp only [sum_add_distrib, sum_const_nat] at h
  simp only [← mul_sum] at h
  rw [← sum_mul] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem marked_multiplicity {v : V} {A B : Finset V}
    (free : ¬ cycleGraph 8 ⊑ G) (star : ∀ a ∈ A, G.Adj v a)
    (sep : Disjoint A B) (out : v ∉ B) :
    (∑ y ∈ B, d G A y) * (∑ y ∈ B, d G A y) ≤
      #B * (3*(∑ y ∈ B, d G A y) + #A * (#A-1) * 2) := by
  have each (y : V) (_ : y ∈ B) : d G A y*d G A y ≤
      3*d G A y + lightCount G B (N G A y) := by
    let S := N G A y
    have sub : S ⊆ A := filter_subset _ _
    have h : (∑ x ∈ S, d (marked G B) S x) ≤ 2*#S := by
      apply sparse_four
      intro a ha b hb c hc e he nd ab bc ce
      exact marked_no_path free star sep out (sub ha) (sub hb) (sub hc) (sub he)
        nd ab.2 bc.2 ce.2
    change #S * #S ≤ 3*#S + lightCount G B S
    have := splitPairs (G:=G) B S
    omega
  apply le_trans (squareMean B (d G A))
  apply Nat.mul_le_mul_left
  apply le_trans (sum_le_sum each)
  rw [sum_add_distrib,← mul_sum]
  exact Nat.add_le_add_left (lightTotal A B) _

private def join (G : SimpleGraph V) (p q : List V) : Prop :=
  ∀ x ∈ p.getLast?, ∀ y ∈ q.head?, G.Adj x y
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem rev {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp (fun _ _ hxy => hxy.symm)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem close {l : List V} {a b u w : V} {p q : List V}
    (h : l.IsChain G.Adj) (ha : l.head? = some a) (hb : l.getLast? = some b)
    (cut : l = p ++ u :: w :: q) (aw : G.Adj a w) (bu : G.Adj b u) :
    ∃ r : List V, r.Perm l ∧ r.IsChain G.Adj ∧ join G r r := by
  subst l
  obtain ⟨hp,_,hq⟩ := List.isChain_append_cons_cons.mp h
  have lhd : (p ++ [u]).head? = some a := by
    cases p <;> simpa using ha
  have rlast : (w :: q).getLast? = some b := by
    simpa [List.getLast?_append] using hb
  refine ⟨(p ++ [u]) ++ (w :: q).reverse, ?_, ?_, ?_⟩
  · simpa using (List.Perm.refl (p ++ [u])).append (List.reverse_perm (w :: q))
  · apply List.isChain_append.mpr
    refine ⟨hp,rev hq,?_⟩
    rw [List.head?_reverse,rlast,List.getLast?_append]
    simpa using bu.symm
  · unfold join
    rw [List.getLast?_append,List.getLast?_reverse,List.head?_append,lhd]
    simpa using aw.symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem rotate_high {l : List V} {x : V} (hx : x ∈ l)
    (h : l.IsChain G.Adj) (j : join G l l) :
    ∃ r : List V, r.Perm l ∧ r.IsChain G.Adj ∧ r.head? = some x := by
  obtain ⟨p,q,eq⟩ := List.mem_iff_append.mp hx
  subst l
  refine ⟨(x :: q) ++ p,List.perm_append_comm,?_,by simp⟩
  obtain ⟨hp,hq,_⟩ := List.isChain_append.mp h
  refine List.isChain_append.mpr ⟨hq,hp,?_⟩
  cases p with
  | nil => simp
  | cons a p =>
    unfold join at j
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at j
    simpa using j
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
private theorem noCross {a b : V} {l : List V}
    (hl : l.IsChain (fun u w => ¬ (G.Adj a w ∧ G.Adj b u))) {f t : V}
    (hf : l.head? = some f) (ht : l.getLast? = some t) :
    (l.map (fun x => if G.Adj a x then 1 else 0 : V → ℕ)).sum +
      (l.map (fun x => if G.Adj b x then 1 else 0 : V → ℕ)).sum + 1 ≤
      l.length + (if G.Adj a f then 1 else 0) + (if G.Adj b t then 1 else 0) := by
  induction l generalizing f with
  | nil => simp at hf
  | cons x xs ih =>
    simp at hf; subst f
    cases xs with
    | nil => simp at ht; subst t; simp [Nat.add_comm,Nat.add_assoc]
    | cons y ys =>
      obtain ⟨pair,rest⟩ := List.isChain_cons_cons.mp hl
      have aux := ih rest (f:=y) rfl (by simpa using ht)
      simp only [List.map_cons,List.sum_cons,List.length_cons] at aux ⊢
      by_cases ay : G.Adj a y
      · have bx : ¬ G.Adj b x := fun e => pair ⟨ay,e⟩
        simp only [if_pos ay,if_neg bx] at aux ⊢
        omega
      · simp only [if_neg ay] at aux ⊢
        split_ifs at * <;> omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem grow {S : Finset V} {x : V} {l : List V} {k : ℕ}
    (md : ∀ a ∈ S, k ≤ d G S a) (big : l.length ≤ 2*k) (large : l.length ≤ d G S x)
    (hx : x ∈ l) (sub : ∀ t ∈ l, t ∈ S) (nd : l.Nodup) (ch : l.IsChain G.Adj) :
    ∃ r : List V, r.length = l.length + 1 ∧ x ∈ r ∧ (∀ t ∈ r, t ∈ S) ∧ r.Nodup ∧
      r.IsChain G.Adj := by
  by_contra missing
  have contain {r : List V} {a : V} (perm : r.Perm l) (chain : r.IsChain G.Adj)
      (start : r.head? = some a) : N G S a ⊆ l.toFinset := by
    intro y hy
    obtain ⟨ys,ay⟩ := mem_filter.mp hy
    by_contra absent
    have yn : y ∉ r := fun yr => absent (List.mem_toFinset.mpr (perm.mem_iff.mp yr))
    apply missing
    refine ⟨y :: r,by simp [perm.length_eq], List.mem_cons_of_mem _ (perm.mem_iff.mpr hx),
      ?_,List.nodup_cons.mpr ⟨yn,perm.nodup_iff.mpr nd⟩,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact ys
      · exact sub _ (perm.mem_iff.mp h)
    · change ([y] ++ r).IsChain G.Adj
      rw [List.isChain_append,start]
      simpa [chain] using ay.symm
  have close_bad : ∀ r : List V, r.Perm l → r.IsChain G.Adj → join G r r → False := by
    intro r rp rc rj
    obtain ⟨u,up,uc,uh⟩ := rotate_high (rp.mem_iff.mpr hx) rc rj
    have t := contain (up.trans rp) uc uh
    have u' : N G S x ⊆ l.toFinset.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨Ne.symm (mem_filter.mp hy).2.ne,t hy⟩
    have h := card_le_card u'
    have e := card_erase_add_one (List.mem_toFinset.mpr hx)
    rw [List.toFinset_card_of_nodup nd] at e
    unfold d at large
    omega
  have ne : l ≠ [] := List.ne_nil_of_mem hx
  let a := l.head ne
  let b := l.getLast ne
  have ha : l.head? = some a := List.head?_eq_some_head ne
  have hb : l.getLast? = some b := List.getLast?_eq_some_getLast ne
  have m (z : V) (hz : z ∈ l) (adj : N G S z ⊆ l.toFinset) :
      k ≤ (l.map (fun t => if G.Adj z t then 1 else 0 : V → ℕ)).sum := by
    rw [← List.sum_toFinset _ nd,← card_filter]
    have ss : N G S z ⊆ l.toFinset.filter (G.Adj z) := fun y hy =>
      mem_filter.mpr ⟨adj hy,(mem_filter.mp hy).2⟩
    exact (md _ (sub z hz)).trans (card_le_card ss)
  have ma := m a (List.head_mem ne) (contain (List.Perm.refl l) ch ha)
  have mb := m b (List.getLast_mem ne)
    (contain (List.reverse_perm l) (rev ch) (by rw [List.head?_reverse,hb]))
  have ux : l.IsChain (fun u w => ¬ (G.Adj a w ∧ G.Adj b u)) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    rintro u w p q cut ⟨aw,bu⟩
    obtain ⟨r,pr,chain,j⟩ := close ch ha hb cut aw bu
    exact close_bad r pr chain j
  have z := noCross ux ha hb
  simp at z
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem long_path {S : Finset V} {x : V} {k : ℕ} (hx : x ∈ S)
    (md : ∀ a ∈ S, k ≤ d G S a) (high : 2*k ≤ d G S x) (n : ℕ) (hn : n ≤ 2*k) :
    ∃ l : List V, l.length = n+1 ∧ x ∈ l ∧ (∀ t ∈ l, t ∈ S) ∧ l.Nodup ∧
      l.IsChain G.Adj := by
  induction n with
  | zero => exact ⟨[x],by simp [hx]⟩
  | succ n ih =>
    obtain ⟨l,hl,xl,sub,nd,ch⟩ := ih (by omega)
    obtain ⟨r,hr,rest⟩ := grow md (by omega : l.length ≤ 2*k) (by omega) xl sub nd ch
    exact ⟨r,by omega,rest⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem path_bound (S : Finset V) (k : ℕ) (pos : 0 < k)
    (h : ∀ l : List V, l.length = 2*k+1 → (∀ t ∈ l, t ∈ S) →
      l.Nodup → l.IsChain G.Adj → False) :
    (∑ x ∈ S, d G S x) ≤ (2*k-1)*#S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases low : ∃ x ∈ S, d G S x < k
    · obtain ⟨x,hx,lo⟩ := low
      apply peel hx (by omega)
      apply ih _ (erase_ssubset hx)
      exact fun l hl sub => h l hl (fun t ht => mem_of_mem_erase (sub _ ht))
    push Not at low
    apply le_trans _ (show (∑ _ ∈ S, (2*k-1)) ≤ (2*k-1)*#S by simp [Nat.mul_comm])
    apply sum_le_sum
    intro x hx
    by_contra! big
    obtain ⟨l,hl,_,sub,nd,ch⟩ := long_path hx low (by omega) (2*k) le_rfl
    exact h l hl sub nd ch
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem no_seven {A : Finset V} {v : V}
    (free : ¬ cycleGraph 8 ⊑ G) (star : ∀ x ∈ A, G.Adj v x)
    (l : List V) (len : l.length = 7) (sub : ∀ t ∈ l, t ∈ A)
    (nd : l.Nodup) (ch : l.IsChain G.Adj) : False := by
  have vn : v ∉ l := fun h => (star _ (sub _ h)).ne rfl
  have nd' := List.nodup_cons.mpr ⟨vn,nd⟩
  rcases l with _ | ⟨a,l⟩
  · simp at len
  rcases l with _ | ⟨b,l⟩
  · simp at len
  rcases l with _ | ⟨c,l⟩
  · simp at len
  rcases l with _ | ⟨e,l⟩
  · simp at len
  rcases l with _ | ⟨f,l⟩
  · simp at len
  rcases l with _ | ⟨g,l⟩
  · simp at len
  rcases l with _ | ⟨i,l⟩
  · simp at len
  simp at len
  subst l
  simp only [List.isChain_cons_cons] at ch
  obtain ⟨ab,bc,ce,ef,fg,gi,_⟩ := ch
  exact free (cycle_eight nd' (star a (sub a (by simp))) ab bc ce ef fg gi
    (star i (sub i (by simp))).symm)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem arith {D b E : ℕ} (lo : 33 ≤ D) (sz : b < 5*D)
    (he : D*D ≤ 6*D + E) (hc : E*E ≤ b*(3*E + D*(D-1)*2)) : False := by
  have dd : D ≤ D*D := by
    simpa using Nat.mul_le_mul_left D (show 1 ≤ D by omega)
  have zz : D*(D-1) + D = D*D := by rw [Nat.mul_sub,Nat.mul_one];omega
  have hc' : E*E + b*(D*2) ≤ b*(3*E + D*D*2) := by
    rw [show 3*E + D*D*2 = 3*E + D*(D-1)*2 + D*2 by omega,Nat.mul_add]
    exact Nat.add_le_add_right hc _
  have h1 := (Rat.natCast_le_natCast).mpr lo
  have h2 := (Rat.natCast_lt_natCast).mpr sz
  have h3 := (Rat.natCast_le_natCast).mpr he
  have h4 := (Rat.natCast_le_natCast).mpr hc'
  simp only [Rat.natCast_mul, Rat.natCast_add] at h1 h2 h3 h4
  apply EvenLarge.marked_contradiction D b E
  · exact h1
  · exact h2
  · change (D : Rat)*D ≤ 6*D+E at h3
    grind
  · change (E : Rat)*E + b*(D*2) ≤ b*(3*E+D*D*2) at h4
    grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem seed {S : Finset V} {v : V} (hv : v ∈ S) (lo : 33 ≤ d G S v)
    (md : ∀ x ∈ S, d G S v ≤ d G S x) (sz : #S ≤ 6*d G S v) :
    cycleGraph 8 ⊑ G := by
  by_contra free
  let A := N G S v
  let B := S  \ insert v A
  have sub : A ⊆ S := filter_subset _ _
  have star : ∀ a ∈ A, G.Adj v a := fun a ha => (mem_filter.mp ha).2
  have vn : v ∉ A := fun h => (star _ h).ne rfl
  have sj : insert v A ⊆ S := insert_subset hv sub
  have dj : Disjoint (insert v A) B := disjoint_sdiff
  have ss : Disjoint A B := dj.mono_left (subset_insert ..)
  have out : v ∉ B := Finset.disjoint_left.mp dj (mem_insert_self ..)
  have m := marked_multiplicity free star ss out
  have b : #B < 5*#A := by
    have zz : #B + #(insert v A) = #S := card_sdiff_add_card_eq_card sj
    rw [card_insert_of_notMem vn] at zz
    change #S ≤ 6*#A at sz
    omega
  apply arith lo b _ m
  have pa : (∑ x ∈ A, d G A x) ≤ 5*#A :=
    path_bound A 3 (by decide) (no_seven free star)
  have eq (x : V) (hx : x ∈ A) : d G S x = 1 + d G A x + d G B x := by
    have un : insert v A ∪ B = S := union_sdiff_of_subset sj
    conv => lhs; rw [← un]
    unfold d N
    rw [filter_union,card_union_of_disjoint (dj.mono (filter_subset ..) (filter_subset ..))]
    rw [filter_insert]
    have nv : v ∉ A.filter (G.Adj x) := fun h => vn (mem_filter.mp h).1
    simp [nv,(star _ hx).symm,Nat.add_comm]
  have tot := sum_le_sum (s:=A) (fun x hx => md x (sub hx))
  have cross : (∑ x ∈ A, d G B x) = ∑ y ∈ B, d G A y := by
    simpa only [Six.d,Finset.sum_const_nat,Nat.mul_one] using
      Six.sum_cross_weighted G A B (fun _ => 1)
  rw [sum_const_nat (m:=d G S v) (by intros; rfl),sum_congr rfl eq,
    sum_add_distrib,sum_add_distrib,cross] at tot
  change #A * #A ≤ (∑ _ ∈ A, 1) + _ + _ at tot
  change #A * #A ≤ 6*#A + _
  simp only [sum_const_nat,Nat.mul_one] at tot
  omega

end Erdos556.Eight
end

-- EvenLarge
section
namespace Erdos556.EvenLarge

def P (n l : Rat) : Rat :=
  (15 - 6 * n) * l^2 + (8 * n^2 - 70 * n + 53) * l - 48 * n^2 + 12 * n + 18
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem eight (n : Rat) (hn : 50 ≤ n) :
    0 < P n 8 + 6 * (2 * n + 1) * ((4 * n - 3 - 1) / 6 - 2 * 8 + 1) := by
  unfold P
  have h : 0 ≤ (n - 50) * (n - 50) := Rat.mul_nonneg (by grind) (by grind)
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem lower (n l : Rat) (hn : 50 ≤ n) (hl : 10 ≤ l) (hu : l ≤ n - 2) :
    0 < P n l := by
  have atTen : 0 < P n 10 := by
    unfold P
    have h : 0 ≤ (n - 50) * (n - 50) := Rat.mul_nonneg (by grind) (by grind)
    grind
  have slope : 0 ≤ (15 - 6 * n) * (l + 10) + (8 * n^2 - 70 * n + 53) := by
    have h : 0 ≤ (n - 50) * (n - 50) := Rat.mul_nonneg (by grind) (by grind)
    have j :=
      Rat.mul_nonneg (show 0 ≤ 6 * n - 15 by grind) (show 0 ≤ n - 2 - l by grind)
    grind
  have rise := Rat.mul_nonneg (show 0 ≤ l - 10 by grind) slope
  unfold P at *
  grind

end Erdos556.EvenLarge
end

-- CycleGap
section
namespace Erdos556
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem two_step_gap (P : ℕ → Prop) {n a : ℕ} (lt : a < n)
    (par : a % 2 = n % 2) (ha : P a) (hn : ¬P n) :
    ∃ l, a ≤ l ∧ l + 2 ≤ n ∧ l % 2 = a % 2 ∧ P l ∧ ¬P (l + 2) := by
  by_contra no
  have walk (k : ℕ) (limit : a + 2 * k ≤ n) : P (a + 2 * k) := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      by_contra stop
      exact no ⟨a + 2 * k, by omega, by omega, by omega, ih (by omega), stop⟩
  have last : a + 2 * ((n - a) / 2) = n := by omega
  have h := walk ((n - a) / 2) (by omega)
  rw [last] at h
  exact hn h

end Erdos556
end

-- EvenRamsey
section
namespace Erdos556.EvenCore
open Finset SimpleGraph Six Levels EvenLarge
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma numeric {n l T p m : ℕ} (hn : 50 ≤ n) (hl : 8 ≤ l) (he : l % 2 = 0)
    (hu : l+2 ≤ n) (hT : T+4 = 4*n) (hm : m+l ≤ T+1) (hp : p ≤ m)
    (hsave : 6*p+T+6 ≤ 6*(T+1+l))
    (h : (T+6)*T*l ≤ (T+6)*6*(pairs l + l + p) + 36*(l*m)) : False := by
  have pair : 2 * pairs l + l ≤ l*l := by
    have x : 2*pairs l ≤ l*(l-1) := by unfold pairs; omega
    have y : l*(l-1)+l = l*l := by
      rw [← Nat.mul_succ,show (l-1).succ = l by omega]
    omega
  have a := Rat.natCast_le_natCast.mpr h
  have b := Rat.natCast_le_natCast.mpr pair
  have c := Rat.natCast_le_natCast.mpr hm
  have d := Rat.natCast_le_natCast.mpr hp
  have e := Rat.natCast_le_natCast.mpr hsave
  have g := congrArg (fun s : ℕ => (s : Rat)) hT
  have f := Rat.natCast_le_natCast.mpr hu
  have j := Rat.natCast_le_natCast.mpr hn
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at a b c d e f g j
  have eq : (T : Rat) = 4*n-4 := by grind
  have pos : 0 ≤ (T : Rat) + 6 := by have := Rat.natCast_nonneg (a:=T); grind
  have ml : 0 ≤ (l : Rat) := Rat.natCast_nonneg
  have cl := Rat.mul_le_mul_of_nonneg_left c ml
  have bl := Rat.mul_le_mul_of_nonneg_left b pos
  by_cases h8 : l = 8
  · subst l
    have sav := Rat.mul_le_mul_of_nonneg_left e pos
    rw [eq] at sav
    have strict := eight n j
    unfold P at strict
    rw [eq] at a bl cl
    grind
  · have lo : 10 ≤ (l : Rat) := Rat.natCast_le_natCast.mpr (show 10 ≤ l by omega)
    have strict := lower n l j lo (by grind)
    have pm : (p : Rat) + l ≤ T + 1 := by grind
    have cp := Rat.mul_le_mul_of_nonneg_left pm pos
    rw [eq] at cp
    unfold P at strict
    rw [eq] at a bl cl
    grind

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {n T : ℕ}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

lemma seed (ht : tight G S T) (hT : 196 ≤ T) (hs : #S ≤ T+1) :
    Occurs G S 8 := by
  let H := G.induce (S : Set V)
  have ne : (univ : Finset ↥S).Nonempty := by
    obtain ⟨x,hx⟩ := ht.1
    exact ⟨⟨x,hx⟩, mem_univ _⟩
  obtain ⟨v,hv,md⟩ := exists_min_image univ (d H univ) ne
  have dv : d H univ v = d G S v.val := by
    rw [← degree_in G S v]
    change d H univ v = H.degree v
    simp [d,N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have vv := tight_min G ht (by omega) v.val v.property
  have sz : #(univ : Finset ↥S) ≤ 6 * d H univ v := by
    rw [card_univ,Fintype.card_coe,dv]; omega
  exact (occurs_iff_induce G (by decide : 2 ≤ 8)).mpr
    (Eight.seed (G:=H) hv (by omega) md sz)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem large_dense (ht : tight G S T) (hn : 50 ≤ n) (he : n % 2 = 0)
    (eq : T+4 = 4*n) (hs : #S ≤ T+1) : Occurs G S n := by
  by_contra no
  have st := seed ht (by omega) hs
  obtain ⟨l,hl,hu,hle,cyc,avoid⟩ :=
    two_step_gap (Occurs G S) (by omega : 8 < n) (by omega) st no
  obtain ⟨f,fi,fm,fe⟩ := cyc
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact fm _
  have hC : #C = l := by simp [C,card_image_of_injective _ fi]
  have cycle : Occurs G C l := ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i),fe⟩
  have h := charge_delete G ht (by omega) (by omega) hC sub cycle avoid (by omega)
  have s := positive_saving G ht (by omega) hs (by omega) (by omega) hC sub cycle avoid
  have card := card_sdiff_add_card_eq_card sub
  exact numeric hn hl (by omega) hu eq (by omega) (card_le_card (filter_subset ..)) s h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ramsey_even_large (n : ℕ) (hn : 50 ≤ n) (he : n % 2 = 0) :
    RamseyCycle n (4*n-3) := by
  intro c
  let m := 4*n-3
  let T := m - 1
  have em : m = T+1 := by unfold T m; omega
  have eq : T+4 = 4*n := by omega
  have pos : 0 < m.choose 2 := Nat.choose_pos (by omega)
  obtain ⟨k,hk⟩ := exists_colour_above (m:=m) c (B:=(m.choose 2 - 1)/3) (by omega)
  let H := c.colourGraph k
  have card : #(univ : Finset (Vertex m)) = m := by simp
  have edge : edges H univ = H.edgeFinset.card := by
    have hs := hand H univ
    have dU (x : Vertex m) : d H univ x = H.degree x := by
      simp [d,N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
    simp only [dU,SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
    omega
  have den : T * #(univ : Finset (Vertex m)) ≤ 6 * edges H univ := by
    rw [card,edge,Nat.mul_comm T]
    change (m.choose 2 - 1) / 3 < H.edgeFinset.card at hk
    rw [Nat.choose_two_right] at hk
    have even : m * T % 2 = 0 := by
      have h : T = 2 * (2*n-2) := by omega
      rw [h,← Nat.mul_assoc,Nat.mul_comm m 2,Nat.mul_assoc,Nat.mul_mod_right]
    change (m * T / 2 - 1) / 3 < H.edgeFinset.card at hk
    omega
  obtain ⟨S,sub,ht⟩ := minimal H (card_pos.mp (by omega)) den
  have sz := card_le_card sub
  obtain ⟨f,fi,_,fe⟩ := large_dense ht hn he eq (by omega)
  exact ⟨f,k,fun _ _ e => fi e,fun i => (fe i).2⟩

end Erdos556.EvenCore
end

-- EvenMidArithmetic
section
namespace Erdos556.Mid
open Levels

def lookup (code i : Nat) := (code >>> (14*i)) % 16384

def toll (l m t b j : Nat) :=
  l*m + t*(b-1-t) + t*max t (m-(if b=1 then 0 else 1)-j-t)

def raw (l m b j : Nat) :=
  m + (min (l/2) (l+1-b) - 1)*j + (b-1)

def profile (l m t k : Nat) :=
  allTo (fun b => if b = 1 ∨ l/2 < b then
    allTo (fun j => decide (m < (if b=1 then 0 else 1)+j ∨
      raw l m b j ≤ k ∨ toll l m t b j < (t+1)*(k+1))) m else true) l

def coarse (l m t : Nat) :=
  l*m + t*(l-1-t) + t*max t (m-t)

-- P(u) = lookup code uの上界を、mの値ごとに一度だけ検証する。
-- 先頭の192項は既存の表で、192+m番目は傾きqに対する切片の上界。
def auditPrefix (code m : Nat) : Bool :=
  let q := lookup code m / m
  allTo (fun u => decide (lookup code u ≤ u + (lookup code m - m) ∧
    lookup code u ≤ q * u + lookup code (192 + m) ∧
    lookup code u ≤ (q + 1) * u)) m

def shortBound (code m t k M l : Nat) : Bool :=
  decide (pairs l + (lookup code m - m) + 2*m ≤ lookup code M ∧
    pairs l - (l-4) + (if t = lookup code m / m then lookup code (192 + m) else 0) +
      t*m + k ≤ lookup code M)

set_option maxHeartbeats 1000000 in
theorem shortBound_sound {code m t k M l : Nat}
    (prefixOk : auditPrefix code m = true)
    (ht : lookup code m / m ≤ t)
    (chk : shortBound code m t k M l = true)
    {u : Nat} (hu : u ≤ m) :
    pairs l + lookup code u + 2*m - u ≤ lookup code M ∧
      pairs l - (l-4) + lookup code u + t*(m-u) + k ≤ lookup code M := by
  unfold auditPrefix at prefixOk
  have h := extract prefixOk hu
  rw [decide_eq_true_eq] at h
  simp only [shortBound, decide_eq_true_eq] at chk
  have upper : lookup code u ≤ t*u +
      (if t = lookup code m / m then lookup code (192 + m) else 0) := by
    split
    · rename_i he
      rw [he]
      exact h.2.1
    · rename_i he
      rw [Nat.add_zero]
      exact h.2.2.trans (Nat.mul_le_mul_right u (by omega))
  have mul : t*u + t*(m-u) = t*m := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hu]
  omega

def opt (code aux M l : Nat) :=
  let m := M-l
  let entry := lookup aux (M*8+l/2-3)
  let t := max (l/2-1) (lookup code m / m) + entry%2
  let k := if aux=0 then coarse l m t / (t+1) else entry/2
  decide (l/2 ≤ t+1) &&
  (decide (coarse l m t < (t+1)*(k+1)) || profile l m t k) &&
  decide (pairs l + lookup code (m-1) + l + m - 1 ≤ lookup code M) &&
  shortBound code m t k M l

def row (n code aux M : Nat) :=
  let e := lookup code M + 1
  auditPrefix code M && (decide (pairs M ≤ lookup code M) ||
    (decide (4*M*e + 2*(M-1)*M*M < 4*e*e) &&
      allTo (fun h => if 3 ≤ h ∧ 2*h ≤ M ∧ 2*h+2 ≤ n then opt code aux M (2*h)
        else true) (n/2)))

def certificate (n code aux : Nat) := allTo (row n code aux) (4*n-3)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem base_sound {M E p : Nat}
    (cap : 4*M*(p+1)+2*(M-1)*M*M < 4*(p+1)*(p+1))
    (bound : 4*E*E ≤ 4*M*E + 2*(M-1)*M*M) : E ≤ p := by
  apply Nat.le_of_not_gt; intro h
  have hp : p+1 ≤ E := by omega
  have lhs : 4*M < 4*(p+1) := Nat.lt_of_mul_lt_mul_right
    (show 4*M*(p+1) < 4*(p+1)*(p+1) by omega)
  have step := Nat.mul_le_mul_right (E-(p+1)) (Nat.le_of_lt lhs)
  rw [Nat.mul_sub,Nat.mul_sub] at step
  have m1 := Nat.mul_le_mul_left (4*M) hp
  have m2 := Nat.mul_le_mul_left (4*(p+1)) hp
  have m3 := Nat.mul_le_mul_right E (Nat.mul_le_mul_left 4 hp)
  omega

structure Contact (l m A K b j t : Nat) : Prop where
  select : b = 1 ∨ l/2 < b
  top : b ≤ l
  other : (if b=1 then 0 else 1)+j ≤ m
  rawBound : A ≤ raw l m b j
  weighted : (t+1)*A ≤ toll l m t b j + (t+1)*K
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem contact_sound {l m A K b j t k : Nat} (c : Contact l m A K b j t)
    (chk : coarse l m t < (t+1)*(k+1) ∨ profile l m t k = true) :
    A ≤ k+K := by
  have ht : A ≤ raw l m b j := c.rawBound
  suffices A ≤ k ∨ toll l m t b j < (t+1)*(k+1) by
    rcases this with h|h
    · omega
    · have h1 := c.weighted
      have h2 : (t+1)*A < (t+1)*(k+1+K) := by rw [Nat.mul_add];omega
      have := Nat.lt_of_mul_lt_mul_left h2
      omega
  rcases chk with h|h
  · right
    apply Nat.lt_of_le_of_lt _ h
    unfold toll coarse
    have := c.top
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
      (Nat.mul_le_mul_left _ (by omega))
  · have e := extract h c.top
    rw [if_pos c.select] at e
    have u := c.other
    have h' := extract e (show j ≤ m by omega)
    rw [decide_eq_true_eq] at h'
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem opt_sound {code aux M l E : Nat}
    (ok : opt code aux M l = true)
    (prefixOk : auditPrefix code (M-l) = true)
    (branches : let p := lookup code
                let m := M-l
                E ≤ pairs l + p (m-1) + l + m - 1 ∨
                (∃ i ≤ m, E ≤ pairs l + p i + 2*m - i) ∨
                (∀ t, l/2 ≤ t+1 → ∃ u ≤ m, ∃ A K b j,
                    Contact l m A K b j t ∧ E + K ≤ pairs l - (l-4) + p u + t*(m-u) + A)) :
    E ≤ lookup code M := by
  simp only [opt,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨ht,ok⟩,hnear⟩,us⟩ := ok
  have huBound := @shortBound_sound _ _ _ _ _ _ prefixOk
    (le_trans (le_max_right _ _) (Nat.le_add_right _ _)) us
  rcases branches with e|⟨i,hi,e⟩|e
  · omega
  · have h := (huBound hi).1
    omega
  · obtain ⟨u,hu,A,K,b,j,ct,h⟩ := e _ ht
    have h1 := (huBound hu).2
    have h2 := contact_sound ct ok
    omega
def code14 : Nat := 119392391168276231077735384683078523850112595764537756799296093207848180392043203775986805319914603493091812255876636140396957522273733628830717665162430786070690546536843419237220036171777904505437280506502294508067812123920042954674897246148249358860539032334890734532721180349345077978200404591038199528298600048239602221342987431531427115602768389214529968142033956410390358678337523172413227295885551361710211707804866513585614051422723249343180929104257914043941689930798682179728277830026235626256524045244280720828431804318739044279037084722884459540652721972332667325080306749803559499980069065165761622969528685431239371234107493083412434623324921348987555856137568694248708575381175106847238019166614848272578837417705121889798850386041890801835827471576221564654060923211584339150098163550037497031036336147249879440699581740535754282759469777228474735626114425702200035642304742385538136874803929387166257651120649669617591852272037412437307179058760826994322008025500616981863418788755289618074563559864057445554201821184
def aux14 : Nat := 59902926018337364498334051401861989098127371708129527527104625676450890778984052381617157537282673740661324054098665863081987667820039321039199937279110059605625812142776134615134975529802213071788870690315813840846400387843475955672987043863522781952043765384478244239809245912074203152376198640631136425023406285345556323439904959986580499845777322853206266257905599332389064972686623591931715760453619417282329783300316921614621083004010171117000292163256477645071616854481485248971438798055783217918875122610710611054037991069054919695856948702103341356913699839287970386099594427995561589907839329550040654389844654555434572699927493861039669026396258433361139454948507486242083442016048221432132050618947956674505804756977738914642894418424417063413316863726173835288260431537024708037424485850114700072767325362079448578885143092832172062179893529231973387264274175925878182869933923423005452722723061966322158660774634271883737293388075242578730325382636560101897054805452000897798138704427890150264739442912333273077230090202513245758748918857732239577751632706114621697291177871546163275125711182254619949644371927952913000216854985586658716394054685408456440092697632814246050577638967936219232313315098821794947420951249988792356515468918543135209210347896174219047625750914577894032423846407404218812609740719992614826772452057085211598282899827949737112278800087666240914714424860156278316426540856503479072464992215024058329599181461916837727339407774517398575830154472471001043275210360397383667401871550130279442074519470633296822086109264233164720313674575781723782921993133765898523569607327738661998011281177176374175197397701819391905509570285959810643148520531810395249886266952494881983457071886667721427882840563457576286760414106137266029862589294369775493242958083138143649792
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_0 : allTo (row 14 code14 aux14) 0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_1 : allTo (row 14 code14 aux14) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_0⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_2 : allTo (row 14 code14 aux14) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_1⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_3 : allTo (row 14 code14 aux14) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_4 : allTo (row 14 code14 aux14) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_3⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_5 : allTo (row 14 code14 aux14) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_4⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_6 : allTo (row 14 code14 aux14) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_5⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_7 : allTo (row 14 code14 aux14) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_6⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_8 : allTo (row 14 code14 aux14) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_7⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_9 : allTo (row 14 code14 aux14) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_8⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_10 : allTo (row 14 code14 aux14) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_9⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_11 : allTo (row 14 code14 aux14) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_10⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_12 : allTo (row 14 code14 aux14) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_11⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_13 : allTo (row 14 code14 aux14) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_12⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_14 : allTo (row 14 code14 aux14) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_13⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_15 : allTo (row 14 code14 aux14) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_14⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_16 : allTo (row 14 code14 aux14) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_15⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_17 : allTo (row 14 code14 aux14) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_16⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_18 : allTo (row 14 code14 aux14) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_17⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_19 : allTo (row 14 code14 aux14) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_18⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_20 : allTo (row 14 code14 aux14) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_19⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_21 : allTo (row 14 code14 aux14) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_20⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_22 : allTo (row 14 code14 aux14) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_21⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_23 : allTo (row 14 code14 aux14) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_22⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_24 : allTo (row 14 code14 aux14) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_23⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_25 : allTo (row 14 code14 aux14) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_24⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_26 : allTo (row 14 code14 aux14) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_25⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_27 : allTo (row 14 code14 aux14) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_26⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_28 : allTo (row 14 code14 aux14) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_27⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_29 : allTo (row 14 code14 aux14) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_28⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_30 : allTo (row 14 code14 aux14) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_29⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_31 : allTo (row 14 code14 aux14) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_30⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_32 : allTo (row 14 code14 aux14) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_31⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_33 : allTo (row 14 code14 aux14) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_32⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_34 : allTo (row 14 code14 aux14) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_33⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_35 : allTo (row 14 code14 aux14) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_34⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_36 : allTo (row 14 code14 aux14) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_35⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_37 : allTo (row 14 code14 aux14) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_36⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_38 : allTo (row 14 code14 aux14) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_37⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_39 : allTo (row 14 code14 aux14) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_38⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_40 : allTo (row 14 code14 aux14) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_39⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_41 : allTo (row 14 code14 aux14) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_40⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_42 : allTo (row 14 code14 aux14) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_41⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_43 : allTo (row 14 code14 aux14) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_42⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_44 : allTo (row 14 code14 aux14) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_43⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_45 : allTo (row 14 code14 aux14) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_44⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_46 : allTo (row 14 code14 aux14) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_45⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_47 : allTo (row 14 code14 aux14) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_46⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_48 : allTo (row 14 code14 aux14) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_47⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_49 : allTo (row 14 code14 aux14) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_48⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_50 : allTo (row 14 code14 aux14) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_49⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_51 : allTo (row 14 code14 aux14) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_50⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_52 : allTo (row 14 code14 aux14) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_51⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14_53 : allTo (row 14 code14 aux14) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert14_52⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert14 : certificate 14 code14 aux14 = true := cert14_53
def code16 : Nat := 761617894584654002317373370934282979185388240031830677420494937493605009136753241177689675753754607918964287519319072504606131610139368737952590657263100013808601607759102476906393761072081955745390299951599201732266581570740698222714945795612457405692600649607063869112232919824479087147668750657566079987610337422369769887184912164057390241008505859349143160675332163082489984508162390252041137463570130492775912806252012738124223919979121287474747185092299545545561975183755866827598429350248390927366679847510689584862872354213301480646549328394142686931751083715046726380006219050551271212549563028658782323010008460473854288246224793095590333301461544643698277222515638571968197192941026154421297437445279027498483529677900098589691727738289146553475693638433611288307821973707219724863954241067767666479805450142222524965573493931998886563205310943912057225670377465786629204774908793525647553997275685169517690873571246164336028388167390548834772318411325488347531486136382700626256531262537398497343132853772159895091159959088996086108386097583871035906719744
def aux16 : Nat := 618446447875949897543763906342147375689494545066506025328078722216279919374009267817324231198128170721054530237470025810096931933046750174157947544266426722670227592895461336591084184952543081163780235095651780934292947349860124391605747887698996127083503165782695598790845791445962030973185270041664213929358133137167583601722526636222435786269083570336770843049112479574824533157814533763185832390873798044745542363548616453037578861065361036657700918047624364561995802530535681412739813857164608354982535435936959752915927787207583483073179070775440148643516342058278667867749894493711781564083492770654385140444045373446784309737670823652359206092729455752743972454947368008234197484183210348697692072184846649922919005902054019514559769934869077188882657377219307238736902361641879105158095193932776129179261357589686281562341956893111125107492776497820919819333391415727586175057448834402211194799661750445882258891586584953331657272773405163072268598272391300939032374242334061787282270116202910911486482243186717498462053007027357932244634895282235461816060898657666756884321229526175188522050252880106414875853933659717093473877583487733003900214720768840471153408697785531651315448050654825642902212218834401264678356755086761883949832455140002930863440831776703942805506412858439969663889057240072389330403191254938843842346862512315434590268850099685443192341527661888684844149437611259333509797380859554633705656022968445626952077070529488124948942372620113035667850335913601839609303615251736019882528702680177937164919978652018549034907952723912780577778299635170608523033457823286153818654483589845211698079865010018813937859422284554717987037840303263068386138306975753111688767112773586250357533665517047816829374484617199622658437926293384175094706783602562317071337224294787669158198655784151692162479574130580491368887622244476399042017103335470882142884509689904793304202028673444230477557502832737824290598897820180126636770034145738462542813726162762019297304911680972897844204221369570978703562001702374969212896167361113637643927294375422557471899648
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_0 : allTo (row 16 code16 aux16) 0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_1 : allTo (row 16 code16 aux16) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_0⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_2 : allTo (row 16 code16 aux16) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_1⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_3 : allTo (row 16 code16 aux16) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_4 : allTo (row 16 code16 aux16) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_3⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_5 : allTo (row 16 code16 aux16) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_4⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_6 : allTo (row 16 code16 aux16) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_5⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_7 : allTo (row 16 code16 aux16) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_6⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_8 : allTo (row 16 code16 aux16) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_7⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_9 : allTo (row 16 code16 aux16) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_8⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_10 : allTo (row 16 code16 aux16) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_9⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_11 : allTo (row 16 code16 aux16) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_10⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_12 : allTo (row 16 code16 aux16) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_11⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_13 : allTo (row 16 code16 aux16) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_12⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_14 : allTo (row 16 code16 aux16) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_13⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_15 : allTo (row 16 code16 aux16) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_14⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_16 : allTo (row 16 code16 aux16) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_15⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_17 : allTo (row 16 code16 aux16) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_16⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_18 : allTo (row 16 code16 aux16) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_17⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_19 : allTo (row 16 code16 aux16) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_18⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_20 : allTo (row 16 code16 aux16) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_19⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_21 : allTo (row 16 code16 aux16) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_20⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_22 : allTo (row 16 code16 aux16) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_21⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_23 : allTo (row 16 code16 aux16) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_22⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_24 : allTo (row 16 code16 aux16) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_23⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_25 : allTo (row 16 code16 aux16) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_24⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_26 : allTo (row 16 code16 aux16) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_25⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_27 : allTo (row 16 code16 aux16) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_26⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_28 : allTo (row 16 code16 aux16) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_27⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_29 : allTo (row 16 code16 aux16) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_28⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_30 : allTo (row 16 code16 aux16) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_29⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_31 : allTo (row 16 code16 aux16) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_30⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_32 : allTo (row 16 code16 aux16) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_31⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_33 : allTo (row 16 code16 aux16) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_32⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_34 : allTo (row 16 code16 aux16) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_33⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_35 : allTo (row 16 code16 aux16) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_34⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_36 : allTo (row 16 code16 aux16) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_35⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_37 : allTo (row 16 code16 aux16) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_36⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_38 : allTo (row 16 code16 aux16) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_37⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_39 : allTo (row 16 code16 aux16) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_38⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_40 : allTo (row 16 code16 aux16) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_39⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_41 : allTo (row 16 code16 aux16) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_40⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_42 : allTo (row 16 code16 aux16) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_41⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_43 : allTo (row 16 code16 aux16) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_42⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_44 : allTo (row 16 code16 aux16) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_43⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_45 : allTo (row 16 code16 aux16) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_44⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_46 : allTo (row 16 code16 aux16) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_45⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_47 : allTo (row 16 code16 aux16) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_46⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_48 : allTo (row 16 code16 aux16) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_47⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_49 : allTo (row 16 code16 aux16) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_48⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_50 : allTo (row 16 code16 aux16) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_49⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_51 : allTo (row 16 code16 aux16) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_50⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_52 : allTo (row 16 code16 aux16) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_51⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_53 : allTo (row 16 code16 aux16) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_52⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_54 : allTo (row 16 code16 aux16) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_53⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_55 : allTo (row 16 code16 aux16) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_54⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_56 : allTo (row 16 code16 aux16) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_55⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_57 : allTo (row 16 code16 aux16) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_56⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_58 : allTo (row 16 code16 aux16) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_57⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_59 : allTo (row 16 code16 aux16) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_58⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_60 : allTo (row 16 code16 aux16) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_59⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16_61 : allTo (row 16 code16 aux16) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert16_60⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert16 : certificate 16 code16 aux16 = true := cert16_61
def code18 : Nat := 1195533586473769365977473680601446273258471916942713512734934426564184905631386862360332203969164300566353882619716827517024771339898981215547088058946725437682680314708579480835756545318629143348541030030833114540053370763678988926780421416834893827302416598614016006047983110794903916297896924998589275962138927683778558978100959527764795629464834705312486956584466014156070585456379646980687846948241320074781483470000109260867755283886710572322078241449101741861323021547276266304956630005533218018015408171276910238520505927257391460303232572021407658283009132875689553717014148638889528554947669239291686730978288080552563453073649205487294298513647836908170697158973944154876130547237025677545446635141590585915906659481851230292699679653285615569496267243578918382649274918798450640097400099819980188941456030459174464442817485559920291254841959378052988839759515743050061742570109390434245389523698346233770925040693893387358620701153896971908969442443707234040360336892912645589536158833589514171338435377443892221914082673909161036115702271616758763738096828558141585405372994557090071576576
def aux18 : Nat := 0
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_0 : allTo (row 18 code18 aux18) 0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_1 : allTo (row 18 code18 aux18) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_0⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_2 : allTo (row 18 code18 aux18) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_1⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_3 : allTo (row 18 code18 aux18) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_4 : allTo (row 18 code18 aux18) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_3⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_5 : allTo (row 18 code18 aux18) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_4⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_6 : allTo (row 18 code18 aux18) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_5⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_7 : allTo (row 18 code18 aux18) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_6⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_8 : allTo (row 18 code18 aux18) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_7⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_9 : allTo (row 18 code18 aux18) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_8⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_10 : allTo (row 18 code18 aux18) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_9⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_11 : allTo (row 18 code18 aux18) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_10⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_12 : allTo (row 18 code18 aux18) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_11⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_13 : allTo (row 18 code18 aux18) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_12⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_14 : allTo (row 18 code18 aux18) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_13⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_15 : allTo (row 18 code18 aux18) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_14⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_16 : allTo (row 18 code18 aux18) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_15⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_17 : allTo (row 18 code18 aux18) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_16⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_18 : allTo (row 18 code18 aux18) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_17⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_19 : allTo (row 18 code18 aux18) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_18⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_20 : allTo (row 18 code18 aux18) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_19⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_21 : allTo (row 18 code18 aux18) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_20⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_22 : allTo (row 18 code18 aux18) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_21⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_23 : allTo (row 18 code18 aux18) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_22⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_24 : allTo (row 18 code18 aux18) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_23⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_25 : allTo (row 18 code18 aux18) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_24⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_26 : allTo (row 18 code18 aux18) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_25⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_27 : allTo (row 18 code18 aux18) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_26⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_28 : allTo (row 18 code18 aux18) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_27⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_29 : allTo (row 18 code18 aux18) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_28⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_30 : allTo (row 18 code18 aux18) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_29⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_31 : allTo (row 18 code18 aux18) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_30⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_32 : allTo (row 18 code18 aux18) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_31⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_33 : allTo (row 18 code18 aux18) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_32⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_34 : allTo (row 18 code18 aux18) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_33⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_35 : allTo (row 18 code18 aux18) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_34⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_36 : allTo (row 18 code18 aux18) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_35⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_37 : allTo (row 18 code18 aux18) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_36⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_38 : allTo (row 18 code18 aux18) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_37⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_39 : allTo (row 18 code18 aux18) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_38⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_40 : allTo (row 18 code18 aux18) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_39⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_41 : allTo (row 18 code18 aux18) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_40⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_42 : allTo (row 18 code18 aux18) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_41⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_43 : allTo (row 18 code18 aux18) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_42⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_44 : allTo (row 18 code18 aux18) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_43⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_45 : allTo (row 18 code18 aux18) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_44⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_46 : allTo (row 18 code18 aux18) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_45⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_47 : allTo (row 18 code18 aux18) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_46⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_48 : allTo (row 18 code18 aux18) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_47⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_49 : allTo (row 18 code18 aux18) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_48⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_50 : allTo (row 18 code18 aux18) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_49⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_51 : allTo (row 18 code18 aux18) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_50⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_52 : allTo (row 18 code18 aux18) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_51⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_53 : allTo (row 18 code18 aux18) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_52⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_54 : allTo (row 18 code18 aux18) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_53⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_55 : allTo (row 18 code18 aux18) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_54⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_56 : allTo (row 18 code18 aux18) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_55⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_57 : allTo (row 18 code18 aux18) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_56⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_58 : allTo (row 18 code18 aux18) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_57⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_59 : allTo (row 18 code18 aux18) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_58⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_60 : allTo (row 18 code18 aux18) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_59⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_61 : allTo (row 18 code18 aux18) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_60⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_62 : allTo (row 18 code18 aux18) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_61⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_63 : allTo (row 18 code18 aux18) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_62⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_64 : allTo (row 18 code18 aux18) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_63⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_65 : allTo (row 18 code18 aux18) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_64⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_66 : allTo (row 18 code18 aux18) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_65⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_67 : allTo (row 18 code18 aux18) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_66⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_68 : allTo (row 18 code18 aux18) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_67⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18_69 : allTo (row 18 code18 aux18) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert18_68⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert18 : certificate 18 code18 aux18 = true := cert18_69
def code20 : Nat := 7162689670835452367882599378071442250504450046469723868155894066242724618819800642587575191120158927846199130172059335292769909992698893042804099197906928763171235199591269185153361825107342292503292287322649377890639703778399283662239593117094706135284454895310379226763172852971956513254964439601043494482502641350255254542201437924727424996177975531086789133698106325810155763668094378296208565412375296143152125908902485432182891927700710293551683506620753829684201753104275718640805548539962246036082910785526427673420857067077427855379625824250510686727953028771910513934332484720864760946854041535059273072784576012452175516340975059089372736748803184264326672741051690559556363305098423294975690459903720943335804290880165759364587477226862268880306083414923758204958874834657875031992021357981848128328031625969898304645866320624179371903894820014950796031578400614783326833940474574514176743413859167838299200130182645475011994769916078445638830325713855190451858451878044634818814319771160509488612379399226529667797952090878694407797230689368967239173116803390290182478033243049300407421946632946207024777910277858243117056
def aux20 : Nat := 0
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_0 : allTo (row 20 code20 aux20) 0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_1 : allTo (row 20 code20 aux20) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_0⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_2 : allTo (row 20 code20 aux20) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_1⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_3 : allTo (row 20 code20 aux20) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_4 : allTo (row 20 code20 aux20) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_3⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_5 : allTo (row 20 code20 aux20) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_4⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_6 : allTo (row 20 code20 aux20) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_5⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_7 : allTo (row 20 code20 aux20) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_6⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_8 : allTo (row 20 code20 aux20) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_7⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_9 : allTo (row 20 code20 aux20) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_8⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_10 : allTo (row 20 code20 aux20) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_9⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_11 : allTo (row 20 code20 aux20) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_10⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_12 : allTo (row 20 code20 aux20) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_11⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_13 : allTo (row 20 code20 aux20) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_12⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_14 : allTo (row 20 code20 aux20) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_13⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_15 : allTo (row 20 code20 aux20) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_14⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_16 : allTo (row 20 code20 aux20) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_15⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_17 : allTo (row 20 code20 aux20) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_16⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_18 : allTo (row 20 code20 aux20) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_17⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_19 : allTo (row 20 code20 aux20) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_18⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_20 : allTo (row 20 code20 aux20) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_19⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_21 : allTo (row 20 code20 aux20) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_20⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_22 : allTo (row 20 code20 aux20) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_21⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_23 : allTo (row 20 code20 aux20) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_22⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_24 : allTo (row 20 code20 aux20) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_23⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_25 : allTo (row 20 code20 aux20) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_24⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_26 : allTo (row 20 code20 aux20) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_25⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_27 : allTo (row 20 code20 aux20) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_26⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_28 : allTo (row 20 code20 aux20) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_27⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_29 : allTo (row 20 code20 aux20) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_28⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_30 : allTo (row 20 code20 aux20) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_29⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_31 : allTo (row 20 code20 aux20) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_30⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_32 : allTo (row 20 code20 aux20) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_31⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_33 : allTo (row 20 code20 aux20) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_32⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_34 : allTo (row 20 code20 aux20) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_33⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_35 : allTo (row 20 code20 aux20) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_34⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_36 : allTo (row 20 code20 aux20) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_35⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_37 : allTo (row 20 code20 aux20) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_36⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_38 : allTo (row 20 code20 aux20) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_37⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_39 : allTo (row 20 code20 aux20) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_38⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_40 : allTo (row 20 code20 aux20) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_39⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_41 : allTo (row 20 code20 aux20) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_40⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_42 : allTo (row 20 code20 aux20) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_41⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_43 : allTo (row 20 code20 aux20) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_42⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_44 : allTo (row 20 code20 aux20) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_43⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_45 : allTo (row 20 code20 aux20) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_44⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_46 : allTo (row 20 code20 aux20) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_45⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_47 : allTo (row 20 code20 aux20) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_46⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_48 : allTo (row 20 code20 aux20) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_47⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_49 : allTo (row 20 code20 aux20) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_48⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_50 : allTo (row 20 code20 aux20) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_49⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_51 : allTo (row 20 code20 aux20) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_50⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_52 : allTo (row 20 code20 aux20) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_51⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_53 : allTo (row 20 code20 aux20) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_52⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_54 : allTo (row 20 code20 aux20) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_53⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_55 : allTo (row 20 code20 aux20) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_54⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_56 : allTo (row 20 code20 aux20) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_55⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_57 : allTo (row 20 code20 aux20) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_56⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_58 : allTo (row 20 code20 aux20) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_57⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_59 : allTo (row 20 code20 aux20) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_58⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_60 : allTo (row 20 code20 aux20) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_59⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_61 : allTo (row 20 code20 aux20) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_60⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_62 : allTo (row 20 code20 aux20) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_61⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_63 : allTo (row 20 code20 aux20) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_62⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_64 : allTo (row 20 code20 aux20) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_63⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_65 : allTo (row 20 code20 aux20) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_64⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_66 : allTo (row 20 code20 aux20) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_65⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_67 : allTo (row 20 code20 aux20) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_66⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_68 : allTo (row 20 code20 aux20) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_67⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_69 : allTo (row 20 code20 aux20) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_68⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_70 : allTo (row 20 code20 aux20) 70 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_69⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_71 : allTo (row 20 code20 aux20) 71 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_70⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_72 : allTo (row 20 code20 aux20) 72 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_71⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_73 : allTo (row 20 code20 aux20) 73 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_72⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_74 : allTo (row 20 code20 aux20) 74 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_73⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_75 : allTo (row 20 code20 aux20) 75 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_74⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_76 : allTo (row 20 code20 aux20) 76 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_75⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20_77 : allTo (row 20 code20 aux20) 77 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert20_76⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert20 : certificate 20 code20 aux20 = true := cert20_77
def code24 : Nat := 296093569449376005576766830857077122791679148068601688157878916917304703700854936247158250980965026988401105642022268492460576576812266545852529675851536940113620921636835447595270317478875816116025740827398393463135622943110178869884521504372787843809250871659704407819915389225354087002555289684430555891417116256699538893565782169263143620693744916068496064166043338678430085674111223977406812525084147360050086936009296823498833177024869783591920125058809916488843581742212754613144184224340201144324712578177336747366956210025625603944036341033341143712621863025515560597981709643404339540369348005331863280810030073186353614859246610143392171679850225302019514986648187834366726463989281996931347569763128427407583085176160467117207897693374517229857342739784956796602269230073968316838008700012137617873586062618003993819187201356657109887756547459354183530735219797303571983568683994429304832638592348814794468092933064513799338374332362280398850574956445801972149930685297078172211641889016824095829631397481976575730240684008984219099687646774934549092355250855750602089308879987142986668282956856978978022560512485833021962976268557868375303522297074906350072359622625296507134833216727285760
def aux24 : Nat := 0
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_0 : allTo (row 24 code24 aux24) 0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_1 : allTo (row 24 code24 aux24) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_0⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_2 : allTo (row 24 code24 aux24) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_1⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_3 : allTo (row 24 code24 aux24) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_4 : allTo (row 24 code24 aux24) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_3⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_5 : allTo (row 24 code24 aux24) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_4⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_6 : allTo (row 24 code24 aux24) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_5⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_7 : allTo (row 24 code24 aux24) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_6⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_8 : allTo (row 24 code24 aux24) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_7⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_9 : allTo (row 24 code24 aux24) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_8⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_10 : allTo (row 24 code24 aux24) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_9⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_11 : allTo (row 24 code24 aux24) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_10⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_12 : allTo (row 24 code24 aux24) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_11⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_13 : allTo (row 24 code24 aux24) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_12⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_14 : allTo (row 24 code24 aux24) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_13⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_15 : allTo (row 24 code24 aux24) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_14⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_16 : allTo (row 24 code24 aux24) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_15⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_17 : allTo (row 24 code24 aux24) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_16⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_18 : allTo (row 24 code24 aux24) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_17⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_19 : allTo (row 24 code24 aux24) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_18⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_20 : allTo (row 24 code24 aux24) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_19⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_21 : allTo (row 24 code24 aux24) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_20⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_22 : allTo (row 24 code24 aux24) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_21⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_23 : allTo (row 24 code24 aux24) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_22⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_24 : allTo (row 24 code24 aux24) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_23⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_25 : allTo (row 24 code24 aux24) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_24⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_26 : allTo (row 24 code24 aux24) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_25⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_27 : allTo (row 24 code24 aux24) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_26⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_28 : allTo (row 24 code24 aux24) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_27⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_29 : allTo (row 24 code24 aux24) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_28⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_30 : allTo (row 24 code24 aux24) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_29⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_31 : allTo (row 24 code24 aux24) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_30⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_32 : allTo (row 24 code24 aux24) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_31⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_33 : allTo (row 24 code24 aux24) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_32⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_34 : allTo (row 24 code24 aux24) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_33⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_35 : allTo (row 24 code24 aux24) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_34⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_36 : allTo (row 24 code24 aux24) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_35⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_37 : allTo (row 24 code24 aux24) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_36⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_38 : allTo (row 24 code24 aux24) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_37⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_39 : allTo (row 24 code24 aux24) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_38⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_40 : allTo (row 24 code24 aux24) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_39⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_41 : allTo (row 24 code24 aux24) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_40⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_42 : allTo (row 24 code24 aux24) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_41⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_43 : allTo (row 24 code24 aux24) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_42⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_44 : allTo (row 24 code24 aux24) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_43⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_45 : allTo (row 24 code24 aux24) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_44⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_46 : allTo (row 24 code24 aux24) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_45⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_47 : allTo (row 24 code24 aux24) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_46⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_48 : allTo (row 24 code24 aux24) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_47⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_49 : allTo (row 24 code24 aux24) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_48⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_50 : allTo (row 24 code24 aux24) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_49⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_51 : allTo (row 24 code24 aux24) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_50⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_52 : allTo (row 24 code24 aux24) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_51⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_53 : allTo (row 24 code24 aux24) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_52⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_54 : allTo (row 24 code24 aux24) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_53⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_55 : allTo (row 24 code24 aux24) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_54⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_56 : allTo (row 24 code24 aux24) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_55⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_57 : allTo (row 24 code24 aux24) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_56⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_58 : allTo (row 24 code24 aux24) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_57⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_59 : allTo (row 24 code24 aux24) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_58⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_60 : allTo (row 24 code24 aux24) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_59⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_61 : allTo (row 24 code24 aux24) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_60⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_62 : allTo (row 24 code24 aux24) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_61⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_63 : allTo (row 24 code24 aux24) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_62⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_64 : allTo (row 24 code24 aux24) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_63⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_65 : allTo (row 24 code24 aux24) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_64⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_66 : allTo (row 24 code24 aux24) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_65⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_67 : allTo (row 24 code24 aux24) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_66⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_68 : allTo (row 24 code24 aux24) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_67⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_69 : allTo (row 24 code24 aux24) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_68⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_70 : allTo (row 24 code24 aux24) 70 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_69⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_71 : allTo (row 24 code24 aux24) 71 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_70⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_72 : allTo (row 24 code24 aux24) 72 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_71⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_73 : allTo (row 24 code24 aux24) 73 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_72⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_74 : allTo (row 24 code24 aux24) 74 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_73⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_75 : allTo (row 24 code24 aux24) 75 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_74⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_76 : allTo (row 24 code24 aux24) 76 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_75⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_77 : allTo (row 24 code24 aux24) 77 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_76⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_78 : allTo (row 24 code24 aux24) 78 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_77⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_79 : allTo (row 24 code24 aux24) 79 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_78⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_80 : allTo (row 24 code24 aux24) 80 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_79⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_81 : allTo (row 24 code24 aux24) 81 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_80⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_82 : allTo (row 24 code24 aux24) 82 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_81⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_83 : allTo (row 24 code24 aux24) 83 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_82⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_84 : allTo (row 24 code24 aux24) 84 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_83⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_85 : allTo (row 24 code24 aux24) 85 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_84⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_86 : allTo (row 24 code24 aux24) 86 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_85⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_87 : allTo (row 24 code24 aux24) 87 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_86⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_88 : allTo (row 24 code24 aux24) 88 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_87⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_89 : allTo (row 24 code24 aux24) 89 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_88⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_90 : allTo (row 24 code24 aux24) 90 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_89⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_91 : allTo (row 24 code24 aux24) 91 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_90⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_92 : allTo (row 24 code24 aux24) 92 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_91⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24_93 : allTo (row 24 code24 aux24) 93 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert24_92⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert24 : certificate 24 code24 aux24 = true := cert24_93
def code30 : Nat := 64876484060271833988548099286505356885430949304938767694833193277719919983924993809435487728162930759462573006458603028403606974108200681138755067613700912991055811617459385985357039225870578477824926100413559906683258677378773244371325455972696778581847154331706965167024208501515865803554334932570264021944011477752114980137044151826552699249443663015243768285264107959268592066645279785635266762035138485550581683315154711188539767418645850606149675098206948457670961589607048350918730052254188171153228633653243010342976603520126483855750069901519846690182971677165772634055532286565285742965558088226072839067402869714295378598855594524102916796119749927152979622559260544027895867251655224107473660197819482389093209684723012295390729927083381159167737687990997881812302882095107073955984672522474568745622151145541174413823964940911537802405833392967059359998019719926584708559995365868613204171526472719385480340587203607817515105360686744661836189120051689417064675102032634986121347799794820113761521770532570133121182037353202620644282983453548895299226475752279924060611793288389536150796290026033074446412558866820611262242831804056571725204036358654078073855546109128092571253965360397335541186866363960043305819622384232545282478797764421445541781397816424020509362642106085744213871296512
def aux30 : Nat := 0
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_0 : allTo (row 30 code30 aux30) 0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_1 : allTo (row 30 code30 aux30) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_0⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_2 : allTo (row 30 code30 aux30) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_1⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_3 : allTo (row 30 code30 aux30) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_4 : allTo (row 30 code30 aux30) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_3⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_5 : allTo (row 30 code30 aux30) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_4⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_6 : allTo (row 30 code30 aux30) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_5⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_7 : allTo (row 30 code30 aux30) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_6⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_8 : allTo (row 30 code30 aux30) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_7⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_9 : allTo (row 30 code30 aux30) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_8⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_10 : allTo (row 30 code30 aux30) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_9⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_11 : allTo (row 30 code30 aux30) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_10⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_12 : allTo (row 30 code30 aux30) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_11⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_13 : allTo (row 30 code30 aux30) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_12⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_14 : allTo (row 30 code30 aux30) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_13⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_15 : allTo (row 30 code30 aux30) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_14⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_16 : allTo (row 30 code30 aux30) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_15⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_17 : allTo (row 30 code30 aux30) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_16⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_18 : allTo (row 30 code30 aux30) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_17⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_19 : allTo (row 30 code30 aux30) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_18⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_20 : allTo (row 30 code30 aux30) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_19⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_21 : allTo (row 30 code30 aux30) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_20⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_22 : allTo (row 30 code30 aux30) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_21⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_23 : allTo (row 30 code30 aux30) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_22⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_24 : allTo (row 30 code30 aux30) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_23⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_25 : allTo (row 30 code30 aux30) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_24⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_26 : allTo (row 30 code30 aux30) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_25⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_27 : allTo (row 30 code30 aux30) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_26⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_28 : allTo (row 30 code30 aux30) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_27⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_29 : allTo (row 30 code30 aux30) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_28⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_30 : allTo (row 30 code30 aux30) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_29⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_31 : allTo (row 30 code30 aux30) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_30⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_32 : allTo (row 30 code30 aux30) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_31⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_33 : allTo (row 30 code30 aux30) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_32⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_34 : allTo (row 30 code30 aux30) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_33⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_35 : allTo (row 30 code30 aux30) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_34⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_36 : allTo (row 30 code30 aux30) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_35⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_37 : allTo (row 30 code30 aux30) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_36⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_38 : allTo (row 30 code30 aux30) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_37⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_39 : allTo (row 30 code30 aux30) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_38⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_40 : allTo (row 30 code30 aux30) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_39⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_41 : allTo (row 30 code30 aux30) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_40⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_42 : allTo (row 30 code30 aux30) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_41⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_43 : allTo (row 30 code30 aux30) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_42⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_44 : allTo (row 30 code30 aux30) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_43⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_45 : allTo (row 30 code30 aux30) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_44⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_46 : allTo (row 30 code30 aux30) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_45⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_47 : allTo (row 30 code30 aux30) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_46⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_48 : allTo (row 30 code30 aux30) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_47⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_49 : allTo (row 30 code30 aux30) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_48⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_50 : allTo (row 30 code30 aux30) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_49⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_51 : allTo (row 30 code30 aux30) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_50⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_52 : allTo (row 30 code30 aux30) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_51⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_53 : allTo (row 30 code30 aux30) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_52⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_54 : allTo (row 30 code30 aux30) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_53⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_55 : allTo (row 30 code30 aux30) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_54⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_56 : allTo (row 30 code30 aux30) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_55⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_57 : allTo (row 30 code30 aux30) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_56⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_58 : allTo (row 30 code30 aux30) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_57⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_59 : allTo (row 30 code30 aux30) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_58⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_60 : allTo (row 30 code30 aux30) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_59⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_61 : allTo (row 30 code30 aux30) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_60⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_62 : allTo (row 30 code30 aux30) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_61⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_63 : allTo (row 30 code30 aux30) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_62⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_64 : allTo (row 30 code30 aux30) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_63⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_65 : allTo (row 30 code30 aux30) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_64⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_66 : allTo (row 30 code30 aux30) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_65⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_67 : allTo (row 30 code30 aux30) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_66⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_68 : allTo (row 30 code30 aux30) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_67⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_69 : allTo (row 30 code30 aux30) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_68⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_70 : allTo (row 30 code30 aux30) 70 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_69⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_71 : allTo (row 30 code30 aux30) 71 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_70⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_72 : allTo (row 30 code30 aux30) 72 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_71⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_73 : allTo (row 30 code30 aux30) 73 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_72⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_74 : allTo (row 30 code30 aux30) 74 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_73⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_75 : allTo (row 30 code30 aux30) 75 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_74⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_76 : allTo (row 30 code30 aux30) 76 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_75⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_77 : allTo (row 30 code30 aux30) 77 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_76⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_78 : allTo (row 30 code30 aux30) 78 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_77⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_79 : allTo (row 30 code30 aux30) 79 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_78⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_80 : allTo (row 30 code30 aux30) 80 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_79⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_81 : allTo (row 30 code30 aux30) 81 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_80⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_82 : allTo (row 30 code30 aux30) 82 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_81⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_83 : allTo (row 30 code30 aux30) 83 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_82⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_84 : allTo (row 30 code30 aux30) 84 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_83⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_85 : allTo (row 30 code30 aux30) 85 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_84⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_86 : allTo (row 30 code30 aux30) 86 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_85⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_87 : allTo (row 30 code30 aux30) 87 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_86⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_88 : allTo (row 30 code30 aux30) 88 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_87⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_89 : allTo (row 30 code30 aux30) 89 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_88⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_90 : allTo (row 30 code30 aux30) 90 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_89⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_91 : allTo (row 30 code30 aux30) 91 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_90⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_92 : allTo (row 30 code30 aux30) 92 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_91⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_93 : allTo (row 30 code30 aux30) 93 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_92⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_94 : allTo (row 30 code30 aux30) 94 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_93⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_95 : allTo (row 30 code30 aux30) 95 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_94⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_96 : allTo (row 30 code30 aux30) 96 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_95⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_97 : allTo (row 30 code30 aux30) 97 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_96⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_98 : allTo (row 30 code30 aux30) 98 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_97⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_99 : allTo (row 30 code30 aux30) 99 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_98⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_100 : allTo (row 30 code30 aux30) 100 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_99⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_101 : allTo (row 30 code30 aux30) 101 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_100⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_102 : allTo (row 30 code30 aux30) 102 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_101⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_103 : allTo (row 30 code30 aux30) 103 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_102⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_104 : allTo (row 30 code30 aux30) 104 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_103⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_105 : allTo (row 30 code30 aux30) 105 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_104⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_106 : allTo (row 30 code30 aux30) 106 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_105⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_107 : allTo (row 30 code30 aux30) 107 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_106⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_108 : allTo (row 30 code30 aux30) 108 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_107⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_109 : allTo (row 30 code30 aux30) 109 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_108⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_110 : allTo (row 30 code30 aux30) 110 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_109⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_111 : allTo (row 30 code30 aux30) 111 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_110⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_112 : allTo (row 30 code30 aux30) 112 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_111⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_113 : allTo (row 30 code30 aux30) 113 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_112⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_114 : allTo (row 30 code30 aux30) 114 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_113⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_115 : allTo (row 30 code30 aux30) 115 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_114⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_116 : allTo (row 30 code30 aux30) 116 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_115⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30_117 : allTo (row 30 code30 aux30) 117 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert30_116⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert30 : certificate 30 code30 aux30 = true := cert30_117
def code38 : Nat := 68112465749138844526658876681823426616976082564250076626466879261985843307719144839399443541560252332006162053016294632628434204062662977028838169877211262244272602007462348891037261391290630649915731799895409189883477276406422936806360767150488293675309267267367648219787697885739316267594433348856146356162921192060798325164372931941410798013094647881866599324075925933431736343161450371985461039072926487686845565285014692033648404131208247138089580559583810124969220697571128064435325195229504846006359991923553766197224475293778724611516863667692459725715077237428675781786362161686270461956884481891374365269956717252434661840504784421619233569788316381925356426714732403268816175585950874581733888574045038980138573275504979295524500862713006987026829551032210226751276508363146659086378873930019053889185673192131781154308982043983104101439718933039098560164646369897029321110309354622046674812954177564140782762803081587273367604921399930167325808375353143877215780402968007201782511062444746524186405992147305353776803028211329194156709709838056162577306617338831432990102339962112556760780012162995221545308916669124061597724534556920823197056801138653432434907450473772897450059127940905282562120817519592746859189142727471091505794812474378594503353600555502450134551132093444569114559728940912303741036570111124550399714016658977597171617477565137072325174418772382456836819184905021579315973694804970525160518638559895224320
def aux38 : Nat := 0
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_0 : allTo (row 38 code38 aux38) 0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_1 : allTo (row 38 code38 aux38) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_0⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_2 : allTo (row 38 code38 aux38) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_1⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_3 : allTo (row 38 code38 aux38) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_4 : allTo (row 38 code38 aux38) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_3⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_5 : allTo (row 38 code38 aux38) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_4⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_6 : allTo (row 38 code38 aux38) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_5⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_7 : allTo (row 38 code38 aux38) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_6⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_8 : allTo (row 38 code38 aux38) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_7⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_9 : allTo (row 38 code38 aux38) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_8⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_10 : allTo (row 38 code38 aux38) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_9⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_11 : allTo (row 38 code38 aux38) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_10⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_12 : allTo (row 38 code38 aux38) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_11⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_13 : allTo (row 38 code38 aux38) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_12⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_14 : allTo (row 38 code38 aux38) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_13⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_15 : allTo (row 38 code38 aux38) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_14⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_16 : allTo (row 38 code38 aux38) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_15⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_17 : allTo (row 38 code38 aux38) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_16⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_18 : allTo (row 38 code38 aux38) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_17⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_19 : allTo (row 38 code38 aux38) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_18⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_20 : allTo (row 38 code38 aux38) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_19⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_21 : allTo (row 38 code38 aux38) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_20⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_22 : allTo (row 38 code38 aux38) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_21⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_23 : allTo (row 38 code38 aux38) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_22⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_24 : allTo (row 38 code38 aux38) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_23⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_25 : allTo (row 38 code38 aux38) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_24⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_26 : allTo (row 38 code38 aux38) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_25⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_27 : allTo (row 38 code38 aux38) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_26⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_28 : allTo (row 38 code38 aux38) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_27⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_29 : allTo (row 38 code38 aux38) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_28⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_30 : allTo (row 38 code38 aux38) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_29⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_31 : allTo (row 38 code38 aux38) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_30⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_32 : allTo (row 38 code38 aux38) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_31⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_33 : allTo (row 38 code38 aux38) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_32⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_34 : allTo (row 38 code38 aux38) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_33⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_35 : allTo (row 38 code38 aux38) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_34⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_36 : allTo (row 38 code38 aux38) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_35⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_37 : allTo (row 38 code38 aux38) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_36⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_38 : allTo (row 38 code38 aux38) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_37⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_39 : allTo (row 38 code38 aux38) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_38⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_40 : allTo (row 38 code38 aux38) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_39⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_41 : allTo (row 38 code38 aux38) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_40⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_42 : allTo (row 38 code38 aux38) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_41⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_43 : allTo (row 38 code38 aux38) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_42⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_44 : allTo (row 38 code38 aux38) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_43⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_45 : allTo (row 38 code38 aux38) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_44⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_46 : allTo (row 38 code38 aux38) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_45⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_47 : allTo (row 38 code38 aux38) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_46⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_48 : allTo (row 38 code38 aux38) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_47⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_49 : allTo (row 38 code38 aux38) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_48⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_50 : allTo (row 38 code38 aux38) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_49⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_51 : allTo (row 38 code38 aux38) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_50⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_52 : allTo (row 38 code38 aux38) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_51⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_53 : allTo (row 38 code38 aux38) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_52⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_54 : allTo (row 38 code38 aux38) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_53⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_55 : allTo (row 38 code38 aux38) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_54⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_56 : allTo (row 38 code38 aux38) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_55⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_57 : allTo (row 38 code38 aux38) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_56⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_58 : allTo (row 38 code38 aux38) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_57⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_59 : allTo (row 38 code38 aux38) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_58⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_60 : allTo (row 38 code38 aux38) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_59⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_61 : allTo (row 38 code38 aux38) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_60⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_62 : allTo (row 38 code38 aux38) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_61⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_63 : allTo (row 38 code38 aux38) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_62⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_64 : allTo (row 38 code38 aux38) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_63⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_65 : allTo (row 38 code38 aux38) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_64⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_66 : allTo (row 38 code38 aux38) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_65⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_67 : allTo (row 38 code38 aux38) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_66⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_68 : allTo (row 38 code38 aux38) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_67⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_69 : allTo (row 38 code38 aux38) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_68⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_70 : allTo (row 38 code38 aux38) 70 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_69⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_71 : allTo (row 38 code38 aux38) 71 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_70⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_72 : allTo (row 38 code38 aux38) 72 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_71⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_73 : allTo (row 38 code38 aux38) 73 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_72⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_74 : allTo (row 38 code38 aux38) 74 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_73⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_75 : allTo (row 38 code38 aux38) 75 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_74⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_76 : allTo (row 38 code38 aux38) 76 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_75⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_77 : allTo (row 38 code38 aux38) 77 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_76⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_78 : allTo (row 38 code38 aux38) 78 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_77⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_79 : allTo (row 38 code38 aux38) 79 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_78⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_80 : allTo (row 38 code38 aux38) 80 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_79⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_81 : allTo (row 38 code38 aux38) 81 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_80⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_82 : allTo (row 38 code38 aux38) 82 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_81⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_83 : allTo (row 38 code38 aux38) 83 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_82⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_84 : allTo (row 38 code38 aux38) 84 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_83⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_85 : allTo (row 38 code38 aux38) 85 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_84⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_86 : allTo (row 38 code38 aux38) 86 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_85⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_87 : allTo (row 38 code38 aux38) 87 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_86⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_88 : allTo (row 38 code38 aux38) 88 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_87⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_89 : allTo (row 38 code38 aux38) 89 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_88⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_90 : allTo (row 38 code38 aux38) 90 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_89⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_91 : allTo (row 38 code38 aux38) 91 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_90⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_92 : allTo (row 38 code38 aux38) 92 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_91⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_93 : allTo (row 38 code38 aux38) 93 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_92⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_94 : allTo (row 38 code38 aux38) 94 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_93⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_95 : allTo (row 38 code38 aux38) 95 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_94⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_96 : allTo (row 38 code38 aux38) 96 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_95⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_97 : allTo (row 38 code38 aux38) 97 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_96⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_98 : allTo (row 38 code38 aux38) 98 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_97⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_99 : allTo (row 38 code38 aux38) 99 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_98⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_100 : allTo (row 38 code38 aux38) 100 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_99⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_101 : allTo (row 38 code38 aux38) 101 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_100⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_102 : allTo (row 38 code38 aux38) 102 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_101⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_103 : allTo (row 38 code38 aux38) 103 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_102⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_104 : allTo (row 38 code38 aux38) 104 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_103⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_105 : allTo (row 38 code38 aux38) 105 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_104⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_106 : allTo (row 38 code38 aux38) 106 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_105⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_107 : allTo (row 38 code38 aux38) 107 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_106⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_108 : allTo (row 38 code38 aux38) 108 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_107⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_109 : allTo (row 38 code38 aux38) 109 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_108⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_110 : allTo (row 38 code38 aux38) 110 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_109⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_111 : allTo (row 38 code38 aux38) 111 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_110⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_112 : allTo (row 38 code38 aux38) 112 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_111⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_113 : allTo (row 38 code38 aux38) 113 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_112⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_114 : allTo (row 38 code38 aux38) 114 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_113⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_115 : allTo (row 38 code38 aux38) 115 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_114⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_116 : allTo (row 38 code38 aux38) 116 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_115⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_117 : allTo (row 38 code38 aux38) 117 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_116⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_118 : allTo (row 38 code38 aux38) 118 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_117⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_119 : allTo (row 38 code38 aux38) 119 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_118⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_120 : allTo (row 38 code38 aux38) 120 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_119⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_121 : allTo (row 38 code38 aux38) 121 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_120⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_122 : allTo (row 38 code38 aux38) 122 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_121⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_123 : allTo (row 38 code38 aux38) 123 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_122⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_124 : allTo (row 38 code38 aux38) 124 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_123⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_125 : allTo (row 38 code38 aux38) 125 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_124⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_126 : allTo (row 38 code38 aux38) 126 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_125⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_127 : allTo (row 38 code38 aux38) 127 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_126⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_128 : allTo (row 38 code38 aux38) 128 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_127⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_129 : allTo (row 38 code38 aux38) 129 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_128⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_130 : allTo (row 38 code38 aux38) 130 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_129⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_131 : allTo (row 38 code38 aux38) 131 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_130⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_132 : allTo (row 38 code38 aux38) 132 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_131⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_133 : allTo (row 38 code38 aux38) 133 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_132⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_134 : allTo (row 38 code38 aux38) 134 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_133⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_135 : allTo (row 38 code38 aux38) 135 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_134⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_136 : allTo (row 38 code38 aux38) 136 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_135⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_137 : allTo (row 38 code38 aux38) 137 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_136⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_138 : allTo (row 38 code38 aux38) 138 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_137⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_139 : allTo (row 38 code38 aux38) 139 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_138⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_140 : allTo (row 38 code38 aux38) 140 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_139⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_141 : allTo (row 38 code38 aux38) 141 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_140⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_142 : allTo (row 38 code38 aux38) 142 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_141⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_143 : allTo (row 38 code38 aux38) 143 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_142⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_144 : allTo (row 38 code38 aux38) 144 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_143⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_145 : allTo (row 38 code38 aux38) 145 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_144⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_146 : allTo (row 38 code38 aux38) 146 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_145⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_147 : allTo (row 38 code38 aux38) 147 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_146⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_148 : allTo (row 38 code38 aux38) 148 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_147⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38_149 : allTo (row 38 code38 aux38) 149 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert38_148⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert38 : certificate 38 code38 aux38 = true := cert38_149
def code48 : Nat := 410297241944635196596493371984075427047224131124134280720472459734151176588922317481977836375760721137812128473794136550610005599741904980657976968614651383741476923598055041794611527752064770796424209868766436566127733298317393569731618170891805096255003463432137200317666893049168040360740910572813374241419816455268689223310539374524083057582528810910487431092420785139721977822642905547923624290379910182195903860277860663911578486735869427437274430209375924139742503383990539367883800864304655969788747650348005692966889425858301335128602166991046984711381798528320460085509903987564097870420179929366747416371179238208508524966545756022690815380195935449415134477107780561102897149152460890611676533854344799817758546250878901028279089948853988584358395462255695520860266838121710290267554761340301590122578416648102534716136291199611752231563989760983782741416563089833701154230446783833692234159772669663350906731617629616748572713691152497930469794315906267733606933622685197115717324472409346047040123724899887053299644154775507586062299457723733060959632541972113404258364174551001775468112376161492103151311946479141317127836452614283412047319231240825772598903320271740037004018247772371755291069958856729515785281360835213233836777503972115581274884353877614844602732552895753014901442741006633910935297551201658603630403901975305695848966352532752977205292349683721154707062381807355144463996319212381979746835305665944685141663556379080011384476542026866908441796224113482391699300518874299674724109647193394268632488273344224852007293038415237538025091638192999589163474169737118751286886400
def aux48 : Nat := 0
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_0 : allTo (row 48 code48 aux48) 0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_1 : allTo (row 48 code48 aux48) 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_0⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_2 : allTo (row 48 code48 aux48) 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_1⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_3 : allTo (row 48 code48 aux48) 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_4 : allTo (row 48 code48 aux48) 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_3⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_5 : allTo (row 48 code48 aux48) 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_4⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_6 : allTo (row 48 code48 aux48) 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_5⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_7 : allTo (row 48 code48 aux48) 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_6⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_8 : allTo (row 48 code48 aux48) 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_7⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_9 : allTo (row 48 code48 aux48) 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_8⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_10 : allTo (row 48 code48 aux48) 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_9⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_11 : allTo (row 48 code48 aux48) 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_10⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_12 : allTo (row 48 code48 aux48) 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_11⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_13 : allTo (row 48 code48 aux48) 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_12⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_14 : allTo (row 48 code48 aux48) 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_13⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_15 : allTo (row 48 code48 aux48) 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_14⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_16 : allTo (row 48 code48 aux48) 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_15⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_17 : allTo (row 48 code48 aux48) 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_16⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_18 : allTo (row 48 code48 aux48) 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_17⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_19 : allTo (row 48 code48 aux48) 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_18⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_20 : allTo (row 48 code48 aux48) 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_19⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_21 : allTo (row 48 code48 aux48) 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_20⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_22 : allTo (row 48 code48 aux48) 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_21⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_23 : allTo (row 48 code48 aux48) 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_22⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_24 : allTo (row 48 code48 aux48) 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_23⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_25 : allTo (row 48 code48 aux48) 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_24⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_26 : allTo (row 48 code48 aux48) 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_25⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_27 : allTo (row 48 code48 aux48) 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_26⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_28 : allTo (row 48 code48 aux48) 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_27⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_29 : allTo (row 48 code48 aux48) 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_28⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_30 : allTo (row 48 code48 aux48) 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_29⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_31 : allTo (row 48 code48 aux48) 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_30⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_32 : allTo (row 48 code48 aux48) 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_31⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_33 : allTo (row 48 code48 aux48) 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_32⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_34 : allTo (row 48 code48 aux48) 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_33⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_35 : allTo (row 48 code48 aux48) 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_34⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_36 : allTo (row 48 code48 aux48) 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_35⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_37 : allTo (row 48 code48 aux48) 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_36⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_38 : allTo (row 48 code48 aux48) 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_37⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_39 : allTo (row 48 code48 aux48) 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_38⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_40 : allTo (row 48 code48 aux48) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_39⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_41 : allTo (row 48 code48 aux48) 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_40⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_42 : allTo (row 48 code48 aux48) 42 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_41⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_43 : allTo (row 48 code48 aux48) 43 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_42⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_44 : allTo (row 48 code48 aux48) 44 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_43⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_45 : allTo (row 48 code48 aux48) 45 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_44⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_46 : allTo (row 48 code48 aux48) 46 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_45⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_47 : allTo (row 48 code48 aux48) 47 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_46⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_48 : allTo (row 48 code48 aux48) 48 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_47⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_49 : allTo (row 48 code48 aux48) 49 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_48⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_50 : allTo (row 48 code48 aux48) 50 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_49⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_51 : allTo (row 48 code48 aux48) 51 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_50⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_52 : allTo (row 48 code48 aux48) 52 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_51⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_53 : allTo (row 48 code48 aux48) 53 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_52⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_54 : allTo (row 48 code48 aux48) 54 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_53⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_55 : allTo (row 48 code48 aux48) 55 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_54⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_56 : allTo (row 48 code48 aux48) 56 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_55⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_57 : allTo (row 48 code48 aux48) 57 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_56⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_58 : allTo (row 48 code48 aux48) 58 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_57⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_59 : allTo (row 48 code48 aux48) 59 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_58⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_60 : allTo (row 48 code48 aux48) 60 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_59⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_61 : allTo (row 48 code48 aux48) 61 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_60⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_62 : allTo (row 48 code48 aux48) 62 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_61⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_63 : allTo (row 48 code48 aux48) 63 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_62⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_64 : allTo (row 48 code48 aux48) 64 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_63⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_65 : allTo (row 48 code48 aux48) 65 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_64⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_66 : allTo (row 48 code48 aux48) 66 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_65⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_67 : allTo (row 48 code48 aux48) 67 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_66⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_68 : allTo (row 48 code48 aux48) 68 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_67⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_69 : allTo (row 48 code48 aux48) 69 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_68⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_70 : allTo (row 48 code48 aux48) 70 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_69⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_71 : allTo (row 48 code48 aux48) 71 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_70⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_72 : allTo (row 48 code48 aux48) 72 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_71⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_73 : allTo (row 48 code48 aux48) 73 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_72⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_74 : allTo (row 48 code48 aux48) 74 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_73⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_75 : allTo (row 48 code48 aux48) 75 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_74⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_76 : allTo (row 48 code48 aux48) 76 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_75⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_77 : allTo (row 48 code48 aux48) 77 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_76⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_78 : allTo (row 48 code48 aux48) 78 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_77⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_79 : allTo (row 48 code48 aux48) 79 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_78⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_80 : allTo (row 48 code48 aux48) 80 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_79⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_81 : allTo (row 48 code48 aux48) 81 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_80⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_82 : allTo (row 48 code48 aux48) 82 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_81⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_83 : allTo (row 48 code48 aux48) 83 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_82⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_84 : allTo (row 48 code48 aux48) 84 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_83⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_85 : allTo (row 48 code48 aux48) 85 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_84⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_86 : allTo (row 48 code48 aux48) 86 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_85⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_87 : allTo (row 48 code48 aux48) 87 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_86⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_88 : allTo (row 48 code48 aux48) 88 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_87⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_89 : allTo (row 48 code48 aux48) 89 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_88⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_90 : allTo (row 48 code48 aux48) 90 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_89⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_91 : allTo (row 48 code48 aux48) 91 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_90⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_92 : allTo (row 48 code48 aux48) 92 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_91⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_93 : allTo (row 48 code48 aux48) 93 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_92⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_94 : allTo (row 48 code48 aux48) 94 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_93⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_95 : allTo (row 48 code48 aux48) 95 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_94⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_96 : allTo (row 48 code48 aux48) 96 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_95⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_97 : allTo (row 48 code48 aux48) 97 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_96⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_98 : allTo (row 48 code48 aux48) 98 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_97⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_99 : allTo (row 48 code48 aux48) 99 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_98⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_100 : allTo (row 48 code48 aux48) 100 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_99⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_101 : allTo (row 48 code48 aux48) 101 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_100⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_102 : allTo (row 48 code48 aux48) 102 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_101⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_103 : allTo (row 48 code48 aux48) 103 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_102⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_104 : allTo (row 48 code48 aux48) 104 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_103⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_105 : allTo (row 48 code48 aux48) 105 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_104⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_106 : allTo (row 48 code48 aux48) 106 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_105⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_107 : allTo (row 48 code48 aux48) 107 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_106⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_108 : allTo (row 48 code48 aux48) 108 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_107⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_109 : allTo (row 48 code48 aux48) 109 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_108⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_110 : allTo (row 48 code48 aux48) 110 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_109⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_111 : allTo (row 48 code48 aux48) 111 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_110⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_112 : allTo (row 48 code48 aux48) 112 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_111⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_113 : allTo (row 48 code48 aux48) 113 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_112⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_114 : allTo (row 48 code48 aux48) 114 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_113⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_115 : allTo (row 48 code48 aux48) 115 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_114⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_116 : allTo (row 48 code48 aux48) 116 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_115⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_117 : allTo (row 48 code48 aux48) 117 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_116⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_118 : allTo (row 48 code48 aux48) 118 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_117⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_119 : allTo (row 48 code48 aux48) 119 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_118⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_120 : allTo (row 48 code48 aux48) 120 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_119⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_121 : allTo (row 48 code48 aux48) 121 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_120⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_122 : allTo (row 48 code48 aux48) 122 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_121⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_123 : allTo (row 48 code48 aux48) 123 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_122⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_124 : allTo (row 48 code48 aux48) 124 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_123⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_125 : allTo (row 48 code48 aux48) 125 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_124⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_126 : allTo (row 48 code48 aux48) 126 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_125⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_127 : allTo (row 48 code48 aux48) 127 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_126⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_128 : allTo (row 48 code48 aux48) 128 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_127⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_129 : allTo (row 48 code48 aux48) 129 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_128⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_130 : allTo (row 48 code48 aux48) 130 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_129⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_131 : allTo (row 48 code48 aux48) 131 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_130⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_132 : allTo (row 48 code48 aux48) 132 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_131⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_133 : allTo (row 48 code48 aux48) 133 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_132⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_134 : allTo (row 48 code48 aux48) 134 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_133⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_135 : allTo (row 48 code48 aux48) 135 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_134⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_136 : allTo (row 48 code48 aux48) 136 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_135⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_137 : allTo (row 48 code48 aux48) 137 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_136⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_138 : allTo (row 48 code48 aux48) 138 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_137⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_139 : allTo (row 48 code48 aux48) 139 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_138⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_140 : allTo (row 48 code48 aux48) 140 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_139⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_141 : allTo (row 48 code48 aux48) 141 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_140⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_142 : allTo (row 48 code48 aux48) 142 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_141⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_143 : allTo (row 48 code48 aux48) 143 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_142⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_144 : allTo (row 48 code48 aux48) 144 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_143⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_145 : allTo (row 48 code48 aux48) 145 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_144⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_146 : allTo (row 48 code48 aux48) 146 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_145⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_147 : allTo (row 48 code48 aux48) 147 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_146⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_148 : allTo (row 48 code48 aux48) 148 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_147⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_149 : allTo (row 48 code48 aux48) 149 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_148⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_150 : allTo (row 48 code48 aux48) 150 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_149⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_151 : allTo (row 48 code48 aux48) 151 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_150⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_152 : allTo (row 48 code48 aux48) 152 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_151⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_153 : allTo (row 48 code48 aux48) 153 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_152⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_154 : allTo (row 48 code48 aux48) 154 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_153⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_155 : allTo (row 48 code48 aux48) 155 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_154⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_156 : allTo (row 48 code48 aux48) 156 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_155⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_157 : allTo (row 48 code48 aux48) 157 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_156⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_158 : allTo (row 48 code48 aux48) 158 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_157⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_159 : allTo (row 48 code48 aux48) 159 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_158⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_160 : allTo (row 48 code48 aux48) 160 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_159⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_161 : allTo (row 48 code48 aux48) 161 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_160⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_162 : allTo (row 48 code48 aux48) 162 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_161⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_163 : allTo (row 48 code48 aux48) 163 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_162⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_164 : allTo (row 48 code48 aux48) 164 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_163⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_165 : allTo (row 48 code48 aux48) 165 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_164⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_166 : allTo (row 48 code48 aux48) 166 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_165⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_167 : allTo (row 48 code48 aux48) 167 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_166⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_168 : allTo (row 48 code48 aux48) 168 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_167⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_169 : allTo (row 48 code48 aux48) 169 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_168⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_170 : allTo (row 48 code48 aux48) 170 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_169⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_171 : allTo (row 48 code48 aux48) 171 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_170⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_172 : allTo (row 48 code48 aux48) 172 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_171⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_173 : allTo (row 48 code48 aux48) 173 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_172⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_174 : allTo (row 48 code48 aux48) 174 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_173⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_175 : allTo (row 48 code48 aux48) 175 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_174⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_176 : allTo (row 48 code48 aux48) 176 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_175⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_177 : allTo (row 48 code48 aux48) 177 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_176⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_178 : allTo (row 48 code48 aux48) 178 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_177⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_179 : allTo (row 48 code48 aux48) 179 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_178⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_180 : allTo (row 48 code48 aux48) 180 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_179⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_181 : allTo (row 48 code48 aux48) 181 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_180⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_182 : allTo (row 48 code48 aux48) 182 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_181⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_183 : allTo (row 48 code48 aux48) 183 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_182⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_184 : allTo (row 48 code48 aux48) 184 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_183⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_185 : allTo (row 48 code48 aux48) 185 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_184⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_186 : allTo (row 48 code48 aux48) 186 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_185⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_187 : allTo (row 48 code48 aux48) 187 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_186⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_188 : allTo (row 48 code48 aux48) 188 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_187⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48_189 : allTo (row 48 code48 aux48) 189 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, cert48_188⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem cert48 : certificate 48 code48 aux48 = true := cert48_189
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem finite_cases (n : Nat) (lo : 14 ≤ n) (hi : n ≤ 48) (ev : n%2=0) :
    ∃ N code aux, n ≤ N ∧ certificate N code aux = true ∧ 3 * lookup code (4*n-3) < pairs (4*n-3) := by
  by_cases h14 : n = 14
  · subst n; exact ⟨14,code14,aux14,by decide,cert14,by decide +kernel⟩
  by_cases h16 : n = 16
  · subst n; exact ⟨16,code16,aux16,by decide,cert16,by decide +kernel⟩
  by_cases h18 : n = 18
  · subst n; exact ⟨18,code18,aux18,by decide,cert18,by decide +kernel⟩
  by_cases h20 : n = 20
  · subst n; exact ⟨20,code20,aux20,by decide,cert20,by decide +kernel⟩
  by_cases h22 : n = 22
  · subst n; exact ⟨24,code24,aux24,by decide,cert24,by decide +kernel⟩
  by_cases h24 : n = 24
  · subst n; exact ⟨24,code24,aux24,by decide,cert24,by decide +kernel⟩
  by_cases h26 : n = 26
  · subst n; exact ⟨30,code30,aux30,by decide,cert30,by decide +kernel⟩
  by_cases h28 : n = 28
  · subst n; exact ⟨30,code30,aux30,by decide,cert30,by decide +kernel⟩
  by_cases h30 : n = 30
  · subst n; exact ⟨30,code30,aux30,by decide,cert30,by decide +kernel⟩
  by_cases h32 : n = 32
  · subst n; exact ⟨38,code38,aux38,by decide,cert38,by decide +kernel⟩
  by_cases h34 : n = 34
  · subst n; exact ⟨38,code38,aux38,by decide,cert38,by decide +kernel⟩
  by_cases h36 : n = 36
  · subst n; exact ⟨38,code38,aux38,by decide,cert38,by decide +kernel⟩
  by_cases h38 : n = 38
  · subst n; exact ⟨38,code38,aux38,by decide,cert38,by decide +kernel⟩
  by_cases h40 : n = 40
  · subst n; exact ⟨48,code48,aux48,by decide,cert48,by decide +kernel⟩
  by_cases h42 : n = 42
  · subst n; exact ⟨48,code48,aux48,by decide,cert48,by decide +kernel⟩
  by_cases h44 : n = 44
  · subst n; exact ⟨48,code48,aux48,by decide,cert48,by decide +kernel⟩
  by_cases h46 : n = 46
  · subst n; exact ⟨48,code48,aux48,by decide,cert48,by decide +kernel⟩
  by_cases h48 : n = 48
  · subst n; exact ⟨48,code48,aux48,by decide,cert48,by decide +kernel⟩
  omega
end Erdos556.Mid
end

-- EvenMid
section
namespace Erdos556.Mid
open Finset SimpleGraph Six Levels
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem singles {s z m t : Nat} (h : s+z ≤ m) :
    s * min t z ≤ t * max t (m-t) := by
  by_cases lo : s ≤ t
  · exact Nat.mul_le_mul lo (by omega)
  by_cases hi : t ≤ z
  · rw [min_eq_left hi,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [min_eq_right (by omega)]
  have h' := Nat.mul_le_mul_left (t-z) (show t ≤ s by omega)
  rw [Nat.sub_mul,Nat.sub_mul] at h'
  have hh := Nat.mul_le_mul_left t (show s+z ≤ max t (m-t)+t by omega)
  rw [Nat.mul_add,Nat.mul_add] at hh
  rw [Nat.mul_comm s z]
  rw [Nat.mul_comm z t] at h'
  have hts := Nat.mul_le_mul_right s (show z ≤ t by omega)
  have ht := Nat.mul_le_mul_left t (show z ≤ t by omega)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem local_cost (a t b r z : Nat) (hr : 2 ≤ a → r = b) (hz : a = 1 → b ≤ r+z) :
    (t+1)*a ≤ a*(r+1) + (t+1)*(t-b) + t*(a-1-t) + (if a = 1 then min t z else 0) := by
  by_cases zero : a = 0
  · simp [zero]
  by_cases one : a = 1
  · have h := hz one
    have e : t-b ≤ (t+1)*(t-b) := by rw [Nat.succ_mul];omega
    rw [if_pos one,one,Nat.one_mul,Nat.mul_one]
    omega
  rw [if_neg one,hr (by omega)]
  have lo : (t+1)*a ≤ a*(b+1)+a*(t-b) := by
    rw [← Nat.mul_add,Nat.mul_comm (t+1)]
    exact Nat.mul_le_mul_left _ (by omega)
  have y := Nat.mul_le_mul_right (t-b) (show a ≤ (t+1)+(a-1-t) by omega)
  rw [Nat.add_mul] at y
  have q := Nat.mul_le_mul_left (a-1-t) (show t-b ≤ t by omega)
  rw [Nat.mul_comm (a-1-t) t] at q
  omega

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C U : Finset V} {l t : Nat} {a : V → Nat}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem ordinary {c : Nat} (hc : ∀ x ∈ U, a x ≤ c) :
    (∑ x ∈ U, a x) ≤ #U + (c-1)*#(level U a 1) := by
  have e : (∑ x ∈ U, a x) ≤ ∑ x ∈ U, (1 + if 1 < a x then c-1 else 0) := by
    apply sum_le_sum
    intro x hx
    have := hc x hx
    split <;> omega
  rw [sum_add_distrib,← sum_filter] at e
  simpa [level,mul_comm] using e
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem parameters (hl : 6 ≤ l) (he : l % 2 = 0) (ht : l/2 ≤ t+1)
    (cap : ∀ x ∈ U, a x ≤ l)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x+a y ≤ l+1) :
    ∃ b j, (b = 1 ∨ l/2 < b) ∧ b ≤ l ∧
      (if b = 1 then 0 else 1)+j = #(level U a 1) ∧
      (∑ x ∈ U, a x) ≤ raw l #U b j ∧ (∑ x ∈ U, (a x-1-t)) ≤ b-1-t := by
  by_cases ex : ∃ x ∈ U, l/2 < a x
  · obtain ⟨x,hx,dx⟩ := ex
    have ax := cap x hx
    have he' : a x ≠ 1 := by omega
    let c := min (l/2) (l+1-a x)
    let R := U.erase x
    have rest : ∀ y ∈ R, a y ≤ c := by
      intro y hy
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      have h := pair y hy x hx ne
      exact le_min (by omega) (by omega)
    have eq : level R a 1 = (level U a 1).erase x := by
      ext u
      simp [level,R]
      grind
    have hm : x ∈ level U a 1 := mem_filter.mpr ⟨hx,by omega⟩
    refine ⟨a x,#(level R a 1),Or.inr dx,ax,?_,?_,?_⟩
    · rw [eq,if_neg he',card_erase_of_mem hm]
      have := card_pos.mpr ⟨_,hm⟩
      omega
    · have h := ordinary rest
      have e := add_sum_erase U a hx
      have r : #R+1 = #U := card_erase_add_one hx
      change a x + (∑ y ∈ R, a y) = _ at e
      change _ ≤ #U+(c-1)*_+(a x-1)
      omega
    · have e := add_sum_erase U (fun y => a y-1-t) hx
      have z : ∑ y ∈ R, (a y-1-t) = 0 := sum_eq_zero fun y hy => by
        have h := (rest y hy).trans (min_le_left _ _)
        omega
      unfold R at z
      rw [z] at e
      omega
  · have lo : ∀ x ∈ U, a x ≤ l/2 := fun x hx => le_of_not_gt fun h => ex ⟨x,hx,h⟩
    refine ⟨1,#(level U a 1),Or.inl rfl,by omega,by simp,?_,?_⟩
    · simpa [raw,min_eq_left (show l/2 ≤ l by omega)] using ordinary lo
    · have z : ∑ x ∈ U, (a x-1-t) = 0 := sum_eq_zero fun x hx => by
        have := lo x hx
        omega
      omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem witness (hl : 6 ≤ l) (he : l % 2 = 0) (ht : l/2 ≤ t+1)
    (cap : ∀ x ∈ U, a x ≤ l)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x+a y ≤ l+1)
    (hb : Budget G U a l) :
    ∃ b j, Contact l #U (∑ x ∈ U, a x) (∑ x ∈ U, (t-d G U x)) b j t := by
  obtain ⟨b,j,hs,btop,eq,raw',exp⟩ := parameters hl he ht cap pair
  let H := level U a 1
  let Z := U.filter fun x => a x = 0
  let R := U.filter fun x => a x = 1
  let J := retained G a
  have card : #R + #Z ≤ #U - #H := by
    have s : R ∪ Z ⊆ U \ H := by
      intro y hy
      simp only [R,Z,mem_union,mem_filter] at hy
      simp only [mem_sdiff,H,level,mem_filter]
      rcases hy with h|h <;> exact ⟨h.1,fun e => by have := e.2;have := h.2;omega⟩
    have d' : Disjoint R Z := disjoint_left.mpr (fun x hx hy =>
      by have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2; omega)
    have e := card_le_card s
    rw [card_union_of_disjoint d',card_sdiff_of_subset (show H ⊆ U from filter_subset ..)] at e
    exact e
  have hr (x : V) (e : 2 ≤ a x) : d J U x = d G U x := by
    unfold d
    congr 1
    ext y
    simp only [N,mem_filter]
    change (y ∈ U ∧ G.Adj x y ∧ 2 ≤ a x + a y) ↔ _
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by omega⟩⟩
  have hz (x : V) (e : a x = 1) : d G U x ≤ d J U x + #Z := by
    have s : N G U x ⊆ N J U x ∪ Z := by
      intro y hy
      obtain ⟨yu,xy⟩ := mem_filter.mp hy
      by_cases h : a y = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨yu,h⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨yu,xy,by omega⟩)
    exact (card_le_card s).trans (card_union_le ..)
  have h := sum_le_sum (s:=U) (fun x _ =>
    local_cost (a x) t (d G U x) (d J U x) #Z (hr x) (hz x))
  simp only [sum_add_distrib,← mul_sum] at h
  rw [← sum_filter,sum_const] at h
  change _ ≤ _ + #R * min t #Z at h
  refine ⟨b,j,hs,btop,eq.trans_le (card_le_card (filter_subset ..)),raw',?_⟩
  unfold toll
  rw [show #U-(if b=1 then 0 else 1)-j = #U-#H by rw [Nat.sub_sub,eq]]
  have ex' := Nat.mul_le_mul_left t exp
  have single := singles (t:=t) card
  change (∑ x ∈ U, a x * (d J U x+1)) ≤ l*#U at hb
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem peel_cost (p : Nat → Nat) (ih : ∀ T ⊆ U, edges G T ≤ p #T) (t : Nat) :
    ∃ u ≤ #U, edges G U + (∑ x ∈ U, (t-d G U x)) ≤ p u + t*(#U-u) := by
  let X := U.filter fun x => d G U x < t
  have sub : X ⊆ U := filter_subset ..
  have c := EvenCore.peel G sub
  have e := ih _ (sdiff_subset (s:=U) (t:=X))
  have move : (∑ x ∈ X, (t-d G U x)) = ∑ x ∈ U, (t-d G U x) := by
    apply sum_subset sub
    intro x hx hx'
    have : ¬d G U x < t := fun h => hx' (mem_filter.mpr ⟨hx,h⟩)
    omega
  have z : (∑ x ∈ X, d G U x) + (∑ x ∈ U, (t-d G U x)) = t*#X := by
    rw [← move,← sum_add_distrib]
    have h : ∑ x ∈ X, (d G U x + (t-d G U x)) = ∑ _ ∈ X, t :=
      sum_congr rfl fun x hx => Nat.add_sub_of_le (mem_filter.mp hx).2.le
    rw [h,sum_const,mul_comm]
    rfl
  have ci := card_sdiff_add_card_eq_card sub
  refine ⟨#(U \ X),by omega,?_⟩
  rw [show #U - #(U \ X) = #X by omega]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem no_six (hf : ¬ Occurs G S 6) : NoSix G S := by
  intro a ha b hb c hc e he f hf' g hg hn ab bc ce ef fg ga
  let L := [a,b,c,e,f,g]
  let q : Fin 6 → V := fun i => L.get ⟨i.val,by exact i.isLt⟩
  apply hf
  refine ⟨q,?_,?_,?_⟩
  · intro x y eq
    exact Fin.ext (congrArg Fin.val (List.nodup_iff_injective_get.mp hn eq))
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact he
    · exact hf'
    · exact hg
  · intro i
    fin_cases i
    · exact ab
    · exact bc
    · exact ce
    · exact ef
    · exact fg
    · exact ga
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem deletion {code aux : Nat} (hl : 6 ≤ l) (he : l % 2 = 0)
    (cycle : Occurs G S l) (avoid : ¬ Occurs G S (l+2))
    (ih : ∀ T ⊂ S, edges G T ≤ lookup code #T)
    (check : opt code aux #S l = true)
    (prefixOk : auditPrefix code (#S-l) = true) :
    edges G S ≤ lookup code #S := by
  obtain ⟨f,inj,mem,adj⟩ := cycle
  let C := univ.image f
  have sub : C ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem i
  have hC : #C = l := by simp [C,card_image_of_injective _ inj]
  have ring : Occurs G C l := ⟨f,inj,fun i => mem_image_of_mem _ (mem_univ i),adj⟩
  let U := S \ C
  have hu : #U = #S-l := by unfold U;rw [card_sdiff_of_subset sub,hC]
  have us : U ⊂ S := by
    have := card_le_card sub
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
    intro eq;rw [eq] at hu;omega
  have ind : ∀ T ⊆ U, edges G T ≤ lookup code #T := fun _ h =>
    ih _ (Finset.ssubset_of_subset_of_ssubset h us)
  have cap : ∀ x ∈ U, d G C x ≤ l := fun x _ =>
    (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans hC.le
  have eq : edges G S = edges G U + edges G C + ∑ x ∈ U, d G C x := by
    have e := split_edges G sub
    have r : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [e,r]
  have ec := bound_edges G C
  rw [hC] at ec
  apply opt_sound check prefixOk
  dsimp only
  rw [← hu]
  by_cases lo : edges G C ≤ pairs l - (l-4)
  · right;right
    intro t ht
    obtain ⟨u,hu',eh⟩ := peel_cost G _ ind t
    have pair := pair_cap G (by omega) hC sub ring avoid
    have budget := EvenCore.charge G (by omega) he hC sub ring avoid
    obtain ⟨b,j,cont⟩ := witness G hl he ht cap pair budget
    refine ⟨u,hu',_,_,b,j,cont,?_⟩
    omega
  rcases near_delete G ind (near_shape G S C hl sub hC avoid (by omega)) cap with e|⟨u,h,e⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨u,h,by omega⟩)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem graph_bound {n upper code aux : Nat} (hn : 14 ≤ n) (he : n%2=0)
    (hu : n ≤ upper) (cert : certificate upper code aux = true)
    (hs : #S ≤ 4*upper-3) (free : ¬ Occurs G S n) :
    edges G S ≤ lookup code #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h := extract cert hs
    simp only [row,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h.2 with h|⟨small,opts⟩
    · exact (bound_edges G S).trans h
    by_cases h6 : Occurs G S 6
    · obtain ⟨l,hl,hln,he',cycle,avoid⟩ :=
        two_step_gap (Occurs G S) (by omega : 6 < n) (by omega) h6 free
      have len : l ≤ #S := by
        obtain ⟨f,inj,mem,_⟩ := cycle
        have s : univ.image f ⊆ S := by
          intro x hx
          obtain ⟨i,_,rfl⟩ := mem_image.mp hx
          exact mem i
        simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card s
      have opt' := extract opts (show l/2 ≤ upper/2 by omega)
      rw [if_pos (by omega),show 2*(l/2)=l by omega] at opt'
      have prev := extract cert (show #S-l ≤ 4*upper-3 by omega)
      simp only [row,Bool.and_eq_true] at prev
      refine deletion G hl he' cycle avoid ?_ opt' prev.1
      intro T ht
      refine ih T ht ((card_le_card ht.subset).trans hs) ?_
      rintro ⟨v,vi,vm,va⟩
      exact free ⟨v,vi,fun i => ht.subset (vm i),va⟩
    · exact base_sound small (six_quadratic G (no_six G h6))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ramsey_mid (n : Nat) (hn : 14 ≤ n) (hi : n ≤ 48) (he : n%2 = 0) :
    RamseyCycle n (4*n-3) := by
  obtain ⟨N,code,aux,hu,cert,dense⟩ := finite_cases n hn hi he
  intro c
  have h : 3 * lookup code (4*n-3) < (4*n-3).choose 2 := by
    rw [Nat.choose_two_right]
    exact dense
  obtain ⟨k,hk⟩ := exists_colour_above c h
  let g := c.colourGraph k
  by_contra no
  have f : ¬Occurs g univ n := by
    rintro ⟨v,inj,_,adj⟩
    exact no ⟨v,k,fun _ _ e => inj e,fun i => (adj i).2⟩
  have card : #(univ : Finset (Vertex (4*n-3))) = 4*n-3 := by simp
  have b := graph_bound g hn he hu cert (by rw [card];omega) f
  have eq (v : Vertex (4*n-3)) : d g univ v = g.degree v := by
    simp [d,Six.N,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  have hs := hand g univ
  simp only [eq,SimpleGraph.sum_degrees_eq_twice_card_edges] at hs
  change lookup code (4*n-3) < g.edgeFinset.card at hk
  rw [card] at b
  omega

end Erdos556.Mid
end

-- Eight
section
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels

private def clearTwo (a b : Fin 6) : Prop :=
  a+2 ≠ b ∧ b+2 ≠ a
private instance (a b : Fin 6) : Decidable (clearTwo a b) :=
  inferInstanceAs (Decidable (a+2 ≠ b ∧ b+2 ≠ a))
private def unpaired (a b i j : Fin 6) : Prop :=
  ¬ (a+1 = i ∧ b+1 = j) ∧ ¬ (a+1 = j ∧ b+1 = i)
private instance (a b i j : Fin 6) : Decidable (unpaired a b i j) :=
  inferInstanceAs (Decidable (¬ (a+1 = i ∧ b+1 = j) ∧ ¬ (a+1 = j ∧ b+1 = i)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem pattern : ∀ a b c i j : Fin 6,
    i ≠ j → a ≠ b → a ≠ c → b ≠ c →
    clearTwo a i → clearTwo a j → clearTwo b i → clearTwo b j →
    clearTwo c i → clearTwo c j →
    unpaired a b i j → unpaired a c i j → unpaired b c i j → False := by
  decide +kernel

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C : Finset V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem no_shift (sub : C ⊆ S) (avoid : ¬ Occurs G S 8)
    {f : Fin 6 → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) {x y : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    {i j : Fin 6} (ij : i < j) (xi : G.Adj x (f i)) (xj : G.Adj x (f j))
    (yi : G.Adj y (f (i+1))) (yj : G.Adj y (f (j+1))) : False := by
  let v := fun t : ℕ => f (Fin.ofNat 6 t)
  have e (u : Fin 6) : v u.val = f u := by simp [v]
  have s (u : Fin 6) : v (u.val+1) = f (u+1) := by
    unfold v; rw [EvenCore.ofSucc (by decide : 2 ≤ 6)]; simp
  apply avoid
  refine splice G (l:=6) (i:=i.val) (j:=j.val) (v:=v) sub hx hy xy
    (fun _ _ => fm _) ?_ ?_ (by simp [v]) ij j.isLt ?_ ?_ ?_ ?_
  · intro a b ha hb eq
    have h := congrArg Fin.val (fi eq)
    change a%6 = b%6 at h
    simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using h
  · intro t _
    simp only [v,EvenCore.ofSucc (by decide : 2 ≤ 6)]
    simpa only [next_eq_add_one (by decide : 2 ≤ 6)] using fe (Fin.ofNat 6 t)
  · rwa [e]
  · rwa [e]
  · rwa [s]
  · rwa [s]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem no_two (sub : C ⊆ S) (avoid : ¬ Occurs G S 8)
    {f : Fin 6 → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) {x y z : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (xz : G.Adj x z) (yz : G.Adj y z)
    {a : Fin 6} (xa : G.Adj x (f a)) (ya : G.Adj y (f (a+2))) : False := by
  let v := fun i : ℕ => if i = 0 then x else if i = 1 then z else y
  have xn := xz.ne
  have yn := yz.ne
  apply avoid
  apply EvenCore.detour G (by decide : 2 ≤ 6) sub fi fm fe (x:=v) (q:=2)
    (by decide) (by decide) _ _ _ xa ya
  · intro i _
    unfold v; split_ifs <;> assumption
  · intro i j hi hj he
    unfold v at he
    split_ifs at he <;> grind
  · intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact xz
    · exact yz.symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem heavy_sep (hc : #C = 6) (sub : C ⊆ S) (cyc : Occurs G C 6)
    (avoid : ¬ Occurs G S 8) {x y z : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (xz : G.Adj x z) (yz : G.Adj y z)
    (dx : 3 ≤ d G C x) (dy : 2 ≤ d G C y) : False := by
  obtain ⟨f,fi,fm,fe⟩ := cyc
  have counts (t : V) :
      d G C t = #(univ.filter fun i => G.Adj t (f i)) := by
    rw [EvenCore.row G hc fi fm t 0,card_filter]
    simp
  rw [counts] at dx dy
  obtain ⟨a,ha,b,hb,c,hc',ab,ac,bc⟩ := two_lt_card.mp dx
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp dy
  simp only [mem_filter,mem_univ,true_and] at ha hb hc' hi hj
  have cl (u w : Fin 6) (xu : G.Adj x (f u)) (yw : G.Adj y (f w)) :
      clearTwo u w := by
    constructor
    · rintro rfl
      exact no_two G sub avoid fi fm fe hx hy hz xy xz yz xu yw
    · rintro rfl
      exact no_two G sub avoid fi fm fe hy hx hz xy.symm yz xz yw xu
  have shift (u w : Fin 6) (ne : u ≠ w) (xu : G.Adj x (f u)) (xw : G.Adj x (f w))
      (yu : G.Adj y (f (u+1))) (yw : G.Adj y (f (w+1))) : False := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact no_shift G sub avoid fi fm fe hx hy xy h xu xw yu yw
    · exact no_shift G sub avoid fi fm fe hx hy xy h xw xu yw yu
  have up (u w : Fin 6) (ne : u ≠ w) (xu : G.Adj x (f u)) (xw : G.Adj x (f w)) :
      unpaired u w i j := by
    constructor
    · rintro ⟨h1,h2⟩
      exact shift u w ne xu xw (h1.symm ▸ hi) (h2.symm ▸ hj)
    · rintro ⟨h1,h2⟩
      exact shift u w ne xu xw (h1.symm ▸ hj) (h2.symm ▸ hi)
  exact pattern a b c i j ij ab ac bc
    (cl _ _ ha hi) (cl _ _ ha hj) (cl _ _ hb hi) (cl _ _ hb hj)
    (cl _ _ hc' hi) (cl _ _ hc' hj) (up _ _ ab ha hb) (up _ _ ac ha hc')
    (up _ _ bc hb hc')
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem triple_bound (hc : #C = 6) (sub : C ⊆ S) (cyc : Occurs G C 6)
    (avoid : ¬ Occurs G S 8) :
    let U := S \ C
    let T := level U (d G C) 2
    edges G U ≤ edges G (U \ T) + #U := by
  let U := S \ C
  let T := level U (d G C) 2
  have ts : T ⊆ U := filter_subset _ _
  have one (z : V) (hz : z ∈ U) : d G T z ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xt,zx⟩ := mem_filter.mp hx
    obtain ⟨yt,zy⟩ := mem_filter.mp hy
    have xd : 2 < d G C x := (mem_filter.mp xt).2
    have yd : 2 < d G C y := (mem_filter.mp yt).2
    by_contra xy
    exact heavy_sep G hc sub cyc avoid (ts xt) (ts yt) hz xy zx.symm zy.symm xd (by omega)
  have cap : (∑ x ∈ T, d G U x) ≤ #U := by
    have eq : (∑ x ∈ T, d G U x) = ∑ z ∈ U, d G T z := by
      simpa only [d, sum_const_nat,Nat.mul_one] using sum_cross_weighted G T U (fun _ => 1)
    rw [eq]
    exact le_trans (sum_le_sum one) (by simp)
  have h := split_edges G ts
  have eq := sum_congr (s₁:=T) (s₂:=T) rfl (fun x _ => split_d G ts x)
  rw [eq,sum_add_distrib,hand] at cap
  change edges G U ≤ edges G (U \ T) + #U
  omega

end Erdos556.Eight
end

-- EightFinish
section
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels

def cap8 (n : ℕ) : ℕ :=
  ([0,0,1,3,6,10,15,21,22,24,27,31,36,43,49,51,54,60,65,71,78,84,88,94,101,107,
    115,122,128,135] : List ℕ)[n]?.getD 0

def small (m : ℕ) : Bool :=
  if m < 8 then decide (pairs m ≤ cap8 m)
  else
    let t := cap8 m + 1
    let u := m-6
    decide (4*m*t + 2*(m-1)*m*m < 4*t*t ∧
      15+cap8 (u-1)+6+u ≤ cap8 m+1) &&
      allTo (fun j => decide (15+cap8 j+2*u ≤ cap8 m+j)) u
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

theorem small_ok : allTo small 29 = true := by decide +kernel

def test (m u h v t c : ℕ) : Bool :=
  let A := u+h+v+t
  let E := cap8 (m+6)+1-A-c
  let z := m-u
  let B := cap8 z+z*(u-h)
  let L := E-cap8 (m-h)
  let L' := E-cap8 (m-v)
  let L'' := E-cap8 (m-min t 1)
  decide (cap8 m < E) ||
    decide (cap8 (m-v)+m < E) ||
    decide (12 ≤ c ∧ cap8 (m-h)+m < E) ||
    decide (13 ≤ c ∧ cap8 (m-h)+z < E) ||
    decide (6*m < A+L+L'+L''+max L (2*E-(2*B+z*h)))

def lane (m u h v t : ℕ) : Bool :=
  decide ((2 ≤ t ∧ 1 < v) ∨ (3 ≤ t ∧ 1 < h) ∨ (v = 0 ∧ 0 < t)) ||
    (test m u h v t 11 && test m u h v t 12 && test m u h v t 13)

def run (m : ℕ) : Bool :=
  if m < 2 then true else allTo (fun u => allTo (fun h =>
    decide (cap8 m + u + h + h + 3 + 13 ≤ cap8 (m+6)) ||
    allTo (fun v => allTo (lane m u h v) 3) h) u) m
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

private theorem check_0 : run 0 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_1 : run 1 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_2 : run 2 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_3 : run 3 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_4 : run 4 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_5 : run 5 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_6 : run 6 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_7 : run 7 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_8 : run 8 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_9 : run 9 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_10 : run 10 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_11 : run 11 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_12 : run 12 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_13 : run 13 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_14 : run 14 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_15 : run 15 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_16 : run 16 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_17 : run 17 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_18 : run 18 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_19 : run 19 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_20 : run 20 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_21 : run 21 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_22 : run 22 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem check_23 : run 23 = true := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

theorem run_ok : allTo run 23 = true := by
  rw [allTo, check_23, Bool.true_and]
  rw [allTo, check_22, Bool.true_and]
  rw [allTo, check_21, Bool.true_and]
  rw [allTo, check_20, Bool.true_and]
  rw [allTo, check_19, Bool.true_and]
  rw [allTo, check_18, Bool.true_and]
  rw [allTo, check_17, Bool.true_and]
  rw [allTo, check_16, Bool.true_and]
  rw [allTo, check_15, Bool.true_and]
  rw [allTo, check_14, Bool.true_and]
  rw [allTo, check_13, Bool.true_and]
  rw [allTo, check_12, Bool.true_and]
  rw [allTo, check_11, Bool.true_and]
  rw [allTo, check_10, Bool.true_and]
  rw [allTo, check_9, Bool.true_and]
  rw [allTo, check_8, Bool.true_and]
  rw [allTo, check_7, Bool.true_and]
  rw [allTo, check_6, Bool.true_and]
  rw [allTo, check_5, Bool.true_and]
  rw [allTo, check_4, Bool.true_and]
  rw [allTo, check_3, Bool.true_and]
  rw [allTo, check_2, Bool.true_and]
  rw [allTo, check_1, Bool.true_and]
  exact check_0

end Erdos556.Eight
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

theorem step {m u h v t c E L R T F : ℕ} (lo : 2 ≤ m) (hi : m ≤ 23)
    (hu : u ≤ m) (hh : h ≤ u) (hv : v ≤ h) (ht : t ≤ 3)
    (tv : 2 ≤ t → v ≤ 1) (th : 3 ≤ t → h ≤ 1) (tz : v = 0 → t = 0)
    (smallC : c ≤ 13)
    (ext : E ≤ cap8 m)
    (one : E ≤ cap8 (m-v)+m)
    (two : 12 ≤ c → E ≤ cap8 (m-h)+m)
    (three : 13 ≤ c → E ≤ cap8 (m-h)+(m-u))
    (load : R ≤ L)
    (twice : 2*E ≤ L + 2*(cap8 (m-u)+(m-u)*(u-h)) + (m-u)*h)
    (l1 : E ≤ R + cap8 (m-h)) (l2 : E ≤ T + cap8 (m-v))
    (l3 : E ≤ F + cap8 (m-min t 1))
    (budget : u+h+v+t + L+R+T+F ≤ 6*m) :
    E + (u+h+v+t) + c ≤ cap8 (m+6) := by
  have g := extract run_ok hi
  rw [run,if_neg (by omega)] at g
  have a := extract g hu
  have a := extract a hh
  simp only [Bool.or_eq_true,decide_eq_true_eq] at a
  rcases a with a|a
  · omega
  have b := extract a hv
  have b := extract b ht
  simp only [lane,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at b
  rcases b with b|⟨⟨p,q⟩,r⟩
  · omega
  let C := max c 11
  have check : test m u h v t C = true := by
    rcases (show C = 11 ∨ C = 12 ∨ C = 13 by unfold C; omega) with z|z|z
    · rwa [z]
    · rwa [z]
    · rwa [z]
  simp only [test,Bool.or_eq_true,decide_eq_true_eq] at check
  unfold C at check
  omega

end Erdos556.Eight
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C U : Finset V} {a : V → ℕ}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

theorem noC6 (size : 8 ≤ #S) (bound : #S ≤ 29) (h : ¬ Occurs G S 6) :
    edges G S ≤ cap8 #S := by
  have s := extract small_ok bound
  rw [small,if_neg (by omega)] at s
  simp only [Bool.and_eq_true,decide_eq_true_eq] at s
  have lt := s.1.1
  have nf : NoSix G S := by
    intro a ha b hb c hc d hd e he f hf nd ab bc cd de ef fa
    let p : Fin 6 → V := [a,b,c,d,e,f].get
    apply h
    refine ⟨p,List.nodup_iff_injective_get.mp nd,?_,?_⟩
    · simp only [Fin.forall_fin_succ]
      exact ⟨ha,hb,hc,hd,he,hf,fun i => Fin.elim0 i⟩
    · simp only [Fin.forall_fin_succ]
      exact ⟨ab,bc,cd,de,ef,fa,fun i => Fin.elim0 i⟩
  have he := six_quadratic G nf
  by_contra! big
  let k := cap8 #S + 1
  have u : k ≤ edges G S := big
  change 4*#S*k+2*(#S-1)*#S*#S < 4*k*k at lt
  have z : 4*#S < 4*k := Nat.lt_of_mul_lt_mul_right (show 4*#S*k < 4*k*k by omega)
  have z' := Nat.mul_le_mul_right (edges G S-k) z.le
  rw [Nat.mul_sub,Nat.mul_sub] at z'
  have aa := Nat.mul_le_mul_left (4*#S) u
  have bb := Nat.mul_le_mul_left (4*k) u
  have cc := Nat.mul_le_mul_right (edges G S) (Nat.mul_le_mul_left 4 u)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

theorem step_graph (lo : 2 ≤ #U) (hi : #U ≤ 23) (c : ℕ) (smallC : c ≤ 13)
    (cap : ∀ x ∈ U, a x ≤ 6)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ 7)
    (budget : Budget G U a 6) (ih : ∀ T ⊆ U, edges G T ≤ cap8 #T)
    (one : edges G U ≤ cap8 (#U - #(level U a 2))+#U)
    (two : 12 ≤ c → edges G U ≤ cap8 (#U - #(level U a 1))+#U)
    (three : 13 ≤ c → edges G U ≤ cap8 (#U-#(level U a 1)) + (#U-#(level U a 0))) :
    edges G U + (∑ x ∈ U, a x) + c ≤ cap8 (#U+6) := by
  let H := fun i => #(level U a i)
  let L := charge G U a
  have hu : H 0 ≤ #U := card_le_card (filter_subset ..)
  have hh (i : ℕ) : H (i+1) ≤ H i := card_le_card (levelSub (Nat.le_succ i))
  have uniq (i j : ℕ) (ij : 6 ≤ i+j) (nz : 0 < H i) : H j ≤ 1 := by
    obtain ⟨x,hx⟩ := card_pos.mp nz
    obtain ⟨xu,ax⟩ := mem_filter.mp hx
    have ss : level U a j ⊆ {x} := by
      intro y hy
      obtain ⟨yu,ay⟩ := mem_filter.mp hy
      apply mem_singleton.mpr
      by_contra xy
      have := pair y yu x xu xy
      omega
    exact (card_le_card ss).trans (by simp)
  have u3 : H 3 ≤ 1 := by
    by_cases nz : 0 < H 3
    · exact uniq 3 3 (by decide) nz
    · omega
  let t := H 3+H 4+H 5
  have fmt : (∑ x ∈ U, a x) = H 0 + H 1 + H 2 + t := by
    rw [level_area (by decide : 1 ≤ 6) cap]
    change H 0 + (((((0+H 1)+H 2)+H 3)+H 4)+H 5) = _
    unfold t; omega
  have d3 : H 4 ≤ H 3 := hh 3
  have d4 : H 5 ≤ H 4 := hh 4
  have ht : t ≤ 3 := by unfold t;omega
  have tv (h : 2 ≤ t) : H 2 ≤ 1 := uniq 4 2 (by decide) (by unfold t at h;omega)
  have th (h : 3 ≤ t) : H 1 ≤ 1 := uniq 5 1 (by decide) (by unfold t at h;omega)
  have tz (h : H 2 = 0) : t = 0 := by have : H 3 ≤ H 2 := hh 2;unfold t;omega
  have tt : min t 1 = H 3 := by unfold t;omega
  have load : L 1 ≤ L 0 := sum_le_sum_of_subset (levelSub (by decide : 0 ≤ 1))
  have twice := (low_charge G ih a).2
  change 2*edges G U ≤ L 0 + 2*(cap8 (#U-H 0)+(#U-H 0)*(#U-(#U-H 0)-H 1)) +
    (#U-H 0)*H 1 at twice
  rw [show #U-(#U-H 0) = H 0 by omega] at twice
  have levels (i : ℕ) (hi : 1 ≤ i) : edges G U ≤ L i + cap8 (#U-H i) :=
    high_charge G ih i hi
  have bd : H 0+H 1+H 2+t + L 0+L 1+L 2+L 3 ≤ 6*#U := by
    unfold Budget at budget
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at budget
    rw [level_measure (d (retained G a) U) (by decide : 1 ≤ 6) cap,fmt] at budget
    change L 0 + (((((0+L 1)+L 2)+L 3)+L 4)+L 5) + _ ≤ 6*#U at budget
    omega
  rw [fmt]
  exact step lo hi hu (hh 0) (hh 1) ht tv th tz smallC (ih U (Subset.refl _))
    one two three load twice (levels 1 le_rfl) (levels 2 (by decide))
    (by rw [tt]; exact levels 3 (by decide)) bd

end Erdos556.Eight
namespace Erdos556.Eight
open Finset SimpleGraph Six Levels
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem bval (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by by_cases hp : p <;> simp [hp]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

private theorem cert4 : ∀ (ac ad ae af bc bd be bf cd ce cf de df ef : Bool),
    11 ≤ ac.toNat + ad.toNat + ae.toNat + af.toNat + bc.toNat + bd.toNat + be.toNat + bf.toNat + cd.toNat + ce.toNat + cf.toNat + de.toNat + df.toNat + ef.toNat →
    (ac = true ∧ cd = true ∧ de = true ∧ be = true) ∨
    (ad = true ∧ df = true ∧ cf = true ∧ bc = true) ∨
    (ac = true ∧ ce = true ∧ ef = true ∧ bf = true) ∨
    (ae = true ∧ ce = true ∧ cd = true ∧ bd = true) ∨
    (af = true ∧ ef = true ∧ de = true ∧ bd = true) ∨
    (ae = true ∧ ce = true ∧ cf = true ∧ bf = true) ∨
    (ac = true ∧ cd = true ∧ df = true ∧ bf = true) ∨
    (ad = true ∧ de = true ∧ ce = true ∧ bc = true) ∨
    (ac = true ∧ cf = true ∧ ef = true ∧ be = true) := by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem cert5 : ∀ (ac ad ae af bc bd be bf cd ce cf de df ef : Bool),
    12 ≤ ac.toNat + ad.toNat + ae.toNat + af.toNat + bc.toNat + bd.toNat + be.toNat + bf.toNat + cd.toNat + ce.toNat + cf.toNat + de.toNat + df.toNat + ef.toNat →
    (ac = true ∧ cd = true ∧ de = true ∧ ef = true ∧ bf = true) ∨
    (ad = true ∧ df = true ∧ cf = true ∧ ce = true ∧ be = true) ∨
    (ae = true ∧ de = true ∧ df = true ∧ cf = true ∧ bc = true) ∨
    (af = true ∧ ef = true ∧ ce = true ∧ cd = true ∧ bd = true) ∨
    (ac = true ∧ ce = true ∧ de = true ∧ df = true ∧ bf = true) ∨
    (ad = true ∧ de = true ∧ ce = true ∧ cf = true ∧ bf = true) ∨
    (ac = true ∧ cd = true ∧ df = true ∧ ef = true ∧ be = true) := by decide +kernel

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S C : Finset V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem sixForm (hc : #C = 6) {a b : V} (ca : a ∈ C) (cb : b ∈ C)
    (ab : a ≠ b) :
    ∃ c d e f : V, [a,b,c,d,e,f].Nodup ∧ C = {a,b,c,d,e,f} ∧
      edges G C ≤ 1 + ((if G.Adj a c then 1 else 0) + (if G.Adj a d then 1 else 0) + (if G.Adj a e then 1 else 0) + (if G.Adj a f then 1 else 0) + (if G.Adj b c then 1 else 0) + (if G.Adj b d then 1 else 0) + (if G.Adj b e then 1 else 0) + (if G.Adj b f then 1 else 0) + (if G.Adj c d then 1 else 0) + (if G.Adj c e then 1 else 0) + (if G.Adj c f then 1 else 0) + (if G.Adj d e then 1 else 0) + (if G.Adj d f then 1 else 0) + (if G.Adj e f then 1 else 0)) := by
  have h' : b ∈ C.erase a := mem_erase.mpr ⟨ab.symm,cb⟩
  have rem : #((C.erase a).erase b) = 4 := by
    rw [card_erase_of_mem h',card_erase_of_mem ca,hc]
  obtain ⟨c,d,e,f,cd,ce,cf,de,df,ef,eq⟩ := card_eq_four.mp rem
  have hn : a ∉ ({c,d,e,f} : Finset V) := by rw [← eq];simp
  have hm : b ∉ ({c,d,e,f} : Finset V) := by rw [← eq];simp
  have form : C = {a,b,c,d,e,f} := by rw [← eq,insert_erase h',insert_erase ca]
  refine ⟨c,d,e,f,by simp at hn hm ⊢;grind,form,?_⟩
  have hand' := hand G C
  rw [form] at hand' ⊢
  simp only [mem_insert,mem_singleton,not_or] at hn hm
  obtain ⟨ac,ad,ae,af⟩ := hn
  obtain ⟨bc,bd,be,bf⟩ := hm
  simp [-Finset.sum_boole,Six.d,N,card_filter,ab,ac,ad,ae,af,bc,bd,be,bf,cd,ce,cf,de,df,ef,
    G.adj_comm b a,G.adj_comm c a,G.adj_comm d a,G.adj_comm e a,G.adj_comm f a,G.adj_comm c b,G.adj_comm d b,G.adj_comm e b,G.adj_comm f b,G.adj_comm d c,G.adj_comm e c,G.adj_comm f c,G.adj_comm e d,G.adj_comm f d,G.adj_comm f e] at hand'
  have z : (if G.Adj a b then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

private theorem path4 (hc : #C = 6) (dense : 12 ≤ edges G C)
    {a b : V} (ca : a ∈ C) (cb : b ∈ C) (ab : a ≠ b) :
    ∃ u q r : V, u ∈ C ∧ q ∈ C ∧ r ∈ C ∧
      [a,u,q,r,b].Nodup ∧ G.Adj a u ∧ G.Adj u q ∧ G.Adj q r ∧ G.Adj r b := by
  obtain ⟨c,d,e,f,nd,eq,bound⟩ := sixForm G hc ca cb ab
  have z := cert4 (decide (G.Adj a c)) (decide (G.Adj a d)) (decide (G.Adj a e)) (decide (G.Adj a f)) (decide (G.Adj b c)) (decide (G.Adj b d)) (decide (G.Adj b e)) (decide (G.Adj b f)) (decide (G.Adj c d)) (decide (G.Adj c e)) (decide (G.Adj c f)) (decide (G.Adj d e)) (decide (G.Adj d f)) (decide (G.Adj e f))
  simp only [decide_eq_true_eq, bval] at z
  specialize z (by omega)
  simp at nd
  rcases z with
      ⟨ac,cd,de,be⟩
    | ⟨ad,df,cf,bc⟩
    | ⟨ac,ce,ef,bf⟩
    | ⟨ae,ce,cd,bd⟩
    | ⟨af,ef,de,bd⟩
    | ⟨ae,ce,cf,bf⟩
    | ⟨ac,cd,df,bf⟩
    | ⟨ad,de,ce,bc⟩
    | ⟨ac,cf,ef,be⟩
  · exact ⟨c,d,e,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cd,de,be.symm⟩
  · exact ⟨d,f,c,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ad,df,cf.symm,bc.symm⟩
  · exact ⟨c,e,f,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,ce,ef,bf.symm⟩
  · exact ⟨e,c,d,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ae,ce.symm,cd,bd.symm⟩
  · exact ⟨f,e,d,by simp [eq],by simp [eq],by simp [eq],by simp;grind,af,ef.symm,de.symm,bd.symm⟩
  · exact ⟨e,c,f,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ae,ce.symm,cf,bf.symm⟩
  · exact ⟨c,d,f,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cd,df,bf.symm⟩
  · exact ⟨d,e,c,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ad,de,ce.symm,bc.symm⟩
  · exact ⟨c,f,e,by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cf,ef.symm,be.symm⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in
private theorem path5 (hc : #C = 6) (dense : 13 ≤ edges G C)
    {a b : V} (ca : a ∈ C) (cb : b ∈ C) (ab : a ≠ b) :
    ∃ u q r t : V, u ∈ C ∧ q ∈ C ∧ r ∈ C ∧ t ∈ C ∧
      [a,u,q,r,t,b].Nodup ∧ G.Adj a u ∧ G.Adj u q ∧ G.Adj q r ∧ G.Adj r t ∧ G.Adj t b := by
  obtain ⟨c,d,e,f,nd,eq,bound⟩ := sixForm G hc ca cb ab
  have z := cert5 (decide (G.Adj a c)) (decide (G.Adj a d)) (decide (G.Adj a e)) (decide (G.Adj a f)) (decide (G.Adj b c)) (decide (G.Adj b d)) (decide (G.Adj b e)) (decide (G.Adj b f)) (decide (G.Adj c d)) (decide (G.Adj c e)) (decide (G.Adj c f)) (decide (G.Adj d e)) (decide (G.Adj d f)) (decide (G.Adj e f))
  simp only [decide_eq_true_eq, bval] at z
  specialize z (by omega)
  simp at nd
  rcases z with
      ⟨ac,cd,de,ef,bf⟩
    | ⟨ad,df,cf,ce,be⟩
    | ⟨ae,de,df,cf,bc⟩
    | ⟨af,ef,ce,cd,bd⟩
    | ⟨ac,ce,de,df,bf⟩
    | ⟨ad,de,ce,cf,bf⟩
    | ⟨ac,cd,df,ef,be⟩
  · exact ⟨c,d,e,f,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cd,de,ef,bf.symm⟩
  · exact ⟨d,f,c,e,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ad,df,cf.symm,ce,be.symm⟩
  · exact ⟨e,d,f,c,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ae,de.symm,df,cf.symm,bc.symm⟩
  · exact ⟨f,e,c,d,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,af,ef.symm,ce.symm,cd,bd.symm⟩
  · exact ⟨c,e,d,f,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,ce,de.symm,df,bf.symm⟩
  · exact ⟨d,e,c,f,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ad,de,ce.symm,cf,bf.symm⟩
  · exact ⟨c,d,f,e,by simp [eq],by simp [eq],by simp [eq],by simp [eq],by simp;grind,ac,cd,df,ef.symm,be.symm⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem witness {a b c d e f g h : V} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S) (hg : g ∈ S) (hh : h ∈ S)
    (nd : [a,b,c,d,e,f,g,h].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fg : G.Adj f g) (gh : G.Adj g h) (ha' : G.Adj h a) : Occurs G S 8 := by
  let p : Fin 8 → V := [a,b,c,d,e,f,g,h].get
  refine ⟨p,List.nodup_iff_injective_get.mp nd,?_,?_⟩
  · simp only [Fin.forall_fin_succ]
    exact ⟨ha,hb,hc,hd,he,hf,hg,hh,fun i => Fin.elim0 i⟩
  · simp only [Fin.forall_fin_succ]
    exact ⟨ab,bc,cd,de,ef,fg,gh,ha',fun i => Fin.elim0 i⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

private theorem disjoint12 (hc : #C = 6) (sub : C ⊆ S)
    (free : ¬ Occurs G S 8) (dense : 12 ≤ edges G C) {x y z : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (xz : G.Adj x z) (yz : G.Adj y z)
    (dx : 1 < d G C x) (dy : 1 < d G C y) : False := by
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < #(N G C y) from Nat.lt_trans (by decide) dy)
  obtain ⟨a,ha,ab⟩ := exists_mem_ne (s:=N G C x) dx b
  obtain ⟨ca,xa⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  obtain ⟨r,t,u,hr,ht,hu,nd,ar,rt,tu,ub⟩ := path4 G hc dense ca cb ab
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  obtain ⟨zs,zn⟩ := mem_sdiff.mp hz
  have nx := xz.ne
  have ny := yz.ne
  apply free
  apply witness G (sub ca) (sub hr) (sub ht) (sub hu) (sub cb) ys zs xs _
    ar rt tu ub yb.symm yz xz.symm xa
  simp at nd ⊢
  grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

private theorem zero13 (hc : #C = 6) (sub : C ⊆ S)
    (free : ¬ Occurs G S 8) (dense : 13 ≤ edges G C) {x y : V}
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (adj : G.Adj x y)
    (dx : 1 < d G C x) : d G C y = 0 := by
  by_contra ne
  obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero ne : 0 < #(N G C y))
  obtain ⟨a,ha,ab⟩ := exists_mem_ne (s:=N G C x) dx b
  obtain ⟨ca,xa⟩ := mem_filter.mp ha
  obtain ⟨cb,yb⟩ := mem_filter.mp hb
  obtain ⟨r,t,u,w,hr,ht,hu,hw,nd,ar,rt,tu,uw,wb⟩ := path5 G hc dense ca cb ab
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  have xy := adj.ne
  apply free
  apply witness G (sub ca) (sub hr) (sub ht) (sub hu) (sub hw) (sub cb) ys xs _
    ar rt tu uw wb yb.symm adj.symm xa
  simp at nd ⊢
  grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

theorem edge_cap (hc : #C = 6) (sub : C ⊆ S)
    (free : ¬ Occurs G S 8) (dense : 12 ≤ edges G C) :
    let U := S \ C
    let H := level U (d G C) 1
    edges G U ≤ edges G (U \ H) + #U ∧
    (13 ≤ edges G C → edges G U ≤ edges G (U \ H) + (#U - #(level U (d G C) 0))) := by
  let U := S \ C
  let H := level U (d G C) 1
  let P := level U (d G C) 0
  have hs : H ⊆ U := filter_subset _ _
  have ps : P ⊆ U := filter_subset _ _
  have one (z : V) (hz : z ∈ U) : d G H z ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xt,zx⟩ := mem_filter.mp hx
    obtain ⟨yt,zy⟩ := mem_filter.mp hy
    by_contra xy
    exact disjoint12 G hc sub free dense (hs xt) (hs yt) hz xy zx.symm zy.symm
      (mem_filter.mp xt).2 (mem_filter.mp yt).2
  have t : edges G U ≤ edges G (U \ H) + ∑ y ∈ U, d G H y := by
    have eq : (∑ x ∈ H, d G U x) = ∑ z ∈ U, d G H z := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G H U (fun _ => 1)
    have e := split_edges G hs
    rw [sum_congr rfl (fun x _ => split_d G hs x),sum_add_distrib,hand] at eq
    omega
  constructor
  · exact t.trans (Nat.add_le_add_left (le_trans (sum_le_sum one) (by simp [U])) _)
  intro den
  apply t.trans
  apply Nat.add_le_add_left
  have zero : ∑ y ∈ P, d G H y = 0 := by
    refine sum_eq_zero fun y hy => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro x hx
    obtain ⟨xt,yx⟩ := mem_filter.mp hx
    have := zero13 G hc sub free den (hs xt) (ps hy) yx.symm (mem_filter.mp xt).2
    exact (Nat.ne_of_lt (mem_filter.mp hy).2) this.symm
  rw [← sum_sdiff ps,zero,Nat.add_zero]
  exact le_trans (sum_le_sum (fun z hz => one z (mem_sdiff.mp hz).1))
    (by simp only [sum_const_nat,Nat.mul_one,card_sdiff_of_subset ps]; exact le_rfl)
end Erdos556.Eight

namespace Erdos556.Eight
open Finset SimpleGraph Six Levels
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

theorem upper {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (size : #S ≤ 29) (free : ¬ Occurs G S 8) : edges G S ≤ cap8 #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have sm := extract small_ok size
    by_cases little : #S < 8
    · rw [small,if_pos little] at sm
      exact (bound_edges G S).trans (of_decide_eq_true sm)
    by_cases cy : Occurs G S 6
    case neg => exact noC6 G (by omega) size cy
    obtain ⟨f,fi,fm,fe⟩ := cy
    let C := univ.image f
    have sub : C ⊆ S := by
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact fm i
    have hc : #C = 6 := by simp [C,card_image_of_injective _ fi]
    have cycle : Occurs G C 6 :=
      ⟨f,fi,fun i => mem_image_of_mem _ (mem_univ i), fe⟩
    let U := S \ C
    let a := d G C
    have eq : #U = #S-6 := by unfold U;rw [card_sdiff_of_subset sub,hc]
    have us : U ⊆ S := sdiff_subset
    have smallU : #U < #S := by omega
    have ext : ∀ T ⊆ U, edges G T ≤ cap8 #T := by
      intro T hs
      have sz := (card_le_card hs).trans_lt smallU
      refine ih T (Finset.ssubset_iff_subset_ne.mpr ⟨hs.trans us,fun h => by rw [h] at sz;omega⟩)
        (by omega) ?_
      rintro ⟨w,wi,wm,we⟩
      exact free ⟨w,wi,fun i => us (hs (wm i)),we⟩
    have er (i : ℕ) : edges G (U \ level U a i) ≤ cap8 (#U-#(level U a i)) := by
      have ls : level U a i ⊆ U := filter_subset _ _
      rw [← card_sdiff_of_subset ls]
      exact ext _ sdiff_subset
    have edgeeq : edges G S = edges G U + edges G C + ∑ x ∈ U, a x := by
      have r : (∑ x ∈ C, d G U x) = ∑ y ∈ U, a y := by
        simpa only [a,d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
      rw [split_edges G sub,r]
    have cap : ∀ x ∈ U, a x ≤ 6 :=
      fun x _ => (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans hc.le
    by_cases hi : 13 < edges G C
    · have dense : pairs 6 - (6-4) < edges G C := hi
      have shape := near_shape G S C (by decide) sub hc free dense
      have ec := bound_edges G C
      rw [hc,show pairs 6 = 15 by decide] at ec
      rw [small,if_neg little] at sm
      simp only [Bool.and_eq_true,decide_eq_true_eq] at sm
      rw [← eq] at sm
      unfold a at edgeeq
      rcases near_delete G ext shape cap with h|⟨u,h',h⟩
      · have := sm.1.2;omega
      · have := of_decide_eq_true (extract sm.2 h');omega
    have triple : edges G U ≤ cap8 (#U - #(level U a 2)) + #U :=
      le_trans (triple_bound G hc sub cycle free) (Nat.add_le_add_right (er 2) _)
    have two (den : 12 ≤ edges G C) : edges G U ≤ cap8 (#U - #(level U a 1)) + #U :=
      le_trans (edge_cap G hc sub free den).1 (Nat.add_le_add_right (er 1) _)
    have three (den : 13 ≤ edges G C) :
        edges G U ≤ cap8 (#U - #(level U a 1)) + (#U-#(level U a 0)) :=
      le_trans ((edge_cap G hc sub free (by omega)).2 den) (Nat.add_le_add_right (er 1) _)
    have cost := step_graph G (U:=U) (a:=a) (by omega) (by omega) (edges G C)
      (by omega) cap (pair_cap G (by decide) hc sub cycle free)
      (EvenCore.charge G (by decide) (by decide) hc sub cycle free) ext triple two three
    rw [show #U+6 = #S by omega] at cost
    omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
set_option synthInstance.maxSize 4096 in

theorem ramsey_eight : RamseyCycle 8 29 := by
  apply ramsey_of_upper (p:=cap8) (by decide) (by decide)
  intro c k S _ free
  exact upper (c.colourGraph k) S (by simpa using card_le_univ S) free

end Erdos556.Eight
end

namespace Erdos556


/-- Every even order at the exact claimed host size. -/
theorem even_all (n : Nat) (lo : 4 ≤ n) (parity : n % 2 = 0) : OrderBound n := by
  by_cases h : 14 ≤ n
  · by_cases hi : n ≤ 48
    · exact Mid.ramsey_mid n h hi parity
    · exact EvenCore.ramsey_even_large n (by omega) parity
  have cases : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact order_four
  · exact Six.ramsey_six
  · exact Eight.ramsey_eight
  · exact Levels.ramsey_ten
  · exact Levels.ramsey_twelve

end Erdos556

theorem OMA.solution : OMA.R_oeis_a389335_R2.H1 := by
  intro n hn hp c sy
  obtain ⟨f,k,hf,he⟩ := Erdos556.even_all n hn hp ⟨c,sy⟩
  exact ⟨f,k,fun {_ _} h => hf _ _ h,he⟩
