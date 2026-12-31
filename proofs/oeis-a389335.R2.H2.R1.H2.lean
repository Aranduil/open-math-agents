import OMAReductions.R_oeis_a389335_R2_H2_R1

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

namespace Heptagon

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

-- SevenExtremal
section
namespace Erdos556.SevenExtremal
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n : Nat} {S : Finset V} {p : Nat → V}

section Chords
omit [DecidableEq V] [DecidableRel G.Adj]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem outer (lo : 7 ≤ n)
    (mem : ∀ t, t < n → p t ∈ S)
    (inj : ∀ i j, i < n → j < n → p i = p j → i = j)
    (path : ∀ t, t+1 < n → G.Adj (p t) (p (t+1)))
    {i j : Nat} (hi : i ≤ 5) (hj : j = n-6+i)
    (a : G.Adj (p 0) (p j)) (b : G.Adj (p (n-1)) (p i)) :
    Occurs G S 7 := by
  let f := fun t : Nat => if t ≤ i then t else n+i-t
  have bound (t : Nat) (lt : t < 7) : f t < n := by unfold f;split <;> omega
  refine occurs_nat G (w:=fun t => p (f t)) (fun t ht => mem _ (bound t ht)) ?_ ?_ ?_
  · intro r s hr hs e
    have h := inj _ _ (bound r hr) (bound s hs) e
    unfold f at h;split_ifs at h <;> omega
  · intro t ht
    rcases lt_trichotomy t i with h|h|h
    · simp only [f,if_pos h.le,if_pos (by omega : t+1 ≤ i)]
      exact path _ (by omega)
    · subst t
      rw [show f i=i from if_pos le_rfl,show f (i+1)=n-1 by unfold f;split <;> omega]
      exact b.symm
    · rw [show f t=f (t+1)+1 by unfold f;split_ifs <;> omega]
      exact (path _ (by unfold f;split <;> omega)).symm
  · change G.Adj (p (f 6)) (p (f 0))
    rw [show f 6=j by unfold f;split <;> omega,show f 0=0 from if_pos (Nat.zero_le _)]
    exact a.symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem inner (lo : 7 ≤ n)
    (mem : ∀ t, t < n → p t ∈ S)
    (inj : ∀ i j, i < n → j < n → p i = p j → i = j)
    (path : ∀ t, t+1 < n → G.Adj (p t) (p (t+1)))
    (close : G.Adj (p (n-1)) (p 0)) {j : Nat} (pos : 1 ≤ j) (hj : j < n-6)
    (a : G.Adj (p 0) (p j)) (b : G.Adj (p (n-1)) (p (j+4))) :
    Occurs G S 7 := by
  let f := fun t : Nat => if t = 0 then 0 else if t=6 then n-1 else j+t-1
  have bound (t) (lt : t < 7) : f t < n := by unfold f;split_ifs <;> omega
  refine occurs_nat G (w:=fun t => p (f t)) (fun t ht => mem _ (bound t ht)) ?_ ?_ ?_
  · intro r s hr hs e
    have h := inj _ _ (bound r hr) (bound s hs) e
    unfold f at h;split_ifs at h <;> omega
  · intro t ht
    by_cases z : t=0
    · subst t
      simpa [f] using a
    by_cases h : t=5
    · subst t
      simpa [f] using b.symm
    rw [show f (t+1)=f t+1 by unfold f;split_ifs <;> omega]
    exact path _ (by unfold f;split_ifs <;> omega)
  · exact close
end Chords
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem endSum (lo : 7 ≤ n) (size : #S=n)
    (mem : ∀ t, t < n → p t ∈ S)
    (inj : ∀ i j, i < n → j < n → p i = p j → i = j)
    (path : ∀ t, t+1 < n → G.Adj (p t) (p (t+1)))
    (close : G.Adj (p (n-1)) (p 0)) (avoid : ¬ Occurs G S 7) :
    d G S (p 0) + d G S (p (n-1)) ≤ n := by
  let I := range n
  have pi : Set.InjOn p I := fun i hi j hj => inj i j (mem_range.mp hi) (mem_range.mp hj)
  have eq : I.image p = S := eq_of_subset_of_card_le
    (fun _ hx => by obtain ⟨i,hi,rfl⟩ := mem_image.mp hx; exact mem i (mem_range.mp hi))
    (by rw [card_image_of_injOn pi,card_range,size])
  let A := I.filter fun j => G.Adj (p 0) (p j)
  let B := I.filter fun i => G.Adj (p (n-1)) (p i)
  have card (x : V) : d G S x = #(I.filter fun i => G.Adj x (p i)) := by
    unfold d N
    rw [← eq,filter_image,card_image_of_injOn (pi.mono (filter_subset ..))]
  rw [card,card]
  change #A + #B ≤ n
  let f := fun j : Nat => if n-6 ≤ j then j-(n-6) else j+4
  have ends (j) (hj : j ∈ A.erase 1) : 2 ≤ j ∧ j < n := by
    obtain ⟨ne,h⟩ := mem_erase.mp hj
    obtain ⟨m,a⟩ := mem_filter.mp h
    have z : j ≠ 0 := by rintro rfl;exact a.ne rfl
    exact ⟨by omega,mem_range.mp m⟩
  have fi : Set.InjOn f (A.erase 1) := by
    intro i hi j hj e
    have := ends i hi
    have := ends j hj
    unfold f at e;split_ifs at e <;> omega
  have dis : Disjoint ((A.erase 1).image f) B := by
    rw [Finset.disjoint_left]
    intro i hi bi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨l,u⟩ := ends j hj
    have a := (mem_filter.mp (mem_erase.mp hj).2).2
    have b := (mem_filter.mp bi).2
    unfold f at b
    split at b
    · exact avoid (outer G lo mem inj path (by omega) (by omega) a b)
    · exact avoid (inner G lo mem inj path close (by omega) (by omega) a b)
  have sub : (A.erase 1).image f ∪ B ⊆ range (n-1) := by
    intro r hr
    apply mem_range.mpr
    rcases mem_union.mp hr with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have := ends j hj
      unfold f;split <;> omega
    · obtain ⟨m,a⟩ := mem_filter.mp h
      have := mem_range.mp m
      have ne : r ≠ n-1 := fun e => a.ne (congrArg p e.symm)
      omega
  have total := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injOn fi,card_range] at total
  by_cases one : 1 ∈ A
  · have := card_erase_add_one one;omega
  · rw [erase_eq_of_notMem one] at total;omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem hamBound (lo : 7 ≤ n) (size : #S=n)
    (cycle : Occurs G S n) (avoid : ¬ Occurs G S 7) :
    4 * edges G S ≤ n*n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v,vi,vm,va⟩ := cycle
  let a := Fin.ofNat n (n-1)
  have cap (i : Fin n) : d G S (v i) + d G S (v (i+a)) ≤ n := by
    let p := fun j => v (i+Fin.ofNat n j)
    have path (t : Nat) : G.Adj (p t) (p (t+1)) := by
      have e := va (i+Fin.ofNat n t)
      rw [next_eq_add_one (by omega),add_assoc,← EvenCore.ofSucc (by omega)] at e
      exact e
    have end' := path (n-1)
    rw [show n-1+1=n by omega,show p n=p 0 by simp [p]] at end'
    have inj (r s) (hr : r < n) (hs : s < n) (e : p r=p s) : r=s := by
      have eq := congrArg Fin.val (add_left_cancel (vi e))
      simpa [Fin.val_ofNat,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] using eq
    have w := endSum G lo size (p:=p) (fun _ _ => vm _) inj (fun t _ => path t) end' avoid
    rwa [show p 0=v i by simp [p]] at w
  have eq : univ.image v = S := eq_of_subset_of_card_le
    (fun _ hx => by obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact vm _)
    (by rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin,size])
  have deg : (∑ i, d G S (v i)) = 2 * edges G S := by
    rw [← sum_image (f:=d G S) vi.injOn,eq,hand]
  have shift : (∑ i, d G S (v (i+a))) = 2 * edges G S :=
    (Equiv.sum_comp (Equiv.addRight a) (fun i => d G S (v i))).trans deg
  have total := sum_le_sum (s:=univ) fun i _ => cap i
  rw [sum_add_distrib,shift,deg,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at total
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ham (lo : 3 ≤ n) (size : #S=n)
    (sum : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬G.Adj x y → n ≤ d G S x + d G S y) :
    Occurs G S n := by
  let v := (equivFinOfCardEq size).symm
  exact close_loose G size (Subset.refl _) (fun _ hx _ hy e a =>
    Or.inl (size.trans_le (sum _ hx _ hy e a))) lo
    ⟨fun i => v i,fun _ _ h => v.injective (Subtype.ext h),
      fun i => (v i).property,fun _ => Or.inr ⟨(v _).property,(v _).property⟩⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem residual (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) (xy : x ≠ y) :
    edges G S ≤ pairs (#S-1-1) + d G S x + d G S y := by
  have h1 := edge_remove G hx
  have hy' : y ∈ S.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  have h2 := edge_remove G hy'
  have hi : d G (S.erase x) y ≤ d G S y :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  have b := bound_edges G ((S.erase x).erase y)
  rw [card_erase_of_mem hy',card_erase_of_mem hx] at b
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem seven (size : #S=7) (avoid : ¬ Occurs G S 7) :
    edges G S ≤ 16 ∧ (16 ≤ edges G S → ∃ x ∈ S, d G S x ≤ 1) := by
  have cut : ∃ x ∈ S, ∃ y ∈ S, x≠y ∧ d G S x + d G S y < 7 := by
    by_contra! h
    exact avoid (ham G (by decide) size (fun _ hx _ hy e _ => h _ hx _ hy e))
  obtain ⟨x,hx,y,hy,xy,b⟩ := cut
  have r := residual G x hx y hy xy
  rw [size,show pairs (7-1-1)=10 by decide] at r
  refine ⟨by omega,fun lower => ?_⟩
  obtain ⟨z,hz,dz⟩ : ∃ z ∈ S, d G S z ≤ 3 := by
    by_cases a : d G S x ≤ 3
    · exact ⟨x,hx,a⟩
    exact ⟨y,hy,by omega⟩
  refine ⟨z,hz,?_⟩
  by_contra! bad
  let C := S.erase z
  have cc : #C=6 := by rw [card_erase_of_mem hz,size]
  have e := edge_remove G hz
  have ore : Ore G C S := by
    intro u hu w hw uw _
    have q := residual G u hu w hw uw
    rw [cc,show pairs (6-1-1)=6 by decide] at q
    left
    change edges G S ≤ edges G C + _ at e
    omega
  obtain ⟨a,ha,c,hc,ne⟩ := one_lt_card.mp (show 1 < #(N G S z) from bad)
  obtain ⟨sa,za⟩ := mem_filter.mp ha
  obtain ⟨sc,zc⟩ := mem_filter.mp hc
  have ca : a ∈ C := mem_erase.mpr ⟨za.ne.symm,sa⟩
  have c' : c ∈ C := mem_erase.mpr ⟨zc.ne.symm,sc⟩
  have path : [a,z,c].IsChain (joins G C) := by
    exact List.IsChain.cons_cons (Or.inl za.symm) (List.IsChain.cons_cons (Or.inl zc) (by simp))
  have support : C ∪ [a,z,c].toFinset = S := by
    ext w
    simp only [C,mem_union,mem_erase,List.mem_toFinset,List.mem_cons,List.not_mem_nil]
    grind
  exact avoid (close_loose G size (erase_subset ..) ore (by decide)
    (loose_of_prefix G _ (by simp [za.ne.symm,zc.ne,ne]) (by simp) path ca c' support size))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem dropVertex (lo : 7 ≤ n) (size : #S=n) (avoid : ¬ Occurs G S 7)
    (dense : n*n < 4 * edges G S) :
    ∃ x ∈ S, 2*d G S x < n ∧ ¬ Occurs G (S.erase x) 7 := by
  have low : ∃ x ∈ S, 2*d G S x < n := by
    by_contra! full
    apply Nat.not_le_of_gt dense
    apply hamBound G lo size _ avoid
    apply ham G (by omega) size
    intro x hx y hy _ _
    have := full x hx
    have := full y hy
    omega
  obtain ⟨x,hx,h⟩ := low
  refine ⟨x,hx,h,?_⟩
  rintro ⟨v,vi,vm,va⟩
  exact avoid ⟨v,vi,fun i => (mem_erase.mp (vm i)).2,va⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem eight (size : #S=8) (avoid : ¬ Occurs G S 7) : edges G S ≤ 18 := by
  by_contra! dense
  obtain ⟨x,hx,dx,no⟩ := dropVertex G (by decide) size avoid (by omega)
  have h := edge_remove G hx
  obtain ⟨y,hy,dy⟩ := (seven G (by rw [card_erase_of_mem hx,size]) no).2 (by omega)
  have e := split_d G (singleton_subset_iff.mpr hx) y
  rw [sdiff_singleton_eq_erase] at e
  have a : d G {x} y ≤ 1 := (card_le_card (filter_subset ..)).trans (card_singleton _).le
  have ys := (mem_erase.mp hy).2
  have ex := edge_remove G ys
  have no' : ¬ Occurs G (S.erase y) 7 := by
    rintro ⟨v,vi,vm,va⟩
    exact avoid ⟨v,vi,fun i => (mem_erase.mp (vm i)).2,va⟩
  have := (seven G (by rw [card_erase_of_mem ys,size]) no').1
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem nine (size : #S=9) (avoid : ¬ Occurs G S 7) : edges G S ≤ 22 := by
  by_contra! dense
  obtain ⟨x,hx,dx,no⟩ := dropVertex G (by decide) size avoid (by omega)
  have h := edge_remove G hx
  have := eight G (by rw [card_erase_of_mem hx,size]) no
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ten (size : #S=10) (avoid : ¬ Occurs G S 7) : edges G S ≤ 26 := by
  by_contra! dense
  obtain ⟨x,hx,dx,no⟩ := dropVertex G (by decide) size avoid (by omega)
  have h := edge_remove G hx
  have := nine G (by rw [card_erase_of_mem hx,size]) no
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cap (avoid : ¬ Occurs G S 7) :
    (#S=7 → edges G S ≤ 16) ∧ (#S=8 → edges G S ≤ 18) ∧
    (#S=9 → edges G S ≤ 22) ∧ (#S=10 → edges G S ≤ 26) :=
  ⟨fun sz => (seven G sz avoid).1,fun sz => eight G sz avoid,
    fun sz => nine G sz avoid,fun sz => ten G sz avoid⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem colourCap {c : Coloring 25} {r : Color} (avoid : ¬HasMonoCycle c 7)
    (T : Finset (Vertex 25)) :
    let w := ∑ x ∈ T, #((T.erase x).filter fun y => c.color x y = r)
    (#T=7 → w≤32) ∧ (#T=8 → w≤36) ∧ (#T=9 → w≤44) ∧ (#T=10 → w≤52) := by
  have no : ¬ Occurs (c.colourGraph r) T 7 := by
    rintro ⟨v,vi,_,va⟩
    exact avoid ⟨v,r,fun _ _ h => vi h,fun i => (va i).2⟩
  have eq (x : Vertex 25) :
      #((T.erase x).filter fun y => c.color x y = r) = d (c.colourGraph r) T x := by
    unfold d N
    congr 1
    ext y
    rw [mem_filter,mem_erase,mem_filter]
    change _ ↔ y ∈ T ∧ x ≠ y ∧ c.color x y = r
    grind
  dsimp only
  simp_rw [eq,hand]
  obtain ⟨a,b,e,f⟩ := cap _ no
  exact ⟨fun h => by have := a h;omega,fun h => by have := b h;omega,
    fun h => by have := e h;omega,fun h => by have := f h;omega⟩
end Erdos556.SevenExtremal
end

-- SevenNearHamilton
section
namespace Erdos556.SevenExtremal
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {n k : Nat} {S : Finset V}

def cone : SimpleGraph (Option V) where
  Adj u v := match u,v with
    | some x,some y => G.Adj x y
    | none,none => False
    | _,_ => True
  symm := ⟨by intro u v;cases u <;> cases v <;> simp [SimpleGraph.adj_comm]⟩
  loopless := ⟨by intro x;cases x <;> simp⟩

structure Span (S : Finset V) (n : Nat) (p : Nat → V) : Prop where
  mem : ∀ t, t < n → p t ∈ S
  inj : ∀ i j, i < n → j < n → p i = p j → i = j
  path : ∀ t, t+1 < n → G.Adj (p t) (p (t+1))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem spanning (big : 2 ≤ k) (size : #S=2*k+1)
    (deg : ∀ x ∈ S, k ≤ d G S x) : ∃ p, Span G S (2*k+1) p := by
  classical
  let T := insert (none : Option V) (S.image some)
  have si : Function.Injective (@some V) := fun _ _ e => Option.some.inj e
  have card : #T=2*k+2 := by
    rw [card_insert_of_notMem (by simp),card_image_of_injective _ si,size]
  have low (u) (hu : u ∈ T) : k+1 ≤ d (cone G) T u := by
    cases u with
    | none =>
      have sub : S.image some ⊆ N (cone G) T none := by
        intro x hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem some hv),trivial⟩
      have c := card_le_card sub
      rw [card_image_of_injective _ si,size] at c
      exact le_trans (by omega) c
    | some x =>
      have hx : x ∈ S := by simpa [T] using hu
      have sub : insert (none : Option V) ((N G S x).image some) ⊆ N (cone G) T (some x) := by
        intro y hy
        rcases mem_insert.mp hy with rfl|h
        · exact mem_filter.mpr ⟨mem_insert_self ..,trivial⟩
        obtain ⟨z,hz,rfl⟩ := mem_image.mp h
        obtain ⟨m,a⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem some m),a⟩
      have c := card_le_card sub
      rw [card_insert_of_notMem (by simp),card_image_of_injective _ si] at c
      exact (Nat.add_le_add_right (deg _ hx) 1).trans c
  obtain ⟨v,vi,vm,va⟩ := ham (cone G) (by omega) card (by
    intro u hu w hw _ _
    have := low _ hu
    have := low _ hw
    omega)
  have eq : univ.image v = T := eq_of_subset_of_card_le
    (fun _ hx => by obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact vm _)
    (by rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin,card])
  obtain ⟨a,_,ha⟩ := mem_image.mp (show none ∈ univ.image v by rw [eq];exact mem_insert_self ..)
  let m := 2*k+2
  have : NeZero m := ⟨by unfold m;omega⟩
  let t := fun i => a+Fin.ofNat m (i+1)
  have non (i) (hi : i < 2*k+1) : v (t i) ≠ none := by
    intro h
    have e := vi (h.trans ha.symm)
    have z : Fin.ofNat m (i+1)=0 := add_left_cancel (e.trans (add_zero a).symm)
    have := congrArg Fin.val z
    rw [Fin.val_ofNat,Nat.mod_eq_of_lt (by unfold m;omega),Fin.val_zero] at this
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #S by omega)
  let p := fun i => (v (t i)).getD x
  have val (i) (hi : i < 2*k+1) : v (t i) = some (p i) := by
    obtain ⟨y,h⟩ := Option.ne_none_iff_exists.mp (non _ hi)
    simp [p,← h]
  refine ⟨p,?_,?_,?_⟩
  · intro i hi
    have h := vm (t i)
    rwa [val i hi,show some (p i) ∈ T ↔ p i ∈ S by simp [T]] at h
  · intro i j hi hj e
    have h := vi ((val i hi).trans ((congrArg some e).trans (val j hj).symm))
    have eq' := congrArg Fin.val (add_left_cancel h)
    rw [Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at eq'
    omega
  · intro i hi
    have h := va (t i)
    have e : next (t i) = t (i+1) := by
      unfold t
      rw [next_eq_add_one (by omega),add_assoc,EvenCore.ofSucc (by unfold m;omega) (i+1)]
    rw [e,val i (by omega),val _ hi] at h
    exact h

section Route
omit [DecidableEq V] [DecidableRel G.Adj]
variable {p : Nat → V}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem bypass (h : Span G S n p) {i r : Nat} (ri : i+1+r < n)
    (a : G.Adj (p 0) (p (i+1+r))) (b : G.Adj (p (n-1)) (p i)) :
    Occurs G S (n-r) := by
  let q := fun t : Nat => if t ≤ i then t else n+i-t
  have bound (t) (ht : t<n-r) : q t<n := by unfold q;split <;> omega
  refine occurs_nat G (w:=fun t => p (q t)) (fun t ht => h.mem _ (bound _ ht)) ?_ ?_ ?_
  · intro u w hu hw e
    have z := h.inj _ _ (bound _ hu) (bound _ hw) e
    unfold q at z;split_ifs at z <;> omega
  · intro t ht
    rcases lt_trichotomy t i with l|l|l
    · simp only [q,if_pos l.le,if_pos (by omega : t+1 ≤ i)]
      exact h.path _ (by omega)
    · subst t
      rw [show q i=i from if_pos le_rfl,show q (i+1)=n-1 by unfold q;split <;> omega]
      exact b.symm
    · rw [show q t=q (t+1)+1 by unfold q;split_ifs <;> omega]
      exact (h.path _ (by unfold q;split <;> omega)).symm
  · rw [show q (n-r-1)=i+1+r by unfold q;split <;> omega,show q 0=0 from if_pos (Nat.zero_le _)]
    exact a.symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bridge (h : Span G S n p) {i j : Nat} (gap : i+1 < j) (end' : j<n)
    (a : G.Adj (p 0) (p (i+1))) (b : G.Adj (p (n-1)) (p (j-1)))
    (e : G.Adj (p i) (p j)) : Occurs G S n := by
  let q := fun t : Nat => if t ≤ i then i-t else if t<j then t else j+n-1-t
  have bound (t) (ht : t<n) : q t<n := by unfold q;split_ifs <;> omega
  refine occurs_nat G (w:=fun t => p (q t)) (fun t ht => h.mem _ (bound _ ht)) ?_ ?_ ?_
  · intro u w hu hw eq
    have z := h.inj _ _ (bound _ hu) (bound _ hw) eq
    unfold q at z;split_ifs at z <;> omega
  · intro t ht
    rcases lt_trichotomy t i with l|l|l
    · rw [show q t=q (t+1)+1 by unfold q;split_ifs <;> omega]
      exact (h.path _ (by unfold q;split_ifs <;> omega)).symm
    · subst t
      rw [show q i=0 by unfold q;split_ifs <;> omega,
        show q (i+1)=i+1 by unfold q;split_ifs <;> omega]
      exact a
    rcases lt_trichotomy (t+1) j with u|u|u
    · rw [show q (t+1)=q t+1 by unfold q;split_ifs <;> omega]
      exact h.path _ (by unfold q;split_ifs <;> omega)
    · rw [show q t=j-1 by unfold q;split_ifs <;> omega,
        show q (t+1)=n-1 by unfold q;split_ifs <;> omega]
      exact b.symm
    · rw [show q t=q (t+1)+1 by unfold q;split_ifs <;> omega]
      exact (h.path _ (by unfold q;split_ifs <;> omega)).symm
  · rw [show q (n-1)=j by unfold q;split_ifs <;> omega,
      show q 0=i by unfold q;split_ifs <;> omega]
    exact e.symm
end Route
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem nearHam (big : 2 ≤ k) (size : #S=2*k+1)
    (deg : ∀ x ∈ S, k ≤ d G S x) (no : ¬ Occurs G S (2*k+1))
    (no' : ¬ Occurs G S (2*k)) :
    ∃ z ∈ S, ∃ A B : Finset V, #A=k ∧ #B=k ∧ Disjoint A B ∧
      A ∪ B = S.erase z ∧ ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y := by
  obtain ⟨p,h⟩ := spanning G big size deg
  let m := 2*k
  have im : (range (m+1)).image p = S := eq_of_subset_of_card_le
    (by intro x hx;obtain ⟨i,hi,rfl⟩ := mem_image.mp hx;exact h.mem _ (mem_range.mp hi))
    (by rw [card_image_of_injOn (show Set.InjOn p (range (m+1)) from fun i hi j hj =>
      h.inj i j (mem_range.mp hi) (mem_range.mp hj)),card_range,size])
  let A := (range m).filter fun i => G.Adj (p 0) (p (i+1))
  let B := (range m).filter fun i => G.Adj (p m) (p i)
  have ca : k ≤ #A := by
    have sub : N G S (p 0) ⊆ A.image (fun i => p (i+1)) := by
      intro x hx
      obtain ⟨xs,a⟩ := mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (im.symm ▸ xs)
      cases i with
      | zero => exact False.elim (a.ne rfl)
      | succ j => exact mem_image.mpr ⟨j,mem_filter.mpr
          ⟨mem_range.mpr (Nat.lt_of_succ_lt_succ (mem_range.mp hi)),a⟩,rfl⟩
    exact (deg _ (h.mem 0 (by omega))).trans ((card_le_card sub).trans card_image_le)
  have cb : k ≤ #B := by
    have sub : N G S (p m) ⊆ B.image p := by
      intro x hx
      obtain ⟨xs,a⟩ := mem_filter.mp hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (im.symm ▸ xs)
      have lt := mem_range.mp hi
      have ne : m≠i := fun e => a.ne (congrArg p e)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩,rfl⟩
    exact (deg _ (h.mem m (Nat.lt_succ_self _))).trans ((card_le_card sub).trans card_image_le)
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨r,a⟩ := mem_filter.mp hi
    have l : i < 2*k := mem_range.mp r
    exact no (bypass G h (r:=0) (by omega) a (mem_filter.mp hj).2)
  have eq : A ∪ B = range m := eq_of_subset_of_card_le
    (union_subset (filter_subset ..) (filter_subset ..))
    (by rw [card_range,card_union_of_disjoint dis];unfold m;omega)
  have prop (i j) (ib : i ∈ B) (le : i ≤ j) (jm : j < m) : j ∈ B := by
    induction j,le using Nat.le_induction with
    | base => exact ib
    | succ j _ ih =>
      have b := (mem_filter.mp (ih (by omega))).2
      have u : j+1 ∈ A ∪ B := eq.symm ▸ mem_range.mpr jm
      apply (mem_union.mp u).resolve_left
      intro a
      have l : j+1 < 2*k := jm
      have r := bypass G h (i:=j) (r:=1) (by omega) (mem_filter.mp a).2 b
      rw [Nat.add_sub_cancel] at r
      exact no' r
  have left (i) (hi : i<k) : i ∈ A := by
    have u : i ∈ A ∪ B := by rw [eq,mem_range];unfold m;omega
    apply (mem_union.mp u).resolve_right
    intro ib
    have sub : A ⊆ range i := by
      intro j jh
      by_contra! bad
      have lt : i ≤ j := by rw [mem_range] at bad;omega
      exact Finset.disjoint_left.mp dis jh (prop i j ib lt (mem_range.mp (mem_filter.mp jh).1))
    have c := card_le_card sub
    rw [card_range] at c;omega
  have right (i) (hi : k ≤ i) (it : i< m) : i ∈ B := by
    have u : i ∈ A ∪ B := by rw [eq];exact mem_range.mpr it
    apply (mem_union.mp u).resolve_left
    intro a
    have sub : B ⊆ range m \ range (i+1) := by
      intro j jh
      refine mem_sdiff.mpr ⟨(mem_filter.mp jh).1,?_⟩
      intro ji
      exact Finset.disjoint_left.mp dis a (prop j i jh (Nat.le_of_lt_succ (mem_range.mp ji)) it)
    have c := card_le_card sub
    rw [card_sdiff_of_subset (range_mono (by omega)),card_range,card_range] at c
    unfold m at *;omega
  let L := (range k).image p
  let R := (range k).image fun j => p (k+1+j)
  have cl : #L=k := by
    apply Eq.trans (card_image_of_injOn _)
    · exact card_range _
    intro i hi j hj
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact h.inj i j (by omega) (by omega)
  have cr : #R=k := by
    apply Eq.trans (card_image_of_injOn _)
    · exact card_range _
    intro i hi j hj e
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact Nat.add_left_cancel (h.inj _ _ (by omega) (by omega) e)
  have sep : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := mem_image.mp hy
    have := mem_range.mp hi
    have := mem_range.mp hj
    have := h.inj _ _ (by omega) (by omega) e
    omega
  have ks := h.mem k (by omega)
  refine ⟨p k,ks,L,R,cl,cr,sep,eq_of_subset_of_card_le ?_ ?_,?_⟩
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have := mem_range.mp hi
      exact mem_erase.mpr ⟨fun e => by have := h.inj i k (by omega) (by omega) e;omega,
        h.mem i (by omega)⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hj
    exact mem_erase.mpr ⟨fun e => by have := h.inj (k+1+j) k (by omega) (by omega) e;omega,
      h.mem _ (by omega)⟩
  · rw [card_erase_of_mem ks,size,card_union_of_disjoint sep,cl,cr];omega
  · intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have := mem_range.mp hi
    have := mem_range.mp hj
    exact no (bridge G h (by omega) (by omega) (mem_filter.mp (left i (by omega))).2
      (mem_filter.mp (right (k+1+j-1) (by omega) (by unfold m;omega))).2 e)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
theorem oneOff (size : #S=n+1) (cycle : Occurs G S n) :
    ∃ x ∈ S, Occurs G (S.erase x) n := by
  obtain ⟨v,vi,vm,va⟩ := cycle
  obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card
    (show #(univ.image v) < #S by rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin,size];omega)
  exact ⟨x,hx,v,vi,fun i => mem_erase.mpr
    ⟨fun e => nx (e ▸ mem_image_of_mem v (mem_univ i)),vm i⟩,va⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ringContact (big : 3 ≤ k) (size : #S=2*k+1) {x : V} (xs : x ∈ S)
    (cycle : Occurs G (S.erase x) (2*k)) (no : ¬ Occurs G S (2*k+1)) :
    d G S x ≤ k := by
  have : NeZero (2*k) := ⟨by omega⟩
  obtain ⟨v,vi,vm,va⟩ := cycle
  have eq : univ.image v = S.erase x := eq_of_subset_of_card_le
    (fun _ hx => by obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact vm _)
    (by rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin,card_erase_of_mem xs,size];omega)
  let A := univ.filter fun i => G.Adj x (v i)
  have count : d G S x = #A := by
    have ne : N G S x = N G (S.erase x) x := by
      ext y
      simp only [N,mem_filter,mem_erase]
      exact ⟨fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    unfold d;rw [ne,← eq]
    unfold N
    rw [filter_image,card_image_of_injective _ vi]
  have dis : Disjoint A (A.image fun i => i+1) := by
    rw [Finset.disjoint_left]
    intro j hj hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    have ai := (mem_filter.mp hi).2
    have aj := (mem_filter.mp hj).2
    let f := fun t => v (i+Fin.ofNat (2*k) t)
    have step (t) : G.Adj (f t) (f (t+1)) := by
      have e := va (i+Fin.ofNat (2*k) t)
      rw [next_eq_add_one (by omega),add_assoc,← EvenCore.ofSucc (by omega)] at e
      exact e
    let w := fun t : Nat => if t=0 then x else f t
    apply no
    refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
    · intro t _
      unfold w;split
      · exact xs
      exact (mem_erase.mp (vm _)).2
    · intro r s hr hs e
      have ne (t) : f t≠x := (mem_erase.mp (vm _)).1
      unfold w at e
      split_ifs at e
      · omega
      · exact False.elim (ne _ e.symm)
      · exact False.elim (ne _ e)
      have a := congrArg Fin.val (add_left_cancel (vi e))
      rw [Fin.val_ofNat,Fin.val_ofNat] at a
      by_cases ru : r=2*k
      · rw [ru,Nat.mod_self] at a
        by_cases su : s=2*k
        · omega
        rw [Nat.mod_eq_of_lt (by omega)] at a;omega
      by_cases su : s=2*k
      · rw [su,Nat.mod_self,Nat.mod_eq_of_lt (by omega)] at a;omega
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at a;omega
    · intro t _
      by_cases z : t=0
      · subst t
        rw [show w 0=x by simp [w],show w (0+1)=v (i+1) from rfl]; exact aj
      simpa [w,z] using step t
    · rw [Nat.add_sub_cancel,show w (2*k) = v i by simp [w,f,show 2*k ≠ 0 by omega]]
      exact ai.symm
  have h := card_le_univ (A ∪ A.image fun i => i+1)
  rw [card_union_of_disjoint dis,card_image_of_injective _ (fun _ _ e => add_right_cancel e),
    Fintype.card_fin] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem oddBound (big : 4 ≤ k) (size : #S=2*k+1)
    (deg : ∀ x ∈ S, k ≤ d G S x) (avoid : ¬ Occurs G S 7) :
    edges G S ≤ k*(k+1) := by
  by_contra! bad
  have no : ¬ Occurs G S (2*k+1) := by
    intro ring
    have h := hamBound G (by omega) size ring avoid
    rw [show (2*k+1)*(2*k+1) = 4*(k*(k+1))+1 by
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.mul_mul_mul_comm 2 k 2 k,
        Nat.mul_add k k 1,Nat.mul_one,Nat.mul_add 4];omega] at h
    omega
  have no' : ¬ Occurs G S (2*k) := by
    intro ring
    obtain ⟨x,xs,c⟩ := oneOff G size ring
    have d := ringContact G (by omega) size xs c no
    have r := edge_remove G xs
    have l := hamBound G (by omega) (by rw [card_erase_of_mem xs,size];omega) c (by
      rintro ⟨v,vi,vm,va⟩
      exact avoid ⟨v,vi,fun i => (mem_erase.mp (vm i)).2,va⟩)
    rw [show 2*k*(2*k)=4*(k*k) by rw [Nat.mul_mul_mul_comm 2 k 2 k]] at l
    rw [Nat.mul_add,Nat.mul_one] at bad
    omega
  obtain ⟨z,zs,A,B,ca,cb,sep,eq,cross⟩ := nearHam G (by omega) size deg no no'
  have bound (U W : Finset V) (cu : #U=k) (eq : U ∪ W = S.erase z)
      (e : ∀ x ∈ U, ∀ y ∈ W, ¬ G.Adj x y) : (∑ x ∈ U, d G S x) ≤ k*k := by
    have hi : (∑ x ∈ U, d G S x) ≤ ∑ _ ∈ U, k := by
      refine sum_le_sum fun x hx => ?_
      have sub : N G S x ⊆ insert z (U.erase x) := by
        intro y hy
        obtain ⟨ys,a⟩ := mem_filter.mp hy
        by_cases h : y=z
        · exact mem_insert.mpr (.inl h)
        have uw : y ∈ U ∪ W := eq.symm ▸ mem_erase.mpr ⟨h,ys⟩
        exact mem_insert_of_mem (mem_erase.mpr ⟨a.ne.symm,
          (mem_union.mp uw).resolve_right (fun hy => e x hx y hy a)⟩)
      have s := card_insert_le z (U.erase x)
      rw [card_erase_of_mem hx,cu] at s
      exact (card_le_card sub).trans (by omega)
    simpa [cu] using hi
  have a := bound A B ca eq cross
  have b := bound B A cb ((union_comm _ _).trans eq) (fun _ hw _ hu e => cross _ hu _ hw e.symm)
  have sum := hand G S
  have v := sum_erase_add _ (d G S) zs
  rw [← eq,sum_union sep] at v
  have d : d G S z ≤ 2*k := by
    have sub : N G S z ⊆ S.erase z := fun _ h => mem_erase.mpr
      ⟨(mem_filter.mp h).2.ne.symm,(mem_filter.mp h).1⟩
    exact (card_le_card sub).trans (by rw [card_erase_of_mem zs,size];omega)
  rw [Nat.mul_add,Nat.mul_one] at bad
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem noSub {T : Finset V} (avoid : ¬ Occurs G S 7) (sub : T ⊆ S) : ¬ Occurs G T 7 := by
  rintro ⟨v,vi,vm,va⟩
  exact avoid ⟨v,vi,fun i => sub (vm i),va⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem nineSharp (size : #S=9) (avoid : ¬ Occurs G S 7) : edges G S ≤ 21 := by
  by_contra! bad
  have deg (x) (hx : x ∈ S) : 4 ≤ d G S x := by
    have e := edge_remove G hx
    have := eight G (by rw [card_erase_of_mem hx,size]) (noSub G avoid (erase_subset x S))
    omega
  have := oddBound G (k:=4) (by decide) size deg avoid
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem tenSharp (size : #S=10) (avoid : ¬ Occurs G S 7) : edges G S ≤ 25 := by
  by_contra! dense
  obtain ⟨x,hx,dx,no⟩ := dropVertex G (by decide) size avoid (by omega)
  have h := edge_remove G hx
  have := nineSharp G (by rw [card_erase_of_mem hx,size]) no
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem elevenDeg (size : #S=11) (avoid : ¬ Occurs G S 7) (dense : 30 ≤ edges G S) :
    ∀ x ∈ S, 5 ≤ d G S x := by
  intro x hx
  have e := edge_remove G hx
  have := tenSharp G (by rw [card_erase_of_mem hx,size]) (noSub G avoid (erase_subset x S))
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem eleven (size : #S=11) (avoid : ¬ Occurs G S 7) : edges G S ≤ 30 := by
  by_contra! bad
  have := oddBound G (k:=5) (by decide) size (elevenDeg G size avoid (by omega)) avoid
  omega
end Erdos556.SevenExtremal
end

-- SevenChords
section
namespace Erdos556.SevenExtremal
open Finset SimpleGraph Six Levels EvenCore
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : Nat} [NeZero n] {S : Finset V} {v : Fin n → V}

structure Round (G : SimpleGraph V) (S : Finset V) (v : Fin n → V) : Prop where
  size : #S=n
  vi : Function.Injective v
  mem : ∀ i, v i ∈ S
  step : ∀ i, G.Adj (v i) (v (next i))
  avoid : ¬ Occurs G S 7

namespace Round
variable (h : Round G S v)

def chords (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin n → V) (r : Nat) :=
  univ.filter fun i => G.Adj (v i) (v (i+Fin.ofNat n r))

def val (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin n → V) (r : Nat) := #(chords G v r)

include h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem total : (∑ r ∈ range n, val G v r) = 2*edges G S := by
  have row (x : V) (i : Fin n) :
      (∑ r ∈ range n, if G.Adj x (v (i+Fin.ofNat n r)) then 1 else 0) = d G S x := by
    let p := fun r => v (i+Fin.ofNat n r)
    have pi : Set.InjOn p (range n) := by
      intro a ha b hb e
      have z := congrArg Fin.val (add_left_cancel (h.vi e))
      simpa [Fin.val_ofNat,Nat.mod_eq_of_lt (mem_range.mp ha),
        Nat.mod_eq_of_lt (mem_range.mp hb)] using z
    have eq : (range n).image p = S := eq_of_subset_of_card_le
      (fun _ hm => by obtain ⟨j,_,rfl⟩ := mem_image.mp hm;exact h.mem _)
      (by rw [card_image_of_injOn pi,card_range,h.size])
    unfold d N
    rw [card_filter,← eq,sum_image pi]
  have eq : univ.image v = S := eq_of_subset_of_card_le
    (fun _ hm => by obtain ⟨j,_,rfl⟩ := mem_image.mp hm;exact h.mem _)
    (by rw [card_image_of_injective _ h.vi,card_univ,Fintype.card_fin,h.size])
  simp only [val,chords,card_filter]
  rw [sum_comm]
  simp_rw [row]
  rw [← sum_image (f:=d G S) h.vi.injOn,eq,hand]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit h [DecidableEq V] in
theorem rev (a b : Nat) (sum : a+b=n) : val G v a=val G v b := by
  let perm := Equiv.addRight (Fin.ofNat n a)
  let f := fun i => if G.Adj (v i) (v (i+Fin.ofNat n b)) then (1 : Nat) else 0
  simp only [val,chords,card_filter]
  rw [← Equiv.sum_comp perm f]
  refine sum_congr rfl fun i _ => ?_
  change _ = if G.Adj (v (i+Fin.ofNat n a)) (v (i+Fin.ofNat n a+Fin.ofNat n b)) then (1 : Nat) else 0
  rw [add_assoc,← ofAdd,sum]
  simp [SimpleGraph.adj_comm]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem first (hn : 2 ≤ n) : val G v 0=0 ∧ val G v 1=n := by
  have all (i : Fin n) : G.Adj (v i) (v (i+Fin.ofNat n 1)) := by
    have e := h.step i
    rw [next_eq_add_one hn] at e
    exact e
  constructor
  · simp [val,chords]
  unfold val chords
  rw [filter_true_of_mem (fun i _ => all i),card_univ,Fintype.card_fin]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem conflict {a b : Nat} (pa : 0<a) (pb : 0<b) (sum : a+b+5=n)
    (i : Fin n) {t : Nat} (st : t ≤ 1) (e : G.Adj (v i) (v (i+Fin.ofNat n a)))
    (f : G.Adj (v (i+Fin.ofNat n (a+t))) (v (i+Fin.ofNat n (a+t)+Fin.ofNat n b))) :
    False := by
  let p := fun r => v (i+Fin.ofNat n r)
  have path (r) : G.Adj (p r) (p (r+1)) := by
    have q := h.step (i+Fin.ofNat n r)
    rw [next_eq_add_one (by omega),add_assoc,← ofSucc (by omega)] at q
    exact q
  let q := fun j : Nat => if j=0 then 0 else if j ≤ t+1 then a+j-1 else a+b+j-2
  have bound (j) (hj : j<7) : q j<n := by unfold q;split_ifs <;> omega
  rw [add_assoc,← ofAdd] at f
  apply h.avoid
  refine occurs_nat G (w:=fun j => p (q j)) (fun _ _ => h.mem _) ?_ ?_ ?_
  · intro r s hr hs eq
    have z := congrArg Fin.val (add_left_cancel (h.vi eq))
    rw [Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt (bound r hr),
      Nat.mod_eq_of_lt (bound s hs)] at z
    unfold q at z;split_ifs at z <;> omega
  · intro j _
    by_cases z : j=0
    · subst j
      rw [show q 0=0 by simp [q],show q (0+1)=a by unfold q;split_ifs <;> (first | contradiction | omega),
        show p 0=v i by simp [p]]
      exact e
    by_cases y : j=t+1
    · rw [show q j=a+t by unfold q;split_ifs <;> (first | contradiction | omega),
        show q (j+1)=a+t+b by unfold q;split_ifs <;> (first | contradiction | omega)]
      exact f
    rw [show q (j+1)=q j+1 by unfold q;split_ifs <;> (first | contradiction | omega)]
    exact path _
  · change G.Adj (p (q 6)) (p (q 0))
    have z := path (q 6)
    rw [show q 6+1=n by unfold q;split_ifs <;> (first | contradiction | omega)] at z
    simpa [p,q] using z
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem clash {a b : Nat} (pa : 0<a) (pb : 0<b) (sum : a+b+5=n) :
    val G v a + val G v b ≤ n ∧
    (val G v a + val G v b = n → val G v a = 0 ∨ val G v a = n) := by
  let A := chords G v a
  let B := chords G v b
  let f := fun (t : Nat) (i : Fin n) => i+Fin.ofNat n (a+t)
  have sub (t) (ht : t≤1) : A.image (f t) ⊆ univ \ B := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,fun e => h.conflict pa pb sum i ht
      (mem_filter.mp hi).2 (mem_filter.mp e).2⟩
  have bc : #B ≤ n := by simpa using card_le_univ B
  have cnt : #(univ \ B)=n-#B := by rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have count (t) : #(A.image (f t))=#A :=
    card_image_of_injective _ fun _ _ e => add_right_cancel e
  change #A + #B ≤ n ∧ (#A + #B = n → #A=0 ∨ #A=n)
  constructor
  · have z := card_le_card (sub 0 (by decide))
    rw [count,cnt] at z;omega
  intro e
  have full := eq_of_subset_of_card_le (sub 0 (by decide)) (by rw [count,cnt];omega)
  have shift (i) (hi : i ∈ A) : i+1 ∈ A := by
    have y := sub 1 le_rfl (mem_image_of_mem _ hi)
    rw [← full] at y
    obtain ⟨j,hj,eq⟩ := mem_image.mp y
    unfold f at eq
    rw [Nat.add_zero,ofSucc (by omega),← add_assoc,add_right_comm i] at eq
    rwa [← add_right_cancel eq]
  by_cases z : #A=0
  · exact .inl z
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
  have along (r : Nat) : i+Fin.ofNat n r ∈ A := by
    induction r with
    | zero => simpa using hi
    | succ r ih => rw [ofSucc (by omega),← add_assoc];exact shift _ ih
  have all : A=univ := eq_univ_of_forall fun j => by
    have f : Fin.ofNat n (j-i).val=j-i := by
      apply Fin.ext;rw [Fin.val_ofNat,Nat.mod_eq_of_lt (j-i).isLt]
    simpa [f] using along (j-i).val
  right;rw [all,card_univ,Fintype.card_fin]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit h [DecidableEq V] in
theorem val_le (G : SimpleGraph V) [DecidableRel G.Adj] (v : Fin n → V) (a : Nat) :
    val G v a ≤ n := by simpa [val] using card_le_univ (chords G v a)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit h [DecidableEq V] in
theorem full {r : Nat} (e : val G v r = n) (i : Fin n) :
    G.Adj (v i) (v (i+Fin.ofNat n r)) := by
  have eq : chords G v r = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,Fintype.card_fin];exact e.ge)
  have m : i ∈ chords G v r := by rw [eq];exact mem_univ _
  exact (mem_filter.mp m).2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit h [DecidableEq V] in
theorem empty {r : Nat} (e : val G v r = 0) (i : Fin n) :
    ¬G.Adj (v i) (v (i+Fin.ofNat n r)) := by
  intro adj
  have pos : 0 < val G v r := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,adj⟩⟩
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem witness {r : Nat} (hn : 2 ≤ n)
    (w : Fin 7 → Fin n) (inj : ∀ i j, w i=w j → i=j)
    (walk : ∀ i, w (next i)=w i+1 ∨ w (next i)=w i+Fin.ofNat n r ∨
      w i=w (next i)+1 ∨ w i=w (next i)+Fin.ofNat n r) : val G v r ≠ n := by
  intro eq
  have unit (j : Fin n) : G.Adj (v j) (v (j+1)) := by
    rw [← next_eq_add_one hn]
    exact h.step j
  apply h.avoid
  refine ⟨fun i => v (w i),fun _ _ e => inj _ _ (h.vi e),fun _ => h.mem _,?_⟩
  intro i
  change G.Adj (v (w i)) (v (w (next i)))
  rcases walk i with e|e|e|e
  · rw [e];exact unit _
  · rw [e];exact full eq _
  · rw [e];exact (unit _).symm
  · rw [e];exact (full eq _).symm
end Round

open Round
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem tenEq {v : Fin 10 → V} (h : Round G S v) (dense : 25 ≤ edges G S) :
    val G v 2=0 ∧ val G v 3=10 ∧ val G v 4=0 ∧ val G v 5=10 := by
  have t := h.total
  simp only [show 10=Nat.succ 9 from rfl,sum_range_succ,sum_range_zero,Nat.zero_add] at t
  have f := h.first (by decide)
  have x := h.clash (a:=2) (b:=3) (by decide) (by decide) (by decide)
  have y := h.clash (a:=1) (b:=4) (by decide) (by decide) (by decide)
  have z := val_le G v 5
  have no := h.witness (r:=2) (by decide)
    (fun i => ([0,2,4,6,7,8,9] : List (Fin 10)).get ⟨i.val,i.isLt⟩)
    (by decide +kernel) (by decide +kernel)
  have a := rev (G:=G) (v:=v) 1 9 (by decide)
  have b := rev (G:=G) (v:=v) 2 8 (by decide)
  have c := rev (G:=G) (v:=v) 3 7 (by decide)
  have d' := rev (G:=G) (v:=v) 4 6 (by decide)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem elevenGap {v : Fin 11 → V} (h : Round G S v) : edges G S ≤ 27 := by
  have t := h.total
  simp only [show 11=Nat.succ 10 from rfl,sum_range_succ,sum_range_zero,Nat.zero_add] at t
  have f := h.first (by decide)
  have x := h.clash (a:=2) (b:=4) (by decide) (by decide) (by decide)
  have y := h.clash (a:=1) (b:=5) (by decide) (by decide) (by decide)
  have z := h.clash (a:=3) (b:=3) (by decide) (by decide) (by decide)
  have a := rev (G:=G) (v:=v) 1 10 (by decide)
  have b := rev (G:=G) (v:=v) 2 9 (by decide)
  have c := rev (G:=G) (v:=v) 3 8 (by decide)
  have d' := rev (G:=G) (v:=v) 4 7 (by decide)
  have e := rev (G:=G) (v:=v) 5 6 (by decide)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem twelveEq {v : Fin 12 → V} (h : Round G S v) (dense : 36 ≤ edges G S) :
    val G v 2=0 ∧ val G v 3=12 ∧ val G v 4=0 ∧ val G v 5=12 ∧ val G v 6=0 := by
  have t := h.total
  simp only [show 12=Nat.succ 11 from rfl,sum_range_succ,sum_range_zero,Nat.zero_add] at t
  have f := h.first (by decide)
  have x := h.clash (a:=2) (b:=5) (by decide) (by decide) (by decide)
  have y := h.clash (a:=1) (b:=6) (by decide) (by decide) (by decide)
  have z := h.clash (a:=4) (b:=3) (by decide) (by decide) (by decide)
  have no := h.witness (r:=2) (by decide)
    (fun i => ([0,2,4,6,8,10,11] : List (Fin 12)).get ⟨i.val,i.isLt⟩)
    (by decide +kernel) (by decide +kernel)
  have no' := h.witness (r:=4) (by decide)
    (fun i => ([0,4,8,9,10,2,1] : List (Fin 12)).get ⟨i.val,i.isLt⟩)
    (by decide +kernel) (by decide +kernel)
  have a := rev (G:=G) (v:=v) 1 11 (by decide)
  have b := rev (G:=G) (v:=v) 2 10 (by decide)
  have c := rev (G:=G) (v:=v) 3 9 (by decide)
  have d' := rev (G:=G) (v:=v) 4 8 (by decide)
  have e := rev (G:=G) (v:=v) 5 7 (by decide)
  omega

def CompleteSides (G : SimpleGraph V) (S : Finset V) :=
  ∃ f : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ f x ≠ f y
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq V] in
theorem Round.colour (h : Round G S v) (even : n%2=0)
    (classify : ∀ r<n, val G v r = if r%2=0 then 0 else n) :
    CompleteSides G S := by
  classical
  have eq : univ.image v = S := eq_of_subset_of_card_le
    (fun _ hx => by obtain ⟨i,_,rfl⟩ := mem_image.mp hx;exact h.mem _)
    (by rw [card_image_of_injective _ h.vi,card_univ,Fintype.card_fin,h.size])
  let f := fun x => if e : ∃ i, v i=x then decide (e.choose.val%2=1) else false
  have law (i) : f (v i) = decide (i.val%2=1) := by
    have e : ∃ j, v j=v i := ⟨i,rfl⟩
    simp only [f,dif_pos e,h.vi e.choose_spec]
  refine ⟨f,?_⟩
  intro x hx y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp (eq.symm ▸ hx)
  obtain ⟨j,_,rfl⟩ := mem_image.mp (eq.symm ▸ hy)
  rw [law,law]
  let r := (j-i).val
  have hr : r<n := (j-i).isLt
  have add : i+Fin.ofNat n r=j := by
    have e : Fin.ofNat n r=j-i := Fin.ext ((Fin.val_ofNat ..).trans (Nat.mod_eq_of_lt hr))
    rw [e,add_sub_cancel]
  have raw := congrArg Fin.val add
  rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt hr] at raw
  have sum : i.val+r=j.val ∨ i.val+r=j.val+n := by
    by_cases sm : i.val+r<n
    · rw [Nat.mod_eq_of_lt sm] at raw;omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at raw
    omega
  have c := classify r hr
  split at c
  · have bad := Round.empty c i
    rw [add] at bad
    simp [bad,ne_eq,decide_eq_decide]
    have hm : i.val%2=j.val%2 := by omega
    rw [hm]
  · have a := Round.full c i
    rw [add] at a
    simp [a,ne_eq,decide_eq_decide]
    have hm : i.val%2≠j.val%2 := by omega
    intro e;exact hm (by omega)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem tenSides (size : #S=10) (ring : Occurs G S 10)
    (avoid : ¬ Occurs G S 7) (dense : 25 ≤ edges G S) : CompleteSides G S := by
  obtain ⟨v,vi,vm,va⟩ := ring
  have h : Round G S v := ⟨size,vi,vm,va,avoid⟩
  obtain ⟨e2,e3,e4,e5⟩ := tenEq h dense
  obtain ⟨e0,e1⟩ := h.first (by decide)
  have e9 := (rev (G:=G) (v:=v) 9 1 (by decide)).trans e1
  have e8 := (rev (G:=G) (v:=v) 8 2 (by decide)).trans e2
  have e7 := (rev (G:=G) (v:=v) 7 3 (by decide)).trans e3
  have e6 := (rev (G:=G) (v:=v) 6 4 (by decide)).trans e4
  apply h.colour (by decide)
  intro r hr
  have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem twelveSides (size : #S=12) (ring : Occurs G S 12)
    (avoid : ¬ Occurs G S 7) (dense : 36 ≤ edges G S) : CompleteSides G S := by
  obtain ⟨v,vi,vm,va⟩ := ring
  have h : Round G S v := ⟨size,vi,vm,va,avoid⟩
  obtain ⟨e2,e3,e4,e5,e6⟩ := twelveEq h dense
  obtain ⟨e0,e1⟩ := h.first (by decide)
  have e11 := (rev (G:=G) (v:=v) 11 1 (by decide)).trans e1
  have e10 := (rev (G:=G) (v:=v) 10 2 (by decide)).trans e2
  have e9 := (rev (G:=G) (v:=v) 9 3 (by decide)).trans e3
  have e8 := (rev (G:=G) (v:=v) 8 4 (by decide)).trans e4
  have e7 := (rev (G:=G) (v:=v) 7 5 (by decide)).trans e5
  apply h.colour (by decide)
  intro r hr
  have cases : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨
      r=10 ∨ r=11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end Erdos556.SevenExtremal
end

-- SevenExtremalTerminal
section
namespace Erdos556.SevenExtremal
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T A B : Finset V} {x z : V}

def Free (A : Finset V) := ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b

structure Shores (S A B : Finset V) : Prop where
  eq : A ∪ B=S
  sep : Disjoint A B
  left : Free G A
  right : Free G B
  all : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
theorem swap (p : Shores G S A B) : Shores G S B A :=
  ⟨(union_comm _ _).trans p.eq,p.sep.symm,p.right,p.left,fun _ hb _ ha => (p.all _ ha _ hb).symm⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem zero (h : Free G A) : edges G A=0 := by
  have e : (∑ x ∈ A, d G A x) = 0 := sum_eq_zero fun x hx =>
    card_eq_zero.mpr (eq_empty_of_forall_notMem fun y hy =>
      h _ hx _ (mem_filter.mp hy).1 (mem_filter.mp hy).2)
  rw [hand] at e;omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem balanced (size : #S=10) (dense : 25 ≤ edges G S) (s : CompleteSides G S) :
    ∃ A B, Shores G S A B ∧ #A=5 ∧ #B=5 := by
  obtain ⟨f,law⟩ := s
  let A := S.filter fun x => f x=true
  let B := S.filter fun x => f x=false
  have eq : A ∪ B=S := by ext x;cases e : f x <;> simp [A,B,e]
  have sep : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact Bool.noConfusion ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have sides : Shores G S A B := by
    refine ⟨eq,sep,?_,?_,?_⟩
    · intro a ha b hb e
      obtain ⟨u,v⟩ := mem_filter.mp ha
      obtain ⟨w,q⟩ := mem_filter.mp hb
      exact (law _ u _ w).mp e (v.trans q.symm)
    · intro a ha b hb e
      obtain ⟨u,v⟩ := mem_filter.mp ha
      obtain ⟨w,q⟩ := mem_filter.mp hb
      exact (law _ u _ w).mp e (v.trans q.symm)
    intro a ha b hb
    obtain ⟨u,v⟩ := mem_filter.mp ha
    obtain ⟨w,q⟩ := mem_filter.mp hb
    exact (law _ u _ w).mpr (by rw [v,q];decide)
  have sb : #A+#B=10 := by rw [← card_union_of_disjoint sep,eq,size]
  have cost := split_edges G (show A ⊆ S from filter_subset ..)
  have be : S \ A = B := by rw [← eq]; exact union_sdiff_cancel_left sep
  rw [be,zero G sides.left,zero G sides.right] at cost
  have m := cross_bound G A B
  have b : #B * #A ≥ 25 := by omega
  have c : #A=0 ∨ #A=1 ∨ #A=2 ∨ #A=3 ∨ #A=4 ∨ #A=5 ∨ #A=6 ∨ #A=7 ∨
      #A=8 ∨ #A=9 ∨ #A=10 := by omega
  refine ⟨A,B,sides,?_⟩
  rcases c with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] at b <;> omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
theorem mixed (p : Shores G T A B) (la : 3 ≤ #A) (lb : 3 ≤ #B)
    (st : T ⊆ S) (xs : x ∈ S) (xn : x ∉ T) (avoid : ¬ Occurs G S 7)
    {a b : V} (aa : a ∈ A) (bb : b ∈ B) (xa : G.Adj x a) (xb : G.Adj x b) : False := by
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1 < #(A.erase a) by rw [card_erase_of_mem aa];omega)
  obtain ⟨r,hr,s,hs,rs⟩ := one_lt_card.mp (show 1 < #(B.erase b) by rw [card_erase_of_mem bb];omega)
  obtain ⟨ua,um⟩ := mem_erase.mp hu
  obtain ⟨va,vm⟩ := mem_erase.mp hv
  obtain ⟨rb,rm⟩ := mem_erase.mp hr
  obtain ⟨sb,sm⟩ := mem_erase.mp hs
  have L : A ⊆ T := p.eq ▸ subset_union_left
  have R : B ⊆ T := p.eq ▸ subset_union_right
  have xf (y) (hy : y ∈ T) : x ≠ y := fun e => xn (e ▸ hy)
  have ab (y) (hy : y ∈ A) (z) (hz : z ∈ B) : y ≠ z :=
    fun e => Finset.disjoint_left.mp p.sep hy (e.symm ▸ hz)
  let W := [x,a,r,u,s,v,b]
  have nd : W.Nodup := by
    simp only [W,List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      not_or,not_false_eq_true,and_true]
    exact ⟨⟨xf _ (L aa),xf _ (R rm),xf _ (L um),xf _ (R sm),xf _ (L vm),xf _ (R bb)⟩,
      ⟨ab _ aa _ rm,ua.symm,ab _ aa _ sm,va.symm,ab _ aa _ bb⟩,
      ⟨(ab _ um _ rm).symm,rs,(ab _ vm _ rm).symm,rb⟩,⟨ab _ um _ sm,uv,ab _ um _ bb⟩,
      ⟨(ab _ vm _ sm).symm,sb⟩,ab _ vm _ bb⟩
  have ch : W.IsChain G.Adj := by
    simp [W,xa,p.all _ aa _ rm,(p.all _ um _ rm).symm,p.all _ um _ sm,
      (p.all _ vm _ sm).symm,p.all _ vm _ bb]
  have inside : ∀ w ∈ W, w ∈ S := by
    simp [W,xs,st (L aa),st (R rm),st (L um),st (R sm),st (L vm),st (R bb)]
  apply avoid
  let w := fun i : Nat => W[i]?.getD x
  have val (i) (hi : i < 7) : w i=W[i]'hi := by
    simp [w,List.getElem?_eq_getElem (show i < W.length from hi)]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ xb.symm
  · intro i hi;rw [val _ hi];exact inside _ (List.getElem_mem _)
  · intro i j hi hj e;rw [val _ hi,val _ hj] at e;exact nd.getElem_inj_iff.mp e
  · intro i hi;rw [val _ (by omega),val _ hi];exact ch.getElem i hi
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem orient (p : Shores G (S.erase x) A B) (la : 3 ≤ #A) (lb : 3 ≤ #B)
    (xs : x ∈ S) (avoid : ¬ Occurs G S 7) :
    N G S x ⊆ A ∨ N G S x ⊆ B := by
  by_cases left : N G S x ⊆ A
  · exact .inl left
  obtain ⟨b,bx,bn⟩ := not_subset.mp left
  have shore (v) (hv : v ∈ N G S x) : v ∈ A ∪ B := by
    obtain ⟨vs,adj⟩ := mem_filter.mp hv
    rw [p.eq]
    exact mem_erase.mpr ⟨adj.ne.symm,vs⟩
  have bb := (mem_union.mp (shore b bx)).resolve_left bn
  right
  intro a ax
  exact (mem_union.mp (shore a ax)).resolve_left fun aa => mixed G p la lb
    (erase_subset ..) xs (notMem_erase _ _) avoid aa bb (mem_filter.mp ax).2 (mem_filter.mp bx).2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem enlarge (p : Shores G (S.erase x) A B) (xs : x ∈ S)
    (cap : N G S x ⊆ A) (deg : #A ≤ d G S x) : Shores G S A (insert x B) := by
  have eq := eq_of_subset_of_card_le cap deg
  have as' : A ⊆ S.erase x := p.eq ▸ subset_union_left
  have bs : B ⊆ S.erase x := p.eq ▸ subset_union_right
  have bad (y) (hy : y ∈ B) : ¬ G.Adj x y := fun e =>
    Finset.disjoint_left.mp p.sep (cap (mem_filter.mpr ⟨(mem_erase.mp (bs hy)).2,e⟩)) hy
  refine ⟨by rw [union_insert,p.eq,insert_erase xs],?_,p.left,?_,?_⟩
  · rw [Finset.disjoint_left]
    intro u hu hb
    rcases mem_insert.mp hb with rfl|h
    · exact notMem_erase _ _ (as' hu)
    exact Finset.disjoint_left.mp p.sep hu h
  · intro u hu v hv
    rcases mem_insert.mp hu with rfl|hu' <;> rcases mem_insert.mp hv with rfl|hv
    · exact fun e => e.ne rfl
    · exact bad _ hv
    · exact fun e => bad _ hu' e.symm
    · exact p.right _ hu' _ hv
  · intro u hu v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact (mem_filter.mp (show u ∈ N G S v by rwa [eq])).2.symm
    exact p.all _ hu _ hv
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem finishSides (p : Shores G (S.erase x) A B) (xs : x ∈ S)
    (cap : N G S x ⊆ A) : ∃ f : V → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v := by
  have other (u) (hu : u ∈ S) (out : u ∉ A) : u=x ∨ u ∈ B := by
    by_cases e : u=x
    · exact .inl e
    have m : u ∈ A ∪ B := p.eq.symm ▸ mem_erase.mpr ⟨e,hu⟩
    exact .inr ((mem_union.mp m).resolve_left out)
  refine ⟨fun u => decide (u ∈ A),?_⟩
  intro u hu v hv e q
  simp only [decide_eq_decide] at q
  by_cases m : u ∈ A
  · exact p.left _ m _ (q.mp m) e
  have n := mt q.mpr m
  rcases other _ hu m with rfl|a
  · exact n (cap (mem_filter.mpr ⟨hv,e⟩))
  rcases other _ hv n with rfl|b
  · exact m (cap (mem_filter.mpr ⟨hu,e.symm⟩))
  exact p.right _ a _ b e
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem contactClique (size : #A=6) (sub : A ⊆ S) (xs : x ∈ S) (xn : x ∉ A)
    (full : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) (avoid : ¬ Occurs G S 7) :
    d G A x ≤ 1 := by
  by_contra! bad
  obtain ⟨a,ah,b,bh,ne⟩ := one_lt_card.mp (show 1 < #(N G A x) from bad)
  obtain ⟨aa,xa⟩ := mem_filter.mp ah
  obtain ⟨ba,xb⟩ := mem_filter.mp bh
  have ore : Ore G A (insert x A) :=
    fun _ hu _ hv uv e => False.elim (e (full _ hu _ hv uv))
  have sz : #(insert x A)=7 := by rw [card_insert_of_notMem xn,size]
  have path : [a,x,b].IsChain (joins G A) :=
    List.IsChain.cons_cons (Or.inl xa.symm) (List.IsChain.cons_cons (Or.inl xb) (by simp))
  have support : A ∪ [a,x,b].toFinset = insert x A := by
    ext w
    simp only [mem_union,mem_insert,List.mem_toFinset,List.mem_cons,List.not_mem_nil]
    grind
  exact noSub G avoid (insert_subset xs sub) (close_loose G sz (subset_insert ..) ore
    (by decide) (loose_of_prefix G _ (by simp [xa.ne.symm,xb.ne,ne]) (by simp) path aa ba support sz))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem armCap (xs : x ∈ S) (zt : z ∈ S.erase x)
    (deg : ∀ y ∈ S.erase x, 5 ≤ d G (S.erase x) y)
    (avoid : ¬ Occurs G S 7) (ca : #A=5)
    (eq : A ∪ B = (S.erase x).erase z) (none : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    d G (insert z A) x ≤ 1 := by
  have sub : A ⊆ (S.erase x).erase z := eq ▸ subset_union_left
  have small : insert z A ⊆ S.erase x := insert_subset zt (sub.trans (erase_subset ..))
  have nz : z ∉ A := fun h => notMem_erase _ _ (sub h)
  have cz : #(insert z A)=6 := by rw [card_insert_of_notMem nz,ca]
  have all (u) (hu : u ∈ A) (v) (hv : v ∈ insert z A) (ne : u ≠ v) : G.Adj u v := by
    have inc : N G (S.erase x) u ⊆ (insert z A).erase u := by
      intro w hw
      obtain ⟨ws,uw⟩ := mem_filter.mp hw
      refine mem_erase.mpr ⟨uw.ne.symm,?_⟩
      by_cases e : w=z
      · exact mem_insert.mpr (.inl e)
      have b : w ∈ A ∪ B := eq.symm ▸ mem_erase.mpr ⟨e,ws⟩
      exact mem_insert_of_mem ((mem_union.mp b).resolve_right (fun h => none u hu w h uw))
    have same := eq_of_subset_of_card_le inc (by
      rw [card_erase_of_mem (mem_insert_of_mem hu),cz]
      exact deg u (mem_erase.mp (sub hu)).2)
    have m : v ∈ N G (S.erase x) u := same.symm ▸ mem_erase.mpr ⟨ne.symm,hv⟩
    exact (mem_filter.mp m).2
  apply contactClique G cz (small.trans (erase_subset ..)) xs
    (fun m => notMem_erase _ _ (small m)) _ avoid
  intro u hu v hv ne
  rcases mem_insert.mp hu with rfl|m
  · exact (all _ ((mem_insert.mp hv).resolve_left ne.symm) _ hu ne.symm).symm
  exact all _ m _ hv ne
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem elevenCore (xs : x ∈ S) (size : #(S.erase x)=11) (high : 5 ≤ d G S x)
    (dense : 30 ≤ edges G (S.erase x)) (avoid : ¬ Occurs G S 7) :
    ∃ A B, Shores G (S.erase x) A B ∧ #A=5 ∧ #B=6 := by
  let T := S.erase x
  have no := noSub G avoid (erase_subset x S)
  have deg := elevenDeg G size no dense
  have no11 : ¬ Occurs G T 11 := by
    rintro ⟨v,vi,vm,va⟩
    have := elevenGap (G:=G) (v:=v) ⟨size,vi,vm,va,no⟩
    omega
  have ring : Occurs G T 10 := by
    by_contra no10
    obtain ⟨z,zt,A,B,ca,cb,_,eq,none⟩ := nearHam G (k:=5) (by decide) size deg no11 no10
    have l := armCap G xs zt deg avoid ca eq none
    have r := armCap G xs zt deg avoid cb ((union_comm _ _).trans eq)
      (fun _ hb _ ha e => none _ ha _ hb e.symm)
    have sub : N G S x ⊆ N G (insert z A) x ∪ N G (insert z B) x := by
      intro y hy
      obtain ⟨ys,e⟩ := mem_filter.mp hy
      by_cases u : y=z
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_insert.mpr (.inl u),e⟩)
      have m : y ∈ A ∪ B := eq.symm ▸ mem_erase.mpr ⟨u,mem_erase.mpr ⟨e.ne.symm,ys⟩⟩
      exact mem_union.mpr ((mem_union.mp m).imp
        (fun h => mem_filter.mpr ⟨mem_insert_of_mem h,e⟩)
        (fun h => mem_filter.mpr ⟨mem_insert_of_mem h,e⟩))
    have cost : d G S x ≤ d G (insert z A) x + d G (insert z B) x :=
      (card_le_card sub).trans (card_union_le ..)
    omega
  obtain ⟨z,zt,cyc⟩ := oneOff G size ring
  have cap := ringContact G (k:=5) (by decide) size zt cyc no11
  have cut := edge_remove G zt
  have sz : #((S.erase x).erase z)=10 := by rw [card_erase_of_mem zt,size]
  have e : 25 ≤ edges G ((S.erase x).erase z) := by omega
  obtain ⟨A,B,p,ca,cb⟩ := balanced G sz e (tenSides sz cyc (noSub G no (erase_subset ..)) e)
  rcases orient G p (by omega) (by omega) zt no with h|h
  · have nz : z ∉ B := fun h => notMem_erase _ _ (p.eq ▸ mem_union_right A h)
    exact ⟨A,insert z B,enlarge G p zt h (ca.trans_le (deg _ zt)),ca,
      by rw [card_insert_of_notMem nz,cb]⟩
  · have nz : z ∉ A := fun h => notMem_erase _ _ (p.eq ▸ mem_union_left B h)
    exact ⟨B,insert z A,enlarge G (swap G p) zt h (cb.trans_le (deg _ zt)),cb,
      by rw [card_insert_of_notMem nz,ca]⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem terminal (size : #S=12) (dense : 35 ≤ edges G S) (avoid : ¬ Occurs G S 7) :
    ∃ f : V → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v := by
  by_cases high : ∀ x ∈ S, 6 ≤ d G S x
  · have ring := ham G (by decide) size (by
      intro u hu v hv _ _
      have := high u hu
      have := high v hv
      omega)
    have tot := sum_le_sum (s:=S) high
    rw [sum_const,Nat.nsmul_eq_mul,size,hand] at tot
    obtain ⟨f,law⟩ := twelveSides size ring avoid (by omega)
    exact ⟨f,fun _ hu _ hv => (law _ hu _ hv).mp⟩
  push Not at high
  obtain ⟨x,hx,lo⟩ := high
  have size' : #(S.erase x)=11 := by rw [card_erase_of_mem hx,size]
  have cut := edge_remove G hx
  have cap := eleven G size' (noSub G avoid (erase_subset ..))
  obtain ⟨A,B,p,ca,cb⟩ := elevenCore G hx size' (by omega) (by omega) avoid
  rcases orient G p (by omega) (by omega) hx avoid with a|b
  · exact finishSides G p hx a
  · exact finishSides G (swap G p) hx b
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem nonbipartite (size : #S=12) (avoid : ¬ Occurs G S 7)
    (bad : ¬ ∃ f : V → Bool, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v) :
    edges G S ≤ 34 := by
  by_contra! many
  exact bad (terminal G size many avoid)
end Erdos556.SevenExtremal
end

-- SevenAlt
section
namespace Erdos556.SevenAlt
open SimpleGraph Finset

variable {α : Type} {G : SimpleGraph α}

def Ring (G : SimpleGraph α) (n : Nat) : Prop :=
  ∃ f : Fin n → α, Function.Injective f ∧ ∀ i, G.Adj (f i) (f (next i))

def Split (G : SimpleGraph α) : Prop := ∃ b : α → Bool, ∀ x y, G.Adj x y → b x ≠ b y
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem oddLoop (no : ¬ Split G) :
    ∃ n : Nat, n % 2 = 1 ∧ ∃ x : α, ∃ p : G.Walk x x, p.length = n := by
  classical
  have reps (C : G.ConnectedComponent) : ∃ x, G.connectedComponentMk x = C :=
    ConnectedComponent.ind (fun x => ⟨x,rfl⟩) C
  choose r hr using reps
  let a := fun x => r (G.connectedComponentMk x)
  have h (x : α) : Nonempty (G.Walk (a x) x) := ConnectedComponent.exact (hr _)
  let p := fun x => Classical.choice (h x)
  by_contra bad
  apply no
  refine ⟨fun x => decide ((p x).length % 2 = 0),?_⟩
  intro x y hxy same
  have eq : a x = a y := congrArg r (ConnectedComponent.sound hxy.reachable)
  let w := (p x).append (Walk.cons hxy ((p y).reverse.copy rfl eq.symm))
  apply bad
  refine ⟨_,?_,_,w,rfl⟩
  simp only [w,Walk.length_append,Walk.length_cons,Walk.length_copy,Walk.length_reverse]
  simp at same
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem segment {u v : α} (p : G.Walk u v) (i j : Nat) (ij : i ≤ j)
    (jl : j ≤ p.length) :
    ∃ q : G.Walk (p.getVert i) (p.getVert j), q.length = j-i := by
  induction j,ij using Nat.le_induction with
  | base => exact ⟨.nil,by simp⟩
  | succ j ij ih =>
    obtain ⟨q,hq⟩ := ih (by omega)
    exact ⟨q.append (p.adj_getVert_succ jl).toWalk,by
      rw [Walk.length_append,hq]; simp; omega⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem shortcut {u : α} (p : G.Walk u u) (odd : p.length % 2 = 1)
    (short : ∀ v (q : G.Walk v v), q.length % 2 = 1 → p.length ≤ q.length)
    (i j : Fin p.length) (ij : i < j)
    (d : G.Walk (p.getVert i.val) (p.getVert j.val)) (even : d.length % 2 = 0) :
    j.val - i.val ≤ d.length ∨ p.length - (j.val - i.val) ≤ d.length := by
  obtain ⟨a,ha⟩ := segment p i j (by omega) (by omega)
  obtain ⟨b,hb⟩ := segment p j p.length (by omega) le_rfl
  obtain ⟨c,hc⟩ := segment p 0 i (by omega) (by omega)
  have h := short _ (a.append d.reverse)
  have k := short _ ((d.append b).append (c.copy
    (p.getVert_zero.trans (p.getVert_of_length_le le_rfl).symm) rfl))
  simp only [Walk.length_append,Walk.length_reverse,Walk.length_copy,ha,hb,hc] at h k
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem odd_ring {u : α} (p : G.Walk u u) (odd : p.length % 2 = 1)
    (short : ∀ v (q : G.Walk v v), q.length % 2 = 1 → p.length ≤ q.length) :
    Ring G p.length := by
  let f := fun i : Fin p.length => p.getVert i.val
  have diff (i j : Fin p.length) (lt : i < j) : f i ≠ f j := by
    intro eq
    have h := shortcut p odd short i j lt (Walk.nil.copy rfl eq) (by simp)
    simp only [Walk.length_copy,Walk.length_nil] at h
    omega
  refine ⟨f,?_,?_⟩
  · intro i j eq
    exact le_antisymm (le_of_not_gt (fun gt => diff j i gt eq.symm))
      (le_of_not_gt (fun gt => diff i j gt eq))
  intro i
  have a := p.adj_getVert_succ i.isLt
  unfold f next
  by_cases lt : i.val + 1 < p.length
  · simpa only [Nat.mod_eq_of_lt lt] using a
  have e : i.val + 1 = p.length := by omega
  rw [e,p.getVert_of_length_le le_rfl] at a
  simpa only [e,Nat.mod_self,Walk.getVert_zero] using a

variable [Fintype α] [DecidableRel G.Adj]

def SixMin (G : SimpleGraph α) [DecidableRel G.Adj] : Prop :=
  ∀ x, 6 ≤ #(univ.filter (G.Adj x))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [Fintype α] in
private theorem countContacts {β : Type} (s : Finset β) (t : Finset α)
    (f : β → α) :
    ∑ i ∈ s, #(t.filter (G.Adj (f i))) =
      ∑ x ∈ t, #(s.filter (fun i => G.Adj (f i) x)) := by
  simp only [card_filter]
  exact sum_comm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem odd_short {u : α} (p : G.Walk u u) (odd : p.length % 2 = 1)
    (short : ∀ v (q : G.Walk v v), q.length % 2 = 1 → p.length ≤ q.length)
    (small : Fintype.card α ≤ 25) (deg : SixMin G) : p.length ≤ 8 := by
  by_contra! big
  let f := fun i : Fin p.length => p.getVert i.val
  have sep (x : α) (i j : Fin p.length) (a : G.Adj (f i) x) (b : G.Adj (f j) x)
      (ij : i < j) : j.val = i.val+2 ∨ j.val+2 = i.val+p.length := by
    let d := Walk.cons a (Walk.cons b.symm Walk.nil)
    have de : d.length = 2 := rfl
    have h := shortcut p odd short i j ij d (by rw [de])
    have h1 := p.adj_getVert_succ i.isLt
    have h2 := p.adj_getVert_succ j.isLt
    have nt (a b c : α) (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False := by
      have lo := short _ (.cons ab (.cons bc (.cons ca .nil))) (by simp)
      simp only [Walk.length_cons,Walk.length_nil] at lo
      omega
    rw [de] at h
    by_cases e : j.val = i.val+1
    · rw [← e] at h1
      exact (nt _ _ _ h1 b a.symm).elim
    by_cases e' : j.val+1 = p.length
    · rw [e',p.getVert_of_length_le le_rfl] at h2
      by_cases z : i.val = 0
      · unfold f at a
        rw [z,Walk.getVert_zero] at a
        exact (nt _ _ _ h2 a b.symm).elim
      omega
    omega
  have cap (x : α) : #(univ.filter (fun i => G.Adj (f i) x)) ≤ 2 := by
    by_contra! more
    obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp more
    simp only [mem_filter,mem_univ,true_and] at hi hj hk
    have h1 := sep x i j hi hj
    have h2 := sep x i k hi hk
    have h3 := sep x j k hj hk
    have h4 := sep x j i hj hi
    have h5 := sep x k i hk hi
    have h6 := sep x k j hk hj
    omega
  have count := (sum_le_sum (s:=univ) (fun i _ => deg (f i))).trans
    ((countContacts (G:=G) univ univ f).le.trans (sum_le_sum (fun x _ => cap x)))
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at count
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem dense_odd (small : Fintype.card α ≤ 25) (deg : SixMin G) (seven : ¬ Ring G 7)
    (no : ¬ Split G) : Ring G 3 ∨ Ring G 5 := by
  classical
  have h := oddLoop no
  obtain ⟨odd,u,p,len⟩ := Nat.find_spec h
  rw [← len] at odd
  have short (v) (q : G.Walk v v) (qo : q.length % 2 = 1) : p.length ≤ q.length :=
    len.le.trans (Nat.find_min' h ⟨qo,_,q,rfl⟩)
  have size := odd_short p odd short small deg
  have ring := odd_ring p odd short
  have ne : p.length ≠ 1 := by
    intro l
    rw [l] at ring
    obtain ⟨f,_,a⟩ := ring
    exact (a 0).ne rfl
  rcases (show p.length = 3 ∨ p.length = 5 ∨ p.length = 7 by omega) with k|k|k
  · exact .inl (k ▸ ring)
  · exact .inr (k ▸ ring)
  · exact (seven (k ▸ ring)).elim

end Erdos556.SevenAlt

namespace Erdos556.SevenAlt
open SimpleGraph Finset

variable {α : Type} {G : SimpleGraph α}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem noTriangle (tri : ¬Ring G 3) {x y z : α}
    (xy : G.Adj x y) (yz : G.Adj y z) (zx : G.Adj z x) : False := by
  apply tri
  let f : Fin 3 → α := [x,y,z].get
  have d : [x,y,z].Nodup := by simp [xy.ne,yz.ne,zx.ne.symm]
  refine ⟨f,List.nodup_iff_injective_get.mp d,?_⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨xy,yz,zx,fun i => Fin.elim0 i⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem noSeven (seven : ¬Ring G 7) {a b c d e g h : α}
    (nd : [a,b,c,d,e,g,h].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (eg : G.Adj e g) (gh : G.Adj g h) (ha : G.Adj h a) : False := by
  apply seven
  let f : Fin 7 → α := [a,b,c,d,e,g,h].get
  refine ⟨f,List.nodup_iff_injective_get.mp nd,?_⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,de,eg,gh,ha,fun i => Fin.elim0 i⟩

private abbrev J := Fin 5
private def Far (i j : J) := i ≠ j ∧ next i ≠ j ∧ next j ≠ i
private instance (i j : J) : Decidable (Far i j) := by unfold Far; infer_instance
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem diagonal : ∀ i j k : J, Far i j → ¬ (Far i k ∧ Far j k) := by decide
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem twoDiagonals : ∀ i j k l : J, Far i j → Far k l →
    Far i k ∨ Far i l ∨ Far j k ∨ Far j l := by decide

variable {f : J → α}
private def Outside (f : J → α) (x : α) := ∀ i, x ≠ f i
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem contact {x : α} (tri : ¬Ring G 3) (red : ∀ i, G.Adj (f i) (f (next i)))
    {i j : J} (ij : i ≠ j) (a : G.Adj (f i) x) (b : G.Adj (f j) x) : Far i j := by
  refine ⟨ij,fun e => ?_,fun e => ?_⟩
  · exact noTriangle tri (red i) (e.symm ▸ b) a.symm
  · exact noTriangle tri (red j) (e.symm ▸ a) b.symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem shortCross {x y : α} (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i)))
    (xo : Outside f x) (yo : Outside f y) (xy : G.Adj x y)
    (i : J) (a : G.Adj (f i) x) (b : G.Adj (f (next i)) y) : False := by
  let j := next i
  let k := next j
  let l := next k
  let m := next l
  have mi : next m = i := (show ∀ i : J, next (next (next (next (next i)))) = i by decide) i
  have nd : [i,j,k,l,m].Nodup :=
    (show ∀ i : J, [i,next i,next (next i),next (next (next i)),
      next (next (next (next i)))].Nodup by decide) i
  have end' : G.Adj (f m) (f i) := mi ▸ red m
  have d : [x,y,f j,f k,f l,f m,f i].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff fi] at nd ⊢
    unfold Outside at xo yo
    have := xy.ne
    grind
  exact noSeven seven d xy b.symm (red j) (red k) (red l) end' a
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem crossAt {x y : α} (tri : ¬Ring G 3) (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i)))
    (xo : Outside f x) (yo : Outside f y) (xy : G.Adj x y)
    {i j : J} (a : G.Adj (f i) x) (b : G.Adj (f j) y) : Far i j := by
  refine ⟨fun e => noTriangle tri a xy ((e.symm ▸ b : G.Adj (f i) y).symm),
    fun e => ?_,fun e => ?_⟩
  · exact shortCross seven fi red xo yo xy i a (e.symm ▸ b)
  · exact shortCross seven fi red yo xo xy.symm j b (e.symm ▸ a)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem longCross {x y z : α} (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i)))
    (xo : Outside f x) (yo : Outside f y) (zo : Outside f z)
    (xy : x ≠ y) (xz : G.Adj x z) (zy : G.Adj z y) (i : J)
    (a : G.Adj (f i) x) (b : G.Adj (f (next (next i))) y) : False := by
  let j := next (next i)
  let k := next j
  let l := next k
  have li : next l = i := (show ∀ i : J, next (next (next (next (next i)))) = i by decide) i
  have nd : [i,j,k,l].Nodup :=
    (show ∀ i : J, [i,next (next i),next (next (next i)),
      next (next (next (next i)))].Nodup by decide) i
  have end' : G.Adj (f l) (f i) := li ▸ red l
  have d : [x,z,y,f j,f k,f l,f i].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff fi] at nd ⊢
    unfold Outside at xo yo zo
    have := xz.ne
    have := zy.ne
    grind
  exact noSeven seven d xz zy b.symm (red j) (red k) end' a
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem noBridge {x y z : α} (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i)))
    (xo : Outside f x) (yo : Outside f y) (zo : Outside f z)
    (xy : x ≠ y) (xz : G.Adj x z) (yz : G.Adj y z)
    {i j : J} (a : G.Adj (f i) x) (b : G.Adj (f j) y) (far : Far i j) : False := by
  rcases (show ∀ i j : J, Far i j → next (next i) = j ∨ next (next j) = i
      by decide) i j far with h|h
  · exact longCross seven fi red xo yo zo xy xz yz.symm i a (h.symm ▸ b)
  · exact longCross seven fi red yo xo zo xy.symm yz xz.symm j b (h.symm ▸ a)

variable [Fintype α] [DecidableEq α] [DecidableRel G.Adj]

private def exterior (f : J → α) := univ \ univ.image f
private def labels (G : SimpleGraph α) [DecidableRel G.Adj] (f : J → α) (x : α) :=
  univ.filter (fun i => G.Adj (f i) x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem out {x : α} (xo : x ∈ exterior f) : Outside f x := by
  intro i eq
  exact (mem_sdiff.mp xo).2 (mem_image.mpr ⟨i,mem_univ _,eq.symm⟩)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [Fintype α] [DecidableEq α] in
private theorem label_cap (tri : ¬Ring G 3) (red : ∀ i, G.Adj (f i) (f (next i))) (x : α) :
    #(labels G f x) ≤ 2 := by
  by_contra! hi
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp hi
  simp only [labels,mem_filter,mem_univ,true_and] at hi hj hk
  exact diagonal i j k (contact tri red ij hi hj)
    ⟨contact tri red ik hi hk,contact tri red jk hj hk⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem four_out (tri : ¬Ring G 3) (red : ∀ i, G.Adj (f i) (f (next i)))
    (deg : SixMin G) (x : α) : 4 ≤ #((exterior f).filter (G.Adj x)) := by
  have inc : univ.filter (G.Adj x) ⊆
      (exterior f).filter (G.Adj x) ∪ (labels G f x).image f := by
    intro y hy
    by_cases h : y ∈ univ.image f
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image_of_mem f
        (mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hy).2.symm⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,(mem_filter.mp hy).2⟩)
  have a := (deg x).trans ((card_le_card inc).trans (card_union_le _ _))
  have b := (card_image_le (f:=f) (s:=labels G f x)).trans (label_cap tri red x)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem doubles (tri : ¬Ring G 3) (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i)))
    (deg : SixMin G) :
    4 * #((exterior f).filter (fun x => 1 < #(labels G f x))) ≤
      #((exterior f).filter (fun x => #(labels G f x) = 0)) := by
  let D := (exterior f).filter (fun x => 1 < #(labels G f x))
  let F := (exterior f).filter (fun x => #(labels G f x) = 0)
  have aux (x) (hx : x ∈ D) :
      Outside f x ∧ ∃ i j : J, Far i j ∧ G.Adj (f i) x ∧ G.Adj (f j) x := by
    obtain ⟨o,h⟩ := mem_filter.mp hx
    obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp h
    simp only [labels,mem_filter,mem_univ,true_and] at hi hj
    exact ⟨out o,i,j,contact tri red ij hi hj,hi,hj⟩
  have lo (x) (hx : x ∈ D) : 4 ≤ #(F.filter (G.Adj x)) := by
    obtain ⟨xo,i,j,ij,a,b⟩ := aux x hx
    apply (four_out tri red deg x).trans
    apply card_le_card
    intro z hz
    obtain ⟨zo,xz⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨zo,?_⟩,xz⟩
    by_contra ne
    obtain ⟨k,hk⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    have c := (mem_filter.mp hk).2
    exact diagonal i j k ij ⟨crossAt tri seven fi red xo (out zo) xz a c,
      crossAt tri seven fi red xo (out zo) xz b c⟩
  have hi (z) (hz : z ∈ F) : #(D.filter (fun x => G.Adj x z)) ≤ 1 := by
    by_contra! bad
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp bad
    obtain ⟨dx,xz⟩ := mem_filter.mp hx
    obtain ⟨dy,yz⟩ := mem_filter.mp hy
    obtain ⟨xo,i,j,ij,a,b⟩ := aux x dx
    obtain ⟨yo,k,l,kl,c,d⟩ := aux y dy
    have zo := out (mem_filter.mp hz).1
    have nb := @noBridge _ _ _ _ _ _ seven fi red xo yo zo xy xz yz
    rcases twoDiagonals i j k l ij kl with q|q|q|q
    · exact nb a c q
    · exact nb a d q
    · exact nb b c q
    · exact nb b d q
  have h := (sum_le_sum lo).trans
    ((countContacts (G:=G) D F id).le.trans (sum_le_sum hi))
  simpa only [sum_const,Nat.nsmul_eq_mul,mul_one,Nat.mul_comm _ 4] using h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem rigid (small : Fintype.card α ≤ 25) (tri : ¬Ring G 3) (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i))) (deg : SixMin G) :
    (∀ x ∈ exterior f, #(labels G f x) = 1) ∧
    ∀ i, #((exterior f).filter (G.Adj (f i))) = 4 := by
  let O := exterior f
  let d := fun x => #(labels G f x)
  let D := O.filter (fun x => 1 < d x)
  let F := O.filter (fun x => d x = 0)
  have big : 4*#D ≤ #F := doubles tri seven fi red deg
  have size : #O ≤ 20 := by
    unfold O exterior
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ fi,card_univ,
      card_univ,Fintype.card_fin]
    omega
  have aux (x) (_ : x ∈ O) :
      d x + (if d x = 0 then 1 else 0) ≤ 1 + (if 1 < d x then 1 else 0) := by
    have cap : d x ≤ 2 := label_cap tri red x
    split <;> split <;> omega
  have cap : (∑ x ∈ O, d x) + #F ≤ #O + #D := by
    have hh := sum_le_sum aux
    simp only [sum_add_distrib,sum_boole,sum_const,Nat.nsmul_eq_mul,mul_one,Nat.cast_id] at hh
    exact hh
  have eq : (∑ i, #(O.filter (G.Adj (f i)))) = ∑ x ∈ O, d x :=
    countContacts (G:=G) univ O f
  have lo : 20 ≤ ∑ x ∈ O, d x := by
    rw [← eq]
    have h := sum_le_sum (s:=univ) (fun i _ => four_out tri red deg (f i))
    simpa only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using h
  constructor
  · intro x hx
    by_contra ne
    change d x ≠ 1 at ne
    by_cases z : d x = 0
    · have : 0 < #F := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,z⟩⟩
      omega
    have : 0 < #D := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩
    omega
  intro i
  by_contra ne
  have h := sum_lt_sum (s:=univ) (fun i _ => four_out tri red deg (f i))
    ⟨i,mem_univ _,lt_of_le_of_ne (four_out tri red deg (f i)) (Ne.symm ne)⟩
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at h
  change 20 < ∑ i, #(O.filter (G.Adj (f i))) at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem twins (tri : ¬Ring G 3) (seven : ¬Ring G 7)
    (fi : Function.Injective f) (red : ∀ i, G.Adj (f i) (f (next i)))
    (deg : SixMin G) (one : ∀ x ∈ exterior f, #(labels G f x) = 1)
    {y : α} (yo : y ∈ exterior f) {b : J} (by' : G.Adj (f b) y) :
    ∃ a x z, x ∈ exterior f ∧ z ∈ exterior f ∧ x ≠ z ∧
      G.Adj (f a) x ∧ G.Adj (f a) z ∧ G.Adj y x ∧ G.Adj y z := by
  have aux (x) (hx : x ∈ (exterior f).filter (G.Adj y)) :
      ∃ a : J, Far b a ∧ G.Adj (f a) x := by
    obtain ⟨xo,yx⟩ := mem_filter.mp hx
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(labels G f x) by rw [one x xo]; decide)
    have ax := (mem_filter.mp ha).2
    exact ⟨a,crossAt tri seven fi red (out yo) (out xo) yx by' ax,ax⟩
  obtain ⟨x,hx,z,hz,t,ht,xz,xt,zt⟩ := two_lt_card.mp
    ((show 2 < 4 by decide).trans_le (four_out tri red deg y))
  obtain ⟨a,ba,ax⟩ := aux x hx
  obtain ⟨c,bc,cz⟩ := aux z hz
  obtain ⟨d,bd,dt⟩ := aux t ht
  simp only [mem_filter] at hx hz ht
  rcases (show ∀ b a c d : J, Far b a → Far b c → Far b d →
      a = c ∨ a = d ∨ c = d by decide) b a c d ba bc bd with e|e|e
  · exact ⟨a,x,z,hx.1,hz.1,xz,ax,e.symm ▸ cz,hx.2,hz.2⟩
  · exact ⟨a,x,t,hx.1,ht.1,xt,ax,e.symm ▸ dt,hx.2,ht.2⟩
  · exact ⟨c,z,t,hz.1,ht.1,zt,cz,e.symm ▸ dt,hz.2,ht.2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem spread (deg : SixMin G) (one : ∀ x ∈ exterior f, #(labels G f x) = 1)
    (four : ∀ i, #((exterior f).filter (G.Adj (f i))) = 4)
    {x : α} (xo : x ∈ exterior f) (b : J) :
    ∃ c w, w ∈ exterior f ∧ b ≠ c ∧ G.Adj (f c) w ∧ G.Adj x w := by
  have inc : univ.filter (G.Adj x) ⊆
      (exterior f).filter (G.Adj x) ∪ (labels G f x).image f := by
    intro y hy
    by_cases h : y ∈ univ.image f
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image_of_mem f
        (mem_filter.mpr ⟨mem_univ i,(mem_filter.mp hy).2.symm⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,(mem_filter.mp hy).2⟩)
  have a := (deg x).trans ((card_le_card inc).trans (card_union_le _ _))
  have h := (card_image_le (f:=f) (s:=labels G f x)).trans (one x xo).le
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    (show #((exterior f).filter (G.Adj (f b))) < #((exterior f).filter (G.Adj x)) by
      rw [four]; omega)
  obtain ⟨wo,xw⟩ := mem_filter.mp hw
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < #(labels G f w) by rw [one w wo]; decide)
  have cw := (mem_filter.mp hc).2
  exact ⟨c,w,wo,fun e => nw (mem_filter.mpr ⟨wo,e.symm ▸ cw⟩),cw,xw⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem pentagon (small : Fintype.card α ≤ 25) (tri : ¬Ring G 3)
    (seven : ¬Ring G 7) (deg : SixMin G) (five : Ring G 5) : False := by
  obtain ⟨f,fi,red⟩ := five
  obtain ⟨one,four⟩ := rigid small tri seven fi red deg
  obtain ⟨y,hy⟩ := card_pos.mp
    (show 0 < #((exterior f).filter (G.Adj (f 0))) by rw [four]; decide)
  obtain ⟨yo,by'⟩ := mem_filter.mp hy
  obtain ⟨a,x,z,xo,zo,xz,ax,az,yx,yz⟩ := twins tri seven fi red deg one yo by'
  obtain ⟨c,w,wo,bc,cw,xw⟩ := spread deg one four xo 0
  obtain ⟨d,v,vo,ad,dv,wv⟩ := spread deg one four wo a
  have ba := crossAt tri seven fi red (out yo) (out xo) yx by' ax
  have ac := crossAt tri seven fi red (out xo) (out wo) xw ax cw
  have cd := crossAt tri seven fi red (out wo) (out vo) wv cw dv
  obtain ⟨bd,edge⟩ := (show ∀ a c d : J, Far 0 a → Far a c → Far c d →
    0 ≠ c → a ≠ d → 0 ≠ d ∧ (next a = d ∨ next d = a)
      by decide) a c d ba ac cd bc ad
  have da : G.Adj (f d) (f a) := by
    rcases edge with e|e
    · rw [← e]; exact (red _).symm
    · rw [← e]; exact red _
  have distinct {i j : J} {p q : α} (po : p ∈ exterior f) (ij : i ≠ j)
      (ip : G.Adj (f i) p) (jq : G.Adj (f j) q) : p ≠ q := by
    intro e
    have m : 1 < #(labels G f p) := one_lt_card.mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,ip⟩,j,mem_filter.mpr ⟨mem_univ _,e.symm ▸ jq⟩,ij⟩
    rw [one p po] at m; omega
  have zw := distinct zo ac.1 az cw
  have zv := distinct zo ad az dv
  have yw := distinct yo bc by' cw
  have yv := distinct yo bd by' dv
  have xv := distinct xo ad ax dv
  have nd : [z,y,x,w,v,f d,f a].Nodup := by
    have o1 := out xo
    have o2 := out yo
    have o3 := out zo
    have o4 := out wo
    have o5 := out vo
    unfold Outside at o1 o2 o3 o4 o5
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or]
    have := yz.ne
    have := yx.ne
    have := xw.ne
    have := wv.ne
    have := da.ne
    grind
  exact noSeven seven nd yz.symm yx xw wv dv.symm da az
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq α] in

theorem dense_split (small : Fintype.card α ≤ 25) (tri : ¬Ring G 3)
    (seven : ¬Ring G 7) (deg : SixMin G) : Split G := by
  classical
  by_contra no
  exact pentagon small tri seven deg ((dense_odd small deg seven no).resolve_left tri)

end Erdos556.SevenAlt
namespace Erdos556.SevenAlt
open Finset SimpleGraph
variable {α : Type} {G : SimpleGraph α}

structure Quad (G : SimpleGraph α) where
  f : Fin 4 → α
  links : ∀ i j, i ≠ j → G.Adj (f i) (f j)

namespace Quad
variable (Q : Quad G)
def Off (x : α) := ∀ i, x ≠ Q.f i
def Hit (x : α) (i : Fin 4) := Q.Off x ∧ G.Adj (Q.f i) x
def Mark (x : α) := ∃ i, Q.Hit x i
def Blank (x : α) := Q.Off x ∧ ¬ Q.Mark x
def Diff (x y : α) := ∃ i j, i ≠ j ∧ Q.Hit x i ∧ Q.Hit y j
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem inj : Function.Injective Q.f :=
  fun i j e => by_contra fun ne => (Q.links i j ne).ne e
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem diff_rev {x y : α} (d : Q.Diff x y) : Q.Diff y x := by
  obtain ⟨i,j,ij,a,b⟩ := d
  exact ⟨j,i,ij.symm,b,a⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem outside_mark {x : α} (h : Q.Mark x) : Q.Off x := by
  obtain ⟨_,a,_⟩ := h
  exact a
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem diff2 (seven : ¬Ring G 7) {x y z : α}
    (d : Q.Diff x y) (xy : x ≠ y) (o : Q.Off z) (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  obtain ⟨i,j,ij,⟨a,b⟩,⟨c,d⟩⟩ := d
  obtain ⟨k,l,nd⟩ := (show ∀ i j : Fin 4, i ≠ j → ∃ k l, [j,k,l,i].Nodup by decide) i j ij
  simp at nd
  have list : [x,z,y,Q.f j,Q.f k,Q.f l,Q.f i].Nodup := by
    unfold Off at a c o
    have := xz.ne
    have := yz.ne
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff Q.inj]
    grind
  exact Erdos556.SevenAlt.noSeven seven list xz yz.symm d.symm (Q.links _ _ (by grind))
    (Q.links _ _ (by grind)) (Q.links _ _ (by grind)) b
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem diff3 (seven : ¬Ring G 7) {x y z w : α}
    (d : Q.Diff x y) (nd : [x,z,w,y].Nodup) (zo : Q.Off z) (wo : Q.Off w)
    (xz : G.Adj x z) (zw : G.Adj z w) (yw : G.Adj y w) : False := by
  obtain ⟨i,j,ij,⟨a,b⟩,⟨c,d⟩⟩ := d
  obtain ⟨k,q⟩ := (show ∀ i j : Fin 4, i ≠ j → ∃ k, [j,k,i].Nodup by decide) i j ij
  simp at q
  have list : [x,z,w,y,Q.f j,Q.f k,Q.f i].Nodup := by
    unfold Off at a c zo wo
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff Q.inj] at nd ⊢
    grind
  exact Erdos556.SevenAlt.noSeven seven list xz zw yw.symm d.symm (Q.links _ _ (by grind))
    (Q.links _ _ (by grind)) b
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem diff4 (seven : ¬Ring G 7) {x y z w t : α}
    (d : Q.Diff x y) (nd : [x,z,t,w,y].Nodup) (zo : Q.Off z) (to' : Q.Off t) (wo : Q.Off w)
    (xz : G.Adj x z) (zt : G.Adj z t) (wt : G.Adj w t) (yw : G.Adj y w) : False := by
  obtain ⟨i,j,ij,⟨a,b⟩,⟨c,d⟩⟩ := d
  have list : [x,z,t,w,y,Q.f j,Q.f i].Nodup := by
    unfold Off at a c zo wo to'
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff Q.inj] at nd ⊢
    grind
  exact Erdos556.SevenAlt.noSeven seven list xz zt wt.symm yw.symm d.symm (Q.links _ _ ij.symm) b
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem separate (seven : ¬Ring G 7) {x y z w t : α}
    (d : Q.Diff x y) (xy : x ≠ y) (bz : Q.Blank z) (bw : Q.Blank w)
    (xz : G.Adj x z) (yw : G.Adj y w) (to' : Q.Off t)
    (zt : z = t ∨ G.Adj z t) (wt : w = t ∨ G.Adj w t) : False := by
  have mx : Q.Mark x := by obtain ⟨i,j,_,h,_⟩ := d; exact ⟨i,h⟩
  have my : Q.Mark y := by obtain ⟨i,j,_,_,h⟩ := d; exact ⟨j,h⟩
  have xw : x ≠ w := fun e => bw.2 (e ▸ mx)
  have yz : y ≠ z := fun e => bz.2 (e ▸ my)
  have zw : z ≠ w := fun e => Q.diff2 seven d xy bz.1 xz (e.symm ▸ yw)
  have bad (e : G.Adj z w) := Q.diff3 seven d
    (by have := xz.ne; have := yw.ne; simp; grind) bz.1 bw.1 xz e yw
  rcases zt with rfl|zt
  · exact wt.elim (Ne.symm zw) (fun e => bad e.symm)
  rcases wt with rfl|wt
  · exact bad zt
  by_cases xt : x = t
  · exact Q.diff2 seven d xy bw.1 (xt.symm ▸ wt.symm) yw
  by_cases yt : y = t
  · exact Q.diff2 seven d xy bz.1 xz (yt.symm ▸ zt.symm)
  apply Q.diff4 seven d _ bz.1 to' bw.1 xz zt wt yw
  have := xz.ne
  have := yw.ne
  have := zt.ne
  have := wt.ne
  simp
  grind

def Lit (x : α) := ∃ y, Q.Blank y ∧ G.Adj x y
def Dark (x : α) := ¬Q.Lit x ∧ ∃ y, Q.Diff x y ∧ G.Adj x y
def Ready (x : α) := Q.Lit x ∨ Q.Dark x
def Single (x : α) (i : Fin 4) := Q.Hit x i ∧ ∀ j, Q.Hit x j → j = i

variable [Fintype α] [DecidableEq α] [DecidableRel G.Adj]

private def world := (univ : Finset α) \ univ.image Q.f
private def near (x : α) := Q.world.filter (G.Adj x)
private def ball (x : α) := insert x (Q.near x)
private noncomputable def leaves (x : α) : Finset α := by
  classical
  exact insert x ((Q.near x).filter Q.Blank)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem mem_world {x : α} : x ∈ Q.world ↔ Q.Off x := by
  simp [world,Off,ne_comm]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem mem_near {x y : α} : y ∈ Q.near x ↔ Q.Off y ∧ G.Adj x y := by
  simp [near,Q.mem_world]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem mem_ball {x y : α} : y ∈ Q.ball x ↔ y = x ∨ (Q.Off y ∧ G.Adj x y) := by
  simp [ball,Q.mem_near]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem mem_leaves {x y : α} :
    y ∈ Q.leaves x ↔ y = x ∨ (Q.Blank y ∧ G.Adj x y) := by
  classical
  simp only [leaves,mem_insert,mem_filter,Q.mem_near,Blank]
  tauto
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem smallWorld (small : Fintype.card α ≤ 25) : #Q.world ≤ 21 := by
  unfold world
  rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ Q.inj,
    card_univ,card_univ,Fintype.card_fin]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem near_bound (deg : SixMin G) (x : α) (A : Finset (Fin 4))
    (inc : ∀ i, G.Adj (Q.f i) x → i ∈ A) : 6 ≤ #(Q.near x) + #A := by
  have sub : univ.filter (G.Adj x) ⊆ Q.near x ∪ A.image Q.f := by
    intro y hy
    have xy := (mem_filter.mp hy).2
    by_cases o : Q.Off y
    · exact mem_union_left _ (Q.mem_near.mpr ⟨o,xy⟩)
    unfold Off at o
    push Not at o
    obtain ⟨i,rfl⟩ := o
    exact mem_union_right _ (mem_image_of_mem _ (inc i xy.symm))
  exact (deg x).trans ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem two (deg : SixMin G) (x : α) : 2 ≤ #(Q.near x) := by
  have h := Q.near_bound deg x univ (fun i _ => mem_univ i)
  rw [card_univ,Fintype.card_fin] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem five (deg : SixMin G) {x : α} {i : Fin 4} (a : Q.Single x i) :
    5 ≤ #(Q.near x) := by
  have h := Q.near_bound deg x {i} (fun j p =>
    mem_singleton.mpr (a.2 j ⟨a.1.1,p⟩))
  rw [card_singleton] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem litPack (deg : SixMin G) {x : α} (a : Q.Blank x) :
    Q.ball x ⊆ Q.world ∧ 7 ≤ #(Q.ball x) := by
  have h := Q.near_bound deg x ∅ (fun i p => (a.2 ⟨i,a.1,p⟩).elim)
  rw [card_empty] at h
  have no : x ∉ Q.near x := fun m => (Q.mem_near.mp m).2.ne rfl
  constructor
  · exact insert_subset_iff.mpr ⟨Q.mem_world.mpr a.1,filter_subset _ _⟩
  unfold ball
  rw [card_insert_of_notMem no]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem litDisjoint (seven : ¬Ring G 7) {x y z w : α}
    (d : Q.Diff x y) (xy : x ≠ y) (bz : Q.Blank z) (bw : Q.Blank w)
    (xz : G.Adj x z) (yw : G.Adj y w) :
    Disjoint (Q.ball z) (Q.ball w) := by
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  have a : Q.Off t ∧ (z = t ∨ G.Adj z t) := by
    rcases Q.mem_ball.mp ht with rfl|h
    · exact ⟨bz.1,.inl rfl⟩
    · exact ⟨h.1,.inr h.2⟩
  exact Q.separate seven d xy bz bw xz yw a.1 a.2
    ((Q.mem_ball.mp ht').imp Eq.symm And.right)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem sprouts (seven : ¬Ring G 7) (deg : SixMin G)
    {x : α} (d : Q.Dark x) :
    ∃ i b, Q.Hit x i ∧ i ≠ b ∧ ∀ y ∈ Q.near x, Q.Single y b := by
  obtain ⟨dark,y,⟨i,b,ib,hx,hy⟩,xy⟩ := d
  have mark (z) (hz : z ∈ Q.near x) : Q.Mark z := by
    obtain ⟨o,xz⟩ := Q.mem_near.mp hz
    by_contra no
    exact dark ⟨z,⟨o,no⟩,xz⟩
  have same {u v} (hu : u ∈ Q.near x) (hv : v ∈ Q.near x) (ne : u ≠ v)
      {j k} (a : Q.Hit u j) (c : Q.Hit v k) : j = k := by
    by_contra nk
    exact Q.diff2 seven ⟨j,k,nk,a,c⟩ ne hx.1
      (Q.mem_near.mp hu).2.symm (Q.mem_near.mp hv).2.symm
  have ym : y ∈ Q.near x := Q.mem_near.mpr ⟨hy.1,xy⟩
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    (show #({y} : Finset α) < #(Q.near x) by rw [card_singleton]; exact Q.two deg x)
  have wy : w ≠ y := fun e => nw (mem_singleton.mpr e)
  obtain ⟨k,hk⟩ := mark w hw
  have kb := same hw ym wy hk hy
  have unique (z) (hz : z ∈ Q.near x) (j) (hj : Q.Hit z j) : j = b := by
    by_cases zy : z = y
    · subst z
      exact (same ym hw wy.symm hj hk).trans kb
    exact same hz ym zy hj hy
  refine ⟨i,b,hx,ib,?_⟩
  intro z hz
  obtain ⟨j,hj⟩ := mark z hz
  exact ⟨unique z hz j hj ▸ hj,unique z hz⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fanCost (seven : ¬Ring G 7) (deg : SixMin G) {x : α}
    {i b : Fin 4} (hx : Q.Hit x i) (ib : i ≠ b)
    (fan : ∀ y ∈ Q.near x, Q.Single y b) {y} (hy : y ∈ Q.near x) :
    Q.Lit y ∧ Q.leaves y ⊆ Q.world ∧ 5 ≤ #(Q.leaves y) := by
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    (show #({y} : Finset α) < #(Q.near x) by rw [card_singleton]; exact Q.two deg x)
  have wy : w ≠ y := fun e => nw (mem_singleton.mpr e)
  obtain ⟨yo,xy⟩ := Q.mem_near.mp hy
  obtain ⟨wo,xw⟩ := Q.mem_near.mp hw
  have blank (t) (ht : t ∈ (Q.near y).erase x) : Q.Blank t := by
    obtain ⟨tx,m⟩ := mem_erase.mp ht
    obtain ⟨to',yt⟩ := Q.mem_near.mp m
    refine ⟨to',?_⟩
    rintro ⟨j,hj⟩
    have ji : j = i := by
      by_contra ne
      exact Q.diff2 seven ⟨j,i,ne,hj,hx⟩ tx yo yt.symm xy
    subst j
    have tw : t ≠ w := fun e => ib ((fan w hw).2 _ (e ▸ hj))
    apply Q.diff3 seven ⟨i,b,ib,hj,(fan w hw).1⟩ _ yo hx.1 yt.symm xy.symm xw.symm
    have := xy.ne
    have := xw.ne
    have := yt.ne
    simp
    grind
  have size : 4 ≤ #((Q.near y).erase x) := by
    have h := Q.five deg (fan y hy)
    rw [card_erase_of_mem (Q.mem_near.mpr ⟨hx.1,xy.symm⟩)]
    omega
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < #((Q.near y).erase x) by omega)
  refine ⟨⟨t,blank t ht,(Q.mem_near.mp (mem_erase.mp ht).2).2⟩,?_,?_⟩
  · intro z hz
    apply Q.mem_world.mpr
    rcases Q.mem_leaves.mp hz with rfl|⟨a,_⟩
    · exact yo
    exact a.1
  have notin : y ∉ (Q.near y).erase x :=
    fun h => (Q.mem_near.mp (mem_erase.mp h).2).2.ne rfl
  have sub : insert y ((Q.near y).erase x) ⊆ Q.leaves y := by
    intro z hz
    apply Q.mem_leaves.mpr
    rcases mem_insert.mp hz with eq|m
    · exact .inl eq
    exact .inr ⟨blank z m,(Q.mem_near.mp (mem_erase.mp m).2).2⟩
  have := card_le_card sub
  rw [card_insert_of_notMem notin] at this
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fanDisjoint (seven : ¬Ring G 7) {x y z : α}
    (d : Q.Diff x z) (my : Q.Mark y) (mz : Q.Mark z)
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : y ≠ z) :
    Disjoint (Q.leaves y) (Q.leaves z) := by
  apply Finset.disjoint_left.mpr
  intro t ht ht'
  rcases Q.mem_leaves.mp ht with rfl|⟨a,yt⟩
  · rcases Q.mem_leaves.mp ht' with eq|⟨b,_⟩
    · exact yz eq
    exact b.2 my
  rcases Q.mem_leaves.mp ht' with eq|⟨_,zt⟩
  · exact a.2 (eq.symm ▸ mz)
  apply Q.diff3 seven d _ (Q.outside_mark my) a.1 xy yt zt
  have := xy.ne
  have := xz.ne
  have := yt.ne
  have := zt.ne
  have xt : x ≠ t := by
    intro e
    obtain ⟨i,j,_,h,_⟩ := d
    exact a.2 ⟨i,e ▸ h⟩
  simp
  grind

private def FanMember (x : α) (b : Fin 4) (t : α) :=
  ∃ y, Q.Single y b ∧ Q.Lit y ∧ G.Adj x y ∧ (t = y ∨ Q.Blank t ∧ G.Adj y t)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem makeFan (seven : ¬Ring G 7) (deg : SixMin G) {x} (d : Q.Dark x) :
    ∃ (b : Fin 4) (A : Finset α), A ⊆ Q.world ∧ 10 ≤ #A ∧ ∀ t ∈ A, Q.FanMember x b t := by
  obtain ⟨i,b,hx,ib,fan⟩ := Q.sprouts seven deg d
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp (Q.two deg x)
  have xy := (Q.mem_near.mp hy).2
  have xz := (Q.mem_near.mp hz).2
  obtain ⟨ly,sy,cy⟩ := Q.fanCost seven deg hx ib fan hy
  obtain ⟨lz,sz,cz⟩ := Q.fanCost seven deg hx ib fan hz
  have disj := Q.fanDisjoint seven ⟨i,b,ib,hx,(fan z hz).1⟩
    ⟨b,(fan y hy).1⟩ ⟨b,(fan z hz).1⟩ xy xz yz
  refine ⟨b,Q.leaves y ∪ Q.leaves z,union_subset sy sz,?_,?_⟩
  · rw [card_union_of_disjoint disj]; omega
  intro t ht
  rcases mem_union.mp ht with h|h
  · exact ⟨y,fan y hy,ly,xy,Q.mem_leaves.mp h⟩
  exact ⟨z,fan z hz,lz,xz,Q.mem_leaves.mp h⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private theorem marked_dark {x} (d : Q.Dark x) : Q.Mark x := by
  obtain ⟨_,_,⟨i,_,_,a,_⟩,_⟩ := d
  exact ⟨i,a⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private theorem root_free {x y b} (dx : Q.Dark x) (m : Q.FanMember y b x) : False := by
  obtain ⟨z,_,lz,_,rfl|⟨h,_⟩⟩ := m
  · exact dx.1 lz
  exact h.2 (Q.marked_dark dx)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private theorem disjointFans (seven : ¬Ring G 7)
    {x y t b c} (dx : Q.Dark x) (dy : Q.Dark y) (xy : x ≠ y) (d : Q.Diff x y)
    (mt : Q.FanMember x b t) (nt : Q.FanMember y c t) : False := by
  obtain ⟨z,hz,lz,xz,r⟩ := mt
  obtain ⟨w,hw,lw,yw,s⟩ := nt
  have zw : z ≠ w := fun e => Q.diff2 seven d xy hz.1.1 xz (e.symm ▸ yw)
  rcases r with rfl|⟨a,zt⟩
  · rcases s with e|⟨b',_⟩
    · exact zw e
    exact b'.2 ⟨b,hz.1⟩
  rcases s with e|⟨_,wt⟩
  · exact a.2 ⟨c,e.symm ▸ hw.1⟩
  apply Q.diff4 seven d _ hz.1.1 a.1 hw.1.1 xz zt wt yw
  have xw : x ≠ w := fun e => dx.1 (e.symm ▸ lw)
  have yz : y ≠ z := fun e => dy.1 (e.symm ▸ lz)
  have xt : x ≠ t := fun e => a.2 (e ▸ Q.marked_dark dx)
  have yt : y ≠ t := fun e => a.2 (e ▸ Q.marked_dark dy)
  have := zt.ne
  have := wt.ne
  have := xz.ne
  have := yw.ne
  simp
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem oneDark (small : Fintype.card α ≤ 25) (seven : ¬Ring G 7)
    (deg : SixMin G) {x y} (dx : Q.Dark x) (dy : Q.Dark y)
    (xy : x ≠ y) (d : Q.Diff x y) : False := by
  obtain ⟨b,A,sa,ca,ma⟩ := Q.makeFan seven deg dx
  obtain ⟨c,B,sb,cb,mb⟩ := Q.makeFan seven deg dy
  have xa : x ∉ A := fun h => Q.root_free dx (ma _ h)
  have yb : y ∉ B := fun h => Q.root_free dy (mb _ h)
  have disj : Disjoint (insert x A) (insert y B) := by
    apply Finset.disjoint_left.mpr
    intro t ht kt
    rcases mem_insert.mp ht with rfl|ha
    · rcases mem_insert.mp kt with e|h
      · exact xy e
      exact Q.root_free dx (mb _ h)
    rcases mem_insert.mp kt with rfl|hb
    · exact Q.root_free dy (ma _ ha)
    exact Q.disjointFans seven dx dy xy d (ma _ ha) (mb _ hb)
  have ax := insert_subset_iff.mpr
    ⟨Q.mem_world.mpr (Q.outside_mark (Q.marked_dark dx)),sa⟩
  have by' := insert_subset_iff.mpr
    ⟨Q.mem_world.mpr (Q.outside_mark (Q.marked_dark dy)),sb⟩
  have size := (card_le_card (union_subset ax by')).trans (Q.smallWorld small)
  rw [card_union_of_disjoint disj,card_insert_of_notMem xa,card_insert_of_notMem yb] at size
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem disjointLight (seven : ¬Ring G 7) {x y z t b j}
    (m : Q.FanMember x b t) (hj : Q.Hit y j) (ne : b ≠ j)
    (bz : Q.Blank z) (yz : G.Adj y z) (mem : t ∈ Q.ball z) : False := by
  obtain ⟨w,hw,_,_,r⟩ := m
  have d : Q.Diff w y := ⟨b,j,ne,hw.1,hj⟩
  have wy : w ≠ y := fun e => ne ((hw.2 j (e.symm ▸ hj)).symm)
  have wz : w ≠ z := fun e => bz.2 ⟨b,e ▸ hw.1⟩
  rcases r with rfl|⟨bt,wt⟩
  · rcases Q.mem_ball.mp mem with e|⟨_,zw⟩
    · exact wz e
    exact Q.diff2 seven d wy bz.1 zw.symm yz
  rcases Q.mem_ball.mp mem with rfl|⟨_,zt⟩
  · exact Q.diff2 seven d wy bz.1 wt yz
  apply Q.diff3 seven d _ bt.1 bz.1 wt zt.symm yz
  have yt : y ≠ t := fun e => bt.2 ⟨j,e ▸ hj⟩
  have := yz.ne
  have := zt.ne
  have := wt.ne
  simp
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem upgrade (seven : ¬Ring G 7) (deg : SixMin G)
    {x i} (h : Q.Hit x i) : ∃ z, Q.Hit z i ∧ Q.Ready z ∧ (z = x ∨ Q.Single z i) := by
  by_contra no
  have step {u} (a : Q.Hit u i) (hu : u = x ∨ Q.Single u i)
      {y} (m : y ∈ Q.near u) : Q.Single y i := by
    obtain ⟨yo,uy⟩ := Q.mem_near.mp m
    have nr : ¬Q.Ready u := fun r => no ⟨u,a,r,hu⟩
    have dark : ¬Q.Lit u := fun e => nr (.inl e)
    have my : Q.Mark y := by
      by_contra n
      exact dark ⟨y,⟨yo,n⟩,uy⟩
    have unique (j) (b : Q.Hit y j) : j = i := by
      by_contra ne
      exact nr (.inr ⟨dark,y,⟨i,j,Ne.symm ne,a,b⟩,uy⟩)
    obtain ⟨j,b⟩ := my
    exact ⟨unique j b ▸ b,unique⟩
  obtain ⟨a,ma⟩ := card_pos.mp ((show 0 < 2 by decide).trans_le (Q.two deg x))
  have ha := step h (.inl rfl) ma
  have xa := (Q.mem_near.mp ma).2
  have next' {u} (hu : Q.Single u i) (L : List α) (l : L.length ≤ 4) :
      ∃ y, Q.Single y i ∧ G.Adj u y ∧ y ∉ L := by
    have size := (List.toFinset_card_le (l:=L)).trans l
    obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
      (size.trans_lt ((show 4 < 5 by decide).trans_le (Q.five deg hu)))
    exact ⟨y,step hu.1 (.inr hu) hy,(Q.mem_near.mp hy).2,fun m => ny (List.mem_toFinset.mpr m)⟩
  obtain ⟨b,hb,ab,nb⟩ := next' ha [x] (by simp)
  obtain ⟨c,hc,bc,nc⟩ := next' hb [x,a] (by simp)
  obtain ⟨d,hd,cd,nd⟩ := next' hc [x,a,b] (by simp)
  obtain ⟨e,he,de,ne⟩ := next' hd [x,a,b,c] (by simp)
  apply Erdos556.SevenAlt.noSeven seven _ h.2 xa ab bc cd de he.1.2.symm
  have := xa.ne
  have := ab.ne
  have := bc.ne
  have := cd.ne
  have := de.ne
  have := h.2.ne
  have := ha.1.2.ne
  have := hb.1.2.ne
  have := hc.1.2.ne
  have := hd.1.2.ne
  have := he.1.2.ne
  simp at nb nc nd ne ⊢
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [Fintype α] [DecidableRel G.Adj] in
private theorem sdr (S : Fin 4 → Finset α) (big : ∀ i, 3 ≤ #(S i))
    (rich : ∃ i j, ∃ x ∈ S i, x ∉ S j) :
    ∃ r : Fin 4 → α, Function.Injective r ∧ ∀ i, r i ∈ S i := by
  obtain ⟨i,j,x,xi,nj⟩ := rich
  have ij : i ≠ j := fun e => nj (e ▸ xi)
  obtain ⟨k,l,nd,cov⟩ := (show ∀ i j : Fin 4, i ≠ j →
    ∃ k l, [i,j,k,l].Nodup ∧ ∀ a, a ∈ [i,j,k,l] by decide) i j ij
  obtain ⟨y,hy,ny⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x} : Finset α) < #(S k) by rw [card_singleton]; exact lt_of_lt_of_le (by decide : 1 < 3) (big _))
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    ((show #({x,y} : Finset α) ≤ 2 from card_le_two).trans_lt (big l))
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    ((show #({y,z} : Finset α) ≤ 2 from card_le_two).trans_lt (big j))
  have wx : w ≠ x := fun e => nj (e ▸ hw)
  let q := fun a : Fin 4 => if a = i then x else if a = k then y else if a = l then z else w
  simp at nd cov ny nz nw
  refine ⟨q,?_,?_⟩
  · intro a b eq
    have ca := cov a
    have cb := cov b
    unfold q at eq
    grind
  intro a
  have m := cov a
  unfold q
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem reps (seven : ¬Ring G 7) (deg : SixMin G) :
    ∃ r : Fin 4 → α, Function.Injective r ∧ ∀ i, Q.Hit (r i) i ∧ Q.Ready (r i) := by
  let S := fun i => Q.near (Q.f i)
  have big (i) : 3 ≤ #(S i) := by
    have h := Q.near_bound deg (Q.f i) (univ.erase i) (fun j a =>
      mem_erase.mpr ⟨fun e => a.ne (e ▸ rfl),mem_univ _⟩)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h
    unfold S
    omega
  have rich : ∃ i j, ∃ x ∈ S i, x ∉ S j := by
    by_contra n
    push Not at n
    obtain ⟨x,mx,y,my,z,mz,xy,xz,yz⟩ := two_lt_card.mp (big 0)
    have a (i) := Q.mem_near.mp (n 0 i x mx)
    have b (i) := Q.mem_near.mp (n 0 i y my)
    have c (i) := Q.mem_near.mp (n 0 i z mz)
    apply Erdos556.SevenAlt.noSeven seven _ (a 0).2 (a 1).2.symm (b 1).2
      (b 2).2.symm (c 2).2 (c 3).2.symm (Q.links 3 0 (by decide))
    have u := (a 0).1
    have v := (b 0).1
    have w := (c 0).1
    unfold Off at u v w
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff Q.inj]
    grind
  obtain ⟨r,ri,rm⟩ := sdr S big rich
  choose z hz rz alt using fun i => Q.upgrade seven deg (show Q.Hit (r i) i from Q.mem_near.mp (rm i))
  refine ⟨z,?_,fun i => ⟨hz i,rz i⟩⟩
  intro i j eq
  rcases alt i with ei|si
  · rcases alt j with ej|sj
    · exact ri (ei.symm.trans (eq.trans ej))
    exact sj.2 _ (eq ▸ hz i)
  exact (si.2 _ (eq.symm ▸ hz j)).symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem crowded (small : Fintype.card α ≤ 25) (seven : ¬Ring G 7)
    (deg : SixMin G) (r : Fin 4 → α) (ri : Function.Injective r)
    (h : ∀ i, Q.Hit (r i) i) (light : ∀ i, Q.Lit (r i)) : False := by
  choose z bz rz using light
  let A := fun i => Q.ball (z i)
  have disj (i j) (ne : i ≠ j) : Disjoint (A i) (A j) :=
    Q.litDisjoint seven ⟨i,j,ne,h i,h j⟩ (ri.ne ne) (bz i) (bz j) (rz i) (rz j)
  have h1 (i) : A i ⊆ Q.world := (Q.litPack deg (bz i)).1
  have h2 (i) : 7 ≤ #(A i) := (Q.litPack deg (bz i)).2
  have a := union_subset (union_subset (h1 0) (h1 1)) (union_subset (h1 2) (h1 3))
  have u := (card_le_card a).trans (Q.smallWorld small)
  have d : Disjoint (A 0 ∪ A 1) (A 2 ∪ A 3) := by
    simp only [Finset.disjoint_union_left,Finset.disjoint_union_right]
    exact ⟨⟨disj _ _ (by decide),disj _ _ (by decide)⟩,
      disj _ _ (by decide),disj _ _ (by decide)⟩
  rw [card_union_of_disjoint d,card_union_of_disjoint (disj 0 1 (by decide)),
    card_union_of_disjoint (disj 2 3 (by decide))] at u
  have := h2 0
  have := h2 1
  have := h2 2
  have := h2 3
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem dim (small : Fintype.card α ≤ 25) (seven : ¬Ring G 7)
    (deg : SixMin G) (r : Fin 4 → α) (ri : Function.Injective r)
    (h : ∀ i, Q.Hit (r i) i) (ready : ∀ i, Q.Ready (r i))
    (i : Fin 4) (dark : Q.Dark (r i)) : False := by
  obtain ⟨b,A,sa,ca,ma⟩ := Q.makeFan seven deg dark
  obtain ⟨j,k,ij,ik,bj,bk,jk⟩ := (show ∀ i b : Fin 4,
    ∃ j k, i ≠ j ∧ i ≠ k ∧ b ≠ j ∧ b ≠ k ∧ j ≠ k by decide) i b
  have lit (p) (ne : i ≠ p) : Q.Lit (r p) := by
    rcases ready p with l|d
    · exact l
    exact (Q.oneDark small seven deg dark d (ri.ne ne) ⟨i,p,ne,h i,h p⟩).elim
  obtain ⟨z,bz,rz⟩ := lit j ij
  obtain ⟨w,bw,rw'⟩ := lit k ik
  obtain ⟨sz,cz⟩ := Q.litPack deg bz
  obtain ⟨sw,cw⟩ := Q.litPack deg bw
  have d := Q.litDisjoint seven ⟨j,k,jk,h j,h k⟩ (ri.ne jk) bz bw rz rw'
  have da : Disjoint A (Q.ball z ∪ Q.ball w) := by
    apply Finset.disjoint_left.mpr
    intro t ht mt
    rcases mem_union.mp mt with hz|hw
    · exact Q.disjointLight seven (ma _ ht) (h j) bj bz rz hz
    exact Q.disjointLight seven (ma _ ht) (h k) bk bw rw' hw
  have u := (card_le_card (union_subset sa (union_subset sz sw))).trans (Q.smallWorld small)
  rw [card_union_of_disjoint da,card_union_of_disjoint d] at u
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq α] in

theorem seven_of_quad (small : Fintype.card α ≤ 25) (deg : SixMin G)
    (block : Quad G) : Ring G 7 := by
  classical
  by_contra seven
  obtain ⟨r,ri,hr⟩ := block.reps seven deg
  have h := fun i => (hr i).1
  have a := fun i => (hr i).2
  apply block.crowded small seven deg r ri h
  intro i
  exact (a i).resolve_right (block.dim small seven deg r ri h a i)

end Quad
end Erdos556.SevenAlt

namespace Erdos556.SevenAlt
open Finset SimpleGraph

namespace Peel

abbrev T := Vertex 25
variable (c : Coloring 25) (r : Color)

def count (U : Finset T) (x : T) := #(U.filter ((c.colourGraph r).Adj x))
def mass (U : Finset T) := ∑ x ∈ U, count c r U x
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem mass_all :
    mass c r univ = 2 * #((c.colourGraph r).edgeFinset) := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  unfold mass count
  apply sum_congr rfl
  intro x _
  rw [← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem count_add {A B : Finset T} (d : Disjoint A B) (x : T) :
    count c r (A ∪ B) x = count c r A x + count c r B x := by
  unfold count
  rw [filter_union,card_union_of_disjoint]
  exact d.mono (filter_subset _ _) (filter_subset _ _)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem count_swap (A B : Finset T) :
    ∑ x ∈ A, count c r B x = ∑ y ∈ B, count c r A y := by
  unfold count
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : (c.colourGraph r).Adj x y
  · simp [h,h.symm]
  · simp [h,show ¬(c.colourGraph r).Adj y x from fun a => h a.symm]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem mass_add {A B : Finset T} (d : Disjoint A B) :
    mass c r (A ∪ B) = mass c r A + mass c r B + 2 * ∑ y ∈ B, count c r A y := by
  unfold mass
  rw [sum_union d]
  simp only [count_add c r d,sum_add_distrib]
  rw [count_swap c r A B]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem mass_insert {A : Finset T} {x : T} (nx : x ∉ A) :
    mass c r (insert x A) = mass c r A + 2 * count c r A x := by
  have d : Disjoint A {x} := Finset.disjoint_singleton_right.mpr nx
  have e : insert x A = A ∪ {x} := by ext; simp
  have s : mass c r {x} = 0 := by simp [mass,count]
  rw [e,mass_add c r d,s,sum_singleton,Nat.add_zero]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem mass_drop {A : Finset T} {x : T} (m : x ∈ A) :
    mass c r A = mass c r (A.erase x) + 2 * count c r A x := by
  have a := mass_insert c r (notMem_erase x A)
  rw [insert_erase m] at a
  have eq : count c r (A.erase x) x = count c r A x := by
    unfold count
    congr 1
    ext y
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  rwa [eq] at a

def Bound (S : Finset T) : Prop :=
  ∀ U : Finset T, S ⊆ U → mass c r U + 10 * #S ≤ mass c r S + 10 * #U

variable {c r}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bound.next {S : Finset T} (h : Bound c r S) {x : T} (hx : x ∈ S)
    (low : count c r S x ≤ 5) : Bound c r (S.erase x) := by
  intro U hu
  have n := mass_drop c r hx
  have card := card_erase_of_mem hx
  have pos := card_pos.mpr ⟨x,hx⟩
  by_cases mem : x ∈ U
  · have sub : S ⊆ U := by
      rw [← insert_erase hx]
      exact insert_subset_iff.mpr ⟨mem,hu⟩
    have := h U sub
    omega
  have sub : S ⊆ insert x U := by
    conv_lhs => rw [← insert_erase hx]
    exact insert_subset_insert x hu
  have le := h _ sub
  have cmp : count c r S x ≤ count c r U x := by
    apply card_le_card
    intro y m
    obtain ⟨my,e⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨hu (mem_erase.mpr ⟨e.ne.symm,my⟩),e⟩
  rw [mass_insert c r mem,card_insert_of_notMem mem] at le
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Bound.outside {S : Finset T} (h : Bound c r S) {x : T} (nx : x ∉ S) :
    count c r S x ≤ 5 := by
  have a := h _ (subset_insert x S)
  rw [mass_insert c r nx,card_insert_of_notMem nx] at a
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem finish {cut : Nat} (S : Finset T) (h : Bound c r S) (hc : cut ≤ #S) :
    ∃ U : Finset T, Bound c r U ∧ cut ≤ #U ∧
      (#U = cut ∨ ∀ x ∈ U, 6 ≤ count c r U x) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : #S = cut
    · exact ⟨S,h,hc,.inl e⟩
    by_cases sat : ∀ x ∈ S, 6 ≤ count c r S x
    · exact ⟨S,h,hc,.inr sat⟩
    push Not at sat
    obtain ⟨x,hx,lo⟩ := sat
    exact ih _ (erase_ssubset hx) (h.next hx (by omega)) (by rw [card_erase_of_mem hx]; omega)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem terminal (c : Coloring 25) (cut : Nat) (le : cut ≤ 25) :
    ∃ (r : Color) (U : Finset T), 200 ≤ mass c r univ ∧ Bound c r U ∧
      cut ≤ #U ∧ 10 * #U ≤ mass c r U + 50 ∧
      (#U = cut ∨ ∀ x ∈ U, 6 ≤ count c r U x) := by
  obtain ⟨r,high⟩ := exists_colour_above c (B := 99) (by decide)
  have dense : 200 ≤ mass c r univ := by rw [mass_all]; omega
  have h : Bound c r univ := by
    intro U su
    rw [show U = univ from Subset.antisymm (subset_univ _) su]
  obtain ⟨U,b,m,s⟩ := finish univ h (by simpa using le : cut ≤ #(univ : Finset T))
  have b' := b _ (subset_univ _)
  rw [card_univ,Fintype.card_fin] at b'
  exact ⟨r,U,dense,b,m,by omega,s⟩

variable {A B : Finset T}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem outside_count {x : T} (nx : x ∉ A) :
    count c r A x = #(A.filter (fun z => c.color x z = r)) := by
  unfold count
  congr 1
  ext z
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun e => nx (e.symm ▸ h.1),h.2⟩⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem erased_count (x : T) :
    count c r A x = #((A.erase x).filter (fun z => c.color x z = r)) := by
  unfold count
  congr 1
  ext z
  simp only [mem_filter,mem_erase]
  exact ⟨fun h => ⟨⟨h.2.1.symm,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1.symm,h.2⟩⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem empty_mass (mis : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c.color x y ≠ r) :
    mass c r A = 0 := by
  apply sum_eq_zero
  intro x hx
  unfold count
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro y m
  obtain ⟨hy,e⟩ := mem_filter.mp m
  exact mis x hx y hy e.1 e.2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem split_mass (d : Disjoint A B)
    (a : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c.color x y ≠ r)
    (b : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → c.color x y ≠ r) :
    mass c r (A ∪ B) ≤ 2 * #A * #B := by
  have h : ∑ y ∈ B, count c r A y ≤ ∑ _ ∈ B, #A :=
    sum_le_sum fun _ _ => card_filter_le _ _
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at h
  rw [mass_add c r d,empty_mass a,empty_mass b,mul_assoc]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem budget (dense : 200 ≤ mass c r univ) (bound : Bound c r (A ∪ B))
    (d : Disjoint A B)
    (a : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c.color x y ≠ r)
    (b : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → c.color x y ≠ r) :
    let U := A ∪ B
    let O := univ \ U
    (200 ≤ (∑ x ∈ O, (2 * #(U.filter (fun z => c.color x z = r)) +
      #((O.erase x).filter (fun z => c.color x z = r)))) + 2 * #A * #B) ∧
      ∀ x ∈ O, #(U.filter (fun z => c.color x z = r)) ≤ 5 := by
  intro U O
  have ext' (x) (hx : x ∈ O) : x ∉ U := (mem_sdiff.mp hx).2
  have sep : Disjoint U O := Finset.disjoint_left.mpr (fun x h k => ext' x k h)
  have eq := mass_add c r sep
  rw [show U ∪ O = univ from union_sdiff_of_subset (subset_univ _)] at eq
  constructor
  · have swap : (∑ x ∈ O, (2 * #(U.filter (fun z => c.color x z = r)) +
        #((O.erase x).filter (fun z => c.color x z = r)))) =
        2 * (∑ x ∈ O, count c r U x) + mass c r O := by
      rw [mul_sum,mass,← sum_add_distrib]
      refine sum_congr rfl fun x hx => ?_
      rw [outside_count (ext' x hx),erased_count]
    rw [swap]
    have cap : mass c r U ≤ 2 * #A * #B := split_mass d a b
    omega
  intro x hx
  rw [← outside_count (ext' x hx)]
  exact bound.outside (ext' x hx)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem subset_budget {U : Finset T} (bound : Bound c r U) (H : Finset T)
    (sub : H ⊆ univ \ U) :
    (∑ x ∈ H, (2 * #(U.filter (fun z => c.color x z = r)) +
      #((H.erase x).filter (fun z => c.color x z = r)))) ≤ 10 * #H := by
  have ext' (x) (hx : x ∈ H) : x ∉ U := (mem_sdiff.mp (sub hx)).2
  have sep : Disjoint U H := Finset.disjoint_left.mpr (fun x h k => ext' x k h)
  have b := bound (U ∪ H) subset_union_left
  rw [mass_add c r sep,card_union_of_disjoint sep] at b
  have swap : (∑ x ∈ H, (2 * #(U.filter (fun z => c.color x z = r)) +
      #((H.erase x).filter (fun z => c.color x z = r)))) =
      2 * (∑ x ∈ H, count c r U x) + mass c r H := by
    rw [mul_sum,mass,← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    rw [outside_count (ext' x hx),erased_count]
  rw [swap]
  omega

end Peel
end Erdos556.SevenAlt
namespace Erdos556.SevenAlt.Peel
open Finset SimpleGraph

variable {c : Coloring 25} {r : Color} {U : Finset T}

abbrev coreGraph (c : Coloring 25) (r : Color) (U : Finset T) :=
  SimpleGraph.induce (U : Set T) (c.colourGraph r)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem core_count (x : ↥U) :
    count c r U x = #(univ.filter ((coreGraph c r U).Adj x)) := by
  symm
  refine card_bij (fun (y : ↥U) _ => y.val) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨y.property,(mem_filter.mp hy).2⟩
  · intro a _ b _ eq
    exact Subtype.ext eq
  · intro y hy
    obtain ⟨m,e⟩ := mem_filter.mp hy
    exact ⟨⟨y,m⟩,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem core_mass (c : Coloring 25) (r : Color) (U : Finset T) :
    mass c r U = 2 * #((coreGraph c r U).edgeFinset) := by
  rw [← sum_degrees_eq_twice_card_edges,mass,← sum_coe_sort]
  apply sum_congr rfl
  intro x _
  rw [core_count,← card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem split_blocks (h : Split (coreGraph c r U)) :
    ∃ (A B : Finset T), A ∪ B = U ∧ Disjoint A B ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → c.color x y ≠ r) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → c.color x y ≠ r) := by
  obtain ⟨side,opp⟩ := h
  let m := fun x : T => if h : x ∈ U then side ⟨x,h⟩ else false
  let S := fun a : Bool => U.filter fun x => m x = a
  have mono (a) (x) (hx : x ∈ S a) (y) (hy : y ∈ S a) (ne : x ≠ y)
      (e : c.color x y = r) : False := by
    obtain ⟨xu,mx⟩ := mem_filter.mp hx
    obtain ⟨yu,my⟩ := mem_filter.mp hy
    apply opp ⟨x,xu⟩ ⟨y,yu⟩ ⟨ne,e⟩
    simpa only [m,dif_pos xu,dif_pos yu] using mx.trans my.symm
  refine ⟨S true,S false,?_,?_,mono true,mono false⟩
  · ext x
    cases eq : m x <;> simp [S,eq]
  · refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact Bool.noConfusion ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem residual (c : Coloring 25) (avoid : ¬ HasMonoCycle c 7) :
    ∃ (r : Color) (U : Finset T), 200 ≤ mass c r univ ∧ Bound c r U ∧
      12 ≤ #U ∧ 10 * #U ≤ mass c r U + 50 ∧
      (#U = 12 ∨ ∀ x ∈ U, 6 ≤ count c r U x) ∧
      ¬Ring (coreGraph c r U) 7 ∧
      (Split (coreGraph c r U) ∨
        (¬Split (coreGraph c r U) ∧ #U = 12 ∧ 35 ≤ #((coreGraph c r U).edgeFinset)) ∨
        (¬Split (coreGraph c r U) ∧ 13 ≤ #U ∧ SixMin (coreGraph c r U) ∧
          Ring (coreGraph c r U) 3 ∧ ¬Nonempty (Quad (coreGraph c r U)))) := by
  obtain ⟨r,U,d,b,m,n,t⟩ := terminal c 12 (by decide)
  have seven : ¬Ring (coreGraph c r U) 7 := by
    rintro ⟨f,fi,mono⟩
    exact avoid ⟨fun i => (f i).val,r,fun _ _ e => fi (Subtype.ext e),fun i => (mono i).2⟩
  refine ⟨r,U,d,b,m,n,t,seven,?_⟩
  by_cases h : Split (coreGraph c r U)
  · exact .inl h
  right
  by_cases e : #U = 12
  · rw [core_mass] at n
    exact .inl ⟨h,e,by omega⟩
  have deg : SixMin (coreGraph c r U) := by
    intro x
    rw [← core_count]
    exact t.resolve_left e x x.property
  have small : Fintype.card ↥U ≤ 25 := by
    rw [Fintype.card_coe]
    exact (card_le_univ U).trans (by simp)
  have tri : Ring (coreGraph c r U) 3 :=
    by_contra fun no => h (dense_split small no seven deg)
  exact .inr ⟨h,by omega,deg,tri,fun ⟨q⟩ => seven (Quad.seven_of_quad small deg q)⟩

end Erdos556.SevenAlt.Peel

namespace Erdos556.SevenAlt
open Finset SimpleGraph

variable {α : Type} {G : SimpleGraph α}

structure Zone (G : SimpleGraph α) where
  M : Finset α
  B : Finset α
  tag : α → Fin 3
  dis : Disjoint M B
  small : #B ≤ 10
  big : ∀ i, 4 ≤ #(M.filter (fun x => tag x = i))
  same : ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ M, G.Adj x y → G.Adj x z →
    tag x = tag y → tag x = tag z → y = z
  three : ∀ x ∈ M, ∀ y ∈ M, ∀ a, (a ∈ M ∨ a ∈ B) → ∀ b, (b ∈ M ∨ b ∈ B) → [x,a,b,y].Nodup →
    G.Adj x a → G.Adj a b → G.Adj b y → tag x = tag y
  four : ∀ x ∈ M, ∀ y ∈ M, ∀ a ∈ B, ∀ b ∈ M, ∀ c ∈ B, [x,a,b,c,y].Nodup →
    G.Adj x a → G.Adj a b → G.Adj b c → G.Adj c y → tag x = tag y

namespace Zone
variable [DecidableEq α] [DecidableRel G.Adj] (Z : Zone G)

private def group (i : Fin 3) := Z.M.filter (fun x => Z.tag x = i)
private def marked (x : α) := Z.M.filter (G.Adj x)
private def blanks (x : α) := Z.B.filter (G.Adj x)
private def Busy (x : α) := ∃ y ∈ Z.marked x, Z.tag x ≠ Z.tag y
private def fives := ∀ x ∈ Z.M, 5 ≤ #(Z.marked x) + #(Z.blanks x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] [DecidableEq α] in
private theorem sep {x y} (a : x ∈ Z.M) (b : y ∈ Z.B) : x ≠ y :=
  fun e => Finset.disjoint_left.mp Z.dis (e ▸ a) b
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
private theorem sum_pack (S : Finset α) (F : α → Finset α)
    (sub : ∀ x ∈ S, F x ⊆ Z.B)
    (disj : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (F x) (F y)) :
    ∑ x ∈ S, #(F x) ≤ 10 := by
  have h : (↑S : Set α).PairwiseDisjoint F :=
    fun x hx y hy ne => disj x hx y hy ne
  rw [← card_biUnion h]
  exact (card_le_card (biUnion_subset.mpr sub)).trans Z.small
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq α] in
private theorem chain {x y z t} (mx : x ∈ Z.M) (p : y ∈ Z.marked x)
    (q : z ∈ Z.marked x) (r : t ∈ Z.marked y) (yz : y ≠ z) (tx : t ≠ x) :
    Z.tag t = Z.tag z := by
  by_cases e : t = z
  · rw [e]
  obtain ⟨my,xy⟩ := mem_filter.mp p
  obtain ⟨mz,xz⟩ := mem_filter.mp q
  obtain ⟨mt,yt⟩ := mem_filter.mp r
  apply Z.three _ mt _ mz _ (.inl my) _ (.inl mx) _ yt.symm xy.symm xz
  have := xy.ne
  have := xz.ne
  have := yt.ne
  simp; grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq α] in
private theorem avoidShare {x y z} (mx : x ∈ Z.M) (p : y ∈ Z.marked x)
    (mz : z ∈ Z.M) (yz : y ≠ z) (xz : Z.tag x ≠ Z.tag z) :
    Disjoint (Z.blanks y) (Z.blanks z) := by
  apply Finset.disjoint_left.mpr
  intro t ht kt
  obtain ⟨my,xy⟩ := mem_filter.mp p
  obtain ⟨bt,yt⟩ := mem_filter.mp ht
  have zt := (mem_filter.mp kt).2
  apply xz
  apply Z.three _ mx _ mz _ (.inl my) _ (.inr bt) _ xy yt zt.symm
  have := xy.ne
  have := Z.sep mx bt
  have := yt.ne
  have := zt.ne
  have ne : x ≠ z := fun e => xz (congrArg Z.tag e)
  simp
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq α] in
private theorem sibling {x y z} (mx : x ∈ Z.M) (p : y ∈ Z.marked x)
    (q : z ∈ Z.marked x) (yz : y ≠ z) :
    Disjoint (Z.blanks y) (Z.blanks z) := by
  by_cases d : Z.tag x = Z.tag z
  · have e : Z.tag x ≠ Z.tag y := fun e => yz
      (Z.same x mx _ (mem_filter.mp p).1 _ (mem_filter.mp q).1
        (mem_filter.mp p).2 (mem_filter.mp q).2 e d)
    exact (Z.avoidShare mx q (mem_filter.mp p).1 yz.symm e).symm
  exact Z.avoidShare mx p (mem_filter.mp q).1 yz d
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem cost4 (deg : Z.fives) {x y z w}
    (mx : x ∈ Z.M) (p : y ∈ Z.marked x) (q : z ∈ Z.marked x) (r : w ∈ Z.marked x)
    (yz : y ≠ z) (yw : y ≠ w) (d : Z.tag z ≠ Z.tag w) :
    4 ≤ #(Z.blanks y) := by
  have sub : Z.marked y ⊆ {x} := by
    intro t h
    by_cases e : t = x
    · exact mem_singleton.mpr e
    exact (d ((Z.chain mx p q h yz e).symm.trans (Z.chain mx p r h yw e))).elim
  have cap := card_le_card sub
  rw [card_singleton] at cap
  have := deg y (mem_filter.mp p).1
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem surplusBound (deg : Z.fives) {x t} (mx : x ∈ Z.M)
    (n : t ∈ Z.marked x) {i : Fin 3} (ti : Z.tag t ≠ i)
    (S : Finset α) (sub : S ⊆ Z.marked x) (tags : ∀ y ∈ S, Z.tag y = i)
    (many : 3 ≤ #S) : False := by
  have four (y) (hy : y ∈ S) : 4 ≤ #(Z.blanks y) := by
    obtain ⟨z,hz,ne⟩ := exists_mem_notMem_of_card_lt_card
      (show #({y} : Finset α) < #S by rw [card_singleton]; omega)
    exact Z.cost4 deg mx (sub hy) (sub hz) n
      (fun e => ne (mem_singleton.mpr e.symm))
      (fun e => ti (e ▸ tags y hy)) (fun e => ti (e.symm.trans (tags z hz)))
  have lo := sum_le_sum four
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  have hi := Z.sum_pack S Z.blanks (fun _ _ => filter_subset _ _)
    (fun _ a _ b ne => Z.sibling mx (sub a) (sub b) ne)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem max3 (deg : Z.fives) {x} (mx : x ∈ Z.M) : #(Z.marked x) ≤ 3 := by
  by_contra! large
  have three (y) (my : y ∈ Z.marked x) : 3 ≤ #(Z.blanks y) := by
    have m := (mem_filter.mp my).1
    by_contra! small
    have d := deg _ m
    have n : 1 < #((Z.marked y).erase x) := by
      have hm : x ∈ Z.marked y := mem_filter.mpr ⟨mx,(mem_filter.mp my).2.symm⟩
      rw [card_erase_of_mem hm]
      omega
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp n
    obtain ⟨t,ht,tx,ti⟩ : ∃ t ∈ Z.marked y, t ≠ x ∧ Z.tag y ≠ Z.tag t := by
      obtain ⟨ax,ma⟩ := mem_erase.mp ha
      obtain ⟨bx,mb⟩ := mem_erase.mp hb
      by_cases u : Z.tag y = Z.tag a
      · refine ⟨b,mb,bx,fun v => ab ?_⟩
        exact Z.same _ m _ (mem_filter.mp ma).1 _ (mem_filter.mp mb).1
          (mem_filter.mp ma).2 (mem_filter.mp mb).2 u v
      exact ⟨a,ma,ax,u⟩
    apply Z.surplusBound deg mx my ti ((Z.marked x).erase y) (erase_subset _ _)
    · intro z hz
      exact (Z.chain mx my (mem_erase.mp hz).2 ht (mem_erase.mp hz).1.symm tx).symm
    rw [card_erase_of_mem my]; omega
  have lo := sum_le_sum three
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  have hi := Z.sum_pack (Z.marked x) Z.blanks (fun _ _ => filter_subset _ _)
    (fun _ a _ b ne => Z.sibling mx a b ne)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq α] in
private theorem few (deg : Z.fives) {x} (m : x ∈ Z.M) (h : ¬Z.Busy x) :
    4 ≤ #(Z.blanks x) := by
  have same (y) (a : y ∈ Z.marked x) : Z.tag x = Z.tag y :=
    by_contra fun d => h ⟨y,a,d⟩
  have cap : #(Z.marked x) ≤ 1 := by
    by_contra! n
    obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp n
    exact ne (Z.same x m _ (mem_filter.mp hy).1 _ (mem_filter.mp hz).1
      (mem_filter.mp hy).2 (mem_filter.mp hz).2 (same y hy) (same z hz))
  have := deg x m
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq α] in
private theorem privateBusy {x y} (mx : x ∈ Z.M) (my : y ∈ Z.M) (xy : x ≠ y)
    (eq : Z.tag x = Z.tag y) (busy : Z.Busy x) :
    Disjoint (Z.blanks x) (Z.blanks y) := by
  obtain ⟨u,m,d⟩ := busy
  obtain ⟨mu,xu⟩ := mem_filter.mp m
  exact Z.avoidShare mu (mem_filter.mpr ⟨mx,xu.symm⟩) my xy (fun h => d (eq.trans h.symm))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem surplus (deg : Z.fives) {i} {S : Finset α}
    (sub : S ⊆ Z.group i) (busy : ∀ y ∈ S, Z.Busy y)
    (heavy : 8 ≤ ∑ y ∈ S, #(Z.blanks y))
    (strict : 10 < (∑ y ∈ S, #(Z.blanks y)) + 2 * (4 - #S)) : False := by
  have split : (↑S : Set α).PairwiseDisjoint Z.blanks := by
    intro x hx y hy ne
    obtain ⟨a,h⟩ := mem_filter.mp (sub hx)
    obtain ⟨b,k⟩ := mem_filter.mp (sub hy)
    exact Z.privateBusy a b ne (h.trans k.symm) (busy x hx)
  have all (y) (hy : y ∈ Z.group i) : Z.Busy y := by
    obtain ⟨m,t⟩ := mem_filter.mp hy
    by_contra no
    have cost := Z.few deg m no
    have d : Disjoint (S.biUnion Z.blanks) (Z.blanks y) := by
      apply Finset.disjoint_left.mpr
      intro z hz hzy
      obtain ⟨x,hx,hzx⟩ := mem_biUnion.mp hz
      obtain ⟨mx,h⟩ := mem_filter.mp (sub hx)
      exact Finset.disjoint_left.mp (Z.privateBusy mx m (fun e => no (e ▸ busy _ hx)) (h.trans t.symm) (busy _ hx)) hzx hzy
    have bound : S.biUnion Z.blanks ∪ Z.blanks y ⊆ Z.B :=
      union_subset (biUnion_subset.mpr (fun _ _ => filter_subset _ _)) (filter_subset _ _)
    have c := (card_le_card bound).trans Z.small
    rw [card_union_of_disjoint d,card_biUnion split] at c
    omega
  have packed := Z.sum_pack (Z.group i) Z.blanks (fun _ _ => filter_subset _ _) (by
    intro x hx y hy ne
    obtain ⟨a,h⟩ := mem_filter.mp hx
    obtain ⟨b,k⟩ := mem_filter.mp hy
    exact Z.privateBusy a b ne (h.trans k.symm) (all x hx))
  have two (x) (hx : x ∈ Z.group i \ S) : 2 ≤ #(Z.blanks x) := by
    have m := (mem_filter.mp (mem_sdiff.mp hx).1).1
    have := deg _ m
    have := Z.max3 deg m
    omega
  have lo := sum_le_sum two
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  have q := sum_sdiff sub (f:=fun x => #(Z.blanks x))
  have h := card_sdiff_add_card_eq_card sub
  have big : 4 ≤ #(Z.group i) := Z.big i
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem cost3 (deg : Z.fives) {x y z}
    (mx : x ∈ Z.M) (p : y ∈ Z.marked x) (q : z ∈ Z.marked x)
    (yz : y ≠ z) (same : Z.tag y = Z.tag z) :
    3 ≤ #(Z.blanks y) := by
  obtain ⟨m,xy⟩ := mem_filter.mp p
  have cap : #((Z.marked y).erase x) ≤ 1 := by
    by_contra! n
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp n
    obtain ⟨ax,pa⟩ := mem_erase.mp ha
    obtain ⟨bx,pb⟩ := mem_erase.mp hb
    exact ab (Z.same y m _ (mem_filter.mp pa).1 _ (mem_filter.mp pb).1
      (mem_filter.mp pa).2 (mem_filter.mp pb).2
      (same.trans (Z.chain mx p q pa yz ax).symm)
      (same.trans (Z.chain mx p q pb yz bx).symm))
  rw [card_erase_of_mem (show x ∈ Z.marked y from mem_filter.mpr ⟨mx,xy.symm⟩)] at cap
  have := deg y m
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem repeatLabel (deg : Z.fives) {x y z w}
    (mx : x ∈ Z.M) (p : y ∈ Z.marked x) (q : z ∈ Z.marked x) (r : w ∈ Z.marked x)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) (same : Z.tag y = Z.tag z) : False := by
  have d : Z.tag x ≠ Z.tag y := fun e => yz (Z.same _ mx
    _ (mem_filter.mp p).1 _ (mem_filter.mp q).1 (mem_filter.mp p).2 (mem_filter.mp q).2
    e (e.trans same))
  have busy (t) (m : t ∈ Z.marked x) (h : Z.tag t = Z.tag y) : Z.Busy t :=
    ⟨x,mem_filter.mpr ⟨mx,(mem_filter.mp m).2.symm⟩,fun eq => d (eq.symm.trans h)⟩
  have my : y ∈ Z.group (Z.tag y) := mem_filter.mpr ⟨(mem_filter.mp p).1,rfl⟩
  have mz : z ∈ Z.group (Z.tag y) := mem_filter.mpr ⟨(mem_filter.mp q).1,same.symm⟩
  have by' := busy y p rfl
  have bz := busy z q same.symm
  by_cases e : Z.tag y = Z.tag w
  · have mw : w ∈ Z.group (Z.tag y) := mem_filter.mpr ⟨(mem_filter.mp r).1,e.symm⟩
    have bw := busy w r e.symm
    have a := Z.cost3 deg mx p q yz same
    have b := Z.cost3 deg mx q p yz.symm same.symm
    have c := Z.cost3 deg mx r p yw.symm e.symm
    apply Z.surplus deg (i:=Z.tag y) (S:={y,z,w})
    · exact insert_subset_iff.mpr ⟨my,insert_subset_iff.mpr ⟨mz,singleton_subset_iff.mpr mw⟩⟩
    · intro t ht
      simp at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    · simp [yz,yw,zw]; omega
    · simp [yz,yw,zw]; omega
  have a := Z.cost4 deg mx p q r yz yw (fun h => e (same.trans h))
  have b := Z.cost4 deg mx q p r yz.symm zw e
  apply Z.surplus deg (i:=Z.tag y) (S:={y,z})
  · exact insert_subset_iff.mpr ⟨my,singleton_subset_iff.mpr mz⟩
  · intro t ht
    simp at ht
    rcases ht with rfl|rfl <;> assumption
  · simp [yz]; omega
  · simp [yz]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem max2 (deg : Z.fives) {x} (mx : x ∈ Z.M) : #(Z.marked x) ≤ 2 := by
  by_contra! n
  obtain ⟨y,p,z,q,w,r,yz,yw,zw⟩ := two_lt_card.mp n
  have ij := Z.repeatLabel deg mx p q r yz yw zw
  have ik := Z.repeatLabel deg mx p r q yw yz zw.symm
  have jk := Z.repeatLabel deg mx q r p zw yz.symm yw.symm
  have a := Z.cost4 deg mx p q r yz yw jk
  have b := Z.cost4 deg mx q p r yz.symm zw ik
  have c := Z.cost4 deg mx r p q yw.symm zw.symm ij
  have sub : ({y,z,w} : Finset α) ⊆ Z.marked x :=
    insert_subset_iff.mpr ⟨p,insert_subset_iff.mpr ⟨q,singleton_subset_iff.mpr r⟩⟩
  have h := Z.sum_pack {y,z,w} Z.blanks (fun _ _ => filter_subset _ _)
    (fun _ h _ k e => Z.sibling mx (sub h) (sub k) e)
  simp [yz,yw,zw] at h
  omega

private noncomputable def stock (i : Fin 3) (x : α) : Finset α := by
  classical
  exact (Z.blanks x).filter fun z => ∀ y ∈ Z.group i, G.Adj y z → y = x

private noncomputable def exclusive (i : Fin 3) : Finset α := by
  classical
  exact Z.B.filter fun z => (∃ x ∈ Z.group i, G.Adj x z) ∧
    ∀ y ∈ Z.M, G.Adj y z → Z.tag y = i
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem small_stock (i : Fin 3) : ∃ x ∈ Z.group i, #(Z.stock i x) ≤ 2 := by
  classical
  by_contra! many
  have d (x) (_ : x ∈ Z.group i) (y) (m : y ∈ Z.group i) (ne : x ≠ y) :
      Disjoint (Z.stock i x) (Z.stock i y) := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    exact ne ((mem_filter.mp hz).2 y m (mem_filter.mp (mem_filter.mp h).1).2).symm
  have hi := Z.sum_pack (Z.group i) (Z.stock i)
    (fun _ _ => (filter_subset _ _).trans (filter_subset _ _)) d
  have lo := sum_le_sum (show ∀ x ∈ Z.group i, 3 ≤ #(Z.stock i x) from many)
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  have big : 4 ≤ #(Z.group i) := Z.big i
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fourExclusive (deg : Z.fives) (i : Fin 3) : 4 ≤ #(Z.exclusive i) := by
  classical
  obtain ⟨x,mx,cap⟩ := Z.small_stock i
  obtain ⟨m,t⟩ := mem_filter.mp mx
  have free : ¬Z.Busy x := by
    intro busy
    have sub : Z.blanks x ⊆ Z.stock i x := by
      intro z hz
      refine mem_filter.mpr ⟨hz,?_⟩
      intro y my yz
      by_contra ne
      obtain ⟨n,s⟩ := mem_filter.mp my
      have dis := Z.privateBusy m n (Ne.symm ne) (t.trans s.symm) busy
      exact Finset.disjoint_left.mp dis hz (mem_filter.mpr ⟨(mem_filter.mp hz).1,yz⟩)
    have := (card_le_card sub).trans cap
    have := Z.max2 deg m
    have := deg x m
    omega
  have cost := Z.few deg m free
  have rich : 1 < #(Z.blanks x \ Z.stock i x) := by
    have h := card_sdiff_add_card_eq_card (show Z.stock i x ⊆ Z.blanks x from filter_subset _ _)
    omega
  apply cost.trans
  apply card_le_card
  intro z hz
  obtain ⟨bz,xz⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨bz,⟨x,mx,xz⟩,?_⟩
  intro y my yz
  by_contra d
  obtain ⟨w,hw,nw⟩ := exists_mem_notMem_of_card_lt_card
    (show #({z} : Finset α) < #(Z.blanks x \ Z.stock i x) by rw [card_singleton]; exact rich)
  obtain ⟨ow,n⟩ := mem_sdiff.mp hw
  have wz : w ≠ z := fun e => nw (mem_singleton.mpr e)
  have claim : ¬(∀ a ∈ Z.group i, G.Adj a w → a = x) :=
    fun h => n (mem_filter.mpr ⟨ow,h⟩)
  push Not at claim
  obtain ⟨a,ma,aw,ax⟩ := claim
  obtain ⟨am,ai⟩ := mem_filter.mp ma
  obtain ⟨bw,xw⟩ := mem_filter.mp ow
  have h : Z.tag y = Z.tag a := by
    apply Z.four _ my _ am _ bz _ m _ bw _ yz xz.symm xw aw.symm
    have := Z.sep my bz
    have := Z.sep my bw
    have := Z.sep m bz
    have := Z.sep m bw
    have := Z.sep am bz
    have := Z.sep am bw
    simp
    grind
  exact d (h.trans ai)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem impossible (deg : Z.fives) : False := by
  classical
  have disj (i j : Fin 3) (ne : i ≠ j) : Disjoint (Z.exclusive i) (Z.exclusive j) := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨x,hx,xz⟩ := (mem_filter.mp hz).2.1
    have := (mem_filter.mp h).2.2 x (mem_filter.mp hx).1 xz
    exact ne ((mem_filter.mp hx).2.symm.trans this)
  have sub (i) : Z.exclusive i ⊆ Z.B := filter_subset _ _
  have big := card_le_card (union_subset (sub 0) (union_subset (sub 1) (sub 2)))
  have d : Disjoint (Z.exclusive 0) (Z.exclusive 1 ∪ Z.exclusive 2) :=
    Finset.disjoint_union_right.mpr ⟨disj _ _ (by decide),disj _ _ (by decide)⟩
  rw [card_union_of_disjoint d,card_union_of_disjoint (disj 1 2 (by decide))] at big
  have := Z.fourExclusive deg 0
  have := Z.fourExclusive deg 1
  have := Z.fourExclusive deg 2
  have := Z.small
  omega

end Zone

def Diamond (G : SimpleGraph α) : Prop :=
  ∃ x y z w, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ G.Adj x w ∧ G.Adj y w ∧ z ≠ w

namespace Zone
variable [Fintype α] [DecidableRel G.Adj]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem diamond_of_triangle (small : Fintype.card α ≤ 25) (deg : SixMin G)
    (seven : ¬ Ring G 7) (tri : Ring G 3) : Diamond G := by
  classical
  by_contra no
  have sparse {a b x y : α} (ab : G.Adj a b) (ax : G.Adj a x) (bx : G.Adj b x)
      (ay : G.Adj a y) (by' : G.Adj b y) : x = y :=
    by_contra fun ne => no ⟨a,b,x,y,ab,ax,bx,ay,by',ne⟩
  obtain ⟨f,fi,cyc⟩ := tri
  have adj (i j : Fin 3) (ne : i ≠ j) : G.Adj (f i) (f j) := by
    rcases (show ∀ i j : Fin 3, i ≠ j → next i = j ∨ next j = i by decide) i j ne with e|e
    · exact e ▸ cyc i
    exact e ▸ (cyc j).symm
  let X := univ \ univ.image f
  let M := X.filter (fun x => ∃ i, G.Adj (f i) x)
  let B := X \ M
  have off {x} (h : x ∈ X) (i) : x ≠ f i :=
    fun e => (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  have uniq {x} (h : x ∈ X) {i j} (a : G.Adj (f i) x) (b : G.Adj (f j) x) : i = j := by
    by_contra ne
    obtain ⟨k,ik,jk⟩ := (show ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k by decide) i j ne
    exact off h k (sparse (adj i j ne) a b (adj i k ik) (adj j k jk))
  have mark (x : α) (hx : x ∈ M) := (mem_filter.mp hx).2
  let tag := fun x => if h : x ∈ M then (mark x h).choose else (0 : Fin 3)
  have lab {x} (hx : x ∈ M) : G.Adj (f (tag x)) x := by
    unfold tag
    rw [dif_pos hx]
    exact (mark x hx).choose_spec
  have group (i) : 4 ≤ #(M.filter (fun x => tag x = i)) := by
    have sub : univ.filter (G.Adj (f i)) ⊆
        (M.filter (fun x => tag x = i)) ∪ (univ.erase i).image f := by
      intro x m
      have e := (mem_filter.mp m).2
      by_cases h : x ∈ univ.image f
      · obtain ⟨j,_,rfl⟩ := mem_image.mp h
        have ji : j ≠ i := fun eq => e.ne (eq ▸ rfl)
        exact mem_union_right _ (mem_image_of_mem _ (mem_erase.mpr ⟨ji,mem_univ _⟩))
      have o : x ∈ X := mem_sdiff.mpr ⟨mem_univ _,h⟩
      have p : x ∈ M := mem_filter.mpr ⟨o,i,e⟩
      exact mem_union_left _ (mem_filter.mpr ⟨p,uniq o (lab p) e⟩)
    have h := (deg _).trans ((card_le_card sub).trans (card_union_le _ _))
    rw [card_image_of_injective _ fi,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin] at h
    omega
  have mb : M ∪ B = X := union_sdiff_of_subset (filter_subset _ _)
  have sep : Disjoint M B := Finset.disjoint_left.mpr (fun _ h k => (mem_sdiff.mp k).2 h)
  have size : #B ≤ 10 := by
    let A := fun i => M.filter (fun x => tag x = i)
    have disj (i j : Fin 3) (ne : i ≠ j) : Disjoint (A i) (A j) :=
      Finset.disjoint_left.mpr (fun _ h k => ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2))
    have bound : A 0 ∪ (A 1 ∪ A 2) ⊆ M :=
      union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _))
    have d : Disjoint (A 0) (A 1 ∪ A 2) :=
      Finset.disjoint_union_right.mpr ⟨disj _ _ (by decide),disj _ _ (by decide)⟩
    have m := card_le_card bound
    rw [card_union_of_disjoint d,card_union_of_disjoint (disj 1 2 (by decide))] at m
    have xs : #X ≤ 22 := by
      unfold X
      rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ fi,card_univ,
        card_univ,Fintype.card_fin]
      omega
    rw [← mb,card_union_of_disjoint sep] at xs
    have : 4 ≤ #(A 0) := group 0
    have : 4 ≤ #(A 1) := group 1
    have : 4 ≤ #(A 2) := group 2
    omega
  have same (x) (mx : x ∈ M) (y) (my : y ∈ M) (z) (mz : z ∈ M)
      (xy : G.Adj x y) (xz : G.Adj x z) (e : tag x = tag y) (k : tag x = tag z) :
      y = z := sparse (lab mx) (e.symm ▸ lab my) xy (k.symm ▸ lab mz) xz
  have three (x) (mx : x ∈ M) (y) (my : y ∈ M)
      (a) (ma : a ∈ M ∨ a ∈ B) (b) (nb : b ∈ M ∨ b ∈ B)
      (nd : [x,a,b,y].Nodup) (xa : G.Adj x a) (ab : G.Adj a b) (by' : G.Adj b y) :
      tag x = tag y := by
    by_contra ne
    obtain ⟨k,ik,jk⟩ := (show ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k
      by decide) (tag x) (tag y) ne
    have xo := off (mem_filter.mp mx).1
    have yo := off (mem_filter.mp my).1
    have ao := off (mb ▸ mem_union.mpr ma)
    have bo := off (mb ▸ mem_union.mpr nb)
    apply Erdos556.SevenAlt.noSeven seven _ xa ab by' (lab my).symm (adj _ _ jk)
      (adj _ _ ik.symm) (lab mx)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff fi] at nd ⊢
    grind
  have four (x) (mx : x ∈ M) (y) (my : y ∈ M)
      (a) (ma : a ∈ B) (b) (nb : b ∈ M) (z) (nz : z ∈ B)
      (nd : [x,a,b,z,y].Nodup) (xa : G.Adj x a) (ab : G.Adj a b)
      (bz : G.Adj b z) (zy : G.Adj z y) : tag x = tag y := by
    by_contra ne
    have xo := off (mem_filter.mp mx).1
    have yo := off (mem_filter.mp my).1
    have ao := off (mem_sdiff.mp ma).1
    have bo := off (mem_filter.mp nb).1
    have zo := off (mem_sdiff.mp nz).1
    apply Erdos556.SevenAlt.noSeven seven _ xa ab bz zy (lab my).symm (adj _ _ (Ne.symm ne)) (lab mx)
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,
      Function.Injective.eq_iff fi] at nd ⊢
    grind
  let Z : Zone G := ⟨M,B,tag,sep,size,group,same,three,four⟩
  apply Z.impossible
  intro x hx
  change x ∈ M at hx
  change 5 ≤ #(M.filter (G.Adj x)) + #(B.filter (G.Adj x))
  have sub : univ.filter (G.Adj x) ⊆ X.filter (G.Adj x) ∪ {f (tag x)} := by
    intro y hy
    have e := (mem_filter.mp hy).2
    by_cases h : y ∈ univ.image f
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have it := uniq (mem_filter.mp hx).1 e.symm (lab hx)
      exact mem_union_right _ (mem_singleton.mpr (congrArg f it))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,e⟩)
  have cap := (deg _).trans ((card_le_card sub).trans (card_union_le _ _))
  rw [← mb,filter_union,card_union_of_disjoint (sep.mono (filter_subset _ _) (filter_subset _ _)),
    card_singleton] at cap
  omega

end Zone
end Erdos556.SevenAlt
end

-- SevenPair
section
namespace Erdos556.SevenAlt
open Finset SimpleGraph

variable {α : Type} {G : SimpleGraph α}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem forbid (seven : ¬Ring G 7) {a b c d e g h : α}
    (nd : [a,b,c,d,e,g,h].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (eg : G.Adj e g) (gh : G.Adj g h) (ha : G.Adj h a) : False := by
  apply seven
  let f : Fin 7 → α := [a,b,c,d,e,g,h].get
  refine ⟨f,List.nodup_iff_injective_get.mp nd,?_⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,de,eg,gh,ha,fun i => Fin.elim0 i⟩

variable [Fintype α] [DecidableRel G.Adj]

structure PairFrame (G : SimpleGraph α) [DecidableRel G.Adj] where
  a : α
  b : α
  c : α
  d : α
  ab : G.Adj a b
  ac : G.Adj a c
  ad : G.Adj a d
  bc : G.Adj b c
  bd : G.Adj b d
  cd : c ≠ d
  open_edge : ¬G.Adj c d
  small : Fintype.card α ≤ 25
  deg : SixMin G
  seven : ¬Ring G 7
  cap : ∀ u v, G.Adj u v → #(univ.filter fun z => G.Adj u z ∧ G.Adj v z) ≤ 2

namespace PairFrame
variable (P : PairFrame G)

private def swap : PairFrame G :=
  ⟨P.b,P.a,P.c,P.d,P.ab.symm,P.bc,P.bd,P.ac,P.ad,P.cd,P.open_edge,P.small,P.deg,P.seven,P.cap⟩

private def flip : PairFrame G :=
  ⟨P.a,P.b,P.d,P.c,P.ab,P.ad,P.ac,P.bd,P.bc,P.cd.symm,fun h => P.open_edge h.symm,
    P.small,P.deg,P.seven,P.cap⟩

private def Outside (x : α) := x ≠ P.a ∧ x ≠ P.b ∧ x ≠ P.c ∧ x ≠ P.d
variable [DecidableEq α]
private instance : DecidablePred P.Outside := fun x => by unfold Outside; infer_instance
private def H := univ.filter P.Outside
private def N (x : α) := P.H.filter (G.Adj x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem outside {x : α} : x ∈ P.H ↔ P.Outside x := by simp [H]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
private theorem mem {x y : α} : y ∈ P.N x ↔ y ∈ P.H ∧ G.Adj x y := mem_filter
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableEq α] in
private theorem original : [P.a,P.b,P.c,P.d].Nodup := by
  simp [P.ab.ne,P.ac.ne,P.ad.ne,P.bc.ne,P.bd.ne,P.cd]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem swapH : P.swap.H = P.H := by ext x; rw [P.swap.outside,P.outside]; unfold Outside; simp only [swap]; tauto
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
private theorem flipH : P.flip.H = P.H := by ext x; rw [P.flip.outside,P.outside]; unfold Outside; simp only [flip]; tauto
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
private theorem swapN (x) : P.swap.N x = P.N x := by simp only [N,P.swapH]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
private theorem flipN (x) : P.flip.N x = P.N x := by simp only [N,P.flipH]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem reach2 {x y z} (mx : x ∈ P.H) (my : y ∈ P.H) (mz : z ∈ P.H)
    (ax : G.Adj P.a x) (cy : G.Adj P.c y) (xy : x ≠ y)
    (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  apply forbid P.seven _ ax xz yz.symm cy.symm P.bc.symm P.bd P.ad.symm
  have := P.original
  have := xz.ne
  have := yz.ne
  simp only [P.outside,Outside,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at *
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem tips2 {x y z} (mx : x ∈ P.H) (my : y ∈ P.H) (mz : z ∈ P.H)
    (cx : G.Adj P.c x) (dy : G.Adj P.d y) (xy : x ≠ y)
    (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  apply forbid P.seven _ cx xz yz.symm dy.symm P.bd.symm P.ab.symm P.ac
  have := P.original
  have := xz.ne
  have := yz.ne
  simp only [P.outside,Outside,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at *
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem reach3 {x y z w} (mx : x ∈ P.H) (my : y ∈ P.H)
    (mz : z ∈ P.H) (mw : w ∈ P.H)
    (ax : G.Adj P.a x) (cy : G.Adj P.c y) (nd : [x,z,w,y].Nodup)
    (xz : G.Adj x z) (zw : G.Adj z w) (yw : G.Adj y w) : False := by
  apply forbid P.seven _ ax xz zw yw.symm cy.symm P.bc.symm P.ab.symm
  have := P.original
  simp only [P.outside,Outside,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at *
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem centers3 {x y z w} (mx : x ∈ P.H) (my : y ∈ P.H)
    (mz : z ∈ P.H) (mw : w ∈ P.H)
    (ax : G.Adj P.a x) (by' : G.Adj P.b y) (nd : [x,z,w,y].Nodup)
    (xz : G.Adj x z) (zw : G.Adj z w) (yw : G.Adj y w) : False := by
  apply forbid P.seven _ ax xz zw yw.symm by'.symm P.bc P.ac.symm
  have := P.original
  simp only [P.outside,Outside,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at *
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem centers4 {x y z w t} (mx : x ∈ P.H) (my : y ∈ P.H)
    (mz : z ∈ P.H) (mw : w ∈ P.H) (mt : t ∈ P.H)
    (ax : G.Adj P.a x) (by' : G.Adj P.b y) (nd : [x,z,t,w,y].Nodup)
    (xz : G.Adj x z) (zt : G.Adj z t) (wt : G.Adj w t) (yw : G.Adj y w) : False := by
  apply forbid P.seven _ ax xz zt wt.symm yw.symm by'.symm P.ab.symm
  have := P.original
  simp only [P.outside,Outside,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at *
  grind

private def Axis (x : α) := G.Adj P.a x ∨ G.Adj P.b x
private def Tip (x : α) := G.Adj P.c x ∨ G.Adj P.d x
private def Free (x : α) := ¬P.Axis x ∧ ¬P.Tip x
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem cross2 {x y z} (mx : x ∈ P.H) (my : y ∈ P.H) (mz : z ∈ P.H)
    (ax : P.Axis x) (cy : P.Tip y) (xy : x ≠ y)
    (xz : G.Adj x z) (yz : G.Adj y z) : False := by
  rcases ax with a|a <;> rcases cy with b|b
  · exact P.reach2 mx my mz a b xy xz yz
  · exact P.flip.reach2 (P.flipH.symm ▸ mx) (P.flipH.symm ▸ my) (P.flipH.symm ▸ mz) a b xy xz yz
  · exact P.swap.reach2 (P.swapH.symm ▸ mx) (P.swapH.symm ▸ my) (P.swapH.symm ▸ mz) a b xy xz yz
  have h : P.swap.flip.H = P.H := P.swap.flipH.trans P.swapH
  exact P.swap.flip.reach2 (h.symm ▸ mx) (h.symm ▸ my) (h.symm ▸ mz) a b xy xz yz
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem cross3 {x y z w} (mx : x ∈ P.H) (my : y ∈ P.H)
    (mz : z ∈ P.H) (mw : w ∈ P.H)
    (ax : P.Axis x) (cy : P.Tip y) (nd : [x,z,w,y].Nodup)
    (xz : G.Adj x z) (zw : G.Adj z w) (yw : G.Adj y w) : False := by
  rcases ax with a|a <;> rcases cy with b|b
  · exact P.reach3 mx my mz mw a b nd xz zw yw
  · exact P.flip.reach3 (P.flipH.symm ▸ mx) (P.flipH.symm ▸ my) (P.flipH.symm ▸ mz)
      (P.flipH.symm ▸ mw) a b nd xz zw yw
  · exact P.swap.reach3 (P.swapH.symm ▸ mx) (P.swapH.symm ▸ my) (P.swapH.symm ▸ mz)
      (P.swapH.symm ▸ mw) a b nd xz zw yw
  have h : P.swap.flip.H = P.H := P.swap.flipH.trans P.swapH
  exact P.swap.flip.reach3 (h.symm ▸ mx) (h.symm ▸ my) (h.symm ▸ mz)
    (h.symm ▸ mw) a b nd xz zw yw
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem size : #P.H ≤ 21 := by
  have eq : P.H = univ \ [P.a,P.b,P.c,P.d].toFinset := by
    ext
    simp [P.outside,Outside]
  rw [eq,card_sdiff_of_subset (subset_univ _),List.toFinset_card_of_nodup P.original,card_univ]
  have := P.small
  simp
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem bound (x : α) (L : List α) (cover :
    ∀ y, G.Adj x y → y ∉ P.H → y ∈ L) : 6 ≤ #(P.N x) + L.length := by
  have sub : univ.filter (G.Adj x) ⊆ P.N x ∪ L.toFinset := by
    intro y hy
    have xy := (mem_filter.mp hy).2
    by_cases h : y ∈ P.H
    · exact mem_union_left _ (P.mem.mpr ⟨h,xy⟩)
    exact mem_union_right _ (List.mem_toFinset.mpr (cover y xy h))
  exact (P.deg x).trans ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (List.toFinset_card_le L) _)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem threeA : 3 ≤ #(P.N P.a) := by
  have h := P.bound P.a [P.b,P.c,P.d] (by
    intro y e n
    have := e.ne
    simp [P.outside,Outside] at n ⊢
    grind)
  simp only [List.length_cons,List.length_nil] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fourC : 4 ≤ #(P.N P.c) := by
  have h := P.bound P.c [P.a,P.b] (by
    intro y e n
    have := e.ne
    have : y ≠ P.d := fun r => P.open_edge (r ▸ e)
    simp [P.outside,Outside] at n ⊢
    grind)
  simp only [List.length_cons,List.length_nil] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem apart {x} (m : x ∈ P.H) (ax : G.Adj P.a x) (bx : G.Adj P.b x) : False := by
  have two := P.cap _ _ P.ab
  obtain ⟨_,_,xc,xd⟩ := P.outside.mp m
  exact not_lt.mpr two (two_lt_card.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,ax,bx⟩,
    P.c,mem_filter.mpr ⟨mem_univ _,P.ac,P.bc⟩,P.d,mem_filter.mpr ⟨mem_univ _,P.ad,P.bd⟩,
    xc,xd,P.cd⟩)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem centralSize : 6 ≤ #(P.N P.a ∪ P.N P.b) := by
  have sep : Disjoint (P.N P.a) (P.N P.b) := Finset.disjoint_left.mpr
    (fun _ h k => P.apart (P.mem.mp h).1 (P.mem.mp h).2 (P.mem.mp k).2)
  have hb := P.swap.threeA
  rw [P.swapN] at hb
  rw [card_union_of_disjoint sep]
  exact Nat.add_le_add P.threeA hb
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem threeN {x} (m : x ∈ P.H) : 3 ≤ #(P.N x) := by
  have h : ∃ u, ∀ y, G.Adj x y → y ∉ P.H → y ∈ [u,P.c,P.d] := by
    by_cases a : G.Adj P.a x
    · refine ⟨P.a,?_⟩
      intro y e n
      have f : y ≠ P.b := fun eq => P.apart m a (eq ▸ e.symm)
      simp [P.outside,Outside] at n ⊢
      grind
    refine ⟨P.b,?_⟩
    intro y e n
    have f : y ≠ P.a := fun eq => a (eq ▸ e.symm)
    simp [P.outside,Outside] at n ⊢
    grind
  obtain ⟨u,h⟩ := h
  have := P.bound x _ h
  simp only [List.length_cons,List.length_nil] at this
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fiveA {x} (m : x ∈ P.H) (a : G.Adj P.a x) (free : ¬P.Tip x) :
    5 ≤ #(P.N x) := by
  have h := P.bound x [P.a] (by
    intro y e n
    have f : y ≠ P.b := fun eq => P.apart m a (eq ▸ e.symm)
    have g : y ≠ P.c := fun eq => free (.inl (eq ▸ e.symm))
    have j : y ≠ P.d := fun eq => free (.inr (eq ▸ e.symm))
    simp [P.outside,Outside] at n ⊢
    grind)
  simp only [List.length_cons,List.length_nil] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fiveTip {x} (a : ¬P.Axis x) (d : ¬G.Adj P.d x) : 5 ≤ #(P.N x) := by
  have h := P.bound x [P.c] (by
    intro y e n
    have f : y ≠ P.a := fun eq => a (.inl (eq ▸ e.symm))
    have g : y ≠ P.b := fun eq => a (.inr (eq ▸ e.symm))
    have j : y ≠ P.d := fun eq => d (eq ▸ e.symm)
    simp [P.outside,Outside] at n ⊢
    grind)
  simp only [List.length_cons,List.length_nil] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fourTip {x} (a : ¬P.Axis x) : 4 ≤ #(P.N x) := by
  have h := P.bound x [P.c,P.d] (by
    intro y e n
    have f : y ≠ P.a := fun eq => a (.inl (eq ▸ e.symm))
    have g : y ≠ P.b := fun eq => a (.inr (eq ▸ e.symm))
    simp [P.outside,Outside] at n ⊢
    grind)
  simp only [List.length_cons,List.length_nil] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem capacity {S : Finset α}
    (F : α → Finset α) (inc : ∀ x ∈ S, F x ⊆ P.H)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (F x) (F y))
    (R : Finset α) (sub : R ⊆ P.H) (far : ∀ x ∈ S, Disjoint (F x) R) :
    (∑ x ∈ S, #(F x)) + #R ≤ 21 := by
  have pw : (↑S : Set α).PairwiseDisjoint F := fun _ a _ b e => sep _ a _ b e
  have disj : Disjoint (S.biUnion F) R := by
    apply Finset.disjoint_left.mpr
    intro z m n
    obtain ⟨x,hx,a⟩ := mem_biUnion.mp m
    exact Finset.disjoint_left.mp (far x hx) a n
  have h := (card_le_card (union_subset (biUnion_subset.mpr inc) sub)).trans P.size
  rw [card_union_of_disjoint disj,card_biUnion pw] at h
  exact h

private instance : DecidablePred P.Axis := fun x => by unfold Axis; infer_instance
private instance : DecidablePred P.Tip := fun x => by unfold Tip; infer_instance

private def pure (u : α) := (P.N u).filter fun x => ¬P.Axis x
private def halo := P.H.filter fun z =>
  ∃ y ∈ P.H, ¬P.Axis y ∧ P.Tip y ∧ G.Adj y z
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem flipPure (u) : P.flip.pure u = P.pure u := by
  unfold pure
  rw [P.flipN]
  rfl
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem flipHalo : P.flip.halo = P.halo := by
  ext x
  simp only [halo,mem_filter,P.flipH]
  simp only [Tip,Axis,flip]
  simp only [or_comm (a:=G.Adj P.d _)]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem pure_mem {x u} :
    x ∈ P.pure u ↔ (x ∈ P.H ∧ G.Adj u x) ∧ ¬P.Axis x := by simp [pure,P.mem]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem mixed : #(P.N P.a ∩ P.N P.c) ≤ 1 := by
  by_contra! big
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp big
  simp only [mem_inter,P.mem,P.outside,Outside] at hx hy
  exact not_lt.mpr (P.cap _ _ P.ac) (two_lt_card.mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx.1.2,hx.2.2⟩,
    y,mem_filter.mpr ⟨mem_univ _,hy.1.2,hy.2.2⟩,
    P.b,mem_filter.mpr ⟨mem_univ _,P.ab,P.bc.symm⟩,xy,hx.1.1.2.1,hy.1.1.2.1⟩)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem pure_cost : 4 ≤ #(P.pure P.c) + #(P.N P.a ∩ P.N P.c) +
    #(P.N P.b ∩ P.N P.c) := by
  have sub : P.N P.c ⊆ P.pure P.c ∪ (P.N P.a ∩ P.N P.c) ∪ (P.N P.b ∩ P.N P.c) := by
    intro x hx
    by_cases h : P.Axis x
    · rcases h with a|b
      · exact mem_union_left _ (mem_union_right _
          (mem_inter.mpr ⟨P.mem.mpr ⟨(P.mem.mp hx).1,a⟩,hx⟩))
      exact mem_union_right _ (mem_inter.mpr ⟨P.mem.mpr ⟨(P.mem.mp hx).1,b⟩,hx⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
  exact P.fourC.trans ((card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem mixed' : #(P.N P.b ∩ P.N P.c) ≤ 1 := by
  have h := P.swap.mixed
  rw [P.swapN,P.swapN] at h
  exact h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem twoPure : 2 ≤ #(P.pure P.c) := by
  have := P.mixed
  have := P.mixed'
  have := P.pure_cost
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem haloInc {x} (h : x ∈ P.H) (n : ¬P.Axis x) (t : P.Tip x) :
    P.N x ⊆ P.halo := by
  intro z m
  obtain ⟨o,xz⟩ := P.mem.mp m
  exact mem_filter.mpr ⟨o,x,h,n,t,xz⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem haloDisj {x y} (cx : x ∈ P.pure P.c) (dy : y ∈ P.pure P.d)
    (ne : x ≠ y) : Disjoint (P.N x) (P.N y) := by
  obtain ⟨⟨mx,a⟩,_⟩ := P.pure_mem.mp cx
  obtain ⟨⟨my,b⟩,_⟩ := P.pure_mem.mp dy
  apply Finset.disjoint_left.mpr
  intro z hz h
  exact P.tips2 mx my (P.mem.mp hz).1 a b ne (P.mem.mp hz).2 (P.mem.mp h).2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem threeD (sub : P.pure P.c ⊆ P.pure P.d) : 3 ≤ #(P.pure P.d) := by
  by_contra! small
  have cs := (card_le_card sub).trans small.le
  have a : 0 < #(P.N P.a ∩ P.N P.c) := by
    have := P.mixed'
    have := P.pure_cost
    have := card_le_card sub
    omega
  have b : 0 < #(P.N P.b ∩ P.N P.d) := by
    have m := P.flip.mixed
    have p := P.flip.pure_cost
    simp only [P.flipN,P.flipPure,show P.flip.a = P.a from rfl,
      show P.flip.b = P.b from rfl,show P.flip.c = P.d from rfl] at m p
    omega
  obtain ⟨x,hx⟩ := card_pos.mp a
  obtain ⟨y,hy⟩ := card_pos.mp b
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #(P.pure P.c) by have := P.twoPure;omega)
  obtain ⟨⟨mz,cz⟩,nz⟩ := P.pure_mem.mp hz
  have dz := (P.pure_mem.mp (sub hz)).1.2
  simp only [mem_inter,P.mem] at hx hy
  have mx := hx.1.1
  have my := hy.1.1
  have xy : x ≠ y := fun e => P.apart mx hx.1.2 (e.symm ▸ hy.1.2)
  have xz : x ≠ z := fun e => nz (.inl (e ▸ hx.1.2))
  have yz : y ≠ z := fun e => nz (.inr (e ▸ hy.1.2))
  apply forbid P.seven _ hx.1.2 hx.2.2.symm cz dz.symm hy.2.2 hy.1.2.symm P.ab.symm
  have := P.original
  simp only [P.outside,Outside] at mx my mz
  simp
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem overlap (sub : P.pure P.c ⊆ P.pure P.d) : 10 ≤ #P.halo := by
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp P.twoPure
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    ((show #({x,y} : Finset α) ≤ 2 from card_le_two).trans_lt (P.threeD sub))
  simp at nz
  have d := P.haloDisj hy hz (Ne.symm nz.2)
  have d' : Disjoint (P.N x) (P.N y ∪ P.N z) :=
    Finset.disjoint_union_right.mpr ⟨P.haloDisj hx (sub hy) xy,P.haloDisj hx hz (Ne.symm nz.1)⟩
  obtain ⟨⟨a,b⟩,ax⟩ := P.pure_mem.mp hx
  obtain ⟨⟨c,d1⟩,ay⟩ := P.pure_mem.mp hy
  obtain ⟨⟨e,f⟩,az⟩ := P.pure_mem.mp hz
  have size := card_le_card (union_subset (P.haloInc a ax (.inl b))
    (union_subset (P.haloInc c ay (.inl d1)) (P.haloInc e az (.inr f))))
  rw [card_union_of_disjoint d',card_union_of_disjoint d] at size
  have := P.fourTip ax
  have := P.fourTip ay
  have := P.fourTip az
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem tenHalo : 10 ≤ #P.halo := by
  by_cases cd : P.pure P.c ⊆ P.pure P.d
  · exact P.overlap cd
  by_cases dc : P.pure P.d ⊆ P.pure P.c
  · rw [← P.flipHalo]
    apply P.flip.overlap
    rw [P.flipPure,P.flipPure]
    exact dc
  obtain ⟨x,hx,nx⟩ := not_subset.mp cd
  obtain ⟨y,hy,ny⟩ := not_subset.mp dc
  have ne : x ≠ y := fun e => nx (e.symm ▸ hy)
  have d := P.haloDisj hx hy ne
  obtain ⟨⟨mx,cx⟩,ax⟩ := P.pure_mem.mp hx
  obtain ⟨⟨my,dy⟩,ay⟩ := P.pure_mem.mp hy
  have size := card_le_card (union_subset (P.haloInc mx ax (.inl cx))
    (P.haloInc my ay (.inr dy)))
  rw [card_union_of_disjoint d] at size
  have l := P.fiveTip ax (fun e => nx (P.pure_mem.mpr ⟨⟨mx,e⟩,ax⟩))
  have u := P.flip.fiveTip (x:=y) ay (fun e => ny (P.pure_mem.mpr ⟨⟨my,e⟩,ay⟩))
  rw [P.flipN] at u
  omega

private def side (x : α) := (P.N x).filter (G.Adj P.b)

private def child (x y : α) := (P.N y).erase x
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem childCost {x y} (h : 5 ≤ #(P.N y)) : 4 ≤ #(P.child x y) := by
  unfold child
  by_cases m : x ∈ P.N y
  · rw [card_erase_of_mem m]; omega
  rw [erase_eq_of_notMem m]; omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem childSub (x y) : P.child x y ⊆ P.H :=
  (erase_subset _ _).trans (filter_subset _ _)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [Fintype α] [DecidableRel G.Adj] [DecidableEq α] in
private theorem another {S : Finset α} (size : 3 ≤ #S) (y : α) :
    ∃ z ∈ S, z ≠ y := by
  obtain ⟨z,hz,nz⟩ := exists_mem_notMem_of_card_lt_card
    (show #({y} : Finset α) < #S by rw [card_singleton]; omega)
  exact ⟨z,hz,fun e => nz (mem_singleton.mpr e)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem allTips {x y} (mx : x ∈ P.H)
    (tight : ∀ z ∈ P.N x, P.Axis z ∨ P.Tip z) (my : y ∈ P.N x) (cy : G.Adj P.c y)
    (z) (mz : z ∈ P.N x) : ¬P.Axis z ∧ G.Adj P.c z ∧ ¬G.Adj P.d z := by
  have other (w) (mw : w ∈ P.N x) (ne : w ≠ y) :
      ¬P.Axis w ∧ G.Adj P.c w ∧ ¬G.Adj P.d w := by
    obtain ⟨oh,xy⟩ := P.mem.mp my
    obtain ⟨wh,xw⟩ := P.mem.mp mw
    have h : ¬P.Axis w := fun a => P.cross2 wh oh mx a (.inl cy) ne xw.symm xy.symm
    have d : ¬G.Adj P.d w := fun b => P.tips2 oh wh mx cy b ne.symm xy.symm xw.symm
    exact ⟨h,((tight w mw).resolve_left h).resolve_right d,d⟩
  by_cases ne : z = y
  · subst z
    obtain ⟨w,mw,n⟩ := another (P.threeN mx) y
    have cw := (other w mw n).2.1
    obtain ⟨wh,xw⟩ := P.mem.mp mw
    obtain ⟨yh,xy⟩ := P.mem.mp my
    refine ⟨fun a => P.cross2 yh wh mx a (.inl cw) n.symm xy.symm xw.symm,cy,?_⟩
    exact fun d => P.tips2 wh yh mx cw d n xw.symm xy.symm
  exact other z mz ne
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem tipCost {x} (mx : x ∈ P.H) (ax : G.Adj P.a x)
    (tip : ∀ y ∈ P.N x, ¬P.Axis y ∧ G.Adj P.c y ∧ ¬G.Adj P.d y) : False := by
  have clean : ¬G.Adj P.c x := by
    intro cx
    have sub : P.N x ⊆ univ.filter fun z => G.Adj P.c z ∧ G.Adj x z := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _,(tip z hz).2.1,(P.mem.mp hz).2⟩
    have h := (P.threeN mx).trans ((card_le_card sub).trans (P.cap _ _ cx))
    omega
  have size : 4 ≤ #(P.N x) := by
    have h := P.bound x [P.a,P.d] (by
      intro y e n
      have f : y ≠ P.b := fun eq => P.apart mx ax (eq ▸ e.symm)
      have g : y ≠ P.c := fun eq => clean (eq ▸ e.symm)
      simp [P.outside,Outside] at n ⊢
      grind)
    simp only [List.length_cons,List.length_nil] at h
    omega
  have sideCost (y) (my : y ∈ P.N x) : 4 ≤ #(P.child x y) :=
    P.childCost (P.fiveTip (tip y my).1 (tip y my).2.2)
  have disj (y) (my : y ∈ P.N x) (z) (mz : z ∈ P.N x) (e : y ≠ z) :
      Disjoint (P.child x y) (P.child x z) := by
    apply Finset.disjoint_left.mpr
    intro w mw nw
    obtain ⟨wx,mw⟩ := mem_erase.mp mw
    obtain ⟨wh,yw⟩ := P.mem.mp mw
    have zw := (P.mem.mp (mem_erase.mp nw).2).2
    obtain ⟨yh,xy⟩ := P.mem.mp my
    obtain ⟨zh,xz⟩ := P.mem.mp mz
    apply P.reach3 mx zh yh wh ax (tip z mz).2.1 _ xy yw zw
    have := xy.ne
    have := xz.ne
    have := yw.ne
    have := zw.ne
    simp
    grind
  have far (y) (my : y ∈ P.N x) : Disjoint (P.child x y) (P.N P.a ∪ P.N P.b) := by
    apply Finset.disjoint_left.mpr
    intro w mw nw
    obtain ⟨wx,mw⟩ := mem_erase.mp mw
    obtain ⟨wh,yw⟩ := P.mem.mp mw
    have a : P.Axis w := (mem_union.mp nw).imp
      (fun h => (P.mem.mp h).2) (fun h => (P.mem.mp h).2)
    obtain ⟨z,mz,zy⟩ := another (P.threeN mx) y
    obtain ⟨yh,xy⟩ := P.mem.mp my
    obtain ⟨zh,xz⟩ := P.mem.mp mz
    have wz : w ≠ z := fun eq => (tip z mz).1 (eq ▸ a)
    apply P.cross3 wh zh yh mx a (.inl (tip z mz).2.1) _ yw.symm xy.symm xz.symm
    have := yw.ne
    have := xy.ne
    have := xz.ne
    simp
    grind
  have hi := P.capacity (P.child x) (fun y _ => P.childSub x y) disj (P.N P.a ∪ P.N P.b)
    (union_subset (filter_subset _ _) (filter_subset _ _)) far
  have lo := sum_le_sum sideCost
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  have := P.centralSize
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem sideAll {x} (m : x ∈ P.N P.a)
    (tight : ∀ z ∈ P.N x, P.Axis z ∨ P.Tip z) :
    ∀ z ∈ P.N x, P.Axis z ∧ ¬P.Tip z := by
  obtain ⟨mx,ax⟩ := P.mem.mp m
  intro y my
  have nt : ¬P.Tip y := by
    rintro (cy|dy)
    · exact P.tipCost mx ax (P.allTips mx tight my cy)
    have mx' : x ∈ P.flip.H := P.flipH.symm ▸ mx
    have ty : y ∈ P.flip.N x := by rw [P.flipN]; exact my
    have t (z) (mz : z ∈ P.flip.N x) : P.flip.Axis z ∨ P.flip.Tip z := by
      rw [P.flipN] at mz
      rcases tight z mz with a|b
      · exact .inl a
      exact .inr (Or.symm b)
    exact P.flip.tipCost mx' ax (P.flip.allTips mx' t ty dy)
  exact ⟨(tight _ my).resolve_right nt,nt⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem side_mem {x y} : y ∈ P.side x ↔ (y ∈ P.H ∧ G.Adj x y) ∧ G.Adj P.b y := by
  simp [side,P.mem]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem side_big {x} (m : x ∈ P.N P.a) (axis : ∀ y ∈ P.N x, P.Axis y) :
    3 ≤ #(P.side x) := by
  obtain ⟨mx,ax⟩ := P.mem.mp m
  let C := univ.filter (fun z => G.Adj P.a z ∧ G.Adj x z)
  have sub : univ.filter (G.Adj x) ⊆ insert P.a (C ∪ P.side x) := by
    intro y my
    have e := (mem_filter.mp my).2
    by_cases eq : y = P.a
    · exact mem_insert.mpr (.inl eq)
    by_cases a : G.Adj P.a y
    · exact mem_insert.mpr (.inr (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a,e⟩)))
    have o : y ∈ P.H := P.outside.mpr ⟨eq,fun h => P.apart mx ax (h ▸ e.symm),
      fun h => a (h.symm ▸ P.ac),fun h => a (h.symm ▸ P.ad)⟩
    exact mem_insert.mpr (.inr (mem_union_right _ (P.side_mem.mpr
      ⟨⟨o,e⟩,(axis _ (P.mem.mpr ⟨o,e⟩)).resolve_left a⟩)))
  have hi := (P.deg x).trans ((card_le_card sub).trans (card_insert_le _ _))
  have lo := card_union_le C (P.side x)
  have co : #C ≤ 2 := P.cap _ _ ax
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem side_apart {x y} (m : y ∈ P.side x) : y ∉ P.N P.a := by
  obtain ⟨⟨my,_⟩,by'⟩ := P.side_mem.mp m
  exact fun h => P.apart my (P.mem.mp h).2 by'
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem sideDisjoint {x} : Disjoint (P.N P.a) (P.side x) :=
  Finset.disjoint_left.mpr fun _ h m => P.side_apart m h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem childSeparate {x y z} (mx : x ∈ P.N P.a) (my : y ∈ P.side x)
    (mz : z ∈ P.side x) (yz : y ≠ z) : Disjoint (P.child x y) (P.child x z) := by
  apply Finset.disjoint_left.mpr
  intro w mw nw
  obtain ⟨wx,mw⟩ := mem_erase.mp mw
  obtain ⟨wh,yw⟩ := P.mem.mp mw
  have zw := (P.mem.mp (mem_erase.mp nw).2).2
  obtain ⟨xh,ax⟩ := P.mem.mp mx
  obtain ⟨⟨yh,xy⟩,_⟩ := P.side_mem.mp my
  obtain ⟨⟨zh,xz⟩,bz⟩ := P.side_mem.mp mz
  apply P.centers3 xh zh yh wh ax bz _ xy yw zw
  have := xy.ne
  have := xz.ne
  have := yw.ne
  have := zw.ne
  simp
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem childNoA {x y w} (mx : x ∈ P.N P.a)
    (size : 3 ≤ #(P.side x)) (my : y ∈ P.side x) (mw : w ∈ P.child x y) :
    w ∉ P.N P.a := by
  intro aw
  obtain ⟨z,mz,zy⟩ := another size y
  obtain ⟨wx,mw⟩ := mem_erase.mp mw
  obtain ⟨wh,yw⟩ := P.mem.mp mw
  have wz : w ≠ z := fun e => P.side_apart mz (e ▸ aw)
  obtain ⟨⟨yh,xy⟩,_⟩ := P.side_mem.mp my
  obtain ⟨⟨zh,xz⟩,bz⟩ := P.side_mem.mp mz
  apply P.centers3 wh zh yh (P.mem.mp mx).1 (P.mem.mp aw).2 bz _ yw.symm xy.symm xz.symm
  have := xy.ne
  have := xz.ne
  have := yw.ne
  simp
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem sideSep {x u} (mx : x ∈ P.N P.a)
    (size : 3 ≤ #(P.side x)) (mu : u ∈ P.N P.a) (xu : x ≠ u) :
    Disjoint (P.side x) (P.side u) := by
  apply Finset.disjoint_left.mpr
  intro y my ny
  obtain ⟨⟨uh,uy⟩,_⟩ := P.side_mem.mp ny
  exact P.childNoA mx size my (mem_erase.mpr ⟨xu.symm,P.mem.mpr ⟨(P.mem.mp mu).1,uy.symm⟩⟩) mu
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem childNoSide {x y u} (mx : x ∈ P.N P.a)
    (size : 3 ≤ #(P.side x)) (my : y ∈ P.side x)
    (mu : u ∈ P.N P.a) (xu : x ≠ u) : Disjoint (P.child x y) (P.side u) := by
  apply Finset.disjoint_left.mpr
  intro w mw nw
  obtain ⟨z,mz,zy⟩ := another size y
  obtain ⟨wx,mw⟩ := mem_erase.mp mw
  have yw := (P.mem.mp mw).2
  have wz : w ≠ z := fun e => Finset.disjoint_left.mp (P.sideSep mx size mu xu)
    (e.symm ▸ mz) nw
  have uy : u ≠ y := fun e => P.side_apart my (e ▸ mu)
  have uz : u ≠ z := fun e => P.side_apart mz (e ▸ mu)
  obtain ⟨⟨yh,xy⟩,_⟩ := P.side_mem.mp my
  obtain ⟨⟨zh,xz⟩,bz⟩ := P.side_mem.mp mz
  obtain ⟨⟨wh,uw⟩,_⟩ := P.side_mem.mp nw
  apply P.centers4 (P.mem.mp mu).1 zh wh (P.mem.mp mx).1 yh (P.mem.mp mu).2
    bz _ uw yw.symm xy xz.symm
  have := xy.ne
  have := xz.ne
  have := yw.ne
  have := uw.ne
  simp
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem pureDisj :
    Disjoint (P.pure P.c) (P.N P.a) ∧ ∀ x, Disjoint (P.pure P.c) (P.side x) := by
  refine ⟨Finset.disjoint_left.mpr ?_,fun x => Finset.disjoint_left.mpr ?_⟩
  · intro y m n
    exact (P.pure_mem.mp m).2 (.inl (P.mem.mp n).2)
  intro y m n
  exact (P.pure_mem.mp m).2 (.inr (P.side_mem.mp n).2)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem childNoPure {x y} (mx : x ∈ P.N P.a)
    (my : y ∈ P.side x) : Disjoint (P.child x y) (P.pure P.c) := by
  apply Finset.disjoint_left.mpr
  intro w hw mw
  obtain ⟨wx,hw⟩ := mem_erase.mp hw
  obtain ⟨⟨wh,cw⟩,_⟩ := P.pure_mem.mp mw
  obtain ⟨xh,ax⟩ := P.mem.mp mx
  obtain ⟨⟨yh,xy⟩,_⟩ := P.side_mem.mp my
  exact P.reach2 xh wh yh ax cw wx.symm xy (P.mem.mp hw).2.symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem active :
    ∃ x ∈ P.N P.a, ∃ z ∈ P.N x, P.Free z := by
  by_contra no
  have strict (x) (mx : x ∈ P.N P.a) (z) (mz : z ∈ P.N x) :
      P.Axis z ∧ ¬P.Tip z := by
    apply P.sideAll mx _ z mz
    intro y my
    by_cases a : P.Axis y
    · exact .inl a
    exact .inr (by_contra fun nt => no ⟨x,mx,y,my,a,nt⟩)
  have size (x) (mx : x ∈ P.N P.a) : 3 ≤ #(P.side x) :=
    P.side_big mx (fun z mz => (strict x mx z mz).1)
  obtain ⟨x,mx,u,mu,v,mv,xu,xv,uv⟩ := two_lt_card.mp P.threeA
  let R := P.pure P.c ∪ (P.N P.a ∪ (P.side u ∪ P.side v))
  have sub : R ⊆ P.H := by
    have s (x) : P.side x ⊆ P.H := (filter_subset _ _).trans (filter_subset _ _)
    exact union_subset ((filter_subset _ _).trans (filter_subset _ _))
      (union_subset (filter_subset _ _) (union_subset (s u) (s v)))
  have rl : 11 ≤ #R := by
    have a : Disjoint (P.pure P.c) (P.N P.a ∪ (P.side u ∪ P.side v)) :=
      Finset.disjoint_union_right.mpr ⟨P.pureDisj.1,
        Finset.disjoint_union_right.mpr ⟨P.pureDisj.2 _,P.pureDisj.2 _⟩⟩
    have b : Disjoint (P.N P.a) (P.side u ∪ P.side v) :=
      Finset.disjoint_union_right.mpr ⟨P.sideDisjoint,P.sideDisjoint⟩
    unfold R
    rw [card_union_of_disjoint a,card_union_of_disjoint b,
      card_union_of_disjoint (P.sideSep mu (size u mu) mv uv)]
    exact Nat.add_le_add P.twoPure
      (Nat.add_le_add P.threeA (Nat.add_le_add (size u mu) (size v mv)))
  have sx := size x mx
  have far (y) (my : y ∈ P.side x) : Disjoint (P.child x y) R :=
    Finset.disjoint_union_right.mpr ⟨P.childNoPure mx my,Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_left.mpr (fun _ h => P.childNoA mx sx my h),
        Finset.disjoint_union_right.mpr ⟨P.childNoSide mx sx my mu xu,P.childNoSide mx sx my mv xv⟩⟩⟩
  have cost (y) (my : y ∈ P.side x) : 4 ≤ #(P.child x y) := by
    obtain ⟨⟨yh,xy⟩,by'⟩ := P.side_mem.mp my
    have h := P.swap.fiveA (P.swapH.symm ▸ yh) by' (strict x mx y (P.mem.mpr ⟨yh,xy⟩)).2
    rw [P.swapN] at h
    exact P.childCost h
  have hi := P.capacity (P.child x) (fun y _ => P.childSub x y)
    (fun _ my _ mz ne => P.childSeparate mx my mz ne) R sub far
  have lo := sum_le_sum cost
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  omega

private def sector (x z : α) := insert z (P.child x z)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem sectorCost {x z} (mx : x ∈ P.H) (m : z ∈ P.N x) (f : P.Free z) :
    P.sector x z ⊆ P.H ∧ 6 ≤ #(P.sector x z) := by
  obtain ⟨mz,xz⟩ := P.mem.mp m
  have h := P.bound z [] (by
    intro y e n
    have a : y ≠ P.a := fun eq => f.1 (.inl (eq ▸ e.symm))
    have b : y ≠ P.b := fun eq => f.1 (.inr (eq ▸ e.symm))
    have c : y ≠ P.c := fun eq => f.2 (.inl (eq ▸ e.symm))
    have d : y ≠ P.d := fun eq => f.2 (.inr (eq ▸ e.symm))
    exact (n (P.outside.mpr ⟨a,b,c,d⟩)).elim)
  have n : z ∉ P.child x z := fun hz => (P.mem.mp (mem_erase.mp hz).2).2.ne rfl
  refine ⟨insert_subset_iff.mpr ⟨mz,P.childSub x z⟩,?_⟩
  unfold sector
  rw [card_insert_of_notMem n,child,card_erase_of_mem (P.mem.mpr ⟨mx,xz.symm⟩)]
  simp only [List.length_nil] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem sectorSep {x y z w} (mx : x ∈ P.N P.a) (my : y ∈ P.N P.b)
    (mz : z ∈ P.N x) (mw : w ∈ P.N y) (fz : P.Free z) (fw : P.Free w) (zw : z ≠ w) :
    Disjoint (P.sector x z) (P.sector y w) := by
  obtain ⟨xh,ax⟩ := P.mem.mp mx
  obtain ⟨yh,by'⟩ := P.mem.mp my
  obtain ⟨zh,xz⟩ := P.mem.mp mz
  obtain ⟨wh,yw⟩ := P.mem.mp mw
  have xy : x ≠ y := fun e => P.apart xh ax (e.symm ▸ by')
  have xw : x ≠ w := fun e => fw.1 (.inl (e ▸ ax))
  have yz : y ≠ z := fun e => fz.1 (.inr (e ▸ by'))
  have bad (e : G.Adj z w) := P.centers3 xh yh zh wh ax by'
    (by have := xz.ne;have := yw.ne; simp; grind) xz e yw
  apply Finset.disjoint_left.mpr
  intro t mt nt
  rcases mem_insert.mp mt with rfl|m
  · rcases mem_insert.mp nt with e|n
    · exact zw e
    exact bad (P.mem.mp (mem_erase.mp n).2).2.symm
  obtain ⟨tx,h⟩ := mem_erase.mp m
  obtain ⟨th,zt⟩ := P.mem.mp h
  rcases mem_insert.mp nt with rfl|n
  · exact bad zt
  obtain ⟨ty,k⟩ := mem_erase.mp n
  have wt := (P.mem.mp k).2
  apply P.centers4 xh yh zh wh th ax by' _ xz zt wt yw
  have := zt.ne
  have := wt.ne
  have := xz.ne
  have := yw.ne
  simp
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem clearHalo {x z} (mx : x ∈ P.H) (a : P.Axis x) (mz : z ∈ P.N x)
    (fz : P.Free z) : Disjoint (P.sector x z) P.halo := by
  apply Finset.disjoint_left.mpr
  intro t mt ht
  obtain ⟨th,y,my,n,cy,yt⟩ := mem_filter.mp ht
  obtain ⟨zh,xz⟩ := P.mem.mp mz
  have xy : x ≠ y := fun e => n (e ▸ a)
  rcases mem_insert.mp mt with rfl|m
  · exact P.cross2 mx my zh a cy xy xz yt
  obtain ⟨tx,h⟩ := mem_erase.mp m
  have zt := (P.mem.mp h).2
  have yz : y ≠ z := fun e => fz.2 (e ▸ cy)
  apply P.cross3 mx my zh th a cy _ xz zt yt
  have := xz.ne
  have := zt.ne
  have := yt.ne
  simp
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem coincide {x y z w} (mx : x ∈ P.N P.a) (my : y ∈ P.N P.b)
    (mz : z ∈ P.N x) (mw : w ∈ P.N y) (fz : P.Free z) (fw : P.Free w) : z = w := by
  by_contra ne
  have ds := P.sectorSep mx my mz mw fz fw ne
  obtain ⟨sx,cx⟩ := P.sectorCost (P.mem.mp mx).1 mz fz
  obtain ⟨sy,cy⟩ := P.sectorCost (P.mem.mp my).1 mw fw
  have tx := P.clearHalo (P.mem.mp mx).1 (.inl (P.mem.mp mx).2) mz fz
  have ty := P.clearHalo (P.mem.mp my).1 (.inr (P.mem.mp my).2) mw fw
  have d := Finset.disjoint_union_left.mpr ⟨tx,ty⟩
  have hh : P.halo ⊆ P.H := filter_subset _ _
  have g := (card_le_card (union_subset (union_subset sx sy) hh)).trans P.size
  rw [card_union_of_disjoint d,card_union_of_disjoint ds] at g
  have := P.tenHalo
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem shared {x y z} (mx : x ∈ P.N P.a) (my : y ∈ P.N P.b)
    (mz : z ∈ P.N x) (nz : z ∈ P.N y) (fz : P.Free z) :
    4 ≤ #(P.side x) := by
  obtain ⟨xh,ax⟩ := P.mem.mp mx
  obtain ⟨yh,by'⟩ := P.mem.mp my
  obtain ⟨zh,xz⟩ := P.mem.mp mz
  have yz := (P.mem.mp nz).2
  have xy : x ≠ y := fun e => P.apart xh ax (e.symm ▸ by')
  have nt : ¬P.Tip x := fun t => P.cross2 yh xh zh (.inr by') t xy.symm yz xz
  have big := P.fiveA xh ax nt
  have sub : (P.N x).erase z ⊆ P.side x := by
    intro t ht
    obtain ⟨tz,k⟩ := mem_erase.mp ht
    obtain ⟨th,xt⟩ := P.mem.mp k
    apply P.side_mem.mpr
    refine ⟨⟨th,xt⟩,?_⟩
    by_cases ty : t = y
    · exact ty.symm ▸ by'
    have nd : [t,x,z,y].Nodup := by
      have := xt.ne
      have := xz.ne
      have := yz.ne
      simp; grind
    have n : ¬G.Adj P.a t :=
      fun e => P.centers3 th yh xh zh e by' nd xt.symm xz yz
    have nc : ¬P.Tip t := by
      intro c
      apply P.cross3 yh th zh xh (.inr by') c _ yz xz.symm xt.symm
      simp at nd ⊢
      grind
    by_contra b
    have free : P.Free t := ⟨fun e => e.elim n b,nc⟩
    exact tz (P.coincide (P.mem.mpr ⟨xh,ax⟩) (P.mem.mpr ⟨yh,by'⟩) k nz free fz)
  have h := card_le_card sub
  rw [card_erase_of_mem mz] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

include P in
private theorem solve : False := by
  obtain ⟨x,mx,z,mz,fz⟩ := P.active
  obtain ⟨y,my,w,mw,fw⟩ := P.swap.active
  rw [P.swapN] at my mw
  have wfree : P.Free w := ⟨fun h => fw.1 (Or.symm h),fw.2⟩
  have zw := P.coincide mx my mz mw fz wfree
  subst w
  have large := P.shared mx my mz mw fz
  have r := P.swap.shared (x:=y) (y:=x) (z:=z) (by rw [P.swapN]; exact my)
    (by rw [P.swapN]; exact mx) (by rw [P.swapN]; exact mw) (by rw [P.swapN]; exact mz) fw
  have subset : P.swap.side y ⊆ P.N P.a := by
    intro a ha
    obtain ⟨⟨ah,_⟩,aa⟩ := P.swap.side_mem.mp ha
    exact P.mem.mpr ⟨P.swapH ▸ ah,aa⟩
  have count := r.trans (card_le_card subset)
  have sx : 3 ≤ #(P.side x) := by omega
  have cost (t) (mt : t ∈ P.side x) : 4 ≤ #(P.child x t) := by
    obtain ⟨u,mu,ut⟩ := another sx t
    obtain ⟨⟨th,xt⟩,bt⟩ := P.side_mem.mp mt
    obtain ⟨⟨uh,xu⟩,bu⟩ := P.side_mem.mp mu
    have h : ¬P.Tip t := fun a => P.cross2 uh th (P.mem.mp mx).1 (.inr bu) a ut xu.symm xt.symm
    have k := P.swap.fiveA (P.swapH.symm ▸ th) bt h
    rw [P.swapN] at k
    exact P.childCost k
  let R := P.pure P.c ∪ P.N P.a
  have sub : R ⊆ P.H :=
    union_subset ((filter_subset _ _).trans (filter_subset _ _)) (filter_subset _ _)
  have size : 6 ≤ #R := by
    unfold R
    rw [card_union_of_disjoint P.pureDisj.1]
    exact Nat.add_le_add P.twoPure count
  have far (t) (mt : t ∈ P.side x) : Disjoint (P.child x t) R :=
    Finset.disjoint_union_right.mpr ⟨P.childNoPure mx mt,
      Finset.disjoint_left.mpr (fun _ a => P.childNoA mx sx mt a)⟩
  have hi := P.capacity (P.child x) (fun t _ => P.childSub x t)
    (fun _ a _ b ne => P.childSeparate mx a b ne) R sub far
  have lo := sum_le_sum cost
  rw [sum_const,Nat.nsmul_eq_mul] at lo
  omega

end PairFrame
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_two_book (small : Fintype.card α ≤ 25) (deg : SixMin G)
    (seven : ¬ Ring G 7) (no : ¬Nonempty (Quad G))
    (cap : ∀ u v, G.Adj u v → #(univ.filter fun z => G.Adj u z ∧ G.Adj v z) ≤ 2) :
    ¬ Diamond G := by
  classical
  rintro ⟨a,b,c,d,ab,ac,bc,ad,bd,cd⟩
  have open_edge : ¬G.Adj c d := by
    intro edge
    let f : Fin 4 → α := [a,b,c,d].get
    apply no
    refine ⟨⟨f,?_⟩⟩
    intro i j ne
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (ne rfl).elim
      | exact ab
      | exact ac
      | exact ad
      | exact bc
      | exact bd
      | exact edge
      | exact ab.symm
      | exact ac.symm
      | exact ad.symm
      | exact bc.symm
      | exact bd.symm
      | exact edge.symm
  let P : PairFrame G := ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,open_edge,small,deg,seven,cap⟩
  exact P.solve

end Erdos556.SevenAlt
end

-- SevenBook
section
namespace Erdos556.SevenAlt
open Finset SimpleGraph
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

structure Book (G : SimpleGraph α) where
  a : α
  b : α
  tip : Finset α
  n : #tip = 3
  ab : G.Adj a b
  la : ∀ i ∈ tip, G.Adj a i
  lb : ∀ i ∈ tip, G.Adj b i
  no : ¬ Nonempty (Quad G)
  seven : ¬ Ring G 7

namespace Book
variable (P : Book G) {i j x y z : α}
def hub := ({P.a,P.b} : Finset α)
def H := univ \ (P.tip ∪ P.hub)
def tips (x : α) := P.tip.filter (G.Adj x)
def hubs (x : α) := P.hub.filter (G.Adj x)
def nbr (x : α) := P.H.filter (G.Adj x)
def closed (x : α) := insert x (P.nbr x)
def paid (x : α) := if 2 ≤ #(P.tips x) then P.closed x else P.nbr x
def mixed (x : α) : Prop := 1 ≤ #(P.tips x) ∧ 2 ≤ #(P.tips x) + #(P.hubs x)
def pure (i x : α) : Prop := x ∈ P.H ∧ G.Adj x i ∧ #(P.tips x) + #(P.hubs x) ≤ 1
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
private theorem cycle {a b c d e f g : α}
    (no : ¬Ring G 7) (nd : [a,b,c,d,e,f,g].Nodup)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ef : G.Adj e f) (fg : G.Adj f g) (ga : G.Adj g a) : False := by
  apply no
  let p : Fin 7 → α := [a,b,c,d,e,f,g].get
  refine ⟨p,List.nodup_iff_injective_get.mp nd,?_⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨ab,bc,cd,de,ef,fg,ga,fun i => Fin.elim0 i⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
theorem anti (hi : i ∈ P.tip) (aj : G.Adj P.a j) (bj : G.Adj P.b j) : ¬ G.Adj i j := by
  intro ij
  apply P.no
  refine ⟨⟨[P.a,P.b,i,j].get,?_⟩⟩
  intro s t ne
  fin_cases s <;> fin_cases t <;> first
    | exact (ne rfl).elim
    | exact P.ab
    | exact P.ab.symm
    | exact P.la _ hi
    | exact P.lb _ hi
    | exact (P.la _ hi).symm
    | exact (P.lb _ hi).symm
    | exact aj
    | exact bj
    | exact aj.symm
    | exact bj.symm
    | exact ij
    | exact ij.symm
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [Fintype α] [DecidableRel G.Adj] in
theorem sep : Disjoint P.tip P.hub := by
  apply Finset.disjoint_left.mpr
  intro i hi hm
  have := (P.la _ hi).ne
  have := (P.lb _ hi).ne
  simp [hub] at hm;grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
theorem budget (small : Fintype.card α ≤ 25) : #P.H ≤ 20 := by
  unfold H
  rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint P.sep,P.n,card_univ,
    show #P.hub = 2 by simp [hub,P.ab.ne]]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
theorem apart (hx : x ∈ P.H) : x ∉ P.tip ∧ x ≠ P.a ∧ x ≠ P.b := by
  simp [H,hub] at hx;exact ⟨hx.2.2,hx.1,hx.2.1⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem deg (d : SixMin G) (x : α) : 6 ≤ #(P.nbr x) + (#(P.tips x) + #(P.hubs x)) := by
  have sub : univ.filter (G.Adj x) ⊆ P.nbr x ∪ (P.tips x ∪ P.hubs x) := by
    intro y hy
    obtain ⟨_,xy⟩ := mem_filter.mp hy
    simp [nbr,tips,hubs,H,xy];tauto
  exact (d x).trans ((card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (card_union_le ..) _)))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem tip_degree (d : SixMin G) (hi : i ∈ P.tip) : 4 ≤ #(P.nbr i) := by
  have n : P.tips i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨tj,ij⟩ := mem_filter.mp hj
    exact P.anti hi (P.la _ tj) (P.lb _ tj) ij
  have h := P.deg d i
  have l : #(P.hubs i) ≤ 2 := (card_filter_le _ _).trans (by simp [hub,P.ab.ne])
  rw [n,card_empty] at h
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [Fintype α] in
theorem one_hub (hit : 1 ≤ #(P.tips x)) : #(P.hubs x) ≤ 1 := by
  obtain ⟨i,hi⟩ := card_pos.mp hit
  obtain ⟨it,xi⟩ := mem_filter.mp hi
  have h := mt (fun hh : G.Adj x P.a ∧ G.Adj x P.b =>
    P.anti it hh.1.symm hh.2.symm xi.symm) (id : ¬False)
  apply card_le_one.mpr
  intro u hu v hv
  simp [hubs,hub] at hu hv
  grind
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [Fintype α] [DecidableEq α] in
theorem tips_le (x : α) : #(P.tips x) ≤ 3 := (card_filter_le ..).trans P.n.le
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem paid_size (x : α) :
    #(P.paid x) = #(P.nbr x) + if 2 ≤ #(P.tips x) then 1 else 0 := by
  unfold paid
  split
  · rw [closed,card_insert_of_notMem (by simp [nbr])]
  · simp

end Book
end Erdos556.SevenAlt
namespace Erdos556.SevenAlt.Book
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
variable (P : Book G) {i j x y z : α}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit [DecidableRel G.Adj] in
theorem diff_edge (hx : x ∈ P.H) (hy : y ∈ P.H)
    (hi : i ∈ P.tip) (hj : j ∈ P.tip) (ij : i ≠ j)
    (xi : G.Adj x i) (yj : G.Adj y j) : ¬G.Adj x y := by
  intro xy
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,j} : Finset α) < #P.tip by simp [ij,P.n])
  simp at out
  have := P.apart hx
  have := P.apart hy
  have := P.ab.ne
  have := (P.la _ hi).ne
  have := (P.lb _ hi).ne
  have := (P.la _ hj).ne
  have := (P.lb _ hj).ne
  have := (P.la _ hv).ne
  have := (P.lb _ hv).ne
  have := xy.ne
  apply cycle P.seven _ xi (P.la _ hi).symm (P.la _ hv) (P.lb _ hv).symm
    (P.lb _ hj) yj.symm xy.symm
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem diff_open (hx : x ∈ P.H) (hy : y ∈ P.H) (xy : x ≠ y)
    (hi : i ∈ P.tip) (hj : j ∈ P.tip ∪ P.hub) (ij : i ≠ j)
    (xi : G.Adj x i) (yj : G.Adj y j) : Disjoint (P.nbr x) (P.nbr y) := by
  apply disjoint_left.mpr
  intro z hz h
  obtain ⟨hz,xz⟩ := mem_filter.mp hz
  have yz := (mem_filter.mp h).2
  have := P.apart hx
  have := P.apart hy
  have := P.apart hz
  have := P.ab.ne
  have := (P.la _ hi).ne
  have := (P.lb _ hi).ne
  have := xz.ne
  have := yz.ne
  rcases mem_union.mp hj with tj|cj
  · have := (P.la _ tj).ne
    have := (P.lb _ tj).ne
    apply cycle P.seven _ xi (P.la _ hi).symm P.ab (P.lb _ tj) yj.symm yz xz.symm
    simp;grind (splits := 60)
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i} : Finset α) < #P.tip by simp [P.n])
  simp at out
  have := (P.la _ hv).ne
  have := (P.lb _ hv).ne
  simp [hub] at cj
  rcases cj with rfl|rfl
  · apply cycle P.seven _ xi (P.lb _ hi).symm (P.lb _ hv) (P.la _ hv).symm yj.symm yz xz.symm
    simp;grind (splits := 60)
  · apply cycle P.seven _ xi (P.la _ hi).symm (P.la _ hv) (P.lb _ hv).symm yj.symm yz xz.symm
    simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem diff_closed (hx : x ∈ P.H) (hy : y ∈ P.H) (xy : x ≠ y)
    (hi : i ∈ P.tip) (hj : j ∈ P.tip) (ij : i ≠ j)
    (xi : G.Adj x i) (yj : G.Adj y j) : Disjoint (P.closed x) (P.closed y) := by
  have e := P.diff_edge hx hy hi hj ij xi yj
  have h := P.diff_open hx hy xy hi (mem_union_left _ hj) ij xi yj
  apply disjoint_left.mpr
  intro z hz zy
  rcases mem_insert.mp hz with rfl|nz <;> rcases mem_insert.mp zy with rfl|ny
  · exact xy rfl
  · exact e (mem_filter.mp ny).2.symm
  · exact e (mem_filter.mp nz).2
  · exact disjoint_left.mp h nz ny
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem triple (hx : x ∈ P.H) (hy : y ∈ P.H) (tx : #(P.tips x) = 3)
    (ty : #(P.tips y) = 3) : x = y := by
  by_contra xy
  have ex := eq_of_subset_of_card_le (show P.tips x ⊆ P.tip from filter_subset ..)
    (by rw [P.n,tx])
  have ey := eq_of_subset_of_card_le (show P.tips y ⊆ P.tip from filter_subset ..)
    (by rw [P.n,ty])
  obtain ⟨a,ha,b,hb,d,hd,ab,ad,bd⟩ := two_lt_card.mp (show 2 < #P.tip by rw [P.n];decide)
  have ax := (mem_filter.mp (show a ∈ P.tips x by rw [ex];exact ha)).2
  have bx := (mem_filter.mp (show b ∈ P.tips x by rw [ex];exact hb)).2
  have by' := (mem_filter.mp (show b ∈ P.tips y by rw [ey];exact hb)).2
  have dy := (mem_filter.mp (show d ∈ P.tips y by rw [ey];exact hd)).2
  have := P.apart hx
  have := P.apart hy
  have := P.ab.ne
  have := (P.la _ ha).ne
  have := (P.lb _ ha).ne
  have := (P.la _ hb).ne
  have := (P.lb _ hb).ne
  have := (P.la _ hd).ne
  have := (P.lb _ hd).ne
  apply cycle P.seven _ (P.la _ ha) ax.symm bx by'.symm dy (P.lb _ hd).symm P.ab.symm
  simp;grind (splits := 60)

end Erdos556.SevenAlt.Book
namespace Erdos556.SevenAlt.Book
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
variable (P : Book G) {i j x y z : α} {S : Finset α}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ball_sub (hx : x ∈ P.H) : P.closed x ⊆ P.H :=
  insert_subset hx (filter_subset ..)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem paid_sub (x : α) : P.paid x ⊆ P.closed x := by
  unfold paid
  split
  · exact Subset.refl _
  · exact subset_insert ..
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem packed_sub (sub : S ⊆ P.H) : S.biUnion P.paid ⊆ P.H := by
  intro z hz
  obtain ⟨x,hx,m⟩ := mem_biUnion.mp hz
  exact P.ball_sub (sub hx) (P.paid_sub x m)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem large_tip (hx : x ∈ P.H) (hy : y ∈ P.H) (xy : x ≠ y)
    (sx : 2 ≤ #(P.tips x)) (sy : 1 ≤ #(P.tips y)) :
    Disjoint (P.closed x) (P.closed y) := by
  obtain ⟨j,hj⟩ := card_pos.mp sy
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({j} : Finset α) < #(P.tips x) by rw [card_singleton];exact sx)
  obtain ⟨it,xi⟩ := mem_filter.mp hi
  obtain ⟨jt,yj⟩ := mem_filter.mp hj
  exact P.diff_closed hx hy xy it jt (by simpa using out) xi yj
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem mixed_disj (hx : x ∈ P.H) (hy : y ∈ P.H) (xy : x ≠ y)
    (mx : P.mixed x) (my : P.mixed y) : Disjoint (P.paid x) (P.paid y) := by
  by_cases a : 2 ≤ #(P.tips x)
  · exact (P.large_tip hx hy xy a my.1).mono (P.paid_sub _) (P.paid_sub _)
  by_cases b : 2 ≤ #(P.tips y)
  · exact (P.large_tip hy hx xy.symm b mx.1).symm.mono (P.paid_sub _) (P.paid_sub _)
  obtain ⟨i,hi⟩ := card_pos.mp mx.1
  have h := my.2
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #(P.hubs y) by omega)
  obtain ⟨it,xi⟩ := mem_filter.mp hi
  obtain ⟨jh,yj⟩ := mem_filter.mp hj
  unfold paid
  rw [if_neg a,if_neg b]
  exact P.diff_open hx hy xy it (mem_union_right _ jh)
    (fun e => disjoint_left.mp P.sep it (e.symm ▸ jh)) xi yj
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem mix_bound (d : SixMin G) (sub : S ⊆ P.H) (all : ∀ x ∈ S, P.mixed x) :
    4 * #S ≤ #(S.biUnion P.paid) + 1 ∧ (∑ x ∈ S, #(P.tips x)) ≤ 2 * #S + 1 := by
  have cap : #(S.filter (fun x => #(P.tips x) = 3)) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact P.triple (sub (mem_filter.mp hx).1) (sub (mem_filter.mp hy).1)
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have l (x : α) (hx : x ∈ S) : 4 ≤ #(P.paid x) + if #(P.tips x) = 3 then 1 else 0 := by
    rw [P.paid_size]
    have := P.deg d x
    have := P.one_hub (all x hx).1
    have := P.tips_le x
    split_ifs <;> omega
  have r (x : α) (_ : x ∈ S) : #(P.tips x) ≤ 2 + if #(P.tips x) = 3 then 1 else 0 := by
    have := P.tips_le x
    split <;> omega
  have a := sum_le_sum l
  have b := sum_le_sum r
  rw [sum_add_distrib,← card_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at a b
  rw [card_biUnion]
  · omega
  · intro x hx y hy xy
    exact P.mixed_disj (sub hx) (sub hy) xy (all _ hx) (all _ hy)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem exists_pure (d : SixMin G) (small : Fintype.card α ≤ 25) :
    ∃ i ∈ P.tip, ∃ x, P.pure i x := by
  by_contra! no
  let S := P.H.filter fun x => 1 ≤ #(P.tips x)
  have sub : S ⊆ P.H := filter_subset ..
  have mix (x : α) (hx : x ∈ S) : P.mixed x := by
    obtain ⟨hx,m⟩ := mem_filter.mp hx
    obtain ⟨i,hi⟩ := card_pos.mp m
    obtain ⟨it,xi⟩ := mem_filter.mp hi
    exact ⟨m,lt_of_not_ge (fun cap => no _ it _ ⟨hx,xi,cap⟩)⟩
  obtain ⟨a,b⟩ := P.mix_bound d sub mix
  have cap := (card_le_card (P.packed_sub sub)).trans (P.budget small)
  have each (i : α) (hi : i ∈ P.tip) : 4 ≤ #(S.filter (G.Adj i)) := by
    apply (P.tip_degree d hi).trans
    apply card_le_card
    intro x hx
    obtain ⟨hx,ix⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hx,card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,ix.symm⟩⟩⟩,ix⟩
  have eq : (∑ i ∈ P.tip, #(S.filter (G.Adj i))) = ∑ x ∈ S, #(P.tips x) := by
    simp only [tips,card_filter]
    rw [sum_comm]
    exact sum_congr rfl (fun x _ => sum_congr rfl fun i _ => by simp only [G.adj_comm i x])
  have h := sum_le_sum each
  rw [sum_const,Nat.nsmul_eq_mul,P.n,eq] at h
  omega

end Erdos556.SevenAlt.Book
namespace Erdos556.SevenAlt.Book
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
variable (P : Book G) {i j x y z : α}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pure_size (d : SixMin G) (p : P.pure i x) : 6 ≤ #(P.closed x) := by
  have := P.deg d x
  have := p.2.2
  unfold closed
  rw [card_insert_of_notMem (by simp [nbr])]
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem pure_diff (hi : i ∈ P.tip) (hj : j ∈ P.tip) (ij : i ≠ j)
    (p : P.pure i x) (yj : G.Adj y j) : x ≠ y := by
  rintro rfl
  have n : 1 < #(P.tips x) := one_lt_card.mpr
    ⟨i,mem_filter.mpr ⟨hi,p.2.1⟩,j,mem_filter.mpr ⟨hj,yj⟩,ij⟩
  have := p.2.2
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem all_pure (d : SixMin G) (small : Fintype.card α ≤ 25) (hi : i ∈ P.tip) :
    ∃ x, P.pure i x := by
  by_contra no
  obtain ⟨j,hj,y,py⟩ := P.exists_pure d small
  have ji : j ≠ i := fun e => no ⟨y,e ▸ py⟩
  let S := P.nbr i
  have sub : S ⊆ P.H := filter_subset ..
  have num : 4 ≤ #S := P.tip_degree d hi
  have mix (x : α) (hx : x ∈ S) : P.mixed x := by
    obtain ⟨hx,ix⟩ := mem_filter.mp hx
    exact ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,ix.symm⟩⟩,
      lt_of_not_ge (fun cap => no ⟨x,hx,ix.symm,cap⟩)⟩
  have sep : Disjoint (P.closed y) (S.biUnion P.paid) := by
    apply disjoint_left.mpr
    intro z zy zs
    obtain ⟨x,hx,zx⟩ := mem_biUnion.mp zs
    have xi := (mem_filter.mp hx).2.symm
    have ne := P.pure_diff hj hi ji py xi
    exact disjoint_left.mp (P.diff_closed py.1 (sub hx) ne hj hi ji py.2.1 xi)
      zy (P.paid_sub _ zx)
  have h := (card_le_card (union_subset (P.ball_sub py.1) (P.packed_sub sub))).trans
    (P.budget small)
  rw [card_union_of_disjoint sep] at h
  have := (P.mix_bound d sub mix).1
  have := P.pure_size d py
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

include P in
theorem impossible (d : SixMin G) (small : Fintype.card α ≤ 25) : False := by
  have : Nonempty α := ⟨P.a⟩
  choose! f hf using (fun (i : α) (hi : i ∈ P.tip) => P.all_pure d small hi)
  let B := fun i => P.closed (f i)
  let U := P.tip.biUnion B
  have sub : U ⊆ P.H := by
    intro z hz
    obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
    exact P.ball_sub (hf i hi).1 hz
  have sep (i : α) (hi : i ∈ P.tip) (j : α) (hj : j ∈ P.tip) (ij : i ≠ j) :
      Disjoint (B i) (B j) :=
    P.diff_closed (hf i hi).1 (hf j hj).1 (P.pure_diff hi hj ij (hf i hi) (hf j hj).2.1)
      hi hj ij (hf i hi).2.1 (hf j hj).2.1
  have lower : 18 ≤ #U := by
    have each (i : α) (hi : i ∈ P.tip) : 6 ≤ #(B i) := P.pure_size d (hf i hi)
    have h := sum_le_sum each
    rw [sum_const,Nat.nsmul_eq_mul,P.n] at h
    unfold U
    rw [card_biUnion (fun i hi j hj ij => sep i hi j hj ij)]
    exact h
  have ax : 0 < #(P.nbr P.a) := by
    have := P.deg d P.a
    have := P.tips_le P.a
    have h : #(P.hubs P.a) ≤ 2 := (card_filter_le _ _).trans (by simp [hub,P.ab.ne])
    omega
  obtain ⟨x,hx⟩ := card_pos.mp ax
  obtain ⟨hx,xa⟩ := mem_filter.mp hx
  have ne (i : α) (hi : i ∈ P.tip) : f i ≠ x := by
    intro e
    have p := (hf i hi).2.2
    rw [e] at p
    have hit : 0 < #(P.tips x) := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,e ▸ (hf i hi).2.1⟩⟩
    have ctr : 0 < #(P.hubs x) := card_pos.mpr ⟨P.a,mem_filter.mpr ⟨by simp [hub],xa.symm⟩⟩
    omega
  have dx := P.deg d x
  by_cases many : 2 ≤ #(P.tips x)
  · have dis : Disjoint (P.closed x) U := by
      apply disjoint_left.mpr
      intro z zx zu
      obtain ⟨i,hi,zi⟩ := mem_biUnion.mp zu
      have hit : 1 ≤ #(P.tips (f i)) :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,(hf i hi).2.1⟩⟩
      exact disjoint_left.mp (P.large_tip hx (hf i hi).1 (ne _ hi).symm many hit) zx zi
    have cap := (card_le_card (union_subset (P.ball_sub hx) sub)).trans (P.budget small)
    rw [card_union_of_disjoint dis,closed,card_insert_of_notMem (by simp [nbr])] at cap
    have := P.tips_le x
    have := P.one_hub (x:=x) (by omega)
    omega
  have thin : 4 ≤ #(P.nbr x) := by
    by_cases pos : 1 ≤ #(P.tips x)
    · have := P.one_hub pos;omega
    have h : #(P.hubs x) ≤ 2 := (card_filter_le _ _).trans (by simp [hub,P.ab.ne])
    omega
  have rep (z : α) (hz : z ∈ P.nbr x ∩ U) : ∃ i ∈ P.tip, z = f i := by
    obtain ⟨zx,zu⟩ := mem_inter.mp hz
    obtain ⟨i,hi,zi⟩ := mem_biUnion.mp zu
    refine ⟨i,hi,(mem_insert.mp zi).resolve_right ?_⟩
    exact fun h => disjoint_left.mp (P.diff_open (hf i hi).1 hx (ne _ hi) hi
      (mem_union_right _ (show P.a ∈ P.hub by simp [hub])) (P.la _ hi).ne.symm
      (hf i hi).2.1 xa.symm) h zx
  have overlap : #(P.nbr x ∩ U) ≤ 1 := by
    apply card_le_one.mpr
    intro z hz w hw
    obtain ⟨i,hi,zi⟩ := rep _ hz
    obtain ⟨j,hj,wj⟩ := rep _ hw
    by_cases eq : i = j
    · subst j;exact zi.trans wj.symm
    subst z w
    have ix := (mem_filter.mp (mem_inter.mp hz).1).2.symm
    have jx := (mem_filter.mp (mem_inter.mp hw).1).2.symm
    exact False.elim (disjoint_left.mp (sep _ hi _ hj eq)
      (mem_insert_of_mem (mem_filter.mpr ⟨hx,ix⟩)) (mem_insert_of_mem (mem_filter.mpr ⟨hx,jx⟩)))
  have cap := (card_le_card (union_subset (show P.nbr x ⊆ P.H from filter_subset ..)
    sub)).trans (P.budget small)
  have := card_union_add_card_inter (P.nbr x) U
  omega

end Erdos556.SevenAlt.Book

namespace Erdos556.SevenAlt
open Finset
variable {α : Type} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_three_book (small : Fintype.card α ≤ 25) (deg : SixMin G)
    (seven : ¬Ring G 7) (no : ¬Nonempty (Quad G))
    {a b : α} (ab : G.Adj a b) :
    #(univ.filter (fun x => G.Adj a x ∧ G.Adj b x)) ≤ 2 := by
  classical
  by_contra! bad
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (show 3 ≤
    #(univ.filter (fun x => G.Adj a x ∧ G.Adj b x)) by omega)
  let P : Book G := ⟨a,b,T,sz,ab,fun _ h => (mem_filter.mp (sub h)).2.1,
    fun _ h => (mem_filter.mp (sub h)).2.2,no,seven⟩
  exact P.impossible deg small

end Erdos556.SevenAlt
end
namespace Erdos556.Seven
open Finset
variable {m : ℕ} {c : Coloring m} {A D W : Finset (Vertex m)} {r k t : Color}

def Missing (c : Coloring m) (r : Color) (A : Finset (Vertex m)) :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → c.color a b ≠ r

def Full (c : Coloring m) (k : Color) (D : Finset (Vertex m)) :=
  ∀ a ∈ D, ∀ b ∈ D, a ≠ b → c.color a b = k

theorem Full.add (f : Full c k D) {x : Vertex m} (h : ∀ a ∈ D, c.color x a = k) :
    Full c k (insert x D) := by
  intro u ui v vi ne
  rcases mem_insert.mp ui with rfl|hu <;> rcases mem_insert.mp vi with rfl|hv
  · exact False.elim (ne rfl)
  · exact h _ hv
  · exact (c.symmetric _ _).trans (h _ hu)
  · exact f _ hu _ hv ne
theorem cycle {x y z u v w a : Vertex m} (nd : [x,y,z,u,v,w,a].Nodup)
    (xy : c.color x y = k) (yz : c.color y z = k) (zu : c.color z u = k)
    (uv : c.color u v = k) (vw : c.color v w = k) (wa : c.color w a = k)
    (ax : c.color a x = k) : HasMonoCycle c 7 := by
  let f : Fin 7 → Vertex m := [x,y,z,u,v,w,a].get
  refine ⟨f,k,fun _ _ h => nd.get_inj_iff.mp h,?_⟩
  simp only [Fin.forall_fin_succ]
  exact ⟨xy,yz,zu,uv,vw,wa,ax,fun i => Fin.elim0 i⟩

def touch (c : Coloring m) (k : Color) (D : Finset (Vertex m)) (x : Vertex m) :=
  D.filter fun z => c.color x z = k


variable {B : Finset (Vertex m)}
theorem Missing.sub (h : Missing c r A) (s : B ⊆ A) : Missing c r B :=
  fun _ ha _ hb => h _ (s ha) _ (s hb)

theorem Missing.join (a : Missing c r A) (b : Missing c r B)
    (ab : ∀ x ∈ A, ∀ y ∈ B, c.color x y ≠ r) : Missing c r (A ∪ B) := by
  intro x hx y hy xy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact a _ hx _ hy xy
  · exact ab _ hx _ hy
  · rw [c.symmetric];exact ab _ hy _ hx
  · exact b _ hx _ hy xy

theorem Missing.add (a : Missing c r A) {x : Vertex m} (ab : ∀ y ∈ A, c.color x y ≠ r) :
    Missing c r (insert x A) := by
  have e : Missing c r {x} := by simp [Missing]
  simpa using e.join a (by simpa using ab)

def both (c : Coloring 25) (r : Color) (D : Finset (Vertex 25)) (x y : Vertex 25) :=
  D.filter fun d => c.color x d = r ∧ c.color y d = r


def SmallSide : Prop :=
  ∀ {c : Coloring 25} {r : Color} {A : Finset (Vertex 25)},
    ¬HasMonoCycle c 7 → Missing c r A → #A ≤ 10

theorem no_eleven [hs : Fact SmallSide] {c : Coloring 25} {r : Color} {A : Finset (Vertex 25)}
    (a : ¬HasMonoCycle c 7) (b : Missing c r A) : #A ≤ 10 :=
  @hs.out c r A a b

end Erdos556.Seven
section
variable [Fact Erdos556.Seven.SmallSide]

-- SevenBip
section
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B : Finset (Vertex 25)} {r : Color}

structure BipCore (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) : Prop where
  left : Missing c r A
  right : Missing c r B
  sep : Disjoint A B
  da : ∀ x ∈ A, 5 ≤ #(touch c r B x)
  db : ∀ x ∈ B, 5 ≤ #(touch c r A x)
  qa : ∀ x ∈ A, #B + 2 ≤ 2 * #(touch c r B x)
  qb : ∀ x ∈ B, #A + 2 ≤ 2 * #(touch c r A x)
  nonempty : A.Nonempty

namespace BipCore
variable (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem lower : 5 ≤ #A ∧ 5 ≤ #B := by
  obtain ⟨x,hx⟩ := s.nonempty
  have b := (s.da _ hx).trans (card_le_card (filter_subset ..))
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #B by omega)
  exact ⟨(s.db _ hy).trans (card_le_card (filter_subset ..)),b⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem swap : BipCore c r B A :=
  ⟨s.right,s.left,s.sep.symm,s.db,s.da,s.qb,s.qa,card_pos.mp (by have := s.lower;omega)⟩

include avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem upper : #A ≤ 10 ∧ #B ≤ 10 :=
  ⟨no_eleven avoid s.left,no_eleven avoid s.right⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit avoid in
theorem meet {x y : Vertex 25} (hx : x ∈ A) (hy : y ∈ A) :
    2 ≤ #(both c r B x y) := by
  have eq : both c r B x y = touch c r B x ∩ touch c r B y := by
    ext z;simp [touch,both];tauto
  rw [eq]
  have sub : touch c r B x ∪ touch c r B y ⊆ B := union_subset (filter_subset ..) (filter_subset ..)
  have := card_le_card sub
  have := card_union_add_card_inter (touch c r B x) (touch c r B y)
  have := s.qa _ hx
  have := s.qa _ hy
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit avoid in
theorem link {x y : Vertex 25} (hx : x ∈ A) (hy : y ∈ A) (v : Vertex 25) :
    ∃ u ∈ B, c.color x u = r ∧ c.color u y = r ∧ u ≠ v := by
  obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({v} : Finset (Vertex 25)) < #(both c r B x y) by
      rw [card_singleton]; exact s.meet hx hy)
  obtain ⟨ub,xu,yu⟩ := mem_filter.mp hu
  exact ⟨u,ub,xu,(c.symmetric _ _).trans yu,by simpa using out⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit avoid in
theorem three {x y : Vertex 25} (hx : x ∈ A) (hy : y ∈ B) :
    ∃ u ∈ B, ∃ v ∈ A, u ≠ y ∧ v ≠ x ∧
      c.color x u = r ∧ c.color u v = r ∧ c.color v y = r := by
  obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({y} : Finset (Vertex 25)) < #(touch c r B x) by
      have := s.da _ hx;rw [card_singleton];omega)
  obtain ⟨ub,xu⟩ := mem_filter.mp hu
  obtain ⟨v,hv,uv,vy,vx⟩ := s.swap.link ub hy x
  exact ⟨u,ub,v,hv,by simpa using out,vx,xu,uv,vy⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit avoid in
theorem four {x y : Vertex 25} (hx : x ∈ A) (hy : y ∈ A) :
    ∃ u ∈ B, ∃ v ∈ A, ∃ w ∈ B, u ≠ w ∧ v ≠ x ∧ v ≠ y ∧
      c.color x u = r ∧ c.color u v = r ∧ c.color v w = r ∧ c.color w y = r := by
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x,y} : Finset (Vertex 25)) < #A by
      have := s.lower;by_cases eq : x = y <;> simp [eq] <;> omega)
  simp at out
  obtain ⟨u,hu,xu,uv,_⟩ := s.link hx hv y
  obtain ⟨w,hw,vw,wy,wu⟩ := s.link hv hy u
  exact ⟨u,hu,v,hv,w,hw,wu.symm,out.1,out.2,xu,uv,vw,wy⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem fork {x u y : Vertex 25} (_hx : x ∈ A) (hu : u ∈ B) (_hy : y ∈ B) :
    ∃ q ∈ B, q ≠ u ∧ q ≠ y ∧ 1 < #((both c r A u q).erase x) := by
  let P := (touch c r A u).erase x
  let Q := B \ {u,y}
  have pp : 4 ≤ #P := by
    have := s.db _ hu
    unfold P
    by_cases h : x ∈ touch c r A u
    · rw [card_erase_of_mem h];omega
    · rw [erase_eq_of_notMem h];omega
  have qq : #Q ≤ 10 := (card_le_card sdiff_subset).trans (s.upper avoid).2
  have lower (p : Vertex 25) (hp : p ∈ P) : 3 ≤ #(touch c r Q p) := by
    have pa := (mem_filter.mp (mem_erase.mp hp).2).1
    have sub : touch c r B p ⊆ insert u (insert y (touch c r Q p)) := by
      intro z hz
      obtain ⟨zb,pz⟩ := mem_filter.mp hz
      simp [touch,Q,zb,pz];tauto
    have := card_le_card sub
    have := card_insert_le u (insert y (touch c r Q p))
    have := card_insert_le y (touch c r Q p)
    have := s.da _ pa
    omega
  have count : (∑ p ∈ P, #(touch c r Q p)) =
      ∑ q ∈ Q, #((both c r A u q).erase x) := by
    have eq (q : Vertex 25) : (both c r A u q).erase x =
        P.filter fun p => c.color p q = r := by
      ext p
      simp [P,both,touch,c.symmetric p q,and_assoc]
    simp only [eq,touch,card_filter]
    rw [sum_comm]
  by_contra! no
  have cap (q : Vertex 25) (hq : q ∈ Q) : #((both c r A u q).erase x) ≤ 1 := by
    simp [Q] at hq
    exact no q hq.1 hq.2.1 hq.2.2
  have lim := (sum_le_sum lower).trans (count.le.trans (sum_le_sum cap))
  simp at lim
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem five {x y : Vertex 25} (hx : x ∈ A) (hy : y ∈ B) :
    ∃ u ∈ B, ∃ p ∈ A, ∃ q ∈ B, ∃ v ∈ A, u ≠ y ∧ q ≠ u ∧ q ≠ y ∧
      p ≠ x ∧ p ≠ v ∧ v ≠ x ∧ c.color x u = r ∧ c.color u p = r ∧
      c.color p q = r ∧ c.color q v = r ∧ c.color v y = r := by
  obtain ⟨u,hu,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({y} : Finset (Vertex 25)) < #(touch c r B x) by
      have := s.da _ hx;rw [card_singleton];omega)
  obtain ⟨ub,xu⟩ := mem_filter.mp hu
  obtain ⟨q,hq,qu,qy,num⟩ := s.fork avoid hx ub hy
  obtain ⟨v,hv,qv,vy,vx⟩ := s.swap.link hq hy x
  obtain ⟨p,hp,pv⟩ := exists_mem_notMem_of_card_lt_card
    (show #({v} : Finset (Vertex 25)) < #((both c r A u q).erase x) by simpa using num)
  obtain ⟨px,hp⟩ := mem_erase.mp hp
  obtain ⟨pa,up,qp⟩ := mem_filter.mp hp
  exact ⟨u,ub,p,pa,q,hq,v,hv,by simpa using out,qu,qy,px,by simpa using pv,vx,
    xu,up,(c.symmetric _ _).trans qp,qv,vy⟩

end BipCore
end Erdos556.Seven
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B : Finset (Vertex 25)} {r : Color}

def off (A B : Finset (Vertex 25)) := univ \ (A ∪ B)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem off_size (sep : Disjoint A B) : #(off A B) + #A + #B = 25 := by
  have h := card_le_card (subset_univ (A ∪ B))
  unfold off
  rw [card_sdiff_of_subset (subset_univ _)]
  rw [card_union_of_disjoint sep,card_univ] at h ⊢
  change #A + #B ≤ 25 at h
  change 25 - (#A + #B) + #A + #B = 25
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem off_not {x : Vertex 25} (hx : x ∈ off A B) : x ∉ A ∧ x ∉ B :=
  not_or.mp (fun h => (mem_sdiff.mp hx).2 (mem_union.mpr h))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem off_flip {x : Vertex 25} (hx : x ∈ off A B) : x ∈ off B A := by
  rwa [off,union_comm]

namespace BipCore
variable (s : BipCore c r A B) (avoid : ¬ HasMonoCycle c 7)
include s avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem single {x a b : Vertex 25} (hx : x ∈ off A B) (ha : a ∈ A) (hb : b ∈ B)
    (xa : c.color x a = r) : c.color x b ≠ r := by
  intro xb
  obtain ⟨u,hu,p,hp,q,hq,v,hv,uy,qu,qy,px,pv,vx,au,up,pq,qv,vb⟩ :=
    s.five avoid ha hb
  obtain ⟨nx,nb⟩ := off_not hx
  have := disjoint_left.mp s.sep ha
  have := disjoint_left.mp s.sep hp
  have := disjoint_left.mp s.sep hv
  apply avoid
  apply cycle _ xa au up pq qv vb ((c.symmetric _ _).trans xb)
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem aligned {x y a d : Vertex 25} (hx : x ∈ off A B) (hy : y ∈ off A B)
    (xy : x ≠ y) (ha : a ∈ A) (hd : d ∈ A) (xa : c.color x a = r)
    (yd : c.color y d = r) (col : c.color x y = r) : a = d := by
  by_contra ad
  obtain ⟨u,hu,v,hv,w,hw,uw,va,vd,au,uv,vw,wd⟩ := s.four ha hd
  obtain ⟨nx,nb⟩ := off_not hx
  obtain ⟨ny,nyb⟩ := off_not hy
  have := disjoint_left.mp s.sep ha
  have := disjoint_left.mp s.sep hd
  have := disjoint_left.mp s.sep hv
  apply avoid
  apply cycle _ xa au uv vw wd ((c.symmetric _ _).trans yd)
    ((c.symmetric _ _).trans col)
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem no_fork {x y z a b : Vertex 25} (hx : x ∈ off A B) (hy : y ∈ off A B)
    (hz : z ∈ off A B) (xz : x ≠ z) (zy : z ≠ y)
    (ha : a ∈ A) (hb : b ∈ B) (xa : c.color x a = r)
    (yb : c.color y b = r) (l : c.color x z = r) (h : c.color z y = r) : False := by
  have ne : x ≠ y := fun e => s.single avoid hx ha hb xa (e.symm ▸ yb)
  obtain ⟨u,hu,v,hv,ub,va,au,uv,vb⟩ := s.three ha hb
  obtain ⟨nx,nb⟩ := off_not hx
  obtain ⟨ny,nyb⟩ := off_not hy
  obtain ⟨nz,nzb⟩ := off_not hz
  have := disjoint_left.mp s.sep ha
  have := disjoint_left.mp s.sep hv
  apply avoid
  apply cycle _ xa au uv vb ((c.symmetric _ _).trans yb)
    ((c.symmetric _ _).trans h) ((c.symmetric _ _).trans l)
  simp;grind (splits := 60)

end BipCore

def Stable (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) :=
  ∀ ⦃x y a d : Vertex 25⦄, x ∈ off A B → y ∈ off A B → x ≠ y →
    a ∈ A → d ∈ A → c.color x a = r → c.color y d = r → c.color x y = r → a = d

def Separated (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) :=
  ∀ ⦃x y z a b : Vertex 25⦄, x ∈ off A B → y ∈ off A B → z ∈ off A B →
    x ≠ z → z ≠ y → a ∈ A → b ∈ B → c.color x a = r →
    c.color y b = r → c.color x z = r → c.color z y = r → False

structure Closed (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) : Prop where
  left : Missing c r A
  right : Missing c r B
  sep : Disjoint A B
  single : ∀ ⦃x a b : Vertex 25⦄, x ∈ off A B → a ∈ A → b ∈ B →
    c.color x a = r → c.color x b ≠ r
  aligned : Stable c r A B
  reverse : Stable c r B A

namespace Closed
variable (s : Closed c r A B) (avoid : ¬HasMonoCycle c 7)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem swap : Closed c r B A :=
  ⟨s.right,s.left,s.sep.symm,fun _ _ _ hx hb ha xb xa =>
    s.single (off_flip hx) ha hb xa xb,s.reverse,s.aligned⟩

include avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem active_ten (ten : #A = 10) {x : Vertex 25} (hx : x ∈ off A B) :
    ∃ a ∈ A, c.color x a = r := by
  by_contra! miss
  have cap := no_eleven avoid (s.left.add miss)
  rw [card_insert_of_notMem (off_not hx).1,ten] at cap
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem full_nine (nine : #A = 9) {x y : Vertex 25} (hx : x ∈ off A B)
    (hy : y ∈ off A B) (xy : x ≠ y)
    (mx : ∀ a ∈ A, c.color x a ≠ r) (my : ∀ a ∈ A, c.color y a ≠ r) :
    c.color x y = r := by
  by_contra col
  have sub : ∀ a ∈ insert y A, c.color x a ≠ r := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact col
    · exact mx _ ha
  have cap := no_eleven avoid ((s.left.add my).add sub)
  rw [card_insert_of_notMem (show x ∉ insert y A by simp [xy,(off_not hx).1]),
      card_insert_of_notMem (off_not hy).1,nine] at cap
  omega

end Closed
end Erdos556.Seven
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B T U : Finset (Vertex 25)} {r : Color}
  {x y a : Vertex 25}

def cost (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) (x : Vertex 25) :=
  2 * #(touch c r (A ∪ B) x) + #(touch c r ((off A B).erase x) x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Full.bound (avoid : ¬ HasMonoCycle c 7) (f : Full c r T) : #T ≤ 6 := by
  by_contra! h
  obtain ⟨W,sub,sz⟩ := exists_subset_card_eq (show 7 ≤ #T by omega)
  let p : Fin 7 → Vertex 25 := fun i => ((W.equivFinOfCardEq sz).symm i).val
  have pi : Function.Injective p := fun _ _ eq =>
    (W.equivFinOfCardEq sz).symm.injective (Subtype.ext eq)
  have pm (i : Fin 7) : p i ∈ T := sub ((W.equivFinOfCardEq sz).symm i).property
  exact avoid ⟨p,r,fun _ _ h => pi h,fun i => f _ (pm i) _ (pm _)
    (fun e => next_ne_self (by decide : 2 ≤ 7) i (pi e).symm)⟩

namespace Closed
variable (s : Closed c r A B) (avoid : ¬HasMonoCycle c 7)
include s avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem isolated_cap (mis : Missing c r T) (sub : T ⊆ off A B)
    (hit : ∀ x ∈ T, ∃ a ∈ A, c.color x a = r) : #B + #T ≤ 10 := by
  have mm : Missing c r (B ∪ T) := by
    apply s.right.join mis
    intro b hb x hx
    obtain ⟨a,ha,xa⟩ := hit x hx
    rw [c.symmetric]
    exact s.single (sub hx) ha hb xa
  have b := no_eleven avoid mm
  rwa [card_union_of_disjoint (disjoint_right.mpr (fun _ h => (off_not (sub h)).2))] at b
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit avoid in
theorem pin {x y : Vertex 25} (hx : x ∈ off A B) (hy : y ∈ off A B)
    (xy : x ≠ y) (ha : a ∈ A) (xa : c.color x a = r)
    (hit : ∃ b ∈ A, c.color y b = r) (col : c.color x y = r) :
    c.color y a = r ∧ touch c r (A ∪ B) x ⊆ {a} := by
  obtain ⟨b,hb,yb⟩ := hit
  have ab := s.aligned hx hy xy ha hb xa yb col
  subst b
  refine ⟨yb,?_⟩
  intro z hz
  obtain ⟨m,xz⟩ := mem_filter.mp hz
  rcases mem_union.mp m with m|m
  · exact mem_singleton.mpr (s.aligned hx hy xy m ha xz yb col)
  · exact (s.single hx ha m xa xz).elim
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cluster (sub : T ⊆ off A B) (sz : 2 ≤ #T) (full : Full c r T)
    (hit : ∀ x ∈ T, ∃ a ∈ A, c.color x a = r) :
    #T ≤ 5 ∧ ∀ x ∈ T, #(touch c r (A ∪ B) x) ≤ 1 := by
  have each {x : Vertex 25} (hx : x ∈ T) {a : Vertex 25} (ha : a ∈ A)
      (xa : c.color x a = r) : ∀ y ∈ T, c.color a y = r := by
    intro y hy
    rw [c.symmetric]
    by_cases ne : x = y
    · rwa [← ne]
    exact (s.pin (sub hx) (sub hy) ne ha xa (hit _ hy) (full _ hx _ hy ne)).1
  constructor
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #T by omega)
    obtain ⟨a,ha,xa⟩ := hit _ hx
    have hn : a ∉ T := fun h => (off_not (sub h)).1 ha
    have cap := (full.add (each hx ha xa)).bound avoid
    rw [card_insert_of_notMem hn] at cap
    omega
  intro x hx
  obtain ⟨a,ha,xa⟩ := hit _ hx
  obtain ⟨y,hy,yx⟩ := exists_mem_notMem_of_card_lt_card
    (show #({x} : Finset (Vertex 25)) < #T by simp;omega)
  have ne : x ≠ y := Ne.symm (by simpa using yx)
  have h := (s.pin (sub hx) (sub hy) ne ha xa (hit _ hy) (full _ hx _ hy ne)).2
  exact (card_le_card h).trans (by simp)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cluster_cost (sub : T ⊆ off A B) (sz : 2 ≤ #T) (full : Full c r T)
    (hit : ∀ x ∈ T, ∃ a ∈ A, c.color x a = r)
    (iso : ∀ x ∈ T, ∀ y ∈ off A B, c.color x y = r → y ∈ T) :
    #T ≤ 5 ∧ (∑ x ∈ T, cost c r A B x) ≤ #T * (#T + 1) := by
  obtain ⟨cap,one⟩ := s.cluster avoid sub sz full hit
  refine ⟨cap,?_⟩
  have each (x : Vertex 25) (hx : x ∈ T) : cost c r A B x ≤ #T + 1 := by
    have sub' : touch c r ((off A B).erase x) x ⊆ T.erase x := by
      intro y hy
      obtain ⟨h,xy⟩ := mem_filter.mp hy
      obtain ⟨ne,hy⟩ := mem_erase.mp h
      exact mem_erase.mpr ⟨ne,iso x hx y hy xy⟩
    have b := card_le_card sub'
    rw [card_erase_of_mem hx] at b
    have := one x hx
    unfold cost
    omega
  simpa using sum_le_sum each
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem same_anchor (ten : #A = 10) (ha : a ∈ A)
    (hx : x ∈ off A B) (hy : y ∈ off A B) (xy : x ≠ y)
    (sx : touch c r (A ∪ B) x ⊆ {a}) (sy : touch c r (A ∪ B) y ⊆ {a}) :
    c.color x y = r := by
  by_contra col
  have m : Missing c r {x,y} := by
    have h : Missing c r {y} := by simp [Missing]
    exact h.add (by simpa using col)
  have mm : Missing c r (A.erase a ∪ {x,y}) := by
    apply (s.left.sub (erase_subset ..)).join m
    intro d hd z hz
    rw [c.symmetric]
    obtain ⟨ne,da⟩ := mem_erase.mp hd
    have sub : touch c r (A ∪ B) z ⊆ {a} := by
      simp at hz;rcases hz with rfl|rfl <;> assumption
    exact fun e => ne (mem_singleton.mp (sub (mem_filter.mpr ⟨mem_union_left _ da,e⟩)))
  have b := no_eleven avoid mm
  have sep : Disjoint (A.erase a) ({x,y} : Finset (Vertex 25)) := by
    simp [(off_not hx).1,(off_not hy).1]
  rw [card_union_of_disjoint sep,card_erase_of_mem ha,ten] at b
  simp [xy] at b

end Closed
end Erdos556.Seven
namespace Erdos556.Seven.Closed
open Finset
variable {c : Coloring 25} {A B T : Finset (Vertex 25)} {r : Color}
variable (s : Closed c r A B) (avoid : ¬HasMonoCycle c 7) (ten : #A = 10)
include s avoid ten
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem group {x y : Vertex 25} (hx : x ∈ off A B) (hy : y ∈ off A B)
    (xy : x ≠ y) (col : c.color x y = r) :
    ∃ T ⊆ off A B, x ∈ T ∧ 2 ≤ #T ∧ Full c r T ∧
      ∀ u ∈ T, ∀ v ∈ off A B, c.color u v = r → v ∈ T := by
  obtain ⟨a,ha,xa⟩ := s.active_ten avoid ten hx
  let T := (off A B).filter (fun u => touch c r (A ∪ B) u ⊆ {a})
  obtain ⟨ya,xpin⟩ := s.pin hx hy xy ha xa (s.active_ten avoid ten hy) col
  have xt : x ∈ T := mem_filter.mpr ⟨hx,xpin⟩
  have yt : y ∈ T := mem_filter.mpr ⟨hy,(s.pin hy hx xy.symm ha ya
    ⟨a,ha,xa⟩ ((c.symmetric _ _).trans col)).2⟩
  refine ⟨T,filter_subset ..,xt,one_lt_card.mpr ⟨x,xt,y,yt,xy⟩,?_,?_⟩
  · intro u hu v hv uv
    exact s.same_anchor avoid ten ha (mem_filter.mp hu).1 (mem_filter.mp hv).1 uv
      (mem_filter.mp hu).2 (mem_filter.mp hv).2
  intro u hu v hv uv
  by_cases eq : u = v
  · rwa [← eq]
  obtain ⟨ou,sub⟩ := mem_filter.mp hu
  obtain ⟨b,hb,ub⟩ := s.active_ten avoid ten ou
  have ba := mem_singleton.mp (sub (mem_filter.mpr ⟨mem_union_left _ hb,ub⟩))
  subst b
  have va := (s.pin ou hv eq ha ub (s.active_ten avoid ten hv) uv).1
  exact mem_filter.mpr ⟨hv,(s.pin hv ou (Ne.symm eq) ha va ⟨a,ha,ub⟩
    ((c.symmetric _ _).trans uv)).2⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_price {x y : Vertex 25} (hx : x ∈ off A B) (hy : y ∈ off A B)
    (xy : x ≠ y) (col : c.color x y = r) : cost c r A B x ≤ 6 := by
  obtain ⟨T,sub,xt,sz,ft,iso⟩ := s.group avoid ten hx hy xy col
  obtain ⟨cap,small⟩ := s.cluster avoid sub sz ft (fun _ h => s.active_ten avoid ten (sub h))
  have hit : touch c r ((off A B).erase x) x ⊆ T.erase x := by
    intro u hu
    obtain ⟨h,xu⟩ := mem_filter.mp hu
    obtain ⟨ne,uo⟩ := mem_erase.mp h
    exact mem_erase.mpr ⟨ne,iso x xt u uo xu⟩
  have := small x xt
  have b := card_le_card hit
  rw [card_erase_of_mem xt] at b
  unfold cost
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem edge_exists : ∃ x ∈ off A B, ∃ y ∈ off A B, x ≠ y ∧ c.color x y = r := by
  by_contra! h
  have b := s.isolated_cap avoid h (Subset.refl _) (fun _ hx => s.active_ten avoid ten hx)
  have := off_size s.sep
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ten_small (low : #B ≤ 7) (price : ∀ x ∈ off A B, #(touch c r (A ∪ B) x) ≤ 6) :
    (∑ x ∈ off A B, cost c r A B x) + 2 * #A * #B < 200 := by
  let I := (off A B).filter fun x => #(touch c r ((off A B).erase x) x) = 0
  have sub : I ⊆ off A B := filter_subset ..
  have no {u v : Vertex 25} (hu : u ∈ I) (hv : v ∈ off A B) (uv : u ≠ v) :
      c.color u v ≠ r := by
    intro col
    have pos : 0 < #(touch c r ((off A B).erase u) u) := card_pos.mpr
      ⟨v,mem_filter.mpr ⟨mem_erase.mpr ⟨uv.symm,hv⟩,col⟩⟩
    rw [(mem_filter.mp hu).2] at pos
    omega
  obtain ⟨x,hx,y,hy,xy,col⟩ := s.edge_exists avoid ten
  have mi : Missing c r I := fun _ hu _ hv => no hu (sub hv)
  have ni : x ∉ I := fun h => no h hy xy col
  have m : Missing c r (insert x I) :=
    mi.add (fun u hu => by rw [c.symmetric];exact no hu hx (fun e => ni (e ▸ hu)))
  have sub' := insert_subset hx sub
  have lim := s.isolated_cap avoid m sub' (fun _ h => s.active_ten avoid ten (sub' h))
  rw [card_insert_of_notMem ni] at lim
  have tighter : #B = 7 → #I ≤ 1 := by
    intro b7
    by_contra! lower
    obtain ⟨T,ts,xt,sz,ft,iso⟩ := s.group avoid ten hx hy xy col
    have tc := (s.cluster avoid ts sz ft (fun _ h => s.active_ten avoid ten (ts h))).1
    have total := off_size s.sep
    have lt := card_union_le I T
    obtain ⟨z,hz,zout⟩ := exists_mem_notMem_of_card_lt_card (show #(I ∪ T) < #(off A B) by omega)
    simp at zout
    have add : Missing c r (insert z (insert x I)) := by
      apply m.add
      intro u hu
      rw [c.symmetric]
      rcases mem_insert.mp hu with rfl|hu
      · exact fun h => zout.2 (iso _ xt z hz h)
      · exact no hu hz (fun e => zout.1 (e ▸ hu))
    have subz := insert_subset hz sub'
    have k := s.isolated_cap avoid add subz (fun _ h => s.active_ten avoid ten (subz h))
    have zx : z ≠ x := fun e => zout.2 (e.symm ▸ xt)
    rw [card_insert_of_notMem (by simp [zx,zout.1]),card_insert_of_notMem ni] at k
    omega
  have hi (u : Vertex 25) (hu : u ∈ I) : cost c r A B u ≤ 12 := by
    have h := price u (sub hu)
    unfold cost
    rw [(mem_filter.mp hu).2]
    omega
  have ho (u : Vertex 25) (hu : u ∈ off A B \ I) : cost c r A B u ≤ 6 := by
    obtain ⟨ou,out⟩ := mem_sdiff.mp hu
    have ne : #(touch c r ((off A B).erase u) u) ≠ 0 :=
      fun e => out (mem_filter.mpr ⟨ou,e⟩)
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    obtain ⟨hv,uv⟩ := mem_filter.mp hv
    exact s.six_price avoid ten ou (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm uv
  have ei := sum_le_sum hi
  have eo := sum_le_sum ho
  simp [card_sdiff_of_subset sub] at ei eo
  rw [← sum_sdiff sub,ten]
  have := off_size s.sep
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ten_large (high : 8 ≤ #B) :
    (∑ x ∈ off A B, cost c r A B x) + 2 * #A * #B < 200 := by
  obtain ⟨x,hx,y,hy,xy,col⟩ := s.edge_exists avoid ten
  obtain ⟨T,sub,xt,sz,ft,iso⟩ := s.group avoid ten hx hy xy col
  obtain ⟨cap,et⟩ := s.cluster_cost avoid sub sz ft (fun _ h => s.active_ten avoid ten (sub h)) iso
  let U := off A B \ T
  have us : U ⊆ off A B := sdiff_subset
  have nu : #U = #(off A B) - #T := card_sdiff_of_subset sub
  have nt := card_le_card sub
  have total := off_size s.sep
  have add (V : Finset (Vertex 25)) (vs : V ⊆ U) (mv : Missing c r V) : #B + (#V + 1) ≤ 10 := by
    have xmiss : ∀ v ∈ V, c.color x v ≠ r :=
      fun v hv h => (mem_sdiff.mp (vs hv)).2 (iso _ xt _ (us (vs hv)) h)
    have vs' := insert_subset hx (vs.trans us)
    have b := s.isolated_cap avoid (mv.add xmiss) vs' (fun _ h => s.active_ten avoid ten (vs' h))
    rwa [card_insert_of_notMem (show x ∉ V from fun h => (mem_sdiff.mp (vs h)).2 xt)] at b
  have h0 := add ∅ (empty_subset _) (by simp [Missing])
  rw [card_empty] at h0
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #U by omega)
  have h1 := add {u} (singleton_subset_iff.mpr hu) (by simp [Missing])
  rw [card_singleton] at h1
  have fb : Full c r U := by
    intro a ha b hb ab
    by_contra no
    have mf : Missing c r {a,b} :=
      (show Missing c r {b} by simp [Missing]).add (by simpa using no)
    have k := add {a,b} (insert_subset ha (singleton_subset_iff.mpr hb)) mf
    simp [ab] at k
    omega
  have uiso : ∀ a ∈ U, ∀ b ∈ off A B, c.color a b = r → b ∈ U := by
    intro a ha b hb ab
    exact mem_sdiff.mpr ⟨hb,fun bt => (mem_sdiff.mp ha).2
      (iso b bt a (us ha) ((c.symmetric _ _).trans ab))⟩
  obtain ⟨uc,eu⟩ := s.cluster_cost avoid us (by omega) fb
    (fun _ h => s.active_ten avoid ten (us h)) uiso
  have num : #T * (#T + 1) + #U * (#U + 1) ≤ 36 := by
    have t : #T + #U = 7 := by omega
    exact (show ∀ a b : Fin 6, a.val + b.val = 7 →
      a.val * (a.val + 1) + b.val * (b.val + 1) ≤ 36 by decide)
        ⟨#T,by omega⟩ ⟨#U,by omega⟩ t
  rw [← sum_sdiff sub,ten,show #B = 8 by omega]
  change (∑ x ∈ U, cost c r A B x) + _ + _ < _
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ten_budget (price : ∀ x ∈ off A B, #(touch c r (A ∪ B) x) ≤ 6) :
    (∑ x ∈ off A B, cost c r A B x) + 2 * #A * #B < 200 := by
  by_cases h : 8 ≤ #B
  · exact s.ten_large avoid ten h
  · exact s.ten_small avoid ten (by omega) price

end Erdos556.Seven.Closed
namespace Erdos556.Seven.Closed
open Finset
variable {c : Coloring 25} {A B T : Finset (Vertex 25)} {r : Color}
variable (s : Closed c r A B) (avoid : ¬HasMonoCycle c 7)
include s avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem nine_budget (fork : Separated c r A B) (na : #A = 9) (nb : #B = 9) :
    (∑ x ∈ off A B, cost c r A B x) + 2 * #A * #B < 200 := by
  have no : #(off A B) = 7 := by have := off_size s.sep;omega
  have hit {C D : Finset (Vertex 25)} (b : Closed c r C D) (n : #C = 9)
      (size : #(off C D) = 7) : ∃ z ∈ off C D, ∃ a ∈ C, c.color z a = r := by
    by_contra! h
    have f : Full c r (off C D) := fun x hx y hy xy =>
      b.full_nine avoid n hx hy xy (h _ hx) (h _ hy)
    have := f.bound avoid;omega
  obtain ⟨x,hx,a,ha,xa⟩ := hit s na no
  obtain ⟨y,hy,b,hb,yb⟩ := hit s.swap nb (by rwa [off,union_comm])
  have mixed (z : Vertex 25) (hz : z ∈ off A B)
      (nb' : ∀ b ∈ B, c.color z b ≠ r) : ∃ a ∈ A, c.color z a = r := by
    by_contra! na'
    have xz : x ≠ z := fun e => na' _ ha (e ▸ xa)
    have zy : z ≠ y := fun e => nb' _ hb (e.symm ▸ yb)
    have f := s.swap.full_nine avoid nb (off_flip hx) (off_flip hz) xz
      (fun _ h => s.single hx ha h xa) nb'
    have g := s.full_nine avoid na hz (off_flip hy) zy na'
      (fun _ h => s.swap.single hy hb h yb)
    exact fork hx (off_flip hy) hz xz zy ha hb xa yb f g
  let T := (off A B).filter fun z => ∃ a ∈ A, c.color z a = r
  let U := off A B \ T
  have ts : T ⊆ off A B := filter_subset ..
  have us : U ⊆ off A B := sdiff_subset
  have nt := card_le_card ts
  have nu : #U = #(off A B) - #T := card_sdiff_of_subset ts
  have ht : ∀ z ∈ T, ∃ a ∈ A, c.color z a = r := fun _ h => (mem_filter.mp h).2
  have ma (z : Vertex 25) (hz : z ∈ U) : ∀ a ∈ A, c.color z a ≠ r :=
    fun a h v => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨us hz,a,h,v⟩)
  have hu : ∀ z ∈ U, ∃ b ∈ B, c.color z b = r := by
    intro z hz
    by_contra! bad
    obtain ⟨d,hd,zd⟩ := mixed z (us hz) bad
    exact ma z hz d hd zd
  have mb (z : Vertex 25) (hz : z ∈ T) : ∀ b ∈ B, c.color z b ≠ r := by
    obtain ⟨d,hd,zd⟩ := ht z hz
    exact fun _ h => s.single (ts hz) hd h zd
  have ft : Full c r T := fun i hi j hj ne => s.swap.full_nine avoid nb
    (off_flip (ts hi)) (off_flip (ts hj)) ne (mb _ hi) (mb _ hj)
  have fu : Full c r U := fun i hi j hj ne => s.full_nine avoid na
    (us hi) (us hj) ne (ma _ hi) (ma _ hj)
  have us' : U ⊆ off B A := fun _ h => off_flip (us h)
  have ct : #T ≤ 5 := by
    by_cases h : 2 ≤ #T
    · exact (s.cluster avoid ts h ft ht).1
    · omega
  have cu : #U ≤ 5 := by
    by_cases h : 2 ≤ #U
    · exact (s.swap.cluster avoid us' h fu hu).1
    · omega
  have iso (u : Vertex 25) (ut : u ∈ T) (v : Vertex 25) (vo : v ∈ off A B)
      (uv : c.color u v = r) : v ∈ T := by
    by_contra out
    obtain ⟨d,hd,vd⟩ := hu _ (mem_sdiff.mpr ⟨vo,out⟩)
    obtain ⟨z,hz,zu⟩ := exists_mem_notMem_of_card_lt_card
      (show #({u} : Finset (Vertex 25)) < #T by rw [card_singleton];omega)
    obtain ⟨p,hp,zp⟩ := ht _ hz
    have ne : z ≠ u := by simpa using zu
    exact fork (ts hz) vo (ts ut) ne (fun e => out (e ▸ ut))
      hp hd zp vd (ft _ hz _ ut ne) uv
  have iso' (u : Vertex 25) (uh : u ∈ U) (v : Vertex 25) (vo : v ∈ off B A)
      (uv : c.color u v = r) : v ∈ U :=
    mem_sdiff.mpr ⟨off_flip vo,fun vt => (mem_sdiff.mp uh).2
      (iso v vt u (us uh) ((c.symmetric _ _).trans uv))⟩
  have et := (s.cluster_cost avoid ts (by omega) ft ht iso).2
  have eu := (s.swap.cluster_cost avoid us' (by omega) fu hu iso').2
  have eq : cost c r B A = cost c r A B := by
    funext z;unfold cost off;rw [union_comm B A]
  rw [eq] at eu
  have num : #T * (#T + 1) + #U * (#U + 1) ≤ 36 := by
    have t : #T + #U = 7 := by omega
    exact (show ∀ a b : Fin 6, a.val + b.val = 7 →
      a.val * (a.val + 1) + b.val * (b.val + 1) ≤ 36 by decide)
        ⟨#T,by omega⟩ ⟨#U,by omega⟩ t
  rw [← sum_sdiff ts,na,nb]
  change (∑ x ∈ U, cost c r A B x) + _ + _ < _
  omega

end Erdos556.Seven.Closed
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B : Finset (Vertex 25)} {r : Color} {x y : Vertex 25}

def heavy (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) :=
  (off A B).filter fun x => 2 ≤ #(touch c r B x)
def grow (c : Coloring 25) (r : Color) (A B : Finset (Vertex 25)) :=
  A ∪ heavy c r A B
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem heavy_sub : heavy c r A B ⊆ off A B := filter_subset ..
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem grow_card : #(grow c r A B) = #A + #(heavy c r A B) :=
  card_union_of_disjoint (disjoint_right.mpr fun _ h => (off_not (heavy_sub h)).1)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem far (hx : x ∈ off (grow c r A B) (grow c r B A)) : x ∈ off A B :=
  mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hx).2
    ((union_subset_union subset_union_left subset_union_left) h)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem light (hx : x ∈ off (grow c r A B) (grow c r B A)) :
    #(touch c r B x) ≤ 1 := by
  by_contra! bad
  exact (off_not hx).1 (mem_union_right _ (mem_filter.mpr ⟨far hx,bad⟩))

namespace Closed
variable (s : Closed c r A B) (avoid : ¬HasMonoCycle c 7)
include s
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem heavy_sep : Disjoint (heavy c r A B) (heavy c r B A) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨b,hb⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp hx).2)
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp hy).2)
  exact s.single (heavy_sub hx) (mem_filter.mp ha).1 (mem_filter.mp hb).1
    (mem_filter.mp ha).2 (mem_filter.mp hb).2
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem grow_sep : Disjoint (grow c r A B) (grow c r B A) :=
  disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨s.sep,disjoint_right.mpr
    (fun _ h => (off_not (heavy_sub h)).2)⟩,disjoint_union_right.mpr
      ⟨disjoint_left.mpr (fun _ h => (off_not (heavy_sub h)).2),s.heavy_sep⟩⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem grow_miss : Missing c r (grow c r A B) := by
  have mm : Missing c r (heavy c r A B) := by
    intro x hx y hy xy col
    obtain ⟨b,hb,d,hd,bd⟩ := one_lt_card.mp (mem_filter.mp hx).2
    obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp hy).2)
    have pin {u : Vertex 25} (hu : u ∈ touch c r B x) : u = a :=
      s.reverse (off_flip (heavy_sub hx)) (off_flip (heavy_sub hy)) xy
        (mem_filter.mp hu).1 (mem_filter.mp ha).1 (mem_filter.mp hu).2 (mem_filter.mp ha).2 col
    exact bd ((pin hb).trans (pin hd).symm)
  apply s.left.join mm
  intro a ha x hx ax
  obtain ⟨b,hb⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp hx).2)
  exact s.single (heavy_sub hx) ha (mem_filter.mp hb).1 ((c.symmetric _ _).trans ax)
    (mem_filter.mp hb).2

include avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem grow_cap : #A + #(heavy c r A B) ≤ 10 := by
  rw [← grow_card]
  exact no_eleven avoid s.grow_miss
end Closed

namespace BipCore
variable (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7)
include s avoid
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem close : Closed c r A B :=
  ⟨s.left,s.right,s.sep,fun _ _ _ => s.single avoid,
    fun _ _ _ _ => s.aligned avoid,fun _ _ _ _ => s.swap.aligned avoid⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit avoid in
theorem new_link {a : Vertex 25} (ha : a ∈ grow c r A B) (u : Vertex 25) :
    ∃ v ∈ B, c.color a v = r ∧ v ≠ u := by
  have n : 2 ≤ #(touch c r B a) := by
    rcases mem_union.mp ha with h|h
    · exact le_trans (by decide : 2 ≤ 5) (s.da _ h)
    · exact (mem_filter.mp h).2
  obtain ⟨v,hv,out⟩ := exists_mem_notMem_of_card_lt_card
    (show #({u} : Finset (Vertex 25)) < #(touch c r B a) by rw [card_singleton];exact n)
  exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,by simpa using out⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

omit avoid in
theorem new_four {a d : Vertex 25} (ha : a ∈ grow c r A B) (hd : d ∈ grow c r A B) :
    ∃ u ∈ B, ∃ v ∈ A, ∃ w ∈ B, u ≠ w ∧ v ≠ a ∧ v ≠ d ∧
      c.color a u = r ∧ c.color u v = r ∧ c.color v w = r ∧ c.color w d = r := by
  by_cases h : a ∈ A ∧ d ∈ A
  · exact s.four h.1 h.2
  obtain ⟨u,hu,au,_⟩ := s.new_link ha d
  obtain ⟨w,hw,dw,wu⟩ := s.new_link hd u
  have l : ∃ v ∈ A, v ≠ a ∧ v ≠ d ∧ c.color u v = r ∧ c.color v w = r := by
    by_cases aa : a ∈ A
    · obtain ⟨v,hv,uv,vw,va⟩ := s.swap.link hu hw a
      exact ⟨v,hv,va,fun eq => h ⟨aa,eq ▸ hv⟩,uv,vw⟩
    · obtain ⟨v,hv,uv,vw,vd⟩ := s.swap.link hu hw d
      exact ⟨v,hv,fun eq => aa (eq ▸ hv),vd,uv,vw⟩
  obtain ⟨v,hv,va,vd,uv,vw⟩ := l
  exact ⟨u,hu,v,hv,w,hw,wu.symm,va,vd,au,uv,vw,(c.symmetric _ _).trans dw⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem new_align : Stable c r (grow c r A B) (grow c r B A) := by
  intro x y a d hx hy xy ha hd xa yd col
  by_contra ad
  obtain ⟨u,hu,v,hv,w,hw,uw,va,vd,au,uv,vw,wd⟩ := s.new_four ha hd
  obtain ⟨nx,nb⟩ := off_not hx
  obtain ⟨ny,nyb⟩ := off_not hy
  have sep := (s.close avoid).grow_sep
  have : u ∈ grow c r B A := mem_union_left _ hu
  have : w ∈ grow c r B A := mem_union_left _ hw
  have vm : v ∈ grow c r A B := mem_union_left _ hv
  have := disjoint_left.mp sep ha
  have := disjoint_left.mp sep hd
  have := disjoint_left.mp sep vm
  apply avoid
  apply cycle _ xa au uv vw wd ((c.symmetric _ _).trans yd)
    ((c.symmetric _ _).trans col)
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cross_one {x a b : Vertex 25} (hx : x ∈ off A B)
    (ha : a ∈ heavy c r A B) (hb : b ∈ B) (ne : a ≠ x)
    (xa : c.color x a = r) (xb : c.color x b = r) : False := by
  obtain ⟨u,hu,au,ub⟩ := s.new_link (mem_union_right A ha : a ∈ grow c r A B) b
  obtain ⟨v,hv,w,hw,z,hz,vz,wu,wb,uv,vw,wz,zb⟩ := s.swap.four hu hb
  obtain ⟨nx,nb⟩ := off_not hx
  obtain ⟨ja,jb⟩ := off_not (heavy_sub ha)
  have := disjoint_left.mp s.sep hv
  have := disjoint_left.mp s.sep hz
  apply avoid
  apply cycle _ xa au uv vw wz zb ((c.symmetric _ _).trans xb)
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem grow_closed : Closed c r (grow c r A B) (grow c r B A) := by
  have f := s.close avoid
  refine ⟨f.grow_miss,f.swap.grow_miss,f.grow_sep,?_,s.new_align avoid,s.swap.new_align avoid⟩
  intro x a b hx ha hb xa xb
  have ax : a ≠ x := fun e => (off_not hx).1 (e ▸ ha)
  have bx : b ≠ x := fun e => (off_not hx).2 (e ▸ hb)
  have ab := disjoint_left.mp f.grow_sep ha
  rcases mem_union.mp ha with la|la <;> rcases mem_union.mp hb with lb|lb
  · exact s.single avoid (far hx) la lb xa xb
  · exact s.swap.cross_one avoid (off_flip (far hx)) lb la bx xb xa
  · exact s.cross_one avoid (far hx) la lb ax xa xb
  obtain ⟨u,hu,au,_⟩ := s.new_link ha a
  obtain ⟨v,hv,bv,_⟩ := s.swap.new_link hb b
  obtain ⟨p,hp,q,hq,pv,qu,up,pq,qv⟩ := s.swap.three hu hv
  obtain ⟨nx,nb⟩ := off_not (far hx)
  obtain ⟨ja,jb⟩ := off_not (heavy_sub la)
  obtain ⟨ka,kb⟩ := off_not (heavy_sub lb)
  have := disjoint_left.mp s.sep hv
  have := disjoint_left.mp s.sep hp
  apply avoid
  apply cycle _ xa au up pq qv ((c.symmetric _ _).trans bv) ((c.symmetric _ _).trans xb)
  simp;grind (splits := 60)

end BipCore
end Erdos556.Seven
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B : Finset (Vertex 25)} {r : Color} {x : Vertex 25}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem new_fork {a b y z : Vertex 25} (s : BipCore c r A B) (avoid : ¬ HasMonoCycle c 7)
    (hx : x ∈ off (grow c r A B) (grow c r B A))
    (hy : y ∈ off (grow c r A B) (grow c r B A))
    (hz : z ∈ off (grow c r A B) (grow c r B A))
    (xz : x ≠ z) (zy : z ≠ y) (ha : a ∈ grow c r A B) (hb : b ∈ B)
    (xa : c.color x a = r) (yb : c.color y b = r)
    (l : c.color x z = r) (h : c.color z y = r) : False := by
  have gb : b ∈ grow c r B A := mem_union_left _ hb
  have ne : x ≠ y := fun e => (s.grow_closed avoid).single hx ha gb xa (e.symm ▸ yb)
  rcases mem_union.mp ha with oa|oa
  · exact s.no_fork avoid (far hx) (far hy) (far hz) xz zy oa hb xa yb l h
  obtain ⟨u,hu,au,ub⟩ := s.new_link ha b
  obtain ⟨v,hv,uv,vb,_⟩ := s.swap.link hu hb a
  have gu : u ∈ grow c r B A := mem_union_left _ hu
  have gv : v ∈ grow c r A B := mem_union_left _ hv
  have sep := (s.close avoid).grow_sep
  obtain ⟨nx,nb⟩ := off_not hx
  obtain ⟨ny,nyb⟩ := off_not hy
  obtain ⟨nz,nzb⟩ := off_not hz
  have := disjoint_left.mp sep ha
  have := disjoint_left.mp sep gv
  have := (off_not (heavy_sub oa)).1
  apply avoid
  apply cycle _ xa au uv vb ((c.symmetric _ _).trans yb)
    ((c.symmetric _ _).trans h) ((c.symmetric _ _).trans l)
  simp;grind (splits := 60)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem new_sep (s : BipCore c r A B) (avoid : ¬ HasMonoCycle c 7)
    (empty : #(heavy c r A B) = 0 ∨ #(heavy c r B A) = 0) :
    Separated c r (grow c r A B) (grow c r B A) := by
  intro x y z a b hx hy hz xz zy ha hb xa yb l h
  rcases empty with e|e
  · have oa : a ∈ A := by simpa [grow,card_eq_zero.mp e] using ha
    exact new_fork s.swap avoid (off_flip hy) (off_flip hx) (off_flip hz)
      zy.symm xz.symm hb oa yb xa ((c.symmetric _ _).trans h) ((c.symmetric _ _).trans l)
  · have ob : b ∈ B := by simpa [grow,card_eq_zero.mp e] using hb
    exact new_fork s avoid hx hy hz xz zy ha ob xa yb l h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem one_shore (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7)
    (hx : x ∈ off (grow c r A B) (grow c r B A))
    (hit : 2 ≤ #(touch c r (grow c r A B) x)) :
    #(touch c r (grow c r A B ∪ grow c r B A) x) ≤ 1 + #(heavy c r A B) := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(touch c r (grow c r A B) x) by omega)
  obtain ⟨ag,xa⟩ := mem_filter.mp ha
  have sub : touch c r (grow c r A B ∪ grow c r B A) x ⊆
      touch c r A x ∪ heavy c r A B := by
    intro y hy
    obtain ⟨gy,xy⟩ := mem_filter.mp hy
    have ga := (mem_union.mp gy).resolve_right
      (fun h => (s.grow_closed avoid).single hx ag h xa xy)
    rcases mem_union.mp ga with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨h,xy⟩)
    · exact mem_union_right _ h
  exact (card_le_card sub).trans ((card_union_le ..).trans
    (Nat.add_le_add_right (light (off_flip hx)) _))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem outside_price (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7)
    (hx : x ∈ off (grow c r A B) (grow c r B A)) :
    #(touch c r (grow c r A B ∪ grow c r B A) x) ≤
    1 + (if x ∈ heavy c r (grow c r B A) (grow c r A B) then #(heavy c r A B) else 0) +
    (if x ∈ heavy c r (grow c r A B) (grow c r B A) then #(heavy c r B A) else 0) := by
  by_cases h : x ∈ heavy c r (grow c r B A) (grow c r A B)
  · rw [if_pos h]
    exact (one_shore s avoid hx (mem_filter.mp h).2).trans (Nat.le_add_right ..)
  rw [if_neg h]
  by_cases j : x ∈ heavy c r (grow c r A B) (grow c r B A)
  · rw [if_pos j,union_comm (grow c r A B),Nat.add_zero]
    exact one_shore s.swap avoid (off_flip hx) (mem_filter.mp j).2
  rw [if_neg j,Nat.add_zero]
  have leh : #(touch c r (grow c r A B) x) ≤ 1 :=
    Nat.le_of_not_gt fun k => h (mem_filter.mpr ⟨off_flip hx,k⟩)
  have lej : #(touch c r (grow c r B A) x) ≤ 1 :=
    Nat.le_of_not_gt fun k => j (mem_filter.mpr ⟨hx,k⟩)
  by_cases hm : ∃ a ∈ grow c r A B, c.color x a = r
  · obtain ⟨a,ag,xa⟩ := hm
    apply le_trans _ leh
    apply card_le_card
    intro y hy
    obtain ⟨gy,xy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_union.mp gy).resolve_right
      (fun m => (s.grow_closed avoid).single hx ag m xa xy),xy⟩
  apply le_trans _ lej
  apply card_le_card
  intro y hy
  obtain ⟨gy,xy⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨(mem_union.mp gy).resolve_left (fun m => hm ⟨y,m,xy⟩),xy⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem outside_six (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7)
    (hx : x ∈ off (grow c r A B) (grow c r B A)) :
    #(touch c r (grow c r A B ∪ grow c r B A) x) ≤ 6 := by
  have cap := outside_price s avoid hx
  have := s.lower
  have := (s.close avoid).grow_cap avoid
  have := (s.close avoid).swap.grow_cap avoid
  have dis := (s.grow_closed avoid).heavy_sep
  split_ifs at cap with h j
  · exact (disjoint_left.mp dis j h).elim
  all_goals omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem outside_sum (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7) :
    let D := grow c r A B
    let W := grow c r B A
    let T := off D W
    (∑ x ∈ T, #(touch c r (D ∪ W) x)) ≤ #T +
      (10 - #W) * #(heavy c r A B) + (10 - #D) * #(heavy c r B A) := by
  intro D W T
  have cap := sum_le_sum (s:=T) (fun x hx => outside_price s avoid hx)
  change (∑ x ∈ T, #(touch c r (D ∪ W) x)) ≤ ∑ x ∈ T,
    (1 + (if x ∈ heavy c r W D then #(heavy c r A B) else 0) +
      (if x ∈ heavy c r D W then #(heavy c r B A) else 0)) at cap
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter] at cap
  have eq : T.filter (· ∈ heavy c r W D) = heavy c r W D := by
    ext x;exact mem_filter.trans (and_iff_right_of_imp (fun h => off_flip (heavy_sub h)))
  have eq' : T.filter (· ∈ heavy c r D W) = heavy c r D W := by
    ext x;exact mem_filter.trans (and_iff_right_of_imp (fun h => heavy_sub h))
  rw [eq,eq'] at cap
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at cap
  have l : #W + #(heavy c r W D) ≤ 10 := (s.grow_closed avoid).swap.grow_cap avoid
  have r' : #D + #(heavy c r D W) ≤ 10 := (s.grow_closed avoid).grow_cap avoid
  exact cap.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega :
    #(heavy c r W D) ≤ 10 - #W)) _) (Nat.mul_le_mul_right _ (by omega)))

end Erdos556.Seven
namespace Erdos556.Seven
open Finset
abbrev V25 := Vertex 25
variable {c : Coloring 25} {A B U T H : Finset V25} {r : Color}

def cross (c : Coloring 25) (r : Color) (S T : Finset V25) :=
  ∑ x ∈ T, #(touch c r S x)

def twice (c : Coloring 25) (r : Color) (T : Finset V25) :=
  ∑ x ∈ T, #(touch c r (T.erase x) x)

def bill (c : Coloring 25) (r : Color) (S T : Finset V25) :=
  ∑ x ∈ T, (2 * #(touch c r S x) + #(touch c r (T.erase x) x))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cross_flip : cross c r U T = cross c r T U := by
  simp only [cross,touch,card_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun i _ => sum_congr rfl fun j _ => by rw [c.symmetric])
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cross_join (d : Disjoint H T) :
    cross c r (H ∪ T) U = cross c r H U + cross c r T U := by
  unfold cross
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold touch
  rw [filter_union,card_union_of_disjoint (d.mono (filter_subset ..) (filter_subset ..))]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem twice_join (d : Disjoint H T) :
    twice c r (H ∪ T) = twice c r H + twice c r T + 2 * cross c r H T := by
  have side (H T : Finset V25) (d : Disjoint H T) :
      (∑ x ∈ H, #(touch c r ((H ∪ T).erase x) x)) = twice c r H + cross c r T H := by
    unfold twice cross
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    have eq : (H ∪ T).erase x = H.erase x ∪ T := by
      rw [erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp d hx)]
    rw [eq]
    unfold touch
    rw [filter_union,card_union_of_disjoint
      (d.mono ((filter_subset ..).trans (erase_subset ..)) (filter_subset ..))]
  unfold twice
  rw [sum_union d,side H T d,union_comm H T,side T H d.symm,cross_flip (U:=T)]
  unfold twice
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bill_eq : bill c r U T = 2 * cross c r U T + twice c r T := by
  unfold bill cross twice
  rw [sum_add_distrib,mul_sum]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem bill_split (d : Disjoint H T) (u : Disjoint U H) :
    bill c r U (H ∪ T) = bill c r U H + 2 * cross c r (U ∪ H) T + twice c r T := by
  rw [bill_eq,bill_eq,cross_join u,twice_join d]
  have eq : cross c r U (H ∪ T) = cross c r U H + cross c r U T := sum_union d
  rw [eq];omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem erase_twice {x : V25} (hx : x ∈ T) :
    twice c r T = twice c r (T.erase x) + 2 * #(touch c r (T.erase x) x) := by
  have d : Disjoint (T.erase x) ({x} : Finset V25) := by simp
  have h := twice_join (c:=c) (r:=r) d
  rw [union_comm,singleton_union,insert_erase hx] at h
  simpa [twice,cross,touch] using h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem increase (n u : ℕ) (sz : #T = n+1)
    (hyp : ∀ B : Finset V25, #B = n → twice c r B ≤ u) :
    n * twice c r T ≤ (n + 1) * u + twice c r T := by
  have h (x : V25) (hx : x ∈ T) :
      twice c r T ≤ u + 2 * #(touch c r (T.erase x) x) := by
    rw [erase_twice hx]
    exact Nat.add_le_add_right (hyp _ (by rw [card_erase_of_mem hx,sz];omega)) _
  have sum := sum_le_sum h
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    ← mul_sum,sz] at sum
  change (n+1) * twice c r T ≤ (n+1) * u + 2 * twice c r T at sum
  rw [Nat.add_mul,Nat.one_mul] at sum
  omega

def SmallCaps (c : Coloring 25) (r : Color) : Prop :=
  (∀ T : Finset V25, #T = 7 → twice c r T ≤ 32) ∧
  (∀ T : Finset V25, #T = 8 → twice c r T ≤ 38) ∧
  (∀ T : Finset V25, #T = 9 → twice c r T ≤ 46) ∧
  (∀ T : Finset V25, #T = 10 → twice c r T ≤ 52)

def allowance : ℕ → ℕ
  | 7 => 32
  | 8 => 38
  | 9 => 46
  | 10 => 52
  | 11 => 64
  | 12 => 77
  | 13 => 91
  | _ => 0
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem SmallCaps.upper (s : SmallCaps c r) (lo : 7 ≤ #T) (hi : #T ≤ 13) :
    twice c r T ≤ allowance #T := by
  obtain ⟨h7,h8,h9,h10⟩ := s
  have h11 (U : Finset V25) (h : #U = 11) : twice c r U ≤ 64 := by
    have := increase 10 52 h h10
    omega
  have h12 (U : Finset V25) (h : #U = 12) : twice c r U ≤ 77 := by
    have := increase 11 64 h h11
    omega
  have h13 (U : Finset V25) (h : #U = 13) : twice c r U ≤ 91 := by
    have := increase 12 77 h h12
    omega
  have e : #T = 7 ∨ #T = 8 ∨ #T = 9 ∨ #T = 10 ∨ #T = 11 ∨ #T = 12 ∨ #T = 13 := by omega
  rcases e with h|h|h|h|h|h|h <;> rw [h]
  · exact h7 _ h
  · exact h8 _ h
  · exact h9 _ h
  · exact h10 _ h
  · exact h11 _ h
  · exact h12 _ h
  · exact h13 _ h

end Erdos556.Seven
end

-- SevenBipFinish
section
namespace Erdos556.Seven
open Finset

private def works (a b x y : ℕ) : Prop :=
  12 ≤ a + b → a + x ≤ 9 → b + y ≤ 9 →
  (a + x = 9 → b + y = 9 → x ≠ 0 ∧ y ≠ 0) →
  let k := 25 - (a + b + x + y)
  10 * (x+y) + 2 * (k + (10 - (b+y)) * x + (10 - (a+x)) * y) +
    allowance k + 2 * a * b < 200

private instance (a b x y : ℕ) : Decidable (works a b x y) := by unfold works;infer_instance
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem table : ∀ a b x y : Fin 5, works (a.val+5) (b.val+5) x.val y.val := by
  decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem residual_calc {a b x y k : ℕ} (la : 5 ≤ a) (lb : 5 ≤ b) (sz : 12 ≤ a+b)
    (ua : a+x ≤ 9) (ub : b+y ≤ 9) (e : a+x = 9 → b+y = 9 → x ≠ 0 ∧ y ≠ 0)
    (total : k + (a+x) + (b+y) = 25) :
    10 * (x+y) + 2 * (k + (10 - (b+y)) * x + (10 - (a+x)) * y) +
      allowance k + 2 * a * b < 200 := by
  have h := table ⟨a-5,by omega⟩ ⟨b-5,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩
  change works (a-5+5) (b-5+5) x y at h
  rw [Nat.sub_add_cancel la,Nat.sub_add_cancel lb] at h
  rw [show k = 25 - (a+b+x+y) by omega]
  exact h sz ua ub e

end Erdos556.Seven
namespace Erdos556.Seven
open Finset
variable {c : Coloring 25} {A B T : Finset V25} {r : Color}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Missing.zero (s : Missing c r T) : twice c r T = 0 := by
  apply sum_eq_zero
  intro x hx
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨h,xy⟩ := mem_filter.mp hy
  exact s _ hx _ (mem_erase.mp h).2 (mem_erase.mp h).1.symm xy
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem cross_cap : cross c r A B ≤ #A * #B := by
  have h : (∑ x ∈ B, #(touch c r A x)) ≤ ∑ _ ∈ B, #A :=
    sum_le_sum fun _ _ => card_filter_le _ _
  rwa [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at h
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem off_bill (ma : Missing c r A) (mb : Missing c r B) (d : Disjoint A B) :
    twice c r univ ≤ bill c r (A ∪ B) (off A B) + 2 * #A * #B := by
  have sep : Disjoint (A ∪ B) (off A B) := disjoint_sdiff
  have eq : A ∪ B ∪ off A B = univ := union_sdiff_of_subset (subset_univ _)
  rw [← eq,twice_join sep,twice_join d,ma.zero,mb.zero,bill_eq,Nat.mul_assoc]
  have := cross_cap (c:=c) (r:=r) (A:=A) (B:=B)
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem Closed.dense_lt (s : Closed c r A B) (avoid : ¬HasMonoCycle c 7)
    (dense : 200 ≤ twice c r univ)
    (price : ∀ x ∈ off A B, #(touch c r (A ∪ B) x) ≤ 6) : #A ≤ 9 := by
  have ma := no_eleven avoid s.left
  by_contra! bad
  have hi := dense.trans (off_bill s.left s.right s.sep)
  exact (s.ten_budget avoid (by omega) price).not_ge hi
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem BipCore.impossible (s : BipCore c r A B) (avoid : ¬HasMonoCycle c 7)
    (sz : 12 ≤ #A + #B) (dense : 200 ≤ twice c r univ)
    (charge : ∀ H ⊆ off A B, bill c r (A ∪ B) H ≤ 10 * #H)
    (caps : SmallCaps c r) : False := by
  let D := grow c r A B
  let W := grow c r B A
  let X := heavy c r A B
  let Y := heavy c r B A
  let H := X ∪ Y
  let T := off D W
  have sc : Closed c r D W := s.grow_closed avoid
  have ca : #D = #A + #X := grow_card
  have cb : #W = #B + #Y := grow_card
  have lo := s.lower
  have da : #D ≤ 9 := sc.dense_lt avoid dense (fun _ h => outside_six s avoid h)
  have wb : #W ≤ 9 := sc.swap.dense_lt avoid dense (fun _ h => outside_six s.swap avoid h)
  have total : #T + #D + #W = 25 := off_size sc.sep
  have pair : #A + #X = 9 → #B + #Y = 9 → #X ≠ 0 ∧ #Y ≠ 0 := by
    intro a b
    by_contra h
    push Not at h
    have or : #X = 0 ∨ #Y = 0 := by omega
    have fork : Separated c r D W := new_sep s avoid or
    have low := dense.trans (off_bill sc.left sc.right sc.sep)
    exact (sc.nine_budget avoid fork (by omega) (by omega)).not_ge low
  have ext : H ⊆ off A B := union_subset heavy_sub (fun _ h => off_flip (heavy_sub h))
  have eq : A ∪ B ∪ H = D ∪ W := by
    unfold H D W X Y grow
    ac_rfl
  have sub : Disjoint (A ∪ B) H :=
    disjoint_left.mpr (fun _ h ht => (mem_sdiff.mp (ext ht)).2 h)
  have dj : Disjoint H T := by
    unfold T off
    rw [← eq]
    exact disjoint_left.mpr (fun _ h ht => (mem_sdiff.mp ht).2 (mem_union_right _ h))
  have extEq : off A B = H ∪ T := by
    ext x
    constructor
    · intro hx
      by_cases m : x ∈ H
      · exact mem_union_left _ m
      apply mem_union_right
      apply mem_sdiff.mpr
      rw [← eq]
      exact ⟨mem_univ _,fun h => (mem_union.mp h).elim (mem_sdiff.mp hx).2 m⟩
    · intro hx
      exact (mem_union.mp hx).elim (fun h => ext h) (fun h => far h)
  have surplusBound := dense.trans (off_bill s.left s.right s.sep)
  rw [extEq,bill_split dj sub,eq] at surplusBound
  have ch := charge H ext
  have hc : #H = #X + #Y := card_union_of_disjoint (s.close avoid).heavy_sep
  rw [hc] at ch
  have bd : cross c r (D ∪ W) T ≤ #T + (10 - #W) * #X + (10 - #D) * #Y :=
    outside_sum s avoid
  rw [ca,cb] at bd total
  have cap := caps.upper (T:=T) (by omega) (by omega)
  have num := residual_calc lo.1 lo.2 sz (by omega) (by omega) pair total
  omega

end Erdos556.Seven

namespace Erdos556.SevenAlt.Peel
open Finset Seven
variable {c : Coloring 25} {r : Color} {U A B : Finset T}
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem twice_eq : mass c r U = twice c r U :=
  sum_congr rfl (fun x _ => erased_count x)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem bip_degree (ma : Missing c r A) (d : Disjoint A B)
    {x : T} (hx : x ∈ A) : count c r (A ∪ B) x = #(touch c r B x) := by
  rw [erased_count]
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨h,xy⟩ := mem_filter.mp hy
    obtain ⟨ne,m⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨(mem_union.mp m).resolve_left
      (fun h => ma x hx y h ne.symm xy),xy⟩
  intro hy
  obtain ⟨m,xy⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨(fun e => disjoint_left.mp d hx (e ▸ m)),
    mem_union_right _ m⟩,xy⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem stop12 {a b : ℕ} (sz : a+b = 12) (edge : 35 ≤ a*b) :
    b ≤ 7 ∧ b * (a-1) ≤ 30 := by
  have ar : ∀ i j : Fin 13, i.val + j.val = 12 → 35 ≤ i.val * j.val →
      j.val ≤ 7 ∧ j.val * (i.val-1) ≤ 30 := by decide
  exact ar ⟨a,by omega⟩ ⟨b,by omega⟩ sz edge
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem rows (avoid : ¬HasMonoCycle c 7) (d : Disjoint A B)
    (ma : Missing c r A) (mb : Missing c r B)
    (n : 10 * #(A ∪ B) ≤ mass c r (A ∪ B) + 50)
    (t : #(A ∪ B) = 12 ∨ ∀ x ∈ A ∪ B, 6 ≤ count c r (A ∪ B) x)
    (x : T) (hx : x ∈ A) :
    5 ≤ #(touch c r B x) ∧ #B + 2 ≤ 2 * #(touch c r B x) := by
  rcases t with sz|high
  · rw [sz,twice_eq,twice_join d,ma.zero,mb.zero] at n
    have lb : 35 ≤ cross c r A B := by omega
    rw [card_union_of_disjoint d] at sz
    obtain ⟨small,bound⟩ := stop12 sz (lb.trans cross_cap)
    have eq : cross c r A B = #(touch c r B x) + cross c r B (A.erase x) := by
      rw [cross_flip]
      unfold cross
      exact (add_sum_erase A _ hx).symm
    have h := cross_cap (A:=B) (B:=A.erase x) (c:=c) (r:=r)
    rw [card_erase_of_mem hx] at h
    omega
  have h := high x (mem_union_left _ hx)
  rw [bip_degree ma d hx] at h
  have := no_eleven avoid mb
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem not_bip_of_caps (avoid : ¬HasMonoCycle c 7)
    (dense : 200 ≤ mass c r univ) (bound : Bound c r U) (m : 12 ≤ #U)
    (n : 10 * #U ≤ mass c r U + 50) (t : #U = 12 ∨ ∀ x ∈ U, 6 ≤ count c r U x)
    (caps : SmallCaps c r) : ¬Split (coreGraph c r U) := by
  intro sp
  obtain ⟨A,B,eq,sep,ma,mb⟩ := split_blocks sp
  subst U
  have ma : Missing c r A := ma
  have mb : Missing c r B := mb
  have p := rows avoid sep ma mb n t
  rw [union_comm A B] at n t
  have q := rows avoid sep.symm mb ma n t
  rw [card_union_of_disjoint sep] at m
  have s : BipCore c r A B :=
    ⟨ma,mb,sep,fun x h => (p x h).1,fun x h => (q x h).1,
      fun x h => (p x h).2,fun x h => (q x h).2,
      card_pos.mp (by have := no_eleven avoid mb;omega)⟩
  rw [twice_eq] at dense
  exact s.impossible avoid m dense (fun H sub => subset_budget bound H sub) caps

end Erdos556.SevenAlt.Peel
namespace Erdos556.Seven
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in
theorem small_caps {c : Coloring 25} {r : Color} (avoid : ¬HasMonoCycle c 7) :
    SmallCaps c r :=
  ⟨fun T => (SevenExtremal.colourCap (r:=r) avoid T).1,
    fun T h => ((SevenExtremal.colourCap (r:=r) avoid T).2.1 h).trans (by decide),
    fun T h => ((SevenExtremal.colourCap (r:=r) avoid T).2.2.1 h).trans (by decide),
    fun T => (SevenExtremal.colourCap (r:=r) avoid T).2.2.2⟩
end Erdos556.Seven
namespace Erdos556.SevenAlt.Peel
open Finset Seven
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem not_bip {c : Coloring 25} {r : Color} {U : Finset T}
    (avoid : ¬HasMonoCycle c 7)
    (dense : 200 ≤ mass c r univ) (bound : Bound c r U) (m : 12 ≤ #U)
    (n : 10 * #U ≤ mass c r U + 50) (t : #U = 12 ∨ ∀ x ∈ U, 6 ≤ count c r U x) :
    ¬Split (coreGraph c r U) :=
  not_bip_of_caps avoid dense bound m n t (small_caps avoid)

end Erdos556.SevenAlt.Peel
end

-- SevenComplete
section
namespace Erdos556.SevenAlt
open Finset SimpleGraph
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem six_split {α : Type} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
    (small : Fintype.card α ≤ 25) (deg : SixMin G) (seven : ¬ Ring G 7) : Split G := by
  have no : ¬ Nonempty (Quad G) := fun ⟨q⟩ => seven (Quad.seven_of_quad small deg q)
  have cap := fun u v => no_three_book small deg seven no (a:=u) (b:=v)
  apply dense_split small _ seven deg
  intro tri
  exact no_two_book small deg seven no cap (Zone.diamond_of_triangle small deg seven tri)
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem allEdges {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] : Levels.edges G univ = #G.edgeFinset := by
  have eq : (∑ x, Six.d G univ x) = ∑ x, G.degree x := by
    apply sum_congr rfl
    intro x _
    rw [← card_neighborFinset_eq_degree]
    unfold Six.d Six.N
    congr 1
    ext y
    simp
  rw [Levels.hand, sum_degrees_eq_twice_card_edges] at eq
  omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

private theorem twelve_split {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (size : Fintype.card α = 12) (dense : 35 ≤ #G.edgeFinset)
    (seven : ¬ Ring G 7) : Split G := by
  have avoid : ¬Levels.Occurs G univ 7 := by
    rintro ⟨f,fi,_,e⟩
    exact seven ⟨f,fi,e⟩
  obtain ⟨side,h⟩ := SevenExtremal.terminal G (S:=univ) (by rw [card_univ,size]) (by rw [allEdges]; exact dense) avoid
  exact ⟨side,fun x y => h x (mem_univ _) y (mem_univ _)⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 16384 in

theorem ramsey_seven : RamseyCycle 7 25 := by
  intro c
  by_contra avoid
  obtain ⟨r,U,d,b,m,n,t,seven,cases⟩ := Peel.residual c avoid
  apply Peel.not_bip avoid d b m n t
  rcases cases with bip | ⟨_,size,high⟩ | ⟨_,_,deg,_⟩
  · exact bip
  · exact twelve_split (Peel.coreGraph c r U) ((Fintype.card_coe U).trans size) high seven
  have small : Fintype.card ↥U ≤ 25 := by
    rw [Fintype.card_coe]
    exact (card_le_univ U).trans (by simp)
  exact six_split small deg seven

end Erdos556.SevenAlt
end
end

theorem result : (∀ c : Fin 25 → Fin 25 → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin 7 → Fin 25) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 7, Nat.mod_lt _ (by decide)⟩) = k) →
    ∀ (r : Fin 3) (A : Finset (Fin 25)),
      (∀ a ∈ A, ∀ b ∈ A, a ≠ b → c a b ≠ r) → A.card ≤ 10) →
  ∀ c : Fin 25 → Fin 25 → Fin 3, (∀ x y, c x y = c y x) →
    ∃ (f : Fin 7 → Fin 25) (k : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val + 1) % 7, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) = k := by
  intro small c sy
  have h : Erdos556.Seven.SmallSide := by
    intro d r A avoid miss
    apply small d.color d.symm _ r A miss
    rintro ⟨f,k,hf,e⟩
    exact avoid ⟨f,k,fun _ _ h => hf h,e⟩
  letI : Fact Erdos556.Seven.SmallSide := ⟨h⟩
  obtain ⟨f,k,hf,e⟩ := Erdos556.SevenAlt.ramsey_seven ⟨c,sy⟩
  exact ⟨f,k,fun {_ _} h => hf _ _ h,e⟩

end Heptagon

theorem OMA.solution : OMA.R_oeis_a389335_R2_H2_R1.H2 := Heptagon.result
