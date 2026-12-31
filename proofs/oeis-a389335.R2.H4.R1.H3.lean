import OMAReductions.R_oeis_a389335_R2_H4_R1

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

def SideStructure : Prop :=
  ∀ m k : ℕ, 4 ≤ k → ∀ c : Fin m → Fin m → Fin 3, (∀ i j, c i j = c j i) →
    (¬ ∃ (f : Fin (2*k+1) → Fin m) (r : Fin 3), Function.Injective f ∧
      ∀ i, c (f i) (f ⟨(i.val+1)%(2*k+1), Nat.mod_lt _ (by omega)⟩) = r) →
    ∀ g : Fin 3, ∀ S : List (Fin m), S.Nodup → (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y ≠ g) →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 →
    ∃ (r b : Fin 3) (u : Fin m) (A B : List (Fin m)),
      r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → c i j = r) ∧ (∀ i ∈ B, ∀ j ∈ B, i ≠ j → c i j = r) ∧
      ∀ i ∈ A, ∀ j ∈ B, c i j = b

def EarlyCap : Prop :=
  ∀ k m : ℕ, 4 ≤ k → k ≤ 9 → m = 8*k+1 →
    ∀ G : SimpleGraph (Fin m), ∀ [DecidableRel G.Adj],
    let e := fun S : Finset (Fin m) => (∑ i ∈ S, (S.filter (G.Adj i)).card) / 2
    let cyc := fun (S : Finset (Fin m)) (n : ℕ) => ∃ f : Fin n → Fin m, Function.Injective f ∧
      (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f ⟨(i.val+1)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    ¬cyc Finset.univ (2*k+1) →
    (∀ B : Finset (Fin m), (5 ≤ k ∧ k ≤ 7 → B.card ≤ 8*k-7) →
      (¬∃ n, 3 ≤ n ∧ n%2=1 ∧ cyc B n) → e B ≤ k*B.card) →
    e Finset.univ ≤ k*m + (if k=4 then 43 else if k=5 then 64 else
      if k=6 then 87 else if k=7 then 106 else if k=8 then 156 else 179)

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
theorem Coloring.symmetric {m : Nat} (c : Coloring m) (x y : Vertex m) :
    c.color x y = c.color y x :=
  c.symm x y
variable {n : Nat}
theorem next_val_of_lt {i : Fin n} (h : i.val + 1 < n) :
    (next i).val = i.val + 1 :=
  Nat.mod_eq_of_lt h
theorem next_val_of_last {i : Fin n} (h : i.val + 1 = n) :
    (next i).val = 0 := by
  change (i.val + 1) % n = 0
  rw [h, Nat.mod_self]
theorem next_ne_self (hn : 2 ≤ n) (i : Fin n) : next i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  by_cases hi : i.val + 1 < n
  · rw [next_val_of_lt hi] at he
    omega
  · have hl : i.val + 1 = n := by omega
    rw [next_val_of_last hl] at he
    omega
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
theorem next_eq_add_one (hn : 2 ≤ n) [NeZero n] (i : Fin n) : next i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n from hn)]
  rfl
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
lemma links_reverse (l : List V) : links P.e l.reverse = links P.e l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons, links_snoc, ih, List.getLast?_reverse, links, add_comm]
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
lemma split_value (a b : List V) (v : V) :
    value P (a.reverse ++ v :: b) = wing P v a + wing P v b := by
  unfold value wing
  rw [links_split, links_reverse, List.getLast?_reverse, links.eq_2 P.e v b]
  have h : term P.b (a.reverse ++ v :: b).head? = P.b (a.getLast?.getD v) := by
    rw [List.head?_append, List.head?_reverse]; cases a.getLast? <;> rfl
  have k : term P.b (a.reverse ++ v :: b).getLast? = P.b (b.getLast?.getD v) := by
    simp [List.getLast?_append, List.getLast?_cons, term]
  rw [h,k]; omega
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

-- ColourCount
section
namespace Erdos556
variable {m B : Nat}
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
theorem sum_cross_weighted (L R : Finset V) (w : V → ℕ) :
    ∑ x ∈ L, ∑ y ∈ N G R x, w y = ∑ y ∈ R, d G L y * w y := by
  simp only [N, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  change _ = (L.filter (G.Adj y)).card * w y
  rw [← smul_eq_mul, ← sum_const, sum_filter]
  exact sum_congr rfl fun x _ => if_congr (G.adj_comm _ _) rfl rfl
theorem sum_cross (L R : Finset V) :
    ∑ x ∈ L, d G R x = ∑ y ∈ R, d G L y := by
  simpa [d] using sum_cross_weighted G L R (fun _ => 1)
theorem five_free {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {v : V}
    (hv : v ∈ U) (h : NoSix G U) : NoFive G (N G U v) := by
  intro a ha b hb c hc d hd e he nd ab bc cd de
  simp only [N, mem_filter] at ha hb hc hd he
  refine h v hv a ha.1 b hb.1 c hc.1 d hd.1 e he.1 ?_ ha.2 ab bc cd de he.2.symm
  exact List.nodup_cons.mpr ⟨by simp [ha.2.ne, hb.2.ne, hc.2.ne, hd.2.ne, he.2.ne], nd⟩
variable [DecidableEq V]
theorem d_union (L R : Finset V) (x : V) (h : Disjoint L R) :
    d G (L ∪ R) x = d G L x + d G R x := by
  unfold d N
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)
theorem d_cut (U T : Finset V) (x : V) (h : T ⊆ U) :
    d G U x = d G (U \ T) x + d G T x := by
  rw [← d_union _ _ _ _ disjoint_sdiff.symm, sdiff_union_of_subset h]
theorem degrees_cut (G : SimpleGraph V) [DecidableRel G.Adj] (U T : Finset V) (h : T ⊆ U) :
    ∑ x ∈ U, d G U x = ∑ x ∈ U \ T, d G (U \ T) x + ∑ x ∈ T, d G T x +
      2 * ∑ x ∈ T, d G (U \ T) x := by
  rw [← sum_sdiff h]
  simp only [d_cut G U T _ h, sum_add_distrib]
  rw [sum_cross G (U \ T) T]
  omega
end Erdos556.Six
end

-- LevelsArithmetic
section
namespace Erdos556.Levels
def pairs (m : ℕ) : ℕ := m * (m - 1) / 2
def allTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n + 1 => f (n + 1) && allTo f n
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
end Erdos556.Levels
end

-- LevelsGraph
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def edges (U : Finset V) := (∑ x ∈ U, d G U x) / 2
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
theorem split_edges {U Q : Finset V} (hq : Q ⊆ U) :
    edges G U = edges G (U \ Q) + edges G Q + ∑ x ∈ Q, d G (U \ Q) x := by
  have he := degrees_cut G U Q hq
  rw [hand, hand, hand] at he
  omega
theorem split_d {U Q : Finset V} (hq : Q ⊆ U) (x : V) :
    d G U x = d G Q x + d G (U \ Q) x := by
  have h : N G U x = N G Q x ∪ N G (U \ Q) x := by
    simp only [N,← filter_union,union_sdiff_of_subset hq]
  unfold d
  rw [h]; apply card_union_of_disjoint; exact disjoint_sdiff.mono (filter_subset ..) (filter_subset ..)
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
end Erdos556.Levels
end

-- EvenFinite
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def Occurs (S : Finset V) (n : Nat) : Prop :=
  ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ∈ S) ∧ ∀ i, G.Adj (f i) (f (next i))
end Erdos556.Levels
end

-- LevelsPair
section
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)
    {S C : Finset V} {l : Nat}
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
lemma ofAdd [NeZero l] (i j : ℕ) : Fin.ofNat l (i+j) = Fin.ofNat l i + Fin.ofNat l j := by
  apply Fin.ext
  change (i+j)%l = (i%l + j%l)%l
  exact Nat.add_mod _ _ _
lemma ofSucc [NeZero l] (_hl : 2 ≤ l) (i : ℕ) : Fin.ofNat l (i+1) = Fin.ofNat l i + 1 :=
  ofAdd i 1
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
lemma zero_first (w : ℕ → ℕ) (cap : (∑ i ∈ range (l+1), w i) ≤ l)
    (pair : ∀ i, i < l → 2 ≤ w i + w (i+1)) : w 0 = 0 := by
  have e : (∑ _ ∈ range l, 2) ≤ ∑ i ∈ range l, (w i + w (i+1)) :=
    sum_le_sum fun i hi => pair i (mem_range.mp hi)
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib] at e
  have e1 := sum_range_succ w l
  have e2 := sum_range_succ' w l
  omega
lemma sum_list {A : Type} (p : List A) (w : A → ℕ) (y : ℕ → A)
    (hy : ∀ i, (h : i < p.length) → y i = p[i]) :
    (p.map w).sum = ∑ i ∈ range p.length, w (y i) := by
  induction p generalizing y with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, sum_range_succ']
    have head : y 0 = a := hy 0 (by simp)
    rw [head, ih (fun i => y (i+1)) (fun i hi => hy (i+1) (by simpa)), Nat.add_comm]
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
omit [DecidableEq V] in
lemma degree_in (T : Finset V) (x : ↥T) :
    (G.induce (T : Set V)).degree x = d G T x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]
  change (∑ y : ↥T, if G.Adj x.val y.val then 1 else 0) = _
  rw [Finset.sum_coe_sort T (fun y => if G.Adj x.val y then 1 else 0)]
  exact (Finset.card_filter (G.Adj x.val) T).symm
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

-- EvenDeletion
section
namespace Erdos556.EvenCore
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C : Finset V} {T l : ℕ}
def tight (S : Finset V) (T : ℕ) : Prop :=
  S.Nonempty ∧ T * #S ≤ 6 * edges G S ∧
    ∀ U : Finset V, U ⊂ S → U.Nonempty → 6 * edges G U < T * #U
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
lemma peel {U X : Finset V} (sub : X ⊆ U) :
    edges G U ≤ edges G (U \ X) + ∑ x ∈ X, d G U x := by
  rw [split_edges G sub]
  have sp : (∑ x ∈ X, d G U x) = ∑ x ∈ X, (d G X x + d G (U \ X) x) :=
    sum_congr rfl (fun x _ => split_d G sub x)
  rw [sp,sum_add_distrib,hand]
  omega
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

-- OddRepair
section
namespace Erdos556.Repair
variable {m : Nat} {c : Coloring m} {r : Color}
variable {C X A B : List (Vertex m)} {x : Vertex m}
variable {F : List (List (Vertex m))}
def ValidChunk (c : Coloring m) (r : Color) (C A : List (Vertex m)) : Prop :=
  ∃ h : A ≠ [], A.head h ∈ C ∧ A.getLast h ∈ C ∧
    A.IsChain (fun a b => c.color a b = r)
private theorem distinctReps (f : List (Vertex m) → Vertex m)
    (h : F.flatten.Nodup) (hf : ∀ A ∈ F, f A ∈ A) : (F.map f).Nodup := by
  induction F with
  | nil => simp
  | cons A F ih =>
    rw [List.flatten_cons,List.nodup_append] at h
    simp only [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2.1 (fun B hb => hf B (by simp [hb]))⟩
    intro he
    obtain ⟨B,hB,e⟩ := List.mem_map.mp he
    exact h.2.2 _ (hf A (by simp)) _
      (List.mem_flatten.mpr ⟨B,hB,hf B (by simp [hB])⟩) e.symm
private theorem chooseChunk (f : List (Vertex m) → Vertex m)
    (hn : F.flatten.Nodup) (hf : ∀ A ∈ F, f A ∈ A ∧ f A ∈ C)
    {N : List (Vertex m)} (nd : N.Nodup) (ns : N ⊆ C)
    (size : C.length < F.length + N.length) :
    ∃ A G, F.Perm (A :: G) ∧ f A ∈ N := by
  by_contra! h
  have dis : ∀ a ∈ F.map f, ∀ b ∈ N, a ≠ b := by
    intro a ha b hb e
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    exact h A _ (List.perm_cons_erase hA) (e.symm ▸ hb)
  have hd := List.nodup_append.mpr
    ⟨distinctReps f hn (fun A hA => (hf A hA).1), nd, dis⟩
  have ss : F.map f ⊆ C := by
    intro a ha
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp ha
    exact (hf A hA).2
  have le := hd.length_le_of_subset (List.append_subset.mpr ⟨ss,ns⟩)
  simp only [List.length_append,List.length_map] at le
  omega
private theorem mergeChunk (ha : ValidChunk c r C A) (hb : ValidChunk c r C B)
    (left : c.color x (A.getLast?.getD x) = r)
    (right : c.color x (B.head?.getD x) = r) :
    ValidChunk c r C (A ++ x :: B) := by
  obtain ⟨na,fa,_,ca⟩ := ha
  obtain ⟨nb,_,lb,cb⟩ := hb
  have nx : x :: B ≠ [] := by simp
  refine ⟨by simp,by rw [List.head_append_of_ne_nil na]; exact fa,
    by rw [List.getLast_append_of_ne_nil _ nx,List.getLast_cons nb]; exact lb,?_⟩
  refine List.isChain_append.mpr ⟨ca,List.isChain_cons.mpr ⟨?_,cb⟩,?_⟩
  · simpa [List.head?_eq_some_head nb] using right
  · simp only [List.getLast?_eq_some_getLast na,Option.getD_some] at left
    simpa [List.getLast?_eq_some_getLast na] using (c.symmetric _ x).trans left
theorem insertOutsiders
    (nd : (X ++ C).Nodup)
    (near : ∀ x ∈ X, ∃ N : List (Vertex m), N.Nodup ∧ N ⊆ C ∧
      X.length + 1 ≤ N.length ∧ ∀ a ∈ N, c.color x a = r) :
    ∃ F : List (List (Vertex m)), F.flatten.Perm (X ++ C) ∧
      F.length + X.length = C.length ∧ ∀ A ∈ F, ValidChunk c r C A := by
  induction X with
  | nil =>
    refine ⟨C.map (fun a => [a]),?_,by simp,?_⟩
    · have e : (C.map fun a => [a]).flatten = C := by
        clear nd near
        induction C with
        | nil => rfl
        | cons a C ih => simp [ih]
      rw [e,List.nil_append]
    · intro A hA
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hA
      exact ⟨by simp, by simpa, by simpa, by simp⟩
  | cons x X ih =>
    rw [List.cons_append,List.nodup_cons] at nd
    obtain ⟨F,perm,len,valid⟩ := ih nd.2 (by
      intro z hz
      obtain ⟨N,d,s,n,col⟩ := near z (List.mem_cons_of_mem _ hz)
      exact ⟨N,d,s,by simp only [List.length_cons] at n; omega,col⟩)
    obtain ⟨N,ndN,sub,nlen,col⟩ := near x (by simp)
    rw [List.length_cons] at nlen
    have ndF := perm.symm.nodup nd.2
    obtain ⟨A,G,p,qa⟩ := chooseChunk (fun L => L.getLast?.getD x) ndF (by
      intro L hL
      obtain ⟨ne,_,last,_⟩ := valid L hL
      simpa [List.getLast?_eq_some_getLast ne] using And.intro (List.getLast_mem ne) last)
      ndN sub (by omega)
    have ndG : G.flatten.Nodup :=
      (List.nodup_append.mp (List.flatten_cons ▸ (p.flatten.nodup ndF))).2.1
    have validG : ∀ A ∈ G, ValidChunk c r C A :=
      fun D hd => valid D (p.mem_iff.mpr (List.mem_cons_of_mem _ hd))
    have lg := p.length_eq
    rw [List.length_cons] at lg
    obtain ⟨B,H,q,qb⟩ := chooseChunk (fun L => L.head?.getD x) ndG (by
      intro L hL
      obtain ⟨ne,first,_,_⟩ := validG L hL
      simpa [List.head?_eq_some_head ne] using And.intro (List.head_mem ne) first)
      ndN sub (by omega)
    have lh := q.length_eq
    rw [List.length_cons] at lh
    refine ⟨(A ++ x :: B) :: H,?_,by simp only [List.length_cons]; omega,?_⟩
    · have via := (p.trans (q.cons A)).flatten.symm.trans perm
      simp only [List.flatten_cons] at via ⊢
      rw [List.append_assoc,List.cons_append,List.cons_append]
      exact List.perm_middle.trans (via.cons x)
    · intro D hD
      rcases List.mem_cons.mp hD with e | h
      · subst D
        exact mergeChunk (valid A (p.mem_iff.mpr (by simp)))
          (validG B (q.mem_iff.mpr (by simp))) (col _ qa) (col _ qb)
      · exact validG D (q.mem_iff.mpr (List.mem_cons_of_mem _ h))
theorem joinChunks
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (nd : F.flatten.Nodup) (nf : F ≠ [])
    (valid : ∀ A ∈ F, ValidChunk c r C A) :
    ValidChunk c r C F.flatten := by
  induction F with
  | nil => contradiction
  | cons A F ih =>
    have ha := valid A (by simp)
    rw [List.flatten_cons] at nd ⊢
    by_cases e : F = []
    · simpa [e] using ha
    obtain ⟨na,fa,la,ca⟩ := ha
    obtain ⟨_,ndF,dis⟩ := List.nodup_append.mp nd
    obtain ⟨nb,fb,lb,cb⟩ := ih ndF e (fun B hb => valid B (List.mem_cons_of_mem _ hb))
    refine ⟨by simp [na],by rw [List.head_append_of_ne_nil na]; exact fa,
      by rw [List.getLast_append_of_ne_nil _ nb]; exact lb,?_⟩
    refine List.isChain_append.mpr ⟨ca,cb,?_⟩
    simpa [List.getLast?_eq_some_getLast na,List.head?_eq_some_head nb] using
      clique _ la _ fb (dis _ (List.getLast_mem na) _ (List.head_mem nb))
theorem closeChunk
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (nd : A.Nodup) (len : 2 ≤ A.length) (valid : ValidChunk c r C A) :
    HasMonoCycle c A.length := by
  obtain ⟨ne,first,last,chain⟩ := valid
  refine ⟨fun i => A[i.val],r,fun i j e => Fin.ext ((List.getElem_inj nd).mp e),?_⟩
  intro i
  change c.color A[i.val] A[(next i).val] = r
  by_cases h : i.val + 1 < A.length
  · simp only [next_val_of_lt h]
    exact List.isChain_iff_getElem.mp chain _ h
  · have hi : i.val = A.length - 1 := by omega
    have he : (next i).val = 0 := next_val_of_last (by omega)
    have memlast : A[i.val] ∈ C := by
      rw [List.getLast_eq_getElem] at last
      simpa only [hi] using last
    have memfirst : A[(next i).val] ∈ C := by
      rw [List.head_eq_getElem] at first
      simpa only [he] using first
    exact clique _ memlast _ memfirst (fun eq =>
      (next_ne_self len i) (Fin.ext ((List.getElem_inj nd).mp eq.symm)))
theorem repairedInsertion {k d : Nat} (hk : 1 ≤ k)
    (size : C.length + d = 2*k) (count : X.length = d+1)
    (nd : (X ++ C).Nodup)
    (clique : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → c.color a b = r)
    (near : ∀ x ∈ X, ∃ N : List (Vertex m), N.Nodup ∧ N ⊆ C ∧
      d + 2 ≤ N.length ∧ ∀ a ∈ N, c.color x a = r) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨F,p,_,v⟩ := insertOutsiders nd (c := c) (r := r) (by
    rw [count]; exact near)
  have eq : F.flatten.length = 2*k+1 := by
    rw [p.length_eq,List.length_append]
    omega
  have ne : F ≠ [] := by
    intro e
    simp [e] at eq
  have good := joinChunks clique (p.symm.nodup nd) ne v
  rw [← eq]
  exact closeChunk clique (p.symm.nodup nd) (by omega) good
end Erdos556.Repair
end

-- Alternating
section
namespace Erdos556.Repair
variable {m k : Nat} {c : Coloring m} {blue : Color}
variable {a b : Nat → Vertex m} {x u : Vertex m}
theorem alternatingClosure (hk : 2 ≤ k)
    (ha : ∀ i j, i < k-1 → j < k-1 → a i = a j → i = j)
    (hb : ∀ i j, i < k → j < k → b i = b j → i = j)
    (hab : ∀ i j, i < k-1 → j < k → a i ≠ b j ∧ c.color (a i) (b j) = blue)
    (haout : ∀ i, i < k-1 → a i ≠ x ∧ a i ≠ u)
    (hbout : ∀ j, j < k → b j ≠ x ∧ b j ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    (first : c.color u (b 0) = blue) (last : c.color (b (k-1)) x = blue) :
    HasMonoCycle c (2*k+1) := by
  let f : Nat → Vertex m := fun i =>
    if i = 2*k then u else if i = 2*k-1 then x else
    if i%2 = 0 then b (i/2) else a (i/2)
  have inj : ∀ i j, i ≤ 2*k → j ≤ 2*k → f i = f j → i = j := by
    intro i j hi hj he
    have oi : i/2 < k-1 → a (i/2) ≠ x ∧ a (i/2) ≠ u := haout _
    have oj : j/2 < k-1 → a (j/2) ≠ x ∧ a (j/2) ≠ u := haout _
    have pi := hbout (i/2)
    have pj := hbout (j/2)
    have ca := ha (i/2) (j/2)
    have cb := hb (i/2) (j/2)
    have dij := hab (i/2) (j/2)
    have dji := hab (j/2) (i/2)
    unfold f at he
    split at he <;> split at he <;> try grind
  refine ⟨fun i => f i.val, blue, fun i j h => Fin.ext (inj i j (by omega) (by omega) h), ?_⟩
  intro i
  change c.color (f i.val) (f (next i).val) = blue
  by_cases hi : i.val = 2*k
  · rw [next_val_of_last (by omega),hi]
    simpa [f,show 0 ≠ 2*k by omega,show 0 ≠ 2*k-1 by omega] using first
  rw [next_val_of_lt (by omega)]
  by_cases hx : i.val = 2*k-1
  · simpa [f,hx,show 2*k-1 ≠ 2*k by omega,show 2*k-1+1 = 2*k by omega] using cross
  by_cases hz : i.val = 2*k-2
  · simp only [f,if_neg hi,if_neg hx,if_neg (show i.val+1 ≠ 2*k by omega),
      if_pos (show i.val+1 = 2*k-1 by omega), if_pos (show i.val%2 = 0 by omega),
      show i.val/2 = k-1 by omega]
    exact last
  simp only [f, if_neg hi, if_neg hx, if_neg (show i.val+1 ≠ 2*k by omega),
    if_neg (show i.val+1 ≠ 2*k-1 by omega)]
  by_cases he : i.val%2 = 0
  · rw [if_pos he, if_neg (show (i.val+1)%2 ≠ 0 by omega),c.symmetric]
    exact (hab _ _ (by omega) (by omega)).2
  · rw [if_neg he, if_pos (show (i.val+1)%2 = 0 by omega)]
    exact (hab _ _ (by omega) (by omega)).2
def entry (L : List (Vertex m)) (fallback : Vertex m) (i : Nat) :=
  L[i]?.getD fallback
theorem entry_mem {L : List (Vertex m)} {i : Nat} (h : i < L.length) :
    entry L x i ∈ L := by
  simp only [entry,List.getElem?_eq_getElem h,Option.getD_some]
  exact List.getElem_mem h
theorem entry_inj {L : List (Vertex m)} (hd : L.Nodup)
    {i j : Nat} (hi : i < L.length) (hj : j < L.length)
    (he : entry L x i = entry L x j) : i = j := by
  apply (List.getElem?_inj hi hd).mp
  simp only [entry,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.getD_some] at he ⊢
  exact congrArg some he
theorem equalityObstruction (hk : 2 ≤ k)
    {A B : List (Vertex m)} (na : A.Nodup) (nb : B.Nodup)
    (sa : k-1 ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue)
    (ao : ∀ i ∈ A, i ≠ x ∧ i ≠ u)
    (bo : ∀ i ∈ B, i ≠ x ∧ i ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    {v w : Vertex m} (hv : v ∈ B) (hw : w ∈ B) (hne : v ≠ w)
    (first : c.color u v = blue) (last : c.color w x = blue) :
    HasMonoCycle c (2*k+1) := by
  have hw' : w ∈ B.erase v := (List.mem_erase_of_ne hne.symm).mpr hw
  let L := v :: (B.erase v).erase w
  have len : k-1 ≤ L.length := by
    simp only [L, List.length_cons,List.length_erase_of_mem hw',List.length_erase_of_mem hv]
    omega
  have nd : L.Nodup :=
    List.nodup_cons.mpr ⟨fun h => nb.not_mem_erase (List.mem_of_mem_erase h),
      (nb.erase v).erase w⟩
  have nw : w ∉ L := by
    simp only [L,List.mem_cons]
    exact fun h => h.elim hne.symm (nb.erase v).not_mem_erase
  let a := entry A x
  let b := fun i => if i = k-1 then w else entry L x i
  have am (i : Nat) (hi : i < k-1) : a i ∈ A := entry_mem (by omega)
  have bm (i : Nat) (hi : i < k) : b i ∈ B := by
    unfold b
    split
    · exact hw
    · have he : entry L x i ∈ L := entry_mem (by omega)
      rcases List.mem_cons.mp he with h|h
      · exact h ▸ hv
      · exact List.mem_of_mem_erase (List.mem_of_mem_erase h)
  have binj (i j : Nat) (hi : i < k) (hj : j < k) (e : b i = b j) : i = j := by
    unfold b at e
    split at e <;> split at e
    · omega
    · exact False.elim (nw (e.symm ▸ (entry_mem (x := x) (L := L) (i := j) (by omega))))
    · exact False.elim (nw (e ▸ (entry_mem (x := x) (L := L) (i := i) (by omega))))
    · exact entry_inj nd (by omega) (by omega) e
  refine alternatingClosure (a := a) (b := b) hk ?_ binj
    (fun i j hi hj => join _ (am i hi) _ (bm j hj))
    (fun i hi => ao _ (am i hi)) (fun i hi => bo _ (bm i hi)) hxu cross ?_ ?_
  · intro i j hi hj e
    exact entry_inj na (by omega) (by omega) e
  · simpa [b, show 0 ≠ k-1 by omega, entry,L] using first
  · simpa [b] using last
theorem repairedJoin (hk : 2 ≤ k)
    {A B : List (Vertex m)} (na : A.Nodup) (nb : B.Nodup)
    (sa : k-1 ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue)
    (ao : ∀ i ∈ A, i ≠ x ∧ i ≠ u)
    (bo : ∀ i ∈ B, i ≠ x ∧ i ≠ u)
    (hxu : x ≠ u) (cross : c.color x u = blue)
    (hu : ∃ v ∈ B, c.color u v = blue)
    (hx : ∃ w ∈ B, ∃ z ∈ B, w ≠ z ∧ c.color x w = blue ∧ c.color x z = blue) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨v,hv,h1⟩ := hu
  obtain ⟨w,hw,z,hz,hwz,h2,h3⟩ := hx
  by_cases he : v = w
  · subst v
    exact equalityObstruction hk na nb sa sb join ao bo hxu cross hw hz hwz h1
      ((c.symmetric z x).trans h3)
  · exact equalityObstruction hk na nb sa sb join ao bo hxu cross hv hw he h1
      ((c.symmetric w x).trans h2)
end Erdos556.Repair
end

-- RepairArithmetic
section
namespace Erdos556.Repair
theorem contactContradiction {k b m t g h σ : Nat}
    (_hk : 4 ≤ k) (total : m + t + b = 8 * k + 1)
    (hm : m ≤ 4 * k) (ht : t ≤ 4 * k)
    (small : b < (3 * k - σ) / 2) (cap : g + h ≤ k + σ)
    (left : 3 * k + 2 ≤ m → 2 * k ≤ g + 2 * (4 * k - m) + 1)
    (right : 3 * k + 2 ≤ t → 2 * k ≤ h + 2 * (4 * k - t) + 1) : False := by
  have budget : 2 * b + σ + 2 ≤ 3 * k := by omega
  by_cases lm : 3 * k + 2 ≤ m
  · have l := left lm
    by_cases rt : 3 * k + 2 ≤ t
    · have r := right rt
      omega
    · omega
  · have r := right (by omega)
    omega
end Erdos556.Repair
end

-- OddFamilies
section
namespace Erdos556.Repair
variable {m k : Nat} {c : Coloring m} {g r b : Color}
variable {A B S X : List (Vertex m)} {x u : Vertex m}
def contacts (c : Coloring m) (x : Vertex m) (r : Color) (A : List (Vertex m)) : Nat :=
  A.countP (fun a => decide (c.color x a = r))
def Clique (c : Coloring m) (r : Color) (A : List (Vertex m)) : Prop :=
  ∀ a ∈ A, ∀ z ∈ A, a ≠ z → c.color a z = r
theorem cliqueCycle (cl : Clique c r A) (nd : A.Nodup)
    {n : Nat} (hn : 2 ≤ n) (sn : n ≤ A.length) : HasMonoCycle c n := by
  refine ⟨fun i => A[i.val]'(by omega),r,
    fun _ _ e => Fin.ext ((List.getElem_inj nd).mp e),?_⟩
  intro i
  exact cl _ (List.getElem_mem _) _ (List.getElem_mem _)
    (fun e => next_ne_self hn i (Fin.ext ((List.getElem_inj nd).mp e.symm)))
private theorem twoContacts (nd : A.Nodup) (h : 2 ≤ contacts c x b A) :
    ∃ w ∈ A, ∃ z ∈ A, w ≠ z ∧ c.color x w = b ∧ c.color x z = b := by
  unfold contacts at h
  rw [List.countP_eq_length_filter] at h
  let p := fun a => decide (c.color x a = b)
  have aux : ∀ L : List (Vertex m), L.Nodup → 2 ≤ L.length →
      ∃ w ∈ L, ∃ z ∈ L, w ≠ z := by
    intro L d n
    refine ⟨L[0],List.getElem_mem _,L[1],List.getElem_mem _,?_⟩
    exact fun e => Nat.zero_ne_one ((List.getElem_inj d).mp e)
  obtain ⟨w,hw,z,hz,ne⟩ := aux _ (nd.filter p) h
  rw [List.mem_filter] at hw hz
  exact ⟨w,hw.1,z,hz.1,ne,of_decide_eq_true hw.2,of_decide_eq_true hz.2⟩
theorem bothBlue (hk : 2 ≤ k)
    (na : A.Nodup) (nb : B.Nodup) (sa : k ≤ A.length) (sb : k ≤ B.length)
    (join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = b)
    (xa : x ∉ A) (xb : x ∉ B)
    (ha : ∃ a ∈ A, c.color x a = b)
    (hb : ∃ y ∈ B, c.color x y = b) : HasMonoCycle c (2*k+1) := by
  obtain ⟨a,ma,ea⟩ := ha
  obtain ⟨y,my,ey⟩ := hb
  obtain ⟨z,mz,nz⟩ : ∃ z ∈ B, z ≠ y := by
    by_contra! bad
    have sub : B ⊆ [y] := by intro z hz; simp [bad z hz]
    have h := nb.length_le_of_subset sub
    simp at h
    omega
  refine equalityObstruction (x := x) (u := a) hk (na.erase a) nb ?_ sb
    (fun i hi j hj => join i (List.mem_of_mem_erase hi) j hj) ?_ ?_
    (fun e => xa (e.symm ▸ ma)) ea mz my nz (join a ma z mz).2
    ((c.symmetric y x).trans ey)
  · rw [List.length_erase_of_mem ma]; omega
  · intro i hi
    exact ⟨fun e => xa (e ▸ List.mem_of_mem_erase hi),
      fun e => na.not_mem_erase (e ▸ hi)⟩
  · intro j hj
    exact ⟨fun e => xb (e ▸ hj),(join a ma j hj).1.symm⟩
structure Restored (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m)) where
  red : Color
  blue : Color
  palette : ∀ e : Color, e = red ∨ e = blue ∨ e = g
  u : Vertex m
  A : List (Vertex m)
  B : List (Vertex m)
  order : S.Perm (u :: (A ++ B))
  nd : S.Nodup
  bigA : k ≤ A.length
  bigB : k ≤ B.length
  smallA : (u :: A).length ≤ 2*k
  smallB : B.length ≤ 2*k
  clA : Clique c red (u :: A)
  clB : Clique c red B
  join : ∀ i ∈ A, ∀ j ∈ B, i ≠ j ∧ c.color i j = blue
  side : ∀ j ∈ B, c.color u j = red ∨ c.color u j = blue
private theorem contactsBound (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g) :
    A.length ≤ contacts c x r A + contacts c x b A + contacts c x g A := by
  unfold contacts
  induction A with
  | nil => simp
  | cons a A ih =>
    simp only [List.length_cons,List.countP_cons,decide_eq_true_eq]
    rcases palette (c.color x a) with h|h|h <;> rw [if_pos h] <;> omega
private theorem contactZero (h : ¬ ∃ y ∈ A, c.color x y = b) :
    contacts c x b A = 0 := by
  apply List.countP_eq_zero.mpr
  exact fun y hy e => h ⟨y,hy,of_decide_eq_true e⟩
def Eligible (c : Coloring m) (r : Color) (k : Nat)
    (C : List (Vertex m)) (x : Vertex m) : Prop :=
  2*k - C.length + 2 ≤ contacts c x r C
def Restored.assignable (T : Restored c g k S) (x : Vertex m) : Prop :=
  Eligible c T.red k (T.u :: T.A) x ∨ Eligible c T.red k T.B x
theorem Restored.localFloor (T : Restored c g k S) (hk : 2 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (out : x ∉ S)
    (miss : ¬ T.assignable x) :
    2*k ≤ contacts c x g S + 2*(4*k-S.length) + 1 := by
  have nd := T.order.nodup T.nd
  rw [List.nodup_cons,List.nodup_append] at nd
  have na := nd.2.1
  have nb := nd.2.2.1
  have ho : x ∉ T.u :: (T.A ++ T.B) := fun h => out (T.order.mem_iff.mpr h)
  simp only [List.mem_cons,List.mem_append,not_or] at ho
  have leA := T.smallA
  rw [List.length_cons] at leA
  have leB := T.smallB
  have len := T.order.length_eq
  rw [List.length_cons,List.length_append] at len
  have cA := contactsBound (A := T.A) (c := c) (x := x) T.palette
  have cB := contactsBound (A := T.B) (c := c) (x := x) T.palette
  have hredA : contacts c x T.red T.A + (if c.color x T.u = T.red then 1 else 0)
      ≤ 2*k - (T.A.length+1) + 1 := by
    have h : ¬ Eligible c T.red k (T.u :: T.A) x := fun e => miss (.inl e)
    simp only [Eligible,List.length_cons,contacts,List.countP_cons,decide_eq_true_eq] at h
    unfold contacts
    omega
  have hredB : contacts c x T.red T.B ≤ 2*k - T.B.length + 1 := by
    have h : ¬ Eligible c T.red k T.B x := fun e => miss (.inr e)
    unfold Eligible at h
    omega
  have gr : contacts c x g S = contacts c x g T.A + contacts c x g T.B +
      (if c.color x T.u = g then 1 else 0) := by
    unfold contacts
    rw [T.order.countP_eq,List.countP_cons,List.countP_append]
    simp only [decide_eq_true_eq]
  by_cases hb : ∃ y ∈ T.B, c.color x y = T.blue
  · have ha : ¬ ∃ a ∈ T.A, c.color x a = T.blue :=
      fun h => avoid (bothBlue hk na nb T.bigA T.bigB T.join ho.2.1 ho.2.2 h hb)
    have zero := contactZero ha
    by_contra bad
    have full : T.B.length = 2*k := by omega
    have xu : c.color x T.u = T.blue := by
      rcases T.palette (c.color x T.u) with e|e|e
      · rw [if_pos e] at hredA; omega
      · exact e
      · rw [if_pos e] at gr; omega
    have ub : ∃ y ∈ T.B, c.color T.u y = T.blue := by
      by_contra! h
      have red : ∀ y ∈ T.B, c.color T.u y = T.red :=
        fun y hy => (T.side y hy).resolve_right (h y hy)
      have cl : Clique c T.red (T.u :: T.B) := by
        intro a ha z hz ne
        rcases List.mem_cons.mp ha with rfl|ha <;>
          rcases List.mem_cons.mp hz with rfl|hz
        · exact absurd rfl ne
        · exact red z hz
        · rw [c.symmetric]; exact red a ha
        · exact T.clB a ha z hz ne
      have d : (T.u :: T.B).Nodup :=
        List.nodup_cons.mpr ⟨fun h => nd.1 (List.mem_append_right _ h),nb⟩
      exact avoid (cliqueCycle cl d (by omega) (by simp [full]))
    have xb := twoContacts (c := c) (b := T.blue) (x := x) nb (by omega)
    have outs : ∀ z ∈ T.A ++ T.B, z ≠ x ∧ z ≠ T.u := by
      intro z hz
      exact ⟨fun e => out (T.order.mem_iff.mpr (List.mem_cons_of_mem _ (e ▸ hz))),
        fun e => nd.1 (e ▸ hz)⟩
    exact avoid (repairedJoin hk na nb (by have := T.bigA; omega) T.bigB T.join
      (fun i hi => outs i (List.mem_append_left _ hi))
      (fun j hj => outs j (List.mem_append_right _ hj)) ho.1 xu ub xb)
  · have zero := contactZero hb
    omega
theorem eligibleCapacity (hk : 1 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (size : A.length ≤ 2*k) (cl : Clique c r A)
    (nd : (X ++ A).Nodup) :
    X.countP (fun x => decide (2*k - A.length + 2 ≤ contacts c x r A)) ≤
      2*k - A.length := by
  let d := 2*k - A.length
  let p := fun x => decide (d + 2 ≤ contacts c x r A)
  change X.countP p ≤ d
  rw [List.countP_eq_length_filter]
  by_contra! h
  let Y := (X.filter p).take (d+1)
  have sub : ∀ y ∈ Y, y ∈ X ∧ p y = true :=
    fun _ hy => List.mem_filter.mp (List.mem_of_mem_take hy)
  obtain ⟨nx,na,dis⟩ := List.nodup_append.mp nd
  have dy : (Y ++ A).Nodup :=
    List.nodup_append.mpr ⟨(nx.filter p).sublist (List.take_sublist _ _),na,
      fun a ha => dis a (sub a ha).1⟩
  refine avoid (repairedInsertion (d := d) hk (by unfold d; omega)
    (by simp only [Y,List.length_take]; omega) dy cl ?_)
  intro x hx
  let q := fun y => decide (c.color x y = r)
  refine ⟨A.filter q,na.filter q,fun _ h => (List.mem_filter.mp h).1,?_,
    fun y hy => of_decide_eq_true (List.mem_filter.mp hy).2⟩
  have hr : d+2 ≤ contacts c x r A := of_decide_eq_true (sub x hx).2
  rwa [contacts,List.countP_eq_length_filter] at hr
private theorem countCover (p q s : Vertex m → Bool)
    (h : ∀ x ∈ X, p x = true → q x = true ∨ s x = true) :
    X.countP p ≤ X.countP q + X.countP s := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    simp only [List.countP_cons]
    split
    · rcases hx (by assumption) with e|e <;> rw [if_pos e] <;> omega
    · omega
def demand (c : Coloring m) (g : Color) (k : Nat) (S : List (Vertex m))
    (x : Vertex m) : Bool :=
  decide (3*k + 2 ≤ S.length ∧ contacts c x g S + 2*(4*k-S.length) + 1 < 2*k)
theorem sideCapacity (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : (X ++ S).Nodup)
    (structureOn : 3*k+2 ≤ S.length → Nonempty (Restored c g k S)) :
    X.countP (demand c g k S) ≤ 4*k - S.length := by
  by_cases h : 3*k+2 ≤ S.length
  · obtain ⟨T⟩ := structureOn h
    obtain ⟨nx,_,dis⟩ := List.nodup_append.mp nd
    have out : ∀ x ∈ X, x ∉ S := fun x hx hs => dis x hx x hs rfl
    have nd' : (X ++ (T.u :: T.A) ++ T.B).Nodup := by
      rw [List.append_assoc,List.cons_append]
      exact ((List.Perm.refl X).append T.order).nodup nd
    obtain ⟨da,db,disb⟩ := List.nodup_append.mp nd'
    have dxb := List.nodup_append.mpr
      ⟨nx,db,fun x hx => disb x (List.mem_append_left _ hx)⟩
    have ca := eligibleCapacity (by omega : 1 ≤ k) avoid T.smallA T.clA da
    have cb := eligibleCapacity (by omega : 1 ≤ k) avoid T.smallB T.clB dxb
    have cover := countCover (X := X) (demand c g k S)
      (fun x => decide (2*k-(T.u :: T.A).length+2 ≤ contacts c x T.red (T.u :: T.A)))
      (fun x => decide (2*k-T.B.length+2 ≤ contacts c x T.red T.B)) (by
        intro x hx e
        have lt := (of_decide_eq_true e).2
        have yes : T.assignable x := by
          by_contra no
          exact Nat.not_lt_of_ge (T.localFloor hk avoid (out x hx) no) lt
        simpa only [decide_eq_true_eq, Restored.assignable, Eligible] using yes)
    have len := T.order.length_eq
    rw [List.length_cons,List.length_append] at len
    have sa := T.smallA
    have sb := T.smallB
    have la : (T.u :: T.A).length = T.A.length + 1 := rfl
    omega
  · have z : X.countP (demand c g k S) = 0 := by
      apply List.countP_eq_zero.mpr
      exact fun x _ e => h (of_decide_eq_true e).1
    omega
theorem assignmentFloor {σ : Nat} (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (order : A.length + B.length + X.length = 8*k+1)
    (sa : A.length ≤ 4*k) (sb : B.length ≤ 4*k)
    (na : (X ++ A).Nodup) (nb : (X ++ B).Nodup)
    (left : 3*k+2 ≤ A.length → Nonempty (Restored c g k A))
    (right : 3*k+2 ≤ B.length → Nonempty (Restored c g k B))
    (cap : ∀ x ∈ X, contacts c x g A + contacts c x g B ≤ k+σ) :
    (3*k-σ)/2 ≤ X.length := by
  by_contra! bad
  have cover := countCover (X := X) (fun _ => true) (demand c g k A) (demand c g k B)
    (by
      intro x hx _
      by_contra! no
      simp only [demand, ne_eq, decide_eq_true_eq,not_and,not_lt] at no
      exact contactContradiction hk order sa sb bad (cap x hx) no.1 no.2)
  rw [List.countP_true] at cover
  have ca := sideCapacity (by omega : 2 ≤ k) avoid na left
  have cb := sideCapacity (by omega : 2 ≤ k) avoid nb right
  omega
def SideSplit (c : Coloring m) (g : Color) (S : List (Vertex m)) : Prop :=
  ∃ (r b : Color) (u : Vertex m) (A B : List (Vertex m)),
    r ≠ g ∧ b ≠ g ∧ r ≠ b ∧ S.Perm (u :: (A ++ B)) ∧
    Clique c r A ∧ Clique c r B ∧ ∀ i ∈ A, ∀ j ∈ B, c.color i j = b
def Free (c : Coloring m) (g : Color) (S : List (Vertex m)) : Prop :=
  ∀ a ∈ S, ∀ z ∈ S, a ≠ z → c.color a z ≠ g
def SideLaw (c : Coloring m) (g : Color) (k : Nat) : Prop :=
  ∀ S : List (Vertex m), S.Nodup → Free c g S →
    3*k+2 ≤ S.length → S.length ≤ 4*k+1 → SideSplit c g S
private theorem cliqueBound (hk : 1 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : A.Nodup) (cl : Clique c r A) : A.length ≤ 2*k := by
  by_contra! h
  exact avoid (cliqueCycle cl nd (by omega) h)
private theorem putBack (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S)
    (palette : ∀ e : Color, e = r ∨ e = b ∨ e = g)
    (p : S.Perm (u :: (A ++ B)))
    (ca : Clique c r A) (cb : Clique c r B)
    (join : ∀ i ∈ A, ∀ j ∈ B, c.color i j = b)
    (ba : k ≤ A.length) (bb : k ≤ B.length)
    (miss : ¬ ∃ a ∈ A, c.color u a = b) :
    Nonempty (Restored c g k S) := by
  have d := p.nodup nd
  rw [List.nodup_cons,List.nodup_append] at d
  have ru : ∀ z ∈ A ++ B, c.color u z = r ∨ c.color u z = b := by
    intro z hz
    rcases palette (c.color u z) with h|h|h
    · exact .inl h
    · exact .inr h
    · exact False.elim (free u (p.mem_iff.mpr (by simp)) z
        (p.mem_iff.mpr (List.mem_cons_of_mem _ hz)) (fun e => d.1 (e.symm ▸ hz)) h)
  have red : ∀ z ∈ A, c.color u z = r := by
    intro z hz
    exact (ru z (List.mem_append_left _ hz)).resolve_right (fun e => miss ⟨z,hz,e⟩)
  have cc : Clique c r (u :: A) := by
    intro a ha z hz ne
    rcases List.mem_cons.mp ha with rfl|ha1 <;> rcases List.mem_cons.mp hz with rfl|hz1
    · exact absurd rfl ne
    · exact red z hz1
    · rw [c.symmetric]; exact red a ha1
    · exact ca a ha1 z hz1 ne
  have dn := List.nodup_cons.mpr
    ⟨show u ∉ A from fun h => d.1 (List.mem_append_left _ h),d.2.1⟩
  exact ⟨⟨r,b,palette,u,A,B,p,nd,ba,bb,
    cliqueBound (by omega) avoid dn cc,cliqueBound (by omega) avoid d.2.2.1 cb,
    cc,cb,(fun i hi j hj => ⟨d.2.2.2 i hi j hj,join i hi j hj⟩),
    fun j hj => ru j (List.mem_append_right _ hj)⟩⟩
theorem restoreSide (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (nd : S.Nodup) (free : Free c g S) (size : 3*k+2 ≤ S.length)
    (split : SideSplit c g S) :
    Nonempty (Restored c g k S) := by
  obtain ⟨r,b,u,A,B,rg,bg,rb,p,ca,cb,join⟩ := split
  have palette : ∀ e : Color, e = r ∨ e = b ∨ e = g := by
    have all : ∀ x y z : Color, x ≠ z → y ≠ z → x ≠ y →
        ∀ e : Color, e = x ∨ e = y ∨ e = z := by decide
    exact all r b g rg bg rb
  have d := p.nodup nd
  rw [List.nodup_cons,List.nodup_append] at d
  have a := cliqueBound (by omega) avoid d.2.1 ca
  have t := cliqueBound (by omega) avoid d.2.2.1 cb
  have len := p.length_eq
  rw [List.length_cons,List.length_append] at len
  by_cases h : ∃ z ∈ A, c.color u z = b
  · have miss : ¬ ∃ z ∈ B, c.color u z = b := by
      intro h'
      exact avoid (bothBlue hk d.2.1 d.2.2.1 (by omega) (by omega)
        (fun i hi j hj => ⟨d.2.2.2 i hi j hj,join i hi j hj⟩)
        (fun hh => d.1 (List.mem_append_left _ hh))
        (fun hh => d.1 (List.mem_append_right _ hh)) h h')
    exact putBack hk avoid nd free palette (p.trans (List.perm_append_comm.cons u)) cb ca
      (fun i hi j hj => (c.symmetric i j).trans (join j hj i hi)) (by omega) (by omega) miss
  · exact putBack hk avoid nd free palette p ca cb join (by omega) (by omega) h
theorem sideBound (hk : 2 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (law : SideLaw c g k) (nd : S.Nodup) (free : Free c g S) :
    S.length ≤ 4*k ∧ (3*k+2 ≤ S.length → Nonempty (Restored c g k S)) := by
  have size : S.length ≤ 4*k := by
    by_contra! bad
    let V := S.take (4*k+1)
    have len : V.length = 4*k+1 := by simp only [V,List.length_take]; omega
    have d : V.Nodup := nd.sublist (List.take_sublist _ _)
    have f : Free c g V :=
      fun a ha z hz => free a (List.mem_of_mem_take ha) z (List.mem_of_mem_take hz)
    obtain ⟨T⟩ := restoreSide hk avoid d f (by omega) (law V d f (by omega) (by omega))
    have ha := T.smallA
    have hb := T.smallB
    have le := T.order.length_eq
    rw [List.length_cons] at ha
    rw [List.length_cons,List.length_append] at le
    omega
  exact ⟨size,fun h => restoreSide hk avoid nd free h (law S nd free h (by omega))⟩
theorem correctedAssignment {σ : Nat} (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (law : SideLaw c g k)
    (order : A.length + B.length + X.length = 8*k+1)
    (na : (X ++ A).Nodup) (nb : (X ++ B).Nodup)
    (fa : Free c g A) (fb : Free c g B)
    (cap : ∀ x ∈ X, contacts c x g A + contacts c x g B ≤ k+σ) :
    (3*k-σ)/2 ≤ X.length := by
  obtain ⟨sa,a⟩ := sideBound (by omega) avoid law (List.nodup_append.mp na).2.1 fa
  obtain ⟨sb,b⟩ := sideBound (by omega) avoid law (List.nodup_append.mp nb).2.1 fb
  exact assignmentFloor hk avoid order sa sb na nb a b cap
end Erdos556.Repair
end

-- OddTwoColourRamsey
section
namespace Erdos556.Repair.TwoColour
open Finset SimpleGraph Levels
variable {V : Type} {B R : SimpleGraph V} {D : Finset V}
lemma cycleOfList {L : List V} {S : Finset V} {x y : V} (nd : L.Nodup)
    (sub : ∀ z ∈ L, z ∈ S) (a : L.head? = some x) (b : L.getLast? = some y)
    (ch : L.IsChain B.Adj) (e : B.Adj y x) : Occurs B S L.length := by
  have pos : 0 < L.length := by cases L <;> simp_all
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem pos] at a
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at b
  refine ⟨L.get,List.nodup_iff_injective_get.mp nd,
    fun i => sub _ (List.get_mem ..),?_⟩
  intro i
  change B.Adj L[i.val] L[(next i).val]
  by_cases h : i.val+1 < L.length
  · simpa only [next_val_of_lt h] using ch.getElem i.val h
  · have r : (next i).val = 0 := next_val_of_last (by omega)
    have s : i.val = L.length - 1 := by omega
    simpa only [s,r,Option.some.inj a,Option.some.inj b] using e
def PathOn (R : SimpleGraph V) (D : Finset V) (x y : V) (P : List V) :=
  P.Nodup ∧ (∀ z ∈ P, z ∈ D) ∧ P.IsChain R.Adj ∧ P.head? = some x ∧ P.getLast? = some y
def restricted (R : SimpleGraph V) (D : Finset V) : SimpleGraph V where
  Adj x y := R.Adj x y ∧ x ∈ D ∧ y ∈ D
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩
lemma connectedPath {x y : V} (hx : x ∈ D) (h : (restricted R D).Reachable x y) :
    ∃ P, PathOn R D x y P := by
  obtain ⟨p,hp⟩ := h.exists_isPath
  refine ⟨p.support,hp.support_nodup,?_,p.isChain_adj_support.imp (fun {_ _} e => e.1),
    by rw [List.head?_eq_some_head p.support_ne_nil,p.head_support],
    by rw [List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support]⟩
  clear hp h
  induction p with
  | nil => simpa
  | cons e p ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m
    · exact hx
    · exact ih e.2.2 z m
end Erdos556.Repair.TwoColour
end

-- CycleGap
section
namespace Erdos556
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

-- OddGeneral
section
namespace Erdos556.OddGeneral
open Finset SimpleGraph Six Levels EvenCore
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C : Finset V} {l k : ℕ}
def strict (k : ℕ) (S : Finset V) : Prop :=
  ∀ R ⊂ S, edges G R + k * #S < edges G S + k * #R
omit [DecidableEq V] in
theorem optimize (S : Finset V) (k : ℕ) :
    ∃ T ⊆ S, strict G k T ∧ edges G S + k * #T ≤ edges G T + k * #S := by
  let f := fun B : Finset V => (edges G B : ℤ) - ↑(k * #B)
  obtain ⟨U,hu,hm⟩ := exists_max_image S.powerset f ⟨S,mem_powerset.mpr Subset.rfl⟩
  obtain ⟨T,ht,htm⟩ := exists_min_image (S.powerset.filter fun B => f B = f U)
    card ⟨U,mem_filter.mpr ⟨hu,rfl⟩⟩
  obtain ⟨ts,e⟩ := mem_filter.mp ht
  have sub := mem_powerset.mp ts
  refine ⟨T,sub,?_,?_⟩
  · intro R r
    have rs := mem_powerset.mpr (r.1.trans sub)
    have lt : f R < f T := by
      rw [e]
      exact lt_of_le_of_ne (hm R rs) (fun eq =>
        (card_lt_card r).not_ge (htm R (mem_filter.mpr ⟨rs,eq⟩)))
    unfold f at lt
    omega
  · have h := hm S (mem_powerset.mpr Subset.rfl)
    unfold f at h e
    omega
theorem strict_degree (h : strict G k S) (x : V) (hx : x ∈ S) : k < d G S x := by
  have hv : S \ {x} = S.erase x := sdiff_singleton_eq_erase x S
  have e := split_edges G (singleton_subset_iff.mpr hx)
  have one : edges G {x} = 0 := by
    have := bound_edges G {x}
    simpa [pairs] using this
  have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
  rw [hv,one,sum_singleton] at e
  have p := h _ (erase_ssubset hx)
  rw [← card_erase_add_one hx, Nat.mul_add, Nat.mul_one] at p
  omega
theorem chargeAll (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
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
theorem peel_cycle (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    (hk : l ≤ 2*k+1) (small : #S ≤ 8*k+1) :
    ∃ R ⊆ S, #R + l ≤ #S ∧
      edges G S + k * (#R + l) ≤ edges G R + k * #S + edges G C + 9*l + #(S \ C) := by
  let U := S \ C
  let a := d G C
  let b := d G U
  let r := d (retained G a) U
  let T := 6*k
  let X := U.filter (fun x => EvenCore.remove T (a x) (b x))
  let E := U.filter (fun x => T+6 < 6*a x)
  let P := U.filter (fun x => 1 ≤ a x)
  have single : #E ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,h1⟩ := mem_filter.mp hx
    obtain ⟨hy,h2⟩ := mem_filter.mp hy
    by_contra xy
    have cap := pair_cap G hl hC sub cycle avoid x hx y hy xy
    unfold a T at *; omega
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
  have ch : (∑ x ∈ U, a x * (r x + 1)) ≤ l * #U := chargeAll G hl hC sub cycle avoid
  have su : #U + l = #S := by rw [← hC]; exact card_sdiff_add_card_eq_card sub
  have lim := Nat.mul_le_mul_left l (show #U ≤ 8*(k+1) by omega)
  have paid : (∑ x ∈ U, a x) + (∑ x ∈ X, b x) ≤ k * #X + #P + 9*l := by
    apply Nat.le_of_mul_le_mul_left (c:=(T+6)*6) _ (by omega)
    unfold T at *
    grind
  have xs : X ⊆ U := filter_subset ..
  have e : edges G S = edges G U + edges G C + ∑ x ∈ U, a x := by
    have eq : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,eq]
  have pe : edges G U ≤ edges G (U \ X) + ∑ x ∈ X, b x := peel G xs
  have pp : #P ≤ #U := card_le_card (filter_subset ..)
  have card : #(U \ X) + #X = #U := card_sdiff_add_card_eq_card xs
  refine ⟨U \ X,sdiff_subset.trans sdiff_subset,by omega,?_⟩
  have sp : k * #S = k * (#(U \ X) + l) + k * #X := by
    rw [← Nat.mul_add, show #(U \ X) + l + #X = #S by omega]
  change _ ≤ _ + #U
  omega
def blockStrict (k t : ℕ) (S : Finset V) : Prop :=
  ∀ R ⊆ S, #R + t < #S →
    edges G R + k * #S < edges G S + k * #R + k*t
omit [DecidableEq V] in
theorem strict_block (h : strict G k S) : blockStrict G k 0 S := by
  intro R sub small
  simpa using h R (Finset.ssubset_iff_subset_ne.mpr ⟨sub,by intro eq; subst R; omega⟩)
def contacts (C U : Finset V) := ∑ x ∈ U, d G C x
def shortfall (k : ℕ) (U : Finset V) := ∑ x ∈ U, (k - d G U x)
theorem demands {t : ℕ} (h : blockStrict G k t S) (sub : C ⊆ S)
    (hc : t < #C) :
    let U := S \ C
    k * #C + shortfall G k U < edges G C + contacts G C U + k*t ∧
    k * #S < edges G C + contacts G C U + edges G U + k*t := by
  let U := S \ C
  let X := U.filter fun x => d G U x < k
  have xs : X ⊆ U := filter_subset ..
  let R := U \ X
  have rs : R ⊆ S := sdiff_subset.trans sdiff_subset
  have a : #U + #C = #S := card_sdiff_add_card_eq_card sub
  have b : #R + #X = #U := card_sdiff_add_card_eq_card xs
  have eq : edges G S = edges G U + edges G C + contacts G C U := by
    have sw : (∑ x ∈ C, d G U x) = ∑ x ∈ U, d G C x := by
      simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G C U (fun _ => 1)
    rw [split_edges G sub,sw]
    rfl
  have rem : shortfall G k U + ∑ x ∈ X, d G U x = k * #X := by
    have diff : shortfall G k U = ∑ x ∈ X, (k - d G U x) := by
      unfold shortfall X
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split <;> omega
    rw [diff,← sum_add_distrib]
    calc
      _ = ∑ _ ∈ X, k := sum_congr rfl fun x hx => Nat.sub_add_cancel (mem_filter.mp hx).2.le
      _ = k * #X := by rw [sum_const,smul_eq_mul,mul_comm]
  have pe : edges G U ≤ edges G R + ∑ x ∈ X, d G U x := peel G xs
  have p := h R rs (by omega)
  have e := h ∅ (empty_subset _) (by simp; omega)
  rw [card_empty,Nat.mul_zero] at e
  have sep : k * #S = k * #R + k * #X + k * #C := by
    rw [← Nat.mul_add,← Nat.mul_add,b,a]
  change k * #C + shortfall G k U < edges G C + contacts G C U + k*t ∧
    k * #S < edges G C + contacts G C U + edges G U + k*t
  omega
private theorem pointwise (a d r k z : ℕ)
    (heavy : 2 ≤ a → d = r) (light : a = 1 → d ≤ r+z) :
    (k+1)*a ≤ a*(r+1) + (k+1)*(k-d) +
      (if a = 1 then min k z else 0) + k*(a-(k+1)) := by
  by_cases low : d ≤ k
  · by_cases sm : a ≤ k+1
    · have pay := Nat.mul_le_mul_right (k-d) sm
      have eq := congrArg (fun t => t*a) (Nat.sub_add_cancel low)
      rw [Nat.sub_eq_zero_of_le sm, Nat.mul_zero, Nat.add_zero]
      by_cases big : 2 ≤ a
      · rw [← heavy big]; grind
      · have tiny : a = 0 ∨ a = 1 := by omega
        rcases tiny with rfl|rfl
        · simp
        simp
        have := light rfl
        omega
    have eq := congrArg (fun t => (k+1)*t) (Nat.sub_add_cancel low)
    have eq' := congrArg (fun t => k*t) (Nat.sub_add_cancel (show k+1 ≤ a by omega))
    have le := Nat.mul_le_mul_left d (show k+1 ≤ a by omega)
    rw [Nat.mul_add] at eq eq'
    rw [← heavy (by omega), Nat.add_mul, Nat.one_mul, Nat.mul_add a d, Nat.mul_one,
      Nat.mul_comm a d]
    rw [Nat.mul_comm d] at le
    rw [Nat.mul_comm (k+1) k] at eq
    omega
  by_cases big : 2 ≤ a
  · have le := Nat.mul_le_mul_right a (show k+1 ≤ d+1 by omega)
    rw [← heavy big]
    grind
  have tiny : a = 0 ∨ a = 1 := by omega
  rcases tiny with rfl|rfl
  · simp
  simp
  have := light rfl
  omega
def counts (C U : Finset V) (i : ℕ) := #(U.filter fun x => d G C x = i)
theorem retainedSupport (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) (k : ℕ) :
    let U := S \ C
    (k+1) * contacts G C U ≤ l * #U + (k+1) * shortfall G k U +
      counts G C U 1 * min k (counts G C U 0) + k * ∑ x ∈ U, (d G C x - (k+1)) := by
  let U := S \ C
  let H := retained G (d G C)
  let Z := U.filter fun x => d G C x = 0
  have localBound (x : V) := pointwise (d G C x) (d G U x) (d H U x) k #Z
    (by
      intro h
      change #(U.filter (G.Adj x)) = #(U.filter (H.Adj x))
      congr 1
      ext y
      rw [mem_filter,mem_filter]
      change _ ↔ (y ∈ U ∧ G.Adj x y ∧ 2 ≤ d G C x + d G C y)
      exact ⟨fun t => ⟨t.1,t.2,by omega⟩, fun t => ⟨t.1,t.2.1⟩⟩)
    (by
      intro h
      apply le_trans _ (card_union_le (N H U x) Z)
      apply card_le_card
      intro y hy
      obtain ⟨m,e⟩ := mem_filter.mp hy
      by_cases zero : d G C y = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨m,zero⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨m,e,by omega⟩))
  have p := sum_le_sum (s:=U) fun x _ => localBound x
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at p
  have ch : (∑ x ∈ U, d G C x * (d H U x + 1)) ≤ l * #U :=
    chargeAll G hl hC sub cycle avoid
  dsimp only [contacts,shortfall,counts]
  unfold Z U at *
  omega
theorem exceptionCost (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2)) (hk : l ≤ 2*k+1)
    {b : ℕ} (cap : ∀ x ∈ S \ C, d G C x ≤ b) :
    (∑ x ∈ S \ C, (d G C x - (k+1))) ≤ b - (k+1) := by
  by_cases high : ∃ x ∈ S \ C, k+1 < d G C x
  · obtain ⟨x,hx,h⟩ := high
    rw [sum_eq_single_of_mem x hx]
    · exact Nat.sub_le_sub_right (cap x hx) _
    · intro y hy yx
      have := pair_cap G hl hC sub cycle avoid y hy x hx yx
      omega
  push Not at high
  rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (high x hx))]
  omega
def peelCost : ℕ → ℕ
  | 0 => 0
  | i+1 => peelCost i + (i+2)/2
theorem adaptive (C : Finset V) :
    ∃ D ⊆ C, (∀ x ∈ D, #D+2 ≤ 2 * d G D x) ∧
      edges G C + peelCost #D ≤ pairs #D + peelCost #C := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases all : ∀ x ∈ C, #C+2 ≤ 2 * d G C x
    · exact ⟨C, Subset.rfl, all, Nat.add_le_add_right (bound_edges G C) _⟩
    push Not at all
    obtain ⟨x,hx,low⟩ := all
    obtain ⟨D,s,p,b⟩ := ih (C.erase x) (erase_ssubset hx)
    refine ⟨D,s.trans (erase_subset ..),p,?_⟩
    have e := split_edges G (singleton_subset_iff.mpr hx)
    have one : edges G {x} = 0 := by
      have := bound_edges G {x}
      simpa [pairs] using this
    have de : d G (C.erase x) x ≤ d G C x :=
      card_le_card (filter_subset_filter _ (erase_subset ..))
    rw [sdiff_singleton_eq_erase,one,sum_singleton] at e
    have card := card_erase_add_one hx
    rw [← card,peelCost]
    omega
theorem panDemands {t : ℕ} (h : blockStrict G k t S) (sub : C ⊆ S)
    (hc : t < #C) :
    let U := S \ C
    ∃ D ⊆ C, (∀ x ∈ D, #D+2 ≤ 2 * d G D x) ∧
      k * #C + 1 + peelCost #D + shortfall G k U ≤
        pairs #D + peelCost #C + contacts G C U + k*t ∧
      k * #S + 1 + peelCost #D ≤
        pairs #D + peelCost #C + contacts G C U + edges G U + k*t := by
  obtain ⟨D,s,de,cost⟩ := adaptive G C
  obtain ⟨j,a⟩ := demands G h sub hc
  exact ⟨D,s,de,by omega,by omega⟩
section Pair
variable [NeZero l] {f : Fin l → V} {x y z u : V}
def hit (f : Fin l → V) (x y : V) (s : ℕ) :=
  univ.filter fun i : Fin l => G.Adj x (f (i + Fin.ofNat l s)) ∧
    G.Adj y (f (i + Fin.ofNat l (s+1)))
theorem hit_le (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (avoid : ¬ Occurs G S (l+2))
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y) (s : ℕ) :
    #(hit G f x y s) ≤ 1 := by
  let v := fun t : ℕ => f (Fin.ofNat l t)
  have e (i : Fin l) : v i.val = f i := by simp [v]
  have no (i j : Fin l) (ij : i < j)
      (a : G.Adj x (f i)) (b : G.Adj x (f j))
      (c : G.Adj y (f (i+1))) (d : G.Adj y (f (j+1))) : False := by
    refine avoid (splice G (i:=i.val) (j:=j.val) (v:=v) sub hx hy xy
      (fun _ _ => fm _) ?_ ?_ (by simp [v]) ij j.isLt
      (by rw [e]; exact a) (by rw [e]; exact b) ?_ ?_)
    · intro r s hr hs he
      have he' := congrArg Fin.val (fi he)
      change r%l = s%l at he'
      simpa only [Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] using he'
    · intro t ht
      unfold v
      rw [ofSucc hl,← next_eq_add_one hl]
      exact fe _
    · unfold v; rw [ofSucc hl]; simpa using c
    · unfold v; rw [ofSucc hl]; simpa using d
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨a,b⟩ := (mem_filter.mp hi).2
  obtain ⟨c,d⟩ := (mem_filter.mp hj).2
  rw [ofSucc hl, ← add_assoc] at b d
  rcases lt_trichotomy (i + Fin.ofNat l s) (j + Fin.ofNat l s) with h|h|h
  · exact False.elim (no _ _ h a c b d)
  · exact add_right_cancel h
  · exact False.elim (no _ _ h c a d b)
theorem three_cost (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (avoid : ¬ Occurs G S (l+2))
    (hy : y ∈ S \ C) (hz : z ∈ S \ C) (yz : y ≠ z)
    (hu : u ∈ S \ C) (a : G.Adj y u) (b : G.Adj z u) (x : V) :
    d G C y + d G C x + d G C z ≤ l + #(hit G f y x 0) + #(hit G f x z 1) := by
  let w := fun i : ℕ => if i = 0 then y else if i = 1 then u else z
  have dis (i : Fin l) (p : G.Adj y (f (i + Fin.ofNat l 0)))
      (q : G.Adj z (f (i + Fin.ofNat l 2))) : False := by
    have ay := a.ne
    have bz := b.ne
    apply avoid
    refine detour G hl sub fi fm fe (q:=2) (x:=w) (by decide) hl ?_ ?_ ?_
      (a:=i) (by simpa [w] using p) q
    · intro j hj; unfold w; split_ifs <;> assumption
    · intro j t hj ht eq
      unfold w at eq
      split_ifs at eq <;> grind
    · intro j hj
      rcases show j = 0 ∨ j = 1 by omega with rfl|rfl
      · exact a
      · exact b.symm
  rw [row G hC fi fm y 0, row G hC fi fm x 1, row G hC fi fm z 2]
  unfold hit
  rw [card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  have card : l = ∑ _ : Fin l, 1 := by simp
  conv_rhs => lhs; lhs; rw [card]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have n := dis i
  dsimp
  split_ifs <;> first | omega | grind
omit [DecidableRel G.Adj] in
private theorem insert_two (hl : 2 ≤ l) (sub : C ⊆ S)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : x ≠ y)
    {i j : Fin l} (ij : i < j)
    (a : G.Adj x (f i)) (b : G.Adj x (f (i+1)))
    (c : G.Adj y (f j)) (d : G.Adj y (f (j+1))) : Occurs G S (l+2) := by
  obtain ⟨xs,xn⟩ := mem_sdiff.mp hx
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  have lt := i.isLt
  have lt' := j.isLt
  change i.val < j.val at ij
  let k := fun t : ℕ => if t ≤ i.val then t else if t ≤ j.val+1 then t-1 else t-2
  let v := fun r : ℕ => f (Fin.ofNat l r)
  let w := fun t => if t = i.val+1 then x else if t = j.val+2 then y else v (k t)
  have ev (t : ℕ) (t1 : t ≠ i.val+1) (t2 : t ≠ j.val+2) : w t = v (k t) := by
    simp [w,t1,t2]
  have wx : w (i.val+1) = x := by simp [w]
  have wy : w (j.val+2) = y := by simp [w,show j.val+2 ≠ i.val+1 by omega]
  have mem (t : ℕ) : v (k t) ∈ C := fm _
  have vi : v i.val = f i := by simp [v]
  have vj : v j.val = f j := by simp [v]
  have ni : v (i.val+1) = f (i+1) := by unfold v; rw [ofSucc hl]; simp
  have nj : v (j.val+1) = f (j+1) := by unfold v; rw [ofSucc hl]; simp
  have step (t : ℕ) : G.Adj (v t) (v (t+1)) := by
    unfold v
    rw [ofSucc hl,← next_eq_add_one hl]
    exact fe _
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t _
    unfold w
    split_ifs
    · exact xs
    · exact ys
    · exact sub (mem _)
  · intro r s hr hs h
    have ex (t : ℕ) (e : w t = x) : t = i.val+1 := by
      by_contra n
      by_cases t2 : t = j.val+2
      · rw [t2,wy] at e; exact xy e.symm
      rw [ev t n t2] at e; exact xn (e ▸ mem t)
    have ey (t : ℕ) (e : w t = y) : t = j.val+2 := by
      by_contra n
      by_cases t1 : t = i.val+1
      · rw [t1,wx] at e; exact xy e
      rw [ev t t1 n] at e; exact yn (e ▸ mem t)
    by_cases a1 : r = i.val+1
    · rw [a1,wx] at h; exact a1.trans (ex s h.symm).symm
    by_cases a2 : r = j.val+2
    · rw [a2,wy] at h; exact a2.trans (ey s h.symm).symm
    have b1 : s ≠ i.val+1 := by intro e; rw [e,wx] at h; exact a1 (ex r h)
    have b2 : s ≠ j.val+2 := by intro e; rw [e,wy] at h; exact a2 (ey r h)
    rw [ev _ a1 a2,ev _ b1 b2] at h
    have eq := congrArg Fin.val (fi h)
    change k r % l = k s % l at eq
    have small (t : ℕ) (ht : t < l+2) : k t < l := by unfold k; split_ifs <;> omega
    rw [Nat.mod_eq_of_lt (small _ hr),Nat.mod_eq_of_lt (small _ hs)] at eq
    unfold k at eq; split_ifs at eq <;> omega
  · intro t ht
    by_cases t0 : t = i.val
    · rw [t0,wx,ev _ (by omega) (by omega),show k i.val = i.val by simp [k],vi]
      exact a.symm
    by_cases t1 : t = i.val+1
    · rw [t1,wx,ev _ (by omega) (by omega),
        show k (i.val+1+1) = i.val+1 by unfold k; split_ifs <;> omega,ni]
      exact b
    by_cases t2 : t = j.val+1
    · rw [t2,wy,ev _ (by omega) (by omega),
        show k (j.val+1) = j.val by unfold k; split_ifs <;> omega,vj]
      exact c.symm
    by_cases t3 : t = j.val+2
    · rw [t3,wy,ev _ (by omega) (by omega),
        show k (j.val+2+1) = j.val+1 by unfold k; split_ifs <;> omega,nj]
      exact d
    have q : k (t+1) = k t + 1 := by unfold k; split_ifs <;> omega
    rw [ev _ t1 t3,ev _ (by omega) (by omega),q]
    exact step _
  · have fst : w 0 = v 0 := by simp [w,k]
    rw [fst]
    have per : v l = v 0 := by simp [v]
    by_cases last : j.val+1 = l
    · rw [show l+2-1 = j.val+2 by omega,wy,← per,← last,nj]
      exact d
    · rw [ev _ (by omega) (by omega),
        show k (l+2-1) = l-1 by unfold k; split_ifs <;> omega, ← per]
      simpa only [show l-1+1 = l by omega] using step (l-1)
end Pair
theorem tripleCap (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {x y z u : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (hz : z ∈ S \ C)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hu : u ∈ S \ C) (a : G.Adj y u) (b : G.Adj z u) :
    d G C y + d G C x + d G C z ≤ l+2 := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  have cost := three_cost G hl hC sub fi fm fe avoid hy hz yz hu a b x
  have c := hit_le G hl sub fi fm fe avoid hy hx xy.symm 0
  have e := hit_le G hl sub fi fm fe avoid hx hz xz 1
  omega
theorem privateAbove (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {y z u : V} (hy : y ∈ S \ C) (hz : z ∈ S \ C) (yz : y ≠ z)
    (hu : u ∈ S \ C) (a : G.Adj y u) (b : G.Adj z u)
    (high : (l+2)/3 < d G C y) (high' : (l+2)/3 < d G C z) : False := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  have cost := three_cost G hl hC sub fi fm fe avoid hy hz yz hu a b y
  have cost' := three_cost G hl hC sub fi fm fe avoid hz hy yz.symm hu b a z
  have c := hit_le G hl sub fi fm fe avoid hy hz yz 1
  have e := hit_le G hl sub fi fm fe avoid hz hy yz.symm 1
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #(hit G f y y 0) by omega)
  have other : ∃ j ∈ hit G f z z 0, j ≠ i := by
    by_contra! h
    have le : #(hit G f z z 0) ≤ 1 :=
      card_le_one.mpr fun s hs t ht => (h s hs).trans (h t ht).symm
    omega
  obtain ⟨j,hj,ji⟩ := other
  have m : G.Adj y (f i) ∧ G.Adj y (f (i+1)) := by
    have t := (mem_filter.mp hi).2
    rw [ofSucc hl] at t
    simpa using t
  have n : G.Adj z (f j) ∧ G.Adj z (f (j+1)) := by
    have t := (mem_filter.mp hj).2
    rw [ofSucc hl] at t
    simpa using t
  apply avoid
  rcases lt_or_gt_of_ne ji with p|p
  · exact insert_two G hl sub fi fm fe hz hy yz.symm p n.1 n.2 m.1 m.2
  · exact insert_two G hl sub fi fm fe hy hz yz p m.1 m.2 n.1 n.2
omit [DecidableEq V] in
theorem privateSum {U Q : Finset V}
    (priv : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∀ u ∈ U, G.Adj x u → G.Adj y u → False) :
    (∑ x ∈ Q, d G U x) ≤ #U := by
  have eq : (∑ x ∈ Q, d G U x) = ∑ x ∈ U, d G Q x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G Q U (fun _ => 1)
  rw [eq]
  calc
    _ ≤ ∑ _ ∈ U, 1 := by
      apply sum_le_sum
      intro u hu
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hi,a⟩ := mem_filter.mp hx
      obtain ⟨hj,b⟩ := mem_filter.mp hy
      exact by_contra fun ne => priv x hi y hj ne u hu a.symm b.symm
    _ = _ := by simp
theorem highDegreeSum (hl : 2 ≤ l) (hC : #C = l) (sub : C ⊆ S)
    (cycle : Occurs G C l) (avoid : ¬ Occurs G S (l+2))
    {Q : Finset V} (qs : Q ⊆ S \ C)
    (high : ∀ x ∈ Q, (l+2)/3 < d G C x) :
    (∑ x ∈ Q, d G (S \ C) x) ≤ #(S \ C) := by
  apply privateSum G
  intro x hx y hy ne u hu a b
  exact privateAbove G hl hC sub cycle avoid (qs hx) (qs hy) ne hu a b (high x hx) (high y hy)
theorem positiveAdjacent (hl : 2 ≤ l) (odd : l % 2 = 1)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l)
    (avoid : ¬ Occurs G S (l+2))
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (xy : G.Adj x y)
    (px : 0 < d G C x) (py : 0 < d G C y) :
    d G C x + d G C y < l := by
  let _ : NeZero l := ⟨by omega⟩
  obtain ⟨f,fi,fm,fe⟩ := cycle
  by_contra! ge
  have basic {s t : V} (hs : s ∈ S \ C) (ht : t ∈ S \ C) (a : G.Adj s t)
      (le : l ≤ d G C s + d G C t) (i : Fin l) :
      G.Adj s (f i) ↔ ¬ G.Adj t (f (i+1)) := by
    let w := fun r : ℕ => if r = 0 then s else t
    have dis (j : Fin l) (b : G.Adj s (f j)) (c : G.Adj t (f (j+1))) : False := by
      apply avoid
      refine detour G hl sub fi fm fe (q:=1) (x:=w) (by decide) (by omega)
        ?_ ?_ ?_ (a:=j) b c
      · intro r hr; unfold w; split <;> assumption
      · intro r p hr hp eq; have := a.ne; unfold w at eq; split_ifs at eq <;> grind
      · intro r hr; rw [show r = 0 by omega]; exact a
    refine ⟨dis i,fun n => ?_⟩
    by_contra no
    let v := fun j : Fin l => (if G.Adj s (f j) then 1 else 0 : ℕ) +
      (if G.Adj t (f (j+1)) then 1 else 0)
    have e : (∑ j, v j) < ∑ _ : Fin l, 1 := by
      refine sum_lt_sum ?_ ⟨i,mem_univ _,?_⟩
      · intro j _
        have := dis j
        unfold v; split_ifs <;> first | omega | contradiction | grind
      · simp [v,no,n]
    unfold v at e
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at e
    rw [row G hC fi fm s 0,row G hC fi fm t 1] at le
    rw [ofSucc hl] at le
    simp only [Fin.ofNat_zero,add_zero,zero_add] at le
    exact le.not_gt e
  have step (i : Fin l) : G.Adj x (f i) ↔ G.Adj x (f (i+1+1)) := by
    rw [basic hx hy xy ge i,basic hy hx xy.symm (by omega) (i+1), not_not]
  have walk (i : Fin l) (n : ℕ) :
      G.Adj x (f i) ↔ G.Adj x (f (i + Fin.ofNat l (2*n))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2*(n+1) = 2*n+1+1 by omega,ofSucc hl,ofSucc hl,← add_assoc,← add_assoc]
      exact ih.trans (step _)
  have unit (i : Fin l) : G.Adj x (f i) ↔ G.Adj x (f (i+1)) := by
    have h := walk i (l/2+1)
    rw [show 2*(l/2+1) = l+1 by omega,ofSucc hl] at h
    simpa using h
  have same (i : Fin l) : G.Adj x (f 0) ↔ G.Adj x (f i) := by
    have gen (n : ℕ) : G.Adj x (f 0) ↔ G.Adj x (f (Fin.ofNat l n)) := by
      induction n with
      | zero => simp
      | succ n ih => rw [ofSucc hl]; exact ih.trans (unit _)
    simpa using gen i.val
  rw [row G hC fi fm x 0] at px
  rw [row G hC fi fm y 1] at py
  by_cases hx0 : G.Adj x (f 0)
  · have none (i : Fin l) : ¬ G.Adj y (f (i+1)) := (basic hx hy xy ge i).mp ((same i).mp hx0)
    rw [ofSucc hl] at py
    simp [none] at py
  · have none (i : Fin l) : ¬ G.Adj x (f i) := fun a => hx0 ((same i).mpr a)
    simp [none] at px
theorem halfCount (hl : 2 ≤ l) (odd : l % 2 = 1) (hk : l+1 ≤ 2*k)
    (hC : #C = l) (sub : C ⊆ S) (cycle : Occurs G C l)
    (avoid : ¬ Occurs G S (l+2)) {Q : Finset V} (qs : Q ⊆ S \ C)
    (high : ∀ x ∈ Q, (l+2)/3 < d G C x)
    (ord : ∀ x ∈ Q, d G C x ≤ k) (deg : ∀ x ∈ Q, k < d G S x) :
    2 * #Q ≤ #(S \ C) := by
  let U := S \ C
  let R := U \ Q
  let w := d G R
  have one (u : V) (hu : u ∈ U) : d G Q u ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hi,a⟩ := mem_filter.mp hx
    obtain ⟨hj,b⟩ := mem_filter.mp hy
    exact by_contra fun ne => privateAbove G hl hC sub cycle avoid (qs hi) (qs hj) ne hu
      a.symm b.symm (high _ hi) (high _ hj)
  have lower (x : V) (hx : x ∈ Q) : k < d G C x + d G Q x + w x := by
    have h := deg x hx
    rw [split_d G sub x,split_d G qs x,← Nat.add_assoc] at h
    exact h
  have upper : (∑ x ∈ Q, w x) ≤ #R := by
    refine privateSum G ?_
    intro x hx y hy ne u hu a b
    exact privateAbove G hl hC sub cycle avoid (qs hx) (qs hy) ne
      (mem_sdiff.mp hu).1 a b (high _ hx) (high _ hy)
  have localPay (x : V) (hx : x ∈ Q) :
      2 + d G Q x * w x ≤ 2 * w x + ∑ y ∈ N G Q x, w y := by
    have dx := one x (qs hx)
    have op := ord x hx
    have dn := lower x hx
    by_cases e : d G Q x = 0
    · rw [e,zero_mul]; omega
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(N G Q x) from Nat.pos_of_ne_zero e)
    obtain ⟨qy,a⟩ := mem_filter.mp hy
    have dy := one y (qs qy)
    have yn := lower y qy
    have sum := positiveAdjacent G hl odd hC sub cycle avoid (qs hx) (qs qy) a
      (by have := high x hx; omega) (by have := high y qy; omega)
    have paid := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) hy
    rw [show d G Q x = 1 by omega,one_mul]
    omega
  have total := sum_le_sum localPay
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_cross_weighted G Q Q w,
    sum_const,smul_eq_mul] at total
  have size : #R + #Q = #U := card_sdiff_add_card_eq_card qs
  change 2 * #Q ≤ #U
  omega
end Erdos556.OddGeneral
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
omit [DecidableEq V] in
theorem allows_symm {T : Finset (V × V)} {x y : V} (h : allowed G T x y) :
    allowed G T y x := h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
private def flipAt (i : Fin n) (k : Fin n) : Fin n :=
  ⟨if k.val ≤ i.val then k.val else i.val + n - k.val, by split <;> omega⟩
private theorem flipInj (i : Fin n) : Function.Injective (flipAt i) := by
  intro k j e
  have h := congrArg Fin.val e
  simp only [flipAt] at h
  apply Fin.ext
  split_ifs at h <;> omega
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
theorem pairs_succ (m : Nat) : pairs (m+1) = pairs m + m := by
  unfold pairs
  rw [← Nat.choose_two_right,← Nat.choose_two_right,Nat.choose_succ_succ,Nat.choose_one_right]
  change m + m.choose 2 = m.choose 2 + m; omega
theorem edge_remove {x : V} (hx : x ∈ C) :
    edges G C ≤ edges G (C.erase x) + d G C x := by
  have h := split_edges G (singleton_subset_iff.mpr hx)
  have e := bound_edges G {x}
  have z : edges G {x} = 0 := Nat.eq_zero_of_le_zero (by simpa [pairs] using e)
  rw [z,sum_singleton,sdiff_singleton_eq_erase] at h
  have hi : d G (C.erase x) x ≤ d G C x :=
    card_le_card (filter_subset_filter _ (erase_subset ..))
  omega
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
end

-- OddPaths
section
namespace Erdos556.OddPaths
open SimpleGraph Finset Six Levels
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {D : Finset V} {x y : V} {q : Nat}
theorem circular (hn : 2 ≤ #D) (hd : ∀ u ∈ D, #D ≤ 2 * d G D u) :
    Occurs G D #D := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < #D by omega)
  have loose : Loose G D D #D := by
    refine loose_of_prefix G [u] (by simp) (by simp) (by simp) hu hu ?_ rfl
    ext z; simp; grind
  by_cases long : 3 ≤ #D
  · refine close_loose G rfl (Subset.refl _) ?_ long loose
    intro a ha b hb _ _
    have h := hd a ha
    have h' := hd b hb
    exact Or.inl (by omega)
  obtain ⟨f,fi,fm,_⟩ := loose
  refine ⟨f,fi,fm,?_⟩
  intro i
  have h := hd (f i) (fm i)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #(N G D (f i)) by change 0 < d G D (f i); omega)
  obtain ⟨vm,av⟩ := mem_filter.mp hv
  have ne : f i ≠ f (next i) := fun e => next_ne_self hn i (fi e).symm
  have eq : D = {f i,f (next i)} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (fm i) (singleton_subset_iff.mpr (fm _))) ?_
    rw [card_pair ne]
    omega
  rw [eq] at vm
  have := (mem_insert.mp vm).resolve_left av.ne.symm
  rw [← mem_singleton.mp this]
  exact av
omit [DecidableEq V] in
theorem hit [NeZero q] (hc : #D = q)
    {f : Fin q → V} (fi : Function.Injective f) (fm : ∀ i, f i ∈ D)
    (high : q < d G D x + d G D y) (r : Nat) :
    ∃ i, G.Adj x (f i) ∧ G.Adj y (f (i + Fin.ofNat q r)) := by
  by_contra no
  have h : (∑ i : Fin q, ((if G.Adj x (f (i + Fin.ofNat q 0)) then 1 else 0) +
      (if G.Adj y (f (i + Fin.ofNat q r)) then 1 else 0))) ≤ ∑ _ : Fin q, 1 := by
    refine sum_le_sum fun i _ => ?_
    have nn : ¬(G.Adj x (f i) ∧ G.Adj y (f (i + Fin.ofNat q r))) := fun e => no ⟨i,e⟩
    simp only [Fin.ofNat_zero,add_zero]
    split_ifs <;> first | decide | exact False.elim (nn (by constructor <;> assumption))
  rw [sum_add_distrib,← EvenCore.row G hc fi fm x 0,← EvenCore.row G hc fi fm y r] at h
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  omega
theorem drop_degree (x : V) (z : V) :
    d G D x ≤ d G (D.erase z) x + 1 := by
  have sub : N G D x ⊆ insert z (N G (D.erase z) x) := by
    intro w hw
    obtain ⟨wd,xw⟩ := mem_filter.mp hw
    by_cases e : w = z
    · exact mem_insert.mpr (Or.inl e)
    exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨e,wd⟩,xw⟩))
  exact (card_le_card sub).trans (card_insert_le ..)
theorem own_drop (x : V) : d G (D.erase x) x = d G D x := by
  unfold d
  congr 1
  ext w
  simp only [N,mem_filter,mem_erase]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
theorem williamson (δ : ∀ u ∈ D, #D + 2 ≤ 2 * d G D u) (hx : x ∈ D) (hy : y ∈ D)
    (ne : x ≠ y) (lo : 3 ≤ q) (hi : q ≤ #D) :
    ∃ f : Fin q → V, Function.Injective f ∧ (∀ i, f i ∈ D) ∧
      f ⟨0,by omega⟩ = x ∧ f ⟨q-1,by omega⟩ = y ∧
      ∀ i j : Fin q, i.val + 1 = j.val → G.Adj (f i) (f j) := by
  let C := (D.erase x).erase y
  have cx : x ∉ C := by simp [C]
  have cy : y ∉ C := by simp [C]
  have cd : C ⊆ D := (erase_subset ..).trans (erase_subset ..)
  have sy : y ∈ D.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  have cs : #C + 2 = #D := by
    unfold C;rw [card_erase_of_mem sy,card_erase_of_mem hx];omega
  have low : 2 ≤ #C := by
    have h := δ x hx
    have u : d G D x ≤ #(D.erase x) := by rw [← own_drop G x]; exact card_le_card (filter_subset ..)
    rw [card_erase_of_mem hx] at u
    omega
  have hd : ∀ u ∈ C, #C ≤ 2 * d G C u := by
    intro u hu
    have a := δ u (cd hu)
    have b := drop_degree G (D:=D) u x
    have e := drop_degree G (D:=D.erase x) u y
    unfold C at cs ⊢; omega
  have many : #C < d G C x + d G C y := by
    have a := δ x hx
    have b := δ y hy
    have e := drop_degree G (D:=D.erase x) x y
    rw [own_drop G x] at e
    have f := drop_degree G (D:=D) y x
    unfold C at cs ⊢; rw [own_drop G y]
    omega
  have : NeZero #C := ⟨by omega⟩
  obtain ⟨v,vi,vm,va⟩ := circular G low hd
  obtain ⟨i,ix,iy⟩ := hit G rfl vi vm many (q-3)
  let r := fun j : Nat => v (i + Fin.ofNat #C j)
  let w := fun j : Nat => if j = 0 then x else if j = q-1 then y else r (j-1)
  have outx (j) : r j ≠ x := fun h => cx (h ▸ (show r j ∈ C from vm _))
  have outy (j) : r j ≠ y := fun h => cy (h ▸ (show r j ∈ C from vm _))
  refine ⟨fun j => w j.val,?_,?_,by simp [w],by simp [w,show q-1≠0 by omega],?_⟩
  · intro j k e
    change w j.val = w k.val at e
    apply Fin.ext
    unfold w at e
    split_ifs at e
    · omega
    · exact False.elim (ne e)
    · exact False.elim (outx _ e.symm)
    · exact False.elim (ne e.symm)
    · omega
    · exact False.elim (outy _ e.symm)
    · exact False.elim (outx _ e)
    · exact False.elim (outy _ e)
    have h := congrArg Fin.val (add_left_cancel (vi e))
    change (j.val-1)%#C = (k.val-1)%#C at h
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro j
    change w j.val ∈ D
    unfold w
    split_ifs <;> first | exact hx | exact hy | exact cd (vm _)
  · intro j k e
    change G.Adj (w j.val) (w k.val)
    by_cases h : j.val = 0
    · have k1 : k.val = 1 := by omega
      simpa [w,r,h,k1,show 1 ≠ q-1 by omega] using ix
    by_cases h' : k.val = q-1
    · have hj : j.val-1 = q-3 := by omega
      simpa [w,r,h,show j.val ≠ q-1 by omega,show k.val ≠ 0 by omega,h',hj,
        show q-1 ≠ 0 by omega] using iy.symm
    have a := va (i + Fin.ofNat #C (j.val-1))
    rw [next_eq_add_one low,add_assoc,← EvenCore.ofSucc low,show j.val-1+1=k.val-1 by omega] at a
    simpa [w,r,h,h',show j.val ≠ q-1 by omega,show k.val ≠ 0 by omega] using a
end Erdos556.OddPaths
end

-- OddBlock
section
namespace Erdos556.OddBlock
open Finset SimpleGraph Six Levels OddGeneral
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S H A B X : Finset V} {k : Nat} {z w : V}
def OddIn (S : Finset V) := ∃ l : Nat, 3 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l
def Piece (H S : Finset V) (z : V) :=
  S ⊆ H ∧ z ∈ S ∧ ∀ x ∈ S, x ≠ z → ∀ y ∈ H, G.Adj x y → y ∈ S
def NoCut (S : Finset V) :=
  ∀ z ∈ S, ∀ A B : Finset V, A.Nonempty → B.Nonempty → Disjoint A B →
    A ∪ B = S.erase z → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b
omit [DecidableRel G.Adj] in
theorem odd_size (occ : OddIn G S) : 3 ≤ #S := by
  obtain ⟨l,hl,_,v,vi,vm,_⟩ := occ
  have sub : univ.image v ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact vm _
  have b := card_le_card sub
  rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin] at b
  omega
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem triangle {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : OddIn G S := by
  let L := [a,b,c]
  let f := fun i : Fin 3 => L.get ⟨i.val,i.isLt⟩
  have nd : L.Nodup := by simp [L,ab.ne,bc.ne,ca.ne.symm]
  refine ⟨3,by decide,by decide,f,fun _ _ e => Fin.ext
    (congrArg Fin.val (List.nodup_iff_injective_get.mp nd e)),?_,?_⟩
  · intro i;fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · intro i;fin_cases i
    · exact ab
    · exact bc
    · exact ca
theorem mantel (no : ¬OddIn G S) : 4 * edges G S ≤ #S * #S := by
  have localSum (x : V) (hx : x ∈ S) :
      (∑ y ∈ N G S x, (d G S x + d G S y)) ≤ ∑ _ ∈ N G S x, #S := by
    apply sum_le_sum
    intro y hy
    obtain ⟨hy,xy⟩ := mem_filter.mp hy
    have sep : Disjoint (N G S x) (N G S y) := by
      refine disjoint_left.mpr ?_
      intro z hz hz'
      obtain ⟨hz,xz⟩ := mem_filter.mp hz
      exact no (triangle G hx hy hz xy (mem_filter.mp hz').2 xz.symm)
    unfold d
    rw [← card_union_of_disjoint sep]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  have c := sum_le_sum localSum
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at c
  rw [sum_cross_weighted] at c
  change (∑ x ∈ S, d G S x * d G S x) + (∑ x ∈ S, d G S x * d G S x) ≤
      ∑ x ∈ S, d G S x * #S at c
  rw [← sum_mul,hand] at c
  have cs := meanSq (d G S) S
  rw [hand] at cs
  by_cases h : edges G S = 0
  · simp [h]
  have p := Nat.mul_le_mul_left #S c
  rw [Nat.mul_add] at p
  have m := le_trans (Nat.add_le_add cs cs) p
  apply Nat.le_of_mul_le_mul_left (c:=2 * edges G S) (by
    rw [← Nat.mul_add] at m
    rw [show 4*edges G S=2*edges G S+2*edges G S by omega]
    rw [show #S * (2*edges G S * #S) = 2*edges G S * (#S*#S) by
      rw [Nat.mul_left_comm]] at m
    exact m) (by omega)
theorem piece_strict (st : strict G k H) (pc : Piece G H S z)
    {R : Finset V} (rs : R ⊂ S) (zr : z ∈ R) :
    edges G R + k * #S < edges G S + k * #R := by
  let X := S \ R
  have xs : X ⊆ S := sdiff_subset
  have xh : X ⊆ H := xs.trans pc.1
  have xn : 0 < #X := by
    unfold X
    rw [card_sdiff_of_subset rs.1]
    exact Nat.sub_pos_of_lt (card_lt_card rs)
  have sh := card_sdiff_add_card_eq_card xh
  have cut : H \ X ⊂ H :=
    Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun h => by rw [h] at sh; omega⟩
  have sc := st _ cut
  have ss : S \ X = R := by
    unfold X;rw [sdiff_sdiff_self_left,inter_eq_right.mpr rs.1]
  have eq : (∑ x ∈ X, d G (H \ X) x) = ∑ x ∈ X, d G R x := by
    apply sum_congr rfl
    intro x hx
    have xz : x ≠ z := fun e => (mem_sdiff.mp hx).2 (e.symm ▸ zr)
    unfold d
    congr 1
    ext y
    simp only [N,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨yh,yn⟩,adj⟩
      exact ⟨ss ▸ (mem_sdiff.mpr ⟨pc.2.2 x (xs hx) xz y yh adj,yn⟩ : y ∈ S \ X),adj⟩
    · rintro ⟨yr,adj⟩
      exact ⟨⟨pc.1 (rs.1 yr),fun h => (mem_sdiff.mp h).2 yr⟩,adj⟩
  rw [split_edges G xh,eq] at sc
  rw [split_edges G xs,ss]
  have eq' := card_sdiff_add_card_eq_card xs
  rw [ss] at eq'
  have k1 := congrArg (fun n => k*n) sh
  have k2 := congrArg (fun n => k*n) eq'
  simp only [Nat.mul_add] at k1 k2
  omega
theorem transfer (st : strict G k H) (pc : Piece G H S z) : blockStrict G k 1 S := by
  intro R rs r
  have sz := card_insert_le z R
  have ins : insert z R ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨insert_subset pc.2.1 rs,fun e => by rw [e] at sz; omega⟩
  have a := piece_strict G st pc ins (mem_insert_self ..)
  have b := Nat.mul_le_mul_left k sz
  rw [Nat.mul_add,Nat.mul_one] at b
  have e := split_edges G (subset_insert z R)
  rw [Nat.mul_one]
  omega
theorem at_most_one (st : strict G k H) (pc : Piece G H S z) :
    #(S.filter fun x => d G S x ≤ k) ≤ 1 := by
  have only (x) (hx : x ∈ S.filter fun x => d G S x ≤ k) : x = z := by
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    by_contra ne
    have sub : N G H x ⊆ N G S x := by
      intro y hy
      obtain ⟨yh,xy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨pc.2.2 _ hx ne _ yh xy,xy⟩
    exact (strict_degree G st x (pc.1 hx)).not_ge ((card_le_card sub).trans e)
  exact card_le_one.mpr fun x hx y hy => (only x hx).trans (only y hy).symm
theorem size_floor (h : blockStrict G k 1 S) (s : 2 ≤ #S) :
    2*k + 1 ≤ #S := by
  have e := h ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one] at e
  have c := bound_edges G S
  unfold pairs at c
  have step : 2*k*(#S-1) < #S*(#S-1) := by
    have a := Nat.mul_le_mul_left k s
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_right step
theorem size_avoid (h : blockStrict G k 1 S) (s : 2 ≤ #S) (hk : 4 ≤ k)
    (avoid : ¬Occurs G S (2*k+1)) : 2*k+2 ≤ #S := by
  have f := size_floor G h s
  by_contra ne
  have eq : #S = 2*k+1 := by omega
  have e := h ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one,eq] at e
  have dense : pairs (2*k+1) - (2*k+1-4) < edges G S := by
    unfold pairs
    rw [Nat.add_sub_cancel,Nat.mul_comm,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have h := Nat.mul_le_mul_left k (show 3 ≤ 2*k+1 by omega)
    omega
  apply avoid
  refine close_loose G eq (Subset.refl _) ?_ (by omega) ?_
  · intro a ha b hb nn _
    have := core_sum G (by omega) eq dense a ha b hb nn
    exact Or.inl (by omega)
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #S by omega)
    refine loose_of_prefix G [v] (by simp) (by simp) (by simp) hv hv ?_ eq
    ext x; simp; grind
theorem large_or_odd (st : strict G k H) (pc : Piece G H S z) (s : 2 ≤ #S)
    (no : ¬OddIn G S) : 4*k ≤ #S := by
  have e := transfer G st pc ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one] at e
  have c := mantel G no
  by_contra hn
  have e' : k*(#S-1) < edges G S := by
    rw [Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left k s
    omega
  have d' := Nat.mul_le_mul_right (#S-1) (show #S+1 ≤ 4*k by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one,Nat.mul_assoc] at d'
  omega
omit [DecidableRel G.Adj] in
theorem split_odd (occ : OddIn G S) (sep : A ∪ B = S.erase z)
    (no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    OddIn G (insert z A) ∨ OddIn G (insert z B) := by
  obtain ⟨l,hl,ho,v,vi,vm,ve⟩ := occ
  have : NeZero l := ⟨by omega⟩
  obtain ⟨i,hi⟩ : ∃ i : Fin l, ∀ j, v j = z → i = j := by
    by_cases ex : ∃ j, v j = z
    · obtain ⟨j,hj⟩ := ex
      exact ⟨j,fun t ht => vi (hj.trans ht.symm)⟩
    exact ⟨0,fun j h => False.elim (ex ⟨j,h⟩)⟩
  let f := fun j : Fin l => v (next i+j)
  have fi : Function.Injective f := fun _ _ h => add_left_cancel (vi h)
  have fe : ∀ j, G.Adj (f j) (f (next j)) := by
    intro j
    have a := ve (next i+j)
    rw [next_eq_add_one (by omega) (next i+j),add_assoc,← next_eq_add_one (by omega)] at a
    exact a
  have belong (j : Fin l) : f j ∈ A ∨ f j ∈ B ∨ f j = z := by
    by_cases h : f j = z
    · exact Or.inr (Or.inr h)
    have u : f j ∈ A ∪ B := sep.symm ▸ (mem_erase.mpr ⟨h,vm _⟩ : f j ∈ S.erase z)
    exact (mem_union.mp u).imp_right Or.inl
  have nz (j : Fin l) (hj : j.val+1 < l) : f j ≠ z := by
    intro e
    have t := hi (next i+j) e
    rw [next_eq_add_one (by omega),add_assoc] at t
    have eq : 1+j = (0:Fin l) := add_left_cancel (a:=i) (t.symm.trans (add_zero _).symm)
    rw [add_comm,← next_eq_add_one (by omega)] at eq
    have n := congrArg Fin.val eq
    rw [next_val_of_lt hj,Fin.val_zero] at n
    omega
  have same (j : Fin l) : f j = z ∨ (f j ∈ A ↔ f 0 ∈ A) ∧ (f j ∈ B ↔ f 0 ∈ B) := by
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero => exact .inr ⟨Iff.rfl,Iff.rfl⟩
    | succ j ih =>
      let u : Fin l := ⟨j,by omega⟩
      let w : Fin l := ⟨j+1,hj⟩
      by_cases e : f w = z
      · exact .inl e
      have hu : f u ≠ z := nz _ hj
      have prev := (ih (by omega)).resolve_left hu
      have a : G.Adj (f u) (f w) := by
        rw [show w = next u by apply Fin.ext; exact (next_val_of_lt (i:=u) hj).symm]
        exact fe u
      have s := belong u
      have t := belong w
      have h1 : f u ∈ A → f w ∈ B → False := fun h k => no _ h _ k a
      have h2 : f w ∈ A → f u ∈ B → False := fun h k => no _ h _ k a.symm
      change (f u ∈ A ↔ f 0 ∈ A) ∧ (f u ∈ B ↔ f 0 ∈ B) at prev
      right
      change (f w ∈ A ↔ f 0 ∈ A) ∧ (f w ∈ B ↔ f 0 ∈ B)
      tauto
  rcases belong 0 with ha | hb | hz
  · left; refine ⟨l,hl,ho,f,fi,fun j => mem_insert.mpr ?_,fe⟩
    exact (same j).imp_right fun h => h.1.mpr ha
  · right; refine ⟨l,hl,ho,f,fi,fun j => mem_insert.mpr ?_,fe⟩
    exact (same j).imp_right fun h => h.2.mpr hb
  · exact False.elim (nz 0 (by simp;omega) hz)
def LeastPiece (H S : Finset V) : Prop :=
  ∀ T z, Piece G H T z → OddIn G T → #S ≤ #T
theorem small_piece (global : #H ≤ 8*k+1) (st : strict G k H)
    (pc : Piece G H S w) (least : LeastPiece G H S) (proper : S ≠ H) :
    #S ≤ 4*k+2 := by
  let T := insert w (H \ S)
  have p : Piece G H T w := by
    refine ⟨insert_subset (pc.1 pc.2.1) sdiff_subset,mem_insert_self ..,?_⟩
    intro x hx xw y hy xy
    have xs := (mem_sdiff.mp ((mem_insert.mp hx).resolve_left xw)).2
    by_cases yw : y = w
    · exact mem_insert.mpr (Or.inl yw)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨hy,fun h =>
      xs (pc.2.2 y h yw x (mem_sdiff.mp ((mem_insert.mp hx).resolve_left xw)).1 xy.symm)⟩)
  have sz : #T = #H - #S + 1 := by
    unfold T
    rw [card_insert_of_notMem (by simp [pc.2.1]),card_sdiff_of_subset pc.1]
  have shr := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨pc.1,proper⟩)
  by_cases h : OddIn G T
  · have := least T _ p h
    omega
  · have := large_or_odd G st p (by omega) h
    omega
omit [DecidableRel G.Adj] in
theorem subpiece (pc : Piece G H S w) (zs : z ∈ S)
    (cover : A ∪ B = S.erase z) (no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (ext : w ∉ A ∨ S = H) : Piece G H (insert z A) z := by
  have sub : A ⊆ S.erase z := by rw [←cover];exact subset_union_left
  refine ⟨insert_subset (pc.1 zs) ((sub.trans (erase_subset ..)).trans pc.1),
    mem_insert_self ..,?_⟩
  intro x hx xz y hy xy
  have xa := (mem_insert.mp hx).resolve_left xz
  have ys : y ∈ S := by
    rcases ext with h|h
    · exact pc.2.2 x (mem_erase.mp (sub xa)).2 (by intro e;subst x;contradiction) y hy xy
    · rwa [h]
  by_cases yz : y = z
  · exact mem_insert.mpr (.inl yz)
  have yu : y ∈ A ∪ B := cover.symm ▸ (mem_erase.mpr ⟨yz,ys⟩ : y ∈ S.erase z)
  exact mem_insert_of_mem ((mem_union.mp yu).resolve_right (fun yb => no x xa y yb xy))
theorem cut_contra (global : #H ≤ 8*k+1) (hk : 4 ≤ k) (st : strict G k H)
    (pc : Piece G H S w) (least : LeastPiece G H S)
    (zs : z ∈ S) (bn : B.Nonempty) (dis : Disjoint A B) (cover : A ∪ B = S.erase z)
    (no : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (oa : OddIn G (insert z A)) : False := by
  have za : z ∉ A := by intro e; have h := mem_union_left B e;rw [cover] at h;simp at h
  have zb : z ∉ B := by intro e; have h := mem_union_right A e;rw [cover] at h;simp at h
  have sa := card_insert_of_notMem za
  have sb := card_insert_of_notMem zb
  have ha := odd_size G oa
  have bh := card_pos.mpr bn
  have sz := congrArg Finset.card cover
  rw [card_union_of_disjoint dis,card_erase_of_mem zs] at sz
  have sn := card_pos.mpr ⟨_,zs⟩
  have bad : ¬(w ∉ A ∨ S = H) := by
    intro e
    have := least _ _ (subpiece G pc zs cover no e) oa
    omega
  have wa : w ∈ A := by by_contra h;exact bad (.inl h)
  have wb : w ∉ B := disjoint_left.mp dis wa
  have hs := small_piece G global st pc least (fun h => bad (.inr h))
  have pb := subpiece G pc zs ((union_comm B A).trans cover)
    (fun b hb a ha h => no a ha b hb h.symm) (Or.inl wb)
  have big := large_or_odd G st pb (by omega) (fun h => by
    have := least _ _ pb h
    omega)
  obtain ⟨x,hx,xw⟩ := exists_mem_ne (s:=A) (by omega) w
  have xs : x ∈ S := by
    have a := mem_union_left B hx
    rw [cover] at a
    exact (mem_erase.mp a).2
  have sub : N G H x ⊆ insert z A := by
    intro y hy
    obtain ⟨yh,xy⟩ := mem_filter.mp hy
    have ys := pc.2.2 x xs xw y yh xy
    by_cases yz : y = z
    · exact mem_insert.mpr (.inl yz)
    have yu : y ∈ A ∪ B := cover.symm ▸ (mem_erase.mpr ⟨yz,ys⟩ : y ∈ S.erase z)
    exact mem_insert_of_mem ((mem_union.mp yu).resolve_right (fun yb => no x hx y yb xy))
  have a := card_le_card sub
  have b := strict_degree G st x (pc.1 xs)
  unfold d at b
  omega
theorem no_cut (global : #H ≤ 8*k+1) (hk : 4 ≤ k) (st : strict G k H)
    (pc : Piece G H S w) (least : LeastPiece G H S) (occ : OddIn G S) : NoCut G S := by
  intro z zs A B an bn dis cover
  by_contra no
  have n : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb ab => no ⟨a,ha,b,hb,ab⟩
  rcases split_odd G occ cover n with h|h
  · exact cut_contra G global hk st pc least zs bn dis cover n h
  · exact cut_contra G global hk st pc least zs an dis.symm ((union_comm B A).trans cover)
      (fun b hb a ha e => n a ha b hb e.symm) h
theorem extract (global : #H ≤ 8*k+1) (hk : 4 ≤ k) (st : strict G k H)
    (odd : OddIn G H) (avoid : ¬Occurs G H (2*k+1)) :
    ∃ S : Finset V, ∃ t : Nat, S ⊆ H ∧ 2*k+2 ≤ #S ∧ #S ≤ 8*k+1 ∧
      (t = 1 → #S ≤ 4*k+2) ∧ t ≤ 1 ∧ blockStrict G k t S ∧
      #(S.filter fun x => d G S x ≤ k) ≤ 1 ∧ OddIn G S ∧ NoCut G S := by
  classical
  let P : Finset V → Prop := fun S => OddIn G S ∧ ∃ z, Piece G H S z
  have n := odd_size G odd
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < #H by omega)
  have whole : P H := ⟨odd,v,Subset.refl _,hv,fun _ _ _ _ h _ => h⟩
  obtain ⟨S,hS,hm⟩ := exists_min_image (H.powerset.filter P) card
    ⟨H,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),whole⟩⟩
  obtain ⟨occ,w,pc⟩ := (mem_filter.mp hS).2
  have least : LeastPiece G H S := fun T z pt ot =>
    hm T (mem_filter.mpr ⟨mem_powerset.mpr pt.1,ot,z,pt⟩)
  have free : ¬Occurs G S (2*k+1) := by
    rintro ⟨f,fi,fm,fa⟩
    exact avoid ⟨f,fi,fun i => pc.1 (fm i),fa⟩
  have bl := transfer G st pc
  have lo := size_avoid G bl (by have := odd_size G occ;omega) hk free
  have low := at_most_one G st pc
  have nc := no_cut G global hk st pc least occ
  by_cases eq : S = H
  · subst S
    exact ⟨H,0,Subset.refl _,lo,global,by simp,by decide,strict_block G st,low,occ,nc⟩
  · exact ⟨S,1,pc.1,lo,(card_le_card pc.1).trans global,fun _ =>
      small_piece G global st pc least eq,le_rfl,bl,low,occ,nc⟩
end Erdos556.OddBlock
end

-- OddLinkage
section
namespace Erdos556.OddLinkage
open Finset SimpleGraph OddBlock
variable {V : Type} (G : SimpleGraph V)
structure Exit (S Y : Finset V) (x : V) (a : List V) : Prop where
  head : a.head? = some x
  nd : a.Nodup
  chain : a.IsChain G.Adj
  inside : ∀ u ∈ a, u ∈ S
  stop : ∀ u ∈ a.getLast?, u ∈ Y
  interior : ∀ u ∈ a, u ∈ Y → a.getLast? = some u
def Linked (S Y : Finset V) (x y : V) :=
  ∃ a b : List V, Exit G S Y x a ∧ Exit G S Y y b ∧ a.Disjoint b
def Good (S Y : Finset V) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Linked G S Y x y
variable {S T U Y : Finset V} {x y u v : V} {a b L : List V}
theorem root (hx : x ∈ Y) : Exit G Y Y x [x] := by
  constructor <;> simp [hx]
theorem symm {G : SimpleGraph V} (e : Linked G S Y x y) : Linked G S Y y x := by
  obtain ⟨a,b,ha,hb,ds⟩ := e
  exact ⟨b,a,hb,ha,ds.symm⟩
variable [DecidableEq V]
structure Arm (T U : Finset V) (x u : V) (a : List V) : Prop where
  head : (a ++ [u]).head? = some x
  nd : a.Nodup
  chain : (a ++ [u]).IsChain G.Adj
  outside : ∀ r ∈ a, r ∈ U \ T
theorem trivialArm (u : V) : Arm G T U u u [] := by constructor <;> simp
theorem arm_away (p : Arm G T U x u a) (e : Exit G T Y y b) : a.Disjoint b :=
  List.disjoint_left.mpr fun _ hr hb => (mem_sdiff.mp (p.outside _ hr)).2 (e.inside _ hb)
theorem join (tu : T ⊆ U) (yt : Y ⊆ T) (p : Arm G T U x u a)
    (e : Exit G T Y u b) : Exit G U Y x (a ++ b) := by
  have ne : b ≠ [] := by intro h;have := e.head;simp [h] at this
  have last : (a ++ b).getLast? = b.getLast? := by
    rw [List.getLast?_append,List.getLast?_eq_getLast_of_ne_nil ne];rfl
  refine ⟨?_,List.nodup_append.mpr ⟨p.nd,e.nd,
    List.disjoint_iff_ne.mp (arm_away G p e)⟩,?_,?_,?_,?_⟩
  · rw [List.head?_append,e.head]
    simpa only [List.head?_append,List.head?_cons] using p.head
  · obtain ⟨pc,_,edge⟩ := List.isChain_append.mp p.chain
    apply pc.append e.chain
    rw [e.head]
    exact edge
  · intro w hw
    rcases List.mem_append.mp hw with h|h
    · exact (mem_sdiff.mp (p.outside _ h)).1
    · exact tu (e.inside _ h)
  · rw [last];exact e.stop
  · intro w hw hwy
    rw [last]
    exact e.interior w ((List.mem_append.mp hw).resolve_left
      (fun h => (mem_sdiff.mp (p.outside _ h)).2 (yt hwy))) hwy
theorem pairArms (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v)
    (p : Arm G T U x u a) (q : Arm G T U y v b) (ds : a.Disjoint b) :
    Linked G U Y x y := by
  obtain ⟨r,s,hr,hs,sep⟩ := good u hu v hv ne
  exact ⟨_,_,join G tu yt p hr,join G tu yt q hs,List.disjoint_append_left.mpr
    ⟨List.disjoint_append_right.mpr ⟨ds,arm_away G p hs⟩,
      List.disjoint_append_right.mpr ⟨(arm_away G q hr).symm,sep⟩⟩⟩
structure Ear (T U : Finset V) (u v : V) (L : List V) : Prop where
  nd : L.Nodup
  chain : (u :: (L ++ [v])).IsChain G.Adj
  outside : ∀ r ∈ L, r ∈ U \ T
theorem left (h : Ear G T U u v (a ++ x :: b)) : Arm G T U x u (x :: a.reverse) := by
  have e : ((a ++ [x]) ++ b).Nodup := by simpa using h.nd
  have c : ((u :: (a ++ [x])) ++ (b ++ [v])).IsChain G.Adj := by
    simpa using h.chain
  have rev := c.left_of_append
  have r : (u :: (a ++ [x])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (rev.imp (fun _ _ e => e.symm))
  refine ⟨rfl,?_,?_,?_⟩
  · simpa using (List.nodup_reverse.mpr e.of_append_left)
  · simpa using r
  · intro w hw
    apply h.outside
    simp at hw ⊢;tauto
theorem right (h : Ear G T U u v (a ++ x :: b)) : Arm G T U x v (x :: b) := by
  have c : ((u :: a) ++ ((x :: b) ++ [v])).IsChain G.Adj := by simpa using h.chain
  exact ⟨rfl,h.nd.of_append_right,c.right_of_append,
    fun w hw => h.outside _ (List.mem_append_right a hw)⟩
theorem ordered (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v) {m : List V}
    (h : Ear G T U u v (a ++ x :: (m ++ y :: b))) :
    Linked G U Y x y := by
  have e : Ear G T U u v ((a ++ x :: m) ++ y :: b) := by simpa using h
  have ds : (a ++ [x]).Disjoint (m ++ y :: b) := by
    apply List.disjoint_iff_ne.mpr
    exact (List.nodup_append.mp
      (show ((a ++ [x]) ++ (m ++ y :: b)).Nodup by simpa using h.nd)).2.2
  refine pairArms G good tu yt hu hv ne (left G h) (right G e) ?_
  have d := List.disjoint_reverse_left.mpr ((List.disjoint_append_right.mp ds).2)
  simpa using d
theorem extend (good : Good G T Y) (tu : T ⊆ U) (yt : Y ⊆ T)
    (hu : u ∈ T) (hv : v ∈ T) (ne : u ≠ v)
    (h : Ear G T U u v L) (cover : ∀ r ∈ U, r ∈ T ∨ r ∈ L) :
    Good G U Y := by
  have one (x y : V) (hx : x ∈ L) (hy : y ∈ T) : Linked G U Y x y := by
    obtain ⟨a,b,e⟩ := List.mem_iff_append.mp hx
    have q := e ▸ h
    by_cases eq : u = y
    · exact pairArms G good tu yt hv hy (by grind) (right G q) (trivialArm G y) (by simp)
    exact pairArms G good tu yt hu hy eq (left G q) (trivialArm G y) (by simp)
  intro x hx y hy xy
  rcases cover x hx with xt|xl <;> rcases cover y hy with yt'|yl
  · exact pairArms G good tu yt xt yt' xy (trivialArm G x) (trivialArm G y) (by simp)
  · exact symm (one _ _ yl xt)
  · exact one _ _ xl yt'
  · obtain ⟨a,b,e⟩ := List.mem_iff_append.mp xl
    rw [e] at yl h
    rcases List.mem_append.mp yl with ya|yb
    · obtain ⟨p,m,rfl⟩ := List.mem_iff_append.mp ya
      exact symm (ordered G good tu yt hu hv ne (a:=p) (m:=m) (b:=b) (by simpa using h))
    · obtain ⟨m,r,rfl⟩ := List.mem_iff_append.mp ((List.mem_cons.mp yb).resolve_left xy.symm)
      exact ordered G good tu yt hu hv ne h
def Reach (T S : Finset V) (u x : V) :=
  ∃ a : List V, Arm G T S x u a ∧ a ≠ []
theorem cross (nc : NoCut G S) (ts : T ⊆ S) (big : 2 ≤ #T) (proper : T ≠ S) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ∃ L : List V, L ≠ [] ∧ Ear G T S u v L := by
  classical
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < #T by omega)
  have small := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ts,proper⟩)
  have e : T.erase w ∪ (S \ T) = S.erase w := by
    ext x
    simp only [mem_union,mem_erase,mem_sdiff]
    grind
  have dn : (S \ T).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset ts]; omega)
  have sep : Disjoint (T.erase w) (S \ T) := disjoint_sdiff.mono_left (erase_subset ..)
  obtain ⟨u,ut,x,xs,ux⟩ := nc w (ts hw) _ _ (card_pos.mp (by rw [card_erase_of_mem hw];omega)) dn sep e
  have um := (mem_erase.mp ut).2
  let R := (S \ T).filter (Reach G T S u)
  have xr : x ∈ R := mem_filter.mpr ⟨xs,[x],⟨rfl,by simp,by simp [ux.symm],
    by simpa using xs⟩,by simp⟩
  have rs : R ⊆ S.erase u := by
    intro a ha
    have p := mem_sdiff.mp (mem_filter.mp ha).1
    exact mem_erase.mpr ⟨fun e => p.2 (e.symm ▸ um),p.1⟩
  obtain ⟨z,zt,zu⟩ := exists_mem_ne big u
  have zf : z ∈ S.erase u \ R := mem_sdiff.mpr ⟨mem_erase.mpr ⟨zu,ts zt⟩,
    fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 zt⟩
  obtain ⟨a,ar,b,br,ab⟩ := nc u (ts um) _ _ ⟨x,xr⟩ ⟨z,zf⟩ disjoint_sdiff
    (union_sdiff_of_subset rs)
  obtain ⟨L,p,nl⟩ := (mem_filter.mp ar).2
  obtain ⟨be,bn⟩ := mem_sdiff.mp br
  obtain ⟨bu,bs⟩ := mem_erase.mp be
  obtain ⟨r,t,rfl⟩ := List.exists_cons_of_ne_nil nl
  have ra : r = a := Option.some.inj p.head
  subst r
  have bt : b ∈ T := by
    by_contra hn
    have b0 : b ∈ S \ T := mem_sdiff.mpr ⟨bs,hn⟩
    have out (w) (hw : w ∈ a :: t) : w ∈ R := by
      obtain ⟨s,d,e⟩ := List.mem_iff_append.mp hw
      refine mem_filter.mpr ⟨p.outside _ hw,w :: d,⟨rfl,?_,?_,?_⟩,by simp⟩
      · exact (show (s ++ w :: d).Nodup from e ▸ p.nd).of_append_right
      · have q := p.chain
        rw [e,List.append_assoc] at q
        exact q.right_of_append
      · intro v hv;apply p.outside;rw [e];exact List.mem_append_right s hv
    exact bn (mem_filter.mpr ⟨b0,b :: a :: t,
      ⟨rfl,List.nodup_cons.mpr ⟨fun h => bn (out _ h),p.nd⟩,
        List.IsChain.cons_cons ab.symm p.chain,by
          intro z hz; rcases List.mem_cons.mp hz with rfl|h
          · exact b0
          · exact p.outside _ h⟩,by simp⟩)
  refine ⟨u,um,b,bt,bu.symm,(a :: t).reverse,by simp,
    ⟨List.nodup_reverse.mpr p.nd,?_,fun w hw => p.outside _ (List.mem_reverse.mp hw)⟩⟩
  have h : (b :: ((a :: t) ++ [u])).IsChain G.Adj :=
    List.IsChain.cons_cons ab.symm p.chain
  have r : (b :: ((a :: t) ++ [u])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)
  simpa using r
theorem two (nc : NoCut G S) (sub : Y ⊆ S) (size : 2 ≤ #Y) (x y : V)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : Linked G S Y x y := by
  classical
  let P := fun T => Y ⊆ T ∧ Good G T Y
  have py : P Y := ⟨Subset.refl _,fun u hu v hv uv =>
    ⟨[u],[v],root G hu,root G hv,by simp [uv.symm]⟩⟩
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powerset.filter P) card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub,py⟩⟩
  obtain ⟨ts,yt,good⟩ := mem_filter.mp hT
  have t := mem_powerset.mp ts
  by_cases e : T = S
  · subst T
    exact good _ hx _ hy ne
  obtain ⟨u,ut,v,vt,uv,L,np,h⟩ := cross G nc t (size.trans (card_le_card yt)) e
  let U := T ∪ L.toFinset
  have us : U ⊆ S := union_subset t (fun _ h' =>
    (mem_sdiff.mp (h.outside _ (List.mem_toFinset.mp h'))).1)
  have tu : T ⊆ U := subset_union_left
  have ear : Ear G T U u v L := ⟨h.nd,h.chain,fun w hw =>
    mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr hw),
      (mem_sdiff.mp (h.outside _ hw)).2⟩⟩
  have gu := extend G good tu yt ut vt uv ear (fun _ hm =>
    (mem_union.mp hm).imp_right List.mem_toFinset.mp)
  have eq := eq_of_subset_of_card_le tu (best U (mem_filter.mpr
    ⟨mem_powerset.mpr us,yt.trans tu,gu⟩))
  obtain ⟨a,b,he⟩ := List.exists_cons_of_ne_nil np
  have al : a ∈ L := by rw [he];simp
  have au : a ∈ U := mem_union_right _ (List.mem_toFinset.mpr al)
  exact False.elim ((mem_sdiff.mp (h.outside _ al)).2 (eq.symm ▸ au))
end Erdos556.OddLinkage
end

-- OddEar
section
namespace Erdos556.OddEar
open Finset SimpleGraph Six Levels OddGeneral
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D : Finset V} {v : ℕ → V} {p k r : ℕ}
structure Ear (G : SimpleGraph V) (S D : Finset V) (p : ℕ) (v : ℕ → V) : Prop where
  start : v 0 ∈ D
  stop : v (p+1) ∈ D
  internal : ∀ i, 1 ≤ i → i ≤ p → v i ∈ S \ D
  inj : ∀ i j, i ≤ p+1 → j ≤ p+1 → v i = v j → i = j
  edge : ∀ i, i ≤ p → G.Adj (v i) (v (i+1))
structure Least (G : SimpleGraph V) (S D : Finset V) (r p : ℕ) (v : ℕ → V) : Prop
    extends Ear G S D p v where
  eligible : r ≤ p
  least : ∀ n, r ≤ n → n < p → ∀ w, ¬ Ear G S D n w
omit [DecidableRel G.Adj] in
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem trim {x : V} {Q : Finset V} {L : List V}
    (e : OddLinkage.Exit G S D x L) (hx : x ∈ Q) :
    ∃ y ∈ Q, ∃ a : List V, OddLinkage.Exit G S D y (y::a) ∧
      (∀ z ∈ a, z ∉ Q) ∧ (y::a) ⊆ L := by
  classical
  have h : ∃ y ∈ L, y ∈ Q := ⟨x,List.mem_of_mem_head? e.head,hx⟩
  clear hx
  induction L generalizing x with
  | nil => simp at h
  | cons u L ih =>
    by_cases rest : ∃ y ∈ L, y ∈ Q
    · have ne : L ≠ [] := by intro a; simp [a] at rest
      have last : (u::L).getLast? = L.getLast? := by cases L <;> simp_all
      let z := L.head ne
      have tail : OddLinkage.Exit G S D z L := by
        refine ⟨List.head?_eq_some_head ne,(List.nodup_cons.mp e.nd).2,e.chain.tail,
          fun v hv => e.inside _ (List.mem_cons_of_mem _ hv),?_,?_⟩
        · rw [← last]; exact e.stop
        · intro v hv vd
          rw [← last]
          exact e.interior v (List.mem_cons_of_mem _ hv) vd
      obtain ⟨y,yq,a,m,n,sub⟩ := ih tail rest
      exact ⟨y,yq,a,m,n,fun _ hv => List.mem_cons_of_mem _ (sub hv)⟩
    have eq := e.head
    simp only [List.head?_cons,Option.some.injEq] at eq
    subst x
    push Not at rest
    obtain ⟨y,hy,hq⟩ := h
    have q : u ∈ Q := by
      rcases List.mem_cons.mp hy with rfl|m
      · exact hq
      exact False.elim (rest y m hq)
    exact ⟨u,q,L,e,rest,fun _ hv => hv⟩
end Erdos556.OddEar
end

-- OddLong
section
namespace Erdos556.OddLong
open Finset SimpleGraph Six Levels OddBlock OddLinkage
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S Y T : Finset V} {k n : Nat}
section Colouring
omit [DecidableRel G.Adj]
variable {f g : V → Nat} {x y : V} {L : List V}
def cutGraph (f : V → Nat) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ f x % 2 ≠ f y % 2
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ e => e.2 rfl⟩
omit [DecidableEq V] in
theorem chainMod (a : L.head? = some x) (b : L.getLast? = some y)
    (p : L.IsChain (cutGraph G f).Adj) : (f x + L.length)%2 = (f y + 1)%2 := by
  obtain ⟨l,rfl⟩ := List.head?_eq_some_iff.mp a
  induction l generalizing x with
  | nil =>
    have h : x=y := Option.some.inj b
    rw [h];rfl
  | cons z l ih =>
    obtain ⟨⟨_,ne⟩,rest⟩ := List.isChain_cons_cons.mp p
    have h := ih (x:=z) rfl (by rwa [List.getLast?_cons_cons] at b) rest
    rw [List.length_cons];omega
end Colouring
end Erdos556.OddLong
end

-- OddBip
section
namespace Erdos556.OddBip
open Finset SimpleGraph Levels OddBlock OddLong
variable {V : Type} (G : SimpleGraph V) {S : Finset V} {x y z : V} {f : V → Nat}
def Flip (S : Finset V) (x : V) (f : V → Nat) (z : V) :=
  ∃ (L : List V) (w : V), L.head? = some z ∧ L.getLast? = some w ∧
    L.Nodup ∧ L.IsChain G.Adj ∧ (∀ u ∈ L, u ∈ S) ∧ G.Adj x w ∧ f w%2 = 1
theorem spread (hz : Flip G S x f z) (ys : y ∈ S) (zy : G.Adj z y) : Flip G S x f y := by
  obtain ⟨L,w,hd,tl,nd,ch,mem,xw,fw⟩ := hz
  by_cases ym : y ∈ L
  · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp ym
    rw [List.getLast?_append_of_ne_nil _ (by simp)] at tl
    exact ⟨y :: b,w,rfl,tl,nd.of_append_right,ch.right_of_append,
      fun u hu => mem _ (List.mem_append_right a hu),xw,fw⟩
  refine ⟨y::L,w,rfl,?_,List.nodup_cons.mpr ⟨ym,nd⟩,?_,?_,xw,fw⟩
  · obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp hd
    rwa [List.getLast?_cons_cons]
  · obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp hd
    exact List.IsChain.cons_cons zy.symm ch
  · intro u hu
    rcases List.mem_cons.mp hu with rfl|h
    · exact ys
    · exact mem _ h
theorem close {P : List V} (nd : P.Nodup) (chain : P.IsChain G.Adj)
    (mem : ∀ u ∈ P, u ∈ S) (head : P.head? = some x) (last : P.getLast? = some y)
    (xy : G.Adj x y) : Occurs G S P.length := by
  have nz : P ≠ [] := by intro e;simp [e] at head
  let w := fun i : Nat => P[i]?.getD x
  have atP (i : Nat) (hi : i < P.length) : w i = P[i] := by
    simp [w,List.getElem?_eq_getElem hi]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro i hi;rw [atP _ hi];exact mem _ (List.getElem_mem _)
  · intro i j hi hj e;rw [atP _ hi,atP _ hj] at e;exact nd.getElem_inj_iff.mp e
  · intro i hi;rw [atP _ (by omega),atP _ hi];exact chain.getElem i hi
  · have pos : 0 < P.length := List.length_pos_of_ne_nil nz
    rw [List.head?_eq_some_head nz,List.head_eq_getElem] at head
    rw [List.getLast?_eq_getLast_of_ne_nil nz,List.getLast_eq_getElem] at last
    rw [atP _ (by omega),atP _ pos,Option.some.inj head,Option.some.inj last]
    exact xy.symm
theorem agree [DecidableEq V] (h : ¬OddIn G (insert x S)) (nx : x ∉ S)
    (proper : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u%2 ≠ f v%2)
    (ys : y ∈ S) (xy : G.Adj x y) : Flip G S x f y ↔ f y%2=1 := by
  constructor
  · rintro ⟨L,w,hd,tl,nd,ch,mem,xw,fw⟩
    have p : L.IsChain (cutGraph G f).Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have e := ch.getElem i hi
      exact ⟨e,proper _ (mem _ (List.getElem_mem _)) _ (mem _ (List.getElem_mem _)) e⟩
    have alt := chainMod G hd tl p
    by_contra bad
    have nz : L ≠ [] := by intro e;simp [e] at hd
    have pos := List.length_pos_of_ne_nil nz
    have nd' := List.nodup_cons.mpr (show x ∉ L ∧ L.Nodup from ⟨fun hx => nx (mem _ hx),nd⟩)
    have ch' : (x :: L).IsChain G.Adj := by
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hd
      exact List.IsChain.cons_cons xy ch
    have tl' : (x :: L).getLast? = some w := by
      obtain ⟨r,rfl⟩ := List.head?_eq_some_iff.mp hd
      rwa [List.getLast?_cons_cons]
    have mem' : ∀ u ∈ x :: L, u ∈ insert x S := by
      intro u hu
      exact mem_insert.mpr ((List.mem_cons.mp hu).imp_right (mem _))
    have cyc := close G nd' ch' mem' rfl tl' xw
    rw [List.length_cons] at cyc
    exact h ⟨_,by omega,by omega,cyc⟩
  · intro fy
    exact ⟨[y],y,rfl,rfl,by simp,by simp,by simp [ys],xy,fy⟩
theorem colour (h : ¬OddIn G S) :
    ∃ f : V → Nat, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u%2 ≠ f v%2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert x S nx ih =>
    have sub : ¬OddIn G S := by
      rintro ⟨l,hl,par,v,vi,vs,va⟩
      exact h ⟨l,hl,par,v,vi,fun i => mem_insert_of_mem (vs i),va⟩
    obtain ⟨f,p⟩ := ih sub
    let g := fun y => if y=x then 1 else if Flip G S x f y then f y+1 else f y
    have old (y) (hy : y ∈ S) :
        g y = if Flip G S x f y then f y+1 else f y := by
      simp [g,show y ≠ x from fun e => nx (e ▸ hy)]
    have new (y) (hy : y ∈ S) (xy : G.Adj x y) : g x%2 ≠ g y%2 := by
      rw [show g x=1 by simp [g],old _ hy,agree G h nx p hy xy]
      split <;> omega
    refine ⟨g,?_⟩
    intro u hu v hv e
    rcases mem_insert.mp hu with rfl|us
    · exact new v ((mem_insert.mp hv).resolve_left e.ne.symm) e
    rcases mem_insert.mp hv with rfl|vs
    · exact (new u us e.symm).symm
    have iff : Flip G S x f u ↔ Flip G S x f v :=
      ⟨fun m => spread G m vs e,fun m => spread G m us e.symm⟩
    have ne := p u us v vs e
    rw [old u us,old v vs,iff]
    split <;> omega
theorem bipOfNoOdd (h : ¬OddIn G S) :
    ∃ side : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → side x ≠ side y := by
  obtain ⟨f,hf⟩ := colour G h
  refine ⟨fun z => decide (f z%2=1),?_⟩
  intro x hx y hy xy e
  have ne := hf x hx y hy xy
  simp only [decide_eq_decide] at e
  omega
end Erdos556.OddBip
end

namespace Erdos556.Repair

theorem sideLawExact [hh : Fact SideStructure] {m k : ℕ} {c : Coloring m} {g : Color}
    (hk : 4 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1)) : SideLaw c g k := by
  apply hh.out m k hk c.color c.symm _ g
  rintro ⟨f,r,fi,e⟩
  exact avoid ⟨f,r,fun _ _ h => fi h,e⟩

end Erdos556.Repair
section
variable [Fact SideStructure]
variable [Fact EarlyCap]

-- OddAggregate
section
namespace Erdos556.OddAggregate
open Finset SimpleGraph Six Levels OddGeneral
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype V]
def pair (A B : Finset V) (x y : V) : ℕ :=
  if x ∈ A ∧ y ∈ B ∧ G.Adj x y then 1 else 0
theorem pairSum (A B : Finset V) :
    ∑ x, ∑ y, pair G A B x y = ∑ x ∈ A, d G B x := by
  calc
    _ = ∑ x, if x ∈ A then d G B x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ A
      · rw [if_pos hx]
        unfold d N
        rw [card_filter,← univ_inter B,← sum_ite_mem]
        simp [pair,hx,ite_and]
      simp [pair,hx]
    _ = _ := by rw [sum_ite_mem,univ_inter]
theorem pairSwap (A B : Finset V) :
    ∑ x, ∑ y, pair G A B x y = ∑ x, ∑ y, pair G B A x y := by
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [pair,G.adj_comm (u:=y) (v:=x)]
  grind
end
end Erdos556.OddAggregate
end

-- OddSmallRound
section
namespace Erdos556.OddSmallRound
open Finset SimpleGraph Six Levels OddGeneral OddAggregate
variable {m k : ℕ} {c : Coloring m}
private def value (k x : ℕ) := x*x+4*k*x
private def total (f : Vertex m → Vertex m → ℕ) := ∑ x, ∑ y, f x y
private def box (A B : Finset (Vertex m)) (x y : Vertex m) := if x ∈ A ∧ y ∈ B then 1 else 0
private def piece (A : Finset (Vertex m)) (s : Vertex m → Bool) (b : Bool) := A.filter (s · = b)
private def cross (A : Finset (Vertex m)) (s : Vertex m → Bool) (x y : Vertex m) :=
  if x ∈ A ∧ y ∈ A ∧ s x ≠ s y then 1 else 0
private def both (U : Finset (Vertex m)) (s t : Vertex m → Bool) (x y : Vertex m) :=
  if x ∈ U ∧ y ∈ U ∧ s x ≠ s y ∧ t x ≠ t y then 1 else 0
private theorem sumBox (A B : Finset (Vertex m)) : total (box A B) = #A * #B := by
  unfold total box
  have row (x : Vertex m) :
      (∑ y : Vertex m, if x ∈ A ∧ y ∈ B then 1 else 0 : ℕ) = if x ∈ A then #B else 0 := by
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [row]
  rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
private theorem split (A : Finset (Vertex m)) (s : Vertex m → Bool) :
    #(piece A s true) + #(piece A s false) = #A := by
  simpa [piece] using card_filter_add_card_filter_not (s:=A) (fun x => s x = true)
private theorem totalAdd (f g : Vertex m → Vertex m → ℕ) :
    total (fun x y => f x y + g x y) = total f + total g := by
  simp only [total,sum_add_distrib]
private theorem sumCross (A : Finset (Vertex m)) (s : Vertex m → Bool) :
    2 * total (cross A s) ≤ #A * #A := by
  let a := piece A s true
  let b := piece A s false
  have eq : cross A s = fun x y => box a b x y + box b a x y := by
    funext x y
    cases p : s x <;> cases q : s y <;> simp [cross,box,a,b,piece,p,q]
  have ab : #a + #b = #A := split A s
  rw [eq,totalAdd,sumBox,sumBox,←ab]
  have prod : #a * #b + #b * #a ≤ #a * #a + #b * #b := by
    rcases le_total #a #b with h|h
    · have p := Nat.mul_le_mul_right (#b-#a) h
      rw [Nat.mul_sub,Nat.mul_sub] at p
      have y := Nat.mul_le_mul_left #a h
      have z := Nat.mul_le_mul_left #b h
      omega
    have p := Nat.mul_le_mul_right (#a-#b) h
    rw [Nat.mul_sub,Nat.mul_sub] at p
    have y := Nat.mul_le_mul_left #a h
    have z := Nat.mul_le_mul_left #b h
    omega
  simp only [Nat.add_mul,Nat.mul_add]
  omega
private theorem opposite {x y : ℕ} (hx : x ≤ 2*k) (hy : y ≤ 2*k) :
    2*k*(x+y) ≤ x*y + 2*k*(2*k) := by
  have p := Nat.mul_le_mul_right (2*k-y) hx
  rw [Nat.mul_sub,Nat.mul_sub] at p
  have q := Nat.mul_le_mul_left x hy
  have z := Nat.mul_le_mul_left (2*k) hy
  rw [Nat.mul_comm x (2*k)] at p q
  rw [Nat.mul_add];omega
private theorem sumBoth (U : Finset (Vertex m)) (s t : Vertex m → Bool)
    (cap : ∀ a b, #(piece (piece U s a) t b) ≤ 2*k) :
    4*k*(#U-4*k) ≤ total (both U s t) := by
  let F := fun a b => piece (piece U s a) t b
  have eq : both U s t = fun x y => (box (F true true) (F false false) x y +
      box (F false false) (F true true) x y) + (box (F true false) (F false true) x y +
      box (F false true) (F true false) x y) := by
    funext x y
    cases a : s x <;> cases b : s y <;> cases p : t x <;> cases q : t y <;>
      simp [both,box,F,piece,a,b,p,q]
  rw [eq,totalAdd,totalAdd,totalAdd,sumBox,sumBox,sumBox,sumBox]
  have ord : #(F true true)+#(F false false)+(#(F true false)+#(F false true)) = #U := by
    unfold F
    have a := split (piece U s true) t
    have b := split (piece U s false) t
    have h := split U s
    omega
  have p := opposite (cap true true) (cap false false)
  have q := opposite (cap true false) (cap false true)
  have u := Nat.add_le_add p q
  change 2*k*(#(F true true)+#(F false false))+2*k*(#(F true false)+#(F false true)) ≤
    #(F true true) * #(F false false)+2*k*(2*k)+(#(F true false) * #(F false true)+2*k*(2*k)) at u
  rw [← Nat.mul_add,ord] at u
  rw [Nat.mul_sub,Nat.mul_comm #(F false false),Nat.mul_comm #(F false true)]
  have a : 4*k * #U = 2*(2*k * #U) := by grind
  have b : 4*k*(4*k) = 4*(2*k*(2*k)) := by grind
  omega
private theorem arrange (f : Color → ℕ) : ∃ i j g, i ≠ j ∧ i ≠ g ∧ j ≠ g ∧
    f j ≤ f i ∧ f g ≤ f j := by
  by_cases h : f 0 ≤ f 1
  · by_cases a : f 1 ≤ f 2
    · exact ⟨2,1,0,by decide,by decide,by decide,a,h⟩
    by_cases b : f 0 ≤ f 2
    · exact ⟨1,2,0,by decide,by decide,by decide,by omega,b⟩
    exact ⟨1,0,2,by decide,by decide,by decide,h,by omega⟩
  by_cases a : f 0 ≤ f 2
  · exact ⟨2,0,1,by decide,by decide,by decide,a,by omega⟩
  by_cases b : f 1 ≤ f 2
  · exact ⟨0,2,1,by decide,by decide,by decide,by omega,b⟩
  exact ⟨0,1,2,by decide,by decide,by decide,by omega,by omega⟩
private theorem allThree : ∀ i j g : Color, i ≠ j → i ≠ g → j ≠ g →
    ∀ u : Color, u=i ∨ u=j ∨ u=g := by decide +kernel
private theorem edgeTotal (c : Coloring m) {i j g : Color}
    (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g) (eq : m = 8*k+1) :
    edges (c.colourGraph i) univ + edges (c.colourGraph j) univ +
      edges (c.colourGraph g) univ = 4*k*m := by
  let F := fun h => pair (c.colourGraph h) univ univ
  have each (x y : Vertex m) :
      F i x y + F j x y + F g x y = if x=y then 0 else 1 := by
    have d := allThree i j g ij ig jg (c.color x y)
    simp only [F,pair,mem_univ,true_and]
    change (if x ≠ y ∧ c.color x y = i then 1 else 0) +
      (if x ≠ y ∧ c.color x y = j then 1 else 0) +
      (if x ≠ y ∧ c.color x y = g then 1 else 0) = _
    split_ifs <;> grind
  have row (x : Vertex m) : (∑ y, if x=y then (0:ℕ) else 1) = 8*k := by
    have a := sum_congr (s₁:=univ) rfl fun y _ =>
      (show (if x=y then (0:ℕ) else 1) + (if x=y then 1 else 0) = 1 by split <;> decide)
    rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),sum_const,smul_eq_mul,
      card_univ,Fintype.card_fin,mul_one] at a
    omega
  have all := sum_congr (s₁:=univ) rfl fun x _ => sum_congr (s₁:=univ) rfl fun y _ => each x y
  simp only [F,sum_add_distrib,pairSum,hand,row,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin] at all
  have id : m*(8*k)=2*(4*k*m) := by grind
  omega
private theorem duplicate (c : Coloring m) {i j : Color} (ij : i ≠ j)
    {A B : Finset (Vertex m)} {s t : Vertex m → Bool}
    (sa : ∀ x ∈ A, ∀ y ∈ A, (c.colourGraph i).Adj x y → s x ≠ s y)
    (tb : ∀ x ∈ B, ∀ y ∈ B, (c.colourGraph j).Adj x y → t x ≠ t y) :
    2*edges (c.colourGraph i) A + 2*edges (c.colourGraph j) B +
      total (both (A ∩ B) s t) ≤ total (cross A s) + total (cross B t) := by
  let F := pair (c.colourGraph i) A A
  let G := pair (c.colourGraph j) B B
  have step (x y : Vertex m) :
      F x y + G x y + both (A ∩ B) s t x y ≤ cross A s x y + cross B t x y := by
    have u : F x y = 0 ∨ F x y = 1 ∧ cross A s x y = 1 ∧ c.color x y = i := by
      unfold F pair
      split
      · next h => exact Or.inr ⟨rfl,if_pos ⟨h.1,h.2.1,sa x h.1 y h.2.1 h.2.2⟩,h.2.2.2⟩
      exact Or.inl rfl
    have v : G x y = 0 ∨ G x y = 1 ∧ cross B t x y = 1 ∧ c.color x y = j := by
      unfold G pair
      split
      · next h => exact Or.inr ⟨rfl,if_pos ⟨h.1,h.2.1,tb x h.1 y h.2.1 h.2.2⟩,h.2.2.2⟩
      exact Or.inl rfl
    have f : F x y + G x y ≤ 1 := by
      rcases u with h|⟨a,b,d⟩ <;> rcases v with h'|⟨a',b',d'⟩ <;>
        first | omega | exact False.elim (ij (d.symm.trans d'))
    unfold both
    split
    · next h =>
      obtain ⟨a,b⟩ := mem_inter.mp h.1
      obtain ⟨a',b'⟩ := mem_inter.mp h.2.1
      rw [show cross A s x y=1 from if_pos ⟨a,a',h.2.2.1⟩,
        show cross B t x y=1 from if_pos ⟨b,b',h.2.2.2⟩]
      omega
    omega
  have z := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => step x y
  simp only [F,G,sum_add_distrib,pairSum,hand] at z
  exact z
private theorem individual (c : Coloring m) {g : Color} {A : Finset (Vertex m)}
    {s : Vertex m → Bool}
    (sa : ∀ x ∈ A, ∀ y ∈ A, (c.colourGraph g).Adj x y → s x ≠ s y) :
    2*edges (c.colourGraph g) A ≤ total (cross A s) := by
  have step (x y : Vertex m) : pair (c.colourGraph g) A A x y ≤ cross A s x y := by
    unfold pair
    split
    · next h => exact le_of_eq (if_pos ⟨h.1,h.2.1,sa x h.1 y h.2.1 h.2.2⟩).symm
    exact Nat.zero_le _
  have z := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => step x y
  rw [pairSum,hand] at z
  exact z
private theorem balance {A : Finset (Vertex m)} (h : A = ∅ ∨ 4*k < #A) :
    #A * #A + 4*(k * #(univ \ A)) = value k (#A-4*k) + 4*k*m := by
  have v : #(univ \ A) + #A = m := (card_sdiff_add_card_eq_card (subset_univ A)).trans (by simp)
  have z := congrArg (fun q => 4*k*q) v
  rw [Nat.mul_add] at z
  rw [←Nat.mul_assoc]
  unfold value
  rcases h with h|h
  · subst A
    simp at z ⊢
  have p : #A = (#A-4*k)+4*k := by omega
  have f : #A * #A = (#A-4*k)*(#A-4*k) + 4*k*(#A-4*k) + 4*k * #A := by
    let r := #A-4*k
    suffices ∀ a : ℕ, a = r+4*k → a*a = r*r+4*k*r+4*k*a from this _ p
    intro a e;rw [e];grind
  omega
section Optimum
open OddBlock
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V}
private theorem incident (x : V) (out : x ∉ B) :
    edges G (insert x B) = edges G B + d G B x := by
  have a := split_edges G (U:=insert x B) (singleton_subset_iff.mpr (mem_insert_self x B))
  have rem : (insert x B) \ {x} = B := by rw [sdiff_singleton_eq_erase,erase_insert out]
  have zero : edges G {x} = 0 := by
    have := bound_edges G {x}
    simpa [pairs] using this
  simpa [rem,zero] using a
theorem strictInsert (h : strict G k B) (x : V) (out : x ∉ B) (big : k < d G B x) :
    strict G k (insert x B) := by
  intro R rs
  rw [incident G x out,card_insert_of_notMem out,Nat.mul_add,Nat.mul_one]
  have sub : R.erase x ⊆ B := by
    intro y hy
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    exact (mem_insert.mp (rs.1 m)).resolve_left ne
  by_cases m : x ∈ R
  · have proper : R.erase x ⊂ B := by
      refine ⟨sub,?_⟩
      intro s
      apply rs.2
      rw [Subset.antisymm s sub,insert_erase m]
    have gain := h _ proper
    have de : d G (R.erase x) x ≤ d G B x :=
      card_le_card (filter_subset_filter _ sub)
    have e := incident G (B:=R.erase x) x (notMem_erase _ _)
    rw [insert_erase m] at e
    have q := congrArg (fun t => k*t) (card_erase_add_one m)
    rw [Nat.mul_add, Nat.mul_one] at q
    omega
  rw [erase_eq_of_notMem m] at sub
  by_cases other : B ⊆ R
  · rw [Subset.antisymm sub other];omega
  have p := h _ ⟨sub,other⟩
  omega
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem avoidSub (h : ¬OddIn G B) (sub : A ⊆ B) : ¬OddIn G A := by
  rintro ⟨n,hn,odd,f,fi,fm,fe⟩
  exact h ⟨n,hn,odd,f,fi,fun i => sub (fm i),fe⟩
theorem bestBip [Fintype V] (k : ℕ) :
    ∃ B, ¬OddIn G B ∧ strict G k B ∧ (B = ∅ ∨ 4*k < #B) ∧
      ∀ R : Finset V, ¬OddIn G R → edges G R + k * #B ≤ edges G B + k * #R := by
  classical
  let F := univ.filter fun T : Finset V => ¬OddIn G T
  let f := fun T => (edges G T : ℤ) - ↑(k * #T)
  have nil : (∅ : Finset V) ∈ F :=
    mem_filter.mpr ⟨mem_univ _,fun h => by have := odd_size G h; simp at this⟩
  obtain ⟨A,ha,max⟩ := exists_max_image F f ⟨_,nil⟩
  obtain ⟨B,bs,st,ge⟩ := optimize G A k
  have free := avoidSub G (mem_filter.mp ha).2 bs
  have best (R : Finset V) (h : ¬OddIn G R) :
      edges G R + k * #B ≤ edges G B + k * #R := by
    have q := max R (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold f at q;omega
  refine ⟨B,free,st,?_,best⟩
  by_cases z : B = ∅
  · exact Or.inl z
  right
  have p := st ∅ (empty_ssubset.mpr (nonempty_iff_ne_empty.mpr z))
  rw [card_empty,Nat.mul_zero] at p
  have t := mantel G free
  by_contra! small
  have u := Nat.mul_le_mul_right (#B) small
  rw [Nat.mul_assoc] at u
  omega
end Optimum
end Erdos556.OddSmallRound
end

-- OddBipParity
section
namespace Erdos556.OddSmall.Low
variable {V : Type}
def Bip (G : SimpleGraph V) (S : Finset V) (s : V → Bool) : Prop :=
  ∀ x, x ∈ S → ∀ y, y ∈ S → G.Adj x y → s x ≠ s y
theorem oddColours {n : Nat} (hn : 3 ≤ n) (ho : n % 2 = 1) (b : Fin n → Bool)
    (h : ∀ i, b i ≠ b (next i)) : False := by
  have twice : ∀ a c d : Bool, a ≠ c → c ≠ d → d = a := by
    intro a c d
    cases a <;> cases c <;> cases d <;> simp
  let first : Fin n := ⟨0, by omega⟩
  have evenPos (k : Nat) (hk : 2 * k < n) : b ⟨2 * k, hk⟩ = b first := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hprev : 2 * k < n := by omega
      let i : Fin n := ⟨2 * k, hprev⟩
      have h₁ : (next i).val = 2 * k + 1 :=
        next_val_of_lt (i := i) (by dsimp [i]; omega)
      have h₂ : next (next i) = ⟨2 * (k + 1), hk⟩ := by
        apply Fin.ext
        have hstep : (next i).val + 1 < n := by omega
        rw [next_val_of_lt hstep]
        change (next i).val + 1 = 2 * (k + 1)
        omega
      rw [← h₂]
      exact (twice _ _ _ (h i) (h (next i))).trans (ih hprev)
  let last : Fin n := ⟨2 * (n / 2), by omega⟩
  have wrap : next last = first := by
    apply Fin.ext
    exact next_val_of_last (by dsimp [last]; omega)
  apply h last
  rw [wrap]
  exact evenPos (n / 2) last.isLt
variable {G : SimpleGraph V} {S : Finset V} {s : V → Bool}
theorem noOdd (hs : Bip G S s) {T : Finset V} (ht : T ⊆ S) : ¬ OddBlock.OddIn G T := by
  rintro ⟨n, hn, ho, f, _, hmem, hadj⟩
  exact oddColours hn ho (fun i => s (f i))
    (fun i => hs _ (ht (hmem i)) _ (ht (hmem (next i))) (hadj i))
theorem Bip.noOdd (hs : Bip G S s) : ¬ OddBlock.OddIn G S :=
  Erdos556.OddSmall.Low.noOdd hs (fun ⦃_⦄ hx => hx)
end Erdos556.OddSmall.Low
end

-- OddSmallCaps
section
namespace Erdos556.OddSmall
open Finset Repair
variable {m k : ℕ} {c : Coloring m} {g : Color} {A B X T : Finset (Vertex m)}
def Blank (c : Coloring m) (g : Color) (A : Finset (Vertex m)) :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → c.color a b ≠ g
def hits (c : Coloring m) (g : Color) (A : Finset (Vertex m)) (x : Vertex m) :=
  A.filter fun a => c.color x a = g
theorem Blank.asList (free : Blank c g A) : Free c g A.toList :=
  fun a ha b hb => free a (mem_toList.mp ha) b (mem_toList.mp hb)
theorem Blank.bound (free : Blank c g A) (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) : #A ≤ 4*k := by
  simpa using (sideBound (by omega : 2 ≤ k) avoid (sideLawExact hk avoid)
    A.nodup_toList free.asList).1
theorem Blank.capacity (free : Blank c g A) (hk : 4 ≤ k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (big : 3*k+2 ≤ #A)
    (sep : Disjoint X A) (few : ∀ x ∈ X, #(hits c g A x) ≤ 2) :
    #X + #A ≤ 4*k := by
  have nd : (X.toList ++ A.toList).Nodup :=
    List.nodup_append.mpr ⟨X.nodup_toList,A.nodup_toList,
      fun x hx y hy e => disjoint_left.mp sep (mem_toList.mp hx) (e ▸ mem_toList.mp hy)⟩
  obtain ⟨cap,rest⟩ := sideBound (by omega : 2 ≤ k) avoid (sideLawExact hk avoid)
    A.nodup_toList free.asList
  have result := sideCapacity (by omega : 2 ≤ k) avoid nd rest
  rw [List.countP_eq_length.mpr] at result
  · rw [length_toList] at cap
    rw [length_toList,length_toList] at result
    omega
  intro x hx
  have cnt : contacts c x g A.toList = #(hits c g A x) := by
    unfold contacts hits
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (A.nodup_toList.filter _),
      List.toFinset_filter,toList_toFinset]
    simp
  have := few x (mem_toList.mp hx)
  simp only [demand,decide_eq_true_eq,cnt,length_toList]
  omega
structure Guards (c : Coloring m) (g : Color) (A B X : Finset (Vertex m)) : Prop where
  left : Blank c g A
  right : Blank c g B
  sides : Disjoint A B
  away : Disjoint X A
  apart : Disjoint X B
  all : #A + #B + #X = m
  opposite : ∀ x ∈ X, ∀ a ∈ A, ∀ b ∈ B, c.color x a = g → c.color x b ≠ g
  pair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c.color x y = g →
    ∀ a ∈ A, ∀ b ∈ A, c.color x a = g → c.color y b = g → a = b
namespace Guards
variable (s : Guards c g A B X) (hk : 4 ≤ k) (ord : m = 8*k+1)
  (avoid : ¬ HasMonoCycle c (2*k+1))
include s in
theorem highBlank : Blank c g (B ∪ X.filter fun x => 2 ≤ #(hits c g A x)) := by
  intro x hx y hy ne
  let H := X.filter fun z => 2 ≤ #(hits c g A z)
  have two (z : Vertex m) (hz : z ∈ H) :
      ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ c.color z a = g ∧ c.color z b = g := by
    obtain ⟨a,pa,b,pb,ne⟩ := one_lt_card.mp (mem_filter.mp hz).2
    exact ⟨a,(mem_filter.mp pa).1,b,(mem_filter.mp pb).1,ne,
      (mem_filter.mp pa).2,(mem_filter.mp pb).2⟩
  have cross (z w : Vertex m) (hz : z ∈ H) (hw : w ∈ B) : c.color z w ≠ g := by
    obtain ⟨a,ha,_,_,_,e,_⟩ := two z hz
    exact s.opposite z (mem_filter.mp hz).1 a ha w hw e
  rcases mem_union.mp hx with b|p <;> rcases mem_union.mp hy with d|q
  · exact s.right _ b _ d ne
  · rw [c.symmetric]; exact cross y x q b
  · exact cross x y p d
  intro edge
  obtain ⟨a,ha,b,hb,ab,ea,eb⟩ := two x p
  obtain ⟨u,hu,_,_,_,eu,_⟩ := two y q
  have f := s.pair x (mem_filter.mp p).1 y (mem_filter.mp q).1 ne edge
  exact ab ((f _ ha _ hu ea eu).trans (f _ hb _ hu eb eu).symm)
private theorem supplement {Y : Finset (Vertex m)} {j : ℕ}
    (hk : 4 ≤ k) (avoid : ¬ HasMonoCycle c (2*k+1))
    (sep : Disjoint Y A) (sub : T ⊆ Y) (low : #T + j ≤ 2)
    (free : Blank c g (A ∪ T)) (big : 3*k+2 ≤ #A + #T)
    (few : ∀ x ∈ Y, #(hits c g A x) ≤ j) :
    #Y + #A ≤ 4*k := by
  have plus : #(A ∪ T) = #A + #T := card_union_of_disjoint (sep.symm.mono_right sub)
  have apart : Disjoint (Y \ T) (A ∪ T) := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    exact (mem_union.mp h).elim (disjoint_left.mp sep h1) h2
  have cap := free.capacity hk avoid (by omega) apart (by
    intro x hx
    have l := few x (mem_sdiff.mp hx).1
    unfold hits at l ⊢
    rw [filter_union]
    exact (card_union_le ..).trans ((Nat.add_le_add l (card_filter_le ..)).trans (by omega)))
  have := card_sdiff_add_card_eq_card sub
  omega
include s hk ord avoid in
theorem ceiling (sub : T ⊆ X) (one : #T ≤ 1) (free : Blank c g (A ∪ T)) :
    #A + #T ≤ 3*k+1 := by
  by_contra! big
  let H := X.filter fun x => 2 ≤ #(hits c g A x)
  have high : #(B ∪ H) ≤ 4*k := s.highBlank.bound hk avoid
  rw [card_union_of_disjoint (s.apart.symm.mono_right (filter_subset ..))] at high
  have low : #(X \ H) + #A ≤ 4*k := by
    refine supplement (T:=T) (j:=1) hk avoid (s.away.mono_left sdiff_subset)
      ?_ (by omega) free (by omega) ?_
    · intro x hx
      refine mem_sdiff.mpr ⟨sub hx,fun h => ?_⟩
      obtain ⟨a,pa,_,_,_⟩ := one_lt_card.mp (mem_filter.mp h).2
      obtain ⟨ha,e⟩ := mem_filter.mp pa
      exact free x (mem_union_right _ hx) a (mem_union_left _ ha)
        (fun eq => disjoint_left.mp s.away (sub hx) (eq.symm ▸ ha)) e
    intro x hx
    obtain ⟨hx,no⟩ := mem_sdiff.mp hx
    by_contra! h
    exact no (mem_filter.mpr ⟨hx,h⟩)
  have := card_sdiff_add_card_eq_card (show H ⊆ X from filter_subset ..)
  have n := s.all
  change #B + #H ≤ 4*k at high
  omega
include s hk ord avoid in
theorem small : #A ≤ 3*k+1 := by
  simpa using s.ceiling hk ord avoid (T:=∅) (empty_subset _) (by simp) (by simpa using s.left)
private theorem enlarge (free : Blank c g A) (extra : Blank c g T)
    (miss : ∀ x ∈ T, ∀ a ∈ A, c.color x a ≠ g) : Blank c g (A ∪ T) := by
  intro x hx y hy ne
  rcases mem_union.mp hx with a|u <;> rcases mem_union.mp hy with b|v
  · exact free _ a _ b ne
  · rw [c.symmetric]; exact miss _ v _ a
  · exact miss _ u _ b
  · exact extra _ u _ v ne
include s hk ord avoid in
theorem touches (large : #A = 3*k+1) (x : Vertex m) (hx : x ∈ X) :
    ∃ a ∈ A, c.color x a = g := by
  by_contra! miss
  have free := enlarge (T:={x}) s.left (by simp [Blank]) (by simpa using miss)
  have := s.ceiling hk ord avoid (singleton_subset_iff.mpr hx) (by simp) free
  rw [card_singleton] at this
  omega
include s hk ord avoid in
private theorem joined (large : #A = 3*k+1) (other : #B = 3*k)
    (x : Vertex m) (hx : x ∈ X) (y : Vertex m) (hy : y ∈ X) (ne : x ≠ y) :
    c.color x y = g := by
  have miss (z : Vertex m) (hz : z ∈ X) (b : Vertex m) (hb : b ∈ B) : c.color z b ≠ g := by
    obtain ⟨a,ha,h⟩ := s.touches hk ord avoid large z hz
    exact s.opposite z hz a ha b hb h
  by_contra edge
  have free : Blank c g {x,y} := by
    intro u hu v hv d
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact absurd rfl d
    · exact edge
    · rw [c.symmetric]; exact edge
    · exact absurd rfl d
  have sub : ({x,y} : Finset _) ⊆ X := by intro z hz; simp only [mem_insert,mem_singleton] at hz; rcases hz with rfl|rfl <;> assumption
  have nt : #({x,y} : Finset _) = 2 := by simp [ne]
  have cap := supplement (j:=0) hk avoid s.apart sub (by omega)
    (enlarge s.right free fun z hz => miss z (sub hz)) (by omega) (by
      intro z hz
      have eq : hits c g B z = ∅ := eq_empty_iff_forall_notMem.mpr fun b h =>
        miss z hz b (mem_filter.mp h).1 (mem_filter.mp h).2
      simp [eq])
  have n := s.all
  omega
include s hk ord avoid in
theorem narrow (t : Guards c g B A X) (large : #A = 3*k+1) :
    #B < 3*k := by
  by_contra! bad
  have n := s.all
  have le := t.small hk ord avoid
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #X by omega)
  obtain ⟨a,ha,e⟩ := s.touches hk ord avoid large x hx
  have other : #B = 3*k := by
    by_contra no
    obtain ⟨b,hb,f⟩ := t.touches hk ord avoid (by omega) x hx
    exact s.opposite _ hx _ ha _ hb e f
  have link := s.joined hk ord avoid large other
  have fixed (y : Vertex m) (hy : y ∈ X) : c.color y a = g := by
    by_cases ne : x = y
    · exact ne ▸ e
    obtain ⟨b,hb,f⟩ := s.touches hk ord avoid large y hy
    exact (s.pair x hx y hy ne (link x hx y hy ne) a ha b hb e f).symm ▸ f
  have cl : Clique c g (a :: X.toList) := by
    intro u hu v hv d
    simp only [List.mem_cons,mem_toList] at hu hv
    rcases hu with rfl|hu <;> rcases hv with rfl|hv
    · exact absurd rfl d
    · rw [c.symmetric]; exact fixed _ hv
    · exact fixed _ hu
    · exact link _ hu _ hv d
  have nd : (a :: X.toList).Nodup := List.nodup_cons.mpr
    ⟨fun h => disjoint_left.mp s.away (mem_toList.mp h) ha,X.nodup_toList⟩
  exact avoid (cliqueCycle cl nd (by omega) (by rw [List.length_cons,length_toList]; omega))
include s hk ord avoid in
theorem floor (t : Guards c g B A X) : 2*k+1 ≤ #X := by
  have n := s.all
  have a := s.small hk ord avoid
  have b := t.small hk ord avoid
  have l := s.narrow hk ord avoid t
  have r := t.narrow hk ord avoid s
  omega
end Guards
open Repair.TwoColour
def route (c : Coloring m) (g : Color) (S : Finset (Vertex m))
    (a b : Vertex m) (q : ℕ) : Prop :=
  ∃ P : List (Vertex m), PathOn (c.colourGraph g) S a b P ∧ P.length = q
variable {x y a b : Vertex m}
theorem route.one (p : route c g T a b (2*k)) (hx : x ∉ T)
    (xa : c.color x a = g) (xb : c.color x b = g) : HasMonoCycle c (2*k+1) := by
  obtain ⟨P,⟨nd,sub,ch,f,l⟩,len⟩ := p
  have ax : (c.colourGraph g).Adj x a := by
    refine ⟨fun e => hx (e.symm ▸ sub _ (List.mem_of_mem_head? f)),xa⟩
  have bx : (c.colourGraph g).Adj x b := by
    refine ⟨fun e => hx (e.symm ▸ sub _ (List.mem_of_mem_getLast? l)),xb⟩
  have nd' : (x :: P).Nodup := List.nodup_cons.mpr ⟨fun z => hx (sub _ z),nd⟩
  have ch' : (x :: P).IsChain (c.colourGraph g).Adj :=
    ch.cons (by simpa [f] using ax)
  have h := cycleOfList (S:=univ) nd' (fun _ _ => mem_univ _) rfl
    (by simp [List.getLast?_cons,l]) ch' bx.symm
  rw [List.length_cons,len] at h
  obtain ⟨u,i,_,e⟩ := h
  exact ⟨u,g,fun _ _ h => i h,fun t => (e t).2⟩
theorem route.two (p : route c g T a b (2*k-1)) (hk : 1 ≤ k)
    (hx : x ∉ T) (hy : y ∉ T) (ne : x ≠ y)
    (xa : c.color x a = g) (yb : c.color y b = g) (xy : c.color x y = g) :
    HasMonoCycle c (2*k+1) := by
  obtain ⟨P,⟨nd,sub,ch,f,l⟩,len⟩ := p
  have ax : (c.colourGraph g).Adj x a :=
    ⟨fun e => hx (e.symm ▸ sub _ (List.mem_of_mem_head? f)),xa⟩
  have by' : (c.colourGraph g).Adj y b :=
    ⟨fun e => hy (e.symm ▸ sub _ (List.mem_of_mem_getLast? l)),yb⟩
  have ex : (c.colourGraph g).Adj x y := ⟨ne,xy⟩
  have nd' : (y :: x :: P).Nodup :=
    List.nodup_cons.mpr ⟨fun z => (List.mem_cons.mp z).elim ne.symm (fun h => hy (sub _ h)),
      List.nodup_cons.mpr ⟨fun z => hx (sub _ z),nd⟩⟩
  have ch' : (x :: P).IsChain (c.colourGraph g).Adj := ch.cons (by simpa [f] using ax)
  have ch'' : (y :: x :: P).IsChain (c.colourGraph g).Adj := ch'.cons (by simpa using ex.symm)
  have h := cycleOfList (S:=univ) nd' (fun _ _ => mem_univ _) rfl
    (by simp [List.getLast?_cons,l]) ch'' by'.symm
  rw [List.length_cons,List.length_cons,len,show 2*k-1+1+1 = 2*k+1 by omega] at h
  obtain ⟨u,i,_,e⟩ := h
  exact ⟨u,g,fun _ _ h => i h,fun t => (e t).2⟩
theorem pathFloor (hk : 4 ≤ k) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1)) (left : Blank c g A)
    (right : Blank c g B) (sides : Disjoint A B)
    (cross : ∀ a ∈ A, ∀ b ∈ B, route c g (A ∪ B) a b (2*k))
    (sameA : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → route c g (A ∪ B) a b (2*k-1))
    (sameB : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → route c g (A ∪ B) a b (2*k-1)) :
    2*k+1 ≤ #(univ \ (A ∪ B)) := by
  let U := univ \ (A ∪ B)
  have away (x : Vertex m) (hx : x ∈ U) : x ∉ A ∪ B := (mem_sdiff.mp hx).2
  have ad := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ U → x ∈ A → False from
    fun _ hx ha => away _ hx (mem_union_left _ ha))
  have bd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ U → x ∈ B → False from
    fun _ hx hb => away _ hx (mem_union_right _ hb))
  have sum : #A + #B + #U = m := by
    have h : #U + #(A ∪ B) = m := (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp)
    rw [card_union_of_disjoint sides] at h
    omega
  have s : Guards c g A B U := by
    refine ⟨left,right,sides,ad,bd,sum,?_,?_⟩
    · intro x hx a ha b hb xa xb
      exact avoid ((cross a ha b hb).one (away x hx) xa xb)
    · intro x hx y hy ne edge a ha b hb xa yb
      by_contra d
      exact avoid ((sameA a ha b hb d).two (by omega) (away x hx) (away y hy) ne xa yb edge)
  refine s.floor hk ord avoid ⟨right,left,sides.symm,bd,ad,by omega,?_,?_⟩
  · intro x hx b hb a ha xb xa
    exact s.opposite x hx a ha b hb xa xb
  · intro x hx y hy ne edge a ha b hb xa yb
    by_contra d
    exact avoid ((sameB a ha b hb d).two (by omega) (away x hx) (away y hy) ne xa yb edge)
end Erdos556.OddSmall
end

-- OddLower
section
namespace Erdos556.OddLower
open Finset SimpleGraph Six Levels OddGeneral OddEar
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S D Q C : Finset V} {v : ℕ → V} {p k r l t : ℕ} {x y : V}
def Safe (G : SimpleGraph V) (Q : Finset V) (x y : V) :=
  ∀ A ⊆ Q, x ∉ A → y ∉ A → A.Nonempty → ∀ z : V,
    ∃ a ∈ A, ∃ b ∈ Q, b ∉ A ∧ b ≠ z ∧ G.Adj a b
structure Route (G : SimpleGraph V) (Q : Finset V) (x y : V) (L : List V) : Prop where
  head : L.head? = some x
  stop : L.getLast? = some y
  inside : ∀ a ∈ L, a ∈ Q
  nd : L.Nodup
  chain : L.IsChain G.Adj
omit [DecidableRel G.Adj] in
theorem bypassSet (safe : Safe G Q x y) (qy : y ∈ Q) (ne : x ≠ y)
    {A : Finset V} (ay : y ∉ A) {z : V}
    (zq : z ∈ Q) (zx : z ≠ x)
    (closed : ∀ a ∈ A, ∀ b ∈ Q, G.Adj a b → b = x ∨ b = z ∨ b ∈ A) :
    ∃ L : List V, Route G (Q.erase x \ A) z y L := by
  classical
  let T := Q.erase x \ A
  let R := T.filter fun a => ∃ L : List V, Route G T a y L
  have rt : R ⊆ T := filter_subset ..
  have yt : y ∈ T := mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne.symm,qy⟩,ay⟩
  have yr : y ∈ R := mem_filter.mpr ⟨yt,[y],by constructor <;> simp [yt]⟩
  suffices z ∈ R from (mem_filter.mp this).2
  by_contra zr
  let B := Q.erase x \ R
  have bs : B ⊆ Q := sdiff_subset.trans (erase_subset ..)
  have zb : z ∈ B := mem_sdiff.mpr ⟨mem_erase.mpr ⟨zx,zq⟩,zr⟩
  have xb : x ∉ B := by simp [B]
  have yb : y ∉ B := by simp [B,yr]
  obtain ⟨a,ab,b,bq,nb,nx,e⟩ := safe B bs xb yb ⟨z,zb⟩ x
  have br : b ∈ R := by simpa [B,bq,nx] using nb
  have at' : a ∈ T := by
    refine mem_sdiff.mpr ⟨(mem_sdiff.mp ab).1,fun ha => ?_⟩
    rcases closed a ha b bq e with bx|bz|ba
    · exact nx bx
    · exact zr (bz ▸ br)
    · exact (mem_sdiff.mp (rt br)).2 ba
  obtain ⟨L,h⟩ := (mem_filter.mp br).2
  have ar : a ∉ R := (mem_sdiff.mp ab).2
  have fresh : a ∉ L := by
    intro ha
    obtain ⟨l,r,eq⟩ := List.append_of_mem ha
    subst L
    apply ar
    apply mem_filter.mpr
    refine ⟨at',a::r,rfl,?_,fun u hu => h.inside _ (List.mem_append_right _ hu),
      (List.nodup_append.mp h.nd).2.1,?_⟩
    · simpa using h.stop
    · exact h.chain.suffix (List.suffix_append ..)
  apply ar
  apply mem_filter.mpr
  refine ⟨at',a::L,rfl,?_,?_,List.nodup_cons.mpr ⟨fresh,h.nd⟩,
    List.isChain_cons.mpr ⟨?_,h.chain⟩⟩
  · have nh : L ≠ [] := by intro q; have := h.head; simp [q] at this
    cases L with
    | nil => contradiction
    | cons b L => exact h.stop
  · intro w hw
    rcases List.mem_cons.mp hw with rfl|u
    · exact at'
    exact h.inside w u
  · rw [h.head]
    simpa using e
omit [DecidableRel G.Adj] in
theorem routeJoin {z : V} {A : Finset V} (sub : A ⊆ Q) (xq : x ∈ Q)
    (zq : z ∈ Q) {L R : List V}
    (l : Route G (insert x (insert z A)) x z L)
    (h : Route G (Q.erase x \ A) z y R) :
    ∃ T : List V, Route G Q x y T ∧ L.length ≤ T.length := by
  rcases List.eq_nil_or_concat L with l0 | ⟨B,b,lb⟩
  · have := l.head; simp [l0] at this
  rw [List.concat_eq_append] at lb
  subst L
  have bz : b = z := by simpa using l.stop
  subst b
  cases R with
  | nil => have := h.head; contradiction
  | cons b R =>
    have bz : b = z := by simpa using h.head
    subst b
    refine ⟨B ++ [z] ++ R,⟨?_,?_,?_,?_,?_⟩,by simp⟩
    · rw [List.head?_append_of_ne_nil _ (by simp)]
      exact l.head
    · rw [List.append_assoc,List.getLast?_append_of_ne_nil _ (by simp)]
      exact h.stop
    · intro w hw
      rcases List.mem_append.mp hw with hl|hr
      · have := l.inside _ hl
        simp only [mem_insert] at this
        rcases this with rfl|rfl|ma
        · exact xq
        · exact zq
        exact sub ma
      exact mem_of_mem_erase (mem_sdiff.mp (h.inside _ (List.mem_cons_of_mem _ hr))).1
    · refine List.nodup_append.mpr ⟨l.nd,(List.nodup_cons.mp h.nd).2,?_⟩
      intro a ha b hb e
      subst b
      obtain ⟨u,v⟩ := mem_sdiff.mp (h.inside _ (List.mem_cons_of_mem _ hb))
      have aa := l.inside _ ha
      simp only [mem_insert] at aa
      rcases aa with rfl|rfl|ma
      · exact (mem_erase.mp u).1 rfl
      · exact (List.nodup_cons.mp h.nd).1 hb
      exact v ma
    · exact l.chain.append_overlap (l₂:=[z]) h.chain (by simp)
theorem prescribed (safe : Safe G Q x y) (xq : x ∈ Q) (yq : y ∈ Q) (ne : x ≠ y)
    (internal : ∃ a ∈ Q, a ≠ x ∧ a ≠ y)
    (δ : ∀ a ∈ Q, a ≠ x → a ≠ y → r ≤ d G Q a) :
    ∃ L : List V, Route G Q x y L ∧ r+1 ≤ L.length := by
  induction Q using Finset.strongInductionOn generalizing x y r with
  | _ Q ih =>
    let I := (Q.erase x).erase y
    have sub : I ⊆ Q := (erase_subset ..).trans (erase_subset ..)
    have xi : x ∉ I := by simp [I]
    have yi : y ∉ I := by simp [I]
    obtain ⟨a,aq,ax,ay⟩ := internal
    have ni : I.Nonempty := ⟨a,by simp [I,aq,ax,ay]⟩
    obtain ⟨u,ui,b,bq,bi,by',ub⟩ := safe I sub xi yi ni y
    have eq : b = x := by by_contra nb; exact bi (by simp [I,bq,nb,by'])
    subst b
    obtain ⟨uy,ut⟩ := mem_erase.mp ui
    obtain ⟨ux,uq⟩ := mem_erase.mp ut
    have yt := mem_erase.mpr ⟨ne.symm,yq⟩
    by_cases rest : ∃ a ∈ Q.erase x, a ≠ u ∧ a ≠ y
    · by_cases ok : Safe G (Q.erase x) u y
      · have deg (a : V) (ha : a ∈ Q.erase x) (_ : a ≠ u) (ay : a ≠ y) :
            r-1 ≤ d G (Q.erase x) a := by
          have p := δ a (mem_of_mem_erase ha) (mem_erase.mp ha).1 ay
          rw [split_d G (erase_subset x Q)] at p
          have small := card_le_card (filter_subset (G.Adj a) (Q \ Q.erase x))
          conv_rhs at small => simp [sdiff_erase xq]
          change d G (Q \ Q.erase x) a ≤ 1 at small
          omega
        obtain ⟨L,l,m⟩ := ih _ (erase_ssubset xq) ok ut yt uy rest deg
        have fresh : x ∉ L := fun h => (mem_erase.mp (l.inside _ h)).1 rfl
        refine ⟨x::L,⟨rfl,?_,?_,List.nodup_cons.mpr ⟨fresh,l.nd⟩,
          List.isChain_cons.mpr ⟨by rw [l.head];simpa using ub.symm,l.chain⟩⟩,by simp;omega⟩
        · cases L with
          | nil => have := l.head; contradiction
          | cons _ _ => exact l.stop
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|h
          · exact xq
          exact mem_of_mem_erase (l.inside _ h)
      unfold Safe at ok
      push Not at ok
      obtain ⟨A,as',au,ay,hA,w,block⟩ := ok
      have aq : A ⊆ Q := as'.trans (erase_subset ..)
      have ax : x ∉ A := fun h => (mem_erase.mp (as' h)).1 rfl
      obtain ⟨b,hb,z,zq,za,zx,bz⟩ := safe A aq ax ay hA x
      have zw : z = w := by
        by_contra nw
        exact block b hb z (mem_erase.mpr ⟨zx,zq⟩) za nw bz
      subst w
      have closed (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ Q) (e : G.Adj a b) :
          b = x ∨ b = z ∨ b ∈ A := by
        by_contra! h
        exact block a ha b (mem_erase.mpr ⟨h.1,hb⟩) h.2.2 h.2.1 e
      let T := insert x (insert z A)
      have ts : T ⊆ Q := insert_subset xq (insert_subset zq aq)
      have proper : T ⊂ Q := by
        refine ⟨ts,fun h => ?_⟩
        have a := h uq
        have b := h yq
        simp only [T,mem_insert,ux,ne.symm,au,ay,false_or,or_false] at a b
        exact uy (a.trans b.symm)
      have saf : Safe G T x z := by
        intro B bt bx bz non w
        have ba : B ⊆ A := by
          intro a ha
          have p := bt ha
          simp only [T,mem_insert] at p
          exact (p.resolve_left (by rintro rfl;contradiction)).resolve_left (by rintro rfl;contradiction)
        obtain ⟨u,hu,v,hv,vb,vw,e⟩ := safe B (ba.trans aq) bx (fun by' => ay (ba by')) non w
        exact ⟨u,hu,v,by simpa only [T,mem_insert] using closed u (ba hu) v hv e,vb,vw,e⟩
      have deg (a : V) (ha : a ∈ T) (na : a ≠ x) (nz : a ≠ z) : r ≤ d G T a := by
        have aa : a ∈ A := by simpa [T,na,nz] using ha
        apply (δ a (ts ha) na (by rintro rfl;contradiction)).trans
        apply card_le_card
        intro b hb
        obtain ⟨bq,e⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨by simpa only [T,mem_insert] using closed a aa b bq e,e⟩
      have ib : b ≠ x ∧ b ≠ z := ⟨by rintro rfl;contradiction,by rintro rfl;contradiction⟩
      obtain ⟨L,l,m⟩ := ih T proper saf (by simp [T]) (by simp [T]) zx.symm
        ⟨b,by simp [T,hb],ib⟩ deg
      obtain ⟨R,f⟩ := bypassSet safe yq ne ay zq zx closed
      obtain ⟨P,p,q⟩ := routeJoin aq xq zq l f
      exact ⟨P,p,m.trans q⟩
    have cover (v : V) (vq : v ∈ Q) (vx : v ≠ x) (vy : v ≠ y) : v = u := by
      by_contra hu
      exact rest ⟨v,mem_erase.mpr ⟨vx,vq⟩,hu,vy⟩
    obtain ⟨v,hv,w,wq,wi,wx,e⟩ := safe I sub xi yi ni x
    have vu := cover v (sub hv) (mem_erase.mp (mem_erase.mp hv).2).1 (mem_erase.mp hv).1
    have wy : w = y := by by_contra nw; exact wi (by simp [I,wq,nw,wx])
    subst v w
    have h : r ≤ 2 := by
      have sm : N G Q u ⊆ {x,y} := by
        intro b hb
        obtain ⟨bq,e⟩ := mem_filter.mp hb
        simp only [mem_insert,mem_singleton]
        by_contra! m
        exact e.ne (cover _ bq m.1 m.2).symm
      exact (δ u uq ux uy).trans ((card_le_card sm).trans (by simp [ne]))
    exact ⟨[x,u,y],⟨rfl,rfl,by simp [xq,uq,yq],by simp [ne,ux.symm,uy],
      by simp [ub.symm,e]⟩,by simp;omega⟩
theorem extractDense {q : ℕ} (pos : 0 < q) (dense : q*(#S-1) < edges G S) :
    ∃ Q ⊆ S, 3 ≤ #Q ∧ (∀ x ∈ Q, q < d G Q x) ∧
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → Safe G Q x y := by
  let F := S.powerset.filter fun Q => q*(#Q-1) < edges G Q
  have fn : F.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,dense⟩⟩
  obtain ⟨Q,h,m⟩ := exists_min_image F card fn
  obtain ⟨sub,good⟩ := mem_filter.mp h
  have qs := mem_powerset.mp sub
  have small (A : Finset V) (a : A ⊂ Q) : edges G A ≤ q*(#A-1) := by
    by_contra! e
    have l := m A (mem_filter.mpr ⟨mem_powerset.mpr (a.1.trans qs),e⟩)
    exact (card_lt_card a).not_ge l
  have size : 3 ≤ #Q := by
    have b := bound_edges G Q
    unfold pairs at b
    by_contra! bad
    rcases show #Q = 0 ∨ #Q = 1 ∨ #Q = 2 by omega with n|n|n <;> simp [n] at b good <;> omega
  refine ⟨Q,qs,size,?_,?_⟩
  · intro x hx
    have sm := small _ (erase_ssubset hx)
    have de := EvenCore.peel G (singleton_subset_iff.mpr hx)
    rw [sdiff_singleton_eq_erase,sum_singleton] at de
    have ec := card_erase_add_one hx
    rw [show #Q-1 = #(Q.erase x)-1+1 by omega,Nat.mul_add,mul_one] at good
    omega
  intro x hx y hy ne A aq ax ay na z
  by_contra! block
  have rest : 2 ≤ #(Q \ A) := by
    have su : ({x,y} : Finset V) ⊆ Q \ A := insert_subset (mem_sdiff.mpr ⟨hx,ax⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hy,ay⟩))
    simpa [ne] using card_le_card su
  have le := card_sdiff_add_card_eq_card aq
  have nz := card_pos.mpr na
  have sq : Q \ A ⊂ Q := ⟨sdiff_subset,fun t => by have := card_le_card t;omega⟩
  have sm := small _ sq
  have p : q * #A < edges G A + ∑ a ∈ A, d G (Q \ A) a := by
    rw [show #Q-1 = #(Q \ A)-1 + #A by omega,Nat.mul_add,split_edges G aq] at good
    omega
  have zb : z ∈ Q \ A := by
    by_contra h
    have zero (a : V) (ha : a ∈ A) : d G (Q \ A) a = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro b hb
      obtain ⟨bu,e⟩ := mem_filter.mp hb
      exact block a ha b (mem_sdiff.mp bu).1 (mem_sdiff.mp bu).2
        (by rintro rfl;contradiction) e
    rw [sum_eq_zero zero,add_zero] at p
    have s := small A ⟨aq,fun t => ax (t hx)⟩
    have l := Nat.mul_le_mul_left q (Nat.sub_le #A 1)
    omega
  obtain ⟨zq,za⟩ := mem_sdiff.mp zb
  have iz := card_insert_of_notMem za
  have sub' : insert z A ⊆ Q := insert_subset zq aq
  have s := small (insert z A) ⟨sub',fun t => by have := card_le_card t;omega⟩
  have ia : A ⊆ insert z A := subset_insert ..
  rw [split_edges G ia,iz,Nat.add_sub_cancel] at s
  have pay : ∑ a ∈ A, d G (Q \ A) a ≤ ∑ a ∈ A, d G (insert z A \ A) a := by
    apply sum_le_sum
    intro a ha
    apply card_le_card
    intro b hb
    obtain ⟨bu,e⟩ := mem_filter.mp hb
    have bz : b = z := by
      by_contra ne
      exact block a ha b (mem_sdiff.mp bu).1 (mem_sdiff.mp bu).2 ne e
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨by simp [bz],(mem_sdiff.mp bu).2⟩,e⟩
  omega
omit [DecidableRel G.Adj] in
private theorem ofList {L : List V} (nd : L.Nodup) (ch : L.IsChain G.Adj)
    (inside : ∀ x ∈ L, x ∈ S) (start : ∀ x ∈ L.head?, x ∈ D)
    (stop : ∀ x ∈ L.getLast?, x ∈ D)
    (only : ∀ x ∈ L, x ∈ D → L.head? = some x ∨ L.getLast? = some x)
    (len : r+2 ≤ L.length) : ∃ p, r ≤ p ∧ ∃ v, Ear G S D p v := by
  have ne : L ≠ [] := by intro e; rw [e] at len; simp at len
  let v := fun i : ℕ => L[i]?.getD (L.head ne)
  let p := L.length-2
  have size : L.length = p+2 := by unfold p; omega
  have get (i : ℕ) (hi : i < L.length) : v i = L[i] := by simp [v,List.getElem?_eq_getElem hi]
  have fst : L.head? = some (v 0) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),get]
  have lst : L.getLast? = some (v (p+1)) := by
    rw [List.getLast?_eq_getElem?,show L.length-1=p+1 by omega,
      List.getElem?_eq_getElem (by omega),get]
  have inj (i j : ℕ) (hi : i ≤ p+1) (hj : j ≤ p+1) (eq : v i = v j) : i = j := by
    rw [get _ (by omega),get _ (by omega)] at eq
    exact nd.getElem_inj_iff.mp eq
  refine ⟨p,by omega,v,start _ fst,stop _ lst,?_,inj,?_⟩
  · intro i lo hi
    have mem : v i ∈ L := by rw [get _ (by omega)]; exact List.getElem_mem _
    apply mem_sdiff.mpr
    refine ⟨inside _ mem,fun d => ?_⟩
    rcases only _ mem d with a|b
    · have := inj _ _ (by omega) (by omega) (Option.some.inj (fst.symm.trans a))
      omega
    have := inj _ _ (by omega) (by omega) (Option.some.inj (lst.symm.trans b))
    omega
  · intro i hi
    rw [get _ (by omega),get _ (by omega)]
    exact ch.getElem _ (by omega)
omit [DecidableRel G.Adj] in
private theorem combine {Q : Finset V} (qs : Q ⊆ S \ D)
    {x y : V} {a b L : List V} (xq : x ∈ Q) (yq : y ∈ Q)
    (u : OddLinkage.Exit G S D x (x::a)) (v : OddLinkage.Exit G S D y (y::b))
    (na : ∀ z ∈ a, z ∉ Q) (nb : ∀ z ∈ b, z ∉ Q)
    (sep : a.Disjoint b)
    (nd : L.Nodup) (chain : L.IsChain G.Adj)
    (inside : ∀ z ∈ L, z ∈ Q) (len : r ≤ L.length)
    (hL : L.head? = some x) (tL : L.getLast? = some y) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  have nea : a ≠ [] := by
    intro h
    subst a
    exact (mem_sdiff.mp (qs xq)).2 (u.stop x (by simp))
  have neb : b ≠ [] := by
    intro h
    subst b
    exact (mem_sdiff.mp (qs yq)).2 (v.stop y (by simp))
  have ua : (x::a).getLast? = a.getLast? := by cases a <;> simp_all
  have vb : (y::b).getLast? = b.getLast? := by cases b <;> simp_all
  let P := a.reverse ++ L ++ b
  have start : P.head? = (x::a).getLast? := by
    unfold P
    rw [List.append_assoc,List.head?_append_of_ne_nil a.reverse (by simpa using nea),List.head?_reverse,ua]
  have stop : P.getLast? = (y::b).getLast? := by
    unfold P
    rw [List.getLast?_append_of_ne_nil _ neb,vb]
  have first : (a.reverse ++ L).Nodup := by
    refine List.nodup_append.mpr
      ⟨List.nodup_reverse.mpr (List.nodup_cons.mp u.nd).2,nd,?_⟩
    intro s hs t ht eq
    exact na s (List.mem_reverse.mp hs) (eq.symm ▸ inside t ht)
  have path : (a.reverse ++ L).IsChain G.Adj := by
    apply (List.isChain_reverse.mpr
      ((List.isChain_cons.mp u.chain).2.imp (fun _ _ e => e.symm))).append chain
    rw [List.getLast?_reverse,hL]
    intro s hs t ht
    have eq : x = t := Option.some.inj ht
    rw [← eq]
    exact ((List.isChain_cons.mp u.chain).1 _ hs).symm
  apply ofList (L:=P) _ _ _ (by rw [start];exact u.stop) (by rw [stop];exact v.stop)
  · intro z hz dz
    rw [start,stop]
    simp only [P,List.mem_append,List.mem_reverse] at hz
    rcases hz with (a1|l)|b1
    · exact .inl (u.interior _ (List.mem_cons_of_mem _ a1) dz)
    · exact False.elim ((mem_sdiff.mp (qs (inside _ l))).2 dz)
    exact .inr (v.interior _ (List.mem_cons_of_mem _ b1) dz)
  · have ap := List.length_pos_iff.mpr nea
    have bp := List.length_pos_iff.mpr neb
    simp only [P,List.length_append,List.length_reverse];omega
  · refine List.nodup_append.mpr ⟨first,(List.nodup_cons.mp v.nd).2,?_⟩
    intro s hs t ht eq
    subst t
    rcases List.mem_append.mp hs with a1|l
    · exact List.disjoint_left.mp sep (List.mem_reverse.mp a1) ht
    exact nb s ht (inside _ l)
  · apply path.append (List.isChain_cons.mp v.chain).2
    have ne : L ≠ [] := by intro e; simp [e] at hL
    rw [List.getLast?_append_of_ne_nil _ ne,tL]
    intro s hs t ht
    have eq : y = s := Option.some.inj hs
    rw [← eq]
    exact (List.isChain_cons.mp v.chain).1 t ht
  · intro z hz
    simp only [P,List.mem_append,List.mem_reverse] at hz
    rcases hz with (a1|l)|b1
    · exact u.inside _ (List.mem_cons_of_mem _ a1)
    · exact (mem_sdiff.mp (qs (inside _ l))).1
    exact v.inside _ (List.mem_cons_of_mem _ b1)
omit [DecidableRel G.Adj] in
private theorem outerLink (nc : OddBlock.NoCut G S) (sd : D ⊆ S) (size : 2 ≤ #D)
    (qs : Q ⊆ S \ D) (big : 3 ≤ #Q)
    (paths : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y →
      ∃ P : List V, Route G Q x y P ∧ r ≤ P.length) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  obtain ⟨i,ih⟩ := card_pos.mp (show 0 < #Q by omega)
  obtain ⟨j,jh⟩ := card_pos.mp (show 0 < #(Q.erase i) by rw [card_erase_of_mem ih];omega)
  obtain ⟨ne,jq⟩ := mem_erase.mp jh
  obtain ⟨a,b,u,v,dis⟩ := OddLinkage.two G nc sd size i j
    (mem_sdiff.mp (qs ih)).1 (mem_sdiff.mp (qs jq)).1 ne.symm
  obtain ⟨x,hx,L,ex,lq,la⟩ := trim u ih
  obtain ⟨y,hy,R,ey,rq,rb⟩ := trim v jq
  have sep : L.Disjoint R := List.disjoint_left.mpr fun z zl zr =>
    List.disjoint_left.mp dis (la (List.mem_cons_of_mem _ zl)) (rb (List.mem_cons_of_mem _ zr))
  have xy := List.disjoint_iff_ne.mp dis x (la (by simp)) y (rb (by simp))
  obtain ⟨P,hp,len⟩ := paths x hx y hy xy
  exact combine qs hx hy ex ey lq rq sep hp.nd hp.chain hp.inside len hp.head hp.stop
theorem earOfDensity (nc : OddBlock.NoCut G S) (sd : D ⊆ S) (size : 2 ≤ #D)
    {L : Finset V} (sub : L ⊆ S \ D) {q : ℕ} (pos : 0 < q) (rq : r ≤ q+2)
    (dense : q*(#L-1) < edges G L) :
    ∃ p, r ≤ p ∧ ∃ w, Ear G S D p w := by
  obtain ⟨Q,ql,big,δ,safe⟩ := extractDense pos dense
  apply outerLink nc sd size (ql.trans sub) big
  intro x hx y hy ne
  have hm : 0 < #((Q.erase x).erase y) := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx]
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hm
  obtain ⟨ay,t⟩ := mem_erase.mp ha
  obtain ⟨ax,aq⟩ := mem_erase.mp t
  obtain ⟨P,hp,n⟩ := prescribed (safe x hx y hy ne) hx hy ne ⟨a,aq,ax,ay⟩
    (r:=q+1) (fun a h _ _ => δ _ h)
  exact ⟨P,hp,by omega⟩
theorem price_mono {d n : ℕ} (le : d ≤ n) (big : 4 ≤ n) :
    pairs d + peelCost n ≤ pairs n + peelCost d := by
  induction n, big using Nat.le_induction with
  | base =>
    rcases show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega with rfl|rfl|rfl|rfl|rfl <;> decide
  | succ n hn ih =>
    by_cases eq : d = n+1
    · rw [eq]
    have p := ih (by omega)
    have step : pairs (n+1) = pairs n + n := by
      unfold pairs
      rw [Nat.add_sub_cancel,Nat.mul_sub,mul_one,Nat.add_mul,one_mul]
      have := Nat.mul_le_mul_left n (show 1 ≤ n by omega)
      rw [mul_one] at this
      omega
    rw [peelCost,step]; omega
end Erdos556.OddLower
end

-- OddParity
section
namespace Erdos556.Core
theorem alternating_values (s : Nat → Bool) {n : Nat}
    (step : ∀ i, i + 1 < n → s i ≠ s (i + 1)) :
    ∀ i, i < n → s i = if i % 2 = 0 then s 0 else !s 0 := by
  intro i hi
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [Bool.eq_not_of_ne (Ne.symm (step j hi)), ih (by omega)]
    by_cases hj : j % 2 = 0
    · rw [if_pos hj, if_neg (by omega)]
    · rw [if_neg hj, if_pos (by omega), Bool.not_not]
end Erdos556.Core
end

-- OddSmallLow
section
namespace Erdos556.OddSmall.Low
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {P Q : List V} {s : V → Bool}
structure Stuck (G : SimpleGraph V) (S : Finset V) (x y : V)
    (P : List V) : Prop where
  path : PathOn G S x y P
  block : ¬ ∃ R : List V, PathOn G S x y R ∧ R.length = P.length+2
structure Outside (G : SimpleGraph V) (S : Finset V) (P Q : List V) : Prop where
  sub : ∀ u ∈ Q, u ∈ S \ P.toFinset
  nd : Q.Nodup
  chain : Q.IsChain G.Adj
namespace Stuck
omit [DecidableRel G.Adj] in
private theorem splice (s : Stuck G S x y P) (q : Outside G S P Q)
    {i j : Fin Q.length} {a b : Fin P.length} (lt : i.val < j.val)
    (eq : b.val + i.val = a.val + j.val)
    (u : G.Adj (Q.get i) (P.get a)) (v : G.Adj (Q.get j) (P.get b)) : False := by
  obtain ⟨np,ins,ch,start,stop⟩ := s.path
  have ab : a.val < b.val := by omega
  let A := P.take (a.val+1)
  let M := (Q.take (j.val+1)).drop i.val
  let D := P.drop b.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have mm : M ⊆ Q := fun _ t => List.mem_of_mem_take (List.mem_of_mem_drop t)
  have md : D ⊆ P := fun _ t => List.mem_of_mem_drop t
  have sep : ∀ z ∈ M, z ∉ P := fun z m n =>
    (mem_sdiff.mp (q.sub z (mm m))).2 (List.mem_toFinset.mpr n)
  have dis : A.Disjoint D := by
    intro z h k
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    obtain ⟨j,hj,f⟩ := List.mem_iff_getElem.mp k
    unfold A at hi e
    unfold D at hj f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj np).mp (e.trans f.symm)
    rw [List.length_take] at hi
    omega
  have na : A.Nodup := np.sublist (List.take_sublist _ _)
  have nd : D.Nodup := np.sublist (List.drop_sublist _ _)
  have nm : M.Nodup := (q.nd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get a) := by simp [A,List.getLast?_take]
  have fm : M.head? = some (Q.get i) := by
    simp [M,List.head?_drop,show i.val < j.val+1 by omega]
  have lm : M.getLast? = some (Q.get j) := by
    simp [M,List.getLast?_drop,List.getLast?_take,show ¬j.val+1 ≤ i.val by omega]
  have fd : D.head? = some (P.get b) := by simp [D,List.head?_drop]
  have join : (A ++ M).IsChain G.Adj :=
    List.isChain_append.mpr ⟨ch.take _,(q.chain.take _).drop _,
      by simpa [la,fm] using u.symm⟩
  apply s.block
  refine ⟨(A ++ M) ++ D,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · apply (na.append nm (fun _ a m => sep _ m (ma a))).append nd
    intro z h k
    rcases List.mem_append.mp h with t|t
    · exact dis t k
    · exact sep _ t (md k)
  · intro z h
    rcases List.mem_append.mp h with t|t
    · rcases List.mem_append.mp t with m|m
      · exact ins _ (ma m)
      · exact (mem_sdiff.mp (q.sub z (mm m))).1
    · exact ins _ (md t)
  · exact List.isChain_append.mpr ⟨join,ch.drop _,
      by simpa [List.getLast?_append,lm,fd] using v⟩
  · simp [List.head?_append,A,List.head?_take,start]
  · simp [List.getLast?_append,D,List.getLast?_drop,stop,show ¬P.length ≤ b.val by omega]
  · simp only [A,M,D,List.length_append,List.length_take,List.length_drop]
    omega
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem reverse (p : Stuck G S x y P) : Stuck G S y x P.reverse := by
  obtain ⟨nd,sub,ch,h,l⟩ := p.path
  refine ⟨⟨by simpa,by simpa,by simpa [List.isChain_reverse,adj_comm] using ch,
    by simpa,by simpa⟩,?_⟩
  rintro ⟨R,⟨nd,sub,ch,h,l⟩,len⟩
  exact p.block ⟨R.reverse,⟨by simpa,by simpa,by simpa [List.isChain_reverse,adj_comm] using ch,
    by simpa,by simpa⟩,by simpa using len⟩
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem parity (b : Bip G S s) (sub : ∀ z ∈ P, z ∈ S) (ch : P.IsChain G.Adj)
    {v : V} (hd : P.head? = some v) (i : Fin P.length) :
    s (P.get i) = s v ↔ i.val%2 = 0 := by
  obtain ⟨i,hi⟩ := i
  rw [List.get_eq_getElem]
  change s P[i] = s v ↔ i%2 = 0
  induction i with
  | zero =>
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd]
    simp
  | succ i ih =>
    have e := b _ (sub _ (List.getElem_mem _)) _ (sub _ (List.getElem_mem _)) (ch.getElem i hi)
    specialize ih (by omega)
    revert e ih
    cases s P[i] <;> cases s P[i+1] <;> cases s v <;> simp <;> omega
private def disp {p r : ℕ} (i : Fin r) (j : Fin p) : ℕ := j.val + (r-1-i.val)
private theorem shifted (p : Stuck G S x y P) (b : Bip G S s) (q : Outside G S P Q)
    {z : V} (hd : Q.head? = some z) :
    2*(Q.map (d G P.toFinset)).sum +
      (if s x = s z then Q.length % 2 else (Q.length+1) % 2) ≤ P.length + Q.length := by
  let t := if s x = s z then Q.length % 2 else (Q.length+1) % 2
  let J := fun i : Fin Q.length =>
    univ.filter fun j : Fin P.length => G.Adj (Q.get i) (P.get j)
  let C := univ.sigma J
  have cnt (i : Fin Q.length) : #(J i) = d G P.toFinset (Q.get i) := by
    apply card_bij (fun j _ => P.get j)
    · intro j h
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (P.get_mem j),(mem_filter.mp h).2⟩
    · intro j _ k _ e
      exact List.nodup_iff_injective_get.mp p.path.1 e
    · intro w hw
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (mem_filter.mp hw).1)
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩,rfl⟩
  have size : #C = (Q.map (d G P.toFinset)).sum := by
    rw [show C = univ.sigma J from rfl,card_sigma,←List.sum_toFinset _ q.nd]
    apply sum_bij (fun i _ => Q.get i)
    · exact fun i _ => List.mem_toFinset.mpr (Q.get_mem i)
    · exact fun _ _ _ _ h => List.nodup_iff_injective_get.mp q.nd h
    · intro w hw
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hw)
      exact ⟨i,mem_univ _,rfl⟩
    · exact fun i _ => cnt i
  have even {i : Fin Q.length} {j : Fin P.length} (a : j ∈ J i) : disp i j % 2 = t := by
    obtain ⟨_,sub,ch,h,_⟩ := p.path
    have u := parity b sub ch h j
    have v := parity b (fun w hw => (mem_sdiff.mp (q.sub w hw)).1) q.chain hd i
    have e := b _ (mem_sdiff.mp (q.sub _ (Q.get_mem i))).1 _
      (sub _ (P.get_mem j)) (mem_filter.mp a).2
    unfold t disp
    revert u v e
    cases s (Q.get i) <;> cases s (P.get j) <;> cases s x <;> cases s z <;> simp <;> omega
  let r := (P.length + Q.length - t) / 2
  have lim : #C ≤ r := by
    rw [←card_range r]
    apply card_le_card_of_injOn (fun z => disp z.1 z.2 / 2)
    · rintro ⟨i,j⟩ m
      have h := even (i:=i) (j:=j) (mem_sigma.mp m).2
      apply mem_range.mpr
      change disp i j / 2 < r
      unfold r disp at *
      omega
    rintro ⟨i,j⟩ m ⟨k,l⟩ n eq
    have a : j ∈ J i := (mem_sigma.mp m).2
    have d : l ∈ J k := (mem_sigma.mp n).2
    have f := even a
    have g := even d
    change disp i j / 2 = disp k l / 2 at eq
    unfold disp at *
    rcases Nat.lt_trichotomy i.val k.val with lt|same|gt
    · exact False.elim (p.splice q lt (by omega) (mem_filter.mp a).2 (mem_filter.mp d).2)
    · have h : j = l := Fin.ext (by omega)
      have i' : i = k := Fin.ext same
      subst i j
      rfl
    · exact False.elim (p.splice q gt (by omega) (mem_filter.mp d).2 (mem_filter.mp a).2)
  have nz : 0 < Q.length := by cases Q <;> simp_all
  rw [size] at lim
  unfold r t at *
  split_ifs at * <;> omega
theorem budget (p : Stuck G S x y P) (b : Bip G S s) (q : Outside G S P Q) :
    2*(Q.map (d G P.toFinset)).sum + 1 ≤ P.length + P.length % 2 + Q.length := by
  obtain ⟨nd,sub,ch,f,l⟩ := p.path
  have pn : 0 < P.length := by cases P <;> simp_all
  by_cases h : Q = []
  · simp [h]; omega
  let z := Q.head h
  have hd : Q.head? = some z := List.head?_eq_some_head h
  have a := p.shifted b q hd
  have rev : Outside G S P.reverse Q := ⟨by simpa using q.sub,q.nd,q.chain⟩
  have u := p.reverse.shifted b rev hd
  simp only [List.length_reverse,List.toFinset_reverse] at u
  have le := parity b sub ch f ⟨P.length-1,by omega⟩
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),Option.some.injEq] at l
  simp only [List.get_eq_getElem,l] at le
  by_cases same : s x = s y
  · have one := le.mp same.symm
    split_ifs at a <;> omega
  have two := mt le.mpr (Ne.symm same)
  have sw : s x = s z ↔ s y ≠ s z := by revert same; cases s x <;> cases s y <;> cases s z <;> simp
  split_ifs at * <;> first | omega | tauto
end Stuck
section Price
open PPDC.Dual
def rate (a : V → ℕ) : Price V where
  b x := (↑(a x - 1 : ℕ) : ℤ)
  e x y := (a x : ℤ) + a y - 1
  symm _ _ := by omega
omit [DecidableEq V] in
private theorem trim (a : V → ℕ) (hx : a x = 0) (Q : List V) :
    value (rate a) (x :: Q) ≤ value (rate a) Q := by
  cases Q with
  | nil => simp [value,rate,hx,term,links]
  | cons y Q =>
    unfold value
    rw [links,List.getLast?_cons_cons]
    simp only [term,List.head?_cons,Option.elim_some,rate,hx]
    omega
omit [DecidableEq V] in
private theorem turn (a : V → ℕ) (Q : List V) :
    value (rate a) Q.reverse = value (rate a) Q := by
  unfold value
  rw [List.head?_reverse,List.getLast?_reverse,links_reverse]
  omega
omit [DecidableEq V] in
private theorem linksCost (a : V → ℕ) (Q : List V) :
    links (rate a).e Q + (↑(Q.length-1 : ℕ) : ℤ) = links (pricing a).e Q := by
  induction Q with
  | nil => simp [links]
  | cons x Q ih =>
    cases Q with
    | nil => simp [links,term]
    | cons y Q =>
      rw [links,links.eq_2 (pricing a).e x (y :: Q)]
      simp only [List.length_cons,List.head?_cons,term,Option.elim_some] at *
      simp only [rate,pricing] at *
      omega
omit [DecidableEq V] in
private theorem endpointCost (a : V → ℕ) (Q : List V) (h : Q.head? = some x)
    (l : Q.getLast? = some y) (hx : 0 < a x) (hy : 0 < a y) :
    value (rate a) Q + Q.length + 1 = 2 * ((Q.map a).sum : ℤ) := by
  have pos : 0 < Q.length := by cases Q <;> simp_all
  rw [←value_pricing]
  unfold value
  rw [h,l]
  have e := linksCost a Q
  simp only [term,Option.elim_some]
  simp only [rate,pricing] at *
  omega
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem priced (a : V → ℕ) (L : ℕ) (minL : 2 ≤ L)
    (bound : ∀ Q, List.Nodup Q → List.IsChain G.Adj Q →
      2*(Q.map a).sum+1 ≤ L+L%2+Q.length) :
    capped (rate a) G (L + (L%2 : ℕ) - 2) := by
  intro Q
  induction nn : Q.length using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    intro nd ch
    have peel {R : List V} (num : R.length = n) (nr : R.Nodup) (cr : R.IsChain G.Adj)
        {z : V} (start : R.head? = some z) (zero : a z = 0) :
        value (rate a) R ≤ L + (L%2 : ℕ) - 2 := by
      obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp start
      exact (trim a zero R).trans (ih R.length (by simp at num; omega) R rfl
        (List.nodup_cons.mp nr).2 (List.isChain_cons.mp cr).2)
    by_cases ne : Q = []
    · simp [ne,value,links,term]; omega
    let u := Q.head ne
    let v := Q.getLast ne
    have f : Q.head? = some u := List.head?_eq_some_head ne
    have l : Q.getLast? = some v := List.getLast?_eq_some_getLast ne
    by_cases left : a u = 0
    · exact peel nn nd ch f left
    by_cases right : a v = 0
    · rw [←turn]
      exact peel (R:=Q.reverse) (by simpa using nn) (by simpa) (by simpa [List.isChain_reverse,adj_comm] using ch)
        (by simpa using l) right
    have c := endpointCost a Q f l (by omega) (by omega)
    have d := bound Q nd ch
    omega
omit [DecidableEq V] in
private theorem score_eq [Fintype V] (a : V → ℕ)
    (good : ∀ x y, G.Adj x y → 2 ≤ a x + a y) :
    score (rate a) G =
      2 * ((∑ x, (a x - 1) * (G.degree x + 1) : ℕ) : ℤ) +
      ((∑ x, ∑ y, if G.Adj x y ∧ 0 < a x ∧ 0 < a y then 1 else 0 : ℕ) : ℤ) := by
  let w := fun x => a x - 1
  have step (x y : V) :
      (if G.Adj x y then (rate a).e x y else 0) =
      (if G.Adj x y then (pricing w).e x y else 0) +
        ((if G.Adj x y ∧ 0 < a x ∧ 0 < a y then 1 else 0 : ℕ) : ℤ) := by
    by_cases h : G.Adj x y
    · have := good x y h
      simp only [h,true_and,ite_true,pricing,w,rate]
      split <;> omega
    simp [h]
  have eq := score_pricing G w
  unfold score at eq ⊢
  simp only [step,sum_add_distrib,←Nat.cast_sum]
  rw [← add_assoc]
  exact congrArg (· + _) eq
end Price
section Charge
open PPDC.Dual
private theorem priceBound {U : Finset V} (a : V → ℕ) {L : ℕ} (lo : 2 ≤ L)
    (bound : ∀ Q : List V, (∀ z ∈ Q, z ∈ U) → Q.Nodup → Q.IsChain G.Adj →
      2*(Q.map a).sum + 1 ≤ L + L%2 + Q.length) :
    (∑ x ∈ U, (a x-1)*(d G U x+1)) + edges G (U.filter fun x => 0 < a x) ≤
      ((L-1)/2) * #U := by
  let H := (retained G a).induce (U : Set V)
  let w := fun x : ↥U => a x.val
  have good : ∀ x y, H.Adj x y → 2 ≤ w x + w y := fun _ _ h => h.2
  have cap := priced (G:=H) w L lo (by
    intro Q nd ch
    have h := bound (Q.map Subtype.val)
      (by intro z hz; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz; exact u.property)
      (nd.map Subtype.val_injective)
      ((List.isChain_map _).mpr (ch.imp (fun {_ _} e => e.1)))
    simpa [w,Function.comp_def] using h)
  have charge := dual_bound (rate w) H _ cap
  rw [score_eq w good,Fintype.card_coe] at charge
  let W := U.filter fun z => 0 < a z
  have row (x : ↥U) :
      (∑ y, if H.Adj x y ∧ 0 < w x ∧ 0 < w y then 1 else 0 : ℕ) =
      if 0 < a x.val then d G W x.val else 0 := by
    have aux : (∑ y, if H.Adj x y ∧ 0 < w x ∧ 0 < w y then 1 else 0 : ℕ) =
        ∑ y ∈ U, if (G.Adj x.val y ∧ 0 < a x.val ∧ 0 < a y) then 1 else 0 := by
      rw [←sum_coe_sort U]
      refine sum_congr rfl (fun y _ => ?_)
      apply if_congr _ rfl rfl
      change ((G.Adj x.val y.val ∧ 2 ≤ a x.val + a y.val) ∧ 0 < a x.val ∧ 0 < a y.val) ↔ _
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,by omega⟩,t.2⟩⟩
    rw [aux]
    by_cases h : 0 < a x.val
    · simp only [h,true_and,ite_true]
      unfold W d N
      rw [filter_filter,card_filter]
      simp only [and_comm]
    simp [h]
  have row2 (x : ↥U) :
      (w x-1)*(H.degree x+1) = (a x.val-1)*(d G U x.val+1) := by
    by_cases large : 2 ≤ a x.val
    · have e : d (retained G a) U x.val = d G U x.val := by
        unfold d
        congr 1
        ext y
        simp only [N,mem_filter]
        exact ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,by omega⟩⟩
      unfold w H
      rw [EvenCore.degree_in,e]
    simp [w,show a x.val - 1 = 0 by omega]
  erw [sum_congr (s₁:=univ) rfl (fun x _ => row x)] at charge
  simp only [row2] at charge
  rw [sum_coe_sort U (fun x => (a x-1)*(d G U x+1)),
    sum_coe_sort U (fun x => if 0 < a x then d G W x else 0),←sum_filter,hand] at charge
  have ar : (L : ℤ) + ↑(L%2) - 2 = 2 * (↑((L-1)/2 : ℕ) : ℤ) := by omega
  rw [ar,mul_assoc,←Nat.cast_mul] at charge
  omega
end Charge
variable {k : ℕ}
private theorem excess (a d k : ℕ) (cap : a ≤ k+1) :
    (k+1)*a ≤ (a-1)*(d+1) + k*(k-d) + (if 0 < a then k+1 else 0) := by
  by_cases h : a = 0
  · simp [h]
  rw [if_pos (show 0 < a by omega)]
  have e := Nat.mul_le_mul_left (a-1) (show k+1 ≤ d+1+(k-d) by omega)
  have u := Nat.mul_le_mul_right (k-d) (show a-1 ≤ k by omega)
  rw [Nat.mul_add (a-1) (d+1), Nat.mul_comm (a-1) (k+1), Nat.mul_sub, Nat.mul_one] at e
  omega
omit [DecidableEq V] in
private theorem positive_bound {U : Finset V} (a : V → ℕ)
    (small : ∀ x ∈ U, a x ≤ k+1) :
    (k+1)*(∑ x ∈ U, a x) ≤
      (∑ x ∈ U, (a x-1)*(d G U x+1)) + k*shortfall G k U +
        (k+1)*#(U.filter fun x => 0 < a x) := by
  have t := sum_le_sum (s:=U) (fun x hx => excess (a x) (d G U x) k (small x hx))
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul,
    Nat.mul_comm _ (k+1)] at t
  exact t
private theorem lost_edges {U : Finset V} (W : Finset V) (sub : W ⊆ U)
    {D : ℕ} (cap : ∀ x ∈ U, d G U x ≤ D) :
    edges G U ≤ edges G W + D*(#U-#W) := by
  have h := EvenCore.peel G (show U \ W ⊆ U from sdiff_subset)
  have eq : U \ (U \ W) = W := by
    ext x
    simp only [mem_sdiff]
    have f : x ∈ W → x ∈ U := fun u => sub u
    tauto
  rw [eq] at h
  apply h.trans
  have h' := sum_le_sum (s:=U \ W) fun x hx => cap x (mem_sdiff.mp hx).1
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,Nat.mul_comm] at h'
  exact Nat.add_le_add_left h' _
private theorem balance {T A D m H E R F J w : ℕ}
    (dk : k+1 ≤ D) (wm : w ≤ m)
    (pay : R+E ≤ H*m)
    (positive : (k+1)*A ≤ R+k*F+(k+1)*w)
    (cost : J ≤ E+D*(m-w))
    (lower : T+F ≤ A) (all : k*m+T ≤ A+J) :
    D*(k+1)*T + (k+1)*k*m ≤ D*(H+k+1)*m := by
  have nz : 1 ≤ D := by omega
  have de : k*D ≤ (D-1)*(k+1) := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.mul_comm k D]
    omega
  have c1 := Nat.mul_le_mul_left D pay
  have c2 := Nat.mul_le_mul_left D positive
  have c3 := Nat.mul_le_mul_left (k+1) cost
  have c4 := Nat.mul_le_mul_left ((D-1)*(k+1)) lower
  have c5 := Nat.mul_le_mul_left (k+1) all
  have c6 := Nat.mul_le_mul_right F de
  have c7 := Nat.mul_le_mul_right E dk
  have c8 := congrArg (fun z => (k+1)*D*z) (Nat.sub_add_cancel wm)
  have c9 := congrArg (fun z => z*(k+1)*T) (Nat.sub_add_cancel nz)
  have ca := congrArg (fun z => z*(k+1)*A) (Nat.sub_add_cancel nz)
  grind
omit [DecidableRel G.Adj] in
private theorem parityCap (b : Bip G S s) (nd : P.Nodup)
    (sub : ∀ z ∈ P, z ∈ S) (ch : P.IsChain G.Adj) (f : P.head? = some x) :
    ∀ w : Bool, P.length/2 ≤ #(P.toFinset.filter fun z => s z = w) := by
  intro w
  let t := if s x = w then 0 else 1
  have t1 : t ≤ 1 := by unfold t; split <;> omega
  let i := fun j : ℕ => if h : 2*j+t < P.length then P[2*j+t] else x
  have gi (j : ℕ) (hj : j ∈ range (P.length/2)) : 2*j+t < P.length := by
    rw [mem_range] at hj; omega
  rw [←card_range (P.length/2)]
  apply card_le_card_of_injOn i
  · intro j hj
    have h := Stuck.parity b sub ch f ⟨2*j+t,gi j hj⟩
    unfold i
    rw [dif_pos (gi j hj)]
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),?_⟩
    simp only [List.get_eq_getElem] at h
    by_cases he : s x = w
    · rw [←he]
      exact h.mpr (by simp [t,he])
    have n := mt h.mp (by simp [t,he])
    revert n he
    cases s x <;> cases w <;> simp
  intro u hu v hv e
  unfold i at e
  rw [dif_pos (gi u hu),dif_pos (gi v hv)] at e
  have := nd.getElem_inj_iff.mp e
  omega
private theorem quarter (b : Bip G S s) {C : Finset V} (cs : C ⊆ S) :
    edges G C ≤ #C * #C / 4 := by
  have cap : 4 * edges G C ≤ #C * #C := by
    exact OddBlock.mantel G (noOdd b cs)
  omega
def viable (k L N : ℕ) : Prop :=
  let D := 4*k-L/2
  let T := k*L+1-L*L/4
  D*((L-1)/2+k+1)*(N-L) < D*(k+1)*T + (k+1)*k*(N-L)
instance (k L N : ℕ) : Decidable (viable k L N) := by unfold viable; infer_instance
theorem extend (b : Bip G S s) (st : strict G k S)
    (limit : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    (path : PathOn G S x y P) (lo : 2 ≤ P.length) (hi : P.length ≤ 2*k)
    (yes : viable k P.length (#S)) :
    ∃ R : List V, PathOn G S x y R ∧ R.length = P.length+2 := by
  by_contra no
  have p : Stuck G S x y P := ⟨path,no⟩
  let L := P.length
  let D := 4*k-L/2
  let C := P.toFinset
  let U := S \ C
  let W := U.filter fun z => 0 < d G C z
  let T := k*L+1-L*L/4
  obtain ⟨nd,sub,ch,h,_⟩ := path
  have pc : C ⊆ S := fun _ hm => sub _ (List.mem_toFinset.mp hm)
  have size : #C = L := List.toFinset_card_of_nodup nd
  have sum : #U + L = #S := (congrArg (#U + ·) size.symm).trans (card_sdiff_add_card_eq_card pc)
  have small (z : V) (hz : z ∈ U) : d G C z ≤ k+1 := by
    have le := p.budget b (Q:=[z]) ⟨by simpa [U,C] using hz,by simp,by simp⟩
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,
      List.length_nil] at le
    change d G P.toFinset z ≤ k+1
    omega
  have cap (z : V) (hz : z ∈ U) : d G U z ≤ D := by
    let R := C.filter fun u => s u = !(s z)
    have u : N G U z ∪ R ⊆ S.filter fun v => s v = !(s z) := by
      intro v hv
      rcases mem_union.mp hv with n|r
      · obtain ⟨q,e⟩ := mem_filter.mp n
        have vs := (mem_sdiff.mp q).1
        have a := b _ (mem_sdiff.mp hz).1 v vs e
        apply mem_filter.mpr
        refine ⟨vs,?_⟩
        revert a
        cases s z <;> cases s v <;> simp
      exact mem_filter.mpr ⟨pc (mem_filter.mp r).1,(mem_filter.mp r).2⟩
    have sep : Disjoint (N G U z) R := disjoint_left.mpr fun _ hv r =>
      (mem_sdiff.mp (mem_filter.mp hv).1).2 (mem_filter.mp r).1
    have e := (card_le_card u).trans (limit _)
    rw [card_union_of_disjoint sep] at e
    have a : L/2 ≤ #R := parityCap b nd sub ch h _
    unfold D d
    omega
  have charge := priceBound (G:=G) (U:=U) (d G C) lo
    (fun Q mem nq chain => p.budget b ⟨mem,nq,chain⟩)
  have paid := positive_bound (G:=G) _ small
  have cost := lost_edges W (filter_subset ..) cap
  have area := quarter b pc
  have demand := demands G (strict_block G st) pc (by omega)
  rw [size] at demand area
  simp only [Nat.mul_zero,Nat.add_zero] at demand
  change k*L + shortfall G k U < edges G C + OddGeneral.contacts G C U ∧
    k*(#S) < edges G C + OddGeneral.contacts G C U + edges G U at demand
  have large : L*L/4 ≤ k*L := by
    have e := Nat.mul_le_mul_right L (show L ≤ 4*k by omega)
    rw [Nat.mul_assoc] at e
    omega
  have lb : T + shortfall G k U ≤ OddGeneral.contacts G C U := by unfold T; omega
  have whole : k*#U + T ≤ OddGeneral.contacts G C U + edges G U := by
    rw [←sum,Nat.mul_add] at demand
    unfold T
    omega
  have pay := balance (D:=D) (w:=#W) (by unfold D L; omega)
    (card_filter_le ..) charge paid cost lb whole
  rw [show #U = #S-L by omega] at pay
  exact Nat.not_le_of_gt yes pay
private theorem tested :
    ∀ i : Fin 6, ∀ j : Fin 19,
      let k := 10+i.val
      let L := 10+j.val
      L ≤ 2*k-2 → viable k L (8*k) := by
  decide +kernel
private theorem shrink {L N M : ℕ} (h : viable k L M) (lt : N ≤ M)
    (big : k+1 ≤ 4*k-L/2) : viable k L N := by
  let D := 4*k-L/2
  let H := (L-1)/2
  let T := k*L+1-L*L/4
  have le : (k+1)*k ≤ D*(H+k+1) := Nat.mul_le_mul big (by omega)
  have sh := Nat.mul_le_mul_right (M-L-(N-L)) le
  have w := Nat.sub_add_cancel (show N-L ≤ M-L by omega)
  have p := congrArg (fun u => (k+1)*k*u) w
  have q := congrArg (fun u => D*(H+k+1)*u) w
  simp only [Nat.mul_add _ (M-L-(N-L))] at p q
  change D*(H+k+1)*(M-L) < D*(k+1)*T + (k+1)*k*(M-L) at h
  change D*(H+k+1)*(N-L) < D*(k+1)*T + (k+1)*k*(N-L)
  omega
theorem extend10 (hk : 10 ≤ k) (up : k ≤ 15)
    (b : Bip G S s) (st : strict G k S)
    (limit : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    (path : PathOn G S x y P) (lo : 10 ≤ P.length) (hi : P.length ≤ 2*k-2) :
    ∃ R : List V, PathOn G S x y R ∧ R.length = P.length+2 := by
  have size : #S ≤ 8*k := by
    have a := card_filter_add_card_filter_not (s:=S) (fun z => s z = true)
    have h : (fun z => ¬ s z = true) = (fun z => s z = false) := by ext; simp
    have t : #(S.filter fun z => ¬s z = true) ≤ 4*k := by
      simpa using limit false
    have l := limit true
    omega
  apply extend b st limit path (by omega) (by omega)
  apply shrink _ size (by omega)
  have h := tested ⟨k-10,by omega⟩ ⟨P.length-10,by omega⟩
  simpa only [Nat.add_sub_of_le hk,Nat.add_sub_of_le lo] using h (by simp;omega)
structure Initial (G : SimpleGraph V) (S : Finset V) (x y : V) (P : List V) : Prop where
  path : PathOn G S x y P
  long : 10 ≤ P.length
  least : ∀ R : List V, PathOn G S x y R → 10 ≤ R.length → P.length ≤ R.length
namespace Initial
omit [DecidableRel G.Adj] [DecidableEq V] in
theorem cut (p : Initial G S x y P) {i j : Fin P.length} (lt : i.val < j.val)
    {R : List V} (nd : R.Nodup) (sub : ∀ z ∈ R, z ∈ S)
    (out : ∀ z ∈ R, z ∉ P) (ch : R.IsChain G.Adj)
    (a : ∀ z ∈ R.head?, G.Adj (P.get i) z) (b : ∀ z ∈ R.getLast?, G.Adj z (P.get j))
    (direct : R = [] → G.Adj (P.get i) (P.get j)) :
    j.val ≤ i.val+1+R.length ∨ P.length+R.length ≤ j.val-i.val+8 := by
  obtain ⟨np,ins,path,head,last⟩ := p.path
  let A := P.take (i.val+1)
  let B := P.drop j.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have mb : B ⊆ P := fun _ t => List.mem_of_mem_drop t
  have dis : A.Disjoint B := by
    intro z h k
    obtain ⟨u,hu,e⟩ := List.mem_iff_getElem.mp h
    obtain ⟨v,hv,f⟩ := List.mem_iff_getElem.mp k
    unfold A at hu e
    unfold B at hv f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj np).mp (e.trans f.symm)
    rw [List.length_take] at hu
    omega
  have na : A.Nodup := np.sublist (List.take_sublist _ _)
  have nb : B.Nodup := np.sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get i) := by simp [A,List.getLast?_take]
  have fb : B.head? = some (P.get j) := by simp [B,List.head?_drop]
  have link : (A ++ R).IsChain G.Adj :=
    List.isChain_append.mpr ⟨path.take _,ch,by simpa [la] using a⟩
  have way : PathOn G S x y (A ++ R ++ B) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · apply (na.append nd (fun _ h k => out _ k (ma h))).append nb
      intro z h k
      rcases List.mem_append.mp h with t|t
      · exact dis t k
      · exact out _ t (mb k)
    · intro z hz
      rcases List.mem_append.mp hz with t|t
      · rcases List.mem_append.mp t with h|h
        · exact ins _ (ma h)
        · exact sub _ h
      · exact ins _ (mb t)
    · refine List.isChain_append.mpr ⟨link,path.drop _,?_⟩
      by_cases h : R = []
      · simpa [h,la,fb] using direct h
      simpa [List.getLast?_append_of_ne_nil _ h,fb] using b
    · simp [List.head?_append,A,List.head?_take,head]
    · simp [List.getLast?_append,B,List.getLast?_drop,last,show ¬P.length ≤ j.val by omega]
  have l := p.least _ way
  simp only [A,B,List.length_append,List.length_take,List.length_drop] at l
  omega
private def slots (b : ℕ) :=
  ((range 8) ×ˢ (range 8)).filter fun z => z.1 + z.2 ≤ 7 ∧ (z.1 + z.2) % 2 = b
private theorem slotsBound (b : ℕ) (h : b ≤ 1) : #(slots b) ≤ 20 := by
  have r : b = 0 ∨ b = 1 := by omega
  rcases r with rfl|rfl <;> decide +kernel
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem odd (p : Initial G S x y P) (b : Bip G S s)
    {i j : Fin P.length} (e : G.Adj (P.get i) (P.get j)) : i.val%2 ≠ j.val%2 := by
  obtain ⟨_,sub,ch,f,_⟩ := p.path
  have u := Stuck.parity b sub ch f i
  have v := Stuck.parity b sub ch f j
  have h := b _ (sub _ (P.get_mem _)) _ (sub _ (P.get_mem _)) e
  revert h u v
  cases s (P.get i) <;> cases s (P.get j) <;> cases s x <;> simp <;> omega
theorem internal (p : Initial G S x y P) (b : Bip G S s) :
    edges G P.toFinset ≤ P.length+20 := by
  let f := fun i : ℕ => P[i]?.getD x
  have fv (i : Fin P.length) : f i.val = P.get i := by simp [f]
  let A := (range P.length).image fun i => (f i, f (i+1))
  let B := (slots (P.length%2)).image fun z => (f z.1,f (P.length-1-z.2))
  let D := A ∪ B
  have front {i j : Fin P.length} (lt : i.val < j.val) (e : G.Adj (P.get i) (P.get j)) :
      (P.get i,P.get j) ∈ D := by
    have cap := p.cut lt (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (fun _ => e)
    simp only [List.length_nil,Nat.add_zero] at cap
    rcases cap with le|far
    · apply mem_union_left
      exact mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,by simp only [show i.val+1=j.val by omega,fv]⟩
    have o := p.odd b e
    apply mem_union_right
    refine mem_image.mpr ⟨(i.val,P.length-1-j.val),?_,?_⟩
    · simp only [slots,mem_filter,mem_product,mem_range]
      omega
    · simp only [show P.length-1-(P.length-1-j.val) = j.val by omega,fv]
  let C := P.toFinset
  let E := (C ×ˢ C).filter fun z => G.Adj z.1 z.2
  have count : #E = 2*edges G C := by
    rw [←hand]
    unfold E
    rw [card_filter,sum_product]
    simp only [d,N,card_filter]
  have sub : E ⊆ D ∪ D.image Prod.swap := by
    rintro ⟨u,v⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_product.mp m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp l)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp r)
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · exact mem_union_left _ (front lt e)
    · have := Fin.ext eq
      subst i
      exact absurd rfl e.ne
    exact mem_union_right _ (mem_image.mpr ⟨_,front gt e.symm,rfl⟩)
  have ac : #A ≤ P.length := card_image_le.trans (card_range _).le
  have bc : #B ≤ 20 := card_image_le.trans (slotsBound _ (by omega))
  have dc : #D ≤ #A + #B := card_union_le ..
  have ec := (card_le_card sub).trans (card_union_le ..)
  have ic : #(D.image Prod.swap) ≤ #D := card_image_le
  change edges G C ≤ _
  omega
theorem window (p : Initial G S x y P) (b : Bip G S s) (long : 21 ≤ P.length)
    {z : V} (hz : z ∈ S \ P.toFinset) :
    d G (P.take (P.length-5)).toFinset z ≤ 2 := by
  let T := P.take (P.length-5)
  let C := N G T.toFinset z
  have pos (v : V) (hv : v ∈ C) : ∃ i : Fin P.length, i.val < P.length-5 ∧ P.get i = v := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (mem_filter.mp hv).1)
    unfold T at hi e
    rw [List.length_take] at hi
    rw [List.getElem_take] at e
    exact ⟨⟨i,by omega⟩,by simp;omega,e⟩
  have space {i j : Fin P.length} (a : P.get i ∈ C) (d : P.get j ∈ C) (lt : i.val < j.val) :
      j.val = i.val+2 ∨ P.length ≤ j.val-i.val+7 := by
    obtain ⟨zs,out⟩ := mem_sdiff.mp hz
    have nz : z ∉ P := fun h => out (List.mem_toFinset.mpr h)
    have za : G.Adj z (P.get i) := (mem_filter.mp a).2
    have zd : G.Adj z (P.get j) := (mem_filter.mp d).2
    have cap := p.cut lt (R:=[z]) (by simp) (by simp [zs]) (by simp [nz]) (by simp)
      (by simpa using za.symm) (by simpa using zd) (by simp)
    have adj : j.val ≠ i.val+1 := by
      intro eq
      obtain ⟨_,sub,ch,_,_⟩ := p.path
      have ed : G.Adj (P.get i) (P.get j) := by
        simpa only [List.get_eq_getElem,←eq] using ch.getElem i.val (by omega)
      have mi := sub _ (P.get_mem i)
      have mj := sub _ (P.get_mem j)
      have u := b _ zs _ mi za
      have v := b _ zs _ mj zd
      have w := b _ mi _ mj ed
      revert u v w
      cases s z <;> cases s (P.get i) <;> cases s (P.get j) <;> simp
    simp only [List.length_cons,List.length_nil] at cap
    omega
  change #C ≤ 2
  by_cases h : C.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  let J := univ.filter fun i : Fin P.length => P.get i ∈ C ∧ i.val < P.length-5
  have hj : J.Nonempty := by
    obtain ⟨u,m⟩ := h
    obtain ⟨i,hi,rfl⟩ := pos _ m
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,m,hi⟩⟩
  obtain ⟨i,mi,min⟩ := exists_min_image J Fin.val hj
  have ci := (mem_filter.mp mi).2.1
  have rest : #(C.erase (P.get i)) ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨vj,vp⟩ := mem_erase.mp hv
    obtain ⟨wj,wp⟩ := mem_erase.mp hw
    obtain ⟨j,jb,rfl⟩ := pos _ vp
    obtain ⟨k,kb,rfl⟩ := pos _ wp
    have ij : i.val < j.val := lt_of_le_of_ne (min j (mem_filter.mpr ⟨mem_univ _,vp,jb⟩))
      (fun e => vj (congrArg P.get (Fin.ext e.symm)))
    have ik : i.val < k.val := lt_of_le_of_ne (min k (mem_filter.mpr ⟨mem_univ _,wp,kb⟩))
      (fun e => wj (congrArg P.get (Fin.ext e.symm)))
    have a := space ci vp ij
    have d := space ci wp ik
    rcases Nat.lt_trichotomy j.val k.val with lt|e|gt
    · have := space vp wp lt; omega
    · exact congrArg P.get (Fin.ext e)
    · have := space wp vp gt; omega
  have := card_erase_add_one ci
  omega
private theorem cost {C W : Finset V} (st : strict G k S)
    (sub : C ⊆ S) (ws : W ⊆ C) (nz : 0 < #W) :
    k * #W < edges G C + ∑ z ∈ S \ C, d G W z := by
  have inside := ws.trans sub
  have low := st (S \ W) (Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset,fun e => by have := card_sdiff_add_card_eq_card inside; rw [e] at this;omega⟩)
  have sub' : C \ W ⊆ S \ W := sdiff_subset_sdiff sub (Subset.refl _)
  have eq : (S \ W) \ (C \ W) = S \ C := by
    ext z
    simp only [mem_sdiff]
    have := fun h : z ∈ W => ws h
    tauto
  let U := S \ C
  have shift (A : Finset V) : (∑ x ∈ A, d G U x) = ∑ x ∈ U, d G A x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G A U (fun _ => 1)
  have split : (∑ x ∈ U, d G C x) = (∑ x ∈ U, d G W x) + ∑ x ∈ U, d G (C \ W) x := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun x _ => split_d G ws x)
  rw [split_edges G sub',eq,split_edges G sub,shift,shift,split,
    ←card_sdiff_add_card_eq_card inside,Nat.mul_add] at low
  change k*#W < edges G C + ∑ x ∈ U, d G W x
  omega
theorem short (p : Initial G S x y P) (b : Bip G S s) (st : strict G k S)
    (cap : #S ≤ 8*k) (hk : 10 ≤ k) : P.length ≤ 2*k := by
  by_contra! bad
  have big : 21 ≤ P.length := by omega
  let C := P.toFinset
  let W := (P.take (P.length-5)).toFinset
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have wc : W ⊆ C := fun z hz =>
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hz))
  have ws : #W = P.length-5 := by
    unfold W
    rw [List.toFinset_card_of_nodup (p.path.1.sublist (List.take_sublist _ _)),List.length_take]
    omega
  have ext : (∑ z ∈ S \ C, d G W z) ≤ 2*(#S-P.length) := by
    have h := sum_le_sum (s:=S \ C) fun z hz => p.window b big hz
    have eq : #C = P.length := List.toFinset_card_of_nodup p.path.1
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset cs,eq,Nat.mul_comm] at h
    exact h
  have a := cost st cs wc (by omega)
  have e : edges G C ≤ P.length+20 := p.internal b
  have le : P.length ≤ #S := (List.toFinset_card_of_nodup p.path.1).symm.le.trans (card_le_card cs)
  have t := Nat.mul_le_mul_right (#W) hk
  omega
end Initial
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem initial (h : ∃ Q : List V, PathOn G S x y Q ∧ 10 ≤ Q.length) :
    ∃ P, Initial G S x y P := by
  classical
  let good := fun n => ∃ P, PathOn G S x y P ∧ 10 ≤ P.length ∧ P.length = n
  have ex : ∃ n, good n := by obtain ⟨Q,q,l⟩ := h; exact ⟨_,Q,q,l,rfl⟩
  obtain ⟨P,pp,len,e⟩ := Nat.find_spec ex
  refine ⟨P,pp,len,?_⟩
  intro R path large
  rw [e]
  exact Nat.find_min' ex ⟨R,path,large,rfl⟩
theorem exact_path (hk : 10 ≤ k) (up : k ≤ 15)
    (b : Bip G S s) (st : strict G k S)
    (limit : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    (start : ∃ Q : List V, PathOn G S x y Q ∧ 10 ≤ Q.length) :
    ∃ Q : List V, PathOn G S x y Q ∧ Q.length = if s x = s y then 2*k-1 else 2*k := by
  have size : #S ≤ 8*k := by
    have a := card_filter_add_card_filter_not (s:=S) (fun z => s z = true)
    have t : #(S.filter fun z => ¬s z = true) ≤ 4*k := by simpa using limit false
    have l := limit true
    omega
  obtain ⟨P,p⟩ := initial start
  have key (Q : List V) (q : PathOn G S x y Q) (l : 10 ≤ Q.length) (u : Q.length ≤ 2*k) :
      ∃ R, PathOn G S x y R ∧ R.length = if s x = s y then 2*k-1 else 2*k := by
    induction n : 2*k-Q.length using Nat.strong_induction_on generalizing Q with
    | h i ih =>
      by_cases short : Q.length ≤ 2*k-2
      · obtain ⟨R,r,e⟩ := extend10 hk up b st limit q l short
        exact ih (2*k-R.length) (by omega) R r (by omega) (by omega) rfl
      obtain ⟨nd,sub,ch,f,last⟩ := q
      have pr := Stuck.parity b sub ch f ⟨Q.length-1,by omega⟩
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at last
      simp only [List.get_eq_getElem,last] at pr
      refine ⟨Q,⟨nd,sub,ch,f,?_⟩,?_⟩
      · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),last]
      split
      · rename_i e; have := pr.mp e.symm; omega
      · rename_i e; have := mt pr.mpr (Ne.symm e); omega
  exact key P p.path p.long (p.short b st size hk)
section Leaf
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour OddBlock OddLower
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T A B : Finset V} {x y z : V} {s : V → Bool} {k : ℕ}
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem rev {L : List V} (h : Route G S x y L) :
    Route G S y x L.reverse := by
  refine ⟨by simpa using h.stop,by simpa using h.head,
    fun _ hx => h.inside _ (List.mem_reverse.mp hx),by simpa using h.nd,?_⟩
  exact List.isChain_reverse.mpr (h.chain.imp fun _ _ e => e.symm)
omit [DecidableRel G.Adj] in
private theorem ends {n : ℕ} {w : ℕ → V} (sub : ({x,y} : Finset V) ⊆ S)
    (p : OddEar.Ear G S {x,y} n w) :
    ∃ L : List V, Route G S x y L ∧ L.length = n+2 := by
  let f := fun i : Fin (n+2) => w i.val
  let L := List.ofFn f
  have size : L.length = n+2 := by simp [L]
  have rt : Route G S (w 0) (w (n+1)) L := by
    constructor
    · simp [L,f]
    · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
      simp only [L,List.getElem_ofFn,List.length_ofFn,f,show n+2-1=n+1 by omega]
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_ofFn.mp ha
      change w i.val ∈ S
      by_cases a : i.val = 0
      · rw [a]; exact sub p.start
      by_cases b : i.val = n+1
      · rw [b]; exact sub p.stop
      exact (mem_sdiff.mp (p.internal _ (by omega) (by omega))).1
    · apply List.nodup_iff_injective_get.mpr
      intro i j eq
      simp only [L,List.get_ofFn,f,Fin.val_cast] at eq
      exact Fin.ext (p.inj _ _ (by omega) (by omega) eq)
    · apply List.isChain_iff_getElem.mpr
      intro i hi
      simpa only [L,List.getElem_ofFn,f] using p.edge i (by omega)
  have h := p.start
  have t := p.stop
  have ne : w 0 ≠ w (n+1) := fun e => by have := p.inj _ _ (by omega) le_rfl e;omega
  simp only [mem_insert,mem_singleton] at h t
  rcases h with h|h <;> rcases t with t|t <;> rw [h,t] at rt ne
  · exact absurd rfl ne
  · exact ⟨L,rt,size⟩
  · exact ⟨_,rev rt,by simpa using size⟩
  · exact absurd rfl ne
private theorem inPiece (hk : 10 ≤ k) (st : strict G k S)
    (pc : Piece G S T z) (nc : NoCut G T)
    (xt : x ∈ T) (yt : y ∈ T) (ne : x ≠ y) :
    ∃ L : List V, Route G T x y L ∧ 10 ≤ L.length := by
  let D : Finset V := {x,y}
  have sub : D ⊆ T := by
    intro a ha
    simp only [D,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> assumption
  have size : #D = 2 := by simp [D,ne]
  have lo := card_le_card sub
  have e := transfer G st pc ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one] at e
  have lost := EvenCore.peel G sub
  have cost : (∑ x ∈ D, d G T x) ≤ #T * #D := cross_bound G D T
  rw [size] at cost
  have cap := Nat.mul_le_mul_right (#T-1) hk
  have dense : 6*(#(T \ D)-1) < edges G (T \ D) := by
    rw [card_sdiff_of_subset sub,size]
    rw [Nat.mul_sub k,Nat.mul_one] at cap
    omega
  obtain ⟨n,le,w,p⟩ := earOfDensity nc sub (by omega) (Subset.refl _) (by decide)
    (show 8 ≤ 6+2 by decide) dense
  obtain ⟨L,rt,len⟩ := ends sub p
  exact ⟨L,rt,by omega⟩
private theorem closed_big (st : strict G k S) (b : Bip G S s) (sub : A ⊆ S)
    (nz : A.Nonempty) (closed : ∀ a ∈ A, ∀ y ∈ S, G.Adj a y → y ∈ A) :
    4*k < #A := by
  have c := card_sdiff_add_card_eq_card sub
  have pos := card_pos.mpr nz
  have small : S \ A ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset,fun h => by rw [h] at c;omega⟩
  have zero : ∑ x ∈ A, d G (S \ A) x = 0 := by
    refine sum_eq_zero (fun x hx => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_))
    intro y hy
    obtain ⟨p,e⟩ := mem_filter.mp hy
    obtain ⟨v,w⟩ := mem_sdiff.mp p
    exact w (closed x hx y v e)
  have l := st _ small
  rw [split_edges G sub,zero,←c,Nat.mul_add] at l
  have e := Nat.mul_lt_mul_of_pos_left (show k*#A < edges G A by omega) (by decide : 0 < 4)
  rw [←Nat.mul_assoc] at e
  exact Nat.lt_of_mul_lt_mul_right (e.trans_le (mantel G (noOdd b sub)))
private theorem reach (st : strict G k S) (b : Bip G S s) (size : #S ≤ 8*k)
    (pc : Piece G S T z) (ys : y ∈ S) (out : y ∉ T) :
    ∃ L, Route G (S \ T.erase z) z y L := by
  classical
  let Q := S \ T.erase z
  let U := restricted G Q
  have zq : z ∈ Q := mem_sdiff.mpr ⟨pc.1 pc.2.1,by simp⟩
  have yq : y ∈ Q := mem_sdiff.mpr ⟨ys,fun h => out (mem_of_mem_erase h)⟩
  suffices h : U.Reachable z y by
    obtain ⟨L,d,i,e,f,l⟩ := connectedPath (R:=G) zq h
    exact ⟨L,f,l,i,d,e⟩
  by_contra no
  let A := Q.filter fun x => U.Reachable x y
  have ya : y ∈ A := mem_filter.mpr ⟨yq,Reachable.rfl⟩
  have za : z ∉ A := fun hz => no (mem_filter.mp hz).2
  have asub : A ⊆ S := (filter_subset ..).trans sdiff_subset
  have closed (x) (hx : x ∈ A) (v) (hv : v ∈ S) (e : G.Adj x v) : v ∈ A := by
    obtain ⟨xq,xy⟩ := mem_filter.mp hx
    have vq : v ∈ Q := by
      refine mem_sdiff.mpr ⟨hv,fun h => ?_⟩
      obtain ⟨ne,m⟩ := mem_erase.mp h
      have xt := pc.2.2 _ m ne _ (asub hx) e.symm
      have xz : x ≠ z := fun eq => za (eq ▸ hx)
      exact (mem_sdiff.mp xq).2 (mem_erase.mpr ⟨xz,xt⟩)
    have adj : U.Adj v x := ⟨e.symm,vq,xq⟩
    exact mem_filter.mpr ⟨vq,adj.reachable.trans xy⟩
  have a := closed_big st b asub ⟨_,ya⟩ closed
  have r := closed_big (A:=S \ A) st b sdiff_subset
    ⟨z,mem_sdiff.mpr ⟨pc.1 pc.2.1,za⟩⟩ (by
      intro u hu v hv e
      have h := mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨hv,fun va => h.2 (closed v va u h.1 e.symm)⟩)
  have := card_sdiff_add_card_eq_card asub
  omega
private theorem fromLeaf (hk : 10 ≤ k) (st : strict G k S) (b : Bip G S s)
    (size : #S ≤ 8*k) (pc : Piece G S T z) (nc : NoCut G T)
    (xt : x ∈ T) (xz : x ≠ z) (ys : y ∈ S) (ne : x ≠ y) :
    ∃ Q : List V, PathOn G S x y Q ∧ 10 ≤ Q.length := by
  by_cases yt : y ∈ T
  · obtain ⟨L,u,h⟩ := inPiece hk st pc nc xt yt ne
    exact ⟨L,⟨u.nd,fun a ha => pc.1 (u.inside a ha),u.chain,u.head,u.stop⟩,h⟩
  obtain ⟨L,u,h⟩ := inPiece hk st pc nc xt pc.2.1 xz
  obtain ⟨R,r⟩ := reach st b size pc ys yt
  let A := (T.erase z).erase x
  have asub : A ⊆ S := (erase_subset ..).trans ((erase_subset ..).trans pc.1)
  have e : insert x (insert z A) = T := by
    ext a
    simp only [A,mem_insert,mem_erase]
    have hx : a = x → a ∈ T := fun eq => eq.symm ▸ xt
    have hz : a = z → a ∈ T := fun eq => eq.symm ▸ pc.2.1
    tauto
  have eq : S.erase x \ A = S \ T.erase z := by
    ext a
    simp only [A,mem_sdiff,mem_erase]
    have hx : a = x → a ∈ T ∧ a ≠ z := by rintro rfl;exact ⟨xt,xz⟩
    tauto
  obtain ⟨Q,q,l⟩ := routeJoin (x:=x) (y:=y) (z:=z) (L:=L) (R:=R) asub
    (pc.1 xt) (pc.1 pc.2.1) (by rw [e];exact u) (by rw [eq];exact r)
  exact ⟨Q,⟨q.nd,q.inside,q.chain,q.head,q.stop⟩,h.trans l⟩
omit [DecidableRel G.Adj] in
private theorem leaf (pc : Piece G S T z) (non : 2 ≤ #T) :
    ∃ U w, Piece G S U w ∧ NoCut G U ∧ 2 ≤ #U ∧ U.erase w ⊆ T.erase z := by
  induction T using Finset.strongInductionOn generalizing z with
  | _ T ih =>
    by_cases nc : NoCut G T
    · exact ⟨_,_,pc,nc,non,Subset.rfl⟩
    unfold NoCut at nc
    push Not at nc
    obtain ⟨w,wt,A,B,na,nb,dis,cover,no⟩ := nc
    have lift (I J : Finset V) (ni : I.Nonempty) (nj : J.Nonempty) (d : Disjoint I J)
        (e : I ∪ J = T.erase w) (block : ∀ i ∈ I, ∀ j ∈ J, ¬ G.Adj i j) (zi : z ∉ I) :
        ∃ U w, Piece G S U w ∧ NoCut G U ∧ 2 ≤ #U ∧ U.erase w ⊆ T.erase z := by
      have it : I ⊆ T.erase w := by rw [←e]; exact subset_union_left
      have wi : w ∉ I := fun h => (mem_erase.mp (it h)).1 rfl
      have inn := card_pos.mpr ni
      have jnn := card_pos.mpr nj
      have eq := congrArg Finset.card e
      rw [card_union_of_disjoint d,card_erase_of_mem wt] at eq
      have sz := card_insert_of_notMem wi
      have sub : insert w I ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨insert_subset wt (it.trans (erase_subset ..)),fun h => ?_⟩
        rw [h] at sz;omega
      have u := subpiece G pc wt e block (.inl zi)
      obtain ⟨U,v,h,n,r,t⟩ := ih _ sub u (by omega)
      refine ⟨U,v,h,n,r,fun a ha => ?_⟩
      have ht := mem_erase.mp (t ha)
      have ia := (mem_insert.mp ht.2).resolve_left ht.1
      exact mem_erase.mpr ⟨fun hz => zi (hz ▸ ia),(mem_erase.mp (it ia)).2⟩
    by_cases q : z ∈ A
    · exact lift B A nb na dis.symm ((union_comm B A).trans cover)
        (fun b hb a ha e => no a ha b hb e.symm) (disjoint_left.mp dis q)
    exact lift A B na nb dis cover no q
def Good (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  ∀ y ∈ S, x ≠ y → ∃ Q : List V, PathOn G S x y Q ∧ 10 ≤ Q.length
theorem many (hk : 10 ≤ k) (st : strict G k S) (b : Bip G S s)
    (size : #S ≤ 8*k) :
    (∀ x ∈ S, Good G S x) ∨
    (8*k ≤ #S+1 ∧ ∃ W ⊆ S, #(S \ W) ≤ 2 ∧ ∀ x ∈ W, Good G S x) := by
  by_cases nc : NoCut G S
  · left
    intro x hx y hy ne
    have pc : Piece G S S x := ⟨Subset.rfl,hx,fun _ _ _ _ h _ => h⟩
    obtain ⟨L,l,h⟩ := inPiece hk st pc nc hx hy ne
    exact ⟨L,⟨l.nd,l.inside,l.chain,l.head,l.stop⟩,h⟩
  right
  unfold NoCut at nc
  push Not at nc
  obtain ⟨z,hz,A,B,na,nb,dis,cover,no⟩ := nc
  have shrink (I J : Finset V) (ni : I.Nonempty) (e : I ∪ J = S.erase z)
      (block : ∀ i ∈ I, ∀ j ∈ J, ¬ G.Adj i j) :
      4*k ≤ #I+1 ∧ ∃ W ⊆ I, 4*k ≤ #W+1 ∧ ∀ x ∈ W, Good G S x := by
    have t : Piece G S S z := ⟨Subset.rfl,hz,fun _ _ _ _ h _ => h⟩
    have pc := subpiece G t hz e block (Or.inr rfl)
    have iz : z ∉ I := by intro h;have := mem_union_left J h;rw [e] at this;simp at this
    have l := card_insert_of_notMem iz
    have non := card_pos.mpr ni
    obtain ⟨U,w,u,nc,big,sub⟩ := leaf pc (by omega)
    have le := large_or_odd G st u big (noOdd b u.1)
    rw [erase_insert iz] at sub
    have a := card_le_card sub
    rw [card_erase_of_mem u.2.1] at a
    refine ⟨by omega,U.erase w,sub,by rw [card_erase_of_mem u.2.1];omega,?_⟩
    intro x hx y hy ne
    obtain ⟨xw,xu⟩ := mem_erase.mp hx
    exact fromLeaf hk st b size u nc xu xw hy ne
  obtain ⟨a,L,la,ll,lg⟩ := shrink A B na cover no
  obtain ⟨d,R,rb,rr,rg⟩ := shrink B A nb ((union_comm B A).trans cover)
    (fun i hi j hj e => no j hj i hi e.symm)
  have eq := congrArg Finset.card cover
  rw [card_union_of_disjoint dis,card_erase_of_mem hz] at eq
  have bound : L ∪ R ⊆ S :=
    (union_subset_union la rb).trans (by rw [cover]; exact erase_subset ..)
  refine ⟨by omega,L ∪ R,bound,?_,fun x hx => ?_⟩
  · rw [card_sdiff_of_subset bound,card_union_of_disjoint (dis.mono la rb)]
    omega
  exact (mem_union.mp hx).elim (lg x) (rg x)
end Leaf
section Core
variable {m k : ℕ} {c : Coloring m} {g : Color} {S : Finset (Vertex m)}
  {s : Vertex m → Bool}
theorem bipartitePaths (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    #S ≤ 6*k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      route c g S x y (if s x = s y then 2*k-1 else 2*k) := by
  let G := c.colourGraph g
  let L := S.filter fun x => s x = false
  let R := S.filter fun x => s x = true
  let X := univ \ S
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact b x a y d ⟨ne,e⟩ (u.trans v.symm)
  have lim (w : Bool) : #(S.filter fun x => s x = w) ≤ 4*k :=
    (blank w).bound (by omega) avoid
  have ls : L ⊆ S := filter_subset ..
  have rs : R ⊆ S := filter_subset ..
  have dis : Disjoint L R := disjoint_left.mpr (by
    intro x hx hy
    have eq := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    contradiction)
  have uni : L ∪ R = S := by
    ext x
    simp only [L,R,mem_union,mem_filter]
    cases s x <;> simp
  have size : #L + #R = #S := by rw [←card_union_of_disjoint dis,uni]
  have a : #L ≤ 4*k := lim false
  have d : #R ≤ 4*k := lim true
  have cap : #S ≤ 8*k := by omega
  have u : #X + #S = m := (card_sdiff_add_card_eq_card (subset_univ S)).trans (by simp)
  have cross (x) (hx : x ∈ L) (y) (hy : y ∈ R) (ok : Good G S x) :
      route c g S x y (2*k) := by
    have dif : s x ≠ s y := by rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2];decide
    have ne : x ≠ y := fun e => dif (congrArg s e)
    obtain ⟨Q,p,e⟩ := exact_path hk up b st lim (ok _ (rs hy) ne)
    exact ⟨Q,p,by simpa [dif] using e⟩
  have all : ∀ x ∈ S, Good G S x := by
    rcases many hk st b cap with h|⟨large,W,ws,loss,good⟩
    · exact h
    let Y := X.filter fun z => #(hits c g L z) ≤ 2
    let Z := X \ Y
    have ys : Y ⊆ X := filter_subset ..
    have zs : Z ⊆ X := sdiff_subset
    have few (z) (hz : z ∈ Z) : #(hits c g R z) ≤ 2 := by
      obtain ⟨out,notY⟩ := mem_sdiff.mp hz
      have h : #(S \ W) < #(hits c g L z) := by
        by_contra! l
        exact notY (mem_filter.mpr ⟨out,l.trans loss⟩)
      obtain ⟨x,hm,n⟩ := exists_mem_notMem_of_card_lt_card h
      obtain ⟨hx,e⟩ := mem_filter.mp hm
      have inW : x ∈ W := by by_contra no; exact n (mem_sdiff.mpr ⟨ls hx,no⟩)
      by_contra! hi
      obtain ⟨y,mem⟩ := card_pos.mp (show 0 < #(hits c g R z) by omega)
      obtain ⟨hy,f⟩ := mem_filter.mp mem
      exact avoid ((cross _ hx _ hy (good _ inW)).one (mem_sdiff.mp out).2 e f)
    have lsep : Disjoint Y L :=
      disjoint_left.mpr fun _ hz hx => (mem_sdiff.mp (ys hz)).2 (ls hx)
    have rsep : Disjoint Z R :=
      disjoint_left.mpr fun _ hz hx => (mem_sdiff.mp (zs hz)).2 (rs hx)
    have lc : #Y + #L ≤ 4*k := (blank false).capacity (by omega) avoid
      (by change _ ≤ #L;omega) lsep (fun _ hz => (mem_filter.mp hz).2)
    have rc : #Z + #R ≤ 4*k := (blank true).capacity (by omega) avoid
      (by change _ ≤ #R;omega) rsep few
    have cover : #Z + #Y = #X := card_sdiff_add_card_eq_card ys
    omega
  have paths (x) (hx : x ∈ S) (y) (hy : y ∈ S) (ne : x ≠ y) :
      route c g S x y (if s x = s y then 2*k-1 else 2*k) :=
    exact_path hk up b st lim (all _ hx _ hy ne)
  refine ⟨?_,paths⟩
  have floor := pathFloor (by omega : 4 ≤ k) ord avoid (blank false) (blank true) dis
    (by
      intro x hx y hy
      rw [uni]
      exact cross _ hx _ hy (all _ (ls hx)))
    (by
      intro x hx y hy ne
      rw [uni]
      have h := paths _ (ls hx) _ (ls hy) ne
      simpa [(mem_filter.mp hx).2,(mem_filter.mp hy).2] using h)
    (by
      intro x hx y hy ne
      rw [uni]
      have h := paths _ (rs hx) _ (rs hy) ne
      simpa [(mem_filter.mp hx).2,(mem_filter.mp hy).2] using h)
  rw [uni] at floor
  change 2*k+1 ≤ #X at floor
  omega
end Core
end Erdos556.OddSmall.Low
end

-- OddTeenRound
section
namespace Erdos556.OddTeenRound
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddSmallRound
variable {m k : ℕ} {c : Coloring m}
def budget (k s : ℕ) : ℕ :=
  if s=0 then 240+20*(k-12)
  else if 5*k ≤ s then
    min (if k=12 then 79 else if k=13 then 90 else if k=14 then 101 else 113) (k+2+(k-2)*(6*k-s))
  else 120+35*(k-12)
private def fee (k x : ℕ) := budget k (if x=0 then 0 else 4*k+x)
private def score (k x : ℕ) := Erdos556.OddSmallRound.value k x + 4*fee k x
private def best (k : ℕ) : ℕ → ℕ
  | 0 => score k 0
  | n+1 => max (score k (n+1)) (best k n)
private theorem le_best {n z : ℕ} (le : z ≤ n) : score k z ≤ best k n := by
  induction n with
  | zero => simp [show z=0 by omega,best]
  | succ n ih =>
    rw [best]
    by_cases eq : z = n+1
    · rw [eq];exact le_max_left ..
    exact (ih (by omega)).trans (le_max_right ..)
private def slack (k : ℕ) := if k≤13 then 12 else if k=14 then 22 else 44
private def check (k : ℕ) : Bool :=
  (List.range (2*k+1)).all fun x => (List.range (x+1)).all fun y =>
    decide (score k x + score k y + best k (min y (4*k+10-(x+y))) + slack k ≤ 4*k*(8*k+1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem checked : ∀ k ∈ [12,13,14,15], check k = true := by
  rw [← List.all_eq_true]
  decide +kernel
private theorem arithmetic {x y z : ℕ} (hk : 12 ≤ k) (up : k ≤ 15)
    (a : x ≤ 2*k) (b : y ≤ x) (d : z ≤ y) (sz : x+y+z ≤ 4*k+10) :
    score k x + score k y + score k z < 4*k*(8*k+1) := by
  have h := checked k (by simp;omega)
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := of_decide_eq_true (List.all_eq_true.mp p y (List.mem_range.mpr (by omega)))
  have v : score k z ≤ best k (min y (4*k+10-(x+y))) := le_best (by omega)
  have pos : 0 < slack k := by unfold slack;split_ifs <;> decide
  omega
private theorem size (c : Coloring m)
    {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    {A B C : Finset (Vertex m)} {s t u : Vertex m → Bool}
    (sa : Low.Bip (c.colourGraph i) A s)
    (tb : Low.Bip (c.colourGraph j) B t)
    (uc : Low.Bip (c.colourGraph g) C u) :
    #A + #B + #C ≤ 2*m+8 := by
  let U := A ∩ B
  let v := fun x => (s x,t x,u x)
  have dist : Set.InjOn v ↑(U ∩ C : Finset (Vertex m)) := by
    intro x hx y hy e
    have a : s x=s y ∧ t x=t y ∧ u x=u y := by simpa [v] using e
    obtain ⟨xv,xc⟩ := mem_inter.mp hx
    obtain ⟨yv,yc⟩ := mem_inter.mp hy
    obtain ⟨xa,xb⟩ := mem_inter.mp xv
    obtain ⟨ya,yb⟩ := mem_inter.mp yv
    by_contra ne
    rcases Erdos556.OddSmallRound.allThree i j g ij ig jg (c.color x y) with h|h|h
    · exact sa x xa y ya ⟨ne,h⟩ a.1
    · exact tb x xb y yb ⟨ne,h⟩ a.2.1
    exact uc x xc y yc ⟨ne,h⟩ a.2.2
  have sm : #(U ∩ C) ≤ 8 := by
    rw [← card_image_of_injOn dist]
    exact (card_le_univ _).trans (by decide)
  have a : #(A ∪ B) ≤ m := (card_le_univ _).trans (by simp)
  have b : #(U ∪ C) ≤ m := (card_le_univ _).trans (by simp)
  have p : #(A ∪ B) + #U = #A + #B := card_union_add_card_inter A B
  have q := card_union_add_card_inter U C
  omega
theorem ofGain (hk : 12 ≤ k) (up : k ≤ 15) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (gain : ∀ g : Color, ∀ H : Finset (Vertex m), strict (c.colourGraph g) k H →
      ∃ B : Finset (Vertex m), strict (c.colourGraph g) k B ∧
        ¬OddBlock.OddIn (c.colourGraph g) B ∧
        edges (c.colourGraph g) H + k * #B ≤ edges (c.colourGraph g) B + k * #H +
          budget k #B) : False := by
  have cores (g : Color) : ∃ B : Finset (Vertex m), ∃ s : Vertex m → Bool,
      Low.Bip (c.colourGraph g) B s ∧ #B ≤ 6*k ∧ (B = ∅ ∨ 4*k < #B) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        k * #(univ \ B) + budget k #B := by
    let G := c.colourGraph g
    obtain ⟨H,_,hs,opt⟩ := optimize G univ k
    obtain ⟨B,st,free,lo⟩ := gain g H hs
    obtain ⟨s,col⟩ := OddBip.bipOfNoOdd _ free
    have a := Low.bipartitePaths (by omega : 10 ≤ k) up eq avoid st col
    refine ⟨B,s,col,a.1,?_,?_⟩
    · by_cases z : B = ∅
      · exact Or.inl z
      right
      have p := st ∅ (empty_ssubset.mpr (nonempty_iff_ne_empty.mpr z))
      rw [card_empty,Nat.mul_zero] at p
      have t := OddBlock.mantel G free
      by_contra! small
      have u := Nat.mul_le_mul_right (#B) small
      rw [Nat.mul_assoc] at u
      unfold G at t
      omega
    · have t := congrArg (fun u => k*u) (card_sdiff_add_card_eq_card (subset_univ B))
      rw [Nat.mul_add] at t
      unfold G at opt
      omega
  choose B s side upper order pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := Erdos556.OddSmallRound.arrange fun a => #(B a)
  have edgesAll := Erdos556.OddSmallRound.edgeTotal c ij ig jg eq
  have sum := size c ij ig jg (side i) (side j) (side g)
  have left (a : Color) :
      4*edges (c.colourGraph a) univ ≤ score k (#(B a)-4*k) + 4*k*m := by
    have h := Erdos556.OddSmallRound.individual c (side a)
    have p := Erdos556.OddSmallRound.sumCross (B a) (s a)
    have q := Erdos556.OddSmallRound.balance (order a)
    have f := pay a
    have e : fee k (#(B a)-4*k) = budget k #(B a) := by
      unfold fee
      congr 1
      rcases order a with z|big
      · simp [z]
      split <;> omega
    unfold score
    rw [e]
    omega
  have le (a : Color) : #(B a)-4*k ≤ 2*k := by have := upper a;omega
  have total : #(B i)-4*k + (#(B j)-4*k) + (#(B g)-4*k) ≤ 4*k+10 := by
    have := le i;have := le j;have := le g
    omega
  have ar := arithmetic hk up (le i) (Nat.sub_le_sub_right h₁ (4*k))
    (Nat.sub_le_sub_right h₂ (4*k)) total
  rw [← eq] at ar
  have p := left i
  have q := left j
  have r := left g
  omega
end Erdos556.OddTeenRound
end

-- OddSmallRange
section
namespace Erdos556.OddSmall.Low
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {P Q : List V} {s : V → Bool}
variable {k : ℕ}
namespace Initial
theorem windowRange (p : Initial G S x y P) (b : Bip G S s) (long : 17 ≤ P.length)
    {z : V} (hz : z ∈ S \ P.toFinset) :
    d G (P.take (P.length-5)).toFinset z ≤ 2 := by
  let T := P.take (P.length-5)
  let C := N G T.toFinset z
  have pos (v : V) (hv : v ∈ C) : ∃ i : Fin P.length, i.val < P.length-5 ∧ P.get i = v := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (mem_filter.mp hv).1)
    unfold T at hi e
    rw [List.length_take] at hi
    rw [List.getElem_take] at e
    exact ⟨⟨i,by omega⟩,by simp;omega,e⟩
  have space {i j : Fin P.length} (a : P.get i ∈ C) (d : P.get j ∈ C) (lt : i.val < j.val) :
      j.val = i.val+2 ∨ P.length ≤ j.val-i.val+7 := by
    obtain ⟨zs,out⟩ := mem_sdiff.mp hz
    have nz : z ∉ P := fun h => out (List.mem_toFinset.mpr h)
    have za : G.Adj z (P.get i) := (mem_filter.mp a).2
    have zd : G.Adj z (P.get j) := (mem_filter.mp d).2
    have cap := p.cut lt (R:=[z]) (by simp) (by simp [zs]) (by simp [nz]) (by simp)
      (by simpa using za.symm) (by simpa using zd) (by simp)
    have adj : j.val ≠ i.val+1 := by
      intro eq
      obtain ⟨_,sub,ch,_,_⟩ := p.path
      have ed : G.Adj (P.get i) (P.get j) := by
        simpa only [List.get_eq_getElem,←eq] using ch.getElem i.val (by omega)
      have mi := sub _ (P.get_mem i)
      have mj := sub _ (P.get_mem j)
      have u := b _ zs _ mi za
      have v := b _ zs _ mj zd
      have w := b _ mi _ mj ed
      revert u v w
      cases s z <;> cases s (P.get i) <;> cases s (P.get j) <;> simp
    simp only [List.length_cons,List.length_nil] at cap
    omega
  change #C ≤ 2
  by_cases h : C.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  let J := univ.filter fun i : Fin P.length => P.get i ∈ C ∧ i.val < P.length-5
  have hj : J.Nonempty := by
    obtain ⟨u,m⟩ := h
    obtain ⟨i,hi,rfl⟩ := pos _ m
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,m,hi⟩⟩
  obtain ⟨i,mi,min⟩ := exists_min_image J Fin.val hj
  have ci := (mem_filter.mp mi).2.1
  have rest : #(C.erase (P.get i)) ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨vj,vp⟩ := mem_erase.mp hv
    obtain ⟨wj,wp⟩ := mem_erase.mp hw
    obtain ⟨j,jb,rfl⟩ := pos _ vp
    obtain ⟨k,kb,rfl⟩ := pos _ wp
    have ij : i.val < j.val := lt_of_le_of_ne (min j (mem_filter.mpr ⟨mem_univ _,vp,jb⟩))
      (fun e => vj (congrArg P.get (Fin.ext e.symm)))
    have ik : i.val < k.val := lt_of_le_of_ne (min k (mem_filter.mpr ⟨mem_univ _,wp,kb⟩))
      (fun e => wj (congrArg P.get (Fin.ext e.symm)))
    have a := space ci vp ij
    have d := space ci wp ik
    rcases Nat.lt_trichotomy j.val k.val with lt|e|gt
    · have := space vp wp lt; omega
    · exact congrArg P.get (Fin.ext e)
    · have := space wp vp gt; omega
  have := card_erase_add_one ci
  omega
private theorem costRange {C W : Finset V} (st : strict G k S)
    (sub : C ⊆ S) (ws : W ⊆ C) (nz : 0 < #W) :
    k * #W + edges G (C \ W) < edges G C + ∑ z ∈ S \ C, d G W z := by
  have inside := ws.trans sub
  have low := st (S \ W) (Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset,fun e => by have := card_sdiff_add_card_eq_card inside; rw [e] at this;omega⟩)
  have sub' : C \ W ⊆ S \ W := sdiff_subset_sdiff sub (Subset.refl _)
  have eq : (S \ W) \ (C \ W) = S \ C := by
    ext z
    simp only [mem_sdiff]
    have := fun h : z ∈ W => ws h
    tauto
  let U := S \ C
  have shift (A : Finset V) : (∑ x ∈ A, d G U x) = ∑ x ∈ U, d G A x := by
    simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G A U (fun _ => 1)
  have split : (∑ x ∈ U, d G C x) = (∑ x ∈ U, d G W x) + ∑ x ∈ U, d G (C \ W) x := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun x _ => split_d G ws x)
  rw [split_edges G sub',eq,split_edges G sub,shift,shift,split,
    ←card_sdiff_add_card_eq_card inside,Nat.mul_add] at low
  change k*#W + edges G (C \ W) < edges G C + ∑ x ∈ U, d G W x
  omega
theorem shortRange (p : Initial G S x y P) (b : Bip G S s) (st : strict G k S)
    (cap : #S ≤ 6*k) : P.length ≤ 16 := by
  by_contra! bad
  have big : 17 ≤ P.length := by omega
  let C := P.toFinset
  let W := (P.take (P.length-5)).toFinset
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have wc : W ⊆ C := fun z hz =>
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hz))
  have ws : #W = P.length-5 := by
    unfold W
    rw [List.toFinset_card_of_nodup (p.path.1.sublist (List.take_sublist _ _)),List.length_take]
    omega
  have ext : (∑ z ∈ S \ C, d G W z) ≤ 2*(#S-P.length) := by
    have h := sum_le_sum (s:=S \ C) fun z hz => p.windowRange b big hz
    have eq : #C = P.length := List.toFinset_card_of_nodup p.path.1
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset cs,eq,Nat.mul_comm] at h
    exact h
  have a := costRange st cs wc (by omega)
  have e : edges G C ≤ P.length+20 := p.internal b
  have le : P.length ≤ #S := (List.toFinset_card_of_nodup p.path.1).symm.le.trans (card_le_card cs)
  let D := P.drop (P.length-5)
  have nd : ((P.take (P.length-5)) ++ D).Nodup := by
    simpa [D] using p.path.1
  have dc : D.toFinset ⊆ C \ W := by
    intro x hx
    have m := List.mem_toFinset.mp hx
    exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_of_mem_drop m),
      fun h => (List.nodup_append.mp nd).2.2 x (List.mem_toFinset.mp h) x m rfl⟩
  have cnt : #D.toFinset = 5 := by
    rw [List.toFinset_card_of_nodup (List.nodup_append.mp nd).2.1]
    unfold D
    rw [List.length_drop]
    omega
  have ch : D.IsChain G.Adj := p.path.2.2.1.drop _
  have j : 1 < D.length := by unfold D;rw [List.length_drop];omega
  have low : ∀ z ∈ D.toFinset, 1 ≤ d G (C \ W) z := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hz)
    apply card_pos.mpr
    cases i with
    | zero => exact ⟨D[1],mem_filter.mpr ⟨dc (List.mem_toFinset.mpr (List.getElem_mem _)),ch.getElem 0 j⟩⟩
    | succ i => exact ⟨D[i],mem_filter.mpr ⟨dc (List.mem_toFinset.mpr (List.getElem_mem _)),(ch.getElem i hi).symm⟩⟩
  have tail := (sum_le_sum low).trans (sum_le_sum_of_subset dc)
  rw [sum_const,smul_eq_mul,Nat.mul_one,cnt,hand] at tail
  have t := Nat.mul_le_mul_left k (show 12 ≤ #W by omega)
  omega
end Initial
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem rangeParity (b : Bip G S s) (sub : ∀ z ∈ P, z ∈ S) (ch : P.IsChain G.Adj)
    {v : V} (hd : P.head? = some v) (i : Fin P.length) :
    s (P.get i) = s v ↔ i.val%2 = 0 := by
  obtain ⟨i,hi⟩ := i
  rw [List.get_eq_getElem]
  change s P[i] = s v ↔ i%2 = 0
  induction i with
  | zero =>
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd]
    simp
  | succ i ih =>
    have e := b _ (sub _ (List.getElem_mem _)) _ (sub _ (List.getElem_mem _)) (ch.getElem i hi)
    specialize ih (by omega)
    revert e ih
    cases s P[i] <;> cases s P[i+1] <;> cases s v <;> simp <;> omega
section Core
variable {m : ℕ} {c : Coloring m} {g : Color} {S : Finset (Vertex m)}
  {s : Vertex m → Bool}
structure Supply (c : Coloring m) (g : Color) (S : Finset (Vertex m))
    (s : Vertex m → Bool) (k l : ℕ) : Prop where
  bip : Bip (c.colourGraph g) S s
  paths : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ q, l ≤ q → q ≤ 2*k →
      (s x = s y ↔ q%2=1) → route c g S x y q
theorem range15 (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    Supply c g S s k 15 := by
  obtain ⟨size,h⟩ := bipartitePaths hk up ord avoid st b
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact b x a y d ⟨ne,e⟩ (u.trans v.symm)
  have lim (w : Bool) : #(S.filter fun x => s x = w) ≤ 4*k :=
    (blank w).bound (by omega) avoid
  refine ⟨b,?_⟩
  intro x hx y hy ne n lo hi isOdd
  obtain ⟨T,t,z⟩ := h _ hx _ hy ne
  obtain ⟨P,p⟩ := initial (G:=c.colourGraph g) (S:=S) (x:=x) (y:=y)
    ⟨T,t,by split at z <;> omega⟩
  have key (Q : List (Vertex m)) (q : PathOn (c.colourGraph g) S x y Q)
      (l : 10 ≤ Q.length) (u : Q.length ≤ n+1) : route c g S x y n := by
    induction r : n-Q.length using Nat.strong_induction_on generalizing Q with
    | h i ih =>
      by_cases short : Q.length ≤ n-2
      · obtain ⟨R,r,e⟩ := extend10 hk up b st lim q l (by omega)
        exact ih (n-R.length) (by omega) R r (by omega) (by omega) rfl
      refine ⟨Q,q,?_⟩
      obtain ⟨_,sub,ch,f,last⟩ := q
      have pr := rangeParity b sub ch f ⟨Q.length-1,by omega⟩
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at last
      simp only [List.get_eq_getElem,last] at pr
      have iff := pr.symm.trans (eq_comm.trans isOdd)
      clear pr isOdd
      rcases iff with ⟨mp,mpr⟩
      by_cases e : n%2=1
      · have := mpr e;omega
      have := mt mp e
      omega
  exact key P p.path p.long (by have := p.shortRange b st size;omega)
theorem range17 (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    Supply c g S s k 17 := by
  have p := range15 hk up ord avoid st b
  exact ⟨b,fun x hx y hy ne q lo => p.paths x hx y hy ne q (by omega)⟩
end Core
end Erdos556.OddSmall.Low
namespace Erdos556.OddSmall.Low
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour
def raise {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) :=
  T ∪ ((univ \ T).filter fun x => 2 ≤ d G T x)
variable {m k l q : ℕ} {c : Coloring m} {g : Color} {S T : Finset (Vertex m)}
  {x y z : Vertex m} {s : Vertex m → Bool}
private theorem backwards (p : route c g S x y q) : route c g S y x q := by
  obtain ⟨P,⟨nd,sub,ch,f,last⟩,e⟩ := p
  exact ⟨P.reverse,⟨by simpa,by simpa,by simpa [List.isChain_reverse,adj_comm] using ch,
    by simpa,by simpa⟩,by simpa⟩
private theorem prepend (p : route c g S x y q) (az : z ∉ S)
    (a : (c.colourGraph g).Adj z x) : route c g (insert z S) z y (q+1) := by
  obtain ⟨P,⟨nd,sub,ch,f,last⟩,e⟩ := p
  refine ⟨z :: P,⟨List.nodup_cons.mpr ⟨fun h => az (sub _ h),nd⟩,?_,
    ch.cons (by simpa [f] using a),rfl,by simp [List.getLast?_cons,last]⟩,by simp [e]⟩
  intro a ha
  exact mem_insert.mpr ((List.mem_cons.mp ha).imp_right (sub a))
private theorem bigger (p : route c g S x y q) (sub : S ⊆ T) : route c g T x y q := by
  obtain ⟨P,⟨nd,inside,ch,f,last⟩,e⟩ := p
  exact ⟨P,⟨nd,fun a h => sub (inside a h),ch,f,last⟩,e⟩
theorem Supply.grow (p : Supply c g S s k l) (room : l+1 ≤ 2*k)
    (avoid : ¬ HasMonoCycle c (2*k+1)) :
    ∃ t, Supply c g (raise (c.colourGraph g) S) t k (l+2) := by
  let G := c.colourGraph g
  let R := raise G S
  have sub : S ⊆ R := subset_union_left
  have contacts (x) (hx : x ∈ R) (nx : x ∉ S) (y : Vertex m) :
      ∃ a ∈ S, G.Adj x a ∧ a ≠ y := by
    have h : 2 ≤ #(N G S x) := (mem_filter.mp ((mem_union.mp hx).resolve_left nx)).2
    have lt : #({y} : Finset (Vertex m)) < #(N G S x) := by simp;omega
    obtain ⟨a,ma,na⟩ := exists_mem_notMem_of_card_lt_card lt
    exact ⟨a,(mem_filter.mp ma).1,(mem_filter.mp ma).2,by simpa using na⟩
  have colour (x : Vertex m) :
      ∃ b : Bool, (x ∈ S → b = s x) ∧ (x ∈ R → ∀ a ∈ S, G.Adj x a → b ≠ s a) := by
    by_cases hx : x ∈ S
    · exact ⟨s x,fun _ => rfl,fun _ => p.bip _ hx⟩
    by_cases rx : x ∈ R
    case neg => exact ⟨false,by tauto,by tauto⟩
    obtain ⟨a,ha,ea,_⟩ := contacts x rx hx x
    refine ⟨!s a,by tauto,?_⟩
    intro _ b hb eb eq
    have diff : s a ≠ s b := by rw [←eq];simp
    have ne : a ≠ b := fun h => diff (congrArg s h)
    have r := p.paths _ ha _ hb ne (2*k) (by omega) le_rfl (by simp [diff])
    exact avoid (r.one hx ea.2 eb.2)
  choose t ht using colour
  have old (x) (hx : x ∈ S) := (ht x).1 hx
  have new (x) (hx : x ∈ R) := (ht x).2 hx
  have lift (x) (hx : x ∈ R) (nx : x ∉ S) (y) (hy : y ∈ S)
      (q : ℕ) (lo : l+2 ≤ q) (hi : q ≤ 2*k) (odd : t x = t y ↔ q%2=1) :
      route c g R x y q := by
    obtain ⟨a,ha,e,ne⟩ := contacts _ hx nx y
    have parity : s a = s y ↔ (q-1)%2=1 := by
      rw [old y hy] at odd
      have h := new x hx a ha e
      revert h odd
      cases t x <;> cases s a <;> cases s y <;> simp <;> omega
    have r := p.paths _ ha _ hy ne (q-1) (by omega) (by omega) parity
    have v := bigger (prepend r nx e) (insert_subset hx sub)
    rwa [show q-1+1=q by omega] at v
  refine ⟨t,?_,?_⟩
  · intro x hx y hy e eq
    by_cases ax : x ∈ S
    · rw [old x ax] at eq
      exact new _ hy _ ax e.symm eq.symm
    by_cases ay : y ∈ S
    · rw [old y ay] at eq
      exact new _ hx _ ay e eq
    obtain ⟨a,ha,ea,_⟩ := contacts _ hx ax x
    obtain ⟨b,hb,eb,ne⟩ := contacts _ hy ay a
    have same : s a = s b := by
      have l := new _ hx _ ha ea
      have r := new _ hy _ hb eb
      rw [eq] at l
      revert l r
      cases t y <;> cases s a <;> cases s b <;> simp
    have v := p.paths _ ha _ hb ne.symm (2*k-1) (by omega) (by omega) (iff_of_true same (by omega))
    exact avoid (v.two (by omega) ax ay e.ne ea.2 eb.2 e.2)
  intro x hx y hy ne q lo hi odd
  by_cases ax : x ∈ S
  · by_cases ay : y ∈ S
    · rw [old x ax,old y ay] at odd
      exact bigger (p.paths _ ax _ ay ne _ (by omega) hi odd) sub
    exact backwards (lift _ hy ay _ ax q lo hi (eq_comm.trans odd))
  by_cases ay : y ∈ S
  · exact lift _ hx ax _ ay q lo hi odd
  obtain ⟨a,ha,ea,_⟩ := contacts _ hx ax x
  obtain ⟨b,hb,eb,bne⟩ := contacts _ hy ay a
  have parity : s a = s b ↔ (q-2)%2=1 := by
    have l := new _ hx _ ha ea
    have r := new _ hy _ hb eb
    revert l r odd
    cases t x <;> cases t y <;> cases s a <;> cases s b <;> simp <;> omega
  have r := p.paths _ ha _ hb bne.symm (q-2) (by omega) (by omega) parity
  have np : y ∉ insert x S := by simp [Ne.symm ne,ay]
  have z := prepend (backwards (prepend r ax ea)) np eb
  have v := bigger (backwards z) (insert_subset hy (insert_subset hx sub))
  rwa [show q-2+1+1=q by omega] at v
theorem Supply.cap (p : Supply c g S s k l) (hk : 4 ≤ k) (room : l+1 ≤ 2*k)
    (ord : m = 8*k+1) (avoid : ¬ HasMonoCycle c (2*k+1)) : #S ≤ 6*k := by
  let L := S.filter fun x => s x = false
  let R := S.filter fun x => s x = true
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact p.bip x a y d ⟨ne,e⟩ (u.trans v.symm)
  have dis : Disjoint L R := disjoint_left.mpr (by
    intro x hx hy
    have eq := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    contradiction)
  have uni : L ∪ R = S := by
    ext x
    simp only [L,R,mem_union,mem_filter]
    cases s x <;> simp
  have floor := pathFloor hk ord avoid (blank false) (blank true) dis
    (by
      intro x hx y hy
      rw [uni]
      have ne : x ≠ y := fun h => disjoint_left.mp dis hx (h.symm ▸ hy)
      exact p.paths _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne _ (by omega) le_rfl
        (by simp [(mem_filter.mp hx).2,(mem_filter.mp hy).2]))
    (by
      intro x hx y hy ne
      rw [uni]
      exact p.paths _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne _ (by omega) (by omega)
        (iff_of_true ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (by omega)))
    (by
      intro x hx y hy ne
      rw [uni]
      exact p.paths _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 ne _ (by omega) (by omega)
        (iff_of_true ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) (by omega)))
  rw [uni,card_sdiff_of_subset (subset_univ _)] at floor
  simp only [card_univ,Fintype.card_fin,Vertex] at floor
  omega
theorem two (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    let G := c.colourGraph g
    let A := raise G S
    (∃ u, Bip G A u) ∧ #(raise G A) ≤ 6*k := by
  have r := range15 hk up ord avoid st b
  obtain ⟨u,t⟩ := r.grow (by omega) avoid
  obtain ⟨_,h⟩ := t.grow (by omega) avoid
  exact ⟨⟨u,t.bip⟩,h.cap (by omega) (by omega) ord avoid⟩
theorem three (hk : 11 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    let G := c.colourGraph g
    let A := raise G S
    let B := raise G A
    (∃ u, Bip G A u) ∧ (∃ v, Bip G B v) ∧ #(raise G B) ≤ 6*k := by
  have r := range15 (by omega) up ord avoid st b
  obtain ⟨u,t⟩ := r.grow (by omega) avoid
  obtain ⟨v,z⟩ := t.grow (by omega) avoid
  obtain ⟨_,h⟩ := z.grow (by omega) avoid
  exact ⟨⟨u,t.bip⟩,⟨v,z.bip⟩,h.cap (by omega) (by omega) ord avoid⟩
end Erdos556.OddSmall.Low
end

-- OddTeenGrowth
section
namespace Erdos556.OddTeenGrowth
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddLower OddBlock
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {A B C H : Finset V} {k m : ℕ}
private theorem step (ba : B ⊆ A) (ac : A ⊆ C) (ch : C ⊆ H)
    (first : ∀ x ∈ H \ A, d G B x ≤ 1) (second : ∀ x ∈ H \ C, d G A x ≤ 1) :
    edges G H ≤ edges G A + edges G (H \ A) + #(H \ A) + #(A \ B)*#(C \ A) := by
  have ah := ac.trans ch
  have sub : C \ A ⊆ H \ A := sdiff_subset_sdiff ch Subset.rfl
  have eq : H \ (H \ A) = A := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => of_not_not fun no => h.2 ⟨h.1,no⟩,fun hx => ⟨ah hx,fun h => h.2 hx⟩⟩
  have b := split_edges G (show H \ A ⊆ H from sdiff_subset)
  rw [eq] at b
  have cap : (∑ x ∈ H \ A, d G A x) ≤
      ∑ x ∈ H \ A, (1+(if x ∈ C \ A then #(A \ B) else 0)) := by
    refine sum_le_sum fun x hx => ?_
    split
    · rw [split_d G ba]
      exact Nat.add_le_add (first x hx) (card_le_card (filter_subset ..))
    · next no =>
      obtain ⟨hm,out⟩ := mem_sdiff.mp hx
      exact second x (mem_sdiff.mpr ⟨hm,fun h => no (mem_sdiff.mpr ⟨h,out⟩)⟩)
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,Nat.mul_comm #(C \ A)] at cap
  omega
private theorem layer (ba : B ⊆ A) (ac : A ⊆ C)
    (first : ∀ x ∈ C \ A, d G B x ≤ 1) :
    edges G C ≤ edges G A + pairs #(C \ A) + #(C \ A)*(1+#(A \ B)) := by
  have eq : C \ (C \ A) = A := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => of_not_not fun no => h.2 ⟨h.1,no⟩,fun hx => ⟨ac hx,fun h => h.2 hx⟩⟩
  have b := split_edges G (show C \ A ⊆ C from sdiff_subset)
  rw [eq] at b
  have cap : (∑ x ∈ C \ A, d G A x) ≤ ∑ _ ∈ C \ A, (1+#(A \ B)) := by
    refine sum_le_sum fun x hx => ?_
    rw [split_d G ba]
    exact Nat.add_le_add (first x hx) (card_le_card (filter_subset ..))
  rw [sum_const,smul_eq_mul] at cap
  have := bound_edges G (C \ A)
  omega
private theorem price {u M : ℕ} (hu : u ≤ M) (hm : 2*k ≤ M) (hk : 10 ≤ k) :
    min (pairs u + peelCost (2*k)) (pairs (2*k) + peelCost u) + (k-1)*M ≤
      pairs (2*k) + peelCost M + (k-1)*u := by
  have mono {n : ℕ} (lo : 2*k ≤ n) (hi : n ≤ M) :
      peelCost n + (k-1)*M ≤ peelCost M + (k-1)*n := by
    clear hu hm
    induction M, hi using Nat.le_induction with
    | base => omega
    | succ m le ih =>
      rw [peelCost,Nat.mul_add,Nat.mul_one]
      omega
  by_cases big : 2*k ≤ u
  · have := mono big hu
    omega
  have a := mono le_rfl hm
  have t : pairs u + (k-1)*(2*k) ≤ pairs (2*k) + (k-1)*u := by
    have p := Nat.mul_le_mul_left u (show u-1 ≤ 2*k-1 by omega)
    have e : u*(2*k-1) + u = 2*((k-1)*u)+2*u := by
      rw [show 2*k-1 = 2*(k-1)+1 by omega];grind
    have q : 2*k*(2*k-1) = 2*((k-1)*(2*k)) + 2*k := by
      rw [show 2*k-1 = 2*(k-1)+1 by omega];grind
    unfold pairs
    omega
  omega
variable {c : Coloring m} {g : Color}
private theorem peel (hk : 10 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    {U : Finset (Vertex m)} {M : ℕ} (hu : #U ≤ M) (hm : 2*k ≤ M) :
    edges (c.colourGraph g) U + peelCost (2*k) + (k-1)*M ≤
      pairs (2*k) + peelCost M + (k-1)*#U := by
  let G := c.colourGraph g
  obtain ⟨D,_,dense,pay⟩ := adaptive G U
  have cap : #D ≤ 2*k := by
    by_contra! big
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #D by omega)
    have pos : 0 < #(N G D x) := by
      have a := dense x hx
      change 0 < d G D x
      omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨ym,adj⟩ := mem_filter.mp hy
    obtain ⟨f,fi,_,fst,lst,con⟩ := OddPaths.williamson G dense hx ym adj.ne
      (show 3 ≤ 2*k+1 by omega) big
    apply avoid
    refine ⟨f,g,fun _ _ h => fi h,fun i => ?_⟩
    by_cases hi : i.val + 1 < 2*k+1
    · exact (con i (next i) (Nat.mod_eq_of_lt hi).symm).2
    · have e : i = ⟨2*k+1-1,by omega⟩ := Fin.ext (by simp;omega)
      have a : next i = ⟨0,by omega⟩ := by
        apply Fin.ext
        simp [next,show i.val+1=2*k+1 by omega]
      rw [a,e,lst,fst]
      exact adj.symm.2
  have h := price_mono cap (by omega)
  have a := price hu hm hk
  have b := bound_edges G U
  unfold G at pay b
  omega
def lowBudget (k s : ℕ) :=
  if 5*k ≤ s then min 70 (k+2+(k-2)*(6*k-s)) else 4*k + k*(k-1)
private def amount (k s : ℕ) :=
  if k ≤ 11 then lowBudget k s else OddTeenRound.budget k s
private def highTest (k : ℕ) :=
  (List.range (k+1)).all fun t => (List.range (t+1)).all fun a =>
    let M := 2*k+1+t-a
    decide (pairs (2*k) + peelCost M + a*(t-a) ≤
      peelCost (2*k) + (k-1)*M + amount k (6*k-t))
private def lowTest (k : ℕ) :=
  (List.range (2*k+1)).all fun b =>
    decide (4*k-b + b*(2*k-b) + b + pairs b ≤ k*b +
      (if k ≤ 11 then 4*k + k*(k-1) else 120+35*(k-12)))
set_option maxHeartbeats 1500000 in
private theorem verified :
    ∀ k ∈ [10,11,12,13,14,15], (highTest k && lowTest k) = true := by
  rw [← List.all_eq_true]
  decide +kernel
private theorem checked (hk : 10 ≤ k) (up : k ≤ 15) :
    highTest k = true ∧ lowTest k = true :=
  Bool.and_eq_true _ _ |>.mp (verified k (by simp;omega))
private theorem high (hk : 10 ≤ k) (up : k ≤ 15) (ord : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    {U : Finset (Vertex m)} {s a b : ℕ} (big : 5*k ≤ s)
    (size : #U + s + a ≤ m) (cap : s+a+b ≤ 6*k) :
    edges (c.colourGraph g) U + #U + a*b ≤ k*#U + amount k s := by
  let t := 6*k-s
  let M := 2*k+1+t-a
  have t0 : t ≤ k := by unfold t;omega
  have t1 : a ≤ t := by unfold t;omega
  have p := peel (g:=g) hk avoid (U:=U) (M:=M) (by unfold M t;omega) (by unfold M;omega)
  have h := (checked hk up).1
  unfold highTest at h
  have q := List.all_eq_true.mp h t (List.mem_range.mpr (by omega))
  have r := of_decide_eq_true (List.all_eq_true.mp q a (List.mem_range.mpr (by omega)))
  change pairs (2*k) + peelCost M + a*(t-a) ≤
    peelCost (2*k) + (k-1)*M + amount k (6*k-t) at r
  rw [show 6*k-t=s by unfold t;omega] at r
  have b1 := Nat.mul_le_mul_left a (show b ≤ t-a by unfold t;omega)
  have w : (k-1)*#U + #U = k*#U := by
    rw [←Nat.succ_mul,show (k-1).succ = k by omega]
  omega
private theorem small (hk : 12 ≤ k) (up : k ≤ 15) {a b c s u : ℕ}
    (lo : 4*k < s) (hi : s < 5*k) (size : u+a+b ≤ 4*k) (cap : a+b+c ≤ 2*k) :
    u + b*c + b*(1+a) + pairs b ≤ k*b + OddTeenRound.budget k s := by
  have h := (checked (by omega : 10 ≤ k) up).2
  unfold lowTest at h
  have v := of_decide_eq_true (List.all_eq_true.mp h b (List.mem_range.mpr (by omega)))
  rw [if_neg (show ¬k≤11 by omega)] at v
  have m := Nat.mul_le_mul_left b (show c+a ≤ 2*k-b by omega)
  rw [Nat.mul_add] at m
  rw [Nat.mul_add,mul_one,OddTeenRound.budget,if_neg (by omega),if_neg (by omega)]
  omega
private theorem lowTwo (hk : 10 ≤ k) (up : k ≤ 11) {a b s u : ℕ}
    (hi : s < 5*k) (size : u+a ≤ 4*k) (cap : a+b ≤ 2*k) :
    u + a*b ≤ lowBudget k s := by
  have m := Nat.mul_le_mul_left a (show b ≤ 2*k-a by omega)
  rw [lowBudget,if_neg (by omega)]
  have cert : ∀ i : Fin 2, ∀ j : Fin 23,
      4*(10+i.val)-j.val+j.val*(2*(10+i.val)-j.val) ≤
        4*(10+i.val)+(10+i.val)*(10+i.val-1) := by decide +kernel
  have w := cert ⟨k-10,by omega⟩ ⟨a,by omega⟩
  simp only [show 10+(k-10) = k by omega] at w
  omega
section Local
variable [Fintype V]
private theorem outside {Q R : Finset V} (sub : Q ⊆ R) :
    ∀ x ∈ H \ (H ∩ Low.raise G R), d G Q x ≤ 1 := by
  intro x hx
  obtain ⟨hX,out⟩ := mem_sdiff.mp hx
  have no : x ∉ Low.raise G R := fun h => out (mem_inter.mpr ⟨hX,h⟩)
  by_contra! high
  have lt : 2 ≤ d G R x :=
    high.trans_le (card_le_card (filter_subset_filter _ sub))
  have away : x ∉ R := fun h => no (mem_union_left _ h)
  exact no (mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,away⟩,lt⟩))
omit [Fintype V] in
private theorem large (st : strict G k B) (ne : B.Nonempty) (no : ¬OddIn G B) :
    4*k < #B := by
  have p := st ∅ (empty_ssubset.mpr ne)
  rw [card_empty,Nat.mul_zero] at p
  have t := mantel G no
  by_contra! small
  have u := Nat.mul_le_mul_right (#B) small
  rw [Nat.mul_assoc] at u
  omega
end Local
variable {B H : Finset (Vertex m)}
private theorem main (hk : 10 ≤ k) (up : k ≤ 15) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) (sub : B ⊆ H)
    (st : strict (c.colourGraph g) k B) (ne : B.Nonempty)
    (no : ¬OddIn (c.colourGraph g) B)
    (best : ∀ T ⊆ H, ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T)
    (low : ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T) :
    edges (c.colourGraph g) H + k*#B ≤
      edges (c.colourGraph g) B + k*#H + amount k #B := by
  let G := c.colourGraph g
  obtain ⟨s,bip⟩ := OddBip.bipOfNoOdd G no
  let R := Low.raise G B
  let S := Low.raise G R
  let A := H ∩ R
  let C := H ∩ S
  have ba : B ⊆ A := subset_inter sub subset_union_left
  have ah : A ⊆ H := inter_subset_left
  have ac : A ⊆ C := inter_subset_inter Subset.rfl subset_union_left
  have ch : C ⊆ H := inter_subset_left
  have first : ∀ x ∈ H \ A, d G B x ≤ 1 := outside G Subset.rfl
  have second : ∀ x ∈ H \ C, d G A x ≤ 1 := outside G inter_subset_right
  obtain ⟨⟨t,col⟩,ceiling⟩ := Low.two hk up eq avoid st bip
  have free : Low.Bip G A t :=
    fun x hx y hy => col x (mem_inter.mp hx).2 y (mem_inter.mp hy).2
  have bestA : edges G A + k*#B ≤ edges G B + k*#A := best A ah free.noOdd
  have bound : #C ≤ 6*k := (card_le_card (show C ⊆ S from inter_subset_right)).trans ceiling
  have one := card_sdiff_add_card_eq_card ba
  have two := card_sdiff_add_card_eq_card ac
  have rest := card_sdiff_add_card_eq_card ah
  have upper : #H ≤ m := (card_le_univ _).trans (by simp)
  have md := large G st ne no
  have cut := step G ba ac ch first second
  have times := congrArg (fun u => k*u) rest
  rw [Nat.mul_add] at times
  change edges G H + k*#B ≤ edges G B + k*#H + amount k #B
  by_cases big : 5*k ≤ #B
  · have v := high (g:=g) hk up eq avoid (U:=H \ A) (a:=#(A \ B)) (b:=#(C \ A))
      big (by omega) (by omega)
    change edges G (H \ A) + #(H \ A) + #(A \ B)*#(C \ A) ≤
      k*#(H \ A) + amount k #B at v
    omega
  by_cases young : k ≤ 11
  · have v := lowTwo hk young (u:=#(H \ A)) (a:=#(A \ B)) (b:=#(C \ A))
      (by omega : #B < 5*k) (by omega) (by omega)
    have w : edges G (H \ A) ≤ k*#(H \ A) := low _ (by omega)
    rw [amount,if_pos young]
    omega
  let D := H ∩ Low.raise G S
  have cd : C ⊆ D := inter_subset_inter Subset.rfl subset_union_left
  have dh : D ⊆ H := inter_subset_left
  have third : ∀ x ∈ H \ D, d G C x ≤ 1 := outside G inter_subset_right
  have cap : #D ≤ 6*k :=
    (card_le_card (show D ⊆ Low.raise G S from inter_subset_right)).trans
      (Low.three (by omega) up eq avoid st bip).2.2
  have three := card_sdiff_add_card_eq_card cd
  have hb := card_sdiff_add_card_eq_card ch
  have add := layer G ba ac (fun x hx => first x (sdiff_subset_sdiff ch Subset.rfl hx))
  have last := step G ac cd dh second third
  have w : edges G (H \ C) ≤ k*#(H \ C) := low _ (by omega)
  have v := small (by omega : 12 ≤ k) up (a:=#(A \ B)) (b:=#(C \ A)) (c:=#(D \ C))
    (u:=#(H \ C)) md (by omega) (by omega) (by omega)
  have u := congrArg (fun n => k*n) two
  have z := congrArg (fun n => k*n) hb
  rw [Nat.mul_add] at u z
  rw [amount,if_neg young]
  omega
theorem grow (hk : 12 ≤ k) (up : k ≤ 15) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) (sub : B ⊆ H)
    (st : strict (c.colourGraph g) k B) (ne : B.Nonempty)
    (no : ¬OddIn (c.colourGraph g) B)
    (best : ∀ T ⊆ H, ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T)
    (low : ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T) :
    edges (c.colourGraph g) H + k*#B ≤
      edges (c.colourGraph g) B + k*#H + OddTeenRound.budget k #B := by
  have h := main (by omega : 10 ≤ k) up eq avoid sub st ne no best low
  rwa [amount,if_neg (by omega : ¬ k ≤ 11)] at h
theorem growLow (hk : 10 ≤ k) (up : k ≤ 11) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) (sub : B ⊆ H)
    (st : strict (c.colourGraph g) k B) (ne : B.Nonempty)
    (no : ¬OddIn (c.colourGraph g) B)
    (best : ∀ T ⊆ H, ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T)
    (low : ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T) :
    edges (c.colourGraph g) H + k*#B ≤
      edges (c.colourGraph g) B + k*#H + lowBudget k #B := by
  have h := main hk (by omega : k ≤ 15) eq avoid sub st ne no best low
  rwa [amount,if_pos up] at h
end Erdos556.OddTeenGrowth
end

-- OddLowRound
section
namespace Erdos556.OddLowRound
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddTeenGrowth OddBlock
variable {m k : ℕ} {c : Coloring m}
private theorem under {x y t : ℕ} (a : x ≤ t) (b : y ≤ t) :
    t*(x+y) ≤ x*y + t*t := by
  have p := Nat.mul_le_mul_right (t-y) a
  rw [Nat.mul_sub,Nat.mul_sub] at p
  have q := Nat.mul_le_mul_left x b
  have z := Nat.mul_le_mul_left t b
  rw [Nat.mul_comm x t] at p q
  rw [Nat.mul_add]
  omega
private theorem wide {x y : ℕ} (hk : 1 ≤ k) (a : x ≤ 2*k) (b : y ≤ 2*k) :
    (k+1)*(x+y) ≤ x*y + (k+1)*(2*k) := by
  by_cases h : x ≤ k+1 ∧ y ≤ k+1
  · exact (under h.1 h.2).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by omega : k+1 ≤ 2*k)) _)
  rw [Nat.mul_add]
  rcases show k+1 ≤ x ∨ k+1 ≤ y by omega with l|l
  · have p := Nat.mul_le_mul_right y l
    have q := Nat.mul_le_mul_left (k+1) a
    omega
  have p := Nat.mul_le_mul_right x l
  rw [Nat.mul_comm y x] at p
  have q := Nat.mul_le_mul_left (k+1) b
  omega
private theorem minimum {x y : ℕ} (h : ¬(x ≤ k+1 ∧ y ≤ k+1)) :
    (k+1)*min x y ≤ x*y := by
  rcases le_total x y with p|p
  · rw [min_eq_left p,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [min_eq_right p]
  exact Nat.mul_le_mul_right _ (by omega)
theorem array {a b c d : ℕ} (hk : 1 ≤ k)
    (ca : a ≤ 2*k) (cb : b ≤ 2*k) (cc : c ≤ 2*k) (cd : d ≤ 2*k)
    (r : a+b ≤ 3*k+1) (s : c+d ≤ 3*k+1) (u : a+c ≤ 3*k+1) (v : b+d ≤ 3*k+1) :
    (k+1)*(a+b+c+d-(3*k+1)) ≤ a*d + b*c := by
  have together {x y z w : ℕ} (j : x+y+z+w = a+b+c+d)
      (p : x ≤ k+1 ∧ y ≤ k+1) (q : z ≤ 2*k) (l : w ≤ 2*k) :
      (k+1)*(a+b+c+d-(3*k+1)) ≤ x*y+z*w := by
    have h := Nat.add_le_add (under p.1 p.2) (wide hk q l)
    rw [←Nat.mul_add, show x+y+(z+w) = a+b+c+d by omega] at h
    have e : (k+1)*(3*k+1) = (k+1)*(k+1)+(k+1)*(2*k) := by
      rw [←Nat.mul_add,show k+1+2*k = 3*k+1 by omega]
    rw [Nat.mul_sub]
    omega
  by_cases t : a ≤ k+1 ∧ d ≤ k+1
  · exact together (by omega) t cb cc
  by_cases f : b ≤ k+1 ∧ c ≤ k+1
  · rw [Nat.add_comm (a*d)]
    exact together (by omega) f ca cd
  have sz : a+b+c+d-(3*k+1) ≤ min a d + min b c := by omega
  have h := Nat.add_le_add (minimum t) (minimum f)
  rw [←Nat.mul_add] at h
  exact (Nat.mul_le_mul_left _ sz).trans h
private theorem shore (hk : 4 ≤ k) (ord : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1)) {g : Color}
    {A : Finset (Vertex m)} {s : Vertex m → Bool}
    (b : Low.Bip (c.colourGraph g) A s)
    (paths : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      route c g A x y (if s x = s y then 2*k-1 else 2*k))
    (w : Bool) : #(A.filter fun x => s x = w) ≤ 3*k+1 := by
  let L := A.filter fun x => s x = w
  let R := A.filter fun x => s x ≠ w
  let U := univ \ A
  have left : Blank c g L := by
    intro x hx y hy ne e
    obtain ⟨xA,h⟩ := mem_filter.mp hx
    obtain ⟨yA,q⟩ := mem_filter.mp hy
    exact b x xA y yA ⟨ne,e⟩ (h.trans q.symm)
  have right : Blank c g R := by
    intro x hx y hy ne e
    obtain ⟨xA,h⟩ := mem_filter.mp hx
    obtain ⟨yA,q⟩ := mem_filter.mp hy
    apply b x xA y yA ⟨ne,e⟩
    cases w <;> simp_all
  have sep : Disjoint L R := disjoint_left.mpr fun _ hx hy =>
    (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have outside (x) (hx : x ∈ U) : x ∉ A := (mem_sdiff.mp hx).2
  have dis {S : Finset (Vertex m)} (sub : S ⊆ A) : Disjoint U S :=
    disjoint_left.mpr fun _ hx hy => outside _ hx (sub hy)
  have size : #L + #R + #U = m := by
    have h : #L + #R = #A := card_filter_add_card_filter_not (s:=A) (fun x => s x = w)
    have y : #U + #A = m := (card_sdiff_add_card_eq_card (subset_univ _)).trans (by simp)
    omega
  have guards : Guards c g L R U := by
    refine ⟨left,right,sep,dis (filter_subset ..),dis (filter_subset ..),size,?_,?_⟩
    · intro x hx a ha y hy xa xy
      obtain ⟨aA,e⟩ := mem_filter.mp ha
      obtain ⟨yA,n⟩ := mem_filter.mp hy
      have dif : s a ≠ s y := fun h => n (h.symm.trans e)
      have p := paths _ aA _ yA (fun h => dif (congrArg s h))
      rw [if_neg dif] at p
      exact avoid (p.one (outside _ hx) xa xy)
    intro x hx y hy ne edge a ha z hz xa yz
    by_contra dif
    obtain ⟨aA,e⟩ := mem_filter.mp ha
    obtain ⟨zA,f⟩ := mem_filter.mp hz
    have p := paths _ aA _ zA dif
    rw [if_pos (e.trans f.symm)] at p
    exact avoid (p.two (by omega) (outside _ hx) (outside _ hy) ne xa yz edge)
  exact guards.small hk ord avoid
private theorem sumBoth {A B : Finset (Vertex m)} {s t : Vertex m → Bool}
    (hk : 1 ≤ k)
    (left : ∀ a, #(A.filter fun x => s x = a) ≤ 3*k+1)
    (right : ∀ b, #(B.filter fun x => t x = b) ≤ 3*k+1)
    (cap : ∀ a b, #(Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece (A ∩ B) s a) t b) ≤ 2*k) :
    2*((k+1)*(#(A ∩ B)-(3*k+1))) ≤ Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.both (A ∩ B) s t) := by
  let U := A ∩ B
  let F := fun a b => Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece U s a) t b
  have eq : Erdos556.OddSmallRound.both U s t = fun x y => (Erdos556.OddSmallRound.box (F true true) (F false false) x y +
      Erdos556.OddSmallRound.box (F false false) (F true true) x y) + (Erdos556.OddSmallRound.box (F true false) (F false true) x y +
      Erdos556.OddSmallRound.box (F false true) (F true false) x y) := by
    funext x y
    cases a : s x <;> cases b : s y <;> cases p : t x <;> cases q : t y <;>
      simp [Erdos556.OddSmallRound.both,Erdos556.OddSmallRound.box,F,Erdos556.OddSmallRound.piece,a,b,p,q]
  have rows (a) : #(F a true) + #(F a false) ≤ 3*k+1 := by
    rw [show #(F a true)+#(F a false)=#(Erdos556.OddSmallRound.piece U s a) from Erdos556.OddSmallRound.split (Erdos556.OddSmallRound.piece U s a) t]
    exact (card_le_card (filter_subset_filter _ inter_subset_left)).trans (left a)
  have cols (b) : #(F true b) + #(F false b) ≤ 3*k+1 := by
    have e (a) : F a b = Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece U t b) s a := by
      ext x
      simp [F,Erdos556.OddSmallRound.piece,and_left_comm,and_comm]
    rw [e,e,Erdos556.OddSmallRound.split]
    exact (card_le_card (filter_subset_filter _ inter_subset_right)).trans (right b)
  have loss := array hk (cap true true) (cap true false) (cap false true) (cap false false)
    (rows true) (rows false) (cols true) (cols false)
  rw [Nat.add_assoc _ #(Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece (A ∩ B) s false) t true),
    Erdos556.OddSmallRound.split,Erdos556.OddSmallRound.split,Erdos556.OddSmallRound.split] at loss
  change 2*((k+1)*(#U-(3*k+1))) ≤ Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.both U s t)
  rw [eq,Erdos556.OddSmallRound.totalAdd,Erdos556.OddSmallRound.totalAdd,Erdos556.OddSmallRound.totalAdd,Erdos556.OddSmallRound.sumBox,Erdos556.OddSmallRound.sumBox,Erdos556.OddSmallRound.sumBox,Erdos556.OddSmallRound.sumBox,
    Nat.mul_comm #(F false false),Nat.mul_comm #(F false true)]
  change (k+1)*(#U-(3*k+1)) ≤ #(F true true)*#(F false false)+#(F true false)*#(F false true) at loss
  omega
private theorem loss (hk : 4 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    {A B : Finset (Vertex m)} {s t : Vertex m → Bool}
    (sa : Low.Bip (c.colourGraph i) A s) (tb : Low.Bip (c.colourGraph j) B t)
    (left : ∀ a, #(A.filter fun x => s x = a) ≤ 3*k+1)
    (right : ∀ b, #(B.filter fun x => t x = b) ≤ 3*k+1) :
    2*((k+1)*(#(A ∩ B)-(3*k+1))) ≤ Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.both (A ∩ B) s t) := by
  apply sumBoth (by omega) left right
  intro a b
  let L := Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece (A ∩ B) s a) t b
  have cl : Repair.Clique c g L.toList := by
    intro x hx y hy ne
    obtain ⟨o,p⟩ := mem_filter.mp (mem_toList.mp hx)
    obtain ⟨v,w⟩ := mem_filter.mp (mem_toList.mp hy)
    obtain ⟨xu,f⟩ := mem_filter.mp o
    obtain ⟨yu,h⟩ := mem_filter.mp v
    obtain ⟨xa,xb⟩ := mem_inter.mp xu
    obtain ⟨ya,yb⟩ := mem_inter.mp yu
    rcases Erdos556.OddSmallRound.allThree i j g ij ig jg (c.color x y) with e|e|e
    · exact False.elim (sa x xa y ya ⟨ne,e⟩ (f.trans h.symm))
    · exact False.elim (tb x xb y yb ⟨ne,e⟩ (p.trans w.symm))
    exact e
  change #L ≤ 2*k
  by_contra! big
  exact avoid (Repair.cliqueCycle cl (nodup_toList _) (by omega) (by rw [length_toList];omega))
def budget (k s : ℕ) : ℕ :=
  if s=0 then (if k=10 then 248 else 301) else lowBudget k s
private def score (k x : ℕ) := Erdos556.OddSmallRound.value k x +
  4*budget k (if x=0 then 0 else 4*k+x)
private def best (k : ℕ) : ℕ → ℕ
  | 0 => score k 0
  | n+1 => max (score k (n+1)) (best k n)
private theorem le_best {n z : ℕ} (le : z ≤ n) : score k z ≤ best k n := by
  induction n with
  | zero => simp [show z=0 by omega,best]
  | succ n ih =>
    rw [best]
    by_cases eq : z = n+1
    · rw [eq];exact le_max_left ..
    exact (ih (by omega)).trans (le_max_right ..)
private def check (k : ℕ) : Bool :=
  (List.range (2*k+1)).all fun x => (List.range (x+1)).all fun y =>
    decide (score k x + score k y + best k (min y (4*k+10-(x+y))) + 4 ≤
      4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))))
set_option maxRecDepth 8000 in
private theorem checked : check 10 = true ∧ check 11 = true := by decide +kernel
private theorem arithmetic {x y z : ℕ} (hk : 10 ≤ k) (up : k ≤ 11)
    (a : x ≤ 2*k) (b : y ≤ x) (d : z ≤ y) (sz : x+y+z ≤ 4*k+10) :
    score k x + score k y + score k z <
      4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))) := by
  have h : check k = true := by
    rcases show k=10 ∨ k=11 by omega with rfl|rfl
    · exact checked.1
    exact checked.2
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := of_decide_eq_true (List.all_eq_true.mp p y (List.mem_range.mpr (by omega)))
  have v : score k z ≤ best k (min y (4*k+10-(x+y))) := le_best (by omega)
  omega
theorem finish (hk : 4 ≤ k) (eq : m = 8*k+1) (avoid : ¬HasMonoCycle c (2*k+1))
    (f : ℕ → ℕ)
    (numeric : ∀ x y z : ℕ, x ≤ 2*k → y ≤ x → z ≤ y → x+y+z ≤ 4*k+10 →
      let v := fun a => a*a+4*k*a+4*f (if a=0 then 0 else 4*k+a)
      v x + v y + v z < 4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))))
    (cores : ∀ g : Color, ∃ B : Finset (Vertex m), ∃ s : Vertex m → Bool,
      Low.Bip (c.colourGraph g) B s ∧ #B ≤ 6*k ∧ (B = ∅ ∨ 4*k < #B) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        route c g B x y (if s x = s y then 2*k-1 else 2*k)) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        k * #(univ \ B) + f #B) : False := by
  choose B s side upper order paths pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := Erdos556.OddSmallRound.arrange fun a => #(B a)
  have edgesAll := Erdos556.OddSmallRound.edgeTotal c ij ig jg eq
  have sum := Erdos556.OddTeenRound.size c ij ig jg (side i) (side j) (side g)
  let v := fun a => Erdos556.OddSmallRound.value k a + 4*f (if a=0 then 0 else 4*k+a)
  have left (a : Color) :
      4*edges (c.colourGraph a) univ + #(B a)*#(B a) ≤
        4*edges (c.colourGraph a) (B a) + v (#(B a)-4*k) + 4*k*m := by
    have q := Erdos556.OddSmallRound.balance (order a)
    have h := pay a
    have e : (if #(B a)-4*k=0 then 0 else 4*k+(#(B a)-4*k)) = #(B a) := by
      rcases order a with z|big
      · simp [z]
      split <;> omega
    unfold v
    rw [e]
    omega
  let x := #(B i)-4*k
  let y := #(B j)-4*k
  let z := #(B g)-4*k
  have le (a : Color) : #(B a)-4*k ≤ 2*k := by have := upper a;omega
  have sz : x+y+z ≤ 4*k+10 := by
    have := le i;have := le j;have := le g
    unfold x y z
    omega
  have ar : v x + v y + v z < 4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))) :=
    numeric x y z (le i) (Nat.sub_le_sub_right h₁ _) (Nat.sub_le_sub_right h₂ _) sz
  rw [←eq] at ar
  have ab := Erdos556.OddSmallRound.duplicate c ij (side i) (side j)
  have cc := Erdos556.OddSmallRound.individual c (side g)
  have xa := Erdos556.OddSmallRound.sumCross (B i) (s i)
  have xb := Erdos556.OddSmallRound.sumCross (B j) (s j)
  have xc := Erdos556.OddSmallRound.sumCross (B g) (s g)
  have h := loss hk avoid ij ig jg (side i) (side j)
    (shore hk eq avoid (side i) (paths i)) (shore hk eq avoid (side j) (paths j))
  have q : x+y-(3*k+2) ≤ #(B i ∩ B j)-(3*k+1) := by
    have u := card_union_add_card_inter (B i) (B j)
    have w : #(B i ∪ B j) ≤ m := (card_le_univ _).trans (by simp)
    have := le i;have := le j
    unfold x y
    omega
  have p := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (k+1) q)).trans h
  have aa := left i
  have bb := left j
  have zz := left g
  unfold x y z at ar
  unfold x y at p
  omega
theorem ofEmpty (hk : 10 ≤ k) (up : k ≤ 11) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (low : ∀ g : Color, ∀ T : Finset (Vertex m), #T ≤ 4*k → edges (c.colourGraph g) T ≤ k*#T)
    (base : ∀ g : Color, ∀ H : Finset (Vertex m),
      (∀ B ⊆ H, ¬OddIn (c.colourGraph g) B → edges (c.colourGraph g) B ≤ k*#B) →
      edges (c.colourGraph g) H ≤ k*#H + (if k=10 then 248 else 301)) : False := by
  apply finish (by omega : 4 ≤ k) eq avoid (budget k)
    (fun _ _ _ => arithmetic hk up)
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := OddSmallRound.bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  obtain ⟨cap,paths⟩ := Low.bipartitePaths hk (by omega) eq avoid st col
  refine ⟨B,s,col,cap,order,paths,?_⟩
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have cap := base g univ (by
      intro T _ h
      have p := best T h
      rw [zero,card_empty,Nat.mul_zero] at p
      simpa using p)
    unfold G at zero
    rw [zero,zero_add,sdiff_empty,card_empty,budget,if_pos rfl]
    exact cap
  have pos := nonempty_iff_ne_empty.mpr empty
  have v := growLow hk up eq avoid (subset_univ B) st pos free (fun T _ => best T) (low g)
  have t := congrArg (fun u => k*u) (card_sdiff_add_card_eq_card (subset_univ B))
  rw [Nat.mul_add] at t
  rw [budget,if_neg (card_pos.mpr pos).ne']
  omega
end Erdos556.OddLowRound
end

-- OddEarlyRound
section
namespace Erdos556.OddEarlyRound
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddLower OddBlock
variable {m k : ℕ} {c : Coloring m} {g : Color}
private def peak (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => max (f (n+1)) (peak f n)
private theorem peak_le (f : ℕ → ℕ) {n z : ℕ} (le : z ≤ n) : f z ≤ peak f n := by
  induction n with
  | zero => simp [show z=0 by omega,peak]
  | succ n ih =>
    rw [peak]
    by_cases eq : z = n+1
    · rw [eq];exact le_max_left ..
    exact (ih (by omega)).trans (le_max_right ..)
private def price (k t a : ℕ) : ℕ :=
  let u := 2*k+1+t-a
  pairs (2*k) + peelCost u + a*(t-a) - (peelCost (2*k) + (k-1)*u)
def budget (k s : ℕ) : ℕ :=
  if s=0 then (if k=8 then 158 else 201) else peak (price k (6*k-s)) (6*k-s)
private def score (k x : ℕ) :=
  x*x + 4*k*x + 4*budget k (if x=0 then 0 else 4*k+x)
private def check (k : ℕ) : Bool :=
  (List.range (2*k+1)).all fun x => (List.range (x+1)).all fun y =>
    decide (score k x + score k y + peak (score k) (min y (4*k+10-(x+y))) <
      4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem checked : check 8 = true ∧ check 9 = true := by decide +kernel
private theorem arithmetic (hk : 8 ≤ k) (up : k ≤ 9)
    (x y z : ℕ) (a : x ≤ 2*k) (b : y ≤ x) (d : z ≤ y) (sz : x+y+z ≤ 4*k+10) :
    score k x + score k y + score k z <
      4*k*(8*k+1) + 4*((k+1)*(x+y-(3*k+2))) := by
  have h : check k = true := by
    rcases show k=8 ∨ k=9 by omega with rfl|rfl
    · exact checked.1
    exact checked.2
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := of_decide_eq_true (List.all_eq_true.mp p y (List.mem_range.mpr (by omega)))
  have v : score k z ≤ peak (score k) (min y (4*k+10-(x+y))) := peak_le _ (by omega)
  omega
theorem adaptivePrice (hk : 2 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    (U : Finset (Vertex m)) :
    edges (c.colourGraph g) U + peelCost (2*k) ≤ pairs (2*k) + peelCost #U := by
  let G := c.colourGraph g
  obtain ⟨D,_,dense,pay⟩ := adaptive G U
  have cap : #D ≤ 2*k := by
    by_contra! big
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #D by omega)
    have pos : 0 < #(N G D x) := by
      have a := dense x hx
      change 0 < d G D x
      omega
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨ym,adj⟩ := mem_filter.mp hy
    obtain ⟨f,fi,_,fst,lst,con⟩ := OddPaths.williamson G dense hx ym adj.ne
      (show 3 ≤ 2*k+1 by omega) big
    apply avoid
    refine ⟨f,g,fun _ _ h => fi h,fun i => ?_⟩
    by_cases hi : i.val + 1 < 2*k+1
    · exact (con i (next i) (Nat.mod_eq_of_lt hi).symm).2
    · have e : i = ⟨2*k+1-1,by omega⟩ := Fin.ext (by simp;omega)
      have a : next i = ⟨0,by omega⟩ := by
        apply Fin.ext
        simp [next,show i.val+1=2*k+1 by omega]
      rw [a,e,lst,fst]
      exact adj.symm.2
  have h := price_mono cap (by omega)
  unfold G at pay
  omega
private theorem growth (hk : 4 ≤ k) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    {B : Finset (Vertex m)} {s : Vertex m → Bool}
    (pos : B.Nonempty) (p : Low.Supply c g B s k (2*k-5))
    (best : ∀ T, ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T) :
    edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
      k * #(univ \ B) + budget k #B := by
  let G := c.colourGraph g
  let A := Low.raise G B
  let C := Low.raise G A
  have ba : B ⊆ A := subset_union_left
  have ac : A ⊆ C := subset_union_left
  obtain ⟨_,r⟩ := p.grow (by omega) avoid
  obtain ⟨_,v⟩ := r.grow (by omega) avoid
  have bound : #C ≤ 6*k := v.cap hk (by omega) eq avoid
  have first : ∀ x ∈ univ \ A, d G B x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show B ⊆ B from Subset.rfl)
  have second : ∀ x ∈ univ \ C, d G A x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show A ⊆ A from Subset.rfl)
  have cut := Erdos556.OddTeenGrowth.step G ba ac (subset_univ _) first second
  have bestA : edges G A + k*#B ≤ edges G B + k*#A := best A r.bip.noOdd
  have one := card_sdiff_add_card_eq_card ba
  have two := card_sdiff_add_card_eq_card ac
  have u := card_sdiff_add_card_eq_card (subset_univ A)
  have w := card_sdiff_add_card_eq_card (subset_univ B)
  let U := univ \ A
  let a := #(A \ B)
  let t := 6*k-#B
  have exactU : #U = 2*k+1+t-a := by
    have size : #(univ : Finset (Vertex m)) = m := by simp
    unfold U t a
    omega
  have pay : edges G U + peelCost (2*k) ≤ pairs (2*k) + peelCost #U :=
    adaptivePrice (g:=g) (by omega) avoid U
  have hi : a ≤ t := by unfold a t;omega
  have loss := peak_le (price k t) hi
  change pairs (2*k) + peelCost (2*k+1+t-a) + a*(t-a) -
    (peelCost (2*k) + (k-1)*(2*k+1+t-a)) ≤ peak (price k t) t at loss
  simp only [←exactU] at loss
  have cs := Nat.mul_le_mul_left a (show #(C \ A) ≤ t-a by unfold a t;omega)
  have e : (k-1)*#U + #U = k*#U := by
    rw [←Nat.succ_mul,show (k-1).succ = k by omega]
  have y := congrArg (fun n => k*n) u
  have z := congrArg (fun n => k*n) w
  rw [Nat.mul_add] at y z
  rw [budget,if_neg (card_pos.mpr pos).ne']
  unfold U t a G at *
  omega
theorem ofEmpty (hk : 8 ≤ k) (up : k ≤ 9) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (paths : ∀ g : Color, ∀ B : Finset (Vertex m), ∀ s : Vertex m → Bool,
      strict (c.colourGraph g) k B → Low.Bip (c.colourGraph g) B s →
      ∃ t, Low.Supply c g B t k (2*k-5))
    (base : ∀ g : Color,
      (∀ B : Finset (Vertex m), ¬OddIn (c.colourGraph g) B → edges (c.colourGraph g) B ≤ k*#B) →
      edges (c.colourGraph g) univ ≤ k*m + (if k=8 then 158 else 201)) : False := by
  apply OddLowRound.finish (by omega) eq avoid (budget k) (arithmetic hk up)
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := OddSmallRound.bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  obtain ⟨t,r⟩ := paths g B s st col
  have cap := r.cap (by omega) (by omega) eq avoid
  refine ⟨B,t,r.bip,cap,order,?_,?_⟩
  · intro x hx y hy ne
    apply r.paths x hx y hy ne
    · split <;> omega
    · split <;> omega
    rcases show k=8 ∨ k=9 by omega with rfl|rfl <;> split <;> simp_all
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have a := base g (by
      intro T h
      have p := best T h
      rw [zero,card_empty,Nat.mul_zero] at p
      simpa using p)
    unfold G at zero
    rw [zero,zero_add,sdiff_empty,card_empty,budget,if_pos rfl]
    simpa using a
  exact growth (by omega) eq avoid (nonempty_iff_ne_empty.mpr empty) r best
end Erdos556.OddEarlyRound
end

-- OddMidLowRound
section
namespace Erdos556.OddMidLowRound
open Finset SimpleGraph Six Levels OddGeneral OddAggregate OddSmall OddSmall.Low OddLower OddBlock
variable {m k : ℕ} {c : Coloring m} {g : Color}
  {A B C T : Finset (Vertex m)} {s t u : Vertex m → Bool}
def budget (k n : ℕ) := if n=0 then (if k=6 then 88 else 121)
    else Erdos556.OddEarlyRound.peak (Erdos556.OddEarlyRound.price k (6*k-n)) (6*k-n)
private def score (k x : ℕ) :=
  x*x + 4*k*x + 4*budget k (if x=0 then 0 else 4*k+x)
private def cost (k r n : ℕ) :=
  max ((k+1)*(n-(3*k+2))) (if 7 ≤ r then n-3 else if 5 ≤ r then n-(2*k+2) else 0)
private def penalty (k x y z : ℕ) :=
  let r := x+y+z-(4*k+2)
  max (2*(cost k r (x+y) + cost k r (x+z))) (if 4 ≤ r then 1 else 0)
private def check (k : ℕ) : Bool :=
  (List.range (2*k+1)).all fun x => (List.range (x+1)).all fun y =>
    (List.range (min y (4*k+10-(x+y))+1)).all fun z =>
      decide (score k x + score k y + score k z <
        4*k*(8*k+1) + 2*penalty k x y z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem checked : check 6 = true ∧ check 7 = true := by decide +kernel
private theorem arithmetic (hk : 6 ≤ k) (up : k ≤ 7)
    (x y z : ℕ) (a : x ≤ 2*k) (b : y ≤ x) (d : z ≤ y) (sz : x+y+z ≤ 4*k+10) :
    score k x + score k y + score k z < 4*k*(8*k+1)+2*penalty k x y z := by
  have h : check k = true := by
    rcases show k=6 ∨ k=7 by omega with rfl|rfl
    · exact checked.1
    exact checked.2
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := List.all_eq_true.mp p y (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp q z (List.mem_range.mpr (by omega)))
private theorem positive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    a+b ≤ a*b+1 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  rw [Nat.succ_mul,Nat.mul_succ]
  omega
private theorem array {a b c d v w y z r : ℕ} (hk : 1 ≤ k)
    (ha : a ≤ 2*k) (hb : b ≤ 2*k) (hc : c ≤ 2*k) (hd : d ≤ 2*k)
    (av : v ≤ a) (bw : w ≤ b) (cy : y ≤ c) (dz : z ≤ d)
    (va : v ≤ 2) (wb : w ≤ 2) (yc : y ≤ 2) (zd : z ≤ 2)
    (low : r ≤ v+w+y+z) :
    (if 7 ≤ r then a+b+c+d-2 else if 5 ≤ r then a+b+c+d-(2*k+1) else 0) ≤
      a*d + b*c := by
  split
  · have p := positive (a:=a) (b:=d) (by omega) (by omega)
    have q := positive (a:=b) (b:=c) (by omega) (by omega)
    omega
  split
  · by_cases p : a=0 ∨ d=0
    · have q := positive (a:=b) (b:=c) (by omega) (by omega)
      omega
    have l := positive (a:=a) (b:=d) (by omega) (by omega)
    by_cases q : b=0 ∨ c=0
    · omega
    have h := positive (a:=b) (b:=c) (by omega) (by omega)
    omega
  exact Nat.zero_le _
private def cell (A : Finset (Vertex m)) (s t : Vertex m → Bool) (a b : Bool) :=
  Erdos556.OddSmallRound.piece (Erdos556.OddSmallRound.piece A s a) t b
private def count (A B : Finset (Vertex m)) (s t : Vertex m → Bool) :=
  Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.both (A ∩ B) s t)
private theorem cells (U : Finset (Vertex m)) (s t : Vertex m → Bool) :
    #(cell U s t true true) + #(cell U s t true false) +
      #(cell U s t false true) + #(cell U s t false false) = #U := by
  unfold cell
  rw [Nat.add_assoc _ #(Erdos556.OddSmallRound.piece
    (Erdos556.OddSmallRound.piece U s false) t true),
    Erdos556.OddSmallRound.split,Erdos556.OddSmallRound.split,Erdos556.OddSmallRound.split]
private theorem projection (hk : 4 ≤ k) (avoid : ¬HasMonoCycle c (2*k+1))
    {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    (sa : Bip (c.colourGraph i) A s) (tb : Bip (c.colourGraph j) B t)
    (uc : Bip (c.colourGraph g) C u) (sub : T ⊆ A ∩ B) (subC : T ⊆ C)
    {r n : ℕ} (rt : r ≤ #T) (low : n ≤ #(A ∩ B)+1 ∨ n ≤ 2*k ∧ r=0)
    (left : ∀ a, #(A.filter fun x => s x = a) ≤ 3*k+1)
    (right : ∀ b, #(B.filter fun x => t x = b) ≤ 3*k+1) :
    2*cost k r n ≤ count A B s t := by
  rcases low with low|⟨w,z⟩
  case inr =>
    rw [cost,if_neg (by omega),if_neg (by omega),Nat.sub_eq_zero_of_le (by omega)]
    simp
  let U := A ∩ B
  let F := cell U s t
  let R := cell T s t
  have base := Erdos556.OddLowRound.loss hk avoid ij ig jg sa tb left right
  have h : 2*((k+1)*(n-(3*k+2))) ≤ count A B s t :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (k+1) (show n-(3*k+2) ≤ #(A ∩ B)-(3*k+1)
      by omega))).trans base
  have subR (a b) : R a b ⊆ F a b :=
    filter_subset_filter _ (filter_subset_filter _ sub)
  have forced (a b) : Repair.Clique c g (F a b).toList := by
    intro x hx y hy ne
    obtain ⟨o,p⟩ := mem_filter.mp (mem_toList.mp hx)
    obtain ⟨v,w⟩ := mem_filter.mp (mem_toList.mp hy)
    obtain ⟨xu,f⟩ := mem_filter.mp o
    obtain ⟨yu,h⟩ := mem_filter.mp v
    obtain ⟨xa,xb⟩ := mem_inter.mp xu
    obtain ⟨ya,yb⟩ := mem_inter.mp yu
    rcases Erdos556.OddSmallRound.allThree i j g ij ig jg (c.color x y) with e|e|e
    · exact False.elim (sa x xa y ya ⟨ne,e⟩ (f.trans h.symm))
    · exact False.elim (tb x xb y yb ⟨ne,e⟩ (p.trans w.symm))
    exact e
  have full (a b) : #(F a b) ≤ 2*k := by
    by_contra! big
    exact avoid (Repair.cliqueCycle (forced a b) (nodup_toList _) (by omega)
      (by rw [length_toList];omega))
  have small (a b) : #(R a b) ≤ 2 := by
    have inj : Set.InjOn u ↑(R a b) := by
      intro x hx y hy e
      have mem {v} (hv : v ∈ R a b) := subC (mem_filter.mp (mem_filter.mp hv).1).1
      by_contra ne
      exact uc _ (mem hx) _ (mem hy) ⟨ne,forced _ _ _ (mem_toList.mpr (subR _ _ hx))
        _ (mem_toList.mpr (subR _ _ hy)) ne⟩ e
    rw [←card_image_of_injOn inj]
    exact (card_le_univ _).trans (by decide)
  have q := array (by omega : 1 ≤ k)
    (full true true) (full true false) (full false true) (full false false)
    (card_le_card (subR true true)) (card_le_card (subR true false))
    (card_le_card (subR false true)) (card_le_card (subR false false))
    (small true true) (small true false) (small false true) (small false false)
    (rt.trans (cells T s t).symm.le)
  rw [show #(F true true) + #(F true false) + #(F false true) + #(F false false) = #U
    from cells U s t] at q
  have exactCount : count A B s t =
      2*(#(F true true)*#(F false false)+#(F true false)*#(F false true)) := by
    have e := show Erdos556.OddSmallRound.both U s t = fun x y =>
        (Erdos556.OddSmallRound.box (F true true) (F false false) x y +
        Erdos556.OddSmallRound.box (F false false) (F true true) x y) +
        (Erdos556.OddSmallRound.box (F true false) (F false true) x y +
        Erdos556.OddSmallRound.box (F false true) (F true false) x y) from by
      funext x y
      cases a : s x <;> cases b : s y <;> cases p : t x <;> cases q : t y <;>
        simp [Erdos556.OddSmallRound.both,Erdos556.OddSmallRound.box,F,cell,
          Erdos556.OddSmallRound.piece,a,b,p,q]
    change Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.both U s t) = _
    rw [e,Erdos556.OddSmallRound.totalAdd,Erdos556.OddSmallRound.totalAdd,
      Erdos556.OddSmallRound.totalAdd,Erdos556.OddSmallRound.sumBox,Erdos556.OddSmallRound.sumBox,
      Erdos556.OddSmallRound.sumBox,Erdos556.OddSmallRound.sumBox,
      Nat.mul_comm #(F false false),Nat.mul_comm #(F false true)]
    omega
  change n ≤ #U+1 at low
  unfold cost
  split_ifs at q ⊢ <;> omega
private theorem dual {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    (sa : Bip (c.colourGraph i) A s) (tb : Bip (c.colourGraph j) B t)
    (uc : Bip (c.colourGraph g) C u) :
    2*edges (c.colourGraph i) A + 2*edges (c.colourGraph j) B + 2*edges (c.colourGraph g) C +
    count A B s t + count A C s u ≤
    Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.cross A s) +
    Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.cross B t) +
    Erdos556.OddSmallRound.total (Erdos556.OddSmallRound.cross C u) := by
  let f := fun i A => pair (c.colourGraph i) A A
  have one (x y : Vertex m) :
      f i A x y + f j B x y + f g C x y +
      Erdos556.OddSmallRound.both (A ∩ B) s t x y +
      Erdos556.OddSmallRound.both (A ∩ C) s u x y ≤
      Erdos556.OddSmallRound.cross A s x y + Erdos556.OddSmallRound.cross B t x y +
      Erdos556.OddSmallRound.cross C u x y := by
    have hit {v : Color} {R : Finset (Vertex m)} {w : Vertex m → Bool}
        (b : Bip (c.colourGraph v) R w) :
        f v R x y = 0 ∨ f v R x y = 1 ∧
          Erdos556.OddSmallRound.cross R w x y = 1 ∧ c.color x y = v := by
      unfold f pair
      split
      · next h => exact Or.inr ⟨rfl,if_pos ⟨h.1,h.2.1,b _ h.1 _ h.2.1 h.2.2⟩,h.2.2.2⟩
      exact Or.inl rfl
    have both (R Q : Finset (Vertex m)) (w l : Vertex m → Bool) :
        Erdos556.OddSmallRound.both (R ∩ Q) w l x y = 0 ∨
        Erdos556.OddSmallRound.both (R ∩ Q) w l x y = 1 ∧
          Erdos556.OddSmallRound.cross R w x y = 1 ∧
          Erdos556.OddSmallRound.cross Q l x y = 1 := by
      unfold Erdos556.OddSmallRound.both
      split
      · next h =>
        obtain ⟨a,b⟩ := mem_inter.mp h.1
        obtain ⟨a',b'⟩ := mem_inter.mp h.2.1
        exact Or.inr ⟨rfl,if_pos ⟨a,a',h.2.2.1⟩,if_pos ⟨b,b',h.2.2.2⟩⟩
      exact Or.inl rfl
    have a := hit sa
    have b := hit tb
    have d := hit uc
    have limit : f i A x y + f j B x y + f g C x y ≤ 1 := by grind
    have e := both A B s t
    have h := both A C s u
    omega
  have h := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => one x y
  simp only [f,sum_add_distrib,pairSum,hand] at h
  exact h
private theorem zeros (h : count A B s t = 0)
    {x y : Vertex m} (xa : x ∈ A) (xb : x ∈ B) (ya : y ∈ A) (yb : y ∈ B) :
    s x = s y ∨ t x = t y := by
  by_contra! bad
  let f := Erdos556.OddSmallRound.both (A ∩ B) s t
  have one : f x y = 1 :=
    if_pos ⟨mem_inter.mpr ⟨xa,xb⟩,mem_inter.mpr ⟨ya,yb⟩,bad⟩
  have low : f x y ≤ count A B s t :=
    (single_le_sum (f:=f x) (fun _ _ => Nat.zero_le _) (mem_univ y)).trans
      (single_le_sum (f:=fun v => ∑ w, f v w) (fun _ _ => Nat.zero_le _) (mem_univ x))
  omega
private theorem positiveTriple {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    (sa : Bip (c.colourGraph i) A s) (tb : Bip (c.colourGraph j) B t)
    (uc : Bip (c.colourGraph g) C u) (big : 3 ≤ #(A ∩ B ∩ C)) :
    0 < count A B s t + count A C s u + count B C t u := by
  by_contra! empty
  let T := A ∩ B ∩ C
  let label := fun x => xor (xor (s x) (t x)) (u x)
  have inj : Set.InjOn label ↑T := by
    intro x hx y hy eq
    obtain ⟨ab,xc⟩ := mem_inter.mp hx
    obtain ⟨de,yc⟩ := mem_inter.mp hy
    obtain ⟨xa,xb⟩ := mem_inter.mp ab
    obtain ⟨ya,yb⟩ := mem_inter.mp de
    have a := zeros (s:=s) (t:=t) (by omega) xa xb ya yb
    have b := zeros (s:=s) (t:=u) (by omega) xa xc ya yc
    have h := zeros (s:=t) (t:=u) (by omega) xb xc yb yc
    have all : s x=s y ∧ t x=t y ∧ u x=u y := by
      have table : ∀ p q r v w j : Bool, p=v ∨ q=w → p=v ∨ r=j → q=w ∨ r=j →
          xor (xor p q) r = xor (xor v w) j → p=v ∧ q=w ∧ r=j := by decide +kernel
      exact table _ _ _ _ _ _ a b h eq
    by_contra ne
    rcases Erdos556.OddSmallRound.allThree i j g ij ig jg (c.color x y) with m|m|m
    · exact sa _ xa _ ya ⟨ne,m⟩ all.1
    · exact tb _ xb _ yb ⟨ne,m⟩ all.2.1
    exact uc _ xc _ yc ⟨ne,m⟩ all.2.2
  have cap : #T ≤ 2 := by
    rw [←card_image_of_injOn inj]
    exact (card_le_univ _).trans (by decide)
  exact Nat.not_le_of_lt big cap
private theorem together {i j g : Color} (ij : i ≠ j) (ig : i ≠ g) (jg : j ≠ g)
    (hk : 4 ≤ k) (eq : m = 8*k+1) (avoid : ¬HasMonoCycle c (2*k+1))
    (sa : Bip (c.colourGraph i) A s) (tb : Bip (c.colourGraph j) B t)
    (uc : Bip (c.colourGraph g) C u)
    (ha : ∀ a, #(A.filter fun x => s x = a) ≤ 3*k+1)
    (hb : ∀ b, #(B.filter fun x => t x = b) ≤ 3*k+1)
    (hc : ∀ b, #(C.filter fun x => u x = b) ≤ 3*k+1)
    (ca : #A ≤ 6*k) (cb : #B ≤ 6*k) (cc : #C ≤ 6*k) :
    let x := #A-4*k
    let y := #B-4*k
    let z := #C-4*k
    x+y+z ≤ 4*k+10 ∧
      4*edges (c.colourGraph i) A + 4*edges (c.colourGraph j) B +
      4*edges (c.colourGraph g) C + 2*penalty k x y z ≤ #A*#A + #B*#B + #C*#C := by
  intro x y z
  let T := A ∩ B ∩ C
  let r := x+y+z-(4*k+2)
  have bound : r ≤ #T := by
    have a : #(A ∪ B) ≤ m := (card_le_univ _).trans (by simp)
    have b : #((A ∩ B) ∪ C) ≤ m := (card_le_univ _).trans (by simp)
    have p := card_union_add_card_inter A B
    have q := card_union_add_card_inter (A ∩ B) C
    unfold r x y z T
    omega
  have ab : x+y ≤ #(A ∩ B)+1 ∨ x+y ≤ 2*k ∧ r=0 := by
    have a : #(A ∪ B) ≤ m := (card_le_univ _).trans (by simp)
    have p := card_union_add_card_inter A B
    unfold r x y z
    omega
  have ac : x+z ≤ #(A ∩ C)+1 ∨ x+z ≤ 2*k ∧ r=0 := by
    have a : #(A ∪ C) ≤ m := (card_le_univ _).trans (by simp)
    have p := card_union_add_card_inter A C
    unfold r x y z
    omega
  have ch₁ := projection hk avoid ij ig jg sa tb uc inter_subset_left inter_subset_right
    bound ab ha hb
  have sub : T ⊆ A ∩ C := inter_subset_inter inter_subset_left Subset.rfl
  have sub' : T ⊆ B := inter_subset_left.trans inter_subset_right
  have ch₂ := projection hk avoid ig ij jg.symm sa uc tb sub sub' bound ac ha hc
  have a := dual ij ig jg sa tb uc
  have d := dual jg ij.symm ig.symm tb uc sa
  have p := Erdos556.OddSmallRound.sumCross A s
  have q := Erdos556.OddSmallRound.sumCross B t
  have h := Erdos556.OddSmallRound.sumCross C u
  constructor
  · have v := Erdos556.OddTeenRound.size c ij ig jg sa tb uc
    unfold x y z
    omega
  have pos : (if 4 ≤ r then 1 else 0) ≤ count A B s t + count A C s u + count B C t u := by
    split
    · exact positiveTriple ij ig jg sa tb uc (show 3 ≤ #T by omega)
    exact Nat.zero_le _
  change _ + 2*max (2*(cost k r (x+y) + cost k r (x+z))) (if 4 ≤ r then 1 else 0) ≤ _
  split_ifs at pos ⊢ <;> omega
private theorem finish (hk : 6 ≤ k) (up : k ≤ 7)
    (eq : m = 8*k+1) (avoid : ¬HasMonoCycle c (2*k+1))
    (cores : ∀ g : Color, ∃ B : Finset (Vertex m), ∃ s : Vertex m → Bool,
      Bip (c.colourGraph g) B s ∧ #B ≤ 6*k ∧ (B = ∅ ∨ 4*k < #B) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        route c g B x y (if s x = s y then 2*k-1 else 2*k)) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        k * #(univ \ B) + budget k #B) : False := by
  choose B s side upper order paths pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := Erdos556.OddSmallRound.arrange fun a => #(B a)
  have edgesAll := Erdos556.OddSmallRound.edgeTotal c ij ig jg eq
  have left (a : Color) :
      4*edges (c.colourGraph a) univ + #(B a)*#(B a) ≤
        4*edges (c.colourGraph a) (B a) + score k (#(B a)-4*k) + 4*k*m := by
    have q := Erdos556.OddSmallRound.balance (order a)
    have h := pay a
    have e : (if #(B a)-4*k=0 then 0 else 4*k+(#(B a)-4*k)) = #(B a) := by
      rcases order a with z|big
      · simp [z]
      split <;> omega
    unfold score
    rw [e]
    unfold Erdos556.OddSmallRound.value at q
    omega
  have shr (a : Color) := Erdos556.OddLowRound.shore (by omega : 4 ≤ k) eq avoid
    (side a) (paths a)
  obtain ⟨sz,payPair⟩ := together ij ig jg (by omega) eq avoid (side i) (side j) (side g)
    (shr i) (shr j) (shr g) (upper i) (upper j) (upper g)
  have a := upper i
  have ar := arithmetic hk up _ _ _ (by omega : #(B i)-4*k ≤ 2*k)
    (Nat.sub_le_sub_right h₁ _) (Nat.sub_le_sub_right h₂ _) sz
  rw [←eq] at ar
  have aa := left i
  have bb := left j
  have zz := left g
  omega
theorem ofEmpty (hk : 6 ≤ k) (up : k ≤ 7) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (paths : ∀ g : Color, ∀ B : Finset (Vertex m), ∀ s : Vertex m → Bool,
      strict (c.colourGraph g) k B → Bip (c.colourGraph g) B s →
      ∃ t, Supply c g B t k (2*k-5))
    (base : ∀ g : Color,
      (∀ B : Finset (Vertex m), ¬OddIn (c.colourGraph g) B → edges (c.colourGraph g) B ≤ k*#B) →
      edges (c.colourGraph g) univ ≤ k*m + (if k=6 then 88 else 121)) : False := by
  apply finish hk up eq avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,best⟩ := OddSmallRound.bestBip G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  obtain ⟨t,r⟩ := paths g B s st col
  have cap := r.cap (by omega) (by omega) eq avoid
  refine ⟨B,t,r.bip,cap,order,?_,?_⟩
  · intro x hx y hy ne
    apply r.paths x hx y hy ne
    · split <;> omega
    · split <;> omega
    rcases show k=6 ∨ k=7 by omega with rfl|rfl <;> split <;> simp_all
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have a := base g (by
      intro T h
      have p := best T h
      rw [zero,card_empty,Nat.mul_zero] at p
      simpa using p)
    unfold G at zero
    rw [zero,zero_add,sdiff_empty,card_empty,budget,if_pos rfl]
    simpa using a
  have w := Erdos556.OddEarlyRound.growth (by omega : 4 ≤ k) eq avoid
    (nonempty_iff_ne_empty.mpr empty) r best
  have nz := (card_pos.mpr (nonempty_iff_ne_empty.mpr empty)).ne'
  rw [budget,if_neg nz]
  rwa [OddEarlyRound.budget,if_neg nz] at w
end Erdos556.OddMidLowRound
end

-- OddEarlyLarge
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddBlock
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} {k : ℕ}
def SmallCap (G : SimpleGraph V) [DecidableRel G.Adj] (k : Nat) (S : Finset V) :=
  ∀ T ⊆ S, #T ≤ 8*k-7 → ¬OddIn G T → edges G T ≤ k*#T
omit [DecidableEq V] in
theorem SmallCap.mono (cap : SmallCap G k S) (sub : T ⊆ S) : SmallCap G k T :=
  fun U h => cap U (h.trans sub)
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem keeps (h : ¬OddIn G S) (sub : T ⊆ S) : ¬OddIn G T := by
  rintro ⟨n,hn,odd,f,fi,fm,fe⟩
  exact h ⟨n,hn,odd,f,fi,fun i => sub (fm i),fe⟩
theorem bestShort (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype V] (k : ℕ) :
    ∃ B, ¬OddIn G B ∧ strict G k B ∧ (B = ∅ ∨ 4*k < #B) ∧ #B ≤ 8*k-7 ∧
      ∀ R : Finset V, #R ≤ 8*k-7 → ¬OddIn G R →
        edges G R + k * #B ≤ edges G B + k * #R := by
  classical
  let F := univ.filter fun T : Finset V => #T ≤ 8*k-7 ∧ ¬OddIn G T
  let f := fun T => (edges G T : ℤ) - ↑(k * #T)
  have nil : (∅ : Finset V) ∈ F :=
    mem_filter.mpr ⟨mem_univ _,by simp,fun h => by have := odd_size G h; simp at this⟩
  obtain ⟨A,ha,max⟩ := exists_max_image F f ⟨_,nil⟩
  obtain ⟨B,bs,st,ge⟩ := optimize G A k
  have free := keeps (mem_filter.mp ha).2.2 bs
  have small := (card_le_card bs).trans (mem_filter.mp ha).2.1
  have best (R : Finset V) (sz : #R ≤ 8*k-7) (h : ¬OddIn G R) :
      edges G R + k * #B ≤ edges G B + k * #R := by
    have q := max R (mem_filter.mpr ⟨mem_univ _,sz,h⟩)
    unfold f at q;omega
  refine ⟨B,free,st,?_,small,best⟩
  by_cases z : B = ∅
  · exact Or.inl z
  right
  have p := st ∅ (empty_ssubset.mpr (nonempty_iff_ne_empty.mpr z))
  rw [card_empty,Nat.mul_zero] at p
  have t := mantel G free
  by_contra! low
  have u := Nat.mul_le_mul_right (#B) low
  rw [Nat.mul_assoc] at u
  omega
private theorem eraseAverage (pos : 0 < #S) (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ z ∈ S, (#S-2)*edges G S ≤ #S*edges G (S.erase z) := by
  obtain ⟨z,hz,low⟩ := exists_min_image S (d G S) (card_pos.mp pos)
  have lim : ∑ _ ∈ S, d G S z ≤ ∑ x ∈ S, d G S x := sum_le_sum low
  rw [sum_const,smul_eq_mul,hand] at lim
  have e := split_edges G (singleton_subset_iff.mpr hz)
  have one : edges G {z}=0 := by simpa [pairs] using bound_edges G {z}
  rw [sdiff_singleton_eq_erase,one,sum_singleton,OddPaths.own_drop,Nat.add_zero] at e
  have c := congrArg (fun n => #S*n) e
  rw [Nat.mul_add] at c
  refine ⟨z,hz,?_⟩
  rw [Nat.sub_mul]
  omega
private theorem ratio (lo : 5 ≤ k) (size : 8*k-7 ≤ #S)
    (cap : SmallCap G k S) (b : ¬OddIn G S) :
    edges G S * (8*k-8) ≤ k*#S*(#S-1) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases small : #S ≤ 8*k-7
    · rw [show 8*k-8 = #S-1 by omega]
      exact Nat.mul_le_mul_right _ (cap _ Subset.rfl small b)
    obtain ⟨z,hz,best⟩ := eraseAverage (S:=S) (by omega) G
    have s := erase_subset z S
    have r := ih _ (erase_ssubset hz) (by rw [card_erase_of_mem hz];omega)
      (cap.mono s) (keeps b s)
    rw [card_erase_of_mem hz,Nat.sub_sub] at r
    have a := Nat.mul_le_mul_right (8*k-8) best
    rw [Nat.mul_assoc,Nat.mul_assoc] at a
    have h := a.trans (Nat.mul_le_mul_left #S r)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < #S-2 by omega)
    refine h.trans_eq ?_
    ac_rfl
theorem average (lo : 5 ≤ k) (_hi : k ≤ 7) (_size : #S ≤ 8*k+1)
    (big : 8*k-7 < #S) (cap : SmallCap G k S) (b : ¬OddIn G S) :
    edges G S ≤ k*#S*(#S-1)/(8*k-8) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (ratio lo big.le cap b)
end Erdos556.OddEarly
end

-- OddElevenOre
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral
variable {V : Type} [DecidableEq V]
theorem ex11 (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V}
    (n : #U=11) (no : ¬ Occurs G U 11) :
    edges G U ≤ 46 ∧ (edges G U = 46 → ∃ x ∈ U, d G U x = 1 ∧
      ∀ a ∈ U.erase x, ∀ b ∈ U.erase x, a ≠ b → G.Adj a b) := by
  by_cases high : 46 ≤ edges G U
  case neg => omega
  obtain ⟨x,hx,least⟩ := exists_min_image U (d G U) (card_pos.mp (by omega))
  have low : d G U x ≤ 5 := by
    by_contra! big
    have ore : Ore G U U := by
      intro a ha b hb _ _
      have := least a ha
      have := least b hb
      exact Or.inl (by omega)
    apply no
    apply close_loose G n Subset.rfl ore (by decide)
    apply loose_of_prefix G [x] (by simp) (by simp) (by simp) hx hx _ n
    simp [hx]
  let C := U.erase x
  have sz : #C=10 := by unfold C;rw [card_erase_of_mem hx,n]
  have drop : edges G U ≤ edges G C + d G U x := edge_remove G hx
  have small : edges G C ≤ 45 := (bound_edges G C).trans (by rw [sz];decide)
  have endpt : d G U x ≤ 1 := by
    by_contra! large
    have ore : Ore G C U := by
      intro a ha b hb ab _
      have h := core_sum G (by decide : 6 ≤ 10) sz
        (show pairs 10-(10-4) < edges G C by unfold pairs;omega) a ha b hb ab
      exact Or.inl (by omega)
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #(N G U x) by change 0 < d G U x;omega)
    obtain ⟨b,hb,ba⟩ := exists_mem_ne (s:=N G U x) large a
    obtain ⟨au,xa⟩ := mem_filter.mp ha
    obtain ⟨bu,xb⟩ := mem_filter.mp hb
    have ac : a ∈ C := mem_erase.mpr ⟨xa.ne.symm,au⟩
    have bc : b ∈ C := mem_erase.mpr ⟨xb.ne.symm,bu⟩
    apply no
    apply close_loose G n (erase_subset ..) ore (by decide)
    apply loose_of_prefix G [a,x,b] (by simp [xa.ne.symm,ba.symm,xb.ne]) (by simp)
      (by simp [joins,xa.symm,xb]) ac bc _ n
    ext z
    simp [C]
    grind
  refine ⟨by omega,fun _ => ⟨x,hx,by omega,?_⟩⟩
  intro a ha b hb ab
  change a ∈ C at ha
  change b ∈ C at hb
  have all : N G C a = C.erase a := by
    have s : N G C a ⊆ C.erase a := by
      intro z hz
      obtain ⟨m,e⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨e.ne.symm,m⟩
    have one := edge_remove G ha
    have t := bound_edges G (C.erase a)
    rw [card_erase_of_mem ha,sz] at t
    change edges G (C.erase a) ≤ 36 at t
    apply eq_of_subset_of_card_le s
    rw [card_erase_of_mem ha,sz]
    change 10-1 ≤ d G C a
    omega
  have h : b ∈ N G C a := by rw [all];exact mem_erase.mpr ⟨ab.symm,hb⟩
  exact (mem_filter.mp h).2
theorem adaptive11 {c : Coloring 41} (avoid : ¬ HasMonoCycle c 11)
    (g : Color) (U : Finset (Vertex 41)) (lo : 11 ≤ #U) :
    edges (c.colourGraph g) U + peelCost 11 ≤ 46 + peelCost #U := by
  let G := c.colourGraph g
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases size : #U = 11
    · have no : ¬ Occurs G U 11 := by
        rintro ⟨f,fi,_,fe⟩
        exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (fe i).2⟩
      rw [size]
      exact Nat.add_le_add_right (ex11 G size no).1 _
    by_cases dense : ∀ z ∈ U, #U+2 ≤ 2*d G U z
    · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #U by omega)
      have pos : 0 < #(N G U x) := by
        have a := dense x hx
        change 0 < d G U x
        omega
      obtain ⟨y,hy⟩ := card_pos.mp pos
      obtain ⟨ym,adj⟩ := mem_filter.mp hy
      obtain ⟨f,fi,_,fst,lst,con⟩ := OddPaths.williamson G dense hx ym adj.ne
        (show 3 ≤ 11 by decide) lo
      exfalso
      apply avoid
      refine ⟨f,g,fun _ _ h => fi h,fun i => ?_⟩
      by_cases hi : i.val+1 < 11
      · exact (con i (next i) (Nat.mod_eq_of_lt hi).symm).2
      have e : i = ⟨11-1,by decide⟩ := Fin.ext (by simp;omega)
      have a : next i = ⟨0,by decide⟩ := Fin.ext (next_val_of_last (by omega))
      rw [a,e,lst,fst]
      exact adj.symm.2
    push Not at dense
    obtain ⟨x,hx,cheap⟩ := dense
    have card := card_erase_add_one hx
    have b := ih _ (erase_ssubset hx) (by omega)
    have e := edge_remove G hx
    rw [←card,show peelCost (#(U.erase x)+1) = peelCost #(U.erase x) + (#(U.erase x)+2)/2 from rfl]
    unfold G at e cheap
    omega
end Erdos556.OddEarly
end

-- OddFivePrice
section
namespace Erdos556.OddEarly.Five
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddSmall.Low OddBlock
variable {c : Coloring 41} {g : Color} {B U K : Finset (Vertex 41)} {s : Vertex 41 → Bool}
private theorem cliquePath (card : #K=10)
    (full : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (c.colourGraph g).Adj a b)
    {a b : Vertex 41} (ma : a ∈ K) (mb : b ∈ K) (ne : a ≠ b) :
    route c g K a b 10 := by
  let C := (K.erase a).erase b
  let P := (a :: C.toList) ++ [b]
  have na : a ∉ C := by simp [C]
  have nb : b ∉ C := by simp [C]
  have sub : C ⊆ K := (erase_subset ..).trans (erase_subset ..)
  have inside : ∀ z ∈ P, z ∈ K := by
    intro z h
    simp only [P,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,mem_toList] at h
    rcases h with (rfl|m)|rfl
    · exact ma
    · exact sub m
    exact mb
  have nd : P.Nodup := by
    simp [P,List.nodup_append,na,nb,ne,C.nodup_toList]
  have ch : P.IsChain (c.colourGraph g).Adj := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    exact full _ (inside _ (List.getElem_mem _)) _ (inside _ (List.getElem_mem _))
      (fun e => by have := nd.getElem_inj_iff.mp e;omega)
  have len : #C=8 := by
    unfold C
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mb⟩),card_erase_of_mem ma,card]
  exact ⟨P,⟨nd,inside,ch,rfl,by rw [show P = (a :: C.toList) ++ [b] by rfl,List.getLast?_append];rfl⟩,by simp [P,len]⟩
private theorem omitContact (avoid : ¬HasMonoCycle c 11)
    (p : Supply c g B s 5 5) (sub : K ⊆ univ \ B) (card : #K=10)
    (full : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (c.colourGraph g).Adj a b) :
    ∃ z ∈ K, d (c.colourGraph g) B z = 0 := by
  by_contra! all
  have has (z) (hz : z ∈ K) : ∃ x ∈ B, (c.colourGraph g).Adj z x := by
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero (all z hz))
    exact ⟨x,mem_filter.mp hx⟩
  choose! f hf h using has
  have inj : Set.InjOn (fun z => s (f z)) (K : Set (Vertex 41)) := by
    intro x hx y hy e
    by_contra ne
    by_cases eq : f x = f y
    · have r : route c g K x y (2*5) := cliquePath card full hx hy ne
      have out : f x ∉ K := fun m => (mem_sdiff.mp (sub m)).2 (hf x hx)
      have adj : (c.colourGraph g).Adj y (f x) := eq.symm ▸ h y hy
      exact avoid (r.one out (h x hx).symm.2 adj.symm.2)
    have r := p.paths _ (hf x hx) _ (hf y hy) eq (2*5-1) (by decide) (by decide)
      (iff_of_true e (by decide))
    exact avoid (r.two (by decide) (mem_sdiff.mp (sub hx)).2 (mem_sdiff.mp (sub hy)).2
      ne (h x hx).2 (h y hy).2 (full _ hx _ hy ne).2)
  have cap : #K ≤ 2 := by
    rw [←card_image_of_injOn inj]
    exact (card_le_univ _).trans (by decide)
  omega
private theorem saturated (avoid : ¬HasMonoCycle c 11)
    (p : Supply c g B s 5 5) (size : #B=30)
    (out : ∀ z ∈ univ \ B, d (c.colourGraph g) B z ≤ 1) :
    edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B + 56 := by
  let G := c.colourGraph g
  let U := univ \ B
  have n : #U=11 := by simp [U,card_sdiff_of_subset (subset_univ B),size]
  have no : ¬Occurs G U 11 := by
    rintro ⟨f,fi,_,e⟩
    exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (e i).2⟩
  have eq : univ \ U = B := by simp [U]
  have count : edges G univ = edges G B + edges G U + ∑ z ∈ U, d G B z := by
    have a := split_edges G (subset_univ U)
    rwa [eq] at a
  have cap (T : Finset (Vertex 41)) (h : T ⊆ U) :
      (∑ z ∈ T, d G B z) ≤ #T := by
    simpa using sum_le_sum (s:=T) (fun z hz => out z (h hz))
  obtain ⟨bound,hard⟩ := ex11 G n no
  change edges G U ≤ _ at bound
  change edges G univ ≤ edges G B + 56
  by_cases e : edges G U = 46
  · obtain ⟨x,mx,_,full⟩ := hard e
    obtain ⟨z,mz,dz⟩ := omitContact avoid p (show U.erase x ⊆ U from erase_subset ..)
      (by rw [card_erase_of_mem mx,n]) full
    have h : z ∈ U := (mem_erase.mp mz).2
    have a := cap (U.erase z) (erase_subset ..)
    rw [card_erase_of_mem h] at a
    have b := add_sum_erase U (d G B) h
    change d G B z = 0 at dz
    omega
  have := cap U Subset.rfl
  omega
def budget (n : ℕ) : ℕ :=
  if n=0 then 64 else ([1,4,7,10,14,18,23,29,35,42] : List ℕ)[30-n]?.getD 0
private def bill (t a : ℕ) : Bool :=
  decide (46 + peelCost (11+t-a) + a*(t-a) ≤
    peelCost 11 + 4*(11+t-a) + budget (30-t))
private theorem test : allTo (fun t => if t=0 then true else allTo (bill t) t) 9 = true := by
  decide +kernel
theorem growth (avoid : ¬HasMonoCycle c 11)
    (lo : 21 ≤ #B) (p : Supply c g B s 5 5)
    (best : ∀ T : Finset (Vertex 41), #T ≤ 33 → ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + 5 * #B ≤ edges (c.colourGraph g) B + 5 * #T) :
    edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
      5 * #(univ \ B) + budget #B := by
  let G := c.colourGraph g
  let A := Low.raise G B
  let C := Low.raise G A
  have ba : B ⊆ A := subset_union_left
  have ac : A ⊆ C := subset_union_left
  obtain ⟨_,r⟩ := p.grow (by decide) avoid
  obtain ⟨_,v⟩ := r.grow (by decide) avoid
  have bound : #C ≤ 30 := v.cap (by decide) (by decide) rfl avoid
  have first : ∀ x ∈ univ \ A, d G B x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show B ⊆ B from Subset.rfl)
  have second : ∀ x ∈ univ \ C, d G A x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show A ⊆ A from Subset.rfl)
  have one := card_sdiff_add_card_eq_card ba
  have two := card_sdiff_add_card_eq_card ac
  have u : #(univ \ A)+#A=41 := (card_sdiff_add_card_eq_card (subset_univ A)).trans (by simp)
  have w : #(univ \ B)+#B=41 := (card_sdiff_add_card_eq_card (subset_univ B)).trans (by simp)
  by_cases sat : #B = 30
  · have e : B=A := eq_of_subset_of_card_le ba (by omega)
    rw [←e] at first
    have h := saturated avoid p sat first
    rw [sat,show #(univ \ B)=11 by omega,show budget 30=1 by decide]
    omega
  have cut := Erdos556.OddTeenGrowth.step G ba ac (subset_univ _) first second
  have bestA : edges G A + 5*#B ≤ edges G B + 5*#A := best A (by omega) r.bip.noOdd
  let U := univ \ A
  let a := #(A \ B)
  let t := 30-#B
  have exactU : #U = 11+t-a := by unfold U t a;omega
  have pay : edges G U + peelCost 11 ≤ 46 + peelCost #U := adaptive11 avoid g U (by unfold U;omega)
  have hi : a ≤ t := by unfold a t;omega
  have row := extract (i:=t) test (by unfold t;omega)
  rw [if_neg (show t≠0 by unfold t;omega)] at row
  have loss := extract row hi
  rw [bill,decide_eq_true_eq,←exactU,show 30-t=#B by unfold t;omega] at loss
  have cs := Nat.mul_le_mul_left a (show #(C \ A) ≤ t-a by unfold a t;omega)
  unfold U t a G at *
  omega
end Erdos556.OddEarly.Five
end

-- OddEarlyPathFinite
section
namespace Erdos556.OddEarly.Account
open Levels
def top (k L : Nat) :=
  if 8 ≤ k ∧ 8 ≤ L then 8*k else if k=9 then (if 6 ≤ L then 66 else 64) else 8*k-7
def ceiling (w q : Nat) := if w ≤ 2*q then q*(w-q) else w*w/4
def need (k X d F : Nat) := (k*X-F + (X-d-1))/(X-d)
def cutoff (k H M T X Y t : Nat) :=
  H*M + (k+1)*(X+Y) - ((k+1)*T+t*X)
def test (k L X Y : Nat) : Bool :=
  let h := L/2
  let t := L%2
  let r := k+1-h-t
  let s := k+1-h
  let M := top k L-L
  let H := (L-1)/2
  let T := k*L+1-L*L/4
  if r ≤ X ∧ X ≤ 4*k-h-t ∧ s ≤ Y ∧ Y ≤ 4*k-h ∧ X+Y ≤ M then
    if H*M+(k+1)*(X+Y) < (k+1)*T+t*X then true else
    let R := cutoff k H M T X Y t
    let E := min (X*(Y-s)) (Y*(X-r))
    let F := min R ((R+(r-1)*E)/r)
    let dx := min r (X-1)
    let dy := min s (Y-1)
    let u := need k Y dy F
    let v := need k X dx F
    let q := max (u+(X-dx)) (v+(Y-dy))
    let z := M-dx-dy
    decide (X+u>4*k-h-t ∨ Y+v>4*k-h ∨ X+Y+u+v>M ∨
      (F < k*(X+Y) ∧ F+ceiling z q < k*M+(X-dx)*(Y-dy)))
  else true
def row (k L : Nat) : Bool :=
  if 4 ≤ L ∧ L+2 ≤ 2*k then
    allTo (fun X => allTo (test k L X) (4*k-L/2)) (4*k-L/2)
  else true
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem table5 : allTo (row 5) 8 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem table6 : allTo (row 6) 10 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem table7 : allTo (row 7) 12 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem table8 : allTo (row 8) 14 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem table9 : allTo (row 9) 16 = true := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem checked {k L X Y : Nat} (lo : 5≤k) (hi : k≤9)
    (low : 4≤L) (high : L+2≤2*k) (x : X≤4*k-L/2) (y : Y≤4*k-L/2) :
    test k L X Y = true := by
  have line : allTo (row k) (2*k-2) = true := by
    rcases (show k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact table5
    · exact table6
    · exact table7
    · exact table8
    exact table9
  have s := extract line (show L≤2*k-2 by omega)
  rw [row,if_pos ⟨low,high⟩] at s
  have a := extract s x; exact extract a y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem sq (i j : Nat) : 4*(i*j) ≤ (i+j)*(i+j) := by
  rcases Nat.le_total i j with t|t
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w i]
    omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le t
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm w j]
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem ceiling_bound {i j q : Nat} (low : q ≤ max i j) :
    i*j ≤ ceiling (i+j) q := by
  unfold ceiling
  split
  · rcases le_max_iff.mp low with left|right
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le left
      have u := Nat.mul_le_mul_left r (show j ≤ q by omega)
      rw [show q+r+j-q=r+j by omega,Nat.add_mul,Nat.mul_add,Nat.mul_comm q r];omega
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le right
      have u := Nat.mul_le_mul_right r (show i ≤ q by omega)
      rw [show i+(q+r)-q=i+r by omega,Nat.mul_add,Nat.mul_add,Nat.mul_comm q i];omega
  have := sq i j;omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem reserve {k X D F v : Nat} (low : D < X)
    (pay : k*X ≤ F+v*(X-D)) : need k X D F ≤ v := by
  have pos : 0 < X-D := by omega
  have b : k*X-F+(X-D-1) < (v+1)*(X-D) := by rw [Nat.succ_mul];omega
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr b)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem pad {M k a b p u v q F X Y : Nat}
    (len : p+u+v ≤ M)
    (cap : k*(p+u+v) ≤ F+u*v+u*b+a*v)
    (low : q ≤ max (u+a) (v+b))
    (x : a ≤ X) (y : b ≤ Y) (small : p = X+Y)
    (under : F < k*p) :
    k*M+a*b ≤ F+ceiling (M-(X-a)-(Y-b)) q := by
  let i := u+a
  let j := v+b
  let w := M-(p+u+v)
  have z : M-(X-a)-(Y-b) = i+j+w := by unfold i j w;omega
  have eq : M=p+u+v+w := by unfold w;omega
  have charge : k*(p+u+v)+a*b ≤ F+i*j := by
    unfold i j;rw [Nat.add_mul,Nat.mul_add u,Nat.mul_add a];omega
  have big : k ≤ i ∨ k ≤ j := by
    by_contra e
    have l : i < k := by omega
    have r : j < k := by omega
    have t := Nat.mul_le_mul_left u r.le
    have t' := Nat.mul_le_mul_right v l.le
    unfold i j at *
    rw [Nat.mul_add] at t
    rw [Nat.add_mul] at t'
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm k u] at cap
    omega
  rw [z,eq,Nat.mul_add k (p+u+v)]
  rcases big with left|right
  · have t := ceiling_bound (i:=i) (j:=j+w) (q:=q) (by omega)
    rw [Nat.mul_add,←Nat.add_assoc] at t
    have := Nat.mul_le_mul_right w left
    omega
  · have t := ceiling_bound (i:=i+w) (j:=j) (q:=q) (by omega)
    rw [Nat.add_mul,show i+w+j=i+j+w by omega,Nat.mul_comm w j] at t
    have := Nat.mul_le_mul_right w right
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem impossible {k L X Y u v E D W : Nat} (lo : 5 ≤ k) (hi : k ≤ 9)
    (low : 4 ≤ L) (high : L+2 ≤ 2*k)
    (xl : k+1-L/2-L%2 ≤ X) (yl : k+1-L/2 ≤ Y)
    (xu : X+u ≤ 4*k-L/2-L%2) (yu : Y+v ≤ 4*k-L/2)
    (size : X+Y+u+v ≤ top k L-L)
    (hot : E ≤ min (X*(Y-(k+1-L/2))) (Y*(X-(k+1-L/2-L%2))))
    (price : (k+1)*(k*L+1-L*L/4)+L%2*X+E+(k+1-L/2-L%2)*D+(k+1)*W ≤
      (L-1)/2*(X+Y+u+v)+(k+1)*(X+Y))
    (left : k*X ≤ E+D+W+v*(X-min (k+1-L/2-L%2) (X-1)))
    (right : k*Y ≤ E+D+W+u*(Y-min (k+1-L/2) (Y-1)))
    (both : k*(X+Y+u+v) ≤ E+D+W+u*v+u*(Y-min (k+1-L/2) (Y-1))+
      (X-min (k+1-L/2-L%2) (X-1))*v) : False := by
  let h := L/2
  let t := L%2
  let r := k+1-h-t
  let s := k+1-h
  let M := top k L-L
  let H := (L-1)/2
  let T := k*L+1-L*L/4
  let dx := min r (X-1)
  let dy := min s (Y-1)
  let R := cutoff k H M T X Y t
  let e := min (X*(Y-s)) (Y*(X-r))
  let F := min R ((R+(r-1)*e)/r)
  let m := X+Y+u+v
  have hr : 1 ≤ r ∧ r ≤ k+1 := by unfold r h t;omega
  have ax : dx < X := by unfold dx r h t;omega
  have ay : dy < Y := by unfold dy s h;omega
  have ht : H*m ≤ H*M := Nat.mul_le_mul_left H size
  change (k+1)*T+t*X+E+r*D+(k+1)*W ≤ H*m+(k+1)*(X+Y) at price
  have le : (k+1)*T+t*X ≤ H*M+(k+1)*(X+Y) := by omega
  have paid : E+r*D+(k+1)*W ≤ R := by unfold R cutoff;omega
  have full : E+D+W ≤ F := by
    have dd := Nat.mul_le_mul_right D hr.1
    rw [Nat.one_mul] at dd
    have ww := Nat.mul_le_mul_right W hr.1
    rw [Nat.one_mul] at ww
    have ww' := Nat.mul_le_mul_right W hr.2
    apply le_min (by omega)
    apply (Nat.le_div_iff_mul_le hr.1).mpr
    have ed := Nat.mul_le_mul_left (r-1) (show E ≤ e from hot)
    rw [Nat.sub_mul,Nat.one_mul] at ed
    rw [Nat.mul_comm,Nat.mul_add,Nat.mul_add]
    omega
  have a : need k Y dy F ≤ u := reserve ay (right.trans (Nat.add_le_add_right full _))
  have b : need k X dx F ≤ v := reserve ax (left.trans (Nat.add_le_add_right full _))
  have out := checked (X:=X) (Y:=Y) lo hi low high (by omega) (by omega)
  unfold test at out
  change (if r ≤ X ∧ X ≤ 4*k-h-t ∧ s ≤ Y ∧ Y ≤ 4*k-h ∧ X+Y ≤ M then
    if H*M+(k+1)*(X+Y)<(k+1)*T+t*X then true else _ else true) = true at out
  rw [if_pos ⟨xl,by unfold h t;omega,yl,by unfold h;omega,by unfold M;omega⟩,
    if_neg (Nat.not_lt.mpr le),decide_eq_true_eq] at out
  change X+need k Y dy F > 4*k-L/2-L%2 ∨ Y+need k X dx F > 4*k-L/2 ∨
    X+Y+need k Y dy F+need k X dx F > top k L-L ∨ (F < k*(X+Y) ∧
      F+ceiling (M-dx-dy) (max (need k Y dy F+(X-dx)) (need k X dx F+(Y-dy))) <
        k*M+(X-dx)*(Y-dy)) at out
  rcases out with bad|bad|bad|⟨under,bad⟩
  · omega
  · omega
  · omega
  have q := pad (a:=X-dx) (b:=Y-dy) (X:=X) (Y:=Y) (F:=F) size
    (both.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right full _) _) _))
    (q:=max (need k Y dy F+(X-dx)) (need k X dx F+(Y-dy))) (by omega)
    (by omega) (by omega) rfl under
  rw [show X-(X-dx)=dx by omega,show Y-(Y-dy)=dy by omega] at q
  exact (Nat.not_lt.mpr q) bad
end Erdos556.OddEarly.Account
end

-- OddEarlyMany
section
namespace Erdos556.OddEarly
open OddSmall.Low (Bip)
section Leaf
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour OddBlock OddLower
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S T A B : Finset V} {x y z : V} {s : V → Bool} {k : ℕ}
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem rev {L : List V} (h : Route G S x y L) :
    Route G S y x L.reverse := by
  refine ⟨by simpa using h.stop,by simpa using h.head,
    fun _ hx => h.inside _ (List.mem_reverse.mp hx),by simpa using h.nd,?_⟩
  exact List.isChain_reverse.mpr (h.chain.imp fun _ _ e => e.symm)
omit [DecidableRel G.Adj] in
private theorem ends {n : ℕ} {w : ℕ → V} (sub : ({x,y} : Finset V) ⊆ S)
    (p : OddEar.Ear G S {x,y} n w) :
    ∃ L : List V, Route G S x y L ∧ L.length = n+2 := by
  let f := fun i : Fin (n+2) => w i.val
  let L := List.ofFn f
  have size : L.length = n+2 := by simp [L]
  have rt : Route G S (w 0) (w (n+1)) L := by
    constructor
    · simp [L,f]
    · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]
      simp only [L,List.getElem_ofFn,List.length_ofFn,f,show n+2-1=n+1 by omega]
    · intro a ha
      obtain ⟨i,_,rfl⟩ := List.mem_ofFn.mp ha
      change w i.val ∈ S
      by_cases a : i.val = 0
      · rw [a]; exact sub p.start
      by_cases b : i.val = n+1
      · rw [b]; exact sub p.stop
      exact (mem_sdiff.mp (p.internal _ (by omega) (by omega))).1
    · apply List.nodup_iff_injective_get.mpr
      intro i j eq
      simp only [L,List.get_ofFn,f,Fin.val_cast] at eq
      exact Fin.ext (p.inj _ _ (by omega) (by omega) eq)
    · apply List.isChain_iff_getElem.mpr
      intro i hi
      simpa only [L,List.getElem_ofFn,f] using p.edge i (by omega)
  have h := p.start
  have t := p.stop
  have ne : w 0 ≠ w (n+1) := fun e => by have := p.inj _ _ (by omega) le_rfl e;omega
  simp only [mem_insert,mem_singleton] at h t
  rcases h with h|h <;> rcases t with t|t <;> rw [h,t] at rt ne
  · exact absurd rfl ne
  · exact ⟨L,rt,size⟩
  · exact ⟨_,rev rt,by simpa using size⟩
  · exact absurd rfl ne
theorem inPiece (hk : 5 ≤ k) (st : strict G k S)
    (pc : Piece G S T z) (nc : NoCut G T)
    (xt : x ∈ T) (yt : y ∈ T) (ne : x ≠ y) :
    ∃ L : List V, Route G T x y L ∧ k+2 ≤ L.length := by
  let D : Finset V := {x,y}
  have sub : D ⊆ T := by
    intro a ha
    simp only [D,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl <;> assumption
  have size : #D = 2 := by simp [D,ne]
  have lo := card_le_card sub
  have e := transfer G st pc ∅ (empty_subset _) (by simp;omega)
  simp only [card_empty,Nat.mul_zero,Nat.mul_one] at e
  have lost := EvenCore.peel G sub
  have cost : (∑ x ∈ D, d G T x) ≤ #T * #D := cross_bound G D T
  rw [size] at cost
  have ord := size_floor G (transfer G st pc) (by omega)
  have dense : (k-2)*(#(T \ D)-1) < edges G (T \ D) := by
    rw [card_sdiff_of_subset sub,size,show #T-2-1 = #T-3 by omega]
    have h := Nat.mul_le_mul_left k (show 3 ≤ #T by omega)
    have hkT := Nat.mul_le_mul_right #T hk
    rw [Nat.sub_mul, Nat.mul_sub]
    omega
  obtain ⟨n,le,w,p⟩ := earOfDensity nc sub (by omega) (Subset.refl _)
    (by omega : 0 < k-2) (by omega : k ≤ k-2+2) dense
  obtain ⟨L,rt,len⟩ := ends sub p
  exact ⟨L,rt,by omega⟩
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem noOdd (b : Bip G S s) (sub : T ⊆ S) : ¬ OddIn G T :=
  OddSmall.Low.Bip.noOdd (s:=s) (fun _ ha _ hc e => b _ (sub ha) _ (sub hc) e)
private theorem closed_big (st : strict G k S) (b : Bip G S s) (sub : A ⊆ S)
    (nz : A.Nonempty) (closed : ∀ a ∈ A, ∀ y ∈ S, G.Adj a y → y ∈ A) :
    4*k < #A := by
  have c := card_sdiff_add_card_eq_card sub
  have pos := card_pos.mpr nz
  have small : S \ A ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset,fun h => by rw [h] at c;omega⟩
  have zero : ∑ x ∈ A, d G (S \ A) x = 0 := by
    refine sum_eq_zero (fun x hx => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_))
    intro y hy
    obtain ⟨p,e⟩ := mem_filter.mp hy
    obtain ⟨v,w⟩ := mem_sdiff.mp p
    exact w (closed x hx y v e)
  have l := st _ small
  rw [split_edges G sub,zero,←c,Nat.mul_add] at l
  have e := Nat.mul_lt_mul_of_pos_left (show k*#A < edges G A by omega) (by decide : 0 < 4)
  rw [←Nat.mul_assoc] at e
  exact Nat.lt_of_mul_lt_mul_right (e.trans_le (mantel G (noOdd b sub)))
private theorem reach (st : strict G k S) (b : Bip G S s) (size : #S ≤ 8*k)
    (pc : Piece G S T z) (ys : y ∈ S) (out : y ∉ T) :
    ∃ L, Route G (S \ T.erase z) z y L := by
  classical
  let Q := S \ T.erase z
  let U := restricted G Q
  have zq : z ∈ Q := mem_sdiff.mpr ⟨pc.1 pc.2.1,by simp⟩
  have yq : y ∈ Q := mem_sdiff.mpr ⟨ys,fun h => out (mem_of_mem_erase h)⟩
  suffices h : U.Reachable z y by
    obtain ⟨L,d,i,e,f,l⟩ := connectedPath (R:=G) zq h
    exact ⟨L,f,l,i,d,e⟩
  by_contra no
  let A := Q.filter fun x => U.Reachable x y
  have ya : y ∈ A := mem_filter.mpr ⟨yq,Reachable.rfl⟩
  have za : z ∉ A := fun hz => no (mem_filter.mp hz).2
  have asub : A ⊆ S := (filter_subset ..).trans sdiff_subset
  have closed (x) (hx : x ∈ A) (v) (hv : v ∈ S) (e : G.Adj x v) : v ∈ A := by
    obtain ⟨xq,xy⟩ := mem_filter.mp hx
    have vq : v ∈ Q := by
      refine mem_sdiff.mpr ⟨hv,fun h => ?_⟩
      obtain ⟨ne,m⟩ := mem_erase.mp h
      have xt := pc.2.2 _ m ne _ (asub hx) e.symm
      have xz : x ≠ z := fun eq => za (eq ▸ hx)
      exact (mem_sdiff.mp xq).2 (mem_erase.mpr ⟨xz,xt⟩)
    have adj : U.Adj v x := ⟨e.symm,vq,xq⟩
    exact mem_filter.mpr ⟨vq,adj.reachable.trans xy⟩
  have a := closed_big st b asub ⟨_,ya⟩ closed
  have r := closed_big (A:=S \ A) st b sdiff_subset
    ⟨z,mem_sdiff.mpr ⟨pc.1 pc.2.1,za⟩⟩ (by
      intro u hu v hv e
      have h := mem_sdiff.mp hu
      exact mem_sdiff.mpr ⟨hv,fun va => h.2 (closed v va u h.1 e.symm)⟩)
  have := card_sdiff_add_card_eq_card asub
  omega
private theorem fromLeaf (hk : 5 ≤ k) (st : strict G k S) (b : Bip G S s)
    (size : #S ≤ 8*k) (pc : Piece G S T z) (nc : NoCut G T)
    (xt : x ∈ T) (xz : x ≠ z) (ys : y ∈ S) (ne : x ≠ y) :
    ∃ Q : List V, PathOn G S x y Q ∧ k+2 ≤ Q.length := by
  by_cases yt : y ∈ T
  · obtain ⟨L,u,h⟩ := inPiece hk st pc nc xt yt ne
    exact ⟨L,⟨u.nd,fun a ha => pc.1 (u.inside a ha),u.chain,u.head,u.stop⟩,h⟩
  obtain ⟨L,u,h⟩ := inPiece hk st pc nc xt pc.2.1 xz
  obtain ⟨R,r⟩ := reach st b size pc ys yt
  let A := (T.erase z).erase x
  have asub : A ⊆ S := (erase_subset ..).trans ((erase_subset ..).trans pc.1)
  have e : insert x (insert z A) = T := by
    ext a
    simp only [A,mem_insert,mem_erase]
    have hx : a = x → a ∈ T := fun eq => eq.symm ▸ xt
    have hz : a = z → a ∈ T := fun eq => eq.symm ▸ pc.2.1
    tauto
  have eq : S.erase x \ A = S \ T.erase z := by
    ext a
    simp only [A,mem_sdiff,mem_erase]
    have hx : a = x → a ∈ T ∧ a ≠ z := by rintro rfl;exact ⟨xt,xz⟩
    tauto
  obtain ⟨Q,q,l⟩ := routeJoin (x:=x) (y:=y) (z:=z) (L:=L) (R:=R) asub
    (pc.1 xt) (pc.1 pc.2.1) (by rw [e];exact u) (by rw [eq];exact r)
  exact ⟨Q,⟨q.nd,q.inside,q.chain,q.head,q.stop⟩,h.trans l⟩
omit [DecidableRel G.Adj] in
private theorem leaf (pc : Piece G S T z) (non : 2 ≤ #T) :
    ∃ U w, Piece G S U w ∧ NoCut G U ∧ 2 ≤ #U ∧ U.erase w ⊆ T.erase z := by
  induction T using Finset.strongInductionOn generalizing z with
  | _ T ih =>
    by_cases nc : NoCut G T
    · exact ⟨_,_,pc,nc,non,Subset.rfl⟩
    unfold NoCut at nc
    push Not at nc
    obtain ⟨w,wt,A,B,na,nb,dis,cover,no⟩ := nc
    have lift (I J : Finset V) (ni : I.Nonempty) (nj : J.Nonempty) (d : Disjoint I J)
        (e : I ∪ J = T.erase w) (block : ∀ i ∈ I, ∀ j ∈ J, ¬ G.Adj i j) (zi : z ∉ I) :
        ∃ U w, Piece G S U w ∧ NoCut G U ∧ 2 ≤ #U ∧ U.erase w ⊆ T.erase z := by
      have it : I ⊆ T.erase w := by rw [←e]; exact subset_union_left
      have wi : w ∉ I := fun h => (mem_erase.mp (it h)).1 rfl
      have inn := card_pos.mpr ni
      have jnn := card_pos.mpr nj
      have eq := congrArg Finset.card e
      rw [card_union_of_disjoint d,card_erase_of_mem wt] at eq
      have sz := card_insert_of_notMem wi
      have sub : insert w I ⊂ T := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨insert_subset wt (it.trans (erase_subset ..)),fun h => ?_⟩
        rw [h] at sz;omega
      have u := subpiece G pc wt e block (.inl zi)
      obtain ⟨U,v,h,n,r,t⟩ := ih _ sub u (by omega)
      refine ⟨U,v,h,n,r,fun a ha => ?_⟩
      have ht := mem_erase.mp (t ha)
      have ia := (mem_insert.mp ht.2).resolve_left ht.1
      exact mem_erase.mpr ⟨fun hz => zi (hz ▸ ia),(mem_erase.mp (it ia)).2⟩
    by_cases q : z ∈ A
    · exact lift B A nb na dis.symm ((union_comm B A).trans cover)
        (fun b hb a ha e => no a ha b hb e.symm) (disjoint_left.mp dis q)
    exact lift A B na nb dis cover no q
def Good (G : SimpleGraph V) (S : Finset V) (k : ℕ) (x : V) : Prop :=
  ∀ y ∈ S, x ≠ y → ∃ Q : List V, PathOn G S x y Q ∧ (if 8 ≤ k then 8 else 4) ≤ Q.length
theorem many (hk : 5 ≤ k) (up : k ≤ 9) (st : strict G k S) (b : Bip G S s)
    (size : #S ≤ 8*k) :
    (∀ x ∈ S, Good G S k x) ∨
    (8*k ≤ #S+1 ∧ ∃ W ⊆ S, #(S \ W) ≤ 2 ∧ ∀ x ∈ W, Good G S k x) := by
  have start : (if 8 ≤ k then 8 else 4) ≤ k+2 := by
    rcases show 8 ≤ k ∨ k ≤ 7 by omega with high|low
    · rw [if_pos high]
      rcases show k=8 ∨ k=9 by omega with rfl|rfl <;> decide
    rw [if_neg (by omega)]
    omega
  by_cases nc : NoCut G S
  · left
    intro x hx y hy ne
    have pc : Piece G S S x := ⟨Subset.rfl,hx,fun _ _ _ _ h _ => h⟩
    obtain ⟨L,l,h⟩ := inPiece hk st pc nc hx hy ne
    exact ⟨L,⟨l.nd,l.inside,l.chain,l.head,l.stop⟩,start.trans h⟩
  right
  unfold NoCut at nc
  push Not at nc
  obtain ⟨z,hz,A,B,na,nb,dis,cover,no⟩ := nc
  have shrink (I J : Finset V) (ni : I.Nonempty) (e : I ∪ J = S.erase z)
      (block : ∀ i ∈ I, ∀ j ∈ J, ¬ G.Adj i j) :
      4*k ≤ #I+1 ∧ ∃ W ⊆ I, 4*k ≤ #W+1 ∧ ∀ x ∈ W, Good G S k x := by
    have t : Piece G S S z := ⟨Subset.rfl,hz,fun _ _ _ _ h _ => h⟩
    have pc := subpiece G t hz e block (Or.inr rfl)
    have iz : z ∉ I := by intro h;have := mem_union_left J h;rw [e] at this;simp at this
    have l := card_insert_of_notMem iz
    have non := card_pos.mpr ni
    obtain ⟨U,w,u,nc,big,sub⟩ := leaf pc (by omega)
    have le := large_or_odd G st u big (noOdd b u.1)
    rw [erase_insert iz] at sub
    have a := card_le_card sub
    rw [card_erase_of_mem u.2.1] at a
    refine ⟨by omega,U.erase w,sub,by rw [card_erase_of_mem u.2.1];omega,?_⟩
    intro x hx y hy ne
    obtain ⟨xw,xu⟩ := mem_erase.mp hx
    obtain ⟨Q,q,l⟩ := fromLeaf hk st b size u nc xu xw hy ne
    exact ⟨Q,q,start.trans l⟩
  obtain ⟨a,L,la,ll,lg⟩ := shrink A B na cover no
  obtain ⟨d,R,rb,rr,rg⟩ := shrink B A nb ((union_comm B A).trans cover)
    (fun i hi j hj e => no j hj i hi e.symm)
  have eq := congrArg Finset.card cover
  rw [card_union_of_disjoint dis,card_erase_of_mem hz] at eq
  have bound : L ∪ R ⊆ S :=
    (union_subset_union la rb).trans (by rw [cover]; exact erase_subset ..)
  refine ⟨by omega,L ∪ R,bound,?_,fun x hx => ?_⟩
  · rw [card_sdiff_of_subset bound,card_union_of_disjoint (dis.mono la rb)]
    omega
  exact (mem_union.mp hx).elim (lg x) (rg x)
end Leaf
end Erdos556.OddEarly
end

-- OddEarlyPrice
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour
open OddSmall.Low (Bip Stuck Outside)
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {P Q : List V} {s : V → Bool}
omit [DecidableRel G.Adj] in
theorem splice (s : Stuck G S x y P) (q : Outside G S P Q)
    {i j : Fin Q.length} {a b : Fin P.length} (lt : i.val < j.val)
    (eq : b.val + i.val = a.val + j.val)
    (u : G.Adj (Q.get i) (P.get a)) (v : G.Adj (Q.get j) (P.get b)) : False := by
  obtain ⟨np,ins,ch,start,stop⟩ := s.path
  have ab : a.val < b.val := by omega
  let A := P.take (a.val+1)
  let M := (Q.take (j.val+1)).drop i.val
  let D := P.drop b.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have mm : M ⊆ Q := fun _ t => List.mem_of_mem_take (List.mem_of_mem_drop t)
  have md : D ⊆ P := fun _ t => List.mem_of_mem_drop t
  have sep : ∀ z ∈ M, z ∉ P := fun z m n =>
    (mem_sdiff.mp (q.sub z (mm m))).2 (List.mem_toFinset.mpr n)
  have dis : A.Disjoint D := by
    intro z h k
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
    obtain ⟨j,hj,f⟩ := List.mem_iff_getElem.mp k
    unfold A at hi e
    unfold D at hj f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj np).mp (e.trans f.symm)
    rw [List.length_take] at hi
    omega
  have na : A.Nodup := np.sublist (List.take_sublist _ _)
  have nd : D.Nodup := np.sublist (List.drop_sublist _ _)
  have nm : M.Nodup := (q.nd.sublist (List.take_sublist _ _)).sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get a) := by simp [A,List.getLast?_take]
  have fm : M.head? = some (Q.get i) := by
    simp [M,List.head?_drop,show i.val < j.val+1 by omega]
  have lm : M.getLast? = some (Q.get j) := by
    simp [M,List.getLast?_drop,List.getLast?_take,show ¬j.val+1 ≤ i.val by omega]
  have fd : D.head? = some (P.get b) := by simp [D,List.head?_drop]
  have join : (A ++ M).IsChain G.Adj :=
    List.isChain_append.mpr ⟨ch.take _,(q.chain.take _).drop _,
      by simpa [la,fm] using u.symm⟩
  apply s.block
  refine ⟨(A ++ M) ++ D,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · apply (na.append nm (fun _ a m => sep _ m (ma a))).append nd
    intro z h k
    rcases List.mem_append.mp h with t|t
    · exact dis t k
    · exact sep _ t (md k)
  · intro z h
    rcases List.mem_append.mp h with t|t
    · rcases List.mem_append.mp t with m|m
      · exact ins _ (ma m)
      · exact (mem_sdiff.mp (q.sub z (mm m))).1
    · exact ins _ (md t)
  · exact List.isChain_append.mpr ⟨join,ch.drop _,
      by simpa [List.getLast?_append,lm,fd] using v⟩
  · simp [List.head?_append,A,List.head?_take,start]
  · simp [List.getLast?_append,D,List.getLast?_drop,stop,show ¬P.length ≤ b.val by omega]
  · simp only [A,M,D,List.length_append,List.length_take,List.length_drop]
    omega
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem parity (b : Bip G S s) (sub : ∀ z ∈ P, z ∈ S) (ch : P.IsChain G.Adj)
    {v : V} (hd : P.head? = some v) (i : Fin P.length) :
    s (P.get i) = s v ↔ i.val%2 = 0 := by
  obtain ⟨i,hi⟩ := i
  rw [List.get_eq_getElem]
  change s P[i] = s v ↔ i%2 = 0
  induction i with
  | zero =>
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hi] at hd
    rw [Option.some.inj hd]
    simp
  | succ i ih =>
    have e := b _ (sub _ (List.getElem_mem _)) _ (sub _ (List.getElem_mem _)) (ch.getElem i hi)
    specialize ih (by omega)
    revert e ih
    cases s P[i] <;> cases s P[i+1] <;> cases s v <;> simp <;> omega
private def disp {p r : ℕ} (i : Fin r) (j : Fin p) : ℕ := j.val + (r-1-i.val)
private theorem shifted (p : Stuck G S x y P) (b : Bip G S s) (q : Outside G S P Q)
    {z : V} (hd : Q.head? = some z) :
    2*(Q.map (d G P.toFinset)).sum +
      (if s x = s z then Q.length % 2 else (Q.length+1) % 2) ≤ P.length + Q.length := by
  let t := if s x = s z then Q.length % 2 else (Q.length+1) % 2
  let J := fun i : Fin Q.length =>
    univ.filter fun j : Fin P.length => G.Adj (Q.get i) (P.get j)
  let C := univ.sigma J
  have cnt (i : Fin Q.length) : #(J i) = d G P.toFinset (Q.get i) := by
    apply card_bij (fun j _ => P.get j)
    · intro j h
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (P.get_mem j),(mem_filter.mp h).2⟩
    · intro j _ k _ e
      exact List.nodup_iff_injective_get.mp p.path.1 e
    · intro w hw
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (mem_filter.mp hw).1)
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩,rfl⟩
  have size : #C = (Q.map (d G P.toFinset)).sum := by
    rw [show C = univ.sigma J from rfl,card_sigma,←List.sum_toFinset _ q.nd]
    apply sum_bij (fun i _ => Q.get i)
    · exact fun i _ => List.mem_toFinset.mpr (Q.get_mem i)
    · exact fun _ _ _ _ h => List.nodup_iff_injective_get.mp q.nd h
    · intro w hw
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hw)
      exact ⟨i,mem_univ _,rfl⟩
    · exact fun i _ => cnt i
  have even {i : Fin Q.length} {j : Fin P.length} (a : j ∈ J i) : disp i j % 2 = t := by
    obtain ⟨_,sub,ch,h,_⟩ := p.path
    have u := parity b sub ch h j
    have v := parity b (fun w hw => (mem_sdiff.mp (q.sub w hw)).1) q.chain hd i
    have e := b _ (mem_sdiff.mp (q.sub _ (Q.get_mem i))).1 _
      (sub _ (P.get_mem j)) (mem_filter.mp a).2
    unfold t disp
    revert u v e
    cases s (Q.get i) <;> cases s (P.get j) <;> cases s x <;> cases s z <;> simp <;> omega
  let r := (P.length + Q.length - t) / 2
  have lim : #C ≤ r := by
    rw [←card_range r]
    apply card_le_card_of_injOn (fun z => disp z.1 z.2 / 2)
    · rintro ⟨i,j⟩ m
      have h := even (i:=i) (j:=j) (mem_sigma.mp m).2
      apply mem_range.mpr
      change disp i j / 2 < r
      unfold r disp at *
      omega
    rintro ⟨i,j⟩ m ⟨k,l⟩ n eq
    have a : j ∈ J i := (mem_sigma.mp m).2
    have d : l ∈ J k := (mem_sigma.mp n).2
    have f := even a
    have g := even d
    change disp i j / 2 = disp k l / 2 at eq
    unfold disp at *
    rcases Nat.lt_trichotomy i.val k.val with lt|same|gt
    · exact False.elim (splice p q lt (by omega) (mem_filter.mp a).2 (mem_filter.mp d).2)
    · have h : j = l := Fin.ext (by omega)
      have i' : i = k := Fin.ext same
      subst i j
      rfl
    · exact False.elim (splice p q gt (by omega) (mem_filter.mp d).2 (mem_filter.mp a).2)
  have nz : 0 < Q.length := by cases Q <;> simp_all
  rw [size] at lim
  unfold r t at *
  split_ifs at * <;> omega
private def bonus (a : V → ℕ) (s : V → Bool) (x : V) (L : ℕ) (z : V) : ℕ :=
  if 0 < a z ∧ s z = s x then L%2 else 0
private theorem extra (p : Stuck G S x y P) (b : Bip G S s) (q : Outside G S P Q)
    {u v : V} (h : Q.head? = some u) (l : Q.getLast? = some v) :
    let a := d G P.toFinset
    2*(Q.map a).sum + 1 + bonus a s x P.length u + bonus a s x P.length v ≤
      P.length + P.length%2 + Q.length := by
  have base := p.budget b q
  dsimp only [bonus]
  by_cases even : P.length%2 = 0
  · simp only [even,ite_self] at *
    omega
  have nz : 0 < Q.length := by cases Q <;> simp_all
  have ends : s v = s u ↔ (Q.length-1)%2 = 0 := by
    have d := parity b (fun w hw => (mem_sdiff.mp (q.sub w hw)).1) q.chain h
      ⟨Q.length-1,by omega⟩
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),Option.some.injEq] at l
    simpa only [List.get_eq_getElem,l] using d
  have e := shifted p b q h
  by_cases same : s x = s u
  · rw [if_pos same] at e
    by_cases a : s v = s x
    · have := ends.mp (a.trans same)
      split_ifs <;> omega
    simp only [a,and_false,ite_false]
    split_ifs <;> omega
  rw [if_neg same] at e
  simp only [Ne.symm same,and_false,ite_false]
  by_cases a : s v = s x
  · have := mt ends.mpr (fun t => same (a.symm.trans t))
    split_ifs <;> omega
  simp only [a,and_false,ite_false]
  omega
section Price
open PPDC.Dual
private def rate (a z : V → ℕ) : Price V where
  b x := (↑(a x - 1 : ℕ) : ℤ) + z x
  e x y := (a x : ℤ) + a y - 1
  symm _ _ := by omega
omit [DecidableEq V] in
private theorem trim (a z : V → ℕ) (hx : a x = 0) (zx : z x = 0) (Q : List V) :
    value (rate a z) (x :: Q) ≤ value (rate a z) Q := by
  cases Q with
  | nil => simp [value,rate,hx,zx,term,links]
  | cons y Q =>
    unfold value
    rw [links,List.getLast?_cons_cons]
    simp only [term,List.head?_cons,Option.elim_some,rate,hx,zx]
    omega
omit [DecidableEq V] in
private theorem turn (a z : V → ℕ) (Q : List V) :
    value (rate a z) Q.reverse = value (rate a z) Q := by
  unfold value
  rw [List.head?_reverse,List.getLast?_reverse,links_reverse]
  omega
omit [DecidableEq V] in
private theorem linksCost (a z : V → ℕ) (Q : List V) :
    links (rate a z).e Q + (↑(Q.length-1 : ℕ) : ℤ) = links (pricing a).e Q := by
  induction Q with
  | nil => simp [links]
  | cons x Q ih =>
    cases Q with
    | nil => simp [links,term]
    | cons y Q =>
      rw [links,links.eq_2 (pricing a).e x (y :: Q)]
      simp only [List.length_cons,List.head?_cons,term,Option.elim_some] at *
      simp only [rate,pricing] at *
      omega
omit [DecidableEq V] in
private theorem endpointCost (a z : V → ℕ) (Q : List V) (h : Q.head? = some x)
    (l : Q.getLast? = some y) (hx : 0 < a x) (hy : 0 < a y) :
    value (rate a z) Q + Q.length + 1 = 2 * ((Q.map a).sum : ℤ) + z x + z y := by
  have pos : 0 < Q.length := by cases Q <;> simp_all
  rw [←value_pricing]
  unfold value
  rw [h,l]
  have e := linksCost a z Q
  simp only [term,Option.elim_some]
  simp only [rate,pricing] at *
  omega
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem priced (a z : V → ℕ) (L : ℕ) (minL : 2 ≤ L)
    (zeroBonus : ∀ x, a x = 0 → z x = 0)
    (bound : ∀ Q, List.Nodup Q → List.IsChain G.Adj Q →
      ∀ u v, Q.head? = some u → Q.getLast? = some v →
      2*(Q.map a).sum+1 + z u + z v ≤ L+L%2+Q.length) :
    capped (rate a z) G (L + (L%2 : ℕ) - 2) := by
  intro Q
  induction nn : Q.length using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    intro nd ch
    have peel {R : List V} (num : R.length = n) (nr : R.Nodup) (cr : R.IsChain G.Adj)
        {u : V} (start : R.head? = some u) (zero : a u = 0) :
        value (rate a z) R ≤ L + (L%2 : ℕ) - 2 := by
      obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp start
      exact (trim a z zero (zeroBonus u zero) R).trans (ih R.length (by simp at num; omega) R rfl
        (List.nodup_cons.mp nr).2 (List.isChain_cons.mp cr).2)
    by_cases ne : Q = []
    · simp [ne,value,links,term]; omega
    let u := Q.head ne
    let v := Q.getLast ne
    have f : Q.head? = some u := List.head?_eq_some_head ne
    have l : Q.getLast? = some v := List.getLast?_eq_some_getLast ne
    by_cases left : a u = 0
    · exact peel nn nd ch f left
    by_cases right : a v = 0
    · rw [←turn]
      exact peel (R:=Q.reverse) (by simpa using nn) (by simpa) (by simpa [List.isChain_reverse,adj_comm] using ch)
        (by simpa using l) right
    have c := endpointCost a z Q f l (by omega) (by omega)
    have d := bound Q nd ch u v f l
    omega
omit [DecidableEq V] in
private theorem score_eq [Fintype V] (a z : V → ℕ)
    (good : ∀ x y, G.Adj x y → 2 ≤ a x + a y) :
    score (rate a z) G =
      2 * ((∑ x, (a x - 1) * (G.degree x + 1) : ℕ) : ℤ) +
      ((∑ x, ∑ y, if G.Adj x y ∧ 0 < a x ∧ 0 < a y then 1 else 0 : ℕ) : ℤ) +
      2 * ((∑ x, z x : ℕ) : ℤ) := by
  let w := fun x => a x - 1
  have step (x y : V) :
      (if G.Adj x y then (rate a z).e x y else 0) =
      (if G.Adj x y then (pricing w).e x y else 0) +
        ((if G.Adj x y ∧ 0 < a x ∧ 0 < a y then 1 else 0 : ℕ) : ℤ) := by
    by_cases h : G.Adj x y
    · have := good x y h
      simp only [h,true_and,ite_true,pricing,w,rate]
      split <;> omega
    simp [h]
  have eq := score_pricing G w
  unfold score at eq ⊢
  simp only [step,sum_add_distrib,←Nat.cast_sum]
  have v : (∑ x, 2 * (rate a z).b x) =
      (∑ x, 2 * (pricing w).b x) + 2 * ((∑ x, z x : ℕ) : ℤ) := by
    simp only [rate,pricing,w,mul_add,sum_add_distrib,←mul_sum,←Nat.cast_sum]
  rw [v]
  unfold w at *
  omega
end Price
section Charge
open PPDC.Dual
private theorem priceBound {U : Finset V} (a z : V → ℕ) {L : ℕ} (lo : 2 ≤ L)
    (zero : ∀ u, a u = 0 → z u = 0)
    (bound : ∀ Q : List V, (∀ z ∈ Q, z ∈ U) → Q.Nodup → Q.IsChain G.Adj →
      ∀ u v, Q.head? = some u → Q.getLast? = some v →
      2*(Q.map a).sum + 1 + z u + z v ≤ L + L%2 + Q.length) :
    (∑ x ∈ U, (a x-1)*(d G U x+1)) + edges G (U.filter fun x => 0 < a x) +
      (∑ u ∈ U, z u) ≤
      ((L-1)/2) * #U := by
  let H := (retained G a).induce (U : Set V)
  let w := fun x : ↥U => a x.val
  have good : ∀ x y, H.Adj x y → 2 ≤ w x + w y := fun _ _ h => h.2
  let r := fun u : ↥U => z u.val
  have cap := priced (G:=H) w r L lo (fun u => zero u.val) (by
    intro Q nd ch u v hd tl
    have h := bound (Q.map Subtype.val)
      (by intro z hz; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hz; exact u.property)
      (nd.map Subtype.val_injective)
      ((List.isChain_map _).mpr (ch.imp (fun {_ _} e => e.1)))
      u.val v.val (by rw [List.head?_map,hd]; rfl) (by rw [List.getLast?_map,tl]; rfl)
    simpa [w,r,Function.comp_def] using h)
  have charge := dual_bound (rate w r) H _ cap
  rw [score_eq w r good,Fintype.card_coe] at charge
  let W := U.filter fun z => 0 < a z
  have row (x : ↥U) :
      (∑ y, if H.Adj x y ∧ 0 < w x ∧ 0 < w y then 1 else 0 : ℕ) =
      if 0 < a x.val then d G W x.val else 0 := by
    have aux : (∑ y, if H.Adj x y ∧ 0 < w x ∧ 0 < w y then 1 else 0 : ℕ) =
        ∑ y ∈ U, if (G.Adj x.val y ∧ 0 < a x.val ∧ 0 < a y) then 1 else 0 := by
      rw [←sum_coe_sort U]
      refine sum_congr rfl (fun y _ => ?_)
      apply if_congr _ rfl rfl
      change ((G.Adj x.val y.val ∧ 2 ≤ a x.val + a y.val) ∧ 0 < a x.val ∧ 0 < a y.val) ↔ _
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,by omega⟩,t.2⟩⟩
    rw [aux]
    by_cases h : 0 < a x.val
    · simp only [h,true_and,ite_true]
      unfold W d N
      rw [filter_filter,card_filter]
      simp only [and_comm]
    simp [h]
  have row2 (x : ↥U) :
      (w x-1)*(H.degree x+1) = (a x.val-1)*(d G U x.val+1) := by
    by_cases large : 2 ≤ a x.val
    · have e : d (retained G a) U x.val = d G U x.val := by
        unfold d
        congr 1
        ext y
        simp only [N,mem_filter]
        exact ⟨fun t => ⟨t.1,t.2.1⟩,fun t => ⟨t.1,t.2,by omega⟩⟩
      unfold w H
      rw [EvenCore.degree_in,e]
    simp [w,show a x.val - 1 = 0 by omega]
  erw [sum_congr (s₁:=univ) rfl (fun x _ => row x)] at charge
  simp only [row2] at charge
  rw [sum_coe_sort U (fun x => (a x-1)*(d G U x+1)),
    sum_coe_sort U (fun x => if 0 < a x then d G W x else 0),←sum_filter,hand] at charge
  have rs : ∑ u, r u = ∑ u ∈ U, z u := sum_coe_sort U z
  rw [rs] at charge
  have ar : (L : ℤ) + ↑(L%2) - 2 = 2 * (↑((L-1)/2 : ℕ) : ℤ) := by omega
  rw [ar,mul_assoc,←Nat.cast_mul] at charge
  omega
end Charge
theorem price (p : Stuck G S x y P) (b : Bip G S s) (lo : 4 ≤ P.length) :
    let U := S \ P.toFinset
    let a := d G P.toFinset
    let W := U.filter fun z => 0 < a z
    (∑ z ∈ U, (a z-1)*(d G U z+1)) + edges G W +
      P.length%2 * #(W.filter fun z => s z = s x) ≤ ((P.length-1)/2) * #U := by
  let U := S \ P.toFinset
  let a := d G P.toFinset
  let z := bonus a s x P.length
  have pay := priceBound (G:=G) (U:=U) a z (L:=P.length) (by omega)
    (fun u h => by simp [z,bonus,h])
    (fun Q sub nd ch _ _ h l => extra p b ⟨sub,nd,ch⟩ h l)
  have credits : ∑ u ∈ U, z u = P.length%2 * #((U.filter fun u => 0 < a u).filter fun u =>
      s u = s x) := by
    unfold z bonus
    rw [filter_filter,← sum_filter,sum_const,smul_eq_mul,mul_comm]
  rw [credits] at pay
  exact pay
end Erdos556.OddEarly
end

-- OddEarlySeed
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddSmall.Low Repair.TwoColour
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {s : V → Bool} {k ℓ : Nat} {P : List V}
structure Seed (G : SimpleGraph V) (S : Finset V) (x y : V) (ℓ : Nat) (P : List V) : Prop where
  path : PathOn G S x y P
  long : ℓ ≤ P.length
  least : ∀ R : List V, PathOn G S x y R → ℓ ≤ R.length → P.length ≤ R.length
namespace Seed
omit [DecidableRel G.Adj] [DecidableEq V] in
theorem cut (p : Seed G S x y ℓ P) {i j : Fin P.length} (lt : i.val < j.val)
    {R : List V} (nd : R.Nodup) (sub : ∀ z ∈ R, z ∈ S)
    (out : ∀ z ∈ R, z ∉ P) (ch : R.IsChain G.Adj)
    (a : ∀ z ∈ R.head?, G.Adj (P.get i) z) (b : ∀ z ∈ R.getLast?, G.Adj z (P.get j))
    (direct : R = [] → G.Adj (P.get i) (P.get j)) :
    j.val ≤ i.val+1+R.length ∨ P.length+R.length+2 ≤ j.val-i.val+ℓ := by
  obtain ⟨np,ins,path,head,last⟩ := p.path
  let A := P.take (i.val+1)
  let B := P.drop j.val
  have ma : A ⊆ P := fun _ t => List.mem_of_mem_take t
  have mb : B ⊆ P := fun _ t => List.mem_of_mem_drop t
  have dis : A.Disjoint B := by
    intro z h k
    obtain ⟨u,hu,e⟩ := List.mem_iff_getElem.mp h
    obtain ⟨v,hv,f⟩ := List.mem_iff_getElem.mp k
    unfold A at hu e
    unfold B at hv f
    rw [List.getElem_take] at e
    rw [List.getElem_drop] at f
    have t := (List.getElem_inj np).mp (e.trans f.symm)
    rw [List.length_take] at hu
    omega
  have na : A.Nodup := np.sublist (List.take_sublist _ _)
  have nb : B.Nodup := np.sublist (List.drop_sublist _ _)
  have la : A.getLast? = some (P.get i) := by simp [A,List.getLast?_take]
  have fb : B.head? = some (P.get j) := by simp [B,List.head?_drop]
  have link : (A ++ R).IsChain G.Adj :=
    List.isChain_append.mpr ⟨path.take _,ch,by simpa [la] using a⟩
  have way : PathOn G S x y (A ++ R ++ B) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · apply (na.append nd (fun _ h k => out _ k (ma h))).append nb
      intro z h k
      rcases List.mem_append.mp h with t|t
      · exact dis t k
      · exact out _ t (mb k)
    · intro z hz
      rcases List.mem_append.mp hz with t|t
      · rcases List.mem_append.mp t with h|h
        · exact ins _ (ma h)
        · exact sub _ h
      · exact ins _ (mb t)
    · refine List.isChain_append.mpr ⟨link,path.drop _,?_⟩
      by_cases h : R = []
      · simpa [h,la,fb] using direct h
      simpa [List.getLast?_append_of_ne_nil _ h,fb] using b
    · simp [List.head?_append,A,List.head?_take,head]
    · simp [List.getLast?_append,B,List.getLast?_drop,last,show ¬P.length ≤ j.val by omega]
  have l := p.least _ way
  simp only [A,B,List.length_append,List.length_take,List.length_drop] at l
  omega
private def slots (ℓ b : ℕ) :=
  ((range (ℓ-2)) ×ˢ (range (ℓ-2))).filter fun z => z.1 + z.2 + 3 ≤ ℓ ∧ (z.1 + z.2) % 2 = b
private def limit (ℓ L : ℕ) :=
  if ℓ=4 then 2 else if L%2=0 then 9 else 12
private theorem slotsBound {L : ℕ} (cut : ℓ=4 ∨ ℓ=8) : #(slots ℓ (L%2)) ≤ limit ℓ L := by
  have r : L%2 = 0 ∨ L%2 = 1 := by omega
  unfold limit
  rcases cut with rfl|rfl <;> rcases r with h|h <;> rw [h] <;> decide +kernel
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem odd (p : Seed G S x y ℓ P) (b : Bip G S s)
    {i j : Fin P.length} (e : G.Adj (P.get i) (P.get j)) : i.val%2 ≠ j.val%2 := by
  obtain ⟨_,sub,ch,f,_⟩ := p.path
  have u := Erdos556.OddSmall.Low.rangeParity b sub ch f i
  have v := Erdos556.OddSmall.Low.rangeParity b sub ch f j
  have h := b _ (sub _ (P.get_mem _)) _ (sub _ (P.get_mem _)) e
  revert h u v
  cases s (P.get i) <;> cases s (P.get j) <;> cases s x <;> simp <;> omega
private theorem internal (p : Seed G S x y ℓ P) (b : Bip G S s) (cut : ℓ=4 ∨ ℓ=8) :
    edges G P.toFinset ≤ P.length-1+limit ℓ P.length ∧
    (ℓ=4 → P.length=11 → edges G P.toFinset=12 →
      ∀ i j : Fin P.length, i.val=1 → j.val=10 → G.Adj (P.get i) (P.get j)) := by
  let f := fun i : ℕ => P[i]?.getD x
  have fv (i : Fin P.length) : f i.val = P.get i := by simp [f]
  let A := (range (P.length-1)).image fun i => (f i, f (i+1))
  let B := (slots ℓ (P.length%2)).image fun z => (f z.1,f (P.length-1-z.2))
  let D := A ∪ B
  have front {i j : Fin P.length} (lt : i.val < j.val) (e : G.Adj (P.get i) (P.get j)) :
      (P.get i,P.get j) ∈ D := by
    have cap := p.cut lt (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (fun _ => e)
    simp only [List.length_nil,Nat.add_zero] at cap
    rcases cap with le|far
    · apply mem_union_left
      exact mem_image.mpr ⟨i.val,mem_range.mpr (by omega),by simp only [show i.val+1=j.val by omega,fv]⟩
    have o := p.odd b e
    apply mem_union_right
    refine mem_image.mpr ⟨(i.val,P.length-1-j.val),?_,?_⟩
    · simp only [slots,mem_filter,mem_product,mem_range]
      omega
    · simp only [show P.length-1-(P.length-1-j.val) = j.val by omega,fv]
  let C := P.toFinset
  let E := (C ×ˢ C).filter fun z => G.Adj z.1 z.2
  have count : #E = 2*edges G C := by
    rw [←hand]
    unfold E
    rw [card_filter,sum_product]
    simp only [d,N,card_filter]
  have sub : E ⊆ D ∪ D.image Prod.swap := by
    rintro ⟨u,v⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨l,r⟩ := mem_product.mp m
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp l)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp r)
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · exact mem_union_left _ (front lt e)
    · have := Fin.ext eq
      subst i
      exact absurd rfl e.ne
    exact mem_union_right _ (mem_image.mpr ⟨_,front gt e.symm,rfl⟩)
  have ac : #A ≤ P.length-1 := card_image_le.trans (card_range _).le
  have bc : #B ≤ limit ℓ P.length := card_image_le.trans (slotsBound cut)
  have dc : #D ≤ #A + #B := card_union_le ..
  have ec := (card_le_card sub).trans (card_union_le ..)
  have ic : #(D.image Prod.swap) ≤ #D := card_image_le
  constructor
  · change edges G C ≤ _
    omega
  intro e v s i j hi hj
  change edges G C = 12 at s
  have eq : E = D ∪ D.image Prod.swap := by
    apply eq_of_subset_of_card_le sub
    have z := card_union_le D (D.image Prod.swap)
    rw [limit,if_pos e] at bc
    omega
  have m : (P.get i,P.get j) ∈ E := by
    rw [eq]
    refine mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨(i.val,0),?_,?_⟩))
    · simp [slots,e,v,hi]
    simp only [fv,show P.length-1-0=j.val by omega]
  exact (mem_filter.mp m).2
private theorem window (p : Seed G S x y ℓ P) (b : Bip G S s) (cut : ℓ=4 ∨ ℓ=8) (long : 11 ≤ P.length)
    {z : V} (hz : z ∈ S \ P.toFinset) :
    d G (P.take (P.length-(ℓ-5))).toFinset z ≤ 2 := by
  let T := P.take (P.length-(ℓ-5))
  let C := N G T.toFinset z
  have pos (v : V) (hv : v ∈ C) : ∃ i : Fin P.length, i.val < P.length-(ℓ-5) ∧ P.get i = v := by
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (mem_filter.mp hv).1)
    unfold T at hi e
    rw [List.length_take] at hi
    rw [List.getElem_take] at e
    exact ⟨⟨i,by omega⟩,by simp;omega,e⟩
  have space {i j : Fin P.length} (a : P.get i ∈ C) (d : P.get j ∈ C) (lt : i.val < j.val) :
      j.val = i.val+2 ∨ P.length+3 ≤ j.val-i.val+ℓ := by
    obtain ⟨zs,out⟩ := mem_sdiff.mp hz
    have nz : z ∉ P := fun h => out (List.mem_toFinset.mpr h)
    have za : G.Adj z (P.get i) := (mem_filter.mp a).2
    have zd : G.Adj z (P.get j) := (mem_filter.mp d).2
    have cap := p.cut lt (R:=[z]) (by simp) (by simp [zs]) (by simp [nz]) (by simp)
      (by simpa using za.symm) (by simpa using zd) (by simp)
    have adj : j.val ≠ i.val+1 := by
      intro eq
      obtain ⟨_,sub,ch,_,_⟩ := p.path
      have ed : G.Adj (P.get i) (P.get j) := by
        simpa only [List.get_eq_getElem,←eq] using ch.getElem i.val (by omega)
      have mi := sub _ (P.get_mem i)
      have mj := sub _ (P.get_mem j)
      have u := b _ zs _ mi za
      have v := b _ zs _ mj zd
      have w := b _ mi _ mj ed
      revert u v w
      cases s z <;> cases s (P.get i) <;> cases s (P.get j) <;> simp
    simp only [List.length_cons,List.length_nil] at cap
    omega
  change #C ≤ 2
  by_cases h : C.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  let J := univ.filter fun i : Fin P.length => P.get i ∈ C ∧ i.val < P.length-(ℓ-5)
  have hj : J.Nonempty := by
    obtain ⟨u,m⟩ := h
    obtain ⟨i,hi,rfl⟩ := pos _ m
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,m,hi⟩⟩
  obtain ⟨i,mi,min⟩ := exists_min_image J Fin.val hj
  have ci := (mem_filter.mp mi).2.1
  have rest : #(C.erase (P.get i)) ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨vj,vp⟩ := mem_erase.mp hv
    obtain ⟨wj,wp⟩ := mem_erase.mp hw
    obtain ⟨j,jb,rfl⟩ := pos _ vp
    obtain ⟨k,kb,rfl⟩ := pos _ wp
    have ij : i.val < j.val := lt_of_le_of_ne (min j (mem_filter.mpr ⟨mem_univ _,vp,jb⟩))
      (fun e => vj (congrArg P.get (Fin.ext e.symm)))
    have ik : i.val < k.val := lt_of_le_of_ne (min k (mem_filter.mpr ⟨mem_univ _,wp,kb⟩))
      (fun e => wj (congrArg P.get (Fin.ext e.symm)))
    have a := space ci vp ij
    have d := space ci wp ik
    rcases Nat.lt_trichotomy j.val k.val with lt|e|gt
    · have := space vp wp lt; omega
    · exact congrArg P.get (Fin.ext e)
    · have := space wp vp gt; omega
  have := card_erase_add_one ci
  omega
private theorem charge (p : Seed G S x y ℓ P) (b : Bip G S s) (st : strict G k S)
    (cut : ℓ=4 ∨ ℓ=8) (long : 11 ≤ P.length) :
    k*(P.length-(ℓ-5)) < P.length-1+limit ℓ P.length + 2*(#S-P.length) := by
  let C := P.toFinset
  let W := (P.take (P.length-(ℓ-5))).toFinset
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have wc : W ⊆ C := fun z hz =>
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hz))
  have ws : #W = P.length-(ℓ-5) := by
    unfold W
    rw [List.toFinset_card_of_nodup (p.path.1.sublist (List.take_sublist _ _)),List.length_take]
    omega
  have ext : (∑ z ∈ S \ C, d G W z) ≤ 2*(#S-P.length) := by
    have h := sum_le_sum (s:=S \ C) fun z hz => p.window b cut long hz
    have eq : #C = P.length := List.toFinset_card_of_nodup p.path.1
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset cs,eq,Nat.mul_comm] at h
    exact h
  have a := Erdos556.OddSmall.Low.Initial.costRange st cs wc (by omega)
  have e : edges G C ≤ _ := (p.internal b cut).1
  rw [ws] at a
  omega
private theorem saturate (p : Seed G S x y 4 P) (b : Bip G S s)
    (st : strict G 5 S) (n : #S ≤ 33) (l : P.length=11) :
    edges G P.toFinset = 12 ∧ ∀ z ∈ S \ P.toFinset, d G P.toFinset z = 2 := by
  let C := P.toFinset
  let U := S \ C
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have eq : #C = 11 := (List.toFinset_card_of_nodup p.path.1).trans l
  have us : #U ≤ 22 := by
    unfold U;rw [card_sdiff_of_subset cs,eq];omega
  have low (z : V) (hz : z ∈ U) : d G C z ≤ 2 := by
    simpa only [show 4-5=0 by decide,Nat.sub_zero,List.take_length] using
      p.window b (Or.inl rfl) l.ge hz
  have ext := sum_le_sum low
  rw [sum_const,smul_eq_mul] at ext
  have a := Erdos556.OddSmall.Low.Initial.costRange st cs (Subset.refl C) (by omega)
  have e : edges G C ≤ 12 := by
    have t := (p.internal b (Or.inl rfl)).1
    rw [l] at t
    exact t
  change edges G C = 12 ∧ ∀ z ∈ U, d G C z = 2
  change 5 * #C + _ < _ + ∑ z ∈ U, d G C z at a
  refine ⟨by omega,?_⟩
  intro z hz
  have x := low z hz
  have t := sum_le_sum (s:=U.erase z) fun w hw => low w (mem_erase.mp hw).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem hz] at t
  have r := sum_erase_add _ (d G C) hz
  omega
private theorem eleven (p : Seed G S x y 4 P) (b : Bip G S s)
    (st : strict G 5 S) (n : #S ≤ 33) (l : P.length=11) : False := by
  let i : Fin P.length := ⟨0,by omega⟩
  let j : Fin P.length := ⟨1,by omega⟩
  let r : Fin P.length := ⟨2,by omega⟩
  let t : Fin P.length := ⟨10,by omega⟩
  have iv : i.val = 0 := rfl
  have jv : j.val = 1 := rfl
  have rv : r.val = 2 := rfl
  have tv : t.val = 10 := rfl
  have ins (a : Fin P.length) : P.get a ∈ S := p.path.2.1 _ (P.get_mem a)
  have inj : Function.Injective P.get := fun _ _ => p.path.1.get_inj_iff.mp
  obtain ⟨e,all⟩ := p.saturate b st n l
  have chord := (p.internal b (Or.inl rfl)).2 rfl l e j t jv tv
  let C := P.toFinset
  let U := S \ C
  have cs : C ⊆ S := fun z hz => p.path.2.1 _ (List.mem_toFinset.mp hz)
  have off (z) (hz : z ∈ U) : z ∉ P := fun m => (mem_sdiff.mp hz).2 (List.mem_toFinset.mpr m)
  have ext (a) (ha : a ∈ S) (lo : d G C a ≤ 5) : ∃ z ∈ U, G.Adj a z := by
    have h := strict_degree G st a ha
    rw [split_d G cs] at h
    have pos : 0 < #(N G U a) := by change 0 < d G (S \ C) a;omega
    obtain ⟨z,hz⟩ := card_pos.mp pos
    exact ⟨z,mem_filter.mp hz⟩
  have few : d G C (P.get i) ≤ 5 := by
    let u : Fin P.length := ⟨9,by omega⟩
    have uv : u.val=9 := rfl
    have sub : N G C (P.get i) ⊆ {P.get j,P.get u,P.get t} := by
      intro v hv
      obtain ⟨m,ed⟩ := mem_filter.mp hv
      obtain ⟨a,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp m)
      have ne := ed.ne
      have lt : i.val < a.val := by
        by_contra! h; exact ne (congrArg P.get (Fin.ext (by omega)))
      have ch := p.cut lt (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (fun _ => ed)
      simp only [List.length_nil] at ch
      rcases show a=j ∨ a=u ∨ a=t by
        have : a.val=j.val ∨ a.val=u.val ∨ a.val=t.val := by omega
        exact this.imp Fin.ext (fun h => h.imp Fin.ext Fin.ext) with rfl|rfl|rfl <;> simp
    have z := card_insert_le (P.get j) {P.get u,P.get t}
    have h := card_insert_le (P.get u) {P.get t}
    rw [card_singleton] at h
    exact (card_le_card sub).trans (by omega)
  obtain ⟨z,hz,iz⟩ := ext _ (ins i) few
  have nz := off z hz
  have zs := (mem_sdiff.mp hz).1
  have two : #({P.get i} : Finset V) < #(N G C z) := by
    rw [card_singleton];change 1 < d G P.toFinset z;rw [all z hz];decide
  obtain ⟨a,ha,miss⟩ := exists_mem_notMem_of_card_lt_card two
  obtain ⟨ma,za⟩ := mem_filter.mp ha
  obtain ⟨h,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp ma)
  have lt : i.val < h.val := by
    by_contra! small
    exact miss (mem_singleton.mpr (congrArg P.get (Fin.ext (by omega))))
  have cap := p.cut lt (R:=[z]) (by simp) (by simp [zs]) (by simp [nz]) (by simp)
    (by simpa using iz) (by simpa using za) (by simp)
  simp only [List.length_cons,List.length_nil] at cap
  have same : s (P.get h) = s (P.get i) := by
    have x := b _ zs _ (ins i) iz.symm
    have y := b _ zs _ (ins h) za
    revert x y
    cases s z <;> cases s (P.get h) <;> cases s (P.get i) <;> simp
  have ev : h.val%2 = 0 := by
    have a := Erdos556.OddSmall.Low.rangeParity b p.path.2.1 p.path.2.2.1 p.path.2.2.2.1
    exact (a h).mp (same.trans ((a i).mpr (by omega)))
  by_cases close : h.val = 2
  · have hr : h = r := Fin.ext close
    subst h
    have e₁ : G.Adj (P.get j) (P.get r) := p.path.2.2.1.getElem 1 (by omega)
    have hd : P.get i = x := by
      have a := p.path.2.2.2.1
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at a
      exact Option.some.inj a
    have tl : P.get t = y := by
      have a := p.path.2.2.2.2
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at a
      exact (congrArg P.get (show t=⟨P.length-1,by omega⟩ from Fin.ext (by simp;omega))).trans
        (Option.some.inj a)
    have out (a : Fin P.length) : z ≠ P.get a := fun e => nz (e ▸ P.get_mem a)
    have nd : [P.get i,z,P.get r,P.get j,P.get t].Nodup := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
        inj.eq_iff,not_false_eq_true]
      have ne (a b : Fin P.length) (h : a.val ≠ b.val) : a ≠ b := fun e => h (congrArg Fin.val e)
      grind
    have small := p.least [P.get i,z,P.get r,P.get j,P.get t]
      ⟨nd,by
        intro u hu
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
        rcases hu with rfl|rfl|rfl|rfl|rfl <;> first | exact zs | exact ins _
      ,by
        simp only [List.isChain_cons_cons]
        exact ⟨iz,za,e₁.symm,chord,by simp⟩
      ,congrArg some hd,congrArg some tl⟩ (by simp)
    simp [l] at small
  have ht : h = t := Fin.ext (by omega)
  subst h
  obtain ⟨w,hw,zw⟩ := ext z zs (by change d G P.toFinset z ≤ 5;rw [all z hz];decide)
  have nw := off w hw
  have ws := (mem_sdiff.mp hw).1
  have ww : 0 < #(N G P.toFinset w) := by change 0 < d G P.toFinset w;rw [all w hw];decide
  obtain ⟨v,m⟩ := card_pos.mp ww
  obtain ⟨mv,wv⟩ := mem_filter.mp m
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp mv)
  by_cases far : 4 ≤ a.val
  · have f := p.cut (i:=i) (j:=a) (by omega) (R:=[z,w]) (by simp [zw.ne])
      (by simp [zs,ws]) (by simp [nz,nw]) (by simp [zw])
      (by simpa using iz) (by simpa using wv) (by simp)
    simp only [List.length_cons,List.length_nil] at f
    omega
  have f := p.cut (i:=a) (j:=t) (by omega) (R:=[w,z]) (by simp [zw.ne.symm])
    (by simp [zs,ws]) (by simp [nz,nw]) (by simp [zw.symm])
    (by simpa using wv.symm) (by simpa using za) (by simp)
  simp only [List.length_cons,List.length_nil] at f
  omega
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem even (p : Seed G S x y ℓ P) (b : Bip G S s) (d : s x ≠ s y) :
    P.length % 2 = 0 := by
  obtain ⟨_,sub,ch,hd,last⟩ := p.path
  have pos : 0 < P.length := by
    cases P with
    | nil => simp at hd
    | cons => simp
  have pr := Erdos556.OddSmall.Low.rangeParity b sub ch hd ⟨P.length-1,by omega⟩
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at last
  simp only [List.get_eq_getElem,last] at pr
  have t := mt pr.mpr (Ne.symm d)
  omega
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem leastSeed (start : ∃ Q : List V, PathOn G S x y Q ∧ ℓ ≤ Q.length) :
    ∃ P, Seed G S x y ℓ P := by
  classical
  let good := fun n => ∃ P, PathOn G S x y P ∧ ℓ ≤ P.length ∧ P.length=n
  have ex : ∃ n, good n := by obtain ⟨Q,q,l⟩ := start; exact ⟨_,Q,q,l,rfl⟩
  obtain ⟨P,pp,len,e⟩ := Nat.find_spec ex
  refine ⟨P,pp,len,?_⟩
  intro R path large
  rw [e]
  exact Nat.find_min' ex ⟨R,path,large,rfl⟩
end Seed
theorem shortSeed (b : Bip G S s) (st : strict G k S)
    (cases : (8 ≤ k ∧ k ≤ 9 ∧ ℓ=8 ∧ (#S ≤ 7*k+1 ∨ #S ≤ 8*k ∧ s x ≠ s y)) ∨
      (5 ≤ k ∧ k ≤ 9 ∧ #S ≤ 8*k-7 ∧ ℓ=4))
    (start : ∃ Q : List V, PathOn G S x y Q ∧ ℓ ≤ Q.length) :
    ∃ P : List V, PathOn G S x y P ∧ ℓ ≤ P.length ∧ P.length ≤ 2*k := by
  obtain ⟨P,p⟩ := Seed.leastSeed start
  refine ⟨P,p.path,p.long,?_⟩
  by_contra! long
  have pay := p.charge b st (by omega) (by omega)
  unfold Seed.limit at pay
  rcases cases with ⟨lo,hi,rfl,h⟩|⟨lo,hi,sz,rfl⟩
  · have par : #S ≤ 7*k+1 ∨ #S ≤ 8*k ∧ P.length%2=0 :=
      h.imp_right (fun d => ⟨d.1,p.even b d.2⟩)
    rcases show k=8 ∨ k=9 by omega with rfl|rfl <;>
      simp only [show ¬8=4 by decide,ite_false] at pay <;> split at pay <;> omega
  rw [if_pos rfl] at pay
  rcases show k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 by omega with rfl|rfl|rfl|rfl|rfl
  · exact p.eleven b st (by omega) (by omega)
  all_goals omega
theorem shortSeedTight (b : Bip G S s) (st : strict G k S)
    (hk : 8 ≤ k) (up : k ≤ 9) (size : #S ≤ 6*k)
    (start : ∃ Q : List V, PathOn G S x y Q ∧ 4 ≤ Q.length) :
    ∃ P : List V, PathOn G S x y P ∧ 4 ≤ P.length ∧ P.length ≤ 2*k-4 := by
  obtain ⟨P,p⟩ := Seed.leastSeed start
  refine ⟨P,p.path,p.long,?_⟩
  by_contra! long
  have pay := p.charge b st (Or.inl rfl) (by omega)
  rw [Seed.limit,if_pos rfl] at pay
  rcases show k=8 ∨ k=9 by omega with rfl|rfl <;> omega
end Erdos556.OddEarly
end

-- OddEarlyPaths
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral Repair.TwoColour OddSmall Low
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y z u v : V} {P : List V} {s : V → Bool} {k : ℕ}
namespace Lift
def side (s : V → Bool) (T : Finset V) (b : Bool) := T.filter fun x => s x = b
def quota (L : ℕ) (a b : Bool) := L/2 + if a=b then L%2 else 0
def need (k L : ℕ) (a b : Bool) := k+1-quota L a b
theorem apart (s : V → Bool) (U : Finset V) (b : Bool) :
    Disjoint (side s U b) (side s U (!b)) ∧ side s U b ∪ side s U (!b) = U := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro z h g
    have e := (mem_filter.mp h).2.symm.trans (mem_filter.mp g).2
    cases b <;> simp at e
  ext z;cases b <;> cases e : s z <;> simp [side,e]
structure Data (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (s : V → Bool)
    (k : ℕ) (x y : V) (P : List V) : Prop where
  stuck : Stuck G S x y P
  bip : Bip G S s
  st : strict G k S
  lo : 4 ≤ P.length
  hi : P.length+2 ≤ 2*k
  cap : ∀ b, #(side s S b) ≤ 4*k
def active (G : SimpleGraph V) [DecidableRel G.Adj] (S C : Finset V) :=
  (S \ C).filter fun z => 0 < d G C z
namespace Data
variable (p : Data G S s k x y P)
include p
theorem sub : P.toFinset ⊆ S := fun _ h => p.stuck.path.2.1 _ (List.mem_toFinset.mp h)
omit [DecidableEq V] in
theorem atIndex (i : Fin P.length) :
    s (P.get i)=s x ↔ i.val%2=0 :=
  parity p.bip p.stuck.path.2.1 p.stuck.path.2.2.1 p.stuck.path.2.2.2.1 i
theorem lower (w : Bool) :
    quota P.length (s x) w ≤ #(side s P.toFinset w) := by
  let t := if s x = w then 0 else 1
  let i := fun j : ℕ => if h : 2*j+t < P.length then P[2*j+t] else x
  have gi (j : ℕ) (hj : j ∈ range (quota P.length (s x) w)) : 2*j+t < P.length := by
    rw [mem_range] at hj
    unfold quota at hj;unfold t;split_ifs at hj ⊢ <;> omega
  rw [←card_range (quota P.length (s x) w)]
  apply card_le_card_of_injOn i
  · intro j hj
    have h := p.atIndex ⟨2*j+t,gi j hj⟩
    unfold i
    rw [dif_pos (gi j hj)]
    refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),?_⟩
    simp only [List.get_eq_getElem] at h
    by_cases he : s x = w
    · rw [←he]
      exact h.mpr (by simp [t,he])
    have n := mt h.mp (by simp [t,he])
    revert n he
    cases s x <;> cases w <;> simp
  intro u hu v hv e
  unfold i at e
  rw [dif_pos (gi u hu),dif_pos (gi v hv)] at e
  exact (show u=v by have := p.stuck.path.1.getElem_inj_iff.mp e;omega)
theorem upper (w : Bool) : #(side s P.toFinset w) ≤ quota P.length (s x) w := by
  obtain ⟨d,e⟩ := apart s P.toFinset w
  have l := card_union_of_disjoint d
  rw [e,List.toFinset_card_of_nodup p.stuck.path.1] at l
  have a := p.lower (!w)
  unfold quota at *
  cases w <;> cases hx : s x <;> simp [hx] at a l ⊢ <;> omega
theorem room (b : Bool) : #(side s (S \ P.toFinset) b) + quota P.length (s x) b ≤ 4*k := by
  have u : side s (S \ P.toFinset) b ∪ side s P.toFinset b ⊆ side s S b := by
    unfold side;rw [←filter_union,sdiff_union_of_subset p.sub]
  have a : Disjoint (side s (S \ P.toFinset) b) (side s P.toFinset b) :=
    sdiff_disjoint.mono (filter_subset ..) (filter_subset ..)
  have q := (card_le_card u).trans (p.cap b)
  rw [card_union_of_disjoint a] at q
  exact le_trans (Nat.add_le_add_left (p.lower b) _) q
theorem neighbours (m : z ∈ S) (b : Bool) (lz : s z= !b) :
    d G P.toFinset z ≤ quota P.length (s x) b := by
  apply le_trans _ (p.upper b)
  apply card_le_card
  intro j mj
  obtain ⟨h,e⟩ := mem_filter.mp mj
  have r := p.bip _ m _ (p.sub h) e
  rw [lz] at r
  refine mem_filter.mpr ⟨h,?_⟩
  revert r;cases b <;> cases s j <;> simp
theorem supply {b : Bool} (i : Fin P.length) (si : s (P.get i)= !b) :
    need k P.length (s x) b ≤ d G (side s (active G S P.toFinset) b) (P.get i) := by
  have m : P.get i ∈ P.toFinset := List.mem_toFinset.mpr (P.get_mem _)
  have a := p.neighbours (p.sub m) b si
  have t := strict_degree G p.st (P.get i) (p.sub m)
  rw [split_d G p.sub] at t
  have le : need k P.length (s x) b ≤ d G (S \ P.toFinset) (P.get i) := by
    unfold need;omega
  apply le.trans
  apply card_le_card
  intro y my
  obtain ⟨u,h⟩ := mem_filter.mp my
  have r := p.bip _ (p.sub m) _ (mem_sdiff.mp u).1 h
  rw [si] at r
  have pos : 0 < d G P.toFinset y := card_pos.mpr ⟨_,mem_filter.mpr ⟨m,h.symm⟩⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨u,pos⟩,?_⟩,h⟩
  revert r;cases b <;> cases s y <;> simp
theorem floor (b : Bool) :
    need k P.length (s x) b ≤ #(side s (active G S P.toFinset) b) := by
  have l := p.lo
  let i : Fin P.length := ⟨if s x=b then 1 else 0,by split <;> omega⟩
  have q := p.atIndex i
  have si : s (P.get i)= !b := by
    change _ ↔ (if s x=b then 1 else 0)%2=0 at q
    revert q;cases b <;> cases s (P.get i) <;> cases s x <;> simp
  exact (p.supply i si).trans (card_filter_le ..)
theorem see {b : Bool} (ovr : let A := side s (active G S P.toFinset) b;
    #A < d G A z + need k P.length (s x) b)
    (i : Fin P.length) (si : s (P.get i)= !b) :
    ∃ u ∈ N G (side s (active G S P.toFinset) b) z, G.Adj u (P.get i) := by
  let A := side s (active G S P.toFinset) b
  have m : N G A z ⊆ A := filter_subset ..
  have f := p.supply i si
  have l := card_sdiff_add_card_eq_card m
  by_contra! bad
  have a : N G A (P.get i) ⊆ A \ N G A z := by
    intro y my
    obtain ⟨r,h⟩ := mem_filter.mp my
    exact mem_sdiff.mpr ⟨r,fun yN => bad y yN h.symm⟩
  have le : need k P.length (s x) b ≤ #(A \ N G A z) := f.trans (card_le_card a)
  change #A < #(N G A z)+need k P.length (s x) b at ovr
  omega
omit [DecidableEq V] in
theorem same (i j : Fin P.length) (eq : i.val%2 = j.val%2) :
    s (P.get i)=s (P.get j) := by
  have f := p.atIndex i
  have g := p.atIndex j
  rw [eq] at f
  have e := f.trans g.symm
  revert e
  cases s (P.get i) <;> cases s (P.get j) <;> cases s x <;> simp
theorem witness {b : Bool}
    (hu : u ∈ side s (active G S P.toFinset) b) :
    ∃ i : Fin P.length, s (P.get i)= !b ∧ G.Adj u (P.get i) := by
  obtain ⟨mu,su⟩ := mem_filter.mp hu
  obtain ⟨nu,pos⟩ := mem_filter.mp mu
  obtain ⟨w,mw⟩ := card_pos.mp pos
  obtain ⟨h,e⟩ := mem_filter.mp mw
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp h)
  have r := p.bip _ (mem_sdiff.mp nu).1 _ (p.sub h) e
  rw [su] at r
  refine ⟨i,?_,e⟩
  revert r;cases b <;> cases s (P.get i) <;> simp
theorem linked (hz : z ∈ S \ P.toFinset)
    {b : Bool} (hu : u ∈ N G (side s (active G S P.toFinset) b) z)
    (hv : v ∈ N G (side s (active G S P.toFinset) b) z)
    {i j : Fin P.length} (step : j.val = i.val+2)
    (a : G.Adj u (P.get i)) (c : G.Adj v (P.get j)) : u=v := by
  by_contra ne
  obtain ⟨mu,h⟩ := mem_filter.mp hu
  obtain ⟨mv,e⟩ := mem_filter.mp hv
  have gu := (mem_filter.mp (mem_filter.mp mu).1).1
  have gv := (mem_filter.mp (mem_filter.mp mv).1).1
  have q : Outside G S P [u,z,v] := by
    constructor
    · intro w wmem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at wmem
      rcases wmem with rfl|rfl|rfl <;> assumption
    · simp [ne,h.ne.symm,e.ne]
    · simp [h.symm,e]
  exact splice p.stuck q (i:=⟨0,by simp⟩) (j:=⟨2,by simp⟩)
    (a:=i) (b:=j) (by simp) (by simpa using step) a c
theorem sparse {b : Bool} (hz : z ∈ S \ P.toFinset)
    (ovr : let A := side s (active G S P.toFinset) b;
    #A < d G A z + need k P.length (s x) b) :
    d G (side s (active G S P.toFinset) b) z ≤ 1 := by
  let A := side s (active G S P.toFinset) b
  have l := p.lo
  let t := if s x=b then 1 else 0
  have st : t ≤ 1 := by unfold t;split <;> omega
  let i : Fin P.length := ⟨t,by omega⟩
  let j : Fin P.length := ⟨t+2,by omega⟩
  have si : s (P.get i)= !b := by
    have q := p.atIndex i
    change _ ↔ (if s x=b then 1 else 0)%2=0 at q
    revert q;cases b <;> cases s (P.get i) <;> cases s x <;> simp
  obtain ⟨a,ha,ea⟩ := p.see ovr i si
  obtain ⟨c,hc,ec⟩ := p.see ovr j ((p.same j i (by change (t+2)%2=t%2;omega)).trans si)
  have ac := p.linked hz ha hc rfl ea ec
  have key (v : V) (mv : v ∈ N G A z) (r : Fin P.length)
      (sr : s (P.get r)= !b) (ev : G.Adj v (P.get r)) : v=a := by
    induction n : r.val using Nat.strong_induction_on generalizing v r with
    | h n ih =>
      have eq : r.val%2 = t := by
        have pr := p.atIndex r
        rw [sr] at pr
        unfold t
        revert pr
        cases b <;> cases s x <;> simp
      by_cases h : r.val=t
      · have e : r=i := Fin.ext h
        subst r
        exact (p.linked hz mv hc rfl ev ec).trans ac.symm
      let r' : Fin P.length := ⟨r.val-2,by omega⟩
      have u : r'.val=r.val-2 := rfl
      have sr' := (p.same r' r (by omega)).trans sr
      obtain ⟨w,mw,ew⟩ := p.see ovr r' sr'
      exact (p.linked hz mw mv (by omega) ew ev).symm.trans (ih _ (by omega) w mw r' sr' ew rfl)
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨r,sr,eu⟩ := p.witness (mem_filter.mp hu).1
  obtain ⟨i,si,ev⟩ := p.witness (mem_filter.mp hv).1
  exact (key _ hu r sr eu).trans (key _ hv i si ev).symm
theorem near (hz : z ∈ S \ P.toFinset) (hu : u ∈ S \ P.toFinset)
    (h : G.Adj z u) {i j : Fin P.length} (step : j.val = i.val+1)
    (a : G.Adj z (P.get i)) (c : G.Adj u (P.get j)) : False := by
  have q : Outside G S P [z,u] := by
    constructor
    · simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff];exact ⟨hz,hu,fun _ => trivial⟩
    · simp [h.ne]
    · simp [h]
  exact splice p.stuck q (i:=⟨0,by simp⟩) (j:=⟨1,by simp⟩)
    (a:=i) (b:=j) (by simp) (by simpa using step) a c
theorem avoid {b : Bool} (hz : z ∈ side s (active G S P.toFinset) (!b)) :
    d G (side s (active G S P.toFinset) b) z ≤
      #(side s (active G S P.toFinset) b) - need k P.length (s x) b := by
  by_contra! lt
  have ovr : #(side s (active G S P.toFinset) b) <
      d G (side s (active G S P.toFinset) b) z + need k P.length (s x) b := by omega
  have mz := (mem_filter.mp (mem_filter.mp hz).1).1
  obtain ⟨i,si,ei⟩ := p.witness hz
  rw [Bool.not_not] at si
  have l := p.lo
  have side' (j : Fin P.length) (h : j.val=i.val+1 ∨ i.val=j.val+1) :
      s (P.get j)= !b := by
    have a := p.atIndex i
    have c := p.atIndex j
    rw [si] at a
    revert a c
    cases s (P.get j) <;> cases b <;> cases s x <;> simp <;> omega
  by_cases hi : i.val+1<P.length
  · let j : Fin P.length := ⟨i.val+1,hi⟩
    obtain ⟨u,hu,eu⟩ := p.see ovr j (side' j (Or.inl rfl))
    obtain ⟨mu,e⟩ := mem_filter.mp hu
    exact p.near mz (mem_filter.mp (mem_filter.mp mu).1).1 e rfl ei eu
  let j : Fin P.length := ⟨i.val-1,by omega⟩
  have ij : i.val=j.val+1 := by change i.val=i.val-1+1;omega
  obtain ⟨u,hu,eu⟩ := p.see ovr j (side' j (Or.inr ij))
  obtain ⟨mu,e⟩ := mem_filter.mp hu
  exact p.near (mem_filter.mp (mem_filter.mp mu).1).1 mz e.symm ij eu ei
theorem spare (hz : z ∈ S \ P.toFinset) (b : Bool) :
    let A := side s (active G S P.toFinset) b
    d G A z ≤ #A - min (need k P.length (s x) b) (#A-1) := by
  intro A
  by_cases ovr : #A < d G A z + need k P.length (s x) b
  · have a : d G A z ≤ 1 := p.sparse hz ovr
    have u : d G A z ≤ #A := card_filter_le ..
    omega
  omega
end Data
variable {A B U W Z : Finset V}
omit [DecidableEq V] in
theorem flip (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (∑ x ∈ A, d G B x) = ∑ y ∈ B, d G A y := by
  simpa only [d,sum_const_nat,Nat.mul_one] using sum_cross_weighted G A B (fun _ => 1)
omit [DecidableEq V] in
theorem opp (bip : Bip G S s) (sub : B ⊆ S) (mz : z ∈ S) {b : Bool} (sz : s z = b) :
    d G B z = d G (side s B (!b)) z := by
  unfold d
  congr 1
  ext v
  simp only [N,side,mem_filter]
  refine ⟨fun ⟨h,e⟩ => ⟨⟨h,?_⟩,e⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have r := bip _ mz _ (sub h) e
  rw [sz] at r
  revert r;cases b <;> cases s v <;> simp
omit [DecidableEq V] in
theorem oppSum (bip : Bip G S s) (a : A ⊆ S) (d' : B ⊆ S) (b : Bool) :
    (∑ z ∈ side s A b, d G B z) = ∑ z ∈ side s A b, d G (side s B (!b)) z := by
  refine sum_congr rfl fun z hz => ?_
  exact opp bip d' (a (mem_filter.mp hz).1) (mem_filter.mp hz).2
theorem shore (bip : Bip G S s) (sub : A ⊆ S) (b : Bool) :
    edges G A = ∑ z ∈ side s A b, d G (side s A (!b)) z := by
  have e := hand G A
  obtain ⟨d',u⟩ := apart s A b
  have l := sum_union d' (f:=d G A)
  rw [u,e,oppSum bip sub sub,oppSum bip sub sub (!b),Bool.not_not,flip G _ (side s A b)] at l
  omega
theorem part (sub : W ⊆ U) (s : V → Bool) (b : Bool) :
    #(side s W b) + #(side s (U \ W) b) = #(side s U b) := by
  have a : Disjoint (side s W b) (side s (U \ W) b) :=
    disjoint_sdiff.mono (filter_subset ..) (filter_subset ..)
  rw [←card_union_of_disjoint a,side,side,←filter_union,union_sdiff_of_subset sub];rfl
theorem two (A : Finset V) (s : V → Bool) (b : Bool) :
    #(side s A b) + #(side s A (!b)) = #A := by
  obtain ⟨d,e⟩ := apart s A b
  rw [←card_union_of_disjoint d,e]
omit [DecidableEq V] in
theorem cut {q : ℕ} (bound : ∀ z ∈ A, d G B z ≤ q) :
    (∑ z ∈ A, d G B z) ≤ #A*q := by
  simpa using sum_le_card_nsmul A (fun z => d G B z) q bound
def bill (n X : ℕ) := X - min n (X-1)
theorem spread (bip : Bip G S s) (us : U ⊆ S) (sub : W ⊆ U)
    (b : Bool) (n : Bool → ℕ)
    (bound : ∀ c z, z ∈ U → d G (side s W c) z ≤ bill (n c) #(side s W c)) (k : ℕ) :
    k*#(side s W b) ≤ edges G W + shortfall G k U +
      #(side s (U \ W) (!b))*bill (n b) #(side s W b) := by
  let A := side s W b
  have a : A ⊆ U := (filter_subset ..).trans sub
  have e : ∑ _ ∈ A, k ≤ ∑ z ∈ A, (d G U z + (k-d G U z)) :=
    sum_le_sum fun _ _ => by omega
  have f : (∑ z ∈ A, (k-d G U z)) ≤ shortfall G k U := sum_le_sum_of_subset a
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib] at e
  have r (z : V) := split_d G sub z
  have t : (∑ z ∈ A, d G U z) =
      edges G W + ∑ z ∈ side s (U \ W) (!b), d G A z := by
    simp_rw [r]
    rw [sum_add_distrib,flip G _ A,←oppSum bip (sub.trans us) (sdiff_subset.trans us),
      shore bip (sub.trans us) b,←oppSum bip (sub.trans us) (sub.trans us)]
  have u : (∑ z ∈ side s (U \ W) (!b), d G A z) ≤
      #(side s (U \ W) (!b))*bill (n b) #A :=
    cut fun z hz => bound _ z (mem_sdiff.mp (mem_filter.mp hz).1).1
  change k*#A ≤ edges G W+shortfall G k U+_ * bill (n b) #A
  omega
theorem total (bip : Bip G S s) (us : U ⊆ S) (sub : W ⊆ U)
    (b : Bool) (n : Bool → ℕ)
    (bound : ∀ c z, z ∈ U → d G (side s W c) z ≤ bill (n c) #(side s W c)) :
    let Z := U \ W
    edges G U ≤ edges G W + #(side s Z b)*#(side s Z (!b)) +
      #(side s Z b)*bill (n (!b)) #(side s W (!b)) +
      bill (n b) #(side s W b) * #(side s Z (!b)) := by
  intro Z
  have zs : Z ⊆ S := sdiff_subset.trans us
  have a := cross_bound G (side s Z b) (side s Z (!b))
  rw [←shore bip zs b,Nat.mul_comm] at a
  have t (c : Bool) : (∑ z ∈ side s Z c, d G W z) ≤
      #(side s Z c)*bill (n (!c)) #(side s W (!c)) := by
    rw [oppSum bip zs (sub.trans us)]
    exact cut fun z hz => bound _ z (mem_sdiff.mp (mem_filter.mp hz).1).1
  have l := t b
  have r := t (!b)
  rw [Bool.not_not,Nat.mul_comm] at r
  obtain ⟨d',u⟩ := apart s Z b
  have m := sum_union d' (f:=d G W)
  rw [u,flip G Z W] at m
  have h : edges G U = edges G Z + edges G W + ∑ z ∈ W, d G Z z := split_edges G sub
  omega
private theorem excess (a d k h : ℕ) (cap : a ≤ h) :
    (k+1)*a ≤ (a-1)*(d+1) + (h-1)*(k-d) + (if 0 < a then k+1 else 0) := by
  by_cases hz : a = 0
  · simp [hz]
  rw [if_pos (show 0 < a by omega)]
  have e := Nat.mul_le_mul_left (a-1) (show k+1 ≤ d+1+(k-d) by omega)
  have u := Nat.mul_le_mul_right (k-d) (show a-1 ≤ h-1 by omega)
  rw [Nat.mul_add (a-1) (d+1),Nat.mul_comm (a-1) (k+1),Nat.mul_sub,Nat.mul_one] at e
  omega
omit [DecidableEq V] in
private theorem positive (a : V → ℕ) (k h : ℕ)
    (small : ∀ x ∈ U, a x ≤ h) :
    (k+1)*(∑ x ∈ U, a x) ≤
      (∑ x ∈ U, (a x-1)*(d G U x+1)) + (h-1)*shortfall G k U +
        (k+1)*#(U.filter fun x => 0 < a x) := by
  have t := sum_le_sum (s:=U) (fun x hx => excess (a x) (d G U x) k h (small x hx))
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,sum_const,smul_eq_mul,
    Nat.mul_comm _ (k+1)] at t
  exact t
private theorem pay {L m A D E C T H J X Y : ℕ} (hi : L+2 ≤ 2*k)
    (ht : T = k*L+1-L*L/4)
    (d1 : k*L+D < C+A) (d2 : k*(m+L) < C+A+H)
    (cap : 4*C ≤ L*L)
    (p : J+E+L%2*X ≤ (L-1)/2*m)
    (u : (k+1)*A ≤ J+(L/2+L%2-1)*D+(k+1)*(X+Y)) :
    ∃ F : ℕ, k*m ≤ H+D+F ∧
      (k+1)*T+L%2*X+E+(k+1-L/2-L%2)*D+(k+1)*F ≤ (L-1)/2*m+(k+1)*(X+Y) := by
  have t := Nat.mul_le_mul_right L (show L ≤ 4*k by omega)
  rw [Nat.mul_assoc] at t
  rw [Nat.mul_add] at d2
  let F := A-T-D
  have eq : A=T+D+F := by unfold F;omega
  refine ⟨F,by unfold F;omega,?_⟩
  have d := Nat.mul_le_mul_right D
    (show (L/2+L%2-1)+(k+1-L/2-L%2) ≤ k+1 by omega)
  rw [Nat.add_mul] at d
  rw [eq,Nat.mul_add,Nat.mul_add] at u
  omega
namespace Data
variable (p : Data G S s k x y P)
include p
theorem paid :
    let L := P.length
    let U := S \ P.toFinset
    let W := active G S P.toFinset
    let D := shortfall G k U
    let X := #(side s W (s x))
    let Y := #(side s W (!(s x)))
    ∃ F : ℕ, k*#U ≤ edges G U+D+F ∧
      (k+1)*(k*L+1-L*L/4)+L%2*X+edges G W+(k+1-L/2-L%2)*D+(k+1)*F ≤
         (L-1)/2*#U+(k+1)*(X+Y) := by
  intro L U W D X Y
  have eq : #P.toFinset = L := List.toFinset_card_of_nodup p.stuck.path.1
  have size : #U+L = #S := eq ▸ card_sdiff_add_card_eq_card p.sub
  have cap := OddBlock.mantel G (S:=P.toFinset)
    (Bip.noOdd (s:=s) (fun a ha b hb e => p.bip a (p.sub ha) b (p.sub hb) e))
  rw [eq] at cap
  have l : 4 ≤ L := p.lo
  obtain ⟨d1,d2⟩ := demands G (strict_block G p.st) p.sub (by omega)
  rw [eq,Nat.mul_zero,Nat.add_zero] at d1
  rw [Nat.mul_zero,Nat.add_zero] at d2
  have h : ∀ z ∈ U, d G P.toFinset z ≤ L/2+L%2 := by
    intro z mz
    have a := p.neighbours (mem_sdiff.mp mz).1 (!(s z)) (by simp)
    apply a.trans
    change quota L _ _ ≤ _
    unfold quota;split <;> omega
  have b := positive (G:=G) (d G P.toFinset) k _ h
  have e : X+Y=#W := two W s (s x)
  apply pay (X:=X) (Y:=Y) p.hi rfl d1 (by rw [size];exact d2) cap (price p.stuck p.bip p.lo)
  rw [e]
  exact b
end Data
theorem Data.fail (p : Data G S s k x y P) (hk : 5 ≤ k) (up : k ≤ 9)
    (size : #S ≤ Account.top k P.length) : False := by
  let L := P.length
  let U := S \ P.toFinset
  let W := active G S P.toFinset
  let Z := U \ W
  let b := s x
  let X := #(side s W b)
  let Y := #(side s W (!b))
  let u := #(side s Z b)
  let v := #(side s Z (!b))
  let E := edges G W
  let D := shortfall G k U
  let n := need k L b
  have sub : W ⊆ U := filter_subset ..
  have us : U ⊆ S := sdiff_subset
  have qx : n b = k+1-L/2-L%2 := by simp [n,need,quota,Nat.sub_sub]
  have qy : n (!b) = k+1-L/2 := by cases e : b <;> simp [n,e,need,quota]
  have rx : quota L b b = L/2+L%2 := by simp [quota]
  have ry : quota L b (!b) = L/2 := by cases b <;> simp [quota]
  have xl : n b ≤ X := p.floor b
  have yl : n (!b) ≤ Y := p.floor (!b)
  have xu : X+u+quota L b b ≤ 4*k := by
    change #(side s W b)+#(side s (U \ W) b)+_ ≤ _
    rw [part sub];exact p.room b
  have yu : Y+v+quota L b (!b) ≤ 4*k := by
    change #(side s W (!b))+#(side s (U \ W) (!b))+_ ≤ _
    rw [part sub];exact p.room (!b)
  have eq : X+Y+u+v = #U := by
    have a : X+Y = #W := two W s b
    have d : u+v = #Z := two Z s b
    have z : #Z+#W = #U := card_sdiff_add_card_eq_card sub
    omega
  have e : #U+L = #S := by
    have f := card_sdiff_add_card_eq_card p.sub
    rwa [List.toFinset_card_of_nodup p.stuck.path.1] at f
  have hot (c : Bool) : E ≤ #(side s W (!c))*(#(side s W c)-n c) := by
    unfold E
    rw [shore p.bip (sub.trans us) (!c),Bool.not_not]
    exact cut fun _ hz => p.avoid hz
  have bound : ∀ c z, z ∈ U → d G (side s W c) z ≤ bill (n c) #(side s W c) :=
    fun c _ hz => p.spare hz c
  obtain ⟨F,pay,price⟩ := p.paid
  have left : k*X ≤ E+D+v*bill (n b) X := spread p.bip us sub b n bound k
  have right : k*Y ≤ E+D+u*bill (n (!b)) Y := by
    have a := spread p.bip us sub (!b) n bound k
    rw [Bool.not_not] at a
    exact a
  have all : edges G U ≤ E+u*v+u*bill (n (!b)) Y+bill (n b) X*v :=
    total p.bip us sub b n bound
  apply Account.impossible (L:=L) (X:=X) (Y:=Y) (u:=u) (v:=v) (E:=E) (D:=D) (W:=F)
    hk up p.lo p.hi (by omega) (by omega) (by omega) (by omega)
  · change #S ≤ Account.top k L at size;omega
  · rw [←qx,←qy]
    refine le_min ?_ (hot b)
    have h := hot (!b)
    rw [Bool.not_not] at h
    exact h
  · rw [eq];exact price
  · rw [←qx]
    unfold bill at left;omega
  · rw [←qy]
    unfold bill at right;omega
  · rw [eq,←qx,←qy]
    change k*#U ≤ edges G U + D + F at pay
    unfold bill at all
    omega
end Lift
theorem extend (hk : 5 ≤ k) (up : k ≤ 9)
    (b : Bip G S s) (st : strict G k S)
    (lim : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    (q : PathOn G S x y P) (lo : 4 ≤ P.length) (hi : P.length+2 ≤ 2*k)
    (size : #S ≤ Account.top k P.length) :
    ∃ R : List V, PathOn G S x y R ∧ R.length = P.length+2 := by
  by_contra bad
  exact Lift.Data.fail (G:=G) (S:=S) (s:=s) (P:=P) (x:=x) (y:=y)
    ⟨⟨q,bad⟩,b,st,lo,hi,lim⟩ hk up size
private theorem fromSeed (hk : 5 ≤ k) (up : k ≤ 9)
    (b : Bip G S s) (st : strict G k S)
    (lim : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    {n : ℕ} (hi : n ≤ 2*k) (isOdd : s x=s y ↔ n%2=1)
    (p : PathOn G S x y P) (lo : 4 ≤ P.length) (stop : P.length ≤ n+1)
    (ok : #S ≤ 8*k-7 ∧ k ≤ 8 ∨ #S ≤ 6*k ∨ 8 ≤ k ∧ 8 ≤ P.length ∧ #S ≤ 8*k) :
    ∃ R : List V, PathOn G S x y R ∧ R.length=n := by
  have key (Q : List V) (q : PathOn G S x y Q)
      (l : P.length ≤ Q.length) (u : Q.length ≤ n+1) :
      ∃ R : List V, PathOn G S x y R ∧ R.length=n := by
    induction r : n-Q.length using Nat.strong_induction_on generalizing Q with
    | h i ih =>
      by_cases short : Q.length ≤ n-2
      · have size : #S ≤ Account.top k Q.length := by
          unfold Account.top;split_ifs <;> omega
        obtain ⟨R,r,e⟩ := extend hk up b st lim q (by omega) (by omega) size
        exact ih (n-R.length) (by omega) R r (by omega) (by omega) rfl
      refine ⟨Q,q,?_⟩
      obtain ⟨_,sub,ch,f,last⟩ := q
      have pr := parity b sub ch f ⟨Q.length-1,by omega⟩
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at last
      simp only [List.get_eq_getElem,last] at pr
      have iff := pr.symm.trans (eq_comm.trans isOdd)
      clear pr isOdd
      rcases iff with ⟨mp,mpr⟩
      by_cases e : n%2=1
      · have := mpr e;omega
      have := mt mp e
      omega
  exact key P p le_rfl stop
private theorem endLengths (hk : 5 ≤ k) (up : k ≤ 9)
    (b : Bip G S s) (st : strict G k S)
    (lim : ∀ w, #(S.filter fun z => s z = w) ≤ 4*k)
    (size : #S ≤ 8*k)
    (ok : (8 ≤ k ∧ (#S ≤ 7*k+1 ∨ s x ≠ s y)) ∨ (k ≤ 7 ∧ #S ≤ 8*k-7))
    (start : ∃ Q : List V, PathOn G S x y Q ∧ (if 8 ≤ k then 8 else 4) ≤ Q.length)
    {n : ℕ} (lo : 2*k-1 ≤ n) (hi : n ≤ 2*k) (isOdd : s x=s y ↔ n%2=1) :
    ∃ R : List V, PathOn G S x y R ∧ R.length=n := by
  obtain ⟨P,p,l,u⟩ := shortSeed b st (by
    rcases ok with ⟨h,d⟩|⟨h,d⟩
    · exact Or.inl ⟨h,up,if_pos h,d.imp_right fun f => ⟨size,f⟩⟩
    exact Or.inr ⟨hk,up,d,if_neg (by omega)⟩) start
  exact fromSeed hk up b st lim hi isOdd p (by split at l <;> omega) (by omega)
    (by split at l <;> omega)
section Core
variable {m : ℕ} {c : Coloring m} {g : Color} {S : Finset (Vertex m)}
  {s : Vertex m → Bool}
theorem supply (hk : 5 ≤ k) (up : k ≤ 9) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s)
    (ok : 8 ≤ k ∨ #S ≤ 8*k-7) : Supply c g S s k (2*k-1) := by
  let G := c.colourGraph g
  let L := S.filter fun x => s x = false
  let R := S.filter fun x => s x = true
  let X := univ \ S
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact b x a y d ⟨ne,e⟩ (u.trans v.symm)
  have lim (w : Bool) : #(S.filter fun x => s x = w) ≤ 4*k :=
    (blank w).bound (by omega) avoid
  have ls : L ⊆ S := filter_subset ..
  have rs : R ⊆ S := filter_subset ..
  have dis : Disjoint L R := Finset.disjoint_left.mpr (by
    intro x hx hy
    have eq := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    contradiction)
  have uni : L ∪ R = S := by
    ext x
    simp only [L,R,mem_union,mem_filter]
    cases s x <;> simp
  have size : #L + #R = #S := by rw [←card_union_of_disjoint dis,uni]
  have a : #L ≤ 4*k := lim false
  have d : #R ≤ 4*k := lim true
  have cap : #S ≤ 8*k := by omega
  have u : #X + #S = m := (card_sdiff_add_card_eq_card (subset_univ S)).trans (by simp)
  have cross (x) (hx : x ∈ L) (y) (hy : y ∈ R) (good : Good G S k x) :
      route c g S x y (2*k) := by
    have dif : s x ≠ s y := by rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2];decide
    have ne : x ≠ y := fun e => dif (congrArg s e)
    exact endLengths hk up b st lim cap (by by_cases h : 8 ≤ k;exact Or.inl ⟨h,Or.inr dif⟩;exact Or.inr ⟨by omega,ok.resolve_left h⟩) (good _ (rs hy) ne) (by omega)
      le_rfl (iff_of_false dif (by omega))
  have covered := many hk up st b cap
  have size' : #S ≤ 7*k+1 := by
    by_contra! large
    obtain ⟨W,loss,good⟩ : ∃ W : Finset (Vertex m), #(S \ W) ≤ 2 ∧ ∀ x ∈ W, Good G S k x := by
      rcases covered with good|⟨_,W,_,loss,good⟩
      · exact ⟨S,by simp,good⟩
      exact ⟨W,loss,good⟩
    let Y := X.filter fun z => #(hits c g L z) ≤ 2
    let Z := X \ Y
    have ys : Y ⊆ X := filter_subset ..
    have zs : Z ⊆ X := sdiff_subset
    have few (z) (hz : z ∈ Z) : #(hits c g R z) ≤ 2 := by
      obtain ⟨out,notY⟩ := mem_sdiff.mp hz
      have h : #(S \ W) < #(hits c g L z) := by
        by_contra! l
        exact notY (mem_filter.mpr ⟨out,l.trans loss⟩)
      obtain ⟨x,hm,n⟩ := exists_mem_notMem_of_card_lt_card h
      obtain ⟨hx,e⟩ := mem_filter.mp hm
      have inW : x ∈ W := by by_contra no; exact n (mem_sdiff.mpr ⟨ls hx,no⟩)
      by_contra! hi
      obtain ⟨y,mem⟩ := card_pos.mp (show 0 < #(hits c g R z) by omega)
      obtain ⟨hy,f⟩ := mem_filter.mp mem
      exact avoid ((cross _ hx _ hy (good _ inW)).one (mem_sdiff.mp out).2 e f)
    have lsep : Disjoint Y L :=
      Finset.disjoint_left.mpr fun _ hz hx => (mem_sdiff.mp (ys hz)).2 (ls hx)
    have rsep : Disjoint Z R :=
      Finset.disjoint_left.mpr fun _ hz hx => (mem_sdiff.mp (zs hz)).2 (rs hx)
    have lc : #Y + #L ≤ 4*k := (blank false).capacity (by omega) avoid
      (by change _ ≤ #L;omega) lsep (fun _ hz => (mem_filter.mp hz).2)
    have rc : #Z + #R ≤ 4*k := (blank true).capacity (by omega) avoid
      (by change _ ≤ #R;omega) rsep few
    have cover : #Z + #Y = #X := card_sdiff_add_card_eq_card ys
    omega
  have all : ∀ x ∈ S, Good G S k x := covered.elim id (fun h => by have := h.1;omega)
  refine ⟨b,?_⟩
  intro x hx y hy ne n lo hi isOdd
  exact endLengths hk up b st lim cap (by by_cases h : 8 ≤ k;exact Or.inl ⟨h,Or.inl size'⟩;exact Or.inr ⟨by omega,ok.resolve_left h⟩) (all _ hx _ hy ne) lo hi isOdd
theorem bipartitePaths (hk : 5 ≤ k) (up : k ≤ 9) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s)
    (ok : 8 ≤ k ∨ #S ≤ 8*k-7) :
    #S ≤ 6*k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      route c g S x y (if s x = s y then 2*k-1 else 2*k) := by
  have t := supply hk up ord avoid st b ok
  refine ⟨t.cap (by omega) (by omega) ord avoid,?_⟩
  intro x hx y hy ne
  apply t.paths _ hx _ hy ne
  · split <;> omega
  · split <;> omega
  · split
    · rename_i e;exact iff_of_true e (by omega)
    · rename_i e;exact iff_of_false e (by omega)
theorem supply89 (hk : 8 ≤ k) (up : k ≤ 9) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s) :
    Supply c g S s k (2*k-5) := by
  obtain ⟨size,h⟩ := bipartitePaths (by omega) up ord avoid st b (Or.inl hk)
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact b x a y d ⟨ne,e⟩ (u.trans v.symm)
  have lim (w : Bool) : #(S.filter fun x => s x = w) ≤ 4*k :=
    (blank w).bound (by omega) avoid
  refine ⟨b,?_⟩
  intro x hx y hy ne n lo hi isOdd
  obtain ⟨T,t,z⟩ := h _ hx _ hy ne
  obtain ⟨P,p,l,u⟩ := shortSeedTight b st hk up size (x:=x) (y:=y)
    ⟨T,t,by split at z <;> omega⟩
  exact fromSeed (by omega) up b st lim hi isOdd p l (by omega) (Or.inr (Or.inl size))
end Core
end Erdos556.OddEarly
end

-- OddMidLowSeed
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddSmall.Low Repair.TwoColour
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {s : V → Bool} {k : Nat} {P : List V}
open Lift
private theorem rectangles {U A B C D : Finset V} {t : Bool}
    (b : Bip G S s) (us : U ⊆ S)
    (a : A ⊆ side s U t) (e : B ⊆ side s U (!t)) (c : C ⊆ side s U t)
    (f : D ⊆ side s U (!t)) (dis : Disjoint A C)
    (first : ∀ v ∈ A, ∀ w ∈ B, ¬G.Adj v w)
    (second : ∀ v ∈ C, ∀ w ∈ D, ¬G.Adj v w) :
    4*(edges G U + #A*#B + #C*#D) ≤ #U*#U := by
  let L := side s U t
  let R := side s U (!t)
  have short {z : V} {T : Finset V} (h : T ⊆ R)
      (miss : ∀ w ∈ T, ¬G.Adj z w) : d G R z + #T ≤ #R := by
    have sep : Disjoint (N G R z) T :=
      disjoint_left.mpr fun _ hz ht => miss _ ht (mem_filter.mp hz).2
    rw [d,←card_union_of_disjoint sep]
    exact card_le_card (union_subset (filter_subset ..) h)
  have paid : (∑ z ∈ L, (d G R z + (if z ∈ A then #B else 0) +
      (if z ∈ C then #D else 0))) ≤ ∑ _ ∈ L, #R := by
    refine sum_le_sum fun z _ => ?_
    by_cases za : z ∈ A
    · rw [if_pos za,if_neg (disjoint_left.mp dis za),add_zero]
      exact short e (first z za)
    rw [if_neg za,add_zero]
    split
    · next h => exact short f (second z h)
    rw [add_zero];exact card_le_card (filter_subset ..)
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr a,inter_eq_right.mpr c,
    sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul] at paid
  have eq : edges G U = ∑ z ∈ L, d G R z := shore b us t
  have sum : #L + #R = #U := Lift.two U s t
  have nonneg : 4*(#L*#R) ≤ #U*#U := by
    rw [←sum]
    have aux (a b : ℕ) (le : a ≤ b) : 2*(a*b) ≤ a*a+b*b := by
      have p := Nat.mul_le_mul_right (b-a) le
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm b a] at p
      have q := Nat.mul_le_mul_left a le
      have r := Nat.mul_le_mul_left b le
      rw [Nat.mul_comm b a] at r
      rw [Nat.sub_le_iff_le_add] at p
      have t := Nat.sub_add_cancel r
      omega
    have v : 2*(#L*#R) ≤ #L*#L+#R*#R := by
      rcases le_total #L #R with h|h
      · exact aux _ _ h
      rw [Nat.mul_comm #L #R,Nat.add_comm]
      exact aux _ _ h
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm #R #L]
    omega
  omega
private def allowed (L i : ℕ) :=
  (range L).filter fun j => j+1=i ∨ j=i+1 ∨ L+2 ≤ j-i+4 ∨ L+2 ≤ i-j+4
private theorem allowed_size {L i : ℕ} (lo : 8 ≤ L) (up : L ≤ 10)
    (slot : i=0 ∨ i=1 ∨ i=5 ∨ i=6) :
    #(allowed L i) ≤ (if i≤1 then 3 else if L=8 then 3 else 2) := by
  rcases show L=8 ∨ L=9 ∨ L=10 by omega with rfl|rfl|rfl <;>
    rcases slot with rfl|rfl|rfl|rfl <;> decide +kernel
private theorem available (p : Seed G S x y 4 P) (st : strict G k S)
    (lo : 8 ≤ P.length) (up : P.length ≤ 10)
    (i : Fin P.length) (slot : i.val=0 ∨ i.val=1 ∨ i.val=5 ∨ i.val=6) :
    k+1 ≤ d G (S \ P.toFinset) (P.get i) + (if i.val≤1 then 3 else if P.length=8 then 3 else 2) := by
  let g := fun n : ℕ => P[n]?.getD x
  have sub : N G P.toFinset (P.get i) ⊆ (allowed P.length i.val).image g := by
    intro z hz
    obtain ⟨m,e⟩ := mem_filter.mp hz
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp m)
    refine mem_image.mpr ⟨j.val,mem_filter.mpr ⟨mem_range.mpr j.isLt,?_⟩,by simp [g]⟩
    rcases Nat.lt_trichotomy i.val j.val with h|h|h
    · have c := p.cut h (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
        (by simp) (fun _ => e)
      simp only [List.length_nil] at c
      omega
    · exact False.elim (e.ne (congrArg P.get (Fin.ext h)))
    have c := p.cut h (R:=[]) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (fun _ => e.symm)
    simp only [List.length_nil] at c
    omega
  have d1 : d G P.toFinset (P.get i) ≤ _ :=
    (card_le_card sub).trans (card_image_le.trans (allowed_size lo up slot))
  have d2 := strict_degree G st _ (p.path.2.1 _ (P.get_mem i))
  have ps : P.toFinset ⊆ S := fun _ hm => p.path.2.1 _ (List.mem_toFinset.mp hm)
  rw [split_d G ps] at d2
  omega
private theorem sparse (p : Seed G S x y 4 P) (b : Bip G S s) (lo : 8 ≤ P.length)
    {z : V} (hz : z ∈ S \ P.toFinset) : d G P.toFinset z ≤ 2 := by
  let J := univ.filter fun i : Fin P.length => G.Adj z (P.get i)
  have sub : N G P.toFinset z ⊆ J.image P.get := by
    intro x hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp m)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  have close {i j : Fin P.length} (a : i ∈ J) (d : j ∈ J) (lt : i.val < j.val) :
      j.val = i.val+2 ∨ P.length ≤ j.val-i.val+1 := by
    obtain ⟨zs,out⟩ := mem_sdiff.mp hz
    have nz : z ∉ P := fun h => out (List.mem_toFinset.mpr h)
    have za : G.Adj z (P.get i) := (mem_filter.mp a).2
    have zd : G.Adj z (P.get j) := (mem_filter.mp d).2
    have cap := p.cut lt (R:=[z]) (by simp) (by simp [zs]) (by simp [nz]) (by simp)
      (by simpa using za.symm) (by simpa using zd) (by simp)
    have adj : j.val ≠ i.val+1 := by
      intro eq
      obtain ⟨_,ins,ch,_,_⟩ := p.path
      have ed : G.Adj (P.get i) (P.get j) := by
        simpa only [List.get_eq_getElem,←eq] using ch.getElem i.val (by omega)
      have mi := ins _ (P.get_mem i)
      have mj := ins _ (P.get_mem j)
      have u := b _ zs _ mi za
      have v := b _ zs _ mj zd
      have w := b _ mi _ mj ed
      revert u v w
      cases s z <;> cases s (P.get i) <;> cases s (P.get j) <;> simp
    simp only [List.length_cons,List.length_nil] at cap
    omega
  apply (card_le_card sub).trans
  apply card_image_le.trans
  by_cases h : J.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp h]
  obtain ⟨i,hi,min⟩ := exists_min_image J Fin.val h
  have one : #(J.erase i) ≤ 1 := by
    apply card_le_one.mpr
    intro j hj l hl
    obtain ⟨ji,jm⟩ := mem_erase.mp hj
    obtain ⟨li,lm⟩ := mem_erase.mp hl
    have ij := lt_of_le_of_ne (min j jm) (fun e => ji (Fin.ext e.symm))
    have il := lt_of_le_of_ne (min l lm) (fun e => li (Fin.ext e.symm))
    have a := close hi jm ij
    have v := close hi lm il
    rcases Nat.lt_trichotomy j.val l.val with lt|eq|gt
    · have := close jm lm lt; omega
    · exact Fin.ext eq
    · have := close lm jm gt; omega
  have := card_erase_add_one hi
  omega
private theorem blocked (p : Seed G S x y 4 P) (b : Bip G S s)
    (st : strict G 6 S) (lo : 9 ≤ P.length) (up : P.length ≤ 10) :
    4*(edges G (S \ P.toFinset) + 32) ≤ #(S \ P.toFinset)*#(S \ P.toFinset) := by
  let U := S \ P.toFinset
  let F := fun i => N G U (P.get i)
  let i : Fin P.length := ⟨0,by omega⟩
  let j : Fin P.length := ⟨1,by omega⟩
  let q : Fin P.length := ⟨5,by omega⟩
  let r : Fin P.length := ⟨6,by omega⟩
  have iv : i.val = 0 := rfl
  have jv : j.val = 1 := rfl
  have qv : q.val = 5 := rfl
  have rv : r.val = 6 := rfl
  have us : U ⊆ S := sdiff_subset
  have part (a : Fin P.length) (v : V) (h : v ∈ F a) :
      v ∈ S ∧ v ∉ P ∧ G.Adj (P.get a) v :=
    ⟨us (mem_filter.mp h).1,fun t => (mem_sdiff.mp (mem_filter.mp h).1).2
      (List.mem_toFinset.mpr t),(mem_filter.mp h).2⟩
  have block (a b' : Fin P.length) (diff : a.val+5=b'.val)
      (v) (hv : v ∈ F a) (w) (hw : w ∈ F b') (e : G.Adj v w) : False := by
    obtain ⟨vs,nv,vh⟩ := part a v hv
    obtain ⟨ws,nw,wh⟩ := part b' w hw
    have h := p.cut (i:=a) (j:=b') (by omega) (R:=[v,w])
      (by simp [e.ne]) (by simp [vs,ws]) (by simp [nv,nw]) (by simp [e])
      (by simpa using vh) (by simpa using wh.symm) (by simp)
    simp only [List.length_cons,List.length_nil] at h
    omega
  have sep : Disjoint (F i) (F r) := by
    refine disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨vs,nv,vh⟩ := part i v hv
    have e := (part r v hw).2.2
    have h := p.cut (i:=i) (j:=r) (by omega) (R:=[v]) (by simp)
      (by simp [vs]) (by simp [nv]) (by simp)
      (by simpa using vh) (by simpa using e.symm) (by simp)
    simp only [List.length_cons,List.length_nil] at h
    omega
  have lab (a : Fin P.length) : F a ⊆ side s U (if a.val%2=0 then !s x else s x) := by
    intro v hv
    obtain ⟨vs,_,vh⟩ := part a v hv
    have ne := b _ (p.path.2.1 _ (P.get_mem a)) _ vs vh
    have z := Erdos556.OddSmall.Low.rangeParity b p.path.2.1 p.path.2.2.1 p.path.2.2.2.1 a
    refine mem_filter.mpr ⟨(mem_filter.mp hv).1,?_⟩
    revert ne z
    cases s x <;> cases s v <;> cases s (P.get a) <;> simp
  have h := rectangles (t:=!s x) (A:=F i) (B:=F q) (C:=F r) (D:=F j) b us
    (by simpa [iv] using lab i) (by simpa [qv] using lab q)
    (by simpa [rv] using lab r) (by simpa [jv] using lab j) sep
    (block i q (by omega))
    (fun v hv w hw e => block j r (by omega) w hw v hv e.symm)
  have many (a : Fin P.length) (slot : a.val=0 ∨ a.val=1 ∨ a.val=5 ∨ a.val=6) :
      4 ≤ #(F a) := by
    have v := available p st (by omega) up a slot
    change 4 ≤ d G (S \ P.toFinset) (P.get a)
    split_ifs at v <;> omega
  have d1 := Nat.mul_le_mul (many i (by omega)) (many q (by omega))
  have d2 := Nat.mul_le_mul (many r (by omega)) (many j (by omega))
  change 4*(edges G U + 32) ≤ #U*#U
  omega
theorem shortSeed67 (b : Bip G S s) (st : strict G k S)
    (hk : 6 ≤ k) (up : k ≤ 7) (size : #S ≤ 6*k)
    (start : ∃ Q : List V, PathOn G S x y Q ∧ 4 ≤ Q.length) :
    ∃ P : List V, PathOn G S x y P ∧ 4 ≤ P.length ∧ P.length ≤ 2*k-4 := by
  obtain ⟨P,p⟩ := Erdos556.OddEarly.Seed.leastSeed start
  refine ⟨P,p.path,p.long,?_⟩
  by_contra! long
  by_cases big : 11 ≤ P.length
  · have pay := Erdos556.OddEarly.Seed.charge p b st (Or.inl rfl) big
    rw [Erdos556.OddEarly.Seed.limit,if_pos rfl] at pay
    rcases show k=6 ∨ k=7 by omega with rfl|rfl <;> omega
  have kk : k=6 := by omega
  subst k
  let C := P.toFinset
  let U := S \ C
  have cs : C ⊆ S := fun _ h => p.path.2.1 _ (List.mem_toFinset.mp h)
  have len : #C = P.length := List.toFinset_card_of_nodup p.path.1
  have order : #U + #C = #S := card_sdiff_add_card_eq_card cs
  have charge : (∑ z ∈ U, d G C z) ≤ #U * 2 := by
    have h := sum_le_sum (s:=U) (fun z hz => sparse p b (by omega) hz)
    rw [sum_const,smul_eq_mul] at h
    exact h
  have internal := (Erdos556.OddEarly.Seed.internal p b (Or.inl rfl)).1
  rw [Erdos556.OddEarly.Seed.limit,if_pos rfl] at internal
  change edges G C ≤ _ at internal
  have block : 4*(edges G U + 32) ≤ #U*#U := blocked p b st (by omega) (by omega)
  have sq := Nat.mul_le_mul_right #U (show #U ≤ 27 by omega)
  have div : edges G S = edges G C + edges G U + ∑ z ∈ U, d G C z := by
    have eq : S \ U = C := by
      ext x
      simp only [U,mem_sdiff]
      exact ⟨fun h => of_not_not fun no => h.2 ⟨h.1,no⟩, fun hx => ⟨cs hx,fun d => d.2 hx⟩⟩
    have v := split_edges G (show U ⊆ S from sdiff_subset)
    rwa [eq] at v
  have density := st ∅ (empty_ssubset.mpr (card_pos.mp (by omega)))
  rw [card_empty,Nat.mul_zero] at density
  omega
section Core
open OddSmall
variable {m : ℕ} {c : Coloring m} {g : Color} {S : Finset (Vertex m)}
  {s : Vertex m → Bool}
theorem supply67 (hk : 6 ≤ k) (up : k ≤ 7) (ord : m = 8*k+1)
    (avoid : ¬ HasMonoCycle c (2*k+1))
    (st : strict (c.colourGraph g) k S) (b : Bip (c.colourGraph g) S s)
    (sz : #S ≤ 8*k-7) : Supply c g S s k (2*k-5) := by
  obtain ⟨size,h⟩ := Erdos556.OddEarly.bipartitePaths (by omega) (by omega) ord avoid st b (Or.inr sz)
  have blank (w : Bool) : Blank c g (S.filter fun x => s x = w) := by
    intro x hx y hy ne e
    obtain ⟨a,u⟩ := mem_filter.mp hx
    obtain ⟨d,v⟩ := mem_filter.mp hy
    exact b x a y d ⟨ne,e⟩ (u.trans v.symm)
  have lim (w : Bool) : #(S.filter fun x => s x = w) ≤ 4*k :=
    (blank w).bound (by omega) avoid
  refine ⟨b,?_⟩
  intro x hx y hy ne n lo hi isOdd
  obtain ⟨T,t,z⟩ := h _ hx _ hy ne
  obtain ⟨P,p,l,u⟩ := shortSeed67 b st hk up size (x:=x) (y:=y)
    ⟨T,t,by split at z <;> omega⟩
  exact Erdos556.OddEarly.fromSeed (by omega) (by omega) b st lim hi isOdd p l (by omega)
    (Or.inr (Or.inl size))
end Core
end Erdos556.OddEarly
end

-- OddFiveLong
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddSmall.Low Repair.TwoColour Lift
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {x y : V} {s : V → Bool} {P : List V}
private theorem shortExterior (p : Seed G S x y 4 P) (b : Bip G S s)
    (st : strict G 5 S) (lo : 8 ≤ P.length) (up : P.length ≤ 10) :
    4*edges G (S \ P.toFinset) ≤ (#(S \ P.toFinset)-3)*(#(S \ P.toFinset)-3) := by
  let U := S \ P.toFinset
  let X := side s U (!s x)
  let Y := side s U (s x)
  let F := fun i => N G U (P.get i)
  let i : Fin P.length := ⟨0,by omega⟩
  let r : Fin P.length := ⟨6,by omega⟩
  have iv : i.val = 0 := rfl
  have rv : r.val = 6 := rfl
  have us : U ⊆ S := sdiff_subset
  have part (a : Fin P.length) (v : V) (h : v ∈ F a) :
      v ∈ S ∧ v ∉ P ∧ G.Adj (P.get a) v :=
    ⟨us (mem_filter.mp h).1,fun t => (mem_sdiff.mp (mem_filter.mp h).1).2
      (List.mem_toFinset.mpr t),(mem_filter.mp h).2⟩
  have lab (a : Fin P.length) (ok : a.val=0 ∨ a.val=6) : F a ⊆ X := by
    intro v hv
    obtain ⟨vs,_,vh⟩ := part a v hv
    have ne := b _ (p.path.2.1 _ (P.get_mem a)) _ vs vh
    have z := Erdos556.OddSmall.Low.rangeParity b p.path.2.1 p.path.2.2.1 p.path.2.2.2.1 a
    rw [z.mpr (by omega)] at ne
    refine mem_filter.mpr ⟨(mem_filter.mp hv).1,?_⟩
    revert ne
    cases s x <;> cases s v <;> simp
  have many (a : Fin P.length) (ok : a.val=0 ∨ a.val=6) : 3 ≤ #(F a) := by
    have v := Erdos556.OddEarly.available p st lo up a (by omega)
    change 3 ≤ d G (S \ P.toFinset) (P.get a)
    split_ifs at v <;> omega
  have charge (z : V) (hz : z ∈ Y) : d G X z ≤ #X-3 := by
    have zu := (mem_filter.mp hz).1
    have zs := us zu
    have nz : z ∉ P := fun h => (mem_sdiff.mp zu).2 (List.mem_toFinset.mpr h)
    have short (a : Fin P.length) (ok : a.val=0 ∨ a.val=6)
        (dis : Disjoint (N G X z) (F a)) : d G X z ≤ #X-3 := by
      have bound := card_le_card (union_subset (show N G X z ⊆ X from filter_subset ..)
        (lab a ok))
      rw [card_union_of_disjoint dis] at bound
      have h := many a ok
      unfold d
      omega
    by_cases dis : Disjoint (N G X z) (F i)
    · exact short i (Or.inl iv) dis
    apply short r (Or.inr rv)
    obtain ⟨v,vz,vi⟩ := not_disjoint_iff.mp dis
    refine disjoint_left.mpr fun w wz wr => ?_
    obtain ⟨vs,nv,vh⟩ := part i v vi
    obtain ⟨ws,nw,wh⟩ := part r w wr
    by_cases eq : v=w
    · subst w
      have h := p.cut (i:=i) (j:=r) (by omega) (R:=[v]) (by simp)
        (by simp [vs]) (by simp [nv]) (by simp)
        (by simpa using vh) (by simpa using wh.symm) (by simp)
      simp only [List.length_cons,List.length_nil] at h
      omega
    have a : G.Adj z v := (mem_filter.mp vz).2
    have d : G.Adj z w := (mem_filter.mp wz).2
    have h := p.cut (i:=i) (j:=r) (by omega) (R:=[v,z,w])
      (by simp [a.ne.symm,eq,d.ne]) (by simp [vs,zs,ws]) (by simp [nv,nz,nw])
      (by simp [a.symm,d]) (by simpa using vh) (by simpa using wh.symm) (by simp)
    simp only [List.length_cons,List.length_nil] at h
    omega
  have bound := sum_le_sum charge
  have exactE : edges G U = ∑ z ∈ Y, d G X z := shore b us (s x)
  rw [←exactE,sum_const,smul_eq_mul] at bound
  have xsz := (many i (Or.inl iv)).trans (card_le_card (lab i (Or.inl iv)))
  have ord : #Y + #X = #U := Lift.two U s (s x)
  have h : 4*(#Y*(#X-3)) ≤ (#U-3)*(#U-3) := by
    let a := #Y
    let b := #X-3
    have eq : #U-3 = a+b := by unfold a b;omega
    rw [eq]
    have aux (v w : Nat) (le : v ≤ w) : 2*(v*w) ≤ v*v+w*w := by
      have p := Nat.mul_le_mul_right (w-v) le
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w v] at p
      have q := Nat.mul_le_mul_left v le
      have r := Nat.mul_le_mul_left w le
      rw [Nat.mul_comm w v] at r
      rw [Nat.sub_le_iff_le_add] at p
      have t := Nat.sub_add_cancel r
      omega
    have v : 2*(a*b) ≤ a*a+b*b := by
      rcases le_total a b with h|h
      · exact aux _ _ h
      rw [Nat.mul_comm a b,Nat.add_comm];exact aux _ _ h
    change 4*(a*b) ≤ (a+b)*(a+b)
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm b a]
    omega
  exact (Nat.mul_le_mul_left _ bound).trans h
theorem fiveLong (p : Seed G S x y 4 P) (b : Bip G S s)
    (st : strict G 5 S) (size : #S ≤ 30) (lo : 8 ≤ P.length) : False := by
  by_cases big : 11 ≤ P.length
  · have pay := Erdos556.OddEarly.Seed.charge p b st (Or.inl rfl) big
    rw [Erdos556.OddEarly.Seed.limit,if_pos rfl] at pay
    omega
  let C := P.toFinset
  let U := S \ C
  have cs : C ⊆ S := fun _ h => p.path.2.1 _ (List.mem_toFinset.mp h)
  have len : #C = P.length := List.toFinset_card_of_nodup p.path.1
  have order : #U + #C = #S := card_sdiff_add_card_eq_card cs
  have charge : (∑ z ∈ U, d G C z) ≤ #U * 2 := by
    have h := sum_le_sum (s:=U) (fun z hz => Erdos556.OddEarly.sparse p b lo hz)
    rw [sum_const,smul_eq_mul] at h
    exact h
  have internal := (Erdos556.OddEarly.Seed.internal p b (Or.inl rfl)).1
  rw [Erdos556.OddEarly.Seed.limit,if_pos rfl] at internal
  change edges G C ≤ _ at internal
  have block : 4*edges G U ≤ (#U-3)*(#U-3) := shortExterior p b st lo (by omega)
  have sq := Nat.mul_le_mul_right (#U-3) (show #U-3 ≤ 19 by omega)
  have div : edges G S = edges G C + edges G U + ∑ z ∈ U, d G C z := by
    have eq : S \ U = C := by
      ext x
      simp only [U,mem_sdiff]
      exact ⟨fun h => of_not_not fun no => h.2 ⟨h.1,no⟩, fun hx => ⟨cs hx,fun d => d.2 hx⟩⟩
    have v := split_edges G (show U ⊆ S from sdiff_subset)
    rwa [eq] at v
  have density := st ∅ (empty_ssubset.mpr (card_pos.mp (by omega)))
  rw [card_empty,Nat.mul_zero] at density
  omega
end Erdos556.OddEarly
end

-- OddEarlyShort
section
namespace Erdos556.OddEarly
open Finset SimpleGraph Six Levels OddGeneral OddSmall.Low Repair.TwoColour
open Lift
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S A B X Y Z : Finset V} {x y : V} {s : V → Bool}
private theorem rowLoss (xb : X ⊆ B) (yb : Y ⊆ B) (zb : Z ⊆ B)
    (dx : 6 ≤ #X) (dy : 6 ≤ #Y)
    (miss : ∀ u ∈ X ∩ Z, ∀ v ∈ Y ∩ Z, u = v) :
    #Z + 5 ≤ #B ∧ (7 ≤ #X ∨ 7 ≤ #Y → #Z + 6 ≤ #B) ∧
      (8 ≤ #X → 8 ≤ #Y → #Z + 7 ≤ #B) := by
  have h : #(X ∪ Z) ≤ #B := card_le_card (union_subset xb zb)
  have k : #(Y ∪ Z) ≤ #B := card_le_card (union_subset yb zb)
  have e := card_union_add_card_inter X Z
  have f := card_union_add_card_inter Y Z
  by_cases hx : (X ∩ Z).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hx,card_empty] at e
    omega
  by_cases hy : (Y ∩ Z).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hy,card_empty] at f
    omega
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  have cx : #(X ∩ Z) ≤ 1 :=
    card_le_one.mpr fun _ a _ b => (miss _ a _ hv).trans (miss _ b _ hv).symm
  have cy : #(Y ∩ Z) ≤ 1 :=
    card_le_one.mpr fun _ a _ b => (miss _ hu _ a).symm.trans (miss _ hu _ b)
  omega
set_option maxHeartbeats 1500000 in
private theorem rowPrice : ∀ a b : Fin 17, a.val+b.val ≤ 28 → 6 ≤ b.val →
    12 + a.val*(b.val-5) ≤ 5*(a.val+b.val+2) ∧
    b.val+7 + a.val*(b.val-6) ≤ 5*(a.val+b.val+2) ∧
    2*b.val + a.val*(b.val-7) ≤ 5*(a.val+b.val+2) := by decide +kernel
omit [DecidableEq V] in
private theorem totalLoss (aa : #A ≤ 16) (bb : #B ≤ 16) (ab : #A+#B ≤ 28)
    (dx : 6 ≤ d G B x) (dy : 6 ≤ d G B y)
    (loss : ∀ z ∈ A, d G B z + 5 ≤ #B ∧
      (7 ≤ d G B x ∨ 7 ≤ d G B y → d G B z + 6 ≤ #B) ∧
      (8 ≤ d G B x → 8 ≤ d G B y → d G B z + 7 ≤ #B)) :
    d G B x + d G B y + (∑ z ∈ A, d G B z) ≤ 5*(#A+#B+2) := by
  have ex : d G B x ≤ #B := card_filter_le ..
  have ey : d G B y ≤ #B := card_filter_le ..
  obtain ⟨p,q,r⟩ := rowPrice ⟨#A,by omega⟩ ⟨#B,by omega⟩ ab (dx.trans ex)
  dsimp only at p q r
  by_cases both : 8 ≤ d G B x ∧ 8 ≤ d G B y
  · have h := cut (G:=G) (A:=A) (B:=B) (q:=#B-7) fun z hz =>
      Nat.le_sub_of_add_le ((loss z hz).2.2 both.1 both.2)
    omega
  by_cases one : 7 ≤ d G B x ∨ 7 ≤ d G B y
  · have h := cut (G:=G) (A:=A) (B:=B) (q:=#B-6) fun z hz =>
      Nat.le_sub_of_add_le ((loss z hz).2.1 one)
    omega
  have h := cut (G:=G) (A:=A) (B:=B) (q:=#B-5) fun z hz =>
    Nat.le_sub_of_add_le ((loss z hz).1)
  omega
private theorem samePath (b : Bip G S s) (st : strict G 5 S)
    (lo : 21 ≤ #S) (size : #S ≤ 30) (lim : ∀ w, #(S.filter fun z => s z=w) ≤ 16)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) (same : s x = s y) :
    ∃ P : List V, PathOn G S x y P ∧ 4 ≤ P.length ∧ P.length ≤ 6 := by
  let L := side s S (s x)
  let B := side s S (!s x)
  let A := (L.erase x).erase y
  have xl : x ∈ L := mem_filter.mpr ⟨hx,rfl⟩
  have yl : y ∈ L.erase x := mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨hy,same.symm⟩⟩
  have card : #A + 2 = #L := by
    have a := card_erase_add_one yl
    have c := card_erase_add_one xl
    unfold A;omega
  have eq : #L + #B = #S := Lift.two S s (s x)
  have aa : #L ≤ 16 := lim _
  have bb : #B ≤ 16 := lim _
  have dx : 6 ≤ d G B x := by
    rw [show d G B x = d G S x from (opp b Subset.rfl hx rfl).symm]
    exact strict_degree G st _ hx
  have dy : 6 ≤ d G B y := by
    rw [show d G B y = d G S y from (opp b Subset.rfl hy same.symm).symm]
    exact strict_degree G st _ hy
  by_contra bad
  have miss (z : V) (hz : z ∈ A) (u : V) (hu : u ∈ N G B x ∩ N G B z)
      (v : V) (hv : v ∈ N G B y ∩ N G B z) : u = v := by
    by_contra uv
    obtain ⟨zy,zl⟩ := mem_erase.mp hz
    obtain ⟨zx,zl⟩ := mem_erase.mp zl
    obtain ⟨zs,_⟩ := mem_filter.mp zl
    obtain ⟨ub,xu⟩ := mem_filter.mp (mem_inter.mp hu).1
    obtain ⟨vb,yv⟩ := mem_filter.mp (mem_inter.mp hv).1
    obtain ⟨us,_⟩ := mem_filter.mp ub
    obtain ⟨vs,_⟩ := mem_filter.mp vb
    have zu := (mem_filter.mp (mem_inter.mp hu).2).2
    have zv := (mem_filter.mp (mem_inter.mp hv).2).2
    have xv : x ≠ v := fun e => b _ hy _ vs yv (same.symm.trans (congrArg s e))
    have uy : u ≠ y := fun e => b _ hx _ us xu (same.trans (congrArg s e.symm))
    apply bad
    refine ⟨[x,u,z,v,y],⟨?_,by simp [hx,us,zs,vs,hy],?_,rfl,rfl⟩,by simp,by simp⟩
    · simp [xu.ne,zx.symm,xv,ne,zu.ne.symm,uv,uy,zv.ne,zy,yv.ne.symm]
    simp [xu,zu.symm,zv,yv.symm]
  have total := totalLoss (A:=A) (by omega) bb (by omega) dx dy
    (fun z hz => rowLoss (filter_subset ..) (filter_subset ..) (filter_subset ..)
      dx dy (miss z hz))
  have e : edges G S = ∑ z ∈ L, d G B z := shore b Subset.rfl _
  rw [←add_sum_erase _ _ xl,←add_sum_erase _ _ yl] at e
  have density := st ∅ (empty_ssubset.mpr (card_pos.mp (by omega)))
  rw [card_empty,Nat.mul_zero] at density
  unfold A at total card
  omega
theorem shortSeed5 (b : Bip G S s) (st : strict G 5 S)
    (lo : 21 ≤ #S) (size : #S ≤ 30) (lim : ∀ w, #(S.filter fun z => s z=w) ≤ 16)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (start : ∃ Q : List V, PathOn G S x y Q ∧ 4 ≤ Q.length) :
    ∃ P : List V, PathOn G S x y P ∧ 4 ≤ P.length ∧ P.length ≤ 6 := by
  by_cases same : s x = s y
  · exact samePath b st lo size lim hx hy ne same
  obtain ⟨P,p⟩ := Erdos556.OddEarly.Seed.leastSeed start
  refine ⟨P,p.path,p.long,?_⟩
  have parity := Erdos556.OddEarly.Seed.even p b same
  by_contra! long
  exact fiveLong p b st size (by omega)
end Erdos556.OddEarly
end

-- OddFiveRound
section
namespace Erdos556.OddEarly.Five
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddSmall.Low OddBlock
  Repair.TwoColour
private def score (x : ℕ) := x*x + 20*x + 4*budget (if x=0 then 0 else 20+x)
private def check : Bool :=
  (List.range 11).all fun x => (List.range (x+1)).all fun y =>
    (List.range (y+1)).all fun z =>
      decide (score x + score y + score z <
        820 + 2*Erdos556.OddMidLowRound.penalty 5 x y z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem checked : check = true := by decide +kernel
private theorem arithmetic (x y z : ℕ) (a : x ≤ 10) (b : y ≤ x) (d : z ≤ y) :
    score x + score y + score z < 820+2*Erdos556.OddMidLowRound.penalty 5 x y z := by
  have h := checked
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := List.all_eq_true.mp p y (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp q z (List.mem_range.mpr (by omega)))
variable {c : Coloring 41} {g : Color} {B : Finset (Vertex 41)} {s : Vertex 41 → Bool}
private theorem finish (avoid : ¬HasMonoCycle c 11)
    (cores : ∀ g : Color, ∃ B : Finset (Vertex 41), ∃ s : Vertex 41 → Bool,
      Supply c g B s 5 5 ∧ #B ≤ 30 ∧ (B = ∅ ∨ 20 < #B) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        5 * #(univ \ B) + budget #B) : False := by
  choose B s supply upper order pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := Erdos556.OddSmallRound.arrange fun a => #(B a)
  have edgesAll := Erdos556.OddSmallRound.edgeTotal c ij ig jg (k:=5) rfl
  have left (a : Color) :
      4*edges (c.colourGraph a) univ + #(B a)*#(B a) ≤
        4*edges (c.colourGraph a) (B a) + score (#(B a)-20) + 820 := by
    have q := Erdos556.OddSmallRound.balance (k:=5) (order a)
    have h := pay a
    have e : (if #(B a)-20=0 then 0 else 20+(#(B a)-20)) = #(B a) := by
      rcases order a with z|big
      · simp [z]
      split <;> omega
    unfold score
    rw [e]
    unfold Erdos556.OddSmallRound.value at q
    simp only [show 4*5=20 by rfl] at q
    omega
  have paths (a : Color) (x) (hx : x ∈ B a) (y) (hy : y ∈ B a) (ne : x ≠ y) :
      route c a (B a) x y (if s a x = s a y then 9 else 10) := by
    apply (supply a).paths x hx y hy ne <;> split <;> simp_all
  have shr (a : Color) := Erdos556.OddLowRound.shore (k:=5) (by decide) rfl avoid
    (supply a).bip (paths a)
  obtain ⟨_,payPair⟩ := Erdos556.OddMidLowRound.together ij ig jg (k:=5) (by decide)
    rfl avoid (supply i).bip (supply j).bip (supply g).bip
    (shr i) (shr j) (shr g) (upper i) (upper j) (upper g)
  have a := upper i
  have ar := arithmetic _ _ _ (by omega : #(B i)-20 ≤ 10)
    (Nat.sub_le_sub_right h₁ _) (Nat.sub_le_sub_right h₂ _)
  have aa := left i
  have bb := left j
  have zz := left g
  simp only [show 4*5=20 by rfl] at payPair
  omega
private theorem emptyCap (avoid : ¬HasMonoCycle c 11) (g : Color)
    (bip : SmallCap (c.colourGraph g) 5 univ) :
    edges (c.colourGraph g) univ ≤ 5*41+64 := by
  let G := c.colourGraph g
  have small : #(univ : Finset (Vertex 41)) = 41 := by simp
  have no : ¬Occurs G univ 11 := by
    rintro ⟨f,fi,_,e⟩
    exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (e i).2⟩
  have bd : EarlyCap := Fact.out
  exact bd 5 41 (by decide) (by decide) rfl G no
    (fun T le => bip _ (subset_univ T) (le (by decide)))
private theorem supplyFive (avoid : ¬HasMonoCycle c 11)
    (st : strict (c.colourGraph g) 5 B) (b : Bip (c.colourGraph g) B s)
    (sz : #B ≤ 33)
    (seed : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → #B ≤ 30 →
      (∀ w, #(B.filter fun z => s z=w) ≤ 16) →
      (∃ Q : List (Vertex 41), PathOn (c.colourGraph g) B x y Q ∧ 4 ≤ Q.length) →
      ∃ P : List (Vertex 41), PathOn (c.colourGraph g) B x y P ∧
        4 ≤ P.length ∧ P.length ≤ 6) :
    Supply c g B s 5 5 := by
  obtain ⟨size,h⟩ := Erdos556.OddEarly.bipartitePaths (k:=5) (c:=c) (g:=g) (S:=B) (by decide) (by decide) rfl avoid st b (Or.inr sz)
  have shr := Erdos556.OddLowRound.shore (k:=5) (by decide) rfl avoid b h
  refine ⟨b,?_⟩
  intro x hx y hy ne n lo hi isOdd
  obtain ⟨T,t,z⟩ := h _ hx _ hy ne
  obtain ⟨P,p,l,u⟩ := seed x hx y hy ne size shr ⟨T,t,by split at z <;> omega⟩
  exact Erdos556.OddEarly.fromSeed (by decide) (by decide) b st
    (fun w => (shr w).trans (by decide)) hi isOdd p l (by omega) (Or.inr (Or.inl size))
private theorem conclusion
    (paths : ∀ (c : Coloring 41) (g : Color) (B : Finset (Vertex 41)) (s : Vertex 41 → Bool),
      ¬HasMonoCycle c 11 → strict (c.colourGraph g) 5 B → Bip (c.colourGraph g) B s →
      21 ≤ #B → #B ≤ 33 → Supply c g B s 5 5) : RamseyCycle 11 41 := by
  intro c
  by_contra avoid
  apply finish avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,sz,best⟩ := bestShort G 5
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have a := emptyCap avoid g (by
      intro T _ size h
      have r := best T size h
      rw [zero,card_empty,Nat.mul_zero] at r
      simpa using r)
    refine ⟨∅,s,⟨col,by simp⟩,by simp,Or.inl rfl,?_⟩
    unfold G at zero
    simpa [zero,budget] using a
  have pos : 21 ≤ #B := order.resolve_left empty
  have p := paths c g B s avoid st col pos sz
  exact ⟨B,s,p,p.cap (by decide) (by decide) rfl avoid,order,growth avoid pos p best⟩
theorem ramsey_eleven : RamseyCycle 11 41 := by
  apply conclusion
  intro c g B s avoid st b pos sz
  apply supplyFive avoid st b sz
  intro x hx y hy ne size lim start
  exact Erdos556.OddEarly.shortSeed5 b st pos size lim hx hy ne start
end Erdos556.OddEarly.Five
end

-- OddEarlyEnd
section
namespace Erdos556.OddEarly
open Finset Levels
theorem conclude89 {k : Nat} (lo : 8 ≤ k) (hi : k ≤ 9) :
    RamseyCycle (2*k+1) (8*k+1) := by
  intro c
  by_contra avoid
  apply OddEarlyRound.ofEmpty lo hi rfl avoid
  · intro g B s st b
    exact ⟨s,supply89 lo hi rfl avoid st b⟩
  intro g emp
  let G := c.colourGraph g
  have no : ¬Occurs G univ (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (fe i).2⟩
  have bd : EarlyCap := Fact.out
  have t := bd k (8*k+1) (by omega) (by omega) rfl G no (fun T _ => emp T)
  change edges G univ ≤ _
  change edges G univ ≤ _ at t
  split_ifs at t ⊢ <;> omega
end Erdos556.OddEarly
namespace Erdos556
theorem ramsey_seventeen : RamseyCycle 17 65 :=
  OddEarly.conclude89 (k:=8) (by decide) (by decide)
theorem ramsey_nineteen : RamseyCycle 19 73 :=
  OddEarly.conclude89 (k:=9) (by decide) (by decide)
end Erdos556
end

-- OddMidTruncate
section
namespace Erdos556.OddMidTruncate
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddBlock OddEarly
variable {m k : ℕ} {c : Coloring m} {g : Color}
theorem growth (hk : 4 ≤ k) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    {B : Finset (Vertex m)} {s : Vertex m → Bool}
    (pos : B.Nonempty) (p : Low.Supply c g B s k (2*k-5))
    (best : ∀ T, #T ≤ 8*k-7 → ¬OddIn (c.colourGraph g) T →
      edges (c.colourGraph g) T + k*#B ≤ edges (c.colourGraph g) B + k*#T) :
    edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
      k * #(univ \ B) + OddMidLowRound.budget k #B := by
  let G := c.colourGraph g
  let A := Low.raise G B
  let C := Low.raise G A
  have ba : B ⊆ A := subset_union_left
  have ac : A ⊆ C := subset_union_left
  obtain ⟨_,r⟩ := p.grow (by omega) avoid
  obtain ⟨_,v⟩ := r.grow (by omega) avoid
  have bound : #C ≤ 6*k := v.cap hk (by omega) eq avoid
  have first : ∀ x ∈ univ \ A, d G B x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show B ⊆ B from Subset.rfl)
  have second : ∀ x ∈ univ \ C, d G A x ≤ 1 := by
    simpa only [univ_inter] using
      Erdos556.OddTeenGrowth.outside G (H:=univ) (show A ⊆ A from Subset.rfl)
  have cut := Erdos556.OddTeenGrowth.step G ba ac (subset_univ _) first second
  have smallA : #A ≤ 8*k-7 := (card_le_card ac).trans (by omega)
  have bestA : edges G A + k*#B ≤ edges G B + k*#A := best A smallA r.bip.noOdd
  have one := card_sdiff_add_card_eq_card ba
  have two := card_sdiff_add_card_eq_card ac
  have u := card_sdiff_add_card_eq_card (subset_univ A)
  have w := card_sdiff_add_card_eq_card (subset_univ B)
  let U := univ \ A
  let a := #(A \ B)
  let t := 6*k-#B
  have exactU : #U = 2*k+1+t-a := by
    have size : #(univ : Finset (Vertex m)) = m := by simp
    unfold U t a
    omega
  have pay : edges G U + peelCost (2*k) ≤ pairs (2*k) + peelCost #U :=
    OddEarlyRound.adaptivePrice (g:=g) (by omega) avoid U
  have hi : a ≤ t := by unfold a t;omega
  have loss := Erdos556.OddEarlyRound.peak_le (Erdos556.OddEarlyRound.price k t) hi
  change pairs (2*k) + peelCost (2*k+1+t-a) + a*(t-a) -
    (peelCost (2*k) + (k-1)*(2*k+1+t-a)) ≤ Erdos556.OddEarlyRound.peak (Erdos556.OddEarlyRound.price k t) t at loss
  simp only [←exactU] at loss
  have cs := Nat.mul_le_mul_left a (show #(C \ A) ≤ t-a by unfold a t;omega)
  have e : (k-1)*#U + #U = k*#U := by
    rw [←Nat.succ_mul,show (k-1).succ = k by omega]
  have y := congrArg (fun n => k*n) u
  have z := congrArg (fun n => k*n) w
  rw [Nat.mul_add] at y z
  rw [OddMidLowRound.budget,if_neg (card_pos.mpr pos).ne']
  unfold U t a G at *
  omega
theorem ofEmpty (hk : 6 ≤ k) (up : k ≤ 7) (eq : m = 8*k+1)
    (avoid : ¬HasMonoCycle c (2*k+1))
    (base : ∀ g : Color,
      (∀ B : Finset (Vertex m), #B ≤ 8*k-7 → ¬OddIn (c.colourGraph g) B →
        edges (c.colourGraph g) B ≤ k*#B) →
      edges (c.colourGraph g) univ ≤ k*m + (if k=6 then 88 else 121)) : False := by
  apply Erdos556.OddMidLowRound.finish hk up eq avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,short,best⟩ := bestShort G k
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  have r := supply67 hk up eq avoid st col short
  have cap := r.cap (by omega) (by omega) eq avoid
  refine ⟨B,s,r.bip,cap,order,?_,?_⟩
  · intro x hx y hy ne
    apply r.paths x hx y hy ne
    · split <;> omega
    · split <;> omega
    · split
      · rename_i e;exact iff_of_true e (by omega)
      · rename_i e;exact iff_of_false e (by omega)
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have a := base g (by
      intro T small h
      have p := best T small h
      rw [zero,card_empty,Nat.mul_zero] at p
      simpa using p)
    unfold G at zero
    rw [zero,zero_add,sdiff_empty,card_empty,OddMidLowRound.budget,if_pos rfl]
    simpa using a
  exact growth (by omega) eq avoid (nonempty_iff_ne_empty.mpr empty) r best
end Erdos556.OddMidTruncate
end

-- OddEarlyFinish
section
namespace Erdos556.OddEarly
open Finset Levels
theorem conclude67 {k : Nat} (lo : 6 ≤ k) (hi : k ≤ 7) :
    RamseyCycle (2*k+1) (8*k+1) := by
  intro c
  by_contra avoid
  apply OddMidTruncate.ofEmpty lo hi rfl avoid
  intro g emp
  let G := c.colourGraph g
  have no : ¬Occurs G univ (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (fe i).2⟩
  have bd : EarlyCap := Fact.out
  have t := bd k (8*k+1) (by omega) (by omega) rfl G no
      (fun T le => emp T (le (by omega)))
  change edges G univ ≤ _
  change edges G univ ≤ _ at t
  split_ifs at t ⊢ <;> omega
end Erdos556.OddEarly
namespace Erdos556
theorem ramsey_thirteen : RamseyCycle 13 49 :=
  OddEarly.conclude67 (k:=6) (by decide) (by decide)
theorem ramsey_fifteen : RamseyCycle 15 57 :=
  OddEarly.conclude67 (k:=7) (by decide) (by decide)
end Erdos556
end
end

theorem OMA.solution : OMA.R_oeis_a389335_R2_H4_R1.H3 := by
  intro law
  letI : Fact SideStructure := ⟨law⟩
  intro cap
  letI : Fact EarlyCap := ⟨cap⟩
  intro n lo hi odd
  have a : n=11 ∨ n=13 ∨ n=15 ∨ n=17 ∨ n=19 := by omega
  rcases a with rfl | rfl | rfl | rfl | rfl <;> intro c sy
  · obtain ⟨f,r,i,e⟩ := Erdos556.OddEarly.Five.ramsey_eleven ⟨c,sy⟩
    exact ⟨f,r,fun {_ _} h => i _ _ h,e⟩
  · obtain ⟨f,r,i,e⟩ := Erdos556.ramsey_thirteen ⟨c,sy⟩
    exact ⟨f,r,fun {_ _} h => i _ _ h,e⟩
  · obtain ⟨f,r,i,e⟩ := Erdos556.ramsey_fifteen ⟨c,sy⟩
    exact ⟨f,r,fun {_ _} h => i _ _ h,e⟩
  · obtain ⟨f,r,i,e⟩ := Erdos556.ramsey_seventeen ⟨c,sy⟩
    exact ⟨f,r,fun {_ _} h => i _ _ h,e⟩
  · obtain ⟨f,r,i,e⟩ := Erdos556.ramsey_nineteen ⟨c,sy⟩
    exact ⟨f,r,fun {_ _} h => i _ _ h,e⟩
