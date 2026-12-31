import OMAReductions.R_oeis_a389335_R2_H4_R1

-- Step oeis-a389335.R2.H4.R1.H2: hypothesis H2 of reduction oeis-a389335.R2.H4.R1
-- Source: proofs/Erdos556.erdos_556.R3.H4.R1.H2.lean (commit 2b238f967f79d5f322751b4a1f806ff8193641d8, blob 61c7bd2b3e946a163aeae7152c964b79926d8e42)
-- Source: https://github.com/vinnor/proof-ledger/tree/76eb2acc6d9888f388fe8d6e65523c21ba123f00/erdos/erdos-556/lean
-- Credit: vinnor (original Lean proof, MIT License); ported from proofs/Erdos556.erdos_556.R3.H4.R1.H2.lean by @huurou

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
private theorem baseTable : allTo baseCheck 45 = true := by decide +kernel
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
theorem near8 : allTo (nearCheck 6 p8 p6) 45 = true := by decide +kernel
theorem near10 : allTo (nearCheck 8 p10 p8) 45 = true := by decide +kernel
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
private theorem checkedSucc {f : ℕ → Bool} {m : ℕ} (x : f (m + 1) = true)
    (xs : allTo f m = true) : allTo f (m + 1) = true := by
  rw [allTo, x, xs]; rfl
set_option maxHeartbeats 30000000 in
theorem profiles8_45 : allTo (profileCheck 6 p8) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel
set_option maxHeartbeats 30000000 in
theorem profiles10_45 : allTo (profileCheck 8 p10) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel
set_option maxHeartbeats 30000000 in
theorem profiles12_45 : allTo (profileCheck 10 p12) 45 = true := by
  iterate 45 (apply checkedSucc; · decide +kernel)
  decide +kernel
end Erdos556.Levels
end

-- OddEarlyFinite
section
namespace Erdos556.OddEarly
open Levels
def absolute (k n : Nat) :=
  if n < 4*k then min (pairs n) (k*(n-1)) else n*n/4
def base (k n : Nat) :=
  let s := 2*k+3
  if n < 4*k then absolute k n else k*n +
    max (if 8*k-1 ≤ n then 2*k+1 else 0) (3*(n-s)+2-(k-1)*s)
def baseLine (k n : Nat) : Bool :=
  if n < 2*k+1 then decide (pairs n ≤ absolute k n ∧ pairs n ≤ base k n) else
  decide (absolute k (n-1)+k ≤ absolute k n ∧ base k (n-1)+k ≤ base k n ∧
    n*n/4 ≤ absolute k n ∧ min (n*n/4) (k*n) ≤ base k n) &&
  allTo (fun a => let b := n+1-a
    decide (a < 2) || decide (b < 2) ||
      decide (absolute k a+absolute k b ≤ absolute k n ∧
        (absolute k a+base k b ≤ base k n ∨ base k a+absolute k b ≤ base k n))) n &&
  allTo (fun r => let cost := r+2+3*(n-r)
    decide (r < 2*k+3) || decide
      (absolute k (n-r)+cost ≤ absolute k n ∧ base k (n-r)+cost ≤ base k n)) n
set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem baseChecks : ∀ i : Fin 5, allTo (baseLine (i.val+5)) (8*(i.val+5)+1) = true := by
  decide +kernel
theorem atBase {k n : Nat} (lo : 5 ≤ k) (hi : k ≤ 9) (small : n ≤ 8*k+1) :
    baseLine k n = true := by
  have b := baseChecks ⟨k-5,by omega⟩
  change allTo (baseLine (k-5+5)) (8*(k-5+5)+1) = true at b
  rw [Nat.sub_add_cancel lo] at b
  exact extract b small
end Erdos556.OddEarly
end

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
theorem part : insert v A ⊆ U ∧ v ∉ A ∧ Disjoint (insert v A) B ∧ insert v A ∪ B = U := by
  have h : insert v A ⊆ U := insert_subset s.center (s.near ▸ filter_subset _ _)
  rw [s.far]
  exact ⟨h, by simp [s.near, N], disjoint_sdiff, union_sdiff_of_subset h⟩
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
private theorem fromA {x : V} (hx : x ∈ A) : x ∈ U ∧ G.Adj v x :=
  mem_filter.mp (s.near ▸ hx : x ∈ N G U v)
private theorem fromB {r : V} (hr : r ∈ B) :
    r ∈ U ∧ r ≠ v ∧ ∀ x ∈ A, r ≠ x := by
  rw [s.far] at hr
  obtain ⟨hu, h⟩ := mem_sdiff.mp hr
  exact ⟨hu, fun e => h (mem_insert.mpr (.inl e)),
    fun x hx e => h (mem_insert.mpr (.inr (e ▸ hx)))⟩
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
theorem oneCap (h : (H G A B).card = 1) : 2 + excess G A B + T.card ≤ A.card := by
  have hs := s.spend (H G A B) (Subset.refl _) (card_pos.mp (by omega))
  have sub : (H G A B).biUnion (N G A) ⊆ A \ T :=
    biUnion_subset_iff_forall_subset.mpr fun _ hr => s.avoid hr
  exact (Nat.add_le_add_right (hs.trans (card_le_card sub)) _).trans_eq
    (card_sdiff_add_card_eq_card s.guard.1)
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
omit [DecidableRel G.Adj] in
private theorem Square.lift {R : Finset V} {x : V} (h : Square G R x) (sub : R ⊆ A) :
    Square G A x := by
  obtain ⟨a,ha,b,hb,c,hc,edges⟩ := h
  exact ⟨a,sub ha,b,sub hb,c,sub hc,edges⟩
omit [DecidableRel G.Adj] in
private theorem NoFive.restrict {R : Finset V} (h : NoFive G A) (sub : R ⊆ A) : NoFive G R :=
  fun a ha b hb c hc d hd e he => h a (sub ha) b (sub hb) c (sub hc) d (sub hd) e (sub he)
variable [DecidableEq V]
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
omit [DecidableEq V] in
private theorem cancelSquares (k p q : ℕ)
    (pt : ∀ v ∈ U, k * (∑ x ∈ N G U v, d G U x) + p * d G U v ≤
      k * (d G U v * d G U v) + q) :
    p * (∑ x ∈ U, d G U x) ≤ U.card * q := by
  have h := sum_le_sum pt
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    sum_cross_weighted, sum_const, smul_eq_mul] at h
  exact Nat.le_of_add_le_add_left h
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
private theorem peel {v : V} (hv : v ∈ U) :
    (∑ x ∈ U, d G U x) = (∑ x ∈ U \ {v}, d G (U \ {v}) x) + 2 * d G U v := by
  have sub := singleton_subset_iff.mpr hv
  have iso : d G {v} v = 0 := by simp [d,N]
  rw [degrees_cut _ _ _ sub, sum_singleton, sum_singleton, d_cut G U {v} v sub, iso,
    add_zero, add_zero]
omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem restrictSix (free : NoSix G U) {S : Finset V} (sub : S ⊆ U) : NoSix G S :=
  fun a ha b hb c hc d hd e he f hf =>
    free a (sub ha) b (sub hb) c (sub hc) d (sub hd) e (sub he) f (sub hf)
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
theorem sumMono (f : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    prefixSum f i ≤ prefixSum f j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    · rw [prefixSum]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
theorem levelSum (a : Profile p H L l m E A b c t low) {d : Nat} (hd : d < c+t) :
    d*E ≤ prefixSum L d + cost p H m d := by
  induction d with
  | zero => simp
  | succ i ih =>
    have h := ih (by omega)
    have h' := a.levels (i+1) (by omega) hd
    rw [Nat.succ_mul, prefixSum, show cost p H m (i+1) = cost p H m i + p (m-H (i+1)) from rfl]
    omega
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
theorem family8 {F : Nat → Nat → Prop} (hr : Reduction 6 p8 p6 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p8 M :=
  familyBound (by decide) near8 profiles8_45 hr M G hm hg
theorem family10 {F : Nat → Nat → Prop} (hr : Reduction 8 p10 p8 F)
    (M G : Nat) (hm : M ≤ 45) (hg : F M G) : G ≤ p10 M :=
  familyBound (by decide) near10 profiles10_45 hr M G hm hg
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
variable {U : Finset V} {a : V → Nat} {p : Nat → Nat}
omit [DecidableEq V] in
theorem levelSub {i j : Nat} (h : i ≤ j) : level U a j ⊆ level U a i :=
  filter_subset_filter _ (Subset.refl _) |>.trans (by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,lt_of_le_of_lt h (mem_filter.mp hx).2⟩)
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
theorem prefix_eq (f : Nat → Nat) (n : Nat) (hn : 1 ≤ n) :
    ∑ i ∈ range n, f i = f 0 + prefixSum f (n-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.succ_sub_one,Nat.succ_sub_one,prefixSum,add_assoc]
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
omit [DecidableEq V] in
theorem level_area {n : Nat} (hn : 1 ≤ n) (ha : ∀ x ∈ U, a x ≤ n) :
    (∑ x ∈ U, a x) =
      #(level U a 0) + prefixSum (fun i => #(level U a i)) (n-1) := by
  simpa using (level_measure (fun _ => 1) hn ha)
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
theorem upper8 (g6 : Geometry G 6) : Upper G 8 p8 := by
  intro S hs h
  exact family8 (reduce_graph G (by decide) (by decide) (six_upper G) g6)
    _ _ hs ⟨S,rfl,rfl,h⟩
theorem upper10 (g6 : Geometry G 6) (g8 : Geometry G 8) : Upper G 10 p10 := by
  intro S hs h
  exact family10 (reduce_graph G (by decide) (by decide) (upper8 G g6) g8)
    _ _ hs ⟨S,rfl,rfl,h⟩
theorem upper12 (g6 : Geometry G 6) (g8 : Geometry G 8) (g10 : Geometry G 10) :
    Upper G 12 p12 := by
  intro S hs h
  exact family12 (reduce_graph G (by decide) (by decide) (upper10 G g6 g8) g10)
    _ _ hs ⟨S,rfl,rfl,h⟩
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
theorem ten_of_geometry
    (geo : ∀ (c : Coloring 37) (k : Color), Geometry (c.colourGraph k) 6 ∧
       Geometry (c.colourGraph k) 8) : RamseyCycle 10 37 :=
  ramsey_of_upper (p:=p10) (by decide) (by decide) fun c k =>
    upper10 _ (geo c k).1 (geo c k).2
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

-- NinePaths
section
namespace Erdos556.Nine.Detour
variable {V : Type} [DecidableEq V] {U S : Finset V} {w : V → V → Nat}
  {a u : V → Nat} {H : Nat} {side : V → Bool} {x y : V} {P : List V}
structure Walk (S : Finset V) (w : V → V → Nat) (P : List V) : Prop where
  sub : ∀ x ∈ P, x ∈ S
  nd : P.Nodup
  chain : P.IsChain (fun x y => 0 < w x y)
omit [DecidableEq V] in
theorem Walk.mono (p : Walk S w P) (inc : S ⊆ U) : Walk U w P :=
  ⟨fun x m => inc (p.sub x m),p.nd,p.chain⟩
theorem Walk.bound (p : Walk S w P) : P.length ≤ S.card := by
  rw [←List.toFinset_card_of_nodup p.nd]
  exact Finset.card_le_card (fun _ m => p.sub _ (List.mem_toFinset.mp m))
omit [DecidableEq V] in
theorem Walk.reverse (p : Walk S w P) (sym : ∀ x y, w x y = w y x) : Walk S w P.reverse :=
  ⟨fun x m => p.sub x (List.mem_reverse.mp m),by simpa using p.nd,
    List.isChain_reverse.mpr (p.chain.imp (fun x y t => by rw [sym]; exact t))⟩
omit [DecidableEq V] in
theorem Walk.tail (p : Walk S w P) : Walk S w P.tail :=
  ⟨fun _ m => p.sub _ (List.mem_of_mem_tail m),p.nd.tail,p.chain.tail⟩
end Erdos556.Nine.Detour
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
theorem geometry_of_near (near : NearShape) {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {l : Nat} (hl : 6 ≤ l) (even : l % 2 = 0) :
    Geometry G l := by
  intro S C _ sub hc _ cycle avoid
  exact ⟨near G S C hl sub hc avoid, fun _ =>
    ⟨pair_cap G (by omega) hc sub cycle avoid,
     EvenCore.charge G (by omega) even hc sub cycle avoid⟩⟩
theorem ten_of_near (near : NearShape) : RamseyCycle 10 37 :=
  ten_of_geometry fun _ _ => ⟨geometry_of_near near _ (by decide) (by decide),
    geometry_of_near near _ (by decide) (by decide)⟩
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
namespace Erdos556.Levels
open Finset SimpleGraph Six
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {C S : Finset V} {l : Nat}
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
theorem ramsey_ten : RamseyCycle 10 37 := ten_of_near near_shape
theorem ramsey_twelve : RamseyCycle 12 45 := twelve_of_near near_shape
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

-- OddLong
section
namespace Erdos556.OddLong
open Finset SimpleGraph Six Levels OddBlock OddLinkage
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S Y T : Finset V} {k n : Nat}
def LongOdd (S : Finset V) := ∃ l : Nat, 17 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l
theorem terminal (size : 2 ≤ #S) (low : #(S.filter fun x => d G S x ≤ 20) ≤ 1) :
    ∃ n : Nat, ∃ p : Nat → V, 0 < n ∧
      (∀ i, i < n → p i ∈ S) ∧
      (∀ i j, i < n → j < n → p i = p j → i = j) ∧
      (∀ i, i+1 < n → G.Adj (p i) (p (i+1))) ∧
      21 ≤ #((range n).filter fun i => G.Adj (p 0) (p i)) := by
  classical
  let ok := fun L : List V => L.Nodup ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ S
  have bound (L : List V) (h : ok L) : L.length ≤ #S := by
    rw [← List.toFinset_card_of_nodup h.1]
    exact card_le_card fun x hx => h.2.2 _ (List.mem_toFinset.mp hx)
  obtain ⟨x,xs,xh⟩ := exists_mem_notMem_of_card_lt_card (show
    #(S.filter fun x => d G S x ≤ 20) < #S by omega)
  have dx : 20 < d G S x := lt_of_not_ge fun e => xh (mem_filter.mpr ⟨xs,e⟩)
  obtain ⟨y,h⟩ := card_pos.mp (show 0 < #(N G S x) by change 0 < d G S x;omega)
  obtain ⟨ys,xy⟩ := mem_filter.mp h
  have small : ok [x,y] := ⟨by simp [xy.ne],by simp [xy],by simp [xs,ys]⟩
  let P := fun j : Nat => ∃ L, ok L ∧ L.length = j
  obtain ⟨m,hm,hmx⟩ := exists_max_image ((range (#S+1)).filter P) id
    ⟨2,mem_filter.mpr ⟨mem_range.mpr (by omega),[x,y],small,rfl⟩⟩
  have best (L : List V) (h : ok L) : L.length ≤ m :=
    hmx _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (bound L h)),L,h,rfl⟩)
  have m2 : 2 ≤ m := best _ small
  obtain ⟨L,ol,len⟩ := (mem_filter.mp hm).2
  have nz : L ≠ [] := by intro e;rw [e] at len;simp at len;omega
  obtain ⟨a,r,good,eq,deg⟩ : ∃ a r, ok (a::r) ∧ (a::r).length=m ∧ 21 ≤ d G S a := by
    by_cases hd : 21 ≤ d G S (L.head nz)
    · exact ⟨_,L.tail,by rwa [List.cons_head_tail],by rwa [List.cons_head_tail],hd⟩
    have endhigh : 21 ≤ d G S (L.getLast nz) := by
      by_contra he
      have e := card_le_one.mp low _ (mem_filter.mpr ⟨ol.2.2 _ (List.head_mem nz),
        (by omega : d G S (L.head nz) ≤ 20)⟩) _ (mem_filter.mpr
          ⟨ol.2.2 _ (List.getLast_mem nz),by omega⟩)
      rw [List.head_eq_getElem,List.getLast_eq_getElem] at e
      have := ol.1.getElem_inj_iff.mp e
      omega
    have or : ok L.reverse :=
      ⟨List.nodup_reverse.mpr ol.1,List.isChain_reverse.mpr (ol.2.1.imp fun _ _ e => e.symm),
        fun _ h => ol.2.2 _ (List.mem_reverse.mp h)⟩
    obtain ⟨t,et⟩ := List.head?_eq_some_iff.mp (show L.reverse.head? = some (L.getLast nz) by
      rw [List.head?_reverse,List.getLast?_eq_getLast_of_ne_nil nz])
    exact ⟨_,t,et ▸ or,by rw [← et,List.length_reverse,len],endhigh⟩
  let p := fun i : Nat => (a::r)[i]?.getD a
  have atI (i : Nat) (hi : i < m) : p i = (a::r)[i]'(by omega) := by
    simp [p,List.getElem?_eq_getElem (show i < (a::r).length by omega)]
  have z : p 0 = a := rfl
  refine ⟨m,p,by omega,?_,?_,?_,?_⟩
  · intro i hi; rw [atI i hi]; exact good.2.2 _ (List.getElem_mem _)
  · intro i j hi hj e; rw [atI i hi,atI j hj] at e; exact good.1.getElem_inj_iff.mp e
  · intro i hi; rw [atI i (by omega),atI _ hi]; exact good.2.1.getElem _ (by omega)
  · have sub : N G S a ⊆ ((range m).filter fun i => G.Adj (p 0) (p i)).image p := by
      intro b hb
      obtain ⟨bs,ab⟩ := mem_filter.mp hb
      have bm : b ∈ a :: r := by
        by_contra no
        have hh := best (b::a::r) ⟨List.nodup_cons.mpr ⟨no,good.1⟩,
          List.IsChain.cons_cons ab.symm good.2.1,by
            intro t ht
            rcases List.mem_cons.mp ht with rfl|ht
            · exact bs
            · exact good.2.2 _ ht⟩
        rw [List.length_cons,eq] at hh;omega
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp bm
      have im : i < m := by omega
      have ep : p i = b := (atI i im).trans e
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr im,by rwa [ep,z]⟩,ep⟩
    exact deg.trans ((card_le_card sub).trans card_image_le)
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem chord {p : Nat → V} {i j : Nat}
    (mem : ∀ t, t < n → p t ∈ S)
    (inj : ∀ r s, r < n → s < n → p r = p s → r = s)
    (step : ∀ t, t+1 < n → G.Adj (p t) (p (t+1)))
    (hi : 1 ≤ i) (ij : i < j) (hj : j < n) (a : G.Adj (p 0) (p i))
    (b : G.Adj (p 0) (p j)) : Occurs G S (j-i+2) := by
  let w := fun r : Nat => if r = 0 then p 0 else p (i+r-1)
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro t ht;unfold w;split <;> exact mem _ (by omega)
  · intro r s hr hs h
    unfold w at h;split_ifs at h <;> have := inj _ _ (by omega) (by omega) h <;> omega
  · intro t ht
    by_cases h : t = 0
    · subst t;simpa [w] using a
    rw [show w t = p (i+t-1) by simp [w,h],
      show w (t+1) = p (i+t-1+1) by simp [w,show i+t-1+1=i+t by omega]]
    exact step _ (by omega)
  · simpa [w,Nat.add_sub_of_le ij.le] using b.symm
theorem big_even (size : 2 ≤ #S) (low : #(S.filter fun x => d G S x ≤ 20) ≤ 1)
    (miss : ¬ LongOdd G S) : ∃ l, 32 ≤ l ∧ l%2 = 0 ∧ Occurs G S l := by
  obtain ⟨n,p,_,mem,inj,step,many⟩ := terminal G size low
  let I := (range n).filter fun i => G.Adj (p 0) (p i)
  have d1 : 1 < n := by
    have e : #I ≤ n := (card_filter_le ..).trans (card_range n).le
    change 21 ≤ #I at many; omega
  have one := step 0 d1
  have cap (i) (h : i ∈ I) (even : i%2=0) : i ≤ 14 := by
    obtain ⟨r,a⟩ := mem_filter.mp h
    by_contra hh
    exact miss ⟨_,by omega,by omega,chord G mem inj step le_rfl (by omega : 1 < i)
      (mem_range.mp r) one a⟩
  obtain ⟨t,ht,ts⟩ := exists_mem_notMem_of_card_lt_card
    (show #(range 19) < #I by rw [card_range];exact lt_of_lt_of_le (by decide : 19 < 21) many)
  have t19 : 19 ≤ t := by rw [mem_range] at ts;omega
  have to' : t%2 = 1 := by have := cap t ht;omega
  let J := (range 31).filter fun i => i%2=1 ∨ 6 ≤ i ∧ i ≤ 14
  have cardJ : #J = 20 := by decide +kernel
  obtain ⟨j,hj,jn⟩ := exists_mem_notMem_of_card_lt_card
    (show #J < #I from cardJ.trans_lt many)
  have oj : j%2=1 := by
    by_contra h
    have b := cap j hj (by omega)
    have sm : j < 6 := by
      by_contra ge
      exact jn (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr ⟨by omega,b⟩⟩)
    obtain ⟨_,adj⟩ := mem_filter.mp hj
    have pos : 1 ≤ j := by
      by_contra hh
      rw [show j = 0 by omega] at adj
      exact adj.ne rfl
    have cyc := chord G mem inj step pos (by omega : j < t) (mem_range.mp (mem_filter.mp ht).1)
      adj (mem_filter.mp ht).2
    exact miss ⟨_,by omega,by omega,cyc⟩
  have large : 31 ≤ j := by
    by_contra h
    exact jn (mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl oj⟩)
  have cyc := chord G mem inj step (by decide : 1 ≤ 1) (by omega : 1 < j)
    (mem_range.mp (mem_filter.mp hj).1) one (mem_filter.mp hj).2
  exact ⟨_,by omega,by omega,cyc⟩
section Arcs
omit [DecidableEq V] [DecidableRel G.Adj]
variable [NeZero n] {v : Fin n → V} {P : List V} {x y : V} {i j : Fin n}
theorem forward {h : Nat}
    (wide : 32 ≤ n) (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i)))
    (big : 16 ≤ h) (small : h < n) (arrive : i + Fin.ofNat n h = j)
    (head : P.head? = some (v j)) (last : P.getLast? = some (v i))
    (nd : P.Nodup) (chain : P.IsChain G.Adj) (inside : ∀ z ∈ P, z ∈ S)
    (only : ∀ t, v t ∈ P → t = i ∨ t = j) :
    Occurs G S (P.length+h-1) := by
  have nz : P ≠ [] := by intro e; simp [e] at head
  have pos : 0 < P.length := List.length_pos_of_ne_nil nz
  let w := fun r : Nat => if e : r < P.length then P[r] else v (i + Fin.ofNat n (r+1-P.length))
  have atP (r) (hr : r < P.length) : w r = P[r] := dif_pos hr
  have wh : w 0 = v j := by
    obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp head
    rfl
  have arc (r) (hr : P.length ≤ r+1) : w r = v (i + Fin.ofNat n (r+1-P.length)) := by
    by_cases e : r < P.length
    · rw [atP _ e,show r+1-P.length=0 by omega,Fin.ofNat_zero,add_zero]
      rw [List.getLast?_eq_getLast_of_ne_nil nz,List.getLast_eq_getElem] at last
      simpa [show r = P.length-1 by omega] using Option.some.inj last
    exact dif_neg e
  have distinct {a b} (ha : a < n) (hb : b < n)
      (e : i + Fin.ofNat n a = i + Fin.ofNat n b) : a = b := by
    have f := congrArg Fin.val (add_left_cancel e)
    simpa [Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using f
  have away (r s : Nat) (hr : r < P.length) (hs : P.length ≤ s)
      (end' : s < P.length+h-1) (eq : w r = w s) : False := by
    rw [atP _ hr,arc _ (by omega)] at eq
    rcases only (i + Fin.ofNat n (s+1-P.length)) (eq ▸ List.getElem_mem hr) with e|e
    · have f := distinct (a:=s+1-P.length) (b:=0) (by omega) (by omega) (by simpa using e)
      omega
    · have f := distinct (by omega) small (e.trans arrive.symm);omega
  have step (r) (hr : P.length ≤ r+1) :
      G.Adj (w r) (v (i+Fin.ofNat n (r+2-P.length))) := by
    have f := vadj (i + Fin.ofNat n (r+1-P.length))
    rw [next_eq_add_one (by omega),add_assoc,← EvenCore.ofSucc (by omega),
      show r+1-P.length+1=r+2-P.length by omega] at f
    rwa [arc _ hr]
  refine occurs_nat G (w:=w) ?_ ?_ ?_ ?_
  · intro r _
    by_cases hr : r < P.length
    · rw [atP _ hr];exact inside _ (List.getElem_mem _)
    rw [arc _ (by omega)];exact vs _
  · intro r s hr hs e
    by_cases a : r < P.length
    · by_cases b : s < P.length
      · rw [atP _ a,atP _ b] at e
        exact nd.getElem_inj_iff.mp e
      exact False.elim (away r s a (by omega) hs e)
    by_cases b : s < P.length
    · exact False.elim (away s r b (by omega) hr e.symm)
    rw [arc r (by omega),arc s (by omega)] at e
    have := distinct (by omega) (by omega) (vi e)
    omega
  · intro r _
    by_cases e : r+1 < P.length
    · rw [atP _ (by omega),atP _ e]
      exact chain.getElem _ e
    rw [arc (r+1) (by omega)]
    exact step r (by omega)
  · have f := step (P.length+h-1-1) (by omega)
    rw [show P.length+h-1-1+2-P.length=h by omega,arrive] at f
    rwa [wh]
theorem move {h : Nat} (le : h < n) (e : i.val+h=j.val ∨ i.val+h=j.val+n) :
    i + Fin.ofNat n h = j := by
  apply Fin.ext
  rw [Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt le]
  rcases e with e|e <;> simp [e,Nat.mod_eq_of_lt j.isLt]
theorem parity (wide : 32 ≤ n) (even : n%2=0)
    (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i))) (miss : ¬ LongOdd G S)
    (head : P.head? = some (v j)) (last : P.getLast? = some (v i))
    (nd : P.Nodup) (chain : P.IsChain G.Adj) (inside : ∀ z ∈ P, z ∈ S)
    (only : ∀ t, v t ∈ P → t = i ∨ t = j) (ne : i ≠ j) :
    (j.val+P.length)%2 = (i.val+1)%2 := by
  have pos : 2 ≤ P.length := by
    obtain ⟨a,rfl⟩ := List.head?_eq_some_iff.mp head
    cases a with
    | nil => exact False.elim (ne (vi (Option.some.inj last).symm))
    | cons => simp
  have ineq : i.val ≠ j.val := fun e => ne (Fin.ext e)
  let h := if i.val < j.val then j.val-i.val else j.val+n-i.val
  have ar : 0 < h ∧ h < n ∧ (i.val+h=j.val ∨ i.val+h=j.val+n) := by unfold h;split <;> omega
  by_contra wrong
  by_cases he : 16 ≤ h
  · exact miss ⟨_,by omega,by omega,forward G wide vi vs vadj he ar.2.1
      (move ar.2.1 ar.2.2) head last nd chain inside only⟩
  have rev := forward G wide vi vs vadj (by omega : 16 ≤ n-h) (by omega)
    (move (i:=j) (j:=i) (by omega : n-h < n) (by omega))
    (by rw [List.head?_reverse,last] : P.reverse.head? = some (v i))
    (by rw [List.getLast?_reverse,head]) (List.nodup_reverse.mpr nd)
    (List.isChain_reverse.mpr (chain.imp fun _ _ e => e.symm))
    (fun _ hm => inside _ (List.mem_reverse.mp hm))
    (fun t ht => (only t (List.mem_reverse.mp ht)).symm)
  rw [List.length_reverse] at rev
  exact miss ⟨_,by omega,by omega,rev⟩
end Arcs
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
omit [DecidableEq V] in
theorem exitCopy (e : Exit (cutGraph G f) T Y x L) (eq : ∀ z ∈ T, g z = f z) :
    Exit (cutGraph G g) T Y x L := by
  refine ⟨e.head,e.nd,?_,e.inside,e.stop,e.interior⟩
  rw [List.isChain_iff_getElem]
  intro i hi
  obtain ⟨a,h⟩ := e.chain.getElem i hi
  refine ⟨a,?_⟩
  rwa [eq _ (e.inside _ (List.getElem_mem _)),eq _ (e.inside _ (List.getElem_mem _))]
omit [DecidableEq V] in
theorem goodCopy (good : Good (cutGraph G f) T Y) (eq : ∀ z ∈ T, g z = f z) :
    Good (cutGraph G g) T Y := by
  intro u hu v hv hne
  obtain ⟨a,b,ea,eb,d⟩ := good u hu v hv hne
  exact ⟨a,b,exitCopy G ea eq,exitCopy G eb eq,d⟩
theorem paint (nd : L.Nodup) (outx : x ∉ L) (outy : y ∉ L)
    (ch : (x::(L++[y])).IsChain G.Adj)
    (eq : (f x+L.length+1)%2=f y%2) :
    ∃ g, (∀ z ∉ L, g z = f z) ∧ (x::(L++[y])).IsChain (cutGraph G g).Adj := by
  induction L generalizing x f with
  | nil =>
    refine ⟨f,fun _ _ => rfl,List.IsChain.cons_cons ⟨(List.isChain_cons_cons.mp ch).1,?_⟩
      (by simp)⟩
    simp only [List.length_nil] at eq;omega
  | cons a b ih =>
    obtain ⟨an,bn⟩ := List.nodup_cons.mp nd
    simp only [List.mem_cons,not_or] at outx outy
    obtain ⟨xa,tail⟩ := List.isChain_cons_cons.mp ch
    let c := fun z => if z=a then f x+1 else f z
    have ca : c a = f x+1 := by simp [c]
    have cy : c y = f y := by simp [c,outy.1]
    have alt : (c a+b.length+1)%2=c y%2 := by
      rw [ca,cy]; rw [List.length_cons] at eq;omega
    obtain ⟨g,gc,ch'⟩ := ih bn an outy.2 tail alt
    refine ⟨g,?_,List.IsChain.cons_cons ⟨xa,?_⟩ ch'⟩
    · intro z hz
      simp only [List.mem_cons,not_or] at hz
      rw [gc _ hz.2];simp [c,hz.1]
    · rw [gc _ outx.2,gc _ an,ca,show c x=f x by simp [c,outx.1]]
      omega
theorem earMod [NeZero n] {v : Fin n → V}
    (wide : 32 ≤ n) (even : n%2=0)
    (vi : Function.Injective v) (vs : ∀ i, v i ∈ S)
    (vadj : ∀ i, G.Adj (v i) (v (next i))) (miss : ¬ LongOdd G S)
    (ts : T ⊆ S) (yt : univ.image v ⊆ T)
    (good : Good (cutGraph G f) T (univ.image v)) (col : ∀ i, f (v i)%2=i.val%2)
    (xt : x ∈ T) (yt' : y ∈ T) (ne : x ≠ y) (ear : Ear G T S x y L) :
    (f x+L.length+1)%2=f y%2 := by
  obtain ⟨a,b,ea,eb,ds⟩ := good x xt y yt' ne
  have ha : a ≠ [] := by intro e;have := ea.head;simp [e] at this
  have hb : b ≠ [] := by intro e;have := eb.head;simp [e] at this
  obtain ⟨j,_,ja⟩ := mem_image.mp (ea.stop _ (List.getLast?_eq_getLast_of_ne_nil ha))
  obtain ⟨i,_,ib⟩ := mem_image.mp (eb.stop _ (List.getLast?_eq_getLast_of_ne_nil hb))
  have al : a.getLast? = some (v j) := by rw [ja,List.getLast?_eq_getLast_of_ne_nil ha]
  have bl : b.getLast? = some (v i) := by rw [ib,List.getLast?_eq_getLast_of_ne_nil hb]
  have ij : i ≠ j := by
    intro e
    exact List.disjoint_left.mp ds (List.mem_of_mem_getLast? al)
      (List.mem_of_mem_getLast? (e ▸ bl))
  have chain : (a.reverse ++ (L ++ b)).IsChain G.Adj := by
    have ac : a.reverse.IsChain G.Adj :=
      List.isChain_reverse.mpr (ea.chain.imp fun _ _ e => e.1.symm)
    have bc : b.IsChain G.Adj := eb.chain.imp fun _ _ e => e.1
    have c : ([x] ++ (L ++ [y])).IsChain G.Adj := ear.chain
    obtain ⟨_,d,e⟩ := List.isChain_append.mp c
    obtain ⟨r,_,s⟩ := List.isChain_append.mp d
    apply ac.append (r.append bc (by rw [eb.head];exact s))
    rw [List.getLast?_reverse,ea.head,List.head?_append,eb.head]
    simpa only [List.getLast?_singleton,List.head?_append,List.head?_cons] using e
  have away : a.reverse.Disjoint L := List.disjoint_left.mpr fun z hz hl =>
    (mem_sdiff.mp (ear.outside z hl)).2 (ea.inside _ (List.mem_reverse.mp hz))
  have away' : L.Disjoint b := List.disjoint_left.mpr fun z hl hz =>
    (mem_sdiff.mp (ear.outside z hl)).2 (eb.inside _ hz)
  have dis : a.reverse.Disjoint b := List.disjoint_left.mpr fun _ hm =>
    List.disjoint_left.mp ds (List.mem_reverse.mp hm)
  have nd := (List.nodup_reverse.mpr ea.nd).append (ear.nd.append eb.nd away')
    (List.disjoint_append_right.mpr ⟨away,dis⟩)
  have inside : ∀ z ∈ a.reverse ++ (L ++ b), z ∈ S := by
    intro z hz
    simp only [List.mem_append,List.mem_reverse] at hz
    rcases hz with h|h|h
    · exact ts (ea.inside _ h)
    · exact (mem_sdiff.mp (ear.outside _ h)).1
    · exact ts (eb.inside _ h)
  have only : ∀ t, v t ∈ a.reverse ++ (L ++ b) → t=i ∨ t=j := by
    intro t ht
    have m : v t ∈ univ.image v := mem_image_of_mem _ (mem_univ t)
    simp only [List.mem_append,List.mem_reverse] at ht
    rcases ht with h|h|h
    · exact Or.inr (vi (Option.some.inj ((ea.interior _ h m).symm.trans al)))
    · exact False.elim ((mem_sdiff.mp (ear.outside _ h)).2 (yt m))
    · exact Or.inl (vi (Option.some.inj ((eb.interior _ h m).symm.trans bl)))
  have par := parity G wide even vi vs vadj miss
    (by rw [List.head?_append,List.head?_reverse,al];rfl :
      (a.reverse ++ (L ++ b)).head?=some (v j))
    (by rw [List.getLast?_append,List.getLast?_append,bl];rfl)
    nd chain inside only ij
  rw [List.length_append,List.length_append,List.length_reverse] at par
  have ca := chainMod G ea.head al ea.chain
  have cb := chainMod G eb.head bl eb.chain
  have ci := col i
  have cj := col j
  omega
omit [DecidableEq V] in
theorem notCut (odd : OddIn G S)
    (proper : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x%2 ≠ f y%2) : False := by
  obtain ⟨l,hl,par,v,_,vs,adj⟩ := odd
  let a : Fin l := ⟨0,by omega⟩
  have alt (i : Fin l) := proper _ (vs i) _ (vs (next i)) (adj i)
  have val (i : Nat) (hi : i < l) : f (v ⟨i,hi⟩)%2=(f (v a)+i)%2 := by
    induction i with
    | zero => rfl
    | succ r ih =>
      have q : r < l := by omega
      have t := alt ⟨r,q⟩
      rw [show next (⟨r,q⟩ : Fin l)=⟨r+1,hi⟩ from Fin.ext (next_val_of_lt hi)] at t
      have := ih q
      omega
  have last := val (l-1) (by omega)
  have h := alt ⟨l-1,by omega⟩
  rw [show next (⟨l-1,by omega⟩ : Fin l)=a from Fin.ext (next_val_of_last
    (by change l-1+1=l;omega))] at h
  omega
theorem force [NeZero n] (wide : 32 ≤ n) (even : n%2=0)
    (ring : Occurs G S n) (odd : OddIn G S) (nc : NoCut G S) : LongOdd G S := by
  classical
  by_contra miss
  obtain ⟨v,vi,vs,vadj⟩ := ring
  let Y := univ.image v
  have size : 2 ≤ #Y := by
    unfold Y;rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin];omega
  have sub : Y ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact vs _
  let P := fun T => Y ⊆ T ∧ ∃ f : V → Nat,
    Good (cutGraph G f) T Y ∧ ∀ i, f (v i)%2=i.val%2
  let c := fun x => if e : ∃ i, v i=x then e.choose.val else 0
  have py : P Y := by
    refine ⟨Subset.refl _,c,fun u hu w hw uw =>
      ⟨[u],[w],root _ hu,root _ hw,by simp [uw.symm]⟩,?_⟩
    intro i
    have e : ∃ j, v j=v i := ⟨i,rfl⟩
    simp only [c,dif_pos e,vi e.choose_spec]
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powerset.filter P) card
    ⟨Y,mem_filter.mpr ⟨mem_powerset.mpr sub,py⟩⟩
  obtain ⟨ts,yt,f,good,col⟩ := mem_filter.mp hT
  have t := mem_powerset.mp ts
  by_cases e : T = S
  · subst T
    apply notCut G (f:=f) odd
    intro x hx y hy xy
    have ear : Ear G S S x y [] := ⟨by simp,by simp [xy],by simp⟩
    have par := earMod G wide even vi vs vadj miss (Subset.refl _) yt good col hx hy xy.ne ear
    simp only [List.length_nil] at par;omega
  obtain ⟨u,ut,w,wt,uw,L,np,h⟩ := cross G nc t (size.trans (card_le_card yt)) e
  have par := earMod G wide even vi vs vadj miss t yt good col ut wt uw h
  have out (r) (hr : r ∈ T) : r ∉ L :=
    fun m => (mem_sdiff.mp (h.outside _ m)).2 hr
  obtain ⟨g,eq,chain⟩ := paint G h.nd (out _ ut) (out _ wt) h.chain par
  have same : ∀ r ∈ T, g r = f r := fun _ hr => eq _ (out _ hr)
  let U := T ∪ L.toFinset
  have us : U ⊆ S := union_subset t (fun _ h' =>
    (mem_sdiff.mp (h.outside _ (List.mem_toFinset.mp h'))).1)
  have tu : T ⊆ U := subset_union_left
  have ear : Ear (cutGraph G g) T U u w L := ⟨h.nd,chain,fun z hz =>
    mem_sdiff.mpr ⟨mem_union_right _ (List.mem_toFinset.mpr hz),
      (mem_sdiff.mp (h.outside _ hz)).2⟩⟩
  have gu := extend _ (goodCopy G good same) tu yt ut wt uw ear (fun _ hm =>
    (mem_union.mp hm).imp_right List.mem_toFinset.mp)
  have gc : ∀ i, g (v i)%2=i.val%2 := fun i => by
    rw [same _ (yt (mem_image_of_mem _ (mem_univ i))),col]
  have equal := eq_of_subset_of_card_le tu (best U (mem_filter.mpr
    ⟨mem_powerset.mpr us,yt.trans tu,g,gu,gc⟩))
  obtain ⟨a,b,he⟩ := List.exists_cons_of_ne_nil np
  have al : a ∈ L := by rw [he];simp
  have au : a ∈ U := mem_union_right _ (List.mem_toFinset.mpr al)
  exact out a (equal.symm ▸ au) al
end Colouring
theorem long (hk : 20 ≤ k) (low : #(S.filter fun x => d G S x ≤ k) ≤ 1)
    (odd : OddIn G S) (nc : NoCut G S) :
    ∃ l : Nat, 17 ≤ l ∧ l % 2 = 1 ∧ Occurs G S l := by
  have size := odd_size G odd
  have b : #(S.filter fun x => d G S x ≤ 20) ≤ 1 :=
    le_trans (card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
      (mem_filter.mp hx).2.trans hk⟩) low
  by_contra miss
  obtain ⟨n,hn,even,ring⟩ := big_even G (by omega) b miss
  have : NeZero n := ⟨by omega⟩
  exact miss (force G hn even ring odd nc)
end Erdos556.OddLong
end

-- NineEmpty
section
namespace Erdos556.Nine.Gap
open Finset Detour
variable {V : Type} [DecidableEq V] {S U : Finset V} {a : V → Nat}
  {w : V → V → Nat} {ℓ : Nat} {P M : List V} {x y : V}
structure Short (U : Finset V) (w : V → V → Nat) (a : V → Nat) (ℓ : Nat) : Prop where
  sym : ∀ x y, w x y = w y x
  loop : ∀ x, w x x = 0
  weight : ∀ x y, 0 < w x y → w x y ≤ a x + a y
  pack : ∀ P, Walk U w P → (P.map a).sum ≤ ℓ
namespace Short
private theorem endSum (s : Short U w a ℓ) (p : Walk S w P)
    (maximal : ∀ Q, Walk S w Q → Q.length ≤ P.length) (hd : P.head? = some x) :
    ∑ z ∈ S, w x z = (P.map (w x)).sum := by
  rw [←List.sum_toFinset _ p.nd]
  symm
  apply Finset.sum_subset (fun _ m => p.sub _ (List.mem_toFinset.mp m))
  intro z mz out
  by_contra! bad
  have ext : Walk S w (z::P) := by
    refine ⟨?_,List.nodup_cons.mpr ⟨fun m => out (List.mem_toFinset.mpr m),p.nd⟩,
      List.isChain_cons.mpr ⟨?_,p.chain⟩⟩
    · intro y m
      rcases List.mem_cons.mp m with rfl|t
      · exact mz
      · exact p.sub _ t
    · rw [hd]
      simpa [s.sym z x] using Nat.pos_of_ne_zero bad
  have := maximal _ ext
  simp at this
private theorem closedSum (s : Short U w a ℓ) (p : Walk S w P)
    (maximal : ∀ Q, Walk S w Q → Q.length ≤ P.length)
    (hd : P.head? = some x) (tl : P.getLast? = some y) (e : 0 < w y x)
    (z : V) (m : z ∈ P) : ∑ t ∈ S, w z t = (P.map (w z)).sum := by
  obtain ⟨A,D,rfl⟩ := List.mem_iff_append.mp m
  by_cases empty : A = []
  · subst A; exact s.endSum p maximal rfl
  have h : A.head? = some x := by rwa [List.head?_append_of_ne_nil _ empty] at hd
  have t : (z :: D).getLast? = some y := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp)] at tl
  have perm : (A ++ z::D).Perm (z::D ++ A) := List.perm_append_comm
  have path : Walk S w (z::D ++ A) := by
    obtain ⟨l,r,_⟩ := List.isChain_append.mp p.chain
    exact ⟨fun i n => p.sub _ (perm.mem_iff.mpr n),perm.nodup p.nd,
      List.isChain_append.mpr ⟨r,l,by simpa [h,t] using e⟩⟩
  rw [(perm.map _).sum_eq]
  exact s.endSum path (fun _ q => (maximal _ q).trans perm.length_eq.le) rfl
private def Best (S : Finset V) (w : V → V → Nat) (a : V → Nat)
    (P : List V) (x y : V) : Prop :=
  Walk S w P ∧ P.head? = some x ∧ P.getLast? = some y ∧
    (∀ Q, Walk S w Q → Q.length ≤ P.length) ∧
    ∀ Q i j, Walk S w Q → Q.head? = some i → Q.getLast? = some j →
      Q.length = P.length → a x + a y ≤ a i + a j
private theorem existsBest (S : Finset V) (w : V → V → Nat) (a : V → Nat)
    (ne : S.Nonempty) : ∃ P x y, Best S w a P x y := by
  classical
  let F := fun n => ∃ P, Walk S w P ∧ P.length = n
  obtain ⟨z,m⟩ := ne
  have one : F 1 := ⟨[z],⟨by simpa,by simp,by simp⟩,rfl⟩
  have bd := card_pos.mpr (show S.Nonempty from ⟨z,m⟩)
  let k := Nat.findGreatest F S.card
  obtain ⟨P,p,e⟩ := Nat.findGreatest_spec bd one
  have pos : 1 ≤ k := Nat.le_findGreatest bd one
  have np : P ≠ [] := by rintro rfl; exact Nat.ne_of_lt pos e
  let good := fun n => ∃ Q x y, Walk S w Q ∧ Q.head? = some x ∧ Q.getLast? = some y ∧
    Q.length = k ∧ a x + a y = n
  have ex : ∃ n, good n := ⟨_,P,_,_,p,List.head?_eq_some_head np,List.getLast?_eq_some_getLast np,e,rfl⟩
  obtain ⟨Q,x,y,q,hd,tl,len,val⟩ := Nat.find_spec ex
  refine ⟨Q,x,y,q,hd,tl,?_,?_⟩
  · intro R r
    rw [len]
    exact Nat.le_findGreatest r.bound ⟨R,r,rfl⟩
  · intro R i j r l t h
    rw [val]
    exact Nat.find_min' ex ⟨R,i,j,r,l,t,h.trans len,rfl⟩
omit [DecidableEq V] in
private theorem flip (s : Short U w a ℓ) (p : Best S w a P x y) :
    Best S w a P.reverse y x := by
  obtain ⟨p,l,t,m,e⟩ := p
  refine ⟨p.reverse s.sym,by simpa using t,by simpa using l,by simpa,?_⟩
  intro Q i j q h k n
  rw [Nat.add_comm]
  exact e _ _ _ q h k (by simpa using n)
omit [DecidableEq V] in
private theorem rotate (s : Short U w a ℓ) (best : Best S w a P x y)
    {A D : List V} {u v : V} (eq : P = (A ++ [u]) ++ (v::D))
    (link : 0 < w x v) : a x ≤ a u ∧
      ∃ Q, Walk S w Q ∧ Q.head? = some u ∧ Q.getLast? = some y ∧ Q.length = P.length := by
  subst P
  obtain ⟨p,hd,tl,_,min⟩ := best
  let H := A ++ [u]
  have nh : H ≠ [] := by simp [H]
  have h : H.head? = some x := by rw [List.head?_append_of_ne_nil _ nh] at hd; exact hd
  have t : (v :: D).getLast? = some y := by
    rwa [List.getLast?_append_of_ne_nil _ (by simp)] at tl
  have perm : (H.reverse ++ v::D).Perm (H ++ v::D) :=
    List.Perm.append_right _ (List.reverse_perm _)
  have q : Walk S w (H.reverse ++ v::D) := by
    obtain ⟨l,r,_⟩ := List.isChain_append.mp p.chain
    have ch : H.reverse.IsChain (fun i j => 0 < w i j) :=
      List.isChain_reverse.mpr (l.imp fun i j z => by rw [s.sym]; exact z)
    exact ⟨fun _ m => p.sub _ (perm.mem_iff.mp m),perm.symm.nodup p.nd,
      List.isChain_append.mpr ⟨ch,r,by simpa [h] using link⟩⟩
  have l : (H.reverse ++ v::D).head? = some u := by simp [H]
  have r : (H.reverse ++ v::D).getLast? = some y := by
    rw [List.getLast?_append_of_ne_nil _ (by simp),t]
  exact ⟨Nat.le_of_add_le_add_right (min _ _ _ q l r perm.length_eq),
    _,q,l,r,perm.length_eq⟩
omit [DecidableEq V] in
private theorem telescope {x y z t : V} (P : List V)
    (hd : P.head? = some z) (tl : P.getLast? = some t)
    (charge : ∀ (A D : List V) i j, P = (A ++ [i]) ++ (j::D) →
      w x j + w y i ≤ a i + a j) :
    (P.map (w x)).sum + (P.map (w y)).sum + a z + a t ≤
      2*(P.map a).sum + w x z + w y t := by
  obtain ⟨Q,rfl⟩ := List.head?_eq_some_iff.mp hd
  induction Q generalizing z with
  | nil =>
    have h : z = t := Option.some.inj tl
    simp [h]
    omega
  | cons i Q ih =>
    have pair := charge [] Q z i rfl
    have k := ih (z := i) rfl (by simpa using tl) (by
      intro A D u v e
      exact charge (z::A) D u v (by rw [e];rfl))
    simp only [List.map_cons,List.sum_cons] at k ⊢
    omega
private def Ring (S : Finset V) (w : V → V → Nat) (k : Nat) :=
  ∃ P i j, Walk S w P ∧ P.head? = some i ∧ P.getLast? = some j ∧
    P.length = k ∧ 0 < w j i
private theorem cheap (s : Short U w a ℓ) (sub : S ⊆ U) (p : Best S w a P x y)
    (open' : ¬ Ring S w P.length) : ∃ z ∈ S, a z + ∑ t ∈ S, w z t ≤ ℓ := by
  have charge : ∀ (A D : List V) i j, P = (A ++ [i]) ++ (j::D) →
      w x j + w y i ≤ a i + a j := by
    intro A D i j e
    by_cases first : 0 < w x j
    · obtain ⟨le,Q,q,h,t,len⟩ := s.rotate p e first
      have no : ¬0 < w y i := fun k => open' ⟨Q,i,y,q,h,t,len,k⟩
      have b := s.weight _ _ first
      omega
    by_cases last : 0 < w y i
    · have eq : P.reverse = (D.reverse ++ [j]) ++ (i::A.reverse) := by simp [e]
      have le := (s.rotate (s.flip p) eq last).1
      have b := s.weight _ _ last
      omega
    omega
  obtain ⟨path,hd,tl,max,_⟩ := p
  have c := telescope P hd tl charge
  rw [s.loop,s.loop] at c
  have start := s.endSum path max hd
  have stop := s.endSum (path.reverse s.sym) (by simpa) (x := y) (by simpa using tl)
  rw [List.map_reverse,List.sum_reverse] at stop
  have cost := s.pack _ (path.mono sub)
  by_cases low : a x + ∑ t ∈ S, w x t ≤ ℓ
  · exact ⟨x,path.sub _ (List.mem_of_mem_head? hd),low⟩
  · exact ⟨y,path.sub _ (List.mem_of_mem_getLast? tl),by omega⟩
def weightSum (w : V → V → Nat) (S T : Finset V) := ∑ x ∈ S, ∑ y ∈ T, w x y
def score (a : V → Nat) (w : V → V → Nat) (S : Finset V) :=
  2*(∑ x ∈ S, a x) + weightSum w S S
omit [DecidableEq V] in
theorem symSum (s : Short U w a ℓ) (S T : Finset V) :
    weightSum w S T = weightSum w T S := by
  unfold weightSum
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => s.sym _ _))
theorem merge (s : Short U w a ℓ) {T : Finset V} (dis : Disjoint S T) :
    score a w (S ∪ T) = score a w S + score a w T + 2*weightSum w S T := by
  have sum (X : Finset V) : weightSum w (S ∪ T) X = weightSum w S X + weightSum w T X :=
    Finset.sum_union dis
  unfold score
  rw [Finset.sum_union dis,sum,s.symSum S (S ∪ T),s.symSum T (S ∪ T),sum,sum,s.symSum T S]
  omega
theorem scoreBound (s : Short U w a ℓ) (S : Finset V) :
    score a w S ≤ 2*S.card*(∑ z ∈ S, a z) := by
  have pt : ∀ z ∈ S, 2*a z + ∑ t ∈ S, w z t ≤ S.card * a z + ∑ t ∈ S, a t := by
    intro z m
    rw [←smul_eq_mul S.card (a z),←sum_const,←sum_add_distrib]
    rw [←add_sum_erase _ (w z) m,←add_sum_erase _ (fun t => a z + a t) m,
      s.loop,Nat.zero_add,two_mul]
    apply Nat.add_le_add_left
    apply sum_le_sum
    intro t _
    by_cases pos : 0 < w z t
    · exact s.weight _ _ pos
    · omega
  have b := Finset.sum_le_sum pt
  simp only [sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at b
  unfold score weightSum
  rw [Nat.mul_assoc,two_mul (S.card * _)]
  exact b
theorem weighted (s : Short U w a ℓ) (sub : S ⊆ U) : score a w S ≤ 2*ℓ*S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨P,x,y,p⟩ := existsBest S w a ne
      by_cases closed : Ring S w P.length
      · obtain ⟨Q,i,j,q,hd,tl,n,e⟩ := closed
        let T := Q.toFinset
        have ts : T ⊆ S := fun _ m => q.sub _ (List.mem_toFinset.mp m)
        have tn : T.Nonempty := ⟨i,List.mem_toFinset.mpr (List.mem_of_mem_head? hd)⟩
        have dis : Disjoint T (S \ T) := Finset.disjoint_sdiff
        have eq : T ∪ (S \ T) = S := Finset.union_sdiff_of_subset ts
        have cs := Finset.card_union_of_disjoint dis
        rw [eq] at cs
        have max : ∀ R, Walk S w R → R.length ≤ Q.length := fun R r =>
          (p.2.2.2.1 _ r).trans n.ge
        have vanish : weightSum w T (S \ T) = 0 := by
          apply Finset.sum_eq_zero
          intro z m
          have b := s.closedSum q max hd tl e z (List.mem_toFinset.mp m)
          rw [←List.sum_toFinset _ q.nd] at b
          change (∑ t ∈ S, w z t) = ∑ t ∈ T, w z t at b
          have l := Finset.sum_union (f := w z) dis
          rw [eq,b] at l
          omega
        have sum := s.merge dis
        rw [eq,vanish] at sum
        have cap : (∑ z ∈ T, a z) ≤ ℓ := by
          rw [List.sum_toFinset _ q.nd]
          exact s.pack _ (q.mono sub)
        have b := (s.scoreBound T).trans (Nat.mul_le_mul_left _ cap)
        have pos := Finset.card_pos.mpr tn
        have smaller := ih (S \ T) (Finset.ssubset_iff_subset_ne.mpr
          ⟨sdiff_subset,fun eq => by rw [eq] at cs; omega⟩) (sdiff_subset.trans sub)
        rw [cs,Nat.mul_add,Nat.mul_right_comm 2 ℓ T.card]
        omega
      obtain ⟨z,m,b⟩ := s.cheap sub p closed
      have k := ih _ (Finset.erase_ssubset m) ((Finset.erase_subset _ _).trans sub)
      have sum := s.merge (show Disjoint ({z} : Finset V) (S.erase z) by simp)
      have same : ({z} : Finset V) ∪ (S.erase z) = S := by simp [m]
      have zero : score a w {z} = 2*a z := by simp [score,weightSum,s.loop]
      have inc : weightSum w {z} (S.erase z) = ∑ t ∈ S, w z t := by
        simp only [weightSum,sum_singleton]
        rw [←add_sum_erase _ _ m,s.loop,Nat.zero_add]
      rw [same,zero,inc] at sum
      rw [←Finset.card_erase_add_one m,Nat.mul_add,Nat.mul_one]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      simp [score,weightSum]
end Short
section Retained
variable (G : SimpleGraph V) [DecidableRel G.Adj]
def kept (a : V → Nat) (x y : V) : Prop :=
  G.Adj x y ∧ 2 ≤ a x + a y
instance (a : V → Nat) (x y : V) : Decidable (kept G a x y) := by
  unfold kept
  infer_instance
def wt (a : V → Nat) (x y : V) : Nat :=
  if kept G a x y then a x + a y else 0
def keptDeg (a : V → Nat) (U : Finset V) (x : V) := (U.filter (kept G a x)).card
omit [DecidableEq V] in
theorem wt_pos (a : V → Nat) (x y : V) : 0 < wt G a x y ↔ kept G a x y := by
  unfold wt
  by_cases e : kept G a x y
  · rw [if_pos e]
    exact iff_of_true (by have := e.2; omega) e
  · simp [e]
omit [DecidableEq V] in
theorem wt_sym (a : V → Nat) (x y : V) : wt G a x y = wt G a y x := by
  simp only [wt,kept,G.adj_comm (v := x),Nat.add_comm (a x)]
theorem price
    (pack : ∀ P, Walk U (wt G a) P → (P.map a).sum ≤ ℓ) :
    (∑ x ∈ U, a x * (keptDeg G a U x + 1)) ≤ ℓ*U.card := by
  have h : Short U (wt G a) a ℓ := by
    refine ⟨wt_sym G _,?_,?_,pack⟩
    · intro x
      simp [wt,kept]
    · intro x y e
      rw [wt,if_pos ((wt_pos G a x y).mp e)]
  let f := fun x y => if kept G a x y then a x else 0
  have eq : ∀ x y, wt G a x y = f x y + f y x := by
    intro x y
    have k : kept G a y x ↔ kept G a x y := by
      simp only [kept,G.adj_comm (v := y),Nat.add_comm (a y)]
    simp only [wt,f,k]
    split <;> simp
  have sum : Short.weightSum (wt G a) U U = 2*(∑ x ∈ U, a x * keptDeg G a U x) := by
    unfold Short.weightSum
    simp only [eq,sum_add_distrib]
    rw [show (∑ x ∈ U, ∑ y ∈ U, f y x) = (∑ x ∈ U, ∑ y ∈ U, f x y) from sum_comm,←two_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    unfold f keptDeg
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  have bd := h.weighted (Subset.refl U)
  rw [Short.score,sum,Nat.mul_assoc] at bd
  simp only [Nat.mul_add,Nat.mul_one,Finset.sum_add_distrib]
  omega
end Retained
end Erdos556.Nine.Gap
end

-- NineCircular
section
namespace Erdos556.Nine.Gap
open Finset Six Levels Detour
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {S C U : Finset V} {ℓ : Nat} {p : Nat → Nat}
structure Rim (S C : Finset V) (ℓ : Nat) : Prop where
  size : 2 ≤ ℓ
  card : #C = ℓ
  sub : C ⊆ S
  cycle : Occurs G C ℓ
  no : ¬ Occurs G S (ℓ+2)
variable {G}
namespace Rim
theorem pack (s : Rim G S C ℓ) (P : List V)
    (walk : Walk (S \ C) (wt G (d G C)) P) : (P.map (d G C)).sum ≤ ℓ := by
  have pos := s.size
  let _ : NeZero ℓ := ⟨by omega⟩
  by_cases hp : P = []
  · simp [hp]
  let v := fun i : Nat => P[i]?.getD (P.head hp)
  have vi (i : Nat) (h : i < P.length) : v i = P[i] := by
    simp [v,List.getElem?_eq_getElem h]
  have step (i : Nat) (hi : i+1 < P.length) : kept G (d G C) (v i) (v (i+1)) := by
    rw [vi _ (by omega),vi _ hi]
    exact (wt_pos G _ _ _).mp (walk.chain.getElem i hi)
  have window (t r : Nat) (len : r ≤ ℓ+1) (lim : t+r ≤ P.length) :
      (∑ i ∈ range r, d G C (v (t+i))) ≤ ℓ := by
    refine EvenCore.window G s.size s.card s.sub s.cycle s.no
      (x:=fun i => v (t+i)) len ?_ ?_ (fun i _ => (step (t+i) (by omega)).1)
    · intro i hi
      rw [vi _ (by omega)]
      exact walk.sub _ (List.getElem_mem _)
    · intro i j hi hj eq
      rw [vi _ (by omega),vi _ (by omega)] at eq
      exact Nat.add_left_cancel ((List.getElem_inj walk.nd).mp eq)
  have len : P.length ≤ ℓ+1 := by
    by_contra h
    have z (t : Nat) (ht : t ≤ 1) : d G C (v (t+0)) = 0 :=
      EvenCore.zero_first (fun i => d G C (v (t+i))) (window t (ℓ+1) le_rfl (by omega))
        (fun i _ => (step (t+i) (by omega)).2)
    have e := (step 0 (by omega)).2
    have x : d G C (v 0) = 0 := z 0 (by decide)
    have y : d G C (v (0+1)) = 0 := z 1 (by decide)
    omega
  rw [EvenCore.sum_list P _ v vi]
  simpa using window 0 _ len (by omega)
theorem budget (s : Rim G S C ℓ) : Budget G (S \ C) (d G C) ℓ := price G s.pack
theorem privateHigh (s : Rim G S C ℓ) (z : V) (hz : z ∈ S \ C) :
    d G (level (S \ C) (d G C) (ℓ/2)) z ≤ 1 := by
  let _ : NeZero ℓ := ⟨by have := s.size; omega⟩
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨mx,zx⟩ := mem_filter.mp hx
  obtain ⟨my,zy⟩ := mem_filter.mp hy
  obtain ⟨ux,ax⟩ := mem_filter.mp mx
  obtain ⟨uy,ay⟩ := mem_filter.mp my
  by_contra xy
  have walk : Walk (S \ C) (wt G (d G C)) [x,z,y] := by
    have := s.size
    refine ⟨by simpa only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true] using And.intro ux (And.intro hz uy),by simp [zx.ne.symm,zy.ne,xy],?_⟩
    simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,wt_pos]
    exact ⟨⟨zx.symm,by omega⟩,⟨zy,by omega⟩⟩
  have e := s.pack _ walk
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at e
  omega
end Rim
structure Layers (p H L : Nat → Nat) (ℓ m E A : Nat) : Prop where
  top : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  ceil : ∀ i, ℓ ≤ i → H i = 0
  pair : ∀ i j, 2 ≤ H i → 1 ≤ H j → i+j < ℓ
  area : A = H 0 + prefixSum H 6
  cost : A + (L 0 + prefixSum L 6) ≤ ℓ*m
  exterior : E ≤ p m
  scarce : E ≤ m + p (m-H (ℓ/2))
  low : E ≤ L 0 + (p (m-H 0) + (m-H 0)*(H 0-H 1))
  high : ∀ i, 1 ≤ i → E ≤ L i + p (m-H i)
namespace Rim
theorem scarce (s : Rim G S C ℓ) (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T) :
    edges G (S \ C) ≤ #(S \ C) +
      p (#(S \ C) - #(level (S \ C) (d G C) (ℓ/2))) := by
  let U := S \ C
  let Q := level U (d G C) (ℓ/2)
  have sub : Q ⊆ U := filter_subset ..
  have e := ih (U \ Q) sdiff_subset
  change edges G (U \ Q) ≤ p #(U \ Q) at e
  rw [card_sdiff_of_subset sub] at e
  have cross : (∑ x ∈ Q, d G U x) = ∑ z ∈ U, d G Q z := by
    simpa [d] using sum_cross_weighted G Q U (fun _ => 1)
  have cost : (∑ z ∈ U, d G Q z) ≤ #U := by
    simpa using (sum_le_sum (s:=U) (f:=fun z => d G Q z) (g:=fun _ => 1) s.privateHigh)
  have eq : (∑ x ∈ Q, d G U x) = 2*edges G Q + ∑ x ∈ Q, d G (U \ Q) x := by
    simp only [split_d G sub,sum_add_distrib,hand]
  change edges G U ≤ #U + p (#U-#Q)
  rw [split_edges G sub]
  omega
omit [DecidableEq V] in
theorem cap (s : Rim G S C ℓ) (x : V) : d G C x ≤ ℓ :=
  (card_le_card (show N G C x ⊆ C from filter_subset ..)).trans s.card.le
theorem layers (s : Rim G S C ℓ) (small : ℓ ≤ 7)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T) :
    Layers p (fun i => #(level (S \ C) (d G C) i)) (charge G (S \ C) (d G C))
      ℓ #(S \ C) (edges G (S \ C)) (∑ x ∈ S \ C, d G C x) := by
  let U := S \ C
  let a := d G C
  have bd : ∀ x ∈ U, a x ≤ 7 := fun x _ => (s.cap x).trans small
  refine ⟨card_le_card (filter_subset ..),fun _ => card_le_card (levelSub (Nat.le_succ _)),
    ?_,?_,level_area (by decide : 1 ≤ 7) bd,?_,ih _ (Subset.refl _),s.scarce ih,?_,
    high_charge G ih⟩
  · intro i hi
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    exact not_lt_of_ge ((s.cap x).trans hi) (mem_filter.mp hx).2
  · intro i j hi hj
    obtain ⟨x,hx⟩ := card_pos.mp hj
    obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < #(level U a i) from hi) x
    obtain ⟨ux,ax⟩ := mem_filter.mp hx
    obtain ⟨uy,ay⟩ := mem_filter.mp hy
    have b := pair_cap G s.size s.card s.sub s.cycle s.no _ ux _ uy ne.symm
    unfold a at ay
    omega
  · have e := s.budget
    unfold Budget at e
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at e
    rw [Nat.add_comm] at e
    rw [level_measure (fun x => d (retained G a) U x) (by decide : 1 ≤ 7) bd] at e
    exact e
  · have b := (low_charge G ih a).1
    have h := card_le_card (show level U a 0 ⊆ U from filter_subset ..)
    rw [show #U-(#U-#(level U a 0)) = #(level U a 0) by omega] at b
    exact b
end Rim
theorem Rim.reduce (s : Rim G S C ℓ) (small : ℓ ≤ 7)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    {t : Nat} (arith : ∀ H L E A, Layers p H L ℓ #(S \ C) E A → E+A ≤ t) :
    edges G S ≤ edges G C + t := by
  have h := arith _ _ _ _ (s.layers small ih)
  have sub : S \ C ⊆ S := sdiff_subset
  rw [split_edges G sub,Finset.sdiff_sdiff_eq_self s.sub]
  omega
end Erdos556.Nine.Gap
end

-- NineLayerCheck
section
namespace Erdos556.Nine.Gap
open Levels
variable {p H L : Nat → Nat} {ℓ m E A t : Nat}
def tailBound (ℓ h k r : Nat) : Nat :=
  if r = 0 then 0
  else if ℓ = 5 then if h ≤ 1 then 1 else 0
  else if 2 ≤ r then 0 else if 2 ≤ k then 1 else if 2 ≤ h then 2 else 3
def fourth (ℓ k : Nat) : Nat :=
  if ℓ = 5 then if k ≤ 1 then k else 0 else k
def trial (p : Nat → Nat) (ℓ m t y h k r u : Nat) : Bool :=
  let A := y+h+k+r+u
  let D := t+1-A
  let w := if ℓ = 5 then k else r
  decide (p m < D) || decide (m+p (m-w) < D) ||
    decide (ℓ*m < A + (D-(p (m-y)+(m-y)*(y-h))) +
      (D-p (m-h)) + (D-p (m-k)) + (D-p (m-r)) + u*(D-p (m-1)))
def check (p : Nat → Nat) (ℓ m t : Nat) : Bool :=
  allTo (fun y => decide (y+y+y+y+3+p m ≤ t) ||
    allTo (fun h => decide (y+h+h+h+3+p m ≤ t) ||
      allTo (fun k => decide (y+h+k+k+3+p m ≤ t) ||
        allTo (fun r =>
          allTo (trial p ℓ m t y h k r) (tailBound ℓ h k r))
          (fourth ℓ k)) h) y) m
namespace Layers
theorem shape (s : Layers p H L ℓ m E A) (ord : ℓ = 5 ∨ ℓ = 7) :
    H 3 ≤ fourth ℓ (H 2) ∧
    H 4 + H 5 + H 6 ≤ tailBound ℓ (H 1) (H 2) (H 3) ∧
    H 4 ≤ 1 ∧ H 5 ≤ 1 ∧ H 6 ≤ 1 := by
  have m2 : H 3 ≤ H 2 := s.mono 2
  have m3 : H 4 ≤ H 3 := s.mono 3
  have m4 : H 5 ≤ H 4 := s.mono 4
  have m5 : H 6 ≤ H 5 := s.mono 5
  have p23 := s.pair 2 3
  have p34 := s.pair 3 4
  have p25 := s.pair 2 5
  have p16 := s.pair 1 6
  have p14 := s.pair 1 4
  have c5 := s.ceil 5
  unfold fourth tailBound
  constructor
  · split <;> [split <;> omega;omega]
  have a4 : H 4 ≤ 1 := by omega
  refine ⟨?_,a4,by omega,by omega⟩
  split
  · omega
  split
  · split <;> omega
  split
  · omega
  split
  · omega
  split <;> omega
private theorem singleton (s : Layers p H L ℓ m E A) (i : Nat) (hi : 1 ≤ i)
    (cap : H i ≤ 1) : H i * (E-p (m-1)) ≤ L i := by
  rcases Nat.eq_zero_or_pos (H i) with z|z
  · simp [z]
  have e : H i = 1 := by omega
  have b := s.high i hi
  rw [e] at b
  rw [e,Nat.one_mul]
  omega
theorem tailCost (s : Layers p H L ℓ m E A) (ord : ℓ = 5 ∨ ℓ = 7) :
    (H 4 + H 5 + H 6)*(E-p (m-1)) ≤ L 4 + L 5 + L 6 := by
  obtain ⟨_,_,a,b,c⟩ := s.shape ord
  rw [Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add (s.singleton 4 (by decide) a)
    (s.singleton 5 (by decide) b)) (s.singleton 6 (by decide) c)
end Layers
theorem trialSound (s : Layers p H L ℓ m E A) (ord : ℓ = 5 ∨ ℓ = 7)
    (pass : trial p ℓ m t (H 0) (H 1) (H 2) (H 3) (H 4 + H 5 + H 6) = true) :
    E + A ≤ t := by
  have a : A = H 0 + H 1 + H 2 + H 3 + (H 4 + H 5 + H 6) := by
    have e := s.area
    simp only [prefixSum,Nat.reduceAdd] at e
    omega
  have b := s.cost
  simp only [prefixSum,Nat.reduceAdd] at b
  have w : (if ℓ = 5 then H 2 else H 3) = H (ℓ/2) := by rcases ord with rfl|rfl <;> rfl
  have sc := s.scarce
  have e := s.exterior
  by_contra bad
  have d : t+1-A ≤ E := by omega
  have u := Nat.mul_le_mul_left (H 4 + H 5 + H 6) (Nat.sub_le_sub_right d (p (m-1)))
  replace u := u.trans (s.tailCost ord)
  simp only [trial,Bool.or_eq_true,decide_eq_true_eq,←a,w] at pass
  have z := s.low
  have h := s.high 1 (by decide)
  have k := s.high 2 (by decide)
  have r := s.high 3 (by decide)
  omega
theorem checkSound (pass : check p ℓ m t = true)
    (ord : ℓ = 5 ∨ ℓ = 7) (s : Layers p H L ℓ m E A) : E + A ≤ t := by
  have hy : H 1 ≤ H 0 := s.mono 0
  have hk : H 2 ≤ H 1 := s.mono 1
  have hr : H 3 ≤ H 2 := s.mono 2
  obtain ⟨fr,tu,a4,a5,a6⟩ := s.shape ord
  have a := s.area
  simp only [prefixSum,Nat.reduceAdd] at a
  have e := s.exterior
  unfold check at pass
  have pq := extract pass s.top
  rw [Bool.or_eq_true] at pq
  rcases pq with h|p1
  · have := of_decide_eq_true h; omega
  have pq := extract p1 hy
  rw [Bool.or_eq_true] at pq
  rcases pq with h|p2
  · have := of_decide_eq_true h; omega
  have pq := extract p2 hk
  rw [Bool.or_eq_true] at pq
  rcases pq with h|p3
  · have := of_decide_eq_true h; omega
  have p4 := extract p3 fr
  exact trialSound s ord (extract p4 tu)
end Erdos556.Nine.Gap
end

-- NineLayerTables
section
namespace Erdos556.Nine.Gap
open Levels
def base (n : Nat) : Nat :=
  ([0,0,1,3,6,10,15,21,28,32,36,40,44,48,52,56,64,68,72,76,80,84,90,97,104,111,118,125,132,139,146,153,160,169] : List Nat)[n]?.getD 0
def five (n : Nat) : Nat :=
  ([0,0,1,3,6,10,15,21,28,32,36,40,44,48,52,56,64,68,72,76,81,90,95,100,106,113,122,128,134,142,150,159,166,174] : List Nat)[n]?.getD 0
def seven (n : Nat) : Nat :=
  ([0,0,1,3,6,10,15,21,28,32,36,40,44,48,52,56,64,69,74,79,84,90,95,103,109,116,122,129,136,143,152,159,167,175] : List Nat)[n]?.getD 0
def rows (n : Nat) : Bool :=
  if n < 9 then true else
    check five 5 (n-5) (five n-7) && check seven 7 (n-7) (seven n-15)
def denseTest (p : Nat → Nat) (ℓ b n : Nat) : Bool :=
  let m := n-ℓ
  allTo (fun u => decide (u < 4) || decide (ℓ = 7 ∧ m = 8 ∧ u = 8) ||
    decide (b+m+p u+4*(m-u) ≤ p n)) m
def baseTest (n : Nat) : Bool :=
  if n < 9 then decide (pairs n ≤ base n) else
    decide (base (n-1)+4 ≤ base n ∧ min (n*n/4) (4*n) ≤ base n) &&
    allTo (fun i => decide (i < 2) || decide (base i + base (n+1-i) ≤ base n)) (n-1) &&
    allTo (fun i => decide (i < 11) ||
      decide (i+2 + 3*(n-i) + base (n-i) ≤ base n)) n
def bridgeTest (n : Nat) : Bool :=
  decide (base n ≤ five n ∧ five n ≤ seven n) &&
    if n < 9 then true else
      decide (five (n-1)+4 ≤ five n ∧ seven (n-1)+4 ≤ seven n ∧
        7 ≤ five n ∧ 15 ≤ seven n) &&
      denseTest five 5 10 n && denseTest seven 7 23 n
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem baseTable : allTo baseTest 33 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem bridgeTable : allTo bridgeTest 33 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows0 : allTo rows 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows1 : allTo rows 1 = true := by
  rw [allTo, rows0, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows2 : allTo rows 2 = true := by
  rw [allTo, rows1, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows3 : allTo rows 3 = true := by
  rw [allTo, rows2, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows4 : allTo rows 4 = true := by
  rw [allTo, rows3, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows5 : allTo rows 5 = true := by
  rw [allTo, rows4, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows6 : allTo rows 6 = true := by
  rw [allTo, rows5, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows7 : allTo rows 7 = true := by
  rw [allTo, rows6, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows8 : allTo rows 8 = true := by
  rw [allTo, rows7, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows9 : allTo rows 9 = true := by
  rw [allTo, rows8, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows10 : allTo rows 10 = true := by
  rw [allTo, rows9, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows11 : allTo rows 11 = true := by
  rw [allTo, rows10, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows12 : allTo rows 12 = true := by
  rw [allTo, rows11, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows13 : allTo rows 13 = true := by
  rw [allTo, rows12, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows14 : allTo rows 14 = true := by
  rw [allTo, rows13, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows15 : allTo rows 15 = true := by
  rw [allTo, rows14, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows16 : allTo rows 16 = true := by
  rw [allTo, rows15, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows17 : allTo rows 17 = true := by
  rw [allTo, rows16, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows18 : allTo rows 18 = true := by
  rw [allTo, rows17, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows19 : allTo rows 19 = true := by
  rw [allTo, rows18, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows20 : allTo rows 20 = true := by
  rw [allTo, rows19, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows21 : allTo rows 21 = true := by
  rw [allTo, rows20, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows22 : allTo rows 22 = true := by
  rw [allTo, rows21, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows23 : allTo rows 23 = true := by
  rw [allTo, rows22, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows24 : allTo rows 24 = true := by
  rw [allTo, rows23, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows25 : allTo rows 25 = true := by
  rw [allTo, rows24, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows26 : allTo rows 26 = true := by
  rw [allTo, rows25, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows27 : allTo rows 27 = true := by
  rw [allTo, rows26, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows28 : allTo rows 28 = true := by
  rw [allTo, rows27, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows29 : allTo rows 29 = true := by
  rw [allTo, rows28, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows30 : allTo rows 30 = true := by
  rw [allTo, rows29, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows31 : allTo rows 31 = true := by
  rw [allTo, rows30, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows32 : allTo rows 32 = true := by
  rw [allTo, rows31, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem rows33 : allTo rows 33 = true := by
  rw [allTo, rows32, Bool.and_true]
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem thin (m : Nat) (low : 9 ≤ m) (high : m ≤ 33) :
    (∀ H L E A, Layers five H L 5 (m-5) E A → E+A ≤ five m-7) ∧
    (∀ H L E A, Layers seven H L 7 (m-7) E A → E+A ≤ seven m-15) := by
  have row := extract rows33 high
  rw [rows,if_neg (by omega),Bool.and_eq_true] at row
  exact ⟨fun _ _ _ _ s => checkSound row.1 (Or.inl rfl) s,
    fun _ _ _ _ s => checkSound row.2 (Or.inr rfl) s⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem top : seven 33 = 175 := by decide +kernel
end Erdos556.Nine.Gap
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

-- NineOddBase
section
namespace Erdos556.Nine.Gap
open Finset SimpleGraph Six Levels OddBlock OddLinkage
namespace Thin
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {n : Nat}
structure Ring (G : SimpleGraph V) (S : Finset V) (v : Fin n → V) : Prop where
  large : 11 ≤ n
  odd : n%2 = 1
  inj : Function.Injective v
  mem : ∀ i, v i ∈ S
  step : ∀ i, G.Adj (v i) (v (next i))
  least : ∀ m : Nat, 5 ≤ m → m%2=1 → m < n → ¬ Occurs G S m
section Cyclic
variable [NeZero n] {v : Fin n → V} {i j : Fin n} {x : V}
def rot (i : Fin n) (k : Nat) := i + Fin.ofNat n k
@[simp] theorem rot_zero (i : Fin n) : rot i 0=i := by simp [rot]
@[simp] theorem rot_period (i : Fin n) : rot i n=i := by
  simp [rot]
theorem rot_sum (i : Fin n) (a b : Nat) : rot (rot i a) b=rot i (a+b) := by
  unfold rot
  rw [add_assoc,EvenCore.ofAdd]
theorem rot_distinct (i : Fin n) {a b : Nat} (ha : a<n) (hb : b<n)
    (eq : rot i a=rot i b) : a=b := by
  have e := congrArg Fin.val (add_left_cancel eq)
  simpa [Fin.val_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using e
theorem reverse_rot {h : Nat} (le : h≤n) (eq : rot i h=j) : rot j (n-h)=i := by
  rw [←eq,rot_sum,Nat.add_sub_of_le le,rot_period]
theorem dist (ne : i ≠ j) : ∃ h : Nat, 0<h ∧ h<n ∧ rot i h=j := by
  have e : i.val ≠ j.val := fun h => ne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne e with lt|lt
  · exact ⟨j.val-i.val,by omega,by omega,OddLong.move (by omega) (Or.inl (by omega))⟩
  exact ⟨j.val+n-i.val,by omega,by omega,OddLong.move (by omega) (Or.inr (by omega))⟩
namespace Ring
variable (r : Ring G S v)
include r
theorem stepRot (i : Fin n) (k : Nat) :
    G.Adj (v (rot i k)) (v (rot i (k+1))) := by
  have h := r.large
  have q := r.step (rot i k)
  rw [next_eq_add_one (by omega)] at q
  unfold rot at *
  rwa [add_assoc,←EvenCore.ofSucc (by omega)] at q
theorem chord {h : Nat} (hi : h<n) (eq : rot i h=j) (edge : G.Adj (v i) (v j)) :
    Occurs G S (h+1) := by
  refine occurs_nat G (w:=fun k => v (rot i k)) (fun _ _ => r.mem _) ?_
    (fun k _ => r.stepRot i k) ?_
  · exact fun a b ha hb e => rot_distinct i (by omega) (by omega) (r.inj e)
  simpa only [Nat.add_sub_cancel,rot_zero,eq] using
    (show G.Adj (v (rot i (h+1-1))) (v (rot i 0)) by
      rw [Nat.add_sub_cancel,eq,rot_zero];exact edge.symm)
theorem outside {h : Nat} (hi : h<n) (eq : rot i h=j)
    (m : x ∈ S) (away : ∀ i, x ≠ v i) (a : G.Adj x (v i)) (b : G.Adj x (v j)) :
    Occurs G S (h+2) := by
  let f := fun k => if k=0 then x else v (rot i (k-1))
  refine occurs_nat G (w:=f) ?_ ?_ ?_ ?_
  · intro k _;unfold f;split
    · exact m
    exact r.mem _
  · intro p q hp hq e
    unfold f at e
    split_ifs at e
    · omega
    · exact False.elim (away _ e)
    · exact False.elim (away _ e.symm)
    have := rot_distinct i (a:=p-1) (b:=q-1) (by omega) (by omega) (r.inj e)
    omega
  · intro k _
    by_cases z : k=0
    · subst k;simpa [f] using a
    have t := r.stepRot i (k-1)
    rw [Nat.sub_add_cancel (by omega : 1≤k)] at t
    simpa [f,z] using t
  simpa [f,eq] using (show G.Adj (v (rot i h)) x from eq.symm ▸ b.symm)
theorem near (ne : i ≠ j)
    (rel : G.Adj (v i) (v j) ∨
      ∃ x ∈ S, (∀ k, x ≠ v k) ∧ G.Adj x (v i) ∧ G.Adj x (v j)) :
    rot i 1=j ∨ rot i 2=j ∨ rot j 1=i ∨ rot j 2=i := by
  have l := r.large
  have p := r.odd
  obtain ⟨h,lo,hi,eq⟩ := dist ne
  have rev := reverse_rot hi.le eq
  by_cases low : h≤2
  · rcases (show h=1 ∨ h=2 by omega) with e|e <;> rw [e] at eq <;> tauto
  by_cases high : n-h≤2
  · rcases (show n-h=1 ∨ n-h=2 by omega) with e|e <;> rw [e] at rev <;> tauto
  exfalso
  rcases rel with e|⟨x,m,a,e,f⟩
  · by_cases t : h%2=0
    · exact r.least _ (by omega) (by omega) (by omega) (r.chord hi eq e)
    exact r.least _ (by omega) (by omega) (by omega) (r.chord (by omega) rev e.symm)
  by_cases t : h%2=1
  · exact r.least _ (by omega) (by omega) (by omega) (r.outside hi eq m a e f)
  exact r.least _ (by omega) (by omega) (by omega) (r.outside (by omega) rev m a f e)
theorem consecutive (ne : i ≠ j)
    (a : G.Adj (v i) (v (rot i 2))) (b : G.Adj (v j) (v (rot j 2))) :
    rot i 1=j ∨ rot j 1=i := by
  obtain ⟨h,lo,hi,eq⟩ := dist ne
  by_cases left : h=1
  · exact Or.inl (left ▸ eq)
  by_cases right : n-h=1
  · exact Or.inr (right ▸ reverse_rot hi.le eq)
  have l := r.large
  have o := r.odd
  let t := fun k : Nat => if k < h-2+1 then k+2 else k+3
  have inb (k) (hk : k<n-2) : t k ≤ n := by unfold t;split <;> omega
  have endp : t (n-2-1)=n := by unfold t;split <;> omega
  have st : t 0=2 := by simp [t]
  have skip := r.stepRot i
  have lifted {p q} (hp : p<n-2) (hq : q<n-2)
      (e : v (rot i (t p))=v (rot i (t q))) : p=q := by
    have k := congrArg Fin.val (add_left_cancel (r.inj e))
    rw [Fin.val_ofNat,Fin.val_ofNat] at k
    have aa := inb p hp
    have bb := inb q hq
    have mod (a) (ha : a≤n) : a%n=if a=n then 0 else a := by
      split
      · subst a;exact Nat.mod_self _
      exact Nat.mod_eq_of_lt (by omega)
    rw [mod _ aa,mod _ bb] at k
    unfold t at k;split_ifs at k <;> omega
  exfalso
  apply r.least (n-2) (by omega) (by omega) (by omega)
  refine occurs_nat G (w:=fun k => v (rot i (t k))) (fun _ _ => r.mem _)
    (fun _ _ p q e => lifted p q e) ?_ ?_
  · intro k hk
    by_cases cross : k=h-2
    · rw [show t k=h by unfold t;split <;> omega,
        show t (k+1)=h+2 by unfold t;split <;> omega,←rot_sum,eq]
      exact b
    rw [show t (k+1)=t k+1 by unfold t;split_ifs <;> omega]
    exact skip _
  rw [endp,st,rot_period]
  exact a
omit r in
private theorem thin_pair {A : Finset (Fin n)} {a b : Nat}
    (p : ∀ y ∈ A, rot i a=y ∨ rot y b=i)
    (q : ∀ y ∈ A, ∀ z ∈ A, rot y (b+a) ≠ z) : #A ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  rcases p y hy with e|e <;> rcases p z hz with f|f
  · exact e.symm.trans f
  · exact False.elim (q z hz y hy (by rw [←rot_sum,f,e]))
  · exact False.elim (q y hy z hz (by rw [←rot_sum,e,f]))
  exact add_right_cancel (e.trans f.symm)
theorem touches [DecidableEq V] [DecidableRel G.Adj] (m : x ∈ S)
    (away : ∀ k, x ≠ v k) : d G (univ.image v) x ≤ 3 := by
  let A := univ.filter fun i => G.Adj x (v i)
  have e : N G (univ.image v) x ⊆ A.image v := by
    intro y my
    obtain ⟨s,p⟩ := mem_filter.mp my
    obtain ⟨i,_,rfl⟩ := mem_image.mp s
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,p⟩,rfl⟩
  apply ((card_le_card e).trans card_image_le).trans
  have l := r.large
  have no (i) (mi : i ∈ A) (j) (mj : j ∈ A) (f : rot i 3=j) : False :=
    r.least 5 (by decide) (by decide) (by omega) (r.outside (by omega) f m away
      (mem_filter.mp mi).2 (mem_filter.mp mj).2)
  by_cases empty : A=∅
  · simp [empty]
  obtain ⟨i,mi⟩ := nonempty_iff_ne_empty.mpr empty
  let B := A.filter fun j => rot i 1=j ∨ rot j 2=i
  let C := A.filter fun j => rot i 2=j ∨ rot j 1=i
  have sb : B ⊆ A := filter_subset ..
  have sc : C ⊆ A := filter_subset ..
  have b : #B ≤ 1 := thin_pair (i:=i) (a:=1) (b:=2) (fun _ h => (mem_filter.mp h).2)
    (fun _ h _ k => no _ (sb h) _ (sb k))
  have c : #C ≤ 1 := thin_pair (i:=i) (a:=2) (b:=1) (fun _ h => (mem_filter.mp h).2)
    (fun _ h _ k => no _ (sc h) _ (sc k))
  have sub : A.erase i ⊆ B ∪ C := by
    intro j mj
    obtain ⟨ne,h⟩ := mem_erase.mp mj
    have p := r.near ne.symm (Or.inr ⟨x,m,away,(mem_filter.mp mi).2,(mem_filter.mp h).2⟩)
    simp only [B,C,mem_union,mem_filter]
    change (j ∈ A ∧ _) ∨ (j ∈ A ∧ _)
    tauto
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_erase_add_one mi
  omega
theorem chords [DecidableRel G.Adj] :
    #(univ.filter fun i => G.Adj (v i) (v (rot i 2))) ≤ 2 := by
  let K := univ.filter fun i => G.Adj (v i) (v (rot i 2))
  change #K ≤ 2
  by_cases empty : K=∅
  · simp [empty]
  obtain ⟨i,mi⟩ := nonempty_iff_ne_empty.mpr empty
  have l := r.large
  have adj (j k) (mj : j ∈ K) (mk : k ∈ K) (ne : j≠k) :=
    r.consecutive ne (mem_filter.mp mj).2 (mem_filter.mp mk).2
  have b : #(K.erase i) ≤ 1 := by
    apply thin_pair (i:=i) (a:=1) (b:=1)
    · exact fun j mj => adj i j mi (mem_erase.mp mj).2 (mem_erase.mp mj).1.symm
    intro j mj k mk e
    have ne : j ≠ k := by
      intro f
      have := rot_distinct j (a:=2) (b:=0) (by omega) (by omega) (by rw [e,rot_zero,f])
      omega
    rcases adj j k (mem_erase.mp mj).2 (mem_erase.mp mk).2 ne with a|a
    · have := rot_distinct j (a:=1) (b:=2) (by omega) (by omega) (a.trans e.symm)
      omega
    have f : rot j 3=rot j 0 := by
      rw [show (3:Nat)=1+1+1 from rfl,←rot_sum,e,a,rot_zero]
    have := rot_distinct j (by omega) (by omega) f
    omega
  have := card_erase_add_one mi
  omega
theorem edgesCap [DecidableEq V] [DecidableRel G.Adj] : edges G (univ.image v) ≤ n+2 := by
  let D := fun i j => if rot i 1=j ∨ (rot i 2=j ∧ G.Adj (v i) (v (rot i 2))) then 1 else (0:Nat)
  have vertex (i) : (∑ j, D i j) ≤ 1+if G.Adj (v i) (v (rot i 2)) then 1 else 0 := by
    unfold D
    rw [sum_boole,Nat.cast_id]
    split
    · refine le_trans (card_le_card (t:={rot i 1,rot i 2}) ?_) (card_le_two)
      intro j mj
      rcases (mem_filter.mp mj).2 with e|⟨e,_⟩ <;> simp [e]
    rename_i no
    apply card_le_one.mpr
    intro j mj k mk
    have eq {t} (e : rot i 1=t ∨ rot i 2=t ∧ G.Adj (v i) (v (rot i 2))) : rot i 1=t :=
      e.resolve_right fun h => no h.2
    exact (eq (mem_filter.mp mj).2).symm.trans (eq (mem_filter.mp mk).2)
  have cost := sum_le_sum (s:=univ) fun i _ => vertex i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.mul_one,
    sum_boole,Nat.cast_id] at cost
  have q : (∑ i, d G (univ.image v) (v i)) ≤ ∑ i, ∑ j, (D i j+D j i) := by
    apply sum_le_sum
    intro i _
    unfold d N
    rw [card_filter,sum_image r.inj.injOn]
    apply sum_le_sum
    intro j _
    by_cases e : G.Adj (v i) (v j)
    · have ne : i ≠ j := fun h => e.ne (congrArg v h)
      have ne' := r.near ne (Or.inl e)
      simp only [if_pos e]
      unfold D
      rcases ne' with a|a|a|a
      · rw [if_pos (Or.inl a)];omega
      · rw [if_pos (Or.inr ⟨a,by rwa [a]⟩)];omega
      · rw [if_pos (Or.inl a : rot j 1=i ∨ _ )];omega
      rw [if_pos (Or.inr ⟨a,by rw [a];exact e.symm⟩ : rot j 1=i ∨ _ )];omega
    rw [if_neg e];omega
  rw [←sum_image r.inj.injOn,hand] at q
  simp only [sum_add_distrib] at q
  have eq : (∑ i, ∑ j, D j i) = ∑ i, ∑ j, D i j := sum_comm
  rw [eq] at q
  have := r.chords
  omega
end Ring
end Cyclic
variable [DecidableEq V] [DecidableRel G.Adj]
theorem triangleEar (nc : NoCut G S) (tri : Occurs G S 3) (big : 9 ≤ #S)
    (high : ∀ x ∈ S, 5 ≤ d G S x) :
    ∃ l, 5 ≤ l ∧ l%2=1 ∧ Occurs G S l := by
  obtain ⟨v,vi,vs,va⟩ := tri
  let C := univ.image v
  have sub : C ⊆ S := by
    intro y my;obtain ⟨i,_,rfl⟩ := mem_image.mp my;exact vs _
  have card : #C=3 := by unfold C;rw [card_image_of_injective _ vi,card_univ,Fintype.card_fin]
  have full (i j : Fin 3) (ne : i≠j) : G.Adj (v i) (v j) := by
    have dich : ∀ a b : Fin 3, a ≠ b → next a=b ∨ next b=a := by decide
    rcases dich i j ne with e|e
    · rw [←e];exact va _
    rw [←e];exact (va _).symm
  obtain ⟨x,xs,xo⟩ := exists_mem_notMem_of_card_lt_card (show #C < #S by omega)
  obtain ⟨y,hy,yo⟩ := exists_mem_notMem_of_card_lt_card
    (show #C < #(N G S x) from card.trans_lt (lt_of_lt_of_le (by decide) (high x xs)))
  obtain ⟨ys,xy⟩ := mem_filter.mp hy
  obtain ⟨a,b,ea,eb,ds⟩ := two G nc sub (by omega) x y xs ys xy.ne
  have ha : a ≠ [] := by intro e;have := ea.head;simp [e] at this
  have hb : b ≠ [] := by intro e;have := eb.head;simp [e] at this
  obtain ⟨j,_,ja⟩ := mem_image.mp (ea.stop _ (List.getLast?_eq_getLast_of_ne_nil ha))
  obtain ⟨i,_,ib⟩ := mem_image.mp (eb.stop _ (List.getLast?_eq_getLast_of_ne_nil hb))
  have al : a.getLast? = some (v j) := by rw [ja,List.getLast?_eq_getLast_of_ne_nil ha]
  have bl : b.getLast? = some (v i) := by rw [ib,List.getLast?_eq_getLast_of_ne_nil hb]
  have ij : i ≠ j := by
    intro e
    exact List.disjoint_left.mp ds (List.mem_of_mem_getLast? al)
      (List.mem_of_mem_getLast? (e ▸ bl))
  let P := a.reverse ++ b
  have hd : P.head?=some (v j) := by rw [show P=a.reverse ++ b from rfl,
    List.head?_append,List.head?_reverse,al];rfl
  have tl : P.getLast?=some (v i) := by
    unfold P;rw [List.getLast?_append,bl];rfl
  have ch : P.IsChain G.Adj := by
    apply (List.isChain_reverse.mpr (ea.chain.imp fun _ _ e => e.symm)).append eb.chain
    rw [List.getLast?_reverse,ea.head,eb.head]
    simpa
  have nd : P.Nodup := (List.nodup_reverse.mpr ea.nd).append eb.nd
    (List.disjoint_left.mpr fun _ m => List.disjoint_left.mp ds (List.mem_reverse.mp m))
  have inside (z) (m : z ∈ P) : z ∈ S := by
    rcases List.mem_append.mp m with u|u
    · exact ea.inside _ (List.mem_reverse.mp u)
    exact eb.inside _ u
  have len : 4 ≤ P.length := by
    have size {u} {A : List V} (p : Exit G S C u A) (o : u ∉ C) : 2 ≤ A.length := by
      obtain ⟨L,h⟩ := List.head?_eq_some_iff.mp p.head
      have last := p.stop
      rw [h] at last ⊢
      cases L with
      | nil => exact False.elim (o (last u rfl))
      | cons => simp
    rw [show P=a.reverse ++ b from rfl,List.length_append,List.length_reverse]
    exact Nat.add_le_add (size ea xo) (size eb yo)
  by_cases odd : P.length%2=1
  · exact ⟨_,by omega,odd,OddBip.close G nd ch inside hd tl (full _ _ ij.symm)⟩
  obtain ⟨k,_,m⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,j} : Finset (Fin 3)) < #(univ : Finset (Fin 3)) by
      rw [card_univ,Fintype.card_fin]; exact lt_of_le_of_lt card_le_two (by decide))
  simp only [mem_insert,mem_singleton,not_or] at m
  have away : v k ∉ P := by
    intro e
    have kC : v k ∈ C := mem_image_of_mem _ (mem_univ k)
    rcases List.mem_append.mp e with a|b
    · exact m.2 (vi (Option.some.inj
        ((ea.interior _ (List.mem_reverse.mp a) kC).symm.trans al)))
    exact m.1 (vi (Option.some.inj ((eb.interior _ b kC).symm.trans bl)))
  have close := OddBip.close G (P:=v k::P) (List.nodup_cons.mpr ⟨away,nd⟩)
    (List.isChain_cons.mpr ⟨by rw [hd];simpa using full _ _ m.2,ch⟩)
    (fun z mz => by rcases List.mem_cons.mp mz with rfl|h;exact vs _;exact inside _ h)
    rfl (by rw [List.getLast?_cons,tl];rfl) (full _ _ m.1)
  exact ⟨_,by rw [List.length_cons];omega,by rw [List.length_cons];omega,close⟩
omit [DecidableEq V] in
theorem strictCard {A B : Finset V} (sub : A ⊆ B) (lt : #A < #B) : A ⊂ B :=
  ⟨sub,fun back => Nat.not_le.mpr lt (card_le_card back)⟩
theorem cutSplit (cut : ¬ NoCut G S) :
    ∃ A B : Finset V, A ⊂ S ∧ B ⊂ S ∧ #A+#B=#S+1 ∧ edges G S=edges G A+edges G B := by
  unfold NoCut at cut
  push Not at cut
  obtain ⟨z,zs,A,B,na,nb,dis,eq,no⟩ := cut
  have za : z ∉ A := by intro e; have h := mem_union_left B e;rw [eq] at h;simp at h
  have zb : z ∉ B := by intro e; have h := mem_union_right A e;rw [eq] at h;simp at h
  have sa := card_insert_of_notMem za
  have sb := card_insert_of_notMem zb
  have ah := card_pos.mpr na
  have bh := card_pos.mpr nb
  have sz := congrArg Finset.card eq
  rw [card_union_of_disjoint dis,card_erase_of_mem zs] at sz
  have sn := card_pos.mpr ⟨_,zs⟩
  have u : A ⊆ S := by
    intro a ha
    have m := mem_union_left B ha
    rw [eq] at m;exact (mem_erase.mp m).2
  have v : B ⊆ S := by
    intro b hb
    have m := mem_union_right A hb
    rw [eq] at m;exact (mem_erase.mp m).2
  refine ⟨insert z A,insert z B,Thin.strictCard (insert_subset zs u) (by omega),
    Thin.strictCard (insert_subset zs v) (by omega),by omega,?_⟩
  have e : S \ A=insert z B := by
    ext y
    by_cases yz : y=z
    · subst y;simp [zs,za]
    have t : y ∈ A ∪ B ↔ y ∈ S := by rw [eq];simp [yz]
    simp only [mem_sdiff,mem_insert,yz,false_or]
    exact ⟨fun h => (mem_union.mp (t.mpr h.1)).resolve_left h.2,
      fun h => ⟨v h,disjoint_right.mp dis h⟩⟩
  have f : insert z A \ A={z} := by ext y;simp;grind
  have same : (∑ a ∈ A, d G (insert z B) a) = ∑ a ∈ A, d G {z} a := by
    apply sum_congr rfl
    intro a ha
    unfold d
    congr 1
    ext b
    simp only [N,mem_filter,mem_insert,mem_singleton]
    exact ⟨fun h => ⟨h.1.resolve_right (fun k => no a ha b k h.2),h.2⟩,
      fun h => ⟨Or.inl h.1,h.2⟩⟩
  have zero : edges G {z} = 0 := by simpa [pairs] using bound_edges G {z}
  rw [split_edges G u,e,same,split_edges G (subset_insert z A),f,zero]
  omega
theorem thinCycle (odd : OddIn G S) (nc : NoCut G S) (big : 9 ≤ #S)
    (high : ∀ x ∈ S, 5 ≤ d G S x)
    (five : ¬Occurs G S 5) (seven : ¬Occurs G S 7) (nine : ¬Occurs G S 9) :
    ∃ C ⊆ S, 11 ≤ #C ∧ edges G S ≤ edges G (S \ C)+(#C+2)+3*(#S-#C) := by
  classical
  have existsOdd : ∃ l, 5 ≤ l ∧ l%2=1 ∧ Occurs G S l := by
    obtain ⟨l,k,p,h⟩ := odd
    by_cases e : l=3
    · exact triangleEar nc (e ▸ h) big high
    exact ⟨l,by omega,p,h⟩
  let n := Nat.find existsOdd
  obtain ⟨lo,par,cyc⟩ : 5 ≤ n ∧ n%2=1 ∧ Occurs G S n := Nat.find_spec existsOdd
  have large : 11 ≤ n := by
    have a : n ≠ 5 := fun e => five (e ▸ cyc)
    have b : n ≠ 7 := fun e => seven (e ▸ cyc)
    have c : n ≠ 9 := fun e => nine (e ▸ cyc)
    omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨v,inj,mem,step⟩ := cyc
  have r : Ring G S v := ⟨large,par,inj,mem,step,fun _ a b lt occ =>
    Nat.find_min existsOdd lt ⟨a,b,occ⟩⟩
  let C := univ.image v
  have sub : C ⊆ S := by
    intro y my;obtain ⟨i,_,rfl⟩ := mem_image.mp my;exact mem _
  have card : #C=n := by unfold C;rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  refine ⟨C,sub,by omega,?_⟩
  have bound : edges G C ≤ n+2 := r.edgesCap
  have cross : (∑ x ∈ S \ C, d G C x) ≤ 3*(#S-#C) := by
    rw [←card_sdiff_of_subset sub,Nat.mul_comm,←Nat.nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun x mx => r.touches (mem_sdiff.mp mx).1 ?_
    intro i e
    exact (mem_sdiff.mp mx).2 (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  have decomp := split_edges G (show S \ C ⊆ S from sdiff_subset)
  rw [sdiff_sdiff_self_left,inter_eq_right.mpr sub] at decomp
  omega
end Thin
theorem baseBound {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (small : #S ≤ 33)
    (five : ¬Occurs G S 5) (seven : ¬Occurs G S 7) (nine : ¬Occurs G S 9)
    (bip : ∀ T ⊆ S, ¬OddIn G T → edges G T ≤ 4*#T) : edges G S ≤ base #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have table := Levels.extract baseTable small
    unfold baseTest at table
    by_cases short : #S < 9
    · rw [if_pos short,decide_eq_true_eq] at table
      exact (bound_edges G S).trans table
    rw [if_neg short] at table
    simp only [Bool.and_eq_true,decide_eq_true_eq] at table
    obtain ⟨⟨⟨del,cap⟩,split⟩,thin⟩ := table
    have sub (T : Finset V) (ts : T ⊂ S) : edges G T ≤ base #T := by
      have le := (card_lt_card ts).le.trans small
      have mono (m) (o : Occurs G T m) : Occurs G S m := by
        obtain ⟨v,i,a,e⟩ := o; exact ⟨v,i,fun j => ts.1 (a j),e⟩
      exact ih T ts le (fun e => five (mono _ e)) (fun e => seven (mono _ e))
        (fun e => nine (mono _ e)) (fun U h => bip U (h.trans ts.1))
    by_cases odd : OddIn G S
    case neg =>
      have a := OddBlock.mantel G odd
      exact le_trans (le_min (by omega) (bip S (Subset.refl _) odd)) cap
    by_cases high : ∀ x ∈ S, 5 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,low⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
      rw [sdiff_singleton_eq_erase,one,sum_singleton] at e
      have s := sub _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at s
      omega
    by_cases nc : NoCut G S
    case neg =>
      obtain ⟨A,B,a,b,s,e⟩ := Thin.cutSplit nc
      have x := card_lt_card a
      have y := card_lt_card b
      have w := Levels.extract split (show #A ≤ #S-1 by omega)
      rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq,
        show #S+1-#A=#B by omega] at w
      have u := sub _ a
      have v := sub _ b
      omega
    obtain ⟨C,cs,lo,pr⟩ := Thin.thinCycle odd nc (by omega) high five seven nine
    have w := Levels.extract thin (card_le_card cs)
    rw [Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at w
    have u := sub (S \ C) (Thin.strictCard sdiff_subset
      (by rw [card_sdiff_of_subset cs];omega))
    rw [card_sdiff_of_subset cs] at u
    omega
end Erdos556.Nine.Gap
end

-- OddEarly
section
namespace Erdos556.OddEarly
open Finset Six Levels OddBlock Nine.Gap.Thin
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} {k β : Nat}
def BipCap (G : SimpleGraph V) [DecidableRel G.Adj] (k β : Nat) (S : Finset V) :=
  ∀ T ⊆ S, ¬OddIn G T → edges G T ≤ k*#T+β
def Without (G : SimpleGraph V) (k : Nat) (S : Finset V) :=
  ∀ n : Nat, 5 ≤ n → n ≤ 2*k+1 → n%2=1 → ¬Occurs G S n
omit [DecidableEq V] in
theorem BipCap.mono (h : BipCap G k β S) (sub : C ⊆ S) : BipCap G k β C :=
  fun T t => h T (t.trans sub)
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Without.mono (h : Without G k S) (sub : C ⊆ S) : Without G k C := by
  rintro n lo hi par ⟨f,fi,fm,fe⟩
  exact h n lo hi par ⟨f,fi,fun i => sub (fm i),fe⟩
private theorem removeOdd (lo : 5 ≤ k)
    (odd : OddIn G S) (nc : NoCut G S) (big : 2*k+1 ≤ #S)
    (deg : ∀ x ∈ S, k+1 ≤ d G S x) (none : Without G k S) :
    ∃ C ⊆ S, 2*k+3 ≤ #C ∧
      edges G S ≤ edges G (S \ C) + (#C+2 + 3*(#S-#C)) := by
  classical
  have has : ∃ n, 5 ≤ n ∧ n%2=1 ∧ Occurs G S n := by
    obtain ⟨n,hn,par,cyc⟩ := odd
    by_cases e : n = 3
    · exact triangleEar nc (e ▸ cyc) (by omega) (fun x hx => by have := deg x hx;omega)
    exact ⟨n,by omega,par,cyc⟩
  let n := Nat.find has
  obtain ⟨nn,par,v,vi,vm,ve⟩ : 5 ≤ n ∧ n%2=1 ∧ Occurs G S n := Nat.find_spec has
  have lower : 2*k+3 ≤ n := by
    have ne : ¬ n ≤ 2*k+1 := fun e => none n nn e par ⟨v,vi,vm,ve⟩
    omega
  let _ : NeZero n := ⟨by omega⟩
  have r : Ring G S v := ⟨by omega,par,vi,vm,ve,
    fun _ a b lt cyc => Nat.find_min has lt ⟨a,b,cyc⟩⟩
  let C := univ.image v
  have sub : C ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact vm _
  have eq : #C = n := by simp [C,card_image_of_injective _ vi]
  have cost : edges G C ≤ n+2 := r.edgesCap
  have price : (∑ x ∈ S \ C, d G C x) ≤ 3*(#S-#C) := by
    rw [←card_sdiff_of_subset sub,Nat.mul_comm,←Nat.nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun x hx => r.touches (mem_sdiff.mp hx).1 ?_
    intro i e
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
  refine ⟨C,sub,by omega,?_⟩
  rw [split_edges G (show S \ C ⊆ S from sdiff_subset),Finset.sdiff_sdiff_eq_self sub]
  omega
theorem noShort (lo : 5 ≤ k) (hi : k ≤ 9)
    (small : #S ≤ 8*k+1) (none : Without G k S) (bip : BipCap G k β S) :
    edges G S ≤ absolute k #S ∧ edges G S ≤ base k #S + β := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have line := atBase lo hi small
    unfold baseLine at line
    by_cases early : #S < 2*k+1
    · rw [if_pos early,decide_eq_true_eq] at line
      have := bound_edges G S
      omega
    rw [if_neg early] at line
    simp only [Bool.and_eq_true,decide_eq_true_eq] at line
    obtain ⟨⟨⟨lowQ,lowP,quarter,bcap⟩,cuts⟩,price⟩ := line
    have sub (T) (h : T ⊂ S) : edges G T ≤ absolute k #T ∧ edges G T ≤ base k #T + β :=
      ih T h ((card_lt_card h).le.trans small) (none.mono h.1) (bip.mono h.1)
    by_cases odd : OddIn G S
    case neg =>
      have a := mantel G odd
      have b := bip S (Subset.refl _) odd
      omega
    by_cases high : ∀ x ∈ S, k+1 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,h⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      rw [sdiff_singleton_eq_erase,one,sum_singleton,OddPaths.own_drop] at e
      have a := sub _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at a
      omega
    by_cases nc : NoCut G S
    case neg =>
      obtain ⟨A,B,a,b,c,e⟩ := cutSplit nc
      have x := card_lt_card a
      have y := card_lt_card b
      have w := extract cuts x.le
      simp only [show #S+1-#A = #B by omega,Bool.or_eq_true,decide_eq_true_eq] at w
      have u := sub _ a
      have v := sub _ b
      omega
    obtain ⟨C,cs,t,cost⟩ := removeOdd lo odd nc (by omega) high none
    have w := extract price (card_le_card cs)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at w
    have a := sub (S \ C) (strictCard sdiff_subset (by rw [card_sdiff_of_subset cs];omega))
    rw [card_sdiff_of_subset cs] at a
    omega
def Envelope (p : Nat → Nat) (m j P : Nat) := ∀ t ≤ m, p t + j*(m-t) ≤ P
structure Costs (H L : Nat → Nat) (ℓ m E A j P : Nat) : Prop where
  top : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  rare : ∀ i, ℓ/2 < i → H i ≤ 1
  area : A = H 0 + prefixSum H (ℓ-1)
  budget : A + L 0 + prefixSum L (ℓ-1) ≤ ℓ*m
  edges : E ≤ P
  low : E + j*H 0 ≤ L 0 + P + min j (m-H 0)*(H 0-H 1)
  high : ∀ i, 1 ≤ i → E + j*H i ≤ L i + P
open Nine.Gap (Rim)
variable {p : Nat → Nat} {ℓ j P : Nat}
theorem costs (r : Rim G S C ℓ) (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    (price : Envelope p #(S \ C) j P) :
    Costs (fun i => #(level (S \ C) (d G C) i)) (charge G (S \ C) (d G C))
      ℓ #(S \ C) (edges G (S \ C)) (∑ x ∈ S \ C, d G C x) j P := by
  let a := d G C
  let U := S \ C
  let H := fun i => #(level U a i)
  let L := charge G U a
  have bound : ∀ x ∈ U, a x ≤ ℓ := fun x _ => r.cap x
  have hi (i) (pos : 1 ≤ i) : edges G U + j*H i ≤ L i + P := by
    have c : edges G U ≤ L i + p (#U-H i) := high_charge G ih i pos
    have h : H i ≤ #U := card_filter_le ..
    have b : p (#U-H i) + j*H i ≤ P := by
      have d : p (#U-H i) + j*(#U-(#U-H i)) ≤ P := price _ (Nat.sub_le ..)
      rwa [show #U-(#U-H i)=H i by omega] at d
    omega
  have lo : 1 ≤ ℓ := by have := r.size;omega
  refine ⟨card_filter_le ..,fun _ => card_le_card (levelSub (Nat.le_succ _)),
    ?_,level_area lo bound,?_,?_,?_,hi⟩
  · intro i h
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨mx,dx⟩ := mem_filter.mp hx
    obtain ⟨my,dy⟩ := mem_filter.mp hy
    have := pair_cap G r.size r.card r.sub r.cycle r.no x mx y my ne
    omega
  · have b := r.budget
    unfold Budget at b
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at b
    rw [level_measure (d (retained G a) U) lo bound] at b
    rw [add_comm,←add_assoc] at b
    exact b
  · have b := ih _ (Subset.refl _)
    have h := price _ le_rfl
    omega
  · change edges G U + j*H 0 ≤ L 0 + P + min j (#U-H 0)*(H 0-H 1)
    have h0 : H 0 ≤ #U := card_filter_le ..
    have h1 : H 1 ≤ H 0 := card_le_card (levelSub (by decide : 0 ≤ 1))
    rcases Nat.le_total j (#U-H 0) with e|e
    · have le : L 1 ≤ L 0 := sum_le_sum_of_subset (levelSub (by decide : 0 ≤ 1))
      have b := hi 1 (by decide)
      rw [min_eq_left e,Nat.mul_sub]
      have := Nat.mul_le_mul_left j h1
      omega
    · rw [min_eq_right e]
      have c : edges G U ≤ L 0 + (p (#U-H 0)+(#U-H 0)*(#U-(#U-H 0)-H 1)) :=
        (low_charge G ih a).1
      have b : p (#U-H 0) + j*(#U-(#U-H 0)) ≤ P := price _ (Nat.sub_le ..)
      rw [show #U-(#U-H 0)=H 0 by omega] at c b
      omega
namespace Costs
variable {H L : Nat → Nat} {m E A : Nat}
theorem weak (s : Costs H L ℓ m E A j P) (d : Nat) (pos : 1 ≤ d) :
    H d ≤ H 1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases e : d=0
    · subst d; exact le_rfl
    exact (s.mono d).trans (ih (by omega))
private theorem count (s : Costs H L ℓ m E A j P) (d : Nat) :
    prefixSum H d ≤ min d (ℓ/2)*H 1 + (d-ℓ/2) := by
  induction d with
  | zero => simp [prefixSum]
  | succ d ih =>
    rw [prefixSum]
    rcases lt_or_ge d (ℓ/2) with h|h
    · rw [min_eq_left h.le] at ih
      rw [min_eq_left h,Nat.succ_mul]
      have w := s.weak (d+1) (by omega)
      omega
    · rw [min_eq_right h] at ih
      rw [min_eq_right (by omega : ℓ/2 ≤ d+1)]
      have w := s.rare (d+1) (by omega)
      omega
theorem raw (s : Costs H L ℓ m E A j P) :
    A ≤ H 0 + (ℓ/2)*H 1 + ℓ/2 := by
  have a := s.count (ℓ-1)
  have b := Nat.mul_le_mul_right (H 1) (min_le_right (ℓ-1) (ℓ/2))
  have := s.area
  omega
private theorem aggregate (s : Costs H L ℓ m E A j P) (wide : ℓ/2 ≤ j) (d : Nat) :
    j * prefixSum H d ≤ prefixSum L d + min d j * (P-E) + j * (d-j) := by
  induction d with
  | zero => simp [prefixSum]
  | succ d ih =>
    rw [prefixSum,prefixSum,Nat.mul_add]
    rcases lt_or_ge d j with h|h
    · rw [min_eq_left h.le,Nat.sub_eq_zero_of_le h.le,Nat.mul_zero] at ih
      rw [min_eq_left h,Nat.succ_mul,Nat.sub_eq_zero_of_le h,Nat.mul_zero]
      have := s.high (d+1) (by omega)
      omega
    · rw [min_eq_right h] at ih
      rw [min_eq_right (by omega : j ≤ d+1),show d+1-j=d-j+1 by omega,Nat.mul_succ]
      have := Nat.mul_le_mul_left j (s.rare (d+1) (by omega))
      rw [Nat.mul_one] at this
      omega
theorem cash (s : Costs H L ℓ m E A j P) (wide : ℓ/2 ≤ j) :
    (j+1)*(A+E) ≤ (j+1)*P + ℓ*m + min j (m-H 0)*(H 0-H 1) + j*(ℓ-1-j) := by
  have a := s.aggregate wide (ℓ-1)
  have b := Nat.mul_le_mul_right (P-E) (min_le_right (ℓ-1) j)
  have c := congrArg (j*·) s.area
  rw [Nat.mul_add] at c
  have d := s.budget
  have e := s.edges
  have f := s.low
  have g : j*(P-E)+j*E=j*P := by rw [←Nat.mul_add,Nat.sub_add_cancel e]
  rw [Nat.mul_add,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
  omega
end Costs
def site (ℓ m j R z : Nat) : Bool :=
  let y := m-z
  let h := (R-y)/(ℓ/2)
  decide (y + ℓ/2*y + ℓ/2 ≤ R) ||
    decide (ℓ*m + z*(y-h) + j*(ℓ-1-j) < (j+1)*(R+1))
theorem cashBound {H L : Nat → Nat} {m E A R : Nat} (s : Costs H L ℓ m E A j P)
    (wide : ℓ/2 ≤ j) (lo : 2 ≤ ℓ) (ok : allTo (site ℓ m j R) j = true) :
    E+A ≤ P+R := by
  let z := min j (m-H 0)
  let y := m-z
  have le : H 0 ≤ y := by unfold y z;have := s.top;omega
  have cap : H 1 ≤ y := (s.mono 0).trans le
  have test := extract ok (show z ≤ j from min_le_left ..)
  simp only [site,Bool.or_eq_true,decide_eq_true_eq] at test
  have e := s.edges
  have raw := s.raw
  by_contra bad
  rcases test with h|h
  · have := Nat.mul_le_mul_left (ℓ/2) cap
    unfold y at *
    omega
  have heavy : (R-y)/(ℓ/2) ≤ H 1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < ℓ/2)).mpr
    rw [Nat.mul_comm,Nat.mul_succ]
    omega
  have paid := s.cash wide
  have b := Nat.mul_le_mul_left z (show H 0-H 1 ≤ y-(R-y)/(ℓ/2) by omega)
  have strict := Nat.mul_le_mul_left (j+1) (show P+(R+1) ≤ A+E by omega)
  rw [Nat.mul_add] at strict
  unfold y z at *
  omega
theorem affine (r : Rim G S C ℓ) (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    (price : Envelope p #(S \ C) j P) (wide : ℓ/2 ≤ j) {R : Nat}
    (ok : allTo (site ℓ #(S \ C) j R) j = true) :
    edges G S ≤ edges G C + P + R := by
  have h := cashBound (costs r ih price) wide r.size ok
  rw [split_edges G (show S \ C ⊆ S from sdiff_subset),Finset.sdiff_sdiff_eq_self r.sub]
  omega
theorem near (r : Rim G S C ℓ) (long : 6 ≤ ℓ)
    (dense : pairs ℓ - (ℓ-4) < edges G C)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T) :
    let m := #(S \ C)
    edges G S + 1 ≤ pairs ℓ + p (m-1) + ℓ + m ∨
    ∃ u ≤ m, edges G S + u ≤ pairs ℓ + p u + 2*m := by
  have shape : Shape G (S \ C) (d G C) := by
    constructor
    · intro x hx y hy ne
      obtain ⟨xu,dx⟩ := mem_filter.mp hx
      obtain ⟨yu,dy⟩ := mem_filter.mp hy
      exact heavy_limit G long r.card dense r.sub r.no xu yu ne dx dy
    · intro x hx y hy adj
      obtain ⟨xu,dx⟩ := mem_filter.mp hx
      exact heavy_zero G long r.card dense r.sub r.no xu hy dx adj
    · intro x hx y hy ne z hz xz yz
      obtain ⟨xu,dx⟩ := mem_filter.mp hx
      obtain ⟨yu,dy⟩ := mem_filter.mp hy
      exact heavy_sep G long r.card dense r.sub r.no xu yu hz ne dx dy xz yz
  have a := bound_edges G C
  rw [r.card] at a
  have e := split_edges G (show S \ C ⊆ S from sdiff_subset)
  rw [Finset.sdiff_sdiff_eq_self r.sub] at e
  rcases near_delete G ih shape (fun x _ => r.cap x) with b|⟨u,h,b⟩
  · exact Or.inl (by omega)
  exact Or.inr ⟨u,h,by omega⟩
end Erdos556.OddEarly
end

-- OddEarlyTable
section
namespace Erdos556.OddEarly
open Levels
def thinCost (ℓ : Nat) := if ℓ = 5 then 10 else pairs ℓ - (ℓ-4)
def test (k ℓ n : Nat) (prev p : Nat → Nat) (j P : Nat) : Bool :=
  if n < 2*k+1 then decide (pairs n ≤ p n) else
  let m := n-ℓ
  decide (prev n ≤ p n) && decide (ℓ/2 ≤ j) && decide (P + thinCost ℓ ≤ p n) &&
  allTo (site ℓ m j (p n - P - thinCost ℓ)) j &&
  allTo (fun u => decide (p u+j*(m-u) ≤ P) &&
    (decide (ℓ = 5) || decide (pairs ℓ + p u + 2*m ≤ p n + u))) m &&
  (decide (ℓ = 5) || decide (pairs ℓ + p (m-1) + ℓ + m ≤ p n + 1))
def stage (k ℓ : Nat) (prev p slope price : Nat → Nat) :=
  allTo (fun n => test k ℓ n prev p (slope n) (price n)) (8*k+1)
def p8_5 (n : Nat) := ([0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,300,310,320,331,341,351,362,373,386,397,409,421,433,447,460,473,487,500,515,527,541,556,571,587,600,615,631,648,665] : List Nat)[n]?.getD 0
def j8_5 (n : Nat) := ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,9,9] : List Nat)[n-17]?.getD 0
def c8_5 (n : Nat) := ([96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,300,310,320,331,341,351,362,373,386,397,409,421,433,447,460,473,487,500,515,527,541,556,571,587] : List Nat)[n-17]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ok8_5 : stage 8 5 (base 8) p8_5 j8_5 c8_5 = true := by
  decide +kernel
def p8_7 (n : Nat) := ([0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,300,310,320,331,341,351,362,373,386,397,409,421,433,447,460,473,487,500,515,527,541,556,571,587,600,615,631,648,665] : List Nat)[n]?.getD 0
def j8_7 (n : Nat) := ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,9] : List Nat)[n-17]?.getD 0
def c8_7 (n : Nat) := ([80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,300,310,320,331,341,351,362,373,386,397,409,421,433,450,460,473,487,500,515,527,541,556] : List Nat)[n-17]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ok8_7 : stage 8 7 p8_5 p8_7 j8_7 c8_7 = true := by
  decide +kernel
def p8_9 (n : Nat) := ([0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,300,310,320,331,341,351,362,373,386,397,409,421,433,447,460,473,487,500,515,527,541,556,571,587,600,615,631,648,665] : List Nat)[n]?.getD 0
def j8_9 (n : Nat) := ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9] : List Nat)[n-17]?.getD 0
def c8_9 (n : Nat) := ([64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,300,310,320,331,341,351,362,373,386,397,409,421,433,450,460,473,487,500,515,527] : List Nat)[n-17]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ok8_9 : stage 8 9 p8_7 p8_9 j8_9 c8_9 = true := by
  decide +kernel
def p8_11 (n : Nat) := ([0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,301,311,321,331,341,351,362,373,386,397,409,421,433,447,460,473,487,500,515,527,541,556,571,587,600,615,631,648,665] : List Nat)[n]?.getD 0
def j8_11 (n : Nat) := ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9] : List Nat)[n-17]?.getD 0
def c8_11 (n : Nat) := ([48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,301,311,321,331,341,351,362,373,386,397,409,421,433,450,460,473,487,500] : List Nat)[n-17]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ok8_11 : stage 8 11 p8_9 p8_11 j8_11 c8_11 = true := by
  decide +kernel
def p8_13 (n : Nat) := ([0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,258,268,278,289,299,309,319,329,340,349,359,370,380,392,404,416,429,442,454,466,478,491,503,515,528,541,556,571,587,600,615,631,648,665] : List Nat)[n]?.getD 0
def j8_13 (n : Nat) := ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9] : List Nat)[n-17]?.getD 0
def c8_13 (n : Nat) := ([32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,258,268,278,289,299,309,319,329,340,349,359,370,380,392,404,423,432,442,454,466,478] : List Nat)[n-17]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ok8_13 : stage 8 13 p8_11 p8_13 j8_13 c8_13 = true := by
  decide +kernel
def p8_15 (n : Nat) := ([0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,201,210,219,228,238,248,258,269,278,289,299,310,320,330,341,352,364,375,386,399,411,424,436,448,461,474,488,499,512,525,539,551,562,573,587,602,617,631,645,660,676] : List Nat)[n]?.getD 0
def j8_15 (n : Nat) := ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,9,9] : List Nat)[n-17]?.getD 0
def c8_15 (n : Nat) := ([16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,201,210,219,228,238,248,258,269,278,289,299,310,320,330,341,352,369,378,387,399,411,424,436,448,461,474] : List Nat)[n-17]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ok8_15 : stage 8 15 p8_13 p8_15 j8_15 c8_15 = true := by
  decide +kernel
def p9_5 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,567,580,596,610,625,641,653,671,686,702,719,732,751,768,785,804,818] : List Nat)[n]?.getD 0
def j9_5 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10,10,10,10] : List Nat)[n-19]?.getD 0
def c9_5 (n : Nat) := ([126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,567,580,596,610,625,641,653,671,686,702,719,732] : List Nat)[n-19]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ok9_5 : stage 9 5 (base 9) p9_5 j9_5 c9_5 = true := by
  decide +kernel
def p9_7 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,567,580,596,610,625,641,653,671,686,702,719,732,751,768,785,804,818] : List Nat)[n]?.getD 0
def j9_7 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10,10,10] : List Nat)[n-19]?.getD 0
def c9_7 (n : Nat) := ([108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,570,580,596,610,625,641,653,671,686,702] : List Nat)[n-19]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ok9_7 : stage 9 7 p9_5 p9_7 j9_7 c9_7 = true := by
  decide +kernel
def p9_9 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,567,580,596,610,625,641,653,671,686,702,719,732,751,768,785,804,818] : List Nat)[n]?.getD 0
def j9_9 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10] : List Nat)[n-19]?.getD 0
def c9_9 (n : Nat) := ([90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,570,580,596,610,625,641,653,671] : List Nat)[n-19]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ok9_9 : stage 9 9 p9_7 p9_9 j9_9 c9_9 = true := by
  decide +kernel
def p9_11 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,567,580,596,610,625,641,653,671,686,702,719,732,751,768,785,804,818] : List Nat)[n]?.getD 0
def j9_11 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10] : List Nat)[n-19]?.getD 0
def c9_11 (n : Nat) := ([72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,570,580,596,610,625,641] : List Nat)[n-19]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ok9_11 : stage 9 11 p9_9 p9_11 j9_11 c9_11 = true := by
  decide +kernel
def p9_13 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,372,383,395,406,416,427,439,450,461,473,485,499,511,525,538,552,567,580,596,610,625,641,653,671,686,702,719,732,751,768,785,804,818] : List Nat)[n]?.getD 0
def j9_13 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10] : List Nat)[n-19]?.getD 0
def c9_13 (n : Nat) := ([54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,372,383,395,406,416,427,439,450,461,473,485,499,511,525,538,552,570,580,596,610] : List Nat)[n-19]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ok9_13 : stage 9 13 p9_11 p9_13 j9_13 c9_13 = true := by
  decide +kernel
def p9_15 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,326,337,349,360,371,382,393,405,416,427,438,449,461,472,484,496,509,524,537,551,564,577,591,604,618,631,644,658,671,686,702,719,732,751,768,785,804,818] : List Nat)[n]?.getD 0
def j9_15 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10] : List Nat)[n-19]?.getD 0
def c9_15 (n : Nat) := ([36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,326,337,349,360,371,382,393,405,416,427,438,449,461,472,484,496,509,530,540,551,564,577,591] : List Nat)[n-19]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ok9_15 : stage 9 15 p9_13 p9_15 j9_15 c9_15 = true := by
  decide +kernel
def p9_17 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,253,263,273,283,293,304,316,327,338,349,361,372,384,395,406,418,429,442,454,466,479,492,505,520,532,546,560,574,588,602,615,629,643,657,672,685,697,709,724,739,756,770,787,803,820,836] : List Nat)[n]?.getD 0
def j9_17 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10,10,10,10,10] : List Nat)[n-19]?.getD 0
def c9_17 (n : Nat) := ([18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,253,263,273,283,293,304,316,327,338,349,361,372,384,395,406,418,429,450,460,470,480,492,505,520,532,546,560,574,588] : List Nat)[n-19]?.getD 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem ok9_17 : stage 9 17 p9_15 p9_17 j9_17 c9_17 = true := by
  decide +kernel
end Erdos556.OddEarly
end

-- OddEarlyBound
section
namespace Erdos556.OddEarly
open Finset Six Levels OddBlock Nine.Gap
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S C : Finset V} {k ℓ β : Nat} {p q j P : Nat → Nat}
def Tail (G : SimpleGraph V) (k ℓ : Nat) (S : Finset V) :=
  ∀ n : Nat, ℓ+2 ≤ n → n ≤ 2*k+1 → n%2=1 → ¬Occurs G S n
def Bound (G : SimpleGraph V) [DecidableRel G.Adj] (k ℓ : Nat) (p : Nat → Nat) :=
  ∀ (S : Finset V) (β : Nat), #S ≤ 8*k+1 → Tail G k ℓ S → BipCap G k β S →
    edges G S ≤ p #S + β
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem Tail.mono (h : Tail G k ℓ S) (sub : C ⊆ S) : Tail G k ℓ C := by
  rintro n l u parity ⟨f,fi,fm,fe⟩
  exact h n l u parity ⟨f,fi,fun i => sub (fm i),fe⟩
theorem start (G : SimpleGraph V) [DecidableRel G.Adj] (lo : 5 ≤ k) (hi : k ≤ 9) :
    Bound G k 3 (base k) := fun _ _ small no bip => (noShort lo hi small no bip).2
private theorem rimStep (r : Rim G S C ℓ) (len : 5 ≤ ℓ)
    (big : 2*k+1 ≤ #S) (pass : test k ℓ #S q p (j #S) (P #S))
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T + β) : edges G S ≤ p #S + β := by
  have eq : #S-ℓ = #(S \ C) := by rw [card_sdiff_of_subset r.sub,r.card]
  rw [test,if_neg (by omega)] at pass
  simp only [Bool.and_eq_true,decide_eq_true_eq,eq] at pass
  obtain ⟨⟨⟨⟨⟨_,wide⟩,pay⟩,sites⟩,rows⟩,one⟩ := pass
  by_cases thin : edges G C ≤ thinCost ℓ
  · have price : Envelope (fun i => p i+β) #(S \ C) (j #S) (P #S+β) := by
      intro u uh
      have row := extract rows uh
      rw [Bool.and_eq_true,decide_eq_true_eq] at row
      dsimp only
      omega
    have a := affine r ih price wide sites
    omega
  have bigL : 6 ≤ ℓ := by
    by_contra b
    have f : ℓ = 5 := by omega
    have d := bound_edges G C
    rw [r.card,f] at d
    rw [f] at thin
    exact thin d
  have ne : ℓ ≠ 5 := by omega
  rw [thinCost,if_neg ne] at thin
  have n := near (p:=fun i => p i + β) r bigL (by omega) ih
  rcases n with e|⟨u,hu,d⟩
  · simp only [Bool.or_eq_true,decide_eq_true_eq] at one
    omega
  · have row := extract rows hu
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at row
    omega
theorem advance (earlier : Bound G k (ℓ-2) q)
    (len : 5 ≤ ℓ) (up : ℓ ≤ 2*k-1) (odd : ℓ%2=1)
    (ok : stage k ℓ q p j P = true) : Bound G k ℓ p := by
  intro S β small no bip
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have row := extract ok small
    by_cases early : #S < 2*k+1
    · rw [test,if_pos early,decide_eq_true_eq] at row
      exact (bound_edges G S).trans (row.trans (Nat.le_add_right ..))
    by_cases has : Occurs G S ℓ
    case neg =>
      have prior : Tail G k (ℓ-2) S := by
        intro n lo hi parity
        by_cases nℓ : n = ℓ
        · exact nℓ.symm ▸ has
        exact no n (by omega) hi parity
      have bound := earlier S β small prior bip
      rw [test,if_neg early] at row
      simp only [Bool.and_eq_true,decide_eq_true_eq] at row
      omega
    obtain ⟨f,fi,fm,fe⟩ := has
    let C := univ.image f
    have card : #C = ℓ := by simp [C,card_image_of_injective _ fi]
    have sub : C ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact fm _
    have r : Rim G S C ℓ := ⟨by omega,card,sub,⟨f,fi,fun i =>
      mem_image_of_mem _ (mem_univ i),fe⟩,no _ le_rfl (by omega) (by omega)⟩
    apply rimStep r len (by omega) row
    intro T ht
    have ts := ht.trans (show S \ C ⊆ S from sdiff_subset)
    have order := card_le_card ht
    rw [card_sdiff_of_subset sub,card] at order
    exact ih T (Thin.strictCard ts (by omega)) ((card_le_card ts).trans small)
      (no.mono ts) (bip.mono ts)
theorem upper8 (G : SimpleGraph V) [DecidableRel G.Adj] : Bound G 8 15 p8_15 := by
  have h3 := start (k:=8) G (by decide) (by decide)
  have h5 := advance (ℓ:=5) h3 (by decide) (by decide) (by decide) ok8_5
  have h7 := advance (ℓ:=7) h5 (by decide) (by decide) (by decide) ok8_7
  have h9 := advance (ℓ:=9) h7 (by decide) (by decide) (by decide) ok8_9
  have h11 := advance (ℓ:=11) h9 (by decide) (by decide) (by decide) ok8_11
  have h13 := advance (ℓ:=13) h11 (by decide) (by decide) (by decide) ok8_13
  have h15 := advance (ℓ:=15) h13 (by decide) (by decide) (by decide) ok8_15
  exact h15
theorem final8 (size : #S ≤ 65) (no : ¬ Occurs G S 17) (bip : BipCap G 8 β S) :
    edges G S ≤ 8*#S + 156 + β := by
  have tail : Tail G 8 15 S := by
    intro n low high _
    rw [show n=17 by omega]
    exact no
  have num : ∀ i : Fin 66, p8_15 i.val ≤ 8*i.val+156 := by decide +kernel
  exact (upper8 G S _ size tail bip).trans
    (Nat.add_le_add_right (num ⟨#S,by omega⟩) β)
theorem upper9 (G : SimpleGraph V) [DecidableRel G.Adj] : Bound G 9 17 p9_17 := by
  have h3 := start (k:=9) G (by decide) (by decide)
  have h5 := advance (ℓ:=5) h3 (by decide) (by decide) (by decide) ok9_5
  have h7 := advance (ℓ:=7) h5 (by decide) (by decide) (by decide) ok9_7
  have h9 := advance (ℓ:=9) h7 (by decide) (by decide) (by decide) ok9_9
  have h11 := advance (ℓ:=11) h9 (by decide) (by decide) (by decide) ok9_11
  have h13 := advance (ℓ:=13) h11 (by decide) (by decide) (by decide) ok9_13
  have h15 := advance (ℓ:=15) h13 (by decide) (by decide) (by decide) ok9_15
  have h17 := advance (ℓ:=17) h15 (by decide) (by decide) (by decide) ok9_17
  exact h17
theorem final9 (size : #S ≤ 73) (no : ¬ Occurs G S 19) (bip : BipCap G 9 β S) :
    edges G S ≤ 9*#S + 179 + β := by
  have tail : Tail G 9 17 S := by
    intro n low high _
    rw [show n=19 by omega]
    exact no
  have num : ∀ i : Fin 74, p9_17 i.val ≤ 9*i.val+179 := by decide +kernel
  exact (upper9 G S _ size tail bip).trans
    (Nat.add_le_add_right (num ⟨#S,by omega⟩) β)
theorem final89 (G : SimpleGraph V) [DecidableRel G.Adj] (lo : 8 ≤ k) (hi : k ≤ 9)
    (S : Finset V) (size : #S ≤ 8*k+1) (no : ¬ Occurs G S (2*k+1))
    (bip : BipCap G k β S) :
    edges G S ≤ k*#S + (if k=8 then 156 else 179) + β := by
  rcases show k=8 ∨ k=9 by omega with rfl|rfl
  · exact final8 size no bip
  exact final9 size no bip
end Erdos556.OddEarly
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

-- OddEarlyCut
section
namespace Erdos556.OddEarly
open Finset Six Levels OddBlock Nine.Gap.Thin
def cutBase (k n : Nat) :=
  max (base k n) (if 8*k-7 < n then k*n*(n-1)/(8*k-8) else 0)
private def testCut (k n : Nat) : Bool :=
  decide (n ≤ 8*k-7) ||
    (decide (cutBase k (n-1)+k ≤ cutBase k n) &&
      allTo (fun i => decide (i < 2) || decide (n ≤ i) ||
        decide (cutBase k i + cutBase k (n+1-i) ≤ cutBase k n)) n &&
      allTo (fun i => decide (i < 2*k+3) ||
        decide (cutBase k (n-i)+(i+2+3*(n-i)) ≤ cutBase k n)) n)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private theorem cert : ∀ i : Fin 3, allTo (testCut (i.val+5)) (8*(i.val+5)+1) = true := by
  decide +kernel
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} {k : Nat}
theorem cutBound (lo : 5 ≤ k) (hi : k ≤ 7)
    (small : #S ≤ 8*k+1) (none : Without G k S) (bip : SmallCap G k S) :
    edges G S ≤ cutBase k #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases big : 8*k-7 < #S
    case neg =>
      have cap : BipCap G k 0 S := fun T sub h =>
        bip T sub ((card_le_card sub).trans (le_of_not_gt big)) h
      exact (noShort lo (by omega) small none cap).2.trans (le_max_left ..)
    by_cases odd : OddIn G S
    case neg =>
      rw [cutBase,if_pos big]
      exact (average lo hi small big bip odd).trans (le_max_right ..)
    have c := cert ⟨k-5,by omega⟩
    change allTo (testCut (k-5+5)) (8*(k-5+5)+1) = true at c
    rw [Nat.sub_add_cancel lo] at c
    have line := extract c small
    simp only [testCut,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at line
    obtain ⟨⟨low,cuts⟩,price⟩ := line.resolve_left big.not_ge
    have sub (T) (h : T ⊂ S) : edges G T ≤ cutBase k #T :=
      ih T h ((card_lt_card h).le.trans small) (none.mono h.1) (bip.mono h.1)
    by_cases high : ∀ x ∈ S, k+1 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,h⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      rw [sdiff_singleton_eq_erase,one,sum_singleton,OddPaths.own_drop] at e
      have a := sub _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at a
      omega
    by_cases nc : NoCut G S
    case neg =>
      obtain ⟨A,B,a,b,h,e⟩ := cutSplit nc
      have x := card_lt_card a
      have y := card_lt_card b
      have w := extract cuts x.le
      simp only [show #S+1-#A = #B by omega,Bool.or_eq_true,decide_eq_true_eq] at w
      have u := sub _ a
      have v := sub _ b
      omega
    obtain ⟨C,cs,t,cost⟩ := Erdos556.OddEarly.removeOdd lo odd nc (by omega) high none
    have w := extract price (card_le_card cs)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at w
    have a := sub (S \ C) (strictCard sdiff_subset (by rw [card_sdiff_of_subset cs];omega))
    rw [card_sdiff_of_subset cs] at a
    omega
end Erdos556.OddEarly
end

-- OddEarlyGrid
section
namespace Erdos556.OddEarly
open Finset Six Levels Nine.Gap
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U S C : Finset V} {a : V → Nat} {ℓ m j k R T : Nat} {p : Nat → Nat}
def shortfall (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (j : Nat) :=
  ∑ x ∈ U, (j-d G U x)
omit [DecidableEq V] in
private theorem fullDegree (a : V → Nat) {x : V} (big : 1 < a x) :
    d G U x = d (retained G a) U x := by
  unfold d
  congr 1
  ext y
  change (y ∈ U.filter (G.Adj x)) ↔
    y ∈ U.filter (fun y => G.Adj x y ∧ 2 ≤ a x + a y)
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2,by omega⟩,fun h => ⟨h.1,h.2.1⟩⟩
omit [DecidableEq V] in
private theorem highCost (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (a : V → Nat) (j i : Nat) (hi : 1 ≤ i) :
    j * #(level U a i) ≤ charge G U a i + shortfall G U j := by
  let H := level U a i
  have step : (∑ _ ∈ H, j) ≤ ∑ x ∈ H, (d (retained G a) U x + (j-d G U x)) := by
    refine sum_le_sum fun x hx => ?_
    have h := (mem_filter.mp hx).2
    rw [←fullDegree a (by omega)]
    omega
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib] at step
  exact step.trans (Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset ..)) _)
private theorem lowCost (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (a : V → Nat) (j : Nat) :
    let y := #(level U a 0)
    j*y ≤ charge G U a 0 + shortfall G U j + min j (#U-y)*(y-#(level U a 1)) := by
  let P := level U a 0
  let H := level U a 1
  let z := min j (#U-#P)
  have sub : H ⊆ P := levelSub (by decide)
  have ps : P ⊆ U := filter_subset ..
  have loss : (∑ x ∈ P, (j-d G U x)) ≤ shortfall G U j := sum_le_sum_of_subset ps
  have step : (∑ _ ∈ P, j) ≤ ∑ x ∈ P, (d (retained G a) U x +
      (j-d G U x) + if x ∈ P \ H then z else 0) := by
    apply sum_le_sum
    intro x hx
    by_cases heavy : x ∈ H
    · rw [←fullDegree a (mem_filter.mp heavy).2]
      omega
    rw [if_pos (mem_sdiff.mpr ⟨hx,heavy⟩)]
    have cap : d G (U \ P) x ≤ #U-#P := by
      rw [←card_sdiff_of_subset ps];exact card_filter_le ..
    have retainedBound : d G P x ≤ d (retained G a) U x := by
      apply card_le_card
      intro y hy
      obtain ⟨yp,e⟩ := mem_filter.mp hy
      have tx := (mem_filter.mp hx).2
      have ty := (mem_filter.mp yp).2
      exact mem_filter.mpr ⟨ps yp,e,by omega⟩
    have := split_d G ps x
    unfold z
    omega
  have eq : P.filter (· ∈ P \ H) = P \ H := by ext; simp
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib,sum_add_distrib,
      ←sum_filter,eq,sum_const,smul_eq_mul,card_sdiff_of_subset sub,Nat.mul_comm _ z] at step
  exact step.trans (Nat.add_le_add_right (Nat.add_le_add_left loss _) _)
theorem variableCost (r : Rim G S C ℓ) (j : Nat) :
    Costs (fun i => #(level (S \ C) (d G C) i)) (charge G (S \ C) (d G C))
      ℓ #(S \ C) 0 (∑ x ∈ S \ C, d G C x) j (shortfall G (S \ C) j) := by
  have size := r.size
  have le := (show 1 ≤ ℓ by omega)
  have bd : ∀ x ∈ S \ C, d G C x ≤ ℓ := fun x _ => r.cap x
  refine ⟨card_filter_le ..,fun _ => card_le_card (levelSub (Nat.le_succ _)),
    ?_,level_area le bd,?_,Nat.zero_le _,?_,?_⟩
  · intro i h
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨mx,dx⟩ := mem_filter.mp hx
    obtain ⟨my,dy⟩ := mem_filter.mp hy
    have := pair_cap G r.size r.card r.sub r.cycle r.no x mx y my ne
    omega
  · have b := r.budget
    unfold Budget at b
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at b
    rw [level_measure (d (retained G (d G C)) (S \ C)) le bd,add_comm,←add_assoc] at b
    exact b
  · rw [zero_add]; exact lowCost _ _ _ _
  · intro i hi
    rw [zero_add];exact highCost _ _ _ _ _ hi
omit [DecidableEq V] in
private theorem heavyRaw (big : 2 ≤ #U)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x+a y ≤ 2*k) :
    (∑ x ∈ U, a x) ≤ k*#U := by
  classical
  by_cases huge : ∃ x ∈ U, k < a x
  · obtain ⟨x,hx,high⟩ := huge
    obtain ⟨y,hy,ne⟩ := exists_mem_ne big x
    have m : y ∈ U.erase x := mem_erase.mpr ⟨ne,hy⟩
    let R := (U.erase x).erase y
    have small : (∑ z ∈ R, a z) ≤ ∑ _ ∈ R, k := by
      apply sum_le_sum
      intro z hz
      obtain ⟨nz,zu⟩ := mem_erase.mp (mem_erase.mp hz).2
      have := pair z zu x hx nz
      omega
    have c := pair y hy x hx ne
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at small
    have e : #U = #R + 2 := by unfold R;rw [card_erase_of_mem m,card_erase_of_mem hx];omega
    rw [←add_sum_erase _ _ hx,←add_sum_erase _ _ m,e,Nat.mul_add,Nat.mul_comm k 2]
    change a x + (a y + ∑ z ∈ R, a z) ≤ _
    omega
  · have h : ∀ x ∈ U, a x ≤ k := fun x hx => le_of_not_gt fun t => huge ⟨x,hx,t⟩
    simpa [Nat.mul_comm] using sum_le_card_nsmul U a k h
theorem rawTight (r : Rim G S C ℓ) (odd : ℓ%2=1) :
    let a := d G C
    let U := S \ C
    (∑ x ∈ U, a x) ≤ #(level U a 0) + (ℓ/2)*max 2 #(level U a 1) := by
  let a := d G C
  let U := S \ C
  let Y := level U a 0
  let H := level U a 1
  have sub : H ⊆ Y := levelSub (by decide)
  have yu : Y ⊆ U := filter_subset ..
  change (∑ x ∈ U, a x) ≤ #Y + (ℓ/2)*max 2 #H
  by_cases big : 2 ≤ #H
  · have heavy : (∑ x ∈ H, a x) ≤ (ℓ/2+1)*#H := by
      apply heavyRaw big
      intro x hx y hy ne
      have b := pair_cap G r.size r.card r.sub r.cycle r.no _ (yu (sub hx)) _ (yu (sub hy)) ne
      exact b.trans (by omega)
    have eq : (∑ x ∈ Y, a x) = ∑ x ∈ U, a x := by
      apply sum_subset yu
      intro x hx out
      exact Nat.eq_zero_of_not_pos (fun pos => out (mem_filter.mpr ⟨hx,pos⟩))
    have sm : (∑ x ∈ Y \ H, a x) ≤ ∑ _ ∈ Y \ H, 1 := by
      refine sum_le_sum fun x hx => le_of_not_gt ?_
      obtain ⟨xy,xh⟩ := mem_sdiff.mp hx
      exact fun e => xh (mem_filter.mpr ⟨yu xy,e⟩)
    rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset sub] at sm
    rw [←eq,←sum_sdiff sub,max_eq_right big]
    rw [Nat.succ_mul] at heavy
    have := card_le_card sub
    omega
  · have b : (∑ x ∈ U, a x) ≤ #Y + ℓ/2*#H + ℓ/2 := (variableCost r 0).raw
    have c := Nat.mul_le_mul_left (ℓ/2) (by omega : #H ≤ 1)
    rw [Nat.mul_one] at c
    rw [max_eq_left (by omega : #H ≤ 2)]
    omega
def testSite (ℓ m j R z : Nat) :=
  let y := m-z
  let h := (R-y)/(ℓ/2)
  let low := if 2 ≤ h then h+1 else 0
  decide (y + ℓ/2 * max 2 y ≤ R) ||
    decide (ℓ*m + z*(y-low) + j*(ℓ-1-j) < (j+1)*(R+1))
theorem fee (r : Rim G S C ℓ) (odd : ℓ%2 = 1) (wide : ℓ/2 ≤ j)
    (ok : allTo (testSite ℓ #(S \ C) j R) j = true) :
    (∑ x ∈ S \ C, d G C x) ≤ shortfall G (S \ C) j + R := by
  let U := S \ C
  let Y := #(level U (d G C) 0)
  let H := #(level U (d G C) 1)
  let A := ∑ x ∈ U, d G C x
  let D := shortfall G U j
  let z := min j (#U-Y)
  let y := #U-z
  have le : Y ≤ y := by
    have top : Y ≤ #U := card_filter_le ..
    unfold y z
    omega
  have cap : H ≤ y := le_trans (card_le_card (levelSub (by decide : 0 ≤ 1))) le
  have t := extract ok (show z ≤ j from min_le_left ..)
  have raw : A ≤ Y + ℓ/2*max 2 H := rawTight r odd
  change A ≤ D + R
  by_contra bad
  have cost : (j+1)*(A+0) ≤ (j+1)*D + ℓ*#U + z*(Y-H) + j*(ℓ-1-j) :=
    (variableCost r j).cash wide
  let h := (R-y)/(ℓ/2)
  let low := if 2 ≤ h then h+1 else 0
  have size := r.size
  have pressure : h < max 2 H := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < ℓ/2)).mpr
    rw [Nat.mul_comm]
    have pos : 0 < ℓ/2 * max 2 H := Nat.mul_pos (by omega) (by omega)
    omega
  have ct : low ≤ H := by unfold low;split <;> omega
  have w := Nat.mul_le_mul_left z (show Y-H ≤ y-low by omega)
  have strict := Nat.mul_le_mul_left (j+1) (show D+(R+1) ≤ A+0 by omega)
  rw [Nat.mul_add] at strict
  change (decide (y + ℓ/2 * max 2 y ≤ R) ||
    decide (ℓ*#U + z*(y-low) + j*(ℓ-1-j) < (j+1)*(R+1))) = true at t
  simp only [Bool.or_eq_true,decide_eq_true_eq] at t
  have := Nat.mul_le_mul_left (ℓ/2) (max_le_max_left 2 cap)
  omega
def below (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (j : Nat) :=
  U.filter fun x => d G U x < j
theorem trim (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    {t : Nat} (lo : #(below G U j) ≤ t) (hi : t ≤ #(below G U (j+1))) :
    edges G U + shortfall G U j ≤ p (#U-t) + j*t := by
  have sub : below G U j ⊆ below G U (j+1) :=
    filter_subset_filter _ (Subset.refl _) |>.trans (by
      intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
        Nat.lt_succ_of_lt (mem_filter.mp hx).2⟩)
  obtain ⟨X,a,b,c⟩ := exists_subsuperset_card_eq sub lo hi
  have xu : X ⊆ U := b.trans (filter_subset ..)
  have r := ih (U \ X) sdiff_subset
  rw [card_sdiff_of_subset xu,c] at r
  have loss : (∑ x ∈ X, (j-d G U x)) = shortfall G U j := by
    apply sum_subset xu
    intro x hx out
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => out (a (mem_filter.mpr ⟨hx,h⟩)))
  have cost : (∑ x ∈ X, (d G U x + (j-d G U x))) = ∑ _ ∈ X, j := by
    apply sum_congr rfl
    intro x hx
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_filter.mp (b hx)).2)
  rw [sum_add_distrib,loss,sum_const,smul_eq_mul,c,Nat.mul_comm t j] at cost
  have eq : (∑ x ∈ X, d G U x) = 2*edges G X + ∑ x ∈ X, d G (U \ X) x := by
    simp only [split_d G xu,sum_add_distrib,hand]
  have := split_edges G xu
  omega
def barrier (p : Nat → Nat) (ℓ m T : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, b => decide (b = 0)
  | (r,u)::rest, j, b =>
    allTo (testSite ℓ m j r) j &&
    allTo (fun t => decide (t < u) || decide (m < t) || decide (p (m-t) + j*t + r ≤ T)) (max u (b-1)) &&
    barrier p ℓ m T rest (j+1) u
theorem ladder (r : Rim G S C ℓ) (odd : ℓ%2=1) (wide : ℓ/2 ≤ j)
    (ih : ∀ U ⊆ S \ C, edges G U ≤ p #U) {b : Nat}
    (start : #(below G (S \ C) j) < b)
    {rows : List (Nat × Nat)} (ok : barrier p ℓ #(S \ C) T rows j b) :
    edges G (S \ C) + (∑ x ∈ S \ C, d G C x) ≤ T := by
  induction rows generalizing j b with
  | nil =>
    rw [barrier,decide_eq_true_eq] at ok
    omega
  | cons row rest ind =>
    obtain ⟨v,u⟩ := row
    rw [barrier,Bool.and_eq_true,Bool.and_eq_true] at ok
    by_cases step : #(below G (S \ C) (j+1)) < u
    · exact ind (by omega) step ok.2
    let t := max u #(below G (S \ C) j)
    have t0 : #(below G (S \ C) j) ≤ t := le_max_right ..
    have t1 : t ≤ #(below G (S \ C) (j+1)) := by
      apply max_le (le_of_not_gt step)
      apply card_le_card
      intro x hx
      obtain ⟨a,q⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨a,Nat.lt_succ_of_lt q⟩
    have cut := trim G _ ih t0 t1
    have pay := fee r odd wide ok.1.1
    have bound := extract ok.1.2 (show t ≤ max u (b-1) by unfold t;omega)
    have tm : t ≤ #(S \ C) := t1.trans (card_filter_le ..)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at bound
    have := (show u ≤ t from le_max_left ..)
    omega
abbrev Scheme := List (Nat × Nat)
def gridTest (k ℓ n : Nat) (prev p : Nat → Nat) (rows : Scheme) : Bool :=
  if n < 2*k+1 then decide (pairs n ≤ p n) else
  let m := n-ℓ
  decide (prev n ≤ p n) && decide (thinCost ℓ ≤ p n) &&
  barrier p ℓ m (p n - thinCost ℓ) rows k (m+1) &&
  (decide (ℓ = 5) ||
    (decide (pairs ℓ + p (m-1) + ℓ + m ≤ p n + 1) &&
     allTo (fun u => decide (pairs ℓ + p u + 2*m ≤ p n + u)) m))
def gridStage (k ℓ : Nat) (prev p : Nat → Nat) (rows : Nat → Scheme) :=
  allTo (fun n => gridTest k ℓ n prev p (rows n)) (8*k+1)
def Truncated (G : SimpleGraph V) [DecidableRel G.Adj] (k ℓ : Nat) (q : Nat → Nat) :=
  ∀ S : Finset V, #S ≤ 8*k+1 → Tail G k ℓ S → SmallCap G k S → edges G S ≤ q #S
theorem gridStart (G : SimpleGraph V) [DecidableRel G.Adj] (lo : 5 ≤ k) (hi : k ≤ 7) :
    Truncated G k 3 (cutBase k) := fun _ size no bip => cutBound lo hi size no bip
theorem gridAdvance {q : Nat → Nat} {rows : Nat → Scheme}
    (earlier : Truncated G k (ℓ-2) q)
    (len : 5 ≤ ℓ) (up : ℓ ≤ 2*k-1) (odd : ℓ%2=1)
    (ok : gridStage k ℓ q p rows = true) : Truncated G k ℓ p := by
  intro S small no bip
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have row := extract ok small
    by_cases early : #S < 2*k+1
    · rw [gridTest,if_pos early,decide_eq_true_eq] at row
      exact (bound_edges G S).trans row
    rw [gridTest,if_neg early] at row
    simp only [Bool.and_eq_true,decide_eq_true_eq] at row
    obtain ⟨⟨⟨prev,cover⟩,bar⟩,nearTest⟩ := row
    by_cases has : Occurs G S ℓ
    case neg =>
      have prior : Tail G k (ℓ-2) S := by
        intro n lo hi parity
        by_cases nℓ : n = ℓ
        · exact nℓ.symm ▸ has
        exact no n (by omega) hi parity
      exact (earlier S small prior bip).trans prev
    obtain ⟨f,fi,fm,fe⟩ := has
    let C := univ.image f
    have card : #C = ℓ := by simp [C,card_image_of_injective _ fi]
    have sub : C ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact fm _
    have r : Rim G S C ℓ := ⟨by omega,card,sub,⟨f,fi,fun i =>
      mem_image_of_mem _ (mem_univ i),fe⟩,no _ le_rfl (by omega) (by omega)⟩
    have bound (X) (ht : X ⊆ S \ C) : edges G X ≤ p #X := by
      have ts := ht.trans (show S \ C ⊆ S from sdiff_subset)
      have order := card_le_card ht
      rw [card_sdiff_of_subset sub,card] at order
      exact ih X (Nine.Gap.Thin.strictCard ts (by omega)) ((card_le_card ts).trans small)
        (no.mono ts) (bip.mono ts)
    have eq : #S-ℓ = #(S \ C) := by rw [card_sdiff_of_subset sub,card]
    rw [eq] at bar nearTest
    by_cases thin : edges G C ≤ thinCost ℓ
    · have h := ladder r odd (by omega : ℓ/2 ≤ k) bound
        (Nat.lt_succ_of_le (card_filter_le ..)) bar
      rw [split_edges G (show S \ C ⊆ S from sdiff_subset),Finset.sdiff_sdiff_eq_self sub]
      omega
    have long : 6 ≤ ℓ := by
      by_contra h
      have f : ℓ = 5 := by omega
      have d := bound_edges G C
      rw [card,f] at d
      rw [f] at thin
      exact thin d
    have ne : ℓ ≠ 5 := by omega
    rw [thinCost,if_neg ne] at thin
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,ne,false_or] at nearTest
    rcases near (p:=p) r long (by omega) bound with e|⟨u,hu,d⟩
    · omega
    · have line := of_decide_eq_true (extract nearTest.2 hu)
      omega
end Erdos556.OddEarly
end

-- OddEarlyGridTable
section
namespace Erdos556.OddEarly
open Finset Six Levels OddBlock
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {k : Nat}
def p6_5 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,72,78,84,90,96,102,108,115,123,130,137,145,152,159,167,174,182,189,197,206,214,223,231,241,249,258,268,278,288,298,308,319,330,341,353,364,376] : List Nat)[n]?.getD 0
def steps6_5 (n : Nat) := ([[(8,0)],
  [(9,0)],
  [(10,0)],
  [(11,0)],
  [(12,0)],
  [(13,0)],
  [(14,0)],
  [(15,0)],
  [(17,0)],
  [(18,0)],
  [(19,0)],
  [(21,0)],
  [(22,0)],
  [(23,0)],
  [(25,0)],
  [(26,0)],
  [(28,1),(25,0)],
  [(29,2),(27,0)],
  [(30,2),(28,0)],
  [(32,2),(30,1),(27,0)],
  [(33,2),(31,2),(28,0)],
  [(35,3),(32,1),(30,0)],
  [(36,3),(33,2),(31,0)],
  [(37,2),(35,1),(33,0)],
  [(39,3),(36,2),(34,1),(32,0)],
  [(40,3),(38,3),(35,2),(33,0)],
  [(42,3),(39,3),(36,1),(35,0)],
  [(43,3),(40,2),(38,2),(36,0)],
  [(44,3),(41,2),(39,1),(37,0)],
  [(46,3),(43,2),(41,2),(38,0)],
  [(47,3),(44,3),(42,3),(39,0)],
  [(49,3),(46,2),(43,1),(41,0)],
  [(50,2),(47,2),(44,1),(42,0)],
  [(51,2),(48,2),(45,1),(43,0)],
  [(53,2),(49,2),(47,1),(45,0)],
  [(54,2),(51,2),(48,1),(46,0)],
  [(56,2),(52,2),(50,1),(47,0)]] : List Scheme)[n-13]?.getD []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem ok6_5 : gridStage 6 5 (cutBase 6) p6_5 steps6_5 = true := by decide +kernel
def p6_7 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,72,78,84,90,96,102,108,115,123,130,137,145,152,159,167,174,182,189,197,206,214,223,231,241,249,258,268,278,288,298,308,319,330,341,353,364,376] : List Nat)[n]?.getD 0
def steps6_7 (n : Nat) := ([[(7,0)],
  [(8,0)],
  [(10,0)],
  [(11,0)],
  [(13,0)],
  [(14,0)],
  [(15,0)],
  [(16,0)],
  [(18,0)],
  [(19,0)],
  [(21,0)],
  [(23,0)],
  [(24,0)],
  [(26,0)],
  [(27,0)],
  [(29,0)],
  [(31,0)],
  [(32,0)],
  [(34,0)],
  [(36,0)],
  [(38,1),(34,0)],
  [(39,1),(35,0)],
  [(40,1),(37,0)],
  [(42,1),(39,0)],
  [(44,2),(41,0)],
  [(46,2),(42,0)],
  [(47,1),(43,0)],
  [(49,2),(45,0)],
  [(51,2),(47,0)],
  [(53,2),(49,0)],
  [(54,2),(50,1),(46,0)],
  [(55,2),(51,0)],
  [(57,1),(53,0)],
  [(59,1),(55,0)],
  [(61,1),(56,0)],
  [(62,1),(58,0)],
  [(64,1),(59,0)]] : List Scheme)[n-13]?.getD []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem ok6_7 : gridStage 6 7 p6_5 p6_7 steps6_7 = true := by decide +kernel
def p6_9 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,72,78,84,90,96,102,108,115,123,130,138,146,154,161,169,178,185,193,201,209,217,225,233,241,249,259,268,278,289,298,308,319,330,341,353,364,376] : List Nat)[n]?.getD 0
def steps6_9 (n : Nat) := ([[(7,0)],
  [(9,0)],
  [(10,0)],
  [(12,0)],
  [(13,0)],
  [(15,0)],
  [(16,0)],
  [(18,0)],
  [(20,0)],
  [(21,0)],
  [(23,0)],
  [(25,0)],
  [(27,0)],
  [(28,0)],
  [(30,0)],
  [(33,0)],
  [(34,0)],
  [(36,0)],
  [(38,0)],
  [(40,0)],
  [(42,1),(37,0)],
  [(44,2),(39,0)],
  [(46,3),(41,0)],
  [(48,4),(43,3),(39,0)],
  [(50,5),(45,5),(40,0)],
  [(51,5),(46,3),(42,0)],
  [(54,6),(48,4),(44,3),(41,0)],
  [(56,5),(50,4),(46,4),(42,0)],
  [(58,5),(52,3),(48,0)],
  [(59,5),(54,4),(49,0)],
  [(61,5),(55,3),(50,0)],
  [(63,4),(57,2),(52,0)],
  [(66,4),(59,1),(54,0)],
  [(67,3),(61,0)],
  [(69,2),(63,0)],
  [(71,2),(64,0)],
  [(73,2),(66,0)]] : List Scheme)[n-13]?.getD []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem ok6_9 : gridStage 6 9 p6_7 p6_9 steps6_9 = true := by decide +kernel
def p6_11 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,72,78,84,90,98,105,113,120,128,136,144,152,161,169,176,185,193,201,209,218,226,234,242,251,260,270,280,290,301,310,320,331,341,351,360,371,381] : List Nat)[n]?.getD 0
def steps6_11 (n : Nat) := ([[(6,0)],
  [(8,0)],
  [(10,0)],
  [(12,0)],
  [(14,0)],
  [(15,0)],
  [(17,0)],
  [(18,0)],
  [(20,0)],
  [(22,0)],
  [(24,0)],
  [(26,0)],
  [(29,0)],
  [(31,0)],
  [(32,0)],
  [(35,0)],
  [(37,0)],
  [(39,0)],
  [(41,0)],
  [(44,1),(39,0)],
  [(46,2),(41,0)],
  [(48,3),(43,1),(38,0)],
  [(50,4),(45,3),(40,0)],
  [(53,5),(47,4),(42,0)],
  [(55,6),(49,5),(44,2),(40,0)],
  [(57,6),(51,5),(46,3),(42,0)],
  [(59,6),(53,5),(48,4),(44,0)],
  [(61,6),(55,5),(50,5),(45,0)],
  [(64,6),(57,5),(52,0)],
  [(65,6),(59,6),(53,0)],
  [(68,7),(61,5),(56,5),(51,0)],
  [(70,6),(63,5),(58,2),(53,0)],
  [(73,7),(66,6),(60,3),(55,0)],
  [(74,6),(68,6),(62,4),(56,0)],
  [(77,7),(69,6),(63,5),(58,0)],
  [(79,7),(71,6),(65,2),(60,0)],
  [(82,7),(74,7),(67,3),(62,0)]] : List Scheme)[n-13]?.getD []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem ok6_11 : gridStage 6 11 p6_9 p6_11 steps6_11 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem upper6 (G : SimpleGraph V) [DecidableRel G.Adj] : Truncated G 6 11 p6_11 := by
  have h3 := gridStart (k:=6) G (by decide) (by decide)
  have h5 := gridAdvance (ℓ:=5) h3 (by decide) (by decide) (by decide) ok6_5
  have h7 := gridAdvance (ℓ:=7) h5 (by decide) (by decide) (by decide) ok6_7
  have h9 := gridAdvance (ℓ:=9) h7 (by decide) (by decide) (by decide) ok6_9
  have h11 := gridAdvance (ℓ:=11) h9 (by decide) (by decide) (by decide) ok6_11
  exact h11
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem final6 (size : #S ≤ 49) (no : ¬ Occurs G S 13) (bip : SmallCap G 6 S) :
    edges G S ≤ 6*#S + 87 := by
  have tail : Tail G 6 11 S := by
    intro n low high _
    rw [show n=13 by omega]
    exact no
  have num : ∀ i : Fin 50, p6_11 i.val ≤ 6*i.val+87 := by decide +kernel
  exact (upper6 G S size tail bip).trans (num ⟨#S,by omega⟩)
def p7_5 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,98,105,112,119,126,133,140,147,154,162,170,178,187,196,203,212,220,229,237,245,253,262,272,281,291,301,310,320,330,341,351,362,373,384,396,407,420,432,444,457,469,484,497] : List Nat)[n]?.getD 0
def steps7_5 (n : Nat) := ([[(9,0)],
  [(10,0)],
  [(11,0)],
  [(12,0)],
  [(13,0)],
  [(14,0)],
  [(16,0)],
  [(17,0)],
  [(18,0)],
  [(19,0)],
  [(20,0)],
  [(21,0)],
  [(23,0)],
  [(24,0)],
  [(25,0)],
  [(27,0)],
  [(28,0)],
  [(30,0)],
  [(31,0)],
  [(32,0)],
  [(33,1),(31,0)],
  [(35,2),(33,2),(30,0)],
  [(36,2),(34,1),(32,0)],
  [(38,3),(35,2),(33,0)],
  [(39,3),(36,0)],
  [(40,2),(38,0)],
  [(41,2),(39,1),(37,0)],
  [(43,2),(41,2),(38,0)],
  [(44,2),(42,2),(39,0)],
  [(46,3),(43,2),(41,1),(39,0)],
  [(47,3),(44,2),(42,2),(40,0)],
  [(48,3),(45,2),(43,2),(41,0)],
  [(49,3),(47,3),(45,3),(42,0)],
  [(51,3),(48,2),(46,2),(44,0)],
  [(52,2),(50,2),(47,1),(45,0)],
  [(54,3),(51,2),(48,2),(46,0)],
  [(55,2),(52,2),(50,1),(48,0)],
  [(56,2),(53,2),(51,1),(49,0)],
  [(58,2),(55,2),(52,1),(50,0)],
  [(59,2),(56,2),(54,1),(51,0)],
  [(61,2),(58,2),(55,2),(52,0)],
  [(62,2),(59,1),(56,1),(54,0)],
  [(63,2),(60,2),(57,1),(55,0)]] : List Scheme)[n-15]?.getD []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem ok7_5 : gridStage 7 5 (cutBase 7) p7_5 steps7_5 = true := by decide +kernel
def p7_7 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,98,105,112,119,126,133,140,147,154,162,170,178,187,196,203,212,220,229,237,245,253,262,272,281,291,301,310,320,330,341,351,362,373,384,396,407,420,432,444,457,469,484,497] : List Nat)[n]?.getD 0
def steps7_7 (n : Nat) := ([[(9,0)],
  [(10,0)],
  [(11,0)],
  [(13,0)],
  [(14,0)],
  [(15,0)],
  [(16,0)],
  [(17,0)],
  [(19,0)],
  [(20,0)],
  [(22,0)],
  [(23,0)],
  [(25,0)],
  [(26,0)],
  [(28,0)],
  [(29,0)],
  [(31,0)],
  [(33,0)],
  [(34,0)],
  [(35,0)],
  [(37,0)],
  [(39,0)],
  [(41,0)],
  [(42,0)],
  [(43,0)],
  [(45,0)],
  [(47,0)],
  [(49,0)],
  [(50,0)],
  [(51,0)],
  [(53,1),(50,0)],
  [(55,1),(51,0)],
  [(56,1),(53,0)],
  [(58,1),(54,0)],
  [(59,1),(55,0)],
  [(61,1),(57,0)],
  [(63,1),(59,0)],
  [(64,1),(60,0)],
  [(66,1),(62,0)],
  [(67,1),(63,0)],
  [(69,1),(64,0)],
  [(70,0)],
  [(72,0)]] : List Scheme)[n-15]?.getD []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem ok7_7 : gridStage 7 7 p7_5 p7_7 steps7_7 = true := by decide +kernel
def p7_9 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,98,105,112,119,126,133,140,147,154,162,170,178,187,196,203,212,220,229,237,245,254,263,272,281,291,301,310,320,330,341,351,362,373,384,396,407,420,432,444,457,469,484,497] : List Nat)[n]?.getD 0
def steps7_9 (n : Nat) := ([[(8,0)],
  [(10,0)],
  [(11,0)],
  [(13,0)],
  [(14,0)],
  [(16,0)],
  [(17,0)],
  [(18,0)],
  [(20,0)],
  [(22,0)],
  [(23,0)],
  [(25,0)],
  [(27,0)],
  [(29,0)],
  [(30,0)],
  [(32,0)],
  [(34,0)],
  [(36,0)],
  [(37,0)],
  [(39,0)],
  [(41,0)],
  [(43,0)],
  [(45,0)],
  [(46,0)],
  [(48,0)],
  [(50,0)],
  [(52,1),(48,0)],
  [(54,2),(49,0)],
  [(55,1),(50,0)],
  [(57,1),(52,0)],
  [(59,1),(54,0)],
  [(61,1),(56,0)],
  [(63,1),(58,0)],
  [(64,1),(59,0)],
  [(66,1),(61,0)],
  [(68,1),(63,0)],
  [(70,1),(65,0)],
  [(72,1),(67,0)],
  [(74,1),(68,0)],
  [(76,1),(69,0)],
  [(78,1),(71,0)],
  [(80,0)],
  [(81,0)]] : List Scheme)[n-15]?.getD []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem ok7_9 : gridStage 7 9 p7_7 p7_9 steps7_9 = true := by decide +kernel
def p7_11 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,98,105,112,119,126,133,140,147,154,162,171,180,189,198,207,215,225,234,243,252,261,270,279,288,297,306,315,324,333,344,355,365,376,387,398,409,420,432,444,457,469,484,497] : List Nat)[n]?.getD 0
def steps7_11 (n : Nat) := ([[(8,0)],
  [(10,0)],
  [(12,0)],
  [(13,0)],
  [(15,0)],
  [(16,0)],
  [(18,0)],
  [(19,0)],
  [(21,0)],
  [(23,0)],
  [(25,0)],
  [(27,0)],
  [(29,0)],
  [(31,0)],
  [(33,0)],
  [(34,0)],
  [(37,0)],
  [(39,0)],
  [(41,0)],
  [(43,0)],
  [(45,0)],
  [(47,0)],
  [(49,0)],
  [(51,0)],
  [(53,1),(48,0)],
  [(55,2),(50,0)],
  [(57,3),(52,0)],
  [(59,4),(53,1),(49,0)],
  [(61,5),(56,5),(51,0)],
  [(63,5),(58,5),(53,0)],
  [(66,6),(60,4),(55,0)],
  [(68,6),(62,5),(56,0)],
  [(69,6),(63,5),(58,0)],
  [(71,6),(65,5),(60,0)],
  [(74,6),(67,5),(62,0)],
  [(76,6),(69,5),(64,0)],
  [(78,6),(72,6),(66,0)],
  [(80,6),(73,4),(67,0)],
  [(82,5),(75,3),(69,0)],
  [(84,4),(77,1),(71,0)],
  [(86,4),(79,1),(73,0)],
  [(88,2),(81,0)],
  [(90,2),(83,0)]] : List Scheme)[n-15]?.getD []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem ok7_11 : gridStage 7 11 p7_9 p7_11 steps7_11 = true := by decide +kernel
def p7_13 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,98,105,112,119,126,135,143,152,161,170,179,188,197,206,215,224,233,243,252,261,271,280,290,298,308,317,327,337,348,359,370,380,392,403,414,425,437,448,460,471,483,494,505] : List Nat)[n]?.getD 0
def steps7_13 (n : Nat) := ([[(7,0)],
  [(9,0)],
  [(11,0)],
  [(13,0)],
  [(15,0)],
  [(17,0)],
  [(18,0)],
  [(20,0)],
  [(22,0)],
  [(24,0)],
  [(26,0)],
  [(28,0)],
  [(30,0)],
  [(32,0)],
  [(34,0)],
  [(36,0)],
  [(38,0)],
  [(41,0)],
  [(43,0)],
  [(45,0)],
  [(48,0)],
  [(50,0)],
  [(53,1),(47,0)],
  [(54,2),(49,0)],
  [(57,3),(51,0)],
  [(59,4),(54,3),(49,0)],
  [(62,5),(56,4),(50,0)],
  [(64,6),(57,4),(53,0)],
  [(66,6),(60,5),(55,0)],
  [(68,6),(62,5),(57,0)],
  [(71,6),(64,5),(59,1),(54,0)],
  [(73,7),(67,7),(60,2),(56,0)],
  [(75,6),(68,5),(63,3),(58,0)],
  [(77,6),(71,6),(65,4),(60,0)],
  [(80,7),(73,6),(67,5),(62,0)],
  [(82,7),(75,6),(69,6),(63,0)],
  [(85,7),(78,7),(71,4),(65,0)],
  [(87,7),(79,6),(73,5),(67,0)],
  [(89,7),(81,6),(75,4),(70,0)],
  [(92,7),(84,7),(77,5),(72,0)],
  [(94,7),(86,6),(79,2),(74,0)],
  [(96,7),(88,7),(82,7),(75,0)],
  [(98,8),(90,6),(83,4),(77,0)]] : List Scheme)[n-15]?.getD []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem ok7_13 : gridStage 7 13 p7_11 p7_13 steps7_13 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem upper7 (G : SimpleGraph V) [DecidableRel G.Adj] : Truncated G 7 13 p7_13 := by
  have h3 := gridStart (k:=7) G (by decide) (by decide)
  have h5 := gridAdvance (ℓ:=5) h3 (by decide) (by decide) (by decide) ok7_5
  have h7 := gridAdvance (ℓ:=7) h5 (by decide) (by decide) (by decide) ok7_7
  have h9 := gridAdvance (ℓ:=9) h7 (by decide) (by decide) (by decide) ok7_9
  have h11 := gridAdvance (ℓ:=11) h9 (by decide) (by decide) (by decide) ok7_11
  have h13 := gridAdvance (ℓ:=13) h11 (by decide) (by decide) (by decide) ok7_13
  exact h13
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem final7 (size : #S ≤ 57) (no : ¬ Occurs G S 15) (bip : SmallCap G 7 S) :
    edges G S ≤ 7*#S + 106 := by
  have tail : Tail G 7 13 S := by
    intro n low high _
    rw [show n=15 by omega]
    exact no
  have num : ∀ i : Fin 58, p7_13 i.val ≤ 7*i.val+106 := by decide +kernel
  exact (upper7 G S size tail bip).trans (num ⟨#S,by omega⟩)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem final67 (G : SimpleGraph V) [DecidableRel G.Adj] (lo : 6 ≤ k) (hi : k ≤ 7)
    (S : Finset V) (size : #S ≤ 8*k+1) (no : ¬ Occurs G S (2*k+1))
    (bip : SmallCap G k S) :
    edges G S ≤ k*#S + (if k=6 then 87 else 106) := by
  rcases show k=6 ∨ k=7 by omega with rfl|rfl
  · exact final6 size no bip
  exact final7 size no bip
end Erdos556.OddEarly
end

-- OddProfile
section
namespace Erdos556.OddEarly.Fifth
open Erdos556.Levels
def inner (l n : Nat) : Nat :=
  if l = 5 then (if n ≤ 33 then 7 else 10)
  else if l = 7 then 18 else 31
structure oddProfile (p H L : Nat → Nat) (l m E A b c t low : Nat) : Prop where
  sentinel : b = 1 ∨ (l+1)/2 < b
  ceiling : b ≤ l
  cap : c = min ((l+1)/2) (l+1-b)
  tail : t = b-c
  lower : low = if b = 1 then 0 else 1
  size : H 0 ≤ m
  mono : ∀ i, H (i+1) ≤ H i
  floorH : ∀ i, i < c → low ≤ H i
  ones : ∀ i, c ≤ i → i < c+t → H i = 1
  area : A = H 0 + prefixSum H (c-1) + t
  outside : E ≤ p m
  scarce : E ≤ m + p (m-H (l/2))
  first : E ≤ L 0 + (p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1))
  twice : 2*E ≤ L 0 + 2*(p (m-H 0) + (m-H 0)*(m-(m-H 0)-H 1)) + (m-H 0)*H 1
  levels : ∀ i, 1 ≤ i → i < c+t → E ≤ L i + p (m-H i)
  budget : A + L 0 + prefixSum L (c+t-1) ≤ l*m
private def through (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => test (n+1) && through test n
private theorem through_at {test : Nat → Bool} {x n : Nat}
    (ok : through test n = true) (hx : 1 ≤ x) (hn : x ≤ n) : test x = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [through, Bool.and_eq_true] at ok
    by_cases eq : x = n + 1
    · exact eq ▸ ok.1
    · exact ih ok.2 (by omega)
private def initial (p : Nat → Nat) (m t x y e : Nat) : Nat :=
  let d := m - x
  let u := p d + d * (m - d - y)
  max (e - u) (2*e - (2*u + d*y)) + t * (e - p (m-1))
private def extend (p : Nat → Nat) (m : Nat) (cost : Nat → Nat) (x e : Nat) : Nat :=
  cost e + (e - p (m-x))
private def stop (outside budget target r s h : Nat) (cost : Nat → Nat) : Bool :=
  let e := target + 1 - (s + r*h)
  Nat.ble (outside+1) e || Nat.ble (budget+1) (s + cost e)
private def upto (test : Nat → Bool) (n : Nat) : Bool :=
  test 0 && through test n
private theorem upto_at {test : Nat → Bool} {x n : Nat}
    (ok : upto test n = true) (hn : x ≤ n) : test x = true := by
  rw [upto, Bool.and_eq_true] at ok
  by_cases h : x = 0
  · exact h ▸ ok.1
  · exact through_at ok.2 (by omega) hn
private def descend (cut test : Nat → Bool) : Nat → Bool
  | 0 => test 0
  | n+1 => cut (n+1) || (test (n+1) && descend cut test n)
private theorem descend_at {cut test : Nat → Bool} {x n : Nat}
    (ok : descend cut test n = true) (hx : x ≤ n)
    (live : ∀ k, x ≤ k → cut k = true → False) : test x = true := by
  induction n with
  | zero =>
    rw [descend] at ok
    exact (show x = 0 by omega) ▸ ok
  | succ n ih =>
    rw [descend, Bool.or_eq_true, Bool.and_eq_true] at ok
    have pair := ok.resolve_left (live _ hx)
    by_cases eq : x = n + 1
    · exact eq ▸ pair.1
    · exact ih pair.2 (by omega)
private def scan (p : Nat → Nat) (l m c target : Nat) :
    Nat → Nat → Nat → (Nat → Nat) → Bool
  | 0, s, h, cost =>
    stop (p m) (l*m) target 0 s h cost ||
    (c-1 == l/2 && Nat.ble (s + (m + p (m-h))) target)
  | r+1, s, h, cost =>
    descend (fun k => stop (p m) (l*m) target (r+1) s k cost)
      (fun x => scan p l m c target r (s+x) x (extend p m cost x)) h
private def row (p : Nat → Nat) (l m target c t x : Nat) : Bool :=
  if c = 1 then
    scan p l m c target 0 (x+t) x (initial p m t x 1)
  else
    upto (fun y =>
      scan p l m c target (c-2) (x+t+y) y (extend p m (initial p m t x y) y)) x
def thin (l : Nat) (p : Nat → Nat) (n : Nat) : Bool :=
  let m := n-l
  let target := p n - inner l n
  through (fun b =>
    if b = 1 ∨ (l+1)/2 < b then
      let c := min ((l+1)/2) (l+1-b)
      upto (row p l m target c (b-c)) m
    else true) l
private theorem sum_step (f : Nat → Nat) (i : Nat) :
    prefixSum f (i+1) = prefixSum f i + f (i+1) := by rfl
private theorem sum_upper {H : Nat → Nat} (mono : ∀ i, H (i+1) ≤ H i)
    (i r k : Nat) (hk : H (i+1) ≤ k) :
    prefixSum H (i+r) ≤ prefixSum H i + r*k := by
  induction r generalizing i with
  | zero => simp only [Nat.add_zero, Nat.zero_mul, Nat.le_refl]
  | succ r ih =>
    rw [show i + r.succ = i + 1 + r by omega, Nat.succ_mul]
    have h := ih (i+1) (Nat.le_trans (mono (i+1)) hk)
    rw [sum_step H i] at h
    omega
private theorem sum_lower {L : Nat → Nat} {i d k : Nat}
    (h : ∀ j, i < j → j ≤ i+d → k ≤ L j) :
    prefixSum L i + d*k ≤ prefixSum L (i+d) := by
  induction d with
  | zero => simp only [Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | succ d ih =>
    rw [← Nat.add_assoc i d 1, sum_step L (i+d), Nat.succ_mul]
    have last := h (i+d+1) (by omega) (by omega)
    have prev := ih (fun j hj hj' => h j hj (by omega))
    omega
variable {p H L : Nat → Nat} {l m E A b c t low : Nat}
private def Paid (L : Nat → Nat) (E c t i : Nat) (cost : Nat → Nat) : Prop :=
  ∀ e, e ≤ E → cost e + prefixSum L (c-1) ≤ L 0 + prefixSum L i + prefixSum L (c+t-1)
private theorem start_paid (P : oddProfile p H L l m E A b c t low) (hc : 1 ≤ c) :
    Paid L E c t 0 (initial p m t (H 0) (H 1)) := by
  intro e he
  have tail : prefixSum L (c-1) + t*(e - p (m-1)) ≤ prefixSum L (c-1+t) := by
    apply sum_lower
    intro j hj hj'
    have h := P.levels j (by omega) (by omega)
    rw [P.ones j (by omega) (by omega)] at h
    omega
  rw [show c-1+t = c+t-1 by omega] at tail
  have first := P.first
  have twice := P.twice
  simp only [initial]
  omega
private theorem next_paid (P : oddProfile p H L l m E A b c t low)
    {cost : Nat → Nat} {i : Nat} (hi : i+1 < c) (h : Paid L E c t i cost) :
    Paid L E c t (i+1) (extend p m cost (H (i+1))) := by
  intro e he
  have level := P.levels (i+1) (by omega) (by omega)
  have old := h e he
  rw [sum_step]
  unfold extend
  omega
private theorem cannot_stop (P : oddProfile p H L l m E A b c t low)
    {target s r i : Nat} {cost : Nat → Nat}
    (bad : target < E + A) (hr : i+r = c-1)
    (hs : s = H 0 + prefixSum H i + t) (pay : Paid L E c t i cost)
    {k : Nat} (hk : H (i+1) ≤ k)
    (done : stop (p m) (l*m) target r s k cost = true) : False := by
  have area := P.area
  rw [← hr] at area
  have upper := sum_upper P.mono i r k hk
  have lower : prefixSum H i + r*0 ≤ prefixSum H (i+r) :=
    sum_lower (fun _ _ _ => Nat.zero_le _)
  rw [Nat.mul_zero] at lower
  have he : target + 1 - (s + r * k) ≤ E := by omega
  have bound := pay _ he
  rw [← hr] at bound
  have lmono : prefixSum L i + r*0 ≤ prefixSum L (i+r) :=
    sum_lower (fun _ _ _ => Nat.zero_le _)
  rw [Nat.mul_zero] at lmono
  have budget := P.budget
  have outside := P.outside
  unfold stop at done
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at done
  omega
private theorem scan_sound (P : oddProfile p H L l m E A b c t low)
    {target s r i : Nat} {cost : Nat → Nat}
    (bad : target < E + A) (hr : i+r = c-1)
    (hs : s = H 0 + prefixSum H i + t) (pay : Paid L E c t i cost)
    (ok : scan p l m c target r s (H i) cost = true) : False := by
  induction r generalizing i s cost with
  | zero =>
    rw [scan, Bool.or_eq_true] at ok
    rcases ok with done | more
    · exact cannot_stop P bad hr hs pay (P.mono i) done
    · rw [Bool.and_eq_true, Nat.ble_eq] at more
      have eq : i = l/2 := hr.trans (eq_of_beq more.1)
      have scarce := P.scarce
      rw [← eq] at scarce
      have area := P.area
      rw [← hr, Nat.add_zero] at area
      omega
  | succ r ih =>
    rw [scan] at ok
    have hi : i+1 < c := by omega
    have step := descend_at ok (P.mono i) (fun _ hk => cannot_stop P bad hr hs pay hk)
    exact ih (i := i+1) (by omega) (by rw [sum_step]; omega) (next_paid P hi pay) step
theorem profileBound (P : oddProfile p H L l m E A b c t low)
    (hl : 5 ≤ l) (_hm : 2 ≤ m) (ok : thin l p (l+m) = true) :
    E+A ≤ p (l+m) - inner l (l+m) := by
  unfold thin at ok
  rw [Nat.add_sub_cancel_left] at ok
  have hb := P.sentinel
  have ceil := P.ceiling
  have cap := P.cap
  have tail := P.tail
  have hc : 1 ≤ c := by omega
  have rows := through_at ok (show 1 ≤ b by omega) ceil
  simp only [if_pos hb, ← cap, ← tail] at rows
  have good := upto_at rows P.size
  apply Nat.le_of_not_gt
  intro bad
  have pay := start_paid P hc
  unfold row at good
  by_cases small : c = 1
  · have hy := P.ones 1 (by omega) (by omega)
    rw [if_pos small, ← hy] at good
    exact scan_sound P bad (by omega) (by rfl) pay good
  · rw [if_neg small] at good
    have hi : 1 < c := by omega
    have step := upto_at good (P.mono 0)
    have pay' := next_paid P hi pay
    exact scan_sound P bad (by omega)
      (by rw [sum_step H 0, show prefixSum H 0 = 0 by rfl, Nat.zero_add]; omega) pay' step
end Erdos556.OddEarly.Fifth
end

-- NineDense
section
namespace Erdos556.Nine.Gap
open Finset Six Levels
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {a : V → Nat} {ℓ k : Nat}
def lost (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (x : V) :=
  4 - d G U x
def reward (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (a : V → Nat) (x : V) : Nat :=
  let r := d G (level U a 0) x
  if r = 0 then 0 else a x - 1 - (4-r)
def winners (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (a : V → Nat) :=
  (level U a 0).filter fun x => 0 < reward G U a x
structure Ordinary (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (a : V → Nat) (ℓ k : Nat) : Prop where
  size : #U + ℓ ≤ 33
  ord : ℓ = 5 ∨ ℓ = 7
  rate : k ≤ 3
  cap : ∀ x ∈ U, a x ≤ ℓ
  pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ ℓ+1
  degree : ∀ x ∈ U, 5 ≤ a x + d G U x
  unique : ∀ x ∈ level U a 1, ∀ y ∈ level U a 0,
    ∀ z ∈ U, G.Adj z x → G.Adj z y → x = y
  close : ∀ x ∈ U, ∀ y ∈ level U a 0, G.Adj x y → a x ≤ k
namespace Ordinary
omit [DecidableEq V] in
theorem sparsity (s : Ordinary G U a ℓ k) (z : V) (hz : z ∈ U) : d G (level U a 1) z ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  exact s.unique x hx y (levelSub (by decide : 0 ≤ 1) hy) z hz ex ey
omit [DecidableEq V] in
theorem winner (s : Ordinary G U a ℓ k) (x : V) (hx : x ∈ (winners G U a)) :
    x ∈ (level U a 1) ∧ a x ≤ k ∧ 3 ≤ d G (level U a 0) x ∧
    5 * reward G U a x ≤ (k-1)*(d G (level U a 0) x+1) := by
  obtain ⟨xp,pay⟩ := mem_filter.mp hx
  have xu := (mem_filter.mp xp).1
  have r : 0 < d G (level U a 0) x := by unfold reward at pay; dsimp only at pay; split at pay <;> omega
  obtain ⟨y,hy⟩ := card_pos.mp r
  obtain ⟨yp,ex⟩ := mem_filter.mp hy
  have cap := s.close _ xu _ yp ex
  have rate := s.rate
  simp only [reward,if_neg r.ne'] at pay ⊢
  refine ⟨mem_filter.mpr ⟨xu,by omega⟩,cap,by omega,?_⟩
  have hk : k=2 ∨ k=3 := by omega
  rcases hk with rfl|rfl <;> simp only [Nat.reduceSub,Nat.one_mul] <;> omega
omit [DecidableEq V] in
theorem leaf (s : Ordinary G U a ℓ k) {x y : V}
    (hx : x ∈ (winners G U a)) (hy : y ∈ (level U a 0)) (xy : G.Adj x y) :
    a y = 1 ∧ d G (level U a 0) y ≤ 1 := by
  obtain ⟨xh,_,r,_⟩ := s.winner _ hx
  obtain ⟨yu,yp⟩ := mem_filter.mp hy
  have xu := (mem_filter.mp xh).1
  have single : a y = 1 := by
    by_contra h
    have yh : y ∈ (level U a 1) := mem_filter.mpr ⟨yu,by omega⟩
    have sub : N G (level U a 0) x ⊆ {y} := by
      intro z hz
      obtain ⟨zp,ez⟩ := mem_filter.mp hz
      exact mem_singleton.mpr (s.unique _ yh _ zp _ xu xy ez).symm
    have b : d G (level U a 0) x ≤ 1 := (card_le_card sub).trans (card_singleton _).le
    omega
  refine ⟨single,?_⟩
  have sub : N G (level U a 0) y ⊆ {x} := by
    intro z hz
    obtain ⟨zp,ez⟩ := mem_filter.mp hz
    exact mem_singleton.mpr (s.unique _ xh _ zp _ yu xy.symm ez).symm
  exact (card_le_card sub).trans (card_singleton _).le
omit [DecidableEq V] in
private theorem flip (A B : Finset V) :
    (∑ x ∈ A, d G B x) = ∑ y ∈ B, d G A y := by
  simpa [d] using sum_cross_weighted G A B (fun _ => 1)
theorem groups (s : Ordinary G U a ℓ k) :
    5*(∑ x ∈ (winners G U a), reward G U a x) ≤ (k-1)*#(level U a 0) := by
  have sub : (winners G U a) ⊆ (level U a 0) := filter_subset ..
  have cost : (∑ x ∈ (winners G U a), d G (level U a 0) x) ≤ #(level U a 0) - #(winners G U a) := by
    rw [flip,←card_sdiff_of_subset sub]
    have eq : ∀ x ∈ (winners G U a), d G (winners G U a) x = 0 := by
      intro x hx
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨yw,e⟩ := mem_filter.mp hy
      have b := (s.leaf hx (sub yw) e).1
      exact (Nat.lt_irrefl 1) (b ▸ (mem_filter.mp (s.winner _ yw).1).2)
    rw [←sum_sdiff sub,sum_eq_zero eq,add_zero]
    have sum : (∑ x ∈ (level U a 0) \ (winners G U a), d G (winners G U a) x) ≤ ∑ _ ∈ (level U a 0) \ (winners G U a), 1 := by
      apply sum_le_sum
      intro x hx
      have xu := (mem_filter.mp (mem_sdiff.mp hx).1).1
      apply le_trans _ (s.sparsity _ xu)
      exact card_le_card (filter_subset_filter _ fun y hy => (s.winner _ hy).1)
    simpa using sum
  rw [mul_sum]
  apply le_trans (sum_le_sum (s:=(winners G U a)) (fun x hx => (s.winner x hx).2.2.2))
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  apply Nat.mul_le_mul_left
  have := card_le_card sub
  omega
theorem save (s : Ordinary G U a ℓ k) :
    (∑ x ∈ (level U a 1), d G (U \ level U a 0) x) + (if ((winners G U a)).Nonempty then 3 else 0) ≤ #(U \ level U a 0) := by
  rw [flip]
  have sub : (U \ level U a 0) ⊆ U := sdiff_subset
  have small (T : Finset V) (h : T ⊆ (U \ level U a 0)) : (∑ x ∈ T, d G (level U a 1) x) ≤ #T := by
    simpa using sum_le_sum (s:=T) (f:=fun x => d G (level U a 1) x) (g:=fun _ => 1)
      (fun x hx => s.sparsity x (sub (h hx)))
  split
  next w =>
    obtain ⟨x,hx⟩ := w
    obtain ⟨xh,_,r,_⟩ := s.winner _ hx
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < #(N G (level U a 0) x) from lt_of_lt_of_le (by decide) r)
    obtain ⟨yp,xy⟩ := mem_filter.mp hy
    have yu := (mem_filter.mp yp).1
    obtain ⟨single,b⟩ := s.leaf hx yp xy
    have dy := s.degree y yu
    rw [split_d G (show (level U a 0) ⊆ U from filter_subset ..)] at dy
    have mn : 3 ≤ #(N G (U \ level U a 0) y) := by change 3 ≤ d G (U \ level U a 0) y; omega
    have nb : N G (U \ level U a 0) y ⊆ (U \ level U a 0) := filter_subset ..
    have zero : ∀ z ∈ N G (U \ level U a 0) y, d G (level U a 1) z = 0 := by
      intro z hz
      obtain ⟨zu,yz⟩ := mem_filter.mp hz
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro v hv
      obtain ⟨vh,zv⟩ := mem_filter.mp hv
      have e := s.unique v vh y yp z (sub zu) zv yz.symm
      have := (mem_filter.mp vh).2
      rw [e] at this
      omega
    have st := small _ (sdiff_subset (t:=N G (U \ level U a 0) y))
    rw [card_sdiff_of_subset nb] at st
    rw [←sum_sdiff nb,sum_eq_zero zero]
    have := card_le_card nb
    omega
  next _ => simpa using small (U \ level U a 0) (Subset.refl _)
omit [DecidableEq V] in
theorem ovr (s : Ordinary G U a ℓ k) :
    (∑ x ∈ (level U a 0), (a x - 5)) ≤
      (if ℓ = 5 then 0 else if ((winners G U a)).Nonempty then 1 else 2) := by
  have h : ∀ x ∈ (level U a 0), a x ≤ ℓ := fun x hx => s.cap _ (mem_filter.mp hx).1
  split
  next five =>
    exact (sum_eq_zero fun x hx => Nat.sub_eq_zero_of_le ((h _ hx).trans five.le)).le
  next not5 =>
    have seven := s.ord.resolve_left not5
    by_cases ex : ∃ x ∈ (level U a 0), 5 < a x
    · obtain ⟨x,xp,big⟩ := ex
      have xu := (mem_filter.mp xp).1
      have other (y) (yp : y ∈ (level U a 0)) (ne : y ≠ x) : a x+a y ≤ ℓ+1 :=
        s.pair _ xu _ (mem_filter.mp yp).1 ne.symm
      rw [sum_eq_single_of_mem x xp (fun y yp ne => Nat.sub_eq_zero_of_le
        (by have := other _ yp ne; omega))]
      split
      next w =>
        obtain ⟨y,hy⟩ := w
        obtain ⟨yh,cap,_,_⟩ := s.winner _ hy
        have ne : y ≠ x := by intro e; rw [e] at cap; have := s.rate; omega
        have := other _ (mem_filter.mp hy).1 ne
        have := (mem_filter.mp yh).2
        omega
      next _ => have := h x xp; omega
    · rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le
        (le_of_not_gt (fun e => ex ⟨x,hx,e⟩)))]
      exact Nat.zero_le _
theorem account :
    (∑ x ∈ U, a x) ≤ #(level U a 0) + (∑ x ∈ U, lost G U x) +
      (∑ x ∈ (level U a 1), d G (U \ level U a 0) x) + (∑ x ∈ (level U a 0), (a x - 5)) +
      ∑ x ∈ (winners G U a), reward G U a x := by
  have sub : (level U a 0) ⊆ U := filter_subset ..
  have aux : (∑ x ∈ U, a x) = ∑ x ∈ (level U a 0), a x := by
    symm
    apply sum_subset sub
    intro x hx no
    exact Nat.eq_zero_of_not_pos (fun t => no (mem_filter.mpr ⟨hx,t⟩))
  have pos : (∑ x ∈ (winners G U a), reward G U a x) = ∑ x ∈ (level U a 0), reward G U a x := by
    apply sum_subset (filter_subset ..)
    intro x hx no
    exact Nat.eq_zero_of_not_pos (fun t => no (mem_filter.mpr ⟨hx,t⟩))
  have eq : (level U a 1) = ((level U a 0)).filter fun x => 1 < a x := by
    ext x
    simp only [level,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,by have := h.2;omega⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [aux,pos,eq,sum_filter]
  have cost := sum_le_sum_of_subset sub (f:=lost G U)
  have item : (∑ x ∈ (level U a 0), a x) ≤ ∑ x ∈ (level U a 0),
      (1 + lost G U x + (if 1 < a x then d G (U \ level U a 0) x else 0) + (a x - 5) + reward G U a x) := by
    refine sum_le_sum fun x _ => ?_
    simp only [lost,reward,split_d G sub]
    split <;> split <;> omega
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at item
  omega
def allowance (ℓ k : Nat) :=
  if ℓ = 5 then if k ≤ 1 then 0 else 2
  else if k ≤ 2 then 2 else 7
theorem bill (s : Ordinary G U a ℓ k) (legal : ℓ = 5 → k ≤ 2) :
    (∑ x ∈ U, a x) ≤ #U + (∑ x ∈ U, lost G U x) + allowance ℓ k := by
  have sub : (level U a 0) ⊆ U := filter_subset ..
  have part : #(U \ level U a 0) + #(level U a 0) = #U := by rw [card_sdiff_of_subset sub];have := card_le_card sub;omega
  have total := account (G:=G) (U:=U) (a:=a)
  have g := s.groups
  have v := s.ovr
  have z := s.save
  have n := s.size
  have r := s.rate
  have ord := s.ord
  by_cases ex : ((winners G U a)).Nonempty
  · rw [if_pos ex] at z v
    have k' : k = 2 ∨ k = 3 := by
      obtain ⟨x,hx⟩ := ex
      obtain ⟨xh,c,_,_⟩ := s.winner x hx
      have := (mem_filter.mp xh).2
      omega
    unfold allowance
    rcases k' with rfl|rfl <;> simp only [Nat.reduceSub,Nat.one_mul] at g <;>
      split <;> split <;> split at v <;> omega
  · rw [if_neg ex] at z v
    rw [not_nonempty_iff_eq_empty.mp ex,sum_empty] at total
    unfold allowance
    split <;> split <;> split at v <;> omega
end Ordinary
structure Catalogue (G : SimpleGraph V) [DecidableRel G.Adj]
    (S C : Finset V) (ℓ k : Nat) : Prop where
  rate : k ≤ 3
  legal : ℓ = 5 → k ≤ 2
  bound : edges G C + Ordinary.allowance ℓ k ≤ (if ℓ = 5 then 10 else 23)
  unique : ∀ x ∈ level (S \ C) (d G C) 1, ∀ y ∈ level (S \ C) (d G C) 0,
    ∀ z ∈ S \ C, G.Adj z x → G.Adj z y → x = y
  close : ∀ x ∈ S \ C, ∀ y ∈ level (S \ C) (d G C) 0, G.Adj x y → d G C x ≤ k
variable {S C : Finset V}
theorem Catalogue.ordinary (s : Rim G S C ℓ) (ord : ℓ = 5 ∨ ℓ = 7)
    (small : #S ≤ 33) (hd : ∀ x ∈ S, 5 ≤ d G S x) (cat : Catalogue G S C ℓ k) :
    Ordinary G (S \ C) (d G C) ℓ k := by
  refine ⟨?_,ord,cat.rate,fun x _ => s.cap x,
    pair_cap G s.size s.card s.sub s.cycle s.no,?_,cat.unique,cat.close⟩
  · rw [card_sdiff_of_subset s.sub,s.card];have := card_le_card s.sub;rw [s.card] at this;omega
  · intro x hx
    rw [←split_d G s.sub]
    exact hd _ (mem_sdiff.mp hx).1
theorem Catalogue.price (s : Rim G S C ℓ) (ord : ℓ = 5 ∨ ℓ = 7)
    (small : #S ≤ 33) (hd : ∀ x ∈ S, 5 ≤ d G S x) (cat : Catalogue G S C ℓ k) :
    edges G C + (∑ x ∈ S \ C, d G C x) ≤
      (if ℓ = 5 then 10 else 23) + #(S \ C) + (∑ x ∈ S \ C, lost G (S \ C) x) := by
  have h := (cat.ordinary s ord small hd).bill cat.legal
  have b := cat.bound
  omega
end Erdos556.Nine.Gap
end

-- NineCatalogue
section
namespace Erdos556.Nine.Gap
open Finset Six Levels
namespace Chords
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} {ℓ : Nat} [NeZero ℓ] {f : Fin ℓ → V}
abbrev Arc (ℓ : Nat) := Fin ℓ × Fin ℓ
abbrev Path (ℓ : Nat) := Nat × List (Fin ℓ)
structure Book (ℓ : Nat) where
  chords : List (Arc ℓ)
  short : Fin ℓ → List (Path ℓ)
  long : Fin ℓ → List (Path ℓ)
def cycleArcs (ℓ : Nat) : List (Arc ℓ) :=
  (List.finRange ℓ).map fun i => (i,next i)
def arcs (b : Book ℓ) : List (Arc ℓ) :=
  let E := cycleArcs ℓ ++ b.chords
  E ++ E.map Prod.swap
def covers (b : Book ℓ) : Bool :=
  decide (arcs b).Nodup && (List.finRange ℓ).all fun i =>
    (List.finRange ℓ).all fun j => i == j || (arcs b).contains (i,j)
def available (b : Book ℓ) (m : Nat) (i j : Fin ℓ) : Bool :=
  next i == j || next j == i ||
    (List.finRange b.chords.length).any fun k =>
      m.testBit k.val && (b.chords.get k == (i,j) || b.chords.get k == (j,i))
def valid (b : Book ℓ) (r : Nat) (j : Fin ℓ) (p : Path ℓ) : Bool :=
  p.2.length == r && p.2.head? == some 0 && p.2.getLast? == some j &&
    decide p.2.Nodup && decide (p.2.IsChain (fun x y => available b p.1 x y = true))
def genuine (b : Book ℓ) : Bool :=
  (List.finRange ℓ).all fun j =>
    (b.short j).all (valid b (ℓ-1) j) && (b.long j).all (valid b ℓ j)
def hit (r : List (Path ℓ)) (m : Nat) : Bool :=
  r.any fun a => (a.1 &&& m) == a.1
def rate (ℓ e : Nat) : Nat :=
  if ℓ = 5 then if 9 ≤ e then 1 else 2 else if 17 ≤ e then 2 else 3
def row (b : Book ℓ) (m e : Nat) : Bool :=
  (List.finRange ℓ).all (fun j => j.val == 0 || hit (b.short j) m) &&
  decide (((List.finRange ℓ).filter (fun j => !(hit (b.long j) m))).length ≤ rate ℓ e)
def search (b : Book ℓ) : Nat → Nat → Nat → Bool
  | 0, m, e => decide (e < (if ℓ = 5 then 8 else 16)) || row b m e
  | n+1, m, e => decide (e+n+1 < (if ℓ = 5 then 8 else 16)) ||
    (search b n (Nat.bit true m) (e+1) && search b n (Nat.bit false m) e)
def checked (b : Book ℓ) : Bool :=
  covers b && genuine b && search b b.chords.length 0 ℓ
def code : List Bool → Nat
  | [] => 0
  | b::r => Nat.bit b (code r)
def count : List Bool → Nat
  | [] => 0
  | b::r => count r + (if b then 1 else 0)
theorem decode {r : List Bool} (i : Fin r.length) :
    (code r).testBit i.val = r.get i := by
  induction r with
  | nil => exact Fin.elim0 i
  | cons b r ih =>
    obtain ⟨_|j,h⟩ := i
    · exact Nat.testBit_bit_zero _ _
    · rw [code,Nat.testBit_bit_succ]
      exact ih ⟨j,Nat.lt_of_succ_lt_succ h⟩
omit [NeZero ℓ] in
theorem sound {b : Book ℓ} {s : List Bool} {r : List Bool}
    (ok : search b s.length (code r) (ℓ+count r) = true)
    (dense : (if ℓ = 5 then 8 else 16) ≤ ℓ+count (s++r)) :
    row b (code (s++r)) (ℓ+count (s++r)) = true := by
  induction s using List.reverseRecOn generalizing r with
  | nil =>
    simp only [List.nil_append] at dense ⊢
    simpa [search,not_lt.mpr dense] using ok
  | append_singleton s x ih =>
    have le (v w : List Bool) : count (v++w) ≤ count w + v.length := by
      induction v with
      | nil => simp
      | cons b v iv =>
        simp only [List.cons_append,List.length_cons,count]
        split <;> omega
    have bd := le (s++[x]) r
    simp only [List.length_append,List.length_singleton] at bd ok
    have n : ¬ ℓ + count r + s.length + 1 < (if ℓ = 5 then 8 else 16) := by omega
    rw [search,decide_eq_false n,Bool.false_or,Bool.and_eq_true] at ok
    rw [List.append_assoc,List.singleton_append] at dense ⊢
    apply ih _ dense
    cases x
    · simpa [code,count] using ok.2
    · simpa [code,count,Nat.add_assoc] using ok.1
def selected (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin ℓ → V) (e : Arc ℓ) :=
  decide (G.Adj (f e.1) (f e.2))
def bits (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin ℓ → V) (b : Book ℓ) :=
  b.chords.map (selected G f)
omit [DecidableEq V] [NeZero ℓ] in
private theorem bitSum (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin ℓ → V)
    (a : List (Arc ℓ)) :
    (a.map (fun e => if G.Adj (f e.1) (f e.2) then 1 else 0)).sum =
    count (a.map (selected G f)) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.map_cons,List.sum_cons,ih,count,selected,decide_eq_true_eq]
    exact Nat.add_comm _ _
omit [NeZero ℓ] in
theorem edgeCount {b : Book ℓ} (ok : covers b = true)
    (fi : Function.Injective f) (image : univ.image f = C)
    (fe : ∀ i, G.Adj (f i) (f (next i))) :
    edges G C = ℓ+count (bits G f b) := by
  let val := fun e : Arc ℓ => if G.Adj (f e.1) (f e.2) then 1 else 0
  obtain ⟨nd,cover⟩ := Bool.and_eq_true _ _ |>.mp ok
  have ant : (univ : Finset (Fin ℓ)) ×ˢ (univ : Finset (Fin ℓ)) = (univ : Finset (Arc ℓ)) := by ext;simp
  have e : 2*edges G C = ∑ a : Arc ℓ, val a := by
    rw [←hand,←image,sum_image fi.injOn,←ant,sum_product]
    apply sum_congr rfl
    intro x _
    unfold d N
    rw [card_filter,sum_image fi.injOn]
  have cov : (∑ a : Arc ℓ, val a) = ((arcs b).map val).sum := by
    rw [←List.sum_toFinset _ (of_decide_eq_true nd)]
    symm
    apply sum_subset (subset_univ _)
    rintro ⟨i,j⟩ _ no
    have r := List.all_eq_true.mp (List.all_eq_true.mp cover i (List.mem_finRange _))
      j (List.mem_finRange _)
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at r
    rcases r with rfl|m
    · simp
    · exact False.elim (no (List.mem_toFinset.mpr m))
  have sym : val ∘ Prod.swap = val := by
    funext x
    simp [val,SimpleGraph.adj_comm]
  have ring : ((cycleArcs ℓ).map val).sum = ℓ := by
    simp [cycleArcs,List.map_map,Function.comp_def,val,fe]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [e,cov]
  simp only [arcs,List.map_append,List.sum_append,List.map_map,sym,ring]
  unfold bits
  rw [←bitSum]
  change ℓ + ((b.chords).map val).sum + (ℓ + ((b.chords).map val).sum) = _
  exact (two_mul _).symm
omit [DecidableEq V] [NeZero ℓ] in
theorem usable {b : Book ℓ} {m : Nat} (fe : ∀ i, G.Adj (f i) (f (next i)))
    (sub : m &&& code (bits G f b) = m) (i j : Fin ℓ) (ok : available b m i j) :
    G.Adj (f i) (f j) := by
  simp only [available,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,
    Bool.and_eq_true] at ok
  rcases ok with (h|h)|⟨k,_,bit,e⟩
  · rw [←h];exact fe i
  · rw [←h];exact (fe j).symm
  have v := congrArg (fun t : Nat => t.testBit k.val) sub
  simp only [Nat.testBit_and,bit,Bool.true_and] at v
  have w := decode (r:=bits G f b) ⟨k.val,by simp [bits]⟩
  simp only [bits,List.get_eq_getElem,List.getElem_map,selected] at w
  have edge : G.Adj (f (b.chords.get k).1) (f (b.chords.get k).2) := of_decide_eq_true
    (w.symm.trans v)
  rcases e with e|e
  · rw [e] at edge;exact edge
  · rw [e] at edge;exact edge.symm
structure Labeled (G : SimpleGraph V) (C : Finset V) (f : Fin ℓ → V) : Prop where
  inj : Function.Injective f
  image : univ.image f = C
  edge : ∀ i, G.Adj (f i) (f (next i))
omit [DecidableRel G.Adj] [NeZero ℓ] in
theorem Labeled.mem (s : Labeled G C f) (i : Fin ℓ) : f i ∈ C := by
  rw [←s.image]
  exact mem_image_of_mem _ (mem_univ _)
theorem Labeled.path (s : Labeled G C f) {b : Book ℓ} {r : List (Path ℓ)}
    {n : Nat} {j : Fin ℓ}
    (good : r.all (valid b n j)) (use : hit r (code (bits G f b))) :
    ∃ L : List V, L.Nodup ∧ L.length = n ∧ L.head? = some (f 0) ∧
      L.getLast? = some (f j) ∧ L.IsChain G.Adj ∧ ∀ x ∈ L, x ∈ C := by
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp use
  have v := List.all_eq_true.mp good _ hp
  simp only [valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨len,first⟩,last⟩,nd⟩,ch⟩ := v
  refine ⟨p.2.map f,nd.map s.inj,by simpa using len,by simp [first],by simp [last],
    List.isChain_map _ |>.mpr (ch.imp (usable s.edge (eq_of_beq e))),?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact s.mem _
theorem Labeled.row (s : Labeled G C f) {b : Book ℓ} (ok : checked b)
    (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C) :
    row b (code (bits G f b)) (edges G C) := by
  obtain ⟨⟨v,_⟩,e⟩ := (show (covers b = true ∧ genuine b = true) ∧
    search b b.chords.length 0 ℓ = true from by simpa only [checked,Bool.and_eq_true] using ok)
  rw [edgeCount v s.inj s.image s.edge] at dense ⊢
  have h := sound (s:=bits G f b) (r:=[]) (b:=b)
    (by simpa [bits,code,count] using e) (by simpa using dense)
  simpa using h
omit [DecidableRel G.Adj] in
theorem label (s : Rim G S C ℓ) {v : V} (vc : v ∈ C) :
    ∃ f : Fin ℓ → V, Labeled G C f ∧ f 0 = v := by
  obtain ⟨g,gi,gm,ge⟩ := s.cycle
  have onto : univ.image g = C := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact gm _
    · simp [s.card,card_image_of_injective _ gi]
  obtain ⟨i,_,rfl⟩ := mem_image.mp (onto.symm ▸ vc : v ∈ univ.image g)
  let f := fun j => g (i+j)
  have fi : Function.Injective f := fun _ _ e => add_left_cancel (gi e)
  refine ⟨f,⟨fi,?_,?_⟩,by simp [f]⟩
  · apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact gm _
    · simp [s.card,card_image_of_injective _ fi]
  · intro j
    have e := ge (i+j)
    rw [next_eq_add_one s.size,add_assoc] at e
    rw [next_eq_add_one s.size]
    exact e
theorem Labeled.reject (s : Rim G S C ℓ) (lab : Labeled G C f)
    {b : Book ℓ} {r : List (Path ℓ)} {n : Nat} {j : Fin ℓ}
    (good : r.all (valid b n j)) {x y : V} {P : List V}
    (len : P.length+n = ℓ+2) (nd : P.Nodup)
    (ch : P.IsChain G.Adj) (sub : ∀ z ∈ P, z ∈ S \ C)
    (first : P.head? = some x) (last : P.getLast? = some y)
    (xi : G.Adj x (f j)) (y0 : G.Adj y (f 0)) :
    ¬hit r (code (bits G f b)) := by
  intro use
  obtain ⟨L,dl,ll,hl,tl,cl,ml⟩ := lab.path good use
  have p : P ≠ [] := by intro e;simp [e] at first
  have l : L ≠ [] := by intro e;simp [e] at hl
  have nd' : (P++L).Nodup := List.nodup_append.mpr ⟨nd,dl,by
    intro z hz w hw e
    subst w
    exact (mem_sdiff.mp (sub _ hz)).2 (ml _ hw)⟩
  have ch' : (P++L).IsChain G.Adj := List.isChain_append.mpr
    ⟨ch,cl,by simp [last,hl,y0]⟩
  apply s.no
  rw [←len,←ll,←List.length_append]
  refine OddBip.close G nd' ch' ?_ (by rwa [List.head?_append_of_ne_nil _ p])
    (by rwa [List.getLast?_append_of_ne_nil _ l]) xi
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · exact (mem_sdiff.mp (sub _ h)).1
  · exact s.sub (ml _ h)
theorem unique {b : Book ℓ} (ok : checked b)
    (s : Rim G S C ℓ) (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C)
    (x : V) (hx : x ∈ level (S \ C) (d G C) 1)
    (y : V) (hy : y ∈ level (S \ C) (d G C) 0)
    (z : V) (hz : z ∈ S \ C) (zx : G.Adj z x) (zy : G.Adj z y) : x = y := by
  by_contra ne
  obtain ⟨xu,xm⟩ := mem_filter.mp hx
  obtain ⟨yu,ym⟩ := mem_filter.mp hy
  obtain ⟨u,hu⟩ := card_pos.mp ym
  obtain ⟨uc,yu'⟩ := mem_filter.mp hu
  obtain ⟨f,lab,e⟩ := label s uc
  obtain ⟨v,hv,vn⟩ := exists_mem_ne xm u
  obtain ⟨vc,xv⟩ := mem_filter.mp hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp (lab.image.symm ▸ vc : v ∈ univ.image f)
  have nj : ¬j.val = 0 := fun t => vn ((congrArg f (Fin.ext t)).trans e)
  have valid := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).1).2
  have sh := (Bool.and_eq_true _ _ |>.mp
    (List.all_eq_true.mp valid j (List.mem_finRange _))).1
  have r := (Bool.and_eq_true _ _ |>.mp (lab.row ok dense)).1
  have act := List.all_eq_true.mp r j (List.mem_finRange _)
  simp only [Bool.or_eq_true,beq_iff_eq,nj,false_or] at act
  refine lab.reject s (j:=j) sh (P:=[x,z,y]) (by have := s.size;simp;omega)
    (by simp [zx.ne.symm,ne,zy.ne]) (by simp [zx.symm,zy]) ?_ rfl rfl xv
    (by rwa [e]) act
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl <;> assumption
theorem close {b : Book ℓ} (ok : checked b)
    (s : Rim G S C ℓ) (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C)
    (x : V) (xu : x ∈ S \ C)
    (y : V) (hy : y ∈ level (S \ C) (d G C) 0)
    (xy : G.Adj x y) : d G C x ≤ rate ℓ (edges G C) := by
  obtain ⟨yu,ym⟩ := mem_filter.mp hy
  obtain ⟨u,hu⟩ := card_pos.mp ym
  obtain ⟨uc,yu'⟩ := mem_filter.mp hu
  obtain ⟨f,lab,e⟩ := label s uc
  have valid := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).1).2
  have r := (Bool.and_eq_true _ _ |>.mp (lab.row ok dense)).2
  let L := (List.finRange ℓ).filter (fun j => !(hit (b.long j) (code (bits G f b))))
  have cap : L.length ≤ rate ℓ (edges G C) := of_decide_eq_true r
  have sub : N G C x ⊆ L.toFinset.image f := by
    intro v hv
    obtain ⟨vc,xv⟩ := mem_filter.mp hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp (lab.image.symm ▸ vc : v ∈ univ.image f)
    refine mem_image.mpr ⟨j,List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩),rfl⟩
    have lg := (Bool.and_eq_true _ _ |>.mp
      (List.all_eq_true.mp valid j (List.mem_finRange _))).2
    have no := lab.reject s (j:=j) lg (P:=[x,y]) (by simp;omega)
      (by simp [xy.ne]) (by simp [xy]) (by
        intro w hw
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl <;> assumption) rfl rfl xv (by rwa [e])
    simpa using no
  exact (card_le_card sub).trans (card_image_le.trans (L.toFinset_card_le.trans cap))
theorem build {b : Book ℓ} (ok : checked b)
    (s : Rim G S C ℓ) (ord : ℓ = 5 ∨ ℓ = 7)
    (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C) :
    ∃ k, Catalogue G S C ℓ k := by
  have max := bound_edges G C
  rw [s.card] at max
  refine ⟨rate ℓ (edges G C),?_,?_,?_,unique ok s dense,close ok s dense⟩
  · unfold rate
    split <;> split <;> omega
  · intro eq
    rw [rate,if_pos eq]
    split <;> omega
  · rcases ord with rfl|rfl
    · change edges G C ≤ 10 at max
      simp only [rate,Ordinary.allowance,if_true]
      split <;> split <;> omega
    · change edges G C ≤ 21 at max
      simp only [rate,Ordinary.allowance,if_neg (by decide : ¬ (7:Nat)=5)]
      split <;> split <;> omega
end Chords
end Erdos556.Nine.Gap
end

-- NineChordRows
section
namespace Erdos556.Nine.Gap.Chords
def book5 : Book 5 where
  chords := [(0,2),(0,3),(1,3),(1,4),(2,4)]
  short i := match i.val with
    | 1 => [(2,[0,3,2,1]),
        (16,[0,4,2,1]),
        (5,[0,2,3,1])]
    | 2 => [(0,[0,4,3,2])]
    | 3 => [(0,[0,1,2,3])]
    | 4 => [(16,[0,1,2,4]),
        (4,[0,1,3,4]),
        (9,[0,2,1,4])]
    | _ => []
  long i := match i.val with
    | 1 => [(0,[0,4,3,2,1])]
    | 2 => [(8,[0,1,4,3,2]),
        (4,[0,4,3,1,2])]
    | 3 => [(16,[0,1,2,4,3]),
        (8,[0,4,1,2,3])]
    | 4 => [(0,[0,1,2,3,4])]
    | _ => []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem checked5 : checked book5 = true := by decide +kernel
def book7 : Book 7 where
  chords := [(0,2),(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(1,6),(2,4),(2,5),(2,6),(3,5),(3,6),(4,6)]
  short i := match i.val with
    | 1 => [(8,[0,5,4,3,2,1]),
        (8192,[0,6,4,3,2,1]),
        (2048,[0,6,5,3,2,1]),
        (256,[0,6,5,4,2,1]),
        (16,[0,6,5,4,3,1]),
        (65,[0,2,3,4,5,1])]
    | 2 => [(0,[0,6,5,4,3,2])]
    | 3 => [(512,[0,1,2,5,4,3]),
        (128,[0,1,6,5,4,3]),
        (64,[0,6,5,1,2,3]),
        (256,[0,6,5,4,2,3]),
        (9216,[0,1,2,6,4,3]),
        (4128,[0,1,4,5,6,3])]
    | 4 => [(2048,[0,1,2,3,5,4]),
        (1024,[0,1,2,6,5,4]),
        (128,[0,6,1,2,3,4]),
        (512,[0,6,5,2,3,4]),
        (12288,[0,1,2,3,6,4]),
        (81,[0,2,3,1,5,4])]
    | 5 => [(0,[0,1,2,3,4,5])]
    | 6 => [(8192,[0,1,2,3,4,6]),
        (2048,[0,1,2,3,5,6]),
        (256,[0,1,2,4,5,6]),
        (16,[0,1,3,4,5,6]),
        (1,[0,2,3,4,5,6]),
        (1056,[0,1,4,3,2,6])]
    | _ => []
  long i := match i.val with
    | 1 => [(0,[0,6,5,4,3,2,1])]
    | 2 => [(128,[0,1,6,5,4,3,2]),
        (16,[0,6,5,4,3,1,2]),
        (4128,[0,1,4,5,6,3,2]),
        (8256,[0,1,5,6,4,3,2]),
        (2080,[0,6,5,3,4,1,2]),
        (4160,[0,6,3,4,5,1,2]),
        (1122,[0,3,4,1,5,6,2])]
    | 3 => [(1024,[0,1,2,6,5,4,3]),
        (32,[0,6,5,4,1,2,3]),
        (4352,[0,1,2,4,5,6,3]),
        (8704,[0,1,2,5,6,4,3]),
        (129,[0,2,1,6,5,4,3]),
        (132,[0,4,5,6,1,2,3]),
        (8257,[0,2,1,5,6,4,3]),
        (320,[0,6,5,1,2,4,3])]
    | 4 => [(4096,[0,1,2,3,6,5,4]),
        (64,[0,6,5,1,2,3,4]),
        (10240,[0,1,2,3,5,6,4]),
        (1040,[0,1,3,2,6,5,4]),
        (640,[0,1,6,5,2,3,4]),
        (130,[0,3,2,1,6,5,4]),
        (528,[0,6,5,2,1,3,4]),
        (3072,[0,1,2,6,5,3,4])]
    | 5 => [(8192,[0,1,2,3,4,6,5]),
        (128,[0,6,1,2,3,4,5]),
        (4352,[0,1,2,4,3,6,5]),
        (1056,[0,1,4,3,2,6,5]),
        (1040,[0,6,2,1,3,4,5]),
        (4128,[0,6,3,2,1,4,5]),
        (5120,[0,1,2,6,3,4,5])]
    | 6 => [(0,[0,1,2,3,4,5,6])]
    | _ => []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem checked7 : checked book7 = true := by decide +kernel
end Erdos556.Nine.Gap.Chords
namespace Erdos556.Nine.Gap
open Levels
set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem catalogue {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {S C : Finset V} {ℓ : Nat} (s : Rim G S C ℓ)
    (ord : ℓ = 5 ∨ ℓ = 7) (dense : (if ℓ = 5 then 8 else 16) ≤ edges G C) :
    ∃ k, Catalogue G S C ℓ k := by
  rcases ord with rfl|rfl
  · exact Chords.build Chords.checked5 s (Or.inl rfl) dense
  · exact Chords.build Chords.checked7 s (Or.inr rfl) dense
end Erdos556.Nine.Gap
end

-- NinePrune
section
namespace Erdos556.Nine.Gap
open Finset Six Levels
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C U : Finset V} {ℓ k : Nat} {a : V → Nat} {p : Nat → Nat}
def tall (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :=
  U.filter fun x => 4 ≤ d G U x
theorem prune (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    edges G U + (∑ x ∈ U, lost G U x) ≤
      edges G (tall G U) + 4*(#U - #(tall G U)) := by
  let D := U \ tall G U
  have sub : tall G U ⊆ U := filter_subset ..
  have ds : D ⊆ U := sdiff_subset
  have eq : U \ D = tall G U := Finset.sdiff_sdiff_eq_self sub
  have cnt : #D = #U - #(tall G U) := card_sdiff_of_subset sub
  have nil : ∀ x ∈ tall G U, lost G U x = 0 :=
    fun _ hx => Nat.sub_eq_zero_of_le (mem_filter.mp hx).2
  have pay : (∑ x ∈ D, (d G U x + lost G U x)) = 4*#D := by
    rw [sum_congr rfl (g:=fun _ => 4) (by
      intro x hx
      obtain ⟨xu,xt⟩ := mem_sdiff.mp hx
      have lt : ¬4 ≤ d G U x := fun e => xt (mem_filter.mpr ⟨xu,e⟩)
      unfold lost
      omega)]
    simp [Nat.mul_comm]
  have part := split_edges G ds
  rw [eq] at part
  rw [sum_add_distrib] at pay
  have e : (∑ x ∈ D, d G U x) = 2*edges G D + ∑ x ∈ D, d G (tall G U) x := by
    simp only [split_d G ds,eq,sum_add_distrib,hand]
  rw [←sum_sdiff sub,sum_eq_zero nil,←cnt]
  change edges G U + ((∑ x ∈ D, lost G U x) + 0) ≤ _
  omega
theorem Ordinary.retains (s : Ordinary G U a ℓ k) (hu : 2 ≤ #U) :
    4 ≤ #(tall G U) := by
  let T := tall G U
  have sub : T ⊆ U := filter_subset ..
  have deg (z : V) (hz : z ∈ U) : d G U z ≤ d G T z + 1 := by
    rw [split_d G sub]
    apply Nat.add_le_add_left
    refine le_trans ?_ (s.sparsity z hz)
    apply card_le_card
    apply filter_subset_filter
    intro x hx
    obtain ⟨xu,xt⟩ := mem_sdiff.mp hx
    have := s.degree _ xu
    have lt : ¬4 ≤ d G U x := fun e => xt (mem_filter.mpr ⟨xu,e⟩)
    exact mem_filter.mpr ⟨xu,by omega⟩
  by_cases ne : T.Nonempty
  · obtain ⟨z,hz⟩ := ne
    have b := deg z (sub hz)
    have lo : 4 ≤ d G U z := (mem_filter.mp hz).2
    have sh : d G T z ≤ #(T.erase z) := by
      rw [←OddPaths.own_drop G z]
      exact card_le_card (filter_subset ..)
    rw [card_erase_of_mem hz] at sh
    change 4 ≤ #T
    omega
  rw [not_nonempty_iff_eq_empty.mp ne] at deg
  simp only [d,N,filter_empty,card_empty,Nat.zero_add] at deg
  have few : ∀ z ∈ U, d G U z ≤ 1 := deg
  have heavy (z) (hz : z ∈ U) : 4 ≤ a z := by
    have := few z hz;have := s.degree z hz;omega
  have huge (z) (hz : z ∈ U) : 5 ≤ a z := by
    have zz := heavy z hz
    by_cases e : 0 < d G U z
    · obtain ⟨y,hy⟩ := card_pos.mp e
      obtain ⟨yu,zy⟩ := mem_filter.mp hy
      have := heavy y yu
      have := s.close z hz y (mem_filter.mpr ⟨yu,by omega⟩) zy
      have := s.rate
      omega
    have := s.degree z hz
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hu
  have := huge _ hx;have := huge _ hy
  have := s.pair _ hx _ hy ne
  have := s.ord
  omega
private theorem direction (i j : Fin 7) :
    ∃ t : Fin 6, i + Fin.ofNat 7 t.val = j ∨ j + Fin.ofNat 7 t.val = i := by
  revert i j
  decide +kernel
private theorem detourEight {f : Fin 7 → V} (s : Rim G S C 7)
    (fi : Function.Injective f) (fm : ∀ i, f i ∈ C)
    (fe : ∀ i, G.Adj (f i) (f (next i)))
    (size : #(S \ C) = 8)
    (δ : ∀ u ∈ S \ C, #(S \ C) + 2 ≤ 2*d G (S \ C) u)
    {x y : V} (hx : x ∈ S \ C) (hy : y ∈ S \ C) (ne : x ≠ y)
    (i : Fin 7) (r : Nat) (hr : r ≤ 5) (left : G.Adj x (f i))
    (right : G.Adj y (f (i + Fin.ofNat 7 r))) : False := by
  obtain ⟨g,gi,gm,gs,gt,ge⟩ :=
    OddPaths.williamson G δ hy hx ne.symm (q:=8-r) (by omega) (by omega)
  let v := fun j => f (i + Fin.ofNat 7 j)
  let w := fun j : Nat => if j ≤ r then v j else
    if h : j-1-r < 8-r then g ⟨j-1-r,h⟩ else x
  have one (j) (h : j ≤ r) : w j = v j := if_pos h
  have two (j) (h : r < j) (k : j < 9) : w j = g ⟨j-1-r,by omega⟩ := by
    simp only [w,if_neg h.not_ge,dif_pos (show j-1-r < 8-r by omega)]
  have sep (a : Nat) (b : Fin (8-r)) : v a ≠ g b :=
    fun e => (mem_sdiff.mp (gm b)).2 (e ▸ fm _)
  apply s.no
  apply occurs_nat G (w:=w)
  · intro j hj
    by_cases le : j ≤ r
    · rw [one _ le];exact s.sub (fm _)
    · rw [two _ (by omega) hj];exact (mem_sdiff.mp (gm _)).1
  · intro j k hj hk e
    by_cases a : j ≤ r <;> by_cases b : k ≤ r
    · rw [one _ a,one _ b] at e
      have eq := congrArg Fin.val (add_left_cancel (fi e))
      simpa only [Fin.val_ofNat,Nat.mod_eq_of_lt (show j < 7 by omega),
        Nat.mod_eq_of_lt (show k < 7 by omega)] using eq
    · rw [one _ a,two _ (by omega) hk] at e
      exact False.elim (sep _ _ e)
    · rw [two _ (by omega) hj,one _ b] at e
      exact False.elim (sep _ _ e.symm)
    · rw [two _ (by omega) hj,two _ (by omega) hk] at e
      have t : j-1-r = k-1-r := congrArg Fin.val (gi e)
      omega
  · intro j hj
    rcases lt_trichotomy j r with h|h|h
    · rw [one _ h.le,one _ h]
      have e := fe (i + Fin.ofNat 7 j)
      rw [next_eq_add_one (by decide),add_assoc,←EvenCore.ofSucc (by decide)] at e
      exact e
    · subst j
      rw [one _ le_rfl,two _ (by omega) hj,show
        (⟨r+1-1-r,by omega⟩ : Fin (8-r)) = ⟨0,by omega⟩ by ext;dsimp;omega,gs]
      exact right.symm
    · rw [two _ h (by omega),two _ (by omega) hj]
      exact ge _ _ (by dsimp;omega)
  · rw [one 0 (by omega),two (9-1) (by omega) (by omega),show
      (⟨9-1-1-r,by omega⟩ : Fin (8-r)) = ⟨8-r-1,by omega⟩ by ext;dsimp;omega,gt]
    simpa [v] using left
theorem eight (s : Rim G S C 7) (size : #(S \ C) = 8)
    (many : 26 ≤ edges G (S \ C)) : edges G S ≤ 56 := by
  let U := S \ C
  have δ : ∀ u ∈ U, #U + 2 ≤ 2*d G U u := by
    intro u hu
    have sub : {u} ⊆ U := singleton_subset_iff.mpr hu
    have h := split_edges G sub
    rw [sum_singleton,sdiff_singleton_eq_erase,OddPaths.own_drop] at h
    have lo := bound_edges G (U.erase u)
    rw [card_erase_of_mem hu,size] at lo
    have one := bound_edges G {u}
    rw [card_singleton] at one
    change edges G (U.erase u) ≤ 21 at lo
    change edges G {u} ≤ 0 at one
    change #U = 8 at size
    change 26 ≤ edges G U at many
    omega
  obtain ⟨f,fi,fm,fe⟩ := s.cycle
  have onto : univ.image f = C := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact fm _
    · simp [s.card,card_image_of_injective _ fi]
  have hit (x : V) (hx : x ∈ level U (d G C) 0) : ∃ i, G.Adj x (f i) := by
    obtain ⟨y,hy⟩ := card_pos.mp (mem_filter.mp hx).2
    obtain ⟨yc,xy⟩ := mem_filter.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp (onto.symm ▸ yc : y ∈ univ.image f)
    exact ⟨i,xy⟩
  have single : #(level U (d G C) 0) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨i,xi⟩ := hit x hx
    obtain ⟨j,yj⟩ := hit y hy
    have xu := (mem_filter.mp hx).1
    have yu := (mem_filter.mp hy).1
    obtain ⟨t,h|h⟩ := direction i j
    · rw [←h] at yj
      exact detourEight s fi fm fe size δ xu yu ne i t.val (by omega) xi yj
    · rw [←h] at xi
      exact detourEight s fi fm fe size δ yu xu (Ne.symm ne) j t.val (by omega) yj xi
  have eq : (∑ x ∈ level U (d G C) 0, d G C x) = ∑ x ∈ U, d G C x := by
    apply sum_subset (filter_subset ..)
    intro x hx no
    exact Nat.eq_zero_of_not_pos (fun e => no (mem_filter.mpr ⟨hx,e⟩))
  have b : (∑ x ∈ U, d G C x) ≤ 7 := by
    rw [←eq]
    have v := sum_le_sum (s:=level U (d G C) 0) (f:=d G C) (g:=fun _ => 7)
      (fun x _ => s.cap x)
    rw [sum_const,smul_eq_mul] at v
    omega
  have c := bound_edges G C
  have u := bound_edges G U
  rw [s.card] at c
  rw [size] at u
  change edges G C ≤ 21 at c
  change edges G U ≤ 28 at u
  have sub : U ⊆ S := sdiff_subset
  rw [split_edges G sub,show S \ U = C from Finset.sdiff_sdiff_eq_self s.sub]
  omega
theorem Catalogue.reduce (s : Rim G S C ℓ) (ord : ℓ = 5 ∨ ℓ = 7)
    (low : 9 ≤ #S) (small : #S ≤ 33) (hd : ∀ x ∈ S, 5 ≤ d G S x)
    (cat : Catalogue G S C ℓ k) (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    (test : denseTest p ℓ (if ℓ = 5 then 10 else 23) #S = true)
    (at15 : ℓ = 7 → p 15 = 56) : edges G S ≤ p #S := by
  let U := S \ C
  let T := tall G U
  have sub : U ⊆ S := sdiff_subset
  have sz : #U = #S-ℓ := by unfold U;rw [card_sdiff_of_subset s.sub,s.card]
  have ts : T ⊆ U := filter_subset ..
  have cnt : #T ≤ #U := card_le_card ts
  have minT : 4 ≤ #T := (cat.ordinary s ord small hd).retains (by change 2 ≤ #U;omega)
  have e : edges G S = edges G C + edges G U + ∑ x ∈ U, d G C x := by
    rw [split_edges G sub,show S \ U = C from Finset.sdiff_sdiff_eq_self s.sub]
  have cost := cat.price s ord small hd
  change edges G C + (∑ x ∈ U, d G C x) ≤
    (if ℓ = 5 then 10 else 23) + #U + (∑ x ∈ U, lost G U x) at cost
  unfold denseTest at test
  simp only [←sz] at test
  have site := extract test cnt
  simp only [Bool.or_eq_true,decide_eq_true_eq] at site
  rcases site with (bad|⟨rfl,eightU,eightT⟩)|bill
  · omega
  · have n : #S = 15 := by omega
    rw [n,at15 rfl]
    by_cases big : 26 ≤ edges G U
    · exact eight s eightU big
    have eq : T = U := eq_of_subset_of_card_le ts (by omega)
    have zero : (∑ x ∈ U, lost G U x) = 0 := by
      apply sum_eq_zero
      intro x hx
      have xt : x ∈ T := eq.symm ▸ hx
      exact Nat.sub_eq_zero_of_le (mem_filter.mp xt).2
    rw [if_neg (by decide : ¬(7:Nat)=5)] at cost
    omega
  · have h := ih T ts
    have del : edges G U + (∑ x ∈ U, lost G U x) ≤ edges G T + 4*(#U-#T) := prune G U
    omega
end Erdos556.Nine.Gap
end

-- OddEarlyGain
section
namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels Nine.Gap
def p5 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,50,55,60,65,70,75,80,85,90,100,105,110,115,120,130,136,142,148,155,165,173,180,187,199,209,218,226,234,247,257,267] : List Nat)[n]?.getD 0
def p7 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,50,55,60,65,70,75,80,85,90,100,105,110,115,122,130,136,145,152,159,166,174,183,190,200,209,218,226,235,247,257,267] : List Nat)[n]?.getD 0
def p9 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,50,55,60,65,70,75,80,85,91,100,106,112,119,126,133,140,147,155,163,171,179,187,196,204,213,222,231,241,250,259,269] : List Nat)[n]?.getD 0
def profile (l : Nat) := if l=5 then p5 else if l=7 then p7 else p9
def prior (l : Nat) := if l=5 then OddEarly.base 5 else if l=7 then p5 else p7
variable {p H L : Nat → Nat} {l m E A b c t low : Nat}
variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {U S C : Finset V} {a : V → Nat}
theorem oddRealize {l : Nat} (hl : 5 ≤ l)
    (scarce : edges G U ≤ #U + p (#U - #(level U a (l/2))))
    (cap : ∀ x ∈ U, a x ≤ l)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ l+1)
    (budget : Budget G U a l) (ih : ∀ T ⊆ U, edges G T ≤ p #T) :
    ∃ b c t low, oddProfile p (fun i => #(level U a i)) (charge G U a)
      l #U (edges G U) (∑ x ∈ U, a x) b c t low := by
  obtain ⟨b,hs,hb,hbig,hrest⟩ : ∃ b : Nat, (b = 1 ∨ (l+1)/2 < b) ∧ b ≤ l ∧
      (b ≠ 1 → ∃ x ∈ U, a x = b ∧ ∀ y ∈ U, y ≠ x → a y ≤ min ((l+1)/2) (l+1-b)) ∧
      (b = 1 → ∀ x ∈ U, a x ≤ (l+1)/2) := by
    by_cases ex : ∃ x ∈ U, (l+1)/2 < a x
    · obtain ⟨x,hx,h⟩ := ex
      refine ⟨a x,Or.inr h,cap _ hx,fun _ => ⟨x,hx,rfl,?_⟩,by omega⟩
      intro y hy ne
      have := pair y hy x hx ne
      apply le_min <;> omega
    · exact ⟨1,Or.inl rfl,by omega,by simp,fun _ x hx =>
        le_of_not_gt fun h => ex ⟨x,hx,h⟩⟩
  let c := min ((l+1)/2) (l+1-b)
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
    scarce,hlow.1,hlow.2,fun i hi _ => high_charge G ih i hi,?_⟩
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
theorem thinBound (r : Rim G S C l) (hl : 5 ≤ l) (room : l+2 ≤ #S)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    (ok : thin l p #S = true) :
    edges G S ≤ edges G C + (p #S - inner l #S) := by
  have size : #S = l + #(S \ C) := by
    rw [card_sdiff_of_subset r.sub,r.card]
    omega
  obtain ⟨b,c,t,o,u⟩ := oddRealize G hl (r.scarce ih) (fun x _ => r.cap x)
    (pair_cap G r.size r.card r.sub r.cycle r.no) r.budget ih
  rw [size] at ok
  have h := profileBound u hl (by omega) ok
  rw [←size] at h
  rw [split_edges G (show S \ C ⊆ S from sdiff_subset),Finset.sdiff_sdiff_eq_self r.sub]
  omega
end Erdos556.OddEarly.Fifth
namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels Nine.Gap
def heavy (l n : Nat) :=
  let m := n-l
  let p := profile l
  if l=5 then decide (33 < n) || denseTest p 5 10 n
  else decide (pairs l+p (m-1)+l+m ≤ p n+1) &&
    allTo (fun u => decide (pairs l+p u+2*m ≤ p n+u)) m
def line (l n : Nat) :=
  let p := profile l
  decide (prior l n ≤ p n) &&
  if n < 11 then decide (pairs n ≤ p n)
  else decide (inner l n ≤ p n ∧ p (n-1)+5 ≤ p n) && heavy l n && thin l p n
section Tables
def casesAt (n : Nat) := line 5 n && line 7 n && line 9 n
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows0 : allTo casesAt 0 = true := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows1 : allTo casesAt 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows0⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows2 : allTo casesAt 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows1⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows3 : allTo casesAt 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows2⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows4 : allTo casesAt 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows3⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows5 : allTo casesAt 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows4⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows6 : allTo casesAt 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows5⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows7 : allTo casesAt 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows6⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows8 : allTo casesAt 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows7⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows9 : allTo casesAt 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows8⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows10 : allTo casesAt 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows9⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows11 : allTo casesAt 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows10⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows12 : allTo casesAt 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows11⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows13 : allTo casesAt 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows12⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows14 : allTo casesAt 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows13⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows15 : allTo casesAt 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows14⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows16 : allTo casesAt 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows15⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows17 : allTo casesAt 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows16⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows18 : allTo casesAt 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows17⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows19 : allTo casesAt 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows18⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows20 : allTo casesAt 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows19⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows21 : allTo casesAt 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows20⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows22 : allTo casesAt 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows21⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows23 : allTo casesAt 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows22⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows24 : allTo casesAt 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows23⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows25 : allTo casesAt 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows24⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows26 : allTo casesAt 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows25⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows27 : allTo casesAt 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows26⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows28 : allTo casesAt 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows27⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows29 : allTo casesAt 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows28⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows30 : allTo casesAt 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows29⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows31 : allTo casesAt 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows30⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows32 : allTo casesAt 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows31⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows33 : allTo casesAt 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows32⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows34 : allTo casesAt 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows33⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows35 : allTo casesAt 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows34⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows36 : allTo casesAt 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows35⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows37 : allTo casesAt 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows36⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows38 : allTo casesAt 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows37⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows39 : allTo casesAt 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows38⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows40 : allTo casesAt 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows39⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem rows41 : allTo casesAt 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows40⟩
end Tables
end Erdos556.OddEarly.Fifth
namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels Nine.Gap
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {l : Nat} {S C : Finset V}
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
private theorem rise (r : Rim G S C l) (ord : l=5 ∨ l=7 ∨ l=9)
    (low : 11 ≤ #S) (small : #S ≤ 41) (hd : ∀ x ∈ S, 6 ≤ d G S x)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ profile l #T)
    (pay : inner l #S ≤ profile l #S)
    (hvy : heavy l #S = true) (ok : thin l (profile l) #S = true) :
    edges G S ≤ profile l #S := by
  by_cases sparse : edges G C ≤ inner l #S
  · have := thinBound G r (by omega) (by omega) ih ok
    omega
  by_cases five : l=5
  · subst l
    have small5 : #S ≤ 33 := by
      have u := bound_edges G C
      rw [r.card] at u
      change edges G C ≤ 10 at u
      unfold inner at sparse
      split_ifs at sparse <;> omega
    have dense : 8 ≤ edges G C := by unfold inner at sparse;split_ifs at sparse <;> omega
    obtain ⟨_,cat⟩ := catalogue G r (Or.inl rfl) dense
    apply Catalogue.reduce r (Or.inl rfl) (by omega) small5
      (fun x hx => (show 5 ≤ 6 by decide).trans (hd x hx)) cat ih
    · simpa [heavy,not_lt_of_ge small5] using hvy
    decide
  have dense : pairs l - (l-4) < edges G C := by
    rcases show l=7 ∨ l=9 by omega with rfl|rfl
    · exact Nat.lt_of_not_ge sparse
    · exact Nat.lt_of_not_ge sparse
  simp only [heavy,if_neg five,Bool.and_eq_true,decide_eq_true_eq] at hvy
  have step := near r (by omega) dense ih
  rw [card_sdiff_of_subset r.sub,r.card] at step
  rcases step with p|⟨u,a,b⟩
  · omega
  have := of_decide_eq_true (extract hvy.2 a)
  omega
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
private theorem data {n : Nat} (ord : l=5 ∨ l=7 ∨ l=9) (small : n ≤ 41) :
    prior l n ≤ profile l n ∧ (n < 11 → pairs n ≤ profile l n) ∧
    (11 ≤ n → inner l n ≤ profile l n ∧ profile l (n-1)+5 ≤ profile l n ∧
      heavy l n = true ∧ thin l (profile l) n = true) := by
  have checked : casesAt n = true := Levels.extract rows41 small
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  have row : line l n = true := by
    rcases ord with rfl|rfl|rfl
    · exact a
    · exact b
    exact c
  obtain ⟨prior,rem⟩ := Bool.and_eq_true_iff.mp row
  refine ⟨of_decide_eq_true prior,?_,?_⟩
  · intro h
    rw [if_pos h] at rem
    exact of_decide_eq_true rem
  intro h
  rw [if_neg (not_lt_of_ge h)] at rem
  obtain ⟨pair,v⟩ := Bool.and_eq_true_iff.mp rem
  obtain ⟨pos,hvy⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨x,y⟩ := of_decide_eq_true pos
  exact ⟨x,y,hvy,v⟩
def allowance (n : Nat) :=
  max (OddEarly.base 5 n) (if 8*5-7 < n then 5*n*(n-1)/(8*5-8) else 0)
def entry (l : Nat) := if l=5 then allowance else prior l
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem paid : allTo (fun n => decide (allowance n ≤ profile 5 n)) 41 = true := by
  decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
private theorem lift (ord : l=5 ∨ l=7 ∨ l=9) (small : #S ≤ 41)
    (miss : ¬ Occurs G S (l+2))
    (previous : ∀ T ⊆ S, ¬ Occurs G T l → edges G T ≤ entry l #T) :
    edges G S ≤ profile l #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨ok,tiny,many⟩ := data ord small
    by_cases present : Occurs G S l
    case neg =>
      have h := previous _ Subset.rfl present
      unfold entry at h
      split at h
      · subst l
        exact h.trans (of_decide_eq_true (extract paid small))
      exact h.trans ok
    by_cases low : 11 ≤ #S
    case neg => exact (bound_edges G S).trans (tiny (by omega))
    obtain ⟨x1,x2,x3,x4⟩ := many low
    have bound (T : Finset V) (lt : T ⊂ S) : edges G T ≤ profile l #T := by
      apply ih T lt ((card_lt_card lt).le.trans small) _ (fun U ut => previous U (ut.trans lt.1))
      rintro ⟨v,inj,m,a⟩
      exact miss ⟨v,inj,fun i => lt.1 (m i),a⟩
    by_cases high : ∀ x ∈ S, 6 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,q⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
      rw [sdiff_singleton_eq_erase,one,sum_singleton] at e
      have s := bound _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at s
      omega
    obtain ⟨v,inj,m,a⟩ := present
    let C := univ.image v
    have s : C ⊆ S := by
      intro z mz
      obtain ⟨i,_,rfl⟩ := mem_image.mp mz;exact m _
    have card : #C=l := by unfold C;rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    have r : Rim G S C l :=
      ⟨by omega,card,s,⟨v,inj,fun i => mem_image_of_mem _ (mem_univ i),a⟩,miss⟩
    apply rise r ord low small high _ x1 x3 x4
    intro T sub
    have lt := card_le_card sub
    rw [card_sdiff_of_subset s,card] at lt
    exact bound T (Nine.Gap.Thin.strictCard (sub.trans sdiff_subset) (by omega))
end Erdos556.OddEarly.Fifth
namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {l : Nat} {S C : Finset V}
omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
private theorem subNo (h : ¬Occurs G S l) (cs : C ⊆ S) : ¬Occurs G C l := by
  rintro ⟨v,inj,m,a⟩
  exact h ⟨v,inj,fun i => cs (m i),a⟩
omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
private theorem gap (a : ¬ Occurs G S 5) (b : ¬ Occurs G S 7)
    (c : ¬ Occurs G S 9) (d : ¬ Occurs G S 11) : Without G 5 S := by
  intro q lo hi odd
  rcases show q=5 ∨ q=7 ∨ q=9 ∨ q=11 by omega with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem base5 (small : #S ≤ 41) (no : ¬ Occurs G S 11)
    (nine : ¬ Occurs G S 9) (seven : ¬ Occurs G S 7) (init : ∀ T ⊆ S, Without G 5 T → edges G T ≤ allowance #T) :
    edges G S ≤ profile 5 #S := by
  refine lift (S:=S) (G:=G) (l:=5) (Or.inl rfl) small seven ?_
  intro T ts five
  have h := gap five (subNo seven ts) (subNo nine ts) (subNo no ts)
  rw [show entry 5 = allowance by rfl]
  exact init T ts h
end Erdos556.OddEarly.Fifth
namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {l : Nat} {S C : Finset V}
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem eq57 : profile 5 = entry 7 := by
  simp [profile,entry,prior]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem base7 (small : #S ≤ 41) (no : ¬ Occurs G S 11)
    (nine : ¬ Occurs G S 9) (init : ∀ T ⊆ S, Without G 5 T → edges G T ≤ allowance #T) :
    edges G S ≤ profile 7 #S := by
  have prev (T) (ts : T ⊆ S) (seven : ¬Occurs G T 7) : edges G T ≤ entry 7 #T := by
    have n11 : ¬Occurs G T 11 := by
      rintro ⟨v,inj,m,a⟩
      exact no ⟨v,inj,fun i => ts (m i),a⟩
    have n9 : ¬Occurs G T 9 := by
      rintro ⟨v,inj,m,a⟩
      exact nine ⟨v,inj,fun i => ts (m i),a⟩
    have t := base5 (S:=T) (G:=G) ((card_le_card ts).trans small) n11 n9 seven (fun _ h => init _ (h.trans ts))
    exact le_trans t (le_of_eq (congrFun eq57 #T))
  exact lift (S:=S) (G:=G) (l:=7) (Or.inr (Or.inl rfl)) small nine prev
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem eq79 : profile 7 = entry 9 := by simp [profile,entry,prior]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem eq9 : profile 9 = p9 := by simp [profile]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem full (small : #S ≤ 41) (no : ¬ Occurs G S 11)
    (init : ∀ T ⊆ S, Without G 5 T → edges G T ≤ allowance #T) : edges G S ≤ p9 #S := by
  have prev (T) (ts : T ⊆ S) (nine : ¬Occurs G T 9) : edges G T ≤ entry 9 #T := by
    have n11 : ¬Occurs G T 11 := by
      rintro ⟨v,inj,m,a⟩
      exact no ⟨v,inj,fun i => ts (m i),a⟩
    have t := base7 (S:=T) (G:=G) ((card_le_card ts).trans small) n11 nine (fun _ h => init _ (h.trans ts))
    exact le_trans t (le_of_eq (congrFun eq79 #T))
  have v := lift (S:=S) (G:=G) (l:=9) (Or.inr (Or.inr rfl)) small no prev
  exact le_trans v (le_of_eq (congrFun eq9 #S))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem cap : allTo (fun n => decide (p9 n ≤ 5*n+64)) 41 = true := by decide +kernel
end Erdos556.OddEarly.Fifth
namespace Erdos556.OddEarly
open Finset SimpleGraph Levels
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem fullOfBase {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (small : #S ≤ 41) (no : ¬Occurs G S 11)
    (init : ∀ T ⊆ S, Without G 5 T →
      edges G T ≤ max (base 5 #T) (if 8*5-7 < #T then 5*#T*(#T-1)/(8*5-8) else 0)) :
    edges G S ≤ 5*#S+64 :=
  (Fifth.full small no init).trans (of_decide_eq_true (extract Fifth.cap small))
set_option maxRecDepth 12000 in
set_option maxHeartbeats 15000000 in
theorem five {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (small : #S ≤ 41) (no : ¬Occurs G S 11)
    (bip : BipCap G 5 0 S) : edges G S ≤ 5*#S+64 := by
  apply fullOfBase G S small no
  intro T ts h
  have ok := (OddEarly.noShort (k:=5) (β:=0) le_rfl (by decide)
    ((card_le_card ts).trans small) h (bip.mono ts)).2
  rw [Nat.add_zero] at ok
  exact ok.trans (le_max_left ..)
end Erdos556.OddEarly
end

-- NineGlue
section
namespace Erdos556.Nine.Gap
open Finset SimpleGraph Six Levels OddBlock
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ℓ : Nat} {S C : Finset V}
private def profile (ℓ : Nat) := if ℓ=5 then five else seven
private def prior (ℓ : Nat) := if ℓ=5 then base else five
private def inner (ℓ : Nat) := if ℓ=5 then 7 else 15
private theorem raiseRim (r : Rim G S C ℓ) (ord : ℓ=5 ∨ ℓ=7)
    (low : 9 ≤ #S) (small : #S ≤ 33) (hd : ∀ x ∈ S, 5 ≤ d G S x)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ profile ℓ #T)
    (cat : (if ℓ=5 then 8 else 16) ≤ edges G C → ∃ k, Catalogue G S C ℓ k) :
    edges G S ≤ profile ℓ #S := by
  have line := extract bridgeTable small
  rw [bridgeTest,if_neg (by omega)] at line
  simp only [Bool.and_eq_true,decide_eq_true_eq] at line
  by_cases dense : (if ℓ=5 then 8 else 16) ≤ edges G C
  · obtain ⟨_,book⟩ := cat dense
    apply Catalogue.reduce r ord low small hd book ih
    · rcases ord with rfl|rfl
      · exact line.2.1.2
      exact line.2.2
    rintro rfl;decide
  have cap : edges G C ≤ inner ℓ := by
    unfold inner;split_ifs at dense ⊢ <;> omega
  have room : inner ℓ ≤ profile ℓ #S := by
    rcases ord with rfl|rfl
    · exact line.2.1.1.2.2.1
    exact line.2.1.1.2.2.2
  have a := thin #S low small
  have test : ∀ H L E A, Layers (profile ℓ) H L ℓ #(S \ C) E A →
      E + A ≤ profile ℓ #S - inner ℓ := by
    rw [card_sdiff_of_subset r.sub,r.card]
    rcases ord with rfl|rfl
    · exact a.1
    exact a.2
  have bound := r.reduce (by omega) ih test
  omega
private theorem liftBound (G : SimpleGraph V) [DecidableRel G.Adj]
    (cat : ∀ {W C : Finset V} {ℓ : Nat}, Rim G W C ℓ → (ℓ=5 ∨ ℓ=7) →
      (if ℓ=5 then 8 else 16) ≤ edges G C → ∃ k, Catalogue G W C ℓ k)
    (ord : ℓ=5 ∨ ℓ=7) (S : Finset V) (small : #S ≤ 33)
    (miss : ¬Occurs G S (ℓ+2))
    (previous : ∀ T ⊆ S, ¬Occurs G T ℓ → edges G T ≤ prior ℓ #T) :
    edges G S ≤ profile ℓ #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have line := extract bridgeTable small
    rw [bridgeTest,Bool.and_eq_true,decide_eq_true_eq] at line
    by_cases present : Occurs G S ℓ
    case neg =>
      apply (previous S (Subset.refl _) present).trans
      rcases ord with rfl|rfl
      · exact line.1.1
      exact line.1.2
    by_cases low : 9 ≤ #S
    case neg =>
      have a := extract baseTable small
      rw [baseTest,if_pos (by omega),decide_eq_true_eq] at a
      apply ((bound_edges G S).trans a).trans
      rcases ord with rfl|rfl
      · exact line.1.1
      exact line.1.1.trans line.1.2
    have bound (T : Finset V) (lt : T ⊂ S) : edges G T ≤ profile ℓ #T := by
      apply ih T lt ((card_lt_card lt).le.trans small) _ (fun U ut => previous U (ut.trans lt.1))
      rintro ⟨v,inj,m,a⟩
      exact miss ⟨v,inj,fun i => lt.1 (m i),a⟩
    by_cases high : ∀ x ∈ S, 5 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,q⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
      rw [sdiff_singleton_eq_erase,one,sum_singleton] at e
      have s := bound _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at s
      rw [if_neg (by omega)] at line
      simp only [Bool.and_eq_true,decide_eq_true_eq] at line
      have del : profile ℓ (#S-1)+4 ≤ profile ℓ #S := by
        rcases ord with rfl|rfl
        · exact line.2.1.1.1
        exact line.2.1.1.2.1
      omega
    obtain ⟨v,inj,m,a⟩ := present
    let C := univ.image v
    have s : C ⊆ S := by
      intro z mz
      obtain ⟨i,_,rfl⟩ := mem_image.mp mz;exact m _
    have card : #C=ℓ := by unfold C;rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    have r : Rim G S C ℓ :=
      ⟨by omega,card,s,⟨v,inj,fun i => mem_image_of_mem _ (mem_univ i),a⟩,miss⟩
    apply raiseRim r ord low small high _ (cat r ord)
    intro T sub
    have lt := card_le_card sub
    rw [card_sdiff_of_subset s,card] at lt
    exact bound T (Thin.strictCard (sub.trans sdiff_subset) (by omega))
theorem finalCap (G : SimpleGraph V) [DecidableRel G.Adj]
    (cat : ∀ {W C : Finset V} {ℓ : Nat}, Rim G W C ℓ → (ℓ=5 ∨ ℓ=7) →
      (if ℓ=5 then 8 else 16) ≤ edges G C → ∃ k, Catalogue G W C ℓ k)
    (S : Finset V) (small : #S ≤ 33) (nine : ¬Occurs G S 9)
    (bip : ∀ T ⊆ S, ¬OddIn G T → edges G T ≤ 4*#T) : edges G S ≤ seven #S := by
  have sevenUp := liftBound G cat (ℓ:=7) (Or.inr rfl) S small nine
  have fiveUp (T : Finset V) (ts : T ⊆ S) (noSeven : ¬ Occurs G T 7) :
      edges G T ≤ prior 7 #T := by
    have lift := liftBound G cat (ℓ:=5) (Or.inl rfl) T ((card_le_card ts).trans small) noSeven
    have prev (U : Finset V) (ut : U ⊆ T) (noFive : ¬ Occurs G U 5) :
        edges G U ≤ prior 5 #U := by
      have us := ut.trans ts
      have n7 : ¬ Occurs G U 7 := by
        rintro ⟨v,inj,m,a⟩
        exact noSeven ⟨v,inj,fun i => ut (m i),a⟩
      have n9 : ¬ Occurs G U 9 := by
        rintro ⟨v,inj,m,a⟩
        exact nine ⟨v,inj,fun i => us (m i),a⟩
      rw [prior,if_pos rfl]
      exact baseBound G U ((card_le_card us).trans small) noFive n7 n9 (fun A au => bip A (au.trans us))
    have pp := lift prev
    rw [prior,if_neg (by decide : ¬(7:Nat)=5)]
    rw [profile,if_pos rfl] at pp
    exact pp
  have pp := sevenUp fiveUp
  rw [profile,if_neg (by decide : ¬(7:Nat)=5)] at pp
  exact pp
end Erdos556.Nine.Gap
end

open Erdos556 Erdos556.Levels Erdos556.OddBlock Erdos556.OddEarly Finset
theorem OMA.solution : OMA.R_oeis_a389335_R2_H4_R1.H2 := by
  intro k m lo hi eq G inst
  change ¬Occurs G univ (2*k+1) →
    (∀ B, (5 ≤ k ∧ k ≤ 7 → #B ≤ 8*k-7) → ¬OddIn G B → edges G B ≤ k*#B) →
    edges G univ ≤ _
  intro no cap
  have sz : #(univ : Finset (Fin m)) = 8*k+1 := by simp [eq]
  by_cases q : k=4
  · subst k
    have t := Nine.Gap.finalCap G (Nine.Gap.catalogue G) univ sz.le no (fun T _ => cap T (by omega))
    rw [sz,Nine.Gap.top] at t
    simpa [eq] using t
  have short (l : 5 ≤ k) (u : k ≤ 7) : SmallCap G k univ := fun T _ s => cap T (fun _ => s)
  by_cases z : k=5
  · subst k
    have t := fullOfBase G univ sz.le no (by
      intro T ts free
      exact cutBound le_rfl (by decide) ((card_le_card ts).trans sz.le) free
        ((short (by decide) (by decide)).mono ts))
    rw [sz] at t
    simpa [eq] using t
  by_cases u : k ≤ 7
  · have t := final67 G (by omega : 6 ≤ k) u univ sz.le no (short (by omega) u)
    rw [← eq] at sz
    rw [sz] at t
    rcases show k=6 ∨ k=7 by omega with rfl|rfl <;> simpa using t
  have b : BipCap G k 0 univ := fun T _ => cap T (by omega)
  have t := final89 G (by omega : 8 ≤ k) hi univ sz.le no b
  rw [← eq] at sz
  rw [sz] at t
  rcases show k=8 ∨ k=9 by omega with rfl|rfl <;> simpa using t
