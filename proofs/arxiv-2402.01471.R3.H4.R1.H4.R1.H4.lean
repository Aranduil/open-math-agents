import OMAReductions.R_arxiv_2402_01471_R3_H4_R1_H4_R1
import Mathlib

section

-- Reduction arxiv-2402.01471.R3.H4.R1.H4.R1.H4.R1 (stage two, base case; certificate steps)
-- Credit: @auto-network
-- Children: S9_K9RefinedL10000, S9_K9RefinedL00011, S9_K9L1010 (tooling packing).

namespace OMA.R_arxiv_2402_01471_R3_H4_R1_H4_R1_H4_R1
open OMA.S_arxiv_2402_01471

def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (3 * a 1 = 2 * a 2))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card

def H2 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7 ∧ a 1 + a 4 = a 2 + a 3)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card

def H3 : Prop :=
  ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2402_01471_R3_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 a hm h0 hg hl hd
  rcases hd with h | h | h
  · exact h1 a hm h0 hg hl (h)
  · exact h2 a hm h0 hg hl (h)
  · exact h3 a hm h0 hg hl (h)

end OMA.R_arxiv_2402_01471_R3_H4_R1_H4_R1_H4_R1

end

section


namespace FreimanLevFastRup

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Step := Clause × List Nat

def scl (xs : List Int) : Clause :=
  xs.map fun z => (z.natAbs, decide (0 < z))

def Lit.flip (l : Lit) : Lit := (l.1, !l.2)

def Lit.key (l : Lit) : Nat := 2*l.1 + (if l.2 then 1 else 0)

theorem key_inj : Function.Injective Lit.key := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [Lit.key] at h ⊢ <;> omega

def TrueLit (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2

def SatClause (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, TrueLit v l

def Dead (v : Nat → Bool) (b : Nat) : Prop :=
  ∀ l, b.testBit l.key = true → ¬ TrueLit v l

def block (b : Nat) (l : Lit) : Nat := b ||| (1 <<< l.key)

theorem block_sound {v : Nat → Bool} {b : Nat} {l : Lit}
    (hb : Dead v b) (hl : ¬ TrueLit v l) : Dead v (block b l) := by
  intro m hm ht
  rw [block, Nat.testBit_lor, Bool.or_eq_true] at hm
  rcases hm with hm | hm
  · exact hb m hm ht
  · have he : m.key = l.key := by
      rw [Nat.testBit_shiftLeft] at hm
      have hge : decide (l.key ≤ m.key) = true := by grind
      have hh : Nat.testBit 1 (m.key-l.key) = true := by grind
      have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh
      simp only [decide_eq_true_eq] at hge
      omega
    exact hl (key_inj he ▸ ht)

def rupGo (blocked : Nat) : List Clause → Bool
  | [] => false
  | c :: rest =>
    match c.filter (fun l => !blocked.testBit l.key) with
    | [] => true
    | [l] => rupGo (block blocked l.flip) rest
    | _ => false

theorem dead_flip {v : Nat → Bool} {l : Lit} (h : TrueLit v l) : ¬ TrueLit v l.flip := by
  rcases l with ⟨i,b⟩
  cases b <;> simp_all [TrueLit, Lit.flip]

theorem rupGo_sound (v : Nat → Bool) (db : List Clause) (blocked : Nat)
    (hb : Dead v blocked) (hd : ∀ c ∈ db, SatClause v c) (h : rupGo blocked db = true) :
    False := by
  induction db generalizing blocked with
  | nil => simp [rupGo] at h
  | cons c db ih =>
    obtain ⟨l,hl,ht⟩ := hd c (by simp)
    have hmem : l ∈ c.filter (fun x => !blocked.testBit x.key) :=
      List.mem_filter.mpr ⟨hl, by
        have hn : blocked.testBit l.key ≠ true := fun k => hb l k ht
        simp [Bool.eq_false_iff.mpr hn]⟩
    cases he : c.filter (fun x => !blocked.testBit x.key) with
    | nil => rw [he] at hmem; simp at hmem
    | cons x xs =>
      cases xs with
      | nil =>
        have hlx : l = x := by rw [he] at hmem; simpa using hmem
        have ht' : TrueLit v x := hlx ▸ ht
        exact ih (block blocked x.flip) (block_sound hb (dead_flip ht'))
          (fun y hy => hd y (List.mem_cons_of_mem _ hy)) (by simpa only [rupGo, he] using h)
      | cons y ys => simp only [rupGo, he, Bool.false_eq_true] at h

def blockedOf (c : Clause) : Nat := c.foldl block 0

theorem foldl_block_sound (v : Nat → Bool) (c : Clause) (b : Nat) (hb : Dead v b)
    (hc : ∀ l ∈ c, ¬ TrueLit v l) : Dead v (c.foldl block b) := by
  induction c generalizing b with
  | nil => exact hb
  | cons l c ih =>
    exact ih _ (block_sound hb (hc l (by simp))) (fun x hx => hc x (by simp [hx]))

def fallback : Clause := [(0,true),(0,false)]

theorem fallback_sat (v : Nat → Bool) : SatClause v fallback := by
  cases h : v 0 with
  | false => exact ⟨(0,false),by decide,h⟩
  | true => exact ⟨(0,true),by decide,h⟩

inductive Trie where
  | empty
  | node (c : Clause) (left right : Trie)

def Trie.get : Trie → Nat → Clause
  | .empty, _ => fallback
  | .node c left right, i =>
    if i = 0 then c
    else if i % 2 = 1 then left.get (i/2) else right.get ((i-1)/2)

def Trie.put : Nat → Trie → Nat → Clause → Trie
  | 0, db, _, _ => db
  | fuel+1, db, i, c =>
    let (old,l,r) := match db with
      | .empty => (fallback,.empty,.empty)
      | .node old l r => (old,l,r)
    if i = 0 then .node c l r
    else if i % 2 = 1 then .node old (l.put fuel (i/2) c) r
    else .node old l (r.put fuel ((i-1)/2) c)

def Trie.Sound (v : Nat → Bool) : Trie → Prop
  | .empty => True
  | .node c l r => SatClause v c ∧ l.Sound v ∧ r.Sound v

theorem Trie.get_sound (v : Nat → Bool) (db : Trie) (h : db.Sound v) (i : Nat) :
    SatClause v (db.get i) := by
  induction db generalizing i with
  | empty => exact fallback_sat v
  | node c l r ihl ihr =>
    obtain ⟨hc,hl,hr⟩ := h
    simp only [Trie.get]
    split_ifs
    · exact hc
    · exact ihl hl _
    · exact ihr hr _

theorem Trie.put_sound (v : Nat → Bool) (fuel : Nat) (db : Trie)
    (h : db.Sound v) (i : Nat) (c : Clause) (hc : SatClause v c) :
    (db.put fuel i c).Sound v := by
  induction fuel generalizing db i with
  | zero => exact h
  | succ fuel ih =>
    cases db <;> simp only [Trie.put] <;> split_ifs
    · exact ⟨hc,trivial,trivial⟩
    · exact ⟨fallback_sat v,ih Trie.empty trivial _,trivial⟩
    · exact ⟨fallback_sat v,trivial,ih Trie.empty trivial _⟩
    · exact ⟨hc,h.2.1,h.2.2⟩
    · exact ⟨h.1,ih _ h.2.1 _,h.2.2⟩
    · exact ⟨h.1,h.2.1,ih _ h.2.2 _⟩

def initial (db : Trie) (i : Nat) : List Clause → Trie
  | [] => db
  | c::cs => initial (db.put 20 i c) (i+1) cs

theorem initial_sound (v : Nat → Bool) (db : Trie) (i : Nat) (cs : List Clause)
    (hd : db.Sound v) (hc : ∀ c ∈ cs, SatClause v c) :
    (initial db i cs).Sound v := by
  induction cs generalizing db i with
  | nil => exact hd
  | cons c cs ih =>
    exact ih _ _ (Trie.put_sound v _ db hd i c (hc c (by simp)))
      (fun d hd => hc d (by simp [hd]))

def replay (db : Trie) (i : Nat) : List Step → Bool
  | [] => false
  | (c,hints) :: rest =>
    if rupGo (blockedOf c) (hints.map db.get) then
      if c.isEmpty then true else replay (db.put 20 i c) (i+1) rest
    else false

theorem replay_sound (v : Nat → Bool) (db : Trie) (i : Nat) (steps : List Step)
    (hd : db.Sound v) (h : replay db i steps = true) : False := by
  classical
  induction steps generalizing db i with
  | nil => simp [replay] at h
  | cons next rest ih =>
    obtain ⟨c,hints⟩ := next
    simp only [replay] at h
    split at h
    next hr =>
      have hc : SatClause v c := by
        by_contra hn
        apply rupGo_sound v (hints.map db.get) (blockedOf c)
        · apply foldl_block_sound
          · intro l hl; simp at hl
          · intro l hl ht; exact hn ⟨l,hl,ht⟩
        · intro e he
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
          exact db.get_sound v hd j
        · exact hr
      cases c with
      | nil => simp [SatClause] at hc
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, if_false] at h
        exact ih _ _ (db.put_sound v _ hd _ _ hc) h
    next => contradiction

end FreimanLevFastRup

namespace FreimanLevLinear

open scoped BigOperators

abbrev Row (n : ℕ) := Fin n → ℤ

def dot {n : ℕ} (r x : Row n) : ℤ := ∑ i, r i * x i

def linComb {n : ℕ} (rows : ℕ → Row n) : List (ℕ × ℤ) → Row n
  | [] => fun _ => 0
  | (i,c) :: rest => fun j => c * rows i j + linComb rows rest j

theorem linComb_zero {n : ℕ} (rows : ℕ → Row n) (terms : List (ℕ × ℤ)) (x : Row n)
    (ht : ∀ t ∈ terms, dot (rows t.1) x = 0) : dot (linComb rows terms) x = 0 := by
  induction terms with
  | nil => simp [dot, linComb]
  | cons t terms ih =>
    obtain ⟨i,c⟩ := t
    have hhead : dot (rows i) x = 0 := ht (i,c) (by simp)
    have htail : dot (linComb rows terms) x = 0 := ih (fun t h => ht t (by simp [h]))
    simp only [dot,linComb,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at *
    simp [hhead,htail]

structure Conflict where
  target : ℕ
  scale : ℤ
  terms : List (ℕ × ℤ)

def valid {n : ℕ} (rows : ℕ → Row n) (core : List (ℕ × Bool)) (w : Conflict) : Prop :=
  (∀ t ∈ w.terms, (t.1,true) ∈ core) ∧
  if w.target = 0 then
    (∀ j : Fin n, 0 ≤ linComb rows w.terms j) ∧ ∃ j : Fin n, 0 < linComb rows w.terms j
  else
    (w.target,false) ∈ core ∧ w.scale ≠ 0 ∧
      ∀ j : Fin n, linComb rows w.terms j = w.scale * rows w.target j

instance {n : ℕ} (rows : ℕ → Row n) (core : List (ℕ × Bool)) (w : Conflict) :
    Decidable (valid rows core w) := by unfold valid; infer_instance

theorem valid_conflict {n : ℕ} (rows : ℕ → Row n) (core : List (ℕ × Bool)) (w : Conflict)
    (x : Row n) (hx : ∀ j, 0 < x j) (h : valid rows core w)
    (hc : ∀ l ∈ core, decide (dot (rows l.1) x = 0) = l.2) : False := by
  obtain ⟨hterms,hcert⟩ := h
  have hz := linComb_zero rows w.terms x (fun t ht => by
    simpa using hc (t.1,true) (hterms t ht))
  split at hcert
  · obtain ⟨hn,j,hj⟩ := hcert
    have hp : 0 < dot (linComb rows w.terms) x := by
      unfold dot
      apply Finset.sum_pos'
      · intro i _
        exact mul_nonneg (hn i) (hx i).le
      · exact ⟨j, Finset.mem_univ _, mul_pos hj (hx j)⟩
    omega
  · obtain ⟨hmem,hs,he⟩ := hcert
    have hrow : linComb rows w.terms = fun j => w.scale * rows w.target j := funext he
    rw [hrow] at hz
    simp only [dot,mul_assoc,← Finset.mul_sum] at hz
    have hzero := (mul_eq_zero.mp hz).resolve_left hs
    have hn : dot (rows w.target) x ≠ 0 := by simpa using hc (w.target,false) hmem
    exact hn hzero

end FreimanLevLinear

namespace FreimanLevCertified

open FreimanLevFastRup FreimanLevLinear

def certifyRow {n : ℕ} (rows : ℕ → Row n) (limit : ℕ)
    (row : Clause × Conflict) : Prop :=
  valid rows row.1 row.2 ∧ ∀ l ∈ row.1, l.1 ≤ limit

instance {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (row : Clause × Conflict) :
    Decidable (certifyRow rows limit row) := by unfold certifyRow; infer_instance

def assignment {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (external : ℕ → Bool) (i : ℕ) : Bool :=
  if i ≤ limit then decide (dot (rows i) x = 0) else external i

theorem certifiedClause {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (hx : ∀ j, 0 < x j) (external : ℕ → Bool) (row : Clause × Conflict)
    (hrow : certifyRow rows limit row) :
    SatClause (assignment rows limit x external) (row.1.map Lit.flip) := by
  classical
  by_contra hn
  refine valid_conflict rows row.1 row.2 x hx hrow.1 ?_
  intro l hl
  have nh : ¬ TrueLit (assignment rows limit x external) (Lit.flip l) := fun h =>
    hn ⟨Lit.flip l,List.mem_map.mpr ⟨l,hl,rfl⟩,h⟩
  have he : assignment rows limit x external l.1 = l.2 := by
    rcases l with ⟨i,b⟩
    cases b <;> simpa [TrueLit,Lit.flip] using nh
  simpa [assignment, hrow.2 l hl] using he

def clauses (base : List Clause) (data : List (Clause × Conflict)) : List Clause :=
  base ++ data.map fun row => row.1.map Lit.flip

theorem no_model {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (hx : ∀ j, 0 < x j) (external : ℕ → Bool) (base : List Clause)
    (data : List (Clause × Conflict)) (trace : List Step)
    (hbase : ∀ c ∈ base, SatClause (assignment rows limit x external) c)
    (hdata : ∀ row ∈ data, certifyRow rows limit row)
    (hcheck : replay (initial .empty 1 (clauses base data)) ((clauses base data).length+1) trace = true) :
    False := by
  refine replay_sound (assignment rows limit x external) _ _
    trace (initial_sound _ .empty 1 _ trivial ?_) hcheck
  intro c hc
  rcases List.mem_append.mp hc with hh | hh
  · exact hbase c hh
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hh
    exact certifiedClause rows limit x hx external row (hdata row hr)


def checkRow {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (row : Clause × Conflict) : Bool :=
  let (core,w) := row
  let comb := linComb rows w.terms
  w.terms.all (fun t => core.contains (t.1,true)) &&
    core.all (fun l => decide (l.1 ≤ limit)) &&
    (if w.target = 0 then
      (List.finRange n).all (fun j => decide (0 ≤ comb j)) &&
        (List.finRange n).any (fun j => decide (0 < comb j))
    else
      core.contains (w.target,false) && decide (w.scale ≠ 0) &&
        (List.finRange n).all fun j => decide (comb j = w.scale * rows w.target j))

theorem checkRow_sound {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (row : Clause × Conflict)
    (h : checkRow rows limit row = true) : certifyRow rows limit row := by
  obtain ⟨core,w⟩ := row
  unfold checkRow at h
  dsimp only at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    ] at h
  refine ⟨⟨h.1.1,?_⟩,h.1.2⟩
  have hb := h.2
  by_cases ht : w.target = 0
  · rw [if_pos ht] at hb ⊢
    simpa [List.all_eq_true, List.any_eq_true] using hb
  · rw [if_neg ht] at hb ⊢
    simpa [List.all_eq_true, and_assoc] using hb

end FreimanLevCertified

namespace FreimanLevFastRup

def afterBatch (db : Trie) (i : ℕ) : List Step → Trie
  | [] => db
  | (c,_) :: rest => afterBatch (db.put 20 i c) (i+1) rest

def replayBatch (db : Trie) (i : ℕ) : List Step → Bool
  | [] => true
  | (c,hints) :: rest =>
    rupGo (blockedOf c) (hints.map db.get) && replayBatch (db.put 20 i c) (i+1) rest

theorem rup_sound (v : ℕ → Bool) (db : Trie) (c : Clause) (hints : List ℕ)
    (hd : db.Sound v) (h : rupGo (blockedOf c) (hints.map db.get) = true) :
    SatClause v c := by
  classical
  by_contra hn
  apply rupGo_sound v (hints.map db.get) (blockedOf c)
  · apply foldl_block_sound
    · intro l hl
      simp at hl
    · intro l hl ht
      exact hn ⟨l,hl,ht⟩
  · intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact db.get_sound v hd j
  · exact h

theorem replayBatch_sound (v : ℕ → Bool) (db : Trie) (i : ℕ) (steps : List Step)
    (hd : db.Sound v) (h : replayBatch db i steps = true) :
    (afterBatch db i steps).Sound v ∧ ∀ s ∈ steps, SatClause v s.1 := by
  induction steps generalizing db i with
  | nil => exact ⟨hd,by simp⟩
  | cons step steps ih =>
    obtain ⟨c,hints⟩ := step
    simp only [replayBatch, Bool.and_eq_true] at h
    have hc := rup_sound v db c hints hd h.1
    obtain ⟨hd',hrest⟩ := ih (db.put 20 i c) (i+1) (db.put_sound v _ hd _ _ hc) h.2
    refine ⟨hd',?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hh
    · exact hc
    · exact hrest s hh

end FreimanLevFastRup

namespace FreimanLevCertified

open FreimanLevFastRup FreimanLevLinear

theorem model_initial_sound {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (x : Row n)
    (hx : ∀ j, 0 < x j) (b : ℕ → Bool) (base : List Clause)
    (data : List (Clause × Conflict))
    (hbase : ∀ c ∈ base, SatClause (assignment rows limit x b) c)
    (hdata : ∀ row ∈ data, certifyRow rows limit row) :
    (initial .empty 1 (clauses base data)).Sound (assignment rows limit x b) := by
  apply initial_sound _ .empty 1 _ trivial
  intro c hc
  rcases List.mem_append.mp hc with hh | hh
  · exact hbase c hh
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hh
    exact certifiedClause rows limit x hx b row (hdata row hr)

end FreimanLevCertified







namespace OMA.FLBridge

open Finset


def restrictedSumset (A : Finset ℕ) : Finset ℕ :=
  ((A.product A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)


def idxPairs (k : ℕ) : Finset (ℕ × ℕ) :=
  ((range k) ×ˢ (range k)).filter (fun p => p.1 < p.2)


def pairSums (a : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (idxPairs k).image (fun p => a p.1 + a p.2)

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

lemma inj_lt {i j : ℕ} (hi : i < k) (hj : j < k) (h : a i = a j) : i = j :=
  ha.injOn (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) h


theorem pairs_cover : restrictedSumset ((range k).image a) = pairSums a k := by
  ext s
  simp only [restrictedSumset, pairSums, idxPairs, Finset.product_eq_sprod, mem_image, mem_filter,
    Finset.mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, hne⟩, rfl⟩
    rcases lt_trichotomy i j with h | h | h
    · exact ⟨i, j, ⟨⟨hi, hj⟩, h⟩, rfl⟩
    · exact absurd (by rw [h]) hne
    · exact ⟨j, i, ⟨⟨hj, hi⟩, h⟩, add_comm _ _⟩
  · rintro ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, rfl⟩
    refine ⟨a i, a j, ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, ?_⟩, rfl⟩
    intro h
    exact absurd (inj_lt ha hi hj h) (ne_of_lt hij)


theorem nesting {i j x y : ℕ} (hij : i < j) (hxy : x < y) (hj : j < k) (hy : y < k)
    (hne : (i, j) ≠ (x, y)) (hsum : a i + a j = a x + a y) :
    (i < x ∧ y < j) ∨ (x < i ∧ j < y) := by
  have hi : i < k := lt_trans hij hj
  have hx : x < k := lt_trans hxy hy
  have mono : ∀ {p q : ℕ}, p < k → q < k → p < q → a p < a q := fun hp hq hpq =>
    ha (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hpq
  rcases lt_trichotomy i x with h | h | h
  · left; refine ⟨h, ?_⟩
    have : a y < a j := by have := mono hi hx h; omega
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · have := mono hj hy hc; omega
    · subst hc; omega
  · subst h
    have : a j = a y := by omega
    exact absurd (by rw [inj_lt ha hj hy this]) hne
  · right; refine ⟨h, ?_⟩
    have : a j < a y := by have := mono hx hi h; omega
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · have := mono hy hj hc; omega
    · subst hc; omega

end


def endpointPairs (k : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (k - 1)).map (fun j => (0, j)) ++
    (List.range' 1 (k - 2)).map (fun i => (i, k - 1))


def endpointSums (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (endpointPairs k).map (fun p => a p.1 + a p.2)

lemma endpointPairs_length (k : ℕ) (hk : 2 ≤ k) : (endpointPairs k).length = 2 * k - 3 := by
  simp [endpointPairs]; omega

lemma endpointSums_length (a : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k) :
    (endpointSums a k).length = 2 * k - 3 := by
  simp [endpointSums, endpointPairs_length k hk]

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha


theorem endpointSums_sorted : (endpointSums a k).Pairwise (· < ·) := by
  have mono : ∀ {p q : ℕ}, p < k → q < k → p < q → a p < a q := fun hp hq hpq =>
    ha (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hpq
  simp only [endpointSums, endpointPairs, List.map_append, List.map_map]
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 1) 1 (by norm_num))
    intro j j' hj hj' hlt
    simp only [List.mem_range'] at hj hj'
    simp only [Function.comp]
    have := mono (by omega) (by omega) hlt
    omega
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 2) 1 (by norm_num))
    intro i i' hi hi' hlt
    simp only [List.mem_range'] at hi hi'
    simp only [Function.comp]
    have := mono (by omega) (by omega) hlt
    omega
  · intro s hs t ht
    simp only [List.mem_map, List.mem_range', Function.comp] at hs ht
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hs
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := ht
    
    have h1 : a j ≤ a (k - 1) := by
      rcases Nat.lt_or_ge j (k - 1) with h | h
      · exact le_of_lt (mono (by omega) (by omega) h)
      · have : j = k - 1 := by omega
        rw [this]
    have h2 : a 0 < a i := mono (by omega) (by omega) (by omega)
    omega


theorem endpointSums_nodup : (endpointSums a k).Nodup :=
  (endpointSums_sorted ha).imp ne_of_lt


lemma endpointPairs_sub (hk : 2 ≤ k) : ∀ p ∈ endpointPairs k, p ∈ idxPairs k := by
  intro p hp
  simp only [endpointPairs, List.mem_append, List.mem_map, List.mem_range'] at hp
  simp only [idxPairs, mem_filter, Finset.mem_product, mem_range]
  rcases hp with ⟨j, ⟨h1, h2⟩, rfl⟩ | ⟨i, ⟨h1, h2⟩, rfl⟩ <;> simp <;> omega


theorem card_ge_two_mul_sub_three (hk : 2 ≤ k) :
    2 * k - 3 ≤ (restrictedSumset ((range k).image a)).card := by
  rw [pairs_cover ha]
  have hsub : (endpointSums a k).toFinset ⊆ pairSums a k := by
    intro s hs
    rw [List.mem_toFinset] at hs
    simp only [endpointSums, List.mem_map] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    exact mem_image_of_mem _ (endpointPairs_sub ha hk p hp)
  calc 2 * k - 3 = (endpointSums a k).toFinset.card := by
        rw [List.toFinset_card_of_nodup (endpointSums_nodup ha), endpointSums_length a k hk]
    _ ≤ _ := card_le_card hsub

end




noncomputable def sortedFn (A : Finset ℕ) : ℕ → ℕ := fun i =>
  if h : i < A.card then A.orderEmbOfFin rfl ⟨i, h⟩ else 0

lemma sortedFn_strictMonoOn (A : Finset ℕ) : StrictMonoOn (sortedFn A) (Set.Iio A.card) := by
  intro i hi j hj hij
  simp only [Set.mem_Iio] at hi hj
  simp only [sortedFn, hi, hj, dif_pos]
  exact (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)

lemma image_sortedFn (A : Finset ℕ) : (range A.card).image (sortedFn A) = A := by
  ext x
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [sortedFn, hi, dif_pos]
    exact A.orderEmbOfFin_mem rfl _
  · intro hx
    have : x ∈ Set.range (A.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨⟨i, hi⟩, rfl⟩ := this
    exact ⟨i, hi, by simp [sortedFn, hi]⟩


lemma sortedFn_zero (A : Finset ℕ) (h0 : 0 ∈ A) (hk : 0 < A.card) : sortedFn A 0 = 0 := by
  simp only [sortedFn, hk, dif_pos]
  have := A.orderEmbOfFin_zero rfl hk
  rw [show (⟨0, hk⟩ : Fin A.card) = ⟨0, hk⟩ from rfl] at *
  rw [this]
  exact Nat.eq_zero_of_le_zero (Finset.min'_le A 0 h0)


lemma sortedFn_last (A : Finset ℕ) (l : ℕ) (hl : l ∈ A) (hle : ∀ x ∈ A, x ≤ l)
    (hk : 0 < A.card) : sortedFn A (A.card - 1) = l := by
  have hlt : A.card - 1 < A.card := by omega
  simp only [sortedFn, hlt, dif_pos]
  have := A.orderEmbOfFin_last rfl hk
  rw [this]
  exact le_antisymm (hle _ (Finset.max'_mem _ _)) (Finset.le_max' A l hl)



theorem site_bridge (A : Finset ℕ) :
    restrictedSumset A = pairSums (sortedFn A) A.card := by
  conv_lhs => rw [← image_sortedFn A]
  exact pairs_cover (sortedFn_strictMonoOn A)

theorem site_card_ge (A : Finset ℕ) (hk : 2 ≤ A.card) :
    2 * A.card - 3 ≤ (restrictedSumset A).card := by
  have := card_ge_two_mul_sub_three (sortedFn_strictMonoOn A) hk
  rwa [image_sortedFn] at this


lemma sortedFn_gcd (A : Finset ℕ) : ((range A.card).image (sortedFn A)).gcd id = A.gcd id := by
  rw [image_sortedFn]


lemma sortedFn_mem (A : Finset ℕ) {i : ℕ} (hi : i < A.card) : sortedFn A i ∈ A := by
  simp only [sortedFn, hi, dif_pos]
  exact A.orderEmbOfFin_mem rfl _

lemma sortedFn_le (A : Finset ℕ) (l : ℕ) (hle : ∀ x ∈ A, x ≤ l) {i : ℕ} (hi : i < A.card) :
    sortedFn A i ≤ l :=
  hle _ (sortedFn_mem A hi)




def interiorPairsOrdered (k : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (k - 3)).flatMap (fun i => (List.range' (i + 1) (k - 2 - i)).map (fun j => (i, j)))


def orderedSlots (k : ℕ) : List (ℕ × ℕ) := endpointPairs k ++ interiorPairsOrdered k

lemma mem_endpointPairs {k : ℕ} {p : ℕ × ℕ} :
    p ∈ endpointPairs k ↔ (p.1 = 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ k - 1) ∨
      (1 ≤ p.1 ∧ p.1 ≤ k - 2 ∧ p.2 = k - 1 ∧ 2 ≤ k) := by
  obtain ⟨x, y⟩ := p
  simp only [endpointPairs, List.mem_append, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) <;> omega
  · rintro (⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl, h3⟩)
    · left; exact ⟨y, by omega, rfl, rfl⟩
    · right; exact ⟨x, by omega, rfl, rfl⟩

lemma mem_interiorPairsOrdered {k : ℕ} {p : ℕ × ℕ} :
    p ∈ interiorPairsOrdered k ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ k - 2 ∧ 3 ≤ k := by
  obtain ⟨x, y⟩ := p
  simp only [interiorPairsOrdered, List.mem_flatMap, List.mem_map, List.mem_range'_1,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨x, by omega, y, by omega, rfl, rfl⟩


theorem mem_orderedSlots {k : ℕ} (hk : 2 ≤ k) {p : ℕ × ℕ} :
    p ∈ orderedSlots k ↔ p ∈ idxPairs k := by
  obtain ⟨x, y⟩ := p
  simp only [orderedSlots, List.mem_append, mem_endpointPairs, mem_interiorPairsOrdered, idxPairs,
    mem_filter, Finset.mem_product, mem_range]
  omega

lemma endpointPairs_nodup (k : ℕ) : (endpointPairs k).Nodup := by
  rw [endpointPairs, List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · exact (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h)
  · exact (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h)
  · intro p hp q hq
    simp only [List.mem_map, List.mem_range'_1] at hp hq
    obtain ⟨j, hj, rfl⟩ := hp
    obtain ⟨i, hi, rfl⟩ := hq
    intro h; simp only [Prod.mk.injEq] at h; omega

lemma interiorPairsOrdered_nodup (k : ℕ) : (interiorPairsOrdered k).Nodup := by
  rw [interiorPairsOrdered, List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 3) 1 (by norm_num))
  intro i i' _ _ hlt
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro p hp hp'
  simp only [List.mem_map] at hp hp'
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, h⟩ := hp'
  simp only [Prod.mk.injEq] at h
  omega


theorem orderedSlots_nodup (k : ℕ) : (orderedSlots k).Nodup := by
  rw [orderedSlots, List.nodup_append]
  refine ⟨endpointPairs_nodup k, interiorPairsOrdered_nodup k, ?_⟩
  intro p hp q hq hpq
  subst hpq
  rw [mem_endpointPairs] at hp
  rw [mem_interiorPairsOrdered] at hq
  omega


def fresh (prior : List ℕ) : List ℕ → List Bool
  | [] => []
  | x :: rest => (!prior.contains x) :: fresh (x :: prior) rest

theorem novel_card (prior rest : List ℕ) :
    (prior ++ rest).toFinset.card = prior.toFinset.card + (fresh prior rest).count true := by
  classical
  induction rest generalizing prior with
  | nil => simp [fresh]
  | cons x rest ih =>
    have he : (prior ++ (x :: rest)).toFinset = ((x :: prior) ++ rest).toFinset := by
      ext y
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
      tauto
    rw [he, ih]
    by_cases h : x ∈ prior
    · have hi : insert x prior.toFinset = prior.toFinset :=
        Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)
      simp [fresh, h, hi]
    · have hi : x ∉ prior.toFinset := by simpa using h
      simp [fresh, h, Finset.card_insert_of_notMem hi]
      omega

lemma fresh_length (prior rest : List ℕ) : (fresh prior rest).length = rest.length := by
  induction rest generalizing prior with
  | nil => rfl
  | cons x rest ih => simp [fresh, ih]


theorem fresh_false_mem (prior rest : List ℕ) (t : ℕ) (ht : t < rest.length)
    (hf : (fresh prior rest)[t]'(by rw [fresh_length]; exact ht) = false) :
    rest[t] ∈ prior ++ rest.take t := by
  induction rest generalizing prior t with
  | nil => simp at ht
  | cons x rest ih =>
    cases t with
    | zero =>
      simp only [fresh, List.getElem_cons_zero, Bool.not_eq_false', List.contains_iff_mem] at hf
      simpa using hf
    | succ t =>
      have ht' : t < rest.length := by simpa using ht
      have := ih (x :: prior) t ht' (by simpa [fresh] using hf)
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.mem_append,
        List.mem_cons] at this ⊢
      tauto


def interiorSums (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (interiorPairsOrdered k).map (fun p => a p.1 + a p.2)

def freshFlags (a : ℕ → ℕ) (k : ℕ) : List Bool := fresh (endpointSums a k) (interiorSums a k)

lemma freshFlags_length (a : ℕ → ℕ) (k : ℕ) :
    (freshFlags a k).length = (interiorPairsOrdered k).length := by
  simp [freshFlags, fresh_length, interiorSums]

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha


theorem fresh_budget (hk : 5 ≤ k)
    (hsmall : (restrictedSumset ((range k).image a)).card < 3 * k - 7) :
    (freshFlags a k).count true ≤ k - 5 := by
  have hsub : (endpointSums a k ++ interiorSums a k).toFinset ⊆
      restrictedSumset ((range k).image a) := by
    rw [pairs_cover ha]
    intro s hs
    rw [List.mem_toFinset, List.mem_append] at hs
    have key : ∀ p ∈ orderedSlots k, a p.1 + a p.2 ∈ pairSums a k := fun p hp =>
      mem_image_of_mem _ ((mem_orderedSlots (by omega)).mp hp)
    rcases hs with hs | hs
    · simp only [endpointSums, List.mem_map] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      exact key p (List.mem_append_left _ hp)
    · simp only [interiorSums, List.mem_map] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      exact key p (List.mem_append_right _ hp)
  have hc := card_le_card hsub
  rw [novel_card, List.toFinset_card_of_nodup (endpointSums_nodup ha),
    endpointSums_length a k (by omega)] at hc
  unfold freshFlags
  omega


theorem false_flag_witness (t : ℕ) (ht : t < (interiorPairsOrdered k).length)
    (hf : (freshFlags a k)[t]'(by rw [freshFlags_length]; exact ht) = false) :
    ∃ q ∈ endpointPairs k ++ (interiorPairsOrdered k).take t,
      a q.1 + a q.2 = a (interiorPairsOrdered k)[t].1 + a (interiorPairsOrdered k)[t].2 ∧
      (((interiorPairsOrdered k)[t].1 < q.1 ∧ q.2 < (interiorPairsOrdered k)[t].2) ∨
       (q.1 < (interiorPairsOrdered k)[t].1 ∧ (interiorPairsOrdered k)[t].2 < q.2)) := by
  set P := interiorPairsOrdered k with hP
  set p := P[t] with hp
  have htl : t < (interiorSums a k).length := by simpa [interiorSums] using ht
  have hmem := fresh_false_mem (endpointSums a k) (interiorSums a k) t htl hf
  have hval : (interiorSums a k)[t] = a p.1 + a p.2 := by simp [interiorSums, hp, hP]
  rw [hval] at hmem
  
  obtain ⟨q, hq, hqs⟩ : ∃ q ∈ endpointPairs k ++ P.take t, a q.1 + a q.2 = a p.1 + a p.2 := by
    rw [List.mem_append] at hmem
    rcases hmem with h | h
    · simp only [endpointSums, List.mem_map] at h
      obtain ⟨q, hq, hqs⟩ := h
      exact ⟨q, List.mem_append_left _ hq, hqs⟩
    · rw [interiorSums, ← List.map_take, List.mem_map] at h
      obtain ⟨q, hq, hqs⟩ := h
      exact ⟨q, List.mem_append_right _ hq, hqs⟩
  refine ⟨q, hq, hqs, ?_⟩
  have hpP : p ∈ P := List.getElem_mem ht
  have hpi := mem_interiorPairsOrdered.mp hpP
  
  have hqslot : q ∈ orderedSlots k := by
    rw [List.mem_append] at hq
    rcases hq with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
  have hqi := (mem_orderedSlots (k := k) (by omega)).mp hqslot
  simp only [idxPairs, mem_filter, Finset.mem_product, mem_range] at hqi
  have hne : q ≠ p := by
    rintro rfl
    rw [List.mem_append] at hq
    rcases hq with h | h
    · have := mem_endpointPairs.mp h; omega
    · 
      obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem h
      have hit : i < t := by
        have := hi
        simp only [List.length_take] at this
        omega
      have hi' : i < P.length := by omega
      rw [List.getElem_take] at hiq
      have := (interiorPairsOrdered_nodup k).getElem_inj_iff.mp hiq
      omega
  rcases nesting ha hqi.2 hpi.2.1 hqi.1.2 (by omega) (by
      intro h; apply hne; exact Prod.ext (by simpa using congrArg Prod.fst h)
        (by simpa using congrArg Prod.snd h)) hqs with h | h
  · right; exact h
  · left; exact h

end


theorem base_le_four (A : Finset ℕ) (hk : A.card ≤ 4) :
    3 * A.card - 7 ≤ (restrictedSumset A).card := by
  rcases Nat.lt_or_ge A.card 2 with h | h
  · omega
  · have := site_card_ge A h; omega




lemma count_true_eq_card (l : List Bool) :
    l.count true = ((range l.length).filter (fun t => l.getD t false = true)).card := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [card_filter, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← card_filter, ← ih]
    cases x <;> simp [List.count_cons]


theorem exists_false_of_count_le (flags : List Bool) (b : ℕ) (hb : flags.count true ≤ b)
    (S : Finset ℕ) (hS : ∀ t ∈ S, t < flags.length) (hcard : S.card = b + 1) :
    ∃ t ∈ S, ∃ h : t < flags.length, flags[t] = false := by
  by_contra hcon
  push Not at hcon
  have hsub : S ⊆ (range flags.length).filter (fun t => flags.getD t false = true) := by
    intro t ht
    have hlt := hS t ht
    rw [mem_filter, mem_range]
    refine ⟨hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt]
    have := hcon t ht hlt
    cases h : flags[t] <;> simp_all
  have := card_le_card hsub
  rw [← count_true_eq_card] at this
  omega


def gap (a : ℕ → ℕ) (j : ℕ) : ℤ := (a (j + 1) : ℤ) - a j


theorem entry_eq_sum_gaps (a : ℕ → ℕ) (h0 : a 0 = 0) (i : ℕ) :
    (a i : ℤ) = ∑ j ∈ range i, gap a j := by
  induction i with
  | zero => simp [h0]
  | succ i ih => rw [sum_range_succ, ← ih, gap]; ring



theorem linear_form_gaps (a : ℕ → ℕ) (h0 : a 0 = 0) (c : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range k, c i * (a i : ℤ) = ∑ j ∈ range k, (∑ i ∈ Ico (j + 1) k, c i) * gap a j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ, Ico_self, sum_empty, zero_mul, add_zero,
      entry_eq_sum_gaps a h0 k, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [sum_Ico_succ_top (by omega)]
    ring


lemma gap_pos {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k)) {j : ℕ} (hj : j + 1 < k) :
    0 < gap a j := by
  have := ha (Set.mem_Iio.mpr (by omega : j < k)) (Set.mem_Iio.mpr hj) (Nat.lt_succ_self j)
  unfold gap; omega



theorem collision_gap_row (a : ℕ → ℕ) (h0 : a 0 = 0) {k i j x y : ℕ}
    (hi : i < k) (hj : j < k) (hx : x < k) (hy : y < k) (hsum : a i + a j = a x + a y) :
    ∑ m ∈ range k, (∑ n ∈ Ico (m + 1) k,
      ((if n = i then 1 else 0) + (if n = j then 1 else 0) -
        (if n = x then 1 else 0) - (if n = y then 1 else 0) : ℤ)) * gap a m = 0 := by
  rw [← linear_form_gaps a h0]
  simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_add_distrib,
    sum_ite_eq', mem_range, hi, hj, hx, hy, if_true]
  have : ((a i + a j : ℕ) : ℤ) = ((a x + a y : ℕ) : ℤ) := by rw [hsum]
  push_cast at this
  linarith

end OMA.FLBridge

namespace FreimanLevBaseClause

open FreimanLevFastRup FreimanLevLinear FreimanLevCertified
open OMA.FLBridge
open scoped BigOperators
open Finset (range Ico)

abbrev Raw := List (ℕ × ℤ)

def coeff : Raw → ℕ → ℤ
  | [], _ => 0
  | (i,c)::rest, j => (if i = j then c else 0) + coeff rest j

def evalRaw (a : ℕ → ℕ) : Raw → ℤ
  | [] => 0
  | (i,c)::rest => c * a i + evalRaw a rest

def gapRow (k : ℕ) (raw : Raw) : Row (k-1) :=
  fun j => ∑ i ∈ Ico (j.val+1) k, coeff raw i

theorem evalRaw_eq (a : ℕ → ℕ) (k : ℕ) (raw : Raw)
    (h : ∀ t ∈ raw, t.1 < k) :
    (∑ i ∈ range k, coeff raw i * (a i : ℤ)) = evalRaw a raw := by
  induction raw with
  | nil => simp [coeff,evalRaw]
  | cons t rest ih =>
    obtain ⟨p,c⟩ := t
    have hpk : p < k := h (p,c) (by simp)
    simp only [coeff, evalRaw, add_mul, Finset.sum_add_distrib]
    rw [ih (fun t ht => h t (by simp [ht]))]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hpk)]

theorem dot_gapRow (k : ℕ) (hk : 0 < k) (raw : Raw) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (h : ∀ t ∈ raw, t.1 < k) :
    dot (gapRow k raw) (fun i => gap a i) = evalRaw a raw := by
  rw [← evalRaw_eq a k raw h, linear_form_gaps a h0 (coeff raw) k]
  unfold dot gapRow
  rw [Fin.sum_univ_eq_sum_range (fun j => (∑ i ∈ Ico (j+1) k, coeff raw i) * gap a j)]
  have he := Finset.sum_range_succ (fun j => (∑ i ∈ Ico (j+1) k, coeff raw i) * gap a j) (k-1)
  rw [show k-1+1 = k by omega] at he
  simpa [show k-1+1 = k by omega] using he.symm

structure AtomMatch where
  index : ℕ
  scale : ℤ
deriving DecidableEq

def MatchOK {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (raw : Raw) (m : AtomMatch) : Prop :=
  m.index ≤ limit ∧ m.scale ≠ 0 ∧ ∀ j, gapRow k raw j = m.scale * rows m.index j

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (raw : Raw) (m : AtomMatch) :
    Decidable (MatchOK rows limit raw m) := by unfold MatchOK; infer_instance

theorem atom_iff {k : ℕ} (hk : 0 < k) (rows : ℕ → Row (k-1)) (limit : ℕ)
    (a : ℕ → ℕ) (h0 : a 0 = 0) (flags : ℕ → Bool) (raw : Raw)
    (hraw : ∀ t ∈ raw, t.1 < k) (m : AtomMatch) (hm : MatchOK rows limit raw m) :
    assignment rows limit (fun j => gap a j) flags m.index = true ↔ evalRaw a raw = 0 := by
  obtain ⟨hi,hn,he⟩ := hm
  rw [← dot_gapRow k hk raw a h0 hraw, show gapRow k raw = _ by exact funext he]
  simp only [assignment, if_pos hi, decide_eq_true_eq, dot, mul_assoc, ← Finset.mul_sum]
  exact ⟨fun h => by rw [h,mul_zero], fun h => (mul_eq_zero.mp h).resolve_left hn⟩

def rawCollision (p q : ℕ × ℕ) : Raw := [(p.1,1),(p.2,1),(q.1,-1),(q.2,-1)]

def flagAssign (a : ℕ → ℕ) (k limit : ℕ) (i : ℕ) : Bool :=
  (freshFlags a k)[i-(limit+1)]?.getD false

theorem assignedFlag {k : ℕ} (a : ℕ → ℕ) (rows : ℕ → Row (k-1)) (limit t : ℕ)
    (ht : t < (freshFlags a k).length) :
    assignment rows limit (fun j => gap a j) (flagAssign a k limit) (limit+1+t) =
      (freshFlags a k)[t] := by
  simp [assignment, flagAssign, show ¬ limit+1+t ≤ limit by omega, List.getElem?_eq_getElem ht]

def nested (p q : ℕ × ℕ) : Prop :=
  (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2)

instance (p q : ℕ × ℕ) : Decidable (nested p q) := by unfold nested; infer_instance

def Slot (k t : ℕ) : ℕ × ℕ := (interiorPairsOrdered k)[t]?.getD (0,0)

def FreshOK {k : ℕ} (rows : ℕ → Row (k-1)) (limit t : ℕ) (matchesList : List AtomMatch) : Prop :=
  t < (interiorPairsOrdered k).length ∧
    ∀ q ∈ endpointPairs k ++ (interiorPairsOrdered k).take t, nested (Slot k t) q →
      ∃ m ∈ matchesList, MatchOK rows limit (rawCollision (Slot k t) q) m

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit t : ℕ) (matchesList : List AtomMatch) :
    Decidable (FreshOK rows limit t matchesList) := by unfold FreshOK; infer_instance

def freshClause (limit t : ℕ) (matchesList : List AtomMatch) : Clause :=
  (limit+1+t,true) :: matchesList.map fun m => (m.index,true)

theorem freshClause_sat {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio k))
    (h0 : a 0 = 0) (rows : ℕ → Row (k-1)) (limit t : ℕ) (ms : List AtomMatch)
    (h : FreshOK rows limit t ms) :
    SatClause (assignment rows limit (fun j => gap a j) (flagAssign a k limit))
      (freshClause limit t ms) := by
  have ht : t < (freshFlags a k).length := by simpa only [freshFlags_length] using h.1
  cases hf : (freshFlags a k)[t] with
  | true =>
    exact ⟨(limit+1+t,true),by simp [freshClause], (assignedFlag a rows limit t ht).trans hf⟩
  | false =>
    obtain ⟨q,hq,hEq,hn⟩ := false_flag_witness ha t h.1 hf
    have hp : Slot k t = (interiorPairsOrdered k)[t]'h.1 := by
      exact congrArg (fun o : Option (ℕ × ℕ) => o.getD (0,0)) (List.getElem?_eq_getElem h.1)
    obtain ⟨m,hm,hm'⟩ := h.2 q hq (by simpa only [nested,hp] using hn)
    have hpb : (Slot k t).2 < k := by
      rw [hp]
      have hh := mem_interiorPairsOrdered.mp (List.getElem_mem h.1)
      omega
    have hpa : (Slot k t).1 < k := by
      rw [hp]
      have hh := mem_interiorPairsOrdered.mp (List.getElem_mem h.1)
      omega
    have hq' : q ∈ orderedSlots k := by
      unfold orderedSlots; rw [List.mem_append] at hq ⊢
      rcases hq with hqa | hqa
      · exact Or.inl hqa
      · exact Or.inr (List.mem_of_mem_take hqa)
    have hqBounds := (mem_orderedSlots (by omega)).mp hq'
    simp only [idxPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hqBounds
    have hr : ∀ z ∈ rawCollision (Slot k t) q, z.1 < k := by
      intro z hz
      simp [rawCollision] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hpa
      · exact hpb
      · exact hqBounds.1.1
      · exact hqBounds.1.2
    refine ⟨(m.index,true), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,hm,rfl⟩), ?_⟩
    apply (atom_iff (by omega) rows limit a h0 _ _ hr m hm').mpr
    simp [evalRaw,rawCollision,hp]
    omega

def capacityClause (limit : ℕ) (ts : List ℕ) : Clause :=
  ts.map fun t => (limit+1+t,false)

theorem capacityClause_sat {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ)
    (hb : (freshFlags a k).count true ≤ k-5) (rows : ℕ → Row (k-1)) (limit : ℕ)
    (ts : List ℕ) (hn : ts.Nodup) (ht : ∀ t ∈ ts, t < (freshFlags a k).length)
    (hc : ts.length = k-4) :
    SatClause (assignment rows limit (fun j => gap a j) (flagAssign a k limit))
      (capacityClause limit ts) := by
  have hcard : ts.toFinset.card = (k-5)+1 := by
    rw [List.toFinset_card_of_nodup hn,hc]
    omega
  obtain ⟨t,hm,hlt,hff⟩ := exists_false_of_count_le (freshFlags a k) (k-5) hb ts.toFinset
    (by simpa using ht) hcard
  exact ⟨(limit+1+t,false), List.mem_map.mpr ⟨t,List.mem_toFinset.mp hm,rfl⟩,
    (assignedFlag a rows limit t hlt).trans hff⟩


def PatternOK {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (pattern : List Raw)
    (ms : List AtomMatch) : Prop :=
  ∀ raw ∈ pattern, (∀ z ∈ raw, z.1 < k) ∧ ∃ m ∈ ms, MatchOK rows limit raw m

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (pattern : List Raw)
    (ms : List AtomMatch) : Decidable (PatternOK rows limit pattern ms) := by
  unfold PatternOK
  infer_instance

def excludeClause (ms : List AtomMatch) : Clause := ms.map fun m => (m.index,false)

theorem excludeClause_sat {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (rows : ℕ → Row (k-1)) (limit : ℕ) (flags : ℕ → Bool)
    (pattern : List Raw) (ms : List AtomMatch) (hs : PatternOK rows limit pattern ms)
    (hNot : ¬ ∀ raw ∈ pattern, evalRaw a raw = 0) :
    SatClause (assignment rows limit (fun j => gap a j) flags) (excludeClause ms) := by
  classical
  by_contra h
  apply hNot
  intro raw hr
  obtain ⟨hi,m,hm,hm'⟩ := hs raw hr
  have hmB : assignment rows limit (fun j => gap a j) flags m.index = true := by
    cases he : assignment rows limit (fun j => gap a j) flags m.index
    · exact False.elim (h ⟨(m.index,false),List.mem_map.mpr ⟨m,hm,rfl⟩,he⟩)
    · rfl
  exact (atom_iff hk rows limit a h0 flags raw hi m hm').mp hmB

def rayCoord (v : List ℕ) (i : ℕ) : ℕ := v[i]?.getD 0

def rayPattern (k : ℕ) (v : List ℕ) : List Raw :=
  (List.range' 2 (k-2)).map fun i => [(i,rayCoord v 1),(1,-(rayCoord v i : ℤ))]

theorem scaled_gcd {ι : Type*} (s : Finset ι) (x y : ι → ℕ) (c d : ℕ)
    (hx : s.gcd x = 1) (hy : s.gcd y = 1) (h : ∀ i ∈ s, c*x i = d*y i) : c = d := by
  calc
    c = (s.gcd fun i => c*x i) := by rw [Finset.gcd_mul_left,hx,mul_one]; simp
    _ = (s.gcd fun i => d*y i) := Finset.gcd_congr rfl h
    _ = d := by rw [Finset.gcd_mul_left,hy,mul_one]; simp

def SmallRay (k : ℕ) (v : List ℕ) : Prop :=
  rayCoord v 0 = 0 ∧ 0 < rayCoord v 1 ∧ (range k).gcd (rayCoord v) = 1 ∧
    rayCoord v (k-1) ≤ 2*k-3

instance (k : ℕ) (v : List ℕ) : Decidable (SmallRay k v) := by unfold SmallRay; infer_instance

theorem no_smallRay {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (ha : (range k).gcd a = 1) (hlarge : 2*k-2 ≤ a (k-1))
    (v : List ℕ) (hv : SmallRay k v) :
    ¬ ∀ raw ∈ rayPattern k v, evalRaw a raw = 0 := by
  intro H
  have hb : ∀ i ∈ range k, rayCoord v 1 * a i = a 1 * rayCoord v i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega with rfl | rfl | ht
    · simp [h0,hv.1]
    · exact Nat.mul_comm ..
    · have hr : i ∈ List.range' 2 (k-2) := by
        rw [List.mem_range'_1]
        omega
      have HH := H _ (List.mem_map.mpr ⟨i,hr,rfl⟩)
      simp only [evalRaw,neg_mul,add_zero] at HH
      have hh : (rayCoord v 1 : ℤ) * a i = (a 1 : ℤ) * rayCoord v i := by
        linear_combination HH
      exact_mod_cast hh
  have hscalar := scaled_gcd (range k) a (rayCoord v) (rayCoord v 1) (a 1) ha hv.2.2.1 hb
  have hmax := hb (k-1) (Finset.mem_range.mpr (by omega))
  rw [← hscalar] at hmax
  have he := Nat.mul_left_cancel hv.2.1 hmax
  have hl := hv.2.2.2
  omega

def sevenPattern : List Raw :=
  [[(3,1),(1,-1),(2,-1)],[(4,1),(1,-2),(2,-1)],
   [(5,1),(1,-1),(2,-2)],[(6,1),(1,-2),(2,-2)]]

def SevenShape (a : ℕ → ℕ) : Prop :=
  a 3 = a 1 + a 2 ∧ a 4 = 2*a 1 + a 2 ∧ a 5 = a 1 + 2*a 2 ∧ a 6 = 2*a 1 + 2*a 2

theorem no_seven_pattern (a : ℕ → ℕ) (h : ¬ SevenShape a) :
    ¬ ∀ raw ∈ sevenPattern, evalRaw a raw = 0 := by
  intro H
  have h1 := H [(3,1),(1,-1),(2,-1)] (by decide)
  have h2 := H [(4,1),(1,-2),(2,-1)] (by decide)
  have h3 := H [(5,1),(1,-1),(2,-2)] (by decide)
  have h4 := H [(6,1),(1,-2),(2,-2)] (by decide)
  norm_num [evalRaw] at h1 h2 h3 h4
  apply h
  unfold SevenShape
  omega


inductive Source where
  | fresh (t : ℕ) (ms : List AtomMatch)
  | capacity (ts : List ℕ)
  | ray (v : List ℕ) (ms : List AtomMatch)
  | seven (ms : List AtomMatch)
deriving DecidableEq

def Source.clause (limit : ℕ) : Source → Clause
  | .fresh t ms => freshClause limit t ms
  | .capacity ts => capacityClause limit ts
  | .ray _ ms => excludeClause ms
  | .seven ms => excludeClause ms

def Source.good {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) : Source → Prop
  | .fresh t ms => FreshOK rows limit t ms
  | .capacity ts =>
      ts.Nodup ∧ (∀ t ∈ ts, t < (interiorPairsOrdered k).length) ∧ ts.length = k-4
  | .ray v ms => SmallRay k v ∧ PatternOK rows limit (rayPattern k v) ms
  | .seven ms => k = 7 ∧ PatternOK rows limit sevenPattern ms

instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (s : Source) :
    Decidable (s.good rows limit) := by cases s <;> unfold Source.good <;> infer_instance

theorem Source.sat {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio k))
    (h0 : a 0 = 0) (hg : (range k).gcd a = 1) (hlarge : 2*k-2 ≤ a (k-1))
    (hsmall : (restrictedSumset ((range k).image a)).card < 3*k-7)
    (hseven : k = 7 → ¬ SevenShape a) (rows : ℕ → Row (k-1)) (limit : ℕ)
    (s : Source) (hs : s.good rows limit) :
    SatClause (assignment rows limit (fun j => gap a j) (flagAssign a k limit)) (s.clause limit) := by
  cases s with
  | fresh t ms => exact freshClause_sat hk a ha h0 rows limit t ms hs
  | capacity ts =>
    obtain ⟨hn,ht,hc⟩ := hs
    exact capacityClause_sat hk a (fresh_budget ha hk hsmall) rows limit ts hn
      (by simpa only [freshFlags_length] using ht) hc
  | ray v ms =>
    exact excludeClause_sat (by omega) a h0 rows limit _ _ _ hs.2
      (no_smallRay hk a h0 hg hlarge v hs.1)
  | seven ms =>
    exact excludeClause_sat (by omega) a h0 rows limit _ _ _ hs.2
      (no_seven_pattern a (hseven hs.1))

end FreimanLevBaseClause
namespace FLTrial.K9RefinedL10000
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0,0,0,0],
  [1,0,-1,-1,0,0,0,0],
  [1,0,-1,-1,-1,0,0,0],
  [1,0,-1,-1,-1,-1,0,0],
  [1,0,-1,-1,-1,-1,-1,0],
  [1,0,-1,-1,-1,-1,-1,-1],
  [1,0,0,-1,0,0,0,0],
  [1,0,0,-1,-1,0,0,0],
  [1,0,0,-1,-1,-1,0,0],
  [1,0,0,-1,-1,-1,-1,0],
  [1,0,0,-1,-1,-1,-1,-1],
  [1,0,0,0,-1,0,0,0],
  [1,0,0,0,-1,-1,0,0],
  [1,0,0,0,-1,-1,-1,0],
  [1,0,0,0,-1,-1,-1,-1],
  [1,0,0,0,0,-1,0,0],
  [1,0,0,0,0,-1,-1,0],
  [1,0,0,0,0,-1,-1,-1],
  [1,0,0,0,0,0,-1,0],
  [1,0,0,0,0,0,-1,-1]
]
noncomputable def rowTableC1 : List (List Int) := [
  [1,0,0,0,0,0,0,-1],
  [1,1,0,-1,0,0,0,0],
  [1,1,0,-1,-1,0,0,0],
  [1,1,0,-1,-1,-1,0,0],
  [1,1,0,-1,-1,-1,-1,0],
  [1,1,0,-1,-1,-1,-1,-1],
  [0,-1,0,1,1,1,1,1],
  [0,-1,0,1,0,0,0,0],
  [0,-1,0,1,1,0,0,0],
  [0,-1,0,1,1,1,0,0],
  [0,-1,0,1,1,1,1,0],
  [1,1,0,0,-1,0,0,0],
  [1,1,0,0,-1,-1,0,0],
  [1,1,0,0,-1,-1,-1,0],
  [1,1,0,0,-1,-1,-1,-1],
  [0,-1,0,0,1,1,1,1],
  [0,-1,0,0,1,0,0,0],
  [0,-1,0,0,1,1,0,0],
  [0,-1,0,0,1,1,1,0],
  [1,1,0,0,0,-1,0,0]
]
noncomputable def rowTableC2 : List (List Int) := [
  [1,1,0,0,0,-1,-1,0],
  [1,1,0,0,0,-1,-1,-1],
  [0,-1,0,0,0,1,1,1],
  [0,-1,0,0,0,1,0,0],
  [0,-1,0,0,0,1,1,0],
  [1,1,0,0,0,0,-1,0],
  [1,1,0,0,0,0,-1,-1],
  [0,-1,0,0,0,0,1,1],
  [0,-1,0,0,0,0,1,0],
  [1,1,0,0,0,0,0,-1],
  [0,-1,0,0,0,0,0,1],
  [1,1,1,0,-1,0,0,0],
  [1,1,1,0,-1,-1,0,0],
  [1,1,1,0,-1,-1,-1,0],
  [1,1,1,0,-1,-1,-1,-1],
  [0,-1,-1,0,1,1,1,1],
  [0,0,-1,0,1,1,1,1],
  [0,-1,-1,0,1,0,0,0],
  [0,-1,-1,0,1,1,0,0],
  [0,-1,-1,0,1,1,1,0]
]
noncomputable def rowTableC3 : List (List Int) := [
  [0,0,-1,0,1,0,0,0],
  [0,0,-1,0,1,1,0,0],
  [0,0,-1,0,1,1,1,0],
  [1,1,1,0,0,-1,0,0],
  [1,1,1,0,0,-1,-1,0],
  [1,1,1,0,0,-1,-1,-1],
  [0,-1,-1,0,0,1,1,1],
  [0,0,-1,0,0,1,1,1],
  [0,-1,-1,0,0,1,0,0],
  [0,-1,-1,0,0,1,1,0],
  [0,0,-1,0,0,1,0,0],
  [0,0,-1,0,0,1,1,0],
  [1,1,1,0,0,0,-1,0],
  [1,1,1,0,0,0,-1,-1],
  [0,-1,-1,0,0,0,1,1],
  [0,0,-1,0,0,0,1,1],
  [0,-1,-1,0,0,0,1,0],
  [0,0,-1,0,0,0,1,0],
  [1,1,1,0,0,0,0,-1],
  [0,-1,-1,0,0,0,0,1]
]
noncomputable def rowTableC4 : List (List Int) := [
  [0,0,-1,0,0,0,0,1],
  [1,1,1,1,0,-1,0,0],
  [1,1,1,1,0,-1,-1,0],
  [1,1,1,1,0,-1,-1,-1],
  [0,-1,-1,-1,0,1,1,1],
  [0,0,-1,-1,0,1,1,1],
  [0,0,0,-1,0,1,1,1],
  [0,-1,-1,-1,0,1,0,0],
  [0,-1,-1,-1,0,1,1,0],
  [0,0,-1,-1,0,1,0,0],
  [0,0,-1,-1,0,1,1,0],
  [0,0,0,-1,0,1,0,0],
  [0,0,0,-1,0,1,1,0],
  [1,1,1,1,0,0,-1,0],
  [1,1,1,1,0,0,-1,-1],
  [0,-1,-1,-1,0,0,1,1],
  [0,0,-1,-1,0,0,1,1],
  [0,0,0,-1,0,0,1,1],
  [0,-1,-1,-1,0,0,1,0],
  [0,0,-1,-1,0,0,1,0]
]
noncomputable def rowTableC5 : List (List Int) := [
  [0,0,0,-1,0,0,1,0],
  [1,1,1,1,0,0,0,-1],
  [0,-1,-1,-1,0,0,0,1],
  [0,0,-1,-1,0,0,0,1],
  [0,0,0,-1,0,0,0,1],
  [1,1,1,1,1,0,-1,0],
  [1,1,1,1,1,0,-1,-1],
  [0,-1,-1,-1,-1,0,1,1],
  [0,0,-1,-1,-1,0,1,1],
  [0,0,0,-1,-1,0,1,1],
  [0,0,0,0,-1,0,1,1],
  [0,-1,-1,-1,-1,0,1,0],
  [0,0,-1,-1,-1,0,1,0],
  [0,0,0,-1,-1,0,1,0],
  [0,0,0,0,-1,0,1,0],
  [1,1,1,1,1,0,0,-1],
  [0,-1,-1,-1,-1,0,0,1],
  [0,0,-1,-1,-1,0,0,1],
  [0,0,0,-1,-1,0,0,1],
  [0,0,0,0,-1,0,0,1]
]
noncomputable def rowTableC6 : List (List Int) := [
  [1,1,1,1,1,1,0,-1],
  [0,-1,-1,-1,-1,-1,0,1],
  [0,0,-1,-1,-1,-1,0,1],
  [0,0,0,-1,-1,-1,0,1],
  [0,0,0,0,-1,-1,0,1],
  [0,0,0,0,0,-1,0,1],
  [1,-1,0,0,0,0,0,0],
  [2,-1,-1,0,0,0,0,0],
  [3,-1,-1,-1,0,0,0,0],
  [4,-1,-1,-1,-1,0,0,0],
  [5,-1,-1,-1,-1,-1,0,0],
  [6,-1,-1,-1,-1,-1,-1,0],
  [7,-1,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,-1,0,0],
  [5,-1,-1,-1,-1,0,0,0],
  [4,-1,-1,-1,0,0,0,0],
  [3,-1,-1,0,0,0,0,0],
  [2,-1,0,0,0,0,0,0]
]
noncomputable def rowTableC7 : List (List Int) := [
  [1,-2,0,0,0,0,0,0],
  [1,-1,-1,0,0,0,0,0],
  [3,-2,-2,-2,0,0,0,0],
  [2,-1,-1,-1,-1,0,0,0],
  [5,-2,-2,-2,-2,-2,0,0],
  [3,-1,-1,-1,-1,-1,-1,0],
  [7,-2,-2,-2,-2,-2,-2,-2],
  [9,-1,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1,0],
  [7,-1,-1,-1,-1,-1,0,0],
  [6,-1,-1,-1,-1,0,0,0],
  [5,-1,-1,-1,0,0,0,0],
  [4,-1,-1,0,0,0,0,0],
  [3,-1,0,0,0,0,0,0],
  [4,-1,-1,-1,-1,-1,-1,-1],
  [7,-2,-2,-2,-2,-2,-2,0],
  [3,-1,-1,-1,-1,-1,0,0],
  [5,-2,-2,-2,-2,0,0,0],
  [2,-1,-1,-1,0,0,0,0],
  [3,-2,-2,0,0,0,0,0]
]
noncomputable def rowTableC8 : List (List Int) := [
  [1,-3,0,0,0,0,0,0],
  [2,-3,-3,0,0,0,0,0],
  [1,-1,-1,-1,0,0,0,0],
  [4,-3,-3,-3,-3,0,0,0],
  [5,-3,-3,-3,-3,-3,0,0],
  [2,-1,-1,-1,-1,-1,-1,0],
  [7,-3,-3,-3,-3,-3,-3,-3],
  [10,-1,-1,-1,-1,-1,-1,-1],
  [9,-1,-1,-1,-1,-1,-1,0],
  [8,-1,-1,-1,-1,-1,0,0],
  [5,-1,-1,0,0,0,0,0],
  [6,-1,-1,-1,0,0,0,0],
  [7,-1,-1,-1,-1,0,0,0],
  [4,-1,0,0,0,0,0,0],
  [9,-2,-2,-2,-2,-2,-2,-2],
  [4,-1,-1,-1,-1,-1,-1,0],
  [7,-2,-2,-2,-2,-2,0,0],
  [3,-1,-1,-1,-1,0,0,0],
  [5,-2,-2,-2,0,0,0,0],
  [3,-2,0,0,0,0,0,0]
]
noncomputable def rowTableC9 : List (List Int) := [
  [8,-3,-3,-3,-3,-3,-3,-3],
  [7,-3,-3,-3,-3,-3,-3,0],
  [2,-1,-1,-1,-1,-1,0,0],
  [5,-3,-3,-3,-3,0,0,0],
  [4,-3,-3,-3,0,0,0,0],
  [2,-3,0,0,0,0,0,0],
  [1,-4,0,0,0,0,0,0],
  [1,-2,-2,0,0,0,0,0],
  [3,-4,-4,-4,0,0,0,0],
  [1,-1,-1,-1,-1,0,0,0],
  [5,-4,-4,-4,-4,-4,0,0],
  [3,-2,-2,-2,-2,-2,-2,0],
  [7,-4,-4,-4,-4,-4,-4,-4],
  [11,-1,-1,-1,-1,-1,-1,-1],
  [10,-1,-1,-1,-1,-1,-1,0],
  [5,-1,0,0,0,0,0,0],
  [6,-1,-1,0,0,0,0,0],
  [7,-1,-1,-1,0,0,0,0],
  [8,-1,-1,-1,-1,0,0,0],
  [9,-1,-1,-1,-1,-1,0,0]
]
noncomputable def rowTableC10 : List (List Int) := [
  [5,-1,-1,-1,-1,-1,-1,-1],
  [9,-2,-2,-2,-2,-2,-2,0],
  [7,-2,-2,-2,-2,0,0,0],
  [4,-1,-1,-1,-1,-1,0,0],
  [5,-2,-2,0,0,0,0,0],
  [3,-1,-1,-1,-1,-1,-1,-1],
  [8,-3,-3,-3,-3,-3,-3,0],
  [7,-3,-3,-3,-3,-3,0,0],
  [4,-3,-3,0,0,0,0,0],
  [5,-3,-3,-3,0,0,0,0],
  [2,-1,-1,-1,-1,-1,-1,-1],
  [7,-4,-4,-4,-4,-4,-4,0],
  [5,-4,-4,-4,-4,0,0,0],
  [3,-2,-2,-2,-2,-2,0,0],
  [3,-4,-4,0,0,0,0,0],
  [1,-5,0,0,0,0,0,0],
  [2,-5,-5,0,0,0,0,0],
  [3,-5,-5,-5,0,0,0,0],
  [4,-5,-5,-5,-5,0,0,0],
  [1,-1,-1,-1,-1,-1,0,0]
]
noncomputable def rowTableC11 : List (List Int) := [
  [6,-5,-5,-5,-5,-5,-5,0],
  [7,-5,-5,-5,-5,-5,-5,-5]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1,rowTableC2,rowTableC3,rowTableC4,rowTableC5,rowTableC6,rowTableC7,rowTableC8,rowTableC9,rowTableC10,rowTableC11].flatten
noncomputable def rows (i : ℕ) : Row 8 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List Clause := [
  scl [-127,-128,-179,-178,-177,-176,-175],
  scl [-127,-128,-179,-178,-177,-176,-201],
  scl [-180,-205,-129,-203,-204,-202,-201],
  scl [-161,-209,-210,-144,-208,-207,-206],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
  scl [226,16,17,18],
  scl [227,19,20],
  scl [228,21],
  scl [229,22,23,24,25,26,27,28,29,30,31],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [233,50,51],
  scl [234,52,53,54,55,56,57,58,59,60,61,62,63],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93],
  scl [239,94,95,96,97,98,99,100,101]
]
noncomputable def baseTableC1 : List Clause := [
  scl [240,102,103,104,105],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-224,-225,-226,-227,-228],
  scl [-224,-225,-226,-227,-230],
  scl [-224,-225,-226,-227,-231],
  scl [-224,-225,-226,-227,-232],
  scl [-224,-225,-226,-227,-233],
  scl [-224,-225,-226,-227,-240],
  scl [-224,-225,-226,-227,-242],
  scl [-224,-225,-227,-228,-229],
  scl [-224,-225,-227,-228,-230],
  scl [-224,-225,-227,-228,-231],
  scl [-224,-225,-227,-228,-232],
  scl [-224,-225,-227,-228,-233],
  scl [-224,-225,-227,-228,-236],
  scl [-224,-225,-227,-228,-237],
  scl [-224,-225,-227,-228,-243],
  scl [-224,-225,-227,-229,-233],
  scl [-224,-225,-227,-229,-240]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-224,-225,-227,-229,-242],
  scl [-224,-225,-227,-230,-233],
  scl [-224,-225,-227,-230,-240],
  scl [-224,-225,-227,-230,-242],
  scl [-224,-225,-227,-231,-233],
  scl [-224,-225,-227,-232,-233],
  scl [-224,-225,-227,-232,-236],
  scl [-224,-225,-227,-232,-240],
  scl [-224,-225,-227,-232,-242],
  scl [-224,-225,-227,-233,-234],
  scl [-224,-225,-227,-233,-236],
  scl [-224,-225,-227,-233,-239],
  scl [-224,-225,-227,-233,-240],
  scl [-224,-225,-227,-233,-242],
  scl [-224,-225,-227,-240,-242],
  scl [-224,-225,-228,-232,-233],
  scl [-224,-225,-228,-232,-237],
  scl [-224,-225,-228,-233,-236],
  scl [-224,-225,-228,-233,-237],
  scl [-224,-226,-227,-228,-230]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-224,-226,-227,-228,-231],
  scl [-224,-226,-227,-228,-232],
  scl [-224,-226,-227,-228,-233],
  scl [-224,-226,-227,-228,-235],
  scl [-224,-226,-227,-228,-236],
  scl [-224,-226,-227,-228,-237],
  scl [-224,-226,-227,-228,-240],
  scl [-224,-226,-227,-229,-233],
  scl [-224,-226,-227,-230,-232],
  scl [-224,-226,-227,-230,-233],
  scl [-224,-226,-227,-231,-232],
  scl [-224,-226,-227,-231,-233],
  scl [-224,-226,-227,-231,-235],
  scl [-224,-226,-227,-232,-233],
  scl [-224,-226,-227,-232,-236],
  scl [-224,-226,-227,-233,-235],
  scl [-224,-226,-227,-233,-236],
  scl [-224,-226,-227,-233,-238],
  scl [-224,-226,-227,-233,-242],
  scl [-224,-226,-228,-232,-237]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-224,-226,-228,-233,-236],
  scl [-224,-226,-228,-233,-237],
  scl [-224,-227,-228,-230,-232],
  scl [-224,-227,-228,-231,-236],
  scl [-224,-227,-228,-232,-236],
  scl [-224,-227,-228,-232,-237],
  scl [-224,-227,-228,-233,-236],
  scl [-224,-227,-228,-233,-237],
  scl [-224,-227,-228,-236,-237],
  scl [-224,-227,-229,-231,-233],
  scl [-224,-227,-229,-232,-236],
  scl [-224,-227,-231,-232,-233],
  scl [-224,-227,-231,-233,-236],
  scl [-224,-227,-231,-233,-238],
  scl [-224,-227,-231,-233,-239],
  scl [-224,-227,-231,-233,-240],
  scl [-224,-227,-232,-233,-236],
  scl [-224,-227,-232,-236,-240],
  scl [-224,-228,-229,-233,-237],
  scl [-224,-228,-230,-232,-237]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-224,-228,-231,-233,-237],
  scl [-224,-228,-232,-233,-236],
  scl [-224,-228,-232,-233,-237],
  scl [-224,-228,-233,-237,-239],
  scl [-225,-226,-227,-228,-229],
  scl [-225,-226,-227,-228,-230],
  scl [-225,-226,-227,-228,-231],
  scl [-225,-226,-227,-228,-232],
  scl [-225,-226,-227,-228,-233],
  scl [-225,-226,-227,-228,-234],
  scl [-225,-226,-227,-228,-235],
  scl [-225,-226,-227,-228,-236],
  scl [-225,-226,-227,-228,-237],
  scl [-225,-226,-227,-228,-240],
  scl [-225,-226,-227,-229,-233],
  scl [-225,-226,-227,-230,-231],
  scl [-225,-226,-227,-230,-232],
  scl [-225,-226,-227,-230,-233],
  scl [-225,-226,-227,-230,-240],
  scl [-225,-226,-227,-231,-232]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-225,-226,-227,-231,-233],
  scl [-225,-226,-227,-231,-240],
  scl [-225,-226,-227,-232,-233],
  scl [-225,-226,-227,-232,-236],
  scl [-225,-226,-227,-232,-240],
  scl [-225,-226,-227,-233,-234],
  scl [-225,-226,-227,-233,-235],
  scl [-225,-226,-227,-233,-236],
  scl [-225,-226,-227,-233,-240],
  scl [-225,-226,-228,-232,-237],
  scl [-225,-226,-228,-233,-236],
  scl [-225,-226,-228,-233,-237],
  scl [-225,-227,-228,-229,-231],
  scl [-225,-227,-228,-229,-232],
  scl [-225,-227,-228,-229,-233],
  scl [-225,-227,-228,-229,-236],
  scl [-225,-227,-228,-229,-237],
  scl [-225,-227,-228,-229,-240],
  scl [-225,-227,-228,-230,-231],
  scl [-225,-227,-228,-230,-232]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-225,-227,-228,-230,-233],
  scl [-225,-227,-228,-230,-234],
  scl [-225,-227,-228,-230,-236],
  scl [-225,-227,-228,-230,-237],
  scl [-225,-227,-228,-230,-240],
  scl [-225,-227,-228,-231,-232],
  scl [-225,-227,-228,-231,-233],
  scl [-225,-227,-228,-231,-236],
  scl [-225,-227,-228,-231,-237],
  scl [-225,-227,-228,-232,-233],
  scl [-225,-227,-228,-232,-236],
  scl [-225,-227,-228,-232,-237],
  scl [-225,-227,-228,-232,-240],
  scl [-225,-227,-228,-233,-234],
  scl [-225,-227,-228,-233,-236],
  scl [-225,-227,-228,-233,-237],
  scl [-225,-227,-228,-234,-237],
  scl [-225,-227,-228,-236,-237],
  scl [-225,-227,-229,-230,-233],
  scl [-225,-227,-229,-231,-233]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-225,-227,-229,-233,-234],
  scl [-225,-227,-229,-233,-240],
  scl [-225,-227,-230,-231,-233],
  scl [-225,-227,-230,-232,-236],
  scl [-225,-227,-230,-232,-240],
  scl [-225,-227,-230,-233,-234],
  scl [-225,-227,-230,-233,-236],
  scl [-225,-227,-230,-233,-240],
  scl [-225,-227,-230,-234,-240],
  scl [-225,-227,-231,-232,-233],
  scl [-225,-227,-231,-233,-234],
  scl [-225,-227,-231,-233,-236],
  scl [-225,-227,-231,-233,-240],
  scl [-225,-227,-232,-233,-236],
  scl [-225,-227,-232,-233,-240],
  scl [-225,-227,-232,-236,-240],
  scl [-225,-227,-233,-234,-236],
  scl [-225,-227,-233,-236,-240],
  scl [-225,-228,-229,-232,-237],
  scl [-225,-228,-229,-233,-236]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-225,-228,-229,-233,-237],
  scl [-225,-228,-230,-232,-237],
  scl [-225,-228,-230,-233,-237],
  scl [-225,-228,-231,-232,-233],
  scl [-225,-228,-231,-232,-237],
  scl [-225,-228,-231,-233,-236],
  scl [-225,-228,-231,-233,-237],
  scl [-225,-228,-232,-233,-236],
  scl [-225,-228,-232,-233,-237],
  scl [-225,-228,-232,-237,-239],
  scl [-225,-228,-232,-237,-240],
  scl [-225,-228,-233,-234,-237],
  scl [-225,-228,-233,-236,-237],
  scl [-225,-228,-233,-236,-240],
  scl [-225,-228,-233,-237,-240],
  scl [-225,-228,-233,-237,-243],
  scl [-226,-227,-228,-229,-231],
  scl [-226,-227,-228,-229,-232],
  scl [-226,-227,-228,-229,-237],
  scl [-226,-227,-228,-230,-231]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-226,-227,-228,-230,-232],
  scl [-226,-227,-228,-230,-233],
  scl [-226,-227,-228,-230,-235],
  scl [-226,-227,-228,-230,-237],
  scl [-226,-227,-228,-230,-240],
  scl [-226,-227,-228,-231,-232],
  scl [-226,-227,-228,-231,-233],
  scl [-226,-227,-228,-231,-236],
  scl [-226,-227,-228,-231,-237],
  scl [-226,-227,-228,-231,-240],
  scl [-226,-227,-228,-232,-233],
  scl [-226,-227,-228,-232,-235],
  scl [-226,-227,-228,-232,-236],
  scl [-226,-227,-228,-232,-237],
  scl [-226,-227,-228,-232,-240],
  scl [-226,-227,-228,-233,-235],
  scl [-226,-227,-228,-233,-236],
  scl [-226,-227,-228,-233,-237],
  scl [-226,-227,-228,-234,-237],
  scl [-226,-227,-228,-235,-236]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-226,-227,-228,-235,-237],
  scl [-226,-227,-228,-235,-240],
  scl [-226,-227,-228,-236,-237],
  scl [-226,-227,-228,-236,-240],
  scl [-226,-227,-228,-236,-242],
  scl [-226,-227,-229,-231,-233],
  scl [-226,-227,-229,-232,-233],
  scl [-226,-227,-229,-233,-235],
  scl [-226,-227,-230,-231,-233],
  scl [-226,-227,-230,-232,-233],
  scl [-226,-227,-230,-232,-240],
  scl [-226,-227,-230,-233,-235],
  scl [-226,-227,-230,-233,-236],
  scl [-226,-227,-231,-232,-233],
  scl [-226,-227,-231,-232,-236],
  scl [-226,-227,-231,-232,-240],
  scl [-226,-227,-231,-233,-235],
  scl [-226,-227,-231,-233,-236],
  scl [-226,-227,-231,-233,-240],
  scl [-226,-227,-231,-235,-240]
]
noncomputable def baseTableC12 : List Clause := [
  scl [-226,-227,-232,-233,-235],
  scl [-226,-227,-232,-233,-236],
  scl [-226,-227,-232,-233,-240],
  scl [-226,-227,-232,-236,-240],
  scl [-226,-227,-233,-235,-236],
  scl [-226,-227,-233,-235,-240],
  scl [-226,-227,-233,-236,-240],
  scl [-226,-228,-229,-232,-237],
  scl [-226,-228,-229,-233,-237],
  scl [-226,-228,-230,-232,-237],
  scl [-226,-228,-230,-233,-236],
  scl [-226,-228,-230,-233,-237],
  scl [-226,-228,-231,-232,-237],
  scl [-226,-228,-231,-233,-236],
  scl [-226,-228,-231,-233,-237],
  scl [-226,-228,-232,-233,-236],
  scl [-226,-228,-232,-233,-237],
  scl [-226,-228,-232,-235,-237],
  scl [-226,-228,-233,-236,-237],
  scl [-226,-228,-233,-237,-239]
]
noncomputable def baseTableC13 : List Clause := [
  scl [-226,-228,-233,-237,-240],
  scl [-226,-228,-233,-237,-242],
  scl [-227,-228,-229,-231,-236],
  scl [-227,-228,-229,-232,-236],
  scl [-227,-228,-229,-232,-237],
  scl [-227,-228,-229,-233,-237],
  scl [-227,-228,-229,-236,-237],
  scl [-227,-228,-230,-232,-236],
  scl [-227,-228,-230,-232,-237],
  scl [-227,-228,-230,-232,-240],
  scl [-227,-228,-230,-233,-237],
  scl [-227,-228,-231,-232,-236],
  scl [-227,-228,-231,-232,-237],
  scl [-227,-228,-231,-233,-236],
  scl [-227,-228,-231,-233,-237],
  scl [-227,-228,-231,-236,-237],
  scl [-227,-228,-232,-233,-236],
  scl [-227,-228,-232,-233,-237],
  scl [-227,-228,-232,-236,-237],
  scl [-227,-228,-232,-236,-240]
]
noncomputable def baseTableC14 : List Clause := [
  scl [-227,-228,-233,-236,-237],
  scl [-227,-228,-233,-237,-239],
  scl [-227,-228,-233,-237,-242],
  scl [-227,-228,-236,-237,-240],
  scl [-227,-228,-236,-237,-242],
  scl [-227,-229,-231,-233,-236],
  scl [-227,-229,-231,-233,-240],
  scl [-227,-229,-232,-233,-236],
  scl [-227,-230,-231,-233,-236],
  scl [-227,-230,-232,-233,-236],
  scl [-227,-231,-232,-233,-236],
  scl [-227,-231,-233,-236,-240],
  scl [-227,-232,-233,-236,-239],
  scl [-227,-232,-233,-236,-240],
  scl [-227,-232,-236,-239,-240],
  scl [-227,-232,-236,-239,-242],
  scl [-228,-229,-231,-233,-237],
  scl [-228,-230,-231,-233,-237],
  scl [-228,-230,-232,-233,-236],
  scl [-228,-230,-232,-233,-237]
]
noncomputable def baseTableC15 : List Clause := [
  scl [-228,-230,-232,-237,-239],
  scl [-228,-231,-232,-233,-236],
  scl [-228,-231,-232,-233,-237],
  scl [-228,-232,-233,-236,-240],
  scl [-228,-232,-233,-237,-239],
  scl [-228,-233,-237,-239,-242],
  scl [1],
  scl [-7],
  scl [-12],
  scl [-19],
  scl [-141]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11,baseTableC12,baseTableC13,baseTableC14,baseTableC15].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [49,46], ⟨0, 0, [(46,1),(49,1)]⟩),
  (scl [2,1], ⟨0, 0, [(1,1),(2,-1)]⟩),
  (scl [21,11], ⟨0, 0, [(11,-1),(21,1)]⟩),
  (scl [21,15], ⟨0, 0, [(15,-1),(21,1)]⟩),
  (scl [21,18], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (scl [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (scl [16,13], ⟨0, 0, [(13,-1),(16,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [-59,1,33], ⟨59, 1, [(1,1),(33,-1)]⟩),
  (scl [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (scl [33,29,16], ⟨0, 0, [(16,-1),(29,1),(33,1)]⟩),
  (scl [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (scl [-60,1,34], ⟨60, 1, [(1,1),(34,-1)]⟩),
  (scl [-55,1,34,21], ⟨55, 1, [(1,-1),(21,1),(34,1)]⟩),
  (scl [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (scl [37,24,16], ⟨0, 0, [(16,1),(24,-1),(37,-1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [-75,47,1], ⟨75, 1, [(1,1),(47,-1)]⟩),
  (scl [128,120,1,32,21], ⟨0, 0, [(21,-1),(32,1),(120,-1)]⟩),
  (scl [-71,1,16], ⟨71, 1, [(1,1),(16,-1)]⟩),
  (scl [-44,128,1,16], ⟨44, 1, [(1,-1),(16,-1),(128,1)]⟩),
  (scl [-12,128,1,37], ⟨12, 1, [(1,-1),(37,-1),(128,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [23,8], ⟨0, 0, [(8,-1),(23,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [22,8], ⟨0, 0, [(8,-1),(22,1)]⟩),
  (scl [36,27], ⟨0, 0, [(27,1),(36,-1)]⟩),
  (scl [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (scl [39,25,8], ⟨0, 0, [(8,-1),(25,1),(39,1)]⟩),
  (scl [35,25,21,8], ⟨0, 0, [(8,-1),(21,1),(25,1),(35,-1)]⟩),
  (scl [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (scl [36,26,8], ⟨0, 0, [(8,-1),(26,1),(36,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [39,26,21], ⟨0, 0, [(21,1),(26,-1),(39,-1)]⟩),
  (scl [35,26], ⟨0, 0, [(26,-1),(35,1)]⟩),
  (scl [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (scl [36,31,21,8], ⟨0, 0, [(8,-1),(21,1),(31,-1),(36,1)]⟩),
  (scl [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (scl [35,31,21], ⟨0, 0, [(21,-1),(31,1),(35,1)]⟩),
  (scl [34,31], ⟨0, 0, [(31,1),(34,1)]⟩),
  (scl [32,29], ⟨0, 0, [(29,1),(32,1)]⟩),
  (scl [38,24,8], ⟨0, 0, [(8,-1),(24,1),(38,1)]⟩),
  (scl [38,28,16,8], ⟨0, 0, [(8,-1),(16,1),(28,-1),(38,1)]⟩),
  (scl [16,9], ⟨0, 0, [(9,-1),(16,1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [16,14], ⟨0, 0, [(14,-1),(16,1)]⟩),
  (scl [48,44,21,16], ⟨0, 0, [(16,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [75,-47,1], ⟨47, 1, [(1,1),(75,-1)]⟩),
  (scl [-65,46,1,16], ⟨65, 1, [(1,-1),(16,1),(46,1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [-77,46,1], ⟨77, 1, [(1,1),(46,-1)]⟩),
  (scl [-78,47,44,1,21,16], ⟨78, 1, [(1,1),(16,-1),(21,1),(44,-1),(47,-1)]⟩),
  (scl [-70,47,1,21,16], ⟨70, 1, [(1,1),(16,-1),(21,1),(47,-1)]⟩),
  (scl [41,17], ⟨0, 0, [(17,-1),(41,1)]⟩),
  (scl [127,44,17], ⟨0, 0, [(17,-1),(44,-1),(127,1)]⟩),
  (scl [127,48,21], ⟨0, 0, [(21,1),(48,1),(127,-1)]⟩),
  (scl [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (scl [17,14], ⟨0, 0, [(14,-1),(17,1)]⟩),
  (scl [17,10], ⟨0, 0, [(10,-1),(17,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [51,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [17,15], ⟨0, 0, [(15,-1),(17,1)]⟩),
  (scl [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩),
  (scl [20,11], ⟨0, 0, [(11,-1),(20,1)]⟩),
  (scl [49,25,13], ⟨0, 0, [(13,1),(25,-1),(49,-1)]⟩),
  (scl [46,25,8], ⟨0, 0, [(25,-1),(46,1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [49,29,17,13], ⟨0, 0, [(13,1),(17,-1),(29,1),(49,-1)]⟩),
  (scl [49,26,8], ⟨0, 0, [(8,1),(26,-1),(49,-1)]⟩),
  (scl [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (scl [37,31,17], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [36,28,20,8], ⟨0, 0, [(8,-1),(20,1),(28,-1),(36,1)]⟩),
  (scl [81,1,18], ⟨0, 0, [(1,1),(18,-1),(81,-1)]⟩),
  (scl [-67,48,1,16], ⟨67, 1, [(1,1),(16,-1),(48,1)]⟩),
  (scl [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [67,41,1], ⟨0, 0, [(1,-1),(41,1),(67,1)]⟩),
  (scl [-70,41,1], ⟨70, 1, [(1,1),(41,-1)]⟩),
  (scl [-66,47,1,16], ⟨66, 1, [(1,-1),(16,1),(47,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [42,18], ⟨0, 0, [(18,-1),(42,1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (scl [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (scl [50,18], ⟨0, 0, [(18,-1),(50,1)]⟩),
  (scl [51,127,18], ⟨0, 0, [(18,-1),(51,-1),(127,1)]⟩),
  (scl [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [72,56,50], ⟨0, 0, [(50,1),(56,1),(72,-1)]⟩),
  (scl [56,67], ⟨0, 0, [(56,1),(67,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [74,62,50,17,13], ⟨0, 0, [(13,1),(17,-1),(50,-1),(62,1),(74,1)]⟩),
  (scl [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (scl [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (scl [37,27,17], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [45,30,17,13], ⟨0, 0, [(13,1),(17,-1),(30,1),(45,-1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (scl [44,36,17,13], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [52,29], ⟨0, 0, [(29,1),(52,1)]⟩),
  (scl [54,29,17], ⟨0, 0, [(17,-1),(29,1),(54,1)]⟩),
  (scl [60,72,29], ⟨0, 0, [(29,1),(60,-1),(72,1)]⟩),
  (scl [63,51,67], ⟨0, 0, [(51,1),(63,1),(67,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [51,35,13], ⟨0, 0, [(13,1),(35,-1),(51,-1)]⟩),
  (scl [13,8,-92], ⟨92, 1, [(8,1),(13,-1)]⟩),
  (scl [44,13,8,-28], ⟨28, 1, [(8,-1),(13,1),(44,1)]⟩),
  (scl [-85,55,8], ⟨85, 1, [(8,1),(55,-1)]⟩),
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩),
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [51,55,-61,17], ⟨61, 1, [(17,1),(51,-1),(55,-1)]⟩),
  (scl [70,25,8], ⟨0, 0, [(8,1),(25,-1),(70,-1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩),
  (scl [54,25], ⟨0, 0, [(25,-1),(54,1)]⟩),
  (scl [52,25,17], ⟨0, 0, [(25,-1),(52,1)]⟩),
  (scl [60,72,25,17], ⟨0, 0, [(17,1),(25,-1),(60,-1),(72,1)]⟩),
  (scl [57,81,17], ⟨0, 0, [(57,1),(81,-1)]⟩),
  (scl [13,10], ⟨0, 0, [(10,-1),(13,1)]⟩),
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [34,30,18,13,8], ⟨0, 0, [(18,-1),(30,1),(34,1)]⟩),
  (scl [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (scl [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (scl [63,1,17], ⟨0, 0, [(1,-1),(17,1),(63,1)]⟩),
  (scl [60,1,29,17], ⟨0, 0, [(1,1),(17,-1),(29,1),(60,-1)]⟩),
  (scl [51,26,13], ⟨0, 0, [(13,1),(26,-1),(51,-1)]⟩),
  (scl [37,25,17], ⟨0, 0, [(17,1),(25,-1),(37,-1)]⟩),
  (scl [65,25,8], ⟨0, 0, [(25,-1),(65,1)]⟩),
  (scl [76,50,1,34,13], ⟨0, 0, [(1,-1),(50,1),(76,1)]⟩),
  (scl [76,50,44,1,17], ⟨0, 0, [(1,-1),(50,1),(76,1)]⟩),
  (scl [14,10], ⟨0, 0, [(10,-1),(14,1)]⟩),
  (scl [18,15], ⟨0, 0, [(15,-1),(18,1)]⟩),
  (scl [16,10], ⟨0, 0, [(10,-1),(16,1)]⟩),
  (scl [22,9], ⟨0, 0, [(9,-1),(22,1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [40,30], ⟨0, 0, [(30,1),(40,1)]⟩),
  (scl [23,9], ⟨0, 0, [(9,-1),(23,1)]⟩),
  (scl [51,26,14], ⟨0, 0, [(14,1),(26,-1),(51,-1)]⟩),
  (scl [32,9], ⟨0, 0, [(9,-1),(32,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [-49,25,9], ⟨49, 1, [(9,1),(25,-1)]⟩),
  (scl [59,9,-163], ⟨163, 1, [(9,1),(59,1)]⟩),
  (scl [24,9], ⟨0, 0, [(9,-1),(24,1)]⟩),
  (scl [34,14], ⟨0, 0, [(14,-1),(34,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [14,11], ⟨0, 0, [(11,-1),(14,1)]⟩),
  (scl [49,25,8], ⟨0, 0, [(8,1),(25,-1),(49,-1)]⟩),
  (scl [72,62,37,25,8], ⟨0, 0, [(8,1),(25,-1),(37,-1),(62,1),(72,-1)]⟩),
  (scl [69,25,8], ⟨0, 0, [(8,1),(25,-1),(69,-1)]⟩),
  (scl [33,14], ⟨0, 0, [(14,-1),(33,1)]⟩),
  (scl [75,81,25,8], ⟨0, 0, [(8,1),(25,-1),(75,-1),(81,1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [81,102,37,8], ⟨0, 0, [(8,-1),(81,1),(102,1)]⟩),
  (scl [64,45], ⟨0, 0, [(45,1),(64,1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [16,15], ⟨0, 0, [(15,-1),(16,1)]⟩),
  (scl [51,98,28], ⟨0, 0, [(28,1),(51,-1),(98,1)]⟩),
  (scl [55,36], ⟨0, 0, [(36,1),(55,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [44,37,28,9,-161], ⟨161, 1, [(9,1),(28,1),(37,1),(44,1)]⟩),
  (scl [51,18,14,-37], ⟨37, 1, [(14,-1),(18,1),(51,1)]⟩),
  (scl [76,1,18], ⟨0, 0, [(1,1),(18,-1),(76,-1)]⟩),
  (scl [127,44,14], ⟨0, 0, [(14,-1),(44,-1),(127,1)]⟩),
  (scl [73,128,14], ⟨0, 0, [(14,-3),(73,1),(128,1)]⟩),
  (scl [73,1,26,8], ⟨0, 0, [(1,1),(8,-1),(26,-1),(73,1)]⟩),
  (scl [77,1,18], ⟨0, 0, [(1,1),(18,-1),(77,-1)]⟩),
  (scl [40,14], ⟨0, 0, [(14,-1),(40,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (scl [39,24,8], ⟨0, 0, [(8,-1),(24,1),(39,1)]⟩),
  (scl [101,14,8], ⟨0, 0, [(8,1),(14,-1),(101,-1)]⟩),
  (scl [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (scl [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (scl [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (scl [51,26,8], ⟨0, 0, [(8,1),(26,-1),(51,-1)]⟩),
  (scl [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩),
  (scl [77,31,8], ⟨0, 0, [(31,1),(77,-1)]⟩),
  (scl [25,10], ⟨0, 0, [(10,-1),(25,1)]⟩),
  (scl [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (scl [51,35,10], ⟨0, 0, [(10,-1),(35,1),(51,1)]⟩),
  (scl [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (scl [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [80,1,18], ⟨0, 0, [(1,1),(18,-1),(80,-1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [104,49,44,1,37,18,14,8], ⟨0, 0, [(1,1),(8,1),(14,-1),(18,-1),(104,-1)]⟩),
  (scl [102,49,44,1,37,18,14,8], ⟨0, 0, [(1,1),(8,1),(14,-2),(18,-1),(102,1)]⟩),
  (scl [-63,1,14], ⟨63, 1, [(1,1),(14,-1)]⟩),
  (scl [49,44,1,37,14,9,-208], ⟨208, 1, [(1,3),(9,3),(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [44,1,9,-144], ⟨144, 1, [(1,1),(9,1),(44,1)]⟩),
  (scl [49,44,1,37,14,9,-207], ⟨207, 1, [(1,3),(9,3),(14,2),(37,2),(44,2),(49,-1)]⟩),
  (scl [49,44,1,37,14,9,-210], ⟨210, 1, [(1,3),(9,3),(14,-1),(37,2),(44,2),(49,-1)]⟩),
  (scl [49,44,1,37,14,-209], ⟨209, 1, [(1,3),(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [44,1,18,9,-206], ⟨206, 1, [(1,1),(9,1),(18,1),(44,1)]⟩),
  (scl [40,18], ⟨0, 0, [(18,-1),(40,1)]⟩),
  (scl [26,24], ⟨0, 0, [(24,1),(26,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [43,26,9], ⟨0, 0, [(9,-1),(26,1),(43,1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [79,1,35,13], ⟨0, 0, [(1,1),(13,-1),(35,-1),(79,1)]⟩),
  (scl [79,1,18], ⟨0, 0, [(1,1),(18,-2),(79,1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [116,51,1,8], ⟨0, 0, [(1,1),(8,-2),(51,1),(116,1)]⟩),
  (scl [51,117,1,8], ⟨0, 0, [(1,1),(8,-1),(51,1),(117,-1)]⟩),
  (scl [51,118,1,34,28,18,8], ⟨0, 0, [(1,1),(8,-1),(28,-1),(51,1),(118,-1)]⟩),
  (scl [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (scl [49,28,17,9], ⟨0, 0, [(9,-1),(17,1),(28,-1),(49,1)]⟩),
  (scl [80,161,49,1,20], ⟨0, 0, [(1,1),(20,-1),(80,-1)]⟩),
  (scl [105,161,49,28,20], ⟨0, 0, [(20,1),(28,1),(49,1),(105,1),(161,-1)]⟩),
  (scl [102,161,49,1,28,20], ⟨0, 0, [(1,1),(20,-1),(49,-1),(102,1),(161,-1)]⟩),
  (scl [103,161,49,1,28,20], ⟨0, 0, [(1,1),(20,-1),(49,-1),(103,-1)]⟩),
  (scl [70,1,14], ⟨0, 0, [(1,1),(14,-1),(70,-1)]⟩),
  (scl [68,1,20], ⟨0, 0, [(1,-1),(20,1),(68,1)]⟩),
  (scl [20,15], ⟨0, 0, [(15,-1),(20,1)]⟩),
  (scl [53,144,1,37,9], ⟨0, 0, [(1,1),(9,-2),(53,1)]⟩),
  (scl [62,1,9], ⟨0, 0, [(1,1),(9,-1),(62,-1)]⟩),
  (scl [163,1], ⟨0, 0, [(1,1),(163,-1)]⟩),
  (scl [42,39,21], ⟨0, 0, [(21,-1),(39,1),(42,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [41,31], ⟨0, 0, [(31,1),(41,1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [32,30], ⟨0, 0, [(30,1),(32,1)]⟩),
  (scl [45,35,21], ⟨0, 0, [(21,1),(35,-1),(45,-1)]⟩),
  (scl [47,45,21], ⟨0, 0, [(21,-1),(45,1),(47,1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,39,21], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [41,34], ⟨0, 0, [(34,-1),(41,1)]⟩),
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [49,35,21], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩),
  (scl [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (scl [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (scl [32,23], ⟨0, 0, [(23,-1),(32,1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [77,47,21], ⟨0, 0, [(21,1),(47,-1),(77,-1)]⟩),
  (scl [72,54,37], ⟨0, 0, [(37,1),(54,1),(72,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (scl [127,105,22,21], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  (scl [92,44,22], ⟨0, 0, [(22,1),(44,1),(92,-1)]⟩),
  (scl [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (scl [49,42,20,17,-141], ⟨141, 1, [(17,1),(20,1),(42,-1),(49,1)]⟩),
  (scl [59,-61,42,20], ⟨61, 1, [(20,-1),(42,1),(59,1)]⟩),
  (scl [42,38,20], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  (scl [37,17,-34], ⟨34, 1, [(17,1),(37,-1)]⟩),
  (scl [49,37,17,-13], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  (scl [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (scl [44,35,20], ⟨0, 0, [(20,1),(35,-1),(44,-1)]⟩),
  (scl [49,44,20,16], ⟨0, 0, [(16,1),(20,-1),(44,1),(49,-1)]⟩),
  (scl [54,-61,47,21,16], ⟨61, 1, [(16,1),(21,-1),(47,1),(54,-1)]⟩),
  (scl [47,34,21,16], ⟨0, 0, [(16,1),(21,-1),(34,-1),(47,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [46,36,21,16], ⟨0, 0, [(36,1),(46,1)]⟩),
  (scl [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [59,81,24,21], ⟨0, 0, [(21,1),(24,-1),(59,-1),(81,1)]⟩),
  (scl [52,81,23,21], ⟨0, 0, [(23,-1),(52,1)]⟩),
  (scl [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (scl [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (scl [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (scl [49,44,37,14,-161], ⟨161, 1, [(14,1),(37,1),(44,1),(49,1)]⟩),
  (scl [42,39,20], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩),
  (scl [32,14], ⟨0, 0, [(14,-1),(32,1)]⟩),
  (scl [41,14], ⟨0, 0, [(14,-1),(41,1)]⟩),
  (scl [46,14], ⟨0, 0, [(14,-1),(46,1)]⟩),
  (scl [51,44,21,13], ⟨0, 0, [(13,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [51,120,44,34,18,13], ⟨0, 0, [(13,1),(18,-1),(120,-1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [28,13,-24], ⟨24, 1, [(13,1),(28,-1)]⟩),
  (scl [-8,44,28,13], ⟨8, 1, [(13,1),(28,-1),(44,1)]⟩),
  (scl [24,13,-28], ⟨28, 1, [(13,1),(24,-1)]⟩),
  (scl [49,31,13], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [51,49,1,20,-160], ⟨160, 1, [(1,2),(20,1),(49,1),(51,1)]⟩),
  (scl [49,1,17,8,-157], ⟨157, 1, [(1,1),(8,1),(17,1),(49,1)]⟩),
  (scl [-62,1,13], ⟨62, 1, [(1,1),(13,-1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [94,49,1], ⟨0, 0, [(49,1),(94,1)]⟩),
  (scl [76,51,1,37,17,13,-160], ⟨160, 1, [(1,3),(13,1),(17,-1),(37,1),(51,1),(76,-1)]⟩),
  (scl [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩),
  (scl [51,39,21,17], ⟨0, 0, [(17,1),(21,-1),(39,1),(51,-1)]⟩),
  (scl [38,17,13,-45], ⟨45, 1, [(13,1),(17,-1),(38,1)]⟩),
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [91,1,17], ⟨0, 0, [(1,1),(17,-1),(91,-1)]⟩),
  (scl [94,1,38,17,13,8], ⟨0, 0, [(1,1),(13,-1),(17,-1),(38,1),(94,1)]⟩),
  (scl [127,99,1,17,13,8], ⟨0, 0, [(1,1),(17,-2),(99,-1),(127,1)]⟩),
  (scl [100,1,17,13,8], ⟨0, 0, [(1,1),(17,-1),(100,-1)]⟩),
  (scl [98,21,17,13,8], ⟨0, 0, [(8,-1),(21,1),(98,1)]⟩),
  (scl [127,102,1,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [105,21,8], ⟨0, 0, [(8,-1),(21,1),(105,1)]⟩),
  (scl [105,97,1,17], ⟨0, 0, [(1,1),(17,-1),(97,-1),(105,1)]⟩),
  (scl [51,39,20,13], ⟨0, 0, [(13,1),(20,-1),(39,1),(51,-1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (scl [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (scl [42,31,21], ⟨0, 0, [(21,-1),(31,1),(42,1)]⟩),
  (scl [29,17,-25], ⟨25, 1, [(17,1),(29,-1)]⟩),
  (scl [127,-8,29], ⟨8, 1, [(29,-1),(127,1)]⟩),
  (scl [25,17,-29], ⟨29, 1, [(17,1),(25,-1)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [73,127,1,17], ⟨0, 0, [(1,1),(17,-3),(73,1),(127,1)]⟩),
  (scl [51,103,1], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (scl [127,1,-128], ⟨128, 1, [(1,1),(127,1)]⟩),
  (scl [127,101,1,17,13,8,-179], ⟨179, 1, [(1,2),(8,1),(13,-1),(17,1),(101,1),(127,2)]⟩),
  (scl [127,1,17,8,-176], ⟨176, 1, [(1,1),(8,1),(17,1),(127,1)]⟩),
  (scl [127,1,8,-178], ⟨178, 1, [(1,1),(8,1),(127,1)]⟩),
  (scl [51,127,1,17,8,-201], ⟨201, 1, [(1,1),(8,1),(17,1),(51,-1),(127,2)]⟩),
  (scl [127,101,1,17,13,8,-177], ⟨177, 1, [(1,2),(8,1),(13,1),(17,1),(101,1),(127,2)]⟩),
  (scl [51,127,119,129,1], ⟨0, 0, [(1,-1),(51,1),(119,-1),(127,-2),(129,1)]⟩),
  (scl [116,51,127,129], ⟨0, 0, [(51,1),(116,1)]⟩),
  (scl [51,127,117,129], ⟨0, 0, [(51,1),(117,-1)]⟩),
  (scl [51,127,118,129], ⟨0, 0, [(51,2),(118,-2),(127,-3),(129,1)]⟩),
  (scl [60,17,8,-159], ⟨159, 1, [(8,1),(17,1),(60,1)]⟩),
  (scl [29,8,-127], ⟨127, 1, [(8,1),(29,1)]⟩),
  (scl [127,13,-38], ⟨38, 1, [(13,-1),(127,1)]⟩),
  (scl [127,81,95,17,13,8], ⟨0, 0, [(13,-1),(17,-1),(81,1),(95,1),(127,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [71,57,51,127], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [76,51,1,30,17,8], ⟨0, 0, [(1,-1),(8,1),(30,1),(51,-1),(76,1)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [51,105,23,13], ⟨0, 0, [(13,-1),(23,1),(51,1),(105,-1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [44,27,20], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [42,30,20], ⟨0, 0, [(20,-1),(30,1),(42,1)]⟩),
  (scl [72,58,17,8], ⟨0, 0, [(8,-1),(17,1),(58,-1),(72,1)]⟩),
  (scl [72,52,17,8], ⟨0, 0, [(8,-1),(52,1)]⟩),
  (scl [72,54,8], ⟨0, 0, [(8,-1),(54,1),(72,1)]⟩),
  (scl [94,1,28,17,13,8], ⟨0, 0, [(1,1),(8,-1),(17,-1),(94,1)]⟩),
  (scl [95,1,28,20], ⟨0, 0, [(1,1),(20,-2),(95,1)]⟩),
  (scl [-72,1,17], ⟨72, 1, [(1,1),(17,-1)]⟩),
  (scl [101,28,17,13,8,-141], ⟨141, 1, [(8,1),(13,-1),(17,1),(28,2),(101,1)]⟩),
  (scl [76,57,13], ⟨0, 0, [(57,1),(76,-1)]⟩),
  (scl [37,28,8,-141], ⟨141, 1, [(8,1),(28,1),(37,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [71,70,51,47,37,28,8], ⟨0, 0, [(8,-1),(37,-1),(47,1),(51,1),(70,1),(71,-1)]⟩),
  (scl [-55,47,1,13], ⟨55, 1, [(1,-1),(13,1),(47,1)]⟩),
  (scl [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (scl [41,25], ⟨0, 0, [(25,-1),(41,1)]⟩),
  (scl [46,25,13], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [51,47,44,34], ⟨0, 0, [(34,-1),(44,-1),(47,1),(51,1)]⟩),
  (scl [51,66,44,1,34,13], ⟨0, 0, [(1,1),(13,-1),(34,-1),(44,-1),(51,1),(66,1)]⟩),
  (scl [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (scl [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (scl [51,27,13], ⟨0, 0, [(27,1),(51,-1)]⟩),
  (scl [65,47,1,21,13], ⟨0, 0, [(1,1),(13,-2),(21,1),(47,-1),(65,1)]⟩),
  (scl [66,47,1,13], ⟨0, 0, [(1,1),(13,-1),(47,-1),(66,1)]⟩),
  (scl [70,47,1,21,13], ⟨0, 0, [(1,1),(13,-1),(21,1),(47,-1),(70,-1)]⟩),
  (scl [68,47,1], ⟨0, 0, [(1,-1),(47,1),(68,1)]⟩),
  (scl [51,69,1,21,13], ⟨0, 0, [(1,1),(13,-2),(21,1),(51,1),(69,-1)]⟩),
  (scl [65,46,1,13], ⟨0, 0, [(1,1),(13,-1),(46,-1),(65,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [66,46,1,21], ⟨0, 0, [(1,-1),(21,1),(46,1),(66,-1)]⟩),
  (scl [70,46,1], ⟨0, 0, [(1,-1),(46,1),(70,1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,35,21], ⟨0, 0, [(21,1),(35,-1),(44,-1)]⟩),
  (scl [44,36,21], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [43,35,13], ⟨0, 0, [(13,-1),(35,1),(43,1)]⟩),
  (scl [68,1,21], ⟨0, 0, [(1,-1),(21,1),(68,1)]⟩),
  (scl [77,41,1], ⟨0, 0, [(1,1),(41,-1),(77,-1)]⟩),
  (scl [73,45,1], ⟨0, 0, [(45,1),(73,1)]⟩),
  (scl [73,42,1,21], ⟨0, 0, [(42,-1),(73,1)]⟩),
  (scl [74,41,1,21], ⟨0, 0, [(1,1),(21,-1),(41,-1),(74,1)]⟩),
  (scl [73,41,1], ⟨0, 0, [(41,-1),(73,1)]⟩),
  (scl [46,36,13], ⟨0, 0, [(13,-1),(36,1),(46,1)]⟩),
  (scl [72,74,50,49,44,1], ⟨0, 0, [(50,-1),(72,1),(74,1)]⟩),
  (scl [68,50,49,44,1], ⟨0, 0, [(1,-1),(50,1),(68,1)]⟩),
  (scl [76,127,50,1,17,13], ⟨0, 0, [(1,-1),(13,-1),(50,1),(76,1),(127,1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [80,48,1], ⟨0, 0, [(48,1),(80,-1)]⟩),
  (scl [79,48,1], ⟨0, 0, [(48,1),(79,1)]⟩),
  (scl [77,1,17], ⟨0, 0, [(1,1),(17,-1),(77,-1)]⟩),
  (scl [80,42,1,17], ⟨0, 0, [(1,1),(42,-1),(80,-1)]⟩),
  (scl [79,42,1,17], ⟨0, 0, [(1,1),(17,-1),(42,-1),(79,1)]⟩),
  (scl [99,47,1,37,23,21], ⟨0, 0, [(21,1),(47,-1),(99,-1)]⟩),
  (scl [72,91,47,44,1,22,21], ⟨0, 0, [(22,2),(44,1),(47,-1),(72,1),(91,-2)]⟩),
  (scl [72,102,85,1], ⟨0, 0, [(1,-1),(72,1),(85,1),(102,1)]⟩),
  (scl [88,44,1], ⟨0, 0, [(44,1),(88,-1)]⟩),
  (scl [72,89,47,44,1,21], ⟨0, 0, [(72,1),(89,-1)]⟩),
  (scl [82,44,1], ⟨0, 0, [(44,1),(82,1)]⟩),
  (scl [72,84,47,44,1,21], ⟨0, 0, [(21,-1),(72,1),(84,1)]⟩),
  (scl [72,90,47,44,1,21], ⟨0, 0, [(21,-1),(44,1),(47,1),(72,1),(90,-2)]⟩),
  (scl [72,116,47,44,1,23], ⟨0, 0, [(1,-1),(23,1),(47,-1),(72,2),(116,1)]⟩),
  (scl [72,117,47,44,1,23], ⟨0, 0, [(23,1),(47,-1),(72,1),(117,-1)]⟩),
  (scl [72,118,47,44,1,23,21], ⟨0, 0, [(21,-1),(23,1),(72,1),(118,-1)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [100,47,1,23,21,13], ⟨0, 0, [(1,1),(13,-2),(21,1),(23,1),(47,-1),(100,-1)]⟩),
  (scl [101,47,23,21,13], ⟨0, 0, [(13,-1),(21,1),(23,1),(47,-1),(101,-1)]⟩),
  (scl [72,83,22], ⟨0, 0, [(22,1),(72,1),(83,1)]⟩),
  (scl [72,88,47,22,21], ⟨0, 0, [(72,1),(88,-1)]⟩),
  (scl [72,85,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(85,-1)]⟩),
  (scl [72,89,22], ⟨0, 0, [(22,1),(72,1),(89,-1)]⟩),
  (scl [72,82,47,22,21], ⟨0, 0, [(22,1),(72,1),(82,1)]⟩),
  (scl [72,84,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(84,1)]⟩),
  (scl [72,93,1,22], ⟨0, 0, [(1,-1),(22,1),(72,1),(93,-1)]⟩),
  (scl [72,86,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(86,-1)]⟩),
  (scl [87,47,22], ⟨0, 0, [(22,-1),(47,1),(87,1)]⟩),
  (scl [90,1,37,22,13], ⟨0, 0, [(1,1),(13,-2),(22,1),(90,-1)]⟩),
  (scl [92,37,22,13], ⟨0, 0, [(13,-1),(22,1),(92,-1)]⟩),
  (scl [80,47,1,17,13], ⟨0, 0, [(1,1),(47,-1),(80,-1)]⟩),
  (scl [17,11], ⟨0, 0, [(11,-1),(17,1)]⟩),
  (scl [127,97,47,178], ⟨0, 0, [(47,1),(97,1),(127,2),(178,-1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [96,47,1], ⟨0, 0, [(1,1),(47,-1),(96,-1)]⟩),
  (scl [116,127,47,17,13,178,179], ⟨0, 0, [(17,-3),(47,-2),(116,2),(127,-2),(179,1)]⟩),
  (scl [127,117,47,17,13,178,179], ⟨0, 0, [(17,-1),(47,-2),(117,-2),(127,-2),(179,1)]⟩),
  (scl [127,118,47,17,13,178,179], ⟨0, 0, [(47,-1),(118,-1),(127,-2),(178,1)]⟩),
  (scl [127,119,47,1,17,13,178,179], ⟨0, 0, [(1,1),(17,-1),(47,1),(119,1),(127,2),(178,-1)]⟩),
  (scl [127,120,47,17,13,178,179], ⟨0, 0, [(13,-1),(17,-1),(47,1),(120,1),(127,1)]⟩),
  (scl [95,47,1], ⟨0, 0, [(47,-1),(95,1)]⟩),
  (scl [47,44,1,21,17,-160], ⟨160, 1, [(1,2),(17,1),(21,1),(44,1),(47,-1)]⟩),
  (scl [-60,47,1,21,13], ⟨60, 1, [(1,1),(13,-1),(21,1),(47,-1)]⟩),
  (scl [119,23,21], ⟨0, 0, [(21,-1),(23,1),(119,-1)]⟩),
  (scl [120,21,13], ⟨0, 0, [(13,-1),(21,1),(120,1)]⟩),
  (scl [102,1,30,21,13], ⟨0, 0, [(1,1),(13,-1),(21,-1),(30,1),(102,1)]⟩),
  (scl [103,1,21], ⟨0, 0, [(1,1),(21,-1),(103,-1)]⟩),
  (scl [80,43,1,17], ⟨0, 0, [(1,1),(17,-1),(43,1),(80,-1)]⟩),
  (scl [48,42,13], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  (scl [-56,48,1,13], ⟨56, 1, [(1,1),(13,-1),(48,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [96,48,1], ⟨0, 0, [(48,1),(96,-1)]⟩),
  (scl [95,48,1], ⟨0, 0, [(48,1),(95,1)]⟩),
  (scl [76,1,35,28,13,8], ⟨0, 0, [(1,1),(8,-1),(13,1),(28,-1),(35,-1),(76,-1)]⟩),
  (scl [80,105,1,28], ⟨0, 0, [(28,1),(80,-1),(105,1)]⟩),
  (scl [80,116,8], ⟨0, 0, [(8,-1),(80,1),(116,1)]⟩),
  (scl [80,117,8], ⟨0, 0, [(80,1),(117,-1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (scl [74,80,17], ⟨0, 0, [(17,-1),(74,1),(80,1)]⟩),
  (scl [98,20,8], ⟨0, 0, [(8,-1),(20,1),(98,1)]⟩),
  (scl [97,1,20], ⟨0, 0, [(1,1),(20,-1),(97,-1)]⟩),
  (scl [101,1,35,20,17,13,8,-175], ⟨175, 1, [(1,2),(8,1),(13,3),(17,1),(20,4),(35,-2),(101,1)]⟩),
  (scl [20,8,-110], ⟨110, 1, [(8,1),(20,-1)]⟩),
  (scl [100,1,35,23,20,17], ⟨0, 0, [(1,1),(20,-1),(100,-1)]⟩),
  (scl [94,1,35,23,20,17,13], ⟨0, 0, [(1,1),(13,-1),(23,1),(35,-2),(94,1)]⟩),
  (scl [80,127,20], ⟨0, 0, [(20,-1),(80,-1),(127,1)]⟩),
  (scl [127,98,23,20,13], ⟨0, 0, [(13,-1),(20,-1),(23,1),(98,-1),(127,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [127,101,23,17,13], ⟨0, 0, [(13,-1),(17,-1),(23,1),(101,-1),(127,1)]⟩),
  (scl [48,26,13], ⟨0, 0, [(13,1),(26,-1),(48,-1)]⟩),
  (scl [127,103,20], ⟨0, 0, [(20,-1),(103,-1),(127,1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [116,127,48,17,13,178], ⟨0, 0, [(17,-3),(48,1),(116,1),(127,-1),(178,1)]⟩),
  (scl [127,118,48,17,13,178], ⟨0, 0, [(13,-1),(48,1),(118,-1),(127,-2),(178,1)]⟩),
  (scl [127,120,48,17,13,178,-175], ⟨175, 1, [(13,1),(17,1),(48,-1),(120,-1),(127,1),(178,2)]⟩),
  (scl [127,120,48,17,13,178,-177], ⟨177, 1, [(13,1),(17,1),(48,1),(120,-1),(127,-1),(178,2)]⟩),
  (scl [48,13,-35], ⟨35, 1, [(13,1),(48,-1)]⟩),
  (scl [127,120,48,17,13,178,-179], ⟨179, 1, [(13,-1),(17,1),(48,1),(120,-1),(127,-1),(178,2)]⟩),
  (scl [127,119,48,17,13,8], ⟨0, 0, [(8,1),(48,1),(119,-1),(127,-1)]⟩),
  (scl [128,95,20], ⟨0, 0, [(20,-3),(95,1),(128,1)]⟩),
  (scl [128,96,20], ⟨0, 0, [(20,-2),(96,-2),(128,1)]⟩),
  (scl [127,20,13,-35], ⟨35, 1, [(13,1),(20,1),(127,-1)]⟩),
  (scl [56,20,17,13,8,-176], ⟨176, 1, [(8,1),(13,1),(17,1),(20,1),(56,1)]⟩),
  (scl [-86,56,127,8], ⟨86, 1, [(8,1),(56,1),(127,-1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [75,35,13], ⟨0, 0, [(13,1),(35,-1),(75,-1)]⟩),
  (scl [72,57], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  (scl [80,55,13], ⟨0, 0, [(13,1),(55,-1),(80,-1)]⟩),
  (scl [127,26,21,17], ⟨0, 0, [(17,1),(21,1),(26,-1),(127,-1)]⟩),
  (scl [50,26,17], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [66,35], ⟨0, 0, [(35,-1),(66,1)]⟩),
  (scl [128,8,-178], ⟨178, 1, [(8,1),(128,1)]⟩),
  (scl [52,13], ⟨0, 0, [(13,-1),(52,1)]⟩),
  (scl [71,55,47], ⟨0, 0, [(47,1),(55,-1),(71,-1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (scl [35,20,13,-127], ⟨127, 1, [(13,1),(20,1),(35,-1)]⟩),
  (scl [51,-78,55,13], ⟨78, 1, [(13,1),(51,-1),(55,-1)]⟩),
  (scl [74,51,34,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(34,-1),(51,1),(74,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [110,55,-59,8], ⟨59, 1, [(8,1),(55,-1),(110,-1)]⟩),
  (scl [63,66,50], ⟨0, 0, [(50,-1),(63,1),(66,1)]⟩),
  (scl [60,74,50,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(50,-1),(60,1),(74,1)]⟩),
  (scl [28,20,13,8,-42], ⟨42, 1, [(8,-1),(13,1),(20,1),(28,-1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (scl [34,30,20], ⟨0, 0, [(20,-1),(30,1),(34,1)]⟩),
  (scl [70,127,55,50], ⟨0, 0, [(50,1),(55,-1),(70,-1)]⟩),
  (scl [105,159,42,34,8,-160], ⟨160, 1, [(8,-1),(34,1),(42,-1),(105,-1),(159,2)]⟩),
  (scl [45,8,-25], ⟨25, 1, [(8,1),(45,-1)]⟩),
  (scl [60,-2,45,8], ⟨2, 1, [(8,1),(45,-1),(60,1)]⟩),
  (scl [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩),
  (scl [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (scl [46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (scl [48,45,20,14], ⟨0, 0, [(14,-1),(20,1),(45,-1),(48,1)]⟩),
  (scl [48,44,20,17], ⟨0, 0, [(17,-1),(20,1),(44,-1),(48,1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [70,62,49], ⟨0, 0, [(49,1),(62,1),(70,-1)]⟩),
  (scl [62,65,49], ⟨0, 0, [(49,1),(62,1),(65,1)]⟩),
  (scl [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (scl [35,31,20], ⟨0, 0, [(20,-1),(31,1),(35,1)]⟩),
  (scl [48,42,17], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  (scl [60,1,33], ⟨0, 0, [(1,-1),(33,1),(60,1)]⟩),
  (scl [71,1,17], ⟨0, 0, [(1,1),(17,-1),(71,-1)]⟩),
  (scl [100,42,1,37,28,20,17,9], ⟨0, 0, [(1,1),(17,-1),(100,-1)]⟩),
  (scl [94,1,37,17,9], ⟨0, 0, [(1,1),(9,-1),(17,-1),(94,1)]⟩),
  (scl [99,1,37,17,9], ⟨0, 0, [(1,1),(17,-1),(99,-1)]⟩),
  (scl [42,20,8,-24], ⟨24, 1, [(8,1),(20,-1),(42,1)]⟩),
  (scl [45,28,20,17,9], ⟨0, 0, [(9,-1),(17,1),(28,-1),(45,1)]⟩),
  (scl [44,36,20], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [49,31,9], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [53,38], ⟨0, 0, [(38,1),(53,1)]⟩),
  (scl [49,30,17,8], ⟨0, 0, [(8,1),(17,-1),(30,1),(49,-1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [49,31,8], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [1,39,20,17,13,8,-201], ⟨201, 1, [(1,1),(8,1),(13,1),(17,1),(20,1),(39,1)]⟩),
  (scl [1,39,17,13,8,-204], ⟨204, 1, [(1,1),(8,1),(13,1),(17,1),(39,1)]⟩),
  (scl [1,39,17,8,-129], ⟨129, 1, [(1,1),(8,1),(17,1),(39,1)]⟩),
  (scl [43,1,39,20,17,13,8,-203], ⟨203, 1, [(1,2),(8,2),(13,1),(17,1),(20,1),(39,1),(43,1)]⟩),
  (scl [43,1,39,20,17,13,8,-202], ⟨202, 1, [(1,2),(8,2),(13,1),(17,3),(20,1),(39,1),(43,1)]⟩),
  (scl [43,1,39,20,17,13,-205], ⟨205, 1, [(1,2),(13,1),(17,1),(20,1),(39,1),(43,1)]⟩),
  (scl [43,8,-26], ⟨26, 1, [(8,1),(43,-1)]⟩),
  (scl [43,39,20,17,13,-180], ⟨180, 1, [(13,1),(17,1),(20,1),(39,1),(43,1)]⟩),
  (scl [127,38,-13], ⟨13, 1, [(38,-1),(127,1)]⟩),
  (scl [127,86,1,20,8,-38], ⟨38, 1, [(1,-1),(8,-1),(20,1),(86,1),(127,1)]⟩),
  (scl [62,127,1,-38], ⟨38, 1, [(1,-1),(62,1),(127,1)]⟩),
  (scl [160,1,-141], ⟨141, 1, [(1,-2),(160,1)]⟩),
  (scl [102,159,20], ⟨0, 0, [(20,-1),(102,1)]⟩),
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩),
  (scl [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [53,30], ⟨0, 0, [(30,1),(53,1)]⟩),
  (scl [45,27,20,17], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [44,26,20], ⟨0, 0, [(20,1),(26,-1),(44,-1)]⟩),
  (scl [53,24], ⟨0, 0, [(24,-1),(53,1)]⟩),
  (scl [33,9], ⟨0, 0, [(9,-1),(33,1)]⟩),
  (scl [45,38,17,9], ⟨0, 0, [(9,-1),(17,1),(38,-1),(45,1)]⟩),
  (scl [69,1,39], ⟨0, 0, [(39,1),(69,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [37,26,20], ⟨0, 0, [(20,1),(26,-1),(37,-1)]⟩),
  (scl [48,29,20,9], ⟨0, 0, [(9,-1),(20,1),(29,-1),(48,1)]⟩),
  (scl [69,1,29,9], ⟨0, 0, [(1,1),(9,-1),(29,1),(69,-1)]⟩),
  (scl [64,9], ⟨0, 0, [(9,-1),(64,1)]⟩),
  (scl [63,51,69,20], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [51,66,14], ⟨0, 0, [(14,-1),(51,1),(66,1)]⟩),
  (scl [49,34,9], ⟨0, 0, [(9,-1),(34,1),(49,1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [72,62,49,38], ⟨0, 0, [(38,1),(49,-1),(62,-1),(72,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [34,10], ⟨0, 0, [(10,-1),(34,1)]⟩),
  (scl [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (scl [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (scl [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (scl [119,20,8], ⟨0, 0, [(8,1),(20,-1),(119,-1)]⟩),
  (scl [127,25,8,-17], ⟨17, 1, [(8,-1),(25,1),(127,1)]⟩),
  (scl [49,23,10], ⟨0, 0, [(10,-1),(23,1)]⟩),
  (scl [127,31,9], ⟨0, 0, [(9,1),(31,1),(127,-1)]⟩),
  (scl [51,44,20,14], ⟨0, 0, [(14,-1),(20,1),(44,-1),(51,1)]⟩),
  (scl [51,30,20,8], ⟨0, 0, [(8,1),(20,-1),(30,1),(51,-1)]⟩),
  (scl [51,66,1,37,25,20,13,8], ⟨0, 0, [(1,1),(13,-1),(20,-1),(66,1)]⟩),
  (scl [69,45,1], ⟨0, 0, [(45,1),(69,-1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [80,1,34,20,13], ⟨0, 0, [(1,1),(20,-1),(80,-1)]⟩),
  (scl [99,44,1,20,13,8], ⟨0, 0, [(1,1),(20,-1),(99,-1)]⟩),
  (scl [103,44,1,34,20,13,8], ⟨0, 0, [(1,1),(20,-1),(103,-1)]⟩),
  (scl [105,44,1,34,20,13,8,-160], ⟨160, 1, [(1,2),(8,-1),(13,2),(20,1),(34,-1),(44,1),(105,1)]⟩),
  (scl [102,44,1,34,20,13,8], ⟨0, 0, [(1,1),(20,-2),(102,1)]⟩),
  (scl [53,34], ⟨0, 0, [(34,-1),(53,1)]⟩),
  (scl [77,1,20], ⟨0, 0, [(1,1),(20,-1),(77,-1)]⟩),
  (scl [73,1,20], ⟨0, 0, [(1,1),(20,-2),(73,1)]⟩),
  (scl [127,128,94,22,20], ⟨0, 0, [(20,-5),(22,1),(94,1),(127,1),(128,1)]⟩),
  (scl [128,100,22,20], ⟨0, 0, [(20,-3),(22,1),(100,-1),(128,1)]⟩),
  (scl [127,101,22,20], ⟨0, 0, [(20,-2),(22,1),(101,-1),(127,1)]⟩),
  (scl [81,1,20], ⟨0, 0, [(1,1),(20,-1),(81,-1)]⟩),
  (scl [100,161,1,24,14], ⟨0, 0, [(1,1),(14,-1),(100,-1)]⟩),
  (scl [95,1,37,20,8], ⟨0, 0, [(1,1),(20,-2),(95,1)]⟩),
  (scl [99,161,1,24,14], ⟨0, 0, [(1,1),(14,-1),(24,1),(99,-1),(161,-1)]⟩),
  (scl [28,14,-25], ⟨25, 1, [(14,1),(28,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [41,38,20], ⟨0, 0, [(20,-1),(38,1),(41,1)]⟩),
  (scl [40,9], ⟨0, 0, [(9,-1),(40,1)]⟩),
  (scl [51,45,20,16], ⟨0, 0, [(16,1),(20,-1),(45,1),(51,-1)]⟩),
  (scl [128,99,20], ⟨0, 0, [(20,-2),(99,-2),(128,1)]⟩),
  (scl [126,127,105,128,34,20,16,178], ⟨0, 0, [(16,1),(20,-1),(126,-1)]⟩),
  (scl [127,128,102,34,20,16,178], ⟨0, 0, [(20,-3),(102,1),(128,1)]⟩),
  (scl [104,1,20], ⟨0, 0, [(1,1),(20,-1),(104,-1)]⟩),
  (scl [121,127,105,1,34,20,16,178], ⟨0, 0, [(1,1),(16,1),(20,-4),(121,1),(127,1)]⟩),
  (scl [124,105,1,34,20,16,178], ⟨0, 0, [(16,1),(20,-1),(124,-1)]⟩),
  (scl [105,1,34,20,16,123,178], ⟨0, 0, [(1,1),(16,1),(20,-2),(123,-1)]⟩),
  (scl [127,105,122,1,34,20,16,178], ⟨0, 0, [(1,1),(16,1),(20,-3),(122,-1),(127,1)]⟩),
  (scl [125,127,34,20], ⟨0, 0, [(20,-2),(34,1),(125,-2),(127,1)]⟩),
  (scl [41,30,20,8], ⟨0, 0, [(20,-1),(30,1),(41,1)]⟩),
  (scl [41,27,8], ⟨0, 0, [(27,1),(41,1)]⟩),
  (scl [24,10], ⟨0, 0, [(10,-1),(24,1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [35,11], ⟨0, 0, [(11,-1),(35,1)]⟩),
  (scl [74,35,13], ⟨0, 0, [(35,-1),(74,1)]⟩),
  (scl [117,45,35,178], ⟨0, 0, [(35,-3),(45,-1),(117,-3),(178,1)]⟩),
  (scl [67,1,35], ⟨0, 0, [(1,1),(35,-1),(67,-1)]⟩),
  (scl [68,50,45,1], ⟨0, 0, [(1,-1),(45,1),(50,1),(68,1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [46,43], ⟨0, 0, [(43,1),(46,1)]⟩),
  (scl [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩),
  (scl [74,81,34,13], ⟨0, 0, [(34,-1),(74,1),(81,1)]⟩),
  (scl [42,11], ⟨0, 0, [(11,-1),(42,1)]⟩),
  (scl [34,11], ⟨0, 0, [(11,-1),(34,1)]⟩),
  (scl [74,68,13,8], ⟨0, 0, [(8,-1),(68,1),(74,1)]⟩),
  (scl [13,11], ⟨0, 0, [(11,-1),(13,1)]⟩),
  (scl [73,35,13], ⟨0, 0, [(35,-1),(73,1)]⟩),
  (scl [66,120,1,34], ⟨0, 0, [(34,-1),(66,1),(120,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [66,118,50,1,34,28,8], ⟨0, 0, [(1,1),(28,-1),(50,-1),(118,-1)]⟩),
  (scl [66,119,50,1,34,28,8], ⟨0, 0, [(1,1),(8,-1),(34,-1),(66,1),(119,1)]⟩),
  (scl [72,46,1,28,13,8], ⟨0, 0, [(1,-1),(46,1),(72,1)]⟩),
  (scl [81,50,1], ⟨0, 0, [(1,-1),(50,1),(81,1)]⟩),
  (scl [74,50,1,34,30], ⟨0, 0, [(1,-1),(30,1),(34,1),(50,1),(74,-1)]⟩),
  (scl [50,26,13], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [-67,42,1], ⟨67, 1, [(1,1),(42,-1)]⟩),
  (scl [51,42,1,34,28,8,-160], ⟨160, 1, [(1,2),(8,1),(28,1),(34,-1),(42,1),(51,1)]⟩),
  (scl [67,1,-42], ⟨42, 1, [(1,1),(67,-1)]⟩),
  (scl [72,51,1,-42], ⟨42, 1, [(1,1),(51,-1),(72,-1)]⟩),
  (scl [72,127,128,46], ⟨0, 0, [(46,1),(72,2),(127,3),(128,-2)]⟩),
  (scl [51,30,21,13], ⟨0, 0, [(13,1),(21,-1),(30,1),(51,-1)]⟩),
  (scl [1,34,24,21,-97], ⟨97, 1, [(1,1),(21,-1),(24,1),(34,-1)]⟩),
  (scl [72,1,34,24,13,8,-160], ⟨160, 1, [(1,3),(8,1),(13,1),(24,-1),(34,-1),(72,-1)]⟩),
  (scl [102,1,24,21,13], ⟨0, 0, [(1,1),(13,-1),(21,-1),(102,1)]⟩),
  (scl [104,1,21], ⟨0, 0, [(1,1),(21,-1),(104,-1)]⟩)
]
noncomputable def conflictTableC38 : List (Clause × Conflict) := [
  (scl [60,67,21,8], ⟨0, 0, [(8,-1),(21,1),(60,-1),(67,1)]⟩),
  (scl [60,99,13], ⟨0, 0, [(60,1),(99,-1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩),
  (scl [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (scl [96,42,1], ⟨0, 0, [(1,1),(42,-1),(96,-1)]⟩),
  (scl [80,-66,17], ⟨66, 1, [(17,1),(80,-1)]⟩),
  (scl [159,1,28,-141], ⟨141, 1, [(1,-1),(28,1),(159,1)]⟩),
  (scl [127,98,47,8], ⟨0, 0, [(8,-2),(47,1),(98,1),(127,1)]⟩),
  (scl [60,71,47,21], ⟨0, 0, [(21,-1),(47,1),(60,1),(71,-1)]⟩),
  (scl [54,65], ⟨0, 0, [(54,-1),(65,1)]⟩),
  (scl [71,54,46], ⟨0, 0, [(46,1),(54,-1),(71,-1)]⟩),
  (scl [73,1,17], ⟨0, 0, [(1,1),(17,-2),(73,1)]⟩),
  (scl [99,1,25,13,8], ⟨0, 0, [(1,1),(25,-1),(99,-1)]⟩),
  (scl [66,1,26,8], ⟨0, 0, [(1,1),(8,-1),(26,-1),(66,1)]⟩),
  (scl [66,43,1], ⟨0, 0, [(43,1),(66,1)]⟩),
  (scl [61,-12,1], ⟨12, 1, [(1,1),(61,-1)]⟩)
]
noncomputable def conflictTableC39 : List (Clause × Conflict) := [
  (scl [-81,1,21], ⟨81, 1, [(1,1),(21,-1)]⟩),
  (scl [-12,55,48,1,16], ⟨12, 1, [(1,1),(16,-1),(48,1),(55,1)]⟩),
  (scl [150,16,-151], ⟨151, 1, [(16,-1),(150,1)]⟩),
  (scl [71,1,-16], ⟨16, 1, [(1,1),(71,-1)]⟩),
  (scl [51,127,105,1,-129], ⟨129, 1, [(1,1),(51,-1),(105,1),(127,2)]⟩),
  (scl [98,48,22], ⟨0, 0, [(22,1),(48,1),(98,-1)]⟩),
  (scl [102,1,28,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [97,1,21,-101], ⟨101, 1, [(1,-1),(21,1),(97,1)]⟩),
  (scl [59,1,-33], ⟨33, 1, [(1,1),(59,-1)]⟩),
  (scl [58,1,-32], ⟨32, 1, [(1,1),(58,-1)]⟩),
  (scl [75,1,21,16,-41], ⟨41, 1, [(1,1),(16,1),(21,-1),(75,-1)]⟩),
  (scl [44,1,16,-128], ⟨128, 1, [(1,1),(16,1),(44,1)]⟩),
  (scl [53,1,25], ⟨0, 0, [(25,-1),(53,1)]⟩),
  (scl [52,1,30,16], ⟨0, 0, [(30,1),(52,1)]⟩),
  (scl [78,1,-19], ⟨19, 1, [(1,1),(78,-1)]⟩),
  (scl [92,22,16], ⟨0, 0, [(16,-1),(22,1),(92,-1)]⟩)
]
noncomputable def conflictTableC40 : List (Clause × Conflict) := [
  (scl [-78,92,1,34,29], ⟨78, 1, [(1,1),(29,-1),(34,-1),(92,-1)]⟩),
  (scl [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (scl [105,21,16,-92], ⟨92, 1, [(16,-1),(21,1),(105,1)]⟩),
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (scl [54,-61,49,16], ⟨61, 1, [(16,1),(49,-1),(54,-1)]⟩),
  (scl [51,1,21,-128], ⟨128, 1, [(1,1),(21,1),(51,1)]⟩),
  (scl [77,1,-46], ⟨46, 1, [(1,1),(77,-1)]⟩),
  (scl [-70,49,1,16], ⟨70, 1, [(1,1),(16,-1),(49,1)]⟩),
  (scl [51,-78,49,1,21], ⟨78, 1, [(1,1),(21,-1),(49,1),(51,-1)]⟩),
  (scl [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (scl [102,1,22,21], ⟨0, 0, [(21,-1),(22,1),(102,1)]⟩),
  (scl [99,92,41,1,16], ⟨0, 0, [(1,1),(41,-1),(99,-1)]⟩),
  (scl [128,92,1,25,16], ⟨0, 0, [(1,1),(16,2),(25,-1),(92,1),(128,-1)]⟩),
  (scl [117,92,1,32,28,21,16], ⟨0, 0, [(21,-1),(32,1),(117,-1)]⟩),
  (scl [92,118,1,32,28,21,16], ⟨0, 0, [(21,-1),(32,1),(118,-1)]⟩),
  (scl [116,92,1,32,28,21,16], ⟨0, 0, [(21,-1),(32,1),(116,1)]⟩)
]
noncomputable def conflictTableC41 : List (Clause × Conflict) := [
  (scl [92,119,32,28,21,16], ⟨0, 0, [(21,-1),(32,1),(119,-1)]⟩),
  (scl [92,120,32,28,21,16], ⟨0, 0, [(21,-1),(32,1),(120,-1)]⟩),
  (scl [92,-61,1,37,28,16], ⟨61, 1, [(1,1),(16,-1),(28,-1),(37,1),(92,-1)]⟩),
  (scl [101,41,16,-28], ⟨28, 1, [(16,1),(41,-1),(101,-1)]⟩),
  (scl [100,92,120,41,1,37,21,16], ⟨0, 0, [(16,2),(21,-1),(37,-1),(41,-1),(92,1),(100,-1),(120,-1)]⟩),
  (scl [117,100,92,41,1,37,21,16], ⟨0, 0, [(1,3),(21,-1),(37,-1),(41,-2),(100,-2),(117,-1)]⟩),
  (scl [100,92,118,41,1,37,21,16], ⟨0, 0, [(16,2),(21,-1),(37,-1),(41,-1),(92,1),(100,-1),(118,-1)]⟩),
  (scl [116,100,92,41,1,37,21,16], ⟨0, 0, [(16,2),(21,-1),(37,-1),(41,-2),(100,-2),(116,1)]⟩),
  (scl [98,37,23,21], ⟨0, 0, [(21,1),(23,-1),(37,-1),(98,1)]⟩),
  (scl [102,100,41,1,37,23,21,16], ⟨0, 0, [(1,1),(21,-1),(41,-1),(100,-1),(102,1)]⟩),
  (scl [41,26,21], ⟨0, 0, [(26,-1),(41,1)]⟩),
  (scl [73,43,1,21,16], ⟨0, 0, [(43,1),(73,1)]⟩),
  (scl [52,1,38,16], ⟨0, 0, [(38,1),(52,1)]⟩),
  (scl [73,1,34,16], ⟨0, 0, [(34,-1),(73,1)]⟩),
  (scl [55,46,1,21,16], ⟨0, 0, [(1,-1),(21,1),(46,1),(55,-1)]⟩),
  (scl [52,128,178], ⟨0, 0, [(52,1),(128,4),(178,-3)]⟩)
]
noncomputable def conflictTableC42 : List (Clause × Conflict) := [
  (scl [53,128,16,178], ⟨0, 0, [(16,-1),(53,1),(128,3),(178,-2)]⟩),
  (scl [128,102,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (scl [128,120,1,21,16,-33], ⟨33, 1, [(1,1),(16,1),(21,1),(120,1),(128,-1)]⟩),
  (scl [128,-7,1,28], ⟨7, 1, [(1,-1),(28,-1),(128,1)]⟩),
  (scl [128,117,1,32,21], ⟨0, 0, [(21,-1),(32,1),(117,-1)]⟩),
  (scl [128,118,1,32,22,21], ⟨0, 0, [(21,-1),(22,1),(32,1),(118,-1)]⟩),
  (scl [116,128,1,32,22,21], ⟨0, 0, [(21,-1),(22,1),(32,1),(116,1)]⟩),
  (scl [128,119,1,32,22,21], ⟨0, 0, [(21,-1),(22,1),(32,1),(119,-1)]⟩),
  (scl [127,138,32,16,-150], ⟨150, 1, [(16,1),(32,1),(127,1),(138,1)]⟩),
  (scl [49,25,16], ⟨0, 0, [(16,1),(25,-1),(49,-1)]⟩),
  (scl [49,31,16], ⟨0, 0, [(31,1),(49,-1)]⟩),
  (scl [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (scl [42,34,21,8], ⟨0, 0, [(8,-1),(21,1),(34,1),(42,-1)]⟩),
  (scl [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (scl [46,25,16], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (scl [47,25,21,16], ⟨0, 0, [(16,1),(21,-1),(25,-1),(47,1)]⟩)
]
noncomputable def conflictTableC43 : List (Clause × Conflict) := [
  (scl [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (scl [44,26,21], ⟨0, 0, [(21,1),(26,-1),(44,-1)]⟩),
  (scl [42,33,21,8], ⟨0, 0, [(8,-1),(21,1),(33,1),(42,-1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (scl [51,44,21,9], ⟨0, 0, [(9,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [60,75,21,9], ⟨0, 0, [(9,-1),(21,1),(60,-1),(75,1)]⟩),
  (scl [-71,47,41,1,21], ⟨71, 1, [(1,1),(21,-1),(41,-1),(47,1)]⟩),
  (scl [48,44,21,14], ⟨0, 0, [(14,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [51,47,14], ⟨0, 0, [(14,-1),(47,1),(51,1)]⟩),
  (scl [51,45,21,14], ⟨0, 0, [(14,-1),(21,1),(45,-1),(51,1)]⟩),
  (scl [-44,51,65,46,1,21], ⟨44, 1, [(1,-1),(21,1),(46,1),(51,1),(65,-1)]⟩),
  (scl [70,54,8], ⟨0, 0, [(8,-1),(54,1),(70,1)]⟩),
  (scl [45,26,21], ⟨0, 0, [(21,1),(26,-1),(45,-1)]⟩),
  (scl [48,36], ⟨0, 0, [(36,1),(48,-1)]⟩),
  (scl [49,36,21], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (scl [54,67,21,8], ⟨0, 0, [(8,-2),(21,1),(54,1),(67,1)]⟩)
]
noncomputable def conflictTableC44 : List (Clause × Conflict) := [
  (scl [49,27,21], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [49,26,21], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩),
  (scl [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (scl [38,26,21], ⟨0, 0, [(21,1),(26,-1),(38,-1)]⟩),
  (scl [75,-49,1,21], ⟨49, 1, [(1,-1),(21,1),(75,1)]⟩),
  (scl [128,44,1,33,-37], ⟨37, 1, [(1,-1),(33,-1),(44,-1),(128,1)]⟩),
  (scl [40,25], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (scl [40,31], ⟨0, 0, [(31,1),(40,1)]⟩),
  (scl [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (scl [40,10], ⟨0, 0, [(10,-1),(40,1)]⟩),
  (scl [33,10], ⟨0, 0, [(10,-1),(33,1)]⟩),
  (scl [55,1,29,21,17], ⟨0, 0, [(1,1),(17,-1),(21,-1),(29,1),(55,1)]⟩),
  (scl [74,1,21,-46], ⟨46, 1, [(1,1),(21,-1),(74,1)]⟩),
  (scl [69,49,1,37,14], ⟨0, 0, [(1,1),(14,-1),(69,-1)]⟩),
  (scl [66,161,1,37,21,14], ⟨0, 0, [(1,1),(14,-1),(21,-1),(66,1)]⟩),
  (scl [105,161,49,21,14,9], ⟨0, 0, [(9,-1),(21,1),(105,1)]⟩)
]
noncomputable def conflictTableC45 : List (Clause × Conflict) := [
  (scl [57,1,37,21], ⟨0, 0, [(1,-1),(21,1),(57,1)]⟩),
  (scl [53,49,44,1,37,28,10], ⟨0, 0, [(10,-1),(28,-1),(37,3),(44,3),(49,-1),(53,4)]⟩),
  (scl [62,49,44,1,37,28,10], ⟨0, 0, [(1,1),(10,-1),(62,-1)]⟩),
  (scl [60,49,44,1,37,28,10], ⟨0, 0, [(1,1),(10,-1),(49,1),(60,-1)]⟩),
  (scl [55,49,44,1,37,28,21,10], ⟨0, 0, [(1,1),(10,-1),(21,-1),(55,1)]⟩),
  (scl [55,144,49,44,1,21], ⟨0, 0, [(1,2),(21,-1),(44,1),(49,1),(55,1),(144,-1)]⟩),
  (scl [54,49,44,1,37,28,10], ⟨0, 0, [(1,1),(10,-2),(54,1)]⟩),
  (scl [63,49,44,1,37,28,10], ⟨0, 0, [(1,1),(10,-1),(63,-1)]⟩),
  (scl [56,161,46,44,1,37,21], ⟨0, 0, [(1,-1),(21,1),(46,1),(56,1),(161,-1)]⟩),
  (scl [55,161,46,44,1,37,21], ⟨0, 0, [(1,-1),(21,1),(46,1),(55,-1)]⟩),
  (scl [81,1,-21], ⟨21, 1, [(1,1),(81,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [126,127,50,16], ⟨0, 0, [(16,-1),(50,1),(126,1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [66,48,17], ⟨0, 0, [(17,-1),(48,1),(66,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩)
]
noncomputable def conflictTableC46 : List (Clause × Conflict) := [
  (scl [51,47,38,25], ⟨0, 0, [(25,-1),(38,-1),(47,1),(51,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [104,50,1,29], ⟨0, 0, [(1,-1),(29,1),(50,1),(104,1)]⟩),
  (scl [105,50,29], ⟨0, 0, [(29,1),(50,1),(105,1)]⟩),
  (scl [80,127,128,151,16,123], ⟨0, 0, [(80,1),(123,-1),(127,-1),(128,-1),(151,1)]⟩),
  (scl [80,124,128,151,16], ⟨0, 0, [(80,1),(124,-1),(128,-2),(151,1)]⟩),
  (scl [80,122,128,151,16], ⟨0, 0, [(80,1),(122,-1),(128,-1),(151,1)]⟩),
  (scl [80,121,128,151,16], ⟨0, 0, [(80,1),(121,1),(128,-1),(151,1)]⟩),
  (scl [80,125,127,128,32,16], ⟨0, 0, [(16,1),(32,1),(80,1),(125,-1),(128,-1)]⟩),
  (scl [128,1,22,-138], ⟨138, 1, [(1,-1),(22,1),(128,2)]⟩),
  (scl [128,1,-127], ⟨127, 1, [(1,-1),(128,1)]⟩),
  (scl [80,102], ⟨0, 0, [(80,1),(102,1)]⟩),
  (scl [80,103], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (scl [44,8,-24], ⟨24, 1, [(8,1),(44,-1)]⟩),
  (scl [77,63,44,37], ⟨0, 0, [(63,1),(77,-1)]⟩),
  (scl [60,77,44,37], ⟨0, 0, [(60,1),(77,-1)]⟩)
]
noncomputable def conflictTableC47 : List (Clause × Conflict) := [
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [63,68,50,37], ⟨0, 0, [(37,1),(50,1),(63,-1),(68,1)]⟩),
  (scl [50,26,10], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [49,22,10], ⟨0, 0, [(10,-1),(22,1)]⟩),
  (scl [50,15], ⟨0, 0, [(15,-1),(50,1)]⟩),
  (scl [64,49,1,14], ⟨0, 0, [(1,1),(14,-2),(64,1)]⟩),
  (scl [46,10], ⟨0, 0, [(10,-1),(46,1)]⟩),
  (scl [46,15], ⟨0, 0, [(15,-1),(46,1)]⟩),
  (scl [47,15], ⟨0, 0, [(15,-1),(47,1)]⟩),
  (scl [49,26,9], ⟨0, 0, [(9,1),(26,-1),(49,-1)]⟩),
  (scl [66,37,15], ⟨0, 0, [(15,-1),(66,1)]⟩),
  (scl [51,49,32,15], ⟨0, 0, [(15,-1),(32,1)]⟩),
  (scl [74,51,14], ⟨0, 0, [(14,-1),(51,1),(74,1)]⟩),
  (scl [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (scl [49,28,9,-14], ⟨14, 1, [(9,1),(28,1),(49,-1)]⟩),
  (scl [16,11], ⟨0, 0, [(11,-1),(16,1)]⟩)
]
noncomputable def conflictTableC48 : List (Clause × Conflict) := [
  (scl [36,28,16,8], ⟨0, 0, [(8,-1),(16,1),(28,-1),(36,1)]⟩),
  (scl [46,36,16], ⟨0, 0, [(36,1),(46,1)]⟩),
  (scl [50,26,16,8], ⟨0, 0, [(8,-1),(16,1),(26,-1),(50,1)]⟩),
  (scl [80,127,-50,128], ⟨50, 1, [(80,-1),(127,-1),(128,1)]⟩),
  (scl [59,-2,44,8], ⟨2, 1, [(8,1),(44,-1),(59,1)]⟩),
  (scl [48,45,21,17], ⟨0, 0, [(17,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [48,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(48,1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [40,34], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [75,80,161,49], ⟨0, 0, [(75,1),(80,-1)]⟩),
  (scl [25,14,-28], ⟨28, 1, [(14,1),(25,-1)]⟩),
  (scl [73,48,21], ⟨0, 0, [(48,1),(73,1)]⟩),
  (scl [48,45,21,14], ⟨0, 0, [(14,-1),(21,1),(45,-1),(48,1)]⟩),
  (scl [48,42,14], ⟨0, 0, [(14,-1),(42,1),(48,1)]⟩),
  (scl [37,18,-35], ⟨35, 1, [(18,1),(37,-1)]⟩)
]
noncomputable def conflictTableC49 : List (Clause × Conflict) := [
  (scl [35,15], ⟨0, 0, [(15,-1),(35,1)]⟩),
  (scl [42,15], ⟨0, 0, [(15,-1),(42,1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (scl [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (scl [55,50,49,44,1,37,28,10], ⟨0, 0, [(1,1),(10,-1),(50,-1),(55,1)]⟩),
  (scl [51,10,-26], ⟨26, 1, [(10,1),(51,-1)]⟩),
  (scl [48,35,14], ⟨0, 0, [(14,-1),(35,1),(48,1)]⟩),
  (scl [80,35,14], ⟨0, 0, [(14,1),(35,-1),(80,-1)]⟩),
  (scl [34,15], ⟨0, 0, [(15,-1),(34,1)]⟩),
  (scl [76,157,42,1,33,28,8], ⟨0, 0, [(1,1),(8,-1),(33,1),(42,-1),(76,-1)]⟩),
  (scl [157,159,38,28], ⟨0, 0, [(28,-1),(38,2),(157,2),(159,-3)]⟩),
  (scl [51,47,41,38], ⟨0, 0, [(38,1),(41,1),(47,-1),(51,-1)]⟩),
  (scl [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (scl [54,161,144,46,44,1,28], ⟨0, 0, [(1,2),(44,1),(46,-1),(54,1),(144,-1)]⟩),
  (scl [55,144,50,46,44,1,28], ⟨0, 0, [(1,-1),(46,1),(50,1),(55,-1)]⟩),
  (scl [56,144,50,46,44,1,28], ⟨0, 0, [(46,1),(50,1),(56,1),(144,-1)]⟩)
]
noncomputable def conflictTableC50 : List (Clause × Conflict) := [
  (scl [57,161,144,50,46,44,1,28], ⟨0, 0, [(1,-1),(46,1),(50,1),(57,1),(161,-1)]⟩),
  (scl [76,51,144,1,14,9], ⟨0, 0, [(1,2),(9,1),(14,-1),(51,1),(76,-1),(144,-1)]⟩),
  (scl [51,42,14], ⟨0, 0, [(14,-1),(42,1),(51,1)]⟩),
  (scl [50,28,11], ⟨0, 0, [(11,-1),(50,1)]⟩),
  (scl [74,50,41,1,16,-128], ⟨128, 1, [(1,2),(16,1),(41,-1),(50,-1),(74,1)]⟩),
  (scl [66,47,1,17], ⟨0, 0, [(1,1),(17,-1),(47,-1),(66,1)]⟩),
  (scl [33,15], ⟨0, 0, [(15,-1),(33,1)]⟩),
  (scl [32,24], ⟨0, 0, [(24,-1),(32,1)]⟩),
  (scl [50,49,27,16], ⟨0, 0, [(27,1),(50,1)]⟩),
  (scl [46,27,16], ⟨0, 0, [(27,1),(46,1)]⟩),
  (scl [49,26,16], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (scl [46,26,16], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [32,26,16], ⟨0, 0, [(26,-1),(32,1)]⟩),
  (scl [70,74,80,1,16,-127], ⟨127, 1, [(1,-1),(16,1),(70,1),(74,1),(80,1)]⟩),
  (scl [74,1,15], ⟨0, 0, [(1,1),(15,-2),(74,1)]⟩),
  (scl [74,80,14], ⟨0, 0, [(14,-1),(74,1),(80,1)]⟩)
]
noncomputable def conflictTableC51 : List (Clause × Conflict) := [
  (scl [49,48], ⟨0, 0, [(48,1),(49,-1)]⟩),
  (scl [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (scl [105,35,24], ⟨0, 0, [(24,1),(35,-1),(105,-1)]⟩),
  (scl [48,35,9], ⟨0, 0, [(9,-1),(35,1),(48,1)]⟩),
  (scl [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (scl [101,17,9], ⟨0, 0, [(9,-1),(17,1),(101,1)]⟩),
  (scl [57,50,49,44,1], ⟨0, 0, [(1,-1),(50,1),(57,1)]⟩),
  (scl [40,26,8], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (scl [46,26,9], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (scl [47,44,26], ⟨0, 0, [(26,-1),(47,1)]⟩),
  (scl [33,11], ⟨0, 0, [(11,-1),(33,1)]⟩),
  (scl [24,11], ⟨0, 0, [(11,-1),(24,1)]⟩),
  (scl [72,62,46,37], ⟨0, 0, [(37,1),(46,1),(62,-1),(72,1)]⟩),
  (scl [62,65,46,1,37,24,8], ⟨0, 0, [(46,-1),(62,1),(65,1)]⟩),
  (scl [68,50,46,1,24,8], ⟨0, 0, [(1,-1),(8,-1),(46,1),(50,1),(68,1)]⟩),
  (scl [66,50,46,1,24,8], ⟨0, 0, [(1,-1),(46,1),(50,1),(66,-1)]⟩)
]
noncomputable def conflictTableC52 : List (Clause × Conflict) := [
  (scl [57,50,46,1,37,24,8], ⟨0, 0, [(1,-1),(8,-1),(46,1),(50,1),(57,1)]⟩),
  (scl [55,50,46,1,37,24,8], ⟨0, 0, [(1,-1),(46,1),(50,1),(55,-1)]⟩),
  (scl [50,46,37,11], ⟨0, 0, [(11,-1),(46,1),(50,1)]⟩),
  (scl [50,46,32,11], ⟨0, 0, [(11,-1),(32,1),(46,1),(50,1)]⟩),
  (scl [26,11], ⟨0, 0, [(11,-1),(26,1)]⟩),
  (scl [50,49,37,11], ⟨0, 0, [(11,-1),(50,1)]⟩),
  (scl [50,49,32,11], ⟨0, 0, [(11,-1),(32,1),(50,1)]⟩),
  (scl [51,49,42,30,8], ⟨0, 0, [(8,1),(30,1),(42,-1),(49,-1),(51,-1)]⟩),
  (scl [65,55,50,49,1,37,24,8], ⟨0, 0, [(1,-1),(50,2),(55,-2),(65,1)]⟩),
  (scl [70,55,50,49,1,37,24,8], ⟨0, 0, [(1,1),(24,-1),(37,-1),(49,1),(70,-1)]⟩),
  (scl [74,50,44,1,37,25,9], ⟨0, 0, [(1,1),(25,-1),(44,-1),(50,-1),(74,1)]⟩),
  (scl [44,32,10], ⟨0, 0, [(10,-1),(32,1)]⟩),
  (scl [51,40,15], ⟨0, 0, [(15,-1),(40,1)]⟩),
  (scl [51,53,49,15], ⟨0, 0, [(15,-1),(53,1)]⟩),
  (scl [51,56,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-1),(56,-1)]⟩),
  (scl [51,65,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-2),(65,1)]⟩)
]
noncomputable def conflictTableC53 : List (Clause × Conflict) := [
  (scl [63,51,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-1),(63,-1)]⟩),
  (scl [51,54,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-2),(54,1)]⟩),
  (scl [62,51,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-1),(62,-1)]⟩),
  (scl [60,51,49,44,1,37,15], ⟨0, 0, [(1,1),(15,-1),(60,-1)]⟩),
  (scl [51,55,49,44,37,15], ⟨0, 0, [(15,-1),(55,1)]⟩),
  (scl [102,97,49], ⟨0, 0, [(97,1),(102,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [60,71,49], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [51,161,49,44,-18], ⟨18, 1, [(44,-1),(49,-1),(51,-1),(161,1)]⟩),
  (scl [49,27,9], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (scl [76,51,68,49,1,24,8], ⟨0, 0, [(68,1),(76,-1)]⟩),
  (scl [65,14], ⟨0, 0, [(14,-1),(65,1)]⟩),
  (scl [30,9,-127], ⟨127, 1, [(9,1),(30,1)]⟩),
  (scl [50,26,14], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (scl [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩),
  (scl [74,80,45,38,8], ⟨0, 0, [(8,-1),(38,-1),(45,1),(74,1),(80,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38,conflictTableC39,conflictTableC40,conflictTableC41,conflictTableC42,conflictTableC43,conflictTableC44,conflictTableC45,conflictTableC46,conflictTableC47,conflictTableC48,conflictTableC49,conflictTableC50,conflictTableC51,conflictTableC52,conflictTableC53].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-2],[307,313]),
  (scl [59,-33],[307,320]),
  (scl [60,-34],[307,324]),
  (scl [55,-34,-21],[307,325]),
  (scl [75,-47],[307,328]),
  (scl [-128,-120,-32,-21],[307,329]),
  (scl [71,-16],[307,330]),
  (scl [44,-128,-16],[307,331]),
  (scl [-128,-37],[309,307,332]),
  (scl [-75,47],[307,358]),
  (scl [65,-46,-16],[307,359]),
  (scl [77,-46],[307,360]),
  (scl [78,-47,-44,-21,-16],[307,361]),
  (scl [70,-47,-21,-16],[307,362]),
  (scl [-81,-18],[307,381]),
  (scl [67,-48,-16],[307,382]),
  (scl [-67,-41],[307,387]),
  (scl [70,-41],[307,388]),
  (scl [66,-47,-16],[307,389]),
  (scl [-63,-17],[307,445]),
  (scl [-60,-29,-17],[307,446]),
  (scl [-76,-50,-34,-13],[307,450]),
  (scl [-76,-50,-44,-17],[307,451]),
  (scl [-76,-18],[307,482]),
  (scl [-73,-26,-8],[307,485]),
  (scl [-77,-18],[307,486]),
  (scl [-80,-18],[307,503]),
  (scl [-104,-49,-44,-37,-18,-14,-8],[307,504])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-102,-49,-44,-37,-18,-14,-8],[307,505]),
  (scl [63,-14],[307,506]),
  (scl [-49,-44,-37,-14,-9,208],[307,507]),
  (scl [-44,-9,144],[307,508]),
  (scl [-49,-44,-37,-14,-9,207],[307,509]),
  (scl [-49,-44,-37,-14,-9,210],[307,510]),
  (scl [-49,-44,-37,-14,209],[307,511]),
  (scl [-44,-18,-9,206],[307,512]),
  (scl [-79,-35,-13],[307,518]),
  (scl [-79,-18],[307,519]),
  (scl [-116,-51,-8],[307,520]),
  (scl [-51,-117,-8],[307,521]),
  (scl [-51,-118,-34,-28,-18,-8],[307,522]),
  (scl [-80,-161,-49,-20],[307,525]),
  (scl [-102,-161,-49,-28,-20],[307,527]),
  (scl [-103,-161,-49,-28,-20],[307,528]),
  (scl [-70,-14],[307,529]),
  (scl [-68,-20],[307,530]),
  (scl [-53,-144,-37,-9],[307,532]),
  (scl [-62,-9],[307,533]),
  (scl [-163],[307,534]),
  (scl [-49,-42,-20,-17],[311,558]),
  (scl [-44,-37,-13],[311,584]),
  (scl [-51,-49,-20,160],[307,589]),
  (scl [-49,-17,-8,157],[307,590]),
  (scl [62,-13],[307,591]),
  (scl [-94,-49],[307,593]),
  (scl [-76,-51,-37,-17,-13,160],[307,594])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-91,-17],[307,600]),
  (scl [-94,-38,-17,-13,-8],[307,601]),
  (scl [-127,-99,-17,-13,-8],[307,602]),
  (scl [-100,-17,-13,-8],[307,603]),
  (scl [-127,-102,-21],[307,605]),
  (scl [-105,-97,-17],[307,607]),
  (scl [-73,-127,-17],[307,616]),
  (scl [-51,-103],[307,617]),
  (scl [-127,128],[307,618]),
  (scl [-127,-101,-17,-13,-8,179],[307,619]),
  (scl [-127,-17,-8,176],[307,620]),
  (scl [-127,-8,178],[307,621]),
  (scl [-51,-127,-17,-8,201],[307,622]),
  (scl [-127,-101,-17,-13,-8,177],[307,623]),
  (scl [-51,-127,-119,-129],[307,624]),
  (scl [-76,-51,-30,-17,-8],[307,633]),
  (scl [-94,-28,-17,-13,-8],[307,642]),
  (scl [-95,-28,-20],[307,643]),
  (scl [72,-17],[307,644]),
  (scl [-101,-28,-17,-13,-8],[311,645]),
  (scl [-37,-28,-8],[311,647]),
  (scl [55,-47,-13],[307,649]),
  (scl [-51,-66,-44,-34,-13],[307,654]),
  (scl [-65,-47,-21,-13],[307,658]),
  (scl [-66,-47,-13],[307,659]),
  (scl [-70,-47,-21,-13],[307,660]),
  (scl [-68,-47],[307,661]),
  (scl [-51,-69,-21,-13],[307,662])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-65,-46,-13],[307,663]),
  (scl [-66,-46,-21],[307,664]),
  (scl [-70,-46],[307,665]),
  (scl [-68,-21],[307,670]),
  (scl [-77,-41],[307,671]),
  (scl [-73,-45],[307,672]),
  (scl [-73,-42,-21],[307,673]),
  (scl [-74,-41,-21],[307,674]),
  (scl [-73,-41],[307,675]),
  (scl [-72,-74,-50,-49,-44],[307,677]),
  (scl [-68,-50,-49,-44],[307,678]),
  (scl [-76,-127,-50,-17,-13],[307,679]),
  (scl [-80,-48],[307,680]),
  (scl [-79,-48],[307,681]),
  (scl [-77,-17],[307,682]),
  (scl [-80,-42,-17],[307,683]),
  (scl [-79,-42,-17],[307,684]),
  (scl [-99,-47,-37,-23,-21],[307,685]),
  (scl [-72,-91,-47,-44,-22,-21],[307,686]),
  (scl [-72,-102,-85],[307,687]),
  (scl [-88,-44],[307,688]),
  (scl [-72,-89,-47,-44,-21],[307,689]),
  (scl [-82,-44],[307,690]),
  (scl [-72,-84,-47,-44,-21],[307,691]),
  (scl [-72,-90,-47,-44,-21],[307,692]),
  (scl [-72,-116,-47,-44,-23],[307,693]),
  (scl [-72,-117,-47,-44,-23],[307,694]),
  (scl [-72,-118,-47,-44,-23,-21],[307,695])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-100,-47,-23,-21,-13],[307,696]),
  (scl [-72,-93,-22],[307,704]),
  (scl [-90,-37,-22,-13],[307,707]),
  (scl [-80,-47,-17,-13],[307,709]),
  (scl [-96,-47],[307,712]),
  (scl [-127,-119,-47,-17,-13,-178,-179],[307,716]),
  (scl [-95,-47],[307,718]),
  (scl [-47,-44,-21,-17,160],[307,719]),
  (scl [60,-47,-21,-13],[307,720]),
  (scl [-102,-30,-21,-13],[307,723]),
  (scl [-103,-21],[307,724]),
  (scl [-80,-43,-17],[307,725]),
  (scl [56,-48,-13],[307,727]),
  (scl [-96,-48],[307,728]),
  (scl [-95,-48],[307,729]),
  (scl [-76,-35,-28,-13,-8],[307,730]),
  (scl [-80,-105,-28],[307,731]),
  (scl [-97,-20],[307,737]),
  (scl [-101,-35,-20,-17,-13,-8,175],[307,738]),
  (scl [-100,-35,-23,-20,-17],[307,740]),
  (scl [-94,-35,-23,-20,-17,-13],[307,741]),
  (scl [-60,-45,-8],[1176,786]),
  (scl [-60,-33],[307,797]),
  (scl [-71,-17],[307,798]),
  (scl [-100,-42,-37,-28,-20,-17,-9],[307,799]),
  (scl [-94,-37,-17,-9],[307,800]),
  (scl [-99,-37,-17,-9],[307,801]),
  (scl [-39,-20,-17,-13,-8,201],[307,809])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-39,-17,-13,-8,204],[307,810]),
  (scl [-39,-17,-8,129],[307,811]),
  (scl [-43,-39,-20,-17,-13,-8,203],[307,812]),
  (scl [-43,-39,-20,-17,-13,-8,202],[307,813]),
  (scl [-43,-39,-20,-17,-13,205],[307,814]),
  (scl [-127,-86,-20,-8,38],[307,818]),
  (scl [-62,-127,38],[307,819]),
  (scl [-160],[307,311,820]),
  (scl [-69,-39],[307,830]),
  (scl [-69,-29,-9],[307,834]),
  (scl [-51,-66,-37,-25,-20,-13,-8],[307,854]),
  (scl [-69,-45],[307,855]),
  (scl [-80,-34,-20,-13],[307,856]),
  (scl [-99,-44,-20,-13,-8],[307,857]),
  (scl [-103,-44,-34,-20,-13,-8],[307,858]),
  (scl [-105,-44,-34,-20,-13,-8],[307,1323,859]),
  (scl [-102,-44,-34,-20,-13,-8],[307,860]),
  (scl [-77,-20],[307,862]),
  (scl [-73,-20],[307,863]),
  (scl [-81,-20],[307,867]),
  (scl [-100,-161,-24,-14],[307,868]),
  (scl [-95,-37,-20,-8],[307,869]),
  (scl [-99,-161,-24,-14],[307,870]),
  (scl [-104,-20],[307,879]),
  (scl [-121,-127,-105,-34,-20,-16,-178],[307,880]),
  (scl [-124,-105,-34,-20,-16,-178],[307,881]),
  (scl [-105,-34,-20,-16,-123,-178],[307,882]),
  (scl [-127,-105,-122,-34,-20,-16,-178],[307,883])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-67,-35],[307,891]),
  (scl [-68,-50,-45],[307,892]),
  (scl [-66,-120,-34],[307,903]),
  (scl [-66,-118,-50,-34,-28,-8],[307,904]),
  (scl [-66,-119,-50,-34,-28,-8],[307,905]),
  (scl [-72,-46,-28,-13,-8],[307,906]),
  (scl [-81,-50],[307,907]),
  (scl [-74,-50,-34,-30],[307,908]),
  (scl [67,-42],[307,910]),
  (scl [-51,-42,-34,-28,-8],[307,1323,911]),
  (scl [-67,42],[307,912]),
  (scl [-72,-51,42],[307,913]),
  (scl [-34,-24,-21,97],[307,916]),
  (scl [-72,-34,-24,-13,-8],[307,1323,917]),
  (scl [-102,-24,-21,-13],[307,918]),
  (scl [-104,-21],[307,919]),
  (scl [-96,-42],[307,924]),
  (scl [-159,-28],[307,311,926]),
  (scl [-73,-17],[307,931]),
  (scl [-99,-25,-13,-8],[307,932]),
  (scl [-66,-26,-8],[307,933]),
  (scl [-66,-43],[307,934]),
  (scl [-61],[309,307,935]),
  (scl [81,-21],[307,936]),
  (scl [-55,-48,-16],[309,307,937]),
  (scl [-71,16],[307,939]),
  (scl [-51,-127,-105,129],[307,940]),
  (scl [-102,-28,-21],[307,942])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-97,-21,101],[307,943]),
  (scl [-59,33],[307,944]),
  (scl [-58,32],[307,945]),
  (scl [-75,-21,-16,41],[307,946]),
  (scl [-44,-16,128],[307,947]),
  (scl [-53,-25],[307,948]),
  (scl [-52,-30,-16],[307,949]),
  (scl [-78],[307,310,950]),
  (scl [-92,-34,-29],[1379,307,952]),
  (scl [-54,-49,-16],[1366,956]),
  (scl [-51,-21,128],[307,957]),
  (scl [-77,46],[307,958]),
  (scl [70,-49,-16],[307,959]),
  (scl [-51,-49,-21],[1379,307,960]),
  (scl [-102,-22,-21],[307,962]),
  (scl [-99,-92,-41,-16],[307,963]),
  (scl [-128,-92,-25,-16],[307,964]),
  (scl [-117,-92,-32,-28,-21,-16],[307,965]),
  (scl [-92,-118,-32,-28,-21,-16],[307,966]),
  (scl [-116,-92,-32,-28,-21,-16],[307,967]),
  (scl [-92,-37,-28,-16],[1366,307,970]),
  (scl [-100,-92,-120,-41,-37,-21,-16],[307,972]),
  (scl [-117,-100,-92,-41,-37,-21,-16],[307,973]),
  (scl [-100,-92,-118,-41,-37,-21,-16],[307,974]),
  (scl [-116,-100,-92,-41,-37,-21,-16],[307,975]),
  (scl [-102,-100,-41,-37,-23,-21,-16],[307,977]),
  (scl [-73,-43,-21,-16],[307,979]),
  (scl [-52,-38,-16],[307,980])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-73,-34,-16],[307,981]),
  (scl [-55,-46,-21,-16],[307,982]),
  (scl [-128,-120,-21,-16,33],[307,986]),
  (scl [-128,-28],[308,307,987]),
  (scl [-128,-117,-32,-21],[307,988]),
  (scl [-128,-118,-32,-22,-21],[307,989]),
  (scl [-116,-128,-32,-22,-21],[307,990]),
  (scl [-128,-119,-32,-22,-21],[307,991]),
  (scl [71,-47,-41,-21],[307,1006]),
  (scl [44,-51,-65,-46,-21],[307,1010]),
  (scl [-75,49,-21],[307,1020]),
  (scl [-128,-44,-33,37],[307,1021]),
  (scl [-55,-29,-21,-17],[307,1027]),
  (scl [-74,-21,46],[307,1028]),
  (scl [-69,-49,-37,-14],[307,1029]),
  (scl [-66,-161,-37,-21,-14],[307,1030]),
  (scl [-57,-37,-21],[307,1032]),
  (scl [-53,-49,-44,-37,-28,-10],[307,1033]),
  (scl [-62,-49,-44,-37,-28,-10],[307,1034]),
  (scl [-60,-49,-44,-37,-28,-10],[307,1035]),
  (scl [-55,-49,-44,-37,-28,-21,-10],[307,1036]),
  (scl [-55,-144,-49,-44,-21],[307,1037]),
  (scl [-54,-49,-44,-37,-28,-10],[307,1038]),
  (scl [-63,-49,-44,-37,-28,-10],[307,1039]),
  (scl [-56,-161,-46,-44,-37,-21],[307,1040]),
  (scl [-55,-161,-46,-44,-37,-21],[307,1041]),
  (scl [-81,21],[307,1042]),
  (scl [-104,-50,-29],[307,1050])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-128,-22,138],[307,1057]),
  (scl [-128,127],[307,1058]),
  (scl [-64,-49,-14],[307,1069]),
  (scl [-59,-44,-8],[1176,1084]),
  (scl [-55,-50,-49,-44,-37,-28,-10],[307,1100]),
  (scl [-76,-157,-42,-33,-28,-8],[307,1105]),
  (scl [-54,-161,-144,-46,-44,-28],[307,1109]),
  (scl [-55,-144,-50,-46,-44,-28],[307,1110]),
  (scl [-56,-144,-50,-46,-44,-28],[307,1111]),
  (scl [-57,-161,-144,-50,-46,-44,-28],[307,1112]),
  (scl [-76,-51,-144,-14,-9],[307,1113]),
  (scl [-74,-50,-41,-16,128],[307,1116]),
  (scl [-66,-47,-17],[307,1117]),
  (scl [-70,-74,-80,-16,127],[307,1125]),
  (scl [-74,-15],[307,1126]),
  (scl [-57,-50,-49,-44],[307,1134]),
  (scl [-62,-65,-46,-37,-24,-8],[307,1141]),
  (scl [-68,-50,-46,-24,-8],[307,1142]),
  (scl [-66,-50,-46,-24,-8],[307,1143]),
  (scl [-57,-50,-46,-37,-24,-8],[307,1144]),
  (scl [-55,-50,-46,-37,-24,-8],[307,1145]),
  (scl [-65,-55,-50,-49,-37,-24,-8],[307,1152]),
  (scl [-70,-55,-50,-49,-37,-24,-8],[307,1153]),
  (scl [-74,-50,-44,-37,-25,-9],[307,1154]),
  (scl [-51,-56,-49,-44,-37,-15],[307,1158]),
  (scl [-51,-65,-49,-44,-37,-15],[307,1159]),
  (scl [-63,-51,-49,-44,-37,-15],[307,1160]),
  (scl [-51,-54,-49,-44,-37,-15],[307,1161])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-62,-51,-49,-44,-37,-15],[307,1162]),
  (scl [-60,-51,-49,-44,-37,-15],[307,1163]),
  (scl [-76,-51,-68,-49,-24,-8],[307,1170]),
  (scl [-16,225,15],[309,318,356,6]),
  (scl [-80,-13,-17,236],[1379,1362,1274,1291,734,735,1185,17]),
  (scl [-79,-17,236],[1379,1362,1274,390,781,1174,1185,17]),
  (scl [-16,225],[476,1459]),
  (scl [-18,237],[1190,1202,1213,18]),
  (scl [-79,233],[393,403,14]),
  (scl [-81,-8,240,233],[1350,1426,14,1298,1359,606,1382,21,985]),
  (scl [77,127,-80,236,232,-16],[1379,402,1194,1185,734,1272,1187,13,549,1384,17,1441]),
  (scl [44,42,43,-80,236,232,231,-16],[319,995,1466,1264,1049,12]),
  (scl [-46,-8,-44,35,15,36,230,225],[309,1431,1177,439,488,465,581,1024,6,11,1226]),
  (scl [-8,-44,-50,-80,236,232,230,225],[1379,309,385,1185,1098,1068,1088,734,1272,1468,1383,13,549,17,1127,6,426,592,779,1178]),
  (scl [-13,8,224],[308,334,438,901,5]),
  (scl [-44,-50,-80,235,236,232,230,224,225,71],[309,894,1354,1098,1068,1088,419,460,465,488,1469,1470,6,464,470,1205,1220,579,1171,11,406,778,1065,16]),
  (scl [-14,44,75,42,43,-80,236,231],[1379,734,487,580,581,1127,12,1383,17,1265]),
  (scl [-49,40,44,42,43,231,16],[502,845,12]),
  (scl [-80,235,236,233,232,231,230,224,225,16],[309,1369,394,1272,14,385,893,894,1068,1185,1471,1472,6,355,1473,13,655,656,12]),
  (scl [-80,236,226,225,233],[309,1462,394,1202,14,7,1068,367,1460,6]),
  (scl [-17,13,225],[309,367,371,6]),
  (scl [-18,236],[1379,399,1199,1201,501,1129,17,1185]),
  (scl [-47,-17,233],[385,595,14]),
  (scl [-51,47,-13,-17,236,232],[1379,1323,1185,1362,1274,378,384,398,13,17,592,1231,557]),
  (scl [-46,41,44,40,231],[656,895,896,12]),
  (scl [47,44,-16,236,231,232,-21],[1379,319,1367,404,1185,575,1003,1480,1383,1413,13,17,1092]),
  (scl [-40,225,15],[309,355,487,6]),
  (scl [-14,69,64,-47,235,71,68],[1180,396,1205,1220,1171,406,762,16])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [-47,235,231,225,224,-21],[309,315,1482,1462,1369,1263,1180,333,542,1408,541,396,1410,12,419,460,1483,6,1470,1255,1256,1257,592,1061,16,1357]),
  (scl [-13,-44,75,230,-21],[668,667,488,465,336,609,428,1226,1179,11]),
  (scl [-44,47,230,236,232,225,-21],[309,1379,1185,1367,404,315,1485,6,581,1007,1383,1413,13,17,549]),
  (scl [46,47,236,232,-21],[1379,1185,1367,404,1383,1413,17,549,1092,13]),
  (scl [101,94,95,99,98,100,239,96,-21],[1372,20]),
  (scl [-8,-13,239,-17,-51,-21],[1382,1429,630,794,1360,1367,1235,604,767,1242,1244,1234,631,1233,1488,1241,1245,2]),
  (scl [-13,239,-17,-51,-21],[310,1379,1367,404,1274,1362,1385,1410,398,17,794,612,610,384,1180,378,13,1382,1429,764,1403,985,317,8,1359,1298,915,587,1489,1470,614,91,98,615,21,555,635,10]),
  (scl [-39,231,44,40,43,-21],[416,443,535,12]),
  (scl [-35,231,44,40,43,-21],[538,540,872,12]),
  (scl [-41,236,75,-21],[1379,1367,404,1264,1267,1268,17]),
  (scl [-44,230,225,-51,-21],[309,1385,1410,1382,1429,315,1485,483,6]),
  (scl [-32,-240,120,25,-225,9,26,27,31,30,10,-128,-21,242],[310,308,1403,317,8,314,351,439,551,1119,1404,5,40,10,1405,1406,1407,22]),
  (scl [-240,56,60,54,57,25,55,-16,-225,33,9,26,27,31,30,38,35,39,10,34,-128,36,-21,242],[310,308,1366,1182,405,1402,1373,1429,1322,1184,317,8,314,1495,1374,11,169,43,5,767,983,984,15]),
  (scl [-16,-44,-46,-51,-21,242],[309,315,581,582,6,1382,1184,1411,1004,1001,1000,997,498,465,1108,1077,1070,1024,1429,985,1087,1359,1298,1182,1186,1401,998,1402,632,930,747,842,1496,21,1370,1246,626,627,625,22]),
  (scl [-51,44,-46,-240,-225,-21],[310,308,1108,1077,1070,1024,896,895,656,655,378,317,8,316,314,1087,1382,1184,1183,7,119,122,29,12,479,545,874,11,5,439]),
  (scl [44,232,-46,-240,-225,-21],[310,1187,552,378,317,8,369,316,1498,14,173,129,178,7,1481]),
  (scl [51,-44,17,-240,-225,-21],[310,317,8,369,316,14,961,129,1429,7,1376]),
  (scl [-16,-44,-46,-240,-225,-21],[310,308,1366,378,1500,1382,1184,1411,1373,465,1429,1322,1004,668,1108,1077,1070,1024,317,8,314,1182,1186,1401,1497,405,632,930,747,842,55,5,439,767,1374,11,983,984,169,15]),
  (scl [-44,-46,-240,-225,-21],[310,308,1108,1077,1070,1024,378,317,8,316,314,465,668,1500,1382,1004,1184,1411,1501,7,119,29,11,5,439]),
  (scl [-46,-240,-225,-21],[310,317,8,369,1502,1498,1499,14,175]),
  (scl [16,-49,42,43,226,231,44,18],[7,1473,366]),
  (scl [-38,24,29,-8,31,25,-16,27,26,229],[337,335,346,353,10]),
  (scl [33,38,32,34,-16,39,36,35,230],[568,11]),
  (scl [51,44,-240,-225,-21],[310,308,1503,317,8,369,316,314,14,961,53,168,175,173,162,129,178,1487,1180,333,542,544,1064,543,1410,1017,1016,1504,354,454,567,999,994,5,335,337,439,629,822,1505,1506,321,571,10,1252]),
  (scl [44,-240,-225,-21],[310,1379,1503,1413,1383,1367,404,317,8,316,1507,384,1382,1385,1429,1183,1410,1180,13,176,125,17,7,1238]),
  (scl [-17,-240,-225,-21],[310,1323,1379,1367,1508,472,1352,1503,1413,1383,404,317,8,369,1362,794,1295,14,1185,178,17]),
  (scl [-240,-225,-21],[310,1379,308,1367,404,317,8,316,314,1503,1383,1413,1508,465,488,667,668,1001,1509,1500,384,1382,1385,1004,1101,1184,1410,1411,1180,13,176,125,48,165,17,7,5,1400,439,11]),
  (scl [-16,-44,-225,-21],[310,1379,308,1001,1000,997,668,667,498,488,465,1510,317,8,1359,1298,314,354,454,1376,357,1188,1184,985,1403,1429,575,1411,21,961,1003,1402,555,606,1370,954,614,5,1246,626,627,625,1388,576,22,41,44,49,10,13,551,1024,1506])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-51,47,-44,-225,-21],[310,308,1511,1001,668,667,488,465,1510,317,8,1359,1298,316,314,384,1382,1385,1004,370,1101,1184,985,1429,7,1411,21,606,1370,5,1246,626,627,625,27,30,25,13,22,1024,1181,11]),
  (scl [-9,33,230,229,234,-46,49,-44,-21],[1366,1373,1024,1187,1001,1000,997,668,667,498,488,465,455,457,459,463,1223,461,1207,1374,11,1222,326,433,1416,1063,1062,10,480,1424,1425,1434,15]),
  (scl [33,230,229,234,224,-46,49,-44,240,-21],[308,1070,1024,668,667,488,465,1367,1359,1298,314,1513,5,439,606,11,21,473]),
  (scl [-46,49,-233,-44,-225,-21],[310,308,1511,1510,317,8,316,314,378,1070,7,28,126,115,118,1514,1177,828,1431,5]),
  (scl [-224,46,-233,47,-225,-21],[310,317,8,46,51,1487]),
  (scl [-226,46,-233,47,-225,-21],[310,317,8,123,128,1487]),
  (scl [49,-44,-225,-21],[310,1379,1511,1367,404,317,8,369,316,1410,1180,1512,14,1515,1383,1413,1517,7,1362,1086,17,13,174]),
  (scl [-9,34,37,230,36,35,39,38],[459,828,11]),
  (scl [47,-44,-225,-21],[310,1379,308,369,1518,1385,14,955,554,549,312,1511,668,667,488,465,1367,404,317,8,316,314,1185,1516,1517,17,7,167,368,1485,562,557,1519,5,439,1061,11,323]),
  (scl [-8,230,-49,-44,240,-21],[668,667,488,465,1367,1359,1298,439,606,1061,21,323,473,1165,11,1356]),
  (scl [-34,8,224,-49,11],[308,838,844,5]),
  (scl [-10,33,34,230,229,234,56,-49,-44,-21],[1366,1373,1001,1000,997,668,667,498,488,465,497,887,1155,850,1067,1374,11,326,433,1416,10,1418,1423,1417,1420,1419,1422,15]),
  (scl [-63,235,-47,71,67,69,64,68],[406,762,839,1166,16]),
  (scl [59,63,8,14,230,229,234,224,-75,-49,-44,-21],[308,1366,314,1522,475,1001,1000,997,668,667,498,488,465,1177,1523,5,455,457,459,463,1223,1078,1005,1207,1519,1374,1222,1421,326,433,1416,15,10,434]),
  (scl [-44,-225,-21],[310,1323,1224,308,1510,317,8,1367,1263,369,316,314,419,460,472,1511,1369,1518,1385,14,1520,1180,1295,7,28,126,127,115,118,1483,1521,1524,1525,462,1373,5,1026]),
  (scl [-59,229,224,240,-21],[1224,308,1367,1359,1298,314,462,572,1373,321,492,493,495,1026,1047,5,335,337,606,21,1236,1371,629,10]),
  (scl [-47,-30,43,37,32,33,231,230,44,-21],[456,1492,1491,346,1180,542,1064,1410,11,1473,570]),
  (scl [-30,43,-8,-226,-233,-225,-21],[310,1367,1298,1359,1510,606,21,473,439,317,8,28,115,1527,1177,128,121,118,1526,456,1528,1185,1517,1493,1480]),
  (scl [-25,-8,-226,-233,-225,-21],[1367,375,471,1517,1180]),
  (scl [-27,37,32,33,230],[338,339,412,413,444,11]),
  (scl [-31,37,-8,33,230,-21],[439,347,348,349,350,440,11]),
  (scl [26,-8,-226,-233,-225,-21],[310,317,8,118,1510,28,115,1527,1177,1367,1298,1359,606,21,473,1532,439,1531,1530,1236,629,1371,1526,822,337,335,815,10,1529]),
  (scl [-8,-226,-233,-225,-21],[310,1510,317,8,28,115,1527,1177,118,1367,1359,1298,439,606,21,473,1533,343,344,345,417,1019,11]),
  (scl [47,-226,-233,-225,-21],[310,308,1534,317,8,128,121,28,1526,314,1185,1517,1493,1070,1480,5,874]),
  (scl [-9,-49,42,43,231,44],[354,874,1473]),
  (scl [-226,-233,-225,-21],[310,308,1526,317,8,314,28,121,1534,1535,1180,333,542,1410,1536,5,454,1025,1473]),
  (scl [32,33,234,230,57,60,55,54,34,-16,56,39,36,35],[1366,568,1373,1182,410,405,1374,11,806,1399,15]),
  (scl [-102,-32,229,25,31,-49,-21],[1119,551,539,351,1016,1017,1371,1386,10])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-32,229,242,25,-16,-49,240,-21],[994,1016,1017,1359,1298,351,539,551,1119,1539,21,954,951,10,969,1390,1391,968,1389,22]),
  (scl [-92,-37,29,24,30,239,229,242,-16,-47,-21],[999,1180,1375,1410,994,1016,1017,1230,1294,1292,951,1387,1392,10,971,721,976,1372,20,1393,1394,1395,1396,22]),
  (scl [-224,-16,-47,-233,-225,-21],[310,1366,1189,770,1182,928,769,999,1180,1375,566,567,1410,994,1016,1017,1230,475,543,1064,1294,1292,544,1510,317,8,1359,1298,54,39,42,50,52,1540,1538,321,323,322,571,1541,954,21,1371,1386,1165,10,971,976,1277,1397,20]),
  (scl [-30,37,32,231,-47,-233,-225,-21],[310,1366,316,1526,333,1180,1410,542,1537,1504,571,1373,1374,1189,770,1182,928,769,410,405,566,475,317,8,824,1528,1378,166,15]),
  (scl [231,9,-47,-233,-225,-21],[310,1366,308,1180,1410,1385,961,1016,1017,475,543,1064,544,542,333,1537,1526,1510,317,8,1367,1359,1298,316,314,1504,1182,454,994,1189,567,566,999,769,928,770,1542,5,335,337,439,606,822,629,21,473,1371,571,1543,10,159,161,1538]),
  (scl [-16,-47,-233,-225,-21],[310,1366,308,1180,475,543,1064,544,1510,317,8,314,1182,354,454,1189,567,566,1542,769,928,1544,5,770,160,163,171,439,1538,1527,1177]),
  (scl [-52,-38,224,229,-17,-49,-21],[308,440,346,1250,368,1016,1017,1367,314,420,435,573,640,5,455,463,524,10]),
  (scl [-54,-38,224,229,-17,27,26,-49,11],[308,440,346,1250,368,421,434,641,5,455,457,463,524,10]),
  (scl [55,32,59,234,224,230,229,-17,-47,44,-21],[1366,308,1374,1177,1367,437,1250,1195,368,1180,1410,1016,1017,475,543,1064,544,314,1253,1179,562,11,346,440,806,840,1546,1547,15,436,1196,1005,5,335,337,822,1228,628,10,1106]),
  (scl [-60,29,-75,224,229,-17,44,-21],[308,615,1410,1016,1017,368,314,1005,5,335,337,822,808,807,628,10,1361]),
  (scl [-8,-55,-72,240,-21],[1359,1298,606,427,21,1279]),
  (scl [32,-75,-47,234,224,230,229,33,-17,-225,-21],[308,1410,1016,1017,543,1064,544,1373,1250,368,1526,1510,314,1548,1412,615,1549,1178,561,11,346,440,1550,5,455,457,463,524,10]),
  (scl [-231,229,33,-17,-233,-225,-21],[310,1379,308,378,1413,1362,1274,368,1367,404,317,8,314,170,172,163,45,171,1487,17,1551,439,459,5]),
  (scl [-27,230,32,-17,33],[414,1531]),
  (scl [-21,-31,-9,32,230,-17,229],[851,1429,997,611,440,379,350,348,334,1476,828,366,363,369,349,612,1382,11,14,441,1552,12]),
  (scl [-36,-228,44,49,45,-225,-17],[378,366,363,441,537,1013,1064,1087,1099,12,13,14,184]),
  (scl [-31,-9,32,230,-17,229],[310,334,1476,378,348,350,379,440,611,805,997,1554,9,1555,1519,538,544,795,1098,1131,794,8,13,14,150]),
  (scl [-232,-35,21,-225,-17],[1098,538,794,14,766,925,1426,9,189,188,18,1461]),
  (scl [-231,-35,21,-225,-17],[1098,538,794,14,766,925,1426,9,186,187,1461,18]),
  (scl [-80,236,-17],[1379,1362,1274,734,735,925,17,1440,1185]),
  (scl [-66,-20,232,231,-17],[563,1311,1182,378,366,392,1365,1046,846,13,1473]),
  (scl [-49,42,44,231,226,18,16],[517,1504]),
  (scl [37,38,33,32,39,36,230,35,-17],[557,11]),
  (scl [-9,-45,-48,49,-20,230,229,35,-17],[825,611,416,1013,455,457,459,463,828,461,833,803,829,1562,491,832,10]),
  (scl [44,-20,232,231,230,229,226,224,18,35,-17],[308,563,1311,1182,710,378,368,366,363,847,1561,13,515,752,1013,12,416,1563,5,439,1309,785,1178,448,495,615,11,629,817]),
  (scl [236,-233,-225,35,21,-17],[310,1426,9,378,1461,1477,1559,18,156,59,132,181,183,187,189,8,563,1564,791,846,13,1225]),
  (scl [-233,-225,35,21,-17],[310,1426,9,1565,155,186,188,193,8,787,1560,18,925]),
  (scl [-20,233,237],[1464,372,1335,14,18,394])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [-37,-44,-49,-17],[562,1226]),
  (scl [-80,231,35,47,-17,-228,-227,-225,18],[308,1311,1182,710,378,368,1272,1088,1275,1299,1559,112,143,36,151,13,831,1504,465,1568,557,1519,5,439,1061,11,323]),
  (scl [-81,-17,-228,-227,233,-225],[1379,1478,1185,1362,1274,378,404,1350,1426,14,1413,384,1385,17,13,151]),
  (scl [-17,-228,233,-225,237],[310,1567,8,1464,1463,1478,1570,18,925,1559,148,766,1569]),
  (scl [-46,-8,-16,230,231,35,36],[439,319,655,1024,1077,1480,465,1061,1506,323]),
  (scl [-44,34,39,-8,-16,230,35,36],[439,465,1061,1506,323]),
  (scl [-236,-225,-50,36,48,-228,-227,18,47,17],[308,1098,112,148,136,143,36,151,7,354,454,1079,5,335,337,439,1082,1572,13,831,994,1120,570,993,1573,995,822,629,1505,1506,321,571,10,1252]),
  (scl [-16,44,-74,-50,-49],[1003,1183,1439]),
  (scl [-37,10,31,25,24,30,9,229,224,-50,-49],[308,326,650,1149,5,335,337,377,1252,10]),
  (scl [44,230,-74,-50,-49,35,-227,-228,-225,-80,17],[308,894,831,517,502,1088,1202,1575,7,845,24,107,105,12,1536,456,479,545,550,1022,1023,1025,1089,1576,11,439,1150,5]),
  (scl [-32,224,-44,-50,-49],[308,439,459,1150,1155,5]),
  (scl [-11,32,230,38,-50,-49],[1099,1098,831,899,1138,1149,11]),
  (scl [8,9,72,66,230,229,235,234,224,-44,-50,-49],[308,1366,465,1578,1579,1374,1443,1270,997,498,460,419,894,1354,1099,1098,831,5,1522,454,497,887,1026,1066,850,1067,1369,1373,11,326,433,650,10,1418,1423,1417,1432,1419,1422,15,842,843,16]),
  (scl [-56,71,72,66,235,68,69,64,67],[842,843,16]),
  (scl [-65,55,60,56,52,53,59,58,234,57,-49],[1366,793,839,929,15]),
  (scl [55,60,52,71,53,59,-8,58,72,66,235,234,57,68,69,64,67,-49],[1366,1581,1582,16,792,1011,1166,15]),
  (scl [-55,71,-37,-8,72,66,235,-44,-50,-49],[1061,1270,460,419,894,1354,1449,1450,16]),
  (scl [55,52,-49,71,53,59,-8,58,72,66,235,234,57,68,69,64,67],[1583,634,747,16]),
  (scl [34,-8,32,72,66,230,235,234,-44,-50,-49],[1061,827,323,1431,1374,1443,1270,465,460,419,894,1354,1099,1098,831,1573,11,1369,433,1584,1585]),
  (scl [-34,72,66,235,68,69,64,67,-49],[1178,771,634,1167,16]),
  (scl [-225,-226,-44,-50,-49],[310,1379,1270,997,498,465,460,419,894,1354,385,1185,372,8,369,9,1099,1098,1350,403,831,554,549,24,112,113,110,111,105,106,18,734,17,923,1127,1269,1578,1587,1586,1580,455,457,463,1073,1169,1078,1519,326,1451,10]),
  (scl [235,72,66,225,-44,-50,-49],[309,1462,1369,1270,460,419,894,1354,1068,1587,592,6,1220,1171,16]),
  (scl [-235,-226,-44,-50,-49],[310,1379,309,1588,385,1185,372,8,369,9,1068,1350,403,554,549,220,221,64,212,203,18,1469,734,1470,17,6,1127]),
  (scl [-72,-226,-44,-50,-49],[310,309,1379,1588,385,1185,372,8,369,9,1068,554,549,406,1269,1205,6,592,1197,17,65,1470,1061,1357]),
  (scl [-226,-44,-50,-49],[310,309,1379,385,1185,372,8,369,9,1068,1350,403,554,549,1588,1590,1591,1589,778,923,1205,6,592,1346,1197,17,65,223,225,1470,18,732,733,426,1347,1348,22]),
  (scl [225,226,-44,18,-49],[1462,7,1568,1476,557,592]),
  (scl [-34,226,-44,18,-49],[570,7,1568,557]),
  (scl [-17,-44,-50,-49],[310,1379,400,1592,1593,385,1185,372,8,369,9,1098,554,549,1250,1566,1198,1269,1571,17,158])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-237,37,-44,-50,-49],[310,400,1592,1595,7,571,1594,1593,465,372,8,369,9,1099,1098,831,37,144,1578,11]),
  (scl [224,37,-44,-50,-49],[310,308,1366,400,1592,1595,7,571,1373,1384,1376,1429,783,843,1182,1167,410,405,1381,1079,454,354,1594,1593,1443,465,372,8,369,9,1099,1098,831,1578,5,1374,11,1061,767,142,827,983,15]),
  (scl [37,-44,-50,-49],[310,400,1592,1595,7,1376,1429,1044,1403,993,1120,1122,1594,1593,997,498,465,372,8,369,9,1099,1098,1350,403,831,571,1596,18,1597,38,31,32,11,351,551,1119,1056,10,1428,992,938,1053,1054,1055,1052,23]),
  (scl [-44,-50,-49],[400,1592,1595,7,1376,1598,1184]),
  (scl [-16,-37,-50,-49],[310,1379,500,491,1599,385,1185,372,8,369,9,1099,1350,403,400,1128,554,549,318,354,454,1462,993,1575,327,562,1574,17,734,18,37,137,1576]),
  (scl [-225,-226,17,-50,-49],[310,1379,1599,385,1185,372,8,369,9,1099,1098,1350,403,400,1128,554,549,1574,113,106,18,1577,734,17]),
  (scl [17,-37,-50,-49],[310,1379,309,1600,845,500,491,1599,385,1185,372,8,369,9,1068,1350,894,403,400,554,549,517,502,7,1601,1482,12,209,61,197,208,18,734,17,1127,6,334,438,374,1470,1576,822]),
  (scl [-37,-50,-49],[310,1379,308,1599,385,1185,372,8,369,9,894,554,549,517,502,491,500,1149,1600,845,1602,366,368,562,561,448,12,334,1229,1197,411,17,263,84,5,1576,822]),
  (scl [-17,41,-50,-49],[310,1603,1599,372,8,369,9,1098,894,517,502,366,557,12,592,1476,1566,149,1571]),
  (scl [16,-50,-49],[310,1379,309,1603,1599,385,1185,372,8,369,9,1068,1350,894,403,400,554,549,517,502,845,1604,7,1601,1482,12,209,61,197,200,208,18,734,17,1127,6,336,609,588,592,374,909,1470,1531,1178,1351,335,337,822,425,779,1380,10]),
  (scl [-50,-49],[310,1379,308,1128,831,554,549,369,372,385,400,403,1350,1098,1099,9,8,1185,1599,1603,1605,1182,354,454,1079,1462,570,1381,1384,1575,571,1311,1167,1574,770,843,17,734,1018,18,37,144,157,5,1538,439]),
  (scl [-237,37,-227,-228,-16,44,-49],[308,571,1003,872,995,993,570,994,1122,1462,1079,454,354,1606,831,156,37,137,144,14,5,1087,439,822,629,886,11,1505]),
  (scl [-229,-8,237,-227,-228,42,-16,44,43],[1462,133,135,136,138,134,1467,1464,1465,18]),
  (scl [-36,229,27,29,24,-8,59,-227,-228,56,57,60,25,54,31,26,-16,50],[1366,439,1374,337,335,1182,410,405,1462,478,1080,1087,10,14,824,1378,154,15]),
  (scl [-8,37,-227,-228,-16,44,-49],[1607,571,1373,1003,1192,1352,1384,843,770,872,1182,1167,995,993,1381,570,994,1122,1462,1606,831,554,517,439,822,629,886,1608,1505,1609,11,141,145,143,140,1464,1465,1466,18]),
  (scl [37,-227,-228,-16,44,-49],[308,995,1183,1462,1079,454,354,1606,554,1607,1610,5,35,34,36,1464,14,1466,18,1382,1426]),
  (scl [-224,237,-227,-228,127,128,-16,-49],[1462,1606,554,35,34,36,1464,14,1466,18,1382,1426]),
  (scl [237,-227,-228,-16,44,-49],[308,1611,327,650,491,326,1003,1192,1352,995,1183,993,994,1122,1079,454,354,517,1612,5,335,337,1252,1608,10]),
  (scl [-227,-228,-16,44,-49],[308,993,994,1122,1462,1079,454,354,1611,326,491,650,327,1613,37,137,5,335,337,1252,10]),
  (scl [-237,-233,-20,-228,25,34,31,-41,26,-16,44,39],[308,873,872,995,1462,1079,454,354,59,181,183,5,335,337,439,822,629,886,885,10,380,1252,11,571]),
  (scl [-228,-16,44,-49],[310,1323,1379,308,995,993,570,994,1003,1122,1462,1079,454,354,1606,831,554,549,1614,8,563,787,788,1335,1339,1227,1185,14,1615,18,734,1059,1060,17,194,58,180,21,5,1304,335,337,822,629,886,885,10]),
  (scl [-16,44,-49],[1606,1462,1003,1616,9,1385,575,14,1545]),
  (scl [-225,-21,44,-49],[310,1606,1385,14,317,8,547,316,1617,517,1510,1537,1504,7,160,45,1552,1527,1177]),
  (scl [-17,240,224,225,-21,-49],[1250,1476,592,1470,1179,1550]),
  (scl [-8,-75,230,33,240,229,-21,44,-49],[309,1618,1385,961,1014,548,1016,1017,1367,1359,1298,315,831,335,337,439,471,808,822,629,606,21,473,1371,10,346,1297,11,6,464]),
  (scl [240,229,224,-21,44,-49],[310,1379,309,308,517,1617,845,547,502,315,1618,1482,12,1606,1385,14,1367,404,317,8,1014,548,312,1413,1263,316,314,1369,831,554,549,1527,1177,1619,7,234,229,237,238,1487,17,1620,1470,1522,6,452,1430,5,1483,841,1414,1519]),
  (scl [229,224,-21,44,-49],[310,1379,517,1617,845,547,502,315,1618,1482,12,1606,1385,14,1367,404,317,8,312,1413,316,554,549,1621,292,239,17,7,1185,1476,376,1296,1549]),
  (scl [224,-21,44,-49],[310,517,1617,845,547,502,315,1618,1482,12,1606,1385,14,317,8,316,1622,226,287,7,1619])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [-22,-37,-13,-72,91,-47,238,-21],[698,700,701,703,1289,705,706,699,702,1290,708,19]),
  (scl [-23,-37,-13,-47,239,-21,94],[1296,921,1294,1292,1288,697,976,1488]),
  (scl [24,23,22,30,29,25,31,-13,229,27,26],[585,10]),
  (scl [-21,44,-49],[310,1617,845,1606,1230,517,502,312,315,316,317,1298,1359,547,1017,1016,1385,8,14,1618,1482,12,1623,96,72,92,94,95,93,90,7,1487,1232,1250,1476,588,592,374,376,557,491,1624,1625,1626,1358,1356,21,1237]),
  (scl [-231,-227,-233,81,-228,16],[207,274,275,1477,7,1559,1461,18]),
  (scl [-17,229,-227,-233,225,44,-49],[1617,1627,9,1426,1628,845,517,502,366,1476,12,588,592,374,376,610,1275,1276,823,557,18,491,88,1470,335,337,822,1626]),
  (scl [-237,17,-227,-233,-228,16],[281,218,1477,7]),
  (scl [-79,236,-49],[1379,554,549,390,781,1174,1185,17]),
  (scl [-74,231,225,44,-49],[1617,517,1045,1442,1473,1482]),
  (scl [-47,231,225,44,-49],[1617,517,542,1072,1473,1482]),
  (scl [-40,75,74,-227,-233,44,-49],[1379,1627,1426,9,1617,554,549,366,513,1630,7,217,1631,17,18,734]),
  (scl [-237,-227,-233,225,44,-49],[1627,9,1617,266,1630,1629]),
  (scl [-79,-42,-227,-233,44,-49],[395,1627,9,1617,1276,1631,7,217]),
  (scl [-227,-233,225,44,-49],[1379,1627,1426,9,1617,845,554,549,517,502,1628,1632,1633,1185,1634,12,395,1635,1636,18,734,1275,17,7,217]),
  (scl [-80,-233,225,44,-49],[310,1379,517,1617,845,1637,8,847,502,531,1482,12,563,1185,788,523,1627,9,554,549,734,17,254,7,1476,592,1328]),
  (scl [-233,225,44,-49],[310,1627,1426,9,1617,845,517,502,1637,8,523,531,787,847,1482,12,1638,18,101,297,255,298,7,1476,336,609,588,592,374,376,1470,780,1553,417,782,335,337,822,10]),
  (scl [-17,225,44,-49],[310,1323,1379,1606,1639,14,1227,8,1464,1627,1426,394,18,9,554,549,1478,1476,398,1185,588,592,374,376,447,657,557,491,1231,17,89,267,1470,335,337,822,1626]),
  (scl [-8,229,-13,225,44,-49],[1323,310,1606,1639,14,657,447,374,592,588,355,1640,1227,8,1464,1627,1426,394,18,1043,9,1617,845,517,502,335,337,822,629,1626,442,1151,7,12,209]),
  (scl [-224,17,-227,-237,-228,16],[66,89,7,1477]),
  (scl [-229,17,-227,-237,-228,16],[199,267,7,1477]),
  (scl [-13,225,44,-49],[1323,310,1617,1627,9,1639,1464,1426,1606,14,394,18,1227,8,1640,1643,1642,1470,1641]),
  (scl [-18,233,44,-49],[1323,310,1606,14,1227,8,1464,1627,1426,394,18,9,1617,845,517,502,395,513,1477,12,276]),
  (scl [-40,-51,225],[1482,1156]),
  (scl [225,44,-49],[1323,310,309,1627,1426,9,1617,1606,517,1639,1464,14,394,1227,18,8,1640,1644,1645,7,209,1646,1473,1097,1114,6]),
  (scl [-8,233,-42,44,-49],[1379,310,1366,395,1617,1647,1627,9,847,8,1464,1426,1606,14,394,18,113,7,158,152,542,1479,562,430,1250,1045,554,1185,549,17,157,144,137,1352,423,1043,636,409,823,610,538,537,831,335,337,439,808,467,822,1228,807,629,641,639,640,10,1361,1433,628,1373,1562,806,840,15]),
  (scl [29,30,28,31,24,23,22,-17,229,-42],[823,610,615,10]),
  (scl [233,-42,44,-49],[310,308,1224,1366,1352,636,409,847,8,898,823,610,542,538,537,395,1647,1627,1426,9,1617,1606,831,1464,14,394,1043,1101,423,18,37,152,158,137,144,157,113,7,430,1479,562,557,1648,5,455,457,459,462,463,1223,1556,524,1172,1519,1374,806,1547,1649,420,1196,15]),
  (scl [-42,44,-49],[310,1647,1627,9,1617,395,538,847,8,1650,1566,109,7])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-227,-226,44,-49],[1647,1627,1426,9,1606,112,109,113,1631,14,18,394]),
  (scl [-226,44,-49],[310,1323,1379,1647,1627,1426,9,1606,554,549,1652,8,563,787,788,1227,1185,14,132,131,18,17,734]),
  (scl [-18,44,-49],[310,1647,1627,9,523,1463,1645,8,156]),
  (scl [44,-49],[1606,517,1617,1627,1647,1651,1653,1654,1504,7,1558,1566,794,14]),
  (scl [233,-17,-49],[1323,310,308,1655,1568,557,592,1476,1526,9,710,368,465,1606,831,14,1571,1227,1087,794,8,538,37,144,1519,5,439,1061,11,323]),
  (scl [-17,-44,-49],[310,1568,557,592,1476,1526,9,1426,1656,1566,766,564,925,8,155,156,1631,18]),
  (scl [-227,-233,-225,-49],[1655,1526,1426,9,1657,1606,554,109,155,156,150,1477,1631,7,18,1376,1466,1083]),
  (scl [-233,-225,-49],[310,1379,1655,1526,1426,9,1657,554,549,1658,8,523,563,787,788,565,1185,7,132,131,18,17,734]),
  (scl [-225,-49],[1323,310,1655,1657,1606,1526,9,1426,1659,1464,14,394,1227,1043,18,8,1429,158,113,1376,1477,7]),
  (scl [-42,13,-51,225],[309,1097,1114,6]),
  (scl [-14,34,37,35,230,36,-49],[1655,465,831,470,579,11]),
  (scl [34,37,35,230,-51,-49],[309,1087,1660,1655,465,831,592,1662,6,1118,1075,11]),
  (scl [-34,-76,-226,233,-49],[1323,310,309,1606,14,1227,8,1464,394,1385,1426,18,9,221,219,1660,1462,1655,1657,1642,1369,460,419,1178,464,861,899,1104,1522,1310,6,439,1061,1431,426,1018,768,646,1254,1374,1357,1458,1353,1585,1354]),
  (scl [-37,13,235,234,161,-51,-49],[309,1366,1660,1661,1355,1354,1462,1369,1655,460,419,432,433,577,6,1118,1157,1456,1074,1457,1454,1452,1453,1455,1164,1373,15,407,770,16]),
  (scl [-24,-68,10,11,-76,233,-49],[1323,310,308,1660,1462,1606,14,1385,9,1227,8,1655,1657,1464,394,1426,18,1642,463,1458,5]),
  (scl [-76,18,233,-49],[1323,310,309,308,1464,1606,14,394,1385,1426,18,1227,8,9,1660,1655,1593,204,221,219,1168,1462,1657,1642,1369,460,419,1664,592,1661,1354,1355,1665,1663,766,888,1096,499,6,1220,1171,16,1666,1061,5,1207,1438]),
  (scl [-47,-51,-49],[309,1660,1655,1072,653,1008,6,592]),
  (scl [-8,-37,-18,240,-14,103,-49],[1095,1655,1061,1203,1204,1130,21]),
  (scl [-236,-14,233,-49],[1323,310,308,466,452,1660,1462,1606,14,1385,9,1227,8,1655,1657,1464,394,1426,18,1642,1239,223,284,1593,481,577,1210,1669,5,1207,1211,1206,1208,1209,4]),
  (scl [-14,233,-49],[1379,1606,14,1668,1185,554,549,1076,1670,1477,17,1667]),
  (scl [-15,233,-49],[1323,310,1379,1606,14,1668,1185,1464,394,1385,1426,18,9,1227,8,1660,1655,554,549,453,1442,1593,1667,223,17]),
  (scl [236,233,-49],[1323,310,309,1379,1671,1660,1672,6,592,1462,1606,14,1385,9,1227,8,1655,1657,1464,394,1426,18,1642,1470,426,775,1668,1185,554,549,1477,17,1667]),
  (scl [233,-49],[1323,310,309,1660,1462,1655,1657,1606,1464,14,394,1227,1385,8,9,1426,18,1642,1671,1672,6,592,1470,426,1214,1215,776,1673,223,285,1593,583,1216,22]),
  (scl [-18,-236,-233],[310,316,523,1463,9,8,281]),
  (scl [-13,-80,-20,-49],[592,1328]),
  (scl [-228,-236,-49],[310,309,1660,1655,1674,1675,1593,217,259,251,8,531,787,1335,564,804,18,1217,1676,6,464,1662,577]),
  (scl [-236,-49],[310,309,1674,1660,1462,1369,1655,460,419,1675,1593,1677,9,314,315,317,1263,1367,548,1014,8,472,245,77,233,247,1521,1470,1522,6,1205,1220,1171,1662,406,577,16,1415]),
  (scl [-81,34,13,-227,-49],[309,1379,308,1660,1655,1678,1477,1593,1674,1462,1369,997,498,460,419,554,549,312,404,1426,314,315,1263,1298,1359,1413,1017,1016,548,1014,6,17,452,1185,1483,76,246,228,232,1521,1662,5,326,577,455,457,463,1031,21,1371,1091,10])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-14,-80,230,34,-49],[1379,1088,734,1678,1655,554,549,1103,1127,1662,17,577,1090]),
  (scl [34,13,-227,-49],[309,1379,1660,1655,1678,1477,1593,1631,1674,1462,1657,554,549,1679,1367,9,202,1630,18,734,1680,6,1072,1442,1185,17]),
  (scl [13,-227,-49],[309,1660,1681,464,1104,6]),
  (scl [81,-227,-49],[1379,1682,592,901,1660,1655,1678,1477,1593,1631,1674,1462,1657,460,419,554,549,1367,9,216,1630,63,18,1522,734,763,1061,1253,1357,1185,17,397,923,900,1587]),
  (scl [-8,-227,-49],[1683,1426,1359,1298,1263,1682,592,922,1655,472,1660,1678,1477,1593,1674,460,419,1061,606,1358,1357,21,1587,246]),
  (scl [-22,92,85,-72,238,-47,-21,-44],[1284,1283,1281,1282,1280,698,1289,705,706,1278,19]),
  (scl [-23,-72,242,-47,120,-21,-44],[721,1285,1286,1287,22]),
  (scl [-227,-49],[1379,1660,1655,1678,1477,1593,1674,997,498,460,419,554,549,1682,592,374,1178,413,417,1683,404,1426,472,897,922,1263,722,17,1185,1684,1470,586,79,76,78,68,587,1587,422,1686,1626,700,556,1685]),
  (scl [-13,-49],[1379,310,1674,1687,8,317,9,1660,1655,1678,1477,1593,1631,1335,554,788,549,563,1185,17,734,18,82,261,1339,592,1470,1332,1330,1331,21]),
  (scl [-8,-49],[1379,309,310,1687,8,531,1660,1688,6,1655,804,1678,1477,1593,1674,317,9,1631,1335,554,788,549,563,1185,17,734,18,252,564,464,1662,577,260,846,1360,1305,1230,1061,736,490,1337,1336,1338,20]),
  (scl [28,-49],[308,1379,309,310,1687,8,373,531,1660,1688,6,452,1674,317,9,1655,1678,1477,1593,1631,1335,554,788,549,563,1185,17,734,18,82,1689,5,463,457,455,804,252,564,464,1662,326,249,826,637,997,498,1091,10]),
  (scl [-49],[310,1379,309,549,554,1655,1660,1674,1678,1477,1631,1593,1687,8,317,531,563,788,1335,1339,564,804,9,1185,17,734,18,261,252,1688,6,464,1662,577,1690,1218,1219,21,526]),
  (scl [-233,-224,-226,-20],[1379,563,1185,317,9,1335,1334,1333,788,787,81,82,17,18,734]),
  (scl [-224,-226,-20],[1691,317,9,789,563,372,1692,14,1567,384,80,13]),
  (scl [233,69,43,44,-14,-20],[1691,847,1354,1205,406,367,523,356,7,1369,1171,580,1220,487,317,9,789,563,1221,372,14,1567,384,837,13,253,258,12,16,474]),
  (scl [-237,-233,43,44,-14,-20],[1691,847,367,523,356,7,580,487,317,9,789,563,255,257,12,13,790]),
  (scl [-22,224,10,11],[308,337,455,5]),
  (scl [-23,224,10,11],[308,335,457,5]),
  (scl [-80,-233,-226,-20],[1691,1379,563,1185,317,9,1334,1333,789,788,1272,734,13,17,256]),
  (scl [8,9,224,10,11],[308,5]),
  (scl [14,13,225,15],[309,6]),
  (scl [227,20],[310,8]),
  (scl [232,48,47,46],[1691,13]),
  (scl [62,52,58,60,57,63,56,54,53,55,59,234],[1366,15]),
  (scl [76,236,73,74,77,75],[1379,17]),
  (scl [-34,-13],[1691,429]),
  (scl [-25,-9],[1691,461]),
  (scl [-59,-42,-20],[1366,559])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-55,-51,-13],[1379,774]),
  (scl [-159,-105,-34,-42,-8],[1323,784]),
  (scl [-75,-21],[1691,1410]),
  (scl [-48,44,-14,-20],[1335,787,372,384,515,1272,14,1695,18]),
  (scl [-233,-232,-226,-20],[317,9,1335,787,1698,257,18]),
  (scl [233,-14,-20],[1205,372,14,666,836,852,1694]),
  (scl [-14,-20],[789,563,523,356,367,7,1713,1712,1702,1094,1711,846]),
  (scl [-226,-48,-20],[787,1335,1272,18,372,384,14,515,1714,317,9,531,1693,132,255,262,1482,1700,752,1300,1470,726,872,564,773,848,12,1240,1243,890,785,849,758,748,749,22,750,751,753,1]),
  (scl [-120,-13,-176,-178,-127,-17,-48],[1240,750,751,753,1]),
  (scl [-13,-8,-45,-17,-48,-20],[785,615,629,1240,876,1242,1243,848,736,787,1335,1272,18,372,384,14,1302,1301,317,9,1305,752,1235,630,748,749,890,1233,1716,22,306,20,1241,1245,1306,1]),
  (scl [-8,-45,-17,-48,-20],[1250,761,1195,787,1335,1272,18,372,384,14,317,9,739,641,639,640,1309,785,495,1377,615,1373,629,777,1717,1476,817,192,1322,1321,1703,759]),
  (scl [-225,8,-17,-48,-20],[368,787,1335,1272,18,372,384,14,317,9,373,59,1566,1699,1131]),
  (scl [-22,-127,239,-48,-20],[1240,876,1302,1301,1305,941,864,866,865,20]),
  (scl [-127,-45,-17,-48,24,-20],[787,1335,1272,18,372,384,14,317,9,1718,531,1714,1719,1700,1470,104,99,415,745,752,1132,611,1302,1301,1305,1240,614,1403,876,615,1720,10,743,744,1308,1307,20]),
  (scl [-45,-17,-48,24,-20],[1714,531,1718,1719,1700,752,1721,773]),
  (scl [44,-48,24,-20],[1715,787,1335,1272,18,372,384,14,515,1714,317,9,531,523,847,391,7,363,366,1722,12,187,1700,752,598,773,630]),
  (scl [-48,24,-20],[317,9,1335,787,523,373,372,384,1272,14,18,1715,1723,791,1061,7,354,454,1462,1699,59]),
  (scl [-44,-16,24,-20],[1462,454,354,789,563,1724,1702,317,9,373,372,846,1061,383,1699,14,56]),
  (scl [-233,-225,-232,-20],[563,1185,317,9,1335,1334,1333,788,787,189,188,18,1704,734]),
  (scl [-16,24,-20],[789,563,1724,1702,317,9,373,372,319,354,454,1462,953,1725,847,1726,14,1567,666,1087,875,57,182,185,179,12,1696,1697,1699,443,536,546,651,872,873,439,494,886,885,1506,10,571,1252]),
  (scl [-225,-17,24,-20],[368,789,563,1724,1702,317,9,1305,373,372,1726,1557,14,1571,1087,794,57,182,190,179,610,823,1360,578,847,1707,560,638,802,1696,1697,997,1177,1699,459,1706,1133,1562,613,10,1313,1312,1314,1249,477,20]),
  (scl [233,-17,24,-20],[531,1714,1728,1700,1705,561,609,336,789,563,1724,1702,317,9,372,14,1567,1087,1043,794,424,608,599,802,1562,1470,100]),
  (scl [35,42,44,-8,231,230,-13,-17,-20],[1705,561,609,336,366,363,757,599,629,615,785,12,441,1562,1315,1316,1317,1318,1319,1320,816,3]),
  (scl [-237,-17,24,-20],[1729,531,1714,1728,1700,789,563,1724,1702,317,9,1305,103,300,303,305,1470,1061,736,802,1235,1730,773,1240,1243,1242,630,1234,755,756,1233,20,1241,1245,1306,1]),
  (scl [-17,24,-20],[789,563,1724,1702,1714,317,9,1335,787,531,1728,1700,1729,1731,18,1275,742,1559,846,773,102,299,302,1730,1470]),
  (scl [24,-20],[1714,317,9,789,563,531,1221,523,373,372,1724,1702,1727,1369,1732,7,1693,1712,14,1567,1087,1043,250,130,258,248,1700,336,438,596,609,1705,585,1470,424,608,447,657,599,1696,1697,802,629,853,11,1354,1355,500,10,431,449,1326,469,16]),
  (scl [-226,233,-232,-20],[372,14,1087,1567,1733,1119,887,463,323,1714,317,9,531,373,1693,250,130,1699,1700,822,352,489,1705,424,1226,11]),
  (scl [-37,-8,-42,-17,103,-237,-232,-20],[847,317,9,1339,1226,561,1476,1178,191,628,821,1709,21])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC20 : List Step := [
  (scl [-8,-42,-17,36,103,-237,-232,-20],[560,847,578,1360,538,1733,1119,323,1714,317,9,1305,531,736,1735,1562,182,301,1700,587,1329,1235,1248,1249,1251,20]),
  (scl [233,16,-232,-20],[1733,1119,887,463,323,1714,317,9,531,523,373,372,14,1567,1239,1087,1734,7,794,538,578,847,560,1736,1699,100,57,1562,1700,1226]),
  (scl [-237,16,-232,-20],[531,1714,1737,1726,1700,1733,587,1403,1240,599,773,523,1712,7,1705,561,1119,887,463,323,317,9,373,103,300,1699,380,489,1562]),
  (scl [16,-232,-20],[1733,1714,317,9,1339,1335,787,531,523,1737,1712,1726,7,1700,587,1738,18,1059,1060,1559,1304,304,21]),
  (scl [-232,-20],[1733,887,463,317,9,373,372,1739,1462,576,1726,14,1567,1043,57,629,1699]),
  (scl [-16,-20],[787,1335,789,563,1740,1702,1272,18,372,384,14,1013,1733,1119,887,463,323,317,9,1339,373,1462,576,1191,391,195,196,59,183,1344,578,847,560,1699,1506,1376,629,884,767,746,878,21,1342,877,1340,1341,1343,23]),
  (scl [-20],[523,531,563,789,1714,1733,1740,1702,1715,1741,7,791,822,1719,1700,587,752,1403,773,1240]),
  (scl [227],[1742,1701]),
  (scl [-24,-8,-13,-17,230,236],[1705,561,609,336,1362,1274,587,822,352,489,418,11,1303,889,760,1704]),
  (scl [-35,44,-8,-13,-17,242,231,232],[378,366,363,538,544,669,12,1702,785,615,629,1243,1242,754,748,749,890,1716,22]),
  (scl [-237,-228,-233],[1743,278,156,218,281,88,271,275,283,282,1462,1477,7,363,366,378,1476,336,609,1705,1470,561,1235,1744,1061,1745,752,1702,333,542,1292,1294,1064,12,416,785,11,1363,599,1233,927,1243,711,20,1241,713,714,1293,715,717,22]),
  (scl [-47,81,-13,-17,237],[390,1291,18]),
  (scl [81,48,-13,-17,-228,-233],[1743,378,1746,1747,1702,277,1559,1461,18]),
  (scl [-17,35,225,-228,-233],[1743,378,1274,1362,1476,752,1748,404,1426,1710,1413,1180,1704,1702,277]),
  (scl [-46,40,231,44],[655,1480]),
  (scl [-13,235,232,231,35,224,44,225,237],[355,752,1750,1702,390,1253,1484,763,1426,18]),
  (scl [-47,13,235,231,44,225,71],[333,542,1258,1072,1482,1700,580,12,474,1327,1483]),
  (scl [-46,13,225],[581,1071,1700]),
  (scl [35,224,44,225,16,-228,-233],[1743,1369,1746,1463,1749,7,217,207,211,216,1751,1752,1753,1487,1702,1426,1272,1273,18]),
  (scl [13,-35,225,16,-228,-233],[1743,1108,1096,544,1746,1463,1476,1700,7,1102,211,1702]),
  (scl [-81,74,73,40,43,-35,44,-228,-233],[1743,1108,1383,544,1185,404,1426,1704,1492,274]),
  (scl [-35,44,-8,225,16,-228,-233],[1743,1746,1463,345,544,766,1096,1108,815,1482,1755,1212,902,889,1756,18,1272,925,1702,7,211]),
  (scl [-8,225,24,16,-228,-233],[1743,1746,1463,1061,1757,1749,1754,7,63]),
  (scl [35,44,225,16,-228,-233],[1743,1746,1463,1749,1754,7,63]),
  (scl [44,8,225,16,-228,-233],[1743,1746,1463,1759,1096,1755,1482,1212,1470,669,902,889,63,87,1756,7,1559,18]),
  (scl [-35,8,225,16,-228,-233],[1743,1760,1746,1463,766,667,1755,1426,1212,1470,18,63,925,7]),
  (scl [-47,13,235,69,64,225,71],[1258,1072,1483,1700]),
  (scl [225,24,16,-228,-233],[1743,1369,1746,1463,1758,1760,419,460,1761,1749,7,217,211,63,202,216,1470,1753,1762,1702,1272,1273,18,1486,1426])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC21 : List Step := [
  (scl [-225,16,-228,-233],[1743,1746,1463,150,109,155,7,1559,1461,378,18,1426,1710,1487,1180]),
  (scl [-17,16,-228,-233],[1764,1763,1746,1476,1749,1212,766,1761,925,822,18,667,1426]),
  (scl [-21,-44,235,230,224,232,231,236,225],[1484,1486]),
  (scl [-46,-44,-8,230,225],[1071,1108,1753,1468,676]),
  (scl [-48,81,237],[1272,1273,18]),
  (scl [16,-228,-233],[1743,1746,1463,1369,1764,1763,463,887,1139,1765,7,217,207,211,63,202,216,1699,822,419,460,1766,1426,1767,1768,1702,390,1762,18,1253,763]),
  (scl [-47,-228,-233],[1769,1462,1746,390,1545,1194,1426,402,18]),
  (scl [-46,-8,230,231,-16],[319,1024,1077,1108,1750,1081,1573]),
  (scl [-228,-233],[1743,1746,1769,354,454,1079,1462,150,155,147,141,35,1699,1770,1771,1487,1702,1426,1768]),
  (scl [46,232,-16,-225,-233],[1743,454,354,319,1772,9,1526,1710,1180,314,1487,1702,1516,167,177,172,515,1013,1191,391,1368,1699,1492,1491,409,636,1015,920,1002,996,439,1538]),
  (scl [-46,-16,-225,-233],[1743,1772,9,1526,995,454,354,319,1510,314,1187,1024,1077,1108,998,1121,1123,1750,569,163,45,160,1699,1527,439,822,629,496,1177,1505,1506]),
  (scl [-16,-225,-233],[1743,1772,9,1526,1367,404,1710,319,574,1774,1383,1413,1773,174,170,1704,1265,1266,1398,12]),
  (scl [-225,-233],[1743,1772,9,1710,1180,1367,404,316,1526,1537,1775,7,363,366,378,1274,1362,1413,1704,174,172,1702,515,796,1085,12]),
  (scl [44,231,-48,-233],[515,1772,9,315,1776,1482,1492,752,1700,580,1094,1093,12]),
  (scl [-44,-48,-233],[1776,1772,9,315,667,1007,752,1700]),
  (scl [46,232,-233],[1743,1776,1462,1772,9,1710,1180,1359,1298,316,314,1487,1702,365,1778,1777,289,238,292,286,93,7,1527,368,1476,1177,1696,1697,609,752,1470,745,1553,341,349,606,822,629,21,1626,1297]),
  (scl [-231,-46,-233],[1743,1776,1753,676,609,336,1462,1772,9,316,378,7,1108,1077,1024,1367,1359,1298,72,229,239,1470,606,21,473,1236,11,599]),
  (scl [-46,-233],[1743,1776,1462,1369,1772,9,315,1482,1710,1263,316,378,1262,896,1753,1261,7,1354,596,1260,1780,1750,460,1485,70,232,1470,16,426,1349]),
  (scl [-226,-13,231,-233],[1743,1781,1779,1772,9,1413,1383,315,1776,1482,1367,404,1710,242,74,230,1493,1704,1470,1485,1265,1266,1200,12,815]),
  (scl [-13,231,-233],[1743,1781,1779,1772,9,1413,1383,1776,1462,1367,404,1710,1359,1298,316,314,336,438,609,1705,1782,7,1362,561,1704,290,293,294,288,97,1485,1553,1490,1696,1697,1470,961,606,822,1532,599,629,21,585,615,1297,10,345,344,343,1562]),
  (scl [-8,231,-233],[1743,1772,9,1781,1413,1710,1383,1367,404,1779,1776,1462,316,1783,1476,7,242,1704,1266,1265,243,230,315,1700,580,579,470,464,1482,1359,1298,606,1200,21,815,473,12,465,488,667,668,11]),
  (scl [-44,28,30,-9,23,22,229,230,34,-21],[1706,463,465,488,997,667,668,1000,1001,1519,10,326]),
  (scl [-37,29,26,28,30,25,24,23,22,229],[500,650,10]),
  (scl [231,-233],[1743,1781,1779,1772,9,1413,1383,1776,1462,1369,315,1482,1367,404,1710,1263,316,314,1783,1476,1700,7,452,464,470,1205,1220,579,580,1171,242,74,230,227,241,406,1704,1696,1697,1265,484,1266,1240,1354,1784,1699,463,835,1706,1172,871,1785,12,441,1365,516,16,1324,841,1325,1786,1519,1531,349,10]),
  (scl [-233],[1743,1772,9,316,1367,1710,404,1776,1462,1781,1383,1413,1779,1787,234,291,7,1704,1362]),
  (scl [-79],[1788,1464]),
  (scl [21,226,-35],[1788,1789,1743,544,1108,1098,14,384,1702,538,794,394,9,1426,18,279,152,1477,1462,7]),
  (scl [226,-35],[1788,538,1098,14,794,1790,316,667,1382,7,1183])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC22 : List Step := [
  (scl [-225,-21,-35],[1743,1788,667,1367,1791,544,1108,1098,14,384,1702,499,666,888,1510,120,27,1465,1492,1699,874]),
  (scl [-21,-35],[1788,1743,1791,544,1108,1098,14,384,1702,424,666,1383,1185,1096,1367,667,1413,1382,404,1792,1482,1700,1492,484,235,1704]),
  (scl [-35],[1788,1743,1789,544,1098,1108,14,384,394,1702,1791,1793,9,1426,214,18]),
  (scl [-29,-50,103,102,240],[1427,1051,21]),
  (scl [25,29,23,22,-8,-13,40,42,43,36,231,229,44,26,230],[1794,822,1705,609,336,785,12,443,536,886,1626,346,491,11]),
  (scl [-232,44,21,-226,26,230],[1743,1789,1788,1794,1426,9,214,108,213,62,198,206,215,212,18,1462,394,734,1059,1060,1088,1559,1369,14,385,893,894,1068,1185,1354,1472,1482,1700,1750,336,438,1229,596,609,901,1705,1470,1383,1696,1697,1795,1796,651,431,449,340,849,469,12,599,1265,1345,11,1704,468,923,16]),
  (scl [-25,-46,44,-228,-226],[1743,1022,652,1750,1753,107]),
  (scl [-8,22,23,24,33,38,30,229,25,39,34,29,36,26,230],[1794,439,11,1252,1786]),
  (scl [22,23,31,9,24,33,38,30,229,224,25,-46,29,-50,36,26,230],[1077,1070,1024,1799,1699,1115,1146,1147,10,1531]),
  (scl [-11,-40,-46,-50,36,230],[1794,545,479,1077,1024,1146,1147,11]),
  (scl [-225,-46,29,-50,36,44,-228,-226,26,230],[1743,1798,1077,1070,1024,24,107,105,1750,456,479,545,550,874,1801,1696,1697,1699,1799]),
  (scl [38,24,-8,23,22,229,32,33,25,39,34,29,36,26,230],[1794,11,1799,491]),
  (scl [-80,240,232,44,-228,-226,26,230],[1788,1743,394,1272,1059,1060,1088,14,385,1068,1795,1702,1187,1024,1070,1077,1798,1802,1482,1753,1750,334,336,609,901,61,197,1696,1697,1699,496,822,1803,346,444,1626]),
  (scl [-46,225,231,44],[1071,1750,1482]),
  (scl [-40,225],[1788,1482,1646,1068,14]),
  (scl [-51,225,235,231,232,44],[1805,1462,1369,384,1702,1752,1253,1708]),
  (scl [-237,232,44,-228,-226],[1743,1788,209,221,113,1805,1807,14,385,386,1702]),
  (scl [-80,232,230,44,-228,-226,26],[1788,1743,1804,114,67,210,224,222,1462,1474]),
  (scl [44,21,-226,26,230],[1789,1426,9,1797,1808,18,1809]),
  (scl [-13,34,36,-44,230],[1794,488,465,336,609,1226,11]),
  (scl [-9,25,55,23,22,-37,58,59,29,229,234,-46,-50,-44,26],[1187,1062,1063,433,498,463,1223,1207,1786,1222,1436,480,1434,1437,1703]),
  (scl [-54,68,66,71,-37,235,70,67,-44],[460,419,929,553,16]),
  (scl [-56,68,66,71,235,-50,-44],[894,1354,460,419,408,1581]),
  (scl [25,55,32,33,29,229,235,234,224,-46,-50,36,-44,26,230],[1794,1070,488,1024,465,11,1146,1697,1696,1506,1369,1187,1062,1063,433,1374,1373,1262,894,1354,997,498,460,419,1812,1699,1800,827,1446,1445,1447,1813,1814,1703,1444,1140,16]),
  (scl [-25,11,224,-46],[1070,1706,375,1699]),
  (scl [-9,-55,25,23,22,-37,29,229,-46,-50,-44,26],[498,463,1207,1786,1435]),
  (scl [32,33,29,229,235,234,224,-46,-50,36,-44,26,230],[1794,1070,1024,997,498,488,465,11,1146,1696,1697,1816,1815,1817,1699,1800,1448]),
  (scl [-32,224,-46,-50],[1070,439,459,1147,1699])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC23 : List Step := [
  (scl [-80,232,21,-226,26,230],[1788,1743,1810,9,394,1272,1059,1060,1088,14,385,1702,1024,1070,1811,1753,114,24,110,111,105,1795,1819,1818,1177,828,1138,1431,1699]),
  (scl [-46,225,-44,230],[1024,1753,676,1811]),
  (scl [-48],[1788,384,386,14]),
  (scl [-237,13,-228,46,225,-44,-226],[1743,1822,1462,1369,460,419,221,214,1762,1702]),
  (scl [34,21,36,-228,225,-44,-226,26,230],[1789,1788,1743,1794,1426,1462,1369,1821,488,465,460,419,1811,1823,18,394,1820,14,212,894,1068,1354,1700,470,1205,1220,579,1171,11,406,778,1065,16]),
  (scl [-34,225],[1705,464,1104,1700]),
  (scl [-21,225,-44,230],[1788,369,1494,14]),
  (scl [-36],[1788,1087,1099,14]),
  (scl [225,-44,-226,26,230],[1827,1825,1826,9,1824]),
  (scl [-44,-226,230,26],[1789,1743,1828,1526,9,1426,108,113,1820,18]),
  (scl [224,-46,8,-127,37,10,11,230],[1827,1794,1077,1024,1470,1699,817,1519]),
  (scl [-46,-225,10,-21,44,-226,230],[1788,1743,1794,1827,369,14,1382,1429,1359,1298,985,1510,21,1370,625,627,626,1246,1367,1465,1184,314,1024,1077,1830,30,26,22,1750,1181,479,545,11]),
  (scl [-225,10,-21,44,-226,230],[1788,1822,1743,369,14,666,1710,1180,1367,404,314,1510,1465,1831,1383,1702,1413,124,120,27,1704,1493,1699,1265,1266,874,12]),
  (scl [13,46,-232,225,-21,44,-226],[1788,1743,1413,1383,1806,369,14,1382,666,1367,404,1710,315,1700,1661,580,1009,484,12,1704,235]),
  (scl [-224,46,-232,40,-21,44,-226],[1788,1743,1413,1383,369,14,666,1367,404,1710,71,75,1493,1704,1265,1266,12]),
  (scl [46,-232,225,-21,44,-226],[1788,1743,1806,369,14,666,1367,404,1710,1383,1413,1833,1834,1470,1465,236,244,1493,1704,1265,1266,12]),
  (scl [-232,225,-21,44,-226],[1743,1788,1367,1835,1753,1805,236,71,1465,1470]),
  (scl [44,-226,230,26],[1788,1743,1822,1810,369,1263,1367,1710,14,1180,1101,1382,1429,1183,1369,1832,1836,1702,1262,896,1261,1753,1409,914,1805,1354,596,1259,16,73,240,1470,1465]),
  (scl [-226,26,230],[1829,1837]),
  (scl [-240,-17,-21],[1822,1788,1743,1710,1274,369,14,398,1367,404,1362,1704,1180,378,1702,1510,295,1476,1490]),
  (scl [-13,-17,-21],[1822,1788,1743,369,14,1382,1429,1359,1298,985,1839,21,1370,625,627,626,1246,1710,1274,398,1367,404,1362,1704,1180,378,1702,722,1490,22,296]),
  (scl [-21,44,26,230],[1822,1788,1743,1827,1794,1838,314,316,369,1367,1710,14,404,1180,1101,1382,1184,1429,1183,7,378,1274,1362,398,557,597,1702,1704,1839,1465,1840,1476,817,47,1519,1699]),
  (scl [-74,-8,-16,-80,231,44,230],[1788,1794,1827,439,394,14,894,893,1183,319,1439,12,416,1309,785,1175,1178,495,1506]),
  (scl [-225,-232,81,-228,44,226,230],[1743,1789,1788,151,152,34,146,1477,18,1571,394,734,7,14,319,354,454,1079,385,893,894,1750,1699,1185,1383,1842,1704,1265,1268,12]),
  (scl [-50,43,231,-17,236,225,44,230],[1788,1794,1827,1476,609,1229,336,1478,1185,1825,561,1362,1274,363,1806,894,411,12,1704,416,1271,11,599]),
  (scl [236,-232,44,26,230],[1789,1743,1788,1827,1794,1838,1841,9,1426,1843,1825,1462,1477,1475,7,18,368,1274,710,1362,561,1478,1476,273,265,86,1696,1697,1185,336,609,1470,1531,815,822,1844,14,1043,398,599,629,1704,1562,615,1247,348,1626]),
  (scl [-232,44,26,230],[1743,1789,1788,1827,1841,1426,9,1838,1843,1462,1806,1845,280,272,279,85,264,1463,18,7,394,1059,1060,368,710,1275,1299,1476,14,1795,1696,1697,1470,1796,615]),
  (scl [-17,232],[1788,1822,378,1478,1702])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC24 : List Step := [
  (scl [-18,232],[1822,501,772,1702]),
  (scl [-46,44,26,230],[1743,1794,1827,1846,1847,1838,1848,7,995,1462,1079,454,354,319,1841,9,1187,1024,1077,1750,998,1121,33,133,1696,1697,1699,439,496,822,629,1505,1506,321,571,10,1252]),
  (scl [25,44,26,230],[1788,1822,1789,1743,1794,1827,1846,1847,1838,1848,7,995,1079,354,454,1841,9,1462,1426,1849,1702,1194,402,18,37,1699,629,822,439,1697,1696,137,149,385,14,542,333,1182,319,785,12,1193,443,536,546,886,1107,1506,321,571,10,648]),
  (scl [44,26,230],[1822,1788,1789,1743,1794,1827,1838,1841,9,1426,1846,1847,1848,7,354,454,1079,1462,1849,1702,385,1194,14,402,18,37,1699,439,1850,342,495,340,1048,1506]),
  (scl [-47,-44,226],[1788,1180,385,501,1478,1710,14,7,1043,1376,1429]),
  (scl [8,-16,26,230],[1788,1743,1789,1822,1794,1827,1851,1376,1429,1462,1526,1043,14,1044,1426,9,1184,1411,1403,1079,454,354,1838,1852,997,498,488,465,614,1699,576,38,37,34,31,18,1702,1024,998,1121,1506,551,1056,10,1428,992,938,1053,1054,1055,1052,23]),
  (scl [-16,26,230],[1788,1794,1827,1822,1743,1789,1838,1851,1852,488,1462,1376,1526,1429,9,1426,1043,14,1853,1573,1061,1024,576,1702,153,152,18,1059,1060,1795]),
  (scl [-127,16,-44,226],[1788,364,7,400,401,14]),
  (scl [-225,-17,-228],[1788,1743,1847,1571,152]),
  (scl [-50,26,230],[1827,1854,1851,1838,369,400,1068,9,7,367,1856,1825,1700,1811]),
  (scl [-17,26,230],[1788,1827,1838,1851,1854,1855,1429,1857,14,1382,9,367,371,1856,1825,1700,1811]),
  (scl [26,230],[1743,1789,1788,1838,1851,1854,1855,1429,1857,14,394,1382,9,1426,18,1858,7,1477,1848,279]),
  (scl [-18,-228],[1743,1463,1477,1848,279]),
  (scl [-232,-226,81,13,-228,-26],[1743,1789,1788,108,214,18,394,14,1068,1173,1700]),
  (scl [-226,81,8,13,47,-228,-26],[1822,1743,1148,1861,1702,1070,1753,1136,24,1699]),
  (scl [-44,-228,17,230],[1794,1827,1860,1859,1047,514,417,465,488,1137,1001,1811,1061,1426,1862,7,1124,1506]),
  (scl [81,226,-16,44,-228,230],[1822,1789,1743,1859,1123,1462,454,354,1148,1843,1702,1194,402,1364,18,1699,37]),
  (scl [-81,128],[1788,1350,1426,14,1382]),
  (scl [-16,44,-228,230],[1743,1789,1859,318,1462,1183,995,1123,1383,1865,1864,1861,112,113,1466,18]),
  (scl [232,81,-226,44,-228,-26],[1789,1788,1822,1743,823,1808,18,394,14,385,893,1068,909,1173,1702,1862,1700,655,656,1135,107,12]),
  (scl [-13,-26],[1788,447,909,14]),
  (scl [81,-226,44,-228,-26],[1868,1867,1861]),
  (scl [-228,17,230],[1788,1743,1822,1859,1868,1860,1863,1866,7,1869,1350,1426,14,315,1710,458,1180,1700,1832,108,1070,1702]),
  (scl [17,230],[1788,1822,1743,1859,1868,823,1870,9,315,316,369,1367,1710,978,1001,1012,14,1865,1180,666,458,1183,1700,7,1832,1025,1070,12,1702,120]),
  (scl [230],[1788,1859,823,1871,794,765,14]),
  (scl [-21,-51,-26],[1743,1872,1822,823,794,494,458,1868,1148,315,316,1710,1001,1382,1700,1180,1183,7,117,25,1702,1070,1136,1699]),
  (scl [-51,-26],[1789,1872,1743,823,394,794,1873,9,1426,1860,18,204,144,7,1462]),
  (scl [-26],[1788,1743,1872,1822,1868,1874,14,369,385,400,1068,765,1173,9,1700,140,106,1702,7,1123])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC25 : List Step := [
  (scl [-16,-50],[1743,1872,1822,1789,369,9,1350,385,319,354,454,1079,1462,140,139,32,144,145,1702,1699,18,1750,1059,1060,1061,1795,576]),
  (scl [-225,-50],[1743,1872,1876,369,9,400,1856,106,7]),
  (scl [226,-50],[1872,1743,1789,1788,1877,1876,369,9,1350,400,7,1847,269,268,18,1475]),
  (scl [-50],[1743,1872,1822,369,385,894,9,1354,1876,1369,1877,1878,201,60,200,203,1702,1262,1753,1805,596,1260,1470,460,1061,426,1446,1445,1349,16]),
  (scl [51],[1879,1788,14]),
  (scl [-80],[1880,394]),
  (scl [-10],[1880,1875,1101]),
  (scl [-226,225,-228],[1743,1872,1789,1881,1788,1880,1882,201,60,204,200,205,203,18,1465,1807,1426,1004,314,1699]),
  (scl [225,16,-228],[1872,1743,1789,1881,1788,1860,1883,7,1847,1476,83,270,269,1470,18,1465]),
  (scl [16,-228],[1743,1872,1860,1884,1856,106,7]),
  (scl [-228],[1743,1872,1882,1789,1881,1788,1885,354,1079,1462,32,144,145,1699,18,1465]),
  (scl [21],[1886,9]),
  (scl [-11],[1887,314]),
  (scl [-18],[1887,316]),
  (scl [-68],[1887,1263]),
  (scl [81],[1887,1367]),
  (scl [-75],[1887,1710]),
  (scl [128],[1887,1880,1382]),
  (scl [-76],[1891,404]),
  (scl [-47],[1892,1180]),
  (scl [127],[1893,1429]),
  (scl [-17,-225],[1880,1872,1743,1892,1894,1274,1362,1847,398,164,1704]),
  (scl [-225],[1887,1891,1788,1893,1889,1872,1743,1822,1895,1888,1882,1510,1526,1465,1183,1897,7,117,25,116,1702,1699,1750,874]),
  (scl [-16],[1898,1462]),
  (scl [-71],[1899,1369]),
  (scl [-46,-226],[1896,1893,1880,1887,1890,1900,1898,1743,1888,1882,1891,1788,1262,896,1261,1753,914,1354,334,596,1260,582,1259,16,1805,73,240,1699,1465]),
  (scl [-232,-226],[1882,1888,1880,1887,1788,1891,1898,1743,1872,69,231,1836,1465,1004,1699]),
  (scl [-226],[1822,1895,1901,1702,1902])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC26 : List Step := [
  (scl [17],[1903,1889,1899,7]),
  (scl [13],[1904,1898,1476]),
  ([],[1905,1904,1887,1840])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19,traceTableC20,traceTableC21,traceTableC22,traceTableC23,traceTableC24,traceTableC25,traceTableC26].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC0 : conflictTableC0.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC1 : conflictTableC1.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC2 : conflictTableC2.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC3 : conflictTableC3.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC4 : conflictTableC4.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC5 : conflictTableC5.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC6 : conflictTableC6.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC7 : conflictTableC7.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC8 : conflictTableC8.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC9 : conflictTableC9.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC10 : conflictTableC10.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC11 : conflictTableC11.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC12 : conflictTableC12.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC13 : conflictTableC13.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC14 : conflictTableC14.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC15 : conflictTableC15.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC16 : conflictTableC16.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC17 : conflictTableC17.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC18 : conflictTableC18.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC19 : conflictTableC19.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC20 : conflictTableC20.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC21 : conflictTableC21.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC22 : conflictTableC22.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC23 : conflictTableC23.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC24 : conflictTableC24.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC25 : conflictTableC25.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC26 : conflictTableC26.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC27 : conflictTableC27.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC28 : conflictTableC28.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC29 : conflictTableC29.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC30 : conflictTableC30.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC31 : conflictTableC31.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC32 : conflictTableC32.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC33 : conflictTableC33.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC34 : conflictTableC34.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC35 : conflictTableC35.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC36 : conflictTableC36.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC37 : conflictTableC37.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC38 : conflictTableC38.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC39 : conflictTableC39.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC40 : conflictTableC40.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC41 : conflictTableC41.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC42 : conflictTableC42.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC43 : conflictTableC43.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC44 : conflictTableC44.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC45 : conflictTableC45.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC46 : conflictTableC46.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC47 : conflictTableC47.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC48 : conflictTableC48.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC49 : conflictTableC49.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC50 : conflictTableC50.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC51 : conflictTableC51.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC52 : conflictTableC52.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC53 : conflictTableC53.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC1 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC2 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC3 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC4 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC5 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC6 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC7 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC8 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC9 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC10 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC11 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC12 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC13 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC14 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC15 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC16 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC17 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC18 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC19 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC20 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC21 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC22 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC23 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC24 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC25 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC26 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC27 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC28 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC29 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC30 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC31 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC32 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC33 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC34 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC35 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC36 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC37 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC38 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC39 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC40 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC41 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC42 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC43 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC44 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC45 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC46 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC47 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC48 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC49 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC50 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC51 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC52 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC53 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL10000
namespace FLTrial.K9RefinedL10000
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,4,6,7,8,9,10,11] [⟨127,-2⟩,⟨128,-2⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,2,4,6,7,8,9,10,12] [⟨127,-2⟩,⟨128,-2⟩,⟨179,-1⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨201,-2⟩],
  .ray [0,2,5,7,8,9,10,11,12] [⟨180,-1⟩,⟨205,-1⟩,⟨129,-2⟩,⟨203,-1⟩,⟨204,-2⟩,⟨202,-1⟩,⟨201,-2⟩],
  .ray [0,3,4,7,8,9,10,11,12] [⟨161,-1⟩,⟨209,-1⟩,⟨210,-1⟩,⟨144,-3⟩,⟨208,-1⟩,⟨207,-1⟩,⟨206,-3⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 4 [⟨19,1⟩,⟨20,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩],
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [1,2,3,4,5],
  .capacity [1,2,3,4,7],
  .capacity [1,2,3,4,8],
  .capacity [1,2,3,4,9],
  .capacity [1,2,3,4,10],
  .capacity [1,2,3,4,17],
  .capacity [1,2,3,4,19],
  .capacity [1,2,4,5,6],
  .capacity [1,2,4,5,7]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [1,2,4,5,8],
  .capacity [1,2,4,5,9],
  .capacity [1,2,4,5,10],
  .capacity [1,2,4,5,13],
  .capacity [1,2,4,5,14],
  .capacity [1,2,4,5,20],
  .capacity [1,2,4,6,10],
  .capacity [1,2,4,6,17],
  .capacity [1,2,4,6,19],
  .capacity [1,2,4,7,10],
  .capacity [1,2,4,7,17],
  .capacity [1,2,4,7,19],
  .capacity [1,2,4,8,10],
  .capacity [1,2,4,9,10],
  .capacity [1,2,4,9,13],
  .capacity [1,2,4,9,17]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [1,2,4,9,19],
  .capacity [1,2,4,10,11],
  .capacity [1,2,4,10,13],
  .capacity [1,2,4,10,16],
  .capacity [1,2,4,10,17],
  .capacity [1,2,4,10,19],
  .capacity [1,2,4,17,19],
  .capacity [1,2,5,9,10],
  .capacity [1,2,5,9,14],
  .capacity [1,2,5,10,13],
  .capacity [1,2,5,10,14],
  .capacity [1,3,4,5,7],
  .capacity [1,3,4,5,8],
  .capacity [1,3,4,5,9],
  .capacity [1,3,4,5,10],
  .capacity [1,3,4,5,12]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [1,3,4,5,13],
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,17],
  .capacity [1,3,4,6,10],
  .capacity [1,3,4,7,9],
  .capacity [1,3,4,7,10],
  .capacity [1,3,4,8,9],
  .capacity [1,3,4,8,10],
  .capacity [1,3,4,8,12],
  .capacity [1,3,4,9,10],
  .capacity [1,3,4,9,13],
  .capacity [1,3,4,10,12],
  .capacity [1,3,4,10,13],
  .capacity [1,3,4,10,15],
  .capacity [1,3,4,10,19],
  .capacity [1,3,5,9,14]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [1,3,5,10,13],
  .capacity [1,3,5,10,14],
  .capacity [1,4,5,7,9],
  .capacity [1,4,5,8,13],
  .capacity [1,4,5,9,13],
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,10,13],
  .capacity [1,4,5,10,14],
  .capacity [1,4,5,13,14],
  .capacity [1,4,6,8,10],
  .capacity [1,4,6,9,13],
  .capacity [1,4,8,9,10],
  .capacity [1,4,8,10,13],
  .capacity [1,4,8,10,15],
  .capacity [1,4,8,10,16],
  .capacity [1,4,8,10,17]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [1,4,9,10,13],
  .capacity [1,4,9,13,17],
  .capacity [1,5,6,10,14],
  .capacity [1,5,7,9,14],
  .capacity [1,5,8,10,14],
  .capacity [1,5,9,10,13],
  .capacity [1,5,9,10,14],
  .capacity [1,5,10,14,16],
  .capacity [2,3,4,5,6],
  .capacity [2,3,4,5,7],
  .capacity [2,3,4,5,8],
  .capacity [2,3,4,5,9],
  .capacity [2,3,4,5,10],
  .capacity [2,3,4,5,11],
  .capacity [2,3,4,5,12],
  .capacity [2,3,4,5,13]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [2,3,4,5,14],
  .capacity [2,3,4,5,17],
  .capacity [2,3,4,6,10],
  .capacity [2,3,4,7,8],
  .capacity [2,3,4,7,9],
  .capacity [2,3,4,7,10],
  .capacity [2,3,4,7,17],
  .capacity [2,3,4,8,9],
  .capacity [2,3,4,8,10],
  .capacity [2,3,4,8,17],
  .capacity [2,3,4,9,10],
  .capacity [2,3,4,9,13],
  .capacity [2,3,4,9,17],
  .capacity [2,3,4,10,11],
  .capacity [2,3,4,10,12],
  .capacity [2,3,4,10,13]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [2,3,4,10,17],
  .capacity [2,3,5,9,14],
  .capacity [2,3,5,10,13],
  .capacity [2,3,5,10,14],
  .capacity [2,4,5,6,8],
  .capacity [2,4,5,6,9],
  .capacity [2,4,5,6,10],
  .capacity [2,4,5,6,13],
  .capacity [2,4,5,6,14],
  .capacity [2,4,5,6,17],
  .capacity [2,4,5,7,8],
  .capacity [2,4,5,7,9],
  .capacity [2,4,5,7,10],
  .capacity [2,4,5,7,11],
  .capacity [2,4,5,7,13],
  .capacity [2,4,5,7,14]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [2,4,5,7,17],
  .capacity [2,4,5,8,9],
  .capacity [2,4,5,8,10],
  .capacity [2,4,5,8,13],
  .capacity [2,4,5,8,14],
  .capacity [2,4,5,9,10],
  .capacity [2,4,5,9,13],
  .capacity [2,4,5,9,14],
  .capacity [2,4,5,9,17],
  .capacity [2,4,5,10,11],
  .capacity [2,4,5,10,13],
  .capacity [2,4,5,10,14],
  .capacity [2,4,5,11,14],
  .capacity [2,4,5,13,14],
  .capacity [2,4,6,7,10],
  .capacity [2,4,6,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [2,4,6,10,11],
  .capacity [2,4,6,10,17],
  .capacity [2,4,7,8,10],
  .capacity [2,4,7,9,13],
  .capacity [2,4,7,9,17],
  .capacity [2,4,7,10,11],
  .capacity [2,4,7,10,13],
  .capacity [2,4,7,10,17],
  .capacity [2,4,7,11,17],
  .capacity [2,4,8,9,10],
  .capacity [2,4,8,10,11],
  .capacity [2,4,8,10,13],
  .capacity [2,4,8,10,17],
  .capacity [2,4,9,10,13],
  .capacity [2,4,9,10,17],
  .capacity [2,4,9,13,17]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,4,10,11,13],
  .capacity [2,4,10,13,17],
  .capacity [2,5,6,9,14],
  .capacity [2,5,6,10,13],
  .capacity [2,5,6,10,14],
  .capacity [2,5,7,9,14],
  .capacity [2,5,7,10,14],
  .capacity [2,5,8,9,10],
  .capacity [2,5,8,9,14],
  .capacity [2,5,8,10,13],
  .capacity [2,5,8,10,14],
  .capacity [2,5,9,10,13],
  .capacity [2,5,9,10,14],
  .capacity [2,5,9,14,16],
  .capacity [2,5,9,14,17],
  .capacity [2,5,10,11,14]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [2,5,10,13,14],
  .capacity [2,5,10,13,17],
  .capacity [2,5,10,14,17],
  .capacity [2,5,10,14,20],
  .capacity [3,4,5,6,8],
  .capacity [3,4,5,6,9],
  .capacity [3,4,5,6,14],
  .capacity [3,4,5,7,8],
  .capacity [3,4,5,7,9],
  .capacity [3,4,5,7,10],
  .capacity [3,4,5,7,12],
  .capacity [3,4,5,7,14],
  .capacity [3,4,5,7,17],
  .capacity [3,4,5,8,9],
  .capacity [3,4,5,8,10],
  .capacity [3,4,5,8,13]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [3,4,5,8,14],
  .capacity [3,4,5,8,17],
  .capacity [3,4,5,9,10],
  .capacity [3,4,5,9,12],
  .capacity [3,4,5,9,13],
  .capacity [3,4,5,9,14],
  .capacity [3,4,5,9,17],
  .capacity [3,4,5,10,12],
  .capacity [3,4,5,10,13],
  .capacity [3,4,5,10,14],
  .capacity [3,4,5,11,14],
  .capacity [3,4,5,12,13],
  .capacity [3,4,5,12,14],
  .capacity [3,4,5,12,17],
  .capacity [3,4,5,13,14],
  .capacity [3,4,5,13,17]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [3,4,5,13,19],
  .capacity [3,4,6,8,10],
  .capacity [3,4,6,9,10],
  .capacity [3,4,6,10,12],
  .capacity [3,4,7,8,10],
  .capacity [3,4,7,9,10],
  .capacity [3,4,7,9,17],
  .capacity [3,4,7,10,12],
  .capacity [3,4,7,10,13],
  .capacity [3,4,8,9,10],
  .capacity [3,4,8,9,13],
  .capacity [3,4,8,9,17],
  .capacity [3,4,8,10,12],
  .capacity [3,4,8,10,13],
  .capacity [3,4,8,10,17],
  .capacity [3,4,8,12,17]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def source15 : List Source := [
  .capacity [3,4,9,10,12],
  .capacity [3,4,9,10,13],
  .capacity [3,4,9,10,17],
  .capacity [3,4,9,13,17],
  .capacity [3,4,10,12,13],
  .capacity [3,4,10,12,17],
  .capacity [3,4,10,13,17],
  .capacity [3,5,6,9,14],
  .capacity [3,5,6,10,14],
  .capacity [3,5,7,9,14],
  .capacity [3,5,7,10,13],
  .capacity [3,5,7,10,14],
  .capacity [3,5,8,9,14],
  .capacity [3,5,8,10,13],
  .capacity [3,5,8,10,14],
  .capacity [3,5,9,10,13]
]
set_option maxHeartbeats 0 in
theorem oksource15 : source15.all checkSource = true := by decide +kernel
noncomputable def source16 : List Source := [
  .capacity [3,5,9,10,14],
  .capacity [3,5,9,12,14],
  .capacity [3,5,10,13,14],
  .capacity [3,5,10,14,16],
  .capacity [3,5,10,14,17],
  .capacity [3,5,10,14,19],
  .capacity [4,5,6,8,13],
  .capacity [4,5,6,9,13],
  .capacity [4,5,6,9,14],
  .capacity [4,5,6,10,14],
  .capacity [4,5,6,13,14],
  .capacity [4,5,7,9,13],
  .capacity [4,5,7,9,14],
  .capacity [4,5,7,9,17],
  .capacity [4,5,7,10,14],
  .capacity [4,5,8,9,13]
]
set_option maxHeartbeats 0 in
theorem oksource16 : source16.all checkSource = true := by decide +kernel
noncomputable def source17 : List Source := [
  .capacity [4,5,8,9,14],
  .capacity [4,5,8,10,13],
  .capacity [4,5,8,10,14],
  .capacity [4,5,8,13,14],
  .capacity [4,5,9,10,13],
  .capacity [4,5,9,10,14],
  .capacity [4,5,9,13,14],
  .capacity [4,5,9,13,17],
  .capacity [4,5,10,13,14],
  .capacity [4,5,10,14,16],
  .capacity [4,5,10,14,19],
  .capacity [4,5,13,14,17],
  .capacity [4,5,13,14,19],
  .capacity [4,6,8,10,13],
  .capacity [4,6,8,10,17],
  .capacity [4,6,9,10,13]
]
set_option maxHeartbeats 0 in
theorem oksource17 : source17.all checkSource = true := by decide +kernel
noncomputable def source18 : List Source := [
  .capacity [4,7,8,10,13],
  .capacity [4,7,9,10,13],
  .capacity [4,8,9,10,13],
  .capacity [4,8,10,13,17],
  .capacity [4,9,10,13,16],
  .capacity [4,9,10,13,17],
  .capacity [4,9,13,16,17],
  .capacity [4,9,13,16,19],
  .capacity [5,6,8,10,14],
  .capacity [5,7,8,10,14],
  .capacity [5,7,9,10,13],
  .capacity [5,7,9,10,14],
  .capacity [5,7,9,14,16],
  .capacity [5,8,9,10,13],
  .capacity [5,8,9,10,14],
  .capacity [5,9,10,13,17]
]
set_option maxHeartbeats 0 in
theorem oksource18 : source18.all checkSource = true := by decide +kernel
noncomputable def source19 : List Source := [
  .capacity [5,9,10,14,16],
  .capacity [5,10,14,16,19]
]
set_option maxHeartbeats 0 in
theorem oksource19 : source19.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14,source15,source16,source17,source18,source19].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource3 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource4 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource5 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource6 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource7 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource8 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource9 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource10 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource11 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource12 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource13 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource14 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource15 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource16 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource17 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource18 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource19 s hm)
noncomputable def units : List Lit := scl [1,-7,-12,-19,-141]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_eq : baseTable = sources.map (Source.clause 222) ++ units.map (fun l => [l]) := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 9))
    (h0 : a 0 = 0) (hg : (range 9).gcd a = 1) (hl : 16 ≤ a 8)
    (hseven : 9 = 7 → ¬ SevenShape a)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 222 (fun j => gap a j) (flagAssign a 9 222)) l) :
    20 ≤ (restrictedSumset ((range 9).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 9 222) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact Source.sat (by decide) a ha h0 hg hl hs hseven rows 222 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K9RefinedL10000

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL10000_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL10000_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL10000_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL10000_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10000.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL10000_141 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL10000.rows 222 (fun j => gap a j) (flagAssign a 9 222) 141 = true ↔ 3 * a 1 = 2 * a 2 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL10000.rows 222 a h0
    (flagAssign a 9 222) [(1,3),(2,-2)] (by decide) ⟨141,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL10000 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ ¬ (a 1 + a 6 = a 7) ∧ ¬ (3 * a 1 = 2 * a 2))) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4⟩ := hb
  apply FLTrial.K9RefinedL10000.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,true), (7,false), (12,false), (19,false), (141,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact (br_K9RefinedL10000_1 a h0).2 c0
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL10000_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9RefinedL10000_12 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9RefinedL10000_19 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c4 ((br_K9RefinedL10000_141 a h0).1 h))

end FLTrial.Step

theorem sub_H1 : OMA.R_arxiv_2402_01471_R3_H4_R1_H4_R1_H4_R1.H1 := FLTrial.Step.S9_K9RefinedL10000

end

section


namespace FreimanLevFastRup




























end FreimanLevFastRup

namespace FreimanLevLinear

open scoped BigOperators







instance {n : ℕ} (rows : ℕ → Row n) (core : List (ℕ × Bool)) (w : Conflict) :
    Decidable (valid rows core w) := by unfold valid; infer_instance


end FreimanLevLinear

namespace FreimanLevCertified

open FreimanLevFastRup FreimanLevLinear


instance {n : ℕ} (rows : ℕ → Row n) (limit : ℕ) (row : Clause × Conflict) :
    Decidable (certifyRow rows limit row) := by unfold certifyRow; infer_instance








end FreimanLevCertified

namespace FreimanLevFastRup





end FreimanLevFastRup

namespace FreimanLevCertified

open FreimanLevFastRup FreimanLevLinear


end FreimanLevCertified







namespace OMA.FLBridge

open Finset







section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha






end







section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha









end












































section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha





end





















end OMA.FLBridge

namespace FreimanLevBaseClause

open FreimanLevFastRup FreimanLevLinear FreimanLevCertified
open OMA.FLBridge
open scoped BigOperators
open Finset (range Ico)









instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (raw : Raw) (m : AtomMatch) :
    Decidable (MatchOK rows limit raw m) := by unfold MatchOK; infer_instance






instance (p q : ℕ × ℕ) : Decidable (nested p q) := by unfold nested; infer_instance



instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit t : ℕ) (matchesList : List AtomMatch) :
    Decidable (FreshOK rows limit t matchesList) := by unfold FreshOK; infer_instance







instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (pattern : List Raw)
    (ms : List AtomMatch) : Decidable (PatternOK rows limit pattern ms) := by
  unfold PatternOK
  infer_instance







instance (k : ℕ) (v : List ℕ) : Decidable (SmallRay k v) := by unfold SmallRay; infer_instance









instance {k : ℕ} (rows : ℕ → Row (k-1)) (limit : ℕ) (s : Source) :
    Decidable (s.good rows limit) := by cases s <;> unfold Source.good <;> infer_instance


end FreimanLevBaseClause
namespace FLTrial.K9RefinedL00011
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0,0,0,0],
  [1,0,-1,-1,0,0,0,0],
  [1,0,-1,-1,-1,0,0,0],
  [1,0,-1,-1,-1,-1,0,0],
  [1,0,-1,-1,-1,-1,-1,0],
  [1,0,-1,-1,-1,-1,-1,-1],
  [1,0,0,-1,0,0,0,0],
  [1,0,0,-1,-1,0,0,0],
  [1,0,0,-1,-1,-1,0,0],
  [1,0,0,-1,-1,-1,-1,0],
  [1,0,0,-1,-1,-1,-1,-1],
  [1,0,0,0,-1,0,0,0],
  [1,0,0,0,-1,-1,0,0],
  [1,0,0,0,-1,-1,-1,0],
  [1,0,0,0,-1,-1,-1,-1],
  [1,0,0,0,0,-1,0,0],
  [1,0,0,0,0,-1,-1,0],
  [1,0,0,0,0,-1,-1,-1],
  [1,0,0,0,0,0,-1,0],
  [1,0,0,0,0,0,-1,-1]
]
noncomputable def rowTableC1 : List (List Int) := [
  [1,0,0,0,0,0,0,-1],
  [1,1,0,-1,0,0,0,0],
  [1,1,0,-1,-1,0,0,0],
  [1,1,0,-1,-1,-1,0,0],
  [1,1,0,-1,-1,-1,-1,0],
  [1,1,0,-1,-1,-1,-1,-1],
  [0,-1,0,1,1,1,1,1],
  [0,-1,0,1,0,0,0,0],
  [0,-1,0,1,1,0,0,0],
  [0,-1,0,1,1,1,0,0],
  [0,-1,0,1,1,1,1,0],
  [1,1,0,0,-1,0,0,0],
  [1,1,0,0,-1,-1,0,0],
  [1,1,0,0,-1,-1,-1,0],
  [1,1,0,0,-1,-1,-1,-1],
  [0,-1,0,0,1,1,1,1],
  [0,-1,0,0,1,0,0,0],
  [0,-1,0,0,1,1,0,0],
  [0,-1,0,0,1,1,1,0],
  [1,1,0,0,0,-1,0,0]
]
noncomputable def rowTableC2 : List (List Int) := [
  [1,1,0,0,0,-1,-1,0],
  [1,1,0,0,0,-1,-1,-1],
  [0,-1,0,0,0,1,1,1],
  [0,-1,0,0,0,1,0,0],
  [0,-1,0,0,0,1,1,0],
  [1,1,0,0,0,0,-1,0],
  [1,1,0,0,0,0,-1,-1],
  [0,-1,0,0,0,0,1,1],
  [0,-1,0,0,0,0,1,0],
  [1,1,0,0,0,0,0,-1],
  [0,-1,0,0,0,0,0,1],
  [1,1,1,0,-1,0,0,0],
  [1,1,1,0,-1,-1,0,0],
  [1,1,1,0,-1,-1,-1,0],
  [1,1,1,0,-1,-1,-1,-1],
  [0,-1,-1,0,1,1,1,1],
  [0,0,-1,0,1,1,1,1],
  [0,-1,-1,0,1,0,0,0],
  [0,-1,-1,0,1,1,0,0],
  [0,-1,-1,0,1,1,1,0]
]
noncomputable def rowTableC3 : List (List Int) := [
  [0,0,-1,0,1,0,0,0],
  [0,0,-1,0,1,1,0,0],
  [0,0,-1,0,1,1,1,0],
  [1,1,1,0,0,-1,0,0],
  [1,1,1,0,0,-1,-1,0],
  [1,1,1,0,0,-1,-1,-1],
  [0,-1,-1,0,0,1,1,1],
  [0,0,-1,0,0,1,1,1],
  [0,-1,-1,0,0,1,0,0],
  [0,-1,-1,0,0,1,1,0],
  [0,0,-1,0,0,1,0,0],
  [0,0,-1,0,0,1,1,0],
  [1,1,1,0,0,0,-1,0],
  [1,1,1,0,0,0,-1,-1],
  [0,-1,-1,0,0,0,1,1],
  [0,0,-1,0,0,0,1,1],
  [0,-1,-1,0,0,0,1,0],
  [0,0,-1,0,0,0,1,0],
  [1,1,1,0,0,0,0,-1],
  [0,-1,-1,0,0,0,0,1]
]
noncomputable def rowTableC4 : List (List Int) := [
  [0,0,-1,0,0,0,0,1],
  [1,1,1,1,0,-1,0,0],
  [1,1,1,1,0,-1,-1,0],
  [1,1,1,1,0,-1,-1,-1],
  [0,-1,-1,-1,0,1,1,1],
  [0,0,-1,-1,0,1,1,1],
  [0,0,0,-1,0,1,1,1],
  [0,-1,-1,-1,0,1,0,0],
  [0,-1,-1,-1,0,1,1,0],
  [0,0,-1,-1,0,1,0,0],
  [0,0,-1,-1,0,1,1,0],
  [0,0,0,-1,0,1,0,0],
  [0,0,0,-1,0,1,1,0],
  [1,1,1,1,0,0,-1,0],
  [1,1,1,1,0,0,-1,-1],
  [0,-1,-1,-1,0,0,1,1],
  [0,0,-1,-1,0,0,1,1],
  [0,0,0,-1,0,0,1,1],
  [0,-1,-1,-1,0,0,1,0],
  [0,0,-1,-1,0,0,1,0]
]
noncomputable def rowTableC5 : List (List Int) := [
  [0,0,0,-1,0,0,1,0],
  [1,1,1,1,0,0,0,-1],
  [0,-1,-1,-1,0,0,0,1],
  [0,0,-1,-1,0,0,0,1],
  [0,0,0,-1,0,0,0,1],
  [1,1,1,1,1,0,-1,0],
  [1,1,1,1,1,0,-1,-1],
  [0,-1,-1,-1,-1,0,1,1],
  [0,0,-1,-1,-1,0,1,1],
  [0,0,0,-1,-1,0,1,1],
  [0,0,0,0,-1,0,1,1],
  [0,-1,-1,-1,-1,0,1,0],
  [0,0,-1,-1,-1,0,1,0],
  [0,0,0,-1,-1,0,1,0],
  [0,0,0,0,-1,0,1,0],
  [1,1,1,1,1,0,0,-1],
  [0,-1,-1,-1,-1,0,0,1],
  [0,0,-1,-1,-1,0,0,1],
  [0,0,0,-1,-1,0,0,1],
  [0,0,0,0,-1,0,0,1]
]
noncomputable def rowTableC6 : List (List Int) := [
  [1,1,1,1,1,1,0,-1],
  [0,-1,-1,-1,-1,-1,0,1],
  [0,0,-1,-1,-1,-1,0,1],
  [0,0,0,-1,-1,-1,0,1],
  [0,0,0,0,-1,-1,0,1],
  [0,0,0,0,0,-1,0,1],
  [1,-1,0,0,0,0,0,0],
  [2,-1,-1,0,0,0,0,0],
  [3,-1,-1,-1,0,0,0,0],
  [4,-1,-1,-1,-1,0,0,0],
  [5,-1,-1,-1,-1,-1,0,0],
  [6,-1,-1,-1,-1,-1,-1,0],
  [7,-1,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,-1,0,0],
  [5,-1,-1,-1,-1,0,0,0],
  [4,-1,-1,-1,0,0,0,0],
  [3,-1,-1,0,0,0,0,0],
  [2,-1,0,0,0,0,0,0]
]
noncomputable def rowTableC7 : List (List Int) := [
  [1,-2,0,0,0,0,0,0],
  [1,-1,-1,0,0,0,0,0],
  [3,-2,-2,-2,0,0,0,0],
  [2,-1,-1,-1,-1,0,0,0],
  [5,-2,-2,-2,-2,-2,0,0],
  [3,-1,-1,-1,-1,-1,-1,0],
  [7,-2,-2,-2,-2,-2,-2,-2],
  [9,-1,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1,0],
  [7,-1,-1,-1,-1,-1,0,0],
  [6,-1,-1,-1,-1,0,0,0],
  [5,-1,-1,-1,0,0,0,0],
  [4,-1,-1,0,0,0,0,0],
  [3,-1,0,0,0,0,0,0],
  [4,-1,-1,-1,-1,-1,-1,-1],
  [7,-2,-2,-2,-2,-2,-2,0],
  [3,-1,-1,-1,-1,-1,0,0],
  [5,-2,-2,-2,-2,0,0,0],
  [2,-1,-1,-1,0,0,0,0],
  [3,-2,-2,0,0,0,0,0]
]
noncomputable def rowTableC8 : List (List Int) := [
  [1,-3,0,0,0,0,0,0],
  [2,-3,-3,0,0,0,0,0],
  [1,-1,-1,-1,0,0,0,0],
  [4,-3,-3,-3,-3,0,0,0],
  [5,-3,-3,-3,-3,-3,0,0],
  [2,-1,-1,-1,-1,-1,-1,0],
  [7,-3,-3,-3,-3,-3,-3,-3],
  [10,-1,-1,-1,-1,-1,-1,-1],
  [9,-1,-1,-1,-1,-1,-1,0],
  [8,-1,-1,-1,-1,-1,0,0],
  [5,-1,-1,0,0,0,0,0],
  [6,-1,-1,-1,0,0,0,0],
  [7,-1,-1,-1,-1,0,0,0],
  [4,-1,0,0,0,0,0,0],
  [9,-2,-2,-2,-2,-2,-2,-2],
  [4,-1,-1,-1,-1,-1,-1,0],
  [7,-2,-2,-2,-2,-2,0,0],
  [3,-1,-1,-1,-1,0,0,0],
  [5,-2,-2,-2,0,0,0,0],
  [3,-2,0,0,0,0,0,0]
]
noncomputable def rowTableC9 : List (List Int) := [
  [8,-3,-3,-3,-3,-3,-3,-3],
  [7,-3,-3,-3,-3,-3,-3,0],
  [2,-1,-1,-1,-1,-1,0,0],
  [5,-3,-3,-3,-3,0,0,0],
  [4,-3,-3,-3,0,0,0,0],
  [2,-3,0,0,0,0,0,0],
  [1,-4,0,0,0,0,0,0],
  [1,-2,-2,0,0,0,0,0],
  [3,-4,-4,-4,0,0,0,0],
  [1,-1,-1,-1,-1,0,0,0],
  [5,-4,-4,-4,-4,-4,0,0],
  [3,-2,-2,-2,-2,-2,-2,0],
  [7,-4,-4,-4,-4,-4,-4,-4],
  [11,-1,-1,-1,-1,-1,-1,-1],
  [10,-1,-1,-1,-1,-1,-1,0],
  [5,-1,0,0,0,0,0,0],
  [6,-1,-1,0,0,0,0,0],
  [7,-1,-1,-1,0,0,0,0],
  [8,-1,-1,-1,-1,0,0,0],
  [9,-1,-1,-1,-1,-1,0,0]
]
noncomputable def rowTableC10 : List (List Int) := [
  [5,-1,-1,-1,-1,-1,-1,-1],
  [9,-2,-2,-2,-2,-2,-2,0],
  [7,-2,-2,-2,-2,0,0,0],
  [4,-1,-1,-1,-1,-1,0,0],
  [5,-2,-2,0,0,0,0,0],
  [3,-1,-1,-1,-1,-1,-1,-1],
  [8,-3,-3,-3,-3,-3,-3,0],
  [7,-3,-3,-3,-3,-3,0,0],
  [4,-3,-3,0,0,0,0,0],
  [5,-3,-3,-3,0,0,0,0],
  [2,-1,-1,-1,-1,-1,-1,-1],
  [7,-4,-4,-4,-4,-4,-4,0],
  [5,-4,-4,-4,-4,0,0,0],
  [3,-2,-2,-2,-2,-2,0,0],
  [3,-4,-4,0,0,0,0,0],
  [1,-5,0,0,0,0,0,0],
  [2,-5,-5,0,0,0,0,0],
  [3,-5,-5,-5,0,0,0,0],
  [4,-5,-5,-5,-5,0,0,0],
  [1,-1,-1,-1,-1,-1,0,0]
]
noncomputable def rowTableC11 : List (List Int) := [
  [6,-5,-5,-5,-5,-5,-5,0],
  [7,-5,-5,-5,-5,-5,-5,-5]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1,rowTableC2,rowTableC3,rowTableC4,rowTableC5,rowTableC6,rowTableC7,rowTableC8,rowTableC9,rowTableC10,rowTableC11].flatten
noncomputable def rows (i : ℕ) : Row 8 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List Clause := [
  scl [-141,-142,-143,-144,-145,-156,-155],
  scl [-141,-142,-143,-144,-145,-156,-175],
  scl [-141,-142,-143,-144,-157,-176,-175],
  scl [-141,-142,-143,-144,-145,-156,-201],
  scl [-141,-142,-143,-144,-157,-176,-201],
  scl [-161,-162,-163,-164,-165,-207,-206],
  scl [223,1,2,3,4,5,6],
  scl [224,7,8,9,10,11],
  scl [225,12,13,14,15],
  scl [226,16,17,18],
  scl [228,21],
  scl [230,32,33,34,35,36,37,38,39],
  scl [231,40,41,42,43,44,45],
  scl [232,46,47,48,49],
  scl [233,50,51],
  scl [234,52,53,54,55,56,57,58,59,60,61,62,63],
  scl [235,64,65,66,67,68,69,70,71,72],
  scl [236,73,74,75,76,77,78],
  scl [237,79,80,81],
  scl [238,82,83,84,85,86,87,88,89,90,91,92,93]
]
noncomputable def baseTableC1 : List Clause := [
  scl [239,94,95,96,97,98,99,100,101],
  scl [240,102,103,104,105],
  scl [242,116,117,118,119,120],
  scl [243,121,122,123,124,125,126],
  scl [-223,-224,-225,-226,-228],
  scl [-223,-224,-225,-226,-230],
  scl [-223,-224,-225,-226,-231],
  scl [-223,-224,-225,-226,-232],
  scl [-223,-224,-225,-226,-233],
  scl [-223,-224,-225,-226,-242],
  scl [-223,-224,-225,-226,-243],
  scl [-223,-224,-225,-228,-231],
  scl [-223,-224,-225,-228,-232],
  scl [-223,-224,-225,-228,-233],
  scl [-223,-224,-225,-228,-236],
  scl [-223,-224,-225,-228,-237],
  scl [-223,-224,-225,-228,-243],
  scl [-223,-224,-225,-231,-232],
  scl [-223,-224,-225,-232,-233],
  scl [-223,-224,-225,-233,-237]
]
noncomputable def baseTableC2 : List Clause := [
  scl [-223,-224,-226,-228,-230],
  scl [-223,-224,-226,-228,-231],
  scl [-223,-224,-226,-228,-232],
  scl [-223,-224,-226,-228,-233],
  scl [-223,-224,-226,-230,-232],
  scl [-223,-224,-226,-230,-233],
  scl [-223,-224,-226,-231,-232],
  scl [-223,-224,-226,-231,-233],
  scl [-223,-224,-226,-231,-234],
  scl [-223,-224,-226,-231,-235],
  scl [-223,-224,-226,-231,-236],
  scl [-223,-224,-226,-231,-237],
  scl [-223,-224,-226,-232,-233],
  scl [-223,-224,-226,-233,-235],
  scl [-223,-224,-226,-233,-237],
  scl [-223,-224,-226,-233,-243],
  scl [-223,-225,-226,-228,-230],
  scl [-223,-225,-226,-228,-231],
  scl [-223,-225,-226,-228,-232],
  scl [-223,-225,-226,-228,-233]
]
noncomputable def baseTableC3 : List Clause := [
  scl [-223,-225,-226,-228,-234],
  scl [-223,-225,-226,-228,-235],
  scl [-223,-225,-226,-228,-236],
  scl [-223,-225,-226,-228,-237],
  scl [-223,-225,-226,-228,-243],
  scl [-223,-225,-226,-230,-233],
  scl [-223,-225,-226,-231,-233],
  scl [-223,-225,-226,-232,-233],
  scl [-223,-225,-226,-233,-243],
  scl [-223,-225,-228,-230,-231],
  scl [-223,-225,-228,-230,-232],
  scl [-223,-225,-228,-230,-233],
  scl [-223,-225,-228,-230,-236],
  scl [-223,-225,-228,-230,-237],
  scl [-223,-225,-228,-231,-232],
  scl [-223,-225,-228,-231,-233],
  scl [-223,-225,-228,-231,-234],
  scl [-223,-225,-228,-231,-235],
  scl [-223,-225,-228,-231,-236],
  scl [-223,-225,-228,-231,-237]
]
noncomputable def baseTableC4 : List Clause := [
  scl [-223,-225,-228,-231,-243],
  scl [-223,-225,-228,-232,-233],
  scl [-223,-225,-228,-232,-243],
  scl [-223,-225,-228,-233,-243],
  scl [-223,-225,-228,-237,-243],
  scl [-223,-225,-230,-232,-233],
  scl [-223,-225,-231,-232,-233],
  scl [-223,-226,-228,-230,-232],
  scl [-223,-226,-228,-230,-233],
  scl [-223,-226,-228,-230,-234],
  scl [-223,-226,-228,-230,-235],
  scl [-223,-226,-228,-230,-236],
  scl [-223,-226,-228,-230,-237],
  scl [-223,-226,-228,-232,-233],
  scl [-223,-226,-228,-232,-234],
  scl [-223,-226,-228,-232,-235],
  scl [-223,-226,-228,-232,-236],
  scl [-223,-226,-228,-232,-237],
  scl [-223,-226,-228,-232,-239],
  scl [-223,-226,-228,-232,-243]
]
noncomputable def baseTableC5 : List Clause := [
  scl [-223,-226,-228,-233,-234],
  scl [-223,-226,-228,-233,-235],
  scl [-223,-226,-228,-233,-236],
  scl [-223,-226,-228,-233,-237],
  scl [-223,-226,-228,-233,-243],
  scl [-223,-226,-228,-234,-235],
  scl [-223,-226,-228,-234,-236],
  scl [-223,-226,-228,-234,-237],
  scl [-223,-226,-228,-235,-237],
  scl [-223,-226,-228,-236,-237],
  scl [-223,-226,-228,-237,-239],
  scl [-223,-226,-230,-232,-233],
  scl [-223,-226,-231,-237,-243],
  scl [-223,-226,-232,-233,-234],
  scl [-223,-226,-232,-233,-235],
  scl [-223,-226,-232,-233,-236],
  scl [-223,-226,-232,-233,-237],
  scl [-223,-226,-234,-237,-243],
  scl [-223,-226,-236,-237,-243],
  scl [-223,-232,-233,-237,-243]
]
noncomputable def baseTableC6 : List Clause := [
  scl [-224,-225,-226,-228,-230],
  scl [-224,-225,-226,-228,-231],
  scl [-224,-225,-226,-228,-232],
  scl [-224,-225,-226,-228,-233],
  scl [-224,-225,-226,-228,-234],
  scl [-224,-225,-226,-228,-235],
  scl [-224,-225,-226,-228,-236],
  scl [-224,-225,-226,-228,-237],
  scl [-224,-225,-226,-228,-242],
  scl [-224,-225,-226,-228,-243],
  scl [-224,-225,-226,-231,-232],
  scl [-224,-225,-226,-231,-233],
  scl [-224,-225,-226,-232,-233],
  scl [-224,-225,-226,-232,-236],
  scl [-224,-225,-226,-232,-237],
  scl [-224,-225,-226,-233,-243],
  scl [-224,-225,-228,-230,-231],
  scl [-224,-225,-228,-230,-232],
  scl [-224,-225,-228,-230,-233],
  scl [-224,-225,-228,-230,-236]
]
noncomputable def baseTableC7 : List Clause := [
  scl [-224,-225,-228,-230,-237],
  scl [-224,-225,-228,-231,-232],
  scl [-224,-225,-228,-231,-233],
  scl [-224,-225,-228,-231,-234],
  scl [-224,-225,-228,-231,-236],
  scl [-224,-225,-228,-231,-237],
  scl [-224,-225,-228,-231,-243],
  scl [-224,-225,-228,-232,-233],
  scl [-224,-225,-228,-232,-243],
  scl [-224,-225,-228,-233,-236],
  scl [-224,-225,-228,-233,-237],
  scl [-224,-225,-228,-233,-243],
  scl [-224,-225,-228,-237,-243],
  scl [-224,-225,-230,-232,-233],
  scl [-224,-225,-231,-232,-233],
  scl [-224,-226,-228,-230,-231],
  scl [-224,-226,-228,-230,-232],
  scl [-224,-226,-228,-230,-233],
  scl [-224,-226,-228,-230,-236],
  scl [-224,-226,-228,-231,-232]
]
noncomputable def baseTableC8 : List Clause := [
  scl [-224,-226,-228,-231,-233],
  scl [-224,-226,-228,-231,-236],
  scl [-224,-226,-228,-231,-237],
  scl [-224,-226,-228,-231,-243],
  scl [-224,-226,-228,-232,-233],
  scl [-224,-226,-228,-232,-237],
  scl [-224,-226,-228,-232,-243],
  scl [-224,-226,-228,-237,-243],
  scl [-224,-226,-230,-232,-233],
  scl [-224,-226,-230,-233,-243],
  scl [-224,-226,-231,-232,-233],
  scl [-224,-226,-231,-233,-243],
  scl [-224,-226,-232,-233,-235],
  scl [-224,-226,-232,-233,-243],
  scl [-225,-226,-228,-230,-231],
  scl [-225,-226,-228,-230,-232],
  scl [-225,-226,-228,-230,-233],
  scl [-225,-226,-228,-230,-234],
  scl [-225,-226,-228,-230,-235],
  scl [-225,-226,-228,-230,-236]
]
noncomputable def baseTableC9 : List Clause := [
  scl [-225,-226,-228,-230,-237],
  scl [-225,-226,-228,-230,-243],
  scl [-225,-226,-228,-231,-232],
  scl [-225,-226,-228,-231,-233],
  scl [-225,-226,-228,-231,-234],
  scl [-225,-226,-228,-231,-235],
  scl [-225,-226,-228,-231,-236],
  scl [-225,-226,-228,-231,-237],
  scl [-225,-226,-228,-231,-238],
  scl [-225,-226,-228,-231,-243],
  scl [-225,-226,-228,-232,-233],
  scl [-225,-226,-228,-232,-236],
  scl [-225,-226,-228,-232,-237],
  scl [-225,-226,-228,-232,-243],
  scl [-225,-226,-228,-233,-235],
  scl [-225,-226,-228,-233,-236],
  scl [-225,-226,-228,-233,-237],
  scl [-225,-226,-228,-233,-243],
  scl [-225,-226,-228,-235,-237],
  scl [-225,-226,-228,-235,-243]
]
noncomputable def baseTableC10 : List Clause := [
  scl [-225,-226,-228,-237,-243],
  scl [-225,-226,-230,-232,-233],
  scl [-225,-226,-231,-232,-233],
  scl [-225,-226,-232,-233,-235],
  scl [-225,-226,-232,-233,-237],
  scl [-225,-226,-232,-233,-243],
  scl [-225,-228,-230,-231,-232],
  scl [-225,-228,-230,-231,-233],
  scl [-225,-228,-230,-231,-237],
  scl [-225,-228,-230,-232,-233],
  scl [-225,-228,-230,-232,-237],
  scl [-225,-228,-231,-232,-233],
  scl [-225,-228,-231,-232,-237],
  scl [-225,-228,-231,-232,-243],
  scl [-225,-228,-231,-233,-243],
  scl [-225,-228,-231,-237,-243],
  scl [-225,-228,-232,-233,-243],
  scl [-225,-230,-231,-232,-233],
  scl [-225,-231,-232,-233,-237],
  scl [-226,-228,-230,-232,-233]
]
noncomputable def baseTableC11 : List Clause := [
  scl [-226,-228,-230,-232,-237],
  scl [-226,-228,-230,-233,-237],
  scl [-226,-228,-230,-235,-237],
  scl [-226,-228,-230,-237,-242],
  scl [-226,-228,-230,-237,-243],
  scl [-226,-228,-232,-233,-237],
  scl [-226,-228,-232,-233,-240],
  scl [-226,-228,-232,-233,-243],
  scl [-226,-230,-232,-233,-235],
  scl [-226,-230,-232,-233,-243],
  scl [-226,-232,-233,-235,-243],
  scl [-1],
  scl [-7],
  scl [-12],
  scl [19],
  scl [28]
]
noncomputable def baseTable : List Clause := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8,baseTableC9,baseTableC10,baseTableC11].flatten
noncomputable def conflictTableC0 : List (Clause × Conflict) := [
  (scl [16,13], ⟨0, 0, [(13,-1),(16,1)]⟩),
  (scl [19,17], ⟨0, 0, [(17,-1),(19,1)]⟩),
  (scl [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (scl [46,19], ⟨0, 0, [(19,-1),(46,1)]⟩),
  (scl [19,14], ⟨0, 0, [(14,-1),(19,1)]⟩),
  (scl [50,48,19], ⟨0, 0, [(48,1),(50,1)]⟩),
  (scl [47,43], ⟨0, 0, [(43,1),(47,1)]⟩),
  (scl [13,9], ⟨0, 0, [(9,-1),(13,1)]⟩),
  (scl [34,24,19,8], ⟨0, 0, [(8,-1),(19,1),(24,1),(34,-1)]⟩),
  (scl [49,28,19,8], ⟨0, 0, [(8,-1),(19,1),(28,-1),(49,1)]⟩),
  (scl [33,13], ⟨0, 0, [(13,-1),(33,1)]⟩),
  (scl [38,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(38,1)]⟩),
  (scl [38,25,19], ⟨0, 0, [(19,1),(25,-1),(38,-1)]⟩),
  (scl [39,28,19,16,8], ⟨0, 0, [(8,-2),(16,1),(19,1),(28,-1),(39,1)]⟩),
  (scl [35,28,21,19,16,8], ⟨0, 0, [(8,-2),(16,1),(19,1),(21,1),(28,-1),(35,-1)]⟩),
  (scl [45,33,28,19,16,8], ⟨0, 0, [(8,-2),(16,1),(19,1),(28,-1),(45,1)]⟩)
]
noncomputable def conflictTableC1 : List (Clause × Conflict) := [
  (scl [34,28,19,16,8], ⟨0, 0, [(8,-1),(16,1),(19,1),(28,-1),(34,-1)]⟩),
  (scl [38,28,16,8], ⟨0, 0, [(8,-1),(16,1),(28,-1),(38,1)]⟩),
  (scl [16,9], ⟨0, 0, [(9,-1),(16,1)]⟩),
  (scl [40,13], ⟨0, 0, [(13,-1),(40,1)]⟩),
  (scl [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (scl [19,15], ⟨0, 0, [(15,-1),(19,1)]⟩),
  (scl [19,18], ⟨0, 0, [(18,-1),(19,1)]⟩),
  (scl [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (scl [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (scl [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (scl [66,81,45], ⟨0, 0, [(45,1),(66,1),(81,1)]⟩),
  (scl [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (scl [81,-1,48,45,16], ⟨1, 1, [(16,1),(45,1),(48,-1),(81,1)]⟩),
  (scl [81,139,140,48,16,-45], ⟨45, 1, [(16,-1),(48,1),(81,-1),(139,1),(140,-1)]⟩),
  (scl [79,42,16], ⟨0, 0, [(42,-1),(79,1)]⟩),
  (scl [66,42], ⟨0, 0, [(42,-1),(66,1)]⟩)
]
noncomputable def conflictTableC2 : List (Clause × Conflict) := [
  (scl [75,42,16], ⟨0, 0, [(16,1),(42,-1),(75,-1)]⟩),
  (scl [80,42,19,16], ⟨0, 0, [(16,1),(42,-1),(80,-1)]⟩),
  (scl [78,-71,19,16], ⟨71, 1, [(16,-1),(19,1),(78,1)]⟩),
  (scl [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (scl [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (scl [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩),
  (scl [74,67], ⟨0, 0, [(67,1),(74,1)]⟩),
  (scl [80,-1,50], ⟨1, 1, [(50,1),(80,1)]⟩),
  (scl [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (scl [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (scl [72,75,51,16], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [74,56,13], ⟨0, 0, [(13,-1),(56,1),(74,1)]⟩),
  (scl [60,77,13], ⟨0, 0, [(60,1),(77,-1)]⟩),
  (scl [57,66,44,13], ⟨0, 0, [(13,-1),(57,1),(66,1)]⟩),
  (scl [71,63], ⟨0, 0, [(63,1),(71,-1)]⟩),
  (scl [72,63], ⟨0, 0, [(63,1),(72,-1)]⟩)
]
noncomputable def conflictTableC3 : List (Clause × Conflict) := [
  (scl [63,67,50,13], ⟨0, 0, [(13,-1),(50,1),(63,-1),(67,1)]⟩),
  (scl [57,68], ⟨0, 0, [(57,1),(68,-1)]⟩),
  (scl [71,62], ⟨0, 0, [(62,1),(71,-1)]⟩),
  (scl [45,39], ⟨0, 0, [(39,1),(45,-1)]⟩),
  (scl [54,34], ⟨0, 0, [(34,-1),(54,1)]⟩),
  (scl [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (scl [72,51,55,8], ⟨0, 0, [(8,-1),(51,1),(55,1),(72,1)]⟩),
  (scl [63,51,67], ⟨0, 0, [(51,1),(63,1),(67,-1)]⟩),
  (scl [77,63,13], ⟨0, 0, [(63,1),(77,-1)]⟩),
  (scl [63,78,13], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [13,8,-92], ⟨92, 1, [(8,1),(13,-1)]⟩),
  (scl [61,28,8,-144], ⟨144, 1, [(8,2),(28,1),(61,1)]⟩),
  (scl [61,-2,8], ⟨2, 1, [(8,1),(61,1)]⟩),
  (scl [61,28,8,-142], ⟨142, 1, [(8,1),(28,1),(61,1)]⟩),
  (scl [59,13,8,-144], ⟨144, 1, [(8,1),(13,1),(59,1)]⟩),
  (scl [55,-75,13], ⟨75, 1, [(13,1),(55,-1)]⟩)
]
noncomputable def conflictTableC4 : List (Clause × Conflict) := [
  (scl [-49,34,13], ⟨49, 1, [(13,1),(34,-1)]⟩),
  (scl [75,63,51,13], ⟨0, 0, [(51,1),(63,1),(75,-1)]⟩),
  (scl [72,57,51,141], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [58,37], ⟨0, 0, [(37,1),(58,-1)]⟩),
  (scl [52,37], ⟨0, 0, [(37,1),(52,1)]⟩),
  (scl [144,8,-142], ⟨142, 1, [(8,-1),(144,1)]⟩),
  (scl [144,37,28,13,8,-145], ⟨145, 1, [(8,-1),(13,2),(28,-1),(37,1),(144,2)]⟩),
  (scl [60,39], ⟨0, 0, [(39,1),(60,-1)]⟩),
  (scl [53,13], ⟨0, 0, [(13,-1),(53,1)]⟩),
  (scl [32,8], ⟨0, 0, [(8,-1),(32,1)]⟩),
  (scl [43,36], ⟨0, 0, [(36,1),(43,-1)]⟩),
  (scl [62,69,28,8], ⟨0, 0, [(62,1),(69,-1)]⟩),
  (scl [69,28,13,8], ⟨0, 0, [(8,1),(13,-1),(28,1),(69,-1)]⟩),
  (scl [32,9], ⟨0, 0, [(9,-1),(32,1)]⟩),
  (scl [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (scl [59,9,-163], ⟨163, 1, [(9,1),(59,1)]⟩)
]
noncomputable def conflictTableC5 : List (Clause × Conflict) := [
  (scl [61,44,9,-163], ⟨163, 1, [(9,1),(44,1),(61,1)]⟩),
  (scl [24,9], ⟨0, 0, [(9,-1),(24,1)]⟩),
  (scl [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (scl [53,28,9], ⟨0, 0, [(9,-1),(53,1)]⟩),
  (scl [60,78,44], ⟨0, 0, [(44,-1),(60,1),(78,-1)]⟩),
  (scl [72,78], ⟨0, 0, [(72,1),(78,-1)]⟩),
  (scl [60,78,37], ⟨0, 0, [(37,-1),(60,1),(78,-1)]⟩),
  (scl [67,81,24,8], ⟨0, 0, [(8,-1),(24,1),(67,1),(81,-1)]⟩),
  (scl [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (scl [70,45], ⟨0, 0, [(45,1),(70,-1)]⟩),
  (scl [75,56], ⟨0, 0, [(56,1),(75,-1)]⟩),
  (scl [75,57,37,24,8], ⟨0, 0, [(57,1),(75,-1)]⟩),
  (scl [75,43], ⟨0, 0, [(43,1),(75,-1)]⟩),
  (scl [75,81,45], ⟨0, 0, [(45,1),(75,-1),(81,1)]⟩),
  (scl [3,8], ⟨0, 0, [(3,-1),(8,1)]⟩),
  (scl [4,8], ⟨0, 0, [(4,-1),(8,1)]⟩)
]
noncomputable def conflictTableC6 : List (Clause × Conflict) := [
  (scl [-61,2,8], ⟨61, 1, [(2,1),(8,-1)]⟩),
  (scl [78,-70,24,8], ⟨70, 1, [(8,1),(24,-1),(78,1)]⟩),
  (scl [71,2,24,-37], ⟨37, 1, [(2,1),(24,-1),(71,-1)]⟩),
  (scl [4,9], ⟨0, 0, [(4,-1),(9,1)]⟩),
  (scl [51,98,28], ⟨0, 0, [(28,1),(51,-1),(98,1)]⟩),
  (scl [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (scl [44,37,28,9,-161], ⟨161, 1, [(9,1),(28,1),(37,1),(44,1)]⟩),
  (scl [163,44,37,28,9,-165], ⟨165, 1, [(9,2),(28,2),(37,-1),(44,-1),(163,3)]⟩),
  (scl [163,44,37,28,9,-164], ⟨164, 1, [(9,1),(28,1),(37,-2),(44,1),(163,3)]⟩),
  (scl [163,44,37,28,9,-162], ⟨162, 1, [(9,-1),(28,2),(37,-1),(44,-1),(163,3)]⟩),
  (scl [163,3,-37], ⟨37, 1, [(3,-1),(163,1)]⟩),
  (scl [52,3,28], ⟨0, 0, [(3,-1),(52,1)]⟩),
  (scl [2,28,-142], ⟨142, 1, [(2,1),(28,1)]⟩),
  (scl [2,28,9,-183], ⟨183, 1, [(2,1),(9,1),(28,1)]⟩),
  (scl [62,3,9], ⟨0, 0, [(3,-1),(9,1),(62,1)]⟩),
  (scl [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩)
]
noncomputable def conflictTableC7 : List (Clause × Conflict) := [
  (scl [39,24,8], ⟨0, 0, [(8,-1),(24,1),(39,1)]⟩),
  (scl [2,36,24], ⟨0, 0, [(2,-1),(24,1),(36,1)]⟩),
  (scl [4,23], ⟨0, 0, [(4,-1),(23,1)]⟩),
  (scl [4,77,-25], ⟨25, 1, [(4,1),(77,-1)]⟩),
  (scl [4,44,-190], ⟨190, 1, [(4,1),(44,1)]⟩),
  (scl [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (scl [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (scl [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (scl [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (scl [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (scl [45,35,21], ⟨0, 0, [(21,1),(35,-1),(45,-1)]⟩),
  (scl [47,42], ⟨0, 0, [(42,-1),(47,1)]⟩),
  (scl [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (scl [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩),
  (scl [40,34,19], ⟨0, 0, [(34,-1),(40,1)]⟩),
  (scl [40,35,21,19], ⟨0, 0, [(35,-1),(40,1)]⟩)
]
noncomputable def conflictTableC8 : List (Clause × Conflict) := [
  (scl [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (scl [44,34,19], ⟨0, 0, [(19,1),(34,-1),(44,-1)]⟩),
  (scl [74,47], ⟨0, 0, [(47,-1),(74,1)]⟩),
  (scl [44,19,-41], ⟨41, 1, [(19,1),(44,-1)]⟩),
  (scl [-7,47,28,21,19], ⟨7, 1, [(19,1),(21,1),(28,-1),(47,-1)]⟩),
  (scl [110,-47,37,28,21,19], ⟨47, 2, [(19,1),(21,1),(28,-1),(37,-1),(110,-1)]⟩),
  (scl [49,37,28,21,19,-110], ⟨110, 1, [(19,1),(21,-1),(28,-1),(37,-1),(49,2)]⟩),
  (scl [49,44,19,-16], ⟨16, 1, [(19,1),(44,-1),(49,1)]⟩),
  (scl [-44,41,19], ⟨44, 1, [(19,1),(41,-1)]⟩),
  (scl [52,32], ⟨0, 0, [(32,-1),(52,1)]⟩),
  (scl [65,44,19], ⟨0, 0, [(19,-1),(44,1),(65,1)]⟩),
  (scl [66,-1,44,21,19], ⟨1, 1, [(19,1),(21,1),(44,-1),(66,-1)]⟩),
  (scl [72,53,37,19], ⟨0, 0, [(37,1),(53,1),(72,1)]⟩),
  (scl [64,40], ⟨0, 0, [(40,-1),(64,1)]⟩),
  (scl [62,68,47,37], ⟨0, 0, [(37,1),(47,1),(62,-1),(68,1)]⟩),
  (scl [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩)
]
noncomputable def conflictTableC9 : List (Clause × Conflict) := [
  (scl [60,71,37,19], ⟨0, 0, [(37,-1),(60,1),(71,-1)]⟩),
  (scl [53,37,16], ⟨0, 0, [(16,-1),(37,1),(53,1)]⟩),
  (scl [68,55,37], ⟨0, 0, [(37,1),(55,1),(68,1)]⟩),
  (scl [51,125,37,16], ⟨0, 0, [(37,-1),(51,1),(125,-1)]⟩),
  (scl [51,54,-1,47,37,16], ⟨1, 1, [(16,1),(37,-1),(47,1),(51,1),(54,-1)]⟩),
  (scl [51,120,32], ⟨0, 0, [(32,1),(51,1),(120,-1)]⟩),
  (scl [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (scl [51,69,21,16], ⟨0, 0, [(16,-1),(21,1),(51,1),(69,-1)]⟩),
  (scl [51,117,32,28,21], ⟨0, 0, [(21,-1),(32,1),(117,-1)]⟩),
  (scl [51,118,32,28,21], ⟨0, 0, [(21,-1),(32,1),(118,-1)]⟩),
  (scl [116,51,49,32,28,19], ⟨0, 0, [(32,1),(51,1),(116,1)]⟩),
  (scl [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (scl [68,81,19,16], ⟨0, 0, [(68,1),(81,-1)]⟩),
  (scl [-7,41,28,19,16], ⟨7, 1, [(16,1),(19,1),(28,-1),(41,-1)]⟩),
  (scl [51,45,21,19,16], ⟨0, 0, [(16,1),(21,-1),(45,1),(51,-1)]⟩),
  (scl [57,81,19,16], ⟨0, 0, [(57,1),(81,-1)]⟩)
]
noncomputable def conflictTableC10 : List (Clause × Conflict) := [
  (scl [81,55,41], ⟨0, 0, [(41,1),(55,-1),(81,-1)]⟩),
  (scl [60,81,41,21], ⟨0, 0, [(21,-1),(41,1),(60,1),(81,-1)]⟩),
  (scl [81,42,21,19,16,-139], ⟨139, 1, [(16,1),(19,1),(21,2),(42,-1),(81,1)]⟩),
  (scl [42,21,19,16,-140], ⟨140, 1, [(16,1),(19,1),(21,1),(42,-1)]⟩),
  (scl [80,127,21], ⟨0, 0, [(21,-1),(80,-1),(127,1)]⟩),
  (scl [51,37,21,13], ⟨0, 0, [(13,-1),(21,1),(37,-1),(51,1)]⟩),
  (scl [51,44,21,13], ⟨0, 0, [(13,-1),(21,1),(44,-1),(51,1)]⟩),
  (scl [116,51,44,24], ⟨0, 0, [(24,-1),(44,-1),(51,1),(116,1)]⟩),
  (scl [44,37,13,-141], ⟨141, 1, [(13,1),(37,1),(44,1)]⟩),
  (scl [59,44,37,28,13,-145], ⟨145, 1, [(13,5),(28,-2),(37,1),(44,1),(59,2)]⟩),
  (scl [28,13,-24], ⟨24, 1, [(13,1),(28,-1)]⟩),
  (scl [59,13,-142], ⟨142, 1, [(13,1),(59,1)]⟩),
  (scl [-8,44,28,13], ⟨8, 1, [(13,1),(28,-1),(44,1)]⟩),
  (scl [142,-59,13], ⟨59, 1, [(13,-1),(142,1)]⟩),
  (scl [61,44,13,-142], ⟨142, 1, [(13,1),(44,1),(61,1)]⟩),
  (scl [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩)
]
noncomputable def conflictTableC11 : List (Clause × Conflict) := [
  (scl [76,63,51,44,37,13], ⟨0, 0, [(37,-1),(51,1),(63,1),(76,-1)]⟩),
  (scl [76,56,44,37,13], ⟨0, 0, [(44,-1),(56,1),(76,-1)]⟩),
  (scl [49,13,-34], ⟨34, 1, [(13,1),(49,-1)]⟩),
  (scl [4,13], ⟨0, 0, [(4,-1),(13,1)]⟩),
  (scl [51,3,28,21], ⟨0, 0, [(3,-1),(21,1),(28,-1),(51,1)]⟩),
  (scl [64,13], ⟨0, 0, [(13,-1),(64,1)]⟩),
  (scl [81,2,21], ⟨0, 0, [(2,-1),(21,1),(81,1)]⟩),
  (scl [38,13,-127], ⟨127, 1, [(13,1),(38,1)]⟩),
  (scl [142,39,13], ⟨0, 0, [(13,1),(39,1),(142,-1)]⟩),
  (scl [32,13], ⟨0, 0, [(13,-1),(32,1)]⟩),
  (scl [141,2,13,-145], ⟨145, 1, [(2,2),(13,2),(141,1)]⟩),
  (scl [-44,144,2,13], ⟨44, 1, [(2,-1),(13,-1),(144,1)]⟩),
  (scl [51,126,2,13,-144], ⟨144, 1, [(2,1),(13,1),(51,1),(126,-1)]⟩),
  (scl [3,39,28,13], ⟨0, 0, [(3,-1),(13,1),(28,-1),(39,1)]⟩),
  (scl [51,28,13,123], ⟨0, 0, [(28,-1),(51,1),(123,-1)]⟩),
  (scl [3,37,-163], ⟨163, 1, [(3,1),(37,1)]⟩)
]
noncomputable def conflictTableC12 : List (Clause × Conflict) := [
  (scl [51,124,28,13], ⟨0, 0, [(28,-1),(51,1),(124,-1)]⟩),
  (scl [60,70], ⟨0, 0, [(60,1),(70,-1)]⟩),
  (scl [60,75,51,37], ⟨0, 0, [(37,-1),(51,1),(60,1),(75,-1)]⟩),
  (scl [75,-61,42,13], ⟨61, 1, [(13,-1),(42,1),(75,1)]⟩),
  (scl [62,-1,13], ⟨1, 1, [(13,1),(62,1)]⟩),
  (scl [158,141,-62,37,28,13], ⟨62, 2, [(13,-2),(28,2),(37,2),(141,-3),(158,1)]⟩),
  (scl [57,67], ⟨0, 0, [(57,1),(67,-1)]⟩),
  (scl [76,57,13], ⟨0, 0, [(57,1),(76,-1)]⟩),
  (scl [51,141,142,28,19,13,-155], ⟨155, 1, [(13,1),(19,1),(28,-1),(51,-1),(141,1),(142,1)]⟩),
  (scl [45,37,19,13], ⟨0, 0, [(13,-1),(19,1),(37,-1),(45,1)]⟩),
  (scl [71,57,51,141,37,19], ⟨0, 0, [(19,1),(57,1),(71,-1),(141,-1)]⟩),
  (scl [54,19,13,-142], ⟨142, 1, [(13,1),(19,1),(54,-1)]⟩),
  (scl [60,51,81,141,13], ⟨0, 0, [(13,1),(51,1),(60,1),(81,-1),(141,-1)]⟩),
  (scl [37,28,8,-141], ⟨141, 1, [(8,1),(28,1),(37,1)]⟩),
  (scl [60,51,97,37,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-2),(51,1),(60,1),(97,-1)]⟩),
  (scl [60,51,96,28,13], ⟨0, 0, [(28,-1),(51,1),(60,1),(96,-1)]⟩)
]
noncomputable def conflictTableC13 : List (Clause × Conflict) := [
  (scl [60,51,95,28,13], ⟨0, 0, [(13,-1),(28,-1),(51,1),(60,1),(95,1)]⟩),
  (scl [51,54,-61,47,28,13,8], ⟨61, 1, [(8,-1),(13,1),(28,-1),(47,1),(51,1),(54,-1)]⟩),
  (scl [63,51,81,47,37,28,13,8], ⟨0, 0, [(13,-1),(37,-1),(47,1),(51,2),(63,1),(81,-1)]⟩),
  (scl [51,56,81,47,37,28,13,8], ⟨0, 0, [(13,-1),(37,-1),(47,1),(51,1),(56,1),(81,-1)]⟩),
  (scl [57,51,81,47,13], ⟨0, 0, [(13,-1),(47,1),(51,1),(57,1),(81,-1)]⟩),
  (scl [72,77,37,13], ⟨0, 0, [(72,1),(77,-1)]⟩),
  (scl [77,51,47,8,-144], ⟨144, 1, [(8,1),(47,1),(51,1),(77,1)]⟩),
  (scl [142,47,37,13,8,-155], ⟨155, 1, [(8,1),(13,1),(37,1),(47,1),(142,1)]⟩),
  (scl [51,142,47,37,28,13,8,-156], ⟨156, 1, [(8,1),(13,2),(28,-1),(37,1),(47,2),(51,2),(142,2)]⟩),
  (scl [72,75,51,37,28,13,8], ⟨0, 0, [(51,1),(72,1),(75,-1)]⟩),
  (scl [71,75,47,37,28,13,8], ⟨0, 0, [(13,-1),(47,1),(71,-1),(75,1)]⟩),
  (scl [51,65,55,28,8], ⟨0, 0, [(55,-1),(65,1)]⟩),
  (scl [55,47,37,28,13,8,-158], ⟨158, 1, [(8,3),(13,2),(28,1),(37,1),(47,2),(55,-2)]⟩),
  (scl [176,122,141,47], ⟨0, 0, [(47,-1),(122,-1),(141,-3),(176,1)]⟩),
  (scl [176,141,47,19,-175], ⟨175, 1, [(19,-2),(47,2),(141,1),(176,2)]⟩),
  (scl [176,19,-157], ⟨157, 1, [(19,-1),(176,1)]⟩)
]
noncomputable def conflictTableC14 : List (Clause × Conflict) := [
  (scl [51,42,19], ⟨0, 0, [(19,1),(42,-1),(51,-1)]⟩),
  (scl [43,37,19,13], ⟨0, 0, [(13,-1),(19,1),(37,-1),(43,1)]⟩),
  (scl [37,25,19], ⟨0, 0, [(19,1),(25,-1),(37,-1)]⟩),
  (scl [81,142,2,19,13,-155], ⟨155, 1, [(2,1),(13,1),(19,1),(81,-1),(142,1)]⟩),
  (scl [121,51,2,13], ⟨0, 0, [(2,-1),(51,1),(121,1)]⟩),
  (scl [51,122,2,13], ⟨0, 0, [(51,1),(122,-1)]⟩),
  (scl [70,51,-55,44,13], ⟨55, 1, [(13,1),(44,1),(51,-1),(70,-1)]⟩),
  (scl [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (scl [44,35,21], ⟨0, 0, [(21,1),(35,-1),(44,-1)]⟩),
  (scl [43,35,13], ⟨0, 0, [(13,-1),(35,1),(43,1)]⟩),
  (scl [98,47,28], ⟨0, 0, [(28,1),(47,1),(98,1)]⟩),
  (scl [48,42,13], ⟨0, 0, [(13,-1),(42,1),(48,1)]⟩),
  (scl [79,104,28], ⟨0, 0, [(28,1),(79,1),(104,1)]⟩),
  (scl [79,102,141,28], ⟨0, 0, [(79,-1),(102,1)]⟩),
  (scl [79,103,141,28], ⟨0, 0, [(28,1),(79,1),(103,1),(141,-1)]⟩),
  (scl [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩)
]
noncomputable def conflictTableC15 : List (Clause × Conflict) := [
  (scl [127,58,13], ⟨0, 0, [(13,-1),(58,-1),(127,1)]⟩),
  (scl [77,56,13], ⟨0, 0, [(56,1),(77,-1)]⟩),
  (scl [60,65], ⟨0, 0, [(60,1),(65,1)]⟩),
  (scl [48,13,-35], ⟨35, 1, [(13,1),(48,-1)]⟩),
  (scl [72,57], ⟨0, 0, [(57,1),(72,-1)]⟩),
  (scl [63,66,47], ⟨0, 0, [(47,-1),(63,1),(66,1)]⟩),
  (scl [80,55,13], ⟨0, 0, [(13,1),(55,-1),(80,-1)]⟩),
  (scl [125,13,-21], ⟨21, 1, [(13,1),(125,-1)]⟩),
  (scl [57,65,28,8], ⟨0, 0, [(8,-1),(57,1),(65,1)]⟩),
  (scl [127,45,19], ⟨0, 0, [(19,1),(45,1),(127,-1)]⟩),
  (scl [52,13], ⟨0, 0, [(13,-1),(52,1)]⟩),
  (scl [72,51,58,47,24,13,8], ⟨0, 0, [(8,-1),(47,1),(51,1),(58,-1),(72,1)]⟩),
  (scl [155,47,2,13,-141], ⟨141, 1, [(2,-1),(13,-1),(47,-1),(155,1)]⟩),
  (scl [60,72,75,47,28,19,13,8], ⟨0, 0, [(19,1),(47,-1),(72,1),(75,-1)]⟩),
  (scl [60,66,47,28,19,8], ⟨0, 0, [(8,-1),(19,1),(28,-1),(47,-1),(60,1),(66,1)]⟩),
  (scl [71,75,58,47,28,13,8], ⟨0, 0, [(13,-1),(47,1),(71,-1),(75,1)]⟩)
]
noncomputable def conflictTableC16 : List (Clause × Conflict) := [
  (scl [60,69,19], ⟨0, 0, [(60,1),(69,-1)]⟩),
  (scl [66,55], ⟨0, 0, [(55,-1),(66,1)]⟩),
  (scl [71,55,47], ⟨0, 0, [(47,1),(55,-1),(71,-1)]⟩),
  (scl [71,57,47,28,8], ⟨0, 0, [(8,-1),(47,1),(57,1),(71,-1)]⟩),
  (scl [79,105,143,142], ⟨0, 0, [(79,2),(105,2),(142,1),(143,-1)]⟩),
  (scl [70,57], ⟨0, 0, [(57,1),(70,-1)]⟩),
  (scl [65,34], ⟨0, 0, [(34,-1),(65,1)]⟩),
  (scl [57,78,13], ⟨0, 0, [(57,1),(78,-1)]⟩),
  (scl [60,75,51,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(51,1),(60,1),(75,-1)]⟩),
  (scl [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (scl [63,66,50], ⟨0, 0, [(50,-1),(63,1),(66,1)]⟩),
  (scl [60,75,50,13], ⟨0, 0, [(13,-1),(50,1),(60,-1),(75,1)]⟩),
  (scl [60,74,50,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(50,-1),(60,1),(74,1)]⟩),
  (scl [81,142,50], ⟨0, 0, [(50,1),(81,1),(142,-1)]⟩),
  (scl [76,56,28,13,8], ⟨0, 0, [(8,-1),(13,1),(28,-1),(56,1),(76,-1)]⟩),
  (scl [76,79], ⟨0, 0, [(76,1),(79,1)]⟩)
]
noncomputable def conflictTableC17 : List (Clause × Conflict) := [
  (scl [69,34,19], ⟨0, 0, [(19,1),(34,-1),(69,-1)]⟩),
  (scl [19,8,-114], ⟨114, 1, [(8,1),(19,-1)]⟩),
  (scl [45,8,-25], ⟨25, 1, [(8,1),(45,-1)]⟩),
  (scl [78,2,19], ⟨0, 0, [(2,-1),(19,1),(78,1)]⟩),
  (scl [142,35,19,13], ⟨0, 0, [(13,1),(19,1),(35,-1),(142,-1)]⟩),
  (scl [75,48], ⟨0, 0, [(48,1),(75,-1)]⟩),
  (scl [121,51,16,8], ⟨0, 0, [(8,-2),(16,1),(51,1),(121,1)]⟩),
  (scl [157,2,33,-141], ⟨141, 1, [(2,-1),(33,-1),(157,1)]⟩),
  (scl [2,38,24], ⟨0, 0, [(2,-1),(24,1),(38,1)]⟩),
  (scl [3,44,33], ⟨0, 0, [(3,-1),(33,1),(44,1)]⟩),
  (scl [141,28,8,-37], ⟨37, 1, [(8,-1),(28,-1),(141,1)]⟩),
  (scl [144,142,43,35,28], ⟨0, 0, [(28,-1),(35,1),(43,2),(142,1),(144,-1)]⟩),
  (scl [43,8,-26], ⟨26, 1, [(8,1),(43,-1)]⟩),
  (scl [-44,24,8], ⟨44, 1, [(8,1),(24,-1)]⟩),
  (scl [3,32], ⟨0, 0, [(3,-1),(32,1)]⟩),
  (scl [3,45,34], ⟨0, 0, [(3,-1),(34,1),(45,1)]⟩)
]
noncomputable def conflictTableC18 : List (Clause × Conflict) := [
  (scl [3,38,24], ⟨0, 0, [(3,-1),(24,1),(38,1)]⟩),
  (scl [33,9], ⟨0, 0, [(9,-1),(33,1)]⟩),
  (scl [143,2,-141], ⟨141, 1, [(2,-2),(143,1)]⟩),
  (scl [40,39], ⟨0, 0, [(39,1),(40,1)]⟩),
  (scl [77,39], ⟨0, 0, [(39,1),(77,-1)]⟩),
  (scl [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (scl [58,3,38,9], ⟨0, 0, [(38,1),(58,-1)]⟩),
  (scl [64,9], ⟨0, 0, [(9,-1),(64,1)]⟩),
  (scl [63,65], ⟨0, 0, [(63,1),(65,1)]⟩),
  (scl [69,38], ⟨0, 0, [(38,1),(69,-1)]⟩),
  (scl [56,65], ⟨0, 0, [(56,1),(65,1)]⟩),
  (scl [70,56], ⟨0, 0, [(56,1),(70,-1)]⟩),
  (scl [69,142,13], ⟨0, 0, [(13,-1),(69,-1),(142,1)]⟩),
  (scl [64,90,141,143,142], ⟨0, 0, [(64,2),(90,2),(141,1),(143,-1)]⟩),
  (scl [69,141,142,40], ⟨0, 0, [(40,1),(69,1),(142,-1)]⟩),
  (scl [141,144,143,142,-53,40], ⟨53, 2, [(40,2),(141,1),(142,-2),(143,-1),(144,2)]⟩)
]
noncomputable def conflictTableC19 : List (Clause × Conflict) := [
  (scl [141,144,40,-177], ⟨177, 1, [(40,2),(141,1),(144,2)]⟩),
  (scl [51,81,161,142], ⟨0, 0, [(51,1),(81,-1),(142,1),(161,-1)]⟩),
  (scl [51,81,142,2,37,183], ⟨0, 0, [(2,1),(37,-1),(51,1),(81,-1),(142,1),(183,-1)]⟩),
  (scl [51,81,144,142,2,-37], ⟨37, 1, [(2,1),(51,1),(81,-1),(142,1),(144,-1)]⟩),
  (scl [144,44,2,-13], ⟨13, 1, [(2,-1),(44,-1),(144,1)]⟩),
  (scl [-71,3,9], ⟨71, 1, [(3,1),(9,-1)]⟩),
  (scl [161,3,-164], ⟨164, 1, [(3,3),(161,1)]⟩),
  (scl [60,100,24], ⟨0, 0, [(24,1),(60,1),(100,-1)]⟩),
  (scl [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (scl [40,9], ⟨0, 0, [(9,-1),(40,1)]⟩),
  (scl [51,122,142,40,8], ⟨0, 0, [(8,-1),(40,1),(51,1),(122,-1)]⟩),
  (scl [51,124,40,8], ⟨0, 0, [(8,-1),(40,1),(51,1),(124,-1)]⟩),
  (scl [121,51,142,40,8], ⟨0, 0, [(8,-2),(40,1),(51,1),(121,1)]⟩),
  (scl [59,142,16], ⟨0, 0, [(16,1),(59,1),(142,-1)]⟩),
  (scl [142,-69,16], ⟨69, 1, [(16,-1),(142,1)]⟩),
  (scl [157,142,-8,16], ⟨8, 1, [(16,-1),(142,-1),(157,1)]⟩)
]
noncomputable def conflictTableC20 : List (Clause × Conflict) := [
  (scl [53,69,32], ⟨0, 0, [(32,1),(53,-1),(69,-1)]⟩),
  (scl [81,16,8,123], ⟨0, 0, [(8,-1),(16,1),(81,1),(123,-1)]⟩),
  (scl [56,81,34], ⟨0, 0, [(34,1),(56,1),(81,-1)]⟩),
  (scl [3,45,28,13], ⟨0, 0, [(3,-1),(13,1),(28,-1),(45,1)]⟩),
  (scl [58,45,19,13], ⟨0, 0, [(13,-1),(19,1),(45,1),(58,-1)]⟩),
  (scl [45,36], ⟨0, 0, [(36,1),(45,-1)]⟩),
  (scl [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (scl [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (scl [74,68,13,8], ⟨0, 0, [(8,-1),(68,1),(74,1)]⟩),
  (scl [75,47,2], ⟨0, 0, [(2,-1),(47,1),(75,1)]⟩),
  (scl [74,141,142,2,13,-175], ⟨175, 1, [(2,2),(13,2),(74,2),(141,1),(142,2)]⟩),
  (scl [71,81,50,44], ⟨0, 0, [(44,1),(50,1),(71,-1),(81,1)]⟩),
  (scl [60,66,21], ⟨0, 0, [(21,-1),(60,1),(66,1)]⟩),
  (scl [63,68,21,13], ⟨0, 0, [(13,-1),(21,1),(63,-1),(68,1)]⟩),
  (scl [79,21], ⟨0, 0, [(21,-1),(79,1)]⟩),
  (scl [71,75,34,21,13], ⟨0, 0, [(13,-2),(21,1),(34,1),(71,-1),(75,1)]⟩)
]
noncomputable def conflictTableC21 : List (Clause × Conflict) := [
  (scl [70,75,21,13], ⟨0, 0, [(13,-1),(21,1),(70,-1),(75,1)]⟩),
  (scl [60,67,21,13], ⟨0, 0, [(13,-1),(21,1),(60,-1),(67,1)]⟩),
  (scl [58,34,19], ⟨0, 0, [(19,1),(34,-1),(58,-1)]⟩),
  (scl [75,66,13], ⟨0, 0, [(13,-1),(66,1),(75,1)]⟩),
  (scl [72,75,34,21,19,13], ⟨0, 0, [(13,1),(19,1),(21,-1),(34,-1),(72,1),(75,-1)]⟩),
  (scl [71,78,19,13], ⟨0, 0, [(13,-1),(19,1),(71,-1),(78,1)]⟩),
  (scl [68,78,21], ⟨0, 0, [(68,1),(78,-1)]⟩),
  (scl [67,78,34,21,19,13], ⟨0, 0, [(13,-1),(19,-1),(21,1),(34,1),(67,1),(78,-1)]⟩),
  (scl [75,61,51,19,13], ⟨0, 0, [(13,-1),(19,1),(51,-1),(61,-1),(75,1)]⟩),
  (scl [61,78,19,13], ⟨0, 0, [(13,-1),(19,1),(61,-1),(78,1)]⟩),
  (scl [101,19,8], ⟨0, 0, [(8,-1),(19,1),(101,1)]⟩),
  (scl [60,99,13], ⟨0, 0, [(60,1),(99,-1)]⟩),
  (scl [60,94,13], ⟨0, 0, [(13,-1),(60,1),(94,1)]⟩),
  (scl [70,78,34,19], ⟨0, 0, [(19,1),(34,-1),(70,-1),(78,1)]⟩),
  (scl [70,61,51,81,34,19,13], ⟨0, 0, [(19,1),(34,-1),(51,-1),(61,-1),(81,1)]⟩),
  (scl [66,81,34], ⟨0, 0, [(34,-1),(66,1),(81,1)]⟩)
]
noncomputable def conflictTableC22 : List (Clause × Conflict) := [
  (scl [80,66,19], ⟨0, 0, [(19,1),(66,-1),(80,-1)]⟩),
  (scl [3,34,28,19,13], ⟨0, 0, [(3,-1),(13,1),(19,1),(28,-1),(34,-1)]⟩),
  (scl [156,2,19,13,-141], ⟨141, 1, [(2,-2),(13,-2),(19,-2),(156,1)]⟩),
  (scl [120,144,47,2,19,13,-156], ⟨156, 1, [(2,1),(13,2),(19,3),(47,-1),(120,-1),(144,1)]⟩),
  (scl [117,144,142,47,19], ⟨0, 0, [(19,1),(47,-1),(117,-1)]⟩),
  (scl [66,118,142,2,19,13], ⟨0, 0, [(2,1),(19,1),(66,-1),(118,-1),(142,-1)]⟩),
  (scl [44,36,19], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (scl [80,143,142,19,13,-175], ⟨175, 1, [(13,2),(19,2),(80,-2),(142,2),(143,1)]⟩),
  (scl [60,80,21,19,13], ⟨0, 0, [(19,1),(21,-1),(60,1),(80,-1)]⟩),
  (scl [60,74,21,13], ⟨0, 0, [(21,-1),(60,1),(74,1)]⟩),
  (scl [73,19], ⟨0, 0, [(19,-1),(73,1)]⟩),
  (scl [70,54,13], ⟨0, 0, [(13,-1),(54,1),(70,1)]⟩),
  (scl [65,42,21], ⟨0, 0, [(42,-1),(65,1)]⟩),
  (scl [51,39,21,19,13], ⟨0, 0, [(19,1),(21,-1),(39,1),(51,-1)]⟩),
  (scl [51,142,21], ⟨0, 0, [(21,1),(51,1),(142,-1)]⟩),
  (scl [42,37,21,19,13], ⟨0, 0, [(13,-1),(19,1),(21,1),(37,-1),(42,-1)]⟩)
]
noncomputable def conflictTableC23 : List (Clause × Conflict) := [
  (scl [48,37,19,8], ⟨0, 0, [(8,-1),(19,1),(37,-1),(48,1)]⟩),
  (scl [19,10], ⟨0, 0, [(10,-1),(19,1)]⟩),
  (scl [127,-49,19], ⟨49, 1, [(19,-1),(127,1)]⟩),
  (scl [142,49,19], ⟨0, 0, [(19,1),(49,1),(142,-1)]⟩),
  (scl [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (scl [2,34,24,19], ⟨0, 0, [(2,-1),(19,1),(24,1),(34,-1)]⟩),
  (scl [142,43,21,19,16], ⟨0, 0, [(16,1),(19,1),(21,1),(43,1),(142,-3)]⟩),
  (scl [59,34,19], ⟨0, 0, [(19,1),(34,-1),(59,-1)]⟩),
  (scl [71,-1,16], ⟨1, 1, [(16,1),(71,1)]⟩),
  (scl [59,67,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(59,-1),(67,1)]⟩),
  (scl [4,16], ⟨0, 0, [(4,-1),(16,1)]⟩),
  (scl [140,3,28], ⟨0, 0, [(3,-2),(28,-1),(140,1)]⟩),
  (scl [3,38,28,16], ⟨0, 0, [(3,-1),(16,1),(28,-1),(38,1)]⟩),
  (scl [3,34,28,19,16], ⟨0, 0, [(3,-1),(16,1),(19,1),(28,-1),(34,-1)]⟩),
  (scl [3,39,28,19,16], ⟨0, 0, [(3,-2),(16,1),(19,1),(28,-1),(39,1)]⟩),
  (scl [142,45,19,16], ⟨0, 0, [(16,1),(19,1),(45,1),(142,-2)]⟩)
]
noncomputable def conflictTableC24 : List (Clause × Conflict) := [
  (scl [142,-65,19,16], ⟨65, 1, [(16,1),(19,1),(142,-1)]⟩),
  (scl [144,21,19,16,-201], ⟨201, 1, [(16,1),(19,1),(21,1),(144,1)]⟩),
  (scl [144,19,16,-176], ⟨176, 1, [(16,1),(19,1),(144,1)]⟩),
  (scl [51,28,21,8], ⟨0, 0, [(8,-1),(21,1),(28,-1),(51,1)]⟩),
  (scl [69,42,21], ⟨0, 0, [(21,1),(42,-1),(69,-1)]⟩),
  (scl [67,55,8], ⟨0, 0, [(8,-1),(55,1),(67,1)]⟩),
  (scl [64,16], ⟨0, 0, [(16,-1),(64,1)]⟩),
  (scl [59,38], ⟨0, 0, [(38,1),(59,-1)]⟩),
  (scl [75,55,141,33], ⟨0, 0, [(33,1),(55,-1),(75,-1)]⟩),
  (scl [62,142,32,16], ⟨0, 0, [(16,1),(32,1),(62,1),(142,-2)]⟩),
  (scl [61,142,2,-144], ⟨144, 1, [(2,1),(61,-1),(142,1)]⟩),
  (scl [61,142,41,2,37,-156], ⟨156, 1, [(2,2),(37,1),(41,2),(61,-3),(142,3)]⟩),
  (scl [61,142,2,37,-143], ⟨143, 1, [(2,2),(37,1),(61,-1),(142,1)]⟩),
  (scl [67,41,2,21], ⟨0, 0, [(2,-2),(21,1),(41,1),(67,1)]⟩),
  (scl [42,33,21,8], ⟨0, 0, [(8,-1),(21,1),(33,1),(42,-1)]⟩),
  (scl [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩)
]
noncomputable def conflictTableC25 : List (Clause × Conflict) := [
  (scl [4,40,28], ⟨0, 0, [(4,-1),(40,1)]⟩),
  (scl [51,21,190], ⟨0, 0, [(21,1),(51,1),(190,-1)]⟩),
  (scl [142,48,21], ⟨0, 0, [(21,1),(48,1),(142,-1)]⟩),
  (scl [68,2,21,19], ⟨0, 0, [(2,-2),(19,1),(21,1),(68,1)]⟩),
  (scl [48,3,28,21,19], ⟨0, 0, [(3,-2),(19,1),(21,1),(28,-1),(48,1)]⟩),
  (scl [53,65,19,8], ⟨0, 0, [(8,-1),(19,1),(53,1),(65,-1)]⟩),
  (scl [53,69,8], ⟨0, 0, [(8,-1),(53,1),(69,1)]⟩),
  (scl [54,69,19], ⟨0, 0, [(19,1),(54,-1),(69,-1)]⟩),
  (scl [59,66,21,19,8], ⟨0, 0, [(8,-1),(19,1),(21,1),(59,-1),(66,-1)]⟩),
  (scl [65,59,19], ⟨0, 0, [(19,-1),(59,1),(65,1)]⟩),
  (scl [69,59], ⟨0, 0, [(59,1),(69,-1)]⟩),
  (scl [5,19], ⟨0, 0, [(5,-1),(19,1)]⟩),
  (scl [70,78,40], ⟨0, 0, [(40,1),(70,1),(78,-1)]⟩),
  (scl [78,3,19], ⟨0, 0, [(3,-1),(19,1),(78,1)]⟩),
  (scl [71,57,21,19], ⟨0, 0, [(57,1),(71,-1)]⟩),
  (scl [3,43,28,21,19], ⟨0, 0, [(3,-2),(19,1),(21,1),(28,-1),(43,1)]⟩)
]
noncomputable def conflictTableC26 : List (Clause × Conflict) := [
  (scl [142,43,21,19], ⟨0, 0, [(19,1),(21,1),(43,1),(142,-2)]⟩),
  (scl [45,28,19,9], ⟨0, 0, [(9,-1),(19,1),(28,-1),(45,1)]⟩),
  (scl [42,28,21,19,9], ⟨0, 0, [(9,-1),(19,1),(21,1),(28,-1),(42,-1)]⟩),
  (scl [43,37,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(37,-1),(43,1)]⟩),
  (scl [142,42,21,19], ⟨0, 0, [(19,1),(21,1),(42,-1),(142,-1)]⟩),
  (scl [-74,92,2,24,21,19,8], ⟨74, 1, [(2,-1),(8,-1),(19,1),(21,1),(24,1),(92,1)]⟩),
  (scl [163,45,19], ⟨0, 0, [(19,1),(45,1),(163,-1)]⟩),
  (scl [74,48], ⟨0, 0, [(48,1),(74,1)]⟩),
  (scl [48,28,21,19,8], ⟨0, 0, [(8,-2),(19,1),(21,1),(28,-1),(48,1)]⟩),
  (scl [4,48,28,21,19], ⟨0, 0, [(4,-2),(19,1),(21,1),(28,-1),(48,1)]⟩),
  (scl [48,37,21,19,9], ⟨0, 0, [(9,-2),(19,1),(21,1),(37,-1),(48,1)]⟩),
  (scl [54,38,19], ⟨0, 0, [(19,-1),(38,1),(54,1)]⟩),
  (scl [4,49,28,19], ⟨0, 0, [(4,-1),(19,1),(28,-1),(49,1)]⟩),
  (scl [88,-83,19], ⟨83, 1, [(19,1),(88,-1)]⟩),
  (scl [2,39,24], ⟨0, 0, [(2,-1),(24,1),(39,1)]⟩),
  (scl [74,51,19], ⟨0, 0, [(19,-1),(51,1),(74,1)]⟩)
]
noncomputable def conflictTableC27 : List (Clause × Conflict) := [
  (scl [51,126,40], ⟨0, 0, [(40,1),(51,1),(126,-1)]⟩),
  (scl [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (scl [74,42], ⟨0, 0, [(42,-1),(74,1)]⟩),
  (scl [142,42,19,16], ⟨0, 0, [(16,1),(19,1),(42,-1),(142,-1)]⟩),
  (scl [142,48,19], ⟨0, 0, [(19,1),(48,1),(142,-1)]⟩),
  (scl [81,142,47,33,28,19,-176], ⟨176, 1, [(19,2),(28,-1),(33,1),(47,-1),(81,-1),(142,2)]⟩),
  (scl [156,141,50,-201], ⟨201, 2, [(50,2),(141,1),(156,1)]⟩),
  (scl [51,124,141,33,28], ⟨0, 0, [(33,1),(51,1),(124,-1),(141,-1)]⟩),
  (scl [51,122,141,142,33,28], ⟨0, 0, [(33,1),(51,1),(122,-1),(141,-1)]⟩),
  (scl [60,75,51,33], ⟨0, 0, [(33,1),(51,1),(60,1),(75,-1)]⟩),
  (scl [59,-78,33,19], ⟨78, 1, [(19,-1),(33,1),(59,1)]⟩),
  (scl [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (scl [37,26,19], ⟨0, 0, [(19,1),(26,-1),(37,-1)]⟩),
  (scl [19,6], ⟨0, 0, [(6,-1),(19,1)]⟩),
  (scl [142,36,19], ⟨0, 0, [(19,1),(36,1),(142,-1)]⟩),
  (scl [4,33], ⟨0, 0, [(4,-1),(33,1)]⟩)
]
noncomputable def conflictTableC28 : List (Clause × Conflict) := [
  (scl [40,35,19], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (scl [61,45,2,33,19], ⟨0, 0, [(2,-2),(19,1),(33,1),(45,1),(61,1)]⟩),
  (scl [61,45,2,34], ⟨0, 0, [(2,-1),(34,1),(45,1),(61,1)]⟩),
  (scl [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (scl [81,47,41,2,37,-24], ⟨24, 1, [(2,1),(37,-1),(41,1),(47,-1),(81,-1)]⟩),
  (scl [118,47,2,32,19], ⟨0, 0, [(2,-1),(19,1),(32,1),(47,-1),(118,-1)]⟩),
  (scl [77,116,53,47,41,2,32,19], ⟨0, 0, [(19,-1),(32,1),(47,-1),(77,-2),(116,1)]⟩),
  (scl [77,53,117,47,41,2,32,19], ⟨0, 0, [(19,1),(41,-1),(47,-1),(53,1),(77,-1),(117,-1)]⟩),
  (scl [77,54,41,32,19], ⟨0, 0, [(32,1),(54,-1),(77,-1)]⟩),
  (scl [77,59,41,32,19], ⟨0, 0, [(19,-1),(32,1),(59,1),(77,-1)]⟩),
  (scl [77,56,47,41,32,19], ⟨0, 0, [(19,-1),(32,1),(56,1),(77,-2)]⟩),
  (scl [77,58,32,19], ⟨0, 0, [(19,-1),(32,1),(58,1),(77,-1)]⟩),
  (scl [77,62,41,32,19], ⟨0, 0, [(19,-1),(32,1),(62,1),(77,-1)]⟩),
  (scl [60,77,41,32,19], ⟨0, 0, [(19,-1),(32,1),(60,1),(77,-2)]⟩),
  (scl [77,68,141,47,41,19], ⟨0, 0, [(68,1),(77,-1)]⟩),
  (scl [116,157,141,47,41,19], ⟨0, 0, [(19,2),(41,-1),(47,-1),(116,1),(141,-4),(157,1)]⟩)
]
noncomputable def conflictTableC29 : List (Clause × Conflict) := [
  (scl [118,157,141,47,41,19], ⟨0, 0, [(19,5),(41,-1),(47,-4),(118,-4),(141,-3),(157,1)]⟩),
  (scl [117,157,141,47,41,19], ⟨0, 0, [(19,2),(41,-1),(47,-1),(117,-1),(141,-3),(157,1)]⟩),
  (scl [120,157,141,47,41,2,19], ⟨0, 0, [(2,-3),(19,4),(41,-2),(47,-2),(120,-2),(141,-3),(157,2)]⟩),
  (scl [77,53,65,40,37,19], ⟨0, 0, [(40,1),(65,-1),(77,-1)]⟩),
  (scl [71,53,37], ⟨0, 0, [(37,1),(53,1),(71,1)]⟩),
  (scl [77,53,69,40,37,19], ⟨0, 0, [(19,-1),(40,1),(69,1),(77,-1)]⟩),
  (scl [53,66,47,37], ⟨0, 0, [(37,1),(47,1),(53,1),(66,-1)]⟩),
  (scl [53,67,47,37], ⟨0, 0, [(37,1),(47,1),(53,1),(67,1)]⟩),
  (scl [77,54,40,37], ⟨0, 0, [(40,1),(54,-1),(77,-1)]⟩),
  (scl [77,63,40], ⟨0, 0, [(40,1),(63,1),(77,-1)]⟩),
  (scl [77,59,40,19], ⟨0, 0, [(19,-1),(40,1),(59,1),(77,-1)]⟩),
  (scl [77,56,47,40,19], ⟨0, 0, [(19,-1),(40,1),(56,1),(77,-2)]⟩),
  (scl [77,57,47,40,19], ⟨0, 0, [(19,-1),(40,1),(57,1),(77,-2)]⟩),
  (scl [77,62,40,19], ⟨0, 0, [(19,-1),(40,1),(62,1),(77,-1)]⟩),
  (scl [60,77,40], ⟨0, 0, [(40,1),(60,1),(77,-1)]⟩),
  (scl [77,53,40,32,19], ⟨0, 0, [(19,-1),(32,1),(40,1),(53,-1),(77,-1)]⟩)
]
noncomputable def conflictTableC30 : List (Clause × Conflict) := [
  (scl [77,54,40,32], ⟨0, 0, [(32,1),(40,1),(54,-1),(77,-1)]⟩),
  (scl [77,55,47,40,32,19], ⟨0, 0, [(19,-1),(32,1),(40,1),(55,-1),(77,-2)]⟩),
  (scl [77,55,47,40,37,19], ⟨0, 0, [(40,1),(55,-1),(77,-1)]⟩),
  (scl [77,3,28,19], ⟨0, 0, [(3,-1),(19,1),(28,-1),(77,1)]⟩),
  (scl [75,163,47,28], ⟨0, 0, [(47,1),(75,1),(163,-1)]⟩),
  (scl [75,47,28,190], ⟨0, 0, [(47,1),(75,1),(190,-1)]⟩),
  (scl [54,78,44,37,28,19,190], ⟨0, 0, [(19,1),(78,1),(190,-1)]⟩),
  (scl [63,44,37,28,19,190], ⟨0, 0, [(19,1),(63,1),(190,-1)]⟩),
  (scl [59,78,44,37,28,19,190], ⟨0, 0, [(19,1),(78,1),(190,-1)]⟩),
  (scl [56,47,44,37,28,190], ⟨0, 0, [(47,1),(56,1),(190,-1)]⟩),
  (scl [57,47,44,37,28,190], ⟨0, 0, [(47,1),(57,1),(190,-1)]⟩),
  (scl [62,66,47,44,37,28,190], ⟨0, 0, [(47,-1),(62,1),(66,1)]⟩),
  (scl [53,44,37,28,190], ⟨0, 0, [(44,1),(53,1),(190,-1)]⟩),
  (scl [61,78,37,28,19,190], ⟨0, 0, [(19,1),(78,1),(190,-1)]⟩),
  (scl [69,45,19], ⟨0, 0, [(45,1),(69,-1)]⟩),
  (scl [65,45], ⟨0, 0, [(45,1),(65,1)]⟩)
]
noncomputable def conflictTableC31 : List (Clause × Conflict) := [
  (scl [66,122,19,16,8], ⟨0, 0, [(8,-2),(16,2),(19,1),(66,-1),(122,-1)]⟩),
  (scl [51,35,19,16], ⟨0, 0, [(16,1),(35,-1),(51,-1)]⟩),
  (scl [51,55,142,32,19,16], ⟨0, 0, [(16,1),(19,1),(32,1),(55,-1),(142,-2)]⟩),
  (scl [51,126,141,16], ⟨0, 0, [(16,1),(51,1),(126,-1),(141,-1)]⟩),
  (scl [63,69,28,19,8], ⟨0, 0, [(63,1),(69,-1)]⟩),
  (scl [62,65,28,19,8], ⟨0, 0, [(19,-1),(62,1),(65,1)]⟩),
  (scl [75,62,51,141,28,19,16,8], ⟨0, 0, [(16,1),(19,-1),(51,1),(62,1),(75,-1)]⟩),
  (scl [114,45,37,28,19,16], ⟨0, 0, [(28,-1),(37,-1),(45,2),(114,-1)]⟩),
  (scl [57,51,69,141,28,19,8], ⟨0, 0, [(19,1),(57,1),(69,-1),(141,-1)]⟩),
  (scl [51,69,55,28,19,8], ⟨0, 0, [(19,1),(55,-1),(69,-1)]⟩),
  (scl [51,69,141,144,142,123], ⟨0, 0, [(51,1),(69,-1),(123,-1)]⟩),
  (scl [51,69,122,141,144,142], ⟨0, 0, [(51,1),(69,-1),(122,-1)]⟩),
  (scl [51,124,69,141,144], ⟨0, 0, [(51,1),(69,-1),(124,-1)]⟩),
  (scl [121,51,69,141,144,142], ⟨0, 0, [(51,1),(69,-1),(121,1),(141,-1)]⟩),
  (scl [51,125,69,141,144,143,142], ⟨0, 0, [(51,1),(69,-1),(125,-1)]⟩),
  (scl [51,126,69,141,142], ⟨0, 0, [(51,1),(69,-1),(126,-1)]⟩)
]
noncomputable def conflictTableC32 : List (Clause × Conflict) := [
  (scl [69,2,9], ⟨0, 0, [(2,1),(9,-1),(69,-1)]⟩),
  (scl [51,141,123,177], ⟨0, 0, [(51,2),(123,-2),(141,-7),(177,1)]⟩),
  (scl [51,125,141,143,177], ⟨0, 0, [(51,2),(125,-2),(141,-4),(143,-1),(177,1)]⟩),
  (scl [51,53,68,141,28,19,8], ⟨0, 0, [(8,-1),(19,1),(53,1),(68,1),(141,-1)]⟩),
  (scl [75,51,59,141,40,28,19,8], ⟨0, 0, [(19,-1),(40,1),(51,1),(59,1),(75,-1)]⟩),
  (scl [75,51,54,141,40,28,8], ⟨0, 0, [(40,1),(51,1),(54,-1),(75,-1)]⟩),
  (scl [63,78,40,28,8], ⟨0, 0, [(63,1),(78,-1)]⟩),
  (scl [62,51,67,141,28,19,8], ⟨0, 0, [(8,-1),(19,1),(28,-1),(62,-1),(67,1)]⟩),
  (scl [62,51,66,141,28,19,8], ⟨0, 0, [(19,-1),(51,1),(62,1),(66,1)]⟩),
  (scl [54,78,141,40,28,8], ⟨0, 0, [(40,1),(54,-1),(78,-1)]⟩),
  (scl [51,56,78,40,28,8], ⟨0, 0, [(8,-1),(40,1),(56,1),(78,-1)]⟩),
  (scl [57,66,28,8], ⟨0, 0, [(57,1),(66,1)]⟩),
  (scl [59,78,141,40,28,19,8], ⟨0, 0, [(19,-1),(40,1),(59,1),(78,-1)]⟩),
  (scl [70,75,51,40], ⟨0, 0, [(40,1),(51,1),(70,1),(75,-1)]⟩),
  (scl [51,78,81,45], ⟨0, 0, [(45,1),(51,-1),(78,-1),(81,1)]⟩),
  (scl [51,78,81,161,19], ⟨0, 0, [(19,1),(51,1),(78,1),(81,-1),(161,-1)]⟩)
]
noncomputable def conflictTableC33 : List (Clause × Conflict) := [
  (scl [75,81,161,19], ⟨0, 0, [(19,1),(75,1),(81,-1),(161,-1)]⟩),
  (scl [77,51,81,161,19], ⟨0, 0, [(19,1),(51,1),(77,1),(81,-1),(161,-1)]⟩),
  (scl [51,81,44,2,9], ⟨0, 0, [(2,1),(9,-1),(44,-1),(51,1),(81,-1)]⟩),
  (scl [57,51,81,142,44,19], ⟨0, 0, [(19,1),(57,1),(142,-1)]⟩),
  (scl [75,54,81,3,44,28,19,9], ⟨0, 0, [(3,-1),(19,1),(28,-1),(75,1)]⟩),
  (scl [75,58,81,3,44,28,19,9], ⟨0, 0, [(3,-1),(19,1),(58,-1),(75,1)]⟩),
  (scl [60,3,44,28,19,9], ⟨0, 0, [(3,-1),(19,1),(28,-1),(60,1)]⟩),
  (scl [162,19,9,-207], ⟨207, 1, [(9,3),(19,3),(162,1)]⟩),
  (scl [75,63,47,44,28,19,8], ⟨0, 0, [(19,1),(47,-1),(63,1),(75,-1)]⟩),
  (scl [72,62,141,28,19,8], ⟨0, 0, [(8,-1),(19,1),(62,-1),(72,1)]⟩),
  (scl [44,28,8,-13], ⟨13, 1, [(8,1),(28,1),(44,-1)]⟩),
  (scl [63,142,44,19], ⟨0, 0, [(19,1),(63,1),(142,-1)]⟩),
  (scl [70,62,81,47,44,37,19], ⟨0, 0, [(19,1),(37,-1),(47,-1),(62,1),(81,-1)]⟩),
  (scl [19,11], ⟨0, 0, [(11,-1),(19,1)]⟩),
  (scl [91,2,19], ⟨0, 0, [(2,-1),(19,1),(91,1)]⟩),
  (scl [66,141,144,142,47,2,-13], ⟨13, 1, [(2,-1),(47,-1),(66,1),(141,-1),(142,1),(144,1)]⟩)
]
noncomputable def conflictTableC34 : List (Clause × Conflict) := [
  (scl [126,65,141,142,47], ⟨0, 0, [(47,-1),(65,1),(126,-1)]⟩),
  (scl [65,141,144,142,47,123], ⟨0, 0, [(47,-1),(65,1),(123,-1)]⟩),
  (scl [65,122,141,144,142,47], ⟨0, 0, [(47,-1),(65,1),(122,-1)]⟩),
  (scl [124,65,141,144,47], ⟨0, 0, [(47,-1),(65,1),(124,-1)]⟩),
  (scl [121,65,141,144,142,47], ⟨0, 0, [(47,-1),(65,1),(121,1),(141,-1)]⟩),
  (scl [125,65,141,144,142,47,2], ⟨0, 0, [(47,-1),(65,1),(125,-1)]⟩),
  (scl [71,141,144,142,2,-13], ⟨13, 1, [(2,-1),(71,-1),(141,-1),(142,1),(144,1)]⟩),
  (scl [64,92,141,142,2], ⟨0, 0, [(2,-1),(64,1),(92,1)]⟩),
  (scl [64,84,142,47,2], ⟨0, 0, [(2,-1),(47,1),(64,1),(84,-1)]⟩),
  (scl [64,87,142,47,2], ⟨0, 0, [(2,-2),(47,1),(64,1),(87,1)]⟩),
  (scl [64,86,141,142,47,2], ⟨0, 0, [(2,-1),(47,1),(64,1),(86,1),(141,-1)]⟩),
  (scl [64,82,141,142,2], ⟨0, 0, [(64,-1),(82,1)]⟩),
  (scl [64,93,141,142,2,19], ⟨0, 0, [(2,-1),(19,1),(64,1),(93,1),(141,-1)]⟩),
  (scl [64,83,141,142,2,19], ⟨0, 0, [(2,-1),(19,1),(64,1),(83,-1)]⟩),
  (scl [64,89,141,142,2,19], ⟨0, 0, [(2,-1),(19,1),(64,1),(89,1),(141,-1)]⟩),
  (scl [70,142,19], ⟨0, 0, [(19,1),(70,1),(142,-1)]⟩)
]
noncomputable def conflictTableC35 : List (Clause × Conflict) := [
  (scl [68,142,47], ⟨0, 0, [(47,1),(68,1),(142,-1)]⟩),
  (scl [65,142,2,38,19,183], ⟨0, 0, [(19,-1),(38,1),(65,1)]⟩),
  (scl [60,3,38,28,19,9], ⟨0, 0, [(3,-1),(19,1),(28,-1),(60,1)]⟩),
  (scl [57,47,3,9], ⟨0, 0, [(3,-1),(47,1),(57,1)]⟩),
  (scl [39,28,19,9], ⟨0, 0, [(9,-1),(19,1),(28,-1),(39,1)]⟩),
  (scl [60,3,34,28,19,9], ⟨0, 0, [(3,-1),(19,1),(28,-1),(60,1)]⟩),
  (scl [75,61,47,3,34,28,19,9], ⟨0, 0, [(9,-1),(19,1),(28,-1),(61,-1),(75,1)]⟩),
  (scl [49,3,28,19], ⟨0, 0, [(3,-1),(19,1),(28,-1),(49,1)]⟩),
  (scl [66,47,2,9], ⟨0, 0, [(2,1),(9,-1),(47,-1),(66,1)]⟩),
  (scl [72,2,19], ⟨0, 0, [(2,-1),(19,1),(72,1)]⟩),
  (scl [67,47,2], ⟨0, 0, [(2,-1),(47,1),(67,1)]⟩),
  (scl [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (scl [51,35,19], ⟨0, 0, [(19,1),(35,-1),(51,-1)]⟩),
  (scl [63,68,50,37], ⟨0, 0, [(37,1),(50,1),(63,-1),(68,1)]⟩),
  (scl [75,68], ⟨0, 0, [(68,1),(75,-1)]⟩),
  (scl [49,28,9,-14], ⟨14, 1, [(9,1),(28,1),(49,-1)]⟩)
]
noncomputable def conflictTableC36 : List (Clause × Conflict) := [
  (scl [4,32], ⟨0, 0, [(4,-1),(32,1)]⟩),
  (scl [36,28,16,8], ⟨0, 0, [(8,-1),(16,1),(28,-1),(36,1)]⟩),
  (scl [81,163,21], ⟨0, 0, [(21,1),(81,1),(163,-1)]⟩),
  (scl [59,-2,44,8], ⟨2, 1, [(8,1),(44,-1),(59,1)]⟩),
  (scl [-61,44,2,24], ⟨61, 1, [(2,1),(24,-1),(44,-1)]⟩),
  (scl [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (scl [80,163,21], ⟨0, 0, [(21,1),(80,1),(163,-1)]⟩),
  (scl [80,124,2,40,37,21,8], ⟨0, 0, [(8,1),(21,-1),(124,-1)]⟩),
  (scl [80,125,2,40,8], ⟨0, 0, [(2,-1),(40,1),(80,1),(125,-1)]⟩),
  (scl [80,126,2,40,37,21,8], ⟨0, 0, [(21,-1),(40,1),(126,-1)]⟩),
  (scl [80,122,2,40,37,21,8], ⟨0, 0, [(21,-1),(40,1),(122,-1)]⟩),
  (scl [80,121,2,40,37,21,8], ⟨0, 0, [(2,-1),(21,-1),(40,1),(121,1)]⟩),
  (scl [80,40,8,123], ⟨0, 0, [(8,-1),(40,1),(80,1),(123,-1)]⟩),
  (scl [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (scl [51,37,28,21,-23], ⟨23, 1, [(21,1),(28,-1),(37,-1),(51,1)]⟩),
  (scl [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩)
]
noncomputable def conflictTableC37 : List (Clause × Conflict) := [
  (scl [80,142,-21], ⟨21, 1, [(80,-1),(142,1)]⟩),
  (scl [165,161,47,-206], ⟨206, 3, [(47,3),(161,1),(165,1)]⟩),
  (scl [75,162,161,28,9,-35], ⟨35, 3, [(9,3),(28,3),(75,-3),(161,-2),(162,1)]⟩),
  (scl [77,48], ⟨0, 0, [(48,1),(77,-1)]⟩),
  (scl [-56,2,26], ⟨56, 1, [(2,1),(26,-1)]⟩),
  (scl [71,-3,9], ⟨3, 1, [(9,1),(71,1)]⟩),
  (scl [70,63], ⟨0, 0, [(63,1),(70,-1)]⟩),
  (scl [60,71,49], ⟨0, 0, [(49,-1),(60,1),(71,-1)]⟩),
  (scl [61,51,81,3,38,28,9], ⟨0, 0, [(38,1),(51,-1),(61,-1),(81,1)]⟩),
  (scl [51,28,21,9], ⟨0, 0, [(9,-1),(21,1),(28,-1),(51,1)]⟩)
]
noncomputable def conflictTable : List (Clause × Conflict) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC0 : List Step := [
  (scl [-17],[235,238]),
  (scl [-46],[235,240]),
  (scl [-14],[235,241]),
  (scl [-50,-48],[235,242]),
  (scl [-34,-24,-8],[235,245]),
  (scl [-49,-8],[236,235,246]),
  (scl [-38,-13,-8],[236,248]),
  (scl [-38,-25],[235,249]),
  (scl [-39,-16,-8],[236,235,250]),
  (scl [-35,-21,-16,-8],[236,235,251]),
  (scl [-45,-33,-16,-8],[236,235,252]),
  (scl [-34,-16,-8],[236,235,253]),
  (scl [-38,-16,-8],[236,254]),
  (scl [-15],[235,258]),
  (scl [-18],[235,259]),
  (scl [-81,-48,-45,-16],[232,265]),
  (scl [-80,-42,-16],[235,270]),
  (scl [-78,71,-16],[235,271]),
  (scl [-80,-50],[232,276]),
  (scl [-61,-8,144],[236,296]),
  (scl [-61,-8,142],[236,298]),
  (scl [-144,-37,-13,-8,145],[236,307]),
  (scl [-62,-69,-8],[236,312]),
  (scl [-69,-13,-8],[236,313]),
  (scl [-53,-9],[236,320]),
  (scl [-51,-98],[236,337]),
  (scl [-44,-37,-9,161],[236,339]),
  (scl [-163,-44,-37,-9,165],[236,340])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC1 : List Step := [
  (scl [-163,-44,-37,-9,164],[236,341]),
  (scl [-163,-44,-37,-9,162],[236,342]),
  (scl [-52,-3],[236,344]),
  (scl [-2,142],[236,345]),
  (scl [-2,-9,183],[236,346]),
  (scl [-40,-34],[235,363]),
  (scl [-40,-35,-21],[235,364]),
  (scl [-44,-34],[235,366]),
  (scl [-44,41],[235,368]),
  (scl [-47,-21],[233,236,235,369]),
  (scl [-110,47,-37,-21],[236,235,370]),
  (scl [-49,-37,-21,110],[236,235,371]),
  (scl [-49,-44,16],[235,372]),
  (scl [44,-41],[235,373]),
  (scl [-65,-44],[235,375]),
  (scl [-66,-44,-21],[232,235,376]),
  (scl [-72,-53,-37],[235,377]),
  (scl [-60,-71,-37],[235,381]),
  (scl [-51,-54,-47,-37,-16],[232,385]),
  (scl [-51,-117,-32,-21],[236,389]),
  (scl [-51,-118,-32,-21],[236,390]),
  (scl [-116,-51,-49,-32],[236,235,391]),
  (scl [-68,-81,-16],[235,393]),
  (scl [-41,-16],[233,236,235,394]),
  (scl [-51,-45,-21,-16],[235,395]),
  (scl [-57,-81,-16],[235,396]),
  (scl [-81,-42,-21,-16,139],[235,399]),
  (scl [-42,-21,-16,140],[235,400])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC2 : List Step := [
  (scl [-59,-44,-37,-13,145],[236,406]),
  (scl [-13,24],[236,407]),
  (scl [8,-44,-13],[236,409]),
  (scl [-51,-3,-21],[236,417]),
  (scl [-3,-39,-13],[236,426]),
  (scl [-51,-13,-123],[236,427]),
  (scl [-51,-124,-13],[236,429]),
  (scl [-62,-13],[232,433]),
  (scl [-158,-141,62,-37,-13],[236,434]),
  (scl [-51,-141,-142,-13,155],[236,235,437]),
  (scl [-45,-37,-13],[235,438]),
  (scl [-71,-57,-51,-141,-37],[235,439]),
  (scl [-54,-13,142],[235,440]),
  (scl [-37,-8,141],[236,442]),
  (scl [-60,-51,-97,-37,-13,-8],[236,443]),
  (scl [-60,-51,-96,-13],[236,444]),
  (scl [-60,-51,-95,-13],[236,445]),
  (scl [-51,-54,61,-47,-13,-8],[236,446]),
  (scl [-63,-51,-81,-47,-37,-13,-8],[236,447]),
  (scl [-51,-56,-81,-47,-37,-13,-8],[236,448]),
  (scl [-51,-142,-47,-37,-13,-8,156],[236,453]),
  (scl [-72,-75,-51,-37,-13,-8],[236,454]),
  (scl [-71,-75,-47,-37,-13,-8],[236,455]),
  (scl [-51,-65,-55,-8],[236,456]),
  (scl [-55,-47,-37,-13,-8,158],[236,457]),
  (scl [-176,-141,-47,175],[235,459]),
  (scl [-176,157],[235,460]),
  (scl [-51,-42],[235,461])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC3 : List Step := [
  (scl [-43,-37,-13],[235,462]),
  (scl [-37,-25],[235,463]),
  (scl [-81,-142,-2,-13,155],[235,464]),
  (scl [-98,-47],[236,471]),
  (scl [-79,-104],[236,473]),
  (scl [-79,-102,-141],[236,474]),
  (scl [-79,-103,-141],[236,475]),
  (scl [-57,-65,-8],[236,485]),
  (scl [-127,-45],[235,486]),
  (scl [-60,-72,-75,-47,-13,-8],[236,235,490]),
  (scl [-60,-66,-47,-8],[236,235,491]),
  (scl [-71,-75,-58,-47,-13,-8],[236,492]),
  (scl [-60,-69],[235,493]),
  (scl [-71,-57,-47,-8],[236,496]),
  (scl [-60,-75,-51,-13,-8],[236,501]),
  (scl [-51,-119],[236,502]),
  (scl [-60,-74,-50,-13,-8],[236,505]),
  (scl [-76,-56,-13,-8],[236,507]),
  (scl [-69,-34],[235,509]),
  (scl [-8,114],[235,510]),
  (scl [-78,-2],[235,512]),
  (scl [-142,-35,-13],[235,513]),
  (scl [-141,-8,37],[236,519]),
  (scl [-144,-142,-43,-35],[236,520]),
  (scl [-3,-45,-13],[236,560]),
  (scl [-58,-45,-13],[235,561]),
  (scl [-58,-34],[235,575]),
  (scl [-72,-75,-34,-21,-13],[235,577])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC4 : List Step := [
  (scl [-71,-78,-13],[235,578]),
  (scl [-67,-78,-34,-21,-13],[235,580]),
  (scl [-75,-61,-51,-13],[235,581]),
  (scl [-61,-78,-13],[235,582]),
  (scl [-101,-8],[235,583]),
  (scl [-70,-78,-34],[235,586]),
  (scl [-70,-61,-51,-81,-34,-13],[235,587]),
  (scl [-80,-66],[235,589]),
  (scl [-3,-34,-13],[236,235,590]),
  (scl [-156,-2,-13,141],[235,591]),
  (scl [-120,-144,-47,-2,-13,156],[235,592]),
  (scl [-117,-144,-142,-47],[235,593]),
  (scl [-66,-118,-142,-2,-13],[235,594]),
  (scl [-44,-36],[235,595]),
  (scl [-80,-143,-142,-13,175],[235,596]),
  (scl [-60,-80,-21,-13],[235,597]),
  (scl [-73],[235,599]),
  (scl [-51,-39,-21,-13],[235,602]),
  (scl [-42,-37,-21,-13],[235,604]),
  (scl [-48,-37,-8],[235,605]),
  (scl [-10],[235,606]),
  (scl [-127,49],[235,607]),
  (scl [-142,-49],[235,608]),
  (scl [-2,-34,-24],[235,610]),
  (scl [-142,-43,-21,-16],[235,611]),
  (scl [-59,-34],[235,612]),
  (scl [-71,-16],[232,613]),
  (scl [-59,-67,-21,-8],[235,614])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC5 : List Step := [
  (scl [-140,-3],[236,616]),
  (scl [-3,-38,-16],[236,617]),
  (scl [-3,-34,-16],[236,235,618]),
  (scl [-3,-39,-16],[236,235,619]),
  (scl [-142,-45,-16],[235,620]),
  (scl [-142,65,-16],[235,621]),
  (scl [-144,-21,-16,201],[235,622]),
  (scl [-144,-16,176],[235,623]),
  (scl [-51,-21,-8],[236,624]),
  (scl [-4,-40],[236,637]),
  (scl [-68,-2,-21],[235,640]),
  (scl [-48,-3,-21],[236,235,641]),
  (scl [-53,-65,-8],[235,642]),
  (scl [-54,-69],[235,644]),
  (scl [-59,-66,-21,-8],[235,645]),
  (scl [-65,-59],[235,646]),
  (scl [-5],[235,648]),
  (scl [-78,-3],[235,650]),
  (scl [-71,-57,-21],[235,651]),
  (scl [-3,-43,-21],[236,235,652]),
  (scl [-142,-43,-21],[235,653]),
  (scl [-45,-9],[236,235,654]),
  (scl [-42,-21,-9],[236,235,655]),
  (scl [-43,-37,-21,-8],[235,656]),
  (scl [-142,-42,-21],[235,657]),
  (scl [74,-92,-2,-24,-21,-8],[235,658]),
  (scl [-163,-45],[235,659]),
  (scl [-48,-21,-8],[236,235,661])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC6 : List Step := [
  (scl [-4,-48,-21],[236,235,662]),
  (scl [-48,-37,-21,-9],[235,663]),
  (scl [-54,-38],[235,664]),
  (scl [-4,-49],[236,235,665]),
  (scl [-88,83],[235,666]),
  (scl [-74,-51],[235,668]),
  (scl [-142,-42,-16],[235,672]),
  (scl [-142,-48],[235,673]),
  (scl [-81,-142,-47,-33,176],[236,235,674]),
  (scl [-51,-124,-141,-33],[236,676]),
  (scl [-51,-122,-141,-142,-33],[236,677]),
  (scl [-59,78,-33],[235,679]),
  (scl [-37,-26],[235,681]),
  (scl [-6],[235,682]),
  (scl [-142,-36],[235,683]),
  (scl [-40,-35],[235,685]),
  (scl [-61,-45,-2,-33],[235,686]),
  (scl [-118,-47,-2,-32],[235,690]),
  (scl [-77,-116,-53,-47,-41,-2,-32],[235,691]),
  (scl [-77,-53,-117,-47,-41,-2,-32],[235,692]),
  (scl [-77,-54,-41,-32],[235,693]),
  (scl [-77,-59,-41,-32],[235,694]),
  (scl [-77,-56,-47,-41,-32],[235,695]),
  (scl [-77,-58,-32],[235,696]),
  (scl [-77,-62,-41,-32],[235,697]),
  (scl [-60,-77,-41,-32],[235,698]),
  (scl [-77,-68,-141,-47,-41],[235,699]),
  (scl [-116,-157,-141,-47,-41],[235,700])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC7 : List Step := [
  (scl [-118,-157,-141,-47,-41],[235,701]),
  (scl [-117,-157,-141,-47,-41],[235,702]),
  (scl [-120,-157,-141,-47,-41,-2],[235,703]),
  (scl [-77,-53,-65,-40,-37],[235,704]),
  (scl [-77,-53,-69,-40,-37],[235,706]),
  (scl [-77,-59,-40],[235,711]),
  (scl [-77,-56,-47,-40],[235,712]),
  (scl [-77,-57,-47,-40],[235,713]),
  (scl [-77,-62,-40],[235,714]),
  (scl [-77,-53,-40,-32],[235,716]),
  (scl [-77,-55,-47,-40,-32],[235,718]),
  (scl [-77,-55,-47,-40,-37],[235,719]),
  (scl [-77,-3],[236,235,720]),
  (scl [-75,-163,-47],[236,721]),
  (scl [-75,-47,-190],[236,722]),
  (scl [-54,-78,-44,-37,-190],[236,235,723]),
  (scl [-63,-44,-37,-190],[236,235,724]),
  (scl [-59,-78,-44,-37,-190],[236,235,725]),
  (scl [-56,-47,-44,-37,-190],[236,726]),
  (scl [-57,-47,-44,-37,-190],[236,727]),
  (scl [-62,-66,-47,-44,-37,-190],[236,728]),
  (scl [-53,-44,-37,-190],[236,729]),
  (scl [-61,-78,-37,-190],[236,235,730]),
  (scl [-69,-45],[235,731]),
  (scl [-66,-122,-16,-8],[235,733]),
  (scl [-51,-35,-16],[235,734]),
  (scl [-51,-55,-142,-32,-16],[235,735]),
  (scl [-63,-69,-8],[236,235,737])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC8 : List Step := [
  (scl [-62,-65,-8],[236,235,738]),
  (scl [-75,-62,-51,-141,-16,-8],[236,235,739]),
  (scl [-114,-45,-37,-16],[236,235,740]),
  (scl [-57,-51,-69,-141,-8],[236,235,741]),
  (scl [-51,-69,-55,-8],[236,235,742]),
  (scl [-51,-53,-68,-141,-8],[236,235,752]),
  (scl [-75,-51,-59,-141,-40,-8],[236,235,753]),
  (scl [-75,-51,-54,-141,-40,-8],[236,754]),
  (scl [-63,-78,-40,-8],[236,755]),
  (scl [-62,-51,-67,-141,-8],[236,235,756]),
  (scl [-62,-51,-66,-141,-8],[236,235,757]),
  (scl [-54,-78,-141,-40,-8],[236,758]),
  (scl [-51,-56,-78,-40,-8],[236,759]),
  (scl [-57,-66,-8],[236,760]),
  (scl [-59,-78,-141,-40,-8],[236,235,761]),
  (scl [-51,-78,-81,-161],[235,764]),
  (scl [-75,-81,-161],[235,765]),
  (scl [-77,-51,-81,-161],[235,766]),
  (scl [-57,-51,-81,-142,-44],[235,768]),
  (scl [-75,-54,-81,-3,-44,-9],[236,235,769]),
  (scl [-75,-58,-81,-3,-44,-9],[236,235,770]),
  (scl [-60,-3,-44,-9],[236,235,771]),
  (scl [-162,-9,207],[235,772]),
  (scl [-75,-63,-47,-44,-8],[236,235,773]),
  (scl [-72,-62,-141,-8],[236,235,774]),
  (scl [-44,-8,13],[236,775]),
  (scl [-63,-142,-44],[235,776]),
  (scl [-70,-62,-81,-47,-44,-37],[235,777])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC9 : List Step := [
  (scl [-11],[235,778]),
  (scl [-91,-2],[235,779]),
  (scl [-64,-93,-141,-142,-2],[235,793]),
  (scl [-64,-83,-141,-142,-2],[235,794]),
  (scl [-64,-89,-141,-142,-2],[235,795]),
  (scl [-70,-142],[235,796]),
  (scl [-65,-142,-2,-38,-183],[235,798]),
  (scl [-60,-3,-38,-9],[236,235,799]),
  (scl [-39,-9],[236,235,801]),
  (scl [-60,-3,-34,-9],[236,235,802]),
  (scl [-75,-61,-47,-3,-34,-9],[236,235,803]),
  (scl [-49,-3],[236,235,804]),
  (scl [-72,-2],[235,806]),
  (scl [-51,-35],[235,809]),
  (scl [-49,-9],[236,841,812]),
  (scl [-36,-16,-8],[236,814]),
  (scl [-51,-37,-21,23],[236,827]),
  (scl [-75,-162,-161,-9,35],[236,831]),
  (scl [-61,-51,-81,-3,-38,-9],[236,837]),
  (scl [-51,-21,-9],[236,838]),
  (scl [-236,142,-47,-81,-223,-51,-8,-228,-13,-226],[907,408,859,896,522,875,397,449,549,964,349,843,845,487,902,422,309,247,92,107,12,304,405,913,914,441,16]),
  (scl [-58,-75,70,67,-47,-223,-51,-8,-228,-13,-226],[811,576,896,522,875,549,964,881,349,843,862,845,422,418,247,304,934,488,12,17,91]),
  (scl [142,-47,-81,-223,-51,-8,-228,-13,-226],[967,896,522,875,397,467,334,324,449,278,1012,549,964,881,349,843,862,845,487,902,422,418,309,247,859,306,408,907,451,1111,18,327,576,1086,811,937,1112,16,106,90,12,916,917,17]),
  (scl [-81,-47,-2,-51,-8,-13],[333,858,870,925,544,489,860,633,915,1]),
  (scl [-47,-2,-51,-8,-228,-13,-226,-242],[333,858,870,273,272,896,522,875,549,964,349,843,845,422,247,1114,19,224,12,860,405,452,633,915,1]),
  (scl [-3,-21,232],[840,876,990,1102,14]),
  (scl [45,40,43,42,231,44],[13,880]),
  (scl [-9,-81,-51,42,43,-2,231],[550,1000,767,1117])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC10 : List Step := [
  (scl [-2,237,233,232,231,224,13,-226,-243],[234,841,852,840,1091,971,233,9,870,1103,973,1014,1096,14,243,261,262,360,876,807,797,15,11,829,200,19,1118,8,1088,333,858,544,908,924,633,780,787,511,1117,378,539,540,17,991]),
  (scl [-40,2,223,224],[1091,971,233,1020,995,232,550,988,8,7,331]),
  (scl [-42,233],[922,564,15]),
  (scl [-43,232],[840,243,355,356,14]),
  (scl [-8,2,223],[1020,995,232,331,332,7]),
  (scl [-8,230,35,-45,-16],[562,288,310,942,850,851,849,1065,12]),
  (scl [-37,-201,-176,-2,-8],[921,333,858,870,908,633,5]),
  (scl [-8,-231,-232,-21,-225,-243],[853,839,257,310,987,15,206,87,218,10,1123,848,847,850,851,1106,333,858,986,985,1125,392,12]),
  (scl [-233,8,-231,-232,-225,-243],[853,839,1091,971,233,206,155,10,8,255]),
  (scl [-231,-232,-21,-225,-243],[1091,971,233,1020,995,232,853,839,257,1126,1127,15,898,603,1110,870,8,38,131,7,10,615]),
  (scl [233,-16,231,-21],[890,875,239,257,1121,15,468,891,1117]),
  (scl [-43,223,-16,-21],[1020,995,232,615,975,998,870,7]),
  (scl [-45,230,223,-16,-21],[1020,995,232,615,288,562,983,1005,359,870,7,523,980,981,428,392,12]),
  (scl [-16,8,231,-232,-21,-225],[1091,971,233,1020,995,232,239,255,890,615,8,875,1129,39,154,1130,1131,1117,1013,894,870,979,7]),
  (scl [8,-232,-21,-225,-243],[853,839,1091,971,233,1020,995,232,967,1128,571,257,1132,10,206,1121,15,273,898,468,603,638,1012,1110,870,8,134,135,31,19,7,278,353,988,1117,688,330,763,18]),
  (scl [-45,35,-16,-233,-8,-232,-225],[983,1124,870,86,1123]),
  (scl [-43,-16,-8,-232,-21,-225],[1106,851,850,847,848,257,987,15,310,521,1002,1130,680,12,86]),
  (scl [-232,-21,-225,-243],[853,839,257,1128,1133,310,987,15,206,10,237,239,848,847,850,851,1106,1088,1134,1135,1117,1013,635,870,387,1123,12,86]),
  (scl [-16,232,-21,-225],[840,1091,971,233,1020,995,232,1116,571,876,257,255,890,615,636,14,260,264,639,1006,15,855,894,870,8,7,40,19,893,854,266]),
  (scl [-9,223,232,-21],[1020,995,232,840,1116,876,336,1105,7,14,870,639]),
  (scl [-8,232,-21],[840,876,844,1006,14]),
  (scl [-9,-21,-225,-243],[839,853,1136,1137,10,257,1110,1138,15,69]),
  (scl [-21,-225,-243],[853,839,1091,971,233,840,1020,995,232,257,876,1136,1116,1137,10,1139,1140,8,31,136,15,260,603,14,870,1010,7]),
  (scl [-224,232,-225,-243],[853,839,840,1020,995,232,967,1122,1141,11,130,153,152,147,37,10,1121,239,890,977,615,264,875,636,856,1117,14,288,562,983,1005,688,261,262,361,367,870,15,7,273,523,980,981,428,19,392,12,278,330,140,18]),
  (scl [-9,232,-225,-243],[853,839,1020,995,232,840,1142,1122,1141,11,244,255,314,336,526,550,1000,1099,1105,10,65,182,190,198,201,1121,1119,1117,7,319,874,875,964,549,12,865,428,547,866,868,1085,6,830,14,842,260,15]),
  (scl [-226,-2,233,232,-225,-243],[840,233,971,1091,1142,1143,8,844,870,1014,14,261,15,262,1141,829,11,190,201,1119,19,1114]),
  (scl [-2,233,232,-225,-243],[233,971,1091,840,853,839,1121,1142,1143,8,844,1122,1141,11,870,333,1014,829,858,14,261,262,15,1144,10,237,239,983,986,1088,921,1117,216,19,544,908,633,920,3]),
  (scl [233,232,-225,-243],[233,971,1091,853,839,840,967,1142,1143,8,844,1122,1141,11,1121,1145,1123,65,85,81,10,237,239,977,264,1088,856,14,1117,261,262,361,367,688,1124,15,73,273,19,278,330,18])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC11 : List Step := [
  (scl [232,-225,-243],[1091,971,233,853,839,1141,11,1122,1142,1143,8,1146,198,215,84,10,1123,237,239,870,1088,1013,983,1117]),
  (scl [-232,-228,-243,-225],[233,971,1091,839,853,149,194,214,83,217,10,1121,239,255,890,8,875,1123,870,983,984,1117,535,521,833]),
  (scl [-225,-243],[1141,11,1147,1148]),
  (scl [-50,80,-2,-8,-228,-232,-13],[839,853,333,858,870,944,896,522,875,350,349,843,845,237,10,422,247,277,506,19,221,12,860,405,633,632,4,675]),
  (scl [-37,-51,-2,-8,-13],[333,858,896,522,875,870,860,405,633,632,1,904]),
  (scl [80,-2,-8,233,-228,-232,-13],[839,853,333,858,870,944,896,350,349,843,845,237,10,422,247,1150,15,272,1151,544,12,19,221]),
  (scl [-2,-8,-13,233,-228,-232],[1152,273,857,15]),
  (scl [-228,-232,-243],[234,841,852,839,853,1091,971,233,1149,9,237,10,244,167,228,100,8,1123,1153]),
  (scl [233,-21,-232,-13],[839,853,1091,971,233,1020,995,232,257,237,10,422,416,256,247,244,1121,15,898,468,603,987,1104,818,402,403,968,870,8,7,45,47,1117,354,931,301,420,12]),
  (scl [-75,56,-81,234,59,61,-37,-8,235,-21,-13],[896,522,875,398,397,325,410,907,304,882,881,862,487,902,418,309,573,811,328,16,283,284,17]),
  (scl [-77,56,60,55,67,234,59,61,-37,66,65,69,235,-21,-13],[410,907,304,487,902,418,309,293,450,16,286,498,997,17]),
  (scl [-78,56,60,55,234,59,61,58,-13],[410,907,487,902,309,294,500,16]),
  (scl [-57,68,67,66,65,69,235,-21,64],[481,498,997,17]),
  (scl [56,-81,236,234,59,61,-37,-8,235,-21,-13],[967,896,522,875,398,397,325,278,410,907,304,882,881,862,487,902,418,309,1156,1157,1158,18,565,1159,16,283,284,835,17]),
  (scl [-81,236,234,59,61,-37,-8,235,-21,-13],[967,896,278,1160,280,327,478,536,18,334]),
  (scl [-56,76,236,-8,-13],[967,896,280,327,478,536,18,334]),
  (scl [-75,70,56,60,55,234,59,61,-37,66,-8,235,-13],[410,907,304,896,522,881,862,487,902,418,309,274,811,328,16,283,284,17]),
  (scl [-77,56,60,55,234,59,61,-37,66,65,69,235,-21,-13],[410,907,304,487,902,309,293,1157,16,435]),
  (scl [-75,56,60,55,234,59,61,-37,-8,235,-21,-13],[896,522,882,573,1163]),
  (scl [2,-232,-243],[839,853,233,971,1091,234,841,852,967,1149,9,247,896,244,237,10,1154,11,1155,174,8,843,522,469,845,230,349,422,964,12,304,882,881,862,231,571,487,902,418,309,297,1123,816,120,114,116,410,907,1161,19,476,483,966,1162,1158,1164,1165,18,275,565,1159,16,283,284,835,17]),
  (scl [-232,-243],[234,841,852,839,853,1091,971,233,1149,9,237,10,422,896,247,244,1154,11,1155,174,230,8,295,845,522,843,349,875,964,469,12,405,1166,870,333,1004,423,632,858,633,567,2]),
  (scl [-37,-47,-2,-8,-13],[333,858,870,410,896,522,875,405,632,633,452,895,1]),
  (scl [-8,-233,-243],[234,841,852,839,853,1020,995,232,840,1167,1149,9,237,10,422,416,896,247,844,331,1139,845,522,843,349,11,875,964,105,549,7,480,870,14,829,262,1168,945,12,489,222,925,19]),
  (scl [-2,-233,-243],[233,971,1091,234,841,852,839,853,840,1149,9,237,10,244,1169,8,172,170,897,1167,1122,422,896,256,247,870,350,517,974,667,973,1014,944,12,14,905,360,1117]),
  (scl [-233,-243],[234,841,852,839,853,1091,971,233,1020,995,232,840,1167,1122,1149,9,237,10,416,256,244,1169,8,897,56,172,1170,7,947,1102,1117,360,472,14]),
  (scl [-48,233],[842,260,15]),
  (scl [49,44,-243],[839,853,233,234,841,852,971,1091,840,967,1149,9,244,896,522,8,1171,1172,1121,1167,1122,237,10,422,256,247,972,301,420,14,261,262,361,367,876,808,15,11,273,164,168,1117,19,288,905,688,763,278,330,12,18,159]),
  (scl [-75,66,235,-21,-34,-13],[941,499,418,274,573,950,811,572,17])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC12 : List Step := [
  (scl [-223,44,-243],[233,971,1091,234,841,852,839,853,967,1171,1149,9,237,10,244,896,522,8,256,1167,1122,1121,1173,354,1117,164,11,257,15,273,609,571,415,941,499,380,418,50,113,51,19,278,588,1174,18,322,951,579,952,956,17]),
  (scl [44,-243],[234,841,852,1020,995,232,1149,9,416,1173,973,1102,1175,870,7]),
  (scl [-2,-243],[839,853,234,841,852,840,1171,1172,1167,1149,9,237,1176,879,14,261,15,273,897,1139,11,262,875,549,964,874,348,319,10,422,247,1168,1114,12,19,225]),
  (scl [-75,-243],[839,853,840,234,841,852,1149,9,1176,1171,1172,1167,237,879,14,261,15,247,874,875,549,319,964,348,422,897,1139,11,10,262,273,1177,1123,816,410,1113,19,225,12,902,405,903,919,467,109,881,315,418,274,576,811,917,916,17]),
  (scl [-243],[852,841,234,853,839,840,967,1149,9,237,247,309,896,422,902,487,10,1167,1171,1172,1176,319,348,874,875,879,897,964,549,14,955,1139,261,262,367,926,11,15,273,1177,297,1123,816,912,410,306,1113,451,19,225,111,118,119,12,304,405,903,919,467,334,1178,18,413,414,436,16,909,910,911,548,584,585,21]),
  (scl [-60,239,-8,-37,-51,98,-13],[955,896,909,910,911,548,584,585,21]),
  (scl [-57,235,70,-141,-44,69,-37,-51,-13],[881,418,282,286,303,435,906,17]),
  (scl [-63,236,77,78,-44,-37,-51,74,-13],[967,302,413,18]),
  (scl [-8,-37,-51,-47,-13],[839,853,304,273,876,11,926,367,262,237,10,487,902,896,309,862,522,908,1151,903,297,1123,816,919,912,410,467,306,1113,334,451,19,111,108,109,110,1180,1181,1182,16,414,1162]),
  (scl [-3,76,236,-37,-47],[967,367,996,1047,428,18,1048]),
  (scl [-37,-51,-47,-13],[839,853,1091,971,233,1020,995,232,1179,901,900,273,876,484,11,360,262,243,237,10,416,256,244,905,1183,8,897,1117,42,162,163,19,278,1184,7,424,465,466,425,24]),
  (scl [-2,-51,-47,-13],[839,853,1179,1185,876,670,420,901,900,938,273,484,11,808,361,262,237,10,422,418,896,247,870,1103,974,667,807,465,466,335,1096,410,537,797,12,24,994,425,424,962,544,897,404,19,945,1115,223,960,17,961,963,23]),
  (scl [223,-51,-47,-13],[839,853,1020,995,232,1091,971,233,1186,1185,876,670,420,11,808,361,360,243,237,10,422,416,256,247,244,1123,7,8,897,899,947,959,1117,12,156]),
  (scl [8,-51,-47,-13],[839,853,1091,971,233,1187,1185,876,670,420,11,808,361,360,243,237,10,422,256,247,244,8,897,41,42,1117,288,354,12,301]),
  (scl [-51,-47,-13],[839,853,876,11,808,361,262,237,10,422,896,247,273,670,420,1185,1186,1187,1188,522,843,349,816,12,410,93,1113,19]),
  (scl [-8,37,-47,-13],[839,853,261,1189,15,876,11,808,361,262,237,10,422,896,247,845,843,349,945,12,89,222,1123,870,489,829,925,19]),
  (scl [37,-47,-13],[839,853,1091,971,233,261,1189,15,876,11,808,361,360,243,237,10,422,256,247,244,1190,8,897,158,161,1117,288,354,931,301,420,12]),
  (scl [8,-47,-13],[839,853,1091,971,233,1191,905,261,1189,15,876,11,360,243,237,10,256,244,8,897,161,1117]),
  (scl [-68,78,76,236,-41,-141,-47],[967,367,1033,811,18]),
  (scl [-72,78,76,-47,-13],[839,853,967,1192,261,1189,15,237,10,876,11,1191,1168,1123,103,1162,896,522,816,410,907,101,902,908,903,919,297,304,367,487,309,284,450,481,16,18,932]),
  (scl [-71,56,-47,-13],[839,853,1192,896,522,1191,1168,816,410,907,261,1189,15,237,10,876,11,1123,101,902,908,903,919,297,304,487,309,283,884,936,16]),
  (scl [70,-80,-47,-13],[839,853,967,1192,261,1189,15,237,10,876,11,1191,1168,1123,103,476,1162,1195,958,896,522,816,410,907,102,101,902,908,903,919,297,881,875,862,304,367,487,418,309,334,1193,1194,17,274,435,18,281,293,16]),
  (scl [-80,-47,-13],[839,853,1192,896,522,1191,1168,816,410,907,261,1189,15,237,10,876,11,1123,103,101,902,908,903,919,297,304,487,309,476,1162,1196,430,498,835,16]),
  (scl [-70,-47,-13],[839,853,1192,261,1189,15,237,10,876,11,1191,1168,1123,103,262,104,1197,19,278,1162,896,522,816,410,907,101,902,908,903,919,297,304,487,309,430,498,835,16]),
  (scl [-47,-13],[839,853,237,10,487,902,418,896,309,261,262,876,11,1189,15,1191,304,1192,862,522,908,1168,875,881,903,1123,297,816,919,104,101,102,103,410,907,1197,19,278,325,1162,1195,1198,334,1193,1194,17,282,482,933,16]),
  (scl [235,-81,-223,-8,-57,70,-13],[839,853,840,1199,844,896,522,875,549,480,14,964,1076,930,349,843,862,845,481,435,286,237,10,422,418,247,1159,17,11,568,94,88,15,12,906,908]),
  (scl [-235,-232,-223,-13],[839,853,237,10,96,115,11,1155]),
  (scl [-79,233],[272,277,15])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC13 : List Step := [
  (scl [-8,-57,2,70,-13],[839,853,840,435,286,1199,237,10,422,418,896,247,844,845,862,522,843,349,1123,930,1076,875,964,549,480,14,1201,1159,1200,11,94,88,98,12,908,1202,1181,19,15,857]),
  (scl [-223,233,-228,8,-13],[839,853,233,971,1091,840,1172,1121,897,244,8,1199,237,10,256,42,43,1122,14,1117,354]),
  (scl [233,-228,81,8,2,-13],[839,853,233,971,1091,1020,995,232,840,244,8,1199,237,10,416,1172,1202,1204,7,1102,14,166,19,273,857,15]),
  (scl [-228,81,8,2,-13],[839,853,233,971,1091,1020,995,232,840,897,244,8,1199,237,10,416,256,1205,44,165,161,7,1122,947,1102,1117,14,472]),
  (scl [-3,-233,-21,44,-224,-57,-13],[839,853,435,286,237,10,418,256,947,1116,998,171,173,1117,268,601,625,1159]),
  (scl [-42,232,-21,-13],[840,1199,472,365,14]),
  (scl [-233,-21,81,44,-224,-57,2,-13],[839,853,1020,995,232,571,237,10,422,416,256,247,1207,7,55,46,48,53,19,1122,826,401,420,1208,1117,288,354,905,359,301,12]),
  (scl [81,8,-57,2,-13],[839,853,233,971,1091,840,1020,995,232,897,244,8,1199,237,10,416,256,1206,11,257,571,1209,1121,1172,1155,15,14,1122,1116,273,354,7,19,1117,52]),
  (scl [233,-21,-81,44,-224,-57,2,-13],[839,853,840,1020,995,232,435,286,1199,237,10,418,416,256,1121,1172,1155,14,1122,1116,354,415,7,1117,499,941,588,50,1159]),
  (scl [-21,-57,2,70,-13],[839,853,233,971,1091,1020,995,232,1203,1210,897,244,8,481,435,286,237,10,418,416,256,997,1211,1207,7,48,53,54,1122,1208,1117,1058,732,263,17]),
  (scl [-233,-228,44,-224,2,-13],[839,853,1020,995,232,840,1199,237,10,416,256,44,165,161,7,1122,947,1102,1117,14,472]),
  (scl [-57,2,70,-13],[839,853,1091,971,233,1020,995,232,840,1199,237,10,422,416,896,256,247,244,1203,8,897,1212,11,1213,1121,1172,1204,7,899,947,959,1102,525,14,157,160,1117,311,923,470,12]),
  (scl [223,233,-228,-58,2,-13],[839,853,840,1020,995,232,1091,971,233,1199,949,415,1172,14,1121,477,420,948,304,237,10,422,416,256,247,244,1123,7,8,897,899,157,160,1117,311,470,12]),
  (scl [233,-228,-58,2,-13],[839,853,840,949,415,477,420,304,1199,237,10,422,896,247,1172,14,1215,1204,88,522,349,875,964,549,12]),
  (scl [-223,-233,-228,49,-13],[839,853,1091,971,233,840,1199,237,10,896,244,44,94,8,14,522,480,875,549]),
  (scl [-228,-58,2,-13],[1091,971,233,949,415,244,1216,1217,1123,8,897,1213]),
  (scl [223,-233,-58,2,-13],[839,853,1020,995,232,1091,971,233,1218,11,477,420,949,948,304,237,10,422,416,256,247,244,1123,7,8,897,899,1116,998,169,171,1117,357,358,12]),
  (scl [44,-223,-233,-21,45,-13],[839,853,1091,971,233,237,10,896,256,244,522,8,48,53,1122,1208,1117]),
  (scl [-233,-58,2,-13],[839,853,1218,11,477,420,949,948,304,237,10,422,247,1219,1220,348,897,964,469,1139,12,112]),
  (scl [-58,2,-13],[840,1199,949,415,1218,11,1221,1172,1155,14]),
  (scl [232,233,-63,78,2,-13],[839,853,840,1091,971,233,1020,995,232,967,1202,1172,1121,293,1199,237,10,416,256,244,1122,14,844,354,1102,879,8,1117,7,42,52,51,11,257,609,15,273,302,19,18,278]),
  (scl [-49,-228,233,2,-13],[1020,995,232,416,844,1102,1204,7]),
  (scl [223,38,34,-228,-232,42,2,-13],[839,853,1020,995,232,1091,971,233,237,10,422,416,256,247,244,1123,7,8,897,899,947,157,160,1117,311,923,470,12]),
  (scl [-51,-37,-44,236,-63,78,-13],[293,1012,1182]),
  (scl [233,-63,78,2,70,-13],[839,853,533,284,283,237,10,422,418,896,247,1121,1223,1155,11,1224,972,301,420,1225,1204,1201,88,97,862,522,349,875,964,549,12,1226,15,285,503,810,17]),
  (scl [-223,-228,-233,-13],[839,853,1091,971,233,237,10,244,44,1217,8,844]),
  (scl [-228,-233,2,-13],[1091,971,233,244,1228,1123,8,897,1213]),
  (scl [223,-233,2,-13],[839,853,1020,995,232,1091,971,233,1229,11,237,10,422,416,896,256,247,244,1123,7,8,897,899,947,959,525,1116,998,169,171,1117,357,358,969,12])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC14 : List Step := [
  (scl [8,-223,-21,-233,-13],[839,853,1091,971,233,840,1199,237,10,244,8,897,53,1220,354,359,14,480]),
  (scl [55,60,234,56,61,59,70,-13],[839,853,967,410,870,1222,1214,907,237,10,487,902,418,896,309,1158,16,283,284,293,533,1227,1229,11,571,570,1230,1231,862,522,1139,882,1201,117,116,17,274,275,324,18,19,476]),
  (scl [-233,-55,2,-13],[839,853,483,237,10,896,1229,1230,11,1231,571,522,1139,875,117,397,19]),
  (scl [-8,-223,233,-55,-13],[839,853,840,1202,300,514,483,1199,237,10,896,844,522,14,875,1155,397,11,19,98]),
  (scl [-223,233,42,-55,-13],[839,853,1091,971,233,840,300,514,329,494,1199,237,10,256,244,1234,8,897,1204,11,1155,14,354,415,1117,1174,50]),
  (scl [-55,61,2,-13],[839,853,1020,995,232,1091,971,233,840,1199,237,10,416,256,244,300,329,432,514,1233,1235,1123,7,8,897,947,1102,1117,14,1155,160,11]),
  (scl [223,233,2,-13],[1020,995,232,840,1172,1121,1199,416,896,7,959,1102,525,14,1155,1225,11]),
  (scl [-75,-8,233,-60,-13],[504,937,15]),
  (scl [-50,75,78,237,236,-8,79,-60,-13],[967,281,857,939,19,18,278]),
  (scl [-232,233,-60,2,70,-13],[839,853,1237,1202,308,237,10,422,896,247,1155,11,1224,1204,88,97,99,98,301,845,522,334,875,964,549,12,1238,1239,15,864,1180]),
  (scl [233,-60,2,70,-13],[839,853,840,1091,971,233,967,935,479,281,1199,237,10,418,256,244,1121,1172,1202,1237,1240,1122,14,844,354,879,415,1224,836,8,1117,11,50,52,51,569,574,966,598,1174,19,278,18,322,579,17]),
  (scl [-60,2,70,-13],[839,853,237,10,896,1241,1229,1230,11,571,1231,966,522,1139,875,117,398,19]),
  (scl [-233,-234,2,-13],[839,853,237,10,1229,1230,11,114,1231,1139]),
  (scl [-21,-223,233,-234,-13],[839,853,840,1091,971,233,1172,1121,1199,237,10,256,244,257,1155,15,1122,1139,14,403,8,354,1117,49]),
  (scl [-234,2,-13],[839,853,840,1199,237,10,1243,1172,1237,1244,11,1224,95,14]),
  (scl [-228,233,-56,2,70,-13],[839,853,840,967,1237,1172,478,327,280,1199,237,10,896,1224,1204,14,334,940,97,18]),
  (scl [233,-56,2,70,-13],[839,853,840,1091,971,233,1199,237,10,256,244,1121,1172,1202,1237,1246,11,257,1155,15,1122,1139,14,273,403,8,354,415,1117,559,52,19]),
  (scl [-56,2,70,-13],[839,853,237,10,1247,1229,1230,11,1231,1139,940,116,1162]),
  (scl [-233,59,70,-13],[410,870,1248,1245,1242,1229,1230,1233,11,1232,1231,297]),
  (scl [59,70,-13],[839,853,1091,971,233,840,967,1199,237,10,256,244,410,870,1242,1245,1248,1249,1121,1172,1202,1237,1235,1232,297,411,954,8,1204,11,257,1155,15,1122,14,273,1012,953,354,380,1117,52,51,19,18,278]),
  (scl [-8,233,-59,-13],[840,1199,408,1014,973,14,1155,11,896,522,1153,816]),
  (scl [233,-59,-13],[839,853,840,1091,971,233,1199,408,1014,973,14,944,421,1021,628,976,237,10,422,256,247,244,1121,1155,11,1251,8,897,160,157,12,905,923,1117]),
  (scl [-228,-59,-13],[839,853,840,1091,971,233,1252,1199,408,1014,973,14,944,421,1021,628,976,237,10,422,896,247,244,1229,227,226,165,220,8,12,522,299,333,908,633,895,875,632,1,2,925,965,19,927,928,929,497,22]),
  (scl [-37,-8,-59,-13],[295,896,1253,11,522,816,1004,817,875,299,408,908,633,895,632,567,2]),
  (scl [-8,70,-13],[839,853,840,1250,1253,11,1252,1199,408,1014,973,14,944,421,1021,647,994,628,976,237,10,422,418,896,247,522,978,993,816,1103,989,1254,12,335,229,17]),
  (scl [70,-13],[839,853,840,1091,971,233,1199,237,10,422,256,247,244,1250,408,976,628,973,1014,1021,421,944,14,1252,1253,11,1003,999,1255,8,897,169,171,12,1117,905]),
  (scl [-233,8,-13],[1256,1096,870,1229,1230,11,1231]),
  (scl [8,-13],[839,853,1091,971,233,840,1256,1096,870,1245,1222,408,835,600,536,498,430,326,1199,237,10,487,902,309,256,244,8,897,1257,1121,1172,1202,1237,1235,1204,16,11,257,1155,15,1122,14,273,1117,415,52,957,19])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC15 : List Step := [
  (scl [-13],[309,902,487,1256,430,498,536,600,1096,835,870,408,1222,1245,1258,859,1236,16]),
  (scl [225],[1259,234,841,852,9]),
  (scl [-70,-40,76,-51,-47,236,-8],[967,367,649,1096,762,306,18,451]),
  (scl [-62,72,70,-37,64,-51,-47,235,-8],[908,287,861,379,1063,1072,1073,17]),
  (scl [-53,72,70,-37,64,-51,-47,235,-8],[908,991,643,705,707,708,1068,17]),
  (scl [-57,72,70,-141,64,-51,-47,235,-8],[286,435,936,1076,930,1066,17]),
  (scl [-78,61,70,-37,-40,-51,-47,235,234,-8],[908,305,304,378,322,323,1071,1074,1077,1075,1262,1263,1264,16,494,495,626,383,918,1067,17]),
  (scl [-53,70,-37,64,-51,-47,235,-8],[883,1263]),
  (scl [-62,70,-37,64,-51,-47,235,-8],[908,1087,1262]),
  (scl [-54,78,-37,-40,76,-51,74,236,-8],[967,908,709,1070,18]),
  (scl [-57,70,-141,64,-51,-47,235,-8],[481,1264]),
  (scl [-63,78,-40,76,-51,-47,235,236,-8],[967,1261,378,367,283,284,482,533,710,292,1062,17,18,811]),
  (scl [-55,70,-37,64,-51,-47,235,-8],[494,495,626,383,291,918,1067,17]),
  (scl [-60,78,-37,-40,76,-51,74,236],[967,715,431,18]),
  (scl [-56,78,-40,76,-47,236],[967,367,327,1041,18]),
  (scl [61,-37,-40,76,-51,-47,235,234,236,-8],[967,378,1261,1271,908,1269,1267,1266,305,304,367,1265,1268,1270,1272,1273,16,1040,1069,18]),
  (scl [-40,34,76,-51,-47,230,235,234,236,-8],[808,361,310,338,362,378,528,12,908,1261,1266,1274,297,859,631,633,540]),
  (scl [-45,-81,-51,74,236],[967,278,688,330,763,18]),
  (scl [-226,232,-223,-8],[1259,1260,840,1139,11,1122,1088,844,63,60,61,62,58,57,64,1121,1172,1202,14,261,367,15,273,19,278,1276,1117,872,1275]),
  (scl [-61,-176,-144,-81,-51,-47,-8],[921,306,297,544,908,633,920,3]),
  (scl [-37,61,56,55,63,54,53,60,62,59,57,234],[304,305,16]),
  (scl [37,230,35,36,38,34,39,-16,32],[392,12]),
  (scl [-231,76,236,-51,-47,232,-223,-8],[839,853,1260,1179,967,1277,10,515,273,367,361,262,977,856,1106,851,850,847,627,1139,11,310,77,78,70,80,19,558,889,892,1280,382,387,885,908,384,1018,1016,736,24,458,1017,1059,986,859,451,18,274,279,327,1064,678,629,1279,533,835,1062,17]),
  (scl [-45,236,-51,-47,232,-223,-8],[839,853,1260,273,367,361,262,1277,10,1139,11,1124,1276,74,19]),
  (scl [236,-51,-47,232,-223,-8],[1259,839,853,1260,273,360,262,1277,10,239,1139,11,1122,1088,1282,1117,80,1281,19,278]),
  (scl [-236,-47,232,-223,-8],[1259,839,853,1260,361,360,1277,10,239,1139,11,1122,1088,73,79,1124,1117]),
  (scl [-47,232,-223,-8],[1259,839,853,1260,1277,10,239,1139,11,1122,1088,261,360,361,1284,1283,15,72,76,1124,1117]),
  (scl [232,-223,-8],[853,839,840,1260,310,844,1139,11,1277,10,847,850,851,1106,1285,14,264,970,1172,358,1280,72])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC16 : List Step := [
  (scl [35,-16,42,231,230,-8],[1259,1106,851,850,847,239,1088,310,1124,1280,1117,1019,521]),
  (scl [-228,-223,-8],[1260,853,839,1286,82,59,71,75,1121,10,1287,1060,828,15]),
  (scl [-223,-8],[1260,853,839,310,1286,1288,11,257,987,15,68,86,87,10,847,850,851,1106,848,1280,1287,387,635]),
  (scl [-16,-21,-8],[1259,1260,257,987,15,1289,1123,870,999,1003,1139,333,631,1021,1088,310,239,847,850,851,848,1134,986,985,1117,1125,218,1280]),
  (scl [-33,-21,-8],[1259,839,853,1260,257,987,15,1139,1290,10,203,1289,1123,870,999,1003,333,1088,362,1023,1117]),
  (scl [-39,231,43,42,44],[288,528,1117]),
  (scl [-38,-21,-8],[1259,839,853,1260,257,987,15,1139,1290,10,203,1289,1123,870,999,1003,1088,846,338,511,1117]),
  (scl [-34,-21,-8],[1259,839,853,1260,257,987,15,1139,1290,10,203,1289,1123,870,999,1003,333,1088,872,687,1117]),
  (scl [-37,-21,-8],[1259,839,853,1260,1179,571,1289,1123,419,1139,257,987,15,1290,10,205,19,203,870,999,1003,1088,924,511,1117,825,820,821,822,823,824,24]),
  (scl [-21,-8],[1259,853,839,1260,1289,1123,870,1021,1088,310,257,987,1139,1003,999,15,1290,10,202,203,1291,1292,1293,1294,1295,12,359,873,1117]),
  (scl [-35,42,-8],[1259,840,1260,853,839,1296,11,1289,1123,870,333,631,1014,1088,844,361,1022,1104,828,946,14,15,191,212,10,1117,983]),
  (scl [-45,230,35,-8],[1289,1123,870,1021,333,310,288,511,687,1023,846,924,12]),
  (scl [-43,-226,-228],[1260,468,563,1122,15,191]),
  (scl [-51,-143,-141,-40,-8],[1179,1289,1123,870,333,631,541,669,552,553,551,750,751,24]),
  (scl [233,51,-226,-8],[840,1260,1289,1123,870,1296,829,11,1014,844,1202,15,261,506,14,19,193]),
  (scl [231,230,42,-8],[853,839,1260,840,1259,1297,1298,1296,11,1289,1123,870,333,631,1096,1021,1014,1103,1088,310,844,1287,10,1299,1292,1117,338,362,872,378,12,908,633,787,539,540,991,1300,1301,191,195,14,807,797,780,17]),
  (scl [-64,-47,238,-143,-141,85,-2],[1092,870,538,788,789,790,791,792,1093,1094,1095,1011,20]),
  (scl [-65,-47,-141,-8],[1179,1289,1123,870,333,631,783,781,784,786,782,785,24]),
  (scl [-69,-141,-51,-8],[1179,1289,1123,333,870,945,633,631,746,744,748,747,743,745,24]),
  (scl [-141,-51,-231,-8],[853,839,1260,840,1259,1289,1123,1092,412,1296,11,870,333,631,1096,1014,1103,844,945,787,633,1305,555,10,183,186,189,14,807,797,780,1303,1304,17]),
  (scl [-51,79,-231,230,35,-8],[1260,853,839,1289,1123,870,1296,829,11,333,631,1021,310,1306,908,544,19,188,10,847,850,851,1280]),
  (scl [233,-231,230,35,-8],[840,1260,1289,1123,870,1296,829,11,1014,844,1202,1307,15,261,506,14,19,213]),
  (scl [230,42,-8],[1260,840,853,839,1297,1296,11,1289,1123,870,1021,1014,310,844,1302,1308,212,184,14,10,847,850,851,984,1280,1304,908]),
  (scl [-231,-230,-8],[1260,853,839,840,1289,1123,870,1296,829,11,333,631,1014,844,175,207,208,209,10,14,1202,986,261,19,15,1278]),
  (scl [-16,43,42,-8],[1259,1309,1310,1289,1123,870,1088,239,983,1117]),
  (scl [232,233,42,-8],[1259,840,853,839,1260,1202,1309,1310,1289,1123,870,1296,829,11,333,631,1014,1088,844,1122,14,261,367,15,1311,10,181,180,19,1276,544,1117,908,633,1300]),
  (scl [233,42,-8],[1260,853,839,1309,1289,1123,870,1296,829,11,1202,1312,176,211,10,19,1311,506,468,15]),
  (scl [42,-8],[1260,853,839,1296,11,1309,1313,210,177,1122,10,1311])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC17 : List Step := [
  (scl [-8],[840,853,839,1260,844,1289,1123,870,1014,1296,11,1314,360,1013,1121,14,10,191]),
  (scl [-226,-232,-42],[1260,1091,971,1315,233,1121,191,133,11,8,1001]),
  (scl [-232,-42],[853,839,1091,971,233,1260,1315,1121,1316,10,255,8,155,148,1132,11]),
  (scl [-16,-42],[1091,971,1315,233,840,1260,967,1317,1121,671,360,255,890,977,1137,267,269,855,8,636,856,11,151,14,150,19,832,278,18]),
  (scl [-228,-42],[839,853,1260,1091,971,1315,233,840,1020,995,232,967,1318,10,1317,1121,671,360,60,196,124,197,8,336,1105,14,514,1014,832,870,7,996,18,278,476,508,19]),
  (scl [-42],[853,839,840,1091,971,1315,233,1260,1020,995,232,360,1121,1317,1318,10,1319,11,1003,365,1001,1116,870,14,8,1007,29,7]),
  (scl [-4,-21,232],[840,876,1007,1010,14]),
  (scl [-142,47,232],[840,973,1014,14]),
  (scl [-233,-21,-226,232],[232,995,1020,1260,1091,971,1315,233,1320,840,1116,1321,876,1322,870,7,1122,67,29,66,8,314,526,550,1000,1099,1105,1117,14,319,874,964,469,1008,12]),
  (scl [-32,242,-49,-51,-21],[938,386,886,887,888,23]),
  (scl [-21,-226,232],[1020,995,232,840,1091,971,1315,233,1260,1320,1122,257,876,1137,1116,1321,1322,870,7,1323,1172,15,14,1104,818,1110,354,530,879,8,27,30,26,1117,338,362,872,1324,12,877,878]),
  (scl [-49,2,-228,-226],[1020,995,232,1091,971,1315,233,1260,1010,1102,1105,7,8,25]),
  (scl [47,-226,232],[840,1260,1091,971,1315,233,1020,995,232,967,1325,11,1322,870,1326,14,514,660,832,1172,60,196,124,197,8,336,7,996,18,278,476,508,19]),
  (scl [-233,-3,-9,-47,-228,-226,43],[1260,1320,1099,1000,550,526,314,808,361,262,177,184,196,197,1117,319,874,12,1184,278,476,19]),
  (scl [-237,-3,-9,-47,-228,-226,43],[1260,1320,1099,1000,550,526,314,808,361,181,188,1117,319,874,12,865,428,547,866,868,830,1085,6]),
  (scl [-37,-3,-9,-47,-228,-226,43],[1260,1320,262,261,1328,15,273,1329,19,278,1000,550,428,1184,187,1117,865,866,867,868,830,1085,6]),
  (scl [-44,230,37,-9,-47],[1099,526,314,808,361,319,874,12]),
  (scl [-38,56,234,59,-81,-51,55,57,-3,-9],[546,283,347,869,863,1009,531,1109,1098,16]),
  (scl [230,-3,-9,-47,-228,-226,43],[1320,1260,967,1330,343,316,262,261,1328,15,273,1329,19,278,546,495,283,800,1047,996,347,869,1099,1000,550,526,863,314,808,367,361,1331,1117,185,187,18,327,1332,12,289,949,1101,1100,16]),
  (scl [-3,-9,-47,-228,-226,43],[1260,1320,967,1000,550,863,367,262,261,869,347,546,996,1047,800,283,495,1328,15,273,1329,19,278,1330,343,316,1333,175,178,180,1117,18,1084,317,327,1082,1083,16]),
  (scl [-44,37,68,70,66,67,69,72,71,-9,-47,-228,-226],[1260,532,881,1331,17,179]),
  (scl [37,-2,-9,-47,-228,-226,43],[1320,1260,870,797,1096,805,807,749,871,1103,1334,834,1099,1000,550,532,526,314,808,361,1335,1117,175,186,17,499,1097,12]),
  (scl [-231,-37,80,-183,-2,79,50,-228,-226],[1260,870,184,188,15,19,543]),
  (scl [-9,223,-47,21,-226,43],[1020,995,232,1320,1260,262,261,11,318,336,532,550,1000,1334,7,834,870,1103,871,749,807,805,1096,829,797,1336,1337,1117,875,881,689,17,19,199]),
  (scl [-44,-2,-37,-81,-47],[1259,870,875,545,689,631,817]),
  (scl [-53,-40,-77,68,70,67,72,-37,235,-47],[378,1038,705,1039,707,17]),
  (scl [-2,-37,-81,-51,231,236,235,234,-47,43],[967,1320,305,304,367,1276,278,870,943,1103,807,566,1096,797,18,1339,1117,1273,1272,709,710,1040,1042,1043,1046,1340,16,631,633,527,540]),
  (scl [-37,3,-81,-51,231,236,235,234,223,-47,43],[1020,995,232,1320,967,367,1276,278,304,305,924,1341,7,988,352,1117,290,315,353,875,881,1056,325,1049,1051,1054,1053,397,18,321,322,1050,1052,1057,16,287,379,1055,1090,17])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC18 : List Step := [
  (scl [-4,37,45,231,230,-47,43],[1320,808,361,988,684,813,1117,319,348,874,12]),
  (scl [-33,-41,-2,-81,119,242,-47],[870,1015,921,516,1035,1036,1034,1037,23]),
  (scl [-44,-77,-2,37,-81,-51,230,234,242,-47],[529,870,544,631,938,808,361,319,874,875,1089,1081,397,1344,12,374,386,1024,1027,1028,1030,1031,1029,1032,16,1025,1026,23]),
  (scl [3,-81,-51,231,236,235,230,234,242,223,-47,43],[1020,995,232,967,1320,367,1276,278,808,361,1342,1343,7,870,943,566,544,18,631,529,1345,1117,338,362,872,1273,710,1040,1042,1043,715,12,374,1030,1044,1045,717,16]),
  (scl [44,37,32,45,231,230,-47,43],[1320,808,361,1292,1117,338,362,872,12]),
  (scl [223,-47,21,-226,43],[1091,971,1315,233,1260,808,367,361,262,261,11,1338,8,129,125,121,126,124,127,122,128,15,273,19,278,1276,1346,523,1184,1347,319,348,874,518,12]),
  (scl [-226,232],[1260,1091,971,1315,233,1320,967,1122,1325,11,1327,261,262,367,1348,60,63,58,57,64,25,15,8,273,550,1000,19,1117,278,1331,865,1078,1080,1079,18]),
  (scl [-142,-81,-33,232],[840,839,853,1320,1315,1349,10,264,890,636,14,556,1015,921]),
  (scl [-231,-81,-37,232],[233,1315,971,1091,840,1320,839,853,1260,1020,995,232,1349,10,387,1350,870,278,264,890,636,14,1137,11,255,8,615,32,145,7,1184]),
  (scl [-81,-37,232],[233,1315,971,1091,840,839,853,1320,967,1020,995,232,1260,1349,10,387,264,890,636,14,367,1137,11,977,856,875,255,8,615,239,1122,278,1350,870,1351,1117,1005,688,330,428,18,7,35]),
  (scl [-223,81,232],[233,1315,971,1091,840,839,853,1320,1260,1349,10,264,890,636,14,262,261,1137,11,255,8,34,36,15,19,273]),
  (scl [-231,81,232],[233,1315,971,1091,840,839,853,1320,1260,1349,10,264,890,636,14,262,261,1137,11,255,8,143,146,15,19,273]),
  (scl [-37,232],[839,853,1320,1020,995,232,1349,10,890,875,615,239,1122,1352,1353,1354,1117,1005,983,428,870,7]),
  (scl [81,232],[233,1315,971,1091,840,839,853,1320,1020,995,232,1260,1355,1349,10,264,890,636,14,808,361,262,261,1137,11,875,255,8,615,239,1122,1353,1354,1117,1292,983,870,7,523,524,980,1280,139,141,15,19,273]),
  (scl [231,232],[233,1315,971,1091,840,839,853,1320,967,1260,1020,995,232,1356,278,1355,1349,10,264,890,636,14,808,367,361,1137,11,977,856,875,255,8,615,239,1122,1117,1292,688,983,330,870,18,35,140,7,523,524,980,1280]),
  (scl [-3,232],[840,1320,1260,839,853,233,1315,971,1091,1349,10,255,8,1137,11,1357,137,1355,264,890,636,14,808,361,523,980,981,982,1280]),
  (scl [232],[853,839,1320,1091,971,1315,233,840,1260,1020,995,232,967,1349,10,255,890,977,615,1137,264,8,636,856,11,14,261,361,367,808,1355,1356,278,892,1357,32,137,143,144,145,15,1358,7,870,566,544,554,555,984,18,631,935,941,534,992,533,535,529,1280,374,630,1061,1030,557,16]),
  (scl [231,45,-16],[233,971,1091,1315,1320,1359,1260,890,875,255,8,239,1132,1117,11,468,563,148,15]),
  (scl [-16,-142],[1091,971,1315,233,1260,1359,255,555,983,8,1360,155,142,11,257,388,15]),
  (scl [-231,-142],[839,853,1359,1260,1361,10,183,203,11,257,603,15]),
  (scl [-21,-142,37],[839,853,1359,1260,1091,971,1315,233,1320,1362,1361,10,1021,257,999,603,15,133,202,8,314,526,550,1000,1099,1117,319,874,469,12]),
  (scl [-2,37],[853,839,1359,1260,1091,971,1315,233,1320,870,1361,10,1362,1363,11,829,123,1299,191,193,8,1202,19,506,1118,15]),
  (scl [-226,-228,231,37],[1260,1359,1091,971,1315,233,1320,1364,59,176,123,1299,8,1120,314,526,1000,1099,1117,319,874,875,964,12,549]),
  (scl [-228,231,37],[853,839,1091,971,1315,233,1260,1359,1020,995,232,1364,1365,10,255,615,1360,8,288,562,148,33,138,7,523,524,980,1280,1104,828,15]),
  (scl [-224,-21,231,2],[1315,839,853,1260,1359,1020,995,232,1320,1132,10,571,257,28,133,135,134,15,273,898,468,638,1012,19,7,1276,988,353,1117]),
  (scl [231,37],[853,839,1091,971,1315,233,1359,1260,1020,995,232,1320,1364,1366,11,257,1132,10,1367,8,314,336,526,550,1000,1099,1110,15,202,68,7,998,1117,319,874,964,469,12]),
  (scl [-226,-21,-231],[1359,1260,1091,971,1315,233,257,131,203,8,15,1110]),
  (scl [-21,37],[853,839,1091,971,1315,233,1260,1359,1020,995,232,1368,1364,257,1369,10,255,615,8,38,155,7,15,898])
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
noncomputable def traceTableC19 : List Step := [
  (scl [-228,-231],[839,853,233,1315,971,1091,1359,1260,142,183,8,10,255]),
  (scl [37],[1368,1370,11,1371]),
  (scl [-16,-228],[1091,971,1315,233,1359,1260,1372,1020,995,232,1371,255,615,1361,1360,8,870,1005,33,428,7]),
  (scl [-51,-3,-228],[1372,839,853,1359,1260,233,1315,971,1091,1320,967,1371,1373,10,123,8,550,1299,1000,1117,875,549,865,428,868,1108,1047,996,191,1202,193,192,273,1012,19,18,278]),
  (scl [-3,-228],[839,853,1359,1260,233,1315,971,1091,1320,1371,1373,10,123,8,550,1299,1000,1117,191,1202,193,546,1374,15,857,568,19]),
  (scl [-50,-228],[232,233,1315,971,1091,839,853,1260,1359,995,1020,1373,10,59,123,8,336,1375,7,870,191,1202,193,857,506,19]),
  (scl [-228],[853,839,1359,1260,1091,971,1315,233,1320,1372,1020,995,232,1371,1373,10,59,123,1299,191,193,8,1202,336,550,1000,1117,865,1375,7,870,1376,15,273,542,19]),
  (scl [21],[1377,11]),
  (scl [-50],[1378,257]),
  (scl [-79],[1378,571]),
  (scl [-51],[1372,1091,971,1315,233,1378,1020,995,232,1260,1359,898,603,1110,1107,870,8,351,1367,7,38]),
  (scl [233],[1381,1379,15]),
  (scl [-237],[1382,1260,1378,1359,1315,853,839,219,205,1132,10]),
  (scl [-4,2],[1091,971,1315,233,853,839,1378,1382,1260,336,615,8,10,1367,132]),
  (scl [-223],[1382,853,839,1260,1378,1359,1315,68,87,10,1132]),
  (scl [2,3],[1020,995,1385,232,1384,7]),
  (scl [-80],[1372,853,839,1359,1382,1260,1091,971,1315,233,1320,1378,958,819,428,1386,870,1103,989,1096,1361,1362,999,10,133,204,8,532,550,1000,834,749,1117,875,881,634,17]),
  (scl [81],[1387,1383,1380,19]),
  (scl [-2],[1388,1378,419]),
  (scl [-163],[1388,1378,815]),
  (scl [3],[1389,1386]),
  ([],[1390,1391,1372,428])
]
noncomputable def traceTable : List Step := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19].flatten
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC0 : conflictTableC0.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC1 : conflictTableC1.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC2 : conflictTableC2.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC3 : conflictTableC3.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC4 : conflictTableC4.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC5 : conflictTableC5.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC6 : conflictTableC6.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC7 : conflictTableC7.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC8 : conflictTableC8.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC9 : conflictTableC9.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC10 : conflictTableC10.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC11 : conflictTableC11.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC12 : conflictTableC12.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC13 : conflictTableC13.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC14 : conflictTableC14.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC15 : conflictTableC15.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC16 : conflictTableC16.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC17 : conflictTableC17.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC18 : conflictTableC18.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC19 : conflictTableC19.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC20 : conflictTableC20.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC21 : conflictTableC21.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC22 : conflictTableC22.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC23 : conflictTableC23.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC24 : conflictTableC24.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC25 : conflictTableC25.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC26 : conflictTableC26.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC27 : conflictTableC27.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC28 : conflictTableC28.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC29 : conflictTableC29.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC30 : conflictTableC30.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC31 : conflictTableC31.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC32 : conflictTableC32.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC33 : conflictTableC33.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC34 : conflictTableC34.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC35 : conflictTableC35.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC36 : conflictTableC36.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem okconflictTableC37 : conflictTableC37.all (checkRow rows 222) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem allConflicts : ∀ row ∈ conflictTable, certifyRow rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC1 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC2 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC3 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC4 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC5 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC6 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC7 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC8 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC9 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC10 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC11 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC12 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC13 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC14 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC15 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC16 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC17 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC18 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC19 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC20 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC21 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC22 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC23 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC24 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC25 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC26 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC27 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC28 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC29 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC30 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC31 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC32 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC33 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC34 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC35 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC36 row hrow)
  · exact checkRow_sound rows 222 row (List.all_eq_true.mp okconflictTableC37 row hrow)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem replayOK : replay (initial .empty 1 (clauses baseTable conflictTable)) ((clauses baseTable conflictTable).length+1) traceTable = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem noModel (x : Row 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClause (assignment rows 222 x b) c) : False :=
  no_model rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9RefinedL00011
namespace FLTrial.K9RefinedL00011
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : Source) : Bool := decide (Source.good (k := 9) rows 222 s)
noncomputable def source0 : List Source := [
  .ray [0,2,3,4,5,6,7,9,10] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨156,-1⟩,⟨155,-2⟩],
  .ray [0,2,3,4,5,6,7,9,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨156,-1⟩,⟨175,-1⟩],
  .ray [0,2,3,4,5,6,8,10,11] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨157,-2⟩,⟨176,-2⟩,⟨175,-1⟩],
  .ray [0,2,3,4,5,6,7,9,12] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨145,-1⟩,⟨156,-1⟩,⟨201,-2⟩],
  .ray [0,2,3,4,5,6,8,10,12] [⟨141,-1⟩,⟨142,-2⟩,⟨143,-1⟩,⟨144,-2⟩,⟨157,-2⟩,⟨176,-2⟩,⟨201,-2⟩],
  .ray [0,3,4,5,6,7,8,11,12] [⟨161,-1⟩,⟨162,-1⟩,⟨163,-3⟩,⟨164,-1⟩,⟨165,-1⟩,⟨207,-1⟩,⟨206,-3⟩],
  .fresh 0 [⟨1,1⟩,⟨2,1⟩,⟨3,1⟩,⟨4,1⟩,⟨5,1⟩,⟨6,1⟩],
  .fresh 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .fresh 2 [⟨12,1⟩,⟨13,1⟩,⟨14,1⟩,⟨15,1⟩],
  .fresh 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .fresh 5 [⟨21,1⟩],
  .fresh 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .fresh 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .fresh 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .fresh 10 [⟨50,1⟩,⟨51,-1⟩],
  .fresh 11 [⟨52,1⟩,⟨53,1⟩,⟨54,1⟩,⟨55,1⟩,⟨56,-1⟩,⟨57,-1⟩,⟨58,-1⟩,⟨59,-1⟩,⟨60,-1⟩,⟨61,-1⟩,⟨62,-1⟩,⟨63,-1⟩]
]
set_option maxHeartbeats 0 in
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List Source := [
  .fresh 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .fresh 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩],
  .fresh 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .fresh 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .fresh 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .fresh 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .fresh 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .fresh 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [0,1,2,3,5],
  .capacity [0,1,2,3,7],
  .capacity [0,1,2,3,8],
  .capacity [0,1,2,3,9],
  .capacity [0,1,2,3,10],
  .capacity [0,1,2,3,19],
  .capacity [0,1,2,3,20],
  .capacity [0,1,2,5,8]
]
set_option maxHeartbeats 0 in
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List Source := [
  .capacity [0,1,2,5,9],
  .capacity [0,1,2,5,10],
  .capacity [0,1,2,5,13],
  .capacity [0,1,2,5,14],
  .capacity [0,1,2,5,20],
  .capacity [0,1,2,8,9],
  .capacity [0,1,2,9,10],
  .capacity [0,1,2,10,14],
  .capacity [0,1,3,5,7],
  .capacity [0,1,3,5,8],
  .capacity [0,1,3,5,9],
  .capacity [0,1,3,5,10],
  .capacity [0,1,3,7,9],
  .capacity [0,1,3,7,10],
  .capacity [0,1,3,8,9],
  .capacity [0,1,3,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List Source := [
  .capacity [0,1,3,8,11],
  .capacity [0,1,3,8,12],
  .capacity [0,1,3,8,13],
  .capacity [0,1,3,8,14],
  .capacity [0,1,3,9,10],
  .capacity [0,1,3,10,12],
  .capacity [0,1,3,10,14],
  .capacity [0,1,3,10,20],
  .capacity [0,2,3,5,7],
  .capacity [0,2,3,5,8],
  .capacity [0,2,3,5,9],
  .capacity [0,2,3,5,10],
  .capacity [0,2,3,5,11],
  .capacity [0,2,3,5,12],
  .capacity [0,2,3,5,13],
  .capacity [0,2,3,5,14]
]
set_option maxHeartbeats 0 in
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List Source := [
  .capacity [0,2,3,5,20],
  .capacity [0,2,3,7,10],
  .capacity [0,2,3,8,10],
  .capacity [0,2,3,9,10],
  .capacity [0,2,3,10,20],
  .capacity [0,2,5,7,8],
  .capacity [0,2,5,7,9],
  .capacity [0,2,5,7,10],
  .capacity [0,2,5,7,13],
  .capacity [0,2,5,7,14],
  .capacity [0,2,5,8,9],
  .capacity [0,2,5,8,10],
  .capacity [0,2,5,8,11],
  .capacity [0,2,5,8,12],
  .capacity [0,2,5,8,13],
  .capacity [0,2,5,8,14]
]
set_option maxHeartbeats 0 in
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List Source := [
  .capacity [0,2,5,8,20],
  .capacity [0,2,5,9,10],
  .capacity [0,2,5,9,20],
  .capacity [0,2,5,10,20],
  .capacity [0,2,5,14,20],
  .capacity [0,2,7,9,10],
  .capacity [0,2,8,9,10],
  .capacity [0,3,5,7,9],
  .capacity [0,3,5,7,10],
  .capacity [0,3,5,7,11],
  .capacity [0,3,5,7,12],
  .capacity [0,3,5,7,13],
  .capacity [0,3,5,7,14],
  .capacity [0,3,5,9,10],
  .capacity [0,3,5,9,11],
  .capacity [0,3,5,9,12]
]
set_option maxHeartbeats 0 in
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List Source := [
  .capacity [0,3,5,9,13],
  .capacity [0,3,5,9,14],
  .capacity [0,3,5,9,16],
  .capacity [0,3,5,9,20],
  .capacity [0,3,5,10,11],
  .capacity [0,3,5,10,12],
  .capacity [0,3,5,10,13],
  .capacity [0,3,5,10,14],
  .capacity [0,3,5,10,20],
  .capacity [0,3,5,11,12],
  .capacity [0,3,5,11,13],
  .capacity [0,3,5,11,14],
  .capacity [0,3,5,12,14],
  .capacity [0,3,5,13,14],
  .capacity [0,3,5,14,16],
  .capacity [0,3,7,9,10]
]
set_option maxHeartbeats 0 in
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List Source := [
  .capacity [0,3,8,14,20],
  .capacity [0,3,9,10,11],
  .capacity [0,3,9,10,12],
  .capacity [0,3,9,10,13],
  .capacity [0,3,9,10,14],
  .capacity [0,3,11,14,20],
  .capacity [0,3,13,14,20],
  .capacity [0,9,10,14,20],
  .capacity [1,2,3,5,7],
  .capacity [1,2,3,5,8],
  .capacity [1,2,3,5,9],
  .capacity [1,2,3,5,10],
  .capacity [1,2,3,5,11],
  .capacity [1,2,3,5,12],
  .capacity [1,2,3,5,13],
  .capacity [1,2,3,5,14]
]
set_option maxHeartbeats 0 in
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List Source := [
  .capacity [1,2,3,5,19],
  .capacity [1,2,3,5,20],
  .capacity [1,2,3,8,9],
  .capacity [1,2,3,8,10],
  .capacity [1,2,3,9,10],
  .capacity [1,2,3,9,13],
  .capacity [1,2,3,9,14],
  .capacity [1,2,3,10,20],
  .capacity [1,2,5,7,8],
  .capacity [1,2,5,7,9],
  .capacity [1,2,5,7,10],
  .capacity [1,2,5,7,13],
  .capacity [1,2,5,7,14],
  .capacity [1,2,5,8,9],
  .capacity [1,2,5,8,10],
  .capacity [1,2,5,8,11]
]
set_option maxHeartbeats 0 in
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List Source := [
  .capacity [1,2,5,8,13],
  .capacity [1,2,5,8,14],
  .capacity [1,2,5,8,20],
  .capacity [1,2,5,9,10],
  .capacity [1,2,5,9,20],
  .capacity [1,2,5,10,13],
  .capacity [1,2,5,10,14],
  .capacity [1,2,5,10,20],
  .capacity [1,2,5,14,20],
  .capacity [1,2,7,9,10],
  .capacity [1,2,8,9,10],
  .capacity [1,3,5,7,8],
  .capacity [1,3,5,7,9],
  .capacity [1,3,5,7,10],
  .capacity [1,3,5,7,13],
  .capacity [1,3,5,8,9]
]
set_option maxHeartbeats 0 in
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def source10 : List Source := [
  .capacity [1,3,5,8,10],
  .capacity [1,3,5,8,13],
  .capacity [1,3,5,8,14],
  .capacity [1,3,5,8,20],
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,9,14],
  .capacity [1,3,5,9,20],
  .capacity [1,3,5,14,20],
  .capacity [1,3,7,9,10],
  .capacity [1,3,7,10,20],
  .capacity [1,3,8,9,10],
  .capacity [1,3,8,10,20],
  .capacity [1,3,9,10,12],
  .capacity [1,3,9,10,20],
  .capacity [2,3,5,7,8],
  .capacity [2,3,5,7,9]
]
set_option maxHeartbeats 0 in
theorem oksource10 : source10.all checkSource = true := by decide +kernel
noncomputable def source11 : List Source := [
  .capacity [2,3,5,7,10],
  .capacity [2,3,5,7,11],
  .capacity [2,3,5,7,12],
  .capacity [2,3,5,7,13],
  .capacity [2,3,5,7,14],
  .capacity [2,3,5,7,20],
  .capacity [2,3,5,8,9],
  .capacity [2,3,5,8,10],
  .capacity [2,3,5,8,11],
  .capacity [2,3,5,8,12],
  .capacity [2,3,5,8,13],
  .capacity [2,3,5,8,14],
  .capacity [2,3,5,8,15],
  .capacity [2,3,5,8,20],
  .capacity [2,3,5,9,10],
  .capacity [2,3,5,9,13]
]
set_option maxHeartbeats 0 in
theorem oksource11 : source11.all checkSource = true := by decide +kernel
noncomputable def source12 : List Source := [
  .capacity [2,3,5,9,14],
  .capacity [2,3,5,9,20],
  .capacity [2,3,5,10,12],
  .capacity [2,3,5,10,13],
  .capacity [2,3,5,10,14],
  .capacity [2,3,5,10,20],
  .capacity [2,3,5,12,14],
  .capacity [2,3,5,12,20],
  .capacity [2,3,5,14,20],
  .capacity [2,3,7,9,10],
  .capacity [2,3,8,9,10],
  .capacity [2,3,9,10,12],
  .capacity [2,3,9,10,14],
  .capacity [2,3,9,10,20],
  .capacity [2,5,7,8,9],
  .capacity [2,5,7,8,10]
]
set_option maxHeartbeats 0 in
theorem oksource12 : source12.all checkSource = true := by decide +kernel
noncomputable def source13 : List Source := [
  .capacity [2,5,7,8,14],
  .capacity [2,5,7,9,10],
  .capacity [2,5,7,9,14],
  .capacity [2,5,8,9,10],
  .capacity [2,5,8,9,14],
  .capacity [2,5,8,9,20],
  .capacity [2,5,8,10,20],
  .capacity [2,5,8,14,20],
  .capacity [2,5,9,10,20],
  .capacity [2,7,8,9,10],
  .capacity [2,8,9,10,14],
  .capacity [3,5,7,9,10],
  .capacity [3,5,7,9,14],
  .capacity [3,5,7,10,14],
  .capacity [3,5,7,12,14],
  .capacity [3,5,7,14,19]
]
set_option maxHeartbeats 0 in
theorem oksource13 : source13.all checkSource = true := by decide +kernel
noncomputable def source14 : List Source := [
  .capacity [3,5,7,14,20],
  .capacity [3,5,9,10,14],
  .capacity [3,5,9,10,17],
  .capacity [3,5,9,10,20],
  .capacity [3,7,9,10,12],
  .capacity [3,7,9,10,20],
  .capacity [3,9,10,12,20]
]
set_option maxHeartbeats 0 in
theorem oksource14 : source14.all checkSource = true := by decide +kernel
noncomputable def sources : List Source := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9,source10,source11,source12,source13,source14].flatten
theorem allSources : ∀ s ∈ sources, Source.good (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource3 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource4 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource5 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource6 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource7 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource8 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource9 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource10 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource11 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource12 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource13 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource14 s hm)
noncomputable def units : List Lit := scl [-1,-7,-12,19,28]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem base_eq : baseTable = sources.map (Source.clause 222) ++ units.map (fun l => [l]) := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 9))
    (h0 : a 0 = 0) (hg : (range 9).gcd a = 1) (hl : 16 ≤ a 8)
    (hseven : 9 = 7 → ¬ SevenShape a)
    (hu : ∀ l ∈ units, TrueLit (assignment rows 222 (fun j => gap a j) (flagAssign a 9 222)) l) :
    20 ≤ (restrictedSumset ((range 9).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gap a j) (fun j => gap_pos ha (by have := j.isLt; omega))
    (flagAssign a 9 222) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact Source.sat (by decide) a ha h0 hg hl hs hseven rows 222 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K9RefinedL00011

namespace FLTrial.Step
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9RefinedL00011_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00011_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00011_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00011_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9RefinedL00011_28 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignment FLTrial.K9RefinedL00011.rows 222 (fun j => gap a j) (flagAssign a 9 222) 28 = true ↔ a 1 + a 4 = a 2 + a 3 := by
  have hv := atom_iff (k := 9) (by decide) FLTrial.K9RefinedL00011.rows 222 a h0
    (flagAssign a 9 222) [(1,1),(2,-1),(3,-1),(4,1)] (by decide) ⟨28,1⟩ (by decide +kernel)
  norm_num [evalRaw] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9RefinedL00011 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((¬ (a 1 + a 2 = a 3) ∧ ¬ (a 1 + a 3 = a 4) ∧ ¬ (a 1 + a 4 = a 5) ∧ a 1 + a 6 = a 7 ∧ a 1 + a 4 = a 2 + a 3)) →
    20 ≤ (restrictedSumset ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3, c4⟩ := hb
  apply FLTrial.K9RefinedL00011.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,false), (7,false), (12,false), (19,true), (28,true)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact Bool.eq_false_iff.2 (fun h => c0 ((br_K9RefinedL00011_1 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9RefinedL00011_7 a h0).1 h))
  · exact Bool.eq_false_iff.2 (fun h => c2 ((br_K9RefinedL00011_12 a h0).1 h))
  · exact (br_K9RefinedL00011_19 a h0).2 c3
  · exact (br_K9RefinedL00011_28 a h0).2 c4

end FLTrial.Step

theorem sub_H2 : OMA.R_arxiv_2402_01471_R3_H4_R1_H4_R1_H4_R1.H2 := FLTrial.Step.S9_K9RefinedL00011

end

section
set_option maxHeartbeats 0 in
section
set_option maxRecDepth 50000 in
section

namespace FreimanLevFastRup

abbrev LitHH3 := Nat × Bool
abbrev ClauseHH3 := List LitHH3
abbrev StepHH3 := ClauseHH3 × List Nat

def sclHH3 (xs : List Int) : ClauseHH3 :=
  xs.map fun z => (z.natAbs, decide (0 < z))

def LitHH3.flipHH3 (l : LitHH3) : LitHH3 := (l.1, !l.2)

def LitHH3.keyHH3 (l : LitHH3) : Nat := 2*l.1 + (if l.2 then 1 else 0)

theorem key_injHH3 : Function.Injective LitHH3.keyHH3 := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp [LitHH3.keyHH3] at h ⊢ <;> omega

def TrueLitHH3 (v : Nat → Bool) (l : LitHH3) : Prop := v l.1 = l.2

def SatClauseHH3 (v : Nat → Bool) (c : ClauseHH3) : Prop := ∃ l ∈ c, TrueLitHH3 v l

def DeadHH3 (v : Nat → Bool) (b : Nat) : Prop :=
  ∀ l, b.testBit l.keyHH3 = true → ¬ TrueLitHH3 v l

def blockHH3 (b : Nat) (l : LitHH3) : Nat := b ||| (1 <<< l.keyHH3)

theorem block_soundHH3 {v : Nat → Bool} {b : Nat} {l : LitHH3}
    (hb : DeadHH3 v b) (hl : ¬ TrueLitHH3 v l) : DeadHH3 v (blockHH3 b l) := by
  intro m hm ht
  rw [blockHH3, Nat.testBit_lor, Bool.or_eq_true] at hm
  rcases hm with hm | hm
  · exact hb m hm ht
  · have he : m.keyHH3 = l.keyHH3 := by
      rw [Nat.testBit_shiftLeft] at hm
      have hge : decide (l.keyHH3 ≤ m.keyHH3) = true := by grind
      have hh : Nat.testBit 1 (m.keyHH3-l.keyHH3) = true := by grind
      have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh
      simp only [decide_eq_true_eq] at hge
      omega
    exact hl (key_injHH3 he ▸ ht)

def rupGoHH3 (blocked : Nat) : List ClauseHH3 → Bool
  | [] => false
  | c :: rest =>
    match c.filter (fun l => !blocked.testBit l.keyHH3) with
    | [] => true
    | [l] => rupGoHH3 (blockHH3 blocked l.flipHH3) rest
    | _ => false

theorem dead_flipHH3 {v : Nat → Bool} {l : LitHH3} (h : TrueLitHH3 v l) : ¬ TrueLitHH3 v l.flipHH3 := by
  rcases l with ⟨i,b⟩
  cases b <;> simp_all [TrueLitHH3, LitHH3.flipHH3]

theorem rupGo_soundHH3 (v : Nat → Bool) (db : List ClauseHH3) (blocked : Nat)
    (hb : DeadHH3 v blocked) (hd : ∀ c ∈ db, SatClauseHH3 v c) (h : rupGoHH3 blocked db = true) :
    False := by
  induction db generalizing blocked with
  | nil => simp [rupGoHH3] at h
  | cons c db ih =>
    obtain ⟨l,hl,ht⟩ := hd c (by simp)
    have hmem : l ∈ c.filter (fun x => !blocked.testBit x.keyHH3) :=
      List.mem_filter.mpr ⟨hl, by
        have hn : blocked.testBit l.keyHH3 ≠ true := fun k => hb l k ht
        simp [Bool.eq_false_iff.mpr hn]⟩
    cases he : c.filter (fun x => !blocked.testBit x.keyHH3) with
    | nil => rw [he] at hmem; simp at hmem
    | cons x xs =>
      cases xs with
      | nil =>
        have hlx : l = x := by rw [he] at hmem; simpa using hmem
        have ht' : TrueLitHH3 v x := hlx ▸ ht
        exact ih (blockHH3 blocked x.flipHH3) (block_soundHH3 hb (dead_flipHH3 ht'))
          (fun y hy => hd y (List.mem_cons_of_mem _ hy)) (by simpa only [rupGoHH3, he] using h)
      | cons y ys => simp only [rupGoHH3, he, Bool.false_eq_true] at h

def blockedOfHH3 (c : ClauseHH3) : Nat := c.foldl blockHH3 0

theorem foldl_block_soundHH3 (v : Nat → Bool) (c : ClauseHH3) (b : Nat) (hb : DeadHH3 v b)
    (hc : ∀ l ∈ c, ¬ TrueLitHH3 v l) : DeadHH3 v (c.foldl blockHH3 b) := by
  induction c generalizing b with
  | nil => exact hb
  | cons l c ih =>
    exact ih _ (block_soundHH3 hb (hc l (by simp))) (fun x hx => hc x (by simp [hx]))

def fallbackHH3 : ClauseHH3 := [(0,true),(0,false)]

theorem fallback_satHH3 (v : Nat → Bool) : SatClauseHH3 v fallbackHH3 := by
  cases h : v 0 with
  | false => exact ⟨(0,false),by decide,h⟩
  | true => exact ⟨(0,true),by decide,h⟩

inductive TrieHH3 where
  | empty
  | node (c : ClauseHH3) (left right : TrieHH3)

def TrieHH3.getHH3 : TrieHH3 → Nat → ClauseHH3
  | .empty, _ => fallbackHH3
  | .node c left right, i =>
    if i = 0 then c
    else if i % 2 = 1 then left.getHH3 (i/2) else right.getHH3 ((i-1)/2)

def TrieHH3.putHH3 : Nat → TrieHH3 → Nat → ClauseHH3 → TrieHH3
  | 0, db, _, _ => db
  | fuel+1, db, i, c =>
    let (old,l,r) := match db with
      | .empty => (fallbackHH3,.empty,.empty)
      | .node old l r => (old,l,r)
    if i = 0 then .node c l r
    else if i % 2 = 1 then .node old (l.putHH3 fuel (i/2) c) r
    else .node old l (r.putHH3 fuel ((i-1)/2) c)

def TrieHH3.SoundHH3 (v : Nat → Bool) : TrieHH3 → Prop
  | .empty => True
  | .node c l r => SatClauseHH3 v c ∧ l.SoundHH3 v ∧ r.SoundHH3 v

theorem TrieHH3.get_soundHH3 (v : Nat → Bool) (db : TrieHH3) (h : db.SoundHH3 v) (i : Nat) :
    SatClauseHH3 v (db.getHH3 i) := by
  induction db generalizing i with
  | empty => exact fallback_satHH3 v
  | node c l r ihl ihr =>
    obtain ⟨hc,hl,hr⟩ := h
    simp only [TrieHH3.getHH3]
    split_ifs
    · exact hc
    · exact ihl hl _
    · exact ihr hr _

theorem TrieHH3.put_soundHH3 (v : Nat → Bool) (fuel : Nat) (db : TrieHH3)
    (h : db.SoundHH3 v) (i : Nat) (c : ClauseHH3) (hc : SatClauseHH3 v c) :
    (db.putHH3 fuel i c).SoundHH3 v := by
  induction fuel generalizing db i with
  | zero => exact h
  | succ fuel ih =>
    cases db <;> simp only [TrieHH3.putHH3] <;> split_ifs
    · exact ⟨hc,trivial,trivial⟩
    · exact ⟨fallback_satHH3 v,ih TrieHH3.empty trivial _,trivial⟩
    · exact ⟨fallback_satHH3 v,trivial,ih TrieHH3.empty trivial _⟩
    · exact ⟨hc,h.2.1,h.2.2⟩
    · exact ⟨h.1,ih _ h.2.1 _,h.2.2⟩
    · exact ⟨h.1,h.2.1,ih _ h.2.2 _⟩

def initialHH3 (db : TrieHH3) (i : Nat) : List ClauseHH3 → TrieHH3
  | [] => db
  | c::cs => initialHH3 (db.putHH3 20 i c) (i+1) cs

theorem initial_soundHH3 (v : Nat → Bool) (db : TrieHH3) (i : Nat) (cs : List ClauseHH3)
    (hd : db.SoundHH3 v) (hc : ∀ c ∈ cs, SatClauseHH3 v c) :
    (initialHH3 db i cs).SoundHH3 v := by
  induction cs generalizing db i with
  | nil => exact hd
  | cons c cs ih =>
    exact ih _ _ (TrieHH3.put_soundHH3 v _ db hd i c (hc c (by simp)))
      (fun d hd => hc d (by simp [hd]))

def replayHH3 (db : TrieHH3) (i : Nat) : List StepHH3 → Bool
  | [] => false
  | (c,hints) :: rest =>
    if rupGoHH3 (blockedOfHH3 c) (hints.map db.getHH3) then
      if c.isEmpty then true else replayHH3 (db.putHH3 20 i c) (i+1) rest
    else false

theorem replay_soundHH3 (v : Nat → Bool) (db : TrieHH3) (i : Nat) (steps : List StepHH3)
    (hd : db.SoundHH3 v) (h : replayHH3 db i steps = true) : False := by
  classical
  induction steps generalizing db i with
  | nil => simp [replayHH3] at h
  | cons next rest ih =>
    obtain ⟨c,hints⟩ := next
    simp only [replayHH3] at h
    split at h
    next hr =>
      have hc : SatClauseHH3 v c := by
        by_contra hn
        apply rupGo_soundHH3 v (hints.map db.getHH3) (blockedOfHH3 c)
        · apply foldl_block_soundHH3
          · intro l hl; simp at hl
          · intro l hl ht; exact hn ⟨l,hl,ht⟩
        · intro e he
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
          exact db.get_soundHH3 v hd j
        · exact hr
      cases c with
      | nil => simp [SatClauseHH3] at hc
      | cons x xs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, if_false] at h
        exact ih _ _ (db.put_soundHH3 v _ hd _ _ hc) h
    next => contradiction

end FreimanLevFastRup

namespace FreimanLevLinear

open scoped BigOperators

abbrev RowHH3 (n : ℕ) := Fin n → ℤ

def dotHH3 {n : ℕ} (r x : RowHH3 n) : ℤ := ∑ i, r i * x i

def linCombHH3 {n : ℕ} (rows : ℕ → RowHH3 n) : List (ℕ × ℤ) → RowHH3 n
  | [] => fun _ => 0
  | (i,c) :: rest => fun j => c * rows i j + linCombHH3 rows rest j

theorem linComb_zeroHH3 {n : ℕ} (rows : ℕ → RowHH3 n) (terms : List (ℕ × ℤ)) (x : RowHH3 n)
    (ht : ∀ t ∈ terms, dotHH3 (rows t.1) x = 0) : dotHH3 (linCombHH3 rows terms) x = 0 := by
  induction terms with
  | nil => simp [dotHH3, linCombHH3]
  | cons t terms ih =>
    obtain ⟨i,c⟩ := t
    have hhead : dotHH3 (rows i) x = 0 := ht (i,c) (by simp)
    have htail : dotHH3 (linCombHH3 rows terms) x = 0 := ih (fun t h => ht t (by simp [h]))
    simp only [dotHH3,linCombHH3,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at *
    simp [hhead,htail]

structure ConflictHH3 where
  target : ℕ
  scale : ℤ
  terms : List (ℕ × ℤ)

def validHH3 {n : ℕ} (rows : ℕ → RowHH3 n) (core : List (ℕ × Bool)) (w : ConflictHH3) : Prop :=
  (∀ t ∈ w.terms, (t.1,true) ∈ core) ∧
  if w.target = 0 then
    (∀ j : Fin n, 0 ≤ linCombHH3 rows w.terms j) ∧ ∃ j : Fin n, 0 < linCombHH3 rows w.terms j
  else
    (w.target,false) ∈ core ∧ w.scale ≠ 0 ∧
      ∀ j : Fin n, linCombHH3 rows w.terms j = w.scale * rows w.target j

instance {n : ℕ} (rows : ℕ → RowHH3 n) (core : List (ℕ × Bool)) (w : ConflictHH3) :
    Decidable (validHH3 rows core w) := by unfold validHH3; infer_instance

theorem valid_conflictHH3 {n : ℕ} (rows : ℕ → RowHH3 n) (core : List (ℕ × Bool)) (w : ConflictHH3)
    (x : RowHH3 n) (hx : ∀ j, 0 < x j) (h : validHH3 rows core w)
    (hc : ∀ l ∈ core, decide (dotHH3 (rows l.1) x = 0) = l.2) : False := by
  obtain ⟨hterms,hcert⟩ := h
  have hz := linComb_zeroHH3 rows w.terms x (fun t ht => by
    simpa using hc (t.1,true) (hterms t ht))
  split at hcert
  · obtain ⟨hn,j,hj⟩ := hcert
    have hp : 0 < dotHH3 (linCombHH3 rows w.terms) x := by
      unfold dotHH3
      apply Finset.sum_pos'
      · intro i _
        exact mul_nonneg (hn i) (hx i).le
      · exact ⟨j, Finset.mem_univ _, mul_pos hj (hx j)⟩
    omega
  · obtain ⟨hmem,hs,he⟩ := hcert
    have hrow : linCombHH3 rows w.terms = fun j => w.scale * rows w.target j := funext he
    rw [hrow] at hz
    simp only [dotHH3,mul_assoc,← Finset.mul_sum] at hz
    have hzero := (mul_eq_zero.mp hz).resolve_left hs
    have hn : dotHH3 (rows w.target) x ≠ 0 := by simpa using hc (w.target,false) hmem
    exact hn hzero

end FreimanLevLinear

namespace FreimanLevCertified

open FreimanLevFastRup FreimanLevLinear

def certifyRowHH3 {n : ℕ} (rows : ℕ → RowHH3 n) (limit : ℕ)
    (row : ClauseHH3 × ConflictHH3) : Prop :=
  validHH3 rows row.1 row.2 ∧ ∀ l ∈ row.1, l.1 ≤ limit

instance {n : ℕ} (rows : ℕ → RowHH3 n) (limit : ℕ) (row : ClauseHH3 × ConflictHH3) :
    Decidable (certifyRowHH3 rows limit row) := by unfold certifyRowHH3; infer_instance

def assignmentHH3 {n : ℕ} (rows : ℕ → RowHH3 n) (limit : ℕ) (x : RowHH3 n)
    (external : ℕ → Bool) (i : ℕ) : Bool :=
  if i ≤ limit then decide (dotHH3 (rows i) x = 0) else external i

theorem certifiedClauseHH3 {n : ℕ} (rows : ℕ → RowHH3 n) (limit : ℕ) (x : RowHH3 n)
    (hx : ∀ j, 0 < x j) (external : ℕ → Bool) (row : ClauseHH3 × ConflictHH3)
    (hrow : certifyRowHH3 rows limit row) :
    SatClauseHH3 (assignmentHH3 rows limit x external) (row.1.map LitHH3.flipHH3) := by
  classical
  by_contra hn
  refine valid_conflictHH3 rows row.1 row.2 x hx hrow.1 ?_
  intro l hl
  have nh : ¬ TrueLitHH3 (assignmentHH3 rows limit x external) (LitHH3.flipHH3 l) := fun h =>
    hn ⟨LitHH3.flipHH3 l,List.mem_map.mpr ⟨l,hl,rfl⟩,h⟩
  have he : assignmentHH3 rows limit x external l.1 = l.2 := by
    rcases l with ⟨i,b⟩
    cases b <;> simpa [TrueLitHH3,LitHH3.flipHH3] using nh
  simpa [assignmentHH3, hrow.2 l hl] using he

def clausesHH3 (base : List ClauseHH3) (data : List (ClauseHH3 × ConflictHH3)) : List ClauseHH3 :=
  base ++ data.map fun row => row.1.map LitHH3.flipHH3

theorem no_modelHH3 {n : ℕ} (rows : ℕ → RowHH3 n) (limit : ℕ) (x : RowHH3 n)
    (hx : ∀ j, 0 < x j) (external : ℕ → Bool) (base : List ClauseHH3)
    (data : List (ClauseHH3 × ConflictHH3)) (trace : List StepHH3)
    (hbase : ∀ c ∈ base, SatClauseHH3 (assignmentHH3 rows limit x external) c)
    (hdata : ∀ row ∈ data, certifyRowHH3 rows limit row)
    (hcheck : replayHH3 (initialHH3 .empty 1 (clausesHH3 base data)) ((clausesHH3 base data).length+1) trace = true) :
    False := by
  refine replay_soundHH3 (assignmentHH3 rows limit x external) _ _
    trace (initial_soundHH3 _ .empty 1 _ trivial ?_) hcheck
  intro c hc
  rcases List.mem_append.mp hc with hh | hh
  · exact hbase c hh
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hh
    exact certifiedClauseHH3 rows limit x hx external row (hdata row hr)

def checkRowHH3 {n : ℕ} (rows : ℕ → RowHH3 n) (limit : ℕ) (row : ClauseHH3 × ConflictHH3) : Bool :=
  let (core,w) := row
  let comb := linCombHH3 rows w.terms
  w.terms.all (fun t => core.contains (t.1,true)) &&
    core.all (fun l => decide (l.1 ≤ limit)) &&
    (if w.target = 0 then
      (List.finRange n).all (fun j => decide (0 ≤ comb j)) &&
        (List.finRange n).any (fun j => decide (0 < comb j))
    else
      core.contains (w.target,false) && decide (w.scale ≠ 0) &&
        (List.finRange n).all fun j => decide (comb j = w.scale * rows w.target j))

theorem checkRow_soundHH3 {n : ℕ} (rows : ℕ → RowHH3 n) (limit : ℕ) (row : ClauseHH3 × ConflictHH3)
    (h : checkRowHH3 rows limit row = true) : certifyRowHH3 rows limit row := by
  obtain ⟨core,w⟩ := row
  unfold checkRowHH3 at h
  dsimp only at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    ] at h
  refine ⟨⟨h.1.1,?_⟩,h.1.2⟩
  have hb := h.2
  by_cases ht : w.target = 0
  · rw [if_pos ht] at hb ⊢
    simpa [List.all_eq_true, List.any_eq_true] using hb
  · rw [if_neg ht] at hb ⊢
    simpa [List.all_eq_true, and_assoc] using hb

end FreimanLevCertified







namespace OMA.FLBridge

open Finset


def restrictedSumsetHH3 (A : Finset ℕ) : Finset ℕ :=
  ((A.product A).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 + p.2)


def idxPairsHH3 (k : ℕ) : Finset (ℕ × ℕ) :=
  ((range k) ×ˢ (range k)).filter (fun p => p.1 < p.2)


def pairSumsHH3 (a : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (idxPairsHH3 k).image (fun p => a p.1 + a p.2)

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha

lemma inj_ltHH3 {i j : ℕ} (hi : i < k) (hj : j < k) (h : a i = a j) : i = j :=
  ha.injOn (Set.mem_Iio.mpr hi) (Set.mem_Iio.mpr hj) h


theorem pairs_coverHH3 : restrictedSumsetHH3 ((range k).image a) = pairSumsHH3 a k := by
  ext s
  simp only [restrictedSumsetHH3, pairSumsHH3, idxPairsHH3, Finset.product_eq_sprod, mem_image, mem_filter,
    Finset.mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, hne⟩, rfl⟩
    rcases lt_trichotomy i j with h | h | h
    · exact ⟨i, j, ⟨⟨hi, hj⟩, h⟩, rfl⟩
    · exact absurd (by rw [h]) hne
    · exact ⟨j, i, ⟨⟨hj, hi⟩, h⟩, add_comm _ _⟩
  · rintro ⟨i, j, ⟨⟨hi, hj⟩, hij⟩, rfl⟩
    refine ⟨a i, a j, ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, ?_⟩, rfl⟩
    intro h
    exact absurd (inj_ltHH3 ha hi hj h) (ne_of_lt hij)


theorem nestingHH3 {i j x y : ℕ} (hij : i < j) (hxy : x < y) (hj : j < k) (hy : y < k)
    (hne : (i, j) ≠ (x, y)) (hsum : a i + a j = a x + a y) :
    (i < x ∧ y < j) ∨ (x < i ∧ j < y) := by
  have hi : i < k := lt_trans hij hj
  have hx : x < k := lt_trans hxy hy
  have mono : ∀ {p q : ℕ}, p < k → q < k → p < q → a p < a q := fun hp hq hpq =>
    ha (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hpq
  rcases lt_trichotomy i x with h | h | h
  · left; refine ⟨h, ?_⟩
    have : a y < a j := by have := mono hi hx h; omega
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · have := mono hj hy hc; omega
    · subst hc; omega
  · subst h
    have : a j = a y := by omega
    exact absurd (by rw [inj_ltHH3 ha hj hy this]) hne
  · right; refine ⟨h, ?_⟩
    have : a j < a y := by have := mono hx hi h; omega
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · have := mono hy hj hc; omega
    · subst hc; omega

end


def endpointPairsHH3 (k : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (k - 1)).map (fun j => (0, j)) ++
    (List.range' 1 (k - 2)).map (fun i => (i, k - 1))


def endpointSumsHH3 (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (endpointPairsHH3 k).map (fun p => a p.1 + a p.2)

lemma endpointPairs_lengthHH3 (k : ℕ) (hk : 2 ≤ k) : (endpointPairsHH3 k).length = 2 * k - 3 := by
  simp [endpointPairsHH3]; omega

lemma endpointSums_lengthHH3 (a : ℕ → ℕ) (k : ℕ) (hk : 2 ≤ k) :
    (endpointSumsHH3 a k).length = 2 * k - 3 := by
  simp [endpointSumsHH3, endpointPairs_lengthHH3 k hk]

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha


theorem endpointSums_sortedHH3 : (endpointSumsHH3 a k).Pairwise (· < ·) := by
  have mono : ∀ {p q : ℕ}, p < k → q < k → p < q → a p < a q := fun hp hq hpq =>
    ha (Set.mem_Iio.mpr hp) (Set.mem_Iio.mpr hq) hpq
  simp only [endpointSumsHH3, endpointPairsHH3, List.map_append, List.map_map]
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 1) 1 (by norm_num))
    intro j j' hj hj' hlt
    simp only [List.mem_range'] at hj hj'
    simp only [Function.comp]
    have := mono (by omega) (by omega) hlt
    omega
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 2) 1 (by norm_num))
    intro i i' hi hi' hlt
    simp only [List.mem_range'] at hi hi'
    simp only [Function.comp]
    have := mono (by omega) (by omega) hlt
    omega
  · intro s hs t ht
    simp only [List.mem_map, List.mem_range', Function.comp] at hs ht
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hs
    obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := ht
    
    have h1 : a j ≤ a (k - 1) := by
      rcases Nat.lt_or_ge j (k - 1) with h | h
      · exact le_of_lt (mono (by omega) (by omega) h)
      · have : j = k - 1 := by omega
        rw [this]
    have h2 : a 0 < a i := mono (by omega) (by omega) (by omega)
    omega


theorem endpointSums_nodupHH3 : (endpointSumsHH3 a k).Nodup :=
  (endpointSums_sortedHH3 ha).imp ne_of_lt

end






def interiorPairsOrderedHH3 (k : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 (k - 3)).flatMap (fun i => (List.range' (i + 1) (k - 2 - i)).map (fun j => (i, j)))


def orderedSlotsHH3 (k : ℕ) : List (ℕ × ℕ) := endpointPairsHH3 k ++ interiorPairsOrderedHH3 k

lemma mem_endpointPairsHH3 {k : ℕ} {p : ℕ × ℕ} :
    p ∈ endpointPairsHH3 k ↔ (p.1 = 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ k - 1) ∨
      (1 ≤ p.1 ∧ p.1 ≤ k - 2 ∧ p.2 = k - 1 ∧ 2 ≤ k) := by
  obtain ⟨x, y⟩ := p
  simp only [endpointPairsHH3, List.mem_append, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro (⟨j, hj, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) <;> omega
  · rintro (⟨rfl, h1, h2⟩ | ⟨h1, h2, rfl, h3⟩)
    · left; exact ⟨y, by omega, rfl, rfl⟩
    · right; exact ⟨x, by omega, rfl, rfl⟩

lemma mem_interiorPairsOrderedHH3 {k : ℕ} {p : ℕ × ℕ} :
    p ∈ interiorPairsOrderedHH3 k ↔ 1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ k - 2 ∧ 3 ≤ k := by
  obtain ⟨x, y⟩ := p
  simp only [interiorPairsOrderedHH3, List.mem_flatMap, List.mem_map, List.mem_range'_1,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩; omega
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨x, by omega, y, by omega, rfl, rfl⟩


theorem mem_orderedSlotsHH3 {k : ℕ} (hk : 2 ≤ k) {p : ℕ × ℕ} :
    p ∈ orderedSlotsHH3 k ↔ p ∈ idxPairsHH3 k := by
  obtain ⟨x, y⟩ := p
  simp only [orderedSlotsHH3, List.mem_append, mem_endpointPairsHH3, mem_interiorPairsOrderedHH3, idxPairsHH3,
    mem_filter, Finset.mem_product, mem_range]
  omega

lemma interiorPairsOrdered_nodupHH3 (k : ℕ) : (interiorPairsOrderedHH3 k).Nodup := by
  rw [interiorPairsOrderedHH3, List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range' (step := 1)).map (fun a b h => by simpa using h), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range' (s := 1) (n := k - 3) 1 (by norm_num))
  intro i i' _ _ hlt
  simp only [Function.onFun]
  rw [List.disjoint_left]
  intro p hp hp'
  simp only [List.mem_map] at hp hp'
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, h⟩ := hp'
  simp only [Prod.mk.injEq] at h
  omega


def freshHH3 (prior : List ℕ) : List ℕ → List Bool
  | [] => []
  | x :: rest => (!prior.contains x) :: freshHH3 (x :: prior) rest

theorem novel_cardHH3 (prior rest : List ℕ) :
    (prior ++ rest).toFinset.card = prior.toFinset.card + (freshHH3 prior rest).count true := by
  classical
  induction rest generalizing prior with
  | nil => simp [freshHH3]
  | cons x rest ih =>
    have he : (prior ++ (x :: rest)).toFinset = ((x :: prior) ++ rest).toFinset := by
      ext y
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
      tauto
    rw [he, ih]
    by_cases h : x ∈ prior
    · have hi : insert x prior.toFinset = prior.toFinset :=
        Finset.insert_eq_of_mem (List.mem_toFinset.mpr h)
      simp [freshHH3, h, hi]
    · have hi : x ∉ prior.toFinset := by simpa using h
      simp [freshHH3, h, Finset.card_insert_of_notMem hi]
      omega

lemma fresh_lengthHH3 (prior rest : List ℕ) : (freshHH3 prior rest).length = rest.length := by
  induction rest generalizing prior with
  | nil => rfl
  | cons x rest ih => simp [freshHH3, ih]


theorem fresh_false_memHH3 (prior rest : List ℕ) (t : ℕ) (ht : t < rest.length)
    (hf : (freshHH3 prior rest)[t]'(by rw [fresh_lengthHH3]; exact ht) = false) :
    rest[t] ∈ prior ++ rest.take t := by
  induction rest generalizing prior t with
  | nil => simp at ht
  | cons x rest ih =>
    cases t with
    | zero =>
      simp only [freshHH3, List.getElem_cons_zero, Bool.not_eq_false', List.contains_iff_mem] at hf
      simpa using hf
    | succ t =>
      have ht' : t < rest.length := by simpa using ht
      have := ih (x :: prior) t ht' (by simpa [freshHH3] using hf)
      simp only [List.getElem_cons_succ, List.take_succ_cons, List.mem_append,
        List.mem_cons] at this ⊢
      tauto


def interiorSumsHH3 (a : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (interiorPairsOrderedHH3 k).map (fun p => a p.1 + a p.2)

def freshFlagsHH3 (a : ℕ → ℕ) (k : ℕ) : List Bool := freshHH3 (endpointSumsHH3 a k) (interiorSumsHH3 a k)

lemma freshFlags_lengthHH3 (a : ℕ → ℕ) (k : ℕ) :
    (freshFlagsHH3 a k).length = (interiorPairsOrderedHH3 k).length := by
  simp [freshFlagsHH3, fresh_lengthHH3, interiorSumsHH3]

section
variable {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k))
include ha


theorem fresh_budgetHH3 (hk : 5 ≤ k)
    (hsmall : (restrictedSumsetHH3 ((range k).image a)).card < 3 * k - 7) :
    (freshFlagsHH3 a k).count true ≤ k - 5 := by
  have hsub : (endpointSumsHH3 a k ++ interiorSumsHH3 a k).toFinset ⊆
      restrictedSumsetHH3 ((range k).image a) := by
    rw [pairs_coverHH3 ha]
    intro s hs
    rw [List.mem_toFinset, List.mem_append] at hs
    have keyHH3 : ∀ p ∈ orderedSlotsHH3 k, a p.1 + a p.2 ∈ pairSumsHH3 a k := fun p hp =>
      mem_image_of_mem _ ((mem_orderedSlotsHH3 (by omega)).mp hp)
    rcases hs with hs | hs
    · simp only [endpointSumsHH3, List.mem_map] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      exact keyHH3 p (List.mem_append_left _ hp)
    · simp only [interiorSumsHH3, List.mem_map] at hs
      obtain ⟨p, hp, rfl⟩ := hs
      exact keyHH3 p (List.mem_append_right _ hp)
  have hc := card_le_card hsub
  rw [novel_cardHH3, List.toFinset_card_of_nodup (endpointSums_nodupHH3 ha),
    endpointSums_lengthHH3 a k (by omega)] at hc
  unfold freshFlagsHH3
  omega


theorem false_flag_witnessHH3 (t : ℕ) (ht : t < (interiorPairsOrderedHH3 k).length)
    (hf : (freshFlagsHH3 a k)[t]'(by rw [freshFlags_lengthHH3]; exact ht) = false) :
    ∃ q ∈ endpointPairsHH3 k ++ (interiorPairsOrderedHH3 k).take t,
      a q.1 + a q.2 = a (interiorPairsOrderedHH3 k)[t].1 + a (interiorPairsOrderedHH3 k)[t].2 ∧
      (((interiorPairsOrderedHH3 k)[t].1 < q.1 ∧ q.2 < (interiorPairsOrderedHH3 k)[t].2) ∨
       (q.1 < (interiorPairsOrderedHH3 k)[t].1 ∧ (interiorPairsOrderedHH3 k)[t].2 < q.2)) := by
  set P := interiorPairsOrderedHH3 k with hP
  set p := P[t] with hp
  have htl : t < (interiorSumsHH3 a k).length := by simpa [interiorSumsHH3] using ht
  have hmem := fresh_false_memHH3 (endpointSumsHH3 a k) (interiorSumsHH3 a k) t htl hf
  have hval : (interiorSumsHH3 a k)[t] = a p.1 + a p.2 := by simp [interiorSumsHH3, hp, hP]
  rw [hval] at hmem
  
  obtain ⟨q, hq, hqs⟩ : ∃ q ∈ endpointPairsHH3 k ++ P.take t, a q.1 + a q.2 = a p.1 + a p.2 := by
    rw [List.mem_append] at hmem
    rcases hmem with h | h
    · simp only [endpointSumsHH3, List.mem_map] at h
      obtain ⟨q, hq, hqs⟩ := h
      exact ⟨q, List.mem_append_left _ hq, hqs⟩
    · rw [interiorSumsHH3, ← List.map_take, List.mem_map] at h
      obtain ⟨q, hq, hqs⟩ := h
      exact ⟨q, List.mem_append_right _ hq, hqs⟩
  refine ⟨q, hq, hqs, ?_⟩
  have hpP : p ∈ P := List.getElem_mem ht
  have hpi := mem_interiorPairsOrderedHH3.mp hpP
  
  have hqslot : q ∈ orderedSlotsHH3 k := by
    rw [List.mem_append] at hq
    rcases hq with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_take h)
  have hqi := (mem_orderedSlotsHH3 (k := k) (by omega)).mp hqslot
  simp only [idxPairsHH3, mem_filter, Finset.mem_product, mem_range] at hqi
  have hne : q ≠ p := by
    rintro rfl
    rw [List.mem_append] at hq
    rcases hq with h | h
    · have := mem_endpointPairsHH3.mp h; omega
    · 
      obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem h
      have hit : i < t := by
        have := hi
        simp only [List.length_take] at this
        omega
      have hi' : i < P.length := by omega
      rw [List.getElem_take] at hiq
      have := (interiorPairsOrdered_nodupHH3 k).getElem_inj_iff.mp hiq
      omega
  rcases nestingHH3 ha hqi.2 hpi.2.1 hqi.1.2 (by omega) (by
      intro h; apply hne; exact Prod.ext (by simpa using congrArg Prod.fst h)
        (by simpa using congrArg Prod.snd h)) hqs with h | h
  · right; exact h
  · left; exact h

end




lemma count_true_eq_cardHH3 (l : List Bool) :
    l.count true = ((range l.length).filter (fun t => l.getD t false = true)).card := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [card_filter, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← card_filter, ← ih]
    cases x <;> simp [List.count_cons]


theorem exists_false_of_count_leHH3 (flags : List Bool) (b : ℕ) (hb : flags.count true ≤ b)
    (S : Finset ℕ) (hS : ∀ t ∈ S, t < flags.length) (hcard : S.card = b + 1) :
    ∃ t ∈ S, ∃ h : t < flags.length, flags[t] = false := by
  by_contra hcon
  push Not at hcon
  have hsub : S ⊆ (range flags.length).filter (fun t => flags.getD t false = true) := by
    intro t ht
    have hlt := hS t ht
    rw [mem_filter, mem_range]
    refine ⟨hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt]
    have := hcon t ht hlt
    cases h : flags[t] <;> simp_all
  have := card_le_card hsub
  rw [← count_true_eq_cardHH3] at this
  omega


def gapHH3 (a : ℕ → ℕ) (j : ℕ) : ℤ := (a (j + 1) : ℤ) - a j


theorem entry_eq_sum_gapsHH3 (a : ℕ → ℕ) (h0 : a 0 = 0) (i : ℕ) :
    (a i : ℤ) = ∑ j ∈ range i, gapHH3 a j := by
  induction i with
  | zero => simp [h0]
  | succ i ih => rw [sum_range_succ, ← ih, gapHH3]; ring



theorem linear_form_gapsHH3 (a : ℕ → ℕ) (h0 : a 0 = 0) (c : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ range k, c i * (a i : ℤ) = ∑ j ∈ range k, (∑ i ∈ Ico (j + 1) k, c i) * gapHH3 a j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_range_succ, Ico_self, sum_empty, zero_mul, add_zero,
      entry_eq_sum_gapsHH3 a h0 k, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    rw [sum_Ico_succ_top (by omega)]
    ring


lemma gap_posHH3 {a : ℕ → ℕ} {k : ℕ} (ha : StrictMonoOn a (Set.Iio k)) {j : ℕ} (hj : j + 1 < k) :
    0 < gapHH3 a j := by
  have := ha (Set.mem_Iio.mpr (by omega : j < k)) (Set.mem_Iio.mpr hj) (Nat.lt_succ_self j)
  unfold gapHH3; omega

end OMA.FLBridge

namespace FreimanLevBaseClause

open FreimanLevFastRup FreimanLevLinear FreimanLevCertified
open OMA.FLBridge
open scoped BigOperators
open Finset (range Ico)

abbrev RawHH3 := List (ℕ × ℤ)

def coeffHH3 : RawHH3 → ℕ → ℤ
  | [], _ => 0
  | (i,c)::rest, j => (if i = j then c else 0) + coeffHH3 rest j

def evalRawHH3 (a : ℕ → ℕ) : RawHH3 → ℤ
  | [] => 0
  | (i,c)::rest => c * a i + evalRawHH3 a rest

def gapRowHH3 (k : ℕ) (raw : RawHH3) : RowHH3 (k-1) :=
  fun j => ∑ i ∈ Ico (j.val+1) k, coeffHH3 raw i

theorem evalRaw_eqHH3 (a : ℕ → ℕ) (k : ℕ) (raw : RawHH3)
    (h : ∀ t ∈ raw, t.1 < k) :
    (∑ i ∈ range k, coeffHH3 raw i * (a i : ℤ)) = evalRawHH3 a raw := by
  induction raw with
  | nil => simp [coeffHH3,evalRawHH3]
  | cons t rest ih =>
    obtain ⟨p,c⟩ := t
    have hpk : p < k := h (p,c) (by simp)
    simp only [coeffHH3, evalRawHH3, add_mul, Finset.sum_add_distrib]
    rw [ih (fun t ht => h t (by simp [ht]))]
    congr 1
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hpk)]

theorem dot_gapRowHH3 (k : ℕ) (hk : 0 < k) (raw : RawHH3) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (h : ∀ t ∈ raw, t.1 < k) :
    dotHH3 (gapRowHH3 k raw) (fun i => gapHH3 a i) = evalRawHH3 a raw := by
  rw [← evalRaw_eqHH3 a k raw h, linear_form_gapsHH3 a h0 (coeffHH3 raw) k]
  unfold dotHH3 gapRowHH3
  rw [Fin.sum_univ_eq_sum_range (fun j => (∑ i ∈ Ico (j+1) k, coeffHH3 raw i) * gapHH3 a j)]
  have he := Finset.sum_range_succ (fun j => (∑ i ∈ Ico (j+1) k, coeffHH3 raw i) * gapHH3 a j) (k-1)
  rw [show k-1+1 = k by omega] at he
  simpa [show k-1+1 = k by omega] using he.symm

structure AtomMatchHH3 where
  index : ℕ
  scale : ℤ
deriving DecidableEq

def MatchOKHH3 {k : ℕ} (rows : ℕ → RowHH3 (k-1)) (limit : ℕ) (raw : RawHH3) (m : AtomMatchHH3) : Prop :=
  m.index ≤ limit ∧ m.scale ≠ 0 ∧ ∀ j, gapRowHH3 k raw j = m.scale * rows m.index j

instance {k : ℕ} (rows : ℕ → RowHH3 (k-1)) (limit : ℕ) (raw : RawHH3) (m : AtomMatchHH3) :
    Decidable (MatchOKHH3 rows limit raw m) := by unfold MatchOKHH3; infer_instance

theorem atom_iffHH3 {k : ℕ} (hk : 0 < k) (rows : ℕ → RowHH3 (k-1)) (limit : ℕ)
    (a : ℕ → ℕ) (h0 : a 0 = 0) (flags : ℕ → Bool) (raw : RawHH3)
    (hraw : ∀ t ∈ raw, t.1 < k) (m : AtomMatchHH3) (hm : MatchOKHH3 rows limit raw m) :
    assignmentHH3 rows limit (fun j => gapHH3 a j) flags m.index = true ↔ evalRawHH3 a raw = 0 := by
  obtain ⟨hi,hn,he⟩ := hm
  rw [← dot_gapRowHH3 k hk raw a h0 hraw, show gapRowHH3 k raw = _ by exact funext he]
  simp only [assignmentHH3, if_pos hi, decide_eq_true_eq, dotHH3, mul_assoc, ← Finset.mul_sum]
  exact ⟨fun h => by rw [h,mul_zero], fun h => (mul_eq_zero.mp h).resolve_left hn⟩

def rawCollisionHH3 (p q : ℕ × ℕ) : RawHH3 := [(p.1,1),(p.2,1),(q.1,-1),(q.2,-1)]

def flagAssignHH3 (a : ℕ → ℕ) (k limit : ℕ) (i : ℕ) : Bool :=
  (freshFlagsHH3 a k)[i-(limit+1)]?.getD false

theorem assignedFlagHH3 {k : ℕ} (a : ℕ → ℕ) (rows : ℕ → RowHH3 (k-1)) (limit t : ℕ)
    (ht : t < (freshFlagsHH3 a k).length) :
    assignmentHH3 rows limit (fun j => gapHH3 a j) (flagAssignHH3 a k limit) (limit+1+t) =
      (freshFlagsHH3 a k)[t] := by
  simp [assignmentHH3, flagAssignHH3, show ¬ limit+1+t ≤ limit by omega, List.getElem?_eq_getElem ht]

def nestedHH3 (p q : ℕ × ℕ) : Prop :=
  (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2)

instance (p q : ℕ × ℕ) : Decidable (nestedHH3 p q) := by unfold nestedHH3; infer_instance

def SlotHH3 (k t : ℕ) : ℕ × ℕ := (interiorPairsOrderedHH3 k)[t]?.getD (0,0)

def FreshOKHH3 {k : ℕ} (rows : ℕ → RowHH3 (k-1)) (limit t : ℕ) (matchesList : List AtomMatchHH3) : Prop :=
  t < (interiorPairsOrderedHH3 k).length ∧
    ∀ q ∈ endpointPairsHH3 k ++ (interiorPairsOrderedHH3 k).take t, nestedHH3 (SlotHH3 k t) q →
      ∃ m ∈ matchesList, MatchOKHH3 rows limit (rawCollisionHH3 (SlotHH3 k t) q) m

instance {k : ℕ} (rows : ℕ → RowHH3 (k-1)) (limit t : ℕ) (matchesList : List AtomMatchHH3) :
    Decidable (FreshOKHH3 rows limit t matchesList) := by unfold FreshOKHH3; infer_instance

def freshClauseHH3 (limit t : ℕ) (matchesList : List AtomMatchHH3) : ClauseHH3 :=
  (limit+1+t,true) :: matchesList.map fun m => (m.index,true)

theorem freshClause_satHH3 {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio k))
    (h0 : a 0 = 0) (rows : ℕ → RowHH3 (k-1)) (limit t : ℕ) (ms : List AtomMatchHH3)
    (h : FreshOKHH3 rows limit t ms) :
    SatClauseHH3 (assignmentHH3 rows limit (fun j => gapHH3 a j) (flagAssignHH3 a k limit))
      (freshClauseHH3 limit t ms) := by
  have ht : t < (freshFlagsHH3 a k).length := by simpa only [freshFlags_lengthHH3] using h.1
  cases hf : (freshFlagsHH3 a k)[t] with
  | true =>
    exact ⟨(limit+1+t,true),by simp [freshClauseHH3], (assignedFlagHH3 a rows limit t ht).trans hf⟩
  | false =>
    obtain ⟨q,hq,hEq,hn⟩ := false_flag_witnessHH3 ha t h.1 hf
    have hp : SlotHH3 k t = (interiorPairsOrderedHH3 k)[t]'h.1 := by
      exact congrArg (fun o : Option (ℕ × ℕ) => o.getD (0,0)) (List.getElem?_eq_getElem h.1)
    obtain ⟨m,hm,hm'⟩ := h.2 q hq (by simpa only [nestedHH3,hp] using hn)
    have hpb : (SlotHH3 k t).2 < k := by
      rw [hp]
      have hh := mem_interiorPairsOrderedHH3.mp (List.getElem_mem h.1)
      omega
    have hpa : (SlotHH3 k t).1 < k := by
      rw [hp]
      have hh := mem_interiorPairsOrderedHH3.mp (List.getElem_mem h.1)
      omega
    have hq' : q ∈ orderedSlotsHH3 k := by
      unfold orderedSlotsHH3; rw [List.mem_append] at hq ⊢
      rcases hq with hqa | hqa
      · exact Or.inl hqa
      · exact Or.inr (List.mem_of_mem_take hqa)
    have hqBounds := (mem_orderedSlotsHH3 (by omega)).mp hq'
    simp only [idxPairsHH3,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hqBounds
    have hr : ∀ z ∈ rawCollisionHH3 (SlotHH3 k t) q, z.1 < k := by
      intro z hz
      simp [rawCollisionHH3] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hpa
      · exact hpb
      · exact hqBounds.1.1
      · exact hqBounds.1.2
    refine ⟨(m.index,true), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,hm,rfl⟩), ?_⟩
    apply (atom_iffHH3 (by omega) rows limit a h0 _ _ hr m hm').mpr
    simp [evalRawHH3,rawCollisionHH3,hp]
    omega

def capacityClauseHH3 (limit : ℕ) (ts : List ℕ) : ClauseHH3 :=
  ts.map fun t => (limit+1+t,false)

theorem capacityClause_satHH3 {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ)
    (hb : (freshFlagsHH3 a k).count true ≤ k-5) (rows : ℕ → RowHH3 (k-1)) (limit : ℕ)
    (ts : List ℕ) (hn : ts.Nodup) (ht : ∀ t ∈ ts, t < (freshFlagsHH3 a k).length)
    (hc : ts.length = k-4) :
    SatClauseHH3 (assignmentHH3 rows limit (fun j => gapHH3 a j) (flagAssignHH3 a k limit))
      (capacityClauseHH3 limit ts) := by
  have hcard : ts.toFinset.card = (k-5)+1 := by
    rw [List.toFinset_card_of_nodup hn,hc]
    omega
  obtain ⟨t,hm,hlt,hff⟩ := exists_false_of_count_leHH3 (freshFlagsHH3 a k) (k-5) hb ts.toFinset
    (by simpa using ht) hcard
  exact ⟨(limit+1+t,false), List.mem_map.mpr ⟨t,List.mem_toFinset.mp hm,rfl⟩,
    (assignedFlagHH3 a rows limit t hlt).trans hff⟩

def PatternOKHH3 {k : ℕ} (rows : ℕ → RowHH3 (k-1)) (limit : ℕ) (pattern : List RawHH3)
    (ms : List AtomMatchHH3) : Prop :=
  ∀ raw ∈ pattern, (∀ z ∈ raw, z.1 < k) ∧ ∃ m ∈ ms, MatchOKHH3 rows limit raw m

instance {k : ℕ} (rows : ℕ → RowHH3 (k-1)) (limit : ℕ) (pattern : List RawHH3)
    (ms : List AtomMatchHH3) : Decidable (PatternOKHH3 rows limit pattern ms) := by
  unfold PatternOKHH3
  infer_instance

def excludeClauseHH3 (ms : List AtomMatchHH3) : ClauseHH3 := ms.map fun m => (m.index,false)

theorem excludeClause_satHH3 {k : ℕ} (hk : 0 < k) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (rows : ℕ → RowHH3 (k-1)) (limit : ℕ) (flags : ℕ → Bool)
    (pattern : List RawHH3) (ms : List AtomMatchHH3) (hs : PatternOKHH3 rows limit pattern ms)
    (hNot : ¬ ∀ raw ∈ pattern, evalRawHH3 a raw = 0) :
    SatClauseHH3 (assignmentHH3 rows limit (fun j => gapHH3 a j) flags) (excludeClauseHH3 ms) := by
  classical
  by_contra h
  apply hNot
  intro raw hr
  obtain ⟨hi,m,hm,hm'⟩ := hs raw hr
  have hmB : assignmentHH3 rows limit (fun j => gapHH3 a j) flags m.index = true := by
    cases he : assignmentHH3 rows limit (fun j => gapHH3 a j) flags m.index
    · exact False.elim (h ⟨(m.index,false),List.mem_map.mpr ⟨m,hm,rfl⟩,he⟩)
    · rfl
  exact (atom_iffHH3 hk rows limit a h0 flags raw hi m hm').mp hmB

def rayCoordHH3 (v : List ℕ) (i : ℕ) : ℕ := v[i]?.getD 0

def rayPatternHH3 (k : ℕ) (v : List ℕ) : List RawHH3 :=
  (List.range' 2 (k-2)).map fun i => [(i,rayCoordHH3 v 1),(1,-(rayCoordHH3 v i : ℤ))]

theorem scaled_gcdHH3 {ι : Type*} (s : Finset ι) (x y : ι → ℕ) (c d : ℕ)
    (hx : s.gcd x = 1) (hy : s.gcd y = 1) (h : ∀ i ∈ s, c*x i = d*y i) : c = d := by
  calc
    c = (s.gcd fun i => c*x i) := by rw [Finset.gcd_mul_left,hx,mul_one]; simp
    _ = (s.gcd fun i => d*y i) := Finset.gcd_congr rfl h
    _ = d := by rw [Finset.gcd_mul_left,hy,mul_one]; simp

def SmallRayHH3 (k : ℕ) (v : List ℕ) : Prop :=
  rayCoordHH3 v 0 = 0 ∧ 0 < rayCoordHH3 v 1 ∧ (range k).gcd (rayCoordHH3 v) = 1 ∧
    rayCoordHH3 v (k-1) ≤ 2*k-3

instance (k : ℕ) (v : List ℕ) : Decidable (SmallRayHH3 k v) := by unfold SmallRayHH3; infer_instance

theorem no_smallRayHH3 {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (h0 : a 0 = 0)
    (ha : (range k).gcd a = 1) (hlarge : 2*k-2 ≤ a (k-1))
    (v : List ℕ) (hv : SmallRayHH3 k v) :
    ¬ ∀ raw ∈ rayPatternHH3 k v, evalRawHH3 a raw = 0 := by
  intro H
  have hb : ∀ i ∈ range k, rayCoordHH3 v 1 * a i = a 1 * rayCoordHH3 v i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rcases show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega with rfl | rfl | ht
    · simp [h0,hv.1]
    · exact Nat.mul_comm ..
    · have hr : i ∈ List.range' 2 (k-2) := by
        rw [List.mem_range'_1]
        omega
      have HH := H _ (List.mem_map.mpr ⟨i,hr,rfl⟩)
      simp only [evalRawHH3,neg_mul,add_zero] at HH
      have hh : (rayCoordHH3 v 1 : ℤ) * a i = (a 1 : ℤ) * rayCoordHH3 v i := by
        linear_combination HH
      exact_mod_cast hh
  have hscalar := scaled_gcdHH3 (range k) a (rayCoordHH3 v) (rayCoordHH3 v 1) (a 1) ha hv.2.2.1 hb
  have hmax := hb (k-1) (Finset.mem_range.mpr (by omega))
  rw [← hscalar] at hmax
  have he := Nat.mul_left_cancel hv.2.1 hmax
  have hl := hv.2.2.2
  omega

def sevenPatternHH3 : List RawHH3 :=
  [[(3,1),(1,-1),(2,-1)],[(4,1),(1,-2),(2,-1)],
   [(5,1),(1,-1),(2,-2)],[(6,1),(1,-2),(2,-2)]]

def SevenShapeHH3 (a : ℕ → ℕ) : Prop :=
  a 3 = a 1 + a 2 ∧ a 4 = 2*a 1 + a 2 ∧ a 5 = a 1 + 2*a 2 ∧ a 6 = 2*a 1 + 2*a 2

theorem no_seven_patternHH3 (a : ℕ → ℕ) (h : ¬ SevenShapeHH3 a) :
    ¬ ∀ raw ∈ sevenPatternHH3, evalRawHH3 a raw = 0 := by
  intro H
  have h1 := H [(3,1),(1,-1),(2,-1)] (by decide)
  have h2 := H [(4,1),(1,-2),(2,-1)] (by decide)
  have h3 := H [(5,1),(1,-1),(2,-2)] (by decide)
  have h4 := H [(6,1),(1,-2),(2,-2)] (by decide)
  norm_num [evalRawHH3] at h1 h2 h3 h4
  apply h
  unfold SevenShapeHH3
  omega

inductive SourceHH3 where
  | freshHH3 (t : ℕ) (ms : List AtomMatchHH3)
  | capacity (ts : List ℕ)
  | ray (v : List ℕ) (ms : List AtomMatchHH3)
  | seven (ms : List AtomMatchHH3)
deriving DecidableEq

def SourceHH3.clauseHH3 (limit : ℕ) : SourceHH3 → ClauseHH3
  | .freshHH3 t ms => freshClauseHH3 limit t ms
  | .capacity ts => capacityClauseHH3 limit ts
  | .ray _ ms => excludeClauseHH3 ms
  | .seven ms => excludeClauseHH3 ms

def SourceHH3.goodHH3 {k : ℕ} (rows : ℕ → RowHH3 (k-1)) (limit : ℕ) : SourceHH3 → Prop
  | .freshHH3 t ms => FreshOKHH3 rows limit t ms
  | .capacity ts =>
      ts.Nodup ∧ (∀ t ∈ ts, t < (interiorPairsOrderedHH3 k).length) ∧ ts.length = k-4
  | .ray v ms => SmallRayHH3 k v ∧ PatternOKHH3 rows limit (rayPatternHH3 k v) ms
  | .seven ms => k = 7 ∧ PatternOKHH3 rows limit sevenPatternHH3 ms

instance {k : ℕ} (rows : ℕ → RowHH3 (k-1)) (limit : ℕ) (s : SourceHH3) :
    Decidable (s.goodHH3 rows limit) := by cases s <;> unfold SourceHH3.goodHH3 <;> infer_instance

theorem SourceHH3.satHH3 {k : ℕ} (hk : 5 ≤ k) (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio k))
    (h0 : a 0 = 0) (hg : (range k).gcd a = 1) (hlarge : 2*k-2 ≤ a (k-1))
    (hsmall : (restrictedSumsetHH3 ((range k).image a)).card < 3*k-7)
    (hseven : k = 7 → ¬ SevenShapeHH3 a) (rows : ℕ → RowHH3 (k-1)) (limit : ℕ)
    (s : SourceHH3) (hs : s.goodHH3 rows limit) :
    SatClauseHH3 (assignmentHH3 rows limit (fun j => gapHH3 a j) (flagAssignHH3 a k limit)) (s.clauseHH3 limit) := by
  cases s with
  | freshHH3 t ms => exact freshClause_satHH3 hk a ha h0 rows limit t ms hs
  | capacity ts =>
    obtain ⟨hn,ht,hc⟩ := hs
    exact capacityClause_satHH3 hk a (fresh_budgetHH3 ha hk hsmall) rows limit ts hn
      (by simpa only [freshFlags_lengthHH3] using ht) hc
  | ray v ms =>
    exact excludeClause_satHH3 (by omega) a h0 rows limit _ _ _ hs.2
      (no_smallRayHH3 hk a h0 hg hlarge v hs.1)
  | seven ms =>
    exact excludeClause_satHH3 (by omega) a h0 rows limit _ _ _ hs.2
      (no_seven_patternHH3 a (hseven hs.1))

end FreimanLevBaseClause
namespace FLTrial.K9L1010
open FreimanLevCertified
open FreimanLevFastRup FreimanLevLinear
noncomputable def rowTableC0 : List (List Int) := [
  [1,0,-1,0,0,0,0,0],
  [1,0,-1,-1,0,0,0,0],
  [1,0,-1,-1,-1,0,0,0],
  [1,0,-1,-1,-1,-1,0,0],
  [1,0,-1,-1,-1,-1,-1,0],
  [1,0,-1,-1,-1,-1,-1,-1],
  [1,0,0,-1,0,0,0,0],
  [1,0,0,-1,-1,0,0,0],
  [1,0,0,-1,-1,-1,0,0],
  [1,0,0,-1,-1,-1,-1,0],
  [1,0,0,-1,-1,-1,-1,-1],
  [1,0,0,0,-1,0,0,0],
  [1,0,0,0,-1,-1,0,0],
  [1,0,0,0,-1,-1,-1,0],
  [1,0,0,0,-1,-1,-1,-1],
  [1,0,0,0,0,-1,0,0],
  [1,0,0,0,0,-1,-1,0],
  [1,0,0,0,0,-1,-1,-1],
  [1,0,0,0,0,0,-1,0],
  [1,0,0,0,0,0,-1,-1]
]
noncomputable def rowTableC1 : List (List Int) := [
  [1,0,0,0,0,0,0,-1],
  [1,1,0,-1,0,0,0,0],
  [1,1,0,-1,-1,0,0,0],
  [1,1,0,-1,-1,-1,0,0],
  [1,1,0,-1,-1,-1,-1,0],
  [1,1,0,-1,-1,-1,-1,-1],
  [0,-1,0,1,1,1,1,1],
  [0,-1,0,1,0,0,0,0],
  [0,-1,0,1,1,0,0,0],
  [0,-1,0,1,1,1,0,0],
  [0,-1,0,1,1,1,1,0],
  [1,1,0,0,-1,0,0,0],
  [1,1,0,0,-1,-1,0,0],
  [1,1,0,0,-1,-1,-1,0],
  [1,1,0,0,-1,-1,-1,-1],
  [0,-1,0,0,1,1,1,1],
  [0,-1,0,0,1,0,0,0],
  [0,-1,0,0,1,1,0,0],
  [0,-1,0,0,1,1,1,0],
  [1,1,0,0,0,-1,0,0]
]
noncomputable def rowTableC2 : List (List Int) := [
  [1,1,0,0,0,-1,-1,0],
  [1,1,0,0,0,-1,-1,-1],
  [0,-1,0,0,0,1,1,1],
  [0,-1,0,0,0,1,0,0],
  [0,-1,0,0,0,1,1,0],
  [1,1,0,0,0,0,-1,0],
  [1,1,0,0,0,0,-1,-1],
  [0,-1,0,0,0,0,1,1],
  [0,-1,0,0,0,0,1,0],
  [1,1,0,0,0,0,0,-1],
  [0,-1,0,0,0,0,0,1],
  [1,1,1,0,-1,0,0,0],
  [1,1,1,0,-1,-1,0,0],
  [1,1,1,0,-1,-1,-1,0],
  [1,1,1,0,-1,-1,-1,-1],
  [0,-1,-1,0,1,1,1,1],
  [0,0,-1,0,1,1,1,1],
  [0,-1,-1,0,1,0,0,0],
  [0,-1,-1,0,1,1,0,0],
  [0,-1,-1,0,1,1,1,0]
]
noncomputable def rowTableC3 : List (List Int) := [
  [0,0,-1,0,1,0,0,0],
  [0,0,-1,0,1,1,0,0],
  [0,0,-1,0,1,1,1,0],
  [1,1,1,0,0,-1,0,0],
  [1,1,1,0,0,-1,-1,0],
  [1,1,1,0,0,-1,-1,-1],
  [0,-1,-1,0,0,1,1,1],
  [0,0,-1,0,0,1,1,1],
  [0,-1,-1,0,0,1,0,0],
  [0,-1,-1,0,0,1,1,0],
  [0,0,-1,0,0,1,0,0],
  [0,0,-1,0,0,1,1,0],
  [1,1,1,0,0,0,-1,0],
  [1,1,1,0,0,0,-1,-1],
  [0,-1,-1,0,0,0,1,1],
  [0,0,-1,0,0,0,1,1],
  [0,-1,-1,0,0,0,1,0],
  [0,0,-1,0,0,0,1,0],
  [1,1,1,0,0,0,0,-1],
  [0,-1,-1,0,0,0,0,1]
]
noncomputable def rowTableC4 : List (List Int) := [
  [0,0,-1,0,0,0,0,1],
  [1,1,1,1,0,-1,0,0],
  [1,1,1,1,0,-1,-1,0],
  [1,1,1,1,0,-1,-1,-1],
  [0,-1,-1,-1,0,1,1,1],
  [0,0,-1,-1,0,1,1,1],
  [0,0,0,-1,0,1,1,1],
  [0,-1,-1,-1,0,1,0,0],
  [0,-1,-1,-1,0,1,1,0],
  [0,0,-1,-1,0,1,0,0],
  [0,0,-1,-1,0,1,1,0],
  [0,0,0,-1,0,1,0,0],
  [0,0,0,-1,0,1,1,0],
  [1,1,1,1,0,0,-1,0],
  [1,1,1,1,0,0,-1,-1],
  [0,-1,-1,-1,0,0,1,1],
  [0,0,-1,-1,0,0,1,1],
  [0,0,0,-1,0,0,1,1],
  [0,-1,-1,-1,0,0,1,0],
  [0,0,-1,-1,0,0,1,0]
]
noncomputable def rowTableC5 : List (List Int) := [
  [0,0,0,-1,0,0,1,0],
  [1,1,1,1,0,0,0,-1],
  [0,-1,-1,-1,0,0,0,1],
  [0,0,-1,-1,0,0,0,1],
  [0,0,0,-1,0,0,0,1],
  [1,1,1,1,1,0,-1,0],
  [1,1,1,1,1,0,-1,-1],
  [0,-1,-1,-1,-1,0,1,1],
  [0,0,-1,-1,-1,0,1,1],
  [0,0,0,-1,-1,0,1,1],
  [0,0,0,0,-1,0,1,1],
  [0,-1,-1,-1,-1,0,1,0],
  [0,0,-1,-1,-1,0,1,0],
  [0,0,0,-1,-1,0,1,0],
  [0,0,0,0,-1,0,1,0],
  [1,1,1,1,1,0,0,-1],
  [0,-1,-1,-1,-1,0,0,1],
  [0,0,-1,-1,-1,0,0,1],
  [0,0,0,-1,-1,0,0,1],
  [0,0,0,0,-1,0,0,1]
]
noncomputable def rowTableC6 : List (List Int) := [
  [1,1,1,1,1,1,0,-1],
  [0,-1,-1,-1,-1,-1,0,1],
  [0,0,-1,-1,-1,-1,0,1],
  [0,0,0,-1,-1,-1,0,1],
  [0,0,0,0,-1,-1,0,1],
  [0,0,0,0,0,-1,0,1],
  [1,-1,0,0,0,0,0,0],
  [2,-1,-1,0,0,0,0,0],
  [3,-1,-1,-1,0,0,0,0],
  [4,-1,-1,-1,-1,0,0,0],
  [5,-1,-1,-1,-1,-1,0,0],
  [6,-1,-1,-1,-1,-1,-1,0],
  [7,-1,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1,-1],
  [7,-1,-1,-1,-1,-1,-1,0],
  [6,-1,-1,-1,-1,-1,0,0],
  [5,-1,-1,-1,-1,0,0,0],
  [4,-1,-1,-1,0,0,0,0],
  [3,-1,-1,0,0,0,0,0],
  [2,-1,0,0,0,0,0,0]
]
noncomputable def rowTableC7 : List (List Int) := [
  [1,-2,0,0,0,0,0,0],
  [1,-1,-1,0,0,0,0,0],
  [3,-2,-2,-2,0,0,0,0],
  [2,-1,-1,-1,-1,0,0,0],
  [5,-2,-2,-2,-2,-2,0,0],
  [3,-1,-1,-1,-1,-1,-1,0],
  [7,-2,-2,-2,-2,-2,-2,-2],
  [9,-1,-1,-1,-1,-1,-1,-1],
  [8,-1,-1,-1,-1,-1,-1,0],
  [7,-1,-1,-1,-1,-1,0,0],
  [6,-1,-1,-1,-1,0,0,0],
  [5,-1,-1,-1,0,0,0,0],
  [4,-1,-1,0,0,0,0,0],
  [3,-1,0,0,0,0,0,0],
  [4,-1,-1,-1,-1,-1,-1,-1],
  [7,-2,-2,-2,-2,-2,-2,0],
  [3,-1,-1,-1,-1,-1,0,0],
  [5,-2,-2,-2,-2,0,0,0],
  [2,-1,-1,-1,0,0,0,0],
  [3,-2,-2,0,0,0,0,0]
]
noncomputable def rowTableC8 : List (List Int) := [
  [1,-3,0,0,0,0,0,0],
  [2,-3,-3,0,0,0,0,0],
  [1,-1,-1,-1,0,0,0,0],
  [4,-3,-3,-3,-3,0,0,0],
  [5,-3,-3,-3,-3,-3,0,0],
  [2,-1,-1,-1,-1,-1,-1,0],
  [7,-3,-3,-3,-3,-3,-3,-3],
  [10,-1,-1,-1,-1,-1,-1,-1],
  [9,-1,-1,-1,-1,-1,-1,0],
  [8,-1,-1,-1,-1,-1,0,0],
  [5,-1,-1,0,0,0,0,0],
  [6,-1,-1,-1,0,0,0,0],
  [7,-1,-1,-1,-1,0,0,0],
  [4,-1,0,0,0,0,0,0],
  [9,-2,-2,-2,-2,-2,-2,-2],
  [4,-1,-1,-1,-1,-1,-1,0],
  [7,-2,-2,-2,-2,-2,0,0],
  [3,-1,-1,-1,-1,0,0,0],
  [5,-2,-2,-2,0,0,0,0],
  [3,-2,0,0,0,0,0,0]
]
noncomputable def rowTableC9 : List (List Int) := [
  [8,-3,-3,-3,-3,-3,-3,-3],
  [7,-3,-3,-3,-3,-3,-3,0],
  [2,-1,-1,-1,-1,-1,0,0],
  [5,-3,-3,-3,-3,0,0,0],
  [4,-3,-3,-3,0,0,0,0],
  [2,-3,0,0,0,0,0,0],
  [1,-4,0,0,0,0,0,0],
  [1,-2,-2,0,0,0,0,0],
  [3,-4,-4,-4,0,0,0,0],
  [1,-1,-1,-1,-1,0,0,0],
  [5,-4,-4,-4,-4,-4,0,0],
  [3,-2,-2,-2,-2,-2,-2,0],
  [7,-4,-4,-4,-4,-4,-4,-4],
  [11,-1,-1,-1,-1,-1,-1,-1],
  [10,-1,-1,-1,-1,-1,-1,0],
  [5,-1,0,0,0,0,0,0],
  [6,-1,-1,0,0,0,0,0],
  [7,-1,-1,-1,0,0,0,0],
  [8,-1,-1,-1,-1,0,0,0],
  [9,-1,-1,-1,-1,-1,0,0]
]
noncomputable def rowTableC10 : List (List Int) := [
  [5,-1,-1,-1,-1,-1,-1,-1],
  [9,-2,-2,-2,-2,-2,-2,0],
  [7,-2,-2,-2,-2,0,0,0],
  [4,-1,-1,-1,-1,-1,0,0],
  [5,-2,-2,0,0,0,0,0],
  [3,-1,-1,-1,-1,-1,-1,-1],
  [8,-3,-3,-3,-3,-3,-3,0],
  [7,-3,-3,-3,-3,-3,0,0],
  [4,-3,-3,0,0,0,0,0],
  [5,-3,-3,-3,0,0,0,0],
  [2,-1,-1,-1,-1,-1,-1,-1],
  [7,-4,-4,-4,-4,-4,-4,0],
  [5,-4,-4,-4,-4,0,0,0],
  [3,-2,-2,-2,-2,-2,0,0],
  [3,-4,-4,0,0,0,0,0],
  [1,-5,0,0,0,0,0,0],
  [2,-5,-5,0,0,0,0,0],
  [3,-5,-5,-5,0,0,0,0],
  [4,-5,-5,-5,-5,0,0,0],
  [1,-1,-1,-1,-1,-1,0,0]
]
noncomputable def rowTableC11 : List (List Int) := [
  [6,-5,-5,-5,-5,-5,-5,0],
  [7,-5,-5,-5,-5,-5,-5,-5]
]
noncomputable def rowTable : List (List Int) := [rowTableC0,rowTableC1,rowTableC2,rowTableC3,rowTableC4,rowTableC5,rowTableC6,rowTableC7,rowTableC8,rowTableC9,rowTableC10,rowTableC11].flatten
noncomputable def rows (i : ℕ) : RowHH3 8 := fun j => (rowTable[i-1]?.getD [])[j.val]?.getD 0
noncomputable def baseTableC0 : List ClauseHH3 := [
  sclHH3 [-127,-128,-138,-137,-136,-149,-148],
  sclHH3 [-127,-128,-138,-137,-136,-149,-168],
  sclHH3 [-127,-128,-138,-137,-136,-169,-168],
  sclHH3 [-140,-139,-152,-151,-150,-169,-168],
  sclHH3 [-141,-160,-159,-178,-177,-176,-175],
  sclHH3 [224,7,8,9,10,11],
  sclHH3 [226,16,17,18],
  sclHH3 [227,19,20],
  sclHH3 [228,21],
  sclHH3 [229,22,23,24,25,26,27,28,29,30,31],
  sclHH3 [230,32,33,34,35,36,37,38,39],
  sclHH3 [231,40,41,42,43,44,45],
  sclHH3 [232,46,47,48,49],
  sclHH3 [233,50,51],
  sclHH3 [235,64,65,66,67,68,69,70,71,72],
  sclHH3 [236,73,74,75,76,77,78],
  sclHH3 [237,79,80,81],
  sclHH3 [238,82,83,84,85,86,87,88,89,90,91,92,93],
  sclHH3 [239,94,95,96,97,98,99,100,101],
  sclHH3 [240,102,103,104,105]
]
noncomputable def baseTableC1 : List ClauseHH3 := [
  sclHH3 [241,106,107,108,109,110,111,112,113,114,115],
  sclHH3 [242,116,117,118,119,120],
  sclHH3 [243,121,122,123,124,125,126],
  sclHH3 [-224,-226,-227,-228,-229],
  sclHH3 [-224,-226,-227,-228,-230],
  sclHH3 [-224,-226,-227,-228,-231],
  sclHH3 [-224,-226,-227,-228,-232],
  sclHH3 [-224,-226,-227,-228,-233],
  sclHH3 [-224,-226,-227,-228,-235],
  sclHH3 [-224,-226,-227,-228,-236],
  sclHH3 [-224,-226,-227,-228,-237],
  sclHH3 [-224,-226,-227,-228,-240],
  sclHH3 [-224,-226,-227,-228,-242],
  sclHH3 [-224,-226,-227,-228,-243],
  sclHH3 [-224,-226,-227,-229,-233],
  sclHH3 [-224,-226,-227,-230,-233],
  sclHH3 [-224,-226,-227,-231,-233],
  sclHH3 [-224,-226,-227,-231,-240],
  sclHH3 [-224,-226,-227,-232,-233],
  sclHH3 [-224,-226,-227,-232,-240]
]
noncomputable def baseTableC2 : List ClauseHH3 := [
  sclHH3 [-224,-226,-227,-233,-235],
  sclHH3 [-224,-226,-227,-233,-236],
  sclHH3 [-224,-226,-227,-233,-238],
  sclHH3 [-224,-226,-227,-233,-240],
  sclHH3 [-224,-226,-227,-233,-243],
  sclHH3 [-224,-226,-227,-240,-243],
  sclHH3 [-224,-226,-228,-230,-237],
  sclHH3 [-224,-226,-228,-231,-237],
  sclHH3 [-224,-226,-228,-232,-233],
  sclHH3 [-224,-226,-228,-232,-237],
  sclHH3 [-224,-226,-228,-233,-236],
  sclHH3 [-224,-226,-228,-233,-237],
  sclHH3 [-224,-226,-228,-237,-243],
  sclHH3 [-224,-226,-228,-242,-243],
  sclHH3 [-224,-227,-228,-229,-231],
  sclHH3 [-224,-227,-228,-229,-232],
  sclHH3 [-224,-227,-228,-229,-233],
  sclHH3 [-224,-227,-228,-229,-236],
  sclHH3 [-224,-227,-228,-229,-237],
  sclHH3 [-224,-227,-228,-229,-240]
]
noncomputable def baseTableC3 : List ClauseHH3 := [
  sclHH3 [-224,-227,-228,-229,-242],
  sclHH3 [-224,-227,-228,-229,-243],
  sclHH3 [-224,-227,-228,-230,-231],
  sclHH3 [-224,-227,-228,-230,-232],
  sclHH3 [-224,-227,-228,-230,-236],
  sclHH3 [-224,-227,-228,-230,-237],
  sclHH3 [-224,-227,-228,-231,-232],
  sclHH3 [-224,-227,-228,-231,-233],
  sclHH3 [-224,-227,-228,-231,-236],
  sclHH3 [-224,-227,-228,-231,-237],
  sclHH3 [-224,-227,-228,-231,-238],
  sclHH3 [-224,-227,-228,-231,-240],
  sclHH3 [-224,-227,-228,-231,-241],
  sclHH3 [-224,-227,-228,-231,-243],
  sclHH3 [-224,-227,-228,-232,-233],
  sclHH3 [-224,-227,-228,-232,-236],
  sclHH3 [-224,-227,-228,-232,-237],
  sclHH3 [-224,-227,-228,-232,-238],
  sclHH3 [-224,-227,-228,-232,-239],
  sclHH3 [-224,-227,-228,-232,-240]
]
noncomputable def baseTableC4 : List ClauseHH3 := [
  sclHH3 [-224,-227,-228,-232,-242],
  sclHH3 [-224,-227,-228,-233,-236],
  sclHH3 [-224,-227,-228,-233,-237],
  sclHH3 [-224,-227,-228,-233,-243],
  sclHH3 [-224,-227,-228,-236,-237],
  sclHH3 [-224,-227,-228,-236,-238],
  sclHH3 [-224,-227,-228,-236,-239],
  sclHH3 [-224,-227,-228,-236,-240],
  sclHH3 [-224,-227,-228,-236,-241],
  sclHH3 [-224,-227,-228,-236,-243],
  sclHH3 [-224,-227,-228,-237,-240],
  sclHH3 [-224,-227,-228,-237,-242],
  sclHH3 [-224,-227,-228,-237,-243],
  sclHH3 [-224,-227,-229,-230,-233],
  sclHH3 [-224,-227,-229,-231,-233],
  sclHH3 [-224,-227,-229,-232,-233],
  sclHH3 [-224,-227,-229,-232,-240],
  sclHH3 [-224,-227,-229,-233,-236],
  sclHH3 [-224,-227,-229,-233,-238],
  sclHH3 [-224,-227,-229,-233,-239]
]
noncomputable def baseTableC5 : List ClauseHH3 := [
  sclHH3 [-224,-227,-229,-233,-240],
  sclHH3 [-224,-227,-229,-233,-243],
  sclHH3 [-224,-227,-229,-238,-240],
  sclHH3 [-224,-227,-229,-239,-240],
  sclHH3 [-224,-227,-229,-240,-241],
  sclHH3 [-224,-227,-230,-231,-233],
  sclHH3 [-224,-227,-230,-233,-236],
  sclHH3 [-224,-227,-230,-233,-238],
  sclHH3 [-224,-227,-230,-233,-239],
  sclHH3 [-224,-227,-230,-233,-240],
  sclHH3 [-224,-227,-230,-233,-243],
  sclHH3 [-224,-227,-231,-232,-233],
  sclHH3 [-224,-227,-231,-233,-236],
  sclHH3 [-224,-227,-231,-233,-240],
  sclHH3 [-224,-227,-232,-233,-236],
  sclHH3 [-224,-227,-232,-233,-240],
  sclHH3 [-224,-227,-232,-233,-243],
  sclHH3 [-224,-227,-232,-236,-240],
  sclHH3 [-224,-227,-233,-236,-238],
  sclHH3 [-224,-227,-233,-236,-240]
]
noncomputable def baseTableC6 : List ClauseHH3 := [
  sclHH3 [-224,-227,-233,-238,-240],
  sclHH3 [-224,-227,-233,-240,-241],
  sclHH3 [-224,-227,-233,-240,-243],
  sclHH3 [-224,-227,-233,-242,-243],
  sclHH3 [-224,-227,-240,-242,-243],
  sclHH3 [-224,-228,-229,-230,-237],
  sclHH3 [-224,-228,-229,-232,-237],
  sclHH3 [-224,-228,-229,-233,-237],
  sclHH3 [-224,-228,-229,-236,-237],
  sclHH3 [-224,-228,-229,-237,-238],
  sclHH3 [-224,-228,-229,-237,-239],
  sclHH3 [-224,-228,-229,-237,-240],
  sclHH3 [-224,-228,-229,-237,-242],
  sclHH3 [-224,-228,-230,-231,-233],
  sclHH3 [-224,-228,-230,-232,-233],
  sclHH3 [-224,-228,-230,-232,-237],
  sclHH3 [-224,-228,-230,-233,-236],
  sclHH3 [-224,-228,-230,-233,-237],
  sclHH3 [-224,-228,-230,-237,-240],
  sclHH3 [-224,-228,-230,-237,-242]
]
noncomputable def baseTableC7 : List ClauseHH3 := [
  sclHH3 [-224,-228,-230,-242,-243],
  sclHH3 [-224,-228,-231,-232,-233],
  sclHH3 [-224,-228,-231,-232,-237],
  sclHH3 [-224,-228,-231,-233,-236],
  sclHH3 [-224,-228,-231,-233,-237],
  sclHH3 [-224,-228,-231,-242,-243],
  sclHH3 [-224,-228,-232,-233,-236],
  sclHH3 [-224,-228,-232,-233,-237],
  sclHH3 [-224,-228,-232,-237,-239],
  sclHH3 [-224,-228,-232,-237,-240],
  sclHH3 [-224,-228,-232,-237,-242],
  sclHH3 [-224,-228,-232,-239,-243],
  sclHH3 [-224,-228,-233,-237,-239],
  sclHH3 [-224,-228,-233,-237,-240],
  sclHH3 [-224,-228,-233,-237,-242],
  sclHH3 [-224,-228,-233,-237,-243],
  sclHH3 [-224,-228,-237,-239,-240],
  sclHH3 [-224,-228,-237,-240,-242],
  sclHH3 [1],
  sclHH3 [-7]
]
noncomputable def baseTableC8 : List ClauseHH3 := [
  sclHH3 [12],
  sclHH3 [-19]
]
noncomputable def baseTable : List ClauseHH3 := [baseTableC0,baseTableC1,baseTableC2,baseTableC3,baseTableC4,baseTableC5,baseTableC6,baseTableC7,baseTableC8].flatten
noncomputable def conflictTableC0 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [21,18], ⟨0, 0, [(18,-1),(21,1)]⟩),
  (sclHH3 [21,20], ⟨0, 0, [(20,-1),(21,1)]⟩),
  (sclHH3 [12,8], ⟨0, 0, [(8,-1),(12,1)]⟩),
  (sclHH3 [40,16], ⟨0, 0, [(16,-1),(40,1)]⟩),
  (sclHH3 [32,12], ⟨0, 0, [(12,-1),(32,1)]⟩),
  (sclHH3 [1,33,16,12,-128], ⟨128, 1, [(1,1),(12,1),(16,1),(33,-1)]⟩),
  (sclHH3 [-59,1,33], ⟨59, 1, [(1,1),(33,-1)]⟩),
  (sclHH3 [33,16,12,-127], ⟨127, 1, [(12,1),(16,1),(33,-1)]⟩),
  (sclHH3 [33,30], ⟨0, 0, [(30,1),(33,1)]⟩),
  (sclHH3 [33,24], ⟨0, 0, [(24,-1),(33,1)]⟩),
  (sclHH3 [-60,1,34], ⟨60, 1, [(1,1),(34,-1)]⟩),
  (sclHH3 [-67,1,34,21,12], ⟨67, 1, [(1,1),(12,1),(21,-1),(34,-1)]⟩),
  (sclHH3 [1,37,12,-128], ⟨128, 1, [(1,1),(12,1),(37,1)]⟩),
  (sclHH3 [23,12,-28], ⟨28, 1, [(12,1),(23,-1)]⟩),
  (sclHH3 [37,29], ⟨0, 0, [(29,1),(37,-1)]⟩),
  (sclHH3 [-7,37,28,12], ⟨7, 1, [(12,1),(28,-1),(37,1)]⟩)
]
noncomputable def conflictTableC1 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [37,24,16], ⟨0, 0, [(16,1),(24,-1),(37,-1)]⟩),
  (sclHH3 [1,38,16,12,-139], ⟨139, 1, [(1,1),(12,1),(16,1),(38,1)]⟩),
  (sclHH3 [-75,47,1], ⟨75, 1, [(1,1),(47,-1)]⟩),
  (sclHH3 [12,9], ⟨0, 0, [(9,-1),(12,1)]⟩),
  (sclHH3 [128,130,1,-23], ⟨23, 1, [(1,1),(128,-2),(130,1)]⟩),
  (sclHH3 [-71,1,16], ⟨71, 1, [(1,1),(16,-1)]⟩),
  (sclHH3 [-44,128,1,16], ⟨44, 1, [(1,-1),(16,-1),(128,1)]⟩),
  (sclHH3 [36,27], ⟨0, 0, [(27,1),(36,-1)]⟩),
  (sclHH3 [35,27], ⟨0, 0, [(27,1),(35,1)]⟩),
  (sclHH3 [34,25], ⟨0, 0, [(25,-1),(34,1)]⟩),
  (sclHH3 [38,30], ⟨0, 0, [(30,1),(38,-1)]⟩),
  (sclHH3 [39,31], ⟨0, 0, [(31,1),(39,-1)]⟩),
  (sclHH3 [35,31,21], ⟨0, 0, [(21,-1),(31,1),(35,1)]⟩),
  (sclHH3 [34,31], ⟨0, 0, [(31,1),(34,1)]⟩),
  (sclHH3 [-61,1,12], ⟨61, 1, [(1,1),(12,-1)]⟩),
  (sclHH3 [48,44,21,16], ⟨0, 0, [(16,-1),(21,1),(44,-1),(48,1)]⟩)
]
noncomputable def conflictTableC2 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [75,-47,1], ⟨47, 1, [(1,1),(75,-1)]⟩),
  (sclHH3 [-77,46,1], ⟨77, 1, [(1,1),(46,-1)]⟩),
  (sclHH3 [41,17], ⟨0, 0, [(17,-1),(41,1)]⟩),
  (sclHH3 [40,17], ⟨0, 0, [(17,-1),(40,1)]⟩),
  (sclHH3 [50,21], ⟨0, 0, [(21,-1),(50,1)]⟩),
  (sclHH3 [51,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(51,1)]⟩),
  (sclHH3 [50,20], ⟨0, 0, [(20,-1),(50,1)]⟩),
  (sclHH3 [46,17], ⟨0, 0, [(17,-1),(46,1)]⟩),
  (sclHH3 [81,1,18], ⟨0, 0, [(1,1),(18,-1),(81,-1)]⟩),
  (sclHH3 [51,140,20], ⟨0, 0, [(20,-2),(51,-1),(140,1)]⟩),
  (sclHH3 [140,49,20], ⟨0, 0, [(20,-2),(49,-1),(140,1)]⟩),
  (sclHH3 [76,140,50,49,1], ⟨0, 0, [(1,-1),(49,-1),(50,1),(76,1),(140,2)]⟩),
  (sclHH3 [51,42,16], ⟨0, 0, [(16,1),(42,-1),(51,-1)]⟩),
  (sclHH3 [49,36,16,12], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (sclHH3 [46,36,16,12], ⟨0, 0, [(36,1),(46,1)]⟩),
  (sclHH3 [49,35,16,12], ⟨0, 0, [(16,1),(35,-1),(49,-1)]⟩)
]
noncomputable def conflictTableC3 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [51,48], ⟨0, 0, [(48,1),(51,-1)]⟩),
  (sclHH3 [50,47], ⟨0, 0, [(47,-1),(50,1)]⟩),
  (sclHH3 [50,48], ⟨0, 0, [(48,1),(50,1)]⟩),
  (sclHH3 [67,41,1], ⟨0, 0, [(1,-1),(41,1),(67,1)]⟩),
  (sclHH3 [-66,47,1,16], ⟨66, 1, [(1,-1),(16,1),(47,1)]⟩),
  (sclHH3 [79,47], ⟨0, 0, [(47,-1),(79,1)]⟩),
  (sclHH3 [45,12,-34], ⟨34, 1, [(12,1),(45,-1)]⟩),
  (sclHH3 [48,16,-42], ⟨42, 1, [(16,1),(48,-1)]⟩),
  (sclHH3 [115,140,46,12], ⟨0, 0, [(12,-1),(46,1),(115,1),(140,1)]⟩),
  (sclHH3 [42,21,12,-34], ⟨34, 1, [(12,1),(21,-1),(42,1)]⟩),
  (sclHH3 [102,152,21], ⟨0, 0, [(21,-1),(102,1),(152,1)]⟩),
  (sclHH3 [79,51], ⟨0, 0, [(51,1),(79,1)]⟩),
  (sclHH3 [105,50,29,12], ⟨0, 0, [(29,1),(50,1),(105,1)]⟩),
  (sclHH3 [61,104,50,29], ⟨0, 0, [(29,1),(50,1),(61,-1),(104,1)]⟩),
  (sclHH3 [80,51], ⟨0, 0, [(51,1),(80,-1)]⟩),
  (sclHH3 [75,67], ⟨0, 0, [(67,1),(75,-1)]⟩)
]
noncomputable def conflictTableC4 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [75,61,50,12], ⟨0, 0, [(12,-1),(50,1),(61,-1),(75,1)]⟩),
  (sclHH3 [76,61,127,50,12], ⟨0, 0, [(12,-2),(50,1),(61,-2),(76,2),(127,1)]⟩),
  (sclHH3 [74,61,50,17,12], ⟨0, 0, [(12,1),(17,-1),(50,-1),(61,1),(74,1)]⟩),
  (sclHH3 [74,51,17], ⟨0, 0, [(17,-1),(51,1),(74,1)]⟩),
  (sclHH3 [74,18], ⟨0, 0, [(18,-1),(74,1)]⟩),
  (sclHH3 [50,18], ⟨0, 0, [(18,-1),(50,1)]⟩),
  (sclHH3 [80,66,16], ⟨0, 0, [(16,1),(66,-1),(80,-1)]⟩),
  (sclHH3 [127,12,-37], ⟨37, 1, [(12,-1),(127,1)]⟩),
  (sclHH3 [79,50], ⟨0, 0, [(50,-1),(79,1)]⟩),
  (sclHH3 [76,81], ⟨0, 0, [(76,1),(81,-1)]⟩),
  (sclHH3 [12,11], ⟨0, 0, [(11,-1),(12,1)]⟩),
  (sclHH3 [39,27], ⟨0, 0, [(27,1),(39,-1)]⟩),
  (sclHH3 [34,27], ⟨0, 0, [(27,1),(34,1)]⟩),
  (sclHH3 [34,26], ⟨0, 0, [(26,-1),(34,1)]⟩),
  (sclHH3 [64,44], ⟨0, 0, [(44,1),(64,1)]⟩),
  (sclHH3 [38,31], ⟨0, 0, [(31,1),(38,-1)]⟩)
]
noncomputable def conflictTableC5 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [41,39], ⟨0, 0, [(39,1),(41,1)]⟩),
  (sclHH3 [38,27], ⟨0, 0, [(27,1),(38,-1)]⟩),
  (sclHH3 [76,50,44,1,17], ⟨0, 0, [(1,-1),(50,1),(76,1)]⟩),
  (sclHH3 [61,1,13], ⟨0, 0, [(1,1),(13,-1),(61,-1)]⟩),
  (sclHH3 [12,10], ⟨0, 0, [(10,-1),(12,1)]⟩),
  (sclHH3 [69,44], ⟨0, 0, [(44,1),(69,-1)]⟩),
  (sclHH3 [44,38], ⟨0, 0, [(38,1),(44,-1)]⟩),
  (sclHH3 [67,81,44], ⟨0, 0, [(44,-1),(67,1),(81,-1)]⟩),
  (sclHH3 [51,98,28], ⟨0, 0, [(28,1),(51,-1),(98,1)]⟩),
  (sclHH3 [40,38], ⟨0, 0, [(38,1),(40,1)]⟩),
  (sclHH3 [76,1,18], ⟨0, 0, [(1,1),(18,-1),(76,-1)]⟩),
  (sclHH3 [44,39], ⟨0, 0, [(39,1),(44,-1)]⟩),
  (sclHH3 [37,30], ⟨0, 0, [(30,1),(37,-1)]⟩),
  (sclHH3 [33,31], ⟨0, 0, [(31,1),(33,1)]⟩),
  (sclHH3 [33,27], ⟨0, 0, [(27,1),(33,1)]⟩),
  (sclHH3 [33,25], ⟨0, 0, [(25,-1),(33,1)]⟩)
]
noncomputable def conflictTableC6 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [44,30], ⟨0, 0, [(30,1),(44,-1)]⟩),
  (sclHH3 [44,35,12], ⟨0, 0, [(12,1),(35,-1),(44,-1)]⟩),
  (sclHH3 [37,31], ⟨0, 0, [(31,1),(37,-1)]⟩),
  (sclHH3 [44,24,12], ⟨0, 0, [(12,1),(24,-1),(44,-1)]⟩),
  (sclHH3 [44,34,12], ⟨0, 0, [(12,1),(34,-1),(44,-1)]⟩),
  (sclHH3 [47,18], ⟨0, 0, [(18,-1),(47,1)]⟩),
  (sclHH3 [49,45], ⟨0, 0, [(45,1),(49,-1)]⟩),
  (sclHH3 [80,1,18], ⟨0, 0, [(1,1),(18,-1),(80,-1)]⟩),
  (sclHH3 [48,43], ⟨0, 0, [(43,1),(48,-1)]⟩),
  (sclHH3 [49,43], ⟨0, 0, [(43,1),(49,-1)]⟩),
  (sclHH3 [20,18], ⟨0, 0, [(18,-1),(20,1)]⟩),
  (sclHH3 [42,36], ⟨0, 0, [(36,1),(42,1)]⟩),
  (sclHH3 [42,35], ⟨0, 0, [(35,-1),(42,1)]⟩),
  (sclHH3 [47,39,21], ⟨0, 0, [(21,-1),(39,1),(47,1)]⟩),
  (sclHH3 [47,35], ⟨0, 0, [(35,-1),(47,1)]⟩),
  (sclHH3 [40,33], ⟨0, 0, [(33,-1),(40,1)]⟩)
]
noncomputable def conflictTableC7 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [49,42,21], ⟨0, 0, [(21,1),(42,-1),(49,-1)]⟩),
  (sclHH3 [49,35,21], ⟨0, 0, [(21,1),(35,-1),(49,-1)]⟩),
  (sclHH3 [73,49], ⟨0, 0, [(49,1),(73,1)]⟩),
  (sclHH3 [40,24], ⟨0, 0, [(24,-1),(40,1)]⟩),
  (sclHH3 [77,49], ⟨0, 0, [(49,1),(77,-1)]⟩),
  (sclHH3 [101,49,22], ⟨0, 0, [(22,1),(49,1),(101,-1)]⟩),
  (sclHH3 [92,44,22], ⟨0, 0, [(22,1),(44,1),(92,-1)]⟩),
  (sclHH3 [34,17,-37], ⟨37, 1, [(17,1),(34,-1)]⟩),
  (sclHH3 [49,42,20,17,-141], ⟨141, 1, [(17,1),(20,1),(42,-1),(49,1)]⟩),
  (sclHH3 [42,38,20], ⟨0, 0, [(20,-1),(38,1),(42,1)]⟩),
  (sclHH3 [49,37,17,-13], ⟨13, 1, [(17,1),(37,-1),(49,1)]⟩),
  (sclHH3 [47,20], ⟨0, 0, [(20,-1),(47,1)]⟩),
  (sclHH3 [98,49,44,22,20,17], ⟨0, 0, [(20,-1),(22,1),(98,-1)]⟩),
  (sclHH3 [119,49,44,33,20,17], ⟨0, 0, [(20,-1),(33,1),(44,1),(119,-1)]⟩),
  (sclHH3 [51,49,38,20,16], ⟨0, 0, [(16,1),(20,-1),(38,2),(49,-1),(51,-1)]⟩),
  (sclHH3 [51,105,22], ⟨0, 0, [(22,1),(51,1),(105,-1)]⟩)
]
noncomputable def conflictTableC8 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [37,16,-33], ⟨33, 1, [(16,1),(37,-1)]⟩),
  (sclHH3 [51,104,22], ⟨0, 0, [(22,1),(51,1),(104,-1)]⟩),
  (sclHH3 [49,34,16], ⟨0, 0, [(16,1),(34,-1),(49,-1)]⟩),
  (sclHH3 [59,113,49,33,23], ⟨0, 0, [(23,1),(49,1),(113,-1)]⟩),
  (sclHH3 [114,49,23], ⟨0, 0, [(23,1),(49,1),(114,-1)]⟩),
  (sclHH3 [33,16,-37], ⟨37, 1, [(16,1),(33,-1)]⟩),
  (sclHH3 [105,50,28], ⟨0, 0, [(28,1),(50,1),(105,1)]⟩),
  (sclHH3 [81,83,41,21], ⟨0, 0, [(41,-1),(83,1)]⟩),
  (sclHH3 [81,84,41], ⟨0, 0, [(41,-1),(81,1),(84,1)]⟩),
  (sclHH3 [81,90,21,16], ⟨0, 0, [(16,-1),(21,1),(81,1),(90,-1)]⟩),
  (sclHH3 [81,-75,41,16], ⟨75, 1, [(16,1),(41,-1),(81,1)]⟩),
  (sclHH3 [-47,41,21,16], ⟨47, 1, [(16,-1),(21,1),(41,1)]⟩),
  (sclHH3 [24,16,-29], ⟨29, 1, [(16,1),(24,-1)]⟩),
  (sclHH3 [42,39,20], ⟨0, 0, [(20,-1),(39,1),(42,1)]⟩),
  (sclHH3 [105,87,17], ⟨0, 0, [(87,1),(105,-1)]⟩),
  (sclHH3 [51,-91,85], ⟨91, 1, [(51,-1),(85,1)]⟩)
]
noncomputable def conflictTableC9 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [51,49,1,20,-160], ⟨160, 1, [(1,2),(20,1),(49,1),(51,1)]⟩),
  (sclHH3 [51,-67,1,17], ⟨67, 1, [(1,1),(17,-1),(51,1)]⟩),
  (sclHH3 [94,49,1], ⟨0, 0, [(49,1),(94,1)]⟩),
  (sclHH3 [51,47,17], ⟨0, 0, [(17,-1),(47,1),(51,1)]⟩),
  (sclHH3 [91,1,17], ⟨0, 0, [(1,1),(17,-1),(91,-1)]⟩),
  (sclHH3 [127,102,1,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (sclHH3 [105,97,1,17], ⟨0, 0, [(1,1),(17,-1),(97,-1),(105,1)]⟩),
  (sclHH3 [42,27], ⟨0, 0, [(27,1),(42,1)]⟩),
  (sclHH3 [45,31], ⟨0, 0, [(31,1),(45,-1)]⟩),
  (sclHH3 [42,31,21], ⟨0, 0, [(21,-1),(31,1),(42,1)]⟩),
  (sclHH3 [29,17,-25], ⟨25, 1, [(17,1),(29,-1)]⟩),
  (sclHH3 [25,17,-29], ⟨29, 1, [(17,1),(25,-1)]⟩),
  (sclHH3 [51,103,1], ⟨0, 0, [(51,1),(103,-1)]⟩),
  (sclHH3 [127,1,-128], ⟨128, 1, [(1,1),(127,1)]⟩),
  (sclHH3 [51,127,101,1,-97], ⟨97, 1, [(1,1),(51,1),(101,1),(127,-1)]⟩),
  (sclHH3 [42,30,20], ⟨0, 0, [(20,-1),(30,1),(42,1)]⟩)
]
noncomputable def conflictTableC10 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [95,1,28,20], ⟨0, 0, [(1,1),(20,-2),(95,1)]⟩),
  (sclHH3 [-72,1,17], ⟨72, 1, [(1,1),(17,-1)]⟩),
  (sclHH3 [89,160,17], ⟨0, 0, [(17,-3),(89,-3),(160,1)]⟩),
  (sclHH3 [37,27], ⟨0, 0, [(27,1),(37,-1)]⟩),
  (sclHH3 [46,41], ⟨0, 0, [(41,-1),(46,1)]⟩),
  (sclHH3 [46,45], ⟨0, 0, [(45,1),(46,1)]⟩),
  (sclHH3 [66,46,1,21], ⟨0, 0, [(1,-1),(21,1),(46,1),(66,-1)]⟩),
  (sclHH3 [70,46,1], ⟨0, 0, [(1,-1),(46,1),(70,1)]⟩),
  (sclHH3 [51,43], ⟨0, 0, [(43,1),(51,-1)]⟩),
  (sclHH3 [68,1,21], ⟨0, 0, [(1,-1),(21,1),(68,1)]⟩),
  (sclHH3 [77,41,1], ⟨0, 0, [(1,1),(41,-1),(77,-1)]⟩),
  (sclHH3 [73,45,1], ⟨0, 0, [(45,1),(73,1)]⟩),
  (sclHH3 [73,42,1,21], ⟨0, 0, [(42,-1),(73,1)]⟩),
  (sclHH3 [73,41,1], ⟨0, 0, [(41,-1),(73,1)]⟩),
  (sclHH3 [72,74,50,49,44,1], ⟨0, 0, [(50,-1),(72,1),(74,1)]⟩),
  (sclHH3 [68,50,49,44,1], ⟨0, 0, [(1,-1),(50,1),(68,1)]⟩)
]
noncomputable def conflictTableC11 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [87,50,22,17], ⟨0, 0, [(22,-1),(50,1),(87,1)]⟩),
  (sclHH3 [80,48,1], ⟨0, 0, [(48,1),(80,-1)]⟩),
  (sclHH3 [79,48,1], ⟨0, 0, [(48,1),(79,1)]⟩),
  (sclHH3 [77,1,17], ⟨0, 0, [(1,1),(17,-1),(77,-1)]⟩),
  (sclHH3 [80,42,1,17], ⟨0, 0, [(1,1),(42,-1),(80,-1)]⟩),
  (sclHH3 [79,42,1,17], ⟨0, 0, [(1,1),(17,-1),(42,-1),(79,1)]⟩),
  (sclHH3 [89,47,44,1,22,21], ⟨0, 0, [(22,1),(44,1),(47,-1),(89,-1)]⟩),
  (sclHH3 [83,47,44,1,22,21], ⟨0, 0, [(22,1),(44,1),(47,-1),(83,1)]⟩),
  (sclHH3 [72,91,47,44,1,22,21], ⟨0, 0, [(22,2),(44,1),(47,-1),(72,1),(91,-2)]⟩),
  (sclHH3 [72,105,85,47,44,1,21], ⟨0, 0, [(72,1),(85,-1),(105,1)]⟩),
  (sclHH3 [72,102,85,1], ⟨0, 0, [(1,-1),(72,1),(85,1),(102,1)]⟩),
  (sclHH3 [72,101,87,47,44,1,21], ⟨0, 0, [(1,-1),(21,1),(72,1),(87,1),(101,-1)]⟩),
  (sclHH3 [72,87,100,47,44,1,21], ⟨0, 0, [(1,-1),(21,1),(72,2),(87,1),(100,-1)]⟩),
  (sclHH3 [72,87,99,47,1,21], ⟨0, 0, [(1,-1),(21,1),(72,2),(87,1),(99,-1)]⟩),
  (sclHH3 [88,44,1], ⟨0, 0, [(44,1),(88,-1)]⟩),
  (sclHH3 [72,89,47,44,1,21], ⟨0, 0, [(72,1),(89,-1)]⟩)
]
noncomputable def conflictTableC12 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [82,44,1], ⟨0, 0, [(44,1),(82,1)]⟩),
  (sclHH3 [72,84,47,44,1,21], ⟨0, 0, [(21,-1),(72,1),(84,1)]⟩),
  (sclHH3 [72,86,100,47,44,1,21], ⟨0, 0, [(21,1),(44,-1),(47,-1),(72,1),(100,-2)]⟩),
  (sclHH3 [72,86,98,47,44,1,21], ⟨0, 0, [(72,1),(86,-1),(98,1)]⟩),
  (sclHH3 [72,90,47,44,1,21], ⟨0, 0, [(21,-1),(44,1),(47,1),(72,1),(90,-2)]⟩),
  (sclHH3 [72,102,92,47,1], ⟨0, 0, [(47,-1),(72,1),(102,1)]⟩),
  (sclHH3 [72,83,22], ⟨0, 0, [(22,1),(72,1),(83,1)]⟩),
  (sclHH3 [72,89,22], ⟨0, 0, [(22,1),(72,1),(89,-1)]⟩),
  (sclHH3 [72,93,1,22], ⟨0, 0, [(1,-1),(22,1),(72,1),(93,-1)]⟩),
  (sclHH3 [72,86,22,21], ⟨0, 0, [(21,-1),(22,1),(72,1),(86,-1)]⟩),
  (sclHH3 [87,47,22], ⟨0, 0, [(22,-1),(47,1),(87,1)]⟩),
  (sclHH3 [96,47,1], ⟨0, 0, [(1,1),(47,-1),(96,-1)]⟩),
  (sclHH3 [141,1,-160], ⟨160, 1, [(1,2),(141,1)]⟩),
  (sclHH3 [95,47,1], ⟨0, 0, [(47,-1),(95,1)]⟩),
  (sclHH3 [47,44,1,21,17,-160], ⟨160, 1, [(1,2),(17,1),(21,1),(44,1),(47,-1)]⟩),
  (sclHH3 [103,1,21], ⟨0, 0, [(1,1),(21,-1),(103,-1)]⟩)
]
noncomputable def conflictTableC13 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [96,48,1], ⟨0, 0, [(48,1),(96,-1)]⟩),
  (sclHH3 [95,48,1], ⟨0, 0, [(48,1),(95,1)]⟩),
  (sclHH3 [74,97,28], ⟨0, 0, [(28,1),(74,1),(97,1)]⟩),
  (sclHH3 [-86,42,1,28], ⟨86, 1, [(1,1),(28,-1),(42,-1)]⟩),
  (sclHH3 [76,80], ⟨0, 0, [(76,1),(80,-1)]⟩),
  (sclHH3 [74,80,17], ⟨0, 0, [(17,-1),(74,1),(80,1)]⟩),
  (sclHH3 [97,1,20], ⟨0, 0, [(1,1),(20,-1),(97,-1)]⟩),
  (sclHH3 [80,127,20], ⟨0, 0, [(20,-1),(80,-1),(127,1)]⟩),
  (sclHH3 [127,103,20], ⟨0, 0, [(20,-1),(103,-1),(127,1)]⟩),
  (sclHH3 [74,127,81,17], ⟨0, 0, [(17,-2),(74,1),(81,1),(127,1)]⟩),
  (sclHH3 [50,26,17], ⟨0, 0, [(26,-1),(50,1)]⟩),
  (sclHH3 [46,18], ⟨0, 0, [(18,-1),(46,1)]⟩),
  (sclHH3 [51,119,28], ⟨0, 0, [(28,-1),(51,1),(119,-1)]⟩),
  (sclHH3 [76,79], ⟨0, 0, [(76,1),(79,1)]⟩),
  (sclHH3 [61,91,34,22], ⟨0, 0, [(22,1),(34,-1),(91,-1)]⟩),
  (sclHH3 [79,20], ⟨0, 0, [(20,-1),(79,1)]⟩)
]
noncomputable def conflictTableC14 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [74,20], ⟨0, 0, [(20,-1),(74,1)]⟩),
  (sclHH3 [46,20], ⟨0, 0, [(20,-1),(46,1)]⟩),
  (sclHH3 [48,44,20,17], ⟨0, 0, [(17,-1),(20,1),(44,-1),(48,1)]⟩),
  (sclHH3 [44,36,12], ⟨0, 0, [(36,1),(44,-1)]⟩),
  (sclHH3 [28,12,-23], ⟨23, 1, [(12,1),(28,-1)]⟩),
  (sclHH3 [51,17,-42], ⟨42, 1, [(17,1),(51,-1)]⟩),
  (sclHH3 [61,51,90,49,20,17,12], ⟨0, 0, [(12,1),(17,-1),(61,1),(90,-1)]⟩),
  (sclHH3 [61,51,84,17,12], ⟨0, 0, [(12,1),(17,-2),(51,1),(61,1),(84,1)]⟩),
  (sclHH3 [61,51,100,49,20,12], ⟨0, 0, [(12,1),(20,-1),(49,1),(51,-1),(61,1),(100,-2)]⟩),
  (sclHH3 [51,105,98,49,20], ⟨0, 0, [(98,1),(105,-1)]⟩),
  (sclHH3 [61,51,95,49,20,12], ⟨0, 0, [(12,1),(20,-2),(61,1),(95,1)]⟩),
  (sclHH3 [104,86,17], ⟨0, 0, [(86,1),(104,-1)]⟩),
  (sclHH3 [51,117,86,49,20,17,12], ⟨0, 0, [(12,1),(20,-1),(86,1),(117,-1)]⟩),
  (sclHH3 [86,118,17,12], ⟨0, 0, [(12,1),(17,-1),(86,1),(118,-1)]⟩),
  (sclHH3 [116,61,51,12], ⟨0, 0, [(51,1),(116,1)]⟩),
  (sclHH3 [61,51,117,92,49,20,17,12], ⟨0, 0, [(12,2),(17,-2),(51,1),(61,1),(117,-1)]⟩)
]
noncomputable def conflictTableC15 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [61,99,93,49,17,12], ⟨0, 0, [(12,1),(17,-1),(61,1),(93,1),(99,-1)]⟩),
  (sclHH3 [61,51,49,28,20,17,12,-177], ⟨177, 1, [(12,4),(17,2),(20,1),(28,-2),(49,3),(51,1),(61,2)]⟩),
  (sclHH3 [61,51,49,28,20,17,12,-175], ⟨175, 1, [(12,4),(17,2),(20,3),(28,-2),(49,3),(51,1),(61,2)]⟩),
  (sclHH3 [61,51,49,28,20,12,-178], ⟨178, 1, [(12,2),(20,1),(28,-1),(49,1),(51,1),(61,1)]⟩),
  (sclHH3 [61,51,49,28,20,17,12,-176], ⟨176, 1, [(12,2),(17,1),(20,1),(28,-1),(49,1),(51,1),(61,1)]⟩),
  (sclHH3 [51,24,20,17,12], ⟨0, 0, [(12,1),(17,1),(20,-1),(24,-1),(51,-1)]⟩),
  (sclHH3 [51,49,29,20,12], ⟨0, 0, [(12,1),(20,-1),(29,2),(49,-1),(51,-1)]⟩),
  (sclHH3 [51,119,49,20,12], ⟨0, 0, [(12,1),(20,-1),(49,-1),(51,1),(119,-2)]⟩),
  (sclHH3 [51,118,49,20,12], ⟨0, 0, [(12,1),(20,-1),(49,-1),(51,1),(118,-2)]⟩),
  (sclHH3 [51,117,49,28,20,12], ⟨0, 0, [(12,1),(20,-1),(117,-1)]⟩),
  (sclHH3 [100,49,22], ⟨0, 0, [(22,1),(49,1),(100,-1)]⟩),
  (sclHH3 [48,30,20,12], ⟨0, 0, [(12,1),(20,-1),(30,1),(48,-1)]⟩),
  (sclHH3 [105,119,12], ⟨0, 0, [(105,1),(119,-1)]⟩),
  (sclHH3 [48,42,17], ⟨0, 0, [(17,-1),(42,1),(48,1)]⟩),
  (sclHH3 [99,160,49,28], ⟨0, 0, [(49,1),(99,-1)]⟩),
  (sclHH3 [99,160,49,22], ⟨0, 0, [(22,3),(49,3),(99,-3),(160,-1)]⟩)
]
noncomputable def conflictTableC16 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [102,1,24,20,17,12], ⟨0, 0, [(1,1),(20,-2),(102,1)]⟩),
  (sclHH3 [116,86,17,12], ⟨0, 0, [(12,1),(17,-2),(86,1),(116,1)]⟩),
  (sclHH3 [120,20,12], ⟨0, 0, [(12,1),(20,-1),(120,-1)]⟩),
  (sclHH3 [95,1,22,20], ⟨0, 0, [(1,1),(20,-3),(22,1),(95,1)]⟩),
  (sclHH3 [99,1,33,22,17,12], ⟨0, 0, [(1,1),(17,-2),(22,1),(99,-1)]⟩),
  (sclHH3 [94,1,33,28,17,12], ⟨0, 0, [(1,1),(17,-2),(94,1)]⟩),
  (sclHH3 [100,1,33,28,17,12], ⟨0, 0, [(1,1),(17,-1),(100,-1)]⟩),
  (sclHH3 [99,1,33,28,17,12], ⟨0, 0, [(1,1),(17,-1),(99,-1)]⟩),
  (sclHH3 [117,101,1,33,28,20,17,12], ⟨0, 0, [(1,1),(12,1),(20,-2),(117,-1)]⟩),
  (sclHH3 [71,1,17], ⟨0, 0, [(1,1),(17,-1),(71,-1)]⟩),
  (sclHH3 [160,1,-141], ⟨141, 1, [(1,-2),(160,1)]⟩),
  (sclHH3 [117,141,42,1,23,17], ⟨0, 0, [(1,1),(23,1),(42,-1),(117,-1),(141,-1)]⟩),
  (sclHH3 [42,26], ⟨0, 0, [(26,-1),(42,1)]⟩),
  (sclHH3 [45,27,20,17], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (sclHH3 [71,90], ⟨0, 0, [(71,1),(90,-1)]⟩),
  (sclHH3 [141,31,17], ⟨0, 0, [(17,1),(31,2),(141,-1)]⟩)
]
noncomputable def conflictTableC17 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [51,39,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-2),(39,1),(51,-1)]⟩),
  (sclHH3 [77,39], ⟨0, 0, [(39,1),(77,-1)]⟩),
  (sclHH3 [49,39], ⟨0, 0, [(39,1),(49,-1)]⟩),
  (sclHH3 [49,41,-16], ⟨16, 1, [(41,1),(49,1)]⟩),
  (sclHH3 [44,20,-42], ⟨42, 1, [(20,1),(44,-1)]⟩),
  (sclHH3 [-44,42,20], ⟨44, 1, [(20,1),(42,-1)]⟩),
  (sclHH3 [141,49,42,20,-17], ⟨17, 1, [(20,-1),(42,1),(49,-1),(141,1)]⟩),
  (sclHH3 [40,35,20], ⟨0, 0, [(35,-1),(40,1)]⟩),
  (sclHH3 [44,25,12], ⟨0, 0, [(12,1),(25,-1),(44,-1)]⟩),
  (sclHH3 [49,29,20,12], ⟨0, 0, [(12,1),(20,-1),(29,1),(49,-1)]⟩),
  (sclHH3 [73,34,16,12], ⟨0, 0, [(34,-1),(73,1)]⟩),
  (sclHH3 [51,34,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-1),(34,-1),(51,-1)]⟩),
  (sclHH3 [51,128,1,20], ⟨0, 0, [(1,-1),(20,-1),(51,-1),(128,1)]⟩),
  (sclHH3 [77,1,20], ⟨0, 0, [(1,1),(20,-1),(77,-1)]⟩),
  (sclHH3 [73,1,20], ⟨0, 0, [(1,1),(20,-2),(73,1)]⟩),
  (sclHH3 [41,38,20,12], ⟨0, 0, [(12,1),(20,-2),(38,1),(41,1)]⟩)
]
noncomputable def conflictTableC18 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [49,30,20,16,12], ⟨0, 0, [(12,1),(16,1),(20,-2),(30,1),(49,-1)]⟩),
  (sclHH3 [49,26,16,12], ⟨0, 0, [(16,1),(26,-1),(49,-1)]⟩),
  (sclHH3 [127,98,22,20], ⟨0, 0, [(20,-2),(22,1),(98,-1),(127,1)]⟩),
  (sclHH3 [127,128,94,22,20], ⟨0, 0, [(20,-5),(22,1),(94,1),(127,1),(128,1)]⟩),
  (sclHH3 [128,100,22,20], ⟨0, 0, [(20,-3),(22,1),(100,-1),(128,1)]⟩),
  (sclHH3 [127,101,22,20], ⟨0, 0, [(20,-2),(22,1),(101,-1),(127,1)]⟩),
  (sclHH3 [81,1,20], ⟨0, 0, [(1,1),(20,-1),(81,-1)]⟩),
  (sclHH3 [41,35], ⟨0, 0, [(35,-1),(41,1)]⟩),
  (sclHH3 [51,45,20,16], ⟨0, 0, [(16,1),(20,-1),(45,1),(51,-1)]⟩),
  (sclHH3 [128,99,20], ⟨0, 0, [(20,-2),(99,-2),(128,1)]⟩),
  (sclHH3 [104,1,20], ⟨0, 0, [(1,1),(20,-1),(104,-1)]⟩),
  (sclHH3 [102,141,1,20], ⟨0, 0, [(1,1),(20,-2),(102,1)]⟩),
  (sclHH3 [50,43], ⟨0, 0, [(43,1),(50,1)]⟩),
  (sclHH3 [50,42], ⟨0, 0, [(42,-1),(50,1)]⟩),
  (sclHH3 [46,43], ⟨0, 0, [(43,1),(46,1)]⟩),
  (sclHH3 [46,42], ⟨0, 0, [(42,-1),(46,1)]⟩)
]
noncomputable def conflictTableC19 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [81,50,1], ⟨0, 0, [(1,-1),(50,1),(81,1)]⟩),
  (sclHH3 [74,50,1,34,30], ⟨0, 0, [(1,-1),(30,1),(34,1),(50,1),(74,-1)]⟩),
  (sclHH3 [-67,42,1], ⟨67, 1, [(1,1),(42,-1)]⟩),
  (sclHH3 [67,1,-42], ⟨42, 1, [(1,1),(67,-1)]⟩),
  (sclHH3 [104,1,21], ⟨0, 0, [(1,1),(21,-1),(104,-1)]⟩),
  (sclHH3 [74,66], ⟨0, 0, [(66,-1),(74,1)]⟩),
  (sclHH3 [96,42,1], ⟨0, 0, [(1,1),(42,-1),(96,-1)]⟩),
  (sclHH3 [80,-66,17], ⟨66, 1, [(17,1),(80,-1)]⟩),
  (sclHH3 [73,1,17], ⟨0, 0, [(1,1),(17,-2),(73,1)]⟩),
  (sclHH3 [-55,42,1,12], ⟨55, 1, [(1,-1),(12,1),(42,1)]⟩),
  (sclHH3 [105,48,31,16,12], ⟨0, 0, [(31,1),(48,-1),(105,1)]⟩),
  (sclHH3 [1,33,29,-90], ⟨90, 1, [(1,1),(29,-1),(33,-1)]⟩),
  (sclHH3 [-81,1,21], ⟨81, 1, [(1,1),(21,-1)]⟩),
  (sclHH3 [48,1,29,12,-97], ⟨97, 1, [(1,1),(12,-1),(29,-1),(48,1)]⟩),
  (sclHH3 [105,48,25,16], ⟨0, 0, [(16,1),(25,-1),(48,-1),(105,1)]⟩),
  (sclHH3 [140,1,23,16,-150], ⟨150, 1, [(1,1),(16,1),(23,1),(140,2)]⟩)
]
noncomputable def conflictTableC20 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [153,1,-154], ⟨154, 1, [(1,-1),(153,1)]⟩),
  (sclHH3 [150,16,-151], ⟨151, 1, [(16,-1),(150,1)]⟩),
  (sclHH3 [71,1,-16], ⟨16, 1, [(1,1),(71,-1)]⟩),
  (sclHH3 [74,127,136,1,-148], ⟨148, 1, [(1,1),(74,1),(127,1),(136,1)]⟩),
  (sclHH3 [105,118,1,12], ⟨0, 0, [(105,1),(118,-1)]⟩),
  (sclHH3 [127,105,117,1,12], ⟨0, 0, [(105,1),(117,-1)]⟩),
  (sclHH3 [116,127,105,1,12], ⟨0, 0, [(105,1),(116,1)]⟩),
  (sclHH3 [79,124,127,136,1], ⟨0, 0, [(1,-2),(79,-1),(124,-1),(127,-2),(136,1)]⟩),
  (sclHH3 [79,127,136,1,123], ⟨0, 0, [(1,-1),(79,-1),(123,-1),(127,-2),(136,1)]⟩),
  (sclHH3 [79,121,127,136,1], ⟨0, 0, [(1,-1),(79,-1),(121,1),(127,-1),(136,1)]⟩),
  (sclHH3 [101,93,33,12], ⟨0, 0, [(93,1),(101,-1)]⟩),
  (sclHH3 [51,127,105,1,12,-130], ⟨130, 1, [(1,1),(12,1),(51,-1),(105,1),(127,2)]⟩),
  (sclHH3 [110,51,127,93,16,12], ⟨0, 0, [(16,1),(51,1),(93,1),(110,-1),(127,-1)]⟩),
  (sclHH3 [51,102,1,22], ⟨0, 0, [(22,1),(51,1),(102,1)]⟩),
  (sclHH3 [87,98,16], ⟨0, 0, [(87,1),(98,-1)]⟩),
  (sclHH3 [51,29,21,12], ⟨0, 0, [(12,1),(21,-1),(29,1),(51,-1)]⟩)
]
noncomputable def conflictTableC21 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [138,140,-7,1], ⟨7, 1, [(1,-1),(138,1),(140,-1)]⟩),
  (sclHH3 [120,-81,1,12], ⟨81, 1, [(1,1),(12,-1),(120,1)]⟩),
  (sclHH3 [140,1,28,-152], ⟨152, 1, [(1,1),(28,-1),(140,2)]⟩),
  (sclHH3 [102,139,21], ⟨0, 0, [(21,-1),(102,1),(139,1)]⟩),
  (sclHH3 [102,1,28,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (sclHH3 [101,34,28,12], ⟨0, 0, [(12,1),(28,-1),(34,-1),(101,-1)]⟩),
  (sclHH3 [85,1,34,21,12], ⟨0, 0, [(1,1),(12,1),(21,-1),(34,-1),(85,-1)]⟩),
  (sclHH3 [49,36,21,12], ⟨0, 0, [(36,1),(49,-1)]⟩),
  (sclHH3 [127,-71,1,33,12], ⟨71, 1, [(1,1),(12,1),(33,-1),(127,-1)]⟩),
  (sclHH3 [128,40,21,12,123], ⟨0, 0, [(21,-1),(40,1),(123,-1)]⟩),
  (sclHH3 [121,127,128,40,21,12], ⟨0, 0, [(21,-1),(40,1),(121,1)]⟩),
  (sclHH3 [127,122,128,40,21,12], ⟨0, 0, [(21,-1),(40,1),(122,-1)]⟩),
  (sclHH3 [92,140,1,16,-138], ⟨138, 1, [(1,1),(16,1),(92,1),(140,1)]⟩),
  (sclHH3 [87,97,1,16], ⟨0, 0, [(87,1),(97,-1)]⟩),
  (sclHH3 [86,1,21,-93], ⟨93, 1, [(1,-1),(21,1),(86,1)]⟩),
  (sclHH3 [-86,93,1,21], ⟨86, 1, [(1,1),(21,-1),(93,1)]⟩)
]
noncomputable def conflictTableC22 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [59,1,-33], ⟨33, 1, [(1,1),(59,-1)]⟩),
  (sclHH3 [100,41,1,30,12], ⟨0, 0, [(1,-1),(30,1),(41,1),(100,1)]⟩),
  (sclHH3 [44,1,16,-128], ⟨128, 1, [(1,1),(16,1),(44,1)]⟩),
  (sclHH3 [-56,43,1,12], ⟨56, 1, [(1,1),(12,-1),(43,1)]⟩),
  (sclHH3 [91,46,1,28,16], ⟨0, 0, [(1,-1),(28,1),(46,1),(91,1)]⟩),
  (sclHH3 [128,1,12,-37], ⟨37, 1, [(1,-1),(12,-1),(128,1)]⟩),
  (sclHH3 [78,1,-19], ⟨19, 1, [(1,1),(78,-1)]⟩),
  (sclHH3 [46,25,16,12], ⟨0, 0, [(25,-1),(46,1)]⟩),
  (sclHH3 [-74,46,1,21], ⟨74, 1, [(1,-1),(21,1),(46,1)]⟩),
  (sclHH3 [139,1,30,16,12], ⟨0, 0, [(1,1),(12,1),(16,1),(30,1),(139,-1)]⟩),
  (sclHH3 [84,1,34,21,12], ⟨0, 0, [(12,1),(21,-1),(34,-1),(84,1)]⟩),
  (sclHH3 [91,1,34,30,16], ⟨0, 0, [(1,-1),(30,1),(34,1),(91,1)]⟩),
  (sclHH3 [87,34,30,21,16], ⟨0, 0, [(30,1),(34,1),(87,1)]⟩),
  (sclHH3 [82,1,30,12], ⟨0, 0, [(30,1),(82,1)]⟩),
  (sclHH3 [88,1,30,12], ⟨0, 0, [(30,1),(88,-1)]⟩),
  (sclHH3 [89,1,34,12], ⟨0, 0, [(1,1),(34,-1),(89,-1)]⟩)
]
noncomputable def conflictTableC23 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [86,1,34,30,21,16], ⟨0, 0, [(1,-1),(30,1),(34,1),(86,1)]⟩),
  (sclHH3 [92,1,30,16,12,-150], ⟨150, 1, [(1,1),(12,2),(16,4),(30,1),(92,2)]⟩),
  (sclHH3 [92,1,30,16,12,-153], ⟨153, 1, [(1,1),(12,1),(16,2),(30,1),(92,1)]⟩),
  (sclHH3 [92,22,16], ⟨0, 0, [(16,-1),(22,1),(92,-1)]⟩),
  (sclHH3 [92,1,29,16,12,-139], ⟨139, 1, [(1,1),(12,1),(16,1),(29,1),(92,1)]⟩),
  (sclHH3 [139,1,29,16,12,-92], ⟨92, 1, [(1,-1),(12,-1),(16,-1),(29,-1),(139,1)]⟩),
  (sclHH3 [34,12,-45], ⟨45, 1, [(12,1),(34,-1)]⟩),
  (sclHH3 [29,16,-24], ⟨24, 1, [(16,1),(29,-1)]⟩),
  (sclHH3 [105,21,16,-92], ⟨92, 1, [(16,-1),(21,1),(105,1)]⟩),
  (sclHH3 [102,1,29,21,12], ⟨0, 0, [(21,-1),(29,1),(102,1)]⟩),
  (sclHH3 [82,1,34,22,16,12], ⟨0, 0, [(22,1),(34,-2),(82,1)]⟩),
  (sclHH3 [88,1,34,22,16,12], ⟨0, 0, [(16,-1),(22,1),(88,-1)]⟩),
  (sclHH3 [151,12,-152], ⟨152, 1, [(12,-1),(151,1)]⟩),
  (sclHH3 [74,49,21], ⟨0, 0, [(21,-1),(49,1),(74,1)]⟩),
  (sclHH3 [154,-7,30,16,12], ⟨7, 1, [(12,-1),(16,-1),(30,-1),(154,1)]⟩),
  (sclHH3 [82,139,16], ⟨0, 0, [(16,-1),(82,1),(139,1)]⟩)
]
noncomputable def conflictTableC24 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [88,139,16], ⟨0, 0, [(16,-3),(88,-3),(139,1)]⟩),
  (sclHH3 [-86,127,128,98,16], ⟨86, 1, [(16,-1),(98,1),(127,-1),(128,1)]⟩),
  (sclHH3 [51,1,21,-128], ⟨128, 1, [(1,1),(21,1),(51,1)]⟩),
  (sclHH3 [73,51,138,1,21,16,12,-169], ⟨169, 1, [(1,1),(12,1),(16,1),(21,1),(51,1),(73,1),(138,1)]⟩),
  (sclHH3 [73,51,138,1,21,16,12,-168], ⟨168, 1, [(1,1),(12,1),(16,1),(21,2),(51,1),(73,1),(138,1)]⟩),
  (sclHH3 [138,12,-137], ⟨137, 1, [(12,1),(138,1)]⟩),
  (sclHH3 [138,16,12,-136], ⟨136, 1, [(12,1),(16,1),(138,1)]⟩),
  (sclHH3 [77,1,-46], ⟨46, 1, [(1,1),(77,-1)]⟩),
  (sclHH3 [77,51,138,1,21,16,12,-149], ⟨149, 1, [(1,1),(12,1),(16,1),(21,1),(51,1),(77,-1),(138,1)]⟩),
  (sclHH3 [77,51,97,1,21,-138], ⟨138, 1, [(1,1),(21,3),(51,2),(77,-1),(97,1)]⟩),
  (sclHH3 [77,94], ⟨0, 0, [(77,1),(94,1)]⟩),
  (sclHH3 [77,99], ⟨0, 0, [(77,1),(99,-1)]⟩),
  (sclHH3 [77,51,100,1,21,12,-130], ⟨130, 1, [(1,1),(12,1),(21,2),(51,2),(77,-1),(100,1)]⟩),
  (sclHH3 [77,51,135,1,21,16,12,-100], ⟨100, 1, [(1,-2),(12,-1),(16,-1),(21,-3),(51,-3),(77,2),(135,1)]⟩),
  (sclHH3 [114,1,12,-100], ⟨100, 1, [(1,1),(12,-1),(114,1)]⟩),
  (sclHH3 [77,107,21,12], ⟨0, 0, [(21,-1),(77,1),(107,1)]⟩)
]
noncomputable def conflictTableC25 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [77,51,84,1,21,16,12,-135], ⟨135, 1, [(1,2),(12,1),(16,2),(21,3),(51,2),(77,-2),(84,-1)]⟩),
  (sclHH3 [51,87,96,1,21,16], ⟨0, 0, [(87,1),(96,-1)]⟩),
  (sclHH3 [77,83,16], ⟨0, 0, [(16,-1),(77,1),(83,1)]⟩),
  (sclHH3 [51,91,96,16], ⟨0, 0, [(51,1),(91,1),(96,-1)]⟩),
  (sclHH3 [77,89,21,16,-105], ⟨105, 1, [(16,1),(21,-1),(77,-1),(89,1)]⟩),
  (sclHH3 [51,109,21,16,12,-89], ⟨89, 1, [(12,-1),(16,-1),(21,2),(51,1),(109,1)]⟩),
  (sclHH3 [77,106,12], ⟨0, 0, [(77,1),(106,1)]⟩),
  (sclHH3 [51,108,86,21,16,12], ⟨0, 0, [(86,1),(108,-1)]⟩),
  (sclHH3 [113,86,21,16,12], ⟨0, 0, [(86,1),(113,-1)]⟩),
  (sclHH3 [112,51,86,21,16,12], ⟨0, 0, [(86,1),(112,-1)]⟩),
  (sclHH3 [-70,49,1,16], ⟨70, 1, [(1,1),(16,-1),(49,1)]⟩),
  (sclHH3 [51,-78,49,1,21], ⟨78, 1, [(1,1),(21,-1),(49,1),(51,-1)]⟩),
  (sclHH3 [107,21,12,-94], ⟨94, 1, [(12,1),(21,-1),(107,1)]⟩),
  (sclHH3 [111,21,12], ⟨0, 0, [(12,-1),(21,1),(111,1)]⟩),
  (sclHH3 [89,21,16,-96], ⟨96, 1, [(16,1),(21,-1),(89,1)]⟩),
  (sclHH3 [95,21,-99], ⟨99, 1, [(21,1),(95,-1)]⟩)
]
noncomputable def conflictTableC26 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [127,113,46,1,12], ⟨0, 0, [(1,1),(12,1),(46,-1),(113,-1),(127,-1)]⟩),
  (sclHH3 [127,131,-7,1,16,12], ⟨7, 1, [(1,-1),(12,-1),(16,-1),(127,-1),(131,1)]⟩),
  (sclHH3 [127,92,1,16,12,-131], ⟨131, 1, [(1,1),(12,1),(16,2),(92,1),(127,1)]⟩),
  (sclHH3 [127,-51,21], ⟨51, 1, [(21,-1),(127,1)]⟩),
  (sclHH3 [139,1,-140], ⟨140, 1, [(1,-1),(139,1)]⟩),
  (sclHH3 [85,140,41,1,22,21], ⟨0, 0, [(21,-1),(22,1),(41,-1),(85,-1),(140,1)]⟩),
  (sclHH3 [112,140,41,1,22,16,12], ⟨0, 0, [(16,1),(22,1),(41,-1),(112,-1),(140,1)]⟩),
  (sclHH3 [106,140,41,1,22,16,12], ⟨0, 0, [(16,1),(22,1),(41,-1),(106,1),(140,1)]⟩),
  (sclHH3 [108,140,41,1,22,21,16,12], ⟨0, 0, [(16,1),(21,-1),(22,1),(41,-1),(108,-1),(140,1)]⟩),
  (sclHH3 [110,41,22,21,16,12], ⟨0, 0, [(12,1),(21,-1),(22,1),(41,-1),(110,-1)]⟩),
  (sclHH3 [109,41,1,22,21,16,12], ⟨0, 0, [(16,1),(21,-1),(22,1),(41,-1),(109,-1)]⟩),
  (sclHH3 [106,140,41,1,28,16,12], ⟨0, 0, [(16,1),(28,-1),(41,-1),(106,1),(140,1)]⟩),
  (sclHH3 [140,41,1,28,21,12,-168], ⟨168, 1, [(1,1),(12,1),(21,1),(28,-1),(41,1),(140,3)]⟩),
  (sclHH3 [140,41,1,28,12,-169], ⟨169, 1, [(1,1),(12,1),(28,-1),(41,1),(140,3)]⟩),
  (sclHH3 [99,41,1,22,16], ⟨0, 0, [(22,1),(41,-1),(99,-1)]⟩),
  (sclHH3 [102,1,22,21], ⟨0, 0, [(21,-1),(22,1),(102,1)]⟩)
]
noncomputable def conflictTableC27 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [86,41,1,30,21,16,12], ⟨0, 0, [(1,-1),(30,1),(41,1),(86,1)]⟩),
  (sclHH3 [98,41,30,21,12], ⟨0, 0, [(30,1),(41,1),(98,1)]⟩),
  (sclHH3 [85,99,21,16], ⟨0, 0, [(85,1),(99,-1)]⟩),
  (sclHH3 [87,41,30,21,16,12], ⟨0, 0, [(30,1),(41,1),(87,1)]⟩),
  (sclHH3 [92,-59,1,28,12], ⟨59, 1, [(1,1),(12,-1),(28,1),(92,1)]⟩),
  (sclHH3 [91,41,1,-28], ⟨28, 1, [(1,1),(41,-1),(91,-1)]⟩),
  (sclHH3 [101,41,16,-28], ⟨28, 1, [(16,1),(41,-1),(101,-1)]⟩),
  (sclHH3 [73,43,1,21,16], ⟨0, 0, [(43,1),(73,1)]⟩),
  (sclHH3 [127,137,46,16,-149], ⟨149, 1, [(16,1),(46,1),(127,1),(137,1)]⟩),
  (sclHH3 [141,1,28,-159], ⟨159, 1, [(1,1),(28,-1),(141,1)]⟩),
  (sclHH3 [74,1,34,21,16], ⟨0, 0, [(16,1),(21,-1),(34,-1),(74,1)]⟩),
  (sclHH3 [128,102,21], ⟨0, 0, [(21,-1),(102,1)]⟩),
  (sclHH3 [128,-7,1,28], ⟨7, 1, [(1,-1),(28,-1),(128,1)]⟩),
  (sclHH3 [128,1,31,16], ⟨0, 0, [(1,1),(16,1),(31,1),(128,-1)]⟩),
  (sclHH3 [49,25,16], ⟨0, 0, [(16,1),(25,-1),(49,-1)]⟩),
  (sclHH3 [49,31,16], ⟨0, 0, [(31,1),(49,-1)]⟩)
]
noncomputable def conflictTableC28 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [-44,127,16], ⟨44, 1, [(16,-1),(127,1)]⟩),
  (sclHH3 [46,31,16,12], ⟨0, 0, [(31,1),(46,1)]⟩),
  (sclHH3 [44,16,12,-37], ⟨37, 1, [(12,-1),(16,1),(44,1)]⟩),
  (sclHH3 [51,21,12,-37], ⟨37, 1, [(12,-1),(21,1),(51,1)]⟩),
  (sclHH3 [51,30,21,16], ⟨0, 0, [(16,1),(21,-1),(30,1),(51,-1)]⟩),
  (sclHH3 [44,31], ⟨0, 0, [(31,1),(44,-1)]⟩),
  (sclHH3 [47,25,21,16], ⟨0, 0, [(16,1),(21,-1),(25,-1),(47,1)]⟩),
  (sclHH3 [44,27,21], ⟨0, 0, [(27,1),(44,-1)]⟩),
  (sclHH3 [44,26,21], ⟨0, 0, [(21,1),(26,-1),(44,-1)]⟩),
  (sclHH3 [70,115,139,16,12], ⟨0, 0, [(12,-1),(16,-1),(70,-1),(115,1),(139,1)]⟩),
  (sclHH3 [127,115,-47,21,12], ⟨47, 1, [(12,1),(21,1),(115,-1),(127,-1)]⟩),
  (sclHH3 [49,16,-41], ⟨41, 1, [(16,1),(49,-1)]⟩),
  (sclHH3 [126,47,17], ⟨0, 0, [(17,-1),(47,1),(126,1)]⟩),
  (sclHH3 [51,26,12], ⟨0, 0, [(12,1),(26,-1),(51,-1)]⟩),
  (sclHH3 [69,59], ⟨0, 0, [(59,1),(69,-1)]⟩),
  (sclHH3 [64,33], ⟨0, 0, [(33,-1),(64,1)]⟩)
]
noncomputable def conflictTableC29 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [49,27,21], ⟨0, 0, [(27,1),(49,-1)]⟩),
  (sclHH3 [49,26,21], ⟨0, 0, [(21,1),(26,-1),(49,-1)]⟩),
  (sclHH3 [125,21,12], ⟨0, 0, [(12,1),(21,-1),(125,-1)]⟩),
  (sclHH3 [124,40,37,21,12], ⟨0, 0, [(21,-1),(40,1),(124,-1)]⟩),
  (sclHH3 [76,55,-33], ⟨33, 1, [(55,1),(76,1)]⟩),
  (sclHH3 [48,37,21,12], ⟨0, 0, [(12,-1),(21,1),(37,-1),(48,1)]⟩),
  (sclHH3 [105,47,33,22,21,17,12], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  (sclHH3 [47,38,21,17,12], ⟨0, 0, [(12,1),(17,-1),(21,-1),(38,1),(47,1)]⟩),
  (sclHH3 [159,33,21,123], ⟨0, 0, [(21,-1),(33,1),(123,-1)]⟩),
  (sclHH3 [122,159,47,33,21,17,12], ⟨0, 0, [(12,1),(21,-1),(122,-1)]⟩),
  (sclHH3 [121,159,47,33,21,17,12], ⟨0, 0, [(12,2),(21,-2),(121,2),(159,-1)]⟩),
  (sclHH3 [87,98,47,33,21,17,12], ⟨0, 0, [(87,1),(98,-1)]⟩),
  (sclHH3 [83,160,17], ⟨0, 0, [(17,-5),(83,2),(160,1)]⟩),
  (sclHH3 [105,92,47,33,21,17,12], ⟨0, 0, [(17,-1),(21,1),(92,-1),(105,1)]⟩),
  (sclHH3 [128,44,37,22,12,-136], ⟨136, 1, [(12,3),(22,1),(37,2),(44,-1),(128,1)]⟩),
  (sclHH3 [44,37,12,-16], ⟨16, 1, [(12,1),(37,1),(44,-1)]⟩)
]
noncomputable def conflictTableC30 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [75,65,1,33,29,21,12,123], ⟨0, 0, [(21,-1),(29,1),(33,1),(123,-1)]⟩),
  (sclHH3 [75,124,65,33,29,21,12], ⟨0, 0, [(21,-1),(29,1),(33,1),(124,-1)]⟩),
  (sclHH3 [75,65,122,1,33,29,21,12], ⟨0, 0, [(21,-1),(29,2),(33,1),(122,-1)]⟩),
  (sclHH3 [75,121,65,1,33,29,21,12], ⟨0, 0, [(21,-1),(29,2),(33,1),(121,1)]⟩),
  (sclHH3 [75,105,65,33,23], ⟨0, 0, [(23,1),(33,-1),(65,1),(75,1),(105,-1)]⟩),
  (sclHH3 [75,-49,1,21], ⟨49, 1, [(1,-1),(21,1),(75,1)]⟩),
  (sclHH3 [74,98,1,23,12], ⟨0, 0, [(23,-1),(74,1),(98,1)]⟩),
  (sclHH3 [40,36,21,12], ⟨0, 0, [(36,1),(40,1)]⟩),
  (sclHH3 [40,25], ⟨0, 0, [(25,-1),(40,1)]⟩),
  (sclHH3 [46,34], ⟨0, 0, [(34,-1),(46,1)]⟩),
  (sclHH3 [85,49,1,33,22,21,12], ⟨0, 0, [(1,1),(21,-1),(22,1),(33,-1),(49,1),(85,-1)]⟩),
  (sclHH3 [105,65,49,1,33,22,21,12], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  (sclHH3 [72,105,49,1,33,28,21,12], ⟨0, 0, [(1,-1),(21,1),(28,1),(49,-1),(72,1),(105,1)]⟩),
  (sclHH3 [66,49,1,33,21,-37], ⟨37, 1, [(1,1),(21,-1),(33,-1),(49,1),(66,1)]⟩),
  (sclHH3 [126,-70,49,1,21], ⟨70, 1, [(1,1),(21,-1),(49,1),(126,-1)]⟩),
  (sclHH3 [74,1,21,-46], ⟨46, 1, [(1,1),(21,-1),(74,1)]⟩)
]
noncomputable def conflictTableC31 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [-44,126,128,1,21], ⟨44, 1, [(1,-1),(21,-1),(126,-1),(128,1)]⟩),
  (sclHH3 [81,1,-21], ⟨21, 1, [(1,1),(81,-1)]⟩),
  (sclHH3 [51,127,-21], ⟨21, 1, [(51,-1),(127,1)]⟩),
  (sclHH3 [51,118,28,12], ⟨0, 0, [(28,-1),(51,1),(118,-1)]⟩),
  (sclHH3 [49,38,17,12], ⟨0, 0, [(12,1),(17,-1),(38,1),(49,-1)]⟩),
  (sclHH3 [77,34,12], ⟨0, 0, [(12,1),(34,-1),(77,-1)]⟩),
  (sclHH3 [118,50,22,12], ⟨0, 0, [(22,1),(50,-1),(118,-1)]⟩),
  (sclHH3 [96,50,49,22], ⟨0, 0, [(22,1),(49,1),(50,-1),(96,-1)]⟩),
  (sclHH3 [95,50,49,22], ⟨0, 0, [(22,1),(49,1),(50,-1),(95,1)]⟩),
  (sclHH3 [60,83,12], ⟨0, 0, [(60,1),(83,1)]⟩),
  (sclHH3 [90,33,22,12], ⟨0, 0, [(22,1),(33,-1),(90,-1)]⟩),
  (sclHH3 [114,46,22,12], ⟨0, 0, [(22,1),(46,-1),(114,-1)]⟩),
  (sclHH3 [127,26,16,12], ⟨0, 0, [(12,1),(16,1),(26,-1),(127,-1)]⟩),
  (sclHH3 [33,26], ⟨0, 0, [(26,-1),(33,1)]⟩),
  (sclHH3 [51,47,41,38,12], ⟨0, 0, [(38,1),(41,1),(47,-1),(51,-1)]⟩),
  (sclHH3 [51,27,12], ⟨0, 0, [(27,1),(51,-1)]⟩)
]
noncomputable def conflictTableC32 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [49,25,12], ⟨0, 0, [(12,1),(25,-1),(49,-1)]⟩),
  (sclHH3 [106,49,1,33,28,17,12], ⟨0, 0, [(1,1),(12,1),(17,-3),(106,1)]⟩),
  (sclHH3 [51,117,49,1,33,28,17,12], ⟨0, 0, [(1,1),(12,1),(17,-2),(51,1),(117,-1)]⟩),
  (sclHH3 [51,117,47,1,34,28,16,12], ⟨0, 0, [(12,1),(28,-1),(34,-1),(51,1),(117,-1)]⟩),
  (sclHH3 [51,47,1,34,16,12,-139], ⟨139, 1, [(1,1),(12,1),(16,1),(34,-1),(47,1),(51,1)]⟩),
  (sclHH3 [51,117,140,1,23], ⟨0, 0, [(23,1),(51,1),(117,-1),(140,1)]⟩),
  (sclHH3 [77,45], ⟨0, 0, [(45,1),(77,-1)]⟩),
  (sclHH3 [85,96,16], ⟨0, 0, [(85,1),(96,-1)]⟩),
  (sclHH3 [79,126,128,16], ⟨0, 0, [(16,-1),(79,1),(126,1)]⟩),
  (sclHH3 [101,45,28,16], ⟨0, 0, [(28,-1),(45,1),(101,-1)]⟩),
  (sclHH3 [96,50,45,1,28,16], ⟨0, 0, [(16,1),(28,-1),(45,1),(50,-1),(96,-1)]⟩),
  (sclHH3 [93,45,22], ⟨0, 0, [(22,1),(45,1),(93,-1)]⟩),
  (sclHH3 [85,50,45,1,22], ⟨0, 0, [(22,1),(45,1),(50,-1),(85,-1)]⟩),
  (sclHH3 [84,50,45,1,22], ⟨0, 0, [(22,1),(45,1),(50,-1),(84,1)]⟩),
  (sclHH3 [79,125,128,16,12], ⟨0, 0, [(12,-2),(16,-2),(79,2),(125,2),(128,1)]⟩),
  (sclHH3 [80,93,97,140,16], ⟨0, 0, [(16,-1),(80,-1),(93,-1),(97,1),(140,1)]⟩)
]
noncomputable def conflictTableC33 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [85,97,140,16], ⟨0, 0, [(16,-1),(85,-1),(97,1),(140,1)]⟩),
  (sclHH3 [85,98,139,16], ⟨0, 0, [(16,-3),(85,-3),(98,3),(139,1)]⟩),
  (sclHH3 [80,93,98,139,16], ⟨0, 0, [(16,-1),(80,-1),(93,-1),(98,1),(139,1)]⟩),
  (sclHH3 [-91,84,50], ⟨91, 1, [(50,1),(84,-1)]⟩),
  (sclHH3 [128,1,22,12,-137], ⟨137, 1, [(1,-1),(12,1),(22,1),(128,2)]⟩),
  (sclHH3 [128,1,22,-138], ⟨138, 1, [(1,-1),(22,1),(128,2)]⟩),
  (sclHH3 [128,1,-127], ⟨127, 1, [(1,-1),(128,1)]⟩),
  (sclHH3 [80,102], ⟨0, 0, [(80,1),(102,1)]⟩),
  (sclHH3 [80,103], ⟨0, 0, [(80,1),(103,-1)]⟩),
  (sclHH3 [80,116,22,12], ⟨0, 0, [(22,1),(80,1),(116,1)]⟩),
  (sclHH3 [140,1,23,-151], ⟨151, 1, [(1,1),(23,1),(140,2)]⟩),
  (sclHH3 [47,36], ⟨0, 0, [(36,1),(47,1)]⟩),
  (sclHH3 [127,136,50,46,-168], ⟨168, 1, [(46,1),(50,1),(127,2),(136,1)]⟩),
  (sclHH3 [46,39], ⟨0, 0, [(39,1),(46,1)]⟩),
  (sclHH3 [51,47,34,30], ⟨0, 0, [(30,1),(34,1),(47,-1),(51,-1)]⟩),
  (sclHH3 [80,127,-50,128], ⟨50, 1, [(80,-1),(127,-1),(128,1)]⟩)
]
noncomputable def conflictTableC34 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [46,26,16,12], ⟨0, 0, [(26,-1),(46,1)]⟩),
  (sclHH3 [108,139,50,46,38,22,16], ⟨0, 0, [(16,-1),(22,2),(38,-1),(46,-2),(50,-2),(108,-2),(139,1)]⟩),
  (sclHH3 [111,50,46,38,16,12], ⟨0, 0, [(12,-1),(46,1),(50,1),(111,1)]⟩),
  (sclHH3 [110,50,46,38,22,16], ⟨0, 0, [(22,-1),(38,1),(46,1),(50,1),(110,1)]⟩),
  (sclHH3 [109,139,50,46,38,22,16,12], ⟨0, 0, [(12,1),(16,1),(22,-1),(38,2),(46,1),(50,1),(109,1),(139,-1)]⟩),
  (sclHH3 [113,139,46,38,22,16], ⟨0, 0, [(22,1),(46,-1),(113,-1)]⟩),
  (sclHH3 [112,139,46,22,12], ⟨0, 0, [(22,1),(46,-1),(112,-1),(139,1)]⟩),
  (sclHH3 [107,139,50,46,38,22,16], ⟨0, 0, [(22,1),(46,-1),(50,-1),(107,1)]⟩),
  (sclHH3 [86,139,50,46,38,28,16,12], ⟨0, 0, [(16,1),(28,1),(38,2),(46,1),(50,1),(86,1),(139,-1)]⟩),
  (sclHH3 [93,46,28,16], ⟨0, 0, [(28,1),(46,1),(93,1)]⟩),
  (sclHH3 [89,139,46,28,16], ⟨0, 0, [(16,-1),(28,-1),(46,-1),(89,-1),(139,1)]⟩),
  (sclHH3 [87,50,46,38,28,16,12], ⟨0, 0, [(28,1),(38,1),(46,1),(50,1),(87,1)]⟩),
  (sclHH3 [105,49,44,22,21,17], ⟨0, 0, [(21,-1),(22,1),(105,-1)]⟩),
  (sclHH3 [87,49,44,22,21,17], ⟨0, 0, [(21,1),(22,-1),(44,-1),(87,1)]⟩),
  (sclHH3 [93,49,44,22,17], ⟨0, 0, [(17,-1),(22,1),(93,-1)]⟩),
  (sclHH3 [105,49,44,28,21,17], ⟨0, 0, [(17,-1),(21,1),(28,1),(44,-1),(105,1)]⟩)
]
noncomputable def conflictTableC35 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [115,49,44,17,12], ⟨0, 0, [(12,1),(17,-1),(115,-1)]⟩),
  (sclHH3 [124,49,44,33,21,17], ⟨0, 0, [(21,-1),(33,1),(124,-1)]⟩),
  (sclHH3 [48,45,21,17], ⟨0, 0, [(17,-1),(21,1),(45,-1),(48,1)]⟩),
  (sclHH3 [48,44,21,17], ⟨0, 0, [(17,-1),(21,1),(44,-1),(48,1)]⟩),
  (sclHH3 [51,36], ⟨0, 0, [(36,1),(51,-1)]⟩),
  (sclHH3 [80,36], ⟨0, 0, [(36,1),(80,-1)]⟩),
  (sclHH3 [73,48,21], ⟨0, 0, [(48,1),(73,1)]⟩),
  (sclHH3 [50,35], ⟨0, 0, [(35,-1),(50,1)]⟩),
  (sclHH3 [50,36], ⟨0, 0, [(36,1),(50,1)]⟩),
  (sclHH3 [44,28,-92], ⟨92, 1, [(28,-1),(44,1)]⟩),
  (sclHH3 [46,35], ⟨0, 0, [(35,-1),(46,1)]⟩),
  (sclHH3 [74,50,41,1,16,-128], ⟨128, 1, [(1,2),(16,1),(41,-1),(50,-1),(74,1)]⟩),
  (sclHH3 [113,139,41,38,28], ⟨0, 0, [(28,-1),(38,-1),(41,-1),(113,-1),(139,1)]⟩),
  (sclHH3 [109,139,140,50,41,38,28], ⟨0, 0, [(28,1),(38,1),(41,1),(50,1),(109,1),(139,-1),(140,1)]⟩),
  (sclHH3 [112,139,140,41,38,28], ⟨0, 0, [(28,-1),(38,-1),(41,-1),(112,-1),(140,2)]⟩),
  (sclHH3 [110,50,41,38,28], ⟨0, 0, [(28,1),(38,1),(41,1),(50,1),(110,1)]⟩)
]
noncomputable def conflictTableC36 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [111,140,50,41,38], ⟨0, 0, [(38,1),(41,1),(50,1),(111,1),(140,1)]⟩),
  (sclHH3 [66,47,1,17], ⟨0, 0, [(1,1),(17,-1),(47,-1),(66,1)]⟩),
  (sclHH3 [74,65,50,33,12], ⟨0, 0, [(33,-1),(50,1),(65,1),(74,-1)]⟩),
  (sclHH3 [70,1,33,12,-19], ⟨19, 1, [(1,1),(12,1),(33,-1),(70,-1)]⟩),
  (sclHH3 [72,46,1,33,12], ⟨0, 0, [(1,-1),(46,1),(72,1)]⟩),
  (sclHH3 [65,46,1,33,12,-127], ⟨127, 1, [(1,1),(12,1),(33,-1),(46,-1),(65,1)]⟩),
  (sclHH3 [68,50,46,1,33,12], ⟨0, 0, [(1,-1),(46,1),(50,1),(68,1)]⟩),
  (sclHH3 [66,50,46,1,33,12], ⟨0, 0, [(1,-1),(46,1),(50,1),(66,-1)]⟩),
  (sclHH3 [108,50,49,1,28,12], ⟨0, 0, [(12,1),(28,-1),(49,1),(50,-1),(108,-1)]⟩),
  (sclHH3 [109,50,49,1,33,28,17,12], ⟨0, 0, [(1,1),(12,1),(17,-1),(28,-1),(50,-1),(109,-1)]⟩),
  (sclHH3 [112,49,1,33,28,17,12], ⟨0, 0, [(1,1),(12,1),(17,-2),(112,-1)]⟩),
  (sclHH3 [107,50,49,1,28,12], ⟨0, 0, [(28,-1),(49,1),(50,-1),(107,1)]⟩),
  (sclHH3 [110,50,49,33,28,17,12], ⟨0, 0, [(12,-1),(28,1),(50,1),(110,1)]⟩),
  (sclHH3 [111,50,33,17], ⟨0, 0, [(33,-1),(50,1),(111,1)]⟩),
  (sclHH3 [40,26,12], ⟨0, 0, [(26,-1),(40,1)]⟩),
  (sclHH3 [98,50,49,44,22,17], ⟨0, 0, [(22,-1),(50,1),(98,1)]⟩)
]
noncomputable def conflictTableC37 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [85,50,49,44,1,22,17], ⟨0, 0, [(1,1),(17,-1),(22,1),(50,-1),(85,-1)]⟩),
  (sclHH3 [83,140,49,1,22,16], ⟨0, 0, [(16,-1),(22,1),(49,1),(83,1),(140,1)]⟩),
  (sclHH3 [89,140,49,1,22,16], ⟨0, 0, [(16,-1),(22,1),(49,1),(89,-1),(140,1)]⟩),
  (sclHH3 [86,140,50,49,1,22,16], ⟨0, 0, [(1,-1),(22,-1),(49,-1),(50,1),(86,1),(140,1)]⟩),
  (sclHH3 [79,122,128,136], ⟨0, 0, [(79,-1),(122,-1),(128,-1),(136,1)]⟩),
  (sclHH3 [104,85,46,16], ⟨0, 0, [(46,1),(85,1),(104,-1)]⟩),
  (sclHH3 [80,127,104,128,12,-130], ⟨130, 1, [(12,1),(80,-1),(104,1),(127,1),(128,1)]⟩),
  (sclHH3 [50,49,27,16], ⟨0, 0, [(27,1),(50,1)]⟩),
  (sclHH3 [46,27,16], ⟨0, 0, [(27,1),(46,1)]⟩),
  (sclHH3 [70,74,80,1,16,-127], ⟨127, 1, [(1,-1),(16,1),(70,1),(74,1),(80,1)]⟩),
  (sclHH3 [49,48], ⟨0, 0, [(48,1),(49,-1)]⟩),
  (sclHH3 [73,18], ⟨0, 0, [(18,-1),(73,1)]⟩),
  (sclHH3 [45,27], ⟨0, 0, [(27,1),(45,-1)]⟩),
  (sclHH3 [127,119,137,50,1], ⟨0, 0, [(1,-1),(50,-1),(119,-1),(127,-2),(137,1)]⟩),
  (sclHH3 [102,97,49], ⟨0, 0, [(97,1),(102,1)]⟩),
  (sclHH3 [73,56,21,12], ⟨0, 0, [(56,1),(73,1)]⟩)
]
noncomputable def conflictTableC38 : List (ClauseHH3 × ConflictHH3) := [
  (sclHH3 [74,79], ⟨0, 0, [(74,-1),(79,1)]⟩),
  (sclHH3 [74,86,22,16], ⟨0, 0, [(22,-1),(74,1),(86,1)]⟩),
  (sclHH3 [74,87,1,22,16], ⟨0, 0, [(22,-1),(74,1),(87,1)]⟩),
  (sclHH3 [80,95,45,28,16], ⟨0, 0, [(28,-1),(45,1),(80,1),(95,1)]⟩),
  (sclHH3 [74,80,99,45,1,28,16], ⟨0, 0, [(1,1),(74,-1),(80,-1),(99,-1)]⟩),
  (sclHH3 [74,80,94,45,1,28,16], ⟨0, 0, [(28,-1),(45,2),(94,1)]⟩),
  (sclHH3 [100,45,1,28,16], ⟨0, 0, [(28,-1),(45,1),(100,-1)]⟩)
]
noncomputable def conflictTable : List (ClauseHH3 × ConflictHH3) := [conflictTableC0,conflictTableC1,conflictTableC2,conflictTableC3,conflictTableC4,conflictTableC5,conflictTableC6,conflictTableC7,conflictTableC8,conflictTableC9,conflictTableC10,conflictTableC11,conflictTableC12,conflictTableC13,conflictTableC14,conflictTableC15,conflictTableC16,conflictTableC17,conflictTableC18,conflictTableC19,conflictTableC20,conflictTableC21,conflictTableC22,conflictTableC23,conflictTableC24,conflictTableC25,conflictTableC26,conflictTableC27,conflictTableC28,conflictTableC29,conflictTableC30,conflictTableC31,conflictTableC32,conflictTableC33,conflictTableC34,conflictTableC35,conflictTableC36,conflictTableC37,conflictTableC38].flatten
noncomputable def traceTableC0 : List StepHH3 := [
  (sclHH3 [-8],[161,165]),
  (sclHH3 [-32],[161,167]),
  (sclHH3 [-33,-16,128],[159,161,168]),
  (sclHH3 [59,-33],[159,169]),
  (sclHH3 [-33,-16,127],[161,170]),
  (sclHH3 [60,-34],[159,173]),
  (sclHH3 [67,-34,-21],[159,161,174]),
  (sclHH3 [-37,128],[159,161,175]),
  (sclHH3 [-23,28],[161,176]),
  (sclHH3 [-37,-28],[160,161,178]),
  (sclHH3 [-38,-16,139],[159,161,180]),
  (sclHH3 [75,-47],[159,181]),
  (sclHH3 [-9],[161,182]),
  (sclHH3 [-128,-130,23],[159,183]),
  (sclHH3 [71,-16],[159,184]),
  (sclHH3 [44,-128,-16],[159,185]),
  (sclHH3 [61],[159,161,193]),
  (sclHH3 [-75,47],[159,195]),
  (sclHH3 [77,-46],[159,196]),
  (sclHH3 [-81,-18],[159,203]),
  (sclHH3 [-76,-140,-50,-49],[159,206]),
  (sclHH3 [-49,-36,-16],[161,208]),
  (sclHH3 [-46,-36,-16],[161,209]),
  (sclHH3 [-49,-35,-16],[161,210]),
  (sclHH3 [-67,-41],[159,214]),
  (sclHH3 [66,-47,-16],[159,215]),
  (sclHH3 [-45,34],[161,217]),
  (sclHH3 [-115,-140,-46],[161,219])
]
noncomputable def traceTableC1 : List StepHH3 := [
  (sclHH3 [-42,-21,34],[161,220]),
  (sclHH3 [-105,-50,-29],[161,223]),
  (sclHH3 [-104,-50,-29],[794,224]),
  (sclHH3 [-75,-50],[794,161,227]),
  (sclHH3 [-76,-127,-50],[794,161,228]),
  (sclHH3 [-74,-50,-17],[794,161,229]),
  (sclHH3 [-127,37],[161,234]),
  (sclHH3 [-11],[161,237]),
  (sclHH3 [-76,-50,-44,-17],[159,245]),
  (sclHH3 [-13],[794,159,246]),
  (sclHH3 [-10],[161,247]),
  (sclHH3 [224],[816,160,778,790,813,6]),
  (sclHH3 [-76,-18],[159,253]),
  (sclHH3 [-44,-35],[161,260]),
  (sclHH3 [-44,-24],[161,262]),
  (sclHH3 [-44,-34],[161,263]),
  (sclHH3 [-80,-18],[159,266]),
  (sclHH3 [-49,-37,-17],[815,285]),
  (sclHH3 [-51,-49,-20,160],[159,307]),
  (sclHH3 [-51,67,-17],[159,308]),
  (sclHH3 [-94,-49],[159,309]),
  (sclHH3 [-91,-17],[159,311]),
  (sclHH3 [-127,-102,-21],[159,312]),
  (sclHH3 [-105,-97,-17],[159,313]),
  (sclHH3 [-51,-103],[159,319]),
  (sclHH3 [-127,128],[159,320]),
  (sclHH3 [-51,-127,-101,97],[159,321]),
  (sclHH3 [-95,-28,-20],[159,323])
]
noncomputable def traceTableC2 : List StepHH3 := [
  (sclHH3 [72,-17],[159,324]),
  (sclHH3 [-66,-46,-21],[159,329]),
  (sclHH3 [-70,-46],[159,330]),
  (sclHH3 [-68,-21],[159,332]),
  (sclHH3 [-77,-41],[159,333]),
  (sclHH3 [-73,-45],[159,334]),
  (sclHH3 [-73,-42,-21],[159,335]),
  (sclHH3 [-73,-41],[159,336]),
  (sclHH3 [-72,-74,-50,-49,-44],[159,337]),
  (sclHH3 [-68,-50,-49,-44],[159,338]),
  (sclHH3 [-80,-48],[159,340]),
  (sclHH3 [-79,-48],[159,341]),
  (sclHH3 [-77,-17],[159,342]),
  (sclHH3 [-80,-42,-17],[159,343]),
  (sclHH3 [-79,-42,-17],[159,344]),
  (sclHH3 [-89,-47,-44,-22,-21],[159,345]),
  (sclHH3 [-83,-47,-44,-22,-21],[159,346]),
  (sclHH3 [-72,-91,-47,-44,-22,-21],[159,347]),
  (sclHH3 [-72,-105,-85,-47,-44,-21],[159,348]),
  (sclHH3 [-72,-102,-85],[159,349]),
  (sclHH3 [-72,-101,-87,-47,-44,-21],[159,350]),
  (sclHH3 [-72,-87,-100,-47,-44,-21],[159,351]),
  (sclHH3 [-72,-87,-99,-47,-21],[159,352]),
  (sclHH3 [-88,-44],[159,353]),
  (sclHH3 [-72,-89,-47,-44,-21],[159,354]),
  (sclHH3 [-82,-44],[159,355]),
  (sclHH3 [-72,-84,-47,-44,-21],[159,356]),
  (sclHH3 [-72,-86,-100,-47,-44,-21],[159,357])
]
noncomputable def traceTableC3 : List StepHH3 := [
  (sclHH3 [-72,-86,-98,-47,-44,-21],[159,358]),
  (sclHH3 [-72,-90,-47,-44,-21],[159,359]),
  (sclHH3 [-72,-102,-92,-47],[159,360]),
  (sclHH3 [-72,-93,-22],[159,363]),
  (sclHH3 [-96,-47],[159,366]),
  (sclHH3 [-141,160],[159,367]),
  (sclHH3 [-95,-47],[159,368]),
  (sclHH3 [-47,-44,-21,-17,160],[159,369]),
  (sclHH3 [-103,-21],[159,370]),
  (sclHH3 [-96,-48],[159,371]),
  (sclHH3 [-95,-48],[159,372]),
  (sclHH3 [86,-42,-28],[159,374]),
  (sclHH3 [-97,-20],[159,377]),
  (sclHH3 [-91,-34,-22],[794,385]),
  (sclHH3 [-44,-36],[161,390]),
  (sclHH3 [-28,23],[161,391]),
  (sclHH3 [-51,-90,-49,-20,-17],[794,161,393]),
  (sclHH3 [-51,-84,-17],[794,161,394]),
  (sclHH3 [-51,-100,-49,-20],[794,161,395]),
  (sclHH3 [-51,-95,-49,-20],[794,161,397]),
  (sclHH3 [-51,-117,-86,-49,-20,-17],[161,399]),
  (sclHH3 [-86,-118,-17],[161,400]),
  (sclHH3 [-116,-51],[794,161,401]),
  (sclHH3 [-51,-117,-92,-49,-20,-17],[794,161,402]),
  (sclHH3 [-99,-93,-49,-17],[794,161,403]),
  (sclHH3 [-51,-49,-28,-20,-17,177],[794,161,404]),
  (sclHH3 [-51,-49,-28,-20,-17,175],[794,161,405]),
  (sclHH3 [-51,-49,-28,-20,178],[794,161,406])
]
noncomputable def traceTableC4 : List StepHH3 := [
  (sclHH3 [-51,-49,-28,-20,-17,176],[794,161,407]),
  (sclHH3 [-51,-24,-20,-17],[161,408]),
  (sclHH3 [-51,-49,-29,-20],[161,409]),
  (sclHH3 [-51,-119,-49,-20],[161,410]),
  (sclHH3 [-51,-118,-49,-20],[161,411]),
  (sclHH3 [-51,-117,-49,-28,-20],[161,412]),
  (sclHH3 [-48,-30,-20],[161,414]),
  (sclHH3 [-105,-119],[161,415]),
  (sclHH3 [-102,-24,-20,-17],[159,161,419]),
  (sclHH3 [-116,-86,-17],[161,420]),
  (sclHH3 [-120,-20],[161,421]),
  (sclHH3 [-95,-22,-20],[159,422]),
  (sclHH3 [-99,-33,-22,-17],[159,161,423]),
  (sclHH3 [-94,-33,-28,-17],[159,161,424]),
  (sclHH3 [-100,-33,-28,-17],[159,161,425]),
  (sclHH3 [-99,-33,-28,-17],[159,161,426]),
  (sclHH3 [-117,-101,-33,-28,-20,-17],[159,161,427]),
  (sclHH3 [-71,-17],[159,428]),
  (sclHH3 [-160,141],[159,429]),
  (sclHH3 [-117,-141,-42,-23,-17],[159,430]),
  (sclHH3 [-51,-39,-20,-16],[161,435]),
  (sclHH3 [-44,-25],[161,443]),
  (sclHH3 [-49,-29,-20],[161,444]),
  (sclHH3 [-73,-34,-16],[161,445]),
  (sclHH3 [-51,-34,-20,-16],[161,446]),
  (sclHH3 [-51,-128,-20],[159,447]),
  (sclHH3 [-77,-20],[159,448]),
  (sclHH3 [-73,-20],[159,449])
]
noncomputable def traceTableC5 : List StepHH3 := [
  (sclHH3 [-41,-38,-20],[161,450]),
  (sclHH3 [-49,-30,-20,-16],[161,451]),
  (sclHH3 [-49,-26,-16],[161,452]),
  (sclHH3 [-81,-20],[159,457]),
  (sclHH3 [-104,-20],[159,461]),
  (sclHH3 [-102,-141,-20],[159,462]),
  (sclHH3 [-81,-50],[159,467]),
  (sclHH3 [-74,-50,-34,-30],[159,468]),
  (sclHH3 [67,-42],[159,469]),
  (sclHH3 [-67,42],[159,470]),
  (sclHH3 [-104,-21],[159,471]),
  (sclHH3 [-96,-42],[159,473]),
  (sclHH3 [-73,-17],[159,475]),
  (sclHH3 [55,-42],[159,161,476]),
  (sclHH3 [-105,-48,-31,-16],[161,477]),
  (sclHH3 [-33,-29,90],[159,478]),
  (sclHH3 [81,-21],[159,479]),
  (sclHH3 [-48,-29,97],[159,161,480]),
  (sclHH3 [-140,-23,-16,150],[159,482]),
  (sclHH3 [-153,154],[159,483]),
  (sclHH3 [-71,16],[159,485]),
  (sclHH3 [-74,-127,-136,148],[159,486]),
  (sclHH3 [-105,-118],[159,161,487]),
  (sclHH3 [-127,-105,-117],[159,161,488]),
  (sclHH3 [-116,-127,-105],[159,161,489]),
  (sclHH3 [-79,-124,-127,-136],[159,490]),
  (sclHH3 [-79,-127,-136,-123],[159,491]),
  (sclHH3 [-79,-121,-127,-136],[159,492])
]
noncomputable def traceTableC6 : List StepHH3 := [
  (sclHH3 [-101,-93,-33],[161,493]),
  (sclHH3 [-51,-127,-105,130],[159,161,494]),
  (sclHH3 [-110,-51,-127,-93,-16],[161,495]),
  (sclHH3 [-51,-102,-22],[159,496]),
  (sclHH3 [-51,-29,-21],[161,498]),
  (sclHH3 [-138,-140],[160,159,499]),
  (sclHH3 [-120,81],[159,161,500]),
  (sclHH3 [-140,-28,152],[159,501]),
  (sclHH3 [-102,-28,-21],[159,503]),
  (sclHH3 [-101,-34,-28],[161,504]),
  (sclHH3 [-85,-34,-21],[159,161,505]),
  (sclHH3 [-49,-36,-21],[161,506]),
  (sclHH3 [-127,71,-33],[159,161,507]),
  (sclHH3 [-128,-40,-21,-123],[161,508]),
  (sclHH3 [-121,-127,-128,-40,-21],[161,509]),
  (sclHH3 [-127,-122,-128,-40,-21],[161,510]),
  (sclHH3 [-92,-140,-16,138],[159,511]),
  (sclHH3 [-87,-97,-16],[159,512]),
  (sclHH3 [-86,-21,93],[159,513]),
  (sclHH3 [86,-93,-21],[159,514]),
  (sclHH3 [-59,33],[159,515]),
  (sclHH3 [-100,-41,-30],[159,161,516]),
  (sclHH3 [-44,-16,128],[159,517]),
  (sclHH3 [56,-43],[159,161,518]),
  (sclHH3 [-91,-46,-28,-16],[159,519]),
  (sclHH3 [-128,37],[159,161,520]),
  (sclHH3 [-78],[159,162,521]),
  (sclHH3 [-46,-25,-16],[161,522])
]
noncomputable def traceTableC7 : List StepHH3 := [
  (sclHH3 [74,-46,-21],[159,523]),
  (sclHH3 [-139,-30,-16],[159,161,524]),
  (sclHH3 [-84,-34,-21],[159,161,525]),
  (sclHH3 [-91,-34,-30,-16],[159,526]),
  (sclHH3 [-82,-30],[159,161,528]),
  (sclHH3 [-88,-30],[159,161,529]),
  (sclHH3 [-89,-34],[159,161,530]),
  (sclHH3 [-86,-34,-30,-21,-16],[159,531]),
  (sclHH3 [-92,-30,-16,150],[159,161,532]),
  (sclHH3 [-92,-30,-16,153],[159,161,533]),
  (sclHH3 [-92,-29,-16,139],[159,161,535]),
  (sclHH3 [-139,-29,-16,92],[159,161,536]),
  (sclHH3 [-34,45],[161,537]),
  (sclHH3 [-102,-29,-21],[159,161,540]),
  (sclHH3 [-82,-34,-22,-16],[159,161,541]),
  (sclHH3 [-88,-34,-22,-16],[159,161,542]),
  (sclHH3 [-151,152],[161,543]),
  (sclHH3 [-154,-30,-16],[160,161,545]),
  (sclHH3 [-51,-21,128],[159,549]),
  (sclHH3 [-73,-51,-138,-21,-16,169],[159,161,550]),
  (sclHH3 [-73,-51,-138,-21,-16,168],[159,161,551]),
  (sclHH3 [-138,137],[161,552]),
  (sclHH3 [-138,-16,136],[161,553]),
  (sclHH3 [-77,46],[159,554]),
  (sclHH3 [-77,-51,-138,-21,-16,149],[159,161,555]),
  (sclHH3 [-77,-51,-97,-21,138],[159,556]),
  (sclHH3 [-77,-51,-100,-21,130],[159,161,559]),
  (sclHH3 [-77,-51,-135,-21,-16,100],[159,161,560])
]
noncomputable def traceTableC8 : List StepHH3 := [
  (sclHH3 [-114,100],[159,161,561]),
  (sclHH3 [-77,-107,-21],[161,562]),
  (sclHH3 [-77,-51,-84,-21,-16,135],[159,161,563]),
  (sclHH3 [-51,-87,-96,-21,-16],[159,564]),
  (sclHH3 [-51,-109,-21,-16,89],[161,568]),
  (sclHH3 [-77,-106],[161,569]),
  (sclHH3 [-51,-108,-86,-21,-16],[161,570]),
  (sclHH3 [-113,-86,-21,-16],[161,571]),
  (sclHH3 [-112,-51,-86,-21,-16],[161,572]),
  (sclHH3 [70,-49,-16],[159,573]),
  (sclHH3 [-51,-49,-21],[972,159,574]),
  (sclHH3 [-107,-21,94],[161,575]),
  (sclHH3 [-111,-21],[161,576]),
  (sclHH3 [-127,-113,-46],[159,161,579]),
  (sclHH3 [-127,-131,-16],[160,159,161,580]),
  (sclHH3 [-127,-92,-16,131],[159,161,581]),
  (sclHH3 [-139,140],[159,583]),
  (sclHH3 [-85,-140,-41,-22,-21],[159,584]),
  (sclHH3 [-112,-140,-41,-22,-16],[159,161,585]),
  (sclHH3 [-106,-140,-41,-22,-16],[159,161,586]),
  (sclHH3 [-108,-140,-41,-22,-21,-16],[159,161,587]),
  (sclHH3 [-110,-41,-22,-21,-16],[161,588]),
  (sclHH3 [-109,-41,-22,-21,-16],[159,161,589]),
  (sclHH3 [-106,-140,-41,-28,-16],[159,161,590]),
  (sclHH3 [-140,-41,-28,-21,168],[159,161,591]),
  (sclHH3 [-140,-41,-28,169],[159,161,592]),
  (sclHH3 [-99,-41,-22,-16],[159,593]),
  (sclHH3 [-102,-22,-21],[159,594])
]
noncomputable def traceTableC9 : List StepHH3 := [
  (sclHH3 [-86,-41,-30,-21,-16],[159,161,595]),
  (sclHH3 [-98,-41,-30,-21],[161,596]),
  (sclHH3 [-87,-41,-30,-21,-16],[161,598]),
  (sclHH3 [-92,59,-28],[159,161,599]),
  (sclHH3 [-91,-41,28],[159,600]),
  (sclHH3 [-73,-43,-21,-16],[159,602]),
  (sclHH3 [-141,-28,159],[159,604]),
  (sclHH3 [-74,-34,-21,-16],[159,605]),
  (sclHH3 [-128,-28],[160,159,607]),
  (sclHH3 [-128,-31,-16],[159,608]),
  (sclHH3 [-46,-31,-16],[161,612]),
  (sclHH3 [-44,-16,37],[161,613]),
  (sclHH3 [-51,-21,37],[161,614]),
  (sclHH3 [-70,-115,-139,-16],[161,620]),
  (sclHH3 [-127,-115,47,-21],[161,621]),
  (sclHH3 [-51,-26],[161,624]),
  (sclHH3 [-125,-21],[161,629]),
  (sclHH3 [-124,-40,-37,-21],[161,630]),
  (sclHH3 [-48,-37,-21],[161,632]),
  (sclHH3 [-105,-47,-33,-22,-21,-17],[161,633]),
  (sclHH3 [-47,-38,-21,-17],[161,634]),
  (sclHH3 [-122,-159,-47,-33,-21,-17],[161,636]),
  (sclHH3 [-121,-159,-47,-33,-21,-17],[161,637]),
  (sclHH3 [-87,-98,-47,-33,-21,-17],[161,638]),
  (sclHH3 [-105,-92,-47,-33,-21,-17],[161,640]),
  (sclHH3 [-128,-44,-37,-22,136],[161,641]),
  (sclHH3 [-44,-37,16],[161,642]),
  (sclHH3 [-75,-65,-33,-29,-21,-123],[159,161,643])
]
noncomputable def traceTableC10 : List StepHH3 := [
  (sclHH3 [-75,-124,-65,-33,-29,-21],[161,644]),
  (sclHH3 [-75,-65,-122,-33,-29,-21],[159,161,645]),
  (sclHH3 [-75,-121,-65,-33,-29,-21],[159,161,646]),
  (sclHH3 [-75,49,-21],[159,648]),
  (sclHH3 [-74,-98,-23],[159,161,649]),
  (sclHH3 [-40,-36,-21],[161,650]),
  (sclHH3 [-85,-49,-33,-22,-21],[159,161,653]),
  (sclHH3 [-105,-65,-49,-33,-22,-21],[159,161,654]),
  (sclHH3 [-72,-105,-49,-33,-28,-21],[159,161,655]),
  (sclHH3 [-66,-49,-33,-21,37],[159,656]),
  (sclHH3 [-126,70,-49,-21],[159,657]),
  (sclHH3 [-74,-21,46],[159,658]),
  (sclHH3 [44,-126,-128,-21],[159,659]),
  (sclHH3 [-81,21],[159,660]),
  (sclHH3 [-51,-118,-28],[161,662]),
  (sclHH3 [-49,-38,-17],[161,663]),
  (sclHH3 [-77,-34],[161,664]),
  (sclHH3 [-118,-50,-22],[161,665]),
  (sclHH3 [-60,-83],[161,668]),
  (sclHH3 [-90,-33,-22],[161,669]),
  (sclHH3 [-114,-46,-22],[161,670]),
  (sclHH3 [-127,-26,-16],[161,671]),
  (sclHH3 [-51,-47,-41,-38],[161,673]),
  (sclHH3 [-51,-27],[161,674]),
  (sclHH3 [-49,-25],[161,675]),
  (sclHH3 [-106,-49,-33,-28,-17],[159,161,676]),
  (sclHH3 [-51,-117,-49,-33,-28,-17],[159,161,677]),
  (sclHH3 [-51,-117,-47,-34,-28,-16],[159,161,678])
]
noncomputable def traceTableC11 : List StepHH3 := [
  (sclHH3 [-51,-47,-34,-16,139],[159,161,679]),
  (sclHH3 [-51,-117,-140,-23],[159,680]),
  (sclHH3 [-96,-50,-45,-28,-16],[159,685]),
  (sclHH3 [-85,-50,-45,-22],[159,687]),
  (sclHH3 [-84,-50,-45,-22],[159,688]),
  (sclHH3 [-79,-125,-128,-16],[161,689]),
  (sclHH3 [-128,-22,137],[159,161,695]),
  (sclHH3 [-128,-22,138],[159,696]),
  (sclHH3 [-128,127],[159,697]),
  (sclHH3 [-80,-116,-22],[161,700]),
  (sclHH3 [-140,-23,151],[159,701]),
  (sclHH3 [-46,-26,-16],[161,707]),
  (sclHH3 [-111,-50,-46,-38,-16],[161,709]),
  (sclHH3 [-109,-139,-50,-46,-38,-22,-16],[161,711]),
  (sclHH3 [-112,-139,-46,-22],[161,713]),
  (sclHH3 [-86,-139,-50,-46,-38,-28,-16],[161,715]),
  (sclHH3 [-87,-50,-46,-38,-28,-16],[161,718]),
  (sclHH3 [-115,-49,-44,-17],[161,723]),
  (sclHH3 [-74,-50,-41,-16,128],[159,734]),
  (sclHH3 [-66,-47,-17],[159,740]),
  (sclHH3 [-74,-65,-50,-33],[161,741]),
  (sclHH3 [-70,-33],[159,161,162,742]),
  (sclHH3 [-72,-46,-33],[159,161,743]),
  (sclHH3 [-65,-46,-33,127],[159,161,744]),
  (sclHH3 [-68,-50,-46,-33],[159,161,745]),
  (sclHH3 [-66,-50,-46,-33],[159,161,746]),
  (sclHH3 [-108,-50,-49,-28],[159,161,747]),
  (sclHH3 [-109,-50,-49,-33,-28,-17],[159,161,748])
]
noncomputable def traceTableC12 : List StepHH3 := [
  (sclHH3 [-112,-49,-33,-28,-17],[159,161,749]),
  (sclHH3 [-107,-50,-49,-28],[159,161,750]),
  (sclHH3 [-110,-50,-49,-33,-28,-17],[161,751]),
  (sclHH3 [-40,-26],[161,753]),
  (sclHH3 [-85,-50,-49,-44,-22,-17],[159,755]),
  (sclHH3 [-83,-140,-49,-22,-16],[159,756]),
  (sclHH3 [-89,-140,-49,-22,-16],[159,757]),
  (sclHH3 [-86,-140,-50,-49,-22,-16],[159,758]),
  (sclHH3 [-80,-127,-104,-128,130],[161,761]),
  (sclHH3 [-70,-74,-80,-16,127],[159,764]),
  (sclHH3 [-127,-119,-137,-50],[159,768]),
  (sclHH3 [-73,-56,-21],[161,770]),
  (sclHH3 [-74,-87,-22,-16],[159,773]),
  (sclHH3 [-74,-80,-99,-45,-28,-16],[159,775]),
  (sclHH3 [-74,-80,-94,-45,-28,-16],[159,776]),
  (sclHH3 [-100,-45,-28,-16],[159,777]),
  (sclHH3 [-21,-242,-243],[162,817,164,199,870,928,8,124,125,14,992,606,1038,1094,20,786,947,791]),
  (sclHH3 [-128,-130],[1038,791,786]),
  (sclHH3 [-51,237,81],[222,225,17]),
  (sclHH3 [-17,76,-50,236],[972,809,846,930,811,16]),
  (sclHH3 [77,127,-16,-80,75,48,47,232,236],[972,375,796,13,277,1011,16,1123]),
  (sclHH3 [128,-16,-80,42,43,75,48,47,232,236,231],[166,831,968,1134,838,681,12]),
  (sclHH3 [-227,-242,-243],[817,1130,9,54,146,1071,62,84,90,93,81,1132,14,212,213,809,232,235,463,464,17,375,1133,7,1135,793,1039,971,1038,1094,259,820,911,177,326,291,786,1079,1107,10,1011,1092,1093,1055,13,603,703,2]),
  (sclHH3 [-16,139,-49,128,36,230],[779,265,986,437,785,780,801,788,11]),
  (sclHH3 [-80,-20,226,231,230,-228],[972,817,286,795,917,916,388,387,269,201,225,844,375,378,728,14,16,1094,147,13,205,265,268,1018,1137,7,438,198,847,12,439]),
  (sclHH3 [28,22,30,31,24,25,29,27,26,229],[786,10]),
  (sclHH3 [-242,-243],[817,162,1130,9,1071,141,146,54,1136,8,201,269,286,386,388,922,1138,17,158,133,151,155,14,204,211,830,915,1045,1081,727,1018,13,1137,824,892,1082,7,908,392,891,923,434,322,20,290,1139,1036,887,888,889,890,5]),
  (sclHH3 [-22,102,-44,-20,-51,-237,96,-49,-17,-228],[817,922,874,881,880,824,830,826,290,280,418,287,20,19,157])
]
noncomputable def traceTableC13 : List StepHH3 := [
  (sclHH3 [-42,-49,-17,-228,-243],[162,817,779,1082,317,265,986,1073,437,826,823,827,1140,806,270,271,314,847,848,431,464,929,1071,17,952,156,93,14,8,830,884,879,891,306,824,880,881,893,894,878,874,922,283,322,440,22,325,639,923,434,857,859,882,885,895,1141,1139,126,130,131,132,11,20,396,305,18,886,946,19]),
  (sclHH3 [-20,-49,-17,-228,-243],[817,972,1142,392,268,265,930,846,198,197,201,286,386,387,921,439,14,795,12,156,144,17,16,375]),
  (sclHH3 [-49,-17,-228,-243],[162,817,198,197,265,268,1142,392,1143,8,74,84,90,12,14,814,1133]),
  (sclHH3 [-227,51,-17,-228,-243],[817,84,90,93,14,235,924,1133,17,375]),
  (sclHH3 [51,-17,-228,-243],[162,972,817,1144,930,846,202,1145,8,201,286,386,387,921,14,795,156,17,844,375,13,16,147]),
  (sclHH3 [-22,240,104,-51],[830,290,949,20]),
  (sclHH3 [-20,239,-232,-51,-17,-228,242],[817,779,392,929,271,727,1081,1045,884,907,792,874,900,921,922,322,440,891,284,304,1132,821,911,616,1056,150,127,136,11,317,1147,1139,833,251,383,1072,905,903,904,22,19,906]),
  (sclHH3 [-17,-228,-243],[162,817,972,1140,202,846,930,1144,1146,211,230,825,310,13,226,152,1148,8,90,93,16,1132,236]),
  (sclHH3 [-227,-51,-228,-243],[817,1081,1045,211,1149,34,62,93,1132,797,1071,7,928,1012,992,1042,1061,950,615,793,1039,303,1038,1094,789,911,1139,1092,1093,1055,1147,80,13,974,603,939,1]),
  (sclHH3 [-49,-16,-20,-51,-228,242],[817,204,1018,921,1132,915,922,900,727,1081,1045,884,1082,892,893,894,1137,919,610,303,22,139,126,895,1147,1139]),
  (sclHH3 [-51,-228,-243],[162,817,779,1149,1140,211,331,727,1150,8,269,286,388,921,204,915,1132,1018,785,53,7,166,780,968,207,788,910,914,459,1151,13,136,143,11,12,458]),
  (sclHH3 [-20,-228,-243],[972,817,1152,201,286,386,387,916,917,921,14,795,156,17,375,16,51,137,144,1138]),
  (sclHH3 [77,74,-80,-16,-50,236,231,229,-227,-228,242],[972,817,699,698,375,166,924,952,464,463,809,213,212,796,16,277,839,841,13,12,80,259,820,911,968,1041,616,538,1038,1094,1131,326,786,1079,1122,10,20,1095,1075,897,941,22]),
  (sclHH3 [-77,-16,-50,231,229],[166,464,463,838,997,681,12,973,1040,1097,763,259,820,968,1041,538,1038,1094,1139,1092,1093,1055,603,703,2]),
  (sclHH3 [-128,46,-80,-16,-50,229,-227,-228,242],[817,699,698,924,952,213,212,971,1038,1094,1131,793,1039,177,255,326,291,179,786,1079,1122,911,1107,10,1011,1092,1095,1075,13,1124,22,80,941,20]),
  (sclHH3 [-22,-45,238,-74,-16,-50],[804,783,1076,980,792,433,534,772,1126,686,1089,1090,875,988,989,18]),
  (sclHH3 [29,28,22,30,26,25,27,31,-16,229],[786,303,10]),
  (sclHH3 [-29,240,103,102,-50],[807,808,20]),
  (sclHH3 [-228,-243],[162,817,1140,1149,1152,1153,8,34,62,74,84,90,93,14,212,213,809,232,235,463,464,924,7,17,166,698,699,1155,796,1154,1156,968,1135,1104,152,78,80,12,804,315,767,188,240,925,1157,1159,1158,877,373,684,1129,1088,774,1127,1128,1062,19]),
  (sclHH3 [-28,-16,-243],[162,817,1160,9,164,8,928,870,199,787,954,1042,296,14,966,123,1033,20,539]),
  (sclHH3 [-25,-105,232,-16,-21],[973,609,617,481,13]),
  (sclHH3 [-26,232,-16,-21],[431,920,1097,218,1061,13,789]),
  (sclHH3 [-27,37,230,33],[779,186,187,238,239,244,11]),
  (sclHH3 [-140,-92,-16],[951,962]),
  (sclHH3 [-30,-92,-16],[983,991,937]),
  (sclHH3 [-105,37,232,230,229,33,28,-16,-21],[779,1164,1163,786,539,534,1162,1165,1018,788,984,303,1166,10,190,191,192,610,1040,932,11,13,702]),
  (sclHH3 [-31,38,37,232,230,33,-16,-21],[779,190,191,192,316,610,1040,11,218,13,702]),
  (sclHH3 [-25,232,-16,-21],[188,973,609,617,806,13,218])
]
noncomputable def traceTableC14 : List StepHH3 := [
  (sclHH3 [47,46,48,232,-16,-21],[302,13,622]),
  (sclHH3 [-47,34,38,37,230,33,-21],[779,272,273,702,11]),
  (sclHH3 [34,38,37,232,230,33,-16,-21],[779,806,218,1171,1170,800,704,733,11]),
  (sclHH3 [51,-16,-243],[162,972,817,1161,786,1160,9,934,300,236,164,8,928,870,199,582,14,1094,782,102,111,117,123,785,1163,1164,1167,20,221,502,987,1029,990,788,303,484,1168,1169,10,978,979,982,1172,783,784,913,956,976,980,1037,1074,977,527,981,1076,226,16,965,119,18]),
  (sclHH3 [-22,-74,-46,-37,-128,-16],[793,1094,1092,1093,1055,603,939,1]),
  (sclHH3 [-138,-46,-51,-16,-21],[974,796,992,1094,995,996,998,939,1]),
  (sclHH3 [-86,241,109,114,106,107,113,-51,-16,-21],[1012,1061,789,992,1094,1044,1014,964,1008,1010,948,21]),
  (sclHH3 [-46,-51,28,-16,-21],[162,817,870,928,992,606,1094,1131,947,20,793,911,859,857,1016,1017,1042,179,1039,615,950,1081,1045,786,934,300,164,8,796,974,1015,557,558,1000,1001,1003,1004,565,567,1007,578,1002,1006,1174,10,103,104,105,1175,999,832,1176,965,548,19,682,1005,566,18]),
  (sclHH3 [-16,-243],[162,817,972,1160,9,934,236,164,8,928,870,1161,1173,211,1045,1081,1012,992,1042,950,615,1061,606,1094,1131,793,1039,789,947,911,20,1177,997,1069,1170,118,97,16,1158,1092,1093,1055,993,994,3]),
  (sclHH3 [-128,-243],[162,972,817,1178,1160,9,934,236,164,8,928,870,163,971,606,1094,1131,1048,582,947,1012,20,1061,46,789,7,202,846,930,380,13,16,118]),
  (sclHH3 [-102,31,24,30,26,27,25,-243],[817,162,1160,9,163,1178,164,8,199,1179,992,14,45,7,317,102,954,1029,1139]),
  (sclHH3 [-49,231,-243],[817,162,1160,9,1179,785,163,1178,164,8,199,992,14,45,7,282,806,804,198,197,123,102,928,870,268,1082,627,628,12,317,259,820,616,1180,20,722,719,1139]),
  (sclHH3 [47,-243],[162,972,817,1160,9,1179,785,163,1178,164,8,199,992,14,45,7,282,806,804,202,1069,930,846,198,197,117,934,236,795,16,113,1181,13,267,726,12]),
  (sclHH3 [-243],[162,817,779,1160,9,163,164,199,870,928,8,1178,1179,785,992,14,45,102,111,123,7,834,282,1182,789,272,273,1050,702,1061,11,1082,627,628,171,172,256,317,1180,20,1066,1049,1139]),
  (sclHH3 [-105,-33,229,-17,-47,-49,-21],[256,172,171,1082,317,834,628,627,1066,1049,1139]),
  (sclHH3 [-17,-47,44,-49,-21],[162,817,779,1012,582,1094,785,199,14,265,986,628,627,957,276,275,1082,437,268,164,8,928,870,197,198,1073,317,12,114,95,106,11,171,172,256,1184,20,954,1029,1139]),
  (sclHH3 [-231,17,-49,-21],[162,817,1012,582,1094,199,14,957,164,8,928,870,163,114,37,106,7,1137,502,1018,20,1165,539]),
  (sclHH3 [-16,230,-105,-49,-21],[1012,582,1094,957,1137,539,1018,1165]),
  (sclHH3 [230,-105,231,44,-49,-21],[779,1012,582,1094,785,265,986,957,276,275,437,268,1187,438,12,252,274,11]),
  (sclHH3 [-105,17,44,-49,-21],[162,817,1186,199,1012,14,582,628,627,1082,164,8,163,1188,36,94,7,610,782,539,966,534,1165,1166,1033,1018,1158,984]),
  (sclHH3 [-230,105,17,95,96,-49,-21],[162,817,199,1012,14,628,627,1082,826,164,8,934,928,870,163,108,109,110,36,94,20,7,221,954,987,1029,769,300,622,610,577,990,1034,601,1158,298,299,484,978,979,982,967,1030,1031,1032,965,19,18,597]),
  (sclHH3 [28,29,241,238,229,115,-140,88,82,30,-16,-47,-49,-21],[1165,934,622,299,298,866,577,610,300,826,1013,628,627,1082,1014,1034,1158,413,1023,1024,365,1019,1020,1021,1022,1002,21,1009,965,18]),
  (sclHH3 [-16,230,105,-47,-49,-21],[162,817,1012,582,1094,199,14,957,164,8,928,870,622,1011,1137,502,975,546,547,1018,1043,20,1165,101,121,122,985,1191,877,1026,1027,953,936,1096,4]),
  (sclHH3 [-47,44,-49,-21],[779,1012,582,1094,785,265,986,957,276,275,437,268,866,868,1185,1186,1189,1190,1192,438,12,252,274,11]),
  (sclHH3 [16,231,226,44,42,-49,18],[268,265,438,12,7,198]),
  (sclHH3 [44,-49,-21],[162,972,817,199,1012,14,544,275,279,277,934,236,164,8,163,1193,795,16,42,113,1194,301,622]),
  (sclHH3 [-102,-236,-49,-21],[817,162,1082,163,1012,582,1094,1195,968,164,8,199,14,42,7,317,98,616,820,259,628,627,954,1029,1139]),
  (sclHH3 [-236,-49,-21],[162,817,1195,616,1012,582,1094,968,820,259,199,14,628,627,1082,164,8,928,870,163,120,42,98,7,317,1196,20,722,719,1139])
]
noncomputable def traceTableC15 : List StepHH3 := [
  (sclHH3 [-22,-105,-49,-21],[162,972,817,779,277,544,279,934,236,1197,16,795,1012,582,1094,1195,968,938,859,857,249,248,241,785,275,927,199,14,265,986,957,276,437,164,8,837,163,281,719,365,849,850,7,41,43,36,11,1107,1067,1065,1077,1064,15,851,860,865,364,18]),
  (sclHH3 [-29,-49,-21],[162,972,817,779,1183,277,544,279,934,236,1197,16,795,1012,582,1094,1195,968,938,249,248,241,785,275,927,199,14,265,986,957,276,1082,437,164,8,1046,837,163,317,7,41,36,11,1107,1067,933,1068,863,15,1057,1059,1058,1060,23]),
  (sclHH3 [-28,-105,-49,-21],[162,972,817,277,544,279,934,236,1197,16,1012,582,1094,1195,968,938,248,241,785,275,927,199,14,164,8,837,163,877,722,732,1033,7,966,41,1107,1067,647,1066,15]),
  (sclHH3 [93,83,85,84,89,90,92,87,91,238,-44,-21],[859,857,964,18]),
  (sclHH3 [-105,-49,-21],[162,972,817,779,1199,277,544,279,934,236,1197,16,795,868,866,1195,616,1012,582,1094,968,820,259,249,785,199,14,265,986,628,627,957,276,1082,437,826,164,8,163,1198,1200,1139,94,99,100,35,11,7,827,834,869,305,829,1054,863,858,860,852,639,1201,886,946,965,861,862,19]),
  (sclHH3 [-93,-229,-49,-21],[972,779,817,162,163,1012,582,1094,1195,968,164,8,199,14,35,7,834,870,928,1202,101,20,769,249,276,265,986,785,437,957,94,11,100,277,544,279,934,236,1197,16,795,868,866,826,886,946,965,861,862,19]),
  (sclHH3 [-229,-49,-21],[162,972,817,779,1202,277,544,279,934,236,1197,16,795,868,866,1012,582,1094,1195,968,249,785,199,14,265,986,957,276,437,826,164,8,928,870,163,94,99,100,101,35,11,20,7,769,827,834,869,863,858,860,864,853,639,1203,1201,855,856,1053,854,19]),
  (sclHH3 [-99,-160,229,29,31,24,30,26,27,-49],[1082,417,418,1139]),
  (sclHH3 [-159,124,-33,-17,-47,-21],[1183,623,1046,635,1051,1052,23]),
  (sclHH3 [-33,-17,-49,-21],[162,972,817,1195,277,544,279,934,236,1197,16,795,869,639,908,834,860,858,863,827,1204,1202,1199,616,820,259,199,1012,14,628,627,1082,164,8,928,870,724,1206,1036,1139,1029,281,720,1064,20,121,721,1201]),
  (sclHH3 [-102,-49,-21],[1204,1199,1195,616,820,259,628,627,1082,954,1029,1139]),
  (sclHH3 [-49,-21],[162,817,779,164,8,928,870,199,163,265,437,1012,276,957,986,582,14,1094,785,1195,249,968,1202,1208,20,44,110,7,11,1207]),
  (sclHH3 [-17,-44,-240,-21],[162,972,817,1209,1061,934,236,164,8,199,202,846,930,200,1069,16,14,120]),
  (sclHH3 [-233,-44,-240,-21],[162,817,1210,1209,1061,789,164,8,163,44,116,7,968,194,1038,1094,13,582,1177]),
  (sclHH3 [-44,-240,-21],[162,817,972,1209,1061,789,934,236,164,8,199,259,911,616,618,619,1211,14,211,992,1042,950,1038,1094,1056,1177,997,1069,1170,118,97,16,1158,1092,1093,1055,993,994,3]),
  (sclHH3 [46,-51,-240,-21],[162,817,972,1212,992,793,211,1209,1061,789,934,236,164,8,163,997,1069,13,40,118,7,16,930]),
  (sclHH3 [-51,-240,-21],[162,817,1183,1212,164,8,1046,163,331,992,1042,1094,793,1070,1213,202,327,328,466,7,38,12,959,1047,960,961,23]),
  (sclHH3 [-46,231,226,44,18],[202,327,328,465,466,7,12,166]),
  (sclHH3 [-240,-21],[162,817,972,1209,1061,789,934,236,164,8,199,163,1212,1214,14,44,114,116,120,1215,997,1069,13,16,729]),
  (sclHH3 [-16,229,238,-48,232,-102,-21],[871,221,990,1029,987,954,934,300,218,1163,1169,484,577,314,806,316,1158,783,956,976,977,527,981,978,979,982,1076,18,965]),
  (sclHH3 [232,231,44,226,46,-102,-21],[162,972,817,1069,997,199,606,992,14,1209,1061,789,934,236,164,8,163,13,267,729,16,119,98,1217,7,197,198,416,725,12]),
  (sclHH3 [231,44,226,46,-102,-21],[162,817,972,1069,997,199,606,992,14,1209,1061,934,236,164,8,163,1218,115,16,839,840,841,930,1125,7,969,166,12]),
  (sclHH3 [-231,46,-233,-21],[162,817,972,1069,997,1209,1061,789,934,236,164,8,112,113,13,16,729]),
  (sclHH3 [226,46,-102,-21],[162,817,199,606,992,14,1220,954,786,1029,987,1209,1061,789,164,8,163,1219,259,820,911,616,618,619,968,10,7,96,726,13]),
  (sclHH3 [46,-102,-21],[162,817,972,199,606,992,14,1209,1061,789,934,236,164,8,997,1069,1221,42,39,16,13,729]),
  (sclHH3 [-44,229,-102,-21],[1029,987,954,259,820,911,616,618,619,1139]),
  (sclHH3 [-226,-102,-21],[162,817,779,1222,733,704,652,466,465,328,327,199,606,992,14,785,164,8,35,36,37,1223,12,252,274,1063,11]),
  (sclHH3 [-102,-21],[162,779,817,164,8,199,163,828,502,606,785,992,14,1222,202,327,328,465,466,652,704,733,1224,7,166,968,782,800,788,12,11,106])
]
noncomputable def traceTableC16 : List StepHH3 := [
  (sclHH3 [-231,44,226,-233,-21],[162,817,870,928,1216,1225,20,164,8,163,112,95,106,1220,202,7,539,793,611,782,785,966,1167,1033]),
  (sclHH3 [-73,-16,231,44,-21],[1209,1061,789,302,166,839,840,1035,12]),
  (sclHH3 [-16,230,33,37,74,77,231,44,-233,-21],[162,972,817,966,870,928,1216,1225,20,1209,1061,934,236,164,8,539,1033,1227,16,98,115,1167]),
  (sclHH3 [-17,37,46,231,44,-233,-21],[162,972,817,1069,997,1209,1061,789,934,236,164,8,197,198,930,282,16,804,806,115,12,13,267]),
  (sclHH3 [37,44,226,-233,-21],[162,972,817,163,1226,1215,1069,997,1209,1061,934,236,164,8,812,1229,7,1227,16,107,782,1228]),
  (sclHH3 [-128,-21],[870,928,1216,1225,20,1094,1131,582,947]),
  (sclHH3 [226,-233,-21],[162,972,817,1231,785,1209,1061,789,934,236,164,8,163,1230,968,7,202,846,930,726,1069,16,13,115]),
  (sclHH3 [77,-233,-21],[817,162,972,164,8,1232,39,42,1209,1061,789,934,236,796,1069,13,16,729]),
  (sclHH3 [-44,-233,-21],[817,162,779,1233,997,835,164,8,1232,36,41,1231,831,785,934,837,241,248,249,254,819,821,876,250,968,11,938,1107,1108,1109,15]),
  (sclHH3 [-233,-21],[162,817,779,1231,785,164,8,1232,36,37,1233,997,465,1234,838,436,1074,681,466,733,12,252,274,1063,11]),
  (sclHH3 [-21],[199,1231,992,1235,14]),
  (sclHH3 [228],[1236,9]),
  (sclHH3 [-81],[1236,1071]),
  (sclHH3 [-120],[1238,952]),
  (sclHH3 [-22,-50,-16,241,-38,-46],[788,1018,805,1098,796,1007,1078,710,708,1099,714,712,1100,21]),
  (sclHH3 [-38,27,44,-46,233],[162,1237,817,1238,388,8,466,465,382,328,327,202,796,189,242,252,12,70,71,72,73,26,55,1132,7,14,792,973,1097,565,788,235,433,546,547,1018,17,1165,698,699,985,1240,1158,297,970,716,1102,1101,717,20,694,18,760]),
  (sclHH3 [-36,233],[727,731,14]),
  (sclHH3 [230,33,37,-46,233],[779,733,704,652,1242,1164,11,249,1241]),
  (sclHH3 [-230,128,-46],[162,1237,817,388,8,382,202,63,25,1215,7,968]),
  (sclHH3 [37,-46,233],[162,1237,817,1238,466,927,388,8,382,836,202,812,971,1244,1243,780,781,626,1108,1109,938,7,625,29,31,1132,14,1111,1110,15]),
  (sclHH3 [-229,79,-128,-227],[1237,817,1238,1239,1131,1094,59,60,61,17,698,699,1122,20,897,940,941,942,22]),
  (sclHH3 [-33,-50,-37,-46],[162,388,8,785,235,1246,1094,326,261,255,787,177,172,258,672,958,938,793,1139,1092,1093,1055,603,703,2]),
  (sclHH3 [-46,233],[162,1236,1237,817,1238,1239,202,327,328,382,388,465,466,8,1245,785,177,787,255,261,326,1094,1131,661,14,235,1246,1247,291,1056,7,32,33,26,31,12,17,278,651,1117,698,699,1122,1139,20,1075,1095,897,941,22]),
  (sclHH3 [-242,231,44,-50,16,46],[162,1237,817,201,8,464,232,213,212,81,33,13,1194]),
  (sclHH3 [-240,76,-50,16],[162,1237,817,201,8,232,32,88,7,1133]),
  (sclHH3 [226,231,-37,-50,16,46],[162,1237,817,785,1094,810,1056,201,8,464,232,213,212,7,1194,1133,13,76]),
  (sclHH3 [231,-22,-37,-50,16,46],[162,1237,817,1238,1239,785,1094,1092,1124,1075,810,1250,1131,1056,201,8,235,1249,1251,31,17,698,699,1122,1095,20,22,941]),
  (sclHH3 [-231,76,-50,16],[162,1237,817,201,8,232,69,26,1133,7])
]
noncomputable def traceTableC17 : List StepHH3 := [
  (sclHH3 [-37,229,-50,16,46],[162,1237,817,201,8,464,463,213,212,785,177,787,255,261,326,1056,1094,810,1253,1251,1252,27,13,265,438,12,1082,278,1139,1117]),
  (sclHH3 [-40,34,39,230,37,35,36],[779,252,274,11]),
  (sclHH3 [-226,37,-50,16,233],[162,1237,817,1238,972,779,464,927,201,8,730,463,235,809,213,212,938,1248,997,1242,27,30,29,25,26,31,13,17,265,277,437,438,375,986,16,472,1255,12,241,248,249,843,842,11,1107,1106,15]),
  (sclHH3 [-28,115,-49,-33,241,-17,-50],[752,781,877,1112,1115,1083,1114,1113,1116,295,294,21]),
  (sclHH3 [-44,229,-50,16,233],[162,1237,817,1238,779,232,1248,1254,1256,7,827,694,381,282,834,201,8,730,235,213,212,1242,249,254,259,820,857,859,911,616,814,317,1250,1133,85,86,87,89,65,76,17,11,13,698,699,257,826,1103,1257,1139,281,1077,280,413,666,667,754,339,361,865,362,1118,902,19,18,829,398,20]),
  (sclHH3 [-231,-50,16],[162,1237,817,1238,201,8,235,70,1253,17,375]),
  (sclHH3 [-226,-50,16,233],[162,1237,817,201,8,1248,24,1256,1254]),
  (sclHH3 [-50,16,233],[162,1237,817,1248,201,232,463,464,8,1259,1260,7,1251,197,198,282,804,12,814,1258,1133,58]),
  (sclHH3 [-22,240,-51],[292,1147]),
  (sclHH3 [-17,-227,-51,46],[817,1237,1238,972,1239,1132,91,1262,85,77,59,92,1081,1045,884,211,997,930,392,230,825,310,931,226,13,16,1082,631,317,171,172,256,1139,383,1072,1084,22]),
  (sclHH3 [-227,-51,16,46],[1238,1237,817,972,1132,997,31,85,1263,7,231,818,264,766,16,795]),
  (sclHH3 [17,16,233],[1238,1236,162,1237,817,1248,1261,14,1264,8,286,269,661,1094,785,1132,331,211,1242,7,48,47,50,13,265,437,438,824,986,908,441,439,12,442,1255]),
  (sclHH3 [-28,-49,-17,-20,-51],[392,283,824,887,888,889,890,1036,5]),
  (sclHH3 [-49,-17,-20,-51,77],[1238,1237,817,1239,972,392,440,911,317,616,859,857,322,931,929,827,306,891,879,286,795,922,917,387,874,1132,1081,1045,884,830,826,824,880,881,893,894,878,283,325,639,923,1141,1266,1139,133,132,129,130,131,22,20,16,882,885,396,305,18,886,19,631,946]),
  (sclHH3 [16,233],[1238,162,817,1237,1248,997,1261,14,211,1132,1264,8,286,1265,1267,13,151,149,1148]),
  (sclHH3 [-20,49,-51,233],[1238,1236,1237,817,779,1268,661,1094,968,785,782,207,1132,331,211,166,1248,1242,286,204,910,914,459,13,1018,143,136,788,12,11,458]),
  (sclHH3 [34,49,-51,233],[1236,162,817,1237,1238,779,1248,211,1132,1269,8,77,13,273,70,66,1268,661,1094,968,785,782,207,331,166,1242,804,12,243,1080,11]),
  (sclHH3 [49,-51,233],[1238,162,1237,817,1239,1132,1081,1045,884,211,1268,1248,1269,8,92,59,77,91,13,1262,1270,188,192,1086,705,1018,1165,985,1158,383,1072,1085,22]),
  (sclHH3 [-227,-51,233],[1238,1236,1237,817,1239,1268,1271,610,1082,661,1094,1132,1081,1045,884,1242,92,59,66,91,1137,1262,975,1018,1165,985,1158,877,383,1072,1087,22]),
  (sclHH3 [-51,233],[1236,1238,162,1237,817,779,1268,1242,661,1132,1094,782,785,1271,437,801,293,1272,8,1151,289,140,11]),
  (sclHH3 [-237,-49,233],[162,1237,817,972,1268,622,1273,14,1011,1107,291,971,1104,277,201,8,809,1248,997,1242,66,85,1137,16,1018,798]),
  (sclHH3 [-28,-49,233],[1238,972,817,1237,162,779,1268,293,1011,1107,291,1242,1273,14,730,437,201,8,622,971,1104,1248,997,277,809,235,1274,17,375,16,65,11,1137,1018,739,1043,89,877,1112,1115,735,737,1025,736,738,295,21]),
  (sclHH3 [-85,99,95,96,100,101,-139,239,94,-16],[1018,691,692,19]),
  (sclHH3 [-87,99,95,96,100,101,239,94,-16],[497,963,19]),
  (sclHH3 [-49,233],[162,1238,972,1237,817,1273,14,201,8,235,809,1268,792,433,1248,997,1242,277,826,1082,762,622,1011,610,920,1107,291,971,1104,1274,17,375,698,699,16,88,86,87,58,65,1159,1137,303,975,546,547,1018,1165,1275,1139,1034,601,413,666,667,1028,1119,1120,1121,694,1276,1277,18,690,693,19]),
  (sclHH3 [233],[162,817,1238,1237,1248,997,1268,166,1273,14,201,212,213,235,463,464,8,1278,13,77,56,64,67,79,81,78,80,76,17,1154,698,699,1156,1159,785,968,780,1104,1164,12,804,315,1157,188,240,925,1158,877,373,955,1129,1127,1128,1088,774,1062,19]),
  (sclHH3 [-50,-16,49],[162,1279,1237,817,201,212,213,8,57,68,75,1155,13,796]),
  (sclHH3 [-48,237],[1238,844,845,17])
]
noncomputable def traceTableC18 : List StepHH3 := [
  (sclHH3 [-47,237,-16],[1238,216,803,17,233]),
  (sclHH3 [-227,-16,49],[1279,1237,817,1238,1183,1280,28,83,57,68,75,1281,1282,13,382,973,1040,1097,763,1215,259,820,968,1041,538,1038,1094,1139,706,1055,17,943,944,945,683,1091,759,23]),
  (sclHH3 [-48,-20,-16],[1279,1237,817,874,871,872,896,218,1281,935,314,431,440,153,128,303,911,616,968,460,1038,1094,1139,455,453,454,456,19]),
  (sclHH3 [-16,49],[1238,1237,817,1279,162,1283,8,286,386,388,1284,13,142,49,148,135,1138,17]),
  (sclHH3 [-232,-20],[1279,817,1237,1238,386,142,49,148,135,1138,17]),
  (sclHH3 [-22,-128,239,95,96,-20],[1094,460,874,455,453,454,456,19]),
  (sclHH3 [-20,49],[1279,1237,817,1239,1285,269,286,874,388,922,1286,13,267,871,872,896,1281,935,155,52,153,154,128,145,7,197,198,389,416,318,12,804,315,432,240,282,785,787,1094,379,1287,1139,898,20,897,940,941,942,22]),
  (sclHH3 [-47,49],[162,817,1237,1279,1238,1288,8,83,28,1285,216,264,17,7,474,1105]),
  (sclHH3 [49],[162,1279,1237,817,1285,1288,8,28,83,75,1281,1289,13,202,382,7]),
  (sclHH3 [-45],[1290,265]),
  (sclHH3 [-43],[1290,268]),
  (sclHH3 [-73],[1290,277]),
  (sclHH3 [-77],[1290,279]),
  (sclHH3 [-94],[1290,826]),
  (sclHH3 [-39],[1290,437]),
  (sclHH3 [-25],[1290,1082]),
  (sclHH3 [-48],[1290,765]),
  (sclHH3 [-34],[1291,986]),
  (sclHH3 [226,-80,16,75],[972,1294,1293,1279,817,162,1237,375,822,7,376,16,82,137,144,8,1138]),
  (sclHH3 [-80,16,75],[1279,1237,817,162,972,1294,1293,375,1300,28,51,8,16,387]),
  (sclHH3 [-79,75],[162,972,1294,1293,1279,1237,817,384,386,771,8,16,82]),
  (sclHH3 [42,-20,231,226,16],[1290,269,1194,439]),
  (sclHH3 [-28,119,-141,-42,-17,242],[1239,877,873,909,883,899,22]),
  (sclHH3 [16,75],[1238,1279,1237,817,162,1299,1296,779,1297,1290,1295,1302,1301,17,155,52,83,153,128,138,145,8,269,874,912,7,823,1073,1303,270,271,314,431,929,322,440,283,11,820,616,867,288,1205,1304,1139,901,287,280,413,19]),
  (sclHH3 [-20,47],[1290,1299,1296,779,1279,1237,817,1298,1292,1238,795,1305,1011,1107,291,971,622,802,926,801,799,1302,1286,918,11,134,137,138,1135,17]),
  (sclHH3 [47],[1290,162,1279,1237,817,1238,1298,1292,795,1302,1305,622,1011,802,1107,926,291,971,1306,8,83,68,75,82,17,1135]),
  (sclHH3 [-79],[1307,216]),
  (sclHH3 [-18],[1307,264])
]
noncomputable def traceTableC19 : List StepHH3 := [
  (sclHH3 [-20],[1307,286]),
  (sclHH3 [227],[1310,162,8]),
  (sclHH3 [-226],[1311,817,1279,1237,28]),
  (sclHH3 [-237],[1311,817,1237,1279,83]),
  (sclHH3 [-16],[1313,1307,1282]),
  (sclHH3 [80],[1313,1308,1238,17]),
  (sclHH3 [17],[1314,1309,1312,7]),
  (sclHH3 [-66],[1316,1307,1105]),
  ([],[1317,1316,1315,474])
]
noncomputable def traceTable : List StepHH3 := [traceTableC0,traceTableC1,traceTableC2,traceTableC3,traceTableC4,traceTableC5,traceTableC6,traceTableC7,traceTableC8,traceTableC9,traceTableC10,traceTableC11,traceTableC12,traceTableC13,traceTableC14,traceTableC15,traceTableC16,traceTableC17,traceTableC18,traceTableC19].flatten
theorem okconflictTableC0 : conflictTableC0.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC1 : conflictTableC1.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC2 : conflictTableC2.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC3 : conflictTableC3.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC4 : conflictTableC4.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC5 : conflictTableC5.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC6 : conflictTableC6.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC7 : conflictTableC7.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC8 : conflictTableC8.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC9 : conflictTableC9.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC10 : conflictTableC10.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC11 : conflictTableC11.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC12 : conflictTableC12.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC13 : conflictTableC13.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC14 : conflictTableC14.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC15 : conflictTableC15.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC16 : conflictTableC16.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC17 : conflictTableC17.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC18 : conflictTableC18.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC19 : conflictTableC19.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC20 : conflictTableC20.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC21 : conflictTableC21.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC22 : conflictTableC22.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC23 : conflictTableC23.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC24 : conflictTableC24.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC25 : conflictTableC25.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC26 : conflictTableC26.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC27 : conflictTableC27.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC28 : conflictTableC28.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC29 : conflictTableC29.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC30 : conflictTableC30.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC31 : conflictTableC31.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC32 : conflictTableC32.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC33 : conflictTableC33.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC34 : conflictTableC34.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC35 : conflictTableC35.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC36 : conflictTableC36.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC37 : conflictTableC37.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem okconflictTableC38 : conflictTableC38.all (checkRowHH3 rows 222) = true := by decide +kernel
theorem allConflicts : ∀ row ∈ conflictTable, certifyRowHH3 rows 222 row := by
  intro row hr
  obtain ⟨l,hl,hrow⟩ := List.mem_flatten.mp hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC0 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC1 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC2 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC3 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC4 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC5 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC6 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC7 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC8 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC9 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC10 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC11 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC12 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC13 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC14 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC15 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC16 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC17 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC18 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC19 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC20 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC21 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC22 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC23 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC24 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC25 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC26 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC27 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC28 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC29 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC30 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC31 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC32 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC33 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC34 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC35 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC36 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC37 row hrow)
  · exact checkRow_soundHH3 rows 222 row (List.all_eq_true.mp okconflictTableC38 row hrow)
theorem replayOK : replayHH3 (initialHH3 .empty 1 (clausesHH3 baseTable conflictTable)) ((clausesHH3 baseTable conflictTable).length+1) traceTable = true := by decide +kernel
theorem noModel (x : RowHH3 8) (hx : ∀ j, 0 < x j) (b : ℕ → Bool)
    (h : ∀ c ∈ baseTable, SatClauseHH3 (assignmentHH3 rows 222 x b) c) : False :=
  no_modelHH3 rows 222 x hx b baseTable conflictTable traceTable h allConflicts replayOK
end FLTrial.K9L1010
namespace FLTrial.K9L1010
open FreimanLevCertified
open FreimanLevBaseClause FreimanLevFastRup FreimanLevLinear OMA.FLBridge
open Finset (range)
noncomputable def checkSource (s : SourceHH3) : Bool := decide (SourceHH3.goodHH3 (k := 9) rows 222 s)
noncomputable def source0 : List SourceHH3 := [
  .ray [0,1,2,3,5,6,7,9,10] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨148,-1⟩],
  .ray [0,1,2,3,5,6,7,9,11] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨149,-1⟩,⟨168,-1⟩],
  .ray [0,1,2,3,5,6,7,10,11] [⟨127,-1⟩,⟨128,-1⟩,⟨138,-1⟩,⟨137,-1⟩,⟨136,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,1,3,4,6,7,8,10,11] [⟨140,-1⟩,⟨139,-1⟩,⟨152,-1⟩,⟨151,-1⟩,⟨150,-1⟩,⟨169,-1⟩,⟨168,-1⟩],
  .ray [0,2,3,5,6,8,9,10,11] [⟨141,-1⟩,⟨160,-1⟩,⟨159,-2⟩,⟨178,-2⟩,⟨177,-1⟩,⟨176,-2⟩,⟨175,-1⟩],
  .freshHH3 1 [⟨7,1⟩,⟨8,1⟩,⟨9,1⟩,⟨10,1⟩,⟨11,1⟩],
  .freshHH3 3 [⟨16,1⟩,⟨17,1⟩,⟨18,1⟩],
  .freshHH3 4 [⟨19,1⟩,⟨20,1⟩],
  .freshHH3 5 [⟨21,1⟩],
  .freshHH3 6 [⟨22,1⟩,⟨23,1⟩,⟨24,1⟩,⟨25,1⟩,⟨26,1⟩,⟨27,-1⟩,⟨28,-1⟩,⟨29,-1⟩,⟨30,-1⟩,⟨31,-1⟩],
  .freshHH3 7 [⟨32,1⟩,⟨33,1⟩,⟨34,1⟩,⟨35,1⟩,⟨36,-1⟩,⟨37,-1⟩,⟨38,-1⟩,⟨39,-1⟩],
  .freshHH3 8 [⟨40,1⟩,⟨41,1⟩,⟨42,1⟩,⟨43,-1⟩,⟨44,-1⟩,⟨45,-1⟩],
  .freshHH3 9 [⟨46,1⟩,⟨47,1⟩,⟨48,-1⟩,⟨49,-1⟩],
  .freshHH3 10 [⟨50,1⟩,⟨51,-1⟩],
  .freshHH3 12 [⟨64,1⟩,⟨65,1⟩,⟨66,1⟩,⟨67,-1⟩,⟨68,-1⟩,⟨69,-1⟩,⟨70,-1⟩,⟨71,-1⟩,⟨72,-1⟩],
  .freshHH3 13 [⟨73,1⟩,⟨74,1⟩,⟨75,-1⟩,⟨76,-1⟩,⟨77,-1⟩,⟨78,-1⟩]
]
theorem oksource0 : source0.all checkSource = true := by decide +kernel
noncomputable def source1 : List SourceHH3 := [
  .freshHH3 14 [⟨79,1⟩,⟨80,-1⟩,⟨81,-1⟩],
  .freshHH3 15 [⟨82,1⟩,⟨83,1⟩,⟨84,1⟩,⟨85,-1⟩,⟨86,-1⟩,⟨87,-1⟩,⟨88,-1⟩,⟨89,-1⟩,⟨90,-1⟩,⟨91,-1⟩,⟨92,-1⟩,⟨93,-1⟩],
  .freshHH3 16 [⟨94,1⟩,⟨95,1⟩,⟨96,-1⟩,⟨97,-1⟩,⟨98,-1⟩,⟨99,-1⟩,⟨100,-1⟩,⟨101,-1⟩],
  .freshHH3 17 [⟨102,1⟩,⟨103,-1⟩,⟨104,-1⟩,⟨105,-1⟩],
  .freshHH3 18 [⟨106,1⟩,⟨107,1⟩,⟨108,-1⟩,⟨109,-1⟩,⟨110,-1⟩,⟨111,-1⟩,⟨112,-1⟩,⟨113,-1⟩,⟨114,-1⟩,⟨115,-1⟩],
  .freshHH3 19 [⟨116,1⟩,⟨117,-1⟩,⟨118,-1⟩,⟨119,-1⟩,⟨120,-1⟩],
  .freshHH3 20 [⟨121,1⟩,⟨122,-1⟩,⟨123,-1⟩,⟨124,-1⟩,⟨125,-1⟩,⟨126,-1⟩],
  .capacity [1,3,4,5,6],
  .capacity [1,3,4,5,7],
  .capacity [1,3,4,5,8],
  .capacity [1,3,4,5,9],
  .capacity [1,3,4,5,10],
  .capacity [1,3,4,5,12],
  .capacity [1,3,4,5,13],
  .capacity [1,3,4,5,14],
  .capacity [1,3,4,5,17]
]
theorem oksource1 : source1.all checkSource = true := by decide +kernel
noncomputable def source2 : List SourceHH3 := [
  .capacity [1,3,4,5,19],
  .capacity [1,3,4,5,20],
  .capacity [1,3,4,6,10],
  .capacity [1,3,4,7,10],
  .capacity [1,3,4,8,10],
  .capacity [1,3,4,8,17],
  .capacity [1,3,4,9,10],
  .capacity [1,3,4,9,17],
  .capacity [1,3,4,10,12],
  .capacity [1,3,4,10,13],
  .capacity [1,3,4,10,15],
  .capacity [1,3,4,10,17],
  .capacity [1,3,4,10,20],
  .capacity [1,3,4,17,20],
  .capacity [1,3,5,7,14],
  .capacity [1,3,5,8,14]
]
theorem oksource2 : source2.all checkSource = true := by decide +kernel
noncomputable def source3 : List SourceHH3 := [
  .capacity [1,3,5,9,10],
  .capacity [1,3,5,9,14],
  .capacity [1,3,5,10,13],
  .capacity [1,3,5,10,14],
  .capacity [1,3,5,14,20],
  .capacity [1,3,5,19,20],
  .capacity [1,4,5,6,8],
  .capacity [1,4,5,6,9],
  .capacity [1,4,5,6,10],
  .capacity [1,4,5,6,13],
  .capacity [1,4,5,6,14],
  .capacity [1,4,5,6,17],
  .capacity [1,4,5,6,19],
  .capacity [1,4,5,6,20],
  .capacity [1,4,5,7,8],
  .capacity [1,4,5,7,9]
]
theorem oksource3 : source3.all checkSource = true := by decide +kernel
noncomputable def source4 : List SourceHH3 := [
  .capacity [1,4,5,7,13],
  .capacity [1,4,5,7,14],
  .capacity [1,4,5,8,9],
  .capacity [1,4,5,8,10],
  .capacity [1,4,5,8,13],
  .capacity [1,4,5,8,14],
  .capacity [1,4,5,8,15],
  .capacity [1,4,5,8,17],
  .capacity [1,4,5,8,18],
  .capacity [1,4,5,8,20],
  .capacity [1,4,5,9,10],
  .capacity [1,4,5,9,13],
  .capacity [1,4,5,9,14],
  .capacity [1,4,5,9,15],
  .capacity [1,4,5,9,16],
  .capacity [1,4,5,9,17]
]
theorem oksource4 : source4.all checkSource = true := by decide +kernel
noncomputable def source5 : List SourceHH3 := [
  .capacity [1,4,5,9,19],
  .capacity [1,4,5,10,13],
  .capacity [1,4,5,10,14],
  .capacity [1,4,5,10,20],
  .capacity [1,4,5,13,14],
  .capacity [1,4,5,13,15],
  .capacity [1,4,5,13,16],
  .capacity [1,4,5,13,17],
  .capacity [1,4,5,13,18],
  .capacity [1,4,5,13,20],
  .capacity [1,4,5,14,17],
  .capacity [1,4,5,14,19],
  .capacity [1,4,5,14,20],
  .capacity [1,4,6,7,10],
  .capacity [1,4,6,8,10],
  .capacity [1,4,6,9,10]
]
theorem oksource5 : source5.all checkSource = true := by decide +kernel
noncomputable def source6 : List SourceHH3 := [
  .capacity [1,4,6,9,17],
  .capacity [1,4,6,10,13],
  .capacity [1,4,6,10,15],
  .capacity [1,4,6,10,16],
  .capacity [1,4,6,10,17],
  .capacity [1,4,6,10,20],
  .capacity [1,4,6,15,17],
  .capacity [1,4,6,16,17],
  .capacity [1,4,6,17,18],
  .capacity [1,4,7,8,10],
  .capacity [1,4,7,10,13],
  .capacity [1,4,7,10,15],
  .capacity [1,4,7,10,16],
  .capacity [1,4,7,10,17],
  .capacity [1,4,7,10,20],
  .capacity [1,4,8,9,10]
]
theorem oksource6 : source6.all checkSource = true := by decide +kernel
noncomputable def source7 : List SourceHH3 := [
  .capacity [1,4,8,10,13],
  .capacity [1,4,8,10,17],
  .capacity [1,4,9,10,13],
  .capacity [1,4,9,10,17],
  .capacity [1,4,9,10,20],
  .capacity [1,4,9,13,17],
  .capacity [1,4,10,13,15],
  .capacity [1,4,10,13,17],
  .capacity [1,4,10,15,17],
  .capacity [1,4,10,17,18],
  .capacity [1,4,10,17,20],
  .capacity [1,4,10,19,20],
  .capacity [1,4,17,19,20],
  .capacity [1,5,6,7,14],
  .capacity [1,5,6,9,14],
  .capacity [1,5,6,10,14]
]
theorem oksource7 : source7.all checkSource = true := by decide +kernel
noncomputable def source8 : List SourceHH3 := [
  .capacity [1,5,6,13,14],
  .capacity [1,5,6,14,15],
  .capacity [1,5,6,14,16],
  .capacity [1,5,6,14,17],
  .capacity [1,5,6,14,19],
  .capacity [1,5,7,8,10],
  .capacity [1,5,7,9,10],
  .capacity [1,5,7,9,14],
  .capacity [1,5,7,10,13],
  .capacity [1,5,7,10,14],
  .capacity [1,5,7,14,17],
  .capacity [1,5,7,14,19],
  .capacity [1,5,7,19,20],
  .capacity [1,5,8,9,10],
  .capacity [1,5,8,9,14],
  .capacity [1,5,8,10,13]
]
theorem oksource8 : source8.all checkSource = true := by decide +kernel
noncomputable def source9 : List SourceHH3 := [
  .capacity [1,5,8,10,14],
  .capacity [1,5,8,19,20],
  .capacity [1,5,9,10,13],
  .capacity [1,5,9,10,14],
  .capacity [1,5,9,14,16],
  .capacity [1,5,9,14,17],
  .capacity [1,5,9,14,19],
  .capacity [1,5,9,16,20],
  .capacity [1,5,10,14,16],
  .capacity [1,5,10,14,17],
  .capacity [1,5,10,14,19],
  .capacity [1,5,10,14,20],
  .capacity [1,5,14,16,17],
  .capacity [1,5,14,17,19]
]
theorem oksource9 : source9.all checkSource = true := by decide +kernel
noncomputable def sources : List SourceHH3 := [source0,source1,source2,source3,source4,source5,source6,source7,source8,source9].flatten
theorem allSources : ∀ s ∈ sources, SourceHH3.goodHH3 (k := 9) rows 222 s := by
  intro s hs
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp oksource0 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource1 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource2 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource3 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource4 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource5 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource6 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource7 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource8 s hm)
  · exact of_decide_eq_true (List.all_eq_true.mp oksource9 s hm)
noncomputable def units : List LitHH3 := sclHH3 [1,-7,12,-19]
theorem base_eq : baseTable = sources.map (SourceHH3.clauseHH3 222) ++ units.map (fun l => [l]) := by decide +kernel

theorem orderedBase (a : ℕ → ℕ) (ha : StrictMonoOn a (Set.Iio 9))
    (h0 : a 0 = 0) (hg : (range 9).gcd a = 1) (hl : 16 ≤ a 8)
    (hseven : 9 = 7 → ¬ SevenShapeHH3 a)
    (hu : ∀ l ∈ units, TrueLitHH3 (assignmentHH3 rows 222 (fun j => gapHH3 a j) (flagAssignHH3 a 9 222)) l) :
    20 ≤ (restrictedSumsetHH3 ((range 9).image a)).card := by
  by_contra! hs
  refine noModel (fun j => gapHH3 a j) (fun j => gap_posHH3 ha (by have := j.isLt; omega))
    (flagAssignHH3 a 9 222) ?_
  intro c hc
  rw [base_eq,List.mem_append,List.mem_map,List.mem_map] at hc
  rcases hc with ⟨s,hs',rfl⟩ | ⟨l,hl',rfl⟩
  · exact SourceHH3.satHH3 (by decide) a ha h0 hg hl hs hseven rows 222 s (allSources s hs')
  · exact ⟨l,List.mem_singleton_self l,hu l hl'⟩

end FLTrial.K9L1010

namespace FLTrial.StepHH3
open FreimanLevBaseClause FreimanLevCertified FreimanLevFastRup OMA.FLBridge
open Finset (range)

theorem br_K9L1010_1 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignmentHH3 FLTrial.K9L1010.rows 222 (fun j => gapHH3 a j) (flagAssignHH3 a 9 222) 1 = true ↔ a 1 + a 2 = a 3 := by
  have hv := atom_iffHH3 (k := 9) (by decide) FLTrial.K9L1010.rows 222 a h0
    (flagAssignHH3 a 9 222) [(1,1),(2,1),(3,-1)] (by decide) ⟨1,1⟩ (by decide +kernel)
  norm_num [evalRawHH3] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1010_7 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignmentHH3 FLTrial.K9L1010.rows 222 (fun j => gapHH3 a j) (flagAssignHH3 a 9 222) 7 = true ↔ a 1 + a 3 = a 4 := by
  have hv := atom_iffHH3 (k := 9) (by decide) FLTrial.K9L1010.rows 222 a h0
    (flagAssignHH3 a 9 222) [(1,1),(3,1),(4,-1)] (by decide) ⟨7,1⟩ (by decide +kernel)
  norm_num [evalRawHH3] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1010_12 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignmentHH3 FLTrial.K9L1010.rows 222 (fun j => gapHH3 a j) (flagAssignHH3 a 9 222) 12 = true ↔ a 1 + a 4 = a 5 := by
  have hv := atom_iffHH3 (k := 9) (by decide) FLTrial.K9L1010.rows 222 a h0
    (flagAssignHH3 a 9 222) [(1,1),(4,1),(5,-1)] (by decide) ⟨12,1⟩ (by decide +kernel)
  norm_num [evalRawHH3] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem br_K9L1010_19 (a : ℕ → ℕ) (h0 : a 0 = 0) :
    assignmentHH3 FLTrial.K9L1010.rows 222 (fun j => gapHH3 a j) (flagAssignHH3 a 9 222) 19 = true ↔ a 1 + a 6 = a 7 := by
  have hv := atom_iffHH3 (k := 9) (by decide) FLTrial.K9L1010.rows 222 a h0
    (flagAssignHH3 a 9 222) [(1,1),(6,1),(7,-1)] (by decide) ⟨19,1⟩ (by decide +kernel)
  norm_num [evalRawHH3] at hv
  constructor
  · intro ht; have he := hv.mp ht; omega
  · intro ht; apply hv.mpr; omega

theorem S9_K9L1010 : ∀ a : ℕ → ℕ, StrictMonoOn a (Set.Iio 9) → a 0 = 0 → (Finset.range 9).gcd a = 1 → 16 ≤ a 8 →
    ((a 1 + a 2 = a 3 ∧ ¬ (a 1 + a 3 = a 4) ∧ a 1 + a 4 = a 5 ∧ ¬ (a 1 + a 6 = a 7))) →
    20 ≤ (restrictedSumsetHH3 ((Finset.range 9).image a)).card := by
  intro a ha h0 hg hl hb
  obtain ⟨c0, c1, c2, c3⟩ := hb
  apply FLTrial.K9L1010.orderedBase a ha h0 hg hl (by omega)
  intro lit hmem
  change lit ∈ [(1,true), (7,false), (12,true), (19,false)] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact (br_K9L1010_1 a h0).2 c0
  · exact Bool.eq_false_iff.2 (fun h => c1 ((br_K9L1010_7 a h0).1 h))
  · exact (br_K9L1010_12 a h0).2 c2
  · exact Bool.eq_false_iff.2 (fun h => c3 ((br_K9L1010_19 a h0).1 h))

end FLTrial.StepHH3

theorem sub_H3 : OMA.R_arxiv_2402_01471_R3_H4_R1_H4_R1_H4_R1.H3 := FLTrial.StepHH3.S9_K9L1010

end
end
end

theorem OMA.solution : OMA.R_arxiv_2402_01471_R3_H4_R1_H4_R1.H4 :=
  OMA.R_arxiv_2402_01471_R3_H4_R1_H4_R1_H4_R1.main sub_H1 sub_H2 sub_H3
