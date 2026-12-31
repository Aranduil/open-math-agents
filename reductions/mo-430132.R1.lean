import OMAStatements.S_mo_430132
import Mathlib

-- Reduction mo-430132.R1 of Is orthogonal polygon with crossings count NP-complete?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

open OMA.S_mo_430132
namespace OMA.R_mo_430132_R1

/-
An order certificate and an intermediate value theorem for crossing counts.

The edge starting at vertex i is vertical when d i is true. Its constant
coordinate is r i, and its other coordinate goes from r (p i) to
r (nextVertex i). Ordering all the supports together is harmless since
all the comparisons of interest are between supports on the same axis.

The geometric equivalence below allows ties before ranking. For a fixed
choice of the edge directions, adjacent exchanges change the score by
zero or two, so only bounds and parity are needed in the positive case.
The final part proves composition for the finite-stack complexity model.

The parity observation and the suggestion to use binary common
supersequences were made on the problem board by @accorneroluca and
@alinamuliak, respectively. The proofs here are independent.
-/

-- Polynomial time for the specified verifier. The bits d and the unary
-- entries of the rank vector are read from the certificate.
def H1 : Prop := by
  classical
  exact ∃ v : Word × Word → Bool, IsPolynomialTime encodePair (fun b => [b]) v ∧
    ∀ x w : Word, v (x,w) = true ↔ ∃ (t : Word) (N : ℕ),
      x = encodePair (t, Computability.encodingNatBool.encode N) ∧ 4 ≤ t.length ∧
      ∃ (p : Fin t.length → Fin t.length) (d : Fin t.length → Bool) (r : Fin t.length → Fin t.length),
      w = List.ofFn d ++ (List.ofFn r).flatMap (fun k => List.replicate k.val true ++ [false]) ∧
      (∀ i, p (nextVertex i) = i) ∧
      (∀ i, d (nextVertex i) = !d i) ∧ Function.Injective r ∧
      (∀ i, t.get (nextVertex i) = ((!d i) == (decide (r (p i) < r (nextVertex i)) ==
        decide (r i < r (nextVertex (nextVertex i)))))) ∧
      (Finset.univ.filter fun ij : Fin t.length × Fin t.length =>
        let i := ij.1
        let j := ij.2
        i < j ∧ d i ≠ d j ∧ InOpenInterval (r j) (r (p i)) (r (nextVertex i)) ∧
          InOpenInterval (r i) (r (p j)) (r (nextVertex j))).card = N

-- Binary shortest common supersequence with a unary budget.
-- See Räihä and Ukkonen (1981), doi.org/10.1016/0304-3975(81)90075-X.
-- A general budget may be capped at the total length of the strings.
def H2 : Prop :=
  ∀ L : Language, InNP L → Reduces L
    {x | ∃ (ws : List Word) (k : ℕ),
      x = encodePair (ws.flatMap (fun w => encodePair (w, [])), List.replicate k true) ∧
      ∃ y : Word, y.length ≤ k ∧ ∀ w ∈ ws, w.Sublist y}

-- A polynomial map with a gap in the maximum score. Positive instances
-- also supply an order below the threshold with matching parity.
def H3 : Prop := by
  classical
  let S : Language := {x | ∃ (ws : List Word) (k : ℕ),
      x = encodePair (ws.flatMap (fun w => encodePair (w, [])), List.replicate k true) ∧
      ∃ y : Word, y.length ≤ k ∧ ∀ w ∈ ws, w.Sublist y}
  exact ∃ f : Word → Word, IsPolynomialTime id id f ∧ ∀ x : Word,
    ∃ (t : Word) (N : ℕ) (p : Fin t.length → Fin t.length),
    f x = encodePair (t, Computability.encodingNatBool.encode N) ∧ 4 ≤ t.length ∧
    (∀ i, p (nextVertex i) = i) ∧
    let ok (d : Fin t.length → Bool) (r : Fin t.length → Fin t.length) :=
      (∀ i, d (nextVertex i) = !d i) ∧ Function.Injective r ∧
      (∀ i, t.get (nextVertex i) = ((!d i) == (decide (r (p i) < r (nextVertex i)) ==
        decide (r i < r (nextVertex (nextVertex i))))))
    let C (r : Fin t.length → Fin t.length) (d : Fin t.length → Bool) :=
      (Finset.univ.filter fun ij : Fin t.length × Fin t.length =>
        let i := ij.1
        let j := ij.2
        i < j ∧ d i ≠ d j ∧ InOpenInterval (r j) (r (p i)) (r (nextVertex i)) ∧
          InOpenInterval (r i) (r (p j)) (r (nextVertex j))).card
    (x ∈ S → ∃ d r s, ok d r ∧ ok d s ∧
      (∀ i, r (p i) < r (nextVertex i) ↔ s (p i) < s (nextVertex i)) ∧
      C r d ≤ N ∧ N ≤ C s d ∧ C r d % 2 = N % 2) ∧
    (x ∉ S → ∀ d r, ok d r → C r d < N)

-- Decoding uniqueness and witness size.
lemma pair_unique {a b c d : Word} (h : encodePair (a,b) = encodePair (c,d)) :
    a = c ∧ b = d := by
  induction a generalizing c with
  | nil => cases c <;> simp [encodePair] at h ⊢
           assumption
  | cons i a ih =>
    cases c with
    | nil => simp [encodePair] at h
    | cons j c =>
      simp [encodePair] at h
      have e : encodePair (a,b) = encodePair (c,d) := h.2
      obtain ⟨rfl,rfl⟩ := ih e
      simp [h.1]

lemma pair_len (a b : Word) : (encodePair (a,b)).length = 2*a.length + 1 + b.length := by
  induction a with
  | nil => simp [encodePair, Nat.add_comm]
  | cons i a ih =>
    simp only [encodePair, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at *
    omega

lemma cert_len {n : ℕ} (ks : List (Fin n)) :
    (ks.flatMap (fun k => List.replicate k.val true ++ [false])).length ≤ ks.length * n := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.flatMap_cons, List.length_append, List.length_append, List.length_replicate,
        List.length_cons, List.length_cons, Nat.succ_mul]
    simp only [List.length_nil]
    omega

-- The predecessor permutation and a stable ordering of the supports.
lemma cyc {n : ℕ} (hn : 4 ≤ n) : ∃ p : Fin n → Fin n,
    (∀ i, p (nextVertex i) = i) ∧ (∀ i, nextVertex (p i) = i) ∧
    (∀ i, p i ≠ nextVertex i) := by
  have step (i : Fin n) :
      (nextVertex i).val = if i.val + 1 < n then i.val + 1 else 0 := by
    unfold nextVertex
    simp only
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [show i.val + 1 = n by omega, Nat.mod_self]
  let p := fun i : Fin n => (⟨if i.val = 0 then n - 1 else i.val - 1, by split <;> omega⟩ : Fin n)
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i
    ext
    by_cases h : i.val + 1 < n <;> simp [p, step, h]
    omega
  · intro i
    ext
    simp only [step, p]
    split_ifs <;> omega
  · intro i e
    have h := congrArg Fin.val e
    simp only [step, p] at h
    split_ifs at h <;> omega

lemma ranked {n : ℕ} (x : Fin n → Fin n) :
    ∃ r : Fin n → Fin n, Function.Injective r ∧ ∀ i j, x i < x j → r i < r j := by
  let key (i : Fin n) := (x i).val * n + i.val
  have lt (i j : Fin n) (h : x i < x j) : key i < key j := by
    have h' := Nat.mul_le_mul_right n (show (x i).val + 1 ≤ (x j).val from h)
    rw [Nat.add_mul, one_mul] at h'
    unfold key
    omega
  have inj : Function.Injective key := by
    intro i j e
    rcases lt_trichotomy (x i) (x j) with h | h | h
    · exact False.elim ((lt i j h).ne e)
    · unfold key at e
      rw [h] at e
      exact Fin.ext (Nat.add_left_cancel e)
    · exact False.elim ((lt j i h).ne e.symm)
  let cut (i : Fin n) := Finset.univ.filter fun j => key j < key i
  have cs (i : Fin n) : (cut i).card < n := by
    have h : cut i ⊂ Finset.univ := by
      exact ⟨Finset.subset_univ _, fun e => by have bad := e (Finset.mem_univ i); simp [cut] at bad⟩
    simpa using Finset.card_lt_card h
  let r := fun i => (⟨(cut i).card, cs i⟩ : Fin n)
  have mono (i j) (h : key i < key j) : r i < r j := by
    change (cut i).card < (cut j).card
    apply Finset.card_lt_card
    constructor
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 h⟩
    · intro e
      have hi := e (show i ∈ cut j by simp [cut, h])
      simp [cut] at hi
  refine ⟨r, ?_, fun i j h => mono i j (lt i j h)⟩
  intro i j e
  rcases lt_trichotomy (key i) (key j) with h | h | h
  · exact False.elim ((mono i j h).ne e)
  · exact inj h
  · exact False.elim ((mono j i h).ne e.symm)

lemma preserves_between {n : ℕ} {x r : Fin n → Fin n}
    (h : ∀ i j, x i < x j → r i < r j) {i j k : Fin n}
    (b : InOpenInterval (x i) (x j) (x k)) :
    InOpenInterval (r i) (r j) (r k) := by
  simp only [InOpenInterval, min_lt_iff, lt_max_iff] at *
  rcases b with ⟨b₁,b₂⟩
  exact ⟨b₁.imp (h j i) (h k i), b₂.imp (h i j) (h i k)⟩

lemma reflects_closed {n : ℕ} {x r : Fin n → Fin n}
    (h : ∀ i j, x i < x j → r i < r j) {i j k : Fin n}
    (b : InOpenInterval (r i) (r j) (r k)) :
    min (x j) (x k) ≤ x i ∧ x i ≤ max (x j) (x k) := by
  simp only [InOpenInterval, min_lt_iff, lt_max_iff] at b
  constructor
  · by_contra! e
    rw [lt_min_iff] at e
    rcases b.1 with a|a
    · exact (h _ _ e.1).not_ge a.le
    · exact (h _ _ e.2).not_ge a.le
  · by_contra! e
    rw [max_lt_iff] at e
    rcases b.2 with a|a
    · exact (h _ _ e.1).not_ge a.le
    · exact (h _ _ e.2).not_ge a.le

-- Local coordinate calculations.
lemma pointTurn {n : ℕ} (v t : Bool) (a b c d : Fin n)
    (hac : a ≠ c) (hbd : b ≠ d) :
    let P : GridPoint n := if v then (b,a) else (a,b)
    let Q : GridPoint n := if v then (b,c) else (c,b)
    let R : GridPoint n := if v then (d,c) else (c,d)
    (if t then 0 < signedTurn P Q R else signedTurn P Q R < 0) ↔
      t = ((!v) == (decide (a < c) == decide (b < d))) := by
  have h1 : ((c.val : ℤ) - a.val) * ((d.val : ℤ) - b.val) > 0 ↔
      ((a < c ∧ b < d) ∨ (c < a ∧ d < b)) := by
    rw [gt_iff_lt, mul_pos_iff]
    omega
  have h2 : ((c.val : ℤ) - a.val) * ((d.val : ℤ) - b.val) < 0 ↔
      ((a < c ∧ d < b) ∨ (c < a ∧ b < d)) := by
    rw [mul_neg_iff]
    omega
  by_cases h : a < c <;> by_cases k : b < d <;> cases v <;> cases t <;>
    simp [signedTurn, h, k] <;> omega

lemma pointCross {n : ℕ} (v w : Bool) (a b c e f g : Fin n)
    (hac : a ≠ c) (heg : e ≠ g) :
    IsProperCrossing (if v then (b,a) else (a,b)) (if v then (b,c) else (c,b))
      (if w then (f,e) else (e,f)) (if w then (f,g) else (g,f)) ↔
    v ≠ w ∧ InOpenInterval f a c ∧ InOpenInterval b e g := by
  cases v <;> cases w <;> simp [IsProperCrossing, hac, heg, and_comm]

lemma pointMeet {n : ℕ} (v w : Bool) (a b c e f g : Fin n)
    (hv : v ≠ w) (hf : min a c ≤ f ∧ f ≤ max a c) (hb : min e g ≤ b ∧ b ≤ max e g) :
    ∃ z, LiesOnSide z (if v then (b,a) else (a,b)) (if v then (b,c) else (c,b)) ∧
      LiesOnSide z (if w then (f,e) else (e,f)) (if w then (f,g) else (g,f)) := by
  cases v <;> cases w <;> try contradiction
  · exact ⟨(f,b), by simp [LiesOnSide, hf.1, hf.2, hb.1, hb.2]⟩
  · exact ⟨(b,f), by simp [LiesOnSide, hf.1, hf.2, hb.1, hb.2]⟩

lemma pointContact {n : ℕ} (v w : Bool) (a b c e f g : Fin n)
    (bf : b ≠ f) (fa : f ≠ a) (fc : f ≠ c) (be : b ≠ e) (bg : b ≠ g)
    (meet : ∃ z, LiesOnSide z (if v then (b,a) else (a,b)) (if v then (b,c) else (c,b)) ∧
      LiesOnSide z (if w then (f,e) else (e,f)) (if w then (f,g) else (g,f))) :
    IsProperCrossing (if v then (b,a) else (a,b)) (if v then (b,c) else (c,b))
      (if w then (f,e) else (e,f)) (if w then (f,g) else (g,f)) := by
  obtain ⟨⟨x,y⟩, h, k⟩ := meet
  cases v <;> cases w <;>
    simp [LiesOnSide, IsProperCrossing, InOpenInterval, min_def, max_def] at h k ⊢ <;>
    split_ifs at * <;> omega

lemma directions {t : Word} {z : Fin t.length → GridPoint t.length}
    (h : IsPolygonRealization t z) :
    ∃ d : Fin t.length → Bool, (∀ i, d (nextVertex i) = !d i) ∧
      ∀ i, if d i then
        (z i).1 = (z (nextVertex i)).1 ∧ (z i).2 ≠ (z (nextVertex i)).2
      else (z i).2 = (z (nextVertex i)).2 ∧ (z i).1 ≠ (z (nextVertex i)).1 := by
  let d := fun i => decide ((z i).1 = (z (nextVertex i)).1)
  have sides (i) := h.2.1 i
  refine ⟨d, ?_, ?_⟩
  · intro i
    have hi := h.2.2.1 i
    rcases sides i with a|a <;> rcases sides (nextVertex i) with b|b <;>
      simp [d, a.1, a.2, b.1, b.2] <;>
      simp [signedTurn, a.1, b.1] at hi
    exact fun e => a.2 (e.trans b.1.symm)
  · intro i
    rcases sides i with a|a
    · simpa only [d, decide_eq_true a.1, if_true] using a
    · simpa only [d, decide_eq_false a.2, Bool.false_eq_true, if_false] using a

lemma project {t : Word} {z : Fin t.length → GridPoint t.length}
    (h : IsPolygonRealization t z) (p : Fin t.length → Fin t.length)
    (hp : ∀ i, nextVertex (p i) = i) :
    ∃ (d : Fin t.length → Bool) (x : Fin t.length → Fin t.length),
    (∀ i, d (nextVertex i) = !d i) ∧
    (∀ i, z i = if d i then (x i,x (p i)) else (x (p i),x i)) ∧
    (∀ i, x (p i) ≠ x (nextVertex i)) := by
  obtain ⟨d, alt, sides⟩ := directions h
  let x (i) := if d i then (z i).1 else (z i).2
  refine ⟨d, x, alt, ?_, ?_⟩
  · intro i
    have a := sides (p i)
    have b := alt (p i)
    rw [hp] at a b
    cases hd : d (p i) <;> simp [x, b, hd] at a ⊢ <;> rw [a.1]
  · intro i
    have a := sides (p i)
    have b := alt (p i)
    have c := sides i
    rw [hp] at a b
    cases hd : d (p i) <;> simp [x, alt i, b, hd] at a c ⊢ <;> rw [a.1] <;> exact c.2

lemma ends {n : ℕ} {p x : Fin n → Fin n} {d : Fin n → Bool}
    {z : Fin n → GridPoint n} (hp : ∀ i, p (nextVertex i) = i)
    (alt : ∀ i, d (nextVertex i) = !d i)
    (e : ∀ i, z i = if d i then (x i,x (p i)) else (x (p i),x i)) (i : Fin n) :
    z (nextVertex i) = (if d i then (x i,x (nextVertex i)) else (x (nextVertex i),x i)) ∧
    z (nextVertex (nextVertex i)) = (if d i then (x (nextVertex (nextVertex i)),x (nextVertex i))
      else (x (nextVertex i),x (nextVertex (nextVertex i)))) := by
  cases hd : d i <;> simp [e, alt, hp, hd]

lemma turn_rule {n : ℕ} {p x : Fin n → Fin n} {d : Fin n → Bool}
    {z : Fin n → GridPoint n} (hp : ∀ i, p (nextVertex i) = i)
    (alt : ∀ i, d (nextVertex i) = !d i)
    (e : ∀ i, z i = if d i then (x i,x (p i)) else (x (p i),x i))
    (ne : ∀ i, x (p i) ≠ x (nextVertex i)) (i : Fin n) (t : Bool) :
    (let k := signedTurn (z i) (z (nextVertex i)) (z (nextVertex (nextVertex i)))
     if t then 0 < k else k < 0) ↔
      t = ((!d i) == (decide (x (p i) < x (nextVertex i)) ==
        decide (x i < x (nextVertex (nextVertex i))))) := by
  obtain ⟨a,b⟩ := ends hp alt e i
  rw [e i, a, b]
  exact pointTurn _ _ _ _ _ _ (ne i) (by simpa only [hp] using ne (nextVertex i))

lemma cross_rule {n : ℕ} {p x : Fin n → Fin n} {d : Fin n → Bool}
    {z : Fin n → GridPoint n} (hp : ∀ i, p (nextVertex i) = i)
    (alt : ∀ i, d (nextVertex i) = !d i)
    (e : ∀ i, z i = if d i then (x i,x (p i)) else (x (p i),x i))
    (ne : ∀ i, x (p i) ≠ x (nextVertex i)) (i j : Fin n) :
    IsProperCrossing (z i) (z (nextVertex i)) (z j) (z (nextVertex j)) ↔
      d i ≠ d j ∧ InOpenInterval (x j) (x (p i)) (x (nextVertex i)) ∧
        InOpenInterval (x i) (x (p j)) (x (nextVertex j)) := by
  rw [e i, (ends hp alt e i).1, e j, (ends hp alt e j).1]
  exact pointCross _ _ _ _ _ _ _ _ (ne i) (ne j)

-- Strict comparisons survive ranking. A crossing after ranking gives
-- a closed intersection before ranking, which must already be proper.
lemma ties {t : Word} {z : Fin t.length → GridPoint t.length}
    (h : IsPolygonRealization t z) {p x r : Fin t.length → Fin t.length}
    {d : Fin t.length → Bool} (hp : ∀ i, p (nextVertex i) = i)
    (alt : ∀ i, d (nextVertex i) = !d i)
    (e : ∀ i, z i = if d i then (x i,x (p i)) else (x (p i),x i))
    (ne : ∀ i, x (p i) ≠ x (nextVertex i))
    (mono : ∀ i j, x i < x j → r i < r j) (i j : Fin t.length) :
    IsProperCrossing (z i) (z (nextVertex i)) (z j) (z (nextVertex j)) ↔
      d i ≠ d j ∧ InOpenInterval (r j) (r (p i)) (r (nextVertex i)) ∧
        InOpenInterval (r i) (r (p j)) (r (nextVertex j)) := by
  constructor
  · intro cross
    obtain ⟨a,b,c⟩ := (cross_rule hp alt e ne i j).mp cross
    exact ⟨a, preserves_between mono b, preserves_between mono c⟩
  · rintro ⟨a,b,c⟩
    have ni : nextVertex i ≠ j := by
      rintro rfl
      simp [InOpenInterval] at b
      omega
    have nj : nextVertex j ≠ i := by
      rintro rfl
      simp [InOpenInterval] at c
      omega
    apply h.2.2.2 i j (fun eq => a (congrArg _ eq)) ni nj
    rw [e i, (ends hp alt e i).1, e j, (ends hp alt e j).1]
    exact pointMeet _ _ _ _ _ _ _ _ a (reflects_closed mono b) (reflects_closed mono c)

lemma realize {t : Word} {p r : Fin t.length → Fin t.length}
    {d : Fin t.length → Bool} {z : Fin t.length → GridPoint t.length}
    (hp : ∀ i, p (nextVertex i) = i) (ph : ∀ i, nextVertex (p i) = i)
    (pn : ∀ i, p i ≠ nextVertex i)
    (inj : Function.Injective r) (alt : ∀ i, d (nextVertex i) = !d i)
    (e : ∀ i, z i = if d i then (r i,r (p i)) else (r (p i),r i))
    (turn : ∀ i, t.get (nextVertex i) = ((!d i) == (decide (r (p i) < r (nextVertex i)) ==
        decide (r i < r (nextVertex (nextVertex i)))))) :
    IsPolygonRealization t z := by
  have ne (i) := inj.ne (pn i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    have bad (h1 : i = p j) (h2 : p i = j) : False := by
      apply pn i
      rw [h2, h1, ph]
    rw [e i, e j] at hij
    cases a : d i <;> cases b : d j <;>
      simp [a,b,inj.eq_iff] at hij
    · exact hij.2
    · exact False.elim (bad hij.2 hij.1)
    · exact False.elim (bad hij.1 hij.2)
    · exact hij.1
  · intro i
    rw [e i, (ends hp alt e i).1]
    cases a : d i <;> simp [IsAxisAlignedSide, ne]
  · intro i
    exact (turn_rule hp alt e ne i _).mpr (turn i)
  · intro i j ij ni nj
    have neq (u v) (h : nextVertex v ≠ u) : v ≠ p u := by
      intro eq
      have e' := congrArg nextVertex eq
      rw [ph] at e'
      exact h e'
    rw [e i, (ends hp alt e i).1, e j, (ends hp alt e j).1]
    exact pointContact _ _ _ _ _ _ _ _ (inj.ne ij) (inj.ne (neq i j nj))
      (inj.ne ni.symm) (inj.ne (neq j i ni)) (inj.ne nj.symm)

open scoped Classical in
lemma ordered_iff (t : Word) (N : ℕ) (hn : 4 ≤ t.length) :
    (∃ z : Fin t.length → GridPoint t.length, IsPolygonRealization t z ∧ crossingCount z = N) ↔
    ∃ (p : Fin t.length → Fin t.length) (d : Fin t.length → Bool) (r : Fin t.length → Fin t.length),
      (∀ i, p (nextVertex i) = i) ∧
      (∀ i, d (nextVertex i) = !d i) ∧ Function.Injective r ∧
      (∀ i, t.get (nextVertex i) = ((!d i) == (decide (r (p i) < r (nextVertex i)) ==
        decide (r i < r (nextVertex (nextVertex i)))))) ∧
      (Finset.univ.filter fun ij : Fin t.length × Fin t.length =>
        let i := ij.1
        let j := ij.2
        i < j ∧ d i ≠ d j ∧ InOpenInterval (r j) (r (p i)) (r (nextVertex i)) ∧
          InOpenInterval (r i) (r (p j)) (r (nextVertex j))).card = N := by
  classical
  obtain ⟨q,hq,qh,qn⟩ := cyc hn
  constructor
  · rintro ⟨z,h,hc⟩
    obtain ⟨d,x,alt,e,ne⟩ := project h q qh
    obtain ⟨r,inj,mono⟩ := ranked x
    have cmp (i) : decide (r (q i) < r (nextVertex i)) = decide (x (q i) < x (nextVertex i)) := by
      rcases (ne i).lt_or_gt with a|a
      · simp [a, mono _ _ a]
      · simp [a.not_gt, (mono _ _ a).not_gt]
    refine ⟨q,d,r,hq,alt,inj,?_,?_⟩
    · intro i
      have cmp' := cmp (nextVertex i)
      rw [hq] at cmp'
      rw [cmp i, cmp']
      exact (turn_rule hq alt e ne i _).mp (h.2.2.1 i)
    · rw [← hc]
      unfold crossingCount
      congr 1
      ext ⟨i,j⟩
      simp only [Finset.mem_filter, ties h hq alt e ne mono]
  · rintro ⟨p,d,r,hp,alt,inj,turn,hc⟩
    have eq : p = q := by
      funext i
      calc
        p i = p (nextVertex (q i)) := congrArg p (qh i).symm
        _ = q i := hp _
    subst p
    let z (i) : GridPoint t.length := if d i then (r i,r (q i)) else (r (q i),r i)
    have e : ∀ i, z i = if d i then (r i,r (q i)) else (r (q i),r i) := fun _ => rfl
    refine ⟨z, realize hq qh qn inj alt e turn, ?_⟩
    rw [← hc]
    unfold crossingCount
    congr 1
    ext ⟨i,j⟩
    simp only [Finset.mem_filter, cross_rule hq alt e (fun i => inj.ne (qn i))]

-- Count the pairs toggled by a single exchange. A marks each affected
-- pair in the direction of the changing comparison, before sorting indices.
lemma count_change {n : ℕ} (S T A : Finset (Fin n × Fin n))
    (ha : ∀ i j, (i,j) ∈ A → (j,i) ∉ A)
    (hd : ∀ i j, ((i,j) ∈ S ↔ (i,j) ∉ T) ↔ i < j ∧ ((i,j) ∈ A ∨ (j,i) ∈ A))
    (hc : A.card = 0 ∨ A.card = 2) :
    S.card = T.card ∨ S.card + 2 = T.card ∨ T.card + 2 = S.card := by
  let D := (S \ T) ∪ (T \ S)
  have spec (i j : Fin n) : (i,j) ∈ D ↔ i < j ∧ ((i,j) ∈ A ∨ (j,i) ∈ A) := by
    rw [← hd]
    simp only [D, Finset.mem_union, Finset.mem_sdiff]
    tauto
  let f := fun ij : Fin n × Fin n => if ij.1 < ij.2 then ij else ij.swap
  have card : A.card = D.card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · rintro ⟨i,j⟩ h
      have ne : i ≠ j := by rintro rfl; exact ha i i h h
      rcases ne.lt_or_gt with l | l
      · simpa only [f, if_pos l] using (spec i j).mpr ⟨l, Or.inl h⟩
      · simpa only [f, if_neg l.not_gt, Prod.swap_prod_mk] using (spec j i).mpr ⟨l, Or.inr h⟩
    · rintro ⟨i,j⟩ h ⟨k,l⟩ g e
      simp only [f, Prod.swap_prod_mk] at e
      split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl,rfl⟩ := e <;>
        first | rfl | exact False.elim (ha i j h g)
    · rintro ⟨i,j⟩ h
      obtain ⟨l, h|h⟩ := (spec i j).mp h
      · exact ⟨(i,j),h,if_pos l⟩
      · exact ⟨(j,i),h,if_neg l.not_gt⟩
  have dis : Disjoint (S \ T) (T \ S) := by
    simp only [Finset.disjoint_left, Finset.mem_sdiff]
    tauto
  unfold D at card
  rw [Finset.card_union_of_disjoint dis] at card
  have a := Finset.card_sdiff_add_card_inter S T
  have b := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm] at b
  omega

lemma row_count {n : ℕ} (a b : Fin n) (ne : a ≠ b) (P : Fin n → Prop) [DecidablePred P] :
    (∑ j : Fin n, if (j = a ∨ j = b) ∧ P j then 1 else 0) =
    (if P a then 1 else 0) + (if P b then 1 else 0) := by
  have eq (j : Fin n) :
      (if (j = a ∨ j = b) ∧ P j then 1 else 0) =
      (if j = a then (if P a then 1 else 0) else 0) +
      (if j = b then (if P b then 1 else 0) else 0) := by
    by_cases h : j = a
    · subst j; simp [ne]
    by_cases k : j = b
    · subst j; simp [ne.symm]
    simp [h,k]
  simp_rw [eq, Finset.sum_add_distrib]
  simp

open scoped Classical in
lemma endpoints {n : ℕ} (a b c d : Fin n)
    (_ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    let k := (if InOpenInterval a c d then 1 else 0) + (if InOpenInterval b c d then 1 else 0) +
      ((if InOpenInterval c a b then 1 else 0) + (if InOpenInterval d a b then 1 else 0))
    k = 0 ∨ k = 2 := by
  simp only [InOpenInterval, min_lt_iff, lt_max_iff]
  split_ifs <;> omega

-- The marked pairs come from endpoints inside the other interval.
open scoped Classical in
lemma toggle_size {n : ℕ} {p u : Fin n → Fin n} {a b : Fin n} {r : Fin n → Fin n}
    (inj : Function.Injective r) (ab : a ≠ b)
    (ne : ∀ i, p i ≠ u i)
    (h1 : p a ≠ p b) (h2 : p a ≠ u b) (h3 : u a ≠ p b) (h4 : u a ≠ u b) :
    let A := Finset.univ.filter fun ij : Fin n × Fin n =>
      ((ij.1 = a ∧ (ij.2 = p b ∨ ij.2 = u b)) ∨ (ij.1 = b ∧ (ij.2 = p a ∨ ij.2 = u a))) ∧
        InOpenInterval (r ij.2) (r (p ij.1)) (r (u ij.1))
    A.card = 0 ∨ A.card = 2 := by
  let E (i j) := if InOpenInterval (r j) (r (p i)) (r (u i)) then 1 else 0
  let F (i j : Fin n) := if ((i = a ∧ (j = p b ∨ j = u b)) ∨ (i = b ∧ (j = p a ∨ j = u a))) ∧
        InOpenInterval (r j) (r (p i)) (r (u i)) then 1 else 0
  let K := E a (p b) + E a (u b)
  let L := E b (p a) + E b (u a)
  have rows (i : Fin n) : (∑ j : Fin n, F i j) =
      (if i = a then K else 0) + (if i = b then L else 0) := by
    by_cases h : i = a
    · subst i
      simpa [F,K,E,ab] using row_count (p b) (u b) (ne b)
        (fun j => InOpenInterval (r j) (r (p a)) (r (u a)))
    by_cases k : i = b
    · subst i
      simpa [F,L,E,ab.symm] using row_count (p a) (u a) (ne a)
        (fun j => InOpenInterval (r j) (r (p b)) (r (u b)))
    simp [F,h,k]
  intro A
  have total : A.card = K + L := by
    calc
      A.card = ∑ ij : Fin n × Fin n, F ij.1 ij.2 := by simp [A,F,Finset.sum_boole]
      _ = K + L := by rw [Fintype.sum_prod_type]; simp_rw [rows]; simp [Finset.sum_add_distrib]
  rw [total]
  exact endpoints _ _ _ _ (inj.ne (ne b)) (inj.ne h1.symm) (inj.ne h3.symm)
    (inj.ne h2.symm) (inj.ne h4.symm) (inj.ne (ne a))

set_option maxHeartbeats 600000 in
lemma reverse_between {n : ℕ} {r s : Fin n → Fin n} {a b : Fin n}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (flip : ∀ i j, ((r i < r j) ↔ ¬ (s i < s j)) ↔ (i = a ∧ j = b ∨ i = b ∧ j = a))
    (x y z : Fin n) (yz : y ≠ z) (fixed : r y < r z ↔ s y < s z) :
    (InOpenInterval (r x) (r y) (r z) ↔ ¬ InOpenInterval (s x) (s y) (s z)) ↔
      (x = a ∧ (y = b ∨ z = b) ∨ x = b ∧ (y = a ∨ z = a)) := by
  have fh := flip y z
  have f₁ := flip x y
  have f₂ := flip x z
  have rr := hr.ne yz
  have ss := hs.ne yz
  have eq : (x = a ∧ (y = b ∨ z = b) ∨ x = b ∧ (y = a ∨ z = a)) ↔
      ((r x < r y ↔ ¬ s x < s y) ∨ (r x < r z ↔ ¬ s x < s z)) := by
    rw [f₁, f₂]
    clear fh f₁ f₂ flip rr ss fixed
    tauto
  rw [eq]
  clear fh eq
  simp only [InOpenInterval, min_lt_iff, lt_max_iff]
  by_cases e : x = y
  · subst x; omega
  by_cases k : x = z
  · subst x; omega
  have r1 := hr.ne e
  have r2 := hr.ne k
  have s1 := hs.ne e
  have s2 := hs.ne k
  have ex : ¬ ((r x < r y ↔ ¬ s x < s y) ∧ (r x < r z ↔ ¬ s x < s z)) := by
    rw [f₁, f₂]
    grind
  clear f₁ f₂ flip
  omega

lemma crossing_toggle {H X Y X' Y' M N : Prop}
    (hx : (X ↔ ¬ X') ↔ M) (hy : (Y ↔ ¬ Y') ↔ N)
    (dis : M → ¬N) (hm : M → H) (hn : N → H) :
    ((H ∧ X ∧ Y) ↔ ¬(H ∧ X' ∧ Y')) ↔ ((M ∧ Y) ∨ (N ∧ X)) := by
  by_cases m : M
  · have n := dis m
    have := hm m
    tauto
  by_cases n : N
  · have := hn n
    tauto
  tauto

open scoped Classical in
lemma jump {n : ℕ} {p u : Fin n → Fin n} {d : Fin n → Bool}
    (pu : ∀ i, p (u i) = i) (up : ∀ i, u (p i) = i)
    (pn : ∀ i, p i ≠ u i) (alt : ∀ i, d (u i) = !d i)
    {r s : Fin n → Fin n} {a b : Fin n} (ab : a ≠ b)
    (hr : Function.Injective r) (hs : Function.Injective s)
    (flip : ∀ i j, ((r i < r j) ↔ ¬ (s i < s j)) ↔ (i = a ∧ j = b ∨ i = b ∧ j = a))
    (fixed : ∀ i, r (p i) < r (u i) ↔ s (p i) < s (u i)) :
    let C := fun f : Fin n → Fin n => (Finset.univ.filter fun ij : Fin n × Fin n =>
        let i := ij.1
        let j := ij.2
        i < j ∧ d i ≠ d j ∧ InOpenInterval (f j) (f (p i)) (f (u i)) ∧
          InOpenInterval (f i) (f (p j)) (f (u j))).card
    C r = C s ∨ C r + 2 = C s ∨ C s + 2 = C r := by
  let M (i j : Fin n) := (i = a ∧ (j = p b ∨ j = u b)) ∨ (i = b ∧ (j = p a ∨ j = u a))
  let B (f : Fin n → Fin n) (i j : Fin n) := InOpenInterval (f i) (f (p j)) (f (u j))
  have pe (i j) : p i = j ↔ i = u j := ⟨fun e => by rw [← e,up], fun e => by rw [e,pu]⟩
  have ue (i j) : u i = j ↔ i = p j := ⟨fun e => by rw [← e,pu], fun e => by rw [e,up]⟩
  have back (i) : d (p i) = !d i := by
    have h := alt (p i)
    rw [up] at h
    rw [← Bool.not_not (d (p i)), ← h]
  have sw (i j) : (B r i j ↔ ¬ B s i j) ↔ M i j := by
    unfold B M
    rw [reverse_between hr hs flip i (p j) (u j) (pn j) (fixed j)]
    simp only [pe, ue]
    tauto
  have rel (i j) (h : M i j) : (d i ≠ d j ↔ d a = d b) := by
    rcases h with ⟨e, f|f⟩|⟨e,f|f⟩ <;>
      rw [e,f] <;> simp only [alt,back] <;>
      cases d a <;> cases d b <;> simp
  by_cases col : d a = d b
  · have neq (i j) (h : M i j) := (rel i j h).mpr col
    have incompat (i j) (h : M i j) (k : M j i) : False := by
      have ij := neq i j h
      rcases h with ⟨hi,_⟩|⟨hi,_⟩ <;> rcases k with ⟨hj,_⟩|⟨hj,_⟩ <;>
        simp [hi,hj,col] at ij
    have disj (i j) (a1 : p i = u j) (h : i = a ∧ j = b ∨ i = b ∧ j = a) : False := by
      have h' := flip (p (u j)) (u (u j))
      have f := fixed (u j)
      rw [pu, ← (pe i (u j)).mp a1] at h' f
      tauto
    have h2 : p a ≠ u b := fun h => disj _ _ h (.inl ⟨rfl,rfl⟩)
    have h3 : u a ≠ p b := fun h => disj _ _ h.symm (.inr ⟨rfl,rfl⟩)
    have h1 : p a ≠ p b := fun h => ab (by simpa only [up] using congrArg u h)
    have h4 : u a ≠ u b := fun h => ab (by simpa only [pu] using congrArg p h)
    let A := Finset.univ.filter fun ij : Fin n × Fin n => M ij.1 ij.2 ∧ B r ij.2 ij.1
    apply count_change _ _ A
    · intro i j h k
      exact incompat i j (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp k).2.1
    · intro i j
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases lt : i < j
      · simp only [lt, true_and]
        rw [or_comm]
        exact crossing_toggle (sw j i) (sw i j) (incompat j i)
          (fun h => (neq j i h).symm) (neq i j)
      · simp [lt]
    · exact toggle_size hr ab pn h1 h2 h3 h4
  · have same (i j) (h : d i ≠ d j) : B r i j ↔ B s i j := by
      have no : ¬ M i j := fun k => col ((rel i j k).mp h)
      have t := sw i j
      tauto
    left
    dsimp only
    apply congrArg Finset.card
    apply Finset.ext
    rintro ⟨i,j⟩
    by_cases h : d i ≠ d j
    · have x := same i j h
      have y := same j i h.symm
      unfold B at x y
      simp only [Finset.mem_filter, x,y]
    · simp [not_ne_iff.mp h]

-- A shortest inversion is an adjacent exchange. Correcting it reduces
-- the number of disagreements with the destination order.
lemma move_one {n : ℕ} (r t : Fin n → Fin n)
    (hr : Function.Injective r) (_ht : Function.Injective t)
    (h : ∃ a b, r a < r b ∧ t b < t a) :
    ∃ (a b : Fin n) (s : Fin n → Fin n), r a < r b ∧ t b < t a ∧ Function.Injective s ∧
      ∀ i j, ((r i < r j) ↔ ¬ (s i < s j)) ↔ (i = a ∧ j = b ∨ i = b ∧ j = a) := by
  let F := Finset.univ.filter fun x : Fin n × Fin n => r x.1 < r x.2 ∧ t x.2 < t x.1
  have he : F.Nonempty := by
    obtain ⟨a,b,h'⟩ := h
    exact ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩⟩
  obtain ⟨⟨a,b⟩,m,small⟩ := Finset.exists_min_image F (fun x => (r x.2).val - (r x.1).val) he
  obtain ⟨l,k⟩ : r a < r b ∧ t b < t a := (Finset.mem_filter.mp m).2
  have adj (i : Fin n) : ¬ (r a < r i ∧ r i < r b) := by
    rintro ⟨l1,l2⟩
    by_cases h1 : t i < t a
    · have e := small (a,i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l1,h1⟩)
      dsimp only at e
      omega
    · have h2 : t b < t i := lt_of_lt_of_le k (le_of_not_gt h1)
      have e := small (i,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l2,h2⟩)
      dsimp only at e
      omega
  have ab : a ≠ b := fun e => l.ne (congrArg r e)
  refine ⟨a,b,r ∘ Equiv.swap a b,l,k,hr.comp (Equiv.swap a b).injective,?_⟩
  intro i j
  have ai := adj i
  have aj := adj j
  have eia := hr.eq_iff (a := i) (b := a)
  have eib := hr.eq_iff (a := i) (b := b)
  have eja := hr.eq_iff (a := j) (b := a)
  have ejb := hr.eq_iff (a := j) (b := b)
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> omega

lemma through_orders {n : ℕ} {p u : Fin n → Fin n}
    (C : (Fin n → Fin n) → ℕ)
    (small : ∀ (x y : Fin n → Fin n) (a b : Fin n), a ≠ b →
      Function.Injective x → Function.Injective y →
      (∀ i j, ((x i < x j) ↔ ¬ (y i < y j)) ↔ (i = a ∧ j = b ∨ i = b ∧ j = a)) →
      (∀ i, x (p i) < x (u i) ↔ y (p i) < y (u i)) →
      C x = C y ∨ C x + 2 = C y ∨ C y + 2 = C x)
    (r t : Fin n → Fin n) (hr : Function.Injective r) (ht : Function.Injective t)
    (ag : ∀ i, r (p i) < r (u i) ↔ t (p i) < t (u i))
    (N : ℕ) (lo : C r ≤ N) (hi : N ≤ C t) (par : C r % 2 = N % 2) :
    ∃ s : Fin n → Fin n, Function.Injective s ∧
      (∀ i, s (p i) < s (u i) ↔ t (p i) < t (u i)) ∧ C s = N := by
  let dist (x : Fin n → Fin n) := Finset.univ.filter fun q : Fin n × Fin n =>
      x q.1 < x q.2 ∧ t q.2 < t q.1
  suffices aux : ∀ k : ℕ, ∀ x : Fin n → Fin n, (dist x).card = k →
      Function.Injective x → (∀ i, x (p i) < x (u i) ↔ t (p i) < t (u i)) →
      C x ≤ N → C x % 2 = N % 2 →
      ∃ s : Fin n → Fin n, Function.Injective s ∧
        (∀ i, s (p i) < s (u i) ↔ t (p i) < t (u i)) ∧ C s = N from
    aux _ r rfl hr ag lo par
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x kx hx cmp le mod
    by_cases done : C x = N
    · exact ⟨x,hx,cmp,done⟩
    have inv : ∃ a b, x a < x b ∧ t b < t a := by
      by_contra! h
      have incl (i j) (e : x i < x j) : t i < t j :=
        (h i j e).lt_of_ne (ht.ne (fun eq => e.ne (congrArg x eq)))
      have same : x = t := by
        funext i
        have cut (f : Fin n → Fin n) (hf : Function.Injective f) :
            (Finset.univ.filter fun j => f j < f i).card = (f i).val := by
          have eq : (Finset.univ.filter fun j => f j < f i).image f = Finset.Iio (f i) := by
            ext z
            obtain ⟨j, rfl⟩ := Finite.surjective_of_injective hf z
            simp [hf.eq_iff]
          simpa [Finset.card_image_of_injective _ hf] using congrArg Finset.card eq
        have e : (Finset.univ.filter fun j => x j < x i) =
            Finset.univ.filter fun j => t j < t i := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨incl _ _, fun l => lt_of_not_ge ?_⟩
          intro e
          rcases e.eq_or_lt with e|e
          · exact l.ne (congrArg t (hx e.symm))
          · exact l.not_ge (incl _ _ e).le
        exact Fin.ext (by rw [← cut x hx, ← cut t ht, e])
      rw [same] at le done
      omega
    obtain ⟨a,b,y,l,m,hy,flip⟩ := move_one x t hx ht inv
    have ab : a ≠ b := fun e => l.ne (congrArg _ e)
    have fix (i) : x (p i) < x (u i) ↔ y (p i) < y (u i) := by
      have f := flip (p i) (u i)
      have c := cmp i
      have no : ¬ (p i = a ∧ u i = b ∨ p i = b ∧ u i = a) := by
        rintro (⟨e,g⟩|⟨e,g⟩) <;> rw [e,g] at c <;> omega
      tauto
    have sm := small x y a b ab hx hy flip fix
    have dec : dist y ⊂ dist x := by
      constructor
      · rintro ⟨i,j⟩ h
        simp only [dist, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        refine ⟨?_,h.2⟩
        by_contra e
        have sw := (flip i j).mp (by tauto)
        rcases sw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
      · intro he
        have back : y a < y b :=
          (Finset.mem_filter.mp (he (show (a,b) ∈ dist x from
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, l,m⟩))).2.1
        exact ((flip a b).mpr (.inl ⟨rfl,rfl⟩)).mp l back
    have dk : (dist y).card < k := kx ▸ Finset.card_lt_card dec
    exact ih _ dk y rfl hy (fun i => (fix i).symm.trans (cmp i)) (by omega) (by omega)

lemma member_from_verifier (h : H1) : InNP crossingLanguage := by
  obtain ⟨v,hv,correct⟩ := h
  refine ⟨v, Polynomial.X + Polynomial.X * Polynomial.X, hv, ?_⟩
  intro x
  constructor
  · rintro ⟨t,N,rfl,hn,hz⟩
    obtain ⟨p,d,r,hp,hq⟩ := (ordered_iff t N hn).mp hz
    refine ⟨List.ofFn d ++ (List.ofFn r).flatMap (fun k => List.replicate k.val true ++ [false]),
      ?_, (correct _ _).mpr ⟨t,N,rfl,hn,p,d,r,rfl,hp,hq⟩⟩
    have len := cert_len (List.ofFn r)
    rw [List.length_ofFn] at len
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, List.length_append,
      List.length_ofFn, pair_len]
    exact Nat.add_le_add (by omega) (len.trans (Nat.mul_le_mul (by omega) (by omega)))
  · rintro ⟨w,_,yes⟩
    obtain ⟨t,N,e,hn,p,d,r,_,hp,hq⟩ := (correct _ _).mp yes
    exact ⟨t,N,e,hn,(ordered_iff t N hn).mpr ⟨p,d,r,hp,hq⟩⟩

open scoped Classical in
lemma sandwich {t : Word} (N : ℕ) (hn : 4 ≤ t.length)
    (p : Fin t.length → Fin t.length) (hp : ∀ i, p (nextVertex i) = i) :
    let ok (d : Fin t.length → Bool) (r : Fin t.length → Fin t.length) :=
      (∀ i, d (nextVertex i) = !d i) ∧ Function.Injective r ∧
      (∀ i, t.get (nextVertex i) = ((!d i) == (decide (r (p i) < r (nextVertex i)) ==
        decide (r i < r (nextVertex (nextVertex i))))))
    let C (r : Fin t.length → Fin t.length) (d : Fin t.length → Bool) :=
      (Finset.univ.filter fun ij : Fin t.length × Fin t.length =>
        let i := ij.1
        let j := ij.2
        i < j ∧ d i ≠ d j ∧ InOpenInterval (r j) (r (p i)) (r (nextVertex i)) ∧
          InOpenInterval (r i) (r (p j)) (r (nextVertex j))).card
    (∃ d r s, ok d r ∧ ok d s ∧
      (∀ i, r (p i) < r (nextVertex i) ↔ s (p i) < s (nextVertex i)) ∧
      C r d ≤ N ∧ N ≤ C s d ∧ C r d % 2 = N % 2) →
    ∃ z : Fin t.length → GridPoint t.length, IsPolygonRealization t z ∧ crossingCount z = N := by
  intro ok C
  rintro ⟨d,r,s,⟨alt,hr,_⟩,⟨_,hs,turn⟩,ag,lo,hi,par⟩
  obtain ⟨q,hq,qh,qn⟩ := cyc hn
  have eq (i) : p i = q i := by
    calc
      p i = p (nextVertex (q i)) := congrArg _ (qh i).symm
      _ = q i := hp _
  have ph (i) : nextVertex (p i) = i := by rw [eq,qh]
  have pn (i) : p i ≠ nextVertex i := by rw [eq]; exact qn i
  have jump' := fun (x y : Fin t.length → Fin t.length) (a b : Fin t.length)
      (ab : a ≠ b) (ix : Function.Injective x) (iy : Function.Injective y) =>
    jump hp ph pn alt ab ix iy
  obtain ⟨w,iw,cw,hw⟩ := through_orders (p := p) (u := nextVertex)
    (fun y => C y d) jump' r s hr hs ag N lo hi par
  refine (ordered_iff t N hn).mpr ⟨p,d,w,hp,alt,iw,?_,hw⟩
  intro i
  have e := cw (nextVertex i)
  rw [hp] at e
  simpa only [cw i, e] using turn i

-- Relabel stacks, instructions and configurations of a finite machine.
open Turing

lemma liftStacks {K K' : Type} [DecidableEq K] [DecidableEq K']
    {G : K → Type} {G' : K' → Type}
    (j : K → K') (ji : Function.Injective j) (e : ∀ k, G k ≃ G' (j k)) :
    ∃ F : ((k : K) → List (G k)) → ((k : K') → List (G' k)),
    (∀ S k, F S (j k) = (S k).map (e k)) ∧
    (∀ S k l, F (Function.update S k l) = Function.update (F S) (j k) (l.map (e k))) ∧
    ∀ (k : K) (l : List (G k)),
      F (fun i => if h : i = k then (congrArg (fun x => List (G x)) h).mpr l else []) =
        fun i => if h : i = j k then (congrArg (fun x => List (G' x)) h).mpr (l.map (e k)) else [] := by
  classical
  let F (S : (k : K) → List (G k)) (i : K') : List (G' i) :=
    if h : ∃ k, j k = i then h.choose_spec ▸ (S h.choose).map (e h.choose) else []
  have onJ (S : (k : K) → List (G k)) (k : K) : F S (j k) = (S k).map (e k) := by
    have h : ∃ l, j l = j k := ⟨k,rfl⟩
    unfold F
    rw [dif_pos h]
    have move (i l : K) (q : j i = j l) :
        (q ▸ (S i).map (e i) : List (G' (j l))) = (S l).map (e l) := by
      have eq := ji q
      subst i
      rfl
    exact move _ _ h.choose_spec
  refine ⟨F,onJ,?_,?_⟩
  · intro S k l
    funext i
    by_cases h : ∃ v, j v = i
    · obtain ⟨v,rfl⟩ := h
      by_cases eq : v = k
      · subst v; simp [onJ]
      · simp only [onJ, Function.update_of_ne eq, Function.update_of_ne (ji.ne eq)]
    · have ne : i ≠ j k := fun q => h ⟨k,q.symm⟩
      simp [F, h, Function.update_of_ne ne]
  · intro k l
    funext i
    by_cases h : ∃ v, j v = i
    · obtain ⟨v,rfl⟩ := h
      by_cases eq : v = k
      · subst v; simp [onJ]
      · simp [onJ, eq, ji.ne eq]
    · have ne : i ≠ j k := fun q => h ⟨k,q.symm⟩
      simp [F, h, ne]

lemma translate {K K' L L' V V' : Type} [DecidableEq K] [DecidableEq K']
    {G : K → Type} {G' : K' → Type}
    (j : K → K') (e : ∀ k, G k ≃ G' (j k))
    (F : ((k : K) → List (G k)) → ((k : K') → List (G' k)))
    (onJ : ∀ S k, F S (j k) = (S k).map (e k))
    (upd : ∀ S k l, F (Function.update S k l) = Function.update (F S) (j k) (l.map (e k)))
    (v : V → V') (w : V' → V) (wv : ∀ x, w (v x) = x)
    (lab : L → L') (stop : Option L') (st : TM2.Stmt G L V) :
    ∃ st' : TM2.Stmt G' L' V', ∀ x S,
      let y := TM2.stepAux st x S
      TM2.stepAux st' (v x) (F S) =
        ⟨y.l.elim stop (fun l => some (lab l)), v y.var, F y.stk⟩ := by
  induction st with
  | push k f q ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨.push (j k) (fun x => e k (f (w x))) a,?_⟩
    intro x S
    simpa only [TM2.stepAux, wv, onJ, upd, List.map_cons] using
      ha x (Function.update S k (f x :: S k))
  | peek k f q ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨.peek (j k) (fun x m => v (f (w x) (m.map (e k).symm))) a,?_⟩
    intro x S
    simpa [TM2.stepAux, wv, onJ, Option.map_map, Function.comp_def] using ha (f x (S k).head?) S
  | pop k f q ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨.pop (j k) (fun x m => v (f (w x) (m.map (e k).symm))) a,?_⟩
    intro x S
    simpa [TM2.stepAux, wv, onJ, upd, Option.map_map, Function.comp_def] using
      ha (f x (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨.load (fun x => v (f (w x))) a,?_⟩
    intro x S
    simpa only [TM2.stepAux, wv] using ha (f x) S
  | branch f q r iq ir =>
    obtain ⟨a,ha⟩ := iq
    obtain ⟨b,hb⟩ := ir
    refine ⟨.branch (fun x => f (w x)) a b,?_⟩
    intro x S
    cases h : f x
    · simpa [TM2.stepAux,wv,h] using hb x S
    · simpa [TM2.stepAux,wv,h] using ha x S
  | goto f =>
    exact ⟨.goto (fun x => lab (f (w x))), fun x S => by simp [TM2.stepAux,wv]⟩
  | halt =>
    cases stop with
    | none => exact ⟨.halt, fun x S => by simp [TM2.stepAux]⟩
    | some l => exact ⟨.goto (fun _ => l), fun x S => by simp [TM2.stepAux]⟩

lemma iter_sim {α β : Type} (f : α → Option α) (g : β → Option β) (J : α → β)
    (ok : ∀ a b, f a = some b → g (J a) = some (J b)) (k : ℕ) (a b : α)
    (run : (flip bind f)^[k] (some a) = some b) :
    (flip bind g)^[k] (some (J a)) = some (J b) := by
  induction k generalizing a with
  | zero => simp at run; simp [run]
  | succ k ih =>
    rw [Function.iterate_succ_apply] at run ⊢
    change (flip bind f)^[k] (f a) = _ at run
    change (flip bind g)^[k] (g (J a)) = _
    cases eq : f a with
    | none =>
      rw [eq, Function.iterate_fixed (show flip bind f none = none from rfl) k] at run
      contradiction
    | some c =>
      rw [eq] at run
      rw [ok a c eq]
      exact ih _ run

lemma push_bound {K L V : Type} [DecidableEq K] {G : K → Type} (st : TM2.Stmt G L V) :
    ∃ b : ℕ, ∀ x S i, ((TM2.stepAux st x S).stk i).length ≤ (S i).length + b := by
  induction st with
  | push k f q ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+1,fun x S i => ?_⟩
    rw [TM2.stepAux]
    apply (hb _ _ _).trans
    by_cases e : i = k
    · subst i; simp; omega
    · simp [Function.update_of_ne e]
  | peek k f q ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b,fun x S i => by rw [TM2.stepAux]; apply hb⟩
  | pop k f q ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b,fun x S i => ?_⟩
    rw [TM2.stepAux]
    apply (hb _ _ _).trans
    by_cases e : i = k
    · subst i; simp
    · simp [Function.update_of_ne e]
  | load f q ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b,fun x S i => by rw [TM2.stepAux]; apply hb⟩
  | branch f q r iq ir =>
    obtain ⟨b,hb⟩ := iq
    obtain ⟨c,hc⟩ := ir
    refine ⟨b+c,fun x S i => ?_⟩
    cases h : f x <;> simp only [TM2.stepAux,h,cond_true,cond_false]
    · exact (hc _ _ _).trans (by omega)
    · exact (hb _ _ _).trans (by omega)
  | goto f => exact ⟨0,fun x S i => by simp [TM2.stepAux]⟩
  | halt => exact ⟨0,fun x S i => by simp [TM2.stepAux]⟩

lemma output_bound {f : Word → Word} (A : TM2ComputableInPolyTime id id f) :
    ∃ P : Polynomial ℕ, ∀ w, (f w).length ≤ P.eval w.length := by
  let _ : Fintype A.tm.Λ := A.tm.ΛFin
  choose size step using fun l => push_bound (A.tm.m l)
  let b := Finset.univ.sup size
  have one (a c : A.tm.Cfg) (h : A.tm.step a = some c) :
      (c.stk A.tm.k₁).length ≤ (a.stk A.tm.k₁).length + b := by
    rcases a with ⟨_|l,x,S⟩
    · contradiction
    · change some (TM2.stepAux (A.tm.m l) x S) = some c at h
      cases Option.some.inj h
      exact (step l x S _).trans (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ l)) _)
  have many (a c : A.tm.Cfg) (k : ℕ)
      (h : (flip bind A.tm.step)^[k] (some a) = some c) :
      (c.stk A.tm.k₁).length ≤ (a.stk A.tm.k₁).length + k * b := by
    induction k generalizing a with
    | zero => simp at h; simp [h]
    | succ k ih =>
      rw [Function.iterate_succ_apply] at h
      change (flip bind A.tm.step)^[k] (A.tm.step a) = some c at h
      cases e : A.tm.step a with
      | none =>
        rw [e, Function.iterate_fixed (show flip bind A.tm.step none = none from rfl) k] at h
        contradiction
      | some a' =>
        rw [e] at h
        have r := ih a' h
        have q := one a a' e
        rw [Nat.succ_mul]
        omega
  refine ⟨Polynomial.X + A.time * Polynomial.C b, ?_⟩
  intro w
  let run := A.outputsFun w
  have r := many (initList A.tm (w.map A.inputAlphabet.symm))
    (haltList A.tm ((f w).map A.outputAlphabet.symm)) run.steps run.evals_in_steps
  have lim := Nat.mul_le_mul_right b run.steps_le_m
  have init (i : A.tm.K) : ((initList A.tm (w.map A.inputAlphabet.symm)).stk i).length ≤ w.length := by
    by_cases h : i = A.tm.k₀
    · subst i; simp [initList]
    · simp [initList, h]
  have hf : ((haltList A.tm ((f w).map A.outputAlphabet.symm)).stk A.tm.k₁).length = (f w).length := by
    simp [haltList]
  rw [hf] at r
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  exact r.trans (Nat.add_le_add (init _) lim)

lemma eval_bound (P : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : P.eval m ≤ P.eval n := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial k a =>
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)

-- Share the output stack of A with the input stack of B by transporting
-- symbols along the two alphabet equivalences.
lemma common_alphabet {f g : Word → Word}
    (A : TM2ComputableInPolyTime id id f) (B : TM2ComputableInPolyTime id id g) :
    let G := Sum.elim A.tm.Γ B.tm.Γ
    ∃ (j : B.tm.K → (A.tm.K ⊕ B.tm.K)) (e : ∀ k, B.tm.Γ k ≃ G (j k)),
    Function.Injective j ∧ ∀ w : Word,
      (fun i => if h : i = j B.tm.k₀ then (congrArg (fun x => List (G x)) h).mpr
        ((w.map B.inputAlphabet.symm).map (e B.tm.k₀)) else [] : ∀ i, List (G i)) =
      (fun i => if h : i = Sum.inl A.tm.k₁ then (congrArg (fun x => List (G x)) h).mpr
        (w.map A.outputAlphabet.symm) else [] : ∀ i, List (G i)) := by
  classical
  intro G
  let j := fun i : B.tm.K =>
    if i = B.tm.k₀ then Sum.inl A.tm.k₁ else Sum.inr i
  have eq : j B.tm.k₀ = Sum.inl A.tm.k₁ := by simp [j]
  have unify (a : A.tm.K ⊕ B.tm.K) (h : a = Sum.inl A.tm.k₁) :
      ∃ u : B.tm.Γ B.tm.k₀ ≃ G a, ∀ w : Word,
        (fun i => if he : i = a then (congrArg (fun x => List (G x)) he).mpr ((w.map B.inputAlphabet.symm).map u)
          else [] : ∀ i, List (G i)) =
        (fun i => if he : i = Sum.inl A.tm.k₁ then (congrArg (fun x => List (G x)) he).mpr (w.map A.outputAlphabet.symm)
          else [] : ∀ i, List (G i)) := by
    subst a
    refine ⟨B.inputAlphabet.trans A.outputAlphabet.symm,?_⟩
    intro w
    have val : (w.map B.inputAlphabet.symm).map (B.inputAlphabet.trans A.outputAlphabet.symm) =
        w.map A.outputAlphabet.symm := by simp [List.map_map, Function.comp_def]
    funext i
    by_cases hi : i = Sum.inl A.tm.k₁
    · subst i
      rw [dif_pos rfl, dif_pos rfl]
      exact val
    · rw [dif_neg hi, dif_neg hi]
  obtain ⟨u,hu⟩ := unify _ eq
  let e : ∀ k, B.tm.Γ k ≃ G (j k) := by
    intro k
    by_cases h : k = B.tm.k₀
    · subst k
      exact u
    · simp only [j, if_neg h]
      exact Equiv.refl _
  refine ⟨j,e,?_,?_⟩
  · intro i l h
    unfold j at h
    split_ifs at h <;> simp_all
  · have at0 : e B.tm.k₀ = u := by simp [e]
    intro w
    rw [at0]
    exact hu w

set_option maxHeartbeats 1500000 in
lemma compose_poly {f g : Word → Word} (ha : IsPolynomialTime id id f) (hb : IsPolynomialTime id id g) :
    IsPolynomialTime id id (g ∘ f) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  let K := A.tm.K ⊕ B.tm.K
  let G : K → Type := Sum.elim A.tm.Γ B.tm.Γ
  let L := A.tm.Λ ⊕ B.tm.Λ
  let V := A.tm.σ × B.tm.σ
  let i : A.tm.K → K := Sum.inl
  let ea : ∀ k, A.tm.Γ k ≃ G (i k) := fun _ => Equiv.refl _
  have ii : Function.Injective i := fun _ _ h => Sum.inl.inj h
  obtain ⟨j,eb,ij,common⟩ := common_alphabet A B
  obtain ⟨F,readA,writeA,singA⟩ := liftStacks i ii ea
  obtain ⟨H,readB,writeB,singB⟩ := liftStacks j ij eb
  let vA : A.tm.σ → V := fun x => (x,B.tm.initialState)
  let vB : B.tm.σ → V := fun y => (A.tm.initialState,y)
  let labA : A.tm.Λ → L := Sum.inl
  let labB : B.tm.Λ → L := Sum.inr
  let join : Option L := some (labB B.tm.main)
  choose mA simA using fun l =>
    translate i ea F readA writeA vA Prod.fst (fun _ => rfl) labA join (A.tm.m l)
  choose mB simB using fun l =>
    translate j eb H readB writeB vB Prod.snd (fun _ => rfl) labB none (B.tm.m l)
  let _ := A.tm.kFin
  let _ := B.tm.kFin
  let _ := A.tm.ΛFin
  let _ := B.tm.ΛFin
  let _ := A.tm.σFin
  let _ := B.tm.σFin
  let T : FinTM2 :=
    { K := K
      k₀ := i A.tm.k₀
      k₁ := j B.tm.k₁
      Γ := G
      Λ := L
      main := labA A.tm.main
      σ := V
      initialState := (A.tm.initialState,B.tm.initialState)
      Γk₀Fin := A.tm.Γk₀Fin
      m := Sum.elim mA mB }
  let JA (z : A.tm.Cfg) : T.Cfg :=
    ⟨z.l.elim join (fun l => some (labA l)), vA z.var,F z.stk⟩
  let JB (z : B.tm.Cfg) : T.Cfg :=
    ⟨z.l.elim none (fun l => some (labB l)), vB z.var,H z.stk⟩
  have stepA (a c : A.tm.Cfg) (h : A.tm.step a = some c) :
      T.step (JA a) = some (JA c) := by
    rcases a with ⟨_|l,x,S⟩
    · contradiction
    · change some (TM2.stepAux (A.tm.m l) x S) = some c at h
      cases Option.some.inj h
      exact congrArg some (simA l x S)
  have stepB (a c : B.tm.Cfg) (h : B.tm.step a = some c) :
      T.step (JB a) = some (JB c) := by
    rcases a with ⟨_|l,x,S⟩
    · contradiction
    · change some (TM2.stepAux (B.tm.m l) x S) = some c at h
      cases Option.some.inj h
      exact congrArg some (simB l x S)
  let inp : T.Γ T.k₀ ≃ Bool := A.inputAlphabet
  let out : T.Γ T.k₁ ≃ Bool := (eb B.tm.k₁).symm.trans B.outputAlphabet
  have start (w : Word) :
      JA (initList A.tm (w.map A.inputAlphabet.symm)) = initList T (w.map inp.symm) := by
    simp only [JA,initList]
    congr 1
    clear simA simB stepA stepB
    rw [singA]
    funext k
    by_cases hk : k = i A.tm.k₀
    · subst k
      simp [T,inp,ea, Function.comp_def]
      exact ⟨fun _ => rfl,fun _ => rfl⟩
    · simp [T,hk]
  have mid (w : Word) :
      JA (haltList A.tm (w.map A.outputAlphabet.symm)) =
      JB (initList B.tm (w.map B.inputAlphabet.symm)) := by
    simp only [JA,JB,haltList,initList]
    congr 1
    clear simA simB stepA stepB
    rw [singA, singB, common]
    funext k
    by_cases hk : k = Sum.inl A.tm.k₁
    · subst k
      simp [i,ea,Function.comp_def]
      rfl
    · simp [i,hk]
  have finish (w : Word) :
      JB (haltList B.tm (w.map B.outputAlphabet.symm)) = haltList T (w.map out.symm) := by
    simp only [JB,haltList]
    congr 1
    clear simA simB stepA stepB
    rw [singB]
    funext k
    by_cases hk : k = j B.tm.k₁
    · subst k
      simp [out,List.map_map, Function.comp_def,T]
    · simp [T,hk]
  obtain ⟨P,hP⟩ := output_bound A
  let Q := B.time.comp P + A.time
  have run (w : Word) :
      TM2OutputsInTime T (w.map inp.symm) (some ((g (f w)).map out.symm)) (Q.eval w.length) := by
    let a := A.outputsFun w
    let b := B.outputsFun (f w)
    refine ⟨⟨b.steps+a.steps,?_⟩,?_⟩
    · have fa := iter_sim A.tm.step T.step JA stepA a.steps
        (initList A.tm (w.map A.inputAlphabet.symm))
        (haltList A.tm ((f w).map A.outputAlphabet.symm)) a.evals_in_steps
      have fb := iter_sim B.tm.step T.step JB stepB b.steps
        (initList B.tm ((f w).map B.inputAlphabet.symm))
        (haltList B.tm ((g (f w)).map B.outputAlphabet.symm)) b.evals_in_steps
      rw [start,mid] at fa
      rw [finish] at fb
      rw [Function.iterate_add_apply,fa]
      exact fb
    · dsimp only [Q]
      rw [Polynomial.eval_add, Polynomial.eval_comp]
      exact Nat.add_le_add (b.steps_le_m.trans (eval_bound B.time (hP w))) a.steps_le_m
  refine ⟨{ tm := T, inputAlphabet := inp, outputAlphabet := out, time := Q, outputsFun := run },?_⟩
  intro k
  rcases k with k|k
  · exact hA k
  · exact hB k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_430132.main := by
  intro h₁ h₂ h₃
  refine ⟨member_from_verifier h₁, ?_⟩
  intro L hL
  obtain ⟨g,hg,reduce⟩ := h₂ L hL
  obtain ⟨f,hf,good⟩ := h₃
  refine ⟨f ∘ g,compose_poly hg hf,?_⟩
  intro x
  rw [reduce x, Function.comp_apply]
  obtain ⟨t,N,p,e,hn,hp,yes,no⟩ := good (g x)
  rw [e]
  constructor
  · intro h
    exact ⟨t,N,rfl,hn,sandwich N hn p hp (yes h)⟩
  · rintro ⟨t',N',eq,_,hz⟩
    obtain ⟨rfl,eq'⟩ := pair_unique eq
    have ns : N = N' := by
      have q := congrArg Computability.encodingNatBool.decode eq'
      simpa only [Computability.encodingNatBool.decode_encode, Option.some.injEq] using q
    subst N'
    obtain ⟨p',d,r,hp',alt,inj,turn,cnt⟩ := (ordered_iff t N hn).mp hz
    obtain ⟨q,_,qh,_⟩ := cyc hn
    have pe : p' = p := by
      funext i
      rw [← qh i,hp',hp]
    subst p'
    by_contra h
    exact (no h d r ⟨alt,inj,turn⟩).ne cnt

end OMA.R_mo_430132_R1
