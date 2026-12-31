import OMAStatements.S_bb25_5e13

-- Reduction bb25-5e13.R1 of BB(2,5): does the machine 2RA-4LA-1RB-4RB ever halt?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_bb25_5e13_R1

open OMA.S_bb25_5e13 State Symbol

/-
Block returns for the machine 1RB2RA4LA1RB4RB_1LB2LA3RA---0LB.
The board observations of @Nyovelt on the 14 and 21 contexts motivated
tracking both ways in which a 1 can appear inside the right word.

Both lists are nearest first. Expand the six left letters 0 through 5
as 1, 13, 123, 423, 1223, 4223 and append one cell 1 to obtain L.
Expand the five right letters 0 through 4 as 0, 1, 20, 21, 4 to obtain R.
In D the machine scans the first cell of L in state A with 20R on the
right. In U and V it has 3L on the left and R on the right and scans
0 and 1 respectively in state A. The initial V occurs at time five.

Each question asks for sets of word pairs containing the start and
closed under the displayed rules. They may be different sets. Only the
last conjunct differs. Write M for a right letter 1 or 3 followed by a
nonempty tail. At V the first question excludes the prefix 0 0 M.
The second excludes 1 j 0 M for j equal to 0 or 4. Neither question
requires showing that a next rule applies.

The intersection lets us preserve the following spacing property.
If M has a predecessor then that letter ends in a zero cell. At V,
if M comes first then the left list begins with letter 0. The first
exclusion protects the replacement of 0 0 by 3. The second protects
the replacements of 1 0 0 and 1 4 0. The proof below establishes
coverage and realizes the rules on arbitrary tails, including the
empty boundaries. Every jump advances time by at least one step.
-/

def H1 : Prop :=
  ∃ D U V : List ℕ→List ℕ→Prop, V [] [] ∧ ∀ l r : List ℕ,
  let ok := l.head? ≠ some 3 ∧ l.head? ≠ some 5
  (D [] r→V [0,0] r)∧
  (D (1::l) r→D l (4::0::r))∧
  (D (2::l) r→D l (4::4::0::r))∧
  (D (3::l) r→U (3::l) r)∧
  (D (0::3::l) r→V (1::l) (4::0::r))∧
  (ok→D (0::l) (4::r)→D l (2::r))∧
  (ok→D (0::l) (2::r)→U (2::l) r)∧
  (ok→D (0::l) (3::r)→V (2::l) r)∧
  (U l []→V (0::l) [])∧
  (U l (1::r)→D l (4::r))∧
  (U l (0::r)→V (0::l) r)∧
  (U l (4::r)→U (0::l) r)∧
  (U l (2::r)→U (1::l) r)∧
  (U l (3::r)→V (1::l) r)∧
  (V l []→D l [3])∧
  (V l [0]→D l [3])∧
  (V l [1]→D l [4,3])∧
  (V l [4]→U (0::0::l) [])∧
  (V l [3]→D l [4,1])∧
  (V l (0::1::r)→D l (4::4::r))∧
  (V l [4,1]→V (1::l) [4,0,3])∧
  (V l (0::0::r)→D l (3::r))∧
  (V l (0::4::r)→D l (2::r))∧
  (V l (0::2::r)→U (2::l) r)∧
  (V l (0::3::r)→V (2::l) r)∧
  (V l (4::0::r)→U (0::0::l) r)∧
  (V l (4::4::r)→V (1::l) r)∧
  (V l (4::2::r)→U (3::l) r)∧
  (V l (4::3::r)→V (3::l) r)∧
  (V l (2::r)→D l (4::0::r))∧
  (ok→r ≠ []→V (0::l) (3::r)→D l (2::1::r))∧
  (r ≠ []→V (0::3::l) (3::r)→D (0::0::0::1::l) (4::r))∧
  (D (4::l) r→D l (4::4::4::0::r))∧
  (D (5::l) r→U (5::l) r)∧
  (D (0::5::l) r→V (2::l) (4::0::r))∧
  (r ≠ []→V (0::5::l) (3::r)→D (0::0::0::2::l) (4::r))∧
  (V l [1,0]→D l [4,3])∧
  (V l [1,1]→D l [4,4,3])∧
  (V l [1,3]→D l [4,4,1])∧
  (V l [1,4]→D l [2,4])∧
  (V l [1,4,1]→U (5::l) [])∧
  (V l (1::2::r)→D l (4::4::0::r))∧
  (V l (1::4::4::r)→V (2::l) r)∧
  (V l (1::4::0::r)→D l (2::4::r))∧
  (V l (1::4::2::r)→U (5::l) r)∧
  (V l (1::4::3::r)→V (5::l) r)∧
  (V l (1::0::2::r)→U (4::l) r)∧
  (V l (1::0::3::r)→V (4::l) r)∧
  (V l (1::0::1::r)→D l (4::4::4::r))∧
  (V l (1::0::4::r)→D l (4::2::r))∧
  (ok→V (0::l) (1::0::0::r)→D l (2::3::r))∧
  (V (0::3::l) (1::0::0::r)→V (1::0::0::0::1::l) r)∧
  (V (0::5::l) (1::0::0::r)→V (1::0::0::0::2::l) r)∧
  (∀ i, i=1 ∨ i=3 → r≠[] → ¬V l (0::0::i::r))

def H2 : Prop :=
  ∃ D U V : List ℕ→List ℕ→Prop, V [] [] ∧ ∀ l r : List ℕ,
  let ok := l.head? ≠ some 3 ∧ l.head? ≠ some 5
  (D [] r→V [0,0] r)∧
  (D (1::l) r→D l (4::0::r))∧
  (D (2::l) r→D l (4::4::0::r))∧
  (D (3::l) r→U (3::l) r)∧
  (D (0::3::l) r→V (1::l) (4::0::r))∧
  (ok→D (0::l) (4::r)→D l (2::r))∧
  (ok→D (0::l) (2::r)→U (2::l) r)∧
  (ok→D (0::l) (3::r)→V (2::l) r)∧
  (U l []→V (0::l) [])∧
  (U l (1::r)→D l (4::r))∧
  (U l (0::r)→V (0::l) r)∧
  (U l (4::r)→U (0::l) r)∧
  (U l (2::r)→U (1::l) r)∧
  (U l (3::r)→V (1::l) r)∧
  (V l []→D l [3])∧
  (V l [0]→D l [3])∧
  (V l [1]→D l [4,3])∧
  (V l [4]→U (0::0::l) [])∧
  (V l [3]→D l [4,1])∧
  (V l (0::1::r)→D l (4::4::r))∧
  (V l [4,1]→V (1::l) [4,0,3])∧
  (V l (0::0::r)→D l (3::r))∧
  (V l (0::4::r)→D l (2::r))∧
  (V l (0::2::r)→U (2::l) r)∧
  (V l (0::3::r)→V (2::l) r)∧
  (V l (4::0::r)→U (0::0::l) r)∧
  (V l (4::4::r)→V (1::l) r)∧
  (V l (4::2::r)→U (3::l) r)∧
  (V l (4::3::r)→V (3::l) r)∧
  (V l (2::r)→D l (4::0::r))∧
  (ok→r ≠ []→V (0::l) (3::r)→D l (2::1::r))∧
  (r ≠ []→V (0::3::l) (3::r)→D (0::0::0::1::l) (4::r))∧
  (D (4::l) r→D l (4::4::4::0::r))∧
  (D (5::l) r→U (5::l) r)∧
  (D (0::5::l) r→V (2::l) (4::0::r))∧
  (r ≠ []→V (0::5::l) (3::r)→D (0::0::0::2::l) (4::r))∧
  (V l [1,0]→D l [4,3])∧
  (V l [1,1]→D l [4,4,3])∧
  (V l [1,3]→D l [4,4,1])∧
  (V l [1,4]→D l [2,4])∧
  (V l [1,4,1]→U (5::l) [])∧
  (V l (1::2::r)→D l (4::4::0::r))∧
  (V l (1::4::4::r)→V (2::l) r)∧
  (V l (1::4::0::r)→D l (2::4::r))∧
  (V l (1::4::2::r)→U (5::l) r)∧
  (V l (1::4::3::r)→V (5::l) r)∧
  (V l (1::0::2::r)→U (4::l) r)∧
  (V l (1::0::3::r)→V (4::l) r)∧
  (V l (1::0::1::r)→D l (4::4::4::r))∧
  (V l (1::0::4::r)→D l (4::2::r))∧
  (ok→V (0::l) (1::0::0::r)→D l (2::3::r))∧
  (V (0::3::l) (1::0::0::r)→V (1::0::0::0::1::l) r)∧
  (V (0::5::l) (1::0::0::r)→V (1::0::0::0::2::l) r)∧
  (∀ i j, i=1 ∨ i=3 → j=0 ∨ j=4 → r≠[] → ¬V l (1::j::0::i::r))

lemma advance {n : ℕ} {x y : Cfg} (k : ℕ) (hx : run n = some x)
    (e : Nat.rec (motive := fun _ => Option Cfg) (some x) (fun _ v => v.bind step) (k+1) = some y) :
    ∃ m > n, run m = some y := by
  have h (d : ℕ) : run (n + d) =
      Nat.rec (motive := fun _ => Option Cfg) (some x) (fun _ v => v.bind step) d := by
    induction d with
    | zero => exact hx
    | succ d ih => rw [Nat.add_succ, run, ih]
  exact ⟨n + (k+1), Nat.lt_add_of_pos_right (Nat.succ_pos k), (h _).trans e⟩

lemma continued {m n : ℕ} (h : m ≤ n) {c : Cfg} (hc : run n = some c) : run m ≠ none := by
  intro hm
  have hz : ∀ d, run (m+d) = none := by
    intro d
    induction d with
    | zero => exact hm
    | succ d ih => rw [Nat.add_succ, run, ih]; rfl
  have hf := hz (n-m)
  rw [Nat.add_sub_of_le h, hc] at hf
  contradiction

-- Intersect the two families componentwise so both exclusions hold.
lemma combine (h₁ : H1) (h₂ : H2) :
  ∃ D U V : List ℕ → List ℕ → Prop, V [] [] ∧ ∀ l r : List ℕ,
  let ok := l.head? ≠ some 3 ∧ l.head? ≠ some 5
  (D [] r → V [0,0] r) ∧
  (D (1::l) r → D l (4::0::r)) ∧
  (D (2::l) r → D l (4::4::0::r)) ∧
  (D (3::l) r → U (3::l) r) ∧
  (D (0::3::l) r → V (1::l) (4::0::r)) ∧
  (ok → D (0::l) (4::r) → D l (2::r)) ∧
  (ok → D (0::l) (2::r) → U (2::l) r) ∧
  (ok → D (0::l) (3::r) → V (2::l) r) ∧
  (U l [] → V (0::l) []) ∧
  (U l (1::r) → D l (4::r)) ∧
  (U l (0::r) → V (0::l) r) ∧
  (U l (4::r) → U (0::l) r) ∧
  (U l (2::r) → U (1::l) r) ∧
  (U l (3::r) → V (1::l) r) ∧
  (V l [] → D l [3]) ∧
  (V l [0] → D l [3]) ∧
  (V l [1] → D l [4,3]) ∧
  (V l [4] → U (0::0::l) []) ∧
  (V l [3] → D l [4,1]) ∧
  (V l (0::1::r) → D l (4::4::r)) ∧
  (V l [4,1] → V (1::l) [4,0,3]) ∧
  (V l (0::0::r) → D l (3::r)) ∧
  (V l (0::4::r) → D l (2::r)) ∧
  (V l (0::2::r) → U (2::l) r) ∧
  (V l (0::3::r) → V (2::l) r) ∧
  (V l (4::0::r) → U (0::0::l) r) ∧
  (V l (4::4::r) → V (1::l) r) ∧
  (V l (4::2::r) → U (3::l) r) ∧
  (V l (4::3::r) → V (3::l) r) ∧
  (V l (2::r) → D l (4::0::r)) ∧
  (ok → r ≠ [] → V (0::l) (3::r) → D l (2::1::r)) ∧
  (r ≠ [] → V (0::3::l) (3::r) → D (0::0::0::1::l) (4::r)) ∧
  (D (4::l) r → D l (4::4::4::0::r)) ∧
  (D (5::l) r → U (5::l) r) ∧
  (D (0::5::l) r → V (2::l) (4::0::r)) ∧
  (r ≠ [] → V (0::5::l) (3::r) → D (0::0::0::2::l) (4::r)) ∧
  (V l [1,0] → D l [4,3]) ∧
  (V l [1,1] → D l [4,4,3]) ∧
  (V l [1,3] → D l [4,4,1]) ∧
  (V l [1,4] → D l [2,4]) ∧
  (V l [1,4,1] → U (5::l) []) ∧
  (V l (1::2::r) → D l (4::4::0::r)) ∧
  (V l (1::4::4::r) → V (2::l) r) ∧
  (V l (1::4::0::r) → D l (2::4::r)) ∧
  (V l (1::4::2::r) → U (5::l) r) ∧
  (V l (1::4::3::r) → V (5::l) r) ∧
  (V l (1::0::2::r) → U (4::l) r) ∧
  (V l (1::0::3::r) → V (4::l) r) ∧
  (V l (1::0::1::r) → D l (4::4::4::r)) ∧
  (V l (1::0::4::r) → D l (4::2::r)) ∧
  (ok → V (0::l) (1::0::0::r) → D l (2::3::r)) ∧
  (V (0::3::l) (1::0::0::r) → V (1::0::0::0::1::l) r) ∧
  (V (0::5::l) (1::0::0::r) → V (1::0::0::0::2::l) r) ∧
  (∀ i, i=1 ∨ i=3 → r≠[] → ¬V l (0::0::i::r)) ∧
  (∀ i j, i=1 ∨ i=3 → j=0 ∨ j=4 → r≠[] → ¬V l (1::j::0::i::r)) := by
  obtain ⟨D₁,U₁,V₁,s₁,c₁⟩ := h₁
  obtain ⟨D₂,U₂,V₂,s₂,c₂⟩ := h₂
  refine ⟨fun l r => D₁ l r ∧ D₂ l r, fun l r => U₁ l r ∧ U₂ l r,
    fun l r => V₁ l r ∧ V₂ l r, ⟨s₁,s₂⟩, ?_⟩
  intro l r
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,
    a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34,a35,a36,
    a37,a38,a39,a40,a41,a42,a43,a44,a45,a46,a47,a48,a49,a50,a51,a52,a53,ha⟩ := c₁ l r
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,
    b19,b20,b21,b22,b23,b24,b25,b26,b27,b28,b29,b30,b31,b32,b33,b34,b35,b36,
    b37,b38,b39,b40,b41,b42,b43,b44,b45,b46,b47,b48,b49,b50,b51,b52,b53,hb⟩ := c₂ l r
  exact ⟨
      fun p => ⟨a1 p.1, b1 p.2⟩,
      fun p => ⟨a2 p.1, b2 p.2⟩,
      fun p => ⟨a3 p.1, b3 p.2⟩,
      fun p => ⟨a4 p.1, b4 p.2⟩,
      fun p => ⟨a5 p.1, b5 p.2⟩,
      fun h p => ⟨a6 h p.1, b6 h p.2⟩,
      fun h p => ⟨a7 h p.1, b7 h p.2⟩,
      fun h p => ⟨a8 h p.1, b8 h p.2⟩,
      fun p => ⟨a9 p.1, b9 p.2⟩,
      fun p => ⟨a10 p.1, b10 p.2⟩,
      fun p => ⟨a11 p.1, b11 p.2⟩,
      fun p => ⟨a12 p.1, b12 p.2⟩,
      fun p => ⟨a13 p.1, b13 p.2⟩,
      fun p => ⟨a14 p.1, b14 p.2⟩,
      fun p => ⟨a15 p.1, b15 p.2⟩,
      fun p => ⟨a16 p.1, b16 p.2⟩,
      fun p => ⟨a17 p.1, b17 p.2⟩,
      fun p => ⟨a18 p.1, b18 p.2⟩,
      fun p => ⟨a19 p.1, b19 p.2⟩,
      fun p => ⟨a20 p.1, b20 p.2⟩,
      fun p => ⟨a21 p.1, b21 p.2⟩,
      fun p => ⟨a22 p.1, b22 p.2⟩,
      fun p => ⟨a23 p.1, b23 p.2⟩,
      fun p => ⟨a24 p.1, b24 p.2⟩,
      fun p => ⟨a25 p.1, b25 p.2⟩,
      fun p => ⟨a26 p.1, b26 p.2⟩,
      fun p => ⟨a27 p.1, b27 p.2⟩,
      fun p => ⟨a28 p.1, b28 p.2⟩,
      fun p => ⟨a29 p.1, b29 p.2⟩,
      fun p => ⟨a30 p.1, b30 p.2⟩,
      fun h k p => ⟨a31 h k p.1, b31 h k p.2⟩,
      fun h p => ⟨a32 h p.1, b32 h p.2⟩,
      fun p => ⟨a33 p.1, b33 p.2⟩,
      fun p => ⟨a34 p.1, b34 p.2⟩,
      fun p => ⟨a35 p.1, b35 p.2⟩,
      fun h p => ⟨a36 h p.1, b36 h p.2⟩,
      fun p => ⟨a37 p.1, b37 p.2⟩,
      fun p => ⟨a38 p.1, b38 p.2⟩,
      fun p => ⟨a39 p.1, b39 p.2⟩,
      fun p => ⟨a40 p.1, b40 p.2⟩,
      fun p => ⟨a41 p.1, b41 p.2⟩,
      fun p => ⟨a42 p.1, b42 p.2⟩,
      fun p => ⟨a43 p.1, b43 p.2⟩,
      fun p => ⟨a44 p.1, b44 p.2⟩,
      fun p => ⟨a45 p.1, b45 p.2⟩,
      fun p => ⟨a46 p.1, b46 p.2⟩,
      fun p => ⟨a47 p.1, b47 p.2⟩,
      fun p => ⟨a48 p.1, b48 p.2⟩,
      fun p => ⟨a49 p.1, b49 p.2⟩,
      fun p => ⟨a50 p.1, b50 p.2⟩,
      fun h p => ⟨a51 h p.1, b51 h p.2⟩,
      fun p => ⟨a52 p.1, b52 p.2⟩,
      fun p => ⟨a53 p.1, b53 p.2⟩,
      fun i hi h p => ha i hi h p.1, fun i j hi hj h p => hb i j hi hj h p.2⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
theorem main : H1 → H2 → type_of% @OMA.S_bb25_5e13.main := by
  intro h₁ h₂
  obtain ⟨D,U,V,base,rules⟩ := combine h₁ h₂
  simp only [forall_and] at rules
  obtain ⟨t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,
    t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,
    t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,t47,t48,t49,t50,t51,t52,t53,t54,t55⟩ := rules
  let L (l : List ℕ) : List Symbol :=
    l.flatMap (fun i => match i with
      | 0 => [s1]
      | 1 => [s1,s3]
      | 2 => [s1,s2,s3]
      | 3 => [s4,s2,s3]
      | 4 => [s1,s2,s2,s3]
      | _ => [s4,s2,s2,s3]) ++ [s1]
  let R (r : List ℕ) : List Symbol :=
    r.flatMap (fun i => match i with
      | 0 => [s0]
      | 1 => [s1]
      | 2 => [s2,s0]
      | 3 => [s2,s1]
      | _ => [s4])
  let down (l r : List ℕ) : Cfg := ⟨A,(L l).tail,(L l).headD s0,s2::s0::R r⟩
  let low (l r : List ℕ) : Cfg := ⟨A,s3::L l,s0,R r⟩
  let high (l r : List ℕ) : Cfg := ⟨A,s3::L l,s1,R r⟩
  let left (l : List ℕ) := ∀ i ∈ l, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5
  -- A marker counts only when it has at least one letter to its right.
  let M (r : List ℕ) := (r.head? = some 1 ∨ r.head? = some 3) ∧ r.tail ≠ []
  let valid (i : ℕ) (r : List ℕ) :=
    (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) ∧ (M r → i = 0 ∨ i = 2)
  let right (r : List ℕ) := ∀ l i s, r = l ++ i :: s → valid i s
  have nil : right [] := by
    intro l i s h
    cases l <;> contradiction
  have cons (j : ℕ) (r : List ℕ) : right (j::r) ↔ valid j r ∧ right r := by
    constructor
    · intro h
      exact ⟨h [] j r rfl, fun l i s e => h (j::l) i s (congrArg (List.cons j) e)⟩
    · rintro ⟨hj,hr⟩ l i s h
      cases l with
      | nil => cases h; exact hj
      | cons a l => exact hr l i s (List.cons.inj h).2
  have root (l : List ℕ) (hl : left l) (ne : l.head? ≠ some 3 ∧ l.head? ≠ some 5) :
      L l = s1 :: (L l).tail := by
    cases l with
    | nil => rfl
    | cons i l =>
      rcases hl i (by simp) with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · rfl
      · exact False.elim (ne.1 rfl)
      · rfl
      · exact False.elim (ne.2 rfl)
  let AD (l r : List ℕ) := D l r ∧
    (r.head? = some 2 ∨ r.head? = some 3 ∨ r.head? = some 4)
  let AV (l r : List ℕ) := V l r ∧ (M r → l.head? = some 0)
  let Inv (s : Cfg) := ∃ l r, left l ∧ right r ∧
    (AD l r ∧ s = down l r ∨ U l r ∧ s = low l r ∨ AV l r ∧ s = high l r)
  have mark (i : ℕ) (r : List ℕ) : M (i::r) ↔ (i = 1 ∨ i = 3) ∧ r ≠ [] := by simp [M]
  have nm0 : ¬ M [] := by simp [M]
  clear h₁ h₂
  have la (l : List ℕ) : L (0::l) = s1 :: L l := rfl
  have lc (l : List ℕ) : L (2::l) = s1 :: s2 :: s3 :: L l := rfl
  have left_cons (i : ℕ) (l : List ℕ) :
      left (i::l) ↔ (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) ∧ left l := by
    simp [left]
  have split (l : List ℕ) : (∃ w, l = 3::w) ∨ (∃ w, l = 5::w) ∨
      (l.head? ≠ some 3 ∧ l.head? ≠ some 5) := by
    cases l <;> simp <;> grind
  have start : Inv (high [] []) := by
    refine ⟨[],[],by simp [left],nil,.inr (.inr ⟨⟨base,?_⟩, rfl⟩)⟩
    simp [M]
  -- Every branch supplies a certificate for a positive number of steps.
  have again (n : ℕ) (s : Cfg) (hn : run n = some s) (hs : Inv s) :
      ∃ m > n, ∃ t, run m = some t ∧ Inv t := by
    have jump (l r : List ℕ) (hl : left l) (hr : right r) (t : Cfg)
        (ht : AD l r ∧ t = down l r ∨ U l r ∧ t = low l r ∨ AV l r ∧ t = high l r)
        (e : ∃ m > n, run m = some t) : ∃ m > n, ∃ t, run m = some t ∧ Inv t := by
      obtain ⟨m,mn,hm⟩ := e
      exact ⟨m,mn,t,hm,l,r,hl,hr,ht⟩
    have jd (l r : List ℕ) (h : D l r) (hl : left l) (hr : right r)
        (a : r.head? = some 2 ∨ r.head? = some 3 ∨ r.head? = some 4)
        := jump l r hl hr (down l r) (.inl ⟨⟨h,a⟩,rfl⟩)
    have ju (l r : List ℕ) (h : U l r) (hl : left l) (hr : right r) :=
      jump l r hl hr (low l r) (.inr (.inl ⟨h,rfl⟩))
    have jv (l r : List ℕ) (h : V l r) (hl : left l) (hr : right r)
        (b : M r → l.head? = some 0) :=
      jump l r hl hr (high l r) (.inr (.inr ⟨⟨h,b⟩,rfl⟩))
    obtain ⟨l,r,hl,hr,(⟨⟨hd,first⟩,rfl⟩|⟨hu,rfl⟩|⟨⟨hv,fv⟩,rfl⟩)⟩ := hs
    · cases l with
      | nil =>
        exact jv _ _ (t1 [] r hd) (by simp [left]) hr (by simp) (advance 17 hn rfl)
      | cons i l =>
        obtain ⟨hi,hl'⟩ := (left_cons i l).mp hl
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
        · rcases split l with ⟨w,rfl⟩ | ⟨w,rfl⟩ | ne
          · refine jv _ _ (t5 w r hd) ?_ ?_ (by simp [mark]) (advance 11 hn rfl)
            · simp [left_cons] at hl' ⊢; exact hl'
            · simp [cons, valid, mark, hr]
          · refine jv _ _ (t35 w r hd) ?_ ?_ (by simp [mark]) (advance 11 hn rfl)
            · simp [left_cons] at hl' ⊢; exact hl'
            · simp [cons, valid, mark, hr]
          have hh := root l hl' ne
          cases r with
          | nil => simp at first
          | cons i r =>
            obtain ⟨⟨_,hm⟩,hr'⟩ := (cons _ _).mp hr
            simp only [List.head?_cons, Option.some.injEq] at first
            rcases first with rfl | rfl | rfl
            · refine ju _ _ (t7 l r ne hd) (by simp [left_cons,hl']) hr' (advance 15 hn ?_)
              simp only [down,low,la,lc]; rw [hh]; rfl
            · refine jv _ _ (t8 l r ne hd) (by simp [left_cons,hl']) hr'
                (fun x => by rcases hm x with h|h <;> cases h) (advance 15 hn ?_)
              simp only [down,high,la,lc]; rw [hh]; rfl
            · refine jd _ _ (t6 l r ne hd) hl' (by simp [cons, valid,hr'])
                (by simp) (advance 20 hn ?_)
              simp only [down,la]; rw [hh]; rfl
        · exact jd _ _ (t2 l r hd) hl' (by simp [cons,valid,mark,hr]) (by simp) (advance 5 hn rfl)
        · exact jd _ _ (t3 l r hd) hl' (by simp [cons,valid,mark,hr]) (by simp) (advance 6 hn rfl)
        · exact ju _ _ (t4 l r hd) hl hr (advance 1 hn rfl)
        · exact jd _ _ (t33 l r hd) hl' (by simp [cons,valid,mark,hr]) (by simp) (advance 7 hn rfl)
        · exact ju _ _ (t34 l r hd) hl hr (advance 1 hn rfl)
    · cases r with
      | nil =>
        exact jv _ _ (t9 l [] hu) (by simp [left_cons,hl]) nil (fun _ => rfl) (advance 4 hn rfl)
      | cons i r =>
        obtain ⟨⟨hi,hm⟩,hr'⟩ := (cons _ _).mp hr
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · exact jv _ _ (t11 l r hu) (by simp [left_cons,hl]) hr' (fun _ => rfl) (advance 4 hn rfl)
        · have nm : ¬ M r := fun x => by rcases hm x with h|h <;> cases h
          exact jd _ _ (t10 l r hu) hl (by simp [cons,valid,nm,hr']) (by simp) (advance 7 hn rfl)
        · exact ju _ _ (t13 l r hu) (by simp [left_cons,hl]) hr' (advance 1 hn rfl)
        · exact jv _ _ (t14 l r hu) (by simp [left_cons,hl]) hr'
            (fun x => by rcases hm x with h|h <;> cases h) (advance 1 hn rfl)
        · exact ju _ _ (t12 l r hu) (by simp [left_cons,hl]) hr' (advance 4 hn rfl)
    · have shield (r : List ℕ) (e : V l (0::0::r)) : ¬ M r := by
        rintro ⟨h,b⟩
        cases r with
        | nil => contradiction
        | cons i s =>
          have hi : i=1 ∨ i=3 := by simpa using h
          exact t54 l s i hi b e
      have guard (j : ℕ) (hj : j=0 ∨ j=4) (r : List ℕ) (e : V l (1::j::0::r)) : ¬ M r := by
        rintro ⟨h,b⟩
        cases r with
        | nil => contradiction
        | cons i s =>
          have hi : i=1 ∨ i=3 := by simpa using h
          exact t55 l s i j hi hj b e
      cases r with
      | nil =>
        exact jd _ _ (t15 l [] hv) hl (by simp [cons,valid,nm0,nil]) (by simp) (advance 7 hn rfl)
      | cons i r =>
        obtain ⟨⟨hi,hm⟩,hr'⟩ := (cons _ _).mp hr
        rcases hi with rfl | rfl | rfl | rfl | rfl
        · cases r with
          | nil =>
            exact jd _ _ (t16 l [] hv) hl (by simp [cons,valid,nm0,nil]) (by simp) (advance 7 hn rfl)
          | cons j r =>
            obtain ⟨⟨hj,hm'⟩,hr''⟩ := (cons _ _).mp hr'
            rcases hj with rfl | rfl | rfl | rfl | rfl
            · exact jd _ _ (t22 l r hv) hl (by simp [cons,valid,shield r hv,hr''])
                (by simp) (advance 7 hn rfl)
            · have nm : ¬ M r := fun h => by rcases hm' h with x|x <;> cases x
              exact jd _ _ (t20 l r hv) hl (by simp [cons,valid,mark,nm,hr''])
                (by simp) (advance 9 hn rfl)
            · exact ju _ _ (t24 l r hv) (by simp [left_cons,hl]) hr'' (advance 2 hn rfl)
            · exact jv _ _ (t25 l r hv) (by simp [left_cons,hl]) hr''
                (fun h => by rcases hm' h with x|x <;> cases x) (advance 2 hn rfl)
            · exact jd _ _ (t23 l r hv) hl (by simp [cons,valid,hr'']) (by simp) (advance 7 hn rfl)
        · cases r with
          | nil =>
            exact jd _ _ (t17 l [] hv) hl (by simp [cons,valid,mark,nm0,nil])
              (by simp) (advance 9 hn rfl)
          | cons j r =>
            have top := fv ⟨.inl rfl,by simp⟩
            obtain ⟨⟨hj,hm'⟩,hr''⟩ := (cons _ _).mp hr'
            have nm : ¬ M (j::r) := fun x => by rcases hm x with h|h <;> cases h
            rcases hj with rfl | rfl | rfl | rfl | rfl
            · cases r with
              | nil =>
                exact jd _ _ (t37 l [] hv) hl (by simp [cons,valid,mark,nm0,nil])
                  (by simp) (advance 9 hn rfl)
              | cons i r =>
                obtain ⟨⟨hi,hmi⟩,hrs⟩ := (cons _ _).mp hr''
                rcases hi with rfl | rfl | rfl | rfl | rfl
                · have mn := guard 0 (.inl rfl) r hv
                  obtain ⟨w,rfl⟩ : ∃ w, l=0::w := by
                    cases l with
                    | nil => contradiction
                    | cons i w =>
                      cases Option.some.inj top
                      exact ⟨w,rfl⟩
                  have hw := ((left_cons _ _).mp hl).2
                  rcases split w with ⟨u,rfl⟩ | ⟨u,rfl⟩ | ne
                  · exact jv _ _ (t52 u r hv) (by simp [left_cons] at hw ⊢; exact hw)
                      hrs (fun h => (mn h).elim) (advance 48 hn rfl)
                  · exact jv _ _ (t53 u r hv) (by simp [left_cons] at hw ⊢; exact hw)
                      hrs (fun h => (mn h).elim) (advance 48 hn rfl)
                  · refine jd _ _ (t51 w r ne hv) hw (by simp [cons,valid,mark,mn,hrs])
                      (by simp) (advance 30 hn ?_)
                    simp only [high,down,la]
                    rw [root w hw ne]
                    rfl
                · have nmt : ¬ M r := fun x => by rcases hmi x with h|h <;> cases h
                  exact jd _ _ (t49 l r hv) hl (by simp [cons,valid,mark,nmt,hrs])
                    (by simp) (advance 11 hn rfl)
                · exact ju _ _ (t47 l r hv) (by simp [left_cons,hl]) hrs (advance 3 hn rfl)
                · exact jv _ _ (t48 l r hv) (by simp [left_cons,hl]) hrs
                    (fun h => by rcases hmi h with x|x <;> cases x) (advance 3 hn rfl)
                · exact jd _ _ (t50 l r hv) hl (by simp [cons,valid,mark,hrs])
                    (by simp) (advance 9 hn rfl)
            · have eq : r=[] := by simpa [mark] using nm
              subst r
              exact jd _ _ (t38 l [] hv) hl (by simp [cons,valid,mark,nm0,nil])
                (by simp) (advance 11 hn rfl)
            · exact jd _ _ (t42 l r hv) hl (by simp [cons,valid,mark,hr'']) (by simp) (advance 7 hn rfl)
            · have eq : r=[] := by simpa [mark] using nm
              subst r
              exact jd _ _ (t39 l [] hv) hl (by simp [cons,valid,mark,nm0,nil])
                (by simp) (advance 7 hn rfl)
            · cases r with
              | nil =>
                exact jd _ _ (t40 l [] hv) hl (by simp [cons,valid,mark,nm0,nil])
                  (by simp) (advance 17 hn rfl)
              | cons i r =>
                obtain ⟨⟨hi,hmi⟩,hrs⟩ := (cons _ _).mp hr''
                rcases hi with rfl | rfl | rfl | rfl | rfl
                · have mn := guard 4 (.inr rfl) r hv
                  exact jd _ _ (t44 l r hv) hl (by simp [cons,valid,mark,mn,hrs])
                    (by simp) (advance 17 hn rfl)
                · have mn : ¬ M (1::r) := fun x => by rcases hm' x with h|h <;> cases h
                  have eq : r=[] := by simpa [mark] using mn
                  subst r
                  exact ju _ _ (t41 l [] hv) (by simp [left_cons,hl]) nil (advance 5 hn rfl)
                · exact ju _ _ (t45 l r hv) (by simp [left_cons,hl]) hrs (advance 3 hn rfl)
                · exact jv _ _ (t46 l r hv) (by simp [left_cons,hl]) hrs
                    (fun h => by rcases hmi h with x|x <;> cases x) (advance 3 hn rfl)
                · exact jv _ _ (t43 l r hv) (by simp [left_cons,hl]) hrs
                    (fun h => by rcases hmi h with x|x <;> cases x) (advance 10 hn rfl)
        · exact jd _ _ (t30 l r hv) hl (by simp [cons,valid,mark,hr']) (by simp) (advance 5 hn rfl)
        · by_cases h : r = []
          · subst r
            exact jd _ _ (t19 l [] hv) hl (by simp [cons,valid,mark,nm0,nil]) (by simp) (advance 5 hn rfl)
          have mn : ¬ M r := fun x => by rcases hm x with h|h <;> cases h
          have top := fv ⟨.inr rfl,h⟩
          obtain ⟨w,rfl⟩ : ∃ w, l=0::w := by
            cases l with
            | nil => contradiction
            | cons i w =>
              cases Option.some.inj top
              exact ⟨w,rfl⟩
          have hw := ((left_cons _ _).mp hl).2
          rcases split w with ⟨u,rfl⟩ | ⟨u,rfl⟩ | ne
          · exact jd _ _ (t32 u r h hv) (by simp [left_cons] at hw ⊢; exact hw)
              (by simp [cons,valid,mn,hr']) (by simp) (advance 50 hn rfl)
          · exact jd _ _ (t36 u r h hv) (by simp [left_cons] at hw ⊢; exact hw)
              (by simp [cons,valid,mn,hr']) (by simp) (advance 50 hn rfl)
          · refine jd _ _ (t31 w r ne h hv) hw
              (by simp [cons,valid,mark,mn,hr']) (by simp) (advance 26 hn ?_)
            simp only [high,down,la]
            rw [root w hw ne]
            rfl
        · cases r with
          | nil =>
            exact ju _ _ (t18 l [] hv) (by simp [left_cons,hl]) nil (advance 19 hn rfl)
          | cons j r =>
            obtain ⟨⟨hj,hm'⟩,hr''⟩ := (cons _ _).mp hr'
            rcases hj with rfl | rfl | rfl | rfl | rfl
            · exact ju _ _ (t26 l r hv) (by simp [left_cons,hl]) hr'' (advance 19 hn rfl)
            · have mn : ¬ M (1::r) := fun x => by rcases hm x with h|h <;> cases h
              have e : r = [] := by simpa [mark] using mn
              subst r
              exact jv _ _ (t21 l [] hv) (by simp [left_cons,hl])
                (by simp [cons,valid,mark,nm0,nil]) (by simp [mark]) (advance 29 hn rfl)
            · exact ju _ _ (t28 l r hv) (by simp [left_cons,hl]) hr'' (advance 2 hn rfl)
            · exact jv _ _ (t29 l r hv) (by simp [left_cons,hl]) hr''
                (fun h => by rcases hm' h with x|x <;> cases x) (advance 2 hn rfl)
            · exact jv _ _ (t27 l r hv) (by simp [left_cons,hl]) hr''
                (fun h => by rcases hm' h with x|x <;> cases x) (advance 9 hn rfl)
  intro n
  -- Later successful returns also certify all the times between them.
  have far (k : ℕ) : ∃ m ≥ k, ∃ s, run m = some s ∧ Inv s := by
    induction k with
    | zero => exact ⟨5,Nat.zero_le _,high [] [],rfl,start⟩
    | succ k ih =>
      obtain ⟨m,hm,s,hs,hi⟩ := ih
      obtain ⟨j,hj,t,ht,hp⟩ := again m s hs hi
      exact ⟨j,Nat.lt_of_le_of_lt hm hj,t,ht,hp⟩
  obtain ⟨m,hm,s,hs,_⟩ := far n
  exact continued hm hs

end OMA.R_bb25_5e13_R1
