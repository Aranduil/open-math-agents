import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Proof of H1 (orders 6 and 7) for R2.H2.R2.H2.R1.H2.R1. -/

namespace OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H2_R1_H1

open SimpleGraph Finset
open scoped Classical

def adj4 (m : Nat) (i j : Fin 4) : Bool :=
  if i = j then false
  else
    let a := min i.val j.val
    let b := max i.val j.val
    let idx := match a, b with
      | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 1, 2 => 3 | 1, 3 => 4 | _, _ => 5
    (m >>> idx) &&& 1 == 1

def p4_fn (x : Fin 4) : Bool := x.val == 0 || x.val == 2
def q4_fn (x : Fin 4) : Bool := x.val == 0 || x.val == 1

def perms4_t : List (Fin 4 → Fin 4) :=
  [ fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2,
    fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 0,
    fun i => match i.val with | 0 => 3 | 1 => 0 | 2 => 1 | _ => 2,
    fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0 ]

def perms4_q : List (Fin 4 → Fin 4) :=
  [ fun i => i,
    fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 3,
    fun i => match i.val with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 2,
    fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2 ]

def isAut4 (m : Nat) (f : Fin 4 → Fin 4) : Bool :=
  (List.finRange 4).all fun i => (List.finRange 4).all fun j => adj4 m (f i) (f j) == adj4 m i j

def deg4 (m : Nat) (i : Fin 4) : Nat :=
  ((List.finRange 4).filter fun j => adj4 m i j).length

def check4_one (m : Nat) (t : Fin 4 → Fin 4) : Bool :=
  if m == 0 || m == 63 then true
  else if !(isAut4 m t) then true
  else if deg4 m 0 != deg4 m 1 || deg4 m 2 != deg4 m 3 then true
  else perms4_q.any fun e =>
    isAut4 m e && ((List.finRange 4).filter fun x => p4_fn x && !(p4_fn (t (e x)))).length < 2

theorem check4_all : (List.range 64).all (fun m => perms4_t.all (fun t => check4_one m t)) = true := by
  decide +kernel

def adj5 (m : Nat) (i j : Fin 5) : Bool :=
  if i = j then false
  else
    let a := min i.val j.val
    let b := max i.val j.val
    let idx := match a, b with
      | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
      | 1, 2 => 4 | 1, 3 => 5 | 1, 4 => 6
      | 2, 3 => 7 | 2, 4 => 8 | _, _ => 9
    (m >>> idx) &&& 1 == 1

def p5_fn (p4 : Bool) (x : Fin 5) : Bool :=
  x.val == 0 || x.val == 2 || (x.val == 4 && p4)

def q5_fn (q4 : Bool) (x : Fin 5) : Bool :=
  x.val == 0 || x.val == 1 || (x.val == 4 && q4)

def perm3 (k : Nat) (a b c : Fin 5) : Fin 5 × Fin 5 × Fin 5 :=
  match k with
  | 0 => (a, b, c) | 1 => (a, c, b) | 2 => (b, a, c)
  | 3 => (b, c, a) | 4 => (c, a, b) | _ => (c, b, a)

def perms5_t (p4 : Bool) : List (Fin 5 → Fin 5) :=
  (List.range 2).flatMap fun s =>
    (List.range 6).map fun k =>
      let (u0, u1) := if s == 0 then ((0 : Fin 5), (2 : Fin 5)) else (2, 0)
      let (v0, v1) := if s == 0 then ((1 : Fin 5), (3 : Fin 5)) else (3, 1)
      if p4 then
        let (w0, w1, w2) := perm3 k 0 2 4
        fun i => match i.val with | 0 => v0 | 2 => v1 | 1 => w0 | 3 => w1 | _ => w2
      else
        let (w0, w1, w2) := perm3 k 1 3 4
        fun i => match i.val with | 1 => u0 | 3 => u1 | 0 => w0 | 2 => w1 | _ => w2

def perms5_q (q4 : Bool) : List (Fin 5 → Fin 5) :=
  (List.range 2).flatMap fun s =>
    (List.range 6).map fun k =>
      if q4 then
        let (v0, v1) := if s == 0 then ((2 : Fin 5), (3 : Fin 5)) else (3, 2)
        let (w0, w1, w2) := perm3 k 0 1 4
        fun i => match i.val with | 2 => v0 | 3 => v1 | 0 => w0 | 1 => w1 | _ => w2
      else
        let (u0, u1) := if s == 0 then ((0 : Fin 5), (1 : Fin 5)) else (1, 0)
        let (w0, w1, w2) := perm3 k 2 3 4
        fun i => match i.val with | 0 => u0 | 1 => u1 | 2 => w0 | 3 => w1 | _ => w2

def isAut5 (m : Nat) (f : Fin 5 → Fin 5) : Bool :=
  (List.finRange 5).all fun i => (List.finRange 5).all fun j => adj5 m (f i) (f j) == adj5 m i j

def deg5 (m : Nat) (i : Fin 5) : Nat :=
  ((List.finRange 5).filter fun j => adj5 m i j).length

def ePQ_eq5 (m : Nat) (q4 : Bool) : Bool :=
  let lhs := ((List.finRange 5).filter fun y => q5_fn q4 y && adj5 m 0 y).length +
             ((List.finRange 5).filter fun y => q5_fn q4 y && adj5 m 2 y).length
  let rhs := ((List.finRange 5).filter fun y => q5_fn q4 y && adj5 m 1 y).length +
             ((List.finRange 5).filter fun y => q5_fn q4 y && adj5 m 3 y).length
  lhs == rhs

def check5_one (p4 q4 : Bool) (m : Nat) (t : Fin 5 → Fin 5) : Bool :=
  if m == 0 || m == 1023 then true
  else if !(isAut5 m t) then true
  else if deg5 m 0 != deg5 m 1 || deg5 m 2 != deg5 m 3 then true
  else if !(ePQ_eq5 m q4) then true
  else (perms5_q q4).any fun e =>
    isAut5 m e && ((List.finRange 5).filter fun x => p5_fn p4 x && !(p5_fn p4 (t (e x)))).length < 2

theorem check5_ff : (List.range 1024).all (fun m => (perms5_t false).all (fun t => check5_one false false m t)) = true := by
  decide +kernel
theorem check5_ft : (List.range 1024).all (fun m => (perms5_t false).all (fun t => check5_one false true m t)) = true := by
  decide +kernel
theorem check5_tf : (List.range 1024).all (fun m => (perms5_t true).all (fun t => check5_one true false m t)) = true := by
  decide +kernel
theorem check5_tt : (List.range 1024).all (fun m => (perms5_t true).all (fun t => check5_one true true m t)) = true := by
  decide +kernel

lemma perms4_q_bij : perms4_q.all (fun e =>
    (List.finRange 4).all (fun y => (List.finRange 4).any (fun x => e x == y)) &&
    (List.finRange 4).all (fun x => q4_fn (e x) == q4_fn x)) = true := by
  decide +kernel

lemma perms5_q_bij (q4 : Bool) : (perms5_q q4).all (fun e =>
    (List.finRange 5).all (fun y => (List.finRange 5).any (fun x => e x == y)) &&
    (List.finRange 5).all (fun x => q5_fn q4 (e x) == q5_fn q4 x)) = true := by
  cases q4 <;> decide +kernel

def encodeMask (n : Nat) (b : Nat → Bool) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => encodeMask k b + (if b k then 2 ^ k else 0)

lemma encodeMask_lt (n : Nat) (b : Nat → Bool) : encodeMask n b < 2 ^ n := by
  induction n with
  | zero => simp [encodeMask]
  | succ k ih =>
    simp only [encodeMask, pow_succ]
    split_ifs <;> omega

lemma encodeMask_bit (n : Nat) (b : Nat → Bool) (i : Nat) (hi : i < n) :
    ((encodeMask n b >>> i) &&& 1 == 1) = b i := by
  have hconv : ∀ m j, ((m >>> j) &&& 1 == 1) = decide ((m / 2 ^ j) % 2 = 1) := fun m j => by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have h01 : (m / 2 ^ j) % 2 = 0 ∨ (m / 2 ^ j) % 2 = 1 := by omega
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hconv]
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [encodeMask]
    have hlt := encodeMask_lt k b
    by_cases hik : i = k
    · subst hik
      have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
      by_cases hbi : b i = true
      · simp only [hbi, ↓reduceIte, Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt, zero_add]
        rfl
      · have hbf : b i = false := Bool.eq_false_iff.mpr hbi
        simp [hbf, Nat.div_eq_of_lt hlt]
    · have hil : i < k := by omega
      have hih := ih hil
      by_cases hbk : b k = true
      · simp only [hbk, ↓reduceIte]
        have hdvd : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [hdvd, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.add_mul_mod_self_left]
        exact hih
      · have hbf : b k = false := Bool.eq_false_iff.mpr hbk
        simp [hbf, hih]

lemma mem_perms4_t (t : Fin 4 → Fin 4) (hinj : Function.Injective t)
    (h0 : t 0 = 1 ∨ t 0 = 3) (h2 : t 2 = 1 ∨ t 2 = 3)
    (h1 : t 1 = 0 ∨ t 1 = 2) (h3 : t 3 = 0 ∨ t 3 = 2) :
    ∃ f ∈ perms4_t, ∀ i, f i = t i := by
  have h02 : t 0 ≠ t 2 := hinj.ne (by decide)
  have h13 : t 1 ≠ t 3 := hinj.ne (by decide)
  rcases h0 with a0 | a0 <;> rcases h2 with a2 | a2 <;>
    rcases h1 with a1 | a1 <;> rcases h3 with a3 | a3
  all_goals try (exfalso; exact h02 (a0.trans a2.symm))
  all_goals try (exfalso; exact h13 (a1.trans a3.symm))
  · refine ⟨_, List.mem_cons_self, fun i => by fin_cases i <;> simp [a0, a1, a2, a3]⟩
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, fun i => by fin_cases i <;> simp [a0, a1, a2, a3]⟩
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), fun i => by fin_cases i <;> simp [a0, a1, a2, a3]⟩
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), fun i => by fin_cases i <;> simp [a0, a1, a2, a3]⟩

lemma mem_perms5_t (p4 : Bool) (t : Fin 5 → Fin 5) (hinj : Function.Injective t)
    (hspec : ∀ i : Fin 5, p5_fn p4 (t i) = (i.val == 1 || i.val == 3 || (i.val == 4 && p4))) :
    ∃ f ∈ perms5_t p4, ∀ i, f i = t i := by
  have hperm3 : ∀ (a b c x y z : Fin 5), a ≠ b → a ≠ c → b ≠ c →
      x ≠ y → x ≠ z → y ≠ z →
      (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) → (z = a ∨ z = b ∨ z = c) →
      ∃ k ∈ List.range 6, perm3 k a b c = (x, y, z) := by
    intro a b c x y z hab hac hbc hxy hxz hyz hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
    all_goals try (exfalso; first | exact hxy rfl | exact hxz rfl | exact hyz rfl)
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
  cases p4
  · have ht1 : t 1 = 0 ∨ t 1 = 2 := by have := hspec 1; revert this; generalize t 1 = y; fin_cases y <;> decide
    have ht3 : t 3 = 0 ∨ t 3 = 2 := by have := hspec 3; revert this; generalize t 3 = y; fin_cases y <;> decide
    have ht0 : t 0 = 1 ∨ t 0 = 3 ∨ t 0 = 4 := by have := hspec 0; revert this; generalize t 0 = y; fin_cases y <;> decide
    have ht2 : t 2 = 1 ∨ t 2 = 3 ∨ t 2 = 4 := by have := hspec 2; revert this; generalize t 2 = y; fin_cases y <;> decide
    have ht4 : t 4 = 1 ∨ t 4 = 3 ∨ t 4 = 4 := by have := hspec 4; revert this; generalize t 4 = y; fin_cases y <;> decide
    obtain ⟨k, hk, hpk⟩ := hperm3 1 3 4 (t 0) (t 2) (t 4) (by decide) (by decide) (by decide)
      (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) ht0 ht2 ht4
    have h13 : t 1 ≠ t 3 := hinj.ne (by decide)
    have ⟨s, hs, hst1⟩ : ∃ s ∈ List.range 2, (if s == 0 then ((0 : Fin 5), (2 : Fin 5)) else (2, 0)) = (t 1, t 3) := by
      rcases ht1 with a1 | a1 <;> rcases ht3 with a3 | a3
      · exact absurd (a1.trans a3.symm) h13
      · exact ⟨0, by decide, by simp [a1, a3]⟩
      · exact ⟨1, by decide, by simp [a1, a3]⟩
      · exact absurd (a1.trans a3.symm) h13
    refine ⟨_, List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨k, hk, rfl⟩⟩, fun i => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, hpk, hst1]
    fin_cases i <;> rfl
  · have ht0 : t 0 = 1 ∨ t 0 = 3 := by have := hspec 0; revert this; generalize t 0 = y; fin_cases y <;> decide
    have ht2 : t 2 = 1 ∨ t 2 = 3 := by have := hspec 2; revert this; generalize t 2 = y; fin_cases y <;> decide
    have ht1 : t 1 = 0 ∨ t 1 = 2 ∨ t 1 = 4 := by have := hspec 1; revert this; generalize t 1 = y; fin_cases y <;> decide
    have ht3 : t 3 = 0 ∨ t 3 = 2 ∨ t 3 = 4 := by have := hspec 3; revert this; generalize t 3 = y; fin_cases y <;> decide
    have ht4 : t 4 = 0 ∨ t 4 = 2 ∨ t 4 = 4 := by have := hspec 4; revert this; generalize t 4 = y; fin_cases y <;> decide
    obtain ⟨k, hk, hpk⟩ := hperm3 0 2 4 (t 1) (t 3) (t 4) (by decide) (by decide) (by decide)
      (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) ht1 ht3 ht4
    have h02 : t 0 ≠ t 2 := hinj.ne (by decide)
    have ⟨s, hs, hst0⟩ : ∃ s ∈ List.range 2, (if s == 0 then ((1 : Fin 5), (3 : Fin 5)) else (3, 1)) = (t 0, t 2) := by
      rcases ht0 with a0 | a0 <;> rcases ht2 with a2 | a2
      · exact absurd (a0.trans a2.symm) h02
      · exact ⟨0, by decide, by simp [a0, a2]⟩
      · exact ⟨1, by decide, by simp [a0, a2]⟩
      · exact absurd (a0.trans a2.symm) h02
    refine ⟨_, List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨k, hk, rfl⟩⟩, fun i => ?_⟩
    simp only [↓reduceIte, hpk, hst0]
    fin_cases i <;> rfl

lemma core_deg_eq {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (huv : u ≠ v)
    (x : V) (hxu : x ≠ u) (hxv : x ≠ v) :
    (((univ.erase u).erase v).filter (fun y => G.Adj x y)).card =
      ((G.degree x : ℤ) - (if G.Adj u x then 1 else 0) - (if G.Adj v x then 1 else 0)) := by
  have h1 : G.degree x = (univ.filter (fun y => G.Adj x y)).card := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have h2 : (univ.filter (fun y => G.Adj x y)).card =
      ((univ.erase u).filter (fun y => G.Adj x y)).card + (if G.Adj u x then 1 else 0) := by
    have hsplit := card_filter_add_card_filter_not (s := univ.filter (fun y => G.Adj x y)) (fun y => y ≠ u)
    have ha : (univ.filter (fun y => G.Adj x y)).filter (fun y => y ≠ u) =
        (univ.erase u).filter (fun y => G.Adj x y) := by ext y; simp [mem_erase, and_comm]
    have hb : ((univ.filter (fun y => G.Adj x y)).filter (fun y => ¬ y ≠ u)).card =
        if G.Adj u x then 1 else 0 := by
      by_cases hux : G.Adj u x
      · rw [if_pos hux, card_eq_one]; refine ⟨u, ?_⟩
        ext y; simp only [mem_filter, mem_univ, true_and, ne_eq, not_not, mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hux.symm, h⟩⟩
      · rw [if_neg hux, card_eq_zero, filter_eq_empty_iff]
        intro y hy hne; rw [not_not] at hne; subst hne; exact hux ((mem_filter.mp hy).2.symm)
    rw [ha, hb] at hsplit; omega
  have h3 : ((univ.erase u).filter (fun y => G.Adj x y)).card =
      (((univ.erase u).erase v).filter (fun y => G.Adj x y)).card + (if G.Adj v x then 1 else 0) := by
    have hsplit := card_filter_add_card_filter_not (s := (univ.erase u).filter (fun y => G.Adj x y)) (fun y => y ≠ v)
    have ha : ((univ.erase u).filter (fun y => G.Adj x y)).filter (fun y => y ≠ v) =
        ((univ.erase u).erase v).filter (fun y => G.Adj x y) := by
      ext y; simp only [mem_filter, mem_erase, mem_univ, and_true]; tauto
    have hb : (((univ.erase u).filter (fun y => G.Adj x y)).filter (fun y => ¬ y ≠ v)).card =
        if G.Adj v x then 1 else 0 := by
      by_cases hvx : G.Adj v x
      · rw [if_pos hvx, card_eq_one]; refine ⟨v, ?_⟩
        ext y; simp only [mem_filter, mem_erase, mem_univ, and_true, ne_eq, not_not, mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨⟨h ▸ huv.symm, h ▸ hvx.symm⟩, h⟩⟩
      · rw [if_neg hvx, card_eq_zero, filter_eq_empty_iff]
        intro y hy hne; rw [not_not] at hne; subst hne; exact hvx ((mem_filter.mp hy).2.symm)
    rw [ha, hb] at hsplit; omega
  by_cases hux : G.Adj u x <;> by_cases hvx : G.Adj v x
  · rw [if_pos hux] at h2 ⊢; rw [if_pos hvx] at h3 ⊢; omega
  · rw [if_pos hux] at h2 ⊢; rw [if_neg hvx] at h3 ⊢; omega
  · rw [if_neg hux] at h2 ⊢; rw [if_pos hvx] at h3 ⊢; omega
  · rw [if_neg hux] at h2 ⊢; rw [if_neg hvx] at h3 ⊢; omega

private lemma finRange_filter_len {n : ℕ} (f : Fin n → Bool) :
    ((List.finRange n).filter f).length = (univ.filter (fun i : Fin n => f i = true)).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1; ext i; simp

private lemma finRange_filter_and_not {n : ℕ} (f g : Fin n → Bool) :
    ((List.finRange n).filter (fun i => f i && !(g i))).length =
      (univ.filter (fun i : Fin n => f i = true ∧ g i = false)).card := by
  rw [finRange_filter_len]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true']

private lemma adj4_zero : ∀ a b : Fin 4, adj4 0 a b = false := by decide
private lemma adj4_full : ∀ a b : Fin 4, a ≠ b → adj4 63 a b = true := by decide
private lemma adj5_zero : ∀ a b : Fin 5, adj5 0 a b = false := by decide
private lemma adj5_full : ∀ a b : Fin 5, a ≠ b → adj5 1023 a b = true := by decide

private lemma encodeMask6_adj4 (adj : Fin 4 → Fin 4 → Prop)
    (hirrefl : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j ↔ adj j i) :
    let bits : Nat → Bool := fun k => match k with
      | 0 => decide (adj 0 1) | 1 => decide (adj 0 2)
      | 2 => decide (adj 0 3) | 3 => decide (adj 1 2)
      | 4 => decide (adj 1 3) | _ => decide (adj 2 3)
    ∀ i j : Fin 4, adj4 (encodeMask 6 bits) i j = true ↔ adj i j := by
  intro bits i j
  by_cases hij : i = j
  · subst hij; simp [adj4, hirrefl]
  · fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals (
      simp only [adj4, hij, ↓reduceIte]
      rw [encodeMask_bit 6 bits _ (by decide)]
      first | exact decide_eq_true_iff | exact decide_eq_true_iff.trans (hsym _ _))

private lemma encodeMask10_adj5 (adj : Fin 5 → Fin 5 → Prop)
    (hirrefl : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j ↔ adj j i) :
    let bits : Nat → Bool := fun k => match k with
      | 0 => decide (adj 0 1) | 1 => decide (adj 0 2)
      | 2 => decide (adj 0 3) | 3 => decide (adj 0 4)
      | 4 => decide (adj 1 2) | 5 => decide (adj 1 3)
      | 6 => decide (adj 1 4) | 7 => decide (adj 2 3)
      | 8 => decide (adj 2 4) | _ => decide (adj 3 4)
    ∀ i j : Fin 5, adj5 (encodeMask 10 bits) i j = true ↔ adj i j := by
  intro bits i j
  by_cases hij : i = j
  · subst hij; simp [adj5, hirrefl]
  · fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals (
      simp only [adj5, hij, ↓reduceIte]
      rw [encodeMask_bit 10 bits _ (by decide)]
      first | exact decide_eq_true_iff | exact decide_eq_true_iff.trans (hsym _ _))

private theorem H1_proof_6 {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (h6 : Fintype.card V = 6) (huv : u ≠ v)
    (varied : ¬ ∃ r : Prop, ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → i ≠ j → (G.Adj i j ↔ r))
    (tu : t u = u) (tv : t v = v)
    (ht : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j))
    (joint : ∀ k : ℤ, (univ.filter (fun x =>
        ((G.degree x : ℤ) - (if G.Adj u x then 1 else 0) - (if G.Adj v x then 1 else 0)) = k ∧
        G.Adj u x ∧ G.Adj v x)).card =
      (univ.filter (fun x =>
        ((G.degree x : ℤ) - (if G.Adj u x then 1 else 0) - (if G.Adj v x then 1 else 0)) = k ∧
        G.Adj u (t x) ∧ G.Adj v x)).card)
    (best : ∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t x))).card ≤
        (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t (e x)))).card)
    (hmix : ∃ x y z w,
      (G.Adj u x ∧ ¬ G.Adj u (t x)) ∧ (¬ G.Adj u y ∧ G.Adj u (t y)) ∧
      G.Adj v x ∧ G.Adj v y ∧
      (G.Adj u z ∧ ¬ G.Adj u (t z)) ∧ (¬ G.Adj u w ∧ G.Adj u (t w)) ∧
      ¬ G.Adj v z ∧ ¬ G.Adj v w)
    (hPQ : ∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
        (if G.Adj x y ∧ G.Adj u x ∧ G.Adj v y then (1:ℤ) else 0) =
      ∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
        (if G.Adj x y ∧ G.Adj u (t x) ∧ G.Adj v y then (1:ℤ) else 0)) :
    False := by
  let P := G.Adj u
  let Q := G.Adj v
  let d : V → ℤ := fun a => (G.degree a : ℤ) - (if P a then 1 else 0) - (if Q a then 1 else 0)
  let L : V → Prop := fun a => P a ∧ ¬ P (t a)
  let R : V → Prop := fun a => ¬ P a ∧ P (t a)
  let C : Finset V := (univ.erase u).erase v
  obtain ⟨x, y, z, w, ⟨px, ntx⟩, ⟨npy, ty⟩, qx, qy, ⟨pz, ntz⟩, ⟨npw, tw⟩, nqz, nqw⟩ := hmix
  have hxu : x ≠ u := px.ne.symm
  have hxv : x ≠ v := qx.ne.symm
  have hyu : y ≠ u := fun e => ty.ne (tu.symm.trans (congrArg t e.symm))
  have hyv : y ≠ v := qy.ne.symm
  have hzu : z ≠ u := pz.ne.symm
  have hzv : z ≠ v := fun e => ntz (by rw [e, tv]; exact e ▸ pz)
  have hwu : w ≠ u := fun e => tw.ne (tu.symm.trans (congrArg t e.symm))
  have hwv : w ≠ v := fun e => npw (by rw [e]; exact tv ▸ (e ▸ tw))
  have hxy : x ≠ y := fun e => npy (e ▸ px)
  have hxz : x ≠ z := fun e => nqz (e ▸ qx)
  have hxw : x ≠ w := fun e => nqw (e ▸ qx)
  have hyz : y ≠ z := fun e => nqz (e ▸ qy)
  have hyw : y ≠ w := fun e => nqw (e ▸ qy)
  have hzw : z ≠ w := fun e => npw (e ▸ pz)
  have hxC : x ∈ C := mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, mem_univ _⟩⟩
  have hyC : y ∈ C := mem_erase.mpr ⟨hyv, mem_erase.mpr ⟨hyu, mem_univ _⟩⟩
  have hzC : z ∈ C := mem_erase.mpr ⟨hzv, mem_erase.mpr ⟨hzu, mem_univ _⟩⟩
  have hwC : w ∈ C := mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, mem_univ _⟩⟩
  have hL_ge2 : 2 ≤ (univ.filter L).card := by
    have hsub : ({x, z} : Finset V) ⊆ univ.filter L := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›, ‹_›⟩
    have := card_le_card hsub; rw [card_pair hxz] at this; exact this
  have hC_card : C.card = Fintype.card V - 2 := by
    have hv_in : v ∈ univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ _⟩
    rw [card_erase_of_mem hv_in, card_erase_of_mem (mem_univ u), card_univ]; omega
  have htC : ∀ a ∈ C, t a ∈ C := by
    intro a ha
    have hav : a ≠ v := (mem_erase.mp ha).1
    have hau : a ≠ u := (mem_erase.mp (mem_erase.mp ha).2).1
    exact mem_erase.mpr ⟨fun e => hav (t.injective (e.trans tv.symm)),
      mem_erase.mpr ⟨fun e => hau (t.injective (e.trans tu.symm)), mem_univ _⟩⟩
  have hd_pres : ∀ a ∈ C, d (t a) = d a := by
    intro a ha
    have hav : a ≠ v := (mem_erase.mp ha).1; have hau : a ≠ u := (mem_erase.mp (mem_erase.mp ha).2).1
    have hta := htC a ha
    have htav : t a ≠ v := (mem_erase.mp hta).1; have htau : t a ≠ u := (mem_erase.mp (mem_erase.mp hta).2).1
    have h1 := core_deg_eq G u v huv a hau hav
    have h2 := core_deg_eq G u v huv (t a) htau htav
    have hcard_eq : (C.filter (fun b => G.Adj (t a) b)).card = (C.filter (fun b => G.Adj a b)).card := by
      symm; refine card_bij (fun b _ => t b) ?_ ?_ ?_
      · intro b hb; obtain ⟨hbC, hab⟩ := mem_filter.mp hb
        have hbv : b ≠ v := (mem_erase.mp hbC).1; have hbu : b ≠ u := (mem_erase.mp (mem_erase.mp hbC).2).1
        exact mem_filter.mpr ⟨htC b hbC, (ht a b hau hav hbu hbv).mpr hab⟩
      · intro b₁ _ b₂ _ h; exact t.injective h
      · intro b hb; obtain ⟨hbC, hab⟩ := mem_filter.mp hb
        have hbv : b ≠ v := (mem_erase.mp hbC).1; have hbu : b ≠ u := (mem_erase.mp (mem_erase.mp hbC).2).1
        have htbC : t.symm b ∈ C := mem_erase.mpr
          ⟨fun e => hbv (by rw [← tv, ← e, t.apply_symm_apply]),
           mem_erase.mpr ⟨fun e => hbu (by rw [← tu, ← e, t.apply_symm_apply]), mem_univ _⟩⟩
        have htbv : t.symm b ≠ v := (mem_erase.mp htbC).1; have htbu : t.symm b ≠ u := (mem_erase.mp (mem_erase.mp htbC).2).1
        refine ⟨t.symm b, mem_filter.mpr ⟨htbC, (ht a (t.symm b) hau hav htbu htbv).mp (by simpa using hab)⟩, by simp⟩
    change d (t a) = d a; dsimp only [d, P, Q]; rw [← h1, ← h2, hcard_eq]
  have hjoint_nQ : ∀ k : ℤ,
      (C.filter (fun a => d a = k ∧ P a ∧ ¬ Q a)).card =
      (C.filter (fun a => d a = k ∧ P (t a) ∧ ¬ Q a)).card := by
    intro k
    have hP_all : (C.filter (fun a => d a = k ∧ P (t a))).card = (C.filter (fun a => d a = k ∧ P a)).card := by
      refine card_bij (fun a _ => t a) ?_ ?_ ?_
      · intro a ha; obtain ⟨haC, hda, hpa⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨htC a haC, by rw [hd_pres a haC, hda], hpa⟩
      · intro a _ b _ h; exact t.injective h
      · intro b hb; obtain ⟨hbC, hdb, hpb⟩ := mem_filter.mp hb
        have hbv : b ≠ v := (mem_erase.mp hbC).1; have hbu : b ≠ u := (mem_erase.mp (mem_erase.mp hbC).2).1
        have htbC : t.symm b ∈ C := mem_erase.mpr
          ⟨fun e => hbv (by rw [← tv, ← e, t.apply_symm_apply]),
           mem_erase.mpr ⟨fun e => hbu (by rw [← tu, ← e, t.apply_symm_apply]), mem_univ _⟩⟩
        refine ⟨t.symm b, mem_filter.mpr ⟨htbC, ?_, by simpa using hpb⟩, by simp⟩
        have := hd_pres (t.symm b) htbC; simp only [Equiv.apply_symm_apply] at this; linarith
    have hQ_C : (C.filter (fun a => d a = k ∧ P a ∧ Q a)).card =
        (C.filter (fun a => d a = k ∧ P (t a) ∧ Q a)).card := by
      have eq1 : C.filter (fun a => d a = k ∧ P a ∧ Q a) = univ.filter (fun a => d a = k ∧ P a ∧ Q a) := by
        ext a; simp only [C, mem_filter, mem_erase, mem_univ, and_true, true_and]
        exact ⟨fun h => h.2, fun ⟨hd, hp, hq⟩ => ⟨⟨hq.ne.symm, hp.ne.symm⟩, hd, hp, hq⟩⟩
      have eq2 : C.filter (fun a => d a = k ∧ P (t a) ∧ Q a) = univ.filter (fun a => d a = k ∧ P (t a) ∧ Q a) := by
        ext a; simp only [C, mem_filter, mem_erase, mem_univ, and_true, true_and]
        refine ⟨fun h => h.2, fun ⟨hd, hp, hq⟩ => ⟨⟨hq.ne.symm, ?_⟩, hd, hp, hq⟩⟩
        intro hau; subst hau; rw [tu] at hp; exact G.irrefl hp
      rw [eq1, eq2]; exact joint k
    have s1 := card_filter_add_card_filter_not (s := C.filter (fun a => d a = k ∧ P a)) Q
    have s2 := card_filter_add_card_filter_not (s := C.filter (fun a => d a = k ∧ P (t a))) Q
    simp only [filter_filter, and_assoc] at s1 s2; omega
  have hLQ_RQ_k : ∀ k : ℤ,
      (C.filter (fun a => d a = k ∧ L a ∧ Q a)).card =
      (C.filter (fun a => d a = k ∧ R a ∧ Q a)).card := by
    intro k
    have hQ_C : (C.filter (fun a => d a = k ∧ P a ∧ Q a)).card =
        (C.filter (fun a => d a = k ∧ P (t a) ∧ Q a)).card := by
      have eq1 : C.filter (fun a => d a = k ∧ P a ∧ Q a) = univ.filter (fun a => d a = k ∧ P a ∧ Q a) := by
        ext a; simp only [C, mem_filter, mem_erase, mem_univ, and_true, true_and]
        exact ⟨fun h => h.2, fun ⟨hd, hp, hq⟩ => ⟨⟨hq.ne.symm, hp.ne.symm⟩, hd, hp, hq⟩⟩
      have eq2 : C.filter (fun a => d a = k ∧ P (t a) ∧ Q a) = univ.filter (fun a => d a = k ∧ P (t a) ∧ Q a) := by
        ext a; simp only [C, mem_filter, mem_erase, mem_univ, and_true, true_and]
        refine ⟨fun h => h.2, fun ⟨hd, hp, hq⟩ => ⟨⟨hq.ne.symm, ?_⟩, hd, hp, hq⟩⟩
        intro hau; subst hau; rw [tu] at hp; exact G.irrefl hp
      rw [eq1, eq2]; exact joint k
    have s1 := card_filter_add_card_filter_not (s := C.filter (fun a => d a = k ∧ P a ∧ Q a)) (fun a => P (t a))
    have s2 := card_filter_add_card_filter_not (s := C.filter (fun a => d a = k ∧ P (t a) ∧ Q a)) P
    have heq : (C.filter (fun a => d a = k ∧ P a ∧ Q a)).filter (fun a => P (t a)) =
        (C.filter (fun a => d a = k ∧ P (t a) ∧ Q a)).filter P := by ext a; simp only [mem_filter]; tauto
    have hl : (C.filter (fun a => d a = k ∧ P a ∧ Q a)).filter (fun a => ¬ P (t a)) =
        C.filter (fun a => d a = k ∧ L a ∧ Q a) := by ext a; simp only [mem_filter, L]; tauto
    have hr : (C.filter (fun a => d a = k ∧ P (t a) ∧ Q a)).filter (fun a => ¬ P a) =
        C.filter (fun a => d a = k ∧ R a ∧ Q a) := by ext a; simp only [mem_filter, R]; tauto
    rw [heq, hl] at s1; rw [hr] at s2; omega
  have hLnQ_RnQ_k : ∀ k : ℤ,
      (C.filter (fun a => d a = k ∧ L a ∧ ¬ Q a)).card =
      (C.filter (fun a => d a = k ∧ R a ∧ ¬ Q a)).card := by
    intro k
    have h := hjoint_nQ k
    have s1 := card_filter_add_card_filter_not (s := C.filter (fun a => d a = k ∧ P a ∧ ¬ Q a)) (fun a => P (t a))
    have s2 := card_filter_add_card_filter_not (s := C.filter (fun a => d a = k ∧ P (t a) ∧ ¬ Q a)) P
    have heq : (C.filter (fun a => d a = k ∧ P a ∧ ¬ Q a)).filter (fun a => P (t a)) =
        (C.filter (fun a => d a = k ∧ P (t a) ∧ ¬ Q a)).filter P := by ext a; simp only [mem_filter]; tauto
    have hl : (C.filter (fun a => d a = k ∧ P a ∧ ¬ Q a)).filter (fun a => ¬ P (t a)) =
        C.filter (fun a => d a = k ∧ L a ∧ ¬ Q a) := by ext a; simp only [mem_filter, L]; tauto
    have hr : (C.filter (fun a => d a = k ∧ P (t a) ∧ ¬ Q a)).filter (fun a => ¬ P a) =
        C.filter (fun a => d a = k ∧ R a ∧ ¬ Q a) := by ext a; simp only [mem_filter, R]; tauto
    rw [heq, hl] at s1; rw [hr] at s2; omega
  have lift_perm : ∀ (eC : Equiv.Perm C),
      (∀ a b : C, G.Adj (eC a).1 (eC b).1 ↔ G.Adj a.1 b.1) →
      (∀ a : C, Q (eC a).1 ↔ Q a.1) →
      (univ.filter L).card ≤ (C.filter (fun a => P a ∧ ¬ P (t (if ha : a ∈ C then (eC ⟨a, ha⟩).1 else a)))).card := by
    intro eC heC hQeC
    let eFun : V → V := fun a => if ha : a ∈ C then (eC ⟨a, ha⟩).1 else a
    have heu : eFun u = u := by simp [eFun, C]
    have hev : eFun v = v := by simp [eFun, C]
    have he_inj : Function.Injective eFun := by
      intro a b hab
      by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
      · simp only [eFun, ha, hb, ↓reduceDIte] at hab
        exact congrArg Subtype.val (eC.injective (Subtype.ext hab))
      · simp only [eFun, ha, hb, ↓reduceDIte] at hab; exact absurd (hab ▸ (eC ⟨a, ha⟩).2) hb
      · simp only [eFun, ha, hb, ↓reduceDIte] at hab; exact absurd (hab.symm ▸ (eC ⟨b, hb⟩).2) ha
      · simp only [eFun, ha, hb, ↓reduceDIte] at hab; exact hab
    let e : Equiv.Perm V := Equiv.ofBijective eFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨he_inj, rfl⟩)
    have he_aut : ∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j) := by
      intro i j hiu hju
      change G.Adj (eFun i) (eFun j) ↔ G.Adj i j
      by_cases hiv : i = v
      · rw [hiv, hev]
        by_cases hjv : j = v
        · rw [hjv, hev]
        · have hjC : j ∈ C := mem_erase.mpr ⟨hjv, mem_erase.mpr ⟨hju, mem_univ _⟩⟩
          simp only [eFun, hjC, ↓reduceDIte]; exact hQeC ⟨j, hjC⟩
      · by_cases hjv : j = v
        · rw [hjv, hev]
          have hiC : i ∈ C := mem_erase.mpr ⟨hiv, mem_erase.mpr ⟨hiu, mem_univ _⟩⟩
          simp only [eFun, hiC, ↓reduceDIte, G.adj_comm _ v]; exact hQeC ⟨i, hiC⟩
        · have hiC : i ∈ C := mem_erase.mpr ⟨hiv, mem_erase.mpr ⟨hiu, mem_univ _⟩⟩
          have hjC : j ∈ C := mem_erase.mpr ⟨hjv, mem_erase.mpr ⟨hju, mem_univ _⟩⟩
          simp only [eFun, hiC, hjC, ↓reduceDIte]; exact heC ⟨i, hiC⟩ ⟨j, hjC⟩
    have hbest := best e heu he_aut
    have hfilt : univ.filter (fun a => P a ∧ ¬ P (t (e a))) =
        C.filter (fun a => P a ∧ ¬ P (t (eFun a))) := by
      ext a; simp only [mem_filter, mem_univ, true_and]
      change (P a ∧ ¬ P (t (eFun a))) ↔ a ∈ C ∧ P a ∧ ¬ P (t (eFun a))
      constructor
      · rintro ⟨hpa, hnta⟩
        refine ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨hpa.ne.symm, mem_univ _⟩⟩, hpa, hnta⟩
        intro hav; rw [hav, hev, tv] at hnta; exact hnta (hav ▸ hpa)
      · exact fun h => h.2
    rw [← hfilt]; exact hbest
  have hC4 : C.card = 4 := by omega
  have hC_eq : C = {x, y, z, w} := by
    symm; refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> assumption
    · rw [hC4]; simp [card_insert_of_notMem, hxy, hxz, hxw, hyz, hyw, hzw]
  let f4 : Fin 4 → C := fun i => match i with
    | ⟨0, _⟩ => ⟨x, hxC⟩ | ⟨1, _⟩ => ⟨y, hyC⟩ | ⟨2, _⟩ => ⟨z, hzC⟩ | ⟨3, _⟩ => ⟨w, hwC⟩
  have hf4_inj : Function.Injective f4 := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [Fin.mk.injEq]
    have hij' : (f4 ⟨i, hi⟩).1 = (f4 ⟨j, hj⟩).1 := congrArg Subtype.val hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 => exact absurd hij' hxy
    | 1, 0 => exact absurd hij'.symm hxy
    | 0, 2 => exact absurd hij' hxz
    | 2, 0 => exact absurd hij'.symm hxz
    | 0, 3 => exact absurd hij' hxw
    | 3, 0 => exact absurd hij'.symm hxw
    | 1, 2 => exact absurd hij' hyz
    | 2, 1 => exact absurd hij'.symm hyz
    | 1, 3 => exact absurd hij' hyw
    | 3, 1 => exact absurd hij'.symm hyw
    | 2, 3 => exact absurd hij' hzw
    | 3, 2 => exact absurd hij'.symm hzw
    | _ + 4, _ => omega
    | _, _ + 4 => omega
  let φ : Fin 4 ≃ C := Equiv.ofBijective f4
    ((Fintype.bijective_iff_injective_and_card f4).mpr ⟨hf4_inj, by rw [Fintype.card_fin, Fintype.card_coe, hC4]⟩)
  let bits4 : Nat → Bool := fun k => match k with
    | 0 => decide (G.Adj (φ 0).1 (φ 1).1) | 1 => decide (G.Adj (φ 0).1 (φ 2).1)
    | 2 => decide (G.Adj (φ 0).1 (φ 3).1) | 3 => decide (G.Adj (φ 1).1 (φ 2).1)
    | 4 => decide (G.Adj (φ 1).1 (φ 3).1) | _ => decide (G.Adj (φ 2).1 (φ 3).1)
  let m : Nat := encodeMask 6 bits4
  have hm_lt : m < 64 := encodeMask_lt 6 bits4
  have hadj4 : ∀ i j : Fin 4, adj4 m i j = true ↔ G.Adj (φ i).1 (φ j).1 :=
    encodeMask6_adj4 (fun i j => G.Adj (φ i).1 (φ j).1) (fun _ => G.irrefl) (fun _ _ => G.adj_comm _ _)
  have hm_ne0 : m ≠ 0 := by
    intro hm0; apply varied; refine ⟨False, fun i j hiu hiv hju hjv hij => ?_⟩
    have hiC : i ∈ C := mem_erase.mpr ⟨hiv, mem_erase.mpr ⟨hiu, mem_univ _⟩⟩
    have hjC : j ∈ C := mem_erase.mpr ⟨hjv, mem_erase.mpr ⟨hju, mem_univ _⟩⟩
    have := hadj4 (φ.symm ⟨i, hiC⟩) (φ.symm ⟨j, hjC⟩)
    simp only [Equiv.apply_symm_apply, hm0, adj4_zero] at this
    exact iff_false_intro (fun h => Bool.noConfusion (this.mpr h))
  have hm_ne63 : m ≠ 63 := by
    intro hm63; apply varied; refine ⟨True, fun i j hiu hiv hju hjv hij => ?_⟩
    have hiC : i ∈ C := mem_erase.mpr ⟨hiv, mem_erase.mpr ⟨hiu, mem_univ _⟩⟩
    have hjC : j ∈ C := mem_erase.mpr ⟨hjv, mem_erase.mpr ⟨hju, mem_univ _⟩⟩
    have hne : φ.symm ⟨i, hiC⟩ ≠ φ.symm ⟨j, hjC⟩ := fun e => hij (congrArg Subtype.val (φ.symm.injective e))
    have := hadj4 (φ.symm ⟨i, hiC⟩) (φ.symm ⟨j, hjC⟩)
    simp only [Equiv.apply_symm_apply, hm63, adj4_full _ _ hne] at this
    exact iff_true_intro (this.mp trivial)
  have hp4 : ∀ i : Fin 4, p4_fn i = true ↔ P (φ i).1 := by
    rintro ⟨_ | _ | _ | _ | i, hi⟩
    · exact iff_of_true rfl px
    · exact iff_of_false Bool.noConfusion npy
    · exact iff_of_true rfl pz
    · exact iff_of_false Bool.noConfusion npw
    · omega
  have hq4 : ∀ i : Fin 4, q4_fn i = true ↔ Q (φ i).1 := by
    rintro ⟨_ | _ | _ | _ | i, hi⟩
    · exact iff_of_true rfl qx
    · exact iff_of_true rfl qy
    · exact iff_of_false Bool.noConfusion nqz
    · exact iff_of_false Bool.noConfusion nqw
    · omega
  let t' : Fin 4 → Fin 4 := fun i => φ.symm ⟨t (φ i).1, htC (φ i).1 (φ i).2⟩
  have ht'_inj : Function.Injective t' := fun a b hab =>
    φ.injective (Subtype.ext (t.injective (congrArg Subtype.val (φ.symm.injective hab))))
  have ht'_mem : ∃ f ∈ perms4_t, ∀ i, f i = t' i := by
    have hpt : ∀ i : Fin 4, P (φ (t' i)).1 ↔ P (t (φ i).1) := fun i => by simp [t']
    apply mem_perms4_t t' ht'_inj
    · have h : ¬ P (φ (t' 0)).1 := by rw [hpt]; exact ntx
      have : p4_fn (t' 0) = false := by cases hb : p4_fn (t' 0); rfl; exact absurd ((hp4 _).mp hb) h
      revert this; generalize t' 0 = a; fin_cases a <;> decide
    · have h : ¬ P (φ (t' 2)).1 := by rw [hpt]; exact ntz
      have : p4_fn (t' 2) = false := by cases hb : p4_fn (t' 2); rfl; exact absurd ((hp4 _).mp hb) h
      revert this; generalize t' 2 = a; fin_cases a <;> decide
    · have h : P (φ (t' 1)).1 := by rw [hpt]; exact ty
      have : p4_fn (t' 1) = true := (hp4 _).mpr h
      revert this; generalize t' 1 = a; fin_cases a <;> decide
    · have h : P (φ (t' 3)).1 := by rw [hpt]; exact tw
      have : p4_fn (t' 3) = true := (hp4 _).mpr h
      revert this; generalize t' 3 = a; fin_cases a <;> decide
  obtain ⟨tf, htf_mem, htf_eq⟩ := ht'_mem
  have hisAut_t : isAut4 m tf = true := by
    rw [isAut4, List.all_eq_true]; intro i _; rw [List.all_eq_true]; intro j _
    rw [beq_iff_eq, Bool.eq_iff_iff, hadj4, hadj4, htf_eq, htf_eq]
    simp only [t', Equiv.apply_symm_apply]
    have hiC := (φ i).2; have hjC := (φ j).2
    exact ht _ _ (mem_erase.mp (mem_erase.mp hiC).2).1 (mem_erase.mp hiC).1
      (mem_erase.mp (mem_erase.mp hjC).2).1 (mem_erase.mp hjC).1
  have hdeg_eq : ∀ i : Fin 4, (deg4 m i : ℤ) = d (φ i).1 := by
    intro i; have hiC := (φ i).2
    dsimp only [d, P, Q]
    rw [← core_deg_eq G u v huv (φ i).1 (mem_erase.mp (mem_erase.mp hiC).2).1 (mem_erase.mp hiC).1]
    norm_cast
    have hlen : deg4 m i = (univ.filter (fun j : Fin 4 => adj4 m i j = true)).card := by
      simp only [deg4, ← List.toFinset_card_of_nodup ((List.nodup_finRange 4).filter _)]
      congr 1; ext j; simp
    rw [hlen]; refine card_bij (fun j _ => (φ j).1) ?_ ?_ ?_
    · intro j hj; exact mem_filter.mpr ⟨(φ j).2, (hadj4 i j).mp (mem_filter.mp hj).2⟩
    · intro a _ b _ h; exact φ.injective (Subtype.ext h)
    · intro b hb; obtain ⟨hbC, hab⟩ := mem_filter.mp hb
      refine ⟨φ.symm ⟨b, hbC⟩, mem_filter.mpr ⟨mem_univ _, (hadj4 i _).mpr (by simpa using hab)⟩, by simp⟩
  have hd01 : deg4 m 0 = deg4 m 1 := by
    have h := hLQ_RQ_k (d x)
    have hpos : 0 < (C.filter (fun a => d a = d x ∧ L a ∧ Q a)).card :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨hxC, rfl, ⟨px, ntx⟩, qx⟩⟩
    obtain ⟨a, ha⟩ := card_pos.mp (h ▸ hpos)
    obtain ⟨haC, hda, ⟨npa, ta⟩, qa⟩ := mem_filter.mp ha
    rw [hC_eq] at haC; simp only [mem_insert, mem_singleton] at haC
    have hay : a = y := by rcases haC with rfl | rfl | rfl | rfl <;> tauto
    subst hay; have e0 := hdeg_eq 0; have e1 := hdeg_eq 1
    change (deg4 m 0 : ℤ) = d x at e0; change (deg4 m 1 : ℤ) = d a at e1; omega
  have hd23 : deg4 m 2 = deg4 m 3 := by
    have h := hLnQ_RnQ_k (d z)
    have hpos : 0 < (C.filter (fun a => d a = d z ∧ L a ∧ ¬ Q a)).card :=
      card_pos.mpr ⟨z, mem_filter.mpr ⟨hzC, rfl, ⟨pz, ntz⟩, nqz⟩⟩
    obtain ⟨a, ha⟩ := card_pos.mp (h ▸ hpos)
    obtain ⟨haC, hda, ⟨npa, ta⟩, nqa⟩ := mem_filter.mp ha
    rw [hC_eq] at haC; simp only [mem_insert, mem_singleton] at haC
    have haw : a = w := by rcases haC with rfl | rfl | rfl | rfl <;> tauto
    subst haw; have e2 := hdeg_eq 2; have e3 := hdeg_eq 3
    change (deg4 m 2 : ℤ) = d z at e2; change (deg4 m 3 : ℤ) = d a at e3; omega
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp check4_all m (List.mem_range.mpr hm_lt)) tf htf_mem
  simp only [check4_one, Bool.or_eq_true, beq_iff_eq, hm_ne0, hm_ne63, or_self, ↓reduceIte, hisAut_t,
    Bool.not_true, Bool.false_eq_true, bne_iff_ne, ne_eq, hd01, hd23, not_true_eq_false] at hchk
  obtain ⟨ef, hef_mem, hef_cond⟩ := List.any_eq_true.mp hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hef_cond
  obtain ⟨hef_aut, hef_lt⟩ := hef_cond
  have hbij_q := List.all_eq_true.mp perms4_q_bij ef hef_mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hbij_q
  have hef_surj : Function.Surjective ef := fun b => by
    obtain ⟨a, _, ha⟩ := hbij_q.1 b (List.mem_finRange b); exact ⟨a, ha⟩
  let ef_perm : Equiv.Perm (Fin 4) := Equiv.ofBijective ef ⟨Finite.injective_iff_surjective.mpr hef_surj, hef_surj⟩
  have hef_app : ∀ i, ef_perm i = ef i := fun _ => rfl
  let eC : Equiv.Perm C := φ.symm.trans (ef_perm.trans φ)
  have heC_adj : ∀ a b : C, G.Adj (eC a).1 (eC b).1 ↔ G.Adj a.1 b.1 := by
    intro a b
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hef_aut (φ.symm a) (List.mem_finRange _))
      (φ.symm b) (List.mem_finRange _)
    rw [beq_iff_eq, Bool.eq_iff_iff, hadj4, hadj4] at h1; simpa [eC, hef_app] using h1
  have heC_Q : ∀ a : C, Q (eC a).1 ↔ Q a.1 := by
    intro a; have h1 := hbij_q.2 (φ.symm a) (List.mem_finRange _)
    rw [Bool.eq_iff_iff, hq4, hq4] at h1; simpa [eC, hef_app] using h1
  have hle_best := lift_perm eC heC_adj heC_Q
  have hcard_lt : (C.filter (fun a => P a ∧ ¬ P (t (if ha : a ∈ C then (eC ⟨a, ha⟩).1 else a)))).card =
      ((List.finRange 4).filter (fun i => p4_fn i && !(p4_fn (tf (ef i))))).length := by
    have h1 : ((List.finRange 4).filter (fun i => p4_fn i && !(p4_fn (tf (ef i))))).length =
        (univ.filter (fun i : Fin 4 => p4_fn i = true ∧ p4_fn (tf (ef i)) = false)).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 4).filter _)]; congr 1; ext i; simp
    rw [h1]; refine card_bij (fun a ha => φ.symm ⟨a, (mem_filter.mp ha).1⟩) ?_ ?_ ?_
    · intro a ha; obtain ⟨haC, hpa, hnta⟩ := mem_filter.mp ha
      simp only [haC, ↓reduceDIte] at hnta
      refine mem_filter.mpr ⟨mem_univ _, (hp4 _).mpr (by simpa using hpa), ?_⟩
      cases hb : p4_fn (tf (ef (φ.symm ⟨a, haC⟩)))
      · rfl
      · exfalso; apply hnta; have := (hp4 _).mp hb; rw [htf_eq] at this
        simpa [t', eC, hef_app] using this
    · intro a ha b hb heq; exact congrArg Subtype.val (φ.symm.injective heq)
    · intro i hi; obtain ⟨_, hpi, hnti⟩ := mem_filter.mp hi
      refine ⟨(φ i).1, mem_filter.mpr ⟨(φ i).2, (hp4 i).mp hpi, ?_⟩, by simp⟩
      simp only [(φ i).2, ↓reduceDIte]; intro hp'
      have h1 : p4_fn (tf (ef i)) = true := by rw [htf_eq, hp4]; simpa [t', eC, hef_app] using hp'
      rw [h1] at hnti; exact Bool.noConfusion hnti
  omega

private theorem H1_proof_7 {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (h7 : Fintype.card V = 7) (huv : u ≠ v)
    (varied : ¬ ∃ r : Prop, ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → i ≠ j → (G.Adj i j ↔ r))
    (tu : t u = u) (tv : t v = v)
    (ht : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j))
    (joint : ∀ k : ℤ, (univ.filter (fun x =>
        ((G.degree x : ℤ) - (if G.Adj u x then 1 else 0) - (if G.Adj v x then 1 else 0)) = k ∧
        G.Adj u x ∧ G.Adj v x)).card =
      (univ.filter (fun x =>
        ((G.degree x : ℤ) - (if G.Adj u x then 1 else 0) - (if G.Adj v x then 1 else 0)) = k ∧
        G.Adj u (t x) ∧ G.Adj v x)).card)
    (best : ∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t x))).card ≤
        (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t (e x)))).card)
    (hmix : ∃ x y z w,
      (G.Adj u x ∧ ¬ G.Adj u (t x)) ∧ (¬ G.Adj u y ∧ G.Adj u (t y)) ∧
      G.Adj v x ∧ G.Adj v y ∧
      (G.Adj u z ∧ ¬ G.Adj u (t z)) ∧ (¬ G.Adj u w ∧ G.Adj u (t w)) ∧
      ¬ G.Adj v z ∧ ¬ G.Adj v w)
    (hPQ : ∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
        (if G.Adj x y ∧ G.Adj u x ∧ G.Adj v y then (1:ℤ) else 0) =
      ∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
        (if G.Adj x y ∧ G.Adj u (t x) ∧ G.Adj v y then (1:ℤ) else 0)) :
    False := by
  let P := G.Adj u
  let Q := G.Adj v
  let d : V → ℤ := fun a => (G.degree a : ℤ) - (if P a then 1 else 0) - (if Q a then 1 else 0)
  let L : V → Prop := fun a => P a ∧ ¬ P (t a)
  let R : V → Prop := fun a => ¬ P a ∧ P (t a)
  let C : Finset V := (univ.erase u).erase v
  obtain ⟨x, y, z, w, ⟨px, ntx⟩, ⟨npy, ty⟩, qx, qy, ⟨pz, ntz⟩, ⟨npw, tw⟩, nqz, nqw⟩ := hmix
  have hxu : x ≠ u := px.ne.symm
  have hxv : x ≠ v := qx.ne.symm
  have hyu : y ≠ u := fun e => ty.ne (tu.symm.trans (congrArg t e.symm))
  have hyv : y ≠ v := qy.ne.symm
  have hzu : z ≠ u := pz.ne.symm
  have hzv : z ≠ v := fun e => ntz (by rw [e, tv]; exact e ▸ pz)
  have hwu : w ≠ u := fun e => tw.ne (tu.symm.trans (congrArg t e.symm))
  have hwv : w ≠ v := fun e => npw (by rw [e]; exact tv ▸ (e ▸ tw))
  have hxy : x ≠ y := fun e => npy (e ▸ px)
  have hxz : x ≠ z := fun e => nqz (e ▸ qx)
  have hxw : x ≠ w := fun e => nqw (e ▸ qx)
  have hyz : y ≠ z := fun e => nqz (e ▸ qy)
  have hyw : y ≠ w := fun e => nqw (e ▸ qy)
  have hzw : z ≠ w := fun e => npw (e ▸ pz)
  have hxC : x ∈ C := mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, mem_univ _⟩⟩
  have hyC : y ∈ C := mem_erase.mpr ⟨hyv, mem_erase.mpr ⟨hyu, mem_univ _⟩⟩
  have hzC : z ∈ C := mem_erase.mpr ⟨hzv, mem_erase.mpr ⟨hzu, mem_univ _⟩⟩
  have hwC : w ∈ C := mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwu, mem_univ _⟩⟩
  have hL_ge2 : 2 ≤ (univ.filter L).card := by
    have hsub : ({x, z} : Finset V) ⊆ univ.filter L := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›, ‹_›⟩
    have := card_le_card hsub; rw [card_pair hxz] at this; exact this
  have hC_card : C.card = Fintype.card V - 2 := by
    have hv_in : v ∈ univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ _⟩
    rw [card_erase_of_mem hv_in, card_erase_of_mem (mem_univ u), card_univ]; omega
  have htC : ∀ a ∈ C, t a ∈ C := by
    intro a ha
    have hav : a ≠ v := (mem_erase.mp ha).1
    have hau : a ≠ u := (mem_erase.mp (mem_erase.mp ha).2).1
    exact mem_erase.mpr ⟨fun e => hav (t.injective (e.trans tv.symm)),
      mem_erase.mpr ⟨fun e => hau (t.injective (e.trans tu.symm)), mem_univ _⟩⟩
  have hd_pres : ∀ a ∈ C, d (t a) = d a := by
    intro a ha
    have hav : a ≠ v := (mem_erase.mp ha).1; have hau : a ≠ u := (mem_erase.mp (mem_erase.mp ha).2).1
    have hta := htC a ha
    have htav : t a ≠ v := (mem_erase.mp hta).1; have htau : t a ≠ u := (mem_erase.mp (mem_erase.mp hta).2).1
    have h1 := core_deg_eq G u v huv a hau hav
    have h2 := core_deg_eq G u v huv (t a) htau htav
    have hcard_eq : (C.filter (fun b => G.Adj (t a) b)).card = (C.filter (fun b => G.Adj a b)).card := by
      symm; refine card_bij (fun b _ => t b) ?_ ?_ ?_
      · intro b hb; obtain ⟨hbC, hab⟩ := mem_filter.mp hb
        have hbv : b ≠ v := (mem_erase.mp hbC).1; have hbu : b ≠ u := (mem_erase.mp (mem_erase.mp hbC).2).1
        exact mem_filter.mpr ⟨htC b hbC, (ht a b hau hav hbu hbv).mpr hab⟩
      · intro b₁ _ b₂ _ h; exact t.injective h
      · intro b hb; obtain ⟨hbC, hab⟩ := mem_filter.mp hb
        have hbv : b ≠ v := (mem_erase.mp hbC).1; have hbu : b ≠ u := (mem_erase.mp (mem_erase.mp hbC).2).1
        have htbC : t.symm b ∈ C := mem_erase.mpr
          ⟨fun e => hbv (by rw [← tv, ← e, t.apply_symm_apply]),
           mem_erase.mpr ⟨fun e => hbu (by rw [← tu, ← e, t.apply_symm_apply]), mem_univ _⟩⟩
        have htbv : t.symm b ≠ v := (mem_erase.mp htbC).1; have htbu : t.symm b ≠ u := (mem_erase.mp (mem_erase.mp htbC).2).1
        refine ⟨t.symm b, mem_filter.mpr ⟨htbC, (ht a (t.symm b) hau hav htbu htbv).mp (by simpa using hab)⟩, by simp⟩
    change d (t a) = d a; dsimp only [d, P, Q]; rw [← h1, ← h2, hcard_eq]
  have hjoint_nQ : ∀ k : ℤ,
      (C.filter (fun a => d a = k ∧ P a ∧ ¬ Q a)).card =
      (C.filter (fun a => d a = k ∧ P (t a) ∧ ¬ Q a)).card := by
    intro k
    have hP_all : (C.filter (fun a => d a = k ∧ P (t a))).card = (C.filter (fun a => d a = k ∧ P a)).card := by
      refine card_bij (fun a _ => t a) ?_ ?_ ?_
      · intro a ha; obtain ⟨haC, hda, hpa⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨htC a haC, by rw [hd_pres a haC, hda], hpa⟩
      · intro a _ b _ h; exact t.injective h
      · intro b hb; obtain ⟨hbC, hdb, hpb⟩ := mem_filter.mp hb
        have hbv : b ≠ v := (mem_erase.mp hbC).1; have hbu : b ≠ u := (mem_erase.mp (mem_erase.mp hbC).2).1
        have htbC : t.symm b ∈ C := mem_erase.mpr
          ⟨fun e => hbv (by rw [← tv, ← e, t.apply_symm_apply]),
           mem_erase.mpr ⟨fun e => hbu (by rw [← tu, ← e, t.apply_symm_apply]), mem_univ _⟩⟩
        refine ⟨t.symm b, mem_filter.mpr ⟨htbC, ?_, by simpa using hpb⟩, by simp⟩
        have := hd_pres (t.symm b) htbC; simp only [Equiv.apply_symm_apply] at this; linarith
    have hQ_C : (C.filter (fun a => d a = k ∧ P a ∧ Q a)).card =
        (C.filter (fun a => d a = k ∧ P (t a) ∧ Q a)).card := by
      have eq1 : C.filter (fun a => d a = k ∧ P a ∧ Q a) = univ.filter (fun a => d a = k ∧ P a ∧ Q a) := by
        ext a; simp only [C, mem_filter, mem_erase, mem_univ, and_true, true_and]
        exact ⟨fun h => h.2, fun ⟨hd, hp, hq⟩ => ⟨⟨hq.ne.symm, hp.ne.symm⟩, hd, hp, hq⟩⟩
      have eq2 : C.filter (fun a => d a = k ∧ P (t a) ∧ Q a) = univ.filter (fun a => d a = k ∧ P (t a) ∧ Q a) := by
        ext a; simp only [C, mem_filter, mem_erase, mem_univ, and_true, true_and]
        refine ⟨fun h => h.2, fun ⟨hd, hp, hq⟩ => ⟨⟨hq.ne.symm, ?_⟩, hd, hp, hq⟩⟩
        intro hau; subst hau; rw [tu] at hp; exact G.irrefl hp
      rw [eq1, eq2]; exact joint k
    have s1 := card_filter_add_card_filter_not (s := C.filter (fun a => d a = k ∧ P a)) Q
    have s2 := card_filter_add_card_filter_not (s := C.filter (fun a => d a = k ∧ P (t a))) Q
    simp only [filter_filter, and_assoc] at s1 s2; omega
  have hLQ_RQ_k : ∀ k : ℤ,
      (C.filter (fun a => d a = k ∧ L a ∧ Q a)).card =
      (C.filter (fun a => d a = k ∧ R a ∧ Q a)).card := by
    intro k
    have hQ_C : (C.filter (fun a => d a = k ∧ P a ∧ Q a)).card =
        (C.filter (fun a => d a = k ∧ P (t a) ∧ Q a)).card := by
      have eq1 : C.filter (fun a => d a = k ∧ P a ∧ Q a) = univ.filter (fun a => d a = k ∧ P a ∧ Q a) := by
        ext a; simp only [C, mem_filter, mem_erase, mem_univ, and_true, true_and]
        exact ⟨fun h => h.2, fun ⟨hd, hp, hq⟩ => ⟨⟨hq.ne.symm, hp.ne.symm⟩, hd, hp, hq⟩⟩
      have eq2 : C.filter (fun a => d a = k ∧ P (t a) ∧ Q a) = univ.filter (fun a => d a = k ∧ P (t a) ∧ Q a) := by
        ext a; simp only [C, mem_filter, mem_erase, mem_univ, and_true, true_and]
        refine ⟨fun h => h.2, fun ⟨hd, hp, hq⟩ => ⟨⟨hq.ne.symm, ?_⟩, hd, hp, hq⟩⟩
        intro hau; subst hau; rw [tu] at hp; exact G.irrefl hp
      rw [eq1, eq2]; exact joint k
    have s1 := card_filter_add_card_filter_not (s := C.filter (fun a => d a = k ∧ P a ∧ Q a)) (fun a => P (t a))
    have s2 := card_filter_add_card_filter_not (s := C.filter (fun a => d a = k ∧ P (t a) ∧ Q a)) P
    have heq : (C.filter (fun a => d a = k ∧ P a ∧ Q a)).filter (fun a => P (t a)) =
        (C.filter (fun a => d a = k ∧ P (t a) ∧ Q a)).filter P := by ext a; simp only [mem_filter]; tauto
    have hl : (C.filter (fun a => d a = k ∧ P a ∧ Q a)).filter (fun a => ¬ P (t a)) =
        C.filter (fun a => d a = k ∧ L a ∧ Q a) := by ext a; simp only [mem_filter, L]; tauto
    have hr : (C.filter (fun a => d a = k ∧ P (t a) ∧ Q a)).filter (fun a => ¬ P a) =
        C.filter (fun a => d a = k ∧ R a ∧ Q a) := by ext a; simp only [mem_filter, R]; tauto
    rw [heq, hl] at s1; rw [hr] at s2; omega
  have hLnQ_RnQ_k : ∀ k : ℤ,
      (C.filter (fun a => d a = k ∧ L a ∧ ¬ Q a)).card =
      (C.filter (fun a => d a = k ∧ R a ∧ ¬ Q a)).card := by
    intro k
    have h := hjoint_nQ k
    have s1 := card_filter_add_card_filter_not (s := C.filter (fun a => d a = k ∧ P a ∧ ¬ Q a)) (fun a => P (t a))
    have s2 := card_filter_add_card_filter_not (s := C.filter (fun a => d a = k ∧ P (t a) ∧ ¬ Q a)) P
    have heq : (C.filter (fun a => d a = k ∧ P a ∧ ¬ Q a)).filter (fun a => P (t a)) =
        (C.filter (fun a => d a = k ∧ P (t a) ∧ ¬ Q a)).filter P := by ext a; simp only [mem_filter]; tauto
    have hl : (C.filter (fun a => d a = k ∧ P a ∧ ¬ Q a)).filter (fun a => ¬ P (t a)) =
        C.filter (fun a => d a = k ∧ L a ∧ ¬ Q a) := by ext a; simp only [mem_filter, L]; tauto
    have hr : (C.filter (fun a => d a = k ∧ P (t a) ∧ ¬ Q a)).filter (fun a => ¬ P a) =
        C.filter (fun a => d a = k ∧ R a ∧ ¬ Q a) := by ext a; simp only [mem_filter, R]; tauto
    rw [heq, hl] at s1; rw [hr] at s2; omega
  have lift_perm : ∀ (eC : Equiv.Perm C),
      (∀ a b : C, G.Adj (eC a).1 (eC b).1 ↔ G.Adj a.1 b.1) →
      (∀ a : C, Q (eC a).1 ↔ Q a.1) →
      (univ.filter L).card ≤ (C.filter (fun a => P a ∧ ¬ P (t (if ha : a ∈ C then (eC ⟨a, ha⟩).1 else a)))).card := by
    intro eC heC hQeC
    let eFun : V → V := fun a => if ha : a ∈ C then (eC ⟨a, ha⟩).1 else a
    have heu : eFun u = u := by simp [eFun, C]
    have hev : eFun v = v := by simp [eFun, C]
    have he_inj : Function.Injective eFun := by
      intro a b hab
      by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
      · simp only [eFun, ha, hb, ↓reduceDIte] at hab
        exact congrArg Subtype.val (eC.injective (Subtype.ext hab))
      · simp only [eFun, ha, hb, ↓reduceDIte] at hab; exact absurd (hab ▸ (eC ⟨a, ha⟩).2) hb
      · simp only [eFun, ha, hb, ↓reduceDIte] at hab; exact absurd (hab.symm ▸ (eC ⟨b, hb⟩).2) ha
      · simp only [eFun, ha, hb, ↓reduceDIte] at hab; exact hab
    let e : Equiv.Perm V := Equiv.ofBijective eFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨he_inj, rfl⟩)
    have he_aut : ∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j) := by
      intro i j hiu hju
      change G.Adj (eFun i) (eFun j) ↔ G.Adj i j
      by_cases hiv : i = v
      · rw [hiv, hev]
        by_cases hjv : j = v
        · rw [hjv, hev]
        · have hjC : j ∈ C := mem_erase.mpr ⟨hjv, mem_erase.mpr ⟨hju, mem_univ _⟩⟩
          simp only [eFun, hjC, ↓reduceDIte]; exact hQeC ⟨j, hjC⟩
      · by_cases hjv : j = v
        · rw [hjv, hev]
          have hiC : i ∈ C := mem_erase.mpr ⟨hiv, mem_erase.mpr ⟨hiu, mem_univ _⟩⟩
          simp only [eFun, hiC, ↓reduceDIte, G.adj_comm _ v]; exact hQeC ⟨i, hiC⟩
        · have hiC : i ∈ C := mem_erase.mpr ⟨hiv, mem_erase.mpr ⟨hiu, mem_univ _⟩⟩
          have hjC : j ∈ C := mem_erase.mpr ⟨hjv, mem_erase.mpr ⟨hju, mem_univ _⟩⟩
          simp only [eFun, hiC, hjC, ↓reduceDIte]; exact heC ⟨i, hiC⟩ ⟨j, hjC⟩
    have hbest := best e heu he_aut
    have hfilt : univ.filter (fun a => P a ∧ ¬ P (t (e a))) =
        C.filter (fun a => P a ∧ ¬ P (t (eFun a))) := by
      ext a; simp only [mem_filter, mem_univ, true_and]
      change (P a ∧ ¬ P (t (eFun a))) ↔ a ∈ C ∧ P a ∧ ¬ P (t (eFun a))
      constructor
      · rintro ⟨hpa, hnta⟩
        refine ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨hpa.ne.symm, mem_univ _⟩⟩, hpa, hnta⟩
        intro hav; rw [hav, hev, tv] at hnta; exact hnta (hav ▸ hpa)
      · exact fun h => h.2
    rw [← hfilt]; exact hbest
  have hC5 : C.card = 5 := by omega
  have h4sub : ({x, y, z, w} : Finset V) ⊆ C := by
    intro a ha; simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> assumption
  have h4card : ({x, y, z, w} : Finset V).card = 4 := by
    simp [card_insert_of_notMem, hxy, hxz, hxw, hyz, hyw, hzw]
  have hsdiff_pos : 0 < (C \ {x, y, z, w}).card := by
    rw [card_sdiff, inter_eq_left.mpr h4sub, hC5, h4card]; omega
  obtain ⟨r, hr_sdiff⟩ := card_pos.mp hsdiff_pos
  obtain ⟨hrC, hr_not4⟩ := mem_sdiff.mp hr_sdiff
  simp only [mem_insert, mem_singleton, not_or] at hr_not4
  obtain ⟨hrx, hry, hrz, hrw⟩ := hr_not4
  have hC_eq : C = {x, y, z, w, r} := by
    symm; refine eq_of_subset_of_card_le ?_ ?_
    · intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [hC5]; simp [card_insert_of_notMem, hxy, hxz, hxw, hyz, hyw, hzw,
        Ne.symm hrx, Ne.symm hry, Ne.symm hrz, Ne.symm hrw]
  -- Partition C.filter Prop by d to get |L ∩ Q| = |R ∩ Q| and |L \ Q| = |R \ Q|
  have hpartC : ∀ (Pred : V → Prop),
      (C.filter Pred).card = ∑ k ∈ C.image d, (C.filter (fun a => d a = k ∧ Pred a)).card := by
    intro Pred; rw [← card_biUnion]
    · congr 1; ext a; simp only [mem_biUnion, mem_image, mem_filter]
      exact ⟨fun ⟨haC, hp⟩ => ⟨d a, ⟨a, haC, rfl⟩, haC, rfl, hp⟩, fun ⟨_, _, haC, _, hp⟩ => ⟨haC, hp⟩⟩
    · intro k₁ _ k₂ _ hne
      exact disjoint_left.mpr fun a h1 h2 => hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
  have hLQ_eq : (C.filter (fun a => L a ∧ Q a)).card = (C.filter (fun a => R a ∧ Q a)).card := by
    trans ∑ k ∈ C.image d, (C.filter (fun a => d a = k ∧ L a ∧ Q a)).card
    · convert hpartC (fun a => L a ∧ Q a)
    · rw [sum_congr rfl (fun k _ => hLQ_RQ_k k)]
      symm; convert hpartC (fun a => R a ∧ Q a)
  have hLnQ_eq : (C.filter (fun a => L a ∧ ¬ Q a)).card = (C.filter (fun a => R a ∧ ¬ Q a)).card := by
    trans ∑ k ∈ C.image d, (C.filter (fun a => d a = k ∧ L a ∧ ¬ Q a)).card
    · convert hpartC (fun a => L a ∧ ¬ Q a)
    · rw [sum_congr rfl (fun k _ => hLnQ_RnQ_k k)]
      symm; convert hpartC (fun a => R a ∧ ¬ Q a)
  -- Therefore r is neither in L nor in R, so P (t r) ↔ P r!
  have hr_fixed : P (t r) ↔ P r := by
    have hnotL : ¬ L r := by
      intro hLr
      by_cases hQr : Q r
      · have hge : 2 ≤ (C.filter (fun a => L a ∧ Q a)).card := by
          have hsub : ({x, r} : Finset V) ⊆ C.filter (fun a => L a ∧ Q a) := by
            intro a ha; simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact mem_filter.mpr ⟨hxC, ⟨px, ntx⟩, qx⟩
            · exact mem_filter.mpr ⟨hrC, hLr, hQr⟩
          have := card_le_card hsub; rw [card_pair (Ne.symm hrx)] at this; exact this
        have hle1 : (C.filter (fun a => R a ∧ Q a)).card ≤ 1 := by
          have hsub : C.filter (fun a => R a ∧ Q a) ⊆ {y} := by
            intro a ha; obtain ⟨haC, ⟨npa, ta⟩, qa⟩ := mem_filter.mp ha
            rw [hC_eq] at haC; simp only [mem_insert, mem_singleton] at haC ⊢
            rcases haC with rfl | rfl | rfl | rfl | rfl
            · exact absurd px npa
            · rfl
            · exact absurd pz npa
            · exact absurd qa nqw
            · exact absurd hLr.1 npa
          exact (card_le_card hsub).trans (by simp)
        omega
      · have hge : 2 ≤ (C.filter (fun a => L a ∧ ¬ Q a)).card := by
          have hsub : ({z, r} : Finset V) ⊆ C.filter (fun a => L a ∧ ¬ Q a) := by
            intro a ha; simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact mem_filter.mpr ⟨hzC, ⟨pz, ntz⟩, nqz⟩
            · exact mem_filter.mpr ⟨hrC, hLr, hQr⟩
          have := card_le_card hsub; rw [card_pair (Ne.symm hrz)] at this; exact this
        have hle1 : (C.filter (fun a => R a ∧ ¬ Q a)).card ≤ 1 := by
          have hsub : C.filter (fun a => R a ∧ ¬ Q a) ⊆ {w} := by
            intro a ha; obtain ⟨haC, ⟨npa, ta⟩, nqa⟩ := mem_filter.mp ha
            rw [hC_eq] at haC; simp only [mem_insert, mem_singleton] at haC ⊢
            rcases haC with rfl | rfl | rfl | rfl | rfl
            · exact absurd px npa
            · exact absurd qy nqa
            · exact absurd pz npa
            · rfl
            · exact absurd hLr.1 npa
          exact (card_le_card hsub).trans (by simp)
        omega
    have hnotR : ¬ R r := by
      intro hRr
      by_cases hQr : Q r
      · have hge : 2 ≤ (C.filter (fun a => R a ∧ Q a)).card := by
          have hsub : ({y, r} : Finset V) ⊆ C.filter (fun a => R a ∧ Q a) := by
            intro a ha; simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact mem_filter.mpr ⟨hyC, ⟨npy, ty⟩, qy⟩
            · exact mem_filter.mpr ⟨hrC, hRr, hQr⟩
          have := card_le_card hsub; rw [card_pair (Ne.symm hry)] at this; exact this
        have hle1 : (C.filter (fun a => L a ∧ Q a)).card ≤ 1 := by
          have hsub : C.filter (fun a => L a ∧ Q a) ⊆ {x} := by
            intro a ha; obtain ⟨haC, ⟨pa, nta⟩, qa⟩ := mem_filter.mp ha
            rw [hC_eq] at haC; simp only [mem_insert, mem_singleton] at haC ⊢
            rcases haC with rfl | rfl | rfl | rfl | rfl
            · rfl
            · exact absurd pa npy
            · exact absurd qa nqz
            · exact absurd pa npw
            · exact absurd pa hRr.1
          exact (card_le_card hsub).trans (by simp)
        omega
      · have hge : 2 ≤ (C.filter (fun a => R a ∧ ¬ Q a)).card := by
          have hsub : ({w, r} : Finset V) ⊆ C.filter (fun a => R a ∧ ¬ Q a) := by
            intro a ha; simp only [mem_insert, mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact mem_filter.mpr ⟨hwC, ⟨npw, tw⟩, nqw⟩
            · exact mem_filter.mpr ⟨hrC, hRr, hQr⟩
          have := card_le_card hsub; rw [card_pair (Ne.symm hrw)] at this; exact this
        have hle1 : (C.filter (fun a => L a ∧ ¬ Q a)).card ≤ 1 := by
          have hsub : C.filter (fun a => L a ∧ ¬ Q a) ⊆ {z} := by
            intro a ha; obtain ⟨haC, ⟨pa, nta⟩, nqa⟩ := mem_filter.mp ha
            rw [hC_eq] at haC; simp only [mem_insert, mem_singleton] at haC ⊢
            rcases haC with rfl | rfl | rfl | rfl | rfl
            · exact absurd qx nqa
            · exact absurd pa npy
            · rfl
            · exact absurd pa npw
            · exact absurd pa hRr.1
          exact (card_le_card hsub).trans (by simp)
        omega
    exact ⟨fun h => Classical.byContradiction fun hnp => hnotR ⟨hnp, h⟩,
           fun h => Classical.byContradiction fun hnt => hnotL ⟨h, hnt⟩⟩
  -- Build φ : Fin 5 ≃ C
  let f5 : Fin 5 → C := fun i => match i with
    | ⟨0, _⟩ => ⟨x, hxC⟩ | ⟨1, _⟩ => ⟨y, hyC⟩ | ⟨2, _⟩ => ⟨z, hzC⟩
    | ⟨3, _⟩ => ⟨w, hwC⟩ | ⟨4, _⟩ => ⟨r, hrC⟩
  have hf5_inj : Function.Injective f5 := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [Fin.mk.injEq]
    have hij' : (f5 ⟨i, hi⟩).1 = (f5 ⟨j, hj⟩).1 := congrArg Subtype.val hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
    | 0, 1 => exact absurd hij' hxy
    | 1, 0 => exact absurd hij'.symm hxy
    | 0, 2 => exact absurd hij' hxz
    | 2, 0 => exact absurd hij'.symm hxz
    | 0, 3 => exact absurd hij' hxw
    | 3, 0 => exact absurd hij'.symm hxw
    | 0, 4 => exact absurd hij'.symm hrx
    | 4, 0 => exact absurd hij' hrx
    | 1, 2 => exact absurd hij' hyz
    | 2, 1 => exact absurd hij'.symm hyz
    | 1, 3 => exact absurd hij' hyw
    | 3, 1 => exact absurd hij'.symm hyw
    | 1, 4 => exact absurd hij'.symm hry
    | 4, 1 => exact absurd hij' hry
    | 2, 3 => exact absurd hij' hzw
    | 3, 2 => exact absurd hij'.symm hzw
    | 2, 4 => exact absurd hij'.symm hrz
    | 4, 2 => exact absurd hij' hrz
    | 3, 4 => exact absurd hij'.symm hrw
    | 4, 3 => exact absurd hij' hrw
    | _ + 5, _ => omega
    | _, _ + 5 => omega
  let φ : Fin 5 ≃ C := Equiv.ofBijective f5
    ((Fintype.bijective_iff_injective_and_card f5).mpr ⟨hf5_inj, by rw [Fintype.card_fin, Fintype.card_coe, hC5]⟩)
  let bits5 : Nat → Bool := fun k => match k with
    | 0 => decide (G.Adj (φ 0).1 (φ 1).1) | 1 => decide (G.Adj (φ 0).1 (φ 2).1)
    | 2 => decide (G.Adj (φ 0).1 (φ 3).1) | 3 => decide (G.Adj (φ 0).1 (φ 4).1)
    | 4 => decide (G.Adj (φ 1).1 (φ 2).1) | 5 => decide (G.Adj (φ 1).1 (φ 3).1)
    | 6 => decide (G.Adj (φ 1).1 (φ 4).1) | 7 => decide (G.Adj (φ 2).1 (φ 3).1)
    | 8 => decide (G.Adj (φ 2).1 (φ 4).1) | _ => decide (G.Adj (φ 3).1 (φ 4).1)
  let m : Nat := encodeMask 10 bits5
  have hm_lt : m < 1024 := encodeMask_lt 10 bits5
  have hadj5 : ∀ i j : Fin 5, adj5 m i j = true ↔ G.Adj (φ i).1 (φ j).1 :=
    encodeMask10_adj5 (fun i j => G.Adj (φ i).1 (φ j).1) (fun _ => G.irrefl) (fun _ _ => G.adj_comm _ _)
  have hm_ne0 : m ≠ 0 := by
    intro hm0; apply varied; refine ⟨False, fun i j hiu hiv hju hjv hij => ?_⟩
    have hiC : i ∈ C := mem_erase.mpr ⟨hiv, mem_erase.mpr ⟨hiu, mem_univ _⟩⟩
    have hjC : j ∈ C := mem_erase.mpr ⟨hjv, mem_erase.mpr ⟨hju, mem_univ _⟩⟩
    have := hadj5 (φ.symm ⟨i, hiC⟩) (φ.symm ⟨j, hjC⟩)
    simp only [Equiv.apply_symm_apply, hm0, adj5_zero] at this
    exact iff_false_intro (fun h => Bool.noConfusion (this.mpr h))
  have hm_ne1023 : m ≠ 1023 := by
    intro hm1023; apply varied; refine ⟨True, fun i j hiu hiv hju hjv hij => ?_⟩
    have hiC : i ∈ C := mem_erase.mpr ⟨hiv, mem_erase.mpr ⟨hiu, mem_univ _⟩⟩
    have hjC : j ∈ C := mem_erase.mpr ⟨hjv, mem_erase.mpr ⟨hju, mem_univ _⟩⟩
    have hne : φ.symm ⟨i, hiC⟩ ≠ φ.symm ⟨j, hjC⟩ := fun e => hij (congrArg Subtype.val (φ.symm.injective e))
    have := hadj5 (φ.symm ⟨i, hiC⟩) (φ.symm ⟨j, hjC⟩)
    simp only [Equiv.apply_symm_apply, hm1023, adj5_full _ _ hne] at this
    exact iff_true_intro (this.mp trivial)
  let p4 : Bool := decide (P r)
  let q4 : Bool := decide (Q r)
  have hp5 : ∀ i : Fin 5, p5_fn p4 i = true ↔ P (φ i).1 := by
    rintro ⟨_ | _ | _ | _ | _ | i, hi⟩
    · exact iff_of_true rfl px
    · exact iff_of_false Bool.noConfusion npy
    · exact iff_of_true rfl pz
    · exact iff_of_false Bool.noConfusion npw
    · exact decide_eq_true_iff
    · omega
  have hq5 : ∀ i : Fin 5, q5_fn q4 i = true ↔ Q (φ i).1 := by
    rintro ⟨_ | _ | _ | _ | _ | i, hi⟩
    · exact iff_of_true rfl qx
    · exact iff_of_true rfl qy
    · exact iff_of_false Bool.noConfusion nqz
    · exact iff_of_false Bool.noConfusion nqw
    · exact decide_eq_true_iff
    · omega
  let t' : Fin 5 → Fin 5 := fun i => φ.symm ⟨t (φ i).1, htC (φ i).1 (φ i).2⟩
  have ht'_inj : Function.Injective t' := fun a b hab =>
    φ.injective (Subtype.ext (t.injective (congrArg Subtype.val (φ.symm.injective hab))))
  have ht'_mem : ∃ f ∈ perms5_t p4, ∀ i, f i = t' i := by
    apply mem_perms5_t p4 t' ht'_inj
    intro i
    rw [Bool.eq_iff_iff, hp5]
    simp only [t', Equiv.apply_symm_apply]
    rcases i with ⟨_ | _ | _ | _ | _ | i, hi⟩
    · exact iff_of_false ntx Bool.noConfusion
    · exact iff_of_true ty rfl
    · exact iff_of_false ntz Bool.noConfusion
    · exact iff_of_true tw rfl
    · exact hr_fixed.trans decide_eq_true_iff.symm
    · omega
  obtain ⟨tf, htf_mem, htf_eq⟩ := ht'_mem
  have hisAut_t : isAut5 m tf = true := by
    rw [isAut5, List.all_eq_true]; intro i _; rw [List.all_eq_true]; intro j _
    rw [beq_iff_eq, Bool.eq_iff_iff, hadj5, hadj5, htf_eq, htf_eq]
    simp only [t', Equiv.apply_symm_apply]
    have hiC := (φ i).2; have hjC := (φ j).2
    exact ht _ _ (mem_erase.mp (mem_erase.mp hiC).2).1 (mem_erase.mp hiC).1
      (mem_erase.mp (mem_erase.mp hjC).2).1 (mem_erase.mp hjC).1
  have hdeg_eq : ∀ i : Fin 5, (deg5 m i : ℤ) = d (φ i).1 := by
    intro i; have hiC := (φ i).2
    dsimp only [d, P, Q]
    rw [← core_deg_eq G u v huv (φ i).1 (mem_erase.mp (mem_erase.mp hiC).2).1 (mem_erase.mp hiC).1]
    norm_cast
    have hlen : deg5 m i = (univ.filter (fun j : Fin 5 => adj5 m i j = true)).card := by
      simp only [deg5, ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
      congr 1; ext j; simp
    rw [hlen]; refine card_bij (fun j _ => (φ j).1) ?_ ?_ ?_
    · intro j hj; exact mem_filter.mpr ⟨(φ j).2, (hadj5 i j).mp (mem_filter.mp hj).2⟩
    · intro a _ b _ h; exact φ.injective (Subtype.ext h)
    · intro b hb; obtain ⟨hbC, hab⟩ := mem_filter.mp hb
      refine ⟨φ.symm ⟨b, hbC⟩, mem_filter.mpr ⟨mem_univ _, (hadj5 i _).mpr (by simpa using hab)⟩, by simp⟩
  have hd01 : deg5 m 0 = deg5 m 1 := by
    have h := hLQ_RQ_k (d x)
    have hpos : 0 < (C.filter (fun a => d a = d x ∧ L a ∧ Q a)).card :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨hxC, rfl, ⟨px, ntx⟩, qx⟩⟩
    obtain ⟨a, ha⟩ := card_pos.mp (h ▸ hpos)
    obtain ⟨haC, hda, ⟨npa, ta⟩, qa⟩ := mem_filter.mp ha
    rw [hC_eq] at haC; simp only [mem_insert, mem_singleton] at haC
    have hay : a = y := by
      rcases haC with rfl | rfl | rfl | rfl | rfl
      · exact absurd px npa
      · rfl
      · exact absurd pz npa
      · exact absurd qa nqw
      · exact absurd (hr_fixed.mp ta) npa
    subst hay; have e0 := hdeg_eq 0; have e1 := hdeg_eq 1
    change (deg5 m 0 : ℤ) = d x at e0; change (deg5 m 1 : ℤ) = d a at e1; omega
  have hd23 : deg5 m 2 = deg5 m 3 := by
    have h := hLnQ_RnQ_k (d z)
    have hpos : 0 < (C.filter (fun a => d a = d z ∧ L a ∧ ¬ Q a)).card :=
      card_pos.mpr ⟨z, mem_filter.mpr ⟨hzC, rfl, ⟨pz, ntz⟩, nqz⟩⟩
    obtain ⟨a, ha⟩ := card_pos.mp (h ▸ hpos)
    obtain ⟨haC, hda, ⟨npa, ta⟩, nqa⟩ := mem_filter.mp ha
    rw [hC_eq] at haC; simp only [mem_insert, mem_singleton] at haC
    have haw : a = w := by
      rcases haC with rfl | rfl | rfl | rfl | rfl
      · exact absurd px npa
      · exact absurd qy nqa
      · exact absurd pz npa
      · rfl
      · exact absurd (hr_fixed.mp ta) npa
    subst haw; have e2 := hdeg_eq 2; have e3 := hdeg_eq 3
    change (deg5 m 2 : ℤ) = d z at e2; change (deg5 m 3 : ℤ) = d a at e3; omega
  -- Show ePQ_eq5 m q4 = true from hPQ!
  have hePQ5 : ePQ_eq5 m q4 = true := by
    have hrow : ∀ i : Fin 5,
        (((List.finRange 5).filter (fun j => q5_fn q4 j && adj5 m i j)).length : ℤ) =
        ∑ b ∈ C, if G.Adj (φ i).1 b ∧ Q b then (1:ℤ) else 0 := by
      intro i
      have h1 : ((List.finRange 5).filter (fun j => q5_fn q4 j && adj5 m i j)).length =
          (univ.filter (fun j : Fin 5 => q5_fn q4 j = true ∧ adj5 m i j = true)).card := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
        congr 1; ext j; simp
      rw [h1, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      norm_cast
      refine card_bij (fun j _ => (φ j).1) ?_ ?_ ?_
      · intro j hj; obtain ⟨_, hqj, had⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨(φ j).2, (hadj5 i j).mp had, (hq5 j).mp hqj⟩
      · intro a _ b _ h; exact φ.injective (Subtype.ext h)
      · intro b hb; obtain ⟨hbC, hab, hqb⟩ := mem_filter.mp hb
        refine ⟨φ.symm ⟨b, hbC⟩, mem_filter.mpr ⟨mem_univ _, (hq5 _).mpr (by simpa using hqb),
          (hadj5 i _).mpr (by simpa using hab)⟩, by simp⟩
    have hsum_expand : ∀ (P' : V → Prop),
        (∑ a ∈ C, ∑ b ∈ C, if G.Adj a b ∧ P' a ∧ Q b then (1:ℤ) else 0) =
        (if P' x then ∑ b ∈ C, if G.Adj x b ∧ Q b then (1:ℤ) else 0 else 0) +
        (if P' y then ∑ b ∈ C, if G.Adj y b ∧ Q b then (1:ℤ) else 0 else 0) +
        (if P' z then ∑ b ∈ C, if G.Adj z b ∧ Q b then (1:ℤ) else 0 else 0) +
        (if P' w then ∑ b ∈ C, if G.Adj w b ∧ Q b then (1:ℤ) else 0 else 0) +
        (if P' r then ∑ b ∈ C, if G.Adj r b ∧ Q b then (1:ℤ) else 0 else 0) := by
      intro P'
      have hstep : ∀ a ∈ C, (∑ b ∈ C, if G.Adj a b ∧ P' a ∧ Q b then (1:ℤ) else 0) =
          if P' a then ∑ b ∈ C, if G.Adj a b ∧ Q b then (1:ℤ) else 0 else 0 := fun a _ => by
        by_cases hp : P' a
        · simp [hp]
        · simp [hp]
      rw [sum_congr rfl hstep, hC_eq]
      simp [sum_insert, hxy, hxz, hxw, hyz, hyw, hzw, Ne.symm hrx, Ne.symm hry, Ne.symm hrz, Ne.symm hrw, add_assoc]
    have hG := hsum_expand P
    have hJ := hsum_expand (fun a => P (t a))
    change (∑ a ∈ C, ∑ b ∈ C, if G.Adj a b ∧ P a ∧ Q b then (1:ℤ) else 0) =
      ∑ a ∈ C, ∑ b ∈ C, if G.Adj a b ∧ P (t a) ∧ Q b then (1:ℤ) else 0 at hPQ
    rw [hG, hJ] at hPQ
    dsimp only [P] at hPQ
    have htr : G.Adj u (t r) ↔ G.Adj u r := hr_fixed
    rw [if_pos px, if_neg npy, if_pos pz, if_neg npw,
        if_neg ntx, if_pos ty, if_neg ntz, if_pos tw] at hPQ
    have hrr : (if G.Adj u (t r) then ∑ b ∈ C, if G.Adj r b ∧ Q b then (1:ℤ) else 0 else 0) =
        (if G.Adj u r then ∑ b ∈ C, if G.Adj r b ∧ Q b then (1:ℤ) else 0 else 0) :=
      if_congr htr rfl rfl
    rw [hrr] at hPQ
    have r0 := hrow 0; have r1 := hrow 1; have r2 := hrow 2; have r3 := hrow 3
    change (_ : ℤ) = ∑ b ∈ C, if G.Adj x b ∧ Q b then (1:ℤ) else 0 at r0
    change (_ : ℤ) = ∑ b ∈ C, if G.Adj y b ∧ Q b then (1:ℤ) else 0 at r1
    change (_ : ℤ) = ∑ b ∈ C, if G.Adj z b ∧ Q b then (1:ℤ) else 0 at r2
    change (_ : ℤ) = ∑ b ∈ C, if G.Adj w b ∧ Q b then (1:ℤ) else 0 at r3
    simp only [ePQ_eq5, beq_iff_eq]; omega
  have hchk_all : (List.range 1024).all (fun m => (perms5_t p4).all (fun t => check5_one p4 q4 m t)) = true := by
    cases p4 <;> cases q4
    · exact check5_ff
    · exact check5_ft
    · exact check5_tf
    · exact check5_tt
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hchk_all m (List.mem_range.mpr hm_lt)) tf htf_mem
  simp only [check5_one, Bool.or_eq_true, beq_iff_eq, hm_ne0, hm_ne1023, or_self, ↓reduceIte, hisAut_t,
    Bool.not_true, Bool.false_eq_true, bne_iff_ne, ne_eq, hd01, hd23, not_true_eq_false, hePQ5] at hchk
  obtain ⟨ef, hef_mem, hef_cond⟩ := List.any_eq_true.mp hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hef_cond
  obtain ⟨hef_aut, hef_lt⟩ := hef_cond
  have hbij_q := List.all_eq_true.mp (perms5_q_bij q4) ef hef_mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hbij_q
  have hef_surj : Function.Surjective ef := fun b => by
    obtain ⟨a, _, ha⟩ := hbij_q.1 b (List.mem_finRange b); exact ⟨a, ha⟩
  let ef_perm : Equiv.Perm (Fin 5) := Equiv.ofBijective ef ⟨Finite.injective_iff_surjective.mpr hef_surj, hef_surj⟩
  have hef_app : ∀ i, ef_perm i = ef i := fun _ => rfl
  let eC : Equiv.Perm C := φ.symm.trans (ef_perm.trans φ)
  have heC_adj : ∀ a b : C, G.Adj (eC a).1 (eC b).1 ↔ G.Adj a.1 b.1 := by
    intro a b
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hef_aut (φ.symm a) (List.mem_finRange _))
      (φ.symm b) (List.mem_finRange _)
    rw [beq_iff_eq, Bool.eq_iff_iff, hadj5, hadj5] at h1; simpa [eC, hef_app] using h1
  have heC_Q : ∀ a : C, Q (eC a).1 ↔ Q a.1 := by
    intro a; have h1 := hbij_q.2 (φ.symm a) (List.mem_finRange _)
    rw [Bool.eq_iff_iff, hq5, hq5] at h1; simpa [eC, hef_app] using h1
  have hle_best := lift_perm eC heC_adj heC_Q
  have hcard_lt : (C.filter (fun a => P a ∧ ¬ P (t (if ha : a ∈ C then (eC ⟨a, ha⟩).1 else a)))).card =
      ((List.finRange 5).filter (fun i => p5_fn p4 i && !(p5_fn p4 (tf (ef i))))).length := by
    rw [finRange_filter_and_not]
    refine card_bij (fun a ha => φ.symm ⟨a, (mem_filter.mp ha).1⟩) ?_ ?_ ?_
    · intro a ha; obtain ⟨haC, hpa, hnta⟩ := mem_filter.mp ha
      simp only [haC, ↓reduceDIte] at hnta
      refine mem_filter.mpr ⟨mem_univ _, (hp5 _).mpr (by simpa using hpa), ?_⟩
      cases hb : p5_fn p4 (tf (ef (φ.symm ⟨a, haC⟩)))
      · rfl
      · exfalso; apply hnta; have := (hp5 _).mp hb; rw [htf_eq] at this
        simpa [t', eC, hef_app] using this
    · intro a ha b hb heq; exact congrArg Subtype.val (φ.symm.injective heq)
    · intro i hi; obtain ⟨_, hpi, hnti⟩ := mem_filter.mp hi
      refine ⟨(φ i).1, mem_filter.mpr ⟨(φ i).2, (hp5 i).mp hpi, ?_⟩, by simp⟩
      simp only [(φ i).2, ↓reduceDIte]; intro hp'
      have h1 : p5_fn p4 (tf (ef i)) = true := by rw [htf_eq, hp5]; simpa [t', eC, hef_app] using hp'
      rw [h1] at hnti; exact Bool.noConfusion hnti
  omega

theorem H1_proof {V : Type} [Fintype V] (G : SimpleGraph V) (u v : V) (t : Equiv.Perm V)
    (hn : 6 ≤ Fintype.card V) (hle : Fintype.card V ≤ 7) (huv : u ≠ v)
    (varied : ¬ ∃ r : Prop, ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → i ≠ j → (G.Adj i j ↔ r))
    (tu : t u = u) (tv : t v = v)
    (ht : ∀ i j, i ≠ u → i ≠ v → j ≠ u → j ≠ v → (G.Adj (t i) (t j) ↔ G.Adj i j))
    (joint : ∀ k : ℤ, (univ.filter (fun x =>
        ((G.degree x : ℤ) - (if G.Adj u x then 1 else 0) - (if G.Adj v x then 1 else 0)) = k ∧
        G.Adj u x ∧ G.Adj v x)).card =
      (univ.filter (fun x =>
        ((G.degree x : ℤ) - (if G.Adj u x then 1 else 0) - (if G.Adj v x then 1 else 0)) = k ∧
        G.Adj u (t x) ∧ G.Adj v x)).card)
    (best : ∀ e : Equiv.Perm V, e u = u →
      (∀ i j, i ≠ u → j ≠ u → (G.Adj (e i) (e j) ↔ G.Adj i j)) →
      (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t x))).card ≤
        (univ.filter (fun x => G.Adj u x ∧ ¬ G.Adj u (t (e x)))).card)
    (hmix : ∃ x y z w,
      (G.Adj u x ∧ ¬ G.Adj u (t x)) ∧ (¬ G.Adj u y ∧ G.Adj u (t y)) ∧
      G.Adj v x ∧ G.Adj v y ∧
      (G.Adj u z ∧ ¬ G.Adj u (t z)) ∧ (¬ G.Adj u w ∧ G.Adj u (t w)) ∧
      ¬ G.Adj v z ∧ ¬ G.Adj v w)
    (hPQ : ∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
        (if G.Adj x y ∧ G.Adj u x ∧ G.Adj v y then (1:ℤ) else 0) =
      ∑ x ∈ (univ.erase u).erase v, ∑ y ∈ (univ.erase u).erase v,
        (if G.Adj x y ∧ G.Adj u (t x) ∧ G.Adj v y then (1:ℤ) else 0)) :
    False := by
  by_cases h6 : Fintype.card V = 6
  · exact H1_proof_6 G u v t h6 huv varied tu tv ht joint best hmix hPQ
  · exact H1_proof_7 G u v t (by omega) huv varied tu tv ht joint best hmix hPQ

end OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro V _ G u v t hn hle huv varied tu tv ht P Q d L R joint best hmix hPQ
  exact OMA.P_ReconstructionConjecture_reconstruction_conjecture_R2_H2_R2_H2_R1_H2_R1_H1.H1_proof
    G u v t hn hle huv varied tu tv ht joint best hmix hPQ
