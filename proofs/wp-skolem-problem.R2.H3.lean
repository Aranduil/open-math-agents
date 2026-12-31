import OMAReductions.R_wp_skolem_problem_R2
import Mathlib

/-!
以原始递归计算通项和有界搜索。整数运算部分改编自
https://github.com/lsernau/abc-lean/blob/main/src/Lib/Computability/Arithmetic.lean
Copyright 2026 Anthropic, PBC. Apache-2.0.
-/

open OMA.S_wp_skolem_problem OMA.R_wp_skolem_problem_R2

namespace Growth
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ tower k x
end Growth
namespace OMA.R_wp_skolem_problem_R2
def modulus (k : ℕ) := (2 * k ^ 4).factorial

def blockBound (k H : ℕ) := (H + 1) ^ (2 * k * modulus k)

def threshold (k H : ℕ) :=
  Growth.tower 4 (k + 119) * blockBound k H + k.factorial * blockBound k H + (2 * k + 1)

def bound (k H : ℕ) := modulus k * threshold k H + k

def height (p : List ℤ × List ℤ) := ((p.1 ++ p.2).map Int.natAbs).sum

end OMA.R_wp_skolem_problem_R2
namespace SkolemSearch
open Primrec

variable {α : Type} [Primcodable α]

theorem splitInt {f : ℤ → α} (pos : Primrec fun n : ℕ => f n)
    (neg : Primrec fun n => f (Int.negSucc n)) : Primrec f := by
  have split : Primrec Equiv.intEquivNatSumNat :=
    encode_iff.1 (Primrec.encode.of_eq fun a => by cases a <;> rfl)
  exact (sumCasesOn split (pos.comp snd).to₂ (neg.comp snd).to₂).of_eq fun a => by
    cases a <;> rfl

theorem absPrim : Primrec Int.natAbs := splitInt .id succ
theorem posPrim : Primrec Int.toNat := splitInt .id (const 0)
theorem negPrim : Primrec (fun a : ℤ => (-a).toNat) := by
  apply splitInt
  · exact (const 0).of_eq (by intro n; omega)
  · exact succ.of_eq (by intro n; simp [Int.negSucc_eq])

theorem diffPrim {p n : α → ℕ} (hp : Primrec p) (hn : Primrec n) :
    Primrec fun x => (p x : ℤ) - n x := by
  have h : Primrec fun a =>
      if n a ≤ p a then ((p a - n a : ℕ) : ℤ) else .negSucc (n a - (p a + 1)) :=
    ite (nat_le.comp hn hp) (encode_iff.mp (nat_double.comp (nat_sub.comp hp hn)))
      (encode_iff.mp (nat_double_succ.comp (nat_sub.comp hn (succ.comp hp))))
  exact h.of_eq fun a => by split <;> omega

theorem addPrim : Primrec₂ (fun a b : ℤ => a + b) := by
  refine (diffPrim (nat_add.comp (posPrim.comp fst) (posPrim.comp snd))
    (nat_add.comp (negPrim.comp fst) (negPrim.comp snd))).to₂.of_eq ?_
  intro a b
  omega

theorem mulPrim : Primrec₂ (fun a b : ℤ => a * b) := by
  have pp : Primrec (fun q : ℤ × ℤ => q.1.toNat * q.2.toNat) :=
    nat_mul.comp (posPrim.comp fst) (posPrim.comp snd)
  have nn : Primrec (fun q : ℤ × ℤ => (-q.1).toNat * (-q.2).toNat) :=
    nat_mul.comp (negPrim.comp fst) (negPrim.comp snd)
  have pn : Primrec (fun q : ℤ × ℤ => q.1.toNat * (-q.2).toNat) :=
    nat_mul.comp (posPrim.comp fst) (negPrim.comp snd)
  have np : Primrec (fun q : ℤ × ℤ => (-q.1).toNat * q.2.toNat) :=
    nat_mul.comp (negPrim.comp fst) (posPrim.comp snd)
  refine (diffPrim (nat_add.comp pp nn) (nat_add.comp pn np)).to₂.of_eq ?_
  intro a b
  conv_rhs => rw [← a.toNat_sub_toNat_neg, ← b.toNat_sub_toNat_neg]
  push_cast
  ring

abbrev Input := List ℤ × List ℤ

def nextVal (p : Input) (l : List ℤ) : ℤ :=
  if l.length < p.1.length then p.2.getD l.length 0
  else ((List.range p.1.length).map fun i =>
    p.1.getD i 0 * l.getD (l.length - p.1.length + i) 0).sum

theorem nextPrim : Primrec₂ nextVal := by
  have c : Primrec (fun q : Input × List ℤ => q.1.1) := fst.comp fst
  have x : Primrec (fun q : Input × List ℤ => q.1.2) := snd.comp fst
  have k := list_length.comp c
  have l : Primrec (fun q : Input × List ℤ => q.2) := snd
  have n := list_length.comp l
  have s : Primrec (List.sum : List ℤ → ℤ) := list_foldr .id (const 0) (Primrec.comp addPrim snd).to₂
  refine (Primrec.ite (nat_lt.comp n k) ((list_getD 0).comp x n)
    (s.comp (list_map (g := fun (q : Input × List ℤ) i => q.1.1.getD i 0 * q.2.getD (q.2.length - q.1.1.length + i) 0)
      (list_range.comp k) ?_))).to₂
  exact (mulPrim.comp ((list_getD 0).comp (c.comp fst) snd)
    ((list_getD 0).comp (l.comp fst) (nat_add.comp ((nat_sub.comp n k).comp fst) snd))).to₂

theorem seqPrim : Primrec₂ seqOf := by
  refine nat_strong_rec seqOf (option_some.comp nextPrim).to₂ ?_
  intro p n
  simp only [nextVal, List.length_map, List.length_range, Option.some.injEq]
  split
  · rename_i h
    exact ((recurrenceOf p.1).mkSol_eq_init (fun i => p.2.getD i 0) ⟨n, h⟩).symm
  · rename_i h
    have sol : seqOf p n = ∑ i : Fin p.1.length,
        p.1.get i * seqOf p (n - p.1.length + i.val) := by
      have hs := (recurrenceOf p.1).is_sol_mkSol (fun i => p.2.getD i 0) (n - p.1.length)
      change seqOf p (n - p.1.length + p.1.length) = _ at hs
      rwa [Nat.sub_add_cancel (Nat.le_of_not_gt h)] at hs
    rw [sol, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.length_ofFn] at hj
    have lt : n - p.1.length + i < n := by omega
    simp [hj, lt]

theorem fac : Primrec Nat.factorial := by
  have step : Primrec₂ fun n p : ℕ => (n + 1) * p := (nat_mul.comp (succ.comp fst) snd).to₂
  exact (nat_rec₁ 1 step).of_eq fun n => by induction n <;> simp [*, Nat.factorial]

theorem powPrim : Primrec₂ (fun m n : ℕ => m ^ n) := Primrec₂.unpaired'.mp Nat.Primrec.pow

theorem towerPrim (m : ℕ) : Primrec (Growth.tower m) := by
  induction m with
  | zero => exact Primrec.id.of_eq fun _ => rfl
  | succ m h => exact (powPrim.comp (const 2) h).of_eq fun _ => rfl

theorem boundPrim : Primrec (fun p : Input => bound p.1.length (height p)) := by
  have k : Primrec (fun p : Input => p.1.length) := list_length.comp fst
  have s : Primrec (List.sum : List ℕ → ℕ) := list_foldr .id (const 0) (Primrec.comp nat_add snd).to₂
  have H : Primrec height :=
    s.comp (list_map (list_append.comp fst snd) (absPrim.comp snd).to₂)
  have L := fac.comp (nat_double.comp (powPrim.comp k (const 4)))
  have B := powPrim.comp (succ.comp H) (nat_mul.comp (nat_double.comp k) L)
  have C := (towerPrim 4).comp (nat_add.comp k (const 119))
  exact nat_add.comp (nat_mul.comp L (nat_add.comp
    (nat_add.comp (nat_mul.comp C B) (nat_mul.comp (fac.comp k) B))
    (succ.comp (nat_double.comp k)))) k

end SkolemSearch

theorem OMA.solution : OMA.R_wp_skolem_problem_R2.H3 := by
  change PrimrecPred fun p : SkolemSearch.Input => ∃ n ≤ bound p.1.length (height p), seqOf p n = 0
  have test : PrimrecRel fun (n : ℕ) (p : SkolemSearch.Input) => seqOf p n = 0 :=
    Primrec.eq.comp (SkolemSearch.seqPrim.comp Primrec.snd Primrec.fst) (.const 0)
  exact (test.exists_mem_list.comp (Primrec.list_range.comp (Primrec.succ.comp SkolemSearch.boundPrim)) .id).of_eq
    fun _ => by simp
