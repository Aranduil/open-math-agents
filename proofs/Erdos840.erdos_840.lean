-- Credit: @GusEllerm
-- Adapted from https://github.com/1337isnot1337/solved-conjectures
-- Commit: cc1e192bb186f01bd852440260a1baa4d9303425
-- Path: lean/Conjectures/SumCurveMain.lean (and transitive lean/Conjectures/ dependencies)
-- Original authors: OpenAI Codex and Cinna Davis (https://itsdavis.com/solved-conjectures/results/erdos-819-quasi-sidon/)
-- License: MIT (reproduced verbatim below)
/-
MIT License

Copyright (c) 2026 Repository contributors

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

import FormalConjectures.ErdosProblems.«840»
import Mathlib

/-!
# Erdős Problem 840 — Sharp Quasi-Sidon Constant

Ports the MIT-licensed Lean 4 proof `SumCurve.erdos840` from
`1337isnot1337/solved-conjectures` (commit `cc1e192bb186f01bd852440260a1baa4d9303425`)
to `FormalConjectures.ErdosProblems.«840»`, showing that the sharp quasi-Sidon
constant is `Real.sqrt (2 / SumCurve.bestHeight.toReal)` where `SumCurve.bestHeight`
is the continuous autoconvolution constant on `[0, 1]`.
-/

-- === Conjectures.PostageCore ===
section
namespace Postage
open Finset
noncomputable section

variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

/-- An exact representation with repetitions allowed. -/
def Rep (A : Finset ℤ) (h : ℕ) (x : ℤ) :=
  ∃ f : Fin h → ℤ, (∀ i, f i ∈ A) ∧ ∑ i, f i = x

/-- The flag is true for nonnegative denominations and false for signed ones. -/
def Allowed (pos : Bool) (A : Finset ℤ) := pos = true → ∀ a ∈ A, 0 ≤ a

def Covers (A : Finset ℤ) (h n : ℕ) :=
  ∀ i : ℕ, i < n → Rep A h i

/-- Padding a sum with zeroes encodes the convention of at most h stamps.
The target range runs from 1 through n. -/
def Basis (pos : Bool) (A : Finset ℤ) (h n : ℕ) :=
  Allowed pos A ∧ Covers (insert 0 A) h (n+1)

def F (pos : Bool) (h n : ℕ) : ℕ := sInf {k | ∃ A, Basis pos A h n ∧ A.card = k}

theorem Rep.mono (hA : A ⊆ B) (ha : Rep A h x) : Rep B h x := by
  obtain ⟨f,hf,he⟩ := ha
  exact ⟨f,fun i => hA (hf i),he⟩

theorem Covers.mono (hs : A ⊆ B) (hc : Covers A h n) (hm : m ≤ n) : Covers B h m :=
  fun i hi => (hc i (lt_of_lt_of_le hi hm)).mono hs

theorem Allowed.union (ha : Allowed pos A) (hb : Allowed pos B) : Allowed pos (A ∪ B) :=
  fun h a hm => (mem_union.mp hm).elim (ha h a) (hb h a)

theorem Allowed.zero (ha : Allowed pos A) : Allowed pos (insert 0 A) := by
  intro h a hm
  rcases mem_insert.mp hm with rfl|h'
  · exact le_rfl
  · exact ha h a h'

theorem F_le (hb : Basis pos A h n) : F pos h n ≤ A.card :=
  Nat.sInf_le (show A.card ∈ {k | ∃ S, Basis pos S h n ∧ S.card = k} from ⟨A,hb,rfl⟩)

theorem full (pos : Bool) (hh : 0 < h) (n : ℕ) :
    Basis pos (Finset.Icc (0:ℤ) n) h n := by
  refine ⟨fun _ _ ha => (mem_Icc.mp ha).1,?_⟩
  intro i hi
  let j : Fin h := ⟨0,hh⟩
  refine ⟨fun k => if k = j then i else 0,?_,by simp⟩
  intro k
  dsimp only
  split
  · exact mem_insert_of_mem (mem_Icc.mpr ⟨by omega,by omega⟩)
  · exact mem_insert_self _ _

theorem attained (pos : Bool) (hh : 0 < h) (n : ℕ) :
    ∃ A, Basis pos A h n ∧ A.card = F pos h n :=
  Nat.sInf_mem (s:={k | ∃ A, Basis pos A h n ∧ A.card = k})
    ⟨_,_,full pos hh n,rfl⟩

theorem monotone (pos : Bool) (hh : 0 < h) : Monotone (F pos h) := by
  intro m n hmn
  obtain ⟨A,ha,he⟩ := attained pos hh n
  exact (F_le (n:=m) (A:=A) ⟨ha.1,ha.2.mono subset_rfl (by omega)⟩).trans_eq he

end
end Postage
end

-- === Conjectures.PostageDigits ===
section
namespace Postage
open Finset
noncomputable section

variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

theorem Rep.cons (hx : x ∈ A) (hy : Rep A h y) : Rep A (h+1) (x+y) := by
  obtain ⟨f,hf,he⟩ := hy
  refine ⟨Fin.cons x f,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hx
    · simpa using hf j
  · rw [Fin.sum_univ_succ]
    simpa using congrArg (x + ·) he

def run (a : ℤ) (b r : ℕ) : Finset ℤ := (range r).image fun i => a + ↑(b*i)

theorem run_card (a : ℤ) (b r : ℕ) : (run a b r).card ≤ r :=
  card_image_le.trans (card_range _).le

theorem run_allowed (pos : Bool) {a : ℤ} (ha : 0 ≤ a) (b r : ℕ) :
    Allowed pos (run a b r) := by
  intro _ i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact add_nonneg ha (Int.natCast_nonneg _)

theorem run_mem {a : ℤ} {i b : ℕ} (hi : i < r) : a + ↑(b*i) ∈ run a b r :=
  mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩

def digits (r h : ℕ) := (range h).biUnion fun i => run 0 (r^i) r

theorem digits_card (r h : ℕ) : (digits r h).card ≤ h*r := by
  calc
    _ ≤ ∑ _ ∈ range h, r := card_biUnion_le.trans (sum_le_sum fun _ _ => run_card _ _ _)
    _ = _ := by simp

theorem digits_allowed (pos : Bool) (r h : ℕ) : Allowed pos (digits r h) := by
  intro hpos i hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  exact run_allowed pos le_rfl _ _ hpos _ hj

theorem high_digit {x : ℤ} {q b t : ℕ} (h₁ : 0 < b) (h₂ : t < b*q)
    (hd : run x b q ⊆ A) (hc : Covers A h b) :
    Rep A (h+1) (x+t) := by
  have ht : t / b < q := (Nat.div_lt_iff_lt_mul h₁).mpr (by rwa [mul_comm])
  have hv := Rep.cons (hd (run_mem ht)) (hc _ (Nat.mod_lt t h₁))
  rw [add_assoc,← Nat.cast_add,add_comm (b*(t/b)),Nat.mod_add_div] at hv
  exact hv

theorem digits_cover (hr : 0 < r) (h : ℕ) : Covers (digits r h) h (r^h) := by
  induction h with
  | zero =>
    intro i hi
    rw [pow_zero] at hi
    exact ⟨Fin.elim0,fun j => Fin.elim0 j,by simp [show i = 0 by omega]⟩
  | succ h ih =>
    intro i hi
    rw [pow_succ] at hi
    have he : digits r (h+1) = run 0 (r^h) r ∪ digits r h := by
      rw [digits,range_add_one,biUnion_insert,digits]
    rw [he,← zero_add (i:ℤ)]
    exact high_digit (pow_pos hr _) hi subset_union_left (ih.mono subset_union_right le_rfl)

end
end Postage
end

-- === Conjectures.PostageBounds ===
section
namespace Postage
open Finset
noncomputable section

variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

theorem card_bound (ha : Covers A h n) : n ≤ A.card ^ h := by
  let f : (Fin h → ↥A) → ℤ := fun a => ∑ i, (a i).val
  let B := univ.image f
  have hu : (range n).image (Nat.cast : ℕ → ℤ) ⊆ B := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨a,hm,he⟩ := ha i (mem_range.mp hi)
    exact mem_image.mpr ⟨fun j => ⟨a j,hm j⟩,mem_univ _,he⟩
  have hl := (card_le_card hu).trans card_image_le
  rw [card_image_of_injective _ Nat.cast_injective,card_range] at hl
  simpa using hl

theorem F_lower (pos : Bool) (hh : 0 < h) (n : ℕ) :
    n+1 ≤ (F pos h n + 1)^h := by
  obtain ⟨A,ha,he⟩ := attained pos hh n
  rw [← he]
  exact (card_bound ha.2).trans (Nat.pow_le_pow_left (card_insert_le _ _) h)

theorem F_upper (pos : Bool) (hr : 0 < r) (hn : n < r^h) : F pos h n ≤ h*r :=
  (F_le (n:=n) (h:=h) (A:=digits r h)
    ⟨digits_allowed pos _ _,(digits_cover hr h).mono (subset_insert _ _) hn⟩).trans
    (digits_card r h)

theorem power_bound (pos : Bool) (hh : 0 < h) (n : ℕ) : (F pos h n)^h ≤ (2*h)^h*n := by
  by_cases hn : n = 0
  · subst n
    have he : Basis pos ∅ h 0 := by
      refine ⟨fun _ _ hx => False.elim (notMem_empty _ hx),?_⟩
      intro i hi
      exact ⟨fun _ => 0,by simp,by simp [show i = 0 by omega]⟩
    have := F_le he
    simp [Nat.eq_zero_of_le_zero this,zero_pow hh.ne']
  have he : ∃ r : ℕ, n < (r+1)^h :=
    ⟨n,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow hh.ne' _)⟩
  let r := Nat.find he
  have hr : r^h ≤ n := by
    cases h' : r with
    | zero => simp [zero_pow hh.ne']
    | succ q =>
      have hu : q < Nat.find he := by change q < r;omega
      exact le_of_not_gt (Nat.find_min he hu)
  have hp : 1 ≤ r := by
    by_contra! hz
    have hs : n < (r+1)^h := Nat.find_spec he
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hz),zero_add,one_pow] at hs
    omega
  calc
    _ ≤ (h*(r+1))^h := Nat.pow_le_pow_left (F_upper pos (Nat.succ_pos _) (Nat.find_spec he)) _
    _ ≤ (2*h*r)^h := Nat.pow_le_pow_left (by nlinarith) _
    _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_left _ hr

end
end Postage
end

-- === Conjectures.PostageRepeated ===
section
namespace Postage
open Finset
noncomputable section

variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {V W : Type} [Fintype V] [Fintype W]

theorem fixed_collision (i j : Fin h) (hne : i ≠ j)
    (U : Finset (Fin h → V)) (hh : ∀ a ∈ U, a i = a j) :
    U.card ≤ Fintype.card V ^ (h-1) := by
  classical
  let T := univ.erase i
  let res : (Fin h → V) → (↥T → V) := fun f t => f t
  have hin : Set.InjOn res U := by
    intro f hf g hg he
    have hz (l : Fin h) (hl : l ≠ i) : f l = g l :=
      congrFun he (⟨l,mem_erase.mpr ⟨hl,mem_univ _⟩⟩ : T)
    funext l
    by_cases hl : l = i
    · rw [hl,hh f hf,hh g hg,hz j hne.symm]
    · exact hz l hl
  have hc := card_le_univ (U.image res)
  rw [card_image_of_injOn hin] at hc
  simpa [T,card_erase_of_mem] using hc

theorem collision_bound (h : ℕ) (V : Type) [Fintype V] [DecidableEq V] :
    (univ.filter (fun a : Fin h → V => ¬Function.Injective a)).card ≤
      h^2 * Fintype.card V ^ (h-1) := by
  let U (p : Fin h × Fin h) := univ.filter fun a : Fin h → V =>
    p.1 ≠ p.2 ∧ a p.1 = a p.2
  have hu (p : Fin h × Fin h) : (U p).card ≤ Fintype.card V ^ (h-1) := by
    by_cases he : p.1 = p.2
    · simp [U,he]
    exact fixed_collision _ _ he _ fun a ha => (mem_filter.mp ha).2.2
  have hs : (univ.filter (fun a : Fin h → V => ¬Function.Injective a)) ⊆ univ.biUnion U := by
    intro a ha
    have hn := (mem_filter.mp ha).2
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,j,he,hne⟩ := hn
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hne,he⟩⟩
  calc
    _ ≤ ∑ _ : Fin h × Fin h, Fintype.card V ^ (h-1) :=
      ((card_le_card hs).trans card_biUnion_le).trans (sum_le_sum fun p _ => hu p)
    _ = _ := by simp [sq]

end
end Postage
end

-- === Conjectures.PostageSeed ===
section
namespace Postage
open Finset
noncomputable section

variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

/-- Choose one representation at each target. Only a controlled number
of targets need a repeated label in the chosen representation. -/
structure Seed (pos : Bool) (h n : ℕ) (A : Finset ℤ) where
  allowed : Allowed pos A
  edge : Fin n → Fin h → ↥A
  target : ∀ i : Fin n, ∑ j, (edge i j).val = (i.val:ℤ)

theorem seed_of_basis (hb : Basis pos A h n) :
    Nonempty (Seed pos h n (insert 0 A)) := by
  have he (i : Fin n) :
      ∃ f : Fin h → ↥(insert 0 A), ∑ j, (f j).val = (i.val:ℤ) := by
    obtain ⟨f,hf,hh⟩ := hb.2 i.val (by omega)
    exact ⟨fun j => ⟨f j,hf j⟩,hh⟩
  choose f hf using he
  exact ⟨⟨hb.1.zero,f,hf⟩⟩

variable (s : Seed pos h n A)

theorem Seed.inj : Function.Injective s.edge := by
  intro i j he
  have hm := s.target i
  rw [he,s.target] at hm
  exact Fin.ext (Int.ofNat_inj.mp hm.symm)

def Seed.bad := univ.filter fun i => ¬ Function.Injective (s.edge i)

theorem Seed.bad_card : s.bad.card ≤ h^2 * A.card ^ (h-1) := by
  have hs : s.bad.image s.edge ⊆
      univ.filter (fun a : Fin h → ↥A => ¬Function.Injective a) := by
    intro f hf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  have he := (card_le_card hs).trans (collision_bound h ↥A)
  rwa [card_image_of_injective _ s.inj,Fintype.card_coe] at he

theorem Seed.distinct {i : Fin n} (hi : i ∉ s.bad) : Function.Injective (s.edge i) :=
  of_not_not (fun hn => hi (mem_filter.mpr ⟨mem_univ _,hn⟩))

end
end Postage
end

-- === Conjectures.PostageCount ===
section
namespace Postage.Place
open Finset
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {p q : I → Prop} {r : J → Prop} {b n m : ℕ}

open scoped Classical

def hits (p : I → Prop) := univ.filter p
def num (p : I → Prop) : ℕ := (hits p).card
def bit (p : Prop) : ℕ := if p then 1 else 0

@[simp] theorem mem_hits {i : I} : i ∈ hits p ↔ p i := by simp [hits]

theorem num_sum (p : I → Prop) : num p = ∑ i, bit (p i) := by
  simp [num,hits,bit]

theorem num_card (p : I → Prop) : num p = Fintype.card {i // p i} := by
  simp [num,hits,Fintype.card_subtype]

theorem num_upper (p : I → Prop) : num p ≤ Fintype.card I := card_le_univ _

theorem num_mono (h : ∀ i, p i → q i) : num p ≤ num q :=
  card_le_card (fun i hi => mem_hits.mpr (h i (mem_hits.mp hi)))

theorem num_congr (h : ∀ i, p i ↔ q i) : num p = num q :=
  congrArg _ (funext fun i => propext (h i))

theorem num_pair (p : I × J → Prop) : num p = ∑ i, num (fun j => p (i,j)) := by
  simp only [num_sum,Fintype.sum_prod_type]

theorem num_comm (p : I → J → Prop) :
    ∑ i, num (p i) = ∑ j, num (fun i => p i j) := by
  simp only [num_sum]
  rw [sum_comm]

theorem num_none (h : ∀ i, ¬p i) : num p = 0 := by simp [num,hits,h]

theorem num_eq (p : I → Prop) : num p + num (fun i => ¬p i) = Fintype.card I := by
  rw [num,num,hits,hits,card_filter_add_card_filter_not,card_univ]

theorem num_or (p q : I → Prop) : num (fun i => p i ∨ q i) ≤ num p + num q := by
  rw [num_sum,num_sum,num_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hp : p i <;> simp [bit,hp]

theorem num_ex (f : I → J → Prop) :
    num (fun i => ∃ j, f i j) ≤ ∑ j, num (fun i => f i j) := by
  rw [← num_comm f,num_sum]
  apply sum_le_sum
  intro i _
  unfold bit
  split
  · rename_i h
    obtain ⟨j,hj⟩ := h
    exact card_pos.mpr ⟨j,mem_hits.mpr hj⟩
  exact Nat.zero_le _

theorem sum_max {f : I → ℕ} (hf : ∀ i, f i ≤ b) : ∑ i, f i ≤ Fintype.card I*b := by
  simpa using sum_le_sum (s:=univ) (fun i _ => hf i)

theorem num_one (hp : ∀ i, p i → ∀ j, p j → i = j) : num p ≤ 1 := by
  apply card_le_one.mpr
  exact fun i hi j hj => hp i (mem_hits.mp hi) j (mem_hits.mp hj)

end
end Postage.Place
end

-- === Conjectures.PostageTally ===
section
namespace Postage.Place
open Finset
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {p q : I → Prop} {r : J → Prop} {b n m : ℕ}

open scoped Classical

theorem num_inj (f : I → J) (hf : ∀ i, p i → r (f i))
    (hi : ∀ i, p i → ∀ j, p j → f i = f j → i = j) : num p ≤ num r := by
  rw [num_card,num_card]
  apply Fintype.card_le_of_injective (fun i : {i // p i} => (⟨f i.val,hf i.val i.property⟩ :
    {j // r j}))
  exact fun i j h => Subtype.ext (hi i.val i.property j.val j.property (congrArg Subtype.val h))

theorem num_inj_card (f : I → J)
    (hi : ∀ i, p i → ∀ j, p j → f i = f j → i = j) : num p ≤ Fintype.card J :=
  (num_inj (r:=fun _ => True) f (fun _ _ => True.intro) hi).trans (num_upper _)

theorem num_fixed (p : I → Prop) (f : I → J) :
    num p = ∑ j, num (fun i => p i ∧ f i = j) := by
  rw [← num_comm (fun i j => p i ∧ f i = j),num_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : p i <;> simp [num_sum,bit,hi]

theorem num_on (f : I → ℕ) (p : I → Prop) (b : ℕ)
    (h₁ : ∀ i, f i ≤ b) (h₂ : ∀ i, ¬p i → f i = 0) :
    ∑ i, f i ≤ num p * b := by
  rw [num_sum,sum_mul]
  apply sum_le_sum
  intro i _
  by_cases hp : p i
  · simpa [bit,hp] using h₁ i
  simp [bit,hp,h₂ i hp]

omit [Fintype J] in
theorem num_union (s : Finset J) (f : I → J → Prop)
    (h : ∀ i, p i → ∃ j ∈ s, f i j) :
    num p ≤ ∑ j ∈ s, num (fun i => f i j) := by
  simp only [num_sum]
  rw [sum_comm (s:=s)]
  apply sum_le_sum
  intro i _
  by_cases hi : p i
  · obtain ⟨j,hj,hf⟩ := h i hi
    have hh := single_le_sum (f:=fun j => bit (f i j)) (fun _ _ => Nat.zero_le _) hj
    simpa only [bit,hi,hf,ite_true] using hh
  simp [bit,hi]

omit [Fintype J] in
theorem union_cost (s : Finset J) (f : I → J → Prop)
    (h : ∀ i, p i → ∃ j ∈ s, f i j)
    (hc : ∀ j ∈ s, n * num (fun i => f i j) ≤ b) : n*num p ≤ s.card*b := by
  refine (Nat.mul_le_mul_left n (num_union s f h)).trans ?_
  rw [mul_sum]
  simpa using sum_le_sum hc

theorem reindex (p : I → Prop) (g : I → J → Prop)
    (f : I × J → I × J) (hf : Function.Bijective f)
    (he : ∀ i j, p (f (i,j)).1 ↔ g i j) :
    num p * Fintype.card J = ∑ i, num (g i) := by
  have hh := Equiv.sum_comp (Equiv.ofBijective f hf) (fun z : I × J => bit (p z.1))
  simp only [Fintype.sum_prod_type,Equiv.ofBijective_apply,he] at hh
  simp only [num_sum]
  rw [hh]
  simp [mul_sum,mul_comm]

end
end Postage.Place
end

-- === Conjectures.PostagePlan ===
section
namespace Postage.Place
open Finset
noncomputable section

variable {h n m k K O d t s Q : ℕ} {pos : Bool} {A : Finset ℤ}
  {S T X Y : Type} [Fintype S] [Fintype T] [Fintype X] [Fintype Y]


def Meet (x y : Fin h → T) : Prop := ∃ i j, x i = y j

/-- The main labels of a team are distinct. A set of labels determines
a team, and the number of teams meeting a fixed team is small. -/
structure Plan (pos : Bool) (h n : ℕ) (S T : Type) [Fintype S] where
  K : ℕ
  O : ℕ
  d : ℕ
  posK : 0 < K
  mark : T → ℤ
  team : S → Fin h ↪ T
  score : S → ℕ
  allowed : pos = true → ∀ a, 0 ≤ mark a
  size : Fintype.card S + d * K = n*K
  scarce : n*O ≤ K
  below : ∀ u, score u < n
  value : ∀ u, (∑ i, mark (team u i)) = (score u:ℤ)
  recover : ∀ u v, (∀ i, ∃ j, team u i = team v j) → u = v
  fiber : ∀ z, num (fun u => score u = z) ≤ K
  nearby : ∀ u, num (fun v => Meet (team u) (team v)) ≤ O

omit [Fintype T] in
theorem same_sum {x y : Fin h → T} (hx : Function.Injective x)
     (hxy : ∀ i, ∃ j, x i = y j) (f : T → ℤ) :
    ∑ i, f (x i) = ∑ i, f (y i) := by
  choose g hg using hxy
  have hi : Function.Injective g := fun i j he =>
    hx (by rw [hg,hg j,he])
  simp_rw [hg]
  exact Equiv.sum_comp (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi)) (f ∘ y)

theorem restrict_num {p : (Fin h → T) → Prop} (i : Fin h)
    (hp : ∀ a, p a → ∀ b, p b → (∀ j, j ≠ i → a j = b j) → a = b) :
    num p ≤ Fintype.card T ^ (h-1) := by
  let U := univ.erase i
  let f : (Fin h → T) → (↥U → T) := fun a j => a j
  have hu := num_inj_card (p:=p) f fun a ha b hb he => hp a ha b hb fun j hj =>
    congrFun he (⟨j, mem_erase.mpr ⟨hj,mem_univ _⟩⟩ : U)
  simpa [U,card_erase_of_mem] using hu

theorem fixed_num (i : Fin h) (a : T) :
    num (fun x : Fin h → T => x i = a) ≤ Fintype.card T ^ (h-1) := by
  refine restrict_num i ?_
  intro x hx y hy he
  funext j
  exact if hj : j = i then by rw [hj,hx,hy] else he j hj

end
end Postage.Place
end

-- === Conjectures.PostageScale ===
section
namespace Postage
open Finset
noncomputable section

open Filter
open scoped Topology
variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {D d Q u v : ℕ} {C L : ℝ}

def ratio (pos : Bool) (h n : ℕ) : ℝ := (F pos h n : ℝ)^h/n

theorem ratio_nonneg (pos : Bool) (h n : ℕ) : 0 ≤ ratio pos h n := by
  unfold ratio
  positivity

theorem ratio_le (pos : Bool) (hh : 0 < h) (n : ℕ) : ratio pos h n ≤ (2*(h:ℝ))^h := by
  by_cases hn : n = 0
  · rw [hn,ratio,Nat.cast_zero,div_zero]
    positivity
  rw [ratio,div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
  exact_mod_cast power_bound pos hh n

def scale (D d u : ℕ) := D * u^d

theorem scale_pos (hD : 0 < D) (hu : 0 < u) (d : ℕ) : 0 < scale D d u :=
  mul_pos hD (pow_pos hu _)

theorem scale_mono (D d : ℕ) : Monotone (scale D d) := by
  intro i j h
  exact Nat.mul_le_mul_left D (Nat.pow_le_pow_left h _)

theorem next_point (hD : 0 < D) (hd : 0 < d) (hn : 0 < n) (hh : 0 < h)
    (hu : n*(scale D d u)^h ≤ m) :
    ∃ v, u ≤ v ∧ n*(scale D d v)^h ≤ m ∧ m < n*(scale D d (v+1))^h := by
  let f := fun v => n*(scale D d v)^h
  have unb : ∃ v, m < f v := by
    refine ⟨m+1,(Nat.lt_succ_self m).trans_le ?_⟩
    exact (Nat.le_self_pow hd.ne' _).trans ((Nat.le_mul_of_pos_left _ hD).trans
      ((Nat.le_self_pow hh.ne' (scale D d (m+1))).trans (Nat.le_mul_of_pos_left _ hn)))
  have hmin := Nat.find_spec unb
  have hv : u < Nat.find unb := by
    by_contra! h'
    exact hmin.not_ge (le_trans
      (Nat.mul_le_mul_left n (Nat.pow_le_pow_left (scale_mono D d h') h)) hu)
  refine ⟨Nat.find unb - 1,by omega,le_of_not_gt (Nat.find_min unb (by omega)),?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ Nat.find unb by omega)]
  exact hmin

theorem small (C : ℝ) :
    Tendsto (fun u : ℕ => 1+C/u) atTop (𝓝 1) := by
  simpa only [add_zero] using (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=C)).div_atTop tendsto_natCast_atTop_atTop)

theorem scale_ratio (hD : 0 < D) (d h : ℕ) :
    Tendsto (fun u : ℕ => ((scale D d (u+1):ℝ) / scale D d u)^h) atTop (𝓝 1) := by
  have hh := ((small 1).pow d).pow h
  rw [one_pow,one_pow] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with u hu
  have hD' : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hu' : (u:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  simp [scale,div_eq_mul_inv]
  field_simp
  rw [div_pow]

end
end Postage
end

-- === Conjectures.RohrbachCore ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def total (n : ℕ) (w : ℕ → ℝ) : ℝ := ∑ i ∈ range n, w i

def square (w : ℕ → ℝ) (s : ℕ) : ℝ := ∑ i ∈ range (s+1), w i * w (s-i)

structure Weights (n : ℕ) (w : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  rich : ∀ s < n, 2 ≤ square w s

abbrev Labels (n : ℕ) (a : ℕ → ℕ) := Σ i : Fin n, Fin (a i.val)

variable {α : Type} [Fintype α] {f : α → ℕ}

def ascending (p : α × α) : Prop := Fintype.equivFin α p.1 < Fintype.equivFin α p.2

def edge (f : α → ℕ) (z : ℕ) (p : α × α) :=
  f p.1 + f p.2 = z ∧ ascending p

def pairs (f : α → ℕ) (z : ℕ) (p : α × α) :=
  f p.1 + f p.2 = z ∧ p.1 ≠ p.2

theorem edge_ne {p : α × α} (h : edge f z p) : p.1 ≠ p.2 :=
  fun he => h.2.ne (congrArg _ he)

theorem ordered_bound (f : α → ℕ) (z : ℕ) :
    num (pairs f z) ≤ 2 * num (edge f z) := by
  have h : ∀ p, pairs f z p → edge f z p ∨ edge f z p.swap := by
    intro p hp
    have hn := (Fintype.equivFin α).injective.ne hp.2
    rcases lt_or_gt_of_ne hn with hl|hl
    · exact .inl ⟨hp.1,hl⟩
    exact .inr ⟨by rw [Prod.fst_swap,Prod.snd_swap,add_comm];exact hp.1,hl⟩
  have hi : num (fun p : α × α => edge f z p.swap) ≤ num (edge f z) :=
    num_inj Prod.swap (fun _ hp => hp) (fun _ _ _ _ he => Prod.swap_injective he)
  exact (num_mono h).trans ((num_or _ _).trans (by omega))

end
end Rohrbach
end

-- === Conjectures.RohrbachCounts ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


variable {α : Type} [Fintype α]

def amount (f : α → ℕ) (i : ℕ) := num (fun x => f x = i)

theorem fee (f : α → ℕ) (x : α) (hz : f x ≤ z) :
    amount f (z-f x) - 1 ≤ num (fun y => pairs f z (x,y)) := by
  have h : ∀ y, f y = z - f x → pairs f z (x,y) ∨ x = y := by
    intro y hy
    by_cases he : x = y
    · exact .inr he
    exact .inl ⟨show f x + f y = z by omega,he⟩
  have hl := (num_mono h).trans (num_or _ _)
  have hm : num (fun y => x = y) ≤ 1 := num_one (fun _ hy _ hy' => hy.symm.trans hy')
  exact Nat.sub_le_iff_le_add.mpr (hl.trans (Nat.add_le_add le_rfl hm))

theorem lower_count (f : α → ℕ) (z : ℕ) :
    ∑ i ∈ range (z+1), amount f i * (amount f (z-i)-1) ≤ num (pairs f z) := by
  rw [num_pair (pairs f z)]
  conv_lhs =>
    enter [2,i,1]
    rw [amount,num_sum]
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases hz : f x ≤ z
  · have hl : f x < z+1 := by omega
    simpa [Postage.Place.bit,ite_mul,hl] using fee f x hz
  have hl : ¬ f x < z+1 := by omega
  simp [Postage.Place.bit,ite_mul,hl]

/-- One spare copy per mark pays for excluding repeated labels. -/
theorem Weights.enough (p : Weights n w) (f : α → ℕ)
    (hc : ∀ i < n, (t:ℝ)*w i + 1 ≤ amount f i) (hz : z < n) :
    t^2 ≤ num (edge f z) := by
  have hl := (lower_count f z).trans (ordered_bound f z)
  have hm : 2*(t:ℝ)^2 ≤ ↑(2*num (edge f z)) := by
    calc
      _ ≤ square w z * (t:ℝ)^2 := mul_le_mul_of_nonneg_right (p.rich _ hz) (sq_nonneg _)
      _ ≤ ↑(∑ i ∈ range (z+1), amount f i * (amount f (z-i)-1)) := by
        rw [square,sum_mul,Nat.cast_sum]
        apply sum_le_sum
        intro i hi
        have hi' := mem_range.mp hi
        have h₁ := hc i (by omega)
        have h₂ := hc (z-i) (by omega)
        have h₃ : 0 ≤ (t:ℝ)*w (z-i) := mul_nonneg (Nat.cast_nonneg _) (p.pos _)
        have h₄ : 1 ≤ amount f (z-i) := by
          exact_mod_cast (by linarith : (1:ℝ) ≤ amount f (z-i))
        rw [Nat.cast_mul,Nat.cast_sub h₄,Nat.cast_one]
        calc
          _ = ((t:ℝ)*w i) * (t*w (z-i)) := by ring
          _ ≤ _ := mul_le_mul (by linarith) (by linarith) h₃ (Nat.cast_nonneg _)
      _ ≤ _ := Nat.cast_le.mpr hl
  have ht : 2*t^2 ≤ 2*num (edge f z) := by exact_mod_cast hm
  omega

end
end Rohrbach
end

-- === Conjectures.RohrbachRound ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def copies (w : ℕ → ℝ) (t i : ℕ) := ⌈(t:ℝ) * w i⌉₊ + 1

def mark (w : ℕ → ℝ) (t : ℕ) (x : Labels n (copies w t)) : ℕ := x.1.val

theorem abundant (w : ℕ → ℝ) (hi : i < n) :
    (t:ℝ) * w i + 1 ≤ amount (mark (n:=n) w t) i := by
  let f := mark (n:=n) w t
  have hm : copies w t i ≤ amount f i := by
    rw [amount,num_card]
    let g : Fin (copies w t i) → {x // f x = i} :=
      fun j => ⟨⟨⟨i,hi⟩,j⟩,rfl⟩
    have hg : Function.Injective g := by
      intro a b he
      have ht := congrArg (fun x : {x // f x = i} => x.val.2.val) he
      exact Fin.ext ht
    let _ : DecidablePred (fun x => f x = i) := fun _ => Classical.propDecidable _
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g hg
  apply le_trans _ (Nat.cast_le.mpr hm)
  rw [copies,Nat.cast_add,Nat.cast_one]
  exact add_le_add_left (Nat.le_ceil _) _

theorem Weights.budget (p : Weights n w) (h : (2:ℝ)*n ≤ t*((k:ℝ) - total n w)) :
    Fintype.card (Labels n (copies w t)) ≤ k*t := by
  unfold Labels
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_eq_sum_range]
  have hl : (↑(∑ i ∈ range n, copies w t i) : ℝ) ≤ ∑ i ∈ range n, ((t:ℝ)*w i + 2) := by
    rw [Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    have hm := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg t) (p.pos i))
    rw [copies,Nat.cast_add,Nat.cast_one]
    linarith
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at hl
  unfold total at h
  have hp : (↑(∑ i ∈ range n, copies w t i) : ℝ) ≤ (k:ℝ)*t := by linarith
  exact_mod_cast hp

theorem room (hw : total n w < k) (Q : ℕ) :
    ∃ x : ℕ, 0 < x ∧ n*(4*k) ≤ (Q+1)*x ∧
      (2:ℝ)*n ≤ (↑((Q+1)*x:ℕ):ℝ)*((k:ℝ) - total n w) := by
  have hd : 0 < (k:ℝ) - total n w := sub_pos.mpr hw
  obtain ⟨m,hm⟩ := exists_nat_gt (2*n / ((k:ℝ)-total n w))
  let x := m+n*(4*k)+1
  have hx : 0 < x := by unfold x;omega
  have hu : x ≤ (Q+1)*x := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have ht : m ≤ (Q+1)*x := (show m ≤ x by unfold x;omega).trans hu
  exact ⟨x,hx,(show n*(4*k) ≤ x by unfold x;omega).trans hu,
    (div_le_iff₀ hd).mp (hm.le.trans (Nat.cast_le.mpr ht))⟩

end
end Rohrbach
end

-- === Conjectures.RohrbachTeams ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


variable {α : Type} [Fintype α] {f : α → ℕ}

abbrev Rows (n K : ℕ) := Fin n × Fin K

structure Teams (n K : ℕ) (f : α → ℕ) where
  pair : Rows n K → α × α
  ok : ∀ u, edge f u.1.val (pair u)
  unique : Function.Injective pair

theorem select_pairs (h : ∀ z < n, K ≤ num (edge f z)) :
    Nonempty (Teams n K f) := by
  have hm : ∀ z : Fin n, Nonempty (Fin K ↪ {p // edge f z.val p}) := by
    intro z
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← num_card]
    exact h _ z.isLt
  let a := fun z => Classical.choice (hm z)
  refine ⟨⟨fun u => (a u.1 u.2).val,fun u => (a u.1 u.2).property,?_⟩⟩
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  change (a i u).val = (a j v).val at he
  have hi := (a i u).property.1
  rw [he] at hi
  have h' := (a j v).property.1
  have hij : i = j := Fin.ext (hi.symm.trans h')
  subst j
  exact Prod.ext rfl ((a i).injective (Subtype.ext he))

namespace Teams
variable (p : Teams n K f)

def team (u : Rows n K) : Fin 2 ↪ α where
  toFun i := if i = 0 then (p.pair u).1 else (p.pair u).2
  inj' := by
    intro i j he
    have hn := edge_ne (p.ok u)
    fin_cases i <;> fin_cases j <;> simp_all

theorem value (u : Rows n K) :
    (∑ i, (f (p.team u i) : ℤ)) = (u.1.val : ℤ) := by
  rw [Fin.sum_univ_two]
  exact_mod_cast (show f (p.team u 0) + f (p.team u 1) = u.1.val from (p.ok u).1)

theorem before (u : Rows n K) :
    Fintype.equivFin α (p.team u 0) < Fintype.equivFin α (p.team u 1) := (p.ok u).2

theorem inj (u v : Rows n K) (h₀ : p.team u 0 = p.team v 0)
    (h₁ : p.team u 1 = p.team v 1) : u = v := p.unique (Prod.ext h₀ h₁)

theorem recover (u v : Rows n K)
    (h : ∀ i, ∃ j, p.team u i = p.team v j) : u = v := by
  obtain ⟨i,hi⟩ := h 0
  obtain ⟨j,hj⟩ := h 1
  have hn : i ≠ j := by
    intro he
    subst j
    exact (by decide : (0 : Fin 2) ≠ 1) ((p.team u).injective (hi.trans hj.symm))
  fin_cases i <;> fin_cases j
  · exact (hn rfl).elim
  · exact p.inj u v hi hj
  · have ht := p.before u
    rw [hi,hj] at ht
    exact (p.before v).not_ge ht.le |>.elim
  exact (hn rfl).elim

end Teams

end
end Rohrbach
end

-- === Conjectures.RohrbachSparse ===
section
namespace Rohrbach.Teams
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


variable {α : Type} [Fintype α] {f : α → ℕ} (p : Teams n K f)

theorem one_coordinate (x : α) (j : Fin 2) :
    num (fun v => x = p.team v j) ≤ Fintype.card α := by
  fin_cases j
  · exact num_inj_card (fun v => p.team v 1) (fun u hu v hv => p.inj u v (hu.symm.trans hv))
  exact num_inj_card (fun v => p.team v 0)
    (fun u hu v hv h => p.inj u v h (hu.symm.trans hv))

theorem close (u : Rows n K) :
    num (fun v => Meet (p.team u) (p.team v)) ≤ 4 * Fintype.card α := by
  let g := fun (v : Rows n K) (i : Fin 2 × Fin 2) => p.team u i.1 = p.team v i.2
  have h : ∀ v, Meet (p.team u) (p.team v) → ∃ i ∈ univ, g v i := by
    rintro v ⟨i,j,hij⟩
    exact ⟨(i,j),mem_univ _,hij⟩
  apply (num_union univ g h).trans
  have h' : ∀ i, num (fun v => g v i) ≤ Fintype.card α := fun i => p.one_coordinate _ _
  simpa using sum_max h'

theorem fixed_score (n K z : ℕ) : num (fun u : Rows n K => u.1.val = z) ≤ K := by
  have h := num_inj_card (p:=fun u : Rows n K => u.1.val = z)
    (fun u => u.2) (fun _ hu _ hv he => Prod.ext (Fin.ext (hu.trans hv.symm)) he)
  simpa using h

def plan (hK : 0 < K) (hc : n * (4*Fintype.card α) ≤ K) :
    Plan true 2 n (Rows n K) α where
  K := K
  O := 4*Fintype.card α
  d := 0
  posK := hK
  mark x := (f x:ℤ)
  team := p.team
  score u := u.1.val
  allowed _ _ := Int.natCast_nonneg _
  size := by simp [Rows]
  scarce := hc
  below u := u.1.isLt
  value := p.value
  recover := p.recover
  fiber := fixed_score n K
  nearby := p.close

end
end Rohrbach.Teams
end

-- === Conjectures.PostageCopies ===
section
namespace Postage.Place
open Finset
noncomputable section

variable {h n m k K O d t s Q : ℕ} {pos : Bool} {A : Finset ℤ}
  {S T X Y : Type} [Fintype S] [Fintype T] [Fintype X] [Fintype Y]

variable (C : Seed pos h n A)
abbrev Index := {i : Fin n // i ∉ C.bad}
abbrev Copies (t : ℕ) := Index C × (Fin h → Fin t)
abbrev Labels (A : Finset ℤ) (t : ℕ) := ↥A × Fin t

def join (u : Copies C t) : Fin h ↪ Labels A t where
  toFun i := (C.edge u.1.val i,u.2 i)
  inj' _ _ he := C.distinct u.1.property (congrArg Prod.fst he)

def initial (a : Labels A t) := a.1.val

theorem join_sum (u : Copies C t) : (∑ i, initial (join C u i)) = (u.1.val.val:ℤ) :=
  C.target u.1.val

theorem join_unique (u v : Copies C t) (he : ∀ i, ∃ j, join C u i = join C v j) :
    u = v := by
  have hu := same_sum (join C u).injective he initial
  rw [join_sum,join_sum] at hu
  have hm : u.1 = v.1 := Subtype.ext (Fin.ext (Int.ofNat_inj.mp hu))
  refine Prod.ext hm ?_
  funext i
  obtain ⟨j,hj⟩ := he i
  have hc : C.edge u.1.val i = C.edge v.1.val j := congrArg Prod.fst hj
  rw [hm] at hc
  have hij := C.distinct v.1.property hc
  subst j
  exact congrArg Prod.snd hj

theorem index_size : Fintype.card (Index C) + C.bad.card = n := by
  simpa [Index,Fintype.card_subtype,sdiff_eq_filter] using
    card_sdiff_add_card_eq_card (s:=C.bad) (subset_univ C.bad)

theorem copies_size (t : ℕ) :
    Fintype.card (Copies C t) + C.bad.card * t^h = n * t^h := by
  simpa [Copies,add_mul] using congrArg (· * t^h) (index_size C)

theorem copies_bound (z : ℕ) :
    num (fun u : Copies C t => u.1.val.val = z) ≤ t^h := by
  have hm := num_inj_card (p:=fun u : Copies C t => u.1.val.val = z)
    Prod.snd fun u hu v hv he => Prod.ext (Subtype.ext (Fin.ext (hu.trans hv.symm))) he
  simpa using hm

end
end Postage.Place
end

-- === Conjectures.PostageOverlap ===
section
namespace Postage.Place
open Finset
noncomputable section

variable {h n m k K O d t s Q : ℕ} {pos : Bool} {A : Finset ℤ}
  {S T X Y : Type} [Fintype S] [Fintype T] [Fintype X] [Fintype Y]


theorem meets_bound (x : Fin h → Fin t) :
    num (fun y : Fin h → Fin t => Meet x y) ≤ h^2 * t^(h-1) := by
  let g (y : Fin h → Fin t) (p : Fin h × Fin h) := y p.2 = x p.1
  have hh (p : Fin h × Fin h) : num (fun y => g y p) ≤ t^(h-1) := by
    simpa [g] using fixed_num p.2 (x p.1)
  refine (num_mono (q:=fun y => ∃ p, g y p) ?_).trans ((num_ex g).trans ?_)
  · rintro y ⟨i,j,he⟩
    exact ⟨(i,j),he.symm⟩
  simpa [sq] using sum_max hh

theorem join_overlap (C : Seed pos h n A) (u : Copies C t) :
    num (fun v => Meet (join C u) (join C v)) ≤ n * (h^2 * t^(h-1)) := by
  have hn : Fintype.card (Index C) ≤ n := Nat.le.intro (index_size C)
  rw [num_pair]
  refine le_trans (sum_max (b:=h^2*t^(h-1)) ?_) (Nat.mul_le_mul_right _ hn)
  intro w
  refine (num_mono ?_).trans (meets_bound u.2)
  rintro y ⟨i,j,he⟩
  exact ⟨i,j,congrArg Prod.snd he⟩

theorem scarce (hh : 0 < h) (ht : n*(n*h^2) ≤ t) :
    n*(n*(h^2*t^(h-1))) ≤ t^h := by
  rw [← mul_assoc n (h^2),← mul_assoc]
  exact (Nat.mul_le_mul_right _ ht).trans_eq
    (by rw [← pow_succ',Nat.sub_add_cancel hh])

def plan (C : Seed pos h n A) (hh : 0 < h) (ht : n*(n*h^2) ≤ t) (ht' : 0 < t) :
    Plan pos h n (Copies C t) (Labels A t) where
  K := t^h
  O := n*(h^2*t^(h-1))
  d := C.bad.card
  posK := pow_pos ht' _
  mark := initial
  team := join C
  score u := u.1.val.val
  allowed hp a := C.allowed hp _ a.1.property
  size := copies_size C t
  scarce := scarce hh ht
  below u := u.1.val.isLt
  value := join_sum C
  recover := join_unique C
  fiber := copies_bound C
  nearby := join_overlap C

end
end Postage.Place
end

-- === Conjectures.PostageModuli ===
section
namespace Postage
open Finset
noncomputable section

/-- Pairwise coprime coordinate moduli. -/
structure Moduli (I : Type) where
  m : I → ℕ
  pos : ∀ i, 0 < m i
  cop : ∀ {i j}, i ≠ j → Nat.Coprime (m i) (m j)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {i j : I} {x y : ℤ} {u v p k D : ℕ}

namespace Moduli

variable (M : Moduli I)

def volume := ∏ i, M.m i

def co (i : I) := ∏ j ∈ univ.erase i, M.m j

omit [DecidableEq I] in
theorem vol_pos : 0 < M.volume := prod_pos fun i _ => M.pos i

theorem join (i : I) : M.m i * M.co i = M.volume :=
  mul_prod_erase _ _ (mem_univ i)

theorem sub (i : I) : M.m i ∣ M.volume := ⟨_,(M.join i).symm⟩

theorem other (h : i ≠ j) : M.m i ∣ M.co j :=
  dvd_prod_of_mem _ (mem_erase.mpr ⟨h,mem_univ _⟩)

theorem unit (i : I) : IsCoprime (M.m i:ℤ) (M.co i:ℤ) :=
  Nat.isCoprime_iff_coprime.mpr (Nat.coprime_prod_right_iff.mpr
    fun _ hj => M.cop (mem_erase.mp hj).1.symm)

omit [DecidableEq I] in
theorem all_dvd {x : ℤ} (h : ∀ i, (M.m i:ℤ) ∣ x) : (M.volume:ℤ) ∣ x := by
  rw [volume,Nat.cast_prod]
  exact Fintype.prod_dvd_of_coprime (fun _ _ hij =>
    Nat.isCoprime_iff_coprime.mpr (M.cop hij)) h

def pack (z : I → ℤ) : ℤ := ∑ i, (M.co i:ℤ)*z i

theorem isolate (i : I) (z : I → ℤ) : (M.m i:ℤ) ∣ M.pack z - (M.co i:ℤ)*z i := by
  rw [pack,← add_sum_erase _ _ (mem_univ i),add_sub_cancel_left]
  exact Finset.dvd_sum fun j hj =>
    dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (M.other (mem_erase.mp hj).1.symm)) _

theorem unpack (z : I → ℤ) (h : (M.volume:ℤ) ∣ M.pack z) (i : I) :
    (M.m i:ℤ) ∣ z i := by
  have h₁ := (Int.natCast_dvd_natCast.mpr (M.sub i)).trans h
  have h₂ := M.isolate i z
  exact (M.unit i).dvd_of_dvd_mul_left (by simpa using dvd_sub h₁ h₂)

theorem represent (x : ℤ) :
    ∃ z : I → ℤ, (∀ i, 0 ≤ z i ∧ z i < M.m i) ∧ (M.volume:ℤ) ∣ x - M.pack z := by
  have one (i : I) : ∃ z : ℤ, (0 ≤ z ∧ z < M.m i) ∧ (M.m i:ℤ) ∣ x - M.co i*z := by
    obtain ⟨a,b,he⟩ := M.unit i
    have hp : 0 < (M.m i:ℤ) := Nat.cast_pos.mpr (M.pos i)
    refine ⟨b*x%M.m i,⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩,?_⟩
    refine ⟨a*x+M.co i*(b*x/M.m i),?_⟩
    rw [Int.emod_def]
    linear_combination -x * he
  choose z hz hd using one
  refine ⟨z,hz,M.all_dvd fun i => ?_⟩
  have hs := dvd_sub (hd i) (M.isolate i z)
  rwa [sub_sub_sub_cancel_right] at hs

end Moduli

end
end Postage
end

-- === Conjectures.PostageLinear ===
section
namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

def act (W : I → J → ℤ) (x : J → ℤ) (i : I) : ℤ := ∑ j, W i j*x j

def ran (W : I → J → ℤ) (x : J → ℝ) (i : I) : ℝ := ∑ j, (W i j:ℝ)*x j

def re (x : J → ℤ) := fun j => (x j:ℝ)

omit [Fintype I] in
theorem ran_int (W : I → J → ℤ) (x : J → ℤ) :
    ran W (re x) = re (act W x) := by
  ext i
  simp [ran,act,re]

omit [Fintype I] in
theorem act_sub (W : I → J → ℤ) (x y : J → ℤ) :
    act W (x-y) = act W x - act W y := by
  ext i
  simp [act,mul_sub,sum_sub_distrib]

omit [Fintype I] in
theorem ran_add (W : I → J → ℤ) (x y : J → ℝ) :
    ran W (x+y) = ran W x + ran W y := by
  ext i
  simp [ran,mul_add,sum_add_distrib]

omit [Fintype I] in
theorem ran_sub (W : I → J → ℤ) (x y : J → ℝ) :
    ran W (x-y) = ran W x - ran W y := by
  ext i
  simp [ran,mul_sub,sum_sub_distrib]

omit [Fintype I] in
theorem ran_smul (W : I → J → ℤ) (c : ℝ) (x : J → ℝ) :
    ran W (c • x) = c • ran W x := by
  ext i
  simp only [ran,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- An integer numerator for a two-sided inverse. -/
structure Inverts (W : I → J → ℤ) (U : J → I → ℤ) (d : ℕ) : Prop where
  pos : 0 < d
  left : ∀ x : J → ℝ, ran U (ran W x) = (d:ℝ) • x
  right : ∀ y : I → ℝ, ran W (ran U y) = (d:ℝ) • y

def Regular (W : I → J → ℤ) := ∃ U d, Inverts W U d

def norm (W : I → J → ℤ) := ∑ i, ∑ j, (W i j).natAbs

theorem ran_bound (W : I → J → ℤ) {x : J → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ j, |x j| ≤ c) (i : I) :
    |ran W x i| ≤ norm W * c := by
  calc
    _ ≤ ∑ j, |(W i j:ℝ)*x j| := abs_sum_le_sum_abs _ _
    _ ≤ (∑ j, |(W i j:ℝ)|)*c := by
      rw [sum_mul]
      exact sum_le_sum fun j _ => by rw [abs_mul];exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hc
      have ht := single_le_sum (s:=univ) (f:=fun i => ∑ j, (W i j).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ i)
      simpa [norm] using (Nat.cast_le (α:=ℝ)).mpr ht

end
end Postage
end

-- === Conjectures.PostageDecode ===
section
namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

def decode (U : J → I → ℤ) (d : ℕ) (x : I → ℝ) :=
  (d:ℝ)⁻¹ • ran U x

theorem Inverts.den (h : Inverts W U d) : (1:ℝ) ≤ d := by exact_mod_cast h.pos

theorem Inverts.nz (h : Inverts W U d) : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'

theorem Inverts.solve (h : Inverts W U d) (x : I → ℝ) :
    ran W (decode U d x) = x := by
  rw [decode,ran_smul,h.right]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ h.nz]

theorem Inverts.unique (h : Inverts W U d) (y : J → ℝ) :
    decode U d (ran W y) = y := by
  rw [decode,h.left]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ h.nz]

theorem Inverts.injective (h : Inverts W U d) : Function.Injective (ran W) :=
  Function.LeftInverse.injective h.unique

theorem Inverts.bound (h : Inverts W U d) {x : I → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hx : ∀ i, |x i| ≤ c) (j : J) :
    |decode U d x j| ≤ norm U * c := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr h.pos
  rw [decode,Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (ran_bound U hc hx j).trans
    (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hc) h.den)

theorem Inverts.integral (h : Inverts W U d) (v : I → ℤ)
    (hv : ∀ i, (d:ℤ) ∣ v i) :
    ∃ x : J → ℤ, ran W (re x) = re v := by
  choose a ha using hv
  refine ⟨act U a,?_⟩
  rw [← ran_int,h.right]
  funext i
  simp [re,ha]

theorem Inverts.stability (h : Inverts W U d)
    {x y : J → ℝ} {c p : ℝ} {r : I → ℝ}
    (he : ∀ i, ran W x i = r i * ran W y i) (hc : 0 ≤ c) (hr : ∀ i, |r i-p| ≤ c)
    {b : ℝ} (hb : 0 ≤ b) (hy : ∀ j, |y j| ≤ b) (j : J) :
    |x j - p*y j| ≤ norm U * (c * (norm W * b)) := by
  have hn : 0 ≤ (norm W : ℝ)*b := mul_nonneg (Nat.cast_nonneg _) hb
  change |(x - p • y) j| ≤ _
  rw [← h.unique (x - p • y)]
  apply h.bound (mul_nonneg hc hn)
  intro i
  rw [ran_sub,ran_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he,← sub_mul,abs_mul]
  exact mul_le_mul (hr i) (ran_bound W hb hy i) (abs_nonneg _) hc

end
end Postage
end

-- === Conjectures.PostageFraction ===
section
namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

namespace Moduli
variable (M)

def frac (z : I → ℤ) (i : I) := (z i:ℝ) / (M.m i:ℝ)

omit [Fintype I] in
theorem real_pos (i : I) : 0 < (M.m i:ℝ) := Nat.cast_pos.mpr (M.pos _)

theorem real_vol : 0 < (M.volume:ℝ) := Nat.cast_pos.mpr M.vol_pos

omit [Fintype I] in
theorem cancel (z : I → ℤ) (i : I) :
    (M.m i:ℝ)*M.frac z i = re z i := mul_div_cancel₀ _ (M.real_pos i).ne'

omit [Fintype I] in
theorem frac_add (x y : I → ℤ) : M.frac (x+y) = M.frac x + M.frac y := by
  ext i
  simp [frac,add_div]

omit [Fintype I] in
theorem frac_sub (x y : I → ℤ) : M.frac (x-y) = M.frac x - M.frac y := by
  ext i
  simp [frac,sub_div]

theorem packed [DecidableEq I] (x : I → ℤ) :
    (M.pack x:ℝ) / M.volume = ∑ i, M.frac x i := by
  simp only [pack,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  rw [div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← div_eq_mul_inv,frac,div_eq_div_iff M.real_vol.ne' (M.real_pos i).ne',← M.join i,Nat.cast_mul]
  ring

theorem approx {z : I → ℤ}
    (hm : ∀ i, p ≤ M.m i ∧ M.m i ≤ p+D) (hb : ∀ i, |re z i| ≤ (c:ℝ)*p) :
    |(p:ℝ)*(∑ i, M.frac z i) - ∑ i, re z i| ≤ (Fintype.card I:ℝ) * (D * (c:ℝ)) := by
  rw [mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i _
  obtain ⟨hl,hu⟩ := hm i
  have hl' : (p:ℝ) ≤ M.m i := by exact_mod_cast hl
  have hu' : (M.m i:ℝ) ≤ p+(D:ℝ) := by exact_mod_cast hu
  have hx : |M.frac z i| ≤ (c:ℝ) := by
    rw [frac,abs_div,abs_of_pos (M.real_pos i),div_le_iff₀ (M.real_pos i)]
    exact (hb i).trans (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg c))
  rw [← M.cancel z i,← sub_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr hl')]
  exact mul_le_mul (by linarith) hx (abs_nonneg _) (Nat.cast_nonneg _)
end Moduli

end
end Postage
end

-- === Conjectures.PostageAlign ===
section
namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

def start (M : Moduli I) (U : J → I → ℤ) (d : ℕ) (z : I → ℤ) :=
  decode U d (M.frac z - re z)

theorem Inverts.lift (hi : Inverts W U d)
    (hd : ∀ i, (d:ℤ) ∣ (M.m i:ℤ)-1) (z : I → ℤ) (t : J → ℤ) :
    ∃ x : J → ℤ, M.frac (act W x) = ran W (start M U d z + re t) := by
  let v := fun i => ((M.m i:ℤ)-1) * (act W t i - z i)
  obtain ⟨a,ha⟩ := hi.integral v (fun i => dvd_mul_of_dvd_left (hd i) _)
  refine ⟨a+t,?_⟩
  rw [ran_add,start,hi.solve]
  have hr : re (a+t) = re a + re t := by ext i; simp [re]
  ext i
  apply mul_left_cancel₀ (M.real_pos i).ne'
  rw [M.cancel,← ran_int,hr,ran_add,ha,ran_int]
  simp only [Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,M.cancel]
  simp only [re,v,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_one]
  ring

def drift (U : J → I → ℤ) (W : I → J → ℤ) (D : ℕ) :=
  norm U * (D * (norm W * 2))

theorem Inverts.close (hi : Inverts W U d) (hm : ∀ i, p ≤ M.m i ∧ M.m i ≤ p+D)
    {x : J → ℤ} {y : J → ℝ} (he : M.frac (act W x) = ran W y)
    (hy : ∀ j, |y j| ≤ 2) (j : J) :
    |re x j - (p:ℝ)*y j| ≤ (drift U W D:ℝ) := by
  have h (i : I) : ran W (re x) i = (M.m i:ℝ)*ran W y i := by
    rw [ran_int,← he,M.cancel]
  simp only [drift,Nat.cast_mul,Nat.cast_ofNat]
  refine hi.stability h (Nat.cast_nonneg D) (fun i => ?_) (by norm_num) hy j
  have hl : (p:ℝ) ≤ M.m i := by exact_mod_cast (hm i).1
  rw [abs_of_nonneg (sub_nonneg.mpr hl),sub_le_iff_le_add']
  exact_mod_cast (hm i).2

end
end Postage
end

-- === Conjectures.PostageKernel ===
section
namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

def loss (W : I → J → ℤ) (U : J → I → ℤ) (D : ℕ) :=
  norm U * (D * (norm W * (norm U * norm W)))

theorem Inverts.quot (hi : Inverts W U d)
    (hd : ∀ i, (d:ℤ) ∣ (M.m i:ℤ)-1) (x : J → ℤ)
    (hx : ∀ i, (M.m i:ℤ) ∣ act W x i) :
    ∃ t : J → ℤ, ∀ i, ran W (re x) i = (M.m i:ℝ)*ran W (re t) i := by
  choose a ha using hx
  let v := fun i => ((M.m i:ℤ)-1) * a i
  obtain ⟨b,hb⟩ := hi.integral v (fun i => dvd_mul_of_dvd_left (hd i) _)
  refine ⟨x-b,fun i => ?_⟩
  have ht : re (x-b) = re x - re b := by ext j; simp [re]
  rw [ht,ran_sub,hb,ran_int]
  simp only [re,Pi.sub_apply,ha,v,Int.cast_mul,Int.cast_natCast,Int.cast_sub,Int.cast_one]
  ring

theorem Inverts.kernel_bound (hi : Inverts W U d)
    (hm : ∀ i, p ≤ M.m i ∧ M.m i ≤ p+D)
    {x t : J → ℤ} (he : ∀ i, ran W (re x) i = (M.m i:ℝ)*ran W (re t) i)
    (hx : ∀ j, |re x j| ≤ (p:ℝ)) (j : J) :
    |re x j - (p:ℝ)*re t j| ≤ (loss W U D:ℝ) := by
  have h₁ (i : I) : |ran W (re t) i| ≤ (norm W:ℝ) := by
    have hh := ran_bound W (Nat.cast_nonneg p) hx i
    rw [he,abs_mul,abs_of_pos (M.real_pos i),mul_comm (norm W:ℝ)] at hh
    apply le_of_mul_le_mul_left _ (M.real_pos i)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (hm i).1) (Nat.cast_nonneg _))
  have h₂ (j : J) : |re t j| ≤ (norm U:ℝ) * norm W := by
    simpa only [hi.unique] using hi.bound (Nat.cast_nonneg _) h₁ j
  simp only [loss,Nat.cast_mul]
  refine hi.stability he (Nat.cast_nonneg D) (fun i => ?_) (by positivity) h₂ j
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (hm i).1)),sub_le_iff_le_add']
  exact_mod_cast (hm i).2

end
end Postage
end

-- === Conjectures.PostageUnique ===
section
namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

def tight (n : ℕ) (x y : ℤ) := -(n:ℤ) < x-y ∧ x-y < (n:ℤ)

theorem tight.nat {n x y : ℕ} (hx : x < n) (hy : y < n) : tight n x y := by
  unfold tight
  omega

theorem tight.neg {n : ℕ} {x y : ℤ} (h : tight n x y) : tight n (-x) (-y) := by
  unfold tight at *
  omega

theorem tight.self {n : ℕ} (hn : 0 < n) (x : ℤ) : tight n x x := by
  unfold tight
  omega

theorem Inverts.kill (hi : Inverts W U d)
    (hm : ∀ i, p ≤ M.m i ∧ M.m i ≤ p+D)
    (hd : ∀ i, (d:ℤ) ∣ (M.m i:ℤ)-1) {x : J → ℤ}
    (hx : ∀ j, |re x j| + (loss W U D:ℝ) < (p:ℝ))
    (hw : ∀ i, (M.m i:ℤ) ∣ act W x i) : x = 0 := by
  obtain ⟨t,he⟩ := hi.quot hd x hw
  have hb (j : J) : |re x j| ≤ (p:ℝ) := by linarith [hx j,Nat.cast_nonneg (α:=ℝ) (loss W U D)]
  have ht (j : J) : t j = 0 := by
    by_contra hn
    have hu := hi.kernel_bound hm he hb j
    have ha : (1:ℝ) ≤ |re t j| := by
      rw [re,← Int.cast_abs]
      exact_mod_cast (show (1:ℤ) ≤ |t j| by have := abs_pos.mpr hn;omega)
    have hv : (p:ℝ) ≤ |(p:ℝ)*re t j| := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) ha
    have hs := abs_sub_le ((p:ℝ)*re t j) (re x j) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at hs
    linarith [hx j]
  have hr : ran W (re x) = ran W (0 : J → ℝ) := by
    ext i
    rw [he]
    simp [ran,re,ht]
  ext j
  simpa [re] using congrFun (hi.injective hr) j

theorem Inverts.separate (hi : Inverts W U d)
    (hm : ∀ i, p ≤ M.m i ∧ M.m i ≤ p+D)
    (hd : ∀ i, (d:ℤ) ∣ (M.m i:ℤ)-1)
    {n : ℕ} (hn : n + loss W U D ≤ p) {x y : J → ℤ}
    (hx : ∀ j, tight n (x j) (y j))
    (hw : ∀ i, (M.m i:ℤ) ∣ act W x i - act W y i) : x = y := by
  apply sub_eq_zero.mp
  refine hi.kill hm hd ?_ (by rw [act_sub];exact hw)
  intro j
  have ha : |re (x-y) j| < (n:ℝ) := by
    rw [abs_lt]
    simp only [re,Pi.sub_apply,Int.cast_sub]
    exact_mod_cast hx j
  exact (add_lt_add_of_lt_of_le ha le_rfl).trans_le (by exact_mod_cast hn)

end
end Postage
end

-- === Conjectures.PostageGrid ===
section
namespace Postage
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {i j : I} {x y : ℤ} {u v p k D : ℕ}

theorem stride_coprime (hu : u < v) (hv : v ≤ k) (hk : k.factorial ∣ D)
    (hp : D ∣ p-1) (hp' : 0 < p) :
    Nat.Coprime (p+u*D) (p+v*D) := by
  apply Nat.coprime_of_dvd'
  intro q hq h₁ h₂
  have hs : q ∣ (v-u)*D := by
    rw [Nat.sub_mul]
    simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₂ h₁
  have hd : q ∣ D := by
    rcases hq.dvd_mul.mp hs with h|h
    · exact h.trans ((Nat.dvd_factorial (by omega) (by omega : v-u ≤ k)).trans hk)
    exact h
  have ht : q ∣ p := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd u)).mpr h₁
  have hf := Nat.dvd_sub ht (hd.trans hp)
  rwa [show p-(p-1) = 1 by omega] at hf

def idx (I : Type) [Fintype I] (i : I) := (Fintype.equivFin I i).val

theorem idx_inj (I : Type) [Fintype I] : Function.Injective (idx I) :=
  fun _ _ he => (Fintype.equivFin I).injective (Fin.ext he)

theorem idx_lt (I : Type) [Fintype I] (i : I) : idx I i < Fintype.card I :=
  (Fintype.equivFin I i).isLt

def grid (I : Type) [Fintype I] (p D : ℕ) (hp : 0 < p) (hd : D ∣ p-1)
    (hf : (Fintype.card I).factorial ∣ D) : Moduli I where
  m i := p + idx I i * D
  pos _ := by omega
  cop := by
    intro i j h
    rcases lt_or_gt_of_ne ((idx_inj I).ne h) with hl|hl
    · exact stride_coprime hl (idx_lt I j).le hf hd hp
    · exact (stride_coprime hl (idx_lt I i).le hf hd hp).symm

theorem grid_size (I : Type) [Fintype I] (hp : 0 < p) (hd : D ∣ p-1)
    (hf : (Fintype.card I).factorial ∣ D) :
    p^Fintype.card I ≤ (grid I p D hp hd hf).volume ∧
    (grid I p D hp hd hf).volume ≤ (p+Fintype.card I*D)^Fintype.card I := by
  have h₁ (x : ℕ) : (∏ _ : I, x) = x ^ Fintype.card I := by simp
  rw [← h₁,← h₁,Moduli.volume]
  exact ⟨prod_le_prod' (fun i _ => Nat.le_add_right _ _),
    prod_le_prod' (fun i _ => Nat.add_le_add_left (Nat.mul_le_mul_right _ (idx_lt I i).le) _)⟩

end
end Postage
end

-- === Conjectures.PostageGuard ===
section
namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

variable {n H : ℕ} {A : Type} [Fintype A] {F : A → I → J → ℤ}

def Safe (F : A → I → J → ℤ) (D H : ℕ) :=
  0 < D ∧ 2 ∣ D ∧ (Fintype.card I).factorial ∣ D ∧
  ∀ a, ∃ U d, Inverts (F a) U d ∧ d ∣ D ∧ loss (F a) U (Fintype.card I*D) ≤ H

theorem guard (hr : ∀ a, Regular (F a)) : ∃ D H, Safe F D H := by
  classical
  unfold Regular at hr
  choose U d hi using hr
  let D := 2 * ((Fintype.card I).factorial * ∏ a, d a)
  let b (a : A) := loss (F a) (U a) (Fintype.card I*D)
  refine ⟨D,∑ a, b a,?_,dvd_mul_right _ _,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,?_⟩
  · exact mul_pos (by decide) (mul_pos (Nat.factorial_pos _) (prod_pos fun a _ => (hi a).pos))
  intro a
  exact ⟨U a,d a,hi a,dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (dvd_prod_of_mem d (mem_univ a)) _ ) _,single_le_sum (f:=b) (fun _ _ => Nat.zero_le _)
    (mem_univ a)⟩

def Cluster (M : Moduli I) (p D : ℕ) :=
  ∀ i, p ≤ M.m i ∧ M.m i ≤ p+Fintype.card I*D ∧ (D:ℤ) ∣ (M.m i:ℤ)-1

omit [Fintype A] in
theorem Safe.solve (hs : Safe F D H) (hm : Cluster M p D) (hn : n+H ≤ p)
    (a : A) {x y : J → ℤ} (hx : ∀ j, tight n (x j) (y j))
    (hw : ∀ i, (M.m i:ℤ) ∣ act (F a) x i - act (F a) y i) : x = y := by
  obtain ⟨U,d,hi,hd,hb⟩ := hs.2.2.2 a
  exact hi.separate (M:=M) (D:=Fintype.card I*D) (p:=p)
    (fun i => ⟨(hm i).1,(hm i).2.1⟩)
    (fun i => dvd_trans (by exact_mod_cast hd : (d:ℤ) ∣ D) (hm i).2.2)
    ((Nat.add_le_add_left hb _).trans hn) hx hw

theorem clustered (hp : 0 < p) (hd : D ∣ p-1)
    {f : I → ℕ} (hf : ∀ i, f i ≤ Fintype.card I)
    (he : ∀ i, M.m i = p+f i*D) : Cluster M p D := by
  intro i
  rw [he]
  refine ⟨Nat.le_add_right _ _,Nat.add_le_add_left (Nat.mul_le_mul_right _ (hf i)) _,?_⟩
  rw [Nat.cast_add,Nat.cast_mul,add_sub_right_comm,← Int.ofNat_one,← Int.ofNat_sub hp]
  exact dvd_add (by exact_mod_cast hd) (dvd_mul_left _ _)

end
end Postage
end

-- === Conjectures.PostageCode ===
section
namespace Postage
open Finset
noncomputable section

variable {h n m k p q Q H D : ℕ} {T X Y Z I J : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]

/-- A digit code with simultaneous uniqueness on a large set of words.
The integer marks need not be reduced. -/
structure Code (h : ℕ) (T X : Type) [Fintype X] where
  q : ℕ
  mark : T → X → ℤ
  good : Finset (Fin h → X)
  pos : 0 < Fintype.card X
  size : Fintype.card X ^ h ≤ q
  recover : ∀ (a : Fin h ↪ T) (x y : Fin h → X), x ∈ good → y ∈ good →
    (q:ℤ) ∣ (∑ i, mark (a i) (x i)) - (∑ i, mark (a i) (y i)) → x = y

namespace Code

omit [Fintype T] [DecidableEq T]

def Dense (A : Code h T X) (Q : ℕ) := Q*A.q ≤ (Q+1)*A.good.card

theorem positive (A : Code h T X) : 0 < A.q := (pow_pos A.pos _).trans_le A.size

theorem count (A : Code h T X) : A.good.card ≤ Fintype.card X ^ h := by
  simpa only [Fintype.card_fun,Fintype.card_fin] using card_le_univ A.good

theorem Dense.size {A : Code h T X} (ha : A.Dense Q) :
    Q*A.q ≤ (Q+1)*Fintype.card X^h :=
  ha.trans (Nat.mul_le_mul_left _ A.count)

theorem Dense.weaken {A : Code h T X} (ha : A.Dense Q) (hk : k ≤ Q) :
    A.Dense k := by
  have ht := Nat.mul_le_mul_left (Q-k) (A.count.trans A.size)
  unfold Dense at *
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at ht
  have hs := Nat.mul_le_mul_right A.good.card hk
  have hq := Nat.mul_le_mul_right A.q hk
  rw [Nat.succ_mul] at ha ⊢
  omega

end Code

end
end Postage
end

-- === Conjectures.PostageTensor ===
section
namespace Postage.Code
open Finset
noncomputable section

variable {h n m k p q Q H D : ℕ} {T X Y Z I J : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]

omit [Fintype T] [DecidableEq T]

def shuffle (I X Y : Type) : (I → X) × (I → Y) ≃ (I → X × Y) where
  toFun z i := (z.1 i,z.2 i)
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (A : Code h T X) (B : Code h T Y)

def together := (A.good ×ˢ B.good).map (shuffle _ _ _).toEmbedding

theorem assembled {x : Fin h → X × Y} (hx : x ∈ together A B) :
    (fun i => (x i).1) ∈ A.good ∧ (fun i => (x i).2) ∈ B.good := by
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_map.mp hx
  exact mem_product.mp hu

def tensor : Code h T (X × Y) where
  q := A.q*B.q
  mark v z := A.mark v z.1 + A.q*B.mark v z.2
  good := together A B
  pos := by rw [Fintype.card_prod];exact mul_pos A.pos B.pos
  size := by
    rw [Fintype.card_prod,mul_pow]
    exact Nat.mul_le_mul A.size B.size
  recover := by
    intro a x y hx hy he
    obtain ⟨hx,hu⟩ := assembled A B hx
    obtain ⟨hy,hv⟩ := assembled A B hy
    simp only [sum_add_distrib,← mul_sum,Nat.cast_mul,add_sub_add_comm,← mul_sub] at he
    have h₁ := (dvd_mul_right (A.q:ℤ) (B.q:ℤ)).trans he
    have hl := A.recover a _ _ hx hy (by
      simpa only [add_sub_cancel_right] using dvd_sub h₁ (dvd_mul_right (A.q:ℤ)
        ((∑ i, B.mark (a i) (x i).2) - (∑ i, B.mark (a i) (y i).2))))
    have hz := congrArg (fun z : Fin h → X => ∑ i, A.mark (a i) (z i)) hl
    rw [hz,sub_self,zero_add] at he
    have hm : (A.q:ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr A.positive.ne'
    have hr := B.recover a _ _ hu hv ((mul_dvd_mul_iff_left hm).mp he)
    exact funext fun i => Prod.ext (congrFun hl i) (congrFun hr i)

theorem tensor_count :
    (tensor A B).good.card = A.good.card * B.good.card := by
  simp [tensor,together]

theorem cost (Q : ℕ) : Q * ((3*Q+2)+1)^2 ≤ (Q+1)*(3*Q+2)^2 := by
  have h : (Q+1)*(3*Q+2)^2 = Q * ((3*Q+2)+1)^2 + (3*Q^2+7*Q+4) := by ring
  exact (Nat.le_add_right _ _).trans_eq h.symm

theorem dense (ha : A.Dense (3*Q+2)) (hb : B.Dense (3*Q+2)) :
    (tensor A B).Dense Q := by
  let R := 3*Q+2
  have hn : 0 < R^2 := pow_pos (by dsimp [R];omega) _
  unfold Dense
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [tensor_count]
  change R^2*(Q*(A.q*B.q)) ≤ R^2*((Q+1)*(A.good.card*B.good.card))
  calc
    _ = Q * (R*A.q * (R*B.q)) := by ring
    _ ≤ Q * (((R+1)*A.good.card) * ((R+1)*B.good.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
    _ = Q*(R+1)^2*(A.good.card*B.good.card) := by ring
    _ ≤ (Q+1)*R^2*(A.good.card*B.good.card) := Nat.mul_le_mul_right _ (cost Q)
    _ = _ := by ring

end
end Postage.Code
end

-- === Conjectures.PostagePattern ===
section
namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

/-- Outside label groups in a possible second common bucket. -/
structure Pattern (h : ℕ) (s : Finset (Finset T)) : Prop where
  many : 2 ≤ s.card
  disjoint : (s : Set (Finset T)).PairwiseDisjoint id
  present : ∀ a ∈ s, a.Nonempty
  small : ∀ a ∈ s, a.card < h
  size : (∑ a ∈ s, a.card) = h*(s.card-1)

def pool (s : Finset (Finset T)) := s.biUnion id

abbrev Place (s : Finset (Finset T)) := ↥(pool s)
abbrev Words (s : Finset (Finset T)) (X : Type) := Place s → X

omit [Fintype T] in
theorem member {v : T} (ha : a ∈ s) (hv : v ∈ a) : v ∈ pool s :=
  mem_biUnion.mpr ⟨a,ha,hv⟩

omit [Fintype T] in
theorem Pattern.unique (hp : Pattern h s) {v : T} (ha : a ∈ s) (hb : b ∈ s)
    (hva : v ∈ a) (hvb : v ∈ b) : a = b := by
  by_contra h
  exact disjoint_left.mp (hp.disjoint ha hb h) hva hvb

omit [Fintype T] in
theorem Pattern.card (hp : Pattern h s) : Fintype.card (Place s) = h*(s.card-1) := by
  rw [Fintype.card_coe,pool,card_biUnion hp.disjoint]
  exact hp.size

omit [Fintype T] in
theorem Pattern.some (hp : Pattern h s) : (pool s).Nonempty := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < s.card by have := hp.many;omega)
  obtain ⟨v,hv⟩ := hp.present _ ha
  exact ⟨v,member ha hv⟩

def term (A : Code h T X) (x : Words s X) (v : T) :=
  if hv : v ∈ pool s then A.mark v (x ⟨v,hv⟩) else 0

def score (A : Code h T X) (x : Words s X) (a : Finset T) := ∑ v ∈ a, term A x v

def Represents (s : Finset (Finset T)) (A : Code h T X) (L : Finset (Words s X)) :=
  ∀ x : Words s X, ∃ y ∈ L, ∃ z : ℤ, ∀ a ∈ s, score A x a - score A y a = z

def Shrink (s : Finset (Finset T)) (A : Code h T X) (Q : ℕ) :=
  ∃ L, Represents s A L ∧ Q*L.card ≤ Fintype.card (Words s X)

def Save (s : Finset (Finset T)) (A : Code h T X) :=
  ∃ L, Represents s A L ∧ 4*L.card ≤ 3*Fintype.card (Words s X)

omit [Fintype T] in
theorem trivial (s : Finset (Finset T)) (A : Code h T X) : Represents s A univ :=
  fun x => ⟨x,mem_univ _,0,fun _ _ => sub_self _⟩

end
end Postage.Joint
end

-- === Conjectures.PostageSort ===
section
namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

omit [Fintype T]

omit [DecidableEq T] in
theorem sort_count {l r : X → Fin n} (hn : 2 ≤ n)
    (f : X → X) (hf : Function.Involutive f) (hl : ∀ x, l (f x) = r x)
    (hr : ∀ x, r (f x) = l x)
    (u : X → Fin n → X) (hu : ∀ x y i j, l x = r x → l y = r y →
      u x i = u y j → x = y ∧ i = j) :
    4 * (univ.filter (fun x => l x ≤ r x)).card ≤ 3*Fintype.card X := by
  classical
  let D := univ.filter (fun x => l x = r x)
  let H := univ.filter (fun x => l x < r x)
  let G := univ.filter (fun x => l x ≤ r x)
  have hd : D.card*n ≤ Fintype.card X := by
    let g := fun z : ↥D × Fin n => u z.1.val z.2
    have hi : Function.Injective g := by
      intro a b h
      obtain ⟨ha,hb⟩ := hu _ _ a.2 b.2 (mem_filter.mp a.1.property).2
        (mem_filter.mp b.1.property).2 h
      exact Prod.ext (Subtype.ext ha) hb
    simpa using Fintype.card_le_of_injective g hi
  have hs : H.card + D.card = G.card := by
    have h : H ∪ D = G := by
      ext i
      simp [H,D,G,le_iff_lt_or_eq]
    have he : Disjoint H D := by
      rw [disjoint_left]
      exact fun x hx hd => (mem_filter.mp hx).2.ne (mem_filter.mp hd).2
    rw [← h,card_union_of_disjoint he]
  have hu : G.card + H.card ≤ Fintype.card X := by
    have he : Disjoint G (H.image f) := by
      rw [disjoint_left]
      intro x hx hh
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
      have h' := (mem_filter.mp hx).2
      rw [hl,hr] at h'
      exact (mem_filter.mp hy).2.not_ge h'
    have h := card_le_univ (G ∪ H.image f)
    rwa [card_union_of_disjoint he,card_image_of_injective _ hf.injective] at h
  change 4*G.card ≤ _
  have hh := (Nat.mul_le_mul_left D.card hn).trans hd
  omega

end
end Postage.Joint
end

-- === Conjectures.PostageInverse ===
section
namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable [DecidableEq J]

def square (e : J ≃ I) (W : I → J → ℤ) : Matrix J J ℤ := Matrix.of fun i j => W (e i) j

omit [Fintype I] in
theorem det_test (e : J ≃ I) (h : Function.Injective (ran W)) :
    (square e W).det ≠ 0 := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  have hin : Function.Injective (f.mapMatrix (square e W)).mulVec := by
    intro x y he
    apply h
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun he j
  have hn := Matrix.mulVec_injective_iff_isUnit.mp hin
  rw [Matrix.isUnit_iff_isUnit_det,← f.map_det] at hn
  exact fun he => hn.ne_zero (by rw [he,map_zero])

theorem square_apply (M N : Matrix J J ℤ) (c : ℤ) (h : M * N = c • (1:Matrix J J ℤ))
    (x : J → ℝ) : ran M (ran N x) = (c:ℝ) • x := by
  have he : ran M (ran N x) = ran (M*N) x := by
    ext i
    simp only [ran,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [he,h]
  ext j
  simp [ran,Matrix.one_apply,ite_mul]

theorem square_regular {M : Matrix J J ℤ} (h : M.det ≠ 0) : Regular M := by
  let N := M.det • M.adjugate
  have hr : M*N = (M.det*M.det) • (1:Matrix J J ℤ) := by
    rw [show N = M.det • M.adjugate from rfl,mul_smul_comm,Matrix.mul_adjugate,smul_smul]
  have hl : N*M = (M.det*M.det) • (1:Matrix J J ℤ) := by
    rw [show N = M.det • M.adjugate from rfl,smul_mul_assoc,Matrix.adjugate_mul,smul_smul]
  have hp : 0 < M.det*M.det := mul_self_pos.mpr h
  refine ⟨N,(M.det*M.det).toNat,by omega,?_,?_⟩
  · intro x
    rw [square_apply N M _ hl]
    exact congrArg (fun c : ℝ => c • x) (by exact_mod_cast (Int.toNat_of_nonneg hp.le).symm)
  · intro x
    rw [square_apply M N _ hr]
    exact congrArg (fun c : ℝ => c • x) (by exact_mod_cast (Int.toNat_of_nonneg hp.le).symm)

theorem unsquare (e : J ≃ I) (h : (square e W).det ≠ 0) : Regular W := by
  obtain ⟨U,d,hU⟩ := square_regular h
  let V : J → I → ℤ := fun j i => U j (e.symm i)
  have hv (y : I → ℝ) : ran V y = ran U (y ∘ e) := by
    funext j
    rw [ran,← e.sum_comp]
    simp [V,ran]
  refine ⟨V,d,hU.pos,?_,?_⟩
  · intro x
    rw [hv]
    exact hU.left x
  · intro y
    rw [hv]
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun (hU.right (y ∘ e)) j

end
end Postage
end

-- === Conjectures.PostageGeneric ===
section
namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

open MvPolynomial

variable {L A : Type} {f g : (L → ℤ) → ℤ}

def Poly (f : (L → ℤ) → ℤ) := ∃ P : MvPolynomial L ℤ, ∀ x, eval x P = f x

theorem Poly.const (c : ℤ) : Poly (fun _ : L → ℤ => c) := ⟨C c,fun _ => eval_C _⟩

theorem Poly.var (i : L) : Poly (fun x : L → ℤ => x i) := ⟨X i,fun _ => eval_X _⟩

theorem Poly.add (h : Poly f) (k : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := k
  exact ⟨P+Q,fun x => by rw [map_add,hP,hQ]⟩

theorem Poly.sub (h : Poly f) (k : Poly g) : Poly (fun x => f x - g x) := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := k
  exact ⟨P-Q,fun x => by rw [map_sub,hP,hQ]⟩

theorem Poly.sum (S : Finset A) (f : A → (L → ℤ) → ℤ) (h : ∀ i, Poly (f i)) :
    Poly (fun x => ∑ i ∈ S, f i x) := by
  unfold Poly at h
  choose P hP using h
  exact ⟨∑ i ∈ S, P i,fun x => by simp only [map_sum,hP]⟩

theorem specialize [Fintype A] {F : A → (L → ℤ) → I → J → ℤ}
    (hc : Fintype.card J = Fintype.card I)
    (hp : ∀ a i j, Poly (fun x => F a x i j))
    (hw : ∀ a, ∃ x, Function.Injective (ran (F a x))) :
    ∃ x, ∀ a, Regular (F a x) := by
  classical
  let e := Fintype.equivOfCardEq hc
  unfold Poly at hp
  choose P hP using hp
  let M (a : A) : Matrix J J (MvPolynomial L ℤ) := Matrix.of (fun i j => P a (e i) j)
  have he (a : A) (x : L → ℤ) : eval x (M a).det = (square e (F a x)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact hP _ _ _ _
  have hn : (∏ a, (M a).det) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro a _ hz
    obtain ⟨x,hx⟩ := hw a
    exact det_test e hx (by rw [← he a x,hz,map_zero])
  by_contra! h
  apply hn
  apply MvPolynomial.funext
  intro x
  obtain ⟨a,ha⟩ := h x
  rw [map_prod,map_zero]
  exact prod_eq_zero (mem_univ a) (by rw [he];exact of_not_not (mt (unsquare e) ha))

end
end Postage
end

-- === Conjectures.PostagePair ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

structure Pair (T : Type) where
  l : T
  r : T
  ne : l ≠ r

variable {P : Pair T}

abbrev Slot (T : Type) := Option (Option (Finset T × Option T))
abbrev Cell (h : ℕ) (T : Type) := Fin h × Slot T
abbrev Keys (T : Type) := T × Slot T
abbrev Data (h : ℕ) (T : Type) := Keys T × Cell h T → ℤ

def aux (A : Finset T) : Slot T := some (some (A,none))
def low (o : Fin h) : Cell h T := (o,none)
def prime (o : Fin h) : Cell h T := (o,some none)
def side (o : Fin h) (A : Finset T) (v : T) : Cell h T :=
  (o,some (some (A,some v)))
def labels (a : Fin h ↪ T) := univ.image a

omit [Fintype T] in
@[simp] theorem mem_labels : v ∈ labels a ↔ ∃ i, a i = v := by simp [labels]

omit [Fintype T] in
theorem inside (a : Fin h ↪ T) (i : Fin h) : a i ∈ labels a :=
  mem_labels.mpr ⟨i,rfl⟩

omit [Fintype T] in
@[simp] theorem size_labels (a : Fin h ↪ T) : (labels a).card = h := by
  rw [labels,card_image_of_injective _ a.injective,card_univ,Fintype.card_fin]

def Pair.both (P : Pair T) (A : Finset T) := P.l ∈ A ∧ P.r ∈ A
def Pair.usable (P : Pair T) (h : ℕ) (A : Finset T) := A.card = h ∧ ¬ P.both A
def Pair.special (P : Pair T) (v : T) := v = P.l ∨ v = P.r

instance (P : Pair T) (A : Finset T) : Decidable (P.both A) := by
  unfold Pair.both
  infer_instance

instance (P : Pair T) (A : Finset T) (h : ℕ) : Decidable (P.usable h A) := by
  unfold Pair.usable
  infer_instance

instance (P : Pair T) (v : T) : Decidable (P.special v) := by
  unfold Pair.special
  infer_instance

def Pair.pivot (P : Pair T) (A : Finset T) : T :=
  if h : A.Nonempty then h.choose else P.l

omit [Fintype T] [DecidableEq T] in
theorem Pair.pivot_mem (P : Pair T) (hv : v ∈ A) : P.pivot A ∈ A := by
  have hn : A.Nonempty := ⟨v,hv⟩
  simpa [pivot,hn] using hn.choose_spec

omit [Fintype T] in
theorem Pair.missing (hA : P.usable h A) (ha : A ≠ labels a) : ∃ v ∈ A, v ∉ labels a := by
  by_contra! h
  exact ha (eq_of_subset_of_card_le (fun i hi => h i hi) (by rw [size_labels,hA.1]))

end
end Postage.Signed
end

-- === Conjectures.PostageRoles ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

inductive Duty (T : Type)
  | plain
  | tag
  | assist (A : Finset T)
  deriving DecidableEq

def duty (P : Pair T) (h : ℕ) (v : T) : Slot T → Duty T
  | none => if P.special v then .tag else .plain
  | some (some (A,none)) => if P.usable h A ∧ v ∈ A then .assist A else .plain
  | _ => .plain

omit [Fintype T] in
theorem tag_iff : duty P h v t = .tag ↔ t = none ∧ P.special v := by
  rcases t with _|(_|⟨C,_|w⟩) <;> simp [duty]
  split <;> simp_all

omit [Fintype T] in
theorem assist_iff :
    duty P h v t = .assist A ↔ t = aux A ∧ P.usable h A ∧ v ∈ A := by
  rcases t with _|(_|⟨C,_|w⟩) <;> simp [duty,aux] <;> split <;> simp_all <;> rintro rfl <;> assumption

def key (a : Fin h ↪ T) (j : Cell h T) : Keys T := (a j.1,j.2)

omit [Fintype T] [DecidableEq T] in
theorem key_inj (a : Fin h ↪ T) : Function.Injective (key a) := by
  rintro ⟨i,t⟩ ⟨j,u⟩ h
  exact Prod.ext (a.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

def kind (P : Pair T) (a : Fin h ↪ T) (j : Cell h T) := duty P h (a j.1) j.2

omit [Fintype T] in
theorem tag_same {i j : Cell h T}
    (hi : kind P a i = .tag) (hj : kind P a j = .tag)
    (hv : a i.1 = a j.1) : i = j :=
  Prod.ext (a.injective hv) ((tag_iff.mp hi).1.trans (tag_iff.mp hj).1.symm)

omit [Fintype T] in
theorem assist_same {i j : Cell h T}
    (hi : kind P a i = .assist A) (hj : kind P a j = .assist A)
    (hv : a i.1 = a j.1) : i = j :=
  Prod.ext (a.injective hv) ((assist_iff.mp hi).1.trans (assist_iff.mp hj).1.symm)

omit [Fintype T] in
theorem solo {i j : Cell h T} (hi : kind P a i = .tag) (hj : kind P a j = .tag)
    (ha : ¬P.both (labels a)) : i = j := by
  apply tag_same hi hj
  have hu := inside a i.1
  have hv := inside a j.1
  rcases (tag_iff.mp hi).2 with h|h <;> rcases (tag_iff.mp hj).2 with k|k
  · exact h.trans k.symm
  · exact (ha ⟨h ▸ hu,k ▸ hv⟩).elim
  · exact (ha ⟨k ▸ hv,h ▸ hu⟩).elim
  exact h.trans k.symm

end
end Postage.Signed
end

-- === Conjectures.PostageAim ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

def gap (P : Pair T) (a : Fin h ↪ T) (A : Finset T) :=
  P.pivot (A \ labels a)

def tagRow (P : Pair T) (o : Fin h) (a : Fin h ↪ T) (v : T) : Cell h T :=
  if P.both (labels a) ∧ v = P.l then low o else prime o

def posRow (P : Pair T) (o : Fin h) (A : Finset T) (v : T) :=
  if v = P.pivot A then low o else side o A v

def auxRow (P : Pair T) (o : Fin h) (a : Fin h ↪ T) (A : Finset T) (v : T) :=
  if A = labels a then posRow P o A v
  else side o A (if v = P.pivot A then gap P a A else v)

def aim (P : Pair T) (o : Fin h) (a : Fin h ↪ T) (i : Cell h T) : Cell h T :=
  match kind P a i with
  | .tag => tagRow P o a (a i.1)
  | .assist A => auxRow P o a A (a i.1)
  | .plain => prime o

def gone (P : Pair T) (a : Fin h ↪ T) (j : Cell h T) :=
  match kind P a j with
  | .tag => P.both (labels a)
  | .assist A => A = labels a
  | .plain => False

instance (P : Pair T) (a : Fin h ↪ T) (j : Cell h T) : Decidable (gone P a j) := by
  unfold gone
  cases kind P a j <;> dsimp <;> infer_instance

def buried (P : Pair T) (o : Fin h) (a : Fin h ↪ T) (r : Cell h T) :=
  ∃ j, gone P a j ∧ aim P o a j = r

instance (P : Pair T) (o : Fin h) (a : Fin h ↪ T) (r : Cell h T) :
    Decidable (buried P o a r) := by
  unfold buried
  infer_instance

omit [Fintype T] in
theorem gap_ok (P : Pair T) (hA : P.usable h A) (ha : A ≠ labels a) :
    gap P a A ∈ A ∧ gap P a A ∉ labels a := by
  obtain ⟨w,hw,hw'⟩ := Pair.missing hA ha
  exact mem_sdiff.mp (P.pivot_mem (mem_sdiff.mpr ⟨hw,hw'⟩))

omit [Fintype T] in
theorem posRow_inj (P : Pair T) (o : Fin h) (A : Finset T) :
    Function.Injective (posRow P o A) := by
  intro v w h
  unfold posRow at h
  split at h <;> split at h <;> simp_all [low,side]

omit [Fintype T] in
theorem aux_same (hi : kind P a i = .assist A) (hj : kind P a j = .assist B)
    (he : auxRow P o a A (a i.1) = auxRow P o a B (a j.1)) : i = j := by
  have hA := (assist_iff.mp hi).2.1
  have e : A = B := by
    unfold auxRow posRow at he
    split at he <;> split at he <;> simp_all [side,low] <;>
      split at he <;> simp_all <;> split at he <;> simp_all
  subst B
  apply assist_same hi hj
  by_cases ha : A = labels a
  · exact posRow_inj P o A (by simpa [auxRow,ha] using he)
  have hw := (gap_ok P hA ha).2
  have hx := inside a i.1
  have hy := inside a j.1
  simp only [auxRow,ha,ite_false,side,Prod.mk.injEq,Option.some.injEq,true_and] at he
  split at he <;> split at he <;> grind

end
end Postage.Signed
end

-- === Conjectures.PostagePlacement ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

omit [Fintype T] in
theorem tag_ne_aux (hi : kind P a i = .tag) (hj : kind P a j = .assist A) :
    aim P o a i ≠ aim P o a j := by
  have ha := (assist_iff.mp hj).2.1.2
  simp only [aim,hi,hj,tagRow,auxRow,posRow]
  by_cases ht : A = labels a
  · subst A
    simp [ha,prime,side,low]
    split <;> simp
  simp only [ht,ite_false]
  split <;> simp [side,prime,low]

omit [Fintype T] in
theorem aim_inj (hi : kind P a i ≠ .plain) (hj : kind P a j ≠ .plain)
    (he : aim P o a i = aim P o a j) : i = j := by
  cases h₁ : kind P a i with
  | plain => exact (hi h₁).elim
  | tag =>
    cases h₂ : kind P a j with
    | plain => exact (hj h₂).elim
    | tag =>
      by_cases hb : P.both (labels a)
      · apply tag_same h₁ h₂
        have hu := (tag_iff.mp h₁).2
        have hv := (tag_iff.mp h₂).2
        simp only [aim,h₁,h₂,tagRow,hb,true_and] at he
        unfold Pair.special at hu hv
        split at he <;> split at he <;> simp [low,prime] at he <;> grind
      exact solo h₁ h₂ hb
    | assist _ => exact (tag_ne_aux h₁ h₂ he).elim
  | assist A =>
    cases h₂ : kind P a j with
    | plain => exact (hj h₂).elim
    | tag => exact (tag_ne_aux h₂ h₁ he.symm).elim
    | assist B =>
      simp only [aim,h₁,h₂] at he
      exact aux_same h₁ h₂ he

omit [Fintype T] in
theorem gone_fixed (hg : gone P a i) : kind P a i ≠ .plain := by
  intro hi
  simp [gone,hi] at hg

omit [Fintype T] in
theorem bury_iff (hi : kind P a i ≠ .plain) :
    buried P o a (aim P o a i) ↔ gone P a i := by
  refine ⟨?_,fun h => ⟨i,h,rfl⟩⟩
  rintro ⟨j,hj,he⟩
  exact aim_inj (gone_fixed hj) hi he ▸ hj

theorem extend (P : Pair T) (o : Fin h) (a : Fin h ↪ T) :
    ∃ σ : Equiv.Perm (Cell h T), ∀ i, kind P a i ≠ .plain → σ i = aim P o a i := by
  let S := {i : Cell h T // kind P a i ≠ .plain}
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : S => i.val) (fun i : S => aim P o a i.val)
    Subtype.val_injective (fun i j h => Subtype.ext (aim_inj i.property j.property h))
  exact ⟨σ,fun i hi => hσ ⟨i,hi⟩⟩

end
end Postage.Signed
end

-- === Conjectures.PostageHidden ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

omit [Fintype T] in
theorem has_tag (hv : v ∈ labels a) (ht : P.special v) :
    ∃ j : Cell h T, kind P a j = .tag ∧ a j.1 = v := by
  obtain ⟨i,rfl⟩ := mem_labels.mp hv
  exact ⟨(i,none),tag_iff.mpr ⟨rfl,ht⟩,rfl⟩

omit [Fintype T] in
theorem has_aux (hv : v ∈ labels a) (hb : ¬P.both (labels a)) :
    ∃ j : Cell h T, kind P a j = .assist (labels a) ∧ a j.1 = v := by
  obtain ⟨i,rfl⟩ := mem_labels.mp hv
  exact ⟨(i,aux (labels a)),assist_iff.mpr ⟨rfl,⟨size_labels a,hb⟩,inside _ _⟩,rfl⟩

omit [Fintype T] in
theorem hide_pos (o : Fin h) (hv : v ∈ labels a) (hb : ¬P.both (labels a)) :
    buried P o a (posRow P o (labels a) v) := by
  obtain ⟨j,hj,rfl⟩ := has_aux hv hb
  exact ⟨j,by simp [gone,hj],by simp [aim,hj,auxRow]⟩

omit [Fintype T] in
theorem hide_low (P : Pair T) (o : Fin h) (a : Fin h ↪ T) :
    buried P o a (low o) := by
  by_cases hb : P.both (labels a)
  · obtain ⟨j,hj,he⟩ := has_tag hb.1 (P:=P) (Or.inl rfl)
    exact ⟨j,by simp [gone,hj,hb],by simp [aim,hj,tagRow,hb,he]⟩
  simpa [posRow] using hide_pos o (P.pivot_mem (inside a o)) hb

omit [Fintype T] in
theorem hide_prime (o : Fin h) (hb : P.both (labels a)) :
    buried P o a (prime o) := by
  obtain ⟨j,hj,he⟩ := has_tag hb.2 (P:=P) (Or.inr rfl)
  exact ⟨j,by simp [gone,hj,hb],by simp [aim,hj,tagRow,he,P.ne.symm]⟩

omit [Fintype T] in
theorem other_side (hA : A ≠ labels a) (P : Pair T) (o : Fin h) (v : T) :
    ¬ buried P o a (side o A v) := by
  rintro ⟨j,hg,he⟩
  cases h : kind P a j with
  | plain => exact gone_fixed hg h
  | tag =>
    simp only [aim,h,tagRow] at he
    split at he <;> simp [low,prime,side] at he
  | assist B =>
    have hb : B = labels a := by simpa [gone,h] using hg
    simp only [aim,h,auxRow,hb,ite_true,posRow] at he
    split at he <;> simp [side,low,hA.symm] at he

end
end Postage.Signed
end

-- === Conjectures.PostageScreen ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

def dot (i r : Cell h T) : ℤ := if i = r then 1 else 0

def panel (P : Pair T) (o : Fin h) (A : Finset T) (r : Cell h T) :=
  ∃ v ∈ A, v ≠ P.pivot A ∧ side o A v = r

instance (P : Pair T) (o : Fin h) (A : Finset T) (r : Cell h T) :
    Decidable (panel P o A r) := by
  unfold panel
  infer_instance

def stripe (P : Pair T) (o : Fin h) (A : Finset T) (r : Cell h T) : ℤ :=
  if panel P o A r then 1 else 0

def root (P : Pair T) (a : Fin h ↪ T) (i : Cell h T) :=
  ∃ A, kind P a i = .assist A ∧ A ≠ labels a ∧ a i.1 = P.pivot A

def screen (P : Pair T) (o : Fin h) (a : Fin h ↪ T) (f : Data h T)
    (r i : Cell h T) : ℤ :=
  match kind P a i with
  | .plain => if buried P o a r then 0 else f (key a i,r)
  | .tag => dot (aim P o a i) r
  | .assist A => if A ≠ labels a ∧ a i.1 = P.pivot A then stripe P o A r
    else dot (aim P o a i) r

theorem screen_poly (P : Pair T) (o : Fin h) (a : Fin h ↪ T)
    (r i : Cell h T) : Poly (fun f => screen P o a f r i) := by
  unfold screen
  cases kind P a i with
  | plain =>
    by_cases hb : buried P o a r
    · simp only [hb,ite_true]
      exact Poly.const _
    simp only [hb,ite_false]
    exact Poly.var _
  | tag => exact Poly.const _
  | assist _ => exact Poly.const _

omit [Fintype T] in
theorem root_spec (hi : root P a i) (o : Fin h) :
    ∃ A, kind P a i = .assist A ∧ A ≠ labels a ∧
      a i.1 = P.pivot A ∧ panel P o A (aim P o a i) := by
  obtain ⟨A,ha,hb,hv⟩ := hi
  obtain ⟨hg,hg'⟩ := gap_ok P (assist_iff.mp ha).2.1 hb
  have hn : gap P a A ≠ P.pivot A := fun h => hg' ((h.trans hv.symm).symm ▸ inside a i.1)
  exact ⟨A,ha,hb,hv,_,hg,hn,by simp [aim,ha,auxRow,hb,hv]⟩

omit [Fintype T] [DecidableEq T] in
theorem panel_unique (hp : panel P o A r) (hq : panel P o B r) : A = B := by
  obtain ⟨v,_,_,rfl⟩ := hp
  obtain ⟨w,_,_,he⟩ := hq
  simp [side] at he
  exact he.1.symm

omit [Fintype T] in
theorem root_unique (hi : root P a i) (hj : root P a j)
    (hA : kind P a i = .assist A) (hB : kind P a j = .assist A) : i = j := by
  obtain ⟨A',ha,_,hv⟩ := hi
  obtain ⟨B',hb,_,hw⟩ := hj
  rw [hA] at ha
  rw [hB] at hb
  cases ha
  cases hb
  exact assist_same hA hB (hv.trans hw.symm)

end
end Postage.Signed
end

-- === Conjectures.PostageDesign ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

def Design (P : Pair T) (o : Fin h) (a : Fin h ↪ T)
    (σ : Equiv.Perm (Cell h T)) (f : Data h T) :=
  (∀ i, kind P a i ≠ .plain → σ i = aim P o a i) ∧ ∀ i r, f (key a i,r) = dot (σ i) r

theorem exists_design (P : Pair T) (o : Fin h) (a : Fin h ↪ T) :
    ∃ σ f, Design P o a σ f := by
  obtain ⟨σ,hσ⟩ := extend P o a
  let f : Data h T := fun z => ∑ i, if key a i = z.1 then dot (σ i) z.2 else 0
  exact ⟨σ,f,hσ,fun i r => by simp [f,(key_inj a).eq_iff]⟩

omit [Fintype T] in
theorem Design.fixed (hd : Design P o a σ f) (hi : root P a i) :
    σ i = aim P o a i := by
  obtain ⟨A,hA,_⟩ := hi
  exact hd.1 i (by simp [hA])

omit [Fintype T] in
theorem Design.exposed (hd : Design P o a σ f) (hi : kind P a i = .plain) :
    ¬ buried P o a (σ i) := by
  rintro ⟨j,hj,he⟩
  obtain rfl := σ.injective ((hd.1 j (gone_fixed hj)).trans he)
  exact gone_fixed hj hi

theorem Design.ordinary (hd : Design P o a σ f) (hi : ¬root P a i) (r : Cell h T) :
    screen P o a f r i = dot (σ i) r := by
  unfold screen
  cases hk : kind P a i with
  | plain =>
    by_cases hr : r = σ i
    · subst r
      simp [hd.exposed hk,hd.2]
    simp [hd.2,dot,Ne.symm hr]
  | tag => rw [hd.1 i (by simp [hk])]
  | assist A =>
    have h : ¬(A ≠ labels a ∧ a i.1 = P.pivot A) := fun h => hi ⟨A,hk,h⟩
    simp [h,hd.1 i (by simp [hk])]

theorem Design.pivot (hd : Design P o a σ f) (hi : root P a i) :
    ∃ A, kind P a i = .assist A ∧ panel P o A (σ i) ∧
      ∀ r, screen P o a f r i = stripe P o A r := by
  obtain ⟨A,hA,hB,hv,hp⟩ := root_spec hi o
  exact ⟨A,hA,hd.fixed hi ▸ hp,fun r => by simp [screen,hA,hB,hv]⟩

end
end Postage.Signed
end

-- === Conjectures.PostageFree ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

theorem Design.diagonal (hd : Design P o a σ f) (i : Cell h T) :
    screen P o a f (σ i) i = 1 := by
  by_cases hi : root P a i
  · obtain ⟨A,_,hp,hr⟩ := hd.pivot hi
    simp [hr,stripe,hp]
  simp [hd.ordinary hi,dot]

theorem Design.off (hd : Design P o a σ f) (hi : root P a i) (hj : root P a j)
    (hne : j ≠ i) : screen P o a f (σ i) j = 0 := by
  obtain ⟨A,ha,hp,_⟩ := hd.pivot hi
  obtain ⟨B,hb,_,hr⟩ := hd.pivot hj
  have hu : ¬panel P o B (σ i) := by
    intro h
    obtain rfl := panel_unique hp h
    exact hne (root_unique hj hi hb ha)
  simp [hr,stripe,hu]

theorem Design.triangular (hd : Design P o a σ f) {x : Cell h T → ℝ}
    (hx : ran (screen P o a f) x = 0) (i : Cell h T)
    (hh : ∀ j, root P a j → root P a i ∨ x j = 0) : x i = 0 := by
  have hu := congrFun hx (σ i)
  unfold ran at hu
  rw [sum_eq_single i,hd.diagonal,Int.cast_one,one_mul] at hu
  · exact hu
  · intro j _ hj
    by_cases hp : root P a j
    · rcases hh _ hp with h|h
      · rw [hd.off h hp hj,Int.cast_zero,zero_mul]
      rw [h,mul_zero]
    simp [hd.ordinary hp,dot,σ.injective.eq_iff,hj]
  simp

theorem Design.injective (hd : Design P o a σ f) : Function.Injective (ran (screen P o a f)) := by
  intro x y he
  have hh : ran (screen P o a f) (x-y) = 0 := by rw [ran_sub,he,sub_self]
  apply sub_eq_zero.mp
  funext i
  exact hd.triangular hh i (fun j hj => Or.inr (hd.triangular hh j (fun _ _ => Or.inl hj)))

theorem free (P : Pair T) (o : Fin h) :
    ∃ (f : Data h T) (D H : ℕ), Safe (fun a => screen P o a f) D H := by
  obtain ⟨f,hf⟩ := specialize (F:=screen P o) rfl (screen_poly P o)
    (fun a => by
      obtain ⟨_,f,h⟩ := exists_design P o a
      exact ⟨f,h.injective⟩)
  exact ⟨f,guard hf⟩

end
end Postage.Signed
end

-- === Conjectures.PostageRead ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

abbrev Digit (T : Type) (n : ℕ) := Slot T → Fin n
abbrev Word (h : ℕ) (T : Type) (n : ℕ) := Fin h → Digit T n

def digit (x : Word h T n) (j : Cell h T) := x j.1 j.2

def orient (P : Pair T) (v : T) (b : ℤ) : ℤ := if v = P.l then b else -b

def help (P : Pair T) (o : Fin h) (A : Finset T) (v : T) (r : Cell h T) : ℤ :=
  if v = P.pivot A then dot (low o) r + stripe P o A r else dot (side o A v) r

def read (P : Pair T) (o : Fin h) (f : Data h T) (ℓ : Fin n → ℤ)
    (v : T) (t : Slot T) (k : Fin n) (r : Cell h T) : ℤ :=
  match duty P h v t with
  | .plain => f ((v,t),r) * k.val
  | .tag => dot (low o) r * orient P v (ℓ k) + dot (prime o) r * orient P v k.val
  | .assist A => help P o A v r * k.val

def signal (P : Pair T) (o : Fin h) (f : Data h T) (ℓ : Fin n → ℤ)
    (a : Fin h ↪ T) (x : Word h T n) (r i : Cell h T) :=
  read P o f ℓ (a i.1) i.2 (digit x i) r

def showDigit (P : Pair T) (a : Fin h ↪ T) (x : Word h T n) (i : Cell h T) : ℤ :=
  if gone P a i then 0
  else if kind P a i = .tag then orient P (a i.1) (digit x i).val else (digit x i).val

omit [Fintype T] in
theorem uncover {x y : Word h T n} (hi : ¬gone P a i)
    (he : showDigit P a x i = showDigit P a y i) : digit x i = digit y i := by
  simp only [showDigit,hi,ite_false,orient] at he
  apply Fin.ext
  split at he
  · split at he <;> simpa using he
  exact Int.ofNat_inj.mp he

omit [Fintype T] in
theorem view_tight (P : Pair T) (a : Fin h ↪ T) (x y : Word h T n) (i : Cell h T) :
    tight n (showDigit P a x i) (showDigit P a y i) := by
  have ht := tight.nat (digit x i).isLt (digit y i).isLt
  unfold showDigit orient
  split
  · exact tight.self (Nat.zero_lt_of_lt (digit x i).isLt) _
  split
  · split
    · exact ht
    exact ht.neg
  exact ht

end
end Postage.Signed
end

-- === Conjectures.PostageMask ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

theorem shown {A : Finset T} (ha : kind P a i = .assist A)
    (hr : ¬ buried P o a r) :
    screen P o a f r i * showDigit P a x i = signal P o f ℓ a x r i := by
  have hl : low o ≠ r := fun he => hr (he ▸ hide_low P o a)
  have h₁ : duty P h (a i.1) i.2 = .assist A := ha
  simp only [signal,read,h₁,screen,ha,showDigit,gone]
  by_cases ht : A = labels a
  · subst A
    obtain ⟨_,hA,hv⟩ := assist_iff.mp ha
    have hz : dot (posRow P o (labels a) (a i.1)) r = 0 := by
      have hh : posRow P o (labels a) (a i.1) ≠ r := fun he => hr (he ▸ hide_pos o hv hA.2)
      simp [dot,hh]
    have hs : ¬ panel P o (labels a) r := by
      rintro ⟨v,hv,hn,rfl⟩
      exact hr (by simpa [posRow,hn] using hide_pos o hv hA.2)
    have hw : help P o (labels a) (a i.1) r = 0 := by
      unfold help
      rw [show stripe P o (labels a) r = 0 by simp [stripe,hs],add_zero]
      unfold posRow at hz
      split at hz <;> simp_all
    simp [hw]
  by_cases hv : a i.1 = P.pivot A
  · simp [ht,hv,help,dot,hl]
  simp [ht,hv,aim,ha,auxRow,help]

theorem screen_open (hr : ¬buried P o a r) (i : Cell h T) :
    screen P o a f r i * showDigit P a x i = signal P o f ℓ a x r i := by
  cases ha : kind P a i with
  | plain =>
    have h₁ : duty P h (a i.1) i.2 = .plain := ha
    simp [screen,ha,showDigit,gone,hr,signal,read,h₁,key]
  | tag =>
    have h₁ : duty P h (a i.1) i.2 = .tag := ha
    have hl : low o ≠ r := fun he => hr (he ▸ hide_low P o a)
    by_cases ht : P.both (labels a)
    · have hp : prime o ≠ r := fun he => hr (he ▸ hide_prime o ht)
      simp [showDigit,gone,ha,ht,signal,read,h₁,dot,hl,hp]
    simp [screen,aim,tagRow,showDigit,gone,ha,ht,signal,read,h₁,dot,hl]
  | assist A => exact shown ha hr

theorem screen_shut (hr : buried P o a r) (i : Cell h T) :
    screen P o a f r i * showDigit P a x i = 0 := by
  by_cases hi : gone P a i
  · simp [showDigit,hi]
  by_cases hk : kind P a i = .plain
  · simp [screen,hk,hr]
  have ht : aim P o a i ≠ r := fun he => hi ((bury_iff hk).mp (he.symm ▸ hr))
  unfold screen
  cases ha : kind P a i with
  | plain => exact (hk ha).elim
  | tag => simp [dot,ht]
  | assist A =>
    have hb : A ≠ labels a := by simpa [gone,ha] using hi
    have hs : ¬panel P o A r := by
      rintro ⟨v,_,_,rfl⟩
      exact other_side hb P o v hr
    simp [stripe,hs,dot,ht]

end
end Postage.Signed
end

-- === Conjectures.PostageRecovery ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

/-- The actual moduli and the grid used after dropping the low row. -/
structure Frame (o : Fin h) (M : Moduli (Cell h T)) (p D : ℕ) : Prop where
  lo : M.m (low o) = p-1
  hi : M.m (prime o) = p
  grid : ∃ N, Cluster N p D ∧ ∀ r ≠ low o, M.m r = N.m r

variable {M : Moduli (Cell h T)}

theorem Frame.lower (hf : Frame o M p D) (r : Cell h T) : p-1 ≤ M.m r := by
  by_cases hr : r = low o
  · rw [hr,hf.lo]
  obtain ⟨N,hN,he⟩ := hf.grid
  rw [he r hr]
  exact (Nat.sub_le _ _).trans (hN r).1

def Match (P : Pair T) (o : Fin h) (f : Data h T) (ℓ : Fin n → ℤ)
    (M : Moduli (Cell h T)) (a : Fin h ↪ T) (x y : Word h T n) :=
  ∀ r, (M.m r:ℤ) ∣ (∑ i, signal P o f ℓ a x r i) - (∑ i, signal P o f ℓ a y r i)

theorem visible (hs : Safe (fun a => screen P o a f) D H)
    (hf : Frame o M p D) (hn : n+H ≤ p)
    (he : Match P o f ℓ M a x y) :
    ∀ i, ¬gone P a i → digit x i = digit y i := by
  obtain ⟨N,hN,hh⟩ := hf.grid
  have hu : showDigit P a x = showDigit P a y := by
    apply hs.solve hN hn a (view_tight P a x y)
    intro r
    by_cases hr : buried P o a r
    · simp only [act,screen_shut hr,sum_const_zero,sub_self,dvd_zero]
    have hl : r ≠ low o := fun h => hr (h.symm ▸ hide_low P o a)
    rw [← hh _ hl]
    simp only [act,screen_open (ℓ:=ℓ) hr]
    exact he r
  exact fun i hi => uncover hi (congrFun hu i)

theorem Match.rest (he : Match P o f ℓ M a x y)
    (ht : ∀ i, ¬gone P a i → digit x i = digit y i) (r : Cell h T)
    (z : Cell h T → ℤ)
    (ha : ∀ i, gone P a i → signal P o f ℓ a x r i - signal P o f ℓ a y r i = z i)
    (hb : ∀ i, ¬gone P a i → z i = 0) :
    (M.m r:ℤ) ∣ ∑ i, z i := by
  have hh := he r
  rw [← sum_sub_distrib] at hh
  refine hh.trans (dvd_of_eq (sum_congr rfl (fun i _ => ?_)))
  by_cases hi : gone P a i
  · exact ha i hi
  simp only [signal,ht _ hi,sub_self,hb _ hi]

end
end Postage.Signed
end

-- === Conjectures.PostageBoth ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

variable {M : Moduli (Cell h T)}

structure Tags (P : Pair T) (a : Fin h ↪ T) (i j : Cell h T) : Prop where
  l : kind P a i = .tag
  r : kind P a j = .tag
  hl : a i.1 = P.l
  hr : a j.1 = P.r

omit [Fintype T] in
theorem tags (hb : P.both (labels a)) : ∃ i j, Tags P a i j := by
  obtain ⟨i,hi,he⟩ := has_tag hb.1 (P:=P) (Or.inl rfl)
  obtain ⟨j,hj,hf⟩ := has_tag hb.2 (P:=P) (Or.inr rfl)
  exact ⟨i,j,hi,hj,he,hf⟩

omit [Fintype T] in
theorem Tags.both (ht : Tags P a i j) : P.both (labels a) :=
  ⟨ht.hl ▸ inside a i.1,ht.hr ▸ inside a j.1⟩

omit [Fintype T] in
theorem Tags.diff (ht : Tags P a i j) : i.1 ≠ j.1 :=
  fun h => P.ne (ht.hl.symm.trans ((congrArg a h).trans ht.hr))

omit [Fintype T] in
theorem Tags.hidden (ht : Tags P a i j) (k : Cell h T) :
    gone P a k ↔ k = i ∨ k = j := by
  constructor
  · intro hk
    cases h : kind P a k with
    | plain => exact (gone_fixed hk h).elim
    | assist A =>
      have hu : A = labels a := by simpa [gone,h] using hk
      exact ((assist_iff.mp h).2.1.2 (hu.symm ▸ ht.both)).elim
    | tag =>
      rcases (tag_iff.mp h).2 with hl|hr
      · exact Or.inl (tag_same h ht.l (hl.trans ht.hl.symm))
      exact Or.inr (tag_same h ht.r (hr.trans ht.hr.symm))
  rintro (rfl|rfl) <;> simp [gone,ht.l,ht.r,ht.both]

theorem Tags.reduced (hg : Tags P a i j) (he : Match P o f ℓ M a x y)
    (ht : ∀ i, ¬gone P a i → digit x i = digit y i) (r : Cell h T) :
    (M.m r:ℤ) ∣
    ((signal P o f ℓ a x r i + signal P o f ℓ a x r j) -
      (signal P o f ℓ a y r i + signal P o f ℓ a y r j)) := by
  let d (k : Cell h T) := signal P o f ℓ a x r k - signal P o f ℓ a y r k
  have hne : i ≠ j := fun h => hg.diff (congrArg Prod.fst h)
  have hh := he.rest ht r (fun k => (if k = i then d i else 0) + (if k = j then d j else 0))
    (by
      intro k hk
      rcases (hg.hidden k).mp hk with rfl|rfl <;> simp [d,hne,hne.symm])
    (by
      intro k hk
      rw [hg.hidden,not_or] at hk
      simp [hk.1,hk.2])
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,d] at hh
  convert hh using 1
  ring

end
end Postage.Signed
end

-- === Conjectures.PostageLogs ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {n p : ℕ}

/-- Taking a discrete logarithm in the first coordinate gives a unique
ordered pair at every nonzero difference of the two coordinates. -/
def Distinguish (p : ℕ) (ℓ : Fin n → ℤ) :=
  ∀ x y u v : Fin n, x ≠ y →
    ((p-1:ℕ):ℤ) ∣ (ℓ x - ℓ y) - (ℓ u - ℓ v) →
    (p:ℤ) ∣ ((x.val:ℤ) - y.val) - ((u.val:ℤ) - v.val) → x = u ∧ y = v

theorem exponents (hp : p.Prime) (hn : n < p) : ∃ ℓ : Fin n → ℤ, Distinguish p ℓ := by
  let _ : Fact p.Prime := ⟨hp⟩
  let a : Fin n → ZMod p := fun x => ↑(x.val+1:ℕ)
  have ht (x : Fin n) : (a x).val = x.val+1 := ZMod.val_natCast_of_lt (by omega)
  have ha (x : Fin n) : a x ≠ 0 := by
    intro h
    have hx := ht x
    rw [h,ZMod.val_zero] at hx
    omega
  have hi : Function.Injective a := by
    intro x y h
    exact Fin.ext (Nat.add_right_cancel ((ht x).symm.trans ((congrArg ZMod.val h).trans (ht y))))
  let f (x : Fin n) : (ZMod p)ˣ := Units.mk0 (a x) (ha x)
  obtain ⟨g,hg⟩ := IsCyclic.exists_zpow_surjective (G:=(ZMod p)ˣ)
  choose ℓ he using fun i => hg (f i)
  refine ⟨ℓ,?_⟩
  intro x y u v hxy hlow hprime
  have hu : g ^ (ℓ x + ℓ v) = g ^ (ℓ u + ℓ y) := by
    obtain ⟨b,hb⟩ := hlow
    rw [show ℓ x + ℓ v = ℓ u + ℓ y + ((p-1:ℕ):ℤ)*b by omega,zpow_add,zpow_mul,
      zpow_natCast,← ZMod.card_units p,pow_card_eq_one,one_zpow,mul_one]
  dsimp only at he
  rw [zpow_add,zpow_add,he,he,he,he] at hu
  have hx : a x * a v = a u * a y := congrArg Units.val hu
  have hy : a x - a y = a u - a v := by
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hprime
    simp only [Int.cast_sub,Int.cast_natCast] at hd
    simp only [a,Nat.cast_add,Nat.cast_one]
    linear_combination hd
  have hv : a v = a y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne hxy))
    linear_combination hx - a y * hy
  have hu' : a x = a u := by rw [hv] at hy;exact sub_left_inj.mp hy
  exact ⟨hi hu',hi hv.symm⟩

end
end Postage.Signed
end

-- === Conjectures.PostageSingle ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

variable {M : Moduli (Cell h T)}

omit [Fintype T] in
theorem lone_kind (hb : ¬ P.both (labels a)) (hi : gone P a i) :
    kind P a i = .assist (labels a) := by
  unfold gone at hi
  cases he : kind P a i <;> simp [he,hb] at hi ⊢
  exact hi

omit [Fintype T] in
theorem helper_gone (hb : ¬ P.both (labels a)) (i : Cell h T) :
    gone P a i ↔ i.2 = aux (labels a) := by
  refine ⟨fun h => (assist_iff.mp (lone_kind hb h)).1,?_⟩
  intro h
  have hu : kind P a i = .assist (labels a) :=
    assist_iff.mpr ⟨h,⟨size_labels a,hb⟩,inside _ _⟩
  simp [gone,hu]

omit [Fintype T] in
theorem help_lo (P : Pair T) (o : Fin h) (A : Finset T) (v : T) :
    help P o A v (low o) = if v = P.pivot A then 1 else 0 := by
  have h : ¬panel P o A (low o) := by
    rintro ⟨_,_,_,hx⟩
    simp [side,low] at hx
  unfold low at h
  simp [help,stripe,h,dot,low,side]

omit [Fintype T] in
theorem help_hi (P : Pair T) (o : Fin h) (hw : w ∈ A) (hn : w ≠ P.pivot A) (v : T) :
    help P o A v (side o A w) = if v = P.pivot A ∨ v = w then 1 else 0 := by
  have h : panel P o A (side o A w) := ⟨_,hw,hn,rfl⟩
  unfold side at h
  by_cases hv : v = P.pivot A <;> simp [help,stripe,h,dot,low,side,hv]

theorem Match.one (he : Match P o f ℓ M a x y)
    (ht : ∀ i, ¬gone P a i → digit x i = digit y i) (hi : gone P a i)
    (hr : signal P o f ℓ a x r i - signal P o f ℓ a y r i =
      ((digit x i).val:ℤ) - (digit y i).val)
    (hu : ∀ j, gone P a j → j ≠ i → signal P o f ℓ a x r j = signal P o f ℓ a y r j)
    (hn : n ≤ M.m r) : digit x i = digit y i := by
  let d : ℤ := ((digit x i).val:ℤ) - (digit y i).val
  have hd : (M.m r:ℤ) ∣ d := by
    have hh := he.rest ht r (fun j => if j = i then d else 0)
      (by
        intro j hj
        by_cases hij : j = i
        · subst j
          simpa only [ite_true] using hr
        simp [hu j hj hij,hij])
      (fun j hj => by simp [show j ≠ i from fun hh => hj (hh.symm ▸ hi)])
    simpa using hh
  have ha : |d| < (M.m r:ℤ) := by
    rw [abs_lt]
    unfold d
    constructor <;> omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  apply Fin.ext
  unfold d at hz
  omega

end
end Postage.Signed
end

-- === Conjectures.PostageAlone ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

variable {M : Moduli (Cell h T)}

omit [Fintype T] in
theorem read_assist (hi : kind P a i = .assist A) (x : Word h T n) :
    signal P o f ℓ a x r i = help P o A (a i.1) r * (digit x i).val := by
  change duty P h (a i.1) i.2 = .assist A at hi
  simp [signal,read,hi]

theorem Match.alone (he : Match P o f ℓ M a x y) (hf : Frame o M p D)
    (hn : n < p) (ht : ∀ i, ¬gone P a i → digit x i = digit y i)
    (hb : ¬P.both (labels a)) (i : Cell h T) (hi : gone P a i) :
    digit x i = digit y i := by
  have hz (r : Cell h T) : n ≤ M.m r := le_trans (by omega) (hf.lower r)
  have h₀ (j : Cell h T) (hj : gone P a j) (hp : a j.1 = P.pivot (labels a)) :
      digit x j = digit y j := by
    apply he.one ht hj _ _ (hz (low o))
    · simp only [read_assist (lone_kind hb hj),help_lo,hp,ite_true,one_mul]
    intro k hk hkj
    have hne : a k.1 ≠ P.pivot (labels a) :=
      fun hu => hkj (assist_same (lone_kind hb hk) (lone_kind hb hj) (hu.trans hp.symm))
    simp [read_assist (lone_kind hb hk),help_lo,hne]
  by_cases hp : a i.1 = P.pivot (labels a)
  · exact h₀ i hi hp
  have hh := help_hi P o (inside a i.1) hp
  apply he.one ht hi _ _ (hz (side o (labels a) (a i.1)))
  · simp [read_assist (lone_kind hb hi),hh]
  intro j hj hji
  have hne : a j.1 ≠ a i.1 := fun hu =>
    hji (assist_same (lone_kind hb hj) (lone_kind hb hi) hu)
  by_cases h : a j.1 = P.pivot (labels a)
  · simp only [signal,h₀ j hj h]
  simp [read_assist (lone_kind hb hj),hh,h,hne]

end
end Postage.Signed
end

-- === Conjectures.PostageTranslate ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

variable {M : Moduli (Cell h T)}

def Good (x : Word h T n) := Function.Injective (fun i => x i none)

omit [Fintype T] in
theorem read_tag (hi : kind P a i = .tag) (x : Word h T n) :
    signal P o f ℓ a x r i = dot (low o) r * orient P (a i.1) (ℓ (digit x i)) +
      dot (prime o) r * orient P (a i.1) (digit x i).val := by
  change duty P h (a i.1) i.2 = .tag at hi
  simp [signal,read,hi]

theorem Tags.recovered (hg : Tags P a i j) (he : Match P o f ℓ M a x y)
    (ht : ∀ i, ¬gone P a i → digit x i = digit y i)
    (hf : Frame o M p D) (hd : Distinguish p ℓ) (hx : Good x) :
    digit x i = digit y i ∧ digit x j = digit y j := by
  have hn : digit x i ≠ digit x j := by
    simp only [digit,(tag_iff.mp hg.l).1,(tag_iff.mp hg.r).1]
    exact hx.ne hg.diff
  have hl := hg.reduced he ht (low o)
  have hp := hg.reduced he ht (prime o)
  rw [hf.lo] at hl
  rw [hf.hi] at hp
  apply hd _ _ _ _ hn
  · simpa [read_tag hg.l,read_tag hg.r,orient,hg.hl,hg.hr,dot,low,prime,P.ne.symm,sub_eq_add_neg]
      using hl
  simpa [read_tag hg.l,read_tag hg.r,orient,hg.hl,hg.hr,dot,low,prime,P.ne.symm,sub_eq_add_neg]
    using hp

theorem decode (hs : Safe (fun a => screen P o a f) D H)
    (hf : Frame o M p D) (hn : n+H ≤ p) (hn' : n < p)
    (hd : Distinguish p ℓ) (he : Match P o f ℓ M a x y) (hx : Good x) : x = y := by
  have hv := visible hs hf hn he
  suffices ht : ∀ i, digit x i = digit y i from funext (fun i => funext (fun t => ht (i,t)))
  intro i
  by_cases hi : gone P a i
  · by_cases hb : P.both (labels a)
    · obtain ⟨j,k,hg⟩ := tags hb
      have hu := hg.recovered he hv hf hd hx
      rcases (hg.hidden i).mp hi with rfl|rfl
      · exact hu.1
      exact hu.2
    exact he.alone hf hn' hv hb i hi
  exact hv i hi

end
end Postage.Signed
end

-- === Conjectures.PostageMarks ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

variable {M : Moduli (Cell h T)}

def mark (P : Pair T) (o : Fin h) (f : Data h T) (ℓ : Fin n → ℤ)
    (M : Moduli (Cell h T)) (v : T) (d : Digit T n) :=
  M.pack (fun r => ∑ t, read P o f ℓ v t (d t) r)

theorem mark_sum (a : Fin h ↪ T) (x : Word h T n) :
    (∑ i, mark P o f ℓ M (a i) (x i)) =
      M.pack (fun r => ∑ i, signal P o f ℓ a x r i) := by
  simp only [mark,Moduli.pack,mul_sum]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type,signal,digit]

theorem mark_inj (hs : Safe (fun a => screen P o a f) D H)
    (hf : Frame o M p D) (hn : n+H ≤ p) (hn' : n < p)
    (hd : Distinguish p ℓ) (a : Fin h ↪ T) (hx : Good x)
    (he : (M.volume:ℤ) ∣ (∑ i, mark P o f ℓ M (a i) (x i)) -
      (∑ i, mark P o f ℓ M (a i) (y i))) : x = y := by
  apply decode (a:=a) hs hf hn hn' hd _ hx
  let z : Cell h T → ℤ := fun r => ∑ i, signal P o f ℓ a x r i
  let w : Cell h T → ℤ := fun r => ∑ i, signal P o f ℓ a y r i
  rw [mark_sum,mark_sum] at he
  have h : M.pack z - M.pack w = M.pack (z-w) := by
    simp only [Moduli.pack,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [h] at he
  exact M.unpack _ he

abbrev Tail (T : Type) (n : ℕ) := Option (Finset T × Option T) → Fin n

def attach (x : Fin n) (u : Tail T n) : Digit T n
  | none => x
  | some t => u t

def join (T : Type) (n : ℕ) : Fin n × Tail T n ≃ Digit T n where
  toFun u := attach u.1 u.2
  invFun d := (d none,fun t => d (some t))
  left_inv _ := rfl
  right_inv d := by funext t;cases t <;> rfl

theorem symmetric (P : Pair T) (o : Fin h) (f : Data h T) (ℓ : Fin n → ℤ)
    (M : Moduli (Cell h T)) (x y : Fin n) (u v : Tail T n) :
    mark P o f ℓ M P.l (attach x u) - mark P o f ℓ M P.r (attach y v) =
    mark P o f ℓ M P.l (attach y u) - mark P o f ℓ M P.r (attach x v) := by
  unfold mark Moduli.pack
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hl : duty P h P.l none = .tag := tag_iff.mpr ⟨rfl,Or.inl rfl⟩
  have hr : duty P h P.r none = .tag := tag_iff.mpr ⟨rfl,Or.inr rfl⟩
  simp only [Fintype.sum_option,attach,read,hl,hr,orient,P.ne.symm,ite_true,ite_false]
  ring

end
end Postage.Signed
end

-- === Conjectures.PostageFlip ===
section
namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

open Signed

variable {l r : Place s} {C : Code h T (Digit T n)}

section
omit [Fintype T]

def head (x : Words s (Digit T n)) (v : Place s) := x v none

def flip (l r : Place s) (x : Words s (Digit T n)) : Words s (Digit T n) :=
  fun i => Signed.attach (head x (Equiv.swap l r i)) (fun t => x i (some t))

theorem flip_twice (l r : Place s) : Function.Involutive (flip (n:=n) l r) := by
  intro x
  funext v t
  cases t <;> simp [flip,Signed.attach,head]

theorem flip_left (x : Words s (Digit T n)) :
    head (flip l r x) l = head x r := by simp [flip,Signed.attach,head]

theorem flip_right (x : Words s (Digit T n)) :
    head (flip l r x) r = head x l := by simp [flip,Signed.attach,head]

theorem flip_same (x : Words s (Digit T n)) {v : Place s} (hl : v ≠ l) (hr : v ≠ r) :
    flip l r x v = x v := by
  funext t
  cases t <;> simp [flip,Signed.attach,head,Equiv.swap_apply_of_ne_of_ne hl hr]

def edit (l : Place s) (x : Words s (Digit T n)) (k : Fin n) : Words s (Digit T n) :=
  fun i => Signed.attach (if i = l then k else head x i) (fun t => x i (some t))

theorem restore (h : r ≠ l) {x y : Words s (Digit T n)} {i j : Fin n}
    (hx : head x l = head x r) (hy : head y l = head y r)
    (he : edit l x i = edit l y j) : x = y ∧ i = j := by
  have hh (v : Place s) (hv : v ≠ l) : head x v = head y v := by
    simpa [edit,Signed.attach,hv] using congrFun (congrFun he v) none
  constructor
  · funext v t
    cases t with
    | some t => exact congrFun (congrFun he v) (some t)
    | none =>
      by_cases hl : v = l
      · subst v
        exact hx.trans ((hh r h).trans hy.symm)
      exact hh v hl
  simpa [edit,Signed.attach] using congrFun (congrFun he l) none

end

def sorted (l r : Place s) (n : ℕ) :=
  univ.filter (fun x : Words s (Digit T n) => head x l ≤ head x r)

theorem sorted_bound (hn : 2 ≤ n) (h : r ≠ l) :
    4*(sorted l r n).card ≤ 3*Fintype.card (Words s (Digit T n)) :=
  sort_count (l:=fun x => head x l) (r:=fun x => head x r) hn (flip l r)
    (flip_twice l r) flip_left flip_right (edit l) (fun _ _ _ _ => restore h)

end
end Postage.Joint
end

-- === Conjectures.PostageCompose ===
section
namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

omit [Fintype T]

variable {L : Finset (Words s X)} {K : Finset (Words s Y)}

theorem score_pair (A : Code h T X) (B : Code h T Y)
    (x : Words s (X × Y)) (a : Finset T) :
    score (A.tensor B) x a = score A (fun i => (x i).1) a + (A.q:ℤ)*score B (fun i => (x i).2) a := by
  unfold score
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  unfold term
  split <;> simp [Code.tensor]

def pairs (L : Finset (Words s X)) (K : Finset (Words s Y)) :=
  (L ×ˢ K).map (Code.shuffle _ _ _).toEmbedding

theorem Represents.pair (ha : Represents s A L) (hb : Represents s B K) :
    Represents s (A.tensor B) (pairs L K) := by
  intro x
  obtain ⟨u,hu,z,hz⟩ := ha (fun i => (x i).1)
  obtain ⟨v,hv,w,hw⟩ := hb (fun i => (x i).2)
  refine ⟨fun i => (u i,v i),mem_map.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩,z+A.q*w,?_⟩
  intro a ha
  rw [score_pair,score_pair,add_sub_add_comm,← mul_sub,hz a ha,hw a ha]

theorem tensor_size :
    Fintype.card (Words s (X × Y)) = Fintype.card (Words s X) * Fintype.card (Words s Y) := by
  rw [← Fintype.card_congr (Code.shuffle (Place s) X Y),Fintype.card_prod]

omit [Fintype X] [Fintype Y] in
theorem pairs_size : (pairs L K).card = L.card * K.card := by simp [pairs]

theorem Shrink.left (ha : Shrink s A Q) (B : Code h T Y) : Shrink s (A.tensor B) Q := by
  obtain ⟨L,hl,hu⟩ := ha
  refine ⟨_,hl.pair (trivial s B),?_⟩
  rw [pairs_size,tensor_size,card_univ,← mul_assoc]
  exact Nat.mul_le_mul_right _ hu

theorem Shrink.right (hb : Shrink s B Q) (A : Code h T X) : Shrink s (A.tensor B) Q := by
  obtain ⟨K,hk,hu⟩ := hb
  refine ⟨_,(trivial s A).pair hk,?_⟩
  rw [pairs_size,tensor_size,card_univ,mul_left_comm]
  exact Nat.mul_le_mul_left _ hu

theorem power_cost (n : ℕ) : (n+3)*3^n ≤ 3*4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    nlinarith [Nat.zero_le (n*3^n)]

end
end Postage.Joint
end

-- === Conjectures.PostageAmplify ===
section
namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

omit [Fintype T]

def blank (h : ℕ) (T : Type) : Code h T Unit where
  mark _ _ := 0
  q := 1
  good := univ
  pos := by simp
  size := by simp
  recover _ x y _ _ _ := Subsingleton.elim x y

omit [DecidableEq T] in
theorem blank_dense (h : ℕ) (T : Type) (Q : ℕ) : (blank h T).Dense Q := by
  simp [Code.Dense,blank]

def Possible (h : ℕ) (s : Finset (Finset T)) :=
  ∀ Q, ∃ (X : Type) (_ : Fintype X) (A : Code h T X), A.Dense Q ∧ Save s A

theorem Possible.iterate (hp : Possible h s) (n Q : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (A : Code h T X) (L : Finset (Words s X)),
      A.Dense Q ∧ Represents s A L ∧ 4^n*L.card ≤ 3^n*Fintype.card (Words s X) := by
  induction n generalizing Q with
  | zero => exact ⟨Unit,_,blank h T,univ,blank_dense _ _ _,trivial _ _,by simp⟩
  | succ n ih =>
    obtain ⟨X,fx,A,L,hA,hl,hu⟩ := ih (3*Q+2)
    obtain ⟨Y,fy,B,hB,K,hk,hv⟩ := hp (3*Q+2)
    refine ⟨X×Y,_,A.tensor B,pairs L K,Code.dense _ _ hA hB,hl.pair hk,?_⟩
    rw [pairs_size,tensor_size,pow_succ,pow_succ,mul_mul_mul_comm,
      mul_mul_mul_comm (3^n)]
    exact Nat.mul_le_mul hu hv

theorem Possible.shrink (hp : Possible h s) (Q R : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (A : Code h T X), A.Dense Q ∧ Shrink s A R := by
  obtain ⟨X,fx,A,L,hA,hl,hu⟩ := hp.iterate (3*R) Q
  refine ⟨X,fx,A,hA,L,hl,?_⟩
  let n := 3*R
  have hc : R*3^n ≤ 4^n := by
    have he := power_cost n
    dsimp only [n] at he ⊢
    nlinarith [Nat.zero_le (3^(3*R))]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < 3) n)
  rw [← mul_assoc,mul_comm (3^n) R]
  exact (Nat.mul_le_mul_right _ hc).trans hu

theorem combine (H : Finset (Finset (Finset T))) (hp : ∀ s ∈ H, Possible h s)
    (Q R : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (A : Code h T X),
      A.Dense Q ∧ ∀ s ∈ H, Shrink s A R := by
  induction H using Finset.induction_on generalizing Q with
  | empty => exact ⟨Unit,_,blank h T,blank_dense _ _ _,by simp⟩
  | @insert s H _ ih =>
    obtain ⟨X,fx,A,hA,ha⟩ := (hp s (mem_insert_self _ _)).shrink (3*Q+2) R
    obtain ⟨Y,fy,B,hB,hb⟩ := ih (fun t ht => hp _ (mem_insert_of_mem ht)) (3*Q+2)
    refine ⟨X×Y,_,A.tensor B,Code.dense _ _ hA hB,fun t ht => ?_⟩
    rcases mem_insert.mp ht with rfl|ht
    · exact ha.left B
    exact (hb t ht).right A

end
end Postage.Joint
end

-- === Conjectures.PostageProgression ===
section
namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

def Dirichlet :=
  ∀ n q a : ℕ, q ≠ 0 → a.Coprime q → ∃ p > n, p.Prime ∧ p ≡ a [MOD q]

theorem shifted_prime (hd : Dirichlet) (hD : 0 < D) (h₂ : 2 ∣ D)
    (f : I → ℕ) (n : ℕ) :
    ∃ p > n, p.Prime ∧ D ∣ p-1 ∧ ∀ i, Nat.Coprime (p-1) (p+f i*D) := by
  let C := ∏ i, (1 + f i*D)
  have hc : 0 < C := prod_pos (fun _ _ => by omega)
  have he : Nat.Coprime D C :=
    Nat.coprime_prod_right_iff.mpr fun i _ =>
      (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder he 1 2
  have ht : Nat.Coprime a (D*C) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one,ha.gcd_eq,
      Nat.coprime_iff_gcd_eq_one,hb.gcd_eq]
    exact ⟨Nat.coprime_one_left _,he.of_dvd_left h₂⟩
  obtain ⟨p,hp,hq,hr⟩ := hd n (D*C) a (mul_pos hD hc).ne' ht
  have hu := (hr.of_dvd (dvd_mul_right D C)).trans ha
  have hv := (hr.of_dvd (dvd_mul_left C D)).trans hb
  have h₁ := hq.pos
  have hw : p-1 ≡ 1 [MOD C] := Nat.ModEq.sub_right h₁ (by decide : 1 ≤ 2) hv
  have hx : Nat.Coprime (p-1) C := by
    rw [Nat.coprime_iff_gcd_eq_one,hw.gcd_eq]
    exact Nat.coprime_one_left _
  refine ⟨p,hp,hq,hu.symm.dvd',fun i => ?_⟩
  rw [show p + f i * D = (p-1) + (1 + f i * D) by omega,Nat.coprime_self_add_right]
  exact (Nat.coprime_prod_right_iff.mp hx) i (mem_univ i)

def numbering (o : I) [DecidableEq I] (i : I) := if i = o then 0 else idx I i + 1

theorem numbering_inj [DecidableEq I] (o : I) : Function.Injective (numbering o) := by
  intro i j he
  unfold numbering at he
  split at he <;> split at he <;> first | grind | exact idx_inj _ (Nat.succ.inj he)

theorem numbering_le [DecidableEq I] (o i : I) : numbering o i ≤ Fintype.card I := by
  unfold numbering
  split
  · exact Nat.zero_le _
  exact idx_lt _ _

end
end Postage
end

-- === Conjectures.PostageFrame ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

variable {M : Moduli (Cell h T)}

theorem frames (o : Fin h) (hd : Dirichlet) (hD : 0 < D) (h₂ : 2 ∣ D)
    (hF : (Fintype.card (Cell h T)).factorial ∣ D) (k : ℕ) :
    ∃ p > k, p.Prime ∧ ∃ M : Moduli (Cell h T), Frame o M p D := by
  let b : Cell h T := prime o
  let u := numbering b
  obtain ⟨p,hp,hq,hg,hc⟩ := shifted_prime hd hD h₂ u k
  let N : Moduli (Cell h T) :=
    { m := fun i => p + u i * D
      pos := fun i => (hq.pos.trans_le (Nat.le_add_right _ _))
      cop := by
        intro i j h
        rcases lt_or_gt_of_ne ((numbering_inj b).ne h) with hl|hl
        · exact stride_coprime hl (numbering_le b j) hF hg hq.pos
        exact (stride_coprime hl (numbering_le b i) hF hg hq.pos).symm }
  let M : Moduli (Cell h T) :=
    { m := fun i => if i = low o then p-1 else N.m i
      pos := fun i => by
        split
        · exact Nat.sub_pos_of_lt hq.one_lt
        exact N.pos i
      cop := by
        intro i j h
        by_cases hi : i = low o
        · have hj : j ≠ low o := fun e => h (hi.trans e.symm)
          simp only [hi,hj,ite_true,ite_false]
          exact hc j
        by_cases hj : j = low o
        · simp only [hi,hj,ite_true,ite_false]
          exact (hc i).symm
        simp only [hi,hj,ite_false]
        exact N.cop h }
  refine ⟨p,hp,hq,M,?_,?_,N,clustered hq.pos hg (numbering_le b) (fun _ => rfl),?_⟩
  · simp [M]
  · simp [M,N,u,numbering,b,low,prime]
  intro r hr
  simp [M,hr]

theorem Frame.size (hf : Frame o M p D) :
    (p-1)^Fintype.card (Cell h T) ≤ M.volume ∧
    M.volume ≤ (p+Fintype.card (Cell h T)*D)^Fintype.card (Cell h T) := by
  have he (x : ℕ) : (∏ _ : Cell h T, x) = x^Fintype.card (Cell h T) := by simp
  rw [← he,← he,Moduli.volume]
  refine ⟨prod_le_prod' (fun r _ => hf.lower r),prod_le_prod' (fun r _ => ?_)⟩
  obtain ⟨N,hn,hh⟩ := hf.grid
  by_cases hr : r = low o
  · rw [hr,hf.lo]
    omega
  rw [hh _ hr]
  exact (hn r).2.1

end
end Postage.Signed
end

-- === Conjectures.PostageUsable ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

variable {M : Moduli (Cell h T)}

open scoped Classical in
def usable (T : Type) [Fintype T] [DecidableEq T] (h n : ℕ) := univ.filter (Good (T:=T) (h:=h) (n:=n))

theorem good_iff : x ∈ usable T h n ↔ Good x := by simp [usable]

theorem tail_size :
    Fintype.card (Digit T n) = n * Fintype.card (Tail T n) := by
  rw [← Fintype.card_congr (join T n),Fintype.card_prod,Fintype.card_fin]

theorem usable_bound :
    Fintype.card (Digit T n)^h ≤ (usable T h n).card +
      h^2 * n^(h-1) * Fintype.card (Tail T n)^h := by
  classical
  let bad := univ.filter (fun x : Word h T n => ¬Good x)
  let s := univ.filter (fun x : Fin h → Fin n => ¬Function.Injective x)
  let d (x : Word h T n) : (Fin h → Fin n) × (Fin h → Tail T n) :=
    (fun i => x i none,fun i t => x i (some t))
  have hi : Function.Injective d := by
    intro f g hfg
    funext i t
    obtain ⟨h0,h1⟩ := Prod.mk.inj hfg
    cases t with
    | none => exact congrFun h0 i
    | some t => exact congrFun (congrFun h1 i) t
  have hs : bad.image d ⊆ s ×ˢ univ := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩,mem_univ _⟩
  have hh := card_le_card hs
  rw [card_image_of_injective _ hi,card_product,card_univ,Fintype.card_fun,Fintype.card_fin] at hh
  have hc : (usable T h n).card + bad.card = Fintype.card (Digit T n)^h := by
    unfold usable bad
    rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fun,Fintype.card_fin]
  refine hc.symm.le.trans (Nat.add_le_add_left (hh.trans (Nat.mul_le_mul_right _ ?_)) _)
  simpa only [Fintype.card_fin] using collision_bound h (Fin n)

theorem plenty {Q : ℕ} (hh : 0 < h) (hn : (Q+1)*h^2 ≤ n) :
    Q*Fintype.card (Digit T n)^h ≤ (Q+1)*(usable T h n).card := by
  have hm := usable_bound (T:=T) (n:=n) (h:=h)
  have hu := Nat.mul_le_mul_left (Q+1) hm
  have hs : (Q+1)*(h^2*n^(h-1)*Fintype.card (Tail T n)^h) ≤ Fintype.card (Digit T n)^h := by
    rw [tail_size,mul_pow,← mul_assoc,← mul_assoc]
    have hb : n^h = n*n^(h-1) := by rw [← pow_succ',Nat.sub_add_cancel hh]
    rw [hb]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn)
  rw [Nat.add_mul,one_mul] at hu
  nlinarith

end
end Postage.Signed
end

-- === Conjectures.PostageBoost ===
section
namespace Postage
open Finset
noncomputable section

open Filter
open scoped Topology
variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {D d Q u v : ℕ} {C L : ℝ}

/-- One fixed basis can be used on an unbounded polynomial sequence of
scales. The integer Q controls the overhead. -/
def Boost (pos : Bool) (h n k Q : ℕ) :=
  ∃ D d : ℕ, 0 < D ∧ 0 < d ∧ ∀ᶠ u in atTop,
    Q * F pos h (n*(scale D d u)^h) ≤ (Q+2*h+4)*k*scale D d u

def inflation (h Q : ℕ) : ℝ := (1 + ((2*h+4:ℕ):ℝ)/Q)*(1 + 1/(Q:ℝ))

theorem inflation_pos (h Q : ℕ) : 0 < inflation h Q := by unfold inflation; positivity

theorem inflation_limit (h : ℕ) :
    Tendsto (fun Q : ℕ => (inflation h Q)^h) atTop (𝓝 1) := by
  simpa only [inflation,one_mul,one_pow] using ((small ((2*h+4:ℕ):ℝ)).mul (small 1)).pow h

theorem convert_bound (hq : 0 < Q) (hf : Q ≤ F pos h n)
    (hk : k ≤ F pos h n+1) (hu : Q * F pos h m ≤ (Q+2*h+4)*k*u) :
    (F pos h m:ℝ) ≤ inflation h Q * F pos h n * u := by
  have hq' : 0 < (Q:ℝ) := by exact_mod_cast hq
  have hk' : (k:ℝ) ≤ (1 + 1/(Q:ℝ)) * F pos h n := by
    have hz : (1:ℝ) ≤ F pos h n / (Q:ℝ) := (one_le_div hq').mpr (by exact_mod_cast hf)
    have hv : (k:ℝ) ≤ F pos h n + (1:ℝ) := by exact_mod_cast hk
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith
  have he : (Q:ℝ) * (1+((2*h+4:ℕ):ℝ)/Q) = (↑(Q+2*h+4:ℕ):ℝ) := by
    rw [add_assoc,Nat.cast_add]
    field_simp
    push_cast
    ring
  apply le_of_mul_le_mul_left _ hq'
  rw [inflation,← mul_assoc,← mul_assoc,← mul_assoc,he,mul_assoc (↑(Q+2*h+4:ℕ):ℝ)]
  calc
    _ ≤ (↑(Q+2*h+4:ℕ):ℝ) * k * u := by exact_mod_cast hu
    _ ≤ _ := by gcongr

theorem via_larger (hh : 0 < h) (hn : 0 < n) (hs : 0 < u)
    (hl : n*u^h ≤ m) (hu : m ≤ n*v^h)
    (hb : (F pos h (n*v^h):ℝ) ≤ inflation h Q * F pos h n * v) :
    ratio pos h m ≤ (inflation h Q)^h * ratio pos h n * ((v:ℝ) / u)^h := by
  have hf : (F pos h m:ℝ) ≤ inflation h Q * F pos h n * v :=
    (Nat.cast_le.mpr (monotone pos hh hu)).trans hb
  have hpos : 0 ≤ inflation h Q := (inflation_pos _ _).le
  have hv : (n:ℝ)*u^h ≤ (m:ℝ) := by exact_mod_cast hl
  calc
    _ ≤ (inflation h Q * F pos h n * v)^h / ((n:ℝ) * u^h) := by
      unfold ratio
      gcongr
    _ = _ := by
      unfold ratio
      rw [mul_pow,mul_pow,div_pow]
      ring

end
end Postage
end

-- === Conjectures.PostageConvergence ===
section
namespace Postage
open Finset
noncomputable section

open Filter
open scoped Topology
variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {D d Q u v : ℕ} {C L : ℝ}

/-- Fill the gaps in the polynomial sequence with the next larger basis. -/
theorem Boost.eventual (hh : 0 < h) (hn : 0 < n) (hq : 0 < Q)
    (hf : Q ≤ F pos h n) (hk : k ≤ F pos h n+1)
    (hb : Boost pos h n k Q) (hL : (inflation h Q)^h * ratio pos h n < L) :
    ∀ᶠ m in atTop, ratio pos h m < L := by
  obtain ⟨D,d,hD,hd,hu⟩ := hb
  have ht := (scale_ratio hD d h).const_mul ((inflation h Q)^h * ratio pos h n)
  rw [mul_one] at ht
  obtain ⟨u,hu⟩ := eventually_atTop.mp
    ((hu.and (ht.eventually (gt_mem_nhds hL))).and (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop (n*(scale D d u)^h)] with m hm
  obtain ⟨v,hv,hl,hr⟩ := next_point hD hd hn hh hm
  obtain ⟨⟨_,hb⟩,hv'⟩ := hu v hv
  have ha := convert_bound hq hf hk (hu (v+1) (by omega)).1.1
  exact (via_larger hh hn (scale_pos hD hv' d) hl hr.le ha).trans_lt hb

theorem eventually_large (pos : Bool) (hh : 0 < h) (Q : ℕ) :
    ∀ᶠ n in atTop, Q ≤ F pos h n := by
  filter_upwards [eventually_ge_atTop (Q^h)] with n hn
  by_contra! h'
  have := (F_lower pos hh n).trans (Nat.pow_le_pow_left h' h)
  omega

def Replicates (pos : Bool) (h : ℕ) :=
  ∀ Q : ℕ, 0 < Q → ∀ᶠ n in atTop, Boost pos h n (F pos h n+1) Q

theorem convergence (hh : 0 < h) (hr : Replicates pos h) :
    ∃ L : ℝ, Tendsto (ratio pos h) atTop (𝓝 L) := by
  refine tendsto_of_no_upcrossings dense_univ ?_
    (isBoundedUnder_of_eventually_le (Eventually.of_forall (ratio_le pos hh)))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (ratio_nonneg pos h)))
  rintro x _ y _ hxy ⟨hx,hy⟩
  have ht := (inflation_limit h).mul_const x
  rw [one_mul] at ht
  obtain ⟨Q,hQ,hq⟩ := ((ht.eventually (gt_mem_nhds hxy)).and (eventually_gt_atTop 0)).exists
  obtain ⟨n,hl,ha,hf,hn⟩ := (hx.and_eventually
    ((hr Q hq).and ((eventually_large pos hh Q).and (eventually_gt_atTop 0)))).exists
  have hlt := (mul_le_mul_of_nonneg_left hl.le (pow_nonneg (inflation_pos h Q).le h)).trans_lt hQ
  exact hy ((ha.eventual hh hn hq hf le_rfl hlt).mono fun _ h => h.not_gt)

end
end Postage
end

-- === Conjectures.PostageRepair ===
section
namespace Postage
open Finset
noncomputable section

variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {P : ℕ} {T : Finset ℕ}

def high (T : Finset ℕ) (P b q : ℕ) :=
  T.biUnion fun i => run (↑(i*P)) b q

def repair (T : Finset ℕ) (P h r : ℕ) :=
  digits r (h-1) ∪ high T P (r^(h-1)) (P / r^(h-1)+1)

theorem high_card {b q : ℕ} : (high T P b q).card ≤ T.card*q := by
  calc
    _ ≤ ∑ _ ∈ T, q := card_biUnion_le.trans (sum_le_sum (fun i _ => run_card _ _ _))
    _ = _ := by simp

theorem repair_allowed (pos : Bool) (T : Finset ℕ) (P h r : ℕ) :
    Allowed pos (repair T P h r) := by
  apply (digits_allowed _ _ _).union
  intro hp i hi
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
  exact run_allowed pos (Int.natCast_nonneg _) _ _ hp i hj

theorem repair_card (hh : 0 < h) (hr : 0 < r) (ht : T.card*P ≤ r^h) :
    (repair T P h r).card ≤ h*r + T.card := by
  let b := r^(h-1)
  have hb : 0 < b := pow_pos hr _
  have hu : T.card * (P/b) ≤ r := by
    apply le_of_mul_le_mul_right _ hb
    calc
      _ = T.card * (P / b * b) := by rw [mul_assoc]
      _ ≤ T.card * P := Nat.mul_le_mul_left _ (Nat.div_mul_le_self P b)
      _ ≤ r^h := ht
      _ = _ := by change r^h = r*r^(h-1);rw [← pow_succ',Nat.sub_add_cancel hh]
  have hl : T.card * (P/b+1) ≤ r+T.card := by rw [Nat.mul_succ];omega
  have he : (h-1)*r+r = h*r := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hh]
  exact (card_union_le _ _).trans ((Nat.add_le_add (digits_card _ _) (high_card.trans hl)).trans
    (by omega))

theorem repair_rep (hh : 0 < h) (hr : 0 < r) (hp : 0 < P) (ht : m/P ∈ T) :
    Rep (repair T P h r) h m := by
  let b := r^(h-1)
  have hb : 0 < b := pow_pos hr _
  have hs : P < b*(P/b+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_lt P hb
    have := Nat.mod_add_div P b
    omega
  have hu : run ↑(m/P*P) b (P/b+1) ⊆ repair T P h r :=
    fun _ hz => mem_union_right _ (mem_biUnion.mpr ⟨_,ht,hz⟩)
  have he := high_digit hb ((Nat.mod_lt m hp).trans hs) hu
    ((digits_cover hr (h-1)).mono subset_union_left le_rfl)
  rw [Nat.sub_add_cancel hh,← Nat.cast_add,Nat.div_add_mod' m P] at he
  exact he

/-- Repair all missed blocks using one common set of lower digits. -/
theorem repair_bound (hh : 0 < h) (hr : 0 < r) (hp : 0 < P) (ht : T.card*P ≤ r^h)
    (ha : Allowed pos A)
    (hc : ∀ m : ℕ, m ≤ n → m/P ∉ T → Rep A h m) :
    F pos h n ≤ A.card + (h*r + T.card) := by
  apply le_trans _ ((card_union_le A (repair T P h r)).trans
    (Nat.add_le_add_left (repair_card hh hr ht) _))
  apply F_le
  refine ⟨ha.union (repair_allowed _ _ _ _ _),?_⟩
  intro i hi
  by_cases hm : i/P ∈ T
  · exact (repair_rep hh hr hp hm).mono (subset_union_right.trans (subset_insert _ _))
  · exact (hc i (by omega) hm).mono (subset_union_left.trans (subset_insert _ _))

end
end Postage
end

-- === Conjectures.PostageAlmost ===
section
namespace Postage
open Finset
noncomputable section

open Filter
open scoped Topology
variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {D d Q u v : ℕ} {C L : ℝ}

variable {b M P t s : ℕ}

/-- Most blocks have already been filled by a family of sets of stamps.
The budget for exceptional blocks is expressed as an h-th power. -/
def Almost (pos : Bool) (h n k Q b l : ℕ) :=
  ∃ (A : Finset ℤ) (T : Finset ℕ) (P : ℕ), Allowed pos A ∧
    Q*A.card ≤ (Q+2)*k*b*l ∧ T.card ≤ (k/Q*b)^h ∧
    l^h ≤ P ∧ P ≤ 2*l^h ∧
    ∀ m : ℕ, m ≤ n*(b*l)^h → m/P ∉ T → Rep A h m

theorem Almost.fill (hh : 0 < h) (hq : 0 < Q) (hk : Q ≤ k)
    (hb : 0 < b) (hl : 0 < u) (hu : (k/Q*b)^h ≤ u)
    (ha : Almost pos h n k Q b u) :
    Q * F pos h (n*(b*u)^h) ≤ (Q+2*h+4)*k*(b*u) := by
  obtain ⟨A,T,P,hA,hA',ht,hp,hp',hc⟩ := ha
  let a := k/Q*b
  have hqk : Q*a ≤ k*b := by
    rw [show a = k/Q*b by rfl,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_div_le k Q)
  have hpos : 0 < a := mul_pos (Nat.div_pos hk hq) hb
  have ht' : T.card*P ≤ (2*a*u)^h := by
    rw [mul_pow,mul_pow]
    calc
      _ ≤ a^h * (2*u^h) := Nat.mul_le_mul ht hp'
      _ ≤ a^h * (2^h*u^h) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow hh.ne' _))
      _ = _ := by ring
  have hf := repair_bound hh (by positivity) ((pow_pos hl h).trans_le hp) ht' hA hc
  have hx : Q*T.card ≤ k*b*u := by
    have h₁ : T.card ≤ a*u := (ht.trans hu).trans (Nat.le_mul_of_pos_left _ hpos)
    exact (Nat.mul_le_mul_left Q h₁).trans
      (by rw [← mul_assoc];exact Nat.mul_le_mul_right u hqk)
  have hz : Q*(h*(2*a*u)) ≤ (2*h)*k*(b*u) := by
    calc
      _ = 2*h*u*(Q*a) := by ring
      _ ≤ 2*h*u*(k*b) := Nat.mul_le_mul_left _ hqk
      _ = _ := by ring
  apply le_trans (Nat.mul_le_mul_left Q hf)
  rw [mul_add,mul_add]
  nlinarith [Nat.zero_le (k*b*u)]

def Near (pos : Bool) (h n k Q : ℕ) :=
  ∃ b D d : ℕ, 0 < b ∧ 0 < D ∧ 0 < d ∧
    ∀ᶠ u in atTop, Almost pos h n k Q b (scale D d u)

theorem Near.boost (hh : 0 < h) (hq : 0 < Q) (hk : Q ≤ k) (ha : Near pos h n k Q) :
    Boost pos h n k Q := by
  obtain ⟨b,D,d,hb,hD,hd,hu⟩ := ha
  refine ⟨b*D,d,mul_pos hb hD,hd,?_⟩
  filter_upwards [hu,eventually_gt_atTop 0,eventually_ge_atTop ((k/Q*b)^h)] with u ha hp hs
  have hl : (k/Q*b)^h ≤ scale D d u :=
    hs.trans ((Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_left _ hD))
  rw [show scale (b*D) d u = b*scale D d u from mul_assoc _ _ _]
  exact ha.fill hh hq hk hb (scale_pos hD hp d) hl

theorem convergence_of_near (hh : 0 < h)
    (ha : ∀ Q : ℕ, 0 < Q → ∀ᶠ n in atTop, Near pos h n (F pos h n + 1) Q) :
    ∃ L : ℝ, Tendsto (ratio pos h) atTop (𝓝 L) := by
  apply convergence hh
  intro Q hq
  filter_upwards [ha Q hq,eventually_large pos hh Q] with n hn hf
  exact hn.boost hh hq (by omega)

end
end Postage
end

-- === Conjectures.PostageBoard ===
section
namespace Postage
open Finset
noncomputable section

open Filter
open scoped Topology
variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {D d Q u v : ℕ} {C L : ℝ}

variable {b M P t s : ℕ}

/-- A bucket assigns each incident vertex a position and a slot.
A missing position marks nonincidence. -/
structure Board (h : ℕ) (V C : Type) where
  mark : V → ℤ
  row : C → V → Option (Fin h)
  slot : C → V → ℕ

variable {V E : Type} {G : Board h V E} {e : Fin h → V} {a : E}

def Fits (G : Board h V E) (a : E) (e : Fin h → V) :=
  (∀ i, G.row a (e i) = some i) ∧ ∀ b ≠ a, ∃ i, G.row b (e i) = none

theorem Fits.inj (hg : Fits G a e) : Function.Injective e := by
  intro i j he
  exact Option.some.inj (by rw [← hg.1 i,he,hg.1])

def Suitable (G : Board h V E) (pos : Bool) (s : ℕ) :=
  (pos = true → ∀ v, 0 ≤ G.mark v) ∧ (∀ a v, G.slot a v < s^h)

/-- A shift of h blocks leaves space for negative rounding errors.
A usable block has all h possible coarse sums in the same bucket. -/
def Good (G : Board h V E) (s m : ℕ) :=
  ∃ a, ∀ z : ℤ, (m:ℤ) - h - h < z → z ≤ (m:ℤ) - h →
    ∀ l : ℕ, l < s^h → ∃ e, Fits G a e ∧ (∀ i, G.slot a (e i) = l) ∧
      (∑ i, G.mark (e i)) = z

def Placed (pos : Bool) (h n k Q : ℕ) :=
  ∃ (V E : Type) (fv : Fintype V) (_ : Fintype E)
    (G : Board h V E) (b s t : ℕ) (T : Finset ℕ),
    0 < b ∧ 0 < s ∧ Q*t ≤ (Q+1)*s ∧ @Fintype.card V fv ≤ k*b*t ∧
    Suitable G pos s ∧ T.card ≤ (k/Q*b)^h ∧
    ∀ m ≤ n*b^h, m ∉ T → Good G s m

def Filled [Fintype V] (G : Board h V E) (pos : Bool) (s Q u : ℕ) :=
  ∃ (A : Finset ℤ) (P : ℕ), Allowed pos A ∧
    (Q+1)*s*A.card ≤ (Q+2)*Fintype.card V*u ∧ u^h ≤ P ∧ P ≤ 2*u^h ∧
    ∀ m : ℕ, Good G s (m/P) → Rep A h m

def Lifts (h : ℕ) :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {pos : Bool} {s : ℕ} (G : Board h V E),
    0 < s → Suitable G pos s → ∀ Q : ℕ, ∃ D d : ℕ, 0 < D ∧ 0 < d ∧
    ∀ᶠ t in atTop, Filled G pos s Q (scale D d t)

end
end Postage
end

-- === Conjectures.PostageSlack ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

open Filter
open scoped Topology

variable {Q C t R : ℕ}

theorem slack (C d Q : ℕ) :
    ∀ᶠ t : ℕ in atTop, (Q+1)*(t+C)^d ≤ (Q+2)*t^d := by
  have hu := (tendsto_const_nhds (x:=(Q:ℝ)+1)).mul ((small C).pow d)
  rw [one_pow,mul_one] at hu
  filter_upwards [hu.eventually (gt_mem_nhds (show (Q:ℝ)+1 < Q+2 by linarith)),
    eventually_gt_atTop 0] with t ht hp
  have htp : 0 < (t:ℝ) := by exact_mod_cast hp
  have he : (t:ℝ)+C = (1+(C:ℝ)/t)*t := by rw [add_mul,one_mul,div_mul_cancel₀ _ htp.ne']
  have hh : ((Q:ℝ)+1)*((t:ℝ)+C)^d ≤ ((Q:ℝ)+2)*(t:ℝ)^d := by
    rw [he,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht.le (pow_nonneg htp.le _)
  exact_mod_cast hh

theorem gap (hh : 2 ≤ h) (t : ℕ) : t^h + t ≤ (t+1)^h := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [show n+2 = n+1+1 by rfl,pow_succ,pow_succ (t+1),mul_add,mul_one]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
    ((Nat.le_succ t).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))

theorem inflate (hh : 0 < h) (t C : ℕ) : t^h + C ≤ (t+C)^h := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hh
  rw [pow_succ,pow_succ (t+C),mul_add]
  apply Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))
  by_cases hc : C = 0
  · simp [hc]
  exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)

theorem cap (hu : 0 < u) :
    (s*(u+1))^h ≤ 2^h*((s*u)^h+1) := by
  have hh : s*(u+1) ≤ 2*(s*u) := by
    rw [mul_add,mul_one,two_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hu) _
  refine (Nat.pow_le_pow_left hh _).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_succ _)

end
end Postage.Lift
end

-- === Conjectures.PostageSpecial ===
section
namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

variable {x y : Word h T n}

variable {M : Moduli (Cell h T)}

open Filter

theorem size_eq : Fintype.card (Digit T n)^h = n^Fintype.card (Cell h T) := by
  unfold Digit Cell
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    ← pow_mul,mul_comm]

def code (hs : Safe (fun a => screen P o a f) D H)
    (hf : Frame o M p D) (hn : n+H ≤ p) (hn' : n < p)
    (hp : 0 < n) (hd : Distinguish p ℓ) : Code h T (Digit T n) where
  q := M.volume
  mark := mark P o f ℓ M
  good := usable T h n
  pos := by unfold Digit;rw [Fintype.card_fun,Fintype.card_fin]; exact pow_pos hp _
  size := by rw [size_eq]; exact (Nat.pow_le_pow_left (by omega) _).trans hf.size.1
  recover := fun a _ _ hx _ he => mark_inj hs hf hn hn' hd a (good_iff.mp hx) he

theorem dense_cost {Q g m u : ℕ}
    (hm : (3*Q+2)*m ≤ (3*Q+2+1)*u) (hu : (3*Q+2)*u ≤ (3*Q+2+1)*g) :
    Q*m ≤ (Q+1)*g := by
  let R := 3*Q+2
  have hn : 0 < R^2 := pow_pos (by dsimp [R];omega) _
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = Q * (R*(R*m)) := by ring
    _ ≤ Q * (R*((R+1)*u)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
    _ = Q*(R+1)*(R*u) := by ring
    _ ≤ Q*(R+1)*((R+1)*g) := Nat.mul_le_mul_left _ hu
    _ = Q*(R+1)^2*g := by ring
    _ ≤ (Q+1)*R^2*g := Nat.mul_le_mul_right g (Code.cost Q)
    _ = _ := by ring

theorem special (P : Pair T) (hh : 0 < h) (hd : Dirichlet) (Q : ℕ) :
    ∃ (n : ℕ) (A : Code h T (Digit T n)), 2 ≤ n ∧ A.Dense Q ∧
    ∀ (x y : Fin n) (u v : Tail T n),
      A.mark P.l (attach x u) - A.mark P.r (attach y v) =
      A.mark P.l (attach y u) - A.mark P.r (attach x v) := by
  let o : Fin h := ⟨0,hh⟩
  obtain ⟨f,D,H,hs⟩ := free P o
  let R := 3*Q+2
  let C := Fintype.card (Cell h T)
  obtain ⟨b,hb⟩ := eventually_atTop.1 (Lift.slack (H+1+C*D) C (R-1))
  obtain ⟨p,hp,hprime,M,hf⟩ := frames (T:=T) o hd hs.1 hs.2.1 hs.2.2.1
    (b + (R+1)*h^2 + H+2)
  let n := p-(H+1)
  have he : p = n+(H+1) := by dsimp [n];omega
  have hn : 2 ≤ n := by omega
  obtain ⟨ℓ,hl⟩ := exponents hprime (show n < p by omega)
  let A := code hs hf (by omega : n+H ≤ p) (by omega) (by omega) hl
  refine ⟨n,A,hn,?_,symmetric _ _ _ _ _⟩
  apply dense_cost (u:=Fintype.card (Digit T n)^h) _ (plenty hh (show (R+1)*h^2 ≤ n by omega))
  rw [size_eq]
  have hv := hb n (by omega)
  apply le_trans (Nat.mul_le_mul_left R hf.size.2)
  change R*(p+C*D)^C ≤ (R+1)*n^C
  rw [show p+C*D = n+(H+1+C*D) by omega]
  rw [show R-1+1 = R by dsimp [R],show R-1+2 = R+1 by dsimp [R]] at hv
  exact hv

end
end Postage.Signed
end

-- === Conjectures.PostageDuo ===
section
namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

open Signed

variable {l r : Place s} {C : Code h T (Digit T n)}

theorem score_change {x y : Words s (Digit T n)} (C : Code h T (Digit T n))
    (hv : l.val ∈ a) (he : ∀ z : Place s, z.val ∈ a → z ≠ l → x z = y z) :
    score C x a - score C y a = C.mark l.val (x l) - C.mark l.val (y l) := by
  unfold score
  rw [← sum_sub_distrib,sum_eq_single_of_mem l.val hv]
  · simp [term,l.property]
  intro v ha hne
  by_cases h : v ∈ pool s
  · have ht := he ⟨v,h⟩ ha (fun hh => hne (congrArg Subtype.val hh))
    simp [term,h,ht]
  simp [term,h]

theorem flip_equal (hl : l.val ∈ a) (hr : r.val ∈ b)
    (hu : l.val ∉ b) (hv : r.val ∉ a)
    (hs : ∀ (x y : Fin n) (u v : Tail T n),
      C.mark l.val (Signed.attach x u) - C.mark r.val (Signed.attach y v) =
      C.mark l.val (Signed.attach y u) - C.mark r.val (Signed.attach x v))
    (x : Words s (Digit T n)) :
    score C x a - score C (flip l r x) a = score C x b - score C (flip l r x) b := by
  rw [score_change C hl (fun z hz he =>
    (flip_same (l:=l) (r:=r) x he (fun h => hv (h ▸ hz))).symm)]
  rw [score_change C hr (fun z hz he =>
    (flip_same (l:=l) (r:=r) x (fun h => hu (h ▸ hz)) he).symm)]
  have ha : x l = Signed.attach (head x l) (fun t => x l (some t)) := by
    funext t
    cases t <;> rfl
  have hb : x r = Signed.attach (head x r) (fun t => x r (some t)) := by
    funext t
    cases t <;> rfl
  simp only [flip,Equiv.swap_apply_left,Equiv.swap_apply_right]
  have hh := hs (head x l) (head x r) (fun t => x l (some t)) (fun t => x r (some t))
  rw [← ha,← hb] at hh
  omega

theorem two (hd : Dirichlet) (hh : 0 < h) (hp : Pattern h s) (hc : s.card = 2) :
    Possible h s := by
  obtain ⟨a,b,hab,hs⟩ := card_eq_two.mp hc
  have ha : a ∈ s := by simp [hs]
  have hb : b ∈ s := by simp [hs]
  obtain ⟨u,hu⟩ := hp.present _ ha
  obtain ⟨v,hv⟩ := hp.present _ hb
  have hu' : u ∉ b := fun h => hab (hp.unique ha hb hu h)
  have hv' : v ∉ a := fun h => hab (hp.unique ha hb h hv)
  have hne : u ≠ v := fun h => hv' (h ▸ hu)
  let l : Place s := ⟨u,member ha hu⟩
  let r : Place s := ⟨v,member hb hv⟩
  intro Q
  obtain ⟨n,C,hn,hC,he⟩ := Signed.special (T:=T) ⟨u,v,hne⟩ hh hd Q
  have hrl : r ≠ l := fun h => hne (congrArg Subtype.val h.symm)
  refine ⟨_,_,C,hC,sorted l r n,?_,sorted_bound hn hrl⟩
  intro x
  rcases le_total (head x l) (head x r) with h|h
  · exact ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,0,fun _ _ => sub_self _⟩
  refine ⟨flip l r x,mem_filter.mpr ⟨mem_univ _,by rwa [flip_left,flip_right]⟩,
    score C x b - score C (flip l r x) b,?_⟩
  intro t ht
  rw [hs,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact flip_equal (l:=l) (r:=r) hu hv hu' hv' he x
  rfl

end
end Postage.Joint
end

-- === Conjectures.PostageWide ===
section
namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

omit [Fintype T]

omit [DecidableEq T] in
theorem Pattern.deficit (hp : Pattern h s) : ∑ a ∈ s, (h - a.card) = h := by
  calc
    _ = s.card*h - h*(s.card-1) := by
      have hs : ∑ a ∈ s, (h-a.card+a.card) = s.card*h := by
        rw [sum_congr rfl (fun i hi => Nat.sub_add_cancel (hp.small i hi).le),sum_const,nsmul_eq_mul,Nat.cast_id]
      rw [sum_add_distrib,hp.size] at hs
      omega
    _ = h := by
      have ht : s.card-1+1 = s.card := by have := hp.many;omega
      have he := congrArg (· * h) ht
      rw [add_mul,one_mul,mul_comm (s.card-1)] at he
      omega

theorem Pattern.large (hp : Pattern h s) (hm : 3 ≤ s.card)
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) : h < a.card + b.card := by
  have hu : b ∈ s.erase a := mem_erase.mpr ⟨hne.symm,hb⟩
  have hs := hp.deficit
  rw [← add_sum_erase _ _ ha,← add_sum_erase _ _ hu] at hs
  have ht : 0 < ∑ u ∈ (s.erase a).erase b, (h-u.card) := by
    apply sum_pos
    · intro i hi
      exact Nat.sub_pos_of_lt (hp.small i (mem_erase.mp (mem_erase.mp hi).2).2)
    rw [← card_pos,card_erase_of_mem hu,card_erase_of_mem ha]
    omega
  omega

theorem Pattern.only (hp : Pattern h s) (hm : 3 ≤ s.card)
    {L : Finset T} (hc : L.card = h) (ha : a ∈ s) (hb : b ∈ s)
    (hu : a ⊆ L) (hv : b ⊆ L) : a = b := by
  by_contra hn
  have he := card_le_card (union_subset hu hv)
  rw [card_union_of_disjoint (show Disjoint a b from hp.disjoint ha hb hn),hc] at he
  exact (hp.large hm ha hb hn).not_ge he

theorem Pattern.constant (hp : Pattern h s) (hm : 3 ≤ s.card)
    {L : Finset T} (hc : L.card = h) (f : T → ℤ) :
    ∃ c : ℤ, ∀ a ∈ s, a ⊆ L → ∑ v ∈ a, f v = c := by
  by_cases hh : ∃ a ∈ s, a ⊆ L
  · obtain ⟨b,hb,hu⟩ := hh
    exact ⟨_,fun a ha hv => congrArg (fun t : Finset T => ∑ v ∈ t, f v)
      (hp.only hm hc ha hb hv hu)⟩
  exact ⟨0,fun a ha hu => (hh ⟨a,ha,hu⟩).elim⟩

end
end Postage.Joint
end

-- === Conjectures.PostageBalance ===
section
namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

omit [Fintype T]

def Selection (s : Finset (Finset T)) (pick : Finset T → T) :=
  ∀ a ∈ s, pick a ∈ a

def adjust (s : Finset (Finset T)) (pick : Finset T → T) (c : ℤ) (f : T → ℤ) (v : T) :=
  f v + ∑ a ∈ s, if pick a = v then c - ∑ w ∈ a, f w else 0

theorem selection (hp : Pattern h s) (L : Finset T) :
    ∃ pick, Selection s pick ∧ ∀ a ∈ s, pick a ∈ L → a ⊆ L := by
  obtain ⟨u,_⟩ := hp.some
  have hh (a : Finset T) : ∃ v, a ∈ s → v ∈ a ∧ (v ∈ L → a ⊆ L) := by
    by_cases ha : a ∈ s
    · by_cases hl : a ⊆ L
      · obtain ⟨v,hv⟩ := hp.present a ha
        exact ⟨v,fun _ => ⟨hv,fun _ => hl⟩⟩
      obtain ⟨v,hv,hv'⟩ := not_subset.mp hl
      exact ⟨v,fun _ => ⟨hv,fun x => (hv' x).elim⟩⟩
    exact ⟨u,fun h => (ha h).elim⟩
  choose g hg using hh
  exact ⟨g,fun a ha => (hg _ ha).1,fun a ha => (hg _ ha).2⟩

theorem adjust_eq (hp : Pattern h s) {pick : Finset T → T} (hs : Selection s pick)
    (c : ℤ) (f : T → ℤ) (ha : a ∈ s) : ∑ v ∈ a, adjust s pick c f v = c := by
  rw [show (∑ v ∈ a, adjust s pick c f v) = (∑ v ∈ a, f v) +
      ∑ v ∈ a, ∑ b ∈ s, if pick b = v then c - ∑ w ∈ b, f w else 0 by
      simp only [adjust,sum_add_distrib],sum_comm (s:=a) (t:=s),sum_eq_single_of_mem a ha]
  · simp [hs _ ha]
  intro b hb hne
  have hn : pick b ∉ a := fun h => hne (hp.unique hb ha (hs _ hb) h)
  simp [hn]

theorem extend_const (hp : Pattern h s) (hm : 3 ≤ s.card)
    {L : Finset T} (hc : L.card = h) (f : T → ℤ) :
    ∃ (c : ℤ) (g : T → ℤ), (∀ a ∈ s, ∑ v ∈ a, g v = c) ∧ ∀ v ∈ L, g v = f v := by
  obtain ⟨c,hc⟩ := hp.constant hm hc f
  obtain ⟨pick,hs,hp'⟩ := selection hp L
  refine ⟨c,adjust s pick c f,fun a ha => adjust_eq hp hs _ _ ha,?_⟩
  intro v hv
  unfold adjust
  rw [add_eq_left]
  apply sum_eq_zero
  intro a ha
  split
  · rename_i he
    exact sub_eq_zero.mpr (hc a ha (hp' a ha (he.symm ▸ hv))).symm
  rfl

end
end Postage.Joint
end

-- === Conjectures.PostageColumns ===
section
namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

abbrev Cols (h : ℕ) (T : Type) := Fin h → T → ℤ

def minor (W : Cols h T) (u : Fin h ↪ T) : Fin h → Fin h → ℤ :=
  fun i j => W i (u j)

def Equal (s : Finset (Finset T)) (W : Cols h T) :=
  ∃ c : Fin h → ℤ, ∀ i, ∀ a ∈ s, ∑ v ∈ a, W i v = c i

def form (pick : Finset T → T) (f : Fin h × Option T → ℤ) (s : Finset (Finset T)) :
    Cols h T := fun i => adjust s pick (f (i,none)) (fun v => f (i,some v))

omit [Fintype T] in
theorem adjust_keep (s : Finset (Finset T)) (pick : Finset T → T)
    (c : ℤ) (f : T → ℤ) (he : ∀ a ∈ s, ∑ v ∈ a, f v = c) :
    adjust s pick c f = f := by
  funext v
  have h (a : Finset T) (ha : a ∈ s) :
      (if pick a = v then c - ∑ w ∈ a, f w else 0) = 0 := by simp [he a ha]
  rw [adjust,sum_eq_zero h,add_zero]

omit [Fintype T] in
theorem form_poly (pick : Finset T → T) (s : Finset (Finset T)) (i : Fin h) (v : T) :
    Poly (fun f => form pick f s i v) := by
  unfold form adjust
  apply (Poly.var (i,some v)).add
  apply Poly.sum
  intro a
  dsimp only
  by_cases h : pick a = v
  · simp only [h,ite_true]
    exact (Poly.var (i,none)).sub (Poly.sum a (fun w f => f (i,some w))
      (fun w => Poly.var _))
  simp only [h,ite_false]
  exact Poly.const _

omit [Fintype T] in
theorem form_test (hp : Pattern h s) (hm : 3 ≤ s.card) (pick : Finset T → T)
    (u : Fin h ↪ T) :
    ∃ f, Function.Injective (ran (minor (form pick f s) u)) := by
  let L := univ.image u
  have hl : L.card = h := by
    dsimp only [L]
    rw [card_image_of_injective _ u.injective,card_univ,Fintype.card_fin]
  choose c g he hh using fun i => extend_const hp hm hl (fun v => if u i = v then 1 else 0)
  let f : Fin h × Option T → ℤ := fun x => x.2.elim (c x.1) (g x.1)
  have eq (i : Fin h) : form pick f s i = g i := adjust_keep s pick _ _ (he i)
  have hv (x : Fin h → ℝ) : ran (minor (form pick f s) u) x = x := by
    funext i
    have h (j : Fin h) : g i (u j) = if u i = u j then 1 else 0 :=
      hh i (u j) (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
    simp [ran,minor,eq,h,u.injective.eq_iff]
  exact ⟨f,fun x y h => by rw [hv,hv] at h;exact h⟩

theorem columns (hp : Pattern h s) (hm : 3 ≤ s.card) :
    ∃ W : Cols h T, Equal s W ∧ ∀ a, Regular (minor W a) := by
  obtain ⟨pick,hp',_⟩ := selection hp ∅
  obtain ⟨f,hf⟩ := specialize
    (F:=fun (u : Fin h ↪ T) f => minor (form pick f s) u) rfl
    (fun u i j => form_poly pick s i (u j)) (form_test hp hm pick)
  exact ⟨form pick f s,⟨fun i => f (i,none),fun i a ha => adjust_eq hp hp' _ _ ha⟩,hf⟩

end
end Postage.Joint
end

-- === Conjectures.PostageWeight ===
section
namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

variable {W : Cols h T} {M : Moduli (Fin h)} {p D H : ℕ}

def weight (M : Moduli (Fin h)) (W : Cols h T) (v : T) :=
  M.pack (fun i => W i v)

omit [Fintype T] [DecidableEq T] in
theorem weight_sum (M : Moduli (Fin h)) (W : Cols h T) (u : Fin h ↪ T) (x : Fin h → ℤ) :
    (∑ i, weight M W (u i)*x i) = M.pack (act (minor W u) x) := by
  simp only [weight,Moduli.pack,act,minor,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

omit [Fintype T] [DecidableEq T] in
theorem weight_eq (hw : Equal s W) (M : Moduli (Fin h)) :
    ∃ c : ℤ, ∀ a ∈ s, ∑ v ∈ a, weight M W v = c := by
  obtain ⟨c,hc⟩ := hw
  refine ⟨M.pack c,fun a ha => ?_⟩
  simp only [weight,Moduli.pack]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,hc i a ha]

omit [Fintype T] [DecidableEq T] in
theorem expand (M : Moduli (Fin h)) (W : Cols h T) (u : Fin h ↪ T)
    (x y : Fin h → ℤ) :
    (∑ i, weight M W (u i)*x i) - (∑ i, weight M W (u i)*y i) =
    M.pack (act (minor W u) x - act (minor W u) y) := by
  rw [weight_sum,weight_sum]
  simp only [Moduli.pack,Pi.sub_apply,mul_sub,sum_sub_distrib]

def linear (hs : Safe (minor W) D H) (hc : Cluster M p D)
    (hu : 0 < n) (hn : n+H ≤ p) (he : n^h ≤ M.volume) : Code h T (Fin n) where
  q := M.volume
  mark v k := weight M W v * k.val
  good := univ
  pos := by rwa [Fintype.card_fin]
  size := by rwa [Fintype.card_fin]
  recover := by
    intro a x y _ _ ht
    rw [expand] at ht
    have hh := hs.solve hc hn a (x:=fun i => (x i).val) (y:=fun i => (y i).val)
      (fun i => tight.nat (x i).isLt (y i).isLt) (M.unpack _ ht)
    exact funext fun i => Fin.ext (Int.ofNat_inj.mp (congrFun hh i))

omit [Fintype T] [DecidableEq T] in
theorem capacity (Q h C H D b : ℕ) (hD : 0 < D) :
    ∃ p > H, D ∣ p-1 ∧ b ≤ p-H ∧ Q*(p+C)^h ≤ (Q+1)*(p-H)^h := by
  obtain ⟨r,hr⟩ := Filter.eventually_atTop.1 (Lift.slack (H+C) h (Q-1))
  let p := (r+b+H)*D+1
  have ht : r+b+H < p := Nat.lt_succ_of_le (Nat.le_mul_of_pos_right _ hD)
  refine ⟨p,by omega,dvd_mul_left _ _,by omega,?_⟩
  by_cases hq : Q = 0
  · simp [hq]
  have hh := hr (p-H) (by omega)
  rwa [show Q-1+1 = Q by omega,show Q-1+2=Q+1 by omega,
    show p-H+(H+C) = p+C by omega] at hh

end
end Postage.Joint
end

-- === Conjectures.PostageZero ===
section
namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

omit [Fintype T]

def zeroes (s : Finset (Finset T)) (n : ℕ) :=
  univ.filter (fun x : Words s (Fin n) => ∃ i, (x i).val = 0)

theorem zeroes_bound :
    (zeroes s n).card * n ≤ Fintype.card (Place s) * Fintype.card (Words s (Fin n)) := by
  let L := zeroes s n
  have hh (x : ↥L) : ∃ i, (x.val i).val = 0 := (mem_filter.mp x.property).2
  choose a ha using hh
  let f (z : ↥L × Fin n) : Place s × Words s (Fin n) :=
    (a z.1, Function.update z.1.val (a z.1) z.2)
  have hi : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    obtain ⟨hp,hu⟩ := Prod.mk.inj he
    change a x = a y at hp
    change Function.update x.val (a x) i = Function.update y.val (a y) j at hu
    rw [← hp] at hu
    apply Prod.ext
    · apply Subtype.ext
      funext k
      by_cases h : k = a x
      · subst k
        exact Fin.ext ((ha x).trans (by rw [hp,ha]))
      simpa [Function.update_of_ne h] using congrFun hu k
    simpa using congrFun hu (a x)
  simpa using Fintype.card_le_of_injective f hi

theorem reduced (hp : Pattern h s) (x : Words s (Fin n)) :
    ∃ y ∈ zeroes s n, ∃ d : ℤ, ∀ i, ((x i).val:ℤ) - (y i).val = d := by
  have he : Nonempty (Place s) := hp.some.to_subtype
  obtain ⟨k,_,hk⟩ := exists_min_image univ (fun i => (x i).val) univ_nonempty
  let y : Words s (Fin n) := fun i => ⟨(x i).val-(x k).val,
    (Nat.sub_le _ _).trans_lt (x i).isLt⟩
  refine ⟨y,mem_filter.mpr ⟨mem_univ _,k,Nat.sub_self _⟩,(x k).val,?_⟩
  intro i
  have := hk i (mem_univ i)
  dsimp [y]
  omega

theorem zeroes_rep (hp : Pattern h s) {A : Code h T (Fin n)} {w : T → ℤ} {c : ℤ}
    (hh : ∀ a ∈ s, ∑ v ∈ a, w v = c) (he : ∀ v i, A.mark v i = w v*i.val) :
    Represents s A (zeroes s n) := by
  intro x
  obtain ⟨y,hy,d,hd⟩ := reduced hp x
  refine ⟨y,hy,d*c,fun a ha => ?_⟩
  rw [score,score,← sum_sub_distrib,← hh _ ha,mul_sum]
  apply sum_congr rfl
  intro v hv
  have h := member ha hv
  simp only [term,h,dite_true,he,← mul_sub,hd]
  ring

end
end Postage.Joint
end

-- === Conjectures.PostageJoint ===
section
namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

variable {W : Cols h T} {M : Moduli (Fin h)} {p D H : ℕ}

theorem three (hp : Pattern h s) (hm : 3 ≤ s.card) : Possible h s := by
  intro Q
  obtain ⟨W,he,hw⟩ := columns hp hm
  obtain ⟨D,H,hs⟩ := guard hw
  obtain ⟨p,hp',hd,hb,hv⟩ :=
    capacity Q h (h*D) H D (4*Fintype.card (Place s)) hs.1
  have hp₁ : 0 < p := Nat.zero_lt_of_lt hp'
  have hf : (Fintype.card (Fin h)).factorial ∣ D := hs.2.2.1
  let M := grid (Fin h) p D hp₁ hd hf
  let n := p-H
  have hn : 0 < n := Nat.sub_pos_of_lt hp'
  have hc : Cluster M p D := clustered hp₁ hd (fun i => (idx_lt _ i).le) (fun _ => rfl)
  have hz := grid_size (Fin h) hp₁ hd hf
  simp only [Fintype.card_fin] at hz
  have ht : n^h ≤ M.volume := (Nat.pow_le_pow_left (Nat.sub_le p H) _).trans hz.1
  let A := linear hs hc hn (Nat.sub_add_cancel hp'.le).le ht
  obtain ⟨c,hh⟩ := weight_eq he M
  refine ⟨_,_,A,?_,zeroes s n,zeroes_rep hp hh (fun v i => rfl),?_⟩
  · change Q*M.volume ≤ (Q+1)*(univ : Finset (Fin h → Fin n)).card
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ hz.2).trans hv
  have hle := zeroes_bound (s:=s) (n:=n)
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    _ ≤ 4 * (Fintype.card (Place s) * Fintype.card (Words s (Fin n))) :=
      by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hle
    _ ≤ n * Fintype.card (Words s (Fin n)) := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hb
    _ ≤ 3 * Fintype.card (Words s (Fin n)) * n := by
      rw [mul_comm n, mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by decide)

/-- Near-perfect decoding and simultaneous difference savings for every
disjoint family of outside labels, with all parameters fixed in advance. -/
theorem joint (hd : Dirichlet) (hh : 0 < h) (T : Type) [Fintype T] [DecidableEq T]
    (Q R : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (A : Code h T X),
      A.Dense Q ∧ ∀ s : Finset (Finset T), Pattern h s → Shrink s A R := by
  classical
  let H := univ.filter (Pattern (T:=T) h)
  have he (s : Finset (Finset T)) (hs : s ∈ H) : Possible h s := by
    have hp := (mem_filter.mp hs).2
    rcases (hp.many.eq_or_lt) with e|e
    · exact two hd hh hp e.symm
    exact three hp e
  obtain ⟨X,fx,A,ha,hb⟩ := combine H he Q R
  exact ⟨X,fx,A,ha,fun s h => hb s (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end
end Postage.Joint
end

-- === Conjectures.PostageReplace ===
section
namespace Postage.Low
open Finset
noncomputable section

open Joint

variable {h n B H D p : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {W : Cols h T} {M : Moduli (Fin h)} {a : Fin h ↪ T} {i j : Fin h}

def replace (W : Cols h T) (a : Fin h ↪ T) (j : Fin h) : Fin h → Fin h → ℤ :=
  fun i k => if k = j then 1 else W i (a k)

def family (h : ℕ) (T : Type) (u : (Fin h ↪ T) × Option (Fin h)) (f : Fin h × T → ℤ) :=
  match u.2 with
  | none => minor (Function.curry f) u.1
  | some j => replace (Function.curry f) u.1 j

omit [Fintype T] [DecidableEq T] in
theorem polynomial (u : (Fin h ↪ T) × Option (Fin h)) (i k : Fin h) :
    Poly (fun f => family h T u f i k) := by
  rcases u with ⟨a,_|j⟩
  · exact Poly.var (i,a k)
  by_cases hk : k = j
  · simp only [family,replace,hk,ite_true]
    exact Poly.const _
  simp only [family,replace,hk,ite_false]
  exact Poly.var (i,a k)

def identity (a : Fin h ↪ T) (x : Fin h × T) : ℤ := if x.2 = a x.1 then 1 else 0

omit [Fintype T] in
theorem read_id (a : Fin h ↪ T) (x : Fin h → ℝ) :
    ran (family h T (a,none) (identity a)) x = x := by
  funext j
  simp [ran,family,minor,Function.curry,identity,a.injective.eq_iff]

omit [Fintype T] in
theorem read_one (a : Fin h ↪ T) (j : Fin h) (x : Fin h → ℝ) (i : Fin h) :
    ran (family h T (a,some j) (identity a)) x i =
      x j + (if i = j then 0 else x i) := by
  have he (k : Fin h) :
      (family h T (a,some j) (identity a) i k:ℝ) * x k =
      (if k = j then x k else 0) + (if k = i then (if i = j then 0 else x k) else 0) := by
    by_cases h₁ : k = j <;> by_cases h₂ : k = i <;>
      simp [family,replace,Function.curry,identity,a.injective.eq_iff,h₁,h₂] <;> grind
  rw [ran,sum_congr rfl (fun k _ => he k)]
  simp [sum_add_distrib]

omit [Fintype T] in
theorem witness (u : (Fin h ↪ T) × Option (Fin h)) :
    ∃ f, Function.Injective (ran (family h T u f)) := by
  refine ⟨identity u.1,?_⟩
  rcases u with ⟨a,_|j⟩
  · intro x y h
    simpa only [read_id] using h
  intro x y h
  have hj : x j = y j := by simpa [read_one] using congrFun h j
  funext i
  by_cases he : i = j
  · exact he.symm ▸ hj
  simpa [read_one,he,hj] using congrFun h i

theorem prepared (h : ℕ) (T : Type) [Fintype T] [DecidableEq T] :
    ∃ (W : Cols h T) (D H : ℕ), Safe (minor W) D H ∧ ∀ a j, Regular (replace W a j) := by
  obtain ⟨f,hf⟩ := specialize (F:=family h T) rfl polynomial witness
  obtain ⟨D,H,hs⟩ := guard (F:=minor (Function.curry f)) (fun a => hf (a,none))
  exact ⟨_,D,H,hs,fun a j => hf (a,some j)⟩

end
end Postage.Low
end

-- === Conjectures.PostageShiftVector ===
section
namespace Postage.Low
open Finset
noncomputable section

open Joint

variable {h n B H D p : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {W : Cols h T} {M : Moduli (Fin h)} {a : Fin h ↪ T} {i j : Fin h}

variable {z : Fin h → ℤ}

omit [Fintype T] [DecidableEq T] in
theorem nonzero (hr : Regular (replace W a j)) (hd : 0 < D)
    (hz : ∀ i, act (minor W a) z i = D) : z j ≠ 0 := by
  intro hj
  obtain ⟨U,d,hi⟩ := hr
  let w := Function.update z j (-(D:ℤ))
  have hw : act (replace W a j) w = 0 := by
    funext i
    have hh : ∀ k ∈ univ.erase j, replace W a j i k * w k = minor W a i k * z k := by
      intro k hk
      simp [replace,w,minor,(mem_erase.mp hk).1]
    have hu := hz i
    rw [act,← add_sum_erase _ _ (mem_univ j),hj,mul_zero,zero_add] at hu
    rw [act,← add_sum_erase _ _ (mem_univ j),sum_congr rfl hh,hu]
    simp [replace,w]
  have hx : ran (replace W a j) (re w) = ran (replace W a j) (0 : Fin h → ℝ) := by
    rw [ran_int,hw]
    ext k
    simp [re,ran]
  have ht := congrFun (hi.injective hx) j
  simp [re,w] at ht
  omega

omit [DecidableEq T] in
theorem vectors (hs : Safe (minor W) D H) (hr : ∀ a j, Regular (replace W a j)) :
    ∃ K : ℕ, ∀ a : Fin h ↪ T, ∃ z : Fin h → ℤ, (∀ i, act (minor W a) z i = D) ∧
      (∀ j, z j ≠ 0) ∧ ∀ j, (z j).natAbs ≤ K := by
  have ex (a : Fin h ↪ T) : ∃ z, ∀ i, act (minor W a) z i = (D:ℤ) := by
    obtain ⟨U,d,hi,hd,_⟩ := hs.2.2.2 a
    obtain ⟨x,hx⟩ := hi.integral (fun _ => (D:ℤ)) (fun _ => by exact_mod_cast hd)
    rw [ran_int] at hx
    exact ⟨x,fun i => Int.cast_injective (α:=ℝ) (congrFun hx i)⟩
  choose z hz using ex
  refine ⟨∑ a : Fin h ↪ T, ∑ i, (z a i).natAbs,fun a =>
    ⟨z a,hz a,fun j => nonzero (hr a j) hs.1 (hz a),fun j => ?_⟩⟩
  exact (single_le_sum (f:=fun i => (z a i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (single_le_sum (f:=fun a => ∑ i, (z a i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ a))

omit [Fintype T] [DecidableEq T] in
theorem adjust (hz : ∀ i, act (minor W a) z i = (D:ℤ)) (x : Fin h → ℤ)
    (δ : ℤ) (i : Fin h) :
    act (minor W a) (fun j => x j + δ*z j) i =
      act (minor W a) x i + δ*D := by
  rw [← hz i]
  simp only [act,mul_add,sum_add_distrib,mul_sum,mul_left_comm δ]

end
end Postage.Low
end

-- === Conjectures.PostageDilate ===
section
namespace Postage.Low
open Finset
noncomputable section

open Joint

variable {h n B H D p : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {W : Cols h T} {M : Moduli (Fin h)} {a : Fin h ↪ T} {i j : Fin h}

theorem unit (hc : Cluster M p D) : IsCoprime (M.volume:ℤ) (M.pack (fun _ => D)) := by
  rw [Moduli.volume,Nat.cast_prod]
  apply IsCoprime.prod_left
  intro i _
  obtain ⟨b,hb⟩ := (hc i).2.2
  have hd : IsCoprime (M.m i:ℤ) (D:ℤ) := by
    exact ⟨1,-b,by linarith⟩
  obtain ⟨k,hk⟩ := M.isolate i (fun _ => D)
  rw [show M.pack (fun _ => D) = (M.co i:ℤ)*D + M.m i*k by linarith]
  exact ((M.unit i).mul_right hd).add_mul_left_right _

theorem dilation (hc : Cluster M p D) :
    ∃ u : ℤ, ∀ x δ : ℤ, u*x ≡ δ [ZMOD (M.volume:ℤ)] →
      (M.volume:ℤ) ∣ x - δ * M.pack (fun _ => D) := by
  obtain ⟨b,u,hu⟩ := unit hc
  refine ⟨u,fun x δ he => ?_⟩
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp he
  exact ⟨b*x-k*M.pack (fun _ => D),by
    linear_combination -x * hu - M.pack (fun _ => D) * hk⟩

omit [Fintype T] [DecidableEq T] in
theorem shift_dvd {δ : ℤ} {x y z : Fin h → ℤ}
    (hz : ∀ i, act (minor W a) z i = D)
    (he : (M.volume:ℤ) ∣ (∑ i, weight M W (a i)*x i) - (∑ i, weight M W (a i)*y i) -
      δ * M.pack (fun _ => D)) (i : Fin h) :
    (M.m i:ℤ) ∣ act (minor W a) x i -
      act (minor W a) (fun j => y j + δ*z j) i := by
  rw [expand] at he
  have h : (M.volume:ℤ) ∣ M.pack
      (fun j => act (minor W a) x j - (act (minor W a) y j + δ*D)) := by
    simp only [Moduli.pack,mul_sum,← sum_sub_distrib,Pi.sub_apply] at he
    unfold Moduli.pack
    convert he using 1
    exact sum_congr rfl fun _ _ => by ring
  rw [adjust hz y δ i]
  exact M.unpack _ h i

end
end Postage.Low
end

-- === Conjectures.PostageTile ===
section
namespace Postage.Low
open Finset
noncomputable section

open Joint

variable {h n B H D p : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {W : Cols h T} {M : Moduli (Fin h)} {a : Fin h ↪ T} {i j : Fin h}

/-- The low digit separates words at a fixed set of main labels when
their sums are close and one auxiliary label agrees. -/
structure Tile (h : ℕ) (T : Type) (n B : ℕ) where
  q : ℕ
  mark : T → Fin n → ℤ
  pos : 0 < n
  lower : n^h ≤ q
  separate : ∀ (a : Fin h ↪ T) (x y : Fin h → Fin n) (δ : ℤ),
    δ.natAbs ≤ B →
    ((∑ i, mark (a i) (x i)) - (∑ i, mark (a i) (y i))) ≡ δ [ZMOD (q:ℤ)] →
    (δ = 0 ∨ ∃ j, x j = y j) → x = y ∧ δ = 0

omit [Fintype T] [DecidableEq T] in
theorem positive (A : Tile h T n B) : 0 < A.q := (pow_pos A.pos _).trans_le A.lower

variable {K : ℕ} {δ : ℤ} {x y : Fin h → Fin n}

theorem interval {z : ℤ} (hk : z.natAbs ≤ K) (hd : δ.natAbs ≤ B) (x y : Fin n) :
    tight (n+B*K) x.val ((y.val:ℤ)+δ*z) := by
  have hb : (δ*z).natAbs ≤ B*K := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hd hk
  unfold tight
  omega

omit [Fintype T] [DecidableEq T] in
theorem apart (hs : Safe (minor W) D H) (hc : Cluster M p D)
    (hn : n+B*K+H ≤ p) {z : Fin h → ℤ}
    (hz : ∀ i, act (minor W a) z i = D) (hu : ∀ j, z j ≠ 0)
    (hk : ∀ j, (z j).natAbs ≤ K) (hd : δ.natAbs ≤ B)
    (he : (M.volume:ℤ) ∣ ((∑ i, weight M W (a i)*(x i).val) -
      (∑ i, weight M W (a i)*(y i).val)) - δ * M.pack (fun _ => D))
    (hδ : δ = 0 ∨ ∃ j, x j = y j) : x = y ∧ δ = 0 := by
  have hh := hs.solve hc hn a
    (x:=fun j => (x j).val) (y:=fun j => (y j).val + δ*z j)
    (fun j => interval (hk j) hd _ _) (shift_dvd hz he)
  have h0 : δ = 0 := by
    rcases hδ with h|⟨j,hj⟩
    · exact h
    have ht := congrFun hh j
    have ho : δ*z j = 0 := by simpa [hj] using ht.symm
    exact (mul_eq_zero.mp ho).resolve_right (hu j)
  refine ⟨?_,h0⟩
  funext j
  apply Fin.ext
  simpa [h0] using congrFun hh j

end
end Postage.Low
end

-- === Conjectures.PostageTiles ===
section
namespace Postage.Low
open Finset
noncomputable section

open Joint

variable {h n B H D p : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {W : Cols h T} {M : Moduli (Fin h)} {a : Fin h ↪ T} {i j : Fin h}

theorem tiles (T : Type) [Fintype T] [DecidableEq T] (h B Q R : ℕ) :
    ∃ (n : ℕ) (A : Tile h T n B), R ≤ n ∧ Q*A.q ≤ (Q+1)*n^h := by
  obtain ⟨W,D,H,hs,hr⟩ := prepared h T
  obtain ⟨K,hK⟩ := vectors hs hr
  obtain ⟨p,hp,hd,hb,hv⟩ := capacity Q h (h*D) (B*K+H) D R hs.1
  have hp₁ : 0 < p := by omega
  have hf : (Fintype.card (Fin h)).factorial ∣ D := hs.2.2.1
  let M := grid (Fin h) p D hp₁ hd hf
  let n := p-(B*K+H)
  have hn : 0 < n := Nat.sub_pos_of_lt hp
  have hc : Cluster M p D := clustered hp₁ hd (fun i => (idx_lt _ i).le) (fun _ => rfl)
  have hz := grid_size (Fin h) hp₁ hd hf
  simp only [Fintype.card_fin] at hz
  have ht : n^h ≤ M.volume := (Nat.pow_le_pow_left (Nat.sub_le p _) _).trans hz.1
  obtain ⟨u,hu⟩ := dilation hc
  refine ⟨n,⟨M.volume,fun v i => u * (weight M W v * i.val),hn,ht,?_⟩,
    hb,(Nat.mul_le_mul_left _ hz.2).trans hv⟩
  intro a x y δ hδ he hh
  obtain ⟨z,hz,ha,hk⟩ := hK a
  rw [← mul_sum,← mul_sum,← mul_sub] at he
  exact apart hs hc (by dsimp [n];omega : n+B*K+H ≤ p) hz ha hk hδ (hu _ _ he) hh

end
end Postage.Low
end

-- === Conjectures.PostageStage ===
section
namespace Postage.Place
open Finset
noncomputable section


structure Stage (pos : Bool) (h n m : ℕ) (S T X : Type) [Fintype S] [Fintype X] where
  P : Plan pos h n S T
  M : Low.Tile h T m n
  A : Code h (T × Fin m) X

namespace Stage

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


instance lowNZ : NeZero G.M.q := ⟨(Low.positive G.M).ne'⟩
instance highNZ : NeZero G.A.q := ⟨G.A.positive.ne'⟩

def V := G.M.q * G.A.q
def U := (n+h) * G.V
def b (_G : Stage pos h n m S T X) := m * Fintype.card X
def L := m^h * G.A.good.card

abbrev LowDigit := ZMod G.M.q
abbrev HighDigit := ZMod G.A.q
abbrev Digit := G.LowDigit × G.HighDigit
abbrev Ω := (T → G.LowDigit) × (T × Fin m → G.HighDigit)
abbrev Row := (Fin h → Fin m) × ↥G.A.good
abbrev Edge := S × G.Row

def aux (u : S) (y : Fin h → Fin m) : Fin h ↪ T × Fin m where
  toFun i := (G.P.team u i,y i)
  inj' _ _ he := (G.P.team u).injective (congrArg Prod.fst he)

def lab (e : G.Edge) := G.aux e.1 e.2.1
def vertex (e : G.Edge) (i : Fin h) := (G.lab e i,e.2.2.val i)

theorem vertex_inj (e : G.Edge) : Function.Injective (G.vertex e) :=
  fun _ _ h => (G.lab e).injective (congrArg Prod.fst h)

theorem neV : 0 < G.V := mul_pos (Low.positive G.M) G.A.positive
theorem posb : 0 < G.b := mul_pos G.M.pos G.A.pos

theorem L_le : G.L ≤ G.b^h := by
  unfold L b
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ G.A.count

theorem b_le : G.b^h ≤ G.V := by
  unfold V b
  rw [mul_pow]
  exact Nat.mul_le_mul G.M.lower G.A.size

theorem cardEdge : Fintype.card G.Edge = Fintype.card S * G.L := by
  simp [Edge,Row,L]

theorem cardDigit : Fintype.card G.Digit = G.V := by
  simp [V,Digit,LowDigit,HighDigit,ZMod.card]

end Stage

end
end Postage.Place
end

-- === Conjectures.PostageCoordinates ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)

def fine (d : G.Digit) := d.1.val + G.M.q * d.2.val

def digit (ω : G.Ω) (v : (T × Fin m) × X) : G.Digit :=
  ((G.M.mark v.1.1 v.1.2 : G.LowDigit) + ω.1 v.1.1,
    (G.A.mark v.1 v.2 : G.HighDigit) + ω.2 v.1)

def mark (ω : G.Ω) (v : (T × Fin m) × X) : ℤ :=
  G.P.mark v.1.1 * G.V + G.fine (G.digit ω v)

def points (ω : G.Ω) (e : G.Edge) (i : Fin h) := G.digit ω (G.vertex e i)

def total (u : S) (z : Fin h → G.Digit) := G.P.score u * G.V + ∑ i, G.fine (z i)

def value (ω : G.Ω) (e : G.Edge) := G.total e.1 (G.points ω e)
def bucket (ω : G.Ω) (e : G.Edge) := G.value ω e / n

theorem fine_lt (d : G.Digit) : G.fine d < G.V := by
  calc
    _ < G.M.q + G.M.q * d.2.val := Nat.add_lt_add_right d.1.val_lt _
    _ = G.M.q * (d.2.val+1) := by ring
    _ ≤ G.V := Nat.mul_le_mul_left _ d.2.val_lt

theorem fine_inj : Function.Injective G.fine := by
  intro x y hxy
  unfold fine at hxy
  have hx := x.1.val_lt
  have hy := y.1.val_lt
  have he : x.2.val = y.2.val := by
    rcases lt_trichotomy x.2.val y.2.val with h|h|h
    · have hu := Nat.mul_le_mul_left G.M.q h
      rw [Nat.mul_succ] at hu
      omega
    · exact h
    have hu := Nat.mul_le_mul_left G.M.q h
    rw [Nat.mul_succ] at hu
    omega
  rw [he] at hxy
  exact Prod.ext (ZMod.val_injective _ (by omega)) (ZMod.val_injective _ he)

theorem nonneg (hp : pos = true) (ω : G.Ω) (v : (T × Fin m) × X) :
    0 ≤ G.mark ω v :=
  add_nonneg (mul_nonneg (G.P.allowed hp _) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)

theorem sum_mark (ω : G.Ω) (e : G.Edge) :
    ∑ i, G.mark ω (G.vertex e i) = (G.value ω e : ℤ) := by
  unfold mark
  rw [sum_add_distrib, ← sum_mul]
  change (∑ i, G.P.mark (G.P.team e.1 i)) * _ + _ = _
  rw [G.P.value]
  simp only [value,total,points,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]

theorem below (ω : G.Ω) (e : G.Edge) : G.value ω e < G.U := by
  unfold value total U
  rw [add_mul]
  have hm := sum_max fun i => (G.fine_lt (G.points ω e i)).le
  rw [Fintype.card_fin] at hm
  exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (G.P.below _) G.neV) hm

end
end Postage.Place.Stage
end

-- === Conjectures.PostageResidues ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def base (u : S) (y : Fin h → Fin m) : ℤ := ∑ i, G.M.mark (G.P.team u i) (y i)
def lowSum (τ : T → G.LowDigit) (u : S) (y : Fin h → Fin m) :=
  (G.base u y : G.LowDigit) + ∑ i, τ (G.P.team u i)

theorem low (ω : G.Ω) (e : G.Edge) :
    (G.value ω e : G.LowDigit) = G.lowSum ω.1 e.1 e.2.1 := by
  simp [lowSum,base,value,total,fine,V,points,digit,vertex,sum_add_distrib]
  rfl

theorem difference (ω : G.Ω) (u : S) (x y : G.Row) :
    ((G.base u x.1 - G.base u y.1 : ℤ) : G.LowDigit) =
      ((G.value ω (u,x) : ℤ) - (G.value ω (u,y) : ℤ) : ℤ) := by
  simp only [Int.cast_sub, Int.cast_natCast, low,lowSum,add_sub_add_right_eq_sub]

theorem separate (ω : G.Ω) (u : S) (x y : G.Row)
    (hl : ((G.value ω (u,x) : ℤ) - (G.value ω (u,y) : ℤ)).natAbs ≤ n)
    (hh : G.value ω (u,x) = G.value ω (u,y) ∨ ∃ i, x.1 i = y.1 i) :
    x.1 = y.1 ∧ G.value ω (u,x) = G.value ω (u,y) := by
  have hd := (ZMod.intCast_eq_intCast_iff _ _ G.M.q).mp (G.difference ω u x y)
  have hc := G.M.separate (G.P.team u) x.1 y.1 _ hl hd
    (hh.imp_left fun he => by rw [he,sub_self])
  exact ⟨hc.1,Int.ofNat_inj.mp (sub_eq_zero.mp hc.2)⟩

def upper (e : G.Edge) := ∑ i, G.A.mark (G.lab e i) (e.2.2.val i)
def topSum (ω : G.Ω) (e : G.Edge) := ∑ i, (G.points ω e i).2.val

theorem top (ω : G.Ω) (e : G.Edge) :
    (G.topSum ω e : G.HighDigit) = (G.upper e : G.HighDigit) +
      ∑ i, ω.2 (G.lab e i) := by
  simp [topSum,points,digit,vertex,upper,sum_add_distrib]

end
end Postage.Place.Stage
end

-- === Conjectures.PostageDecodeRow ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


theorem top_eq (ω : G.Ω) (u : S) (d : Fin h → Fin m) (x y : ↥G.A.good)
    (he : G.value ω (u,d,x) = G.value ω (u,d,y)) :
    G.topSum ω (u,d,x) = G.topSum ω (u,d,y) := by
  simp only [value,total,fine,sum_add_distrib,← mul_sum,add_right_inj] at he
  change _ + G.M.q * G.topSum ω (u,d,x) = _ + G.M.q * G.topSum ω (u,d,y) at he
  exact Nat.eq_of_mul_eq_mul_left (Low.positive G.M) (Nat.add_left_cancel he)

theorem high_eq (ω : G.Ω) (u : S) (d : Fin h → Fin m) (x y : ↥G.A.good)
    (he : G.value ω (u,d,x) = G.value ω (u,d,y)) : x = y := by
  have ht := congrArg (Nat.cast : ℕ → G.HighDigit) (G.top_eq ω u d x y he)
  rw [G.top,G.top] at ht
  have hu : (G.upper (u,d,x) : G.HighDigit) = G.upper (u,d,y) :=
    add_right_cancel ht
  apply Subtype.ext
  apply G.A.recover (G.aux u d) _ _ x.property y.property
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub]
  exact sub_eq_zero.mpr hu

theorem row_eq (ω : G.Ω) (u : S) (x y : G.Row) (hd : x.1 = y.1)
    (he : G.value ω (u,x) = G.value ω (u,y)) : x = y := by
  obtain ⟨d,x⟩ := x
  obtain ⟨e,y⟩ := y
  change d = e at hd
  subst e
  exact Prod.ext rfl (G.high_eq ω u d x y he)

theorem row_unique (ω : G.Ω) (u : S) :
    Function.Injective fun x => G.value ω (u,x) := by
  intro x y he
  change G.value ω (u,x) = G.value ω (u,y) at he
  have hc := G.separate ω u x y (by rw [he];simp) (.inl he)
  exact G.row_eq ω u x y hc.1 hc.2

end
end Postage.Place.Stage
end

-- === Conjectures.PostageBuckets ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def Alone (ω : G.Ω) (e : G.Edge) :=
  ∀ f, G.bucket ω f = G.bucket ω e → Meet (G.lab e) (G.lab f) → e = f

theorem remainder (hn : 0 < n) (ω : G.Ω) (e : G.Edge) :
    ∃ r : Fin n, G.value ω e = n * G.bucket ω e + r.val :=
  ⟨⟨G.value ω e % n,Nat.mod_lt _ hn⟩,(Nat.div_add_mod _ _).symm⟩

theorem width (hn : 0 < n) (ω : G.Ω) {e f : G.Edge}
    (he : G.bucket ω e = G.bucket ω f) :
    ((G.value ω e : ℤ) - (G.value ω f : ℤ)).natAbs ≤ n := by
  obtain ⟨i,hi⟩ := G.remainder hn ω e
  obtain ⟨j,hj⟩ := G.remainder hn ω f
  rw [he] at hi
  omega

theorem same_team (hn : 0 < n) (ω : G.Ω) (u : S) (x y : G.Row)
    (hb : G.bucket ω (u,x) = G.bucket ω (u,y))
    (hm : Meet (G.lab (u,x)) (G.lab (u,y))) : x = y := by
  obtain ⟨i,j,he⟩ := hm
  have hij : i = j := (G.P.team u).injective (congrArg Prod.fst he)
  subst j
  have hs := G.separate ω u x y (G.width hn ω hb) (.inr ⟨i,congrArg Prod.snd he⟩)
  exact G.row_eq ω u x y hs.1 hs.2

theorem different (hn : 0 < n) (ω : G.Ω) {e f : G.Edge}
    (he : e ≠ f) (hb : G.bucket ω f = G.bucket ω e)
    (hm : Meet (G.lab e) (G.lab f)) : f.1 ≠ e.1 := by
  obtain ⟨u,x⟩ := e
  obtain ⟨v,y⟩ := f
  intro hv
  change v = u at hv
  subst v
  exact he (Prod.ext rfl (G.same_team hn ω u x y hb.symm hm))

theorem fresh {u v : S} (hu : u ≠ v) :
    ∃ i, ∀ j, G.P.team u i ≠ G.P.team v j := by
  by_contra! ht
  exact hu (G.P.recover _ _ ht)

end
end Postage.Place.Stage
end

-- === Conjectures.PostageNetwork ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


/-- A second bucket that contains all vertices of one edge. -/
structure Net (ω : G.Ω) (e : G.Edge) where
  a : ℕ
  other : a ≠ G.bucket ω e
  F : Fin h → G.Edge
  loc : Fin h → Fin h
  fits : ∀ i, G.bucket ω (F i) = a
  alone : ∀ i, G.Alone ω (F i)
  links : ∀ i, G.vertex e i = G.vertex (F i) (loc i)

def Clean (ω : G.Ω) (e : G.Edge) := G.Alone ω e ∧ ¬Nonempty (G.Net ω e)

theorem not_covered (ω : G.Ω) (e : G.Edge) (he : G.Clean ω e) (a : ℕ)
    (ha : a ≠ G.bucket ω e) :
    ∃ i, ∀ f, G.Clean ω f → G.bucket ω f = a →
      ∀ j, G.vertex e i ≠ G.vertex f j := by
  by_contra! ht
  choose F hF hb j hj using ht
  exact he.2 ⟨⟨a,ha,F,j,hb,fun i => (hF i).1,hj⟩⟩

namespace Net

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  {G : Stage pos h n m S T X} {ω : G.Ω} {e f g : G.Edge}
  (N : G.Net ω e)


def family := univ.image N.F
theorem mem (i : Fin h) : N.F i ∈ N.family := mem_image_of_mem _ (mem_univ _)

theorem same_bucket (hf : f ∈ N.family) : G.bucket ω f = N.a := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hf
  exact N.fits i

theorem isolated (hf : f ∈ N.family) : G.Alone ω f := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hf
  exact N.alone i

theorem distinct (hf : f ∈ N.family) (hg : g ∈ N.family)
    {i j : Fin h} (he : G.lab f i = G.lab g j) : f = g :=
  N.isolated hf _ ((N.same_bucket hg).trans (N.same_bucket hf).symm) ⟨i,j,he⟩

theorem misses (hf : f ∈ N.family) : ∃ i, N.F i ≠ f := by
  by_contra! ht
  have he : ∀ i, ∃ j, G.vertex e i = G.vertex f j :=
    fun i => ⟨N.loc i,by rw [N.links,ht]⟩
  have hv := same_sum (G.vertex_inj e) he (G.mark ω)
  rw [G.sum_mark,G.sum_mark] at hv
  apply N.other
  rw [← N.same_bucket hf,bucket,bucket,Int.ofNat_inj.mp hv]

theorem many (hh : 0 < h) : 2 ≤ N.family.card := by
  let i : Fin h := ⟨0,hh⟩
  obtain ⟨j,hj⟩ := N.misses (N.mem i)
  by_contra! hl
  exact hj (card_le_one.mp (by omega : N.family.card ≤ 1) _ (N.mem j) _ (N.mem i))

end Net

end
end Postage.Place.Stage
end

-- === Conjectures.PostageSlices ===
section
namespace Postage.Place.Stage.Net
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  {G : Stage pos h n m S T X} {ω : G.Ω} {e f g : G.Edge}
  (N : G.Net ω e)


def inside (f : G.Edge) := univ.filter fun i => N.F i = f
def taken (f : G.Edge) := (N.inside f).image N.loc
def outside (f : G.Edge) := univ \ N.taken f
def piece (f : G.Edge) := (N.outside f).map (G.lab f)
def groups := N.family.image N.piece

theorem belonging (hf : f ∈ N.family) : N.piece f ∈ N.groups := mem_image_of_mem _ hf

theorem incident {i : Fin h} (hi : i ∈ N.inside f) :
    G.vertex e i = G.vertex f (N.loc i) := by rw [N.links,(mem_filter.mp hi).2]

theorem loc_inj (f : G.Edge) : Set.InjOn N.loc (N.inside f) := by
  intro i hi j hj he
  apply G.vertex_inj e
  rw [N.incident hi,N.incident hj,he]

theorem piece_size (f : G.Edge) : (N.piece f).card + (N.inside f).card = h := by
  have ht := card_sdiff_add_card_eq_card (subset_univ (N.taken f))
  rw [card_univ,Fintype.card_fin] at ht
  rw [piece,card_map,outside]
  simpa only [taken,card_image_of_injOn (N.loc_inj f)] using ht

theorem piece_nonempty (hf : f ∈ N.family) : (N.piece f).Nonempty := by
  obtain ⟨i,hi⟩ := N.misses hf
  have hn : N.inside f ≠ univ := fun he =>
    hi (mem_filter.mp (show i ∈ N.inside f by rw [he];exact mem_univ _)).2
  have hc := (card_lt_iff_ne_univ _).mpr hn
  rw [Fintype.card_fin] at hc
  have hz := N.piece_size f
  exact card_pos.mp (by omega)

theorem piece_small (hf : f ∈ N.family) : (N.piece f).card < h := by
  have hp : 0 < (N.inside f).card := by
    obtain ⟨i,hi,he⟩ := mem_image.mp hf
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  have hz := N.piece_size f
  omega

theorem avoids (hf : f ∈ N.family) (i : Fin h) : G.lab e i ∉ N.piece f := by
  intro ha
  obtain ⟨j,hj,he⟩ := mem_map.mp ha
  have hv : G.lab f j = G.lab (N.F i) (N.loc i) :=
    he.trans (congrArg Prod.fst (N.links i))
  have hf' := N.distinct hf (N.mem i) hv
  rw [← hf'] at hv
  exact (mem_sdiff.mp hj).2 (mem_image.mpr ⟨i,
    mem_filter.mpr ⟨mem_univ _,hf'.symm⟩,((G.lab f).injective hv).symm⟩)

end
end Postage.Place.Stage.Net
end

-- === Conjectures.PostagePieces ===
section
namespace Postage.Place.Stage.Net
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  {G : Stage pos h n m S T X} {ω : G.Ω} {e f g : G.Edge}
  (N : G.Net ω e)


theorem meet_unique (hf : f ∈ N.family) (hg : g ∈ N.family)
    {a : T × Fin m} (h₁ : a ∈ N.piece f) (h₂ : a ∈ N.piece g) : f = g := by
  obtain ⟨i,_,hi⟩ := mem_map.mp h₁
  obtain ⟨j,_,hj⟩ := mem_map.mp h₂
  exact N.distinct hf hg (hi.trans hj.symm)

theorem piece_inj : Set.InjOn N.piece N.family := by
  intro f hf g hg he
  obtain ⟨a,ha⟩ := N.piece_nonempty hf
  exact N.meet_unique hf hg ha (he ▸ ha)

theorem pairwise : (N.groups : Set (Finset (T × Fin m))).PairwiseDisjoint id := by
  intro a ha b hb hab
  obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
  exact disjoint_left.mpr fun _ h₁ h₂ => hab (congrArg _ (N.meet_unique hf hg h₁ h₂))

theorem inside_sum : ∑ f ∈ N.family, (N.inside f).card = h := by
  simpa only [inside,card_univ,Fintype.card_fin] using
    (card_eq_sum_card_fiberwise (s:=univ) (t:=N.family) (f:=N.F) (fun i _ => N.mem i)).symm

theorem total_size (hh : 0 < h) :
    ∑ a ∈ N.groups, a.card = h * (N.groups.card-1) := by
  have ht := sum_congr (s₁:=N.family) rfl (fun f _ => N.piece_size f)
  rw [sum_add_distrib,N.inside_sum,sum_const,smul_eq_mul,mul_comm] at ht
  rw [groups,card_image_of_injOn N.piece_inj,sum_image N.piece_inj]
  apply Nat.add_right_cancel (m:=h)
  rw [ht,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by have := N.many hh;omega)]

theorem pattern (hh : 0 < h) : Joint.Pattern h N.groups := by
  refine ⟨?_,N.pairwise,?_,?_,N.total_size hh⟩
  · rw [groups,card_image_of_injOn N.piece_inj]
    exact N.many hh
  · intro a ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
    exact N.piece_nonempty hf
  intro a ha
  obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
  exact N.piece_small hf

theorem outside_pool (i : Fin h) : G.lab e i ∉ Joint.pool N.groups := by
  intro ha
  obtain ⟨a,ha,hv⟩ := mem_biUnion.mp ha
  obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
  exact N.avoids hf i hv

end
end Postage.Place.Stage.Net
end

-- === Conjectures.PostageHigher ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


abbrev Cell := ZMod G.V

def up : G.HighDigit →+ G.Cell where
  toFun x := (↑(G.M.q * x.val) : G.Cell)
  map_zero' := by simp
  map_add' x y := by
    rw [← Nat.cast_add,← mul_add,ZMod.natCast_eq_natCast_iff]
    apply Nat.ModEq.mul_left'
    rw [← ZMod.natCast_eq_natCast_iff]
    simp

theorem up_inj : Function.Injective G.up := by
  intro x y he
  change (↑(G.M.q*x.val) : G.Cell) = ↑(G.M.q*y.val) at he
  rw [ZMod.natCast_eq_natCast_iff,V,Nat.ModEq.mul_left_cancel_iff' (Low.positive G.M).ne',
    ← ZMod.natCast_eq_natCast_iff] at he
  simpa using he

def part (ω : G.Ω) (a : T × Fin m) : G.Cell :=
  ((G.M.mark a.1 a.2 : G.LowDigit) + ω.1 a.1).val + G.up (ω.2 a)

theorem mark_mod (ω : G.Ω) (v : (T × Fin m) × X) :
    (G.mark ω v : G.Cell) = G.part ω v.1 + G.up (G.A.mark v.1 v.2) := by
  have hp (x : G.HighDigit) : (↑(G.M.q*x.val) : G.Cell) = G.up x := rfl
  simp only [mark,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,
    zero_add,fine,Nat.cast_add,hp,digit,part,map_add]
  rw [add_comm (G.up (G.A.mark v.1 v.2)),add_assoc]

theorem value_mod (ω : G.Ω) (f : G.Edge) :
    (G.value ω f : G.Cell) = ∑ i, (G.mark ω (G.vertex f i) : G.Cell) := by
  rw [← Int.cast_sum,G.sum_mark,Int.cast_natCast]

end
end Postage.Place.Stage
end

-- === Conjectures.PostageOutside ===
section
namespace Postage.Place.Stage.Net
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  {G : Stage pos h n m S T X} {ω : G.Ω} {e f g : G.Edge}
  (N : G.Net ω e)


theorem word_exists :
    ∃ x : Joint.Words N.groups X, ∀ f ∈ N.family, ∀ j ∈ N.outside f,
      Joint.term G.A x (G.lab f j) = G.A.mark (G.lab f j) (f.2.2.val j) := by
  have hw (v : Joint.Place N.groups) :
      ∃ y : X, ∀ f ∈ N.family, ∀ j, G.lab f j = v.val → y = f.2.2.val j := by
    obtain ⟨a,ha,hv⟩ := mem_biUnion.mp v.property
    obtain ⟨g,hg,rfl⟩ := mem_image.mp ha
    obtain ⟨i,_,hi⟩ := mem_map.mp hv
    refine ⟨g.2.2.val i,?_⟩
    intro f hf j hj
    have he := hi.trans hj.symm
    have hgf := N.distinct hg hf he
    subst f
    rw [(G.lab g).injective he]
  choose x hx using hw
  refine ⟨x,?_⟩
  intro f hf j hj
  have hv := Joint.member (N.belonging hf) (mem_map_of_mem (G.lab f) hj)
  rw [Joint.term,dif_pos hv,hx _ f hf j rfl]

theorem inside_value (f : G.Edge) :
    (∑ i ∈ N.taken f, (G.mark ω (G.vertex f i) : G.Cell)) =
      ∑ i ∈ N.inside f, (G.mark ω (G.vertex e i) : G.Cell) := by
  rw [taken,sum_image (N.loc_inj _)]
  exact sum_congr rfl fun i hi => by rw [N.incident hi]

theorem split_value (x : Joint.Words N.groups X)
    (hx : ∀ f ∈ N.family, ∀ j ∈ N.outside f,
      Joint.term G.A x (G.lab f j) = G.A.mark (G.lab f j) (f.2.2.val j))
    (hf : f ∈ N.family) :
    (G.value ω f : G.Cell) =
      (∑ i ∈ N.inside f, (G.mark ω (G.vertex e i) : G.Cell)) +
      (∑ v ∈ N.piece f, G.part ω v) + G.up (Joint.score G.A x (N.piece f)) := by
  rw [G.value_mod,← sum_sdiff (subset_univ (N.taken f)),N.inside_value,
    add_comm,add_assoc,Joint.score,Int.cast_sum,map_sum,← sum_add_distrib,piece,sum_map]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [G.mark_mod,hx _ hf _ hj]
  rfl

end
end Postage.Place.Stage.Net
end

-- === Conjectures.PostageScenarios ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


/-- There are finitely many incidence and remainder data, independently of
the choice of the high digit code. -/
abbrev Scenario (h n : ℕ) (B : Type) :=
  Finset (Finset B) × (Finset B → Finset (Fin h) × Fin n)

def Valid (e : G.Edge) (c : Scenario h n (T × Fin m)) :=
  Joint.Pattern h c.1 ∧ ∀ i, G.lab e i ∉ Joint.pool c.1

def entry (e : G.Edge) (ω : G.Ω) (a : Finset (T × Fin m)) (r : Finset (Fin h) × Fin n) :=
  (∑ i ∈ r.1, (G.mark ω (G.vertex e i) : G.Cell)) +
    (∑ v ∈ a, G.part ω v) - (r.2.val : G.Cell)

def Happened (e : G.Edge) (c : Scenario h n (T × Fin m)) (x : Joint.Words c.1 X) (ω : G.Ω) :=
  ∃ z : G.Cell, ∀ a ∈ c.1,
    G.entry e ω a (c.2 a) + G.up (Joint.score G.A x a) = z

def Possible (e : G.Edge) (ω : G.Ω) (c : Scenario h n (T × Fin m)) :=
  G.Valid e c ∧ ∃ x, G.Happened e c x ω

theorem replace_word {e : G.Edge} {c : Scenario h n (T × Fin m)}
    {x y : Joint.Words c.1 X} {ω : G.Ω} {d : ℤ}
    (hx : G.Happened e c x ω)
    (hy : ∀ a ∈ c.1, Joint.score G.A x a - Joint.score G.A y a = d) :
    G.Happened e c y ω := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨z - G.up d,?_⟩
  intro a ha
  rw [← hz a ha,← hy a ha,Int.cast_sub,map_sub,add_sub_assoc,sub_sub_cancel]

end
end Postage.Place.Stage
end

-- === Conjectures.PostageWitness ===
section
namespace Postage.Place.Stage.Net
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  {G : Stage pos h n m S T X} {ω : G.Ω} {e f g : G.Edge}
  (N : G.Net ω e)


include N in
theorem scenario (hh : 0 < h) (hn : 0 < n) :
    ∃ c, G.Possible e ω c := by
  obtain ⟨x,hx⟩ := N.word_exists
  let z := (↑(n*N.a) : G.Cell)
  have hc (a : Finset (T × Fin m)) :
      ∃ r, a ∈ N.groups → G.entry e ω a r + G.up (Joint.score G.A x a) = z := by
    by_cases ha : a ∈ N.groups
    · obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
      obtain ⟨i,hi⟩ := G.remainder hn ω f
      rw [N.same_bucket hf] at hi
      have hv := N.split_value x hx hf
      rw [hi,Nat.cast_add] at hv
      refine ⟨(N.inside f,i),fun _ => ?_⟩
      dsimp only [entry]
      rw [sub_add_eq_add_sub,← hv,add_sub_cancel_right]
    exact ⟨(∅,⟨0,hn⟩),fun h => (ha h).elim⟩
  choose r hr using hc
  exact ⟨(N.groups,r),⟨N.pattern hh,N.outside_pool⟩,x,z,hr⟩

end
end Postage.Place.Stage.Net
end

-- === Conjectures.PostageHighShift ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


variable {G : Stage pos h n m S T X} {e : G.Edge} {c : Scenario h n (T × Fin m)}

theorem entry_add (hv : G.Valid e c) (ω : G.Ω) (τ : T × Fin m → G.HighDigit)
    (ht : ∀ v, v ∉ Joint.pool c.1 → τ v = 0) (a : Finset (T × Fin m)) :
    G.entry e (ω + (0,τ)) a (c.2 a) =
      G.entry e ω a (c.2 a) + G.up (∑ v ∈ a, τ v) := by
  have hm (i : Fin h) :
      G.mark (ω+(0,τ)) (G.vertex e i) = G.mark ω (G.vertex e i) := by
    simp [mark,digit,vertex,ht _ (hv.2 i)]
  have hp (v : T × Fin m) : G.part (ω+(0,τ)) v = G.part ω v + G.up (τ v) := by
    simp [part,add_assoc]
  simp only [entry,hm,hp,sum_add_distrib,map_sum]
  rw [← add_assoc,add_sub_right_comm]

theorem force_word {x : Joint.Words c.1 X} (hv : G.Valid e c)
    (ω : G.Ω) (τ ρ : T × Fin m → G.HighDigit)
    (ht : ∀ v, v ∉ Joint.pool c.1 → τ v = 0)
    (hr : ∀ v, v ∉ Joint.pool c.1 → ρ v = 0)
    (h₁ : G.Happened e c x (ω + (0,τ))) (h₂ : G.Happened e c x (ω + (0,ρ)))
    {a : Finset (T × Fin m)} (ha : a ∈ c.1)
    (ha₁ : ∑ v ∈ a, τ v = 0) (ha₂ : ∑ v ∈ a, ρ v = 0) :
    ∀ b ∈ c.1, (∑ v ∈ b, τ v) = ∑ v ∈ b, ρ v := by
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨w,hw⟩ := h₂
  have he : u = w := by
    rw [← hu _ ha,← hw _ ha,entry_add hv ω τ ht,entry_add hv ω ρ hr,ha₁,ha₂]
  subst w
  intro b hb
  have hh := (hu b hb).trans (hw b hb).symm
  rw [entry_add hv ω τ ht,entry_add hv ω ρ hr] at hh
  exact G.up_inj (add_left_cancel (add_right_cancel hh))

end
end Postage.Place.Stage
end

-- === Conjectures.PostagePulses ===
section
namespace Postage.Place
open Finset
noncomputable section


variable {h : ℕ} {B : Type} [DecidableEq B] {s : Finset (Finset B)} {a : Finset B}

theorem pulses (hp : Joint.Pattern h s) (ha : a ∈ s) (D : Type) [AddCommMonoid D] :
    ∃ τ : (↥(s.erase a) → D) → B → D, ∀ z,
      (∀ v, v ∉ Joint.pool s → τ z v = 0) ∧
      (∑ v ∈ a, τ z v) = 0 ∧
      ∀ b : ↥(s.erase a), (∑ v ∈ b.val, τ z v) = z b := by
  let I := ↥(s.erase a)
  have hm (b : I) : b.val ∈ s := (mem_erase.mp b.property).2
  have hx (b : I) := hp.present _ (hm b)
  choose p h using hx
  have hi : Function.Injective p := by
    intro b c he
    exact Subtype.ext (hp.unique (hm b) (hm c) (h b) (he.symm ▸ h c))
  refine ⟨fun z => Function.extend p z 0,?_⟩
  intro z
  have hz (v : B) (hv : ¬∃ b, p b = v) : Function.extend p z 0 v = 0 :=
    Function.extend_apply' z (0 : B → D) v hv
  refine ⟨?_,?_,?_⟩
  · intro v hv
    apply hz
    rintro ⟨b,rfl⟩
    exact hv (Joint.member (hm b) (h b))
  · apply sum_eq_zero
    intro v hv
    apply hz
    rintro ⟨b,rfl⟩
    exact (mem_erase.mp b.property).1 (hp.unique (hm b) ha (h b) hv)
  intro b
  rw [sum_eq_single_of_mem _ (h b)]
  · exact hi.extend_apply _ _ _
  intro v hv he
  apply hz
  rintro ⟨c,rfl⟩
  have hc : c = b := Subtype.ext (hp.unique (hm c) (hm b) (h c) hv)
  exact he (congrArg p hc)

end
end Postage.Place
end

-- === Conjectures.PostageAverage ===
section
namespace Postage.Place
open Finset
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {p q : I → Prop} {r : J → Prop} {b n m : ℕ}


theorem num_bij (f : I → I) (hf : Function.Bijective f)
    (hp : ∀ i, p (f i) ↔ q i) : num p = num q := by
  have hh := Equiv.sum_comp (Equiv.ofBijective f hf) (fun i => bit (p i))
  simp only [Equiv.ofBijective_apply,hp] at hh
  rw [num_sum,num_sum,hh]

variable [AddGroup I]

theorem average (p : I → Prop) (δ : J → I) :
    num p * Fintype.card J = ∑ i, num (fun j => p (i + δ j)) := by
  refine reindex p _ (fun z => (z.1+δ z.2,z.2)) ?_ (fun _ _ => Iff.rfl)
  apply Finite.injective_iff_bijective.mp
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  obtain ⟨hi,hj⟩ := Prod.mk.inj he
  dsimp at hi hj
  subst j'
  exact Prod.ext (add_right_cancel hi) rfl

theorem shift_bound (δ : J → I)
    (hs : ∀ i j k, p (i + δ j) → p (i + δ k) → j = k) :
    num p * Fintype.card J ≤ Fintype.card I := by
  rw [average p δ]
  simpa using sum_max (b:=1) (fun i => num_one (p:=fun j => p (i+δ j))
    fun j hj k hk => hs i j k hj hk)

theorem shift_num (p : I → Prop) (i : I) :
    num (fun j => p (i+j)) = num p :=
  (num_bij (fun j => i+j) (Equiv.addLeft i).bijective (fun _ => Iff.rfl)).symm

end
end Postage.Place
end

-- === Conjectures.PostageOneWord ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


variable [Fintype T]
  {G : Stage pos h n m S T X} {e : G.Edge} {c : Scenario h n (T × Fin m)}

theorem word_bound (hv : G.Valid e c) (x : Joint.Words c.1 X) :
    num (G.Happened e c x) * G.A.q^(c.1.card-1) ≤ Fintype.card G.Ω := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < c.1.card from lt_of_lt_of_le (by decide) hv.1.many)
  obtain ⟨τ,hτ⟩ := pulses hv.1 ha G.HighDigit
  have hc : Fintype.card (↥(c.1.erase a) → G.HighDigit) = G.A.q^(c.1.card-1) := by
    simp only [Fintype.card_fun,Fintype.card_coe,card_erase_of_mem ha,HighDigit,ZMod.card]
  conv_lhs => rhs; rw [← hc]
  apply shift_bound (fun z => ((0,τ z) : G.Ω))
  intro ω i j hi hj
  have he := force_word hv ω _ _ (hτ i).1 (hτ j).1 hi hj ha (hτ i).2.1 (hτ j).2.1
  funext b
  rw [← (hτ i).2.2 b,← (hτ j).2.2 b]
  exact he _ (mem_erase.mp b.property).2

omit [Fintype T] in
theorem word_space (hv : G.Valid e c) :
    Fintype.card (Joint.Words c.1 X) ≤ G.A.q^(c.1.card-1) := by
  unfold Joint.Words
  rw [Fintype.card_fun,hv.1.card,pow_mul]
  exact Nat.pow_le_pow_left G.A.size _

theorem scenario_bound (hv : G.Valid e c) (hs : Joint.Shrink c.1 G.A k) :
    k * num (fun ω => G.Possible e ω c) ≤ Fintype.card G.Ω := by
  obtain ⟨L,hr,hc⟩ := hs
  have hw (ω : G.Ω) (he : G.Possible e ω c) :
      ∃ y ∈ L, G.Happened e c y ω := by
    obtain ⟨x,hx⟩ := he.2
    obtain ⟨y,hy,z,hz⟩ := hr x
    exact ⟨y,hy,G.replace_word hx hz⟩
  have hu := union_cost L (fun ω y => G.Happened e c y ω) hw
    (fun y _ => by rw [mul_comm];exact word_bound hv y)
  apply Nat.le_of_mul_le_mul_left _ (pow_pos G.A.positive (c.1.card-1))
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left k hu).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (hc.trans (word_space hv))

end
end Postage.Place.Stage
end

-- === Conjectures.PostageOneShift ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def bump (a : T) (z : G.LowDigit) : G.Ω := (fun b => if b = a then z else 0,0)

theorem raised (ω : G.Ω) (u : S) (d : Fin h → Fin m) (i : Fin h) (z : G.LowDigit) :
    G.lowSum (ω+G.bump (G.P.team u i) z).1 u d = G.lowSum ω.1 u d + z := by
  simp only [lowSum,Prod.fst_add,Pi.add_apply,bump,sum_add_distrib,← add_assoc]
  congr 1
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  exact if_neg fun he => hj ((G.P.team u).injective he)

theorem unchanged (ω : G.Ω) (v : S) (d : Fin h → Fin m) (a : T)
    (ha : ∀ j, a ≠ G.P.team v j) (z : G.LowDigit) :
    G.lowSum (ω+G.bump a z).1 v d = G.lowSum ω.1 v d := by
  simp [lowSum,bump,fun j => (ha j).symm]

def matchLow (e : G.Edge) (u : S) (d : Fin h → Fin m) (r : Fin n × Fin n) (ω : G.Ω) :=
  G.lowSum ω.1 u d + r.1.val = G.lowSum ω.1 e.1 e.2.1 + r.2.val

theorem coincides (hn : 0 < n) (ω : G.Ω) {e f : G.Edge}
    (he : G.bucket ω f = G.bucket ω e) :
    ∃ r, G.matchLow e f.1 f.2.1 r ω := by
  obtain ⟨i,hi⟩ := G.remainder hn ω e
  obtain ⟨j,hj⟩ := G.remainder hn ω f
  rw [he] at hj
  have hz : G.value ω f + i.val = G.value ω e + j.val := by omega
  refine ⟨(i,j),?_⟩
  unfold matchLow
  rw [← G.low,← G.low,← Nat.cast_add,← Nat.cast_add,hz]

variable [Fintype T]

theorem match_bound (e : G.Edge) (u : S) (d : Fin h → Fin m) (r : Fin n × Fin n)
    (hu : u ≠ e.1) : num (G.matchLow e u d r) * G.M.q ≤ Fintype.card G.Ω := by
  obtain ⟨i,hi⟩ := G.fresh hu
  conv_lhs => rhs; rw [← ZMod.card G.M.q]
  apply shift_bound (G.bump (G.P.team u i))
  intro ω j k hj hk
  unfold matchLow at hj hk
  rw [G.raised,G.unchanged _ _ _ _ hi] at hj hk
  exact add_left_cancel (add_right_cancel (hj.trans hk.symm))

end
end Postage.Place.Stage
end

-- === Conjectures.PostageFirstDeletion ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


abbrev CaseOne (e : G.Edge) :=
  S × {d : Fin h → Fin m // Meet e.2.1 d} × (Fin n × Fin n)

def arises (e : G.Edge) (ω : G.Ω) (c : G.CaseOne e) :=
  c.1 ≠ e.1 ∧ G.matchLow e c.1 c.2.1.val c.2.2 ω

theorem first_witness (hn : 0 < n) (e : G.Edge) (ω : G.Ω) (he : ¬G.Alone ω e) :
    ∃ c ∈ univ, G.arises e ω c := by
  unfold Alone at he
  push Not at he
  obtain ⟨f,hb,hm,hf⟩ := he
  obtain ⟨r,hr⟩ := G.coincides hn ω hb
  have hd := G.different hn ω hf hb hm
  obtain ⟨i,j,hj⟩ := hm
  have hv : Meet e.2.1 f.2.1 := ⟨i,j,congrArg Prod.snd hj⟩
  exact ⟨(f.1,⟨f.2.1,hv⟩,r),mem_univ _,hd,hr⟩

def RoomOne := n * (Fintype.card S * (h^2 * m^(h-1) * n^2)) ≤ G.M.q

theorem cases_one (hr : G.RoomOne) (e : G.Edge) :
    n * Fintype.card (G.CaseOne e) ≤ G.M.q := by
  refine le_trans ?_ hr
  have hm := meets_bound e.2.1
  rw [num_card] at hm
  simp only [CaseOne,Fintype.card_prod,Fintype.card_fin,sq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by
    simpa only [sq] using hm)))

variable [Fintype T]

theorem arises_bound (e : G.Edge) (c : G.CaseOne e) :
    G.M.q * num (fun ω => G.arises e ω c) ≤ Fintype.card G.Ω := by
  by_cases hc : c.1 = e.1
  · rw [num_none (fun _ h => h.1 hc),mul_zero]
    exact Nat.zero_le _
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (num_mono fun _ h => h.2)).trans
    (G.match_bound _ _ _ _ hc)

theorem first_deletion (hn : 0 < n) (hr : G.RoomOne) (e : G.Edge) :
    n * num (fun ω => ¬G.Alone ω e) ≤ Fintype.card G.Ω := by
  have ha := union_cost univ (G.arises e) (G.first_witness hn e)
    (fun c _ => G.arises_bound e c)
  rw [card_univ] at ha
  apply Nat.le_of_mul_le_mul_left _ (Low.positive G.M)
  rw [mul_left_comm]
  refine (Nat.mul_le_mul_left n ha).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (G.cases_one hr e)

end
end Postage.Place.Stage
end

-- === Conjectures.PostageSecondDeletion ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


variable [Fintype T]

def quota (h n m : ℕ) (T : Type) [Fintype T] :=
  n * Fintype.card (Scenario h n (T × Fin m))

def RoomTwo := ∀ s : Finset (Finset (T × Fin m)),
  Joint.Pattern h s → Joint.Shrink s G.A (quota h n m T)

theorem second_deletion (hh : 0 < h) (hn : 0 < n) (hr : G.RoomTwo) (e : G.Edge) :
    n * num (fun ω => Nonempty (G.Net ω e)) ≤ Fintype.card G.Ω := by
  have hw (ω : G.Ω) (he : Nonempty (G.Net ω e)) :
      ∃ c ∈ univ, G.Possible e ω c := by
    obtain ⟨N⟩ := he
    obtain ⟨c,hc⟩ := N.scenario hh hn
    exact ⟨c,mem_univ _,hc⟩
  have hb (c : Scenario h n (T × Fin m)) :
      quota h n m T * num (fun ω => G.Possible e ω c) ≤ Fintype.card G.Ω := by
    by_cases hv : G.Valid e c
    · exact scenario_bound hv (hr _ hv.1)
    rw [num_none (fun _ h => hv h.1),mul_zero]
    exact Nat.zero_le _
  have hu := union_cost univ (G.Possible e) hw (fun c _ => hb c)
  rw [card_univ,quota,mul_comm n,mul_assoc] at hu
  have hi : Nonempty (Scenario h n (T × Fin m)) := ⟨(∅,fun _ => (∅,⟨0,hn⟩))⟩
  exact Nat.le_of_mul_le_mul_left hu Fintype.card_pos

theorem deletions (hh : 0 < h) (hn : 0 < n) (h1 : G.RoomOne) (h2 : G.RoomTwo)
    (e : G.Edge) :
    n * num (fun ω => ¬G.Clean ω e) ≤ Fintype.card G.Ω + Fintype.card G.Ω := by
  refine le_trans ?_ (Nat.add_le_add (G.first_deletion hn h1 e) (G.second_deletion hh hn h2 e))
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  refine (num_mono ?_).trans (num_or _ _)
  intro ω hω
  by_cases ha : G.Alone ω e
  · exact .inr (Classical.byContradiction fun hb => hω ⟨ha,hb⟩)
  exact .inl ha

end
end Postage.Place.Stage
end

-- === Conjectures.PostageSupply ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def Tight := (n+h) * G.V ≤ (n+h+1) * G.L

theorem tight (hm : (3*(n+h)+2)*G.M.q ≤ (3*(n+h)+2+1)*m^h)
    (ha : G.A.Dense (3*(n+h)+2)) : G.Tight := by
  let R := 3*(n+h)+2
  have hp : 0 < R^2 := pow_pos (by dsimp [R];omega) _
  apply Nat.le_of_mul_le_mul_left _ hp
  change R^2*((n+h)*(G.M.q*G.A.q)) ≤ R^2*((n+h+1)*(m^h*G.A.good.card))
  calc
    _ = (n+h)*(R*G.M.q*(R*G.A.q)) := by ring
    _ ≤ (n+h)*((R+1)*m^h*((R+1)*G.A.good.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hm ha)
    _ = (n+h)*(R+1)^2*(m^h*G.A.good.card) := by ring
    _ ≤ (n+h+1)*R^2*(m^h*G.A.good.card) := Nat.mul_le_mul_right _ (Code.cost _)
    _ = _ := by ring

theorem tight_L (ht : G.Tight) : n*G.b^h ≤ n*G.L + G.b^h := by
  have hu := (Nat.mul_le_mul_left (n+h) G.b_le).trans ht
  have hv := Nat.mul_le_mul_left h G.L_le
  rw [add_mul,add_mul,add_mul,one_mul] at hu
  have := G.L_le
  omega

theorem tight_U (ht : G.Tight) : G.U ≤ (n+h+1)*G.b^h :=
  ht.trans (Nat.mul_le_mul_left _ G.L_le)

theorem lower_U : n*G.b^h ≤ G.U :=
  Nat.mul_le_mul (Nat.le_add_right _ _) G.b_le

variable [Fintype T]

theorem supply (hd : Dirichlet) (hh : 0 < h) (P : Plan pos h n S T) :
    ∃ (m : ℕ) (X : Type) (_ : Fintype X) (G : Stage pos h n m S T X),
      G.P = P ∧ G.Tight ∧ G.RoomOne ∧ G.RoomTwo := by
  let R := n * (Fintype.card S * (h^2 * n^2))
  obtain ⟨m,M,hm,hq⟩ := Low.tiles T h n (3*(n+h)+2) R
  obtain ⟨Y,fY,A,ha,hs⟩ := Joint.joint hd hh (T × Fin m) (3*(n+h)+2) (quota h n m T)
  let H : Stage pos h n m S T Y := ⟨P,M,A⟩
  refine ⟨m,Y,fY,H,rfl,H.tight hq ha,?_,hs⟩
  calc
    _ = R * m^(h-1) := by dsimp [R];ring
    _ ≤ m * m^(h-1) := Nat.mul_le_mul_right _ hm
    _ = m^h := by rw [← pow_succ',Nat.sub_add_cancel hh]
    _ ≤ H.M.q := M.lower

end
end Postage.Place.Stage
end

-- === Conjectures.PostageDraw ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def draw (f : G.Edge) (z : Fin h → G.Digit) : G.Ω :=
  (Function.extend (G.P.team f.1) (fun i => (z i).1) 0,
   Function.extend (G.lab f) (fun i => (z i).2) 0)

theorem draw_at (f : G.Edge) (z : Fin h → G.Digit) (ω : G.Ω) :
    G.points (ω+G.draw f z) f = G.points ω f + z := by
  funext i
  change ((G.M.mark _ _ : G.LowDigit) + (ω.1 (G.P.team f.1 i) +
      (G.draw f z).1 (G.P.team f.1 i)),
    (G.A.mark _ _ : G.HighDigit) + (ω.2 (G.lab f i) + (G.draw f z).2 (G.lab f i))) =
    (_,_) + z i
  dsimp only [draw]
  rw [(G.P.team f.1).injective.extend_apply,(G.lab f).injective.extend_apply,
    ← add_assoc,← add_assoc]
  rfl

theorem draw_away (e f : G.Edge) (h0 : ¬Meet (G.P.team e.1) (G.P.team f.1))
    (z : Fin h → G.Digit) (ω : G.Ω) :
    G.points (ω+G.draw f z) e = G.points ω e := by
  funext i
  have hl : ¬∃ j, G.P.team f.1 j = G.P.team e.1 i :=
    fun ⟨j,hj⟩ => h0 ⟨i,j,hj.symm⟩
  have hh : ¬∃ j, G.lab f j = G.lab e i :=
    fun ⟨j,hj⟩ => hl ⟨j,congrArg Prod.fst hj⟩
  have h1 : (G.draw f z).1 (G.P.team e.1 i) = 0 :=
    Function.extend_apply' (fun j => (z j).1) (0 : T → G.LowDigit) _ hl
  have h2 : (G.draw f z).2 (G.lab e i) = 0 :=
    Function.extend_apply' (fun j => (z j).2) (0 : T × Fin m → G.HighDigit) _ hh
  change (G.draw f z).1 (G.vertex e i).1.1 = 0 at h1
  simp only [points,digit,Prod.fst_add,Prod.snd_add,Pi.add_apply,h1,add_zero]
  change (G.draw f z).2 (G.vertex e i).1 = 0 at h2
  rw [h2,add_zero]

end
end Postage.Place.Stage
end

-- === Conjectures.PostageLastDigit ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


theorem total_score (u v : S) (x : Fin h → G.Digit) (he : G.total u x = G.total v x) :
    G.P.score u = G.P.score v :=
  Nat.eq_of_mul_eq_mul_right G.neV (Nat.add_right_cancel he)

theorem total_bound (k : ℕ) (z : Fin h → G.Digit) :
    num (fun u => G.total u z = k) ≤ G.P.K := by
  by_cases hv : ∃ v, G.total v z = k
  · obtain ⟨v,hv⟩ := hv
    exact (num_mono fun u hu => G.total_score u v z (hu.trans hv.symm)).trans (G.P.fiber _)
  rw [num_none (not_exists.mp hv)]
  exact Nat.zero_le _

theorem last_forced {u v : S} {x y : Fin h → G.Digit} (i : Fin h)
    (he : G.total u x = G.total v y) (hxy : ∀ j, j ≠ i → x j = y j) :
    x = y := by
  have hm : (∑ j ∈ univ.erase i, G.fine (x j)) = ∑ j ∈ univ.erase i, G.fine (y j) :=
    sum_congr rfl fun j hj => by rw [hxy j (mem_erase.mp hj).1]
  unfold total at he
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => G.fine (y j))
    (mem_univ i),hm,← add_assoc,← add_assoc] at he
  have hz := congrArg (· % G.V) (Nat.add_right_cancel he)
  rw [Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (G.fine_lt _),
    Nat.add_mod,Nat.mul_mod_left,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (G.fine_lt _)] at hz
  funext j
  by_cases hj : j = i
  · exact hj.symm ▸ G.fine_inj hz
  exact hxy j hj

theorem full_bound (hh : 0 < h) (k : ℕ) :
    (∑ u, num (fun z => G.total u z = k)) ≤ G.V^(h-1) * G.P.K := by
  rw [num_comm (fun u z => G.total u z = k)]
  let p := fun z => ∃ u, G.total u z = k
  have hp : num p ≤ G.V^(h-1) := by
    rw [← G.cardDigit]
    refine restrict_num ⟨0,hh⟩ ?_
    rintro x ⟨u,hu⟩ y ⟨v,hv⟩ he
    exact G.last_forced _ (hu.trans hv.symm) he
  exact (num_on _ p _ (G.total_bound k)
    (fun _ hn => num_none (not_exists.mp hn))).trans (Nat.mul_le_mul_right _ hp)

end
end Postage.Place.Stage
end

-- === Conjectures.PostageRemote ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def remote (e f : G.Edge) (ω : G.Ω) :=
  ¬Meet (G.P.team e.1) (G.P.team f.1) ∧ G.value ω f = G.value ω e

variable [Fintype T]

theorem remote_pair (e f : G.Edge) :
    num (G.remote e f) * G.V^h ≤
      ∑ ω, num (fun z => G.total f.1 z = G.value ω e) := by
  by_cases h0 : Meet (G.P.team e.1) (G.P.team f.1)
  · rw [num_none (fun _ he => he.1 h0),zero_mul]
    exact Nat.zero_le _
  have hc : Fintype.card (Fin h → G.Digit) = G.V^h := by simp [G.cardDigit]
  rw [← hc,average _ (G.draw f)]
  apply sum_le_sum
  intro ω _
  rw [← shift_num (fun z => G.total f.1 z = G.value ω e) (G.points ω f)]
  apply num_mono
  intro z hz
  have he := hz.2
  unfold value at he
  rw [G.draw_at,G.draw_away e f h0] at he
  exact he

theorem remote_row (hh : 0 < h) (e : G.Edge) (x : G.Row) :
    (∑ u : S, num (G.remote e (u,x))) * G.V^h ≤
      Fintype.card G.Ω * (G.V^(h-1) * G.P.K) := by
  rw [sum_mul]
  refine (sum_le_sum (s:=univ) fun u _ => G.remote_pair e (u,x)).trans ?_
  rw [sum_comm]
  exact sum_max (fun ω => G.full_bound hh (G.value ω e))

theorem remote_bound (hh : 0 < h) (e : G.Edge) :
    (∑ ω, num (fun f => G.remote e f ω)) ≤ Fintype.card G.Ω * G.P.K := by
  rw [← num_comm (G.remote e),Fintype.sum_prod_type,sum_comm]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos G.neV h)
  rw [sum_mul]
  refine (sum_max (G.remote_row hh e)).trans ?_
  have hl : Fintype.card G.Row ≤ G.V := by
    simpa [Row,L] using G.L_le.trans G.b_le
  refine (Nat.mul_le_mul_right _ hl).trans_eq ?_
  calc
    _ = Fintype.card G.Ω * G.P.K * (G.V * G.V^(h-1)) := by ring
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel hh]

end
end Postage.Place.Stage
end

-- === Conjectures.PostageCollision ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def close (e f : G.Edge) (ω : G.Ω) :=
  Meet (G.P.team e.1) (G.P.team f.1) ∧ G.value ω f = G.value ω e

theorem close_bound (e : G.Edge) (ω : G.Ω) :
    num (fun f => G.close e f ω) ≤ G.P.O := by
  refine le_trans ?_ (G.P.nearby e.1)
  apply num_inj Prod.fst (fun _ h => h.1)
  rintro ⟨u,x⟩ hx ⟨v,y⟩ hy huv
  change u = v at huv
  subst v
  exact Prod.ext rfl (G.row_unique ω u (hx.2.trans hy.2.symm))

variable [Fintype T]

/-- Averaging over the independent translations, any one edge sees at
most the nominal multiplicity plus the contribution of intersecting teams. -/
theorem collision (hh : 0 < h) (e : G.Edge) :
    (∑ ω, num (fun f => G.value ω f = G.value ω e)) ≤
      Fintype.card G.Ω * (G.P.K + G.P.O) := by
  rw [mul_add]
  refine le_trans ?_ (Nat.add_le_add (G.remote_bound hh e) (sum_max (G.close_bound e)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro ω _
  refine (num_mono ?_).trans (num_or _ _)
  intro f hf
  by_cases hc : Meet (G.P.team e.1) (G.P.team f.1)
  · exact .inr ⟨hc,hf⟩
  exact .inl ⟨hc,hf⟩

end
end Postage.Place.Stage
end

-- === Conjectures.PostageHistogram ===
section
namespace Postage.Place
open Finset
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {p q : I → Prop} {r : J → Prop} {b n m : ℕ}


theorem num_and (p : I → Prop) (r : J → Prop) :
    num (fun a : I × J => p a.1 ∧ r a.2) = num p * num r := by
  rw [num_pair,num_sum p,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hp : p i
  · simp [hp,bit]
  simp [hp,bit,num,hits]

theorem square_hist (f : I → J) :
    (∑ j, num (fun i => f i = j)^2) = ∑ i, num (fun k => f k = f i) := by
  let P := fun a : I × I => f a.2 = f a.1
  have ht := num_fixed P (fun a => f a.1)
  rw [num_pair] at ht
  refine Eq.trans ?_ ht.symm
  apply sum_congr rfl
  intro j _
  rw [sq,← num_and]
  apply num_congr
  intro a
  exact ⟨fun h => ⟨h.2.trans h.1.symm,h.1⟩,fun h => ⟨h.2,h.1.trans h.2⟩⟩

theorem square_clean (p : I → Prop) (f : I → J) :
    (∑ j, num (fun i => p i ∧ f i = j)^2) ≤ ∑ i, num (fun k => f k = f i) := by
  rw [← square_hist]
  exact sum_le_sum (fun _ _ => Nat.pow_le_pow_left (num_mono (fun _ h => h.2)) _)

end
end Postage.Place
end

-- === Conjectures.PostageMoments ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def place (ω : G.Ω) (e : G.Edge) : Fin G.U := ⟨G.value ω e,G.below ω e⟩
def use (ω : G.Ω) (i : Fin G.U) (e : G.Edge) :=
  G.Clean ω e ∧ G.place ω e = i
def Y (ω : G.Ω) (i : Fin G.U) := num (G.use ω i)

theorem total_Y (ω : G.Ω) : ∑ i, G.Y ω i = num (G.Clean ω) :=
  (num_fixed (G.Clean ω) (G.place ω)).symm

theorem square_Y (ω : G.Ω) : (∑ i, G.Y ω i ^ 2) ≤
    ∑ e, num (fun f => G.value ω f = G.value ω e) := by
  refine (square_clean (G.Clean ω) (G.place ω)).trans_eq ?_
  apply sum_congr rfl
  intro e _
  exact num_congr (fun _ => Fin.ext_iff)

theorem edges_le : Fintype.card G.Edge ≤ n*G.P.K*G.b^h := by
  rw [G.cardEdge]
  exact Nat.mul_le_mul (Nat.le.intro G.P.size) G.L_le

theorem shortfall (ht : G.Tight) :
    n*G.P.K*G.b^h ≤ Fintype.card G.Edge + (G.P.d+1)*G.P.K*G.b^h := by
  calc
    _ = G.P.K * (n*G.b^h) := by ring
    _ ≤ G.P.K * (n*G.L + G.b^h) := Nat.mul_le_mul_left _ (G.tight_L ht)
    _ = (Fintype.card S + G.P.d*G.P.K)*G.L + G.P.K * G.b^h := by
      rw [G.P.size];ring
    _ ≤ Fintype.card S*G.L + G.P.d*G.P.K*G.b^h + G.P.K * G.b^h := by
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ G.L_le) _) _
    _ = _ := by rw [G.cardEdge];ring

variable [Fintype T]

theorem second (hh : 0 < h) :
    (∑ ω, ∑ i, G.Y ω i ^ 2) ≤ Fintype.card G.Ω * ((n+1)*G.P.K^2*G.b^h) := by
  refine (sum_le_sum (s:=univ) fun ω _ => G.square_Y ω).trans ?_
  rw [sum_comm]
  refine (sum_max (G.collision hh)).trans ?_
  refine (Nat.mul_le_mul_right _ G.edges_le).trans ?_
  calc
    _ = (n*(G.P.K+G.P.O))*(Fintype.card G.Ω*G.P.K*G.b^h) := by ring
    _ ≤ ((n+1)*G.P.K)*(Fintype.card G.Ω*G.P.K*G.b^h) := by
      apply Nat.mul_le_mul_right
      rw [mul_add,add_mul,one_mul]
      exact Nat.add_le_add_left G.P.scarce _
    _ = _ := by ring

end
end Postage.Place.Stage
end

-- === Conjectures.PostageMass ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


variable [Fintype T]

theorem removed (hh : 0 < h) (hn : 0 < n) (h1 : G.RoomOne) (h2 : G.RoomTwo) :
    (∑ ω, num (fun e => ¬ G.Clean ω e)) ≤ Fintype.card G.Ω * (2*G.P.K*G.b^h) := by
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [num_comm (fun ω e => ¬ G.Clean ω e),mul_sum]
  refine (sum_max (G.deletions hh hn h1 h2)).trans ?_
  exact (Nat.mul_le_mul_right _ G.edges_le).trans_eq (by ring)

theorem account : (∑ ω, ∑ i, G.Y ω i) + (∑ ω, num (fun e => ¬ G.Clean ω e)) =
    Fintype.card G.Ω * Fintype.card G.Edge := by
  simp only [G.total_Y,← sum_add_distrib,num_eq,sum_const,card_univ,smul_eq_mul]

theorem first (hh : 0 < h) (hn : 0 < n) (ht : G.Tight) (h1 : G.RoomOne) (h2 : G.RoomTwo) :
    Fintype.card G.Ω * (n*G.P.K*G.b^h) ≤
      (∑ ω, ∑ i, G.Y ω i) + Fintype.card G.Ω * ((G.P.d+3)*G.P.K*G.b^h) := by
  refine (Nat.mul_le_mul_left _ (G.shortfall ht)).trans ?_
  rw [mul_add,← G.account]
  exact (Nat.add_le_add_right (Nat.add_le_add_left (G.removed hh hn h1 h2) _) _).trans_eq
    (by ring)

end
end Postage.Place.Stage
end

-- === Conjectures.PostageShort ===
section
namespace Postage.Place
open Finset
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {p q : I → Prop} {r : J → Prop} {b n m : ℕ}


variable {K Q d h C R U M Y Z : ℕ}

theorem point_bound (hm : (Q+1)*m ≤ Q*K) (y : ℕ) :
    bit (y < m) * K^2 + ((Q+1)^2 * (2*K)) * y ≤ (Q+1)^2 * (y^2 + K^2) := by
  by_cases hy : y < m
  · have hk := (Nat.mul_le_mul_left (Q+1) hy.le).trans hm
    have hu : K + (Q+1)*y ≤ (Q+1)*K := by rw [add_mul Q 1 K,one_mul];omega
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hu
    simp only [bit,hy,ite_true,one_mul]
    calc
      _ ≤ (K+d)^2 + ((Q+1)^2 * (2*K)) * y :=
        Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.le_add_right _ _) _) _
      _ = (K+d)^2 + 2*((Q+1)*K)*((Q+1)*y) := by ring
      _ = ((Q+1)*y)^2 + ((Q+1)*K)^2 := by rw [hd];ring
      _ = _ := by ring
  simp only [bit,hy,ite_false,zero_mul,zero_add]
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith [sq_nonneg (y-K : ℤ)]

theorem short_count (hm : (Q+1)*m ≤ Q*K) (y : I → ℕ) :
    num (fun i => y i < m)*K^2 + ((Q+1)^2*(2*K))*(∑ i, y i) ≤
      (Q+1)^2*((∑ i, y i^2) + Fintype.card I*K^2) := by
  have hh := sum_le_sum (s:=univ) (fun i _ => point_bound hm (y i))
  rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,sum_add_distrib,
    sum_const,card_univ,smul_eq_mul,← num_sum] at hh
  exact hh

theorem pick_small [Nonempty I] (f : I → ℕ) (h : ∑ i, f i ≤ Fintype.card I*b) :
    ∃ i, f i ≤ b := by
  have hb : ∑ i, f i ≤ ∑ _ : I, b := by simpa using h
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty hb
  exact ⟨i,hi⟩

end
end Postage.Place
end

-- === Conjectures.PostageVariance ===
section
namespace Postage.Place
open Finset
noncomputable section


variable {K d h n B R U M Y Z W : ℕ}

/-- Summing the centered squares uses the total number of surviving edges.
No estimate at an individual location is needed. -/
theorem aggregate (hk : 0 < K) (hu : U ≤ (n+h+1)*B)
    (hy : W*(n*K*B) ≤ Y + W*((d+3)*K*B))
    (hz : Z ≤ W*((n+1)*K^2*B))
    (hm : M*K^2 + (R*(2*K))*Y ≤ R*(Z + W*(U*K^2))) :
    M ≤ W*((2*d+h+8)*R*B) := by
  have hv : U*K^2 ≤ (n+h+1)*B*K^2 := Nat.mul_le_mul_right _ hu
  let A := R*(2*K)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hk 2)
  suffices M*K^2 + A*(W*(n*K*B)) ≤ W*((2*d+h+8)*R*B)*K^2 + A*(W*(n*K*B)) from
    Nat.le_of_add_le_add_right this
  calc
    _ ≤ M*K^2 + A*(Y + W*((d+3)*K*B)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hy) _
    _ = M*K^2 + A*Y + A*(W*((d+3)*K*B)) := by rw [mul_add A,add_assoc]
    _ ≤ R*(Z + W*(U*K^2)) + A*(W*((d+3)*K*B)) := Nat.add_le_add_right hm _
    _ ≤ R*(W*((n+1)*K^2*B) + W*((n+h+1)*B*K^2)) + A*(W*((d+3)*K*B)) :=
      Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.add_le_add hz (Nat.mul_le_mul_left _ hv))) _
    _ = _ := by dsimp [A];ring

end
end Postage.Place
end

-- === Conjectures.PostageChoose ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def missing (s : ℕ) (ω : G.Ω) := hits (fun i => G.Y ω i < s^h)

variable [Fintype T]

theorem deficit (hm : (Q+1)*s^h ≤ Q*G.P.K) :
    (∑ ω, (G.missing s ω).card)*G.P.K^2 +
      ((Q+1)^2*(2*G.P.K))*(∑ ω, ∑ i, G.Y ω i) ≤
      (Q+1)^2*((∑ ω, ∑ i, G.Y ω i^2) + Fintype.card G.Ω*(G.U*G.P.K^2)) := by
  have hv := sum_le_sum (s:=univ) (fun ω _ => short_count hm (G.Y ω))
  rw [sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,sum_add_distrib,
    sum_const,card_univ,smul_eq_mul,Fintype.card_fin] at hv
  exact hv

theorem select (hh : 0 < h) (hn : 0 < n) (ht : G.Tight)
    (h1 : G.RoomOne) (h2 : G.RoomTwo) (hm : (Q+1)*s^h ≤ Q*G.P.K) :
    ∃ ω, (G.missing s ω).card ≤ (2*G.P.d+h+8)*(Q+1)^2*G.b^h := by
  have hi : Nonempty G.Ω := ⟨0⟩
  exact pick_small _ (aggregate G.P.posK (G.tight_U ht)
    (G.first hh hn ht h1 h2) (G.second hh) (G.deficit hm))

end
end Postage.Place.Stage
end

-- === Conjectures.PostageSlots ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def Assigned (ω : G.Ω) (s : ℕ) (F : G.Edge → Fin (s^h)) :=
  ∀ i ∉ G.missing s ω, ∀ l, ∃ e, G.use ω i e ∧ F e = l

theorem slots (ω : G.Ω) (hs : 0 < s) : ∃ F, G.Assigned ω s F := by
  have hp : Nonempty (Fin (s^h)) := ⟨⟨0,pow_pos hs _⟩⟩
  have ha (i : Fin G.U) : ∃ f : G.Edge → Fin (s^h),
      True ∧ (i ∉ G.missing s ω → ∀ l, ∃ e, G.use ω i e ∧ f e = l) := by
    by_cases hi : i ∈ G.missing s ω
    · exact ⟨fun _ => Classical.choice hp,trivial,fun hn => (hn hi).elim⟩
    have hc : Fintype.card (Fin (s^h)) ≤ Fintype.card {e // G.use ω i e} := by
      rw [Fintype.card_fin,← num_card]
      exact le_of_not_gt (fun h => hi (mem_hits.mpr h))
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hc
    let J := fun l => (j l).val
    have hinj : Function.Injective J := fun _ _ he => j.injective (Subtype.ext he)
    exact ⟨Function.invFun J,trivial,fun _ l => ⟨J l,(j l).property,Function.leftInverse_invFun hinj l⟩⟩
  choose f hf using ha
  refine ⟨fun e => f (G.place ω e) e,?_⟩
  intro i hi l
  obtain ⟨e,he,hl⟩ := (hf i).2 hi l
  exact ⟨e,he,by simpa only [he.2] using hl⟩

def incident (ω : G.Ω) (a : ℕ) (v : (T × Fin m) × X) (p : G.Edge × Fin h) :=
  G.Clean ω p.1 ∧ G.bucket ω p.1 = a ∧ G.vertex p.1 p.2 = v

theorem incident_unique (ω : G.Ω) (a : ℕ) (v : (T × Fin m) × X)
    (p q : G.Edge × Fin h) (hp : G.incident ω a v p) (hq : G.incident ω a v q) : p = q := by
  obtain ⟨e,i⟩ := p
  obtain ⟨f,j⟩ := q
  have hv : G.vertex e i = G.vertex f j := hp.2.2.trans hq.2.2.symm
  have he : e = f := hp.1.1 f (hq.2.1.trans hp.2.1.symm) ⟨i,j,congrArg Prod.fst hv⟩
  subst f
  exact Prod.ext rfl (G.vertex_inj e hv)

end
end Postage.Place.Stage
end

-- === Conjectures.PostageSeating ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


def lookup (ω : G.Ω) (a : Fin G.U) (v : (T × Fin m) × X) :=
  if h : ∃ p, G.incident ω a.val v p then some (Classical.choose h) else none

def board (ω : G.Ω) (F : G.Edge → Fin (s^h)) : Board h ((T × Fin m) × X) (Fin G.U) where
  mark := G.mark ω
  row a v := (G.lookup ω a v).map Prod.snd
  slot a v := match G.lookup ω a v with
    | some p => (F p.1).val
    | none => 0

theorem suitable (ω : G.Ω) (F : G.Edge → Fin (s^h)) (hs : 0 < s) :
    Suitable (G.board ω F) pos s := by
  refine ⟨fun hp => G.nonneg hp ω,?_⟩
  intro a v
  simp only [board]
  split
  · exact Fin.isLt _
  exact pow_pos hs _

theorem found (ω : G.Ω) (a : Fin G.U) {e : G.Edge} (he : G.Clean ω e)
    (hb : G.bucket ω e = a.val) (i : Fin h) :
    G.lookup ω a (G.vertex e i) = some (e,i) := by
  have hi : G.incident ω a.val (G.vertex e i) (e,i) := ⟨he,hb,rfl⟩
  have hx := Exists.intro _ hi
  rw [lookup,dif_pos hx,G.incident_unique _ _ _ _ _ (Classical.choose_spec hx) hi]

theorem fits (ω : G.Ω) (F : G.Edge → Fin (s^h)) (a : Fin G.U) {e : G.Edge}
    (he : G.Clean ω e) (hb : G.bucket ω e = a.val) :
    Fits (G.board ω F) a (G.vertex e) := by
  constructor
  · intro i
    simp [board,G.found ω a he hb]
  intro b hab
  have ha : b.val ≠ G.bucket ω e := by rw [hb];exact fun h => hab (Fin.ext h)
  obtain ⟨i,hi⟩ := G.not_covered ω e he b.val ha
  have hn : ¬∃ p, G.incident ω b.val (G.vertex e i) p := by
    rintro ⟨⟨f,j⟩,hf,hg,hh⟩
    exact hi f hf hg j hh.symm
  refine ⟨i,?_⟩
  simp only [board,lookup,dif_neg hn,Option.map_none]

end
end Postage.Place.Stage
end

-- === Conjectures.PostageExceptions ===
section
namespace Postage.Place
open Finset
noncomputable section


variable {h n B U b : ℕ} {D : Finset (Fin U)}

def exceptions (h n B : ℕ) (D : Finset (Fin U)) :=
  (((range (B+1)) ×ˢ (range (2*h))).image fun p => n*p.1+p.2) ∪
  ((D ×ˢ (range (2*h))).image fun p => p.1.val+p.2)

theorem exceptions_count (h n B : ℕ) (D : Finset (Fin U)) :
    (exceptions h n B D).card ≤ (B+1)*(2*h) + D.card*(2*h) := by
  unfold exceptions
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact card_image_le.trans_eq (by rw [card_product,card_range,card_range])
  exact card_image_le.trans_eq (by rw [card_product,card_range])

theorem remainder_large (hn : 0 < n) (hb : b ≤ n*B) (he : b ∉ exceptions h n B D) :
    2*h ≤ b % n := by
  by_contra! ht
  have hq : b / n ≤ B := by
    have hz := Nat.div_le_div_right (c:=n) hb
    rwa [Nat.mul_div_cancel_left _ hn] at hz
  exact he (mem_union_left _ (mem_image.mpr ⟨(b/n,b%n),
    mem_product.mpr ⟨mem_range.mpr (by exact Nat.lt_succ_of_le hq),mem_range.mpr ht⟩,
    Nat.div_add_mod b n⟩))

theorem corridor (hn : 0 < n) (hb : b ≤ n*B) (hu : n*B ≤ U)
    (he : b ∉ exceptions h n B D) (z : ℤ)
    (h₁ : (b:ℤ)-h-h < z) (h₂ : z ≤ (b:ℤ)-h) :
    ∃ i : Fin U, i ∉ D ∧ (i.val:ℤ) = z ∧ i.val/n = b/n := by
  have ht := remainder_large hn hb he
  have hx := Nat.div_add_mod b n
  have hl := Nat.mod_lt b hn
  let i : Fin U := ⟨z.toNat,by omega⟩
  have hi : i.val = z.toNat := rfl
  refine ⟨i,?_,by omega,?_⟩
  · intro h
    exact he (mem_union_right _ (mem_image.mpr ⟨(i,b-i.val),
      mem_product.mpr ⟨h,mem_range.mpr (by dsimp;omega)⟩,by dsimp;omega⟩))
  apply Nat.div_eq_of_lt_le
  · rw [mul_comm];omega
  rw [add_mul,one_mul,mul_comm (b/n)]
  omega

end
end Postage.Place
end

-- === Conjectures.PostageRobust ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


theorem good (hh : 0 < h) (hn : 0 < n) (ω : G.Ω) {F : G.Edge → Fin (s^h)} (hf : G.Assigned ω s F)
    (k : ℕ) (hk : k ≤ n*G.b^h) (he : k ∉ exceptions h n (G.b^h) (G.missing s ω)) :
    Good (G.board ω F) s k := by
  have hu := G.lower_U
  have ha : k/n < G.U := by
    have hm := remainder_large hn hk he
    have hl := Nat.div_add_mod k n
    have hx : n*(k/n) < k := by omega
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hn) (lt_of_lt_of_le hx (hk.trans hu))
  let a : Fin G.U := ⟨k/n,ha⟩
  refine ⟨a,?_⟩
  intro z h₁ h₂ l hl
  obtain ⟨i,hi,hz,hb⟩ := corridor hn hk hu he z h₁ h₂
  obtain ⟨e,⟨hc,hp⟩,hv⟩ := hf i hi ⟨l,hl⟩
  have hval : G.value ω e = i.val := congrArg Fin.val hp
  have hbucket : G.bucket ω e = a.val := by rw [bucket,hval,hb]
  refine ⟨G.vertex e,G.fits ω F a hc hbucket,?_,?_⟩
  · intro j
    simp only [board,G.found ω a hc hbucket,hv]
  change (∑ j, G.mark ω (G.vertex e j)) = z
  rw [G.sum_mark,hval,hz]

end
end Postage.Place.Stage
end

-- === Conjectures.PostageBudget ===
section
namespace Postage.Place
open Finset
noncomputable section

variable {h n m k K O d t s Q : ℕ} {pos : Bool} {A : Finset ℤ}
  {S T X Y : Type} [Fintype S] [Fintype T] [Fintype X] [Fintype Y]


def cost (h Q : ℕ) := 2*(2*h) + (2*h^2+h+8)*(Q+1)^2*(2*h)
def threshold (h Q : ℕ) := max (2*Q) (cost h Q * (2*Q)^h)

theorem ratio_budget (hh : 0 < h) (hq : 0 < Q) (hk : threshold h Q ≤ k) :
    cost h Q * k^(h-1) ≤ (k/Q)^h := by
  have hu := (max_le_iff.mp hk).1
  have hv := (max_le_iff.mp hk).2
  have hr := Nat.mod_lt k hq
  have he := Nat.div_add_mod k Q
  have ht : k ≤ 2*Q*(k/Q) := by rw [mul_assoc];omega
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < 2*Q by omega) h)
  calc
    _ = (cost h Q * (2*Q)^h)*k^(h-1) := by ring
    _ ≤ k * k^(h-1) := Nat.mul_le_mul_right _ hv
    _ = k^h := by rw [← pow_succ',Nat.sub_add_cancel hh]
    _ ≤ (2*Q*(k/Q))^h := Nat.pow_le_pow_left ht _
    _ = _ := mul_pow _ _ _

variable {U b : ℕ} {D : Finset (Fin U)}

theorem exception_budget (hh : 0 < h) (hq : 0 < Q) (hk : threshold h Q ≤ k)
    (hb : 0 < b) (hd : d ≤ h^2*k^(h-1)) (hD : D.card ≤ (2*d+h+8)*(Q+1)^2*b^h) :
    (exceptions h n (b^h) D).card ≤ (k/Q*b)^h := by
  have ht := (max_le_iff.mp hk).1
  have hp : 1 ≤ k^(h-1) := pow_pos (show 0 < k by omega) (h-1)
  have h1 : b^h+1 ≤ 2*k^(h-1)*b^h := by
    have hm := Nat.mul_le_mul_right (b^h) hp
    have hz := pow_pos hb h
    rw [mul_assoc]
    omega
  have h2 : 2*d+h+8 ≤ (2*h^2+h+8)*k^(h-1) := by
    have hm := Nat.mul_le_mul_left (h+8) hp
    rw [add_mul,add_mul,mul_assoc]
    rw [mul_one,add_mul] at hm
    omega
  rw [mul_pow]
  refine (exceptions_count _ _ _ _).trans ?_
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ h1) (Nat.mul_le_mul_right _
    (hD.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2))))).trans ?_
  exact le_trans (le_of_eq (by unfold cost;ring)) (Nat.mul_le_mul_right _ (ratio_budget hh hq hk))

end
end Postage.Place
end

-- === Conjectures.PostageFromStage ===
section
namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


variable [Fintype T]

theorem placed (hh : 0 < h) (hn : 0 < n) (hq : 0 < Q) (hk : threshold h Q ≤ k)
    (ht : G.Tight) (h1 : G.RoomOne) (h2 : G.RoomTwo)
    (hd : G.P.d ≤ h^2*k^(h-1)) (hm : (Q+1)*s^h ≤ Q*G.P.K)
    (hs : 0 < s) (hst : Q*t ≤ (Q+1)*s) (hc : Fintype.card T ≤ k*t) :
    Placed pos h n k Q := by
  obtain ⟨ω,hω⟩ := G.select hh hn ht h1 h2 hm
  obtain ⟨F,hF⟩ := G.slots ω hs
  refine ⟨(T × Fin m) × X,Fin G.U,inferInstance,inferInstance,G.board ω F,G.b,
    s,t,exceptions h n (G.b^h) (G.missing s ω),G.posb,hs,hst,?_,
    G.suitable ω F hs,exception_budget hh hq hk G.posb hd hω,G.good hh hn ω hF⟩
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans_eq (by unfold b;ring)

theorem from_plan (hd : Dirichlet) (hh : 0 < h) (hn : 0 < n) (hq : 0 < Q)
    (hk : threshold h Q ≤ k) (P : Plan pos h n S T)
    (hbad : P.d ≤ h^2*k^(h-1)) (hm : (Q+1)*s^h ≤ Q*P.K)
    (hs : 0 < s) (hst : Q*t ≤ (Q+1)*s) (hc : Fintype.card T ≤ k*t) :
    Placed pos h n k Q := by
  obtain ⟨M,Y,fY,H,hp,ht,h1,h2⟩ := supply hd hh P
  subst P
  exact H.placed hh hn hq hk ht h1 h2 hbad hm hs hst hc

end
end Postage.Place.Stage
end

-- === Conjectures.PostageAssembly ===
section
namespace Postage
open Finset
noncomputable section

open Filter
open scoped Topology
variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {D d Q u v : ℕ} {C L : ℝ}

variable {b M P t s : ℕ}

variable {V E : Type} [Fintype V] {G : Board h V E} {T : Finset ℕ}

theorem Filled.almost (hu : 0 < u) (hs : 0 < s) (hst : Q*t ≤ (Q+1)*s)
    (hc : Fintype.card V ≤ k*b*t) (ht : T.card ≤ (k/Q*b)^h)
    (hg : ∀ m ≤ n*b^h, m ∉ T → Good G s m)
    (hf : Filled G pos s Q u) : Almost pos h n k Q b u := by
  obtain ⟨A,P,ha,hc',hp,hp',hr⟩ := hf
  refine ⟨A,T,P,ha,?_,ht,hp,hp',?_⟩
  · apply le_of_mul_le_mul_left _ (show 0 < (Q+1)*s by positivity)
    calc
      _ = Q*((Q+1)*s*A.card) := by ring
      _ ≤ Q*((Q+2)*Fintype.card V*u) := Nat.mul_le_mul_left _ hc'
      _ ≤ Q*((Q+2)*(k*b*t)*u) := by gcongr
      _ = ((Q+2)*k*b*u)*(Q*t) := by ring
      _ ≤ ((Q+2)*k*b*u)*((Q+1)*s) := Nat.mul_le_mul_left _ hst
      _ = _ := by ring
  · intro i hi hx
    apply hr i
    apply hg _ _ hx
    have hj : i ≤ (n*b^h)*P := by
      rw [mul_pow,← mul_assoc] at hi
      exact hi.trans (Nat.mul_le_mul_left _ hp)
    exact (Nat.div_le_div_right hj).trans_eq (Nat.mul_div_cancel _ ((pow_pos hu h).trans_le hp))

theorem Placed.near (hl : Lifts h) (hp : Placed pos h n k Q) : Near pos h n k Q := by
  obtain ⟨V,E,fv,fe,G,b,s,t,T,hb,hs,hst,hc,ha,ht,hg⟩ := hp
  let _ := fv
  let _ := fe
  obtain ⟨D,d,hD,hd,hu⟩ := hl G hs ha Q
  refine ⟨b,D,d,hb,hD,hd,?_⟩
  filter_upwards [hu,eventually_gt_atTop 0] with u hf hv
  exact hf.almost (scale_pos hD hv d) hs hst hc ht hg

def Places (pos : Bool) (h : ℕ) :=
  ∀ Q : ℕ, 0 < Q → ∀ᶠ n in atTop, Placed pos h n (F pos h n + 1) Q

theorem from_placement (hh : 0 < h) (hl : Lifts h) (hp : Places pos h) :
    ∃ L : ℝ, Tendsto (ratio pos h) atTop (𝓝 L) :=
  convergence_of_near hh (fun Q hq => (hp Q hq).mono fun _ h => h.near hl)

end
end Postage
end

-- === Conjectures.PostagePlaces ===
section
namespace Postage.Place
open Finset
noncomputable section

variable {h n m k K O d t s Q : ℕ} {pos : Bool} {A : Finset ℤ}
  {S T X Y : Type} [Fintype S] [Fintype T] [Fintype X] [Fintype Y]


open Filter

theorem fewer_slots (hh : 0 < h) (hle : s ≤ t) (he : (Q+1)*s = Q*t) :
    (Q+1)*s^h ≤ Q*t^h := by
  calc
    _ = (Q+1)*s*s^(h-1) := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hh]
    _ ≤ Q*t*t^(h-1) := by
      rw [he]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle _)
    _ = _ := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hh]

theorem seed_placement (hd : Dirichlet) (hh : 0 < h) (hn : 0 < n)
    (hq : 0 < Q) (hk : threshold h Q ≤ k) (C : Seed pos h n A) (hc : A.card ≤ k) :
    Placed pos h n k Q := by
  let w := n*(n*h^2)+1
  let s := Q*w
  let t := (Q+1)*w
  have hw : 0 < w := Nat.succ_pos _
  have hs : 0 < s := mul_pos hq hw
  have ht : n*(n*h^2) ≤ t := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos Q))
  have ht' : 0 < t := mul_pos (Nat.succ_pos _) hw
  have he : (Q+1)*s = Q*t := by unfold s t;ring
  have hm : s ≤ t := Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine Stage.from_plan hd hh hn hq hk (plan C hh ht ht') ?_
    (fewer_slots hh hm he) hs he.ge ?_
  · exact C.bad_card.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _))
  simpa [Labels] using Nat.mul_le_mul_right t hc

theorem places (hd : Dirichlet) (hh : 0 < h) (pos : Bool) : Places pos h := by
  intro Q hq
  filter_upwards [eventually_gt_atTop ((threshold h Q)^h)] with n hn
  have hn' : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  have hk : threshold h Q ≤ F pos h n + 1 :=
    (Nat.pow_le_pow_iff_left hh.ne').mp ((hn.le.trans (Nat.le_succ _)).trans (F_lower pos hh n))
  obtain ⟨A,hA,hc⟩ := attained pos hh n
  obtain ⟨C⟩ := seed_of_basis hA
  exact seed_placement hd hh hn' hq hk C ((card_insert_le _ _).trans_eq (by rw [hc]))

end
end Postage.Place
end

-- === Conjectures.RohrbachPlacement ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


/-- Turn real weights into a finite placement. Distinct copies of a
mark are labels. Only two of the copies are used in any one team. -/
theorem Weights.place (p : Weights n w) (hd : Dirichlet) (hn : 0 < n) (hQ : 0 < Q)
    (hk : threshold 2 Q ≤ k) (hw : total n w < k) : Placed true 2 n k Q := by
  obtain ⟨x,hx,h₁,h₂⟩ := room hw Q
  let t := (Q+1)*x
  let T := Labels n (copies w t)
  let f : T → ℕ := mark w t
  have ht : 0 < t := mul_pos (Nat.succ_pos _) hx
  have hc : Fintype.card T ≤ k*t := p.budget h₂
  have hK : n * (4 * Fintype.card T) ≤ t^2 := by
    calc
      _ ≤ n*(4*(k*t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
      _ = n*(4*k)*t := by ring
      _ ≤ t*t := Nat.mul_le_mul_right t h₁
      _ = t^2 := (sq _).symm
  obtain ⟨u⟩ := select_pairs (n:=n) (K:=t^2) (f:=f)
    (fun _ hz => p.enough f (fun _ hi => abundant w hi) hz)
  have hs : 0 < Q*x := mul_pos hQ hx
  have hst : (Q+1)*(Q*x) = Q*t := by unfold t;ring
  exact Stage.from_plan hd (by decide) hn hQ hk (u.plan (pow_pos ht 2) hK)
    (Nat.zero_le _) (fewer_slots (by decide) (Nat.mul_le_mul_right x (Nat.le_succ _)) hst)
    hs hst.ge hc

end
end Rohrbach
end

-- === Conjectures.RohrbachWindow ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def conv (u v : ℕ → ℝ) (s : ℕ) := ∑ i ∈ range (s+1), u i * v (s-i)

def translate (t : ℕ) (u : ℕ → ℝ) (i : ℕ) := if t ≤ i then u (i-t) else 0

def window (m : ℕ) (u : ℕ → ℝ) (i : ℕ) := ∑ t ∈ range m, translate t u i

theorem conv_comm (u v : ℕ → ℝ) : conv u v = conv v u := by
  funext s
  rw [conv,conv,← sum_range_reflect (fun i => u i * v (s-i)) (s+1)]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show s+1-1-i=s-i by omega,show s-(s-i)=i by omega,mul_comm]

theorem translate_zero (u : ℕ → ℝ) (hi : i < t) : translate t u i = 0 :=
  if_neg (by omega)

theorem conv_translate (t : ℕ) (u v : ℕ → ℝ) (s : ℕ) :
    conv (translate t u) v s = translate t (conv u v) s := by
  by_cases hs : t ≤ s
  · rw [Rohrbach.translate,if_pos hs,conv,conv]
    conv_lhs =>
      enter [1]
      rw [show s+1=t+(s-t+1) by omega]
    rw [sum_range_add,sum_eq_zero (s:=range t)
      (fun i hi => by rw [translate_zero u (mem_range.mp hi),zero_mul]),zero_add]
    exact sum_congr rfl fun i _ => by
      rw [Rohrbach.translate,if_pos (by omega : t ≤ t+i),show t+i-t=i by omega,
        show s-(t+i)=s-t-i by omega]
  rw [translate_zero _ (show s < t by omega),conv]
  refine sum_eq_zero fun i hi => ?_
  have := mem_range.mp hi
  rw [translate_zero u (show i < t by omega),zero_mul]

theorem conv_window (m : ℕ) (u v : ℕ → ℝ) :
    conv (window m u) v = window m (conv u v) := by
  funext s
  rw [conv,window]
  simp only [window,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => conv_translate t u v s

theorem square_window (m : ℕ) (u : ℕ → ℝ) :
    square (window m u) = window m (window m (square u)) := by
  change conv (window m u) (window m u) = window m (window m (conv u u))
  rw [conv_window,conv_comm u,conv_window]

end
end Rohrbach
end

-- === Conjectures.RohrbachAverage ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


theorem translate_pos (hp : ∀ i, 0 ≤ u i) (t i : ℕ) : 0 ≤ translate t u i := by
  rw [Rohrbach.translate];split
  · exact hp _
  exact le_rfl

theorem window_pos (hp : ∀ i, 0 ≤ u i) (m i : ℕ) : 0 ≤ window m u i :=
  sum_nonneg fun t _ => translate_pos hp t i

theorem total_mono (hp : ∀ i, 0 ≤ u i) (hl : m ≤ n) : total m u ≤ total n u :=
  sum_le_sum_of_subset_of_nonneg (range_mono hl) fun _ _ _ => hp _

theorem total_translate (hp : ∀ i, 0 ≤ u i) (t n : ℕ) :
    total n (translate t u) ≤ total n u := by
  have h : total n (translate t u) = total (n-t) u := by
    rw [total,total]
    by_cases ht : t ≤ n
    · conv_lhs => rw [← Nat.add_sub_of_le ht,sum_range_add]
      have he : (∑ i ∈ range t, translate t u i) = 0 :=
        sum_eq_zero fun _ h => translate_zero _ (mem_range.mp h)
      rw [he,zero_add]
      exact sum_congr rfl fun i _ => by
        rw [Rohrbach.translate,if_pos (by omega : t ≤ t+i),show t+i-t=i by omega]
    rw [show n-t=0 by omega,range_zero,sum_empty]
    exact sum_eq_zero fun _ h => translate_zero _ ((mem_range.mp h).trans (by omega))
  exact h.le.trans (total_mono hp (Nat.sub_le _ _))

theorem total_window (hp : ∀ i, 0 ≤ u i) (m n : ℕ) :
    total n (window m u) ≤ m * total n u := by
  rw [total]
  simp only [window]
  rw [sum_comm]
  have h := sum_le_sum (s:=range m) (fun t _ => total_translate hp t n)
  simpa only [total,sum_const,card_range,nsmul_eq_mul] using h

theorem window_formula (u : ℕ → ℝ) (hs : m ≤ s+1) :
    window m u s = ∑ t ∈ range m, u (s-t) := by
  apply sum_congr rfl
  intro t ht
  have := mem_range.mp ht
  rw [Rohrbach.translate,if_pos (show t ≤ s by omega)]

end
end Rohrbach
end

-- === Conjectures.RohrbachAtom ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def atom (a : ℝ) (w : ℕ → ℝ) (i : ℕ) := w i + if i=0 then a else 0

theorem total_atom (a : ℝ) (w : ℕ → ℝ) (hn : 0 < n) :
    total n (atom a w) = total n w + a := by
  simp [total,atom,sum_add_distrib,hn]

theorem at_point (a : ℝ) (w : ℕ → ℝ) (hi : i ≤ s) :
    w i * w (s-i) + (if i = 0 then a*w s else 0) +
      (if i = s then a*w s else 0) ≤ atom a w i * atom a w (s-i) := by
  unfold atom
  by_cases hx : i = 0
  · subst i
    by_cases hs : s = 0
    · subst s; simp; nlinarith [sq_nonneg a]
    simp [hs,Ne.symm hs]
    linarith
  by_cases he : i = s
  · subst i
    simp [hx]
    linarith
  have : s-i ≠ 0 := by omega
  simp [hx,he,this]

theorem square_atom (a : ℝ) (w : ℕ → ℝ) (s : ℕ) :
    2*a*w s + square w s ≤ square (atom a w) s := by
  have h := sum_le_sum (s:=range (s+1))
    (fun i hi => at_point a w (show i ≤ s from Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_add_distrib,sum_add_distrib] at h
  have h₁ : (∑ i ∈ range (s+1), if i=0 then a*w s else 0) = a*w s := by simp
  have h₂ : (∑ i ∈ range (s+1), if i=s then a*w s else 0) = a*w s := by simp
  rw [h₁,h₂] at h
  unfold square
  linarith

theorem divide_sum (n : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    (∑ i ∈ range n, f i) / a = ∑ i ∈ range n, f i / a := by
  simp only [div_eq_mul_inv,sum_mul]

theorem square_div (w : ℕ → ℝ) (a : ℝ) (s : ℕ) :
    square (fun i => w i / a) s = square w s / a^2 := by
  rw [square,square,divide_sum]
  exact sum_congr rfl (fun _ _ => by rw [div_mul_div_comm,sq])

theorem total_div (w : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    total n (fun i => w i / a) = total n w / a := by
  rw [total,total,divide_sum]

end
end Rohrbach
end

-- === Conjectures.RohrbachSmoothed ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def padded (m n : ℕ) (b : ℝ) (u : ℕ → ℝ) (i : ℕ) :=
  window m u i / m + if i < 2*m then Real.sqrt (b/n) else 0

theorem pad_lo (u : ℕ → ℝ) (m n : ℕ) (b : ℝ) (i : ℕ) :
    window m u i / m ≤ padded m n b u i := by
  rw [padded]
  split <;> linarith [Real.sqrt_nonneg (b/n)]

theorem pad_pos (hu : ∀ i, 0 ≤ u i) (m n : ℕ) (b : ℝ) (i : ℕ) :
    0 ≤ padded m n b u i :=
  (div_nonneg (window_pos hu m i) (Nat.cast_nonneg _)).trans (pad_lo u m n b i)

theorem total_padded (hu : ∀ i, 0 ≤ u i) (hw : total n u ≤ 1) (hm : 0 < m)
    (b : ℝ) : total n (padded m n b u) ≤ 1 + (2:ℝ)*m*Real.sqrt (b/n) := by
  have h₁ : total n (window m u) / m ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ)),one_mul]
    exact (total_window hu m n).trans ((mul_le_mul_of_nonneg_left hw
      (Nat.cast_nonneg m)).trans_eq (mul_one _))
  let v := fun i : ℕ => if i < 2*m then Real.sqrt (b/n) else 0
  have h₂ : total n v ≤ (2:ℝ)*m*Real.sqrt (b/n) := by
    have hv : ∀ i, 0 ≤ v i := fun i => by unfold v;split <;> positivity
    have h := total_mono hv (show n ≤ max (2*m) n from le_max_right _ _)
    apply h.trans
    have he : (range (max (2*m) n)).filter (fun i => i < 2*m) = range (2*m) := by
      ext; simp only [mem_filter,mem_range];omega
    rw [total]
    simp only [v,← sum_filter,he,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact le_rfl
  unfold total padded
  rw [sum_add_distrib,← divide_sum]
  exact add_le_add h₁ h₂

theorem square_mono (hp : ∀ i, 0 ≤ u i) (hl : ∀ i, u i ≤ v i) (s : ℕ) :
    square u s ≤ square v s := by
  exact sum_le_sum fun i _ => mul_le_mul (hl _) (hl _) (hp _) ((hp _).trans (hl _))

end
end Rohrbach
end

-- === Conjectures.SumCurveCore ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

structure Profile (n : ℕ) (w : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  stop : ∀ i, n ≤ i → w i = 0

def capped (w : ℕ → ℝ) (j : ℕ) := min 1 (square w j / 2)

def score (n : ℕ) (w : ℕ → ℝ) := ∑ j ∈ range (2*n), capped w j

theorem Profile.sq_pos (h : Profile n w) (i : ℕ) : 0 ≤ square w i :=
  sum_nonneg fun _ _ => mul_nonneg (h.pos _) (h.pos _)

theorem Profile.score_pos (h : Profile n w) : 0 ≤ score n w :=
  sum_nonneg fun i _ => le_min zero_le_one (div_nonneg (h.sq_pos i) (by norm_num))

theorem score_upper (n : ℕ) (w : ℕ → ℝ) : score n w ≤ 2*(n:ℝ) := by
  have h := sum_le_sum (s:=range (2*n)) fun i _ => min_le_left (1:ℝ) (square w i / 2)
  simpa only [score,capped,sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_one] using h

theorem Profile.representations (h : Profile n w) (t z : ℕ) :
    square w z * (t:ℝ)^2 ≤ 2*(num (edge (mark (n:=n) w t) z):ℝ) := by
  let f := mark (n:=n) w t
  have hl := (lower_count f z).trans (ordered_bound f z)
  rw [Rohrbach.square,sum_mul]
  refine le_trans ?_ (by exact_mod_cast hl :
    (↑(∑ i ∈ range (z+1), amount f i * (amount f (z-i)-1)):ℝ) ≤ 2*(num (edge f z):ℝ))
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : i < n
  · by_cases hj : z-i < n
    · have h₁ := abundant (t:=t) w hi
      have h₂ := abundant (t:=t) w hj
      change (t:ℝ)*w i + 1 ≤ amount f i at h₁
      change (t:ℝ)*w (z-i) + 1 ≤ amount f (z-i) at h₂
      have h₃ : 0 ≤ (t:ℝ)*w (z-i) := mul_nonneg (Nat.cast_nonneg _) (h.pos _)
      have h₄ : 1 ≤ amount f (z-i) := by
        exact_mod_cast (by linarith : (1:ℝ) ≤ amount f (z-i))
      rw [Nat.cast_mul,Nat.cast_sub h₄,Nat.cast_one]
      rw [show w i*w (z-i)*(t:ℝ)^2 = t*w i*(t*w (z-i)) by ring]
      exact mul_le_mul (by linarith) (by linarith) h₃ (Nat.cast_nonneg _)
    rw [h.stop _ (by omega : n ≤ z-i),mul_zero,zero_mul]
    positivity
  rw [h.stop i (by omega),zero_mul,zero_mul]
  positivity

end
end SumCurve
end

-- === Conjectures.RohrbachCells ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


variable {R : ℕ}

def flat (R : ℕ) (w : ℕ → ℝ) (i : ℕ) := w (i/R)

def prev (w : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range j, w i * w (j-1-i)

theorem split_sum (m R : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m*R), f i = ∑ j ∈ range m, ∑ i ∈ range R, f (j*R+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem flat_at (w : ℕ → ℝ) (i : ℕ) (hs : s < R) : flat R w (i*R+s) = w i := by
  rw [flat,Nat.div_eq_of_lt_le (by omega : i*R ≤ i*R+s) (by rw [Nat.succ_mul];omega)]

theorem total_flat (w : ℕ → ℝ) (n R : ℕ) :
    total (n*R) (flat R w) = R * total n w := by
  rw [total,total,split_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr (s₂:=range R) (g:=fun _ => w i) rfl (fun t ht =>
    flat_at w i (mem_range.mp ht)),sum_const,card_range,nsmul_eq_mul]

theorem no_carry (w : ℕ → ℝ) (hi : i ≤ j) (hr : r < R) (ht : t ≤ r) :
    flat R w (j*R+r-(i*R+t)) = w (j-i) := by
  have hu := Nat.mul_le_mul_right R hi
  rw [show j*R+r-(i*R+t) = (j-i)*R+(r-t) by rw [Nat.sub_mul];omega]
  exact flat_at _ _ (by omega)

theorem carry (w : ℕ → ℝ) (hi : i < j) (hr : r < R) (ht : t < R-(r+1)) :
    flat R w (j*R+r-(i*R+(r+1+t))) = w (j-1-i) := by
  have hu := Nat.mul_le_mul_right R (show i+1 ≤ j from hi)
  rw [Nat.succ_mul] at hu
  rw [show j*R+r-(i*R+(r+1+t)) = (j-1-i)*R+(R-1-t) by
    rw [Nat.sub_mul,Nat.sub_mul,one_mul];omega]
  exact flat_at _ _ (by omega)

end
end Rohrbach
end

-- === Conjectures.RohrbachTriangle ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


variable {R : ℕ}

theorem cell (w : ℕ → ℝ) (hi : i < j) (hr : r < R) :
    (∑ t ∈ range R, flat R w (i*R+t) * flat R w (j*R+r-(i*R+t))) =
    ↑(r+1:ℕ) * (w i * w (j-i)) + ↑(R-(r+1):ℕ) * (w i * w (j-1-i)) := by
  conv_lhs =>
    enter [1]
    rw [← Nat.add_sub_of_le (show r+1 ≤ R from hr)]
  rw [sum_range_add]
  congr 1
  · rw [sum_congr (s₂:=range (r+1)) (g:=fun _ => w i * w (j-i)) rfl
      (fun t ht => by
        have := mem_range.mp ht
        rw [flat_at w i (show t < R by omega),no_carry w hi.le hr (by omega)]),
        sum_const,card_range,nsmul_eq_mul]
  rw [sum_congr (s₂:=range (R-(r+1))) (g:=fun _ => w i * w (j-1-i)) rfl
    (fun t ht => by
      have := mem_range.mp ht
      rw [flat_at w i (show r+1+t < R by omega),carry w hi hr this]),
      sum_const,card_range,nsmul_eq_mul]

/-- The two possible carries give linear interpolation between
neighboring convolution coefficients. -/
theorem triangle (w : ℕ → ℝ) (j : ℕ) (hr : r < R) :
    square (flat R w) (j*R+r) =
    ↑(r+1:ℕ) * square w j + ↑(R-(r+1):ℕ) * prev w j := by
  rw [square,add_assoc _ r 1,sum_range_add,split_sum]
  have he : (∑ t ∈ range (r+1), flat R w (j*R+t) * flat R w (j*R+r-(j*R+t))) =
      ↑(r+1:ℕ) * (w j * w (j-j)) := by
    rw [sum_congr (s₂:=range (r+1)) (g:=fun _ => w j * w (j-j)) rfl
      (fun t ht => by
        have := mem_range.mp ht
        rw [flat_at w j (show t < R by omega),no_carry w le_rfl hr (by omega)]),
        sum_const,card_range,nsmul_eq_mul]
  rw [he,sum_congr (s₂:=range j) rfl (fun i hi => cell w (mem_range.mp hi) hr),
    sum_add_distrib,← mul_sum,← mul_sum,square,sum_range_succ,prev]
  ring

end
end Rohrbach
end

-- === Conjectures.SumCurveRefine ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

variable {R : ℕ}

def fine (R : ℕ) (w : ℕ → ℝ) (i : ℕ) := flat R w i / Real.sqrt R

theorem Profile.finer (h : Profile n w) (hr : 0 < R) : Profile (n*R) (fine R w) := by
  refine ⟨fun i => div_nonneg (h.pos _) (Real.sqrt_nonneg _),fun i hi => ?_⟩
  rw [fine,flat,h.stop _ ((Nat.le_div_iff_mul_le hr).mpr hi),zero_div]

theorem total_fine (hr : 0 < R) (n : ℕ) (w : ℕ → ℝ) :
    total (n*R) (fine R w) = total n w * Real.sqrt R := by
  unfold fine
  rw [total_div,total_flat]
  apply (div_eq_iff (by positivity : Real.sqrt R ≠ 0)).mpr
  rw [mul_assoc,← sq,Real.sq_sqrt (by positivity),mul_comm]

theorem Profile.last (h : Profile n w) (hi : 2*n ≤ i+1) : Rohrbach.square w i = 0 := by
  refine sum_eq_zero fun j hj => ?_
  by_cases ht : n ≤ j
  · rw [h.stop _ ht,zero_mul]
  rw [h.stop (i-j) (by omega),mul_zero]

theorem Profile.prev_total (h : Profile n w) :
    ∑ i ∈ range (2*n), min 1 (prev w i / 2) = score n w := by
  have hs : (∑ i ∈ range (2*n+1), min 1 (prev w i / 2)) = score n w := by
    rw [sum_range_succ',score]
    simp [prev,capped,Rohrbach.square]
  rw [sum_range_succ] at hs
  by_cases hn : n = 0
  · subst n;simp [score]
  have hx := h.last (show 2*n ≤ 2*n-1+1 by omega)
  rw [Rohrbach.square,show 2*n-1+1=2*n by omega] at hx
  have hp : prev w (2*n) = 0 := hx
  simpa [hp] using hs

theorem smooth_cap (hr : r < R) (w : ℕ → ℝ) (i : ℕ) :
    ((r+1:ℕ):ℝ)*capped w i + ((R-(r+1):ℕ):ℝ)*min 1 (prev w i / 2)
      ≤ (R:ℝ)*capped (fine R w) (i*R+r) := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  rw [capped,capped]
  unfold fine
  rw [square_div,Real.sq_sqrt hp.le,triangle w i hr]
  rw [mul_min_of_nonneg _ _ hp.le]
  apply le_min
  · apply (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))).trans
    rw [Nat.cast_sub (show r+1 ≤ R from hr)]
    linarith
  apply (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))).trans
  exact le_of_eq (by field_simp)

end
end SumCurve
end

-- === Conjectures.SumCurvePriority ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

variable {T : Type} [Fintype T] (f : T → ℕ)

def capacity (K i : ℕ) := min K (num (edge f i))

def realRow (u : Rows n K) := u.2.val < capacity f K u.1.val

def shortage (n K : ℕ) := num (fun u : Rows n K => ¬ realRow f u)

theorem count_real (n K : ℕ) :
    num (fun u : Rows n K => realRow f u) =
      ∑ i ∈ range n, capacity f K i := by
  rw [num_pair,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  have hle : capacity f K i.val ≤ K := min_le_left _ _
  let p := fun j : Fin K => realRow f (i,j)
  let e : {j // p j} ≃ Fin (capacity f K i.val) :=
    { toFun := fun j => ⟨j.val.val,j.property⟩
      invFun := fun j => ⟨⟨j.val,j.isLt.trans_le hle⟩,j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [num_card,Fintype.card_congr e,Fintype.card_fin]

theorem Profile.shortage_bound (h : Profile n w) (t : ℕ) :
    (shortage (mark (n:=n) w t) (2*n) (t^2):ℝ) ≤ (2*n-score n w)*(t:ℝ)^2 := by
  let u := mark (n:=n) w t
  have he := num_eq (fun p : Rows (2*n) (t^2) => realRow u p)
  rw [count_real,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at he
  have hh : (∑ i ∈ range (2*n), capacity u (t^2) i : ℕ) +
      shortage u (2*n) (t^2) = (2*n)*(t^2) := he
  have hx : score n w * (t:ℝ)^2 ≤
      ((∑ i ∈ range (2*n), capacity u (t^2) i : ℕ):ℝ) := by
    rw [score,sum_mul,Nat.cast_sum]
    apply sum_le_sum
    intro i _
    rw [capacity,Nat.cast_min,Nat.cast_pow]
    have hl := h.representations t i
    change square w i * (t:ℝ)^2 ≤ 2*(num (edge u i):ℝ) at hl
    exact le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans_eq
      (one_mul _)) ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (by linarith))
  have hc := congrArg (Nat.cast : ℕ → ℝ) hh
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hc
  change (shortage u (2*n) (t^2):ℝ) ≤ _
  linarith

end
end SumCurve
end

-- === Conjectures.SumCurvePairs ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

variable {T : Type} [Fintype T] (f : T → ℕ)

abbrev Tag (T : Type) (n t : ℕ) := T ⊕ (Fin n × Bool × Fin t)

def index (f : T → ℕ) : Tag T n t → ℕ
  | .inl a => f a
  | .inr (i,b,_) => if b then i.val else 0

def codes (t : ℕ) : Fin (t^2) ≃ (Fin t × Fin t) :=
  (finCongr (sq t)).trans finProdFinEquiv.symm

abbrev Row (n t : ℕ) := Rows n (t^2)

def reserve (p : Row n t) : Tag T n t × Tag T n t :=
  (.inr (p.1,false,(codes _ p.2).1),.inr (p.1,true,(codes _ p.2).2))

omit [Fintype T] in
theorem reserve_inj : Function.Injective (reserve (T:=T) (n:=n) (t:=t)) := by
  intro p r he
  simp only [reserve,Prod.mk.injEq,Sum.inr.injEq] at he
  exact Prod.ext he.1.1 ((codes _).injective (Prod.ext he.1.2.2 he.2.2.2))

def take (K i : ℕ) : Fin (capacity f K i) ↪ {p // edge f i p} :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin,← num_card]
    exact min_le_right _ _))

def actual (p : Row n t) (hp : realRow f p) :=
  take f (t^2) p.1.val ⟨p.2.val,hp⟩

def duo (p : Row n t) : Tag T n t × Tag T n t :=
  if h : realRow f p then
    (.inl (actual f p h).val.1,.inl (actual f p h).val.2)
  else reserve p

theorem duo_real (p : Row n t) (h : realRow f p) :
    ∃ a b : T, (duo f p).1 = .inl a ∧ (duo f p).2 = .inl b := by
  rw [duo,dif_pos h]
  exact ⟨_,_,rfl,rfl⟩

theorem duo_ne (p : Row n t) : (duo f p).1 ≠ (duo f p).2 := by
  rw [duo]
  split
  · exact fun e => edge_ne (actual f p ‹_›).property (Sum.inl.inj e)
  simp [reserve]

theorem duo_score (p : Row n t) : index f (duo f p).1 + index f (duo f p).2 = p.1.val := by
  rw [duo]
  split
  · exact (actual f p ‹_›).property.1
  simp [reserve,index]

end
end SumCurve
end

-- === Conjectures.SumCurveTeam ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

variable {T : Type} [Fintype T] (f : T → ℕ)

theorem duo_inj : Function.Injective (duo (n:=n) (t:=t) f) := by
  intro p r he
  have hi : p.1 = r.1 := Fin.ext (by rw [← duo_score f p,he,duo_score])
  by_cases hp : realRow f p
  · by_cases hr : realRow f r
    · obtain ⟨x,y⟩ := p
      obtain ⟨z,w⟩ := r
      change x = z at hi
      subst z
      simp only [duo,dif_pos hp,dif_pos hr,Prod.mk.injEq,Sum.inl.injEq] at he
      have hv : (actual f (n:=n) (t:=t) (x,y) hp).val = (actual f (x,w) hr).val :=
        Prod.ext he.1 he.2
      have hu := (take f (t^2) x.val).injective (Subtype.ext hv)
      have hval := congrArg Fin.val hu
      exact Prod.ext rfl (Fin.ext hval)
    simp [duo,hp,hr,reserve] at he
  by_cases hr : realRow f r
  · simp [duo,hp,hr,reserve] at he
  rw [duo,dif_neg hp,duo,dif_neg hr] at he
  exact reserve_inj he

theorem no_swap (p r : Row n t) : duo f p ≠ (duo f r).swap := by
  intro he
  by_cases hp : realRow f p
  · by_cases hr : realRow f r
    · simp only [duo,dif_pos hp,dif_pos hr,Prod.swap,Prod.mk.injEq,Sum.inl.injEq] at he
      have h₁ := (actual f p hp).property.2
      have h₂ := (actual f r hr).property.2
      unfold ascending at h₁ h₂
      rw [he.1,he.2] at h₁
      exact h₂.not_ge h₁.le
    simp [duo,hp,hr,reserve] at he
  by_cases hr : realRow f r <;> simp [duo,hp,hr,reserve] at he

def team (p : Row n t) : Fin 2 ↪ Tag T n t where
  toFun i := if i = 0 then (duo f p).1 else (duo f p).2
  inj' := by
    intro i j he
    have hn := duo_ne f p
    fin_cases i <;> fin_cases j <;> simp_all

theorem team_inj (p r : Row n t) (he : ∀ i, ∃ j, team f p i = team f r j) : p = r := by
  obtain ⟨i,hi⟩ := he 0
  obtain ⟨j,hj⟩ := he 1
  have hn : i ≠ j := by
    intro h
    subst j
    exact (by decide : (0 : Fin 2) ≠ 1) ((team f p).injective (hi.trans hj.symm))
  fin_cases i <;> fin_cases j
  · exact (hn rfl).elim
  · exact duo_inj f (Prod.ext hi hj)
  · exact (no_swap f p r (Prod.ext hi hj)).elim
  exact (hn rfl).elim

end
end SumCurve
end

-- === Conjectures.SumCurvePlan ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

variable {T : Type} [Fintype T] (f : T → ℕ)

theorem coordinate (x : Tag T n t) (j : Fin 2) :
    num (fun p : Row n t => x = team f p j) ≤ Fintype.card (Tag T n t) := by
  fin_cases j
  · exact num_inj_card (fun p => team f p 1) (fun _ hp _ hr he =>
      duo_inj f (Prod.ext (hp.symm.trans hr) he))
  exact num_inj_card (fun p => team f p 0) (fun _ hp _ hr he =>
    duo_inj f (Prod.ext he (hp.symm.trans hr)))

theorem close (p : Row n t) :
    num (fun r => Meet (team f p) (team f r)) ≤ 4*Fintype.card (Tag T n t) := by
  let g := fun (r : Row n t) (i : Fin 2 × Fin 2) => team f p i.1 = team f r i.2
  have h : ∀ r, Meet (team f p) (team f r) → ∃ i ∈ univ, g r i := by
    rintro r ⟨i,j,hij⟩
    exact ⟨(i,j),mem_univ _,hij⟩
  apply (num_union univ g h).trans
  have h' : ∀ i, num (fun r => g r i) ≤ Fintype.card (Tag T n t) :=
    fun i => coordinate f _ _
  simpa using sum_max h'

/-- Complete each column to the same size, keeping every available
genuine pair up to the cap. Reserve pairs use separate tags. -/
def scheme (ht : 0 < t) (hc : n * (4*Fintype.card (Tag T n t)) ≤ t^2) :
    Plan true 2 n (Row n t) (Tag T n t) where
  K := t^2
  O := 4*Fintype.card (Tag T n t)
  d := 0
  posK := pow_pos ht _
  mark a := (index f a:ℤ)
  team := team f
  score p := p.1.val
  allowed _ _ := Int.natCast_nonneg _
  size := by simp [Row,Rows]
  scarce := hc
  below p := p.1.isLt
  value p := by
    rw [Fin.sum_univ_two]
    exact_mod_cast (show index f (team f p 0) + index f (team f p 1) = p.1.val from
      duo_score f p)
  recover := team_inj f
  fiber := Teams.fixed_score _ _
  nearby := close f

end
end SumCurve
end

-- === Conjectures.PostageWindow ===
section
namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

def Window (p c : ℕ) (x : ℤ) := -(c:ℤ) ≤ x ∧ x ≤ (p:ℤ)+c

theorem Window.weaken {x : ℤ} {b : ℕ} (hx : Window p c x) (hc : c ≤ b) : Window p b x := by
  unfold Window at *
  omega

theorem Window.small {x : ℤ} (hx : Window p c x) (hc : c ≤ p) :
    |(x:ℝ)| ≤ 2*(p:ℝ) := by
  unfold Window at hx
  rw [abs_le]
  exact_mod_cast (show -(2*(p:ℤ)) ≤ x ∧ x ≤ 2*(p:ℤ) from by omega)

def Margin (p c : ℕ) (y : ℝ) := -(c:ℝ) ≤ (p:ℝ)*y ∧ (p:ℝ)*y ≤ p+(c:ℝ)

theorem Margin.of_unit {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1) : Margin p c y := by
  have hc := Nat.cast_nonneg (α:=ℝ) c
  refine ⟨le_trans (by simp) (mul_nonneg (Nat.cast_nonneg _) hy),?_⟩
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hu).trans (le_add_of_nonneg_right hc)

theorem Margin.bound {y : ℝ} (hy : Margin p c y) (hp : 0 < p) (hc : c ≤ p) : |y| ≤ 2 := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hc' : (c:ℝ) ≤ p := by exact_mod_cast hc
  apply le_of_mul_le_mul_left _ hp'
  rw [← abs_of_pos hp',← abs_mul,abs_le,abs_of_pos hp']
  unfold Margin at hy
  constructor <;> linarith

theorem Inverts.windows (hi : Inverts W U d) (hp : 0 < p) (hc : c ≤ p)
    (hm : ∀ i, p ≤ M.m i ∧ M.m i ≤ p+D)
    {x : J → ℤ} {y : J → ℝ} (he : M.frac (act W x) = ran W y)
    (hy : ∀ j, Margin p c (y j)) (j : J) :
    Window p (c + drift U W D) (x j) := by
  have hb := abs_le.mp (hi.close hm he (fun j => (hy j).bound hp hc) j)
  have ha := hy j
  unfold Margin at ha
  unfold re at hb
  have hw : -((c:ℝ)+drift U W D) ≤ (x j:ℝ) ∧ (x j:ℝ) ≤ (p:ℝ)+(c+drift U W D:ℝ) :=
    by constructor <;> linarith
  unfold Window
  exact_mod_cast hw

end
end Postage
end

-- === Conjectures.PostageShape ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

abbrev Port (h : ℕ) (E : Type) := E × Fin h
abbrev Input (h : ℕ) (E : Type) := Option (Port h E)
abbrev Col (h : ℕ) (E : Type) := Option (Fin h × Input h E)

def pads (h : ℕ) (E : Type) [Fintype E] := h + (h-1)*Fintype.card (Port h E)
abbrev Extra (h : ℕ) (E : Type) [Fintype E] := Fin (pads h E)
abbrev Local (h : ℕ) (E : Type) [Fintype E] := Port h E ⊕ Extra h E
abbrev Row (h : ℕ) (E : Type) [Fintype E] := Option (Local h E)
abbrev Cell (h : ℕ) (E : Type) [Fintype E] := Postage.Lift.Row h E → Input h E → ℤ
abbrev Data (h : ℕ) (V E : Type) [Fintype E] := (V × Local h E × Input h E) → ℤ

abbrev port (a : E) (i : Fin h) : Postage.Lift.Row h E := some (.inl (a,i))
abbrev first (E : Type) (i : Fin h) : Col h E := some (i,none)

omit [DecidableEq E] in
theorem sizes (hh : 0 < h) : Fintype.card (Col h E) = Fintype.card (Postage.Lift.Row h E) := by
  have hc : h-1+1=h := by omega
  have hp := congrArg (· * Fintype.card (Port h E)) hc
  rw [add_mul,one_mul] at hp
  simp only [Col,Row,Local,Input,Extra,pads,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_sum,mul_add,mul_one]
  simp only [Port,Fintype.card_prod,Fintype.card_fin] at hp
  omega

def vec (x : Col h E → ℝ) (i : Fin h) (t : Input h E) := x (some (i,t))
def block (x : Col h E → ℤ) (i : Fin h) (t : Input h E) := x (some (i,t))

/-- The constraints needed by the lifting argument. -/
structure Layout (G : Board h V E) (o : Fin h) (L : V → Cell h E) : Prop where
  total : ∀ v x, ∑ j, ran (L v) x j = x none
  select : ∀ a v i, G.row a v = some i → ∀ x j,
    ran (L v) x (port a j) = if j ≠ o ∧ i = j then x none else 0

def stack (L : V → Cell h E) (o : Fin h) (a : E) (e : Fin h → V) :
    Postage.Lift.Row h E → Col h E → ℤ
  | r, none => if r = port a o then 1 else 0
  | r, some (i,t) => L (e i) r t

theorem stacked (L : V → Cell h E) (o : Fin h) (a : E) (e : Fin h → V)
    (x : Col h E → ℝ) (r : Postage.Lift.Row h E) :
    ran (stack L o a e) x r =
      (if r = port a o then x none else 0) + ∑ i, ran (L (e i)) (vec x i) r := by
  simp only [ran,Fintype.sum_option,Fintype.sum_prod_type,stack,vec]
  split <;> simp

end
end Postage.Lift
end

-- === Conjectures.PostageCells ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

def mode (G : Board h V E) (v : V) : Local h E → Option (Fin h × Fin h)
  | .inl (a,j) => (G.row a v).map (fun i => (j,i))
  | .inr _ => none

def entry (G : Board h V E) (o : Fin h) (f : Data h V E) (v : V)
    (r : Local h E) (t : Input h E) : ℤ :=
  match mode G v r with
  | none => f (v,r,t)
  | some (j,i) => if (j ≠ o ∧ i = j) ∧ t = none then 1 else 0

def make (G : Board h V E) (o : Fin h) (f : Data h V E) (v : V) : Cell h E
  | none, t => (if t = none then 1 else 0) - ∑ r, entry G o f v r t
  | some r, t => entry G o f v r t

theorem make_layout (G : Board h V E) (o : Fin h) (f : Data h V E) :
    Layout G o (make G o f) := by
  constructor
  · intro v x
    unfold ran
    rw [sum_comm]
    simp only [← sum_mul,← Int.cast_sum,Fintype.sum_option,make,sub_add_cancel]
    simp
  intro a v i hi x j
  simp only [ran,make,entry,mode,hi,Option.map_some]
  by_cases h : j ≠ o ∧ i = j <;> simp [h]

omit [DecidableEq E] in
theorem make_poly (G : Board h V E) (o : Fin h) (v : V) (r : Postage.Lift.Row h E)
    (t : Input h E) : Poly (fun f => make G o f v r t) := by
  have he (l : Local h E) : Poly (fun f => entry G o f v l t) := by
    unfold entry
    cases mode G v l with
    | none => exact Poly.var _
    | some x => exact Poly.const _
  cases r with
  | none => exact (Poly.const _).sub (Poly.sum univ (fun l f => entry G o f v l t) he)
  | some l => exact he l

theorem stack_poly (G : Board h V E) (o : Fin h) (a : E) (e : Fin h → V)
    (r : Postage.Lift.Row h E) (t : Col h E) : Poly (fun f => stack (make G o f) o a e r t) := by
  rcases t with _|⟨i,m⟩
  · exact Poly.const _
  exact make_poly _ _ _ _ _

end
end Postage.Lift
end

-- === Conjectures.PostageAssign ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

abbrev Index (h : ℕ) (E : Type) := Fin h × Port h E

omit [Fintype E] [DecidableEq E] in
theorem avoid (o : Fin h) (he : Fits G a e) :
    ∃ c : E → Fin h, ∀ b ≠ a, G.row b (e (c b)) = none := by
  classical
  have hw (b : E) : ∃ i, b ≠ a → G.row b (e i) = none := by
    by_cases h : b = a
    · exact ⟨o,fun hab => (hab h).elim⟩
    obtain ⟨i,hi⟩ := he.2 b h
    exact ⟨i,fun _ => hi⟩
  exact Classical.axiomOfChoice hw

def used (a : E) (c : E → Fin h) :=
  ((univ.erase a) ×ˢ (univ : Finset (Fin h))).image (fun z => (c z.1,z))

theorem spare (a : E) (c : E → Fin h) :
    pads h E = Fintype.card ↥(univ \ used a c) := by
  have hh : 0 < h := Nat.zero_lt_of_lt (c a).isLt
  have hu : (used a c).card + h = Fintype.card (Port h E) := by
    rw [used,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      card_product,card_erase_of_mem (mem_univ a),card_univ,card_univ,Fintype.card_fin,
      Fintype.card_prod,Fintype.card_fin]
    have hl := Fintype.card_pos_iff.mpr (Nonempty.intro a)
    have hh := congrArg (· * h) (show Fintype.card E-1+1 = Fintype.card E by omega)
    rw [add_mul,one_mul] at hh
    exact hh
  rw [Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_prod,Fintype.card_fin,pads]
  have ht := congrArg (· * Fintype.card (Port h E)) (show h-1+1=h by omega)
  rw [add_mul,one_mul] at ht
  unfold Port at *
  omega

theorem assign (o : Fin h) (he : Fits G a e) :
    ∃ f : Local h E → Index h E, ∀ i z, ∃ r, f r = (i,z) ∧ mode G (e i) r = none := by
  obtain ⟨c,hc⟩ := avoid o he
  let g : Extra h E ≃ ↥(univ \ used a c) :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans (spare a c))
  refine ⟨Sum.elim (fun z => (c z.1,z)) (fun l => (g l).val),?_⟩
  intro i z
  by_cases hu : (i,z) ∈ used a c
  · obtain ⟨⟨b,j⟩,hb,he⟩ := mem_image.mp hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨.inl (b,j),rfl,by simp [mode,hc b (mem_erase.mp (mem_product.mp hb).1).1]⟩
  let w : ↥(univ \ used a c) := ⟨(i,z),mem_sdiff.mpr ⟨mem_univ _,hu⟩⟩
  exact ⟨.inr (g.symm w),congrArg Subtype.val (g.apply_symm_apply w),rfl⟩

end
end Postage.Lift
end

-- === Conjectures.PostageStack ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E}

theorem Layout.total_stack (hl : Layout G o L) (a : E) (e : Fin h → V)
    (x : Col h E → ℝ) :
    ∑ r, ran (stack L o a e) x r = x none + ∑ i, x (first E i) := by
  simp only [stacked,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm]
  simp only [hl.total,vec,first]

theorem Layout.port_stack (hl : Layout G o L) (he : Fits G a e)
    (x : Col h E → ℝ) (j : Fin h) :
    ran (stack L o a e) x (port a j) =
      if j = o then x none else x (first E j) := by
  rw [stacked]
  simp only [fun i => hl.select a (e i) i (he.1 i),vec,first,port,
    Option.some.injEq,Sum.inl.injEq,Prod.mk.injEq]
  by_cases hj : j = o <;> simp [hj]

theorem stack_blocks (L : V → Cell h E) (a : E) (e : Fin h → V)
    (x : Col h E → ℤ) (hx : x none = 0) :
    act (stack L o a e) x = ∑ i, act (L (e i)) (block x i) := by
  ext r
  simp [act,Fintype.sum_option,Fintype.sum_prod_type,stack,block,hx,Finset.sum_apply]

theorem stack_injective (hl : Layout G o L) (he : Fits G a e)
    (hs : ∀ (x y : Col h E → ℝ), ran (stack L o a e) x = ran (stack L o a e) y →
      (∀ i, x (first E i) = y (first E i)) → ∀ i z, x (some (i,some z)) = y (some (i,some z))) :
    Function.Injective (ran (stack L o a e)) := by
  intro x y hxy
  have hnone : x none = y none := by
    simpa only [hl.port_stack he,ite_true] using congrFun hxy (port a o)
  have hp (j : Fin h) (hj : j ≠ o) : x (first E j) = y (first E j) := by
    simpa [hl.port_stack he,hj] using congrFun hxy (port a j)
  have hu := hl.total_stack a e x
  rw [hxy,hl.total_stack,hnone,add_right_inj,← add_sum_erase _ _ (mem_univ o),
    ← add_sum_erase _ (fun i => x (first E i)) (mem_univ o)] at hu
  rw [sum_congr (s₂ := univ.erase o) rfl (fun j hj => hp j (mem_erase.mp hj).1),
    add_left_inj] at hu
  have hn (i : Fin h) : x (first E i) = y (first E i) := by
    by_cases hi : i = o
    · subst i
      exact hu.symm
    exact hp i hi
  funext t
  rcases t with (_|⟨i,_|z⟩)
  · exact hnone
  · exact hn i
  exact hs x y hxy hn i z

end
end Postage.Lift
end

-- === Conjectures.PostageIsolate ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable [DecidableEq V]

def pick (f : Local h E → Index h E) (e : Fin h → V) : Data h V E :=
  fun x => if x.1 = e (f x.2.1).1 ∧ x.2.2 = some (f x.2.1).2 then 1 else 0

theorem pick_entry (o : Fin h) (he : Fits G a e) (f : Local h E → Index h E)
    {r : Local h E} {i : Fin h} {z : Port h E} (hr : f r = (i,z))
    (hf : mode G (e i) r = none) (j : Fin h) (w : Port h E) :
    make G o (pick f e) (e j) (some r) (some w) =
      if j = i ∧ w = z then 1 else 0 := by
  by_cases hj : j = i
  · subst j
    simp [make,entry,pick,hf,hr]
  simp only [make,entry]
  cases mode G (e j) r <;> simp [pick,hr,he.inj.eq_iff,hj]

theorem isolate (o : Fin h) (he : Fits G a e) (f : Local h E → Index h E)
    {r : Local h E} {i : Fin h} {z : Port h E} (hr : f r = (i,z))
    (hf : mode G (e i) r = none) (x : Col h E → ℝ) :
    ran (stack (make G o (pick f e)) o a e) x (some r) =
      (if some r = port a o then x none else 0) +
      (∑ j, (make G o (pick f e) (e j) (some r) none:ℝ) * x (first E j)) +
      x (some (i,some z)) := by
  rw [stacked]
  simp only [ran,Fintype.sum_option,vec,first,pick_entry o he f hr hf,sum_add_distrib]
  have hh (j : Fin h) :
      (∑ w : Port h E, ((if j = i ∧ w = z then 1 else 0 : ℤ):ℝ) *
        x (some (j,some w))) = if j = i then x (some (j,some z)) else 0 := by
    by_cases h : j = i <;> simp [h]
  simp only [hh]
  simp [add_assoc]

theorem one_stack (o : Fin h) (he : Fits G a e) :
    ∃ u, Function.Injective (ran (stack (make G o u) o a e)) := by
  obtain ⟨f,hf⟩ := assign o he
  refine ⟨pick f e,stack_injective (make_layout _ _ _) he ?_⟩
  intro x y hxy hn i z
  obtain ⟨r,hr,hfree⟩ := hf i z
  have h0 : x none = y none := by
    simpa only [(make_layout G o (pick f e)).port_stack he,ite_true] using
      congrFun hxy (port a o)
  have hx := congrFun hxy (some r)
  simp only [isolate o he f hr hfree,h0,hn,add_right_inj] at hx
  exact hx

end
end Postage.Lift
end

-- === Conjectures.PostagePrepare ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E}

abbrev Edge (G : Board h V E) := {x : E × (Fin h → V) // Fits G x.1 x.2}

def test (L : V → Cell h E) (o : Fin h) (x : Edge G) :=
  stack L o x.val.1 x.val.2

structure Prepared (G : Board h V E) (o : Fin h) (L : V → Cell h E)
    (D H : ℕ) : Prop extends Layout G o L where
  pos : 0 < D
  fact : (Fintype.card (Postage.Lift.Row h E)).factorial ∣ D
  solve : ∀ a e, Fits G a e → ∃ U d, Inverts (stack L o a e) U d ∧
    d ∣ D ∧ drift U (stack L o a e) D ≤ H

theorem prepared [Fintype V] (G : Board h V E) (o : Fin h) :
    ∃ L D H, Prepared G o L D H := by
  classical
  let F := fun (x : Edge G) (f : Data h V E) => test (make G o f) o x
  have hh := Nat.zero_lt_of_lt o.isLt
  obtain ⟨u,hu⟩ := specialize (F:=F) (sizes hh)
    (fun x r t => stack_poly G o _ _ r t) (fun x => one_stack o x.property)
  unfold Regular at hu
  choose U d hi using hu
  let L := make G o u
  let D := (Fintype.card (Postage.Lift.Row h E)).factorial * ∏ x, d x
  let b := fun x : Edge G => drift (U x) (F x u) D
  refine ⟨L,D,∑ x, b x,make_layout _ _ _,?_,dvd_mul_right _ _,?_⟩
  · exact mul_pos (Nat.factorial_pos _) (prod_pos (fun x _ => (hi x).pos))
  intro a e he
  let x : Edge G := ⟨(a,e),he⟩
  exact ⟨U x,d x,hi x,dvd_mul_of_dvd_right (dvd_prod_of_mem d (mem_univ x)) _,
    single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (mem_univ x)⟩

end
end Postage.Lift
end

-- === Conjectures.PostageCodec ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

theorem encode (hq : 0 < q) (hk : k < q^h) :
    ∃ x : Fin h → ℕ, (∀ i, x i < q) ∧ ∑ i, q^i.val * x i = k := by
  induction h generalizing k with
  | zero =>
    refine ⟨Fin.elim0,fun i => i.elim0,?_⟩
    simp at hk
    simp [hk]
  | succ h ih =>
    have hb : k / q < q^h := by rwa [Nat.div_lt_iff_lt_mul hq,← pow_succ]
    obtain ⟨x,hx,he⟩ := ih hb
    refine ⟨Fin.cons (k%q) x,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using Nat.mod_lt k hq
      simpa using hx j
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,Fin.cons_zero,one_mul,Fin.val_succ,Fin.cons_succ,
      pow_succ',mul_assoc,← mul_sum,he,Nat.mod_add_div]

theorem decode_slot (hq : 0 < q) (hk : k < (s*q)^h) :
    ∃ (l : ℕ) (x : Fin h → ℕ), l < s^h ∧ (∀ i, x i < q) ∧
      l*q^h + ∑ i, q^i.val * x i = k := by
  have ht := pow_pos hq h
  obtain ⟨x,hx,he⟩ := encode hq (Nat.mod_lt k ht)
  exact ⟨k/q^h,x,(Nat.div_lt_iff_lt_mul ht).mpr (by rwa [← mul_pow]),hx,
    by rw [he,Nat.div_add_mod' k]⟩

theorem digit_small {i : Fin h} (hq : 0 < q) (hk : k < q) :
    q^i.val * k < q^h :=
  calc
    _ < q^i.val * q := Nat.mul_lt_mul_of_pos_left hk (pow_pos hq _)
    _ = q^(i.val+1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hq i.isLt

end
end Postage.Lift
end

-- === Conjectures.PostageOffset ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

def atSlot (G : Board h V E) (o : Fin h) (q : ℕ) (v : V) (k : ℕ)
    (a : E) : ℕ :=
  match G.row a v with
  | none => 0
  | some i => (if i = o then G.slot a v * q^h else 0) + q^i.val * k

def offset (G : Board h V E) (o : Fin h) (q : ℕ) (v : V) (k : ℕ) :
    Postage.Lift.Row h E → ℤ
  | none => -∑ a, (atSlot G o q v k a:ℤ)
  | some (.inl (a,j)) => if j = o then atSlot G o q v k a else 0
  | some (.inr _) => 0

def net (G : Board h V E) (o : Fin h) (q : ℕ) (e : Fin h → V) (x : Fin h → ℕ) :=
  ∑ i, offset G o q (e i) (x i)

omit [DecidableEq E] in
theorem offset_sum (G : Board h V E) (o : Fin h) (q : ℕ) (v : V) (k : ℕ) :
    (∑ r, offset G o q v k r) = 0 := by
  simp [Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type,offset]

omit [DecidableEq E] in
theorem net_sum (G : Board h V E) (o : Fin h) (q : ℕ) (e : Fin h → V)
    (x : Fin h → ℕ) : (∑ r, net G o q e x r) = 0 := by
  simp only [net,Finset.sum_apply]
  rw [sum_comm]
  simp only [offset_sum,sum_const_zero]

omit [DecidableEq E] in
theorem port_net {l : ℕ} (he : Fits G a e) (hs : ∀ i, G.slot a (e i) = l)
    (o : Fin h) (q : ℕ) (x : Fin h → ℕ) (j : Fin h) :
    net G o q e x (port a j) =
      if j = o then ((l*q^h + ∑ i, q^i.val*x i:ℕ):ℤ) else 0 := by
  by_cases hj : j = o
  · subst j
    simp [net,Finset.sum_apply,port,offset,atSlot,he.1,hs,sum_add_distrib]
  simp [net,Finset.sum_apply,port,offset,hj]

end
end Postage.Lift
end

-- === Conjectures.PostageRoom ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

def span (h : ℕ) (E : Type) [Fintype E] (D : ℕ) := Fintype.card (Postage.Lift.Row h E)*D
def cost (h : ℕ) (E : Type) [Fintype E] := (Fintype.card E+1) * 2^h
def charge (h : ℕ) (E : Type) [Fintype E] (D : ℕ) :=
  Fintype.card (Postage.Lift.Row h E)*(span h E D*(h*cost h E))

structure Room (M : Moduli (Postage.Lift.Row h E)) (s p q D : ℕ) : Prop where
  pos : 0 < p
  base : 0 < q
  near : ∀ r, p ≤ M.m r ∧ M.m r ≤ p + span h E D
  div : ∀ r, (D:ℤ) ∣ (M.m r:ℤ)-1
  slots : ∀ r, M.m r ≤ (s*q)^h
  cap : (s*q)^h ≤ 2^h*p

omit [Fintype E] [DecidableEq E] in
theorem slot_bound (hs : Suitable G pos s) (hq : 0 < q) (hk : k < q)
    (v : V) (o : Fin h) (a : E) : atSlot G o q v k a ≤ (s*q)^h := by
  rw [atSlot,mul_pow]
  cases G.row a v with
  | none => exact Nat.zero_le _
  | some i =>
    have ht := Nat.mul_le_mul_right (q^h) (show G.slot a v + 1 ≤ s^h from hs.2 a v)
    rw [add_mul,one_mul] at ht
    have hd := digit_small (i:=i) hq hk
    change (if i = o then G.slot a v * q^h else 0) + q^i.val * k ≤ _
    split <;> omega

omit [DecidableEq E] in
theorem Room.offset_bound (hm : Room M s p q D) (hs : Suitable G pos s)
    (hk : k < q) (v : V) (o : Fin h) (r : Postage.Lift.Row h E) :
    (offset G o q v k r).natAbs ≤ cost h E*p := by
  have ha (a : E) := (slot_bound hs hm.base hk v o a).trans hm.cap
  have he : cost h E*p = Fintype.card E * (2^h*p) + 2^h*p := by rw [cost,add_mul,one_mul,
      add_mul,mul_assoc]
  rw [he]
  rcases r with _| (⟨a,j⟩|l)
  · simp only [offset,Int.natAbs_neg,← Nat.cast_sum,Int.natAbs_natCast]
    refine le_trans ?_ (Nat.le_add_right _ _)
    simpa using sum_le_sum (s:=univ) (fun a _ => ha a)
  · by_cases hj : j = o
    · simp only [offset,hj,ite_true,Int.natAbs_natCast]
      exact (ha a).trans (Nat.le_add_left _ _)
    simp [offset,hj]
  simp [offset]

omit [DecidableEq E] in
theorem Room.net_bound (hm : Room M s p q D) (hs : Suitable G pos s)
    {x : Fin h → ℕ} (hx : ∀ i, x i < q) (e : Fin h → V) (o : Fin h) (r : Postage.Lift.Row h E) :
    |re (net G o q e x) r| ≤ ((h*cost h E:ℕ):ℝ)*p := by
  simp only [re,net,Finset.sum_apply,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : ((h*cost h E:ℕ):ℝ)*p = ∑ _ : Fin h, ((cost h E*p:ℕ):ℝ) := by
    simp [mul_assoc]
  rw [he]
  apply sum_le_sum
  intro i _
  simpa using (Nat.cast_le (α:=ℝ)).mpr (hm.offset_bound hs (hx i) (e i) o r)

end
end Postage.Lift
end

-- === Conjectures.PostageCarry ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Postage.Lift.Row h E → ℤ} {x : Fin h → ℕ}

def Bounded (M : Moduli (Postage.Lift.Row h E)) (z : Postage.Lift.Row h E → ℤ) :=
  ∀ i, 0 ≤ z i ∧ z i < M.m i

def remainder (M : Moduli (Postage.Lift.Row h E)) (z : Postage.Lift.Row h E → ℤ) (n : ℕ) (a : E) (o : Fin h) :=
  (n:ℝ) / M.volume - h - ∑ i ∈ univ.erase o, M.frac z (port a i)

omit [DecidableEq E] in
theorem Bounded.unit (hz : Bounded M z) (i : Postage.Lift.Row h E) :
    0 ≤ M.frac z i ∧ M.frac z i < 1 := by
  obtain ⟨hl,hu⟩ := hz i
  rw [Moduli.frac]
  refine ⟨div_nonneg (by exact_mod_cast hl) (M.real_pos i).le,?_⟩
  rw [div_lt_one (M.real_pos i)]
  exact_mod_cast hu

omit [DecidableEq E] in
theorem carry (hh : 2 ≤ h) (hz : Bounded M z) (n : ℕ) (a : E) (o : Fin h) :
    ((n/M.volume:ℕ):ℤ) - h - h < ⌊remainder M z n a o⌋ ∧
    ⌊remainder M z n a o⌋ ≤ ((n/M.volume:ℕ):ℤ) - h := by
  have hc : (univ.erase o).card = h-1 := by simp
  have hn : (univ.erase o).Nonempty := card_pos.mp (by rw [hc];omega)
  have ht := sum_lt_sum_of_nonempty hn (fun i _ => (hz.unit (port a i)).2)
  rw [sum_const,hc,nsmul_eq_mul,mul_one,Nat.cast_sub (by omega),Nat.cast_one] at ht
  have hl : 0 ≤ ∑ i ∈ univ.erase o, M.frac z (port a i) :=
    sum_nonneg (fun i _ => (hz.unit _).1)
  have hu : (n:ℝ) / M.volume < ((n/M.volume:ℕ):ℝ) + 1 := by
    rw [div_lt_iff₀ M.real_vol,add_mul,one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a:=n) M.vol_pos)
  have hv : ((n/M.volume:ℕ):ℝ) ≤ (n:ℝ) / M.volume := Nat.cast_div_le
  rw [Int.lt_iff_add_one_le,Int.le_floor,Int.floor_le_iff]
  unfold remainder
  simp only [Int.cast_add,Int.cast_sub,Int.cast_one,Int.cast_natCast]
  constructor <;> linarith

omit [DecidableEq E] in
theorem Room.fee (hm : Room M s p q D) (hs : Suitable G pos s)
    (hx : ∀ i, x i < q) (e : Fin h → V) (o : Fin h) :
    |(p:ℝ) * ∑ r, M.frac (net G o q e x) r| ≤ (charge h E D:ℝ) := by
  have hb := M.approx hm.near (hm.net_bound hs hx e o)
  have hz : (∑ r, re (net G o q e x) r) = 0 := by
    simp only [re,← Int.cast_sum,net_sum,Int.cast_zero]
  rw [hz,sub_zero] at hb
  simp only [Nat.cast_mul] at hb
  simp only [charge,Nat.cast_mul]
  exact hb

end
end Postage.Lift
end

-- === Conjectures.PostageShift ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Postage.Lift.Row h E → ℤ} {x : Fin h → ℕ}

variable {U : Col h E → Postage.Lift.Row h E → ℤ} {d : ℕ} {Z : Postage.Lift.Row h E → ℤ}

def adjust (a : E) (o : Fin h) (Z : Postage.Lift.Row h E → ℤ) (b : ℤ) (v : Col h E → ℝ) :
    Col h E → ℤ
  | none => 0
  | some (i,none) => if i = o then b + ∑ r, Z r - ∑ j ∈ univ.erase o, Z (port a j)
    else Z (port a i)
  | some (i,some w) => -⌊v (some (i,some w))⌋

omit [DecidableEq E] in
theorem adjust_sum (a : E) (o : Fin h) (Z : Postage.Lift.Row h E → ℤ) (b : ℤ) (v : Col h E → ℝ) :
    (∑ i, re (adjust a o Z b v) (first E i)) = b + ∑ r, re Z r := by
  rw [← add_sum_erase _ _ (mem_univ o)]
  have he (i : Fin h) (hi : i ∈ univ.erase o) :
      re (adjust a o Z b v) (first E i) = re Z (port a i) := by
    simp [re,adjust,(mem_erase.mp hi).1]
  rw [sum_congr rfl he]
  simp only [re,adjust,ite_true,Int.cast_sub,Int.cast_add,Int.cast_sum]
  ring

theorem shift (hl : Layout G o L) (he : Fits G a e) (hi : Inverts (stack L o a e) U d)
    (hZ : Z (port a o) = 0) (M : Moduli (Postage.Lift.Row h E)) (b : ℤ) :
    ∃ t : Col h E → ℤ,
      let y := start M U d Z + re t
      y none = 0 ∧
      (∑ j, y (first E j)) = (b:ℝ) + ∑ r, M.frac Z r ∧
      (∀ j ≠ o, y (first E j) = M.frac Z (port a j)) ∧
      ∀ i w, 0 ≤ y (some (i,some w)) ∧ y (some (i,some w)) ≤ 1 := by
  let v := start M U d Z
  have hv : ran (stack L o a e) v = M.frac Z - re Z := hi.solve _
  have h0 : v none = 0 := by
    have h := congrFun hv (port a o)
    rw [hl.port_stack he] at h
    simpa [Moduli.frac,re,hZ] using h
  refine ⟨adjust a o Z b v,?_⟩
  dsimp only
  change (v + _) none = _ ∧ (∑ j, (v + _) (first E j)) = _ ∧ _
  refine ⟨by simp [re,adjust,h0],?_,?_,?_⟩
  · have hu := hl.total_stack a e v
    rw [hv,h0,zero_add] at hu
    simp only [Pi.add_apply,sum_add_distrib,adjust_sum,← hu,Pi.sub_apply,sum_sub_distrib]
    ring
  · intro j hj
    have h := congrFun hv (port a j)
    rw [hl.port_stack he] at h
    change v (first E j) + re _ _ = _
    simp [hj,re,first,adjust] at h ⊢
    linarith
  intro i w
  let u := v (some (i,some w))
  change 0 ≤ u + ((-⌊u⌋:ℤ):ℝ) ∧ u + ((-⌊u⌋:ℤ):ℝ) ≤ 1
  rw [Int.cast_neg]
  constructor <;> linarith [Int.floor_le u,Int.lt_floor_add_one u]

end
end Postage.Lift
end

-- === Conjectures.PostageNormalize ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Postage.Lift.Row h E → ℤ} {x : Fin h → ℕ}

variable {U : Col h E → Postage.Lift.Row h E → ℤ} {d : ℕ} {Z : Postage.Lift.Row h E → ℤ}

theorem rounded {u c w : ℝ} (hc : |(p:ℝ)*c| ≤ w) :
    -w ≤ (p:ℝ)*(u-⌊u⌋-c) ∧ (p:ℝ)*(u-⌊u⌋-c) ≤ p+w := by
  have ha : 0 ≤ (p:ℝ)*(u-⌊u⌋) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Int.floor_le u))
  have hb := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) p)
    (show u-⌊u⌋ ≤ 1 by linarith [Int.lt_floor_add_one u])
  simp only [mul_sub (p:ℝ) (u-⌊u⌋) c]
  have h := abs_le.mp hc
  constructor <;> linarith

theorem normalized {b : ℤ} {r : Postage.Lift.Row h E → ℤ}
    (hv : (n:ℤ) - M.pack z = M.volume*b) (w : ℤ) :
    ((b-h-w:ℤ):ℝ) + ∑ j, M.frac (z-r) j =
      (n:ℝ)/M.volume - h - w - ∑ j, M.frac r j := by
  have he : (n:ℝ)/M.volume - (M.pack z:ℝ)/M.volume = (b:ℝ) := by
    rw [← sub_div,div_eq_iff M.real_vol.ne',mul_comm]
    exact_mod_cast hv
  rw [M.packed] at he
  rw [M.frac_sub]
  simp only [Pi.sub_apply,sum_sub_distrib,Int.cast_sub,Int.cast_natCast]
  linarith

omit [DecidableEq E] in
theorem in_margin {y : Col h E → ℝ} (hz : Bounded M z)
    (hm : Room M s p q D) (hs : Suitable G pos s) (hx : ∀ i, x i < q)
    (h0 : y none = 0)
    (ht : (∑ j, y (first E j)) = (n:ℝ)/M.volume - h - ⌊remainder M z n a o⌋ -
      ∑ j, M.frac (net G o q e x) j)
    (hf : ∀ j ≠ o, y (first E j) = M.frac z (port a j))
    (hw : ∀ i w, 0 ≤ y (some (i,some w)) ∧ y (some (i,some w)) ≤ 1) :
    ∀ j, Margin p (charge h E D) (y j) := by
  rintro (_|⟨i,_|w⟩)
  · rw [h0]
    exact Margin.of_unit le_rfl zero_le_one
  · change Margin _ _ (y (first E i))
    by_cases hi : i = o
    · subst i
      rw [← add_sum_erase _ _ (mem_univ o),sum_congr rfl
        (fun j hj => hf j (mem_erase.mp hj).1)] at ht
      have hy : y (first E o) = remainder M z n a o - ⌊remainder M z n a o⌋ -
          ∑ j, M.frac (net G o q e x) j := by
        unfold remainder at *
        linarith
      rw [hy]
      exact rounded (hm.fee hs hx e o)
    rw [hf _ hi]
    exact Margin.of_unit (hz.unit _).1 (hz.unit _).2.le
  exact Margin.of_unit (hw _ _).1 (hw _ _).2

end
end Postage.Lift
end

-- === Conjectures.PostageAdjust ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Postage.Lift.Row h E → ℤ} {x : Fin h → ℕ}

variable {U : Col h E → Postage.Lift.Row h E → ℤ} {d : ℕ} {Z : Postage.Lift.Row h E → ℤ}

def width (h : ℕ) (E : Type) [Fintype E] (D H : ℕ) :=
  charge h E D + Fintype.card (Postage.Lift.Row h E)*H

theorem Prepared.adjusted (hl : Prepared G o L D H) (he : Fits G a e)
    (hm : Room M s p q D) (hs : Suitable G pos s) (hx : ∀ i, x i < q)
    (hz : Bounded M z) (hv : (M.volume:ℤ) ∣ (n:ℤ) - M.pack z)
    (hslot : ∀ j, net G o q e x (port a j) = if j = o then z (port a o) else 0)
    (hi : Inverts (stack L o a e) U d) :
    ∃ t : Col h E → ℤ,
      let y := start M U d (z - net G o q e x) + re t
      y none = 0 ∧ (∀ j, Margin p (charge h E D) (y j)) ∧
      (∑ j, y (first E j)) = (n:ℝ)/M.volume - h - ⌊remainder M z n a o⌋ -
        ∑ j, M.frac (net G o q e x) j := by
  obtain ⟨b,hb⟩ := hv
  let r := net G o q e x
  have h0 : (z-r) (port a o) = 0 := by simp [r,hslot]
  obtain ⟨t,ht,hu,hf,hw⟩ := shift hl.toLayout he hi h0 M (b-h-⌊remainder M z n a o⌋)
  rw [normalized (r:=r) hb] at hu
  refine ⟨t,ht,in_margin hz hm hs hx ht hu ?_ hw,hu⟩
  intro j hj
  rw [hf j hj]
  simp [Moduli.frac,r,hslot,hj]

omit [DecidableEq E] in
theorem span_drift (U : Col h E → Postage.Lift.Row h E → ℤ) (W : Postage.Lift.Row h E → Col h E → ℤ) :
    drift U W (span h E D) = Fintype.card (Postage.Lift.Row h E)*drift U W D := by
  unfold drift span
  ring

theorem Layout.pin (hl : Layout G o L) (he : Fits G a e)
    {X : Col h E → ℤ} {y : Col h E → ℝ} (hy : y none = 0)
    (hv : M.frac (act (stack L o a e) X) = ran (stack L o a e) y) :
    X none = 0 := by
  have ht := congrFun hv (port a o)
  simp only [hl.port_stack he,ite_true,hy] at ht
  have hh := M.cancel (act (stack L o a e) X) (port a o)
  rw [ht,mul_zero,← ran_int,hl.port_stack he] at hh
  simpa [re] using hh.symm

end
end Postage.Lift
end

-- === Conjectures.PostageExact ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Postage.Lift.Row h E → ℤ} {x : Fin h → ℕ}

variable {U : Col h E → Postage.Lift.Row h E → ℤ} {d : ℕ} {Z : Postage.Lift.Row h E → ℤ}

def value (G : Board h V E) (o : Fin h) (L : V → Cell h E) (M : Moduli (Postage.Lift.Row h E))
    (q : ℕ) (v : V) (j : ℕ) (u : Input h E → ℤ) :=
  M.volume * (G.mark v + 1) + M.pack (act (L v) u + offset G o q v j)

theorem pack_sum {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Moduli I) (f : J → I → ℤ) :
    ∑ j, M.pack (f j) = M.pack (∑ j, f j) := by
  simp only [Moduli.pack,Finset.sum_apply,mul_sum]
  rw [sum_comm]

theorem sum_values (G : Board h V E) (o : Fin h) (L : V → Cell h E) (M : Moduli (Postage.Lift.Row h E))
    (a : E) (e : Fin h → V) (q : ℕ) (x : Fin h → ℕ) (X : Col h E → ℤ) (h0 : X none = 0) :
    (∑ i, value G o L M q (e i) (x i) (block X i)) =
    (M.volume:ℤ) * ((∑ i, G.mark (e i)) + h) +
      M.pack (act (stack L o a e) X + net G o q e x) := by
  rw [stack_blocks L a e X h0]
  simp only [value,sum_add_distrib,← mul_sum,pack_sum,net,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]

theorem finish (hl : Layout G o L) (he : Fits G a e)
    {X : Col h E → ℤ} {y : Col h E → ℝ} (hy : y none = 0)
    (hv : M.frac (act (stack L o a e) X) = ran (stack L o a e) y)
    (ht : (∑ j, y (first E j)) = (n:ℝ)/M.volume - h - ((∑ i, G.mark (e i):ℤ):ℝ) -
      ∑ j, M.frac (net G o q e x) j) :
    (∑ i, value G o L M q (e i) (x i) (block X i)) = n := by
  rw [sum_values G o L M a e q x X (hl.pin he hy hv)]
  apply (Int.cast_injective (α:=ℝ))
  apply (div_left_inj' M.real_vol.ne').mp
  rw [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_natCast,
    Int.cast_natCast,add_div,mul_div_cancel_left₀ _ M.real_vol.ne',M.packed,
    M.frac_add,hv]
  simp only [Pi.add_apply,sum_add_distrib,hl.total_stack,hy,ht]
  ring

end
end Postage.Lift
end

-- === Conjectures.SumCurveLiftWitness ===
section
namespace SumCurve.Lifting
open Postage Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Postage.Lift.Row h E → ℤ} {x : Fin h → ℕ}

/-- Record the property of the selected team even after lifting. -/
def GoodOn (G : Board h V E) (s : ℕ) (R : (Fin h → V) → Prop) (m : ℕ) :=
  ∃ a, ∀ z : ℤ, (m:ℤ) - h - h < z → z ≤ (m:ℤ) - h →
    ∀ l : ℕ, l < s^h → ∃ e, Fits G a e ∧ (∀ i, G.slot a (e i) = l) ∧
      (∑ i, G.mark (e i)) = z ∧ R e

theorem hit {R : (Fin h → V) → Prop} (hh : 2 ≤ h) (hl : Prepared G o L D H)
    (hm : Room M s p q D) (hs : Suitable G pos s) (hp : charge h E D ≤ p)
    (hg : GoodOn G s R (n/M.volume)) :
    ∃ (e : Fin h → V) (x : Fin h → ℕ) (X : Col h E → ℤ),
      R e ∧ (∀ i, x i < q) ∧ (∀ j, Window p (width h E D H) (X j)) ∧
      (∑ i, value G o L M q (e i) (x i) (block X i)) = n := by
  obtain ⟨z,hz,hv⟩ := M.represent (n:ℤ)
  obtain ⟨a,ha⟩ := hg
  obtain ⟨hu,hw⟩ := carry hh (show Bounded M z from hz) n a o
  obtain ⟨hn,ht⟩ := hz (port a o)
  have hj := hm.slots (port a o)
  have hk : (z (port a o)).toNat < (s*q)^h := by omega
  obtain ⟨l,x,hll,hx,heq⟩ := decode_slot hm.base hk
  obtain ⟨e,he,hes,het,hr⟩ := ha _ hu hw l hll
  have hslot (j : Fin h) :
      net G o q e x (port a j) = if j = o then z (port a o) else 0 := by
    rw [port_net he hes,heq,Int.toNat_of_nonneg hn]
  obtain ⟨U,d,hi,hd,hD⟩ := hl.solve a e he
  obtain ⟨t,h0,hb,hsum⟩ := hl.adjusted he hm hs hx hz hv hslot hi
  have hm' (r : Postage.Lift.Row h E) : (d:ℤ) ∣ (M.m r:ℤ)-1 :=
    dvd_trans (by exact_mod_cast hd : (d:ℤ) ∣ D) (hm.div r)
  obtain ⟨X,hX⟩ := hi.lift hm' (z - net G o q e x) t
  refine ⟨e,x,X,hr,hx,fun j => ?_,finish hl.toLayout he h0 hX ?_⟩
  · apply (hi.windows hm.pos hp hm.near hX hb j).weaken
    rw [span_drift,width]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hD) _
  rwa [het]

end
end SumCurve.Lifting
end

-- === Conjectures.SumCurveSeating ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Postage.Place.Stage

variable {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage true h n m S T X)

theorem good_on (hh : 0 < h) (hn : 0 < n) (ω : G.Ω) {F : G.Edge → Fin (s^h)} (hf : G.Assigned ω s F)
    (k : ℕ) (hk : k ≤ n*G.b^h) (he : k ∉ exceptions h n (G.b^h) (G.missing s ω)) :
    Lifting.GoodOn (G.board ω F) s (fun v => ∃ p, ∀ i, (v i).1.1 = G.P.team p i) k := by
  have hu := G.lower_U
  have ha : k/n < G.U := by
    have hm := remainder_large hn hk he
    have hl := Nat.div_add_mod k n
    have hx : n*(k/n) < k := by omega
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hn) (lt_of_lt_of_le hx (hk.trans hu))
  let a : Fin G.U := ⟨k/n,ha⟩
  refine ⟨a,?_⟩
  intro z h₁ h₂ l hl
  obtain ⟨i,hi,hz,hb⟩ := corridor hn hk hu he z h₁ h₂
  obtain ⟨e,⟨hc,hp⟩,hv⟩ := hf i hi ⟨l,hl⟩
  have hval : G.value ω e = i.val := congrArg Fin.val hp
  have hbucket : G.bucket ω e = a.val := by rw [bucket,hval,hb]
  refine ⟨G.vertex e,G.fits ω F a hc hbucket,?_,?_,⟨e.1,fun _ => rfl⟩⟩
  · intro j
    simp only [board,G.found ω a hc hbucket,hv]
  change (∑ j, G.mark ω (G.vertex e j)) = z
  rw [G.sum_mark,hval,hz]

def errors (Q : ℕ) := 16 + 80 * (Q+1)^2

theorem omitted (hb : 0 < b) (P : ℕ) (hp : P ≤ 2*u^2)
    {U : ℕ} {B : Finset (Fin U)} (hd : B.card ≤ 10*(Q+1)^2*b^2) :
    (exceptions 2 n (b^2) B).card * P ≤ errors Q * (b*u)^2 := by
  have ht : (exceptions 2 n (b^2) B).card ≤ (8 + 40*(Q+1)^2)*b^2 := by
    apply (exceptions_count _ _ _ _).trans
    have hz := pow_pos hb 2
    rw [mul_assoc 10] at hd
    rw [add_mul 8,mul_assoc 40]
    omega
  exact (Nat.mul_le_mul ht hp).trans_eq (by unfold errors;ring)

end
end SumCurve
end

-- === Conjectures.PostagePositive ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Postage.Lift.Row h E → ℤ} {x : Fin h → ℕ}

def budget (A : Cell h E) := norm A * 2 + cost h E

def barrier (A : Cell h E) (D b : ℕ) :=
  b + Fintype.card (Postage.Lift.Row h E)*(span h E D * budget A)

omit [DecidableEq E] in
theorem Room.row_bound (hm : Room M s p q D) (hs : Suitable G pos s)
    (hk : k < q) {X : Input h E → ℤ} (hX : ∀ t, Window p b (X t))
    (hb : b ≤ p) (A : Cell h E) (v : V) (r : Postage.Lift.Row h E) :
    |re (act A X + offset G o q v k) r| ≤ (budget A:ℝ)*p := by
  have hu : |re (act A X) r| ≤ (norm A:ℝ) * (2*p) := by
    rw [← ran_int]
    exact ran_bound A (by positivity) (fun t => (hX t).small hb) r
  have hv : |re (offset G o q v k) r| ≤ (cost h E:ℝ)*p := by
    simpa [re] using (Nat.cast_le (α:=ℝ)).mpr (hm.offset_bound hs hk v o r)
  have he : re (act A X + offset G o q v k) r =
      re (act A X) r + re (offset G o q v k) r := by simp [re]
  rw [he,budget,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,mul_assoc]
  exact (abs_add_le _ _).trans (add_le_add hu hv)

omit [DecidableEq E] in
theorem Layout.row_sum (hl : Layout G o L) (q k : ℕ) (v : V) (X : Input h E → ℤ) :
    (∑ r, re (act (L v) X + offset G o q v k) r) = (X none:ℝ) := by
  have he : re (act (L v) X + offset G o q v k) =
      ran (L v) (re X) + re (offset G o q v k) := by
    ext r
    rw [ran_int]
    simp [re]
  rw [he]
  simp only [Pi.add_apply,sum_add_distrib,hl.total,re,← Int.cast_sum,offset_sum,
    Int.cast_zero,add_zero]

theorem Layout.positive (hl : Layout G o L) (hm : Room M s p q D)
    (hs : Suitable G pos s) (hk : k < q) {X : Input h E → ℤ}
    (hX : ∀ t, Window p b (X t)) (v : V)
    (hp : barrier (L v) D b ≤ p) (hv : 0 ≤ G.mark v) :
    0 ≤ value G o L M q v k X := by
  have hb : b ≤ p := (Nat.le_add_right _ _).trans hp
  have ht := abs_le.mp (M.approx hm.near (hm.row_bound (o:=o) hs hk hX hb (L v) v))
  rw [hl.row_sum] at ht
  have ha : (b:ℝ) + Fintype.card (Postage.Lift.Row h E)*(span h E D*(budget (L v):ℝ)) ≤ (p:ℝ) := by
    unfold barrier at hp
    exact_mod_cast hp
  have hz : -(b:ℝ) ≤ (X none:ℝ) := by exact_mod_cast (hX none).1
  have hr : (-1:ℝ) ≤ (M.pack (act (L v) X + offset G o q v k):ℝ)/M.volume := by
    rw [M.packed]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm.pos : 0 < (p:ℝ))
    linarith
  rw [le_div_iff₀ M.real_vol,neg_one_mul] at hr
  have hc : -(M.volume:ℤ) ≤ M.pack (act (L v) X + offset G o q v k) := by exact_mod_cast hr
  rw [value,mul_add,mul_one]
  linarith [mul_nonneg (Int.natCast_nonneg M.volume) hv]

end
end Postage.Lift
end

-- === Conjectures.PostageHit ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Postage.Lift.Row h E → ℤ} {x : Fin h → ℕ}

theorem Prepared.hit (hh : 2 ≤ h) (hl : Prepared G o L D H)
    (hm : Room M s p q D) (hs : Suitable G pos s) (hp : charge h E D ≤ p)
    (hg : Good G s (n/M.volume)) :
    ∃ (e : Fin h → V) (x : Fin h → ℕ) (X : Col h E → ℤ),
      (∀ i, x i < q) ∧ (∀ j, Window p (width h E D H) (X j)) ∧
      (∑ i, value G o L M q (e i) (x i) (block X i)) = n := by
  obtain ⟨z,hz,hv⟩ := M.represent (n:ℤ)
  obtain ⟨a,ha⟩ := hg
  obtain ⟨hu,hw⟩ := carry hh (show Bounded M z from hz) n a o
  obtain ⟨hn,ht⟩ := hz (port a o)
  have hj := hm.slots (port a o)
  have hk : (z (port a o)).toNat < (s*q)^h := by omega
  obtain ⟨l,x,hll,hx,heq⟩ := decode_slot hm.base hk
  obtain ⟨e,he,hes,het⟩ := ha _ hu hw l hll
  have hslot (j : Fin h) :
      net G o q e x (port a j) = if j = o then z (port a o) else 0 := by
    rw [port_net he hes,heq,Int.toNat_of_nonneg hn]
  obtain ⟨U,d,hi,hd,hD⟩ := hl.solve a e he
  obtain ⟨t,h0,hb,hsum⟩ := hl.adjusted he hm hs hx hz hv hslot hi
  have hm' (r : Postage.Lift.Row h E) : (d:ℤ) ∣ (M.m r:ℤ)-1 :=
    dvd_trans (by exact_mod_cast hd : (d:ℤ) ∣ D) (hm.div r)
  obtain ⟨X,hX⟩ := hi.lift hm' (z - net G o q e x) t
  refine ⟨e,x,X,hx,fun j => ?_,finish hl.toLayout he h0 hX ?_⟩
  · apply (hi.windows hm.pos hp hm.near hX hb j).weaken
    rw [span_drift,width]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hD) _
  rwa [het]

end
end Postage.Lift
end

-- === Conjectures.PostageStamps ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

variable {n l : ℕ} {z : Postage.Lift.Row h E → ℤ} {x : Fin h → ℕ}

abbrev Choices (h p b q : ℕ) (V E : Type) :=
  V × Fin q × (Input h E → Fin (p+2*b+1))

def param (G : Board h V E) (o : Fin h) (L : V → Cell h E) (M : Moduli (Postage.Lift.Row h E))
    (q p b : ℕ) (f : Choices h p b q V E) :=
  value G o L M q f.1 f.2.1 (fun t => ((f.2.2 t).val:ℤ)-b)

variable [Fintype V]

def stamps (G : Board h V E) (o : Fin h) (L : V → Cell h E) (M : Moduli (Postage.Lift.Row h E))
    (q p b : ℕ) := univ.image (param G o L M q p b)

theorem stamps_card (G : Board h V E) (o : Fin h) (L : V → Cell h E) (M : Moduli (Postage.Lift.Row h E))
    (q p b : ℕ) :
    (stamps G o L M q p b).card ≤ Fintype.card V * (q * (p+2*b+1)^Fintype.card (Input h E)) := by
  refine card_image_le.trans ?_
  simp only [card_univ,Choices,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,le_refl]

theorem stamps_mem (hk : k < q) (v : V) {X : Input h E → ℤ}
    (hX : ∀ t, Window p b (X t)) :
    value G o L M q v k X ∈ stamps G o L M q p b := by
  let u : Input h E → Fin (p+2*b+1) := fun t => ⟨(X t + b).toNat,by
    have := hX t
    unfold Window at this
    omega⟩
  refine mem_image.mpr ⟨(v,⟨k,hk⟩,u),mem_univ _,?_⟩
  have hu : (fun t => ((u t).val:ℤ)-b) = X := by
    funext t
    have := hX t
    unfold Window at this
    dsimp [u]
    omega
  exact congrArg (value G o L M q v k) hu

theorem stamps_allowed (hl : Layout G o L) (hm : Room M s p q D) (hs : Suitable G pos s)
    (hp : ∀ v, barrier (L v) D b ≤ p) : Allowed pos (stamps G o L M q p b) := by
  intro hpos w hw
  obtain ⟨⟨v,j,f⟩,_,rfl⟩ := mem_image.mp hw
  refine hl.positive hm hs j.isLt (fun t => ?_) v (hp v) (hs.1 hpos v)
  change Window p b ((f t).val - (b:ℤ))
  unfold Window
  have := (f t).isLt
  omega

theorem Prepared.rep (hh : 2 ≤ h) (hl : Prepared G o L D H)
    (hm : Room M s p q D) (hs : Suitable G pos s) (hp : charge h E D ≤ p)
    (hg : Good G s (n/M.volume)) :
    Rep (stamps G o L M q p (width h E D H)) h n := by
  obtain ⟨e,x,X,hx,hX,he⟩ := hl.hit hh hm hs hp hg
  exact ⟨_,fun i => stamps_mem (hx i) (e i) (fun t => hX (some (i,t))),he⟩

end
end Postage.Lift
end

-- === Conjectures.PostageRate ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

open Filter
open scoped Topology

variable {Q C t R : ℕ}

omit [DecidableEq E] in
theorem exponent (hh : 0 < h) :
    Fintype.card (Postage.Lift.Row h E) = h*Fintype.card (Input h E)+1 := by
  rw [← sizes hh]
  simp only [Col,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]

theorem rate [Fintype V] (G : Board h V E) (o : Fin h) (L : V → Cell h E)
    (M : Moduli (Postage.Lift.Row h E)) (b : ℕ)
    (hc : s + 2*b + 2 ≤ C)
    (hr : (Q+1)*(s*u+C)^Fintype.card (Postage.Lift.Row h E) ≤ (Q+2)*(s*u)^Fintype.card (Postage.Lift.Row h E)) :
    (Q+1)*s*(stamps G o L M (u+1) ((s*u)^h+1) b).card ≤
      (Q+2)*Fintype.card V*(s*u)^Fintype.card (Postage.Lift.Row h E) := by
  have hh := Nat.zero_lt_of_lt o.isLt
  let R := Fintype.card (Postage.Lift.Row h E)
  let f := Fintype.card (Input h E)
  have hk : s * ((u+1) * ((s*u)^h+1+2*b+1)^f) ≤ (s*u+C)^R := by
    have ha := inflate hh (s*u) C
    dsimp only [R,f]
    rw [← mul_assoc,Nat.mul_succ,exponent hh,pow_succ' (s*u+C),pow_mul]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  calc
    _ ≤ (Q+1)*s * (Fintype.card V * ((u+1) * ((s*u)^h+1+2*b+1)^f)) :=
      Nat.mul_le_mul_left _ (stamps_card _ _ _ _ _ _ _)
    _ = Fintype.card V * ((Q+1) * (s * ((u+1)*((s*u)^h+1+2*b+1)^f))) := by ring
    _ ≤ Fintype.card V * ((Q+1)*(s*u+C)^R) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
    _ ≤ Fintype.card V * ((Q+2)*(s*u)^R) := Nat.mul_le_mul_left _ hr
    _ = _ := by dsimp [R];ring

omit [DecidableEq E] in
theorem spread (hh : 2 ≤ h) (hs : 0 < s) (hu : 0 < u)
    (hr : 1 + span h E D ≤ s*u) (hd : D ∣ u) (hf : (Fintype.card (Postage.Lift.Row h E)).factorial ∣ D)
    (hc : 1 + span h E D ≤ C)
    (hb : (s*u+C)^(h*Fintype.card (Postage.Lift.Row h E)) ≤ 2*(s*u)^(h*Fintype.card (Postage.Lift.Row h E))) :
    ∃ M : Moduli (Postage.Lift.Row h E), Room M s ((s*u)^h+1) (u+1) D ∧
      ((s*u)^Fintype.card (Postage.Lift.Row h E))^h ≤ M.volume ∧
      M.volume ≤ 2*((s*u)^Fintype.card (Postage.Lift.Row h E))^h := by
  have hh' : 0 < h := by omega
  let p := (s*u)^h+1
  have hp : 0 < p := Nat.succ_pos _
  have hv : D ∣ p-1 := dvd_pow (dvd_mul_of_dvd_right hd s) hh'.ne'
  let M := grid (Postage.Lift.Row h E) p D hp hv hf
  have hm (r : Postage.Lift.Row h E) : p ≤ M.m r ∧ M.m r ≤ p + span h E D :=
    ⟨Nat.le_add_right _ _,Nat.add_le_add_left (Nat.mul_le_mul_right D (idx_lt _ r).le) _⟩
  obtain ⟨hlo,hup⟩ := grid_size (Postage.Lift.Row h E) hp hv hf
  have hv' : ((s*u)^Fintype.card (Postage.Lift.Row h E))^h = ((s*u)^h)^Fintype.card (Postage.Lift.Row h E) := by
    rw [← pow_mul,← pow_mul,mul_comm (Fintype.card (Postage.Lift.Row h E))]
  rw [hv']
  refine ⟨M,⟨hp,Nat.succ_pos _,hm,?_,?_,cap hu⟩,
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans hlo,hup.trans ?_⟩
  · intro r
    have h : D ∣ M.m r-1 := by
      change D ∣ p + idx _ r * D - 1
      rw [show p + idx _ r * D - 1 = (p-1) + idx _ r * D by omega]
      exact dvd_add hv (dvd_mul_left _ _)
    have he : 1 ≤ M.m r := M.pos r
    rw [← Int.ofNat_one,← Int.ofNat_sub he]
    exact_mod_cast h
  · intro r
    apply (hm r).2.trans
    have hx : s*u+1 ≤ s*(u+1) := by rw [Nat.mul_succ];omega
    exact (show p + span h E D ≤ (s*u)^h + s*u by dsimp [p];omega).trans
      ((gap hh _).trans (Nat.pow_le_pow_left hx _))
  rw [pow_mul,pow_mul] at hb
  refine le_trans (Nat.pow_le_pow_left ?_ _) hb
  have h := inflate hh' (s*u) C
  unfold span at hc
  dsimp [p]
  omega

end
end Postage.Lift
end

-- === Conjectures.PostageLifting ===
section
namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

open Filter
open scoped Topology

variable {Q C t R : ℕ}

theorem Prepared.fills [Fintype V] (hh : 2 ≤ h) (hl : Prepared G o L D H)
    (hs : 0 < s) (ha : Suitable G pos s) (Q : ℕ) :
    ∀ᶠ t in atTop, Filled G pos s Q ((s*(D*t))^Fintype.card (Postage.Lift.Row h E)) := by
  let R := Fintype.card (Postage.Lift.Row h E)
  let b := width h E D H
  let C := (1 + span h E D) + (s + 2*b + 2)
  let B := ∑ v, barrier (L v) D b
  have hu : Tendsto (fun t : ℕ => s*(D*t)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with t ht
    exact ht.trans ((Nat.le_mul_of_pos_left _ hl.pos).trans (Nat.le_mul_of_pos_left _ hs))
  have hv : ∀ᶠ m : ℕ in atTop, (m+C)^(h*R) ≤ 2*m^(h*R) := by
    simpa using slack C (h*R) 0
  filter_upwards [eventually_gt_atTop 0,hu.eventually (slack C R Q),hu.eventually hv,
    hu.eventually (eventually_ge_atTop (C+B+charge h E D))] with t ht hr hv hb
  have he : C+B+charge h E D ≤ s*(D*t) := hb
  have hc : 1 + span h E D ≤ C := Nat.le_add_right _ _
  obtain ⟨M,hm,hp,hv⟩ := spread hh hs (mul_pos hl.pos ht) (by omega : 1 + span h E D ≤ s*(D*t))
    (dvd_mul_right D t) hl.fact hc hv
  have hm' : C+B+charge h E D ≤ (s*(D*t))^h+1 :=
    he.trans ((Nat.le_self_pow (by omega : h ≠ 0) _).trans (Nat.le_succ _))
  have hs' (v : V) : barrier (L v) D b ≤ (s*(D*t))^h+1 := by
    have h : barrier (L v) D b ≤ B :=
      single_le_sum (f:=fun v => barrier (L v) D b) (fun _ _ => Nat.zero_le _) (mem_univ v)
    omega
  exact ⟨_,_,stamps_allowed hl.toLayout hm ha hs',
    rate G o L M b (Nat.le_add_left _ _) hr,hp,hv,
    fun _ hg => hl.rep hh hm ha (by omega) hg⟩

/-- A single finite placement gives arbitrarily large lifts at consecutive polynomial scales. -/
theorem lifting (hh : 2 ≤ h) : Lifts h := by
  classical
  intro V E _ _ pos s G hs ha Q
  let o : Fin h := ⟨0,by omega⟩
  obtain ⟨L,D,H,hl⟩ := prepared G o
  let R := Fintype.card (Postage.Lift.Row h E)
  have hr : 0 < R := Fintype.card_pos_iff.mpr ⟨none⟩
  refine ⟨(s*D)^R,R,pow_pos (mul_pos hs hl.pos) _,hr,?_⟩
  filter_upwards [hl.fills hh hs ha Q] with t ht
  rw [scale,← mul_pow,mul_assoc]
  exact ht

end
end Postage.Lift
end

-- === Conjectures.SumCurveLiftPrice ===
section
namespace SumCurve.Lifting
open Postage Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

variable {Q C t R n : ℕ}

abbrev Decor (h p b q : ℕ) (E : Type) :=
  Fin q × (Input h E → Fin (p+2*b+1))

def stamp (G : Board h V E) (o : Fin h) (L : V → Cell h E) (M : Moduli (Postage.Lift.Row h E))
    (q p b : ℕ) (v : V) (d : Decor h p b q E) := param G o L M q p b (v,d)

theorem high (hl : Layout G o L) (hm : Room M s p q D)
    (hs : Suitable G pos s) (hk : k < q) {X : Input h E → ℤ}
    (hX : ∀ t, Window p b (X t)) (v : V)
    (hp : barrier (L v) D b ≤ p) :
    value G o L M q v k X ≤ M.volume * (G.mark v + 3) := by
  have hb : b ≤ p := (Nat.le_add_right _ _).trans hp
  have ht := abs_le.mp (M.approx hm.near (hm.row_bound (o:=o) hs hk hX hb (L v) v))
  rw [hl.row_sum] at ht
  have ha : (b:ℝ) + Fintype.card (Postage.Lift.Row h E)*(span h E D*(budget (L v):ℝ)) ≤ (p:ℝ) := by
    unfold barrier at hp
    exact_mod_cast hp
  have hz : (X none:ℝ) ≤ p+(b:ℝ) := by exact_mod_cast (hX none).2
  have hr : (M.pack (act (L v) X + offset G o q v k):ℝ)/M.volume ≤ (2:ℝ) := by
    rw [M.packed]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm.pos : 0 < (p:ℝ))
    linarith
  rw [div_le_iff₀ M.real_vol] at hr
  have hc : M.pack (act (L v) X + offset G o q v k) ≤ 2*(M.volume:ℤ) := by exact_mod_cast hr
  rw [value]
  linarith

theorem bounds (hl : Layout G o L) (hm : Room M s p q D)
    (hs : Suitable G true s) (hp : ∀ v, barrier (L v) D b ≤ p)
    (v : V) (d : Decor h p b q E) :
    0 ≤ stamp G o L M q p b v d ∧
      stamp G o L M q p b v d ≤ M.volume * (G.mark v + 3) := by
  have hx (t : Input h E) : Window p b ((d.2 t).val - (b:ℤ)) := by
    have := (d.2 t).isLt
    unfold Window
    omega
  exact ⟨hl.positive hm hs d.1.isLt hx v (hp v) (hs.1 rfl v),
    high hl hm hs d.1.isLt hx v (hp v)⟩

end
end SumCurve.Lifting
end

-- === Conjectures.SumCurveLiftBound ===
section
namespace SumCurve.Lifting
open Postage Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

variable {Q C t R n : ℕ}

omit [DecidableEq E] in
theorem volume_bound (hh : 0 < h) (hm : Room M s ((s*u)^h+1) q D)
    (hc : 1 + span h E D ≤ C)
    (hu : (n+5)*(s*u+C)^(h*Fintype.card (Postage.Lift.Row h E)) ≤
      (n+6)*(s*u)^(h*Fintype.card (Postage.Lift.Row h E))) :
    (n+5)*M.volume ≤ (n+6)*((s*u)^Fintype.card (Postage.Lift.Row h E))^h := by
  rw [← pow_mul,mul_comm (Fintype.card (Postage.Lift.Row h E))]
  apply le_trans _ hu
  apply Nat.mul_le_mul_left
  rw [pow_mul]
  have hv : ∀ i, M.m i ≤ (s*u+C)^h := fun i =>
    (hm.near i).2.trans ((show (s*u)^h+1+span h E D ≤ (s*u)^h+C by omega).trans
      (inflate hh _ _))
  simpa only [prod_const,card_univ,Moduli.volume] using
    (prod_le_prod' (s:=univ) (fun i _ => hv i))

theorem cost_bound (hh : 0 < h)
    (hc : s + 2*b + 2 ≤ C)
    (hr : (Q+1)*(s*u+C)^Fintype.card (Postage.Lift.Row h E) ≤ (Q+2)*(s*u)^Fintype.card (Postage.Lift.Row h E)) :
    (Q+1)*s*Fintype.card (Decor h ((s*u)^h+1) b (u+1) E) ≤
      (Q+2)*(s*u)^Fintype.card (Postage.Lift.Row h E) := by
  simp only [Decor,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun]
  rw [mul_assoc]
  apply le_trans _ hr
  apply Nat.mul_le_mul_left
  have ha := inflate hh (s*u) C
  rw [← mul_assoc,Nat.mul_succ,exponent hh,pow_succ' (s*u+C),pow_mul]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

theorem realize {P : (Fin h → V) → Prop}
    (hh : 2 ≤ h) (hl : Prepared G o L D H)
    (hm : Room M s p q D) (hs : Suitable G true s) (hp : charge h E D ≤ p)
    (hg : GoodOn G s P (n/M.volume)) :
    ∃ (e : Fin h → V) (d : Fin h → Decor h p (width h E D H) q E),
      P e ∧ (∑ i, stamp G o L M q p (width h E D H) (e i) (d i)) = n := by
  obtain ⟨e,x,X,he,hx,hX,hv⟩ := hit hh hl hm hs hp hg
  let b := width h E D H
  let d (i : Fin h) : Decor h p b q E :=
    (⟨x i,hx i⟩,fun j => ⟨(block X i j + b).toNat,by
      have h : Window p b (block X i j) := hX (some (i,j))
      unfold Window at h
      omega⟩)
  refine ⟨e,d,he,?_⟩
  apply Eq.trans _ hv
  apply sum_congr rfl
  intro i _
  have hu : (fun j => ((d i).2 j).val - (b:ℤ)) = block X i := by
    funext j
    have h : Window p b (block X i j) := hX (some (i,j))
    unfold Window at h
    dsimp [d]
    omega
  exact congrArg (value G o L M q (e i) (x i)) hu

end
end SumCurve.Lifting
end

-- === Conjectures.SumCurveLiftSupply ===
section
namespace SumCurve.Lifting
open Postage Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E} {M : Moduli (Postage.Lift.Row h E)} {pos : Bool} {u b : ℕ}

variable {Q C t R n : ℕ}

open Filter

def FilledOn (G : Board h V E) (s Q n : ℕ) (A : (Fin h → V) → Prop) (u : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (P : ℕ) (F : V → Y → ℤ),
    (Q+1)*s*Fintype.card Y ≤ (Q+2)*u ∧ u^h ≤ P ∧ P ≤ 2*u^h ∧
    (n+5)*P ≤ (n+6)*u^h ∧ (∀ v y, 0 ≤ F v y ∧ F v y ≤ P*(G.mark v+3)) ∧
    ∀ j : ℕ, GoodOn G s A (j/P) →
      ∃ (e : Fin h → V) (d : Fin h → Y), A e ∧ (∑ i, F (e i) (d i)) = j

theorem fills [Fintype V] (hh : 2 ≤ h) (hl : Prepared G o L D H)
    (hs : 0 < s) (ha : Suitable G true s) (Q n : ℕ) (A : (Fin h → V) → Prop) :
    ∀ᶠ t in atTop, FilledOn G s Q n A ((s*(D*t))^Fintype.card (Postage.Lift.Row h E)) := by
  let R := Fintype.card (Postage.Lift.Row h E)
  let b := width h E D H
  let C := (1 + span h E D) + (s + 2*b + 2)
  let B := ∑ v, barrier (L v) D b
  have hu : Tendsto (fun t : ℕ => s*(D*t)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with t ht
    exact ht.trans ((Nat.le_mul_of_pos_left _ hl.pos).trans (Nat.le_mul_of_pos_left _ hs))
  have hv : ∀ᶠ m : ℕ in atTop, (m+C)^(h*R) ≤ 2*m^(h*R) := by
    simpa using slack C (h*R) 0
  filter_upwards [eventually_gt_atTop 0,hu.eventually (slack C (h*R) (n+4)),hu.eventually (slack C R Q),hu.eventually hv,
    hu.eventually (eventually_ge_atTop (C+B+charge h E D))] with t ht hsize hr hv hb
  have he : C+B+charge h E D ≤ s*(D*t) := hb
  have hc : 1 + span h E D ≤ C := Nat.le_add_right _ _
  obtain ⟨M,hm,hp,hv⟩ := spread hh hs (mul_pos hl.pos ht) (by omega : 1 + span h E D ≤ s*(D*t))
    (dvd_mul_right D t) hl.fact hc hv
  have hm' : C+B+charge h E D ≤ (s*(D*t))^h+1 :=
    he.trans ((Nat.le_self_pow (by omega : h ≠ 0) _).trans (Nat.le_succ _))
  have hs' (v : V) : barrier (L v) D b ≤ (s*(D*t))^h+1 := by
    have h : barrier (L v) D b ≤ B :=
      single_le_sum (f:=fun v => barrier (L v) D b) (fun _ _ => Nat.zero_le _) (mem_univ v)
    omega
  refine ⟨_,inferInstance,M.volume,stamp G o L M (D*t+1) ((s*(D*t))^h+1) b,
    cost_bound (by omega) (Nat.le_add_left _ _) hr,hp,hv,
    volume_bound (by omega) hm hc hsize,bounds hl.toLayout hm ha hs',?_⟩
  exact fun _ hg => realize hh hl hm ha (by omega) hg

omit [DecidableEq E] in
theorem supply [Fintype V] (hh : 2 ≤ h) (hs : 0 < s) (ha : Suitable G true s)
    (Q n : ℕ) (A : (Fin h → V) → Prop) :
    ∃ D d : ℕ, 0 < D ∧ 0 < d ∧
      ∀ᶠ t in atTop, FilledOn G s Q n A (scale D d t) := by
  classical
  let o : Fin h := ⟨0,by omega⟩
  obtain ⟨L,D,H,hl⟩ := prepared G o
  let R := Fintype.card (Postage.Lift.Row h E)
  have hr : 0 < R := Fintype.card_pos_iff.mpr ⟨none⟩
  refine ⟨(s*D)^R,R,pow_pos (mul_pos hs hl.pos) _,hr,?_⟩
  filter_upwards [fills hh hl hs ha Q n A] with t ht
  rw [scale,← mul_pow,mul_assoc]
  exact ht

end
end SumCurve.Lifting
end

-- === Conjectures.SumCurveChart ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

variable {S T X : Type} [Fintype S] [Fintype X]

/-- All but a controlled number of target sums can be made by one
of the prescribed pairs, with a bounded number of choices per label. -/
def Chart (P : Plan true 2 (2*n) S T) (t Q x : ℕ) :=
  ∃ (Y : Type) (_ : Fintype Y) (F : T → Y → ℤ) (B : Finset ℕ),
    Q*t*Fintype.card Y ≤ (Q+2)*x ∧ B.card ≤ errors Q*x^2 ∧
    (∀ a, P.mark a < n → ∀ y, F a y ∈ Icc (1:ℤ) ((n+6:ℤ)*x^2)) ∧
    ∀ j < 2*n*x^2, j ∉ B → ∃ (p : S) (d : Fin 2 → Y),
      F (P.team p 0) (d 0) + F (P.team p 1) (d 1) = (j:ℤ)+2

def gaps (D : Finset ℕ) (P : ℕ) :=
  (D ×ˢ range P).image fun i => P*i.1+i.2

theorem gaps_card (D : Finset ℕ) (P : ℕ) : (gaps D P).card ≤ D.card * P :=
  card_image_le.trans_eq (by rw [card_product,card_range])

theorem gaps_miss {D : Finset ℕ} (h : j ∉ gaps D P) (hp : 0 < P) :
    j/P ∉ D :=
  fun hj => h (mem_image.mpr ⟨(j/P,j%P),mem_product.mpr
    ⟨hj,mem_range.mpr (Nat.mod_lt _ hp)⟩,Nat.div_add_mod _ _⟩)

variable (G : Stage true 2 (2*n) m S T X)

theorem inside (ht : G.Tight) (ω : G.Ω) (v : (T × Fin m) × X)
    (h : G.P.mark v.1.1 < n) : G.mark ω v < (n+2:ℤ)*G.b^2 := by
  have hu := G.tight_U ht
  rw [Stage.U,add_mul,add_mul,add_mul] at hu
  have hb : n*G.V ≤ (n+2)*G.b^2 := by
    rw [add_mul]
    simp only [mul_assoc] at hu
    omega
  have hf : (G.fine (G.digit ω v) : ℤ) < G.V := by exact_mod_cast G.fine_lt _
  rw [Stage.mark]
  have hm := mul_le_mul_of_nonneg_right (show G.P.mark v.1.1 + 1 ≤ n by omega)
    (Int.natCast_nonneg G.V)
  have hn : (n:ℤ)*G.V ≤ (n+2:ℤ)*G.b^2 := by exact_mod_cast hb
  linarith

theorem below (hb : 0 < b) (hP : 0 < P) (hp : (n+5)*P ≤ (n+6)*u^2)
    {x a : ℤ} (ha : a < (n+2:ℤ)*b^2) (hx : 0 ≤ x ∧ x ≤ P*(a+3)) :
    x+1 ∈ Icc (1:ℤ) ((n+6:ℤ)*(↑(b*u:ℕ):ℤ)^2) := by
  have h₁ : (n+5:ℤ)*P ≤ (n+6:ℤ)*u^2 := by exact_mod_cast hp
  have h₂ : (1:ℤ) ≤ (b:ℤ)^2 := by exact_mod_cast (show 1 ≤ b^2 from pow_pos hb 2)
  have hl : a+3 < (n+5:ℤ)*b^2 := by linarith
  have ht := mul_lt_mul_of_pos_left hl (by positivity : 0 < (P:ℤ))
  have hh := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (b:ℤ))
  rw [mem_Icc,Nat.cast_mul,mul_pow]
  constructor <;> linarith

end
end SumCurve
end

-- === Conjectures.SumCurveCombine ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

variable {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage true 2 (2*n) m S T X)

theorem chart (hn : 0 < n) (ht : G.Tight) (hst : Q*t ≤ (Q+1)*s) (ω : G.Ω)
    (hw : (G.missing s ω).card ≤ 10*(Q+1)^2*G.b^2)
    {F : G.Edge → Fin (s^2)} (hf : G.Assigned ω s F)
    (hu : 0 < u)
    (hl : Lifting.FilledOn (G.board ω F) s Q n
      (fun v => ∃ p, ∀ i, (v i).1.1 = G.P.team p i) u) :
    Chart G.P t Q (G.b*u) := by
  obtain ⟨Y,fY,P,R,hc,hp,hp',hv,hb,ha⟩ := hl
  have hP : 0 < P := (pow_pos hu 2).trans_le hp
  let D := exceptions 2 (2*n) (G.b^2) (G.missing s ω)
  let B := gaps D P
  let H := Fin m × X × Y
  let w := fun a (z : H) => R ((a,z.1),z.2.1) z.2.2 + 1
  refine ⟨H,inferInstance,w,B,?_,(gaps_card _ _).trans (omitted G.posb _ hp' hw),
    fun a h z => ?_,fun j hj hj' => ?_⟩
  · simp only [H,Fintype.card_prod,Fintype.card_fin]
    calc
      _ = G.b * (Q*t*Fintype.card Y) := by unfold Stage.b;ring
      _ ≤ G.b * ((Q+2)*u) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hst).trans hc)
      _ = _ := by ring
  · exact below G.posb hP hv (inside G ht ω ((a,z.1),z.2.1) h) (hb _ _)
  have hq : j/P ≤ (2*n)*G.b^2 := by
    rw [mul_pow,← mul_assoc] at hj
    have hi := hj.le.trans (Nat.mul_le_mul_left _ hp)
    exact (Nat.div_le_div_right hi).trans_eq (Nat.mul_div_cancel _ hP)
  obtain ⟨e,d,⟨p,he⟩,hh⟩ := ha _ (good_on G (by decide) (by omega)
    ω hf _ hq (gaps_miss hj' hP))
  refine ⟨p,fun i => ((e i).1.2,(e i).2,d i),?_⟩
  rw [Fin.sum_univ_two] at hh
  dsimp only [w]
  rw [← he 0,← he 1]
  simp only [Prod.mk.eta]
  linarith

theorem chart_seq [Fintype T] (hn : 0 < n) (ht : G.Tight)
    (h₁ : G.RoomOne) (h₂ : G.RoomTwo) (hd : G.P.d = 0)
    (hm : (Q+1)*s^2 ≤ Q*G.P.K) (hs : 0 < s) (hst : Q*t ≤ (Q+1)*s) :
    ∃ D d, 0 < D ∧ 0 < d ∧ ∀ᶠ v in atTop, Chart G.P t Q (scale D d v) := by
  obtain ⟨ω,hw⟩ := G.select (by decide) (by omega) ht h₁ h₂ hm
  rw [hd] at hw
  obtain ⟨F,hf⟩ := G.slots ω hs
  obtain ⟨D,d,hD,hd,h⟩ := Lifting.supply (by decide) hs
    (G.suitable ω F hs) Q n (fun v => ∃ p, ∀ i, (v i).1.1 = G.P.team p i)
  refine ⟨G.b*D,d,mul_pos G.posb hD,hd,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with v hv hv'
  rw [scale,mul_assoc]
  exact chart G hn ht hst ω hw hf (scale_pos hD hv' d) hv

end
end SumCurve
end

-- === Conjectures.SumCurveOutput ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

/-- The two summands may coincide. -/
def sums (A : Finset ℤ) := (A ×ˢ A).image (fun p => p.1 + p.2)

theorem mem_sums {z a d : ℤ} (ha : a ∈ A) (hd : d ∈ A) (hz : a+d=z) :
    z ∈ sums A :=
  mem_image.mpr ⟨(a,d),mem_product.mpr ⟨ha,hd⟩,hz⟩

theorem sums_mono (h : A ⊆ B) : sums A ⊆ sums B :=
  image_mono (fun p : ℤ × ℤ => p.1+p.2) (product_subset_product h h)

def Inside (n : ℕ) (A : Finset ℤ) := A ⊆ Icc 1 (n:ℤ)

variable {T Y : Type} [Fintype T] [Fintype Y]

def outcome (F : Tag T (2*n) t → Y → ℤ) :=
  univ.image fun p : T × Y => F (.inl p.1) p.2

theorem outcome_card (F : Tag T (2*n) t → Y → ℤ) :
    (outcome F).card ≤ Fintype.card T * Fintype.card Y :=
  card_image_le.trans_eq (by rw [card_univ,Fintype.card_prod])

theorem outcome_mem (F : Tag T (2*n) t → Y → ℤ) (a : T) (y : Y) :
    F (.inl a) y ∈ outcome F :=
  mem_image.mpr ⟨(a,y),mem_univ _,rfl⟩

variable (f : T → ℕ) (F : Tag T (2*n) t → Y → ℤ)

def voidSums :=
  ((hits (fun r : Row (2*n) t => ¬ realRow f r)) ×ˢ (univ : Finset (Fin 2 → Y))).image
    fun p => F (team f p.1 0) (p.2 0) + F (team f p.1 1) (p.2 1)

theorem void_card :
    (voidSums f F).card ≤ shortage f (2*n) (t^2) * (Fintype.card Y)^2 :=
  card_image_le.trans_eq (by
    rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin]
    rfl)

theorem split_sum (p : Row (2*n) t) (d : Fin 2 → Y) :
    F (team f p 0) (d 0) + F (team f p 1) (d 1) ∈ sums (outcome F) ∪ voidSums f F := by
  by_cases h : realRow f p
  · obtain ⟨a,b,h₁,h₂⟩ := duo_real f p h
    have hv : team f p 0 = .inl a := h₁
    have hu : team f p 1 = .inl b := h₂
    rw [hu,hv]
    exact mem_union_left _ (mem_sums (outcome_mem _ _ _) (outcome_mem _ _ _) rfl)
  exact mem_union_right _ (mem_image.mpr
    ⟨(p,d),mem_product.mpr ⟨mem_hits.mpr h,mem_univ _⟩,rfl⟩)

end
end SumCurve
end

-- === Conjectures.SumCurveMaximum ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

def family (n k : ℕ) := (Icc (1:ℤ) n).powersetCard k

def maximum (n k : ℕ) := (family n k).sup fun A => (sums A).card

def ratio (n k : ℕ) : ℝ := (maximum n k : ℝ)/n

@[simp] theorem mem_family : A ∈ family n k ↔ Inside n A ∧ A.card = k :=
  mem_powersetCard

theorem coat (n : ℕ) : (Icc (1:ℤ) n).card = n := by
  rw [Int.card_Icc];omega

theorem optimum (hk : k ≤ n) :
    ∃ A, Inside n A ∧ A.card = k ∧ (sums A).card = maximum n k := by
  obtain ⟨A,ha,hc⟩ := exists_subset_card_eq (hk.trans_eq (coat n).symm)
  have h : (family n k).Nonempty := ⟨_,mem_family.mpr ⟨ha,hc⟩⟩
  obtain ⟨B,hB,hb⟩ := exists_mem_eq_sup (family n k) h (fun A => (sums A).card)
  exact ⟨B,(mem_family.mp hB).1,(mem_family.mp hB).2,hb.symm⟩

theorem extend (ha : Inside n A) (hb : A.card ≤ k) (hk : k ≤ n) :
    (sums A).card ≤ maximum n k := by
  obtain ⟨B,hAB,hB,hc⟩ := exists_subsuperset_card_eq ha hb (hk.trans_eq (coat n).symm)
  exact (card_le_card (sums_mono hAB)).trans
    (le_sup (f:=fun X => (sums X).card) (mem_family.mpr ⟨hB,hc⟩))

theorem Inside.sums_le (ha : Inside n A) : (sums A).card ≤ 2*n := by
  rw [← coat (2*n)]
  apply card_le_card
  intro z hz
  obtain ⟨⟨i,j⟩,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨hi,hj⟩ := mem_product.mp hp
  have := mem_Icc.mp (ha hi)
  have := mem_Icc.mp (ha hj)
  simp only [mem_Icc]
  omega

theorem ratio_nonneg (n k : ℕ) : 0 ≤ ratio n k := by unfold ratio;positivity

theorem ratio_upper (n k : ℕ) : ratio n k ≤ 2 := by
  by_cases hn : n = 0
  · simp [ratio,hn]
  have hm : maximum n k ≤ 2*n :=
    Finset.sup_le fun A h => (mem_family.mp h).1.sums_le
  rw [ratio,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  exact_mod_cast hm

end
end SumCurve
end

-- === Conjectures.SumCurveAccount ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

def Realization (n t Q x R H : ℕ) :=
  ∃ A : Finset ℤ, ∃ l : ℕ, Inside ((n+6)*x^2) A ∧
    Q*t*l ≤ (Q+2)*x ∧ A.card ≤ R*l ∧
    2*n*x^2 ≤ (sums A).card + H*l^2 + errors Q*x^2

variable {T : Type} [Fintype T] (f : T → ℕ)

theorem tally (hf : ∀ a, f a < n) (ht : 0 < t)
    (hc : 2*n*(4*Fintype.card (Tag T (2*n) t)) ≤ t^2)
    (h : Chart (scheme f ht hc) t Q x) :
    Realization n t Q x (Fintype.card T) (shortage f (2*n) (t^2)) := by
  obtain ⟨Y,fY,F,B,hl,hb,ha,hr⟩ := h
  let g := fun j : ℕ => (j:ℤ)+2
  refine ⟨outcome F,Fintype.card Y,?_,hl,outcome_card F,?_⟩
  · intro z hz
    obtain ⟨⟨a,y⟩,_,rfl⟩ := mem_image.mp hz
    have hm : (scheme f ht hc).mark (.inl a) < n := by
      change (f a:ℤ) < (n:ℤ)
      exact_mod_cast hf a
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow] using ha _ hm y
  have hg : Function.Injective g := by intro i j he;unfold g at he;omega
  have hp : (range (2*n*x^2)).image g ⊆
      (sums (outcome F) ∪ voidSums f F) ∪ B.image g := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    by_cases hm : j ∈ B
    · exact mem_union_right _ (mem_image_of_mem _ hm)
    obtain ⟨p,d,he⟩ := hr j (mem_range.mp hj) hm
    have hw := split_sum f F p d
    apply mem_union_left
    unfold g
    rw [← he]
    exact hw
  have hu := card_le_card hp
  rw [card_image_of_injective _ hg,card_range] at hu
  exact hu.trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl (void_card f F))) (card_image_le.trans hb)))

theorem realize_seq (hd : Dirichlet) (hn : 0 < n) (hq : 0 < Q)
    (hf : ∀ a, f a < n) (ht : 0 < t)
    (hs : 0 < s) (he : (Q+1)*s = Q*t)
    (hc : 2*n*(4*Fintype.card (Tag T (2*n) t)) ≤ t^2) :
    ∃ D d, 0 < D ∧ 0 < d ∧ ∀ᶠ v in atTop,
      Realization n t Q (scale D d v) (Fintype.card T) (shortage f (2*n) (t^2)) := by
  obtain ⟨m,X,fX,G,hp,hT,h₁,h₂⟩ :=
    Stage.supply hd (by decide) (scheme f ht hc)
  have hst : s ≤ t := by nlinarith
  obtain ⟨D,d,hD,hδ,hu⟩ := chart_seq G hn hT h₁ h₂ (by rw [hp];rfl)
    (by rw [hp];exact fewer_slots (by decide) hst he) hs he.ge
  rw [hp] at hu
  exact ⟨D,d,hD,hδ,hu.mono fun _ hh => tally f hf ht hc hh⟩

end
end SumCurve
end

-- === Conjectures.SumCurveSize ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

abbrev RealTags (n t : ℕ) (w : ℕ → ℝ) := Rohrbach.Labels n (copies w t)

theorem Profile.cost (h : Profile n w) (t : ℕ) :
    (Fintype.card (RealTags n t w):ℝ) ≤ total n w*t + 2*n := by
  unfold RealTags Rohrbach.Labels
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,Fin.sum_univ_eq_sum_range]
  have hl : (↑(∑ i ∈ range n, copies w t i) : ℝ) ≤ ∑ i ∈ range n, ((t:ℝ)*w i + 2) := by
    rw [Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    have hm := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg t) (h.pos i))
    rw [copies,Nat.cast_add,Nat.cast_one]
    linarith
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at hl
  unfold total
  linarith

theorem extra_tags {T : Type} [Fintype T] (hT : (Fintype.card T:ℝ) ≤ a*t)
    (h : (2:ℝ)*n*(4*(a+4*n)) ≤ t) :
    2*n*(4*Fintype.card (Tag T (2*n) t)) ≤ t^2 := by
  have hm : (Fintype.card (Tag T (2*n) t):ℝ) ≤ (a+4*n)*t := by
    simp only [Tag,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    push_cast
    linarith
  have hl := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2:ℝ)*n*4)
  have hu := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) t)
  exact_mod_cast (show (2:ℝ)*n*(4*(Fintype.card (Tag T (2*n) t):ℝ)) ≤ (t:ℝ)^2 by linarith)

theorem Profile.resources (h : Profile n w) (ha : total n w < a) (Q : ℕ) :
    ∃ z > 0, let t := (Q+1)*z
             (Fintype.card (RealTags n t w):ℝ) ≤ a*t ∧
             2*n*(4*Fintype.card (Tag (RealTags n t w) (2*n) t)) ≤ t^2 := by
  have hp := sub_pos.mpr ha
  obtain ⟨m,hm⟩ := exists_nat_gt
    (max ((2:ℝ)*n/(a-total n w)) (2*n*(4*(a+4*n))))
  let t := (Q+1)*(m+1)
  have ht : (m:ℝ) ≤ t := by
    exact_mod_cast (Nat.le_succ m).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos Q))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hm.le.trans ht)
  have h₃ := (div_le_iff₀ hp).mp h₁
  have ht' : (Fintype.card (RealTags n t w):ℝ) ≤ a*t := (h.cost t).trans (by linarith)
  exact ⟨m+1,Nat.succ_pos _,ht',extra_tags ht' h₂⟩

end
end SumCurve
end

-- === Conjectures.SumCurveRealize ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

def overhead (Q : ℕ) := 1+2/(Q:ℝ)

def kept (n Q : ℕ) (w : ℕ → ℝ) :=
  2*(n:ℝ) - (2*n - score n w)*(overhead Q)^2 - (errors Q:ℝ)

def Built (n Q : ℕ) (w : ℕ → ℝ) (a : ℝ) (x : ℕ) :=
  ∃ A, Inside ((n+6)*x^2) A ∧ (A.card:ℝ) ≤ overhead Q*a*x ∧
    kept n Q w * (x:ℝ)^2 ≤ (sums A).card

theorem overhead_limit : Tendsto overhead atTop (𝓝 1) := small 2

theorem per_tag (hq : 0 < Q) (h : Q*t*m ≤ (Q+2)*x) :
    (t:ℝ)*m ≤ overhead Q*x := by
  have hl : (Q:ℝ)*t*m ≤ (Q+2:ℝ)*x := by exact_mod_cast h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Q:ℝ))
  rw [overhead,← mul_assoc,← mul_assoc,mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
  exact hl

variable {R H : ℕ}

theorem Realization.bound (hl : Realization n t Q x R H) (hq : 0 < Q)
    (ha : 0 ≤ a) (hr : (R:ℝ) ≤ a*t) (hh : (H:ℝ) ≤ (2*n-score n w)*(t:ℝ)^2) :
    Built n Q w a x := by
  obtain ⟨A,l,hi,hc,hA,hu⟩ := hl
  have hv := per_tag hq hc
  refine ⟨A,hi,?_,?_⟩
  · calc
      (A.card:ℝ) ≤ R*(l:ℝ) := by exact_mod_cast hA
      _ ≤ a*t*l := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
      _ = a*(t*l) := mul_assoc _ _ _
      _ ≤ a*(overhead Q*x) := mul_le_mul_of_nonneg_left hv ha
      _ = _ := by ring
  have hs : (H:ℝ)*l^2 ≤ (2*n-score n w)*(overhead Q)^2*x^2 := by
    apply (mul_le_mul_of_nonneg_right hh (sq_nonneg (l:ℝ))).trans
    rw [mul_assoc,← mul_pow,mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv 2)
      (sub_nonneg.mpr (score_upper _ _))
  have h' : (2:ℝ)*n*x^2 ≤ (sums A).card+(H:ℝ)*l^2+errors Q*(x:ℝ)^2 := by
    exact_mod_cast hu
  unfold kept
  linarith

theorem Profile.construction (h : Profile n w) (hd : Dirichlet) (hn : 0 < n)
    (hq : 0 < Q) (ha : total n w < a) :
    ∃ D d, 0 < D ∧ 0 < d ∧ ∀ᶠ v in atTop, Built n Q w a (scale D d v) := by
  obtain ⟨z,hz,hr,hc⟩ := h.resources ha Q
  have ht : 0 < (Q+1)*z := mul_pos (Nat.succ_pos Q) hz
  have hp : 0 ≤ a := le_trans (sum_nonneg fun _ _ => h.pos _) ha.le
  obtain ⟨D,d,hD,hδ,hu⟩ := realize_seq (mark (n:=n) w ((Q+1)*z)) hd hn hq
    (fun a => a.1.isLt) ht (mul_pos hq hz) (by ring) hc
  exact ⟨D,d,hD,hδ,hu.mono fun _ hv => hv.bound hq hp hr (h.shortage_bound _)⟩

end
end SumCurve
end

-- === Conjectures.SumCurveDensity ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

def freq (k : ℕ → ℕ) (N : ℕ) : ℝ := (k N:ℝ)/Real.sqrt N

structure Density (k : ℕ → ℕ) (c : ℝ) : Prop where
  pos : 0 < c
  tends : Tendsto (freq k) atTop (𝓝 c)

def lower (k : ℕ → ℕ) := liminf (fun N => ratio N (k N)) atTop

variable {k : ℕ → ℕ}

theorem lower_bound (k : ℕ → ℕ) : 0 ≤ lower k :=
  le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x:=(2:ℝ))
    (fun N => ratio_upper N (k N))) (Eventually.of_forall fun N => ratio_nonneg N (k N))

theorem root_large : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem Density.fits (h : Density k c) : ∀ᶠ N in atTop, k N ≤ N := by
  filter_upwards [h.tends.eventually (gt_mem_nhds (show c < c+1 by linarith)),
    root_large.eventually (eventually_ge_atTop (c+1)),eventually_gt_atTop 0] with N hu hl hp
  have hz : 0 < Real.sqrt N := by positivity
  have hm := (div_le_iff₀ hz).mp (show (k N:ℝ)/Real.sqrt N ≤ Real.sqrt N from hu.le.trans hl)
  rw [← sq,Real.sq_sqrt (by positivity)] at hm
  exact_mod_cast hm

theorem Built.below (h : Built n Q w a x) (hx : 0 < x)
    (hN : (n+6)*x^2 ≤ N) (hk : k N ≤ N)
    (hfit : overhead Q*a < freq k N * Real.sqrt (n+6:ℝ)) :
    kept n Q w * (x:ℝ)^2 ≤ maximum N (k N) := by
  obtain ⟨A,hi,hA,hb⟩ := h
  have hN' : 0 < N := (mul_pos (by omega) (pow_pos hx 2)).trans_le hN
  have hr : Real.sqrt (n+6:ℝ)*x ≤ Real.sqrt N := by
    have hl : (n+6:ℝ)*(x:ℝ)^2 ≤ N := by exact_mod_cast hN
    simpa only [Real.sqrt_mul (by positivity : 0 ≤ (n:ℝ)+6),
      Real.sqrt_sq (Nat.cast_nonneg (α:=ℝ) x)] using Real.sqrt_le_sqrt hl
  have hf : 0 ≤ freq k N := by unfold freq;positivity
  have ht : (A.card:ℝ) ≤ k N := by
    apply hA.trans
    apply (mul_le_mul_of_nonneg_right hfit.le (Nat.cast_nonneg _)).trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hr hf).trans
    rw [freq,div_mul_cancel₀ _ (by positivity)]
  have hs : Inside N A := hi.trans (Icc_subset_Icc_right (by exact_mod_cast hN))
  exact hb.trans (Nat.cast_le.mpr (extend hs (by exact_mod_cast ht) hk))

end
end SumCurve
end

-- === Conjectures.SumCurveLower ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

variable {k : ℕ → ℕ}

theorem Density.from_seq (h : Density k c) (hD : 0 < D) (hd : 0 < d)
    (hu : ∀ᶠ v in atTop, Built n Q w a (scale D d v))
    (hf : overhead Q*a < c * Real.sqrt (n+6:ℝ)) :
    kept n Q w / (n+6:ℝ) ≤ lower k := by
  apply le_of_not_gt
  intro hlt
  obtain ⟨r,hr',hr⟩ := exists_between hlt
  apply hr'.not_ge
  by_cases hp : r ≤ 0
  · exact hp.trans (lower_bound k)
  have hh : ∀ᶠ N in atTop, overhead Q*a < freq k N * Real.sqrt (n+6:ℝ) :=
    (h.tends.mul_const _).eventually (lt_mem_nhds hf)
  have hv := (tendsto_const_nhds (x:=r*(n+6:ℝ))).mul (scale_ratio hD d 2)
  rw [mul_one] at hv
  obtain ⟨u,h0⟩ := eventually_atTop.mp
    ((hu.and (eventually_gt_atTop 0)).and
      (hv.eventually (gt_mem_nhds ((lt_div_iff₀ (by positivity : 0 < (n+6:ℝ))).mp hr))))
  refine le_liminf_of_le (isCoboundedUnder_ge_of_le atTop
    (x:=(2:ℝ)) (fun N => ratio_upper N (k N))) ?_
  filter_upwards [eventually_ge_atTop ((n+6)*scale D d u^2),h.fits,hh,
    eventually_gt_atTop 0] with N hn hk h₁ hN
  obtain ⟨v,hv,hl,ht⟩ := next_point hD hd (by omega : 0 < n+6) (by decide : 0 < 2) hn
  obtain ⟨⟨hb,hv'⟩,he⟩ := h0 v hv
  have hx := scale_pos hD hv' d
  have he' : r*(n+6:ℝ)*((scale D d (v+1):ℝ)/scale D d v)^2 < kept n Q w := he
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (by positivity)] at he'
  have ht' : (N:ℝ) ≤ (n+6:ℝ)*(scale D d (v+1):ℝ)^2 := by exact_mod_cast ht.le
  rw [ratio,le_div_iff₀ (by positivity : 0 < (N:ℝ))]
  apply (mul_le_mul_of_nonneg_left ht' (le_of_not_ge hp)).trans
  rw [← mul_assoc]
  exact he'.le.trans (hb.below hx hl hk h₁)

end
end SumCurve
end

-- === Conjectures.SumCurveImprove ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open Rohrbach

variable {R : ℕ} {k : ℕ → ℕ}

theorem Profile.score_fine (h : Profile n w) (hr : 0 < R) :
    (R:ℝ)*score n w ≤ score (n*R) (fine R w) := by
  have hp : 0 < (R:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  conv_rhs =>
    rw [score,← mul_assoc,Rohrbach.split_sum,sum_comm,mul_sum]
  have hx : (R:ℝ) * ((R:ℝ)*score n w) =
      ∑ _ ∈ range R, (R:ℝ)*score n w := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [hx]
  apply sum_le_sum
  intro r hrr
  have ht := mem_range.mp hrr
  rw [mul_sum]
  apply le_trans _ (sum_le_sum fun i _ => smooth_cap ht w i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,h.prev_total,← score,
    Nat.cast_sub (show r+1 ≤ R from ht)]
  exact le_of_eq (by ring)

theorem Density.refined (hk : Density k c) (hd : Dirichlet)
    (h : Profile n w) (hn : 0 < n) (ha : total n w < a) (hq : 0 < Q)
    (hf : overhead Q*a < c * Real.sqrt n) (hr : 0 < R) :
    kept (n*R) Q (fine R w) / ((n*R:ℕ)+6:ℝ) ≤ lower k := by
  have hw : total (n*R) (fine R w) < a*Real.sqrt R := by
    rw [total_fine hr]
    exact mul_lt_mul_of_pos_right ha (by positivity)
  obtain ⟨D,d,hD,hδ,hu⟩ := (h.finer hr).construction hd (mul_pos hn hr) hq hw
  apply hk.from_seq hD hδ hu
  rw [← mul_assoc]
  apply (mul_lt_mul_of_pos_right hf (by positivity : 0 < Real.sqrt R)).trans_le
  rw [mul_assoc,← Real.sqrt_mul (Nat.cast_nonneg n)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by rw [Nat.cast_mul];linarith))
    hk.pos.le

end
end SumCurve
end

-- === Conjectures.SumCurveLimit ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach
variable {k : ℕ → ℕ}

/-- Refining the grid absorbs the fixed cost for exceptional rows. -/
theorem Density.with_padding (hk : Density k c) (hd : Dirichlet)
    (h : Profile n w) (hn : 0 < n) (ha : total n w < a) (hq : 0 < Q)
    (hf : overhead Q*a < c * Real.sqrt n) :
    2*(n:ℝ) - (2*n-score n w)*overhead Q^2 ≤ lower k * n := by
  by_contra! hlt
  let δ := 2*(n:ℝ) - (2*n-score n w)*overhead Q^2 - lower k * n
  have hp : 0 < δ := sub_pos.mpr hlt
  obtain ⟨R,hr⟩ := exists_nat_gt (((errors Q:ℝ)+6*lower k)/δ)
  have hR : 0 < R := by
    have := lower_bound k
    exact_mod_cast lt_of_le_of_lt (by positivity : 0 ≤ ((errors Q:ℝ)+6*lower k)/δ) hr
  have hl := hk.refined hd h hn ha hq hf hR
  rw [div_le_iff₀ (by positivity),kept] at hl
  push_cast at hl
  rw [div_lt_iff₀ hp] at hr
  unfold δ at hr
  linarith only [hr,hl,mul_le_mul_of_nonneg_right (h.score_fine hR) (sq_nonneg (overhead Q))]

theorem Density.with_slack (hk : Density k c) (hd : Dirichlet)
    (h : Profile n w) (hn : 0 < n) (ha : total n w < c * Real.sqrt n) :
    score n w ≤ lower k * n := by
  obtain ⟨a,h₁,h₂⟩ := exists_between ha
  have hf := overhead_limit.mul_const a
  rw [one_mul] at hf
  have hlim := tendsto_const_nhds (x:=2*(n:ℝ)) |>.sub
    ((overhead_limit.pow 2).const_mul (2*n-score n w))
  rw [one_pow,mul_one,sub_sub_cancel] at hlim
  apply le_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0,hf.eventually (gt_mem_nhds h₂)] with Q hq hq'
  exact hk.with_padding hd h hn h₁ hq hq'

end
end SumCurve
end

-- === Conjectures.SumCurveRescale ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

theorem Profile.shrink (h : Profile n w) (ha : 0 ≤ a) :
    Profile n (fun i => w i / a) :=
  ⟨fun i => div_nonneg (h.pos i) ha,fun i hi => by rw [h.stop i hi,zero_div]⟩

theorem score_div (w : ℕ → ℝ) (n : ℕ) (ha : 1 ≤ a) :
    score n w ≤ score n (fun i => w i / a) * a^2 := by
  have hp : 0 < a := by linarith
  rw [score,score,sum_mul]
  apply sum_le_sum
  intro i _
  rw [capped,capped,square_div,min_mul_of_nonneg _ _ (sq_nonneg a),one_mul]
  apply le_min
  · exact (min_le_left _ _).trans (one_le_pow₀ ha)
  · rw [div_right_comm,div_mul_cancel₀ _ (by positivity)]
    exact min_le_right _ _

theorem one_overhead (Q : ℕ) : 1 ≤ overhead Q := by
  unfold overhead
  exact le_add_of_nonneg_right (by positivity)

theorem overhead_gt (hQ : 0 < Q) : 1 < overhead Q := by
  unfold overhead
  exact lt_add_of_pos_right _ (by positivity)

variable {k : ℕ → ℕ}

theorem Density.without_slack (hk : Density k c) (hd : Dirichlet)
    (h : Profile n w) (hn : 0 < n) (ha : total n w ≤ c * Real.sqrt n) :
    score n w ≤ lower k * n := by
  have hl := (overhead_limit.pow 2).const_mul (lower k * (n:ℝ))
  rw [one_pow,mul_one] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0] with Q hQ
  have hq := overhead_gt hQ
  have hp : 0 < overhead Q := by linarith
  apply (score_div w n hq.le).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply hk.with_slack hd (h.shrink hp.le) hn
  have := hk.pos
  rw [total_div,div_lt_iff₀ hp]
  exact ha.trans_lt (lt_mul_of_one_lt_right (by positivity) hq)

end
end SumCurve
end

-- === Conjectures.RohrbachNormalized ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


/-- We can realize this scaled convolution bound on arbitrarily long grids. -/
def Grids (a c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ w : ℕ → ℝ, (∀ i, 0 ≤ w i) ∧ total n w ≤ a ∧
    ∀ s < n, c ≤ n * square w s

def stretch (n : ℕ) (c : ℝ) := Real.sqrt (2/c) * Real.sqrt n

theorem stretch_sq (hc : 0 < c) (n : ℕ) :
    stretch n c ^ 2 = 2/c*n := by
  rw [stretch,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

theorem normalized (hc : 0 < c) (hp : ∀ i, 0 ≤ w i) (hs : ∀ s < n, c ≤ n * square w s) :
    Weights n (fun i => stretch n c * w i) := by
  refine ⟨fun i => mul_nonneg (by unfold stretch;positivity) (hp i),fun s hz => ?_⟩
  calc
    (2:ℝ) = 2/c*c := (div_mul_cancel₀ _ hc.ne').symm
    _ ≤ 2/c*(n*square w s) := mul_le_mul_of_nonneg_left (hs _ hz) (by positivity)
    _ = _ := by
      rw [← mul_assoc,← stretch_sq hc n,square,square,mul_sum]
      exact sum_congr rfl fun i _ => by ring

theorem pick_grid (p : Grids a c) (hc : 0 < c) (Q T : ℕ) (hq : 0 < Q) :
    ∃ n k : ℕ, ∃ w : ℕ → ℝ, 0 < n ∧ T ≤ k ∧ Weights n w ∧ total n w < k ∧
      (k:ℝ) ≤ (a*Real.sqrt (2/c)+1/(Q:ℝ))*Real.sqrt n := by
  obtain ⟨n,hn,w,hu,ha,hs⟩ := p (((T+2)*Q)^2+1)
  let v := fun i => stretch n c * w i
  let k := ⌊total n v⌋₊ + 1 + T
  have hp : 0 ≤ stretch n c := by unfold stretch; positivity
  have ht : total n v = stretch n c * total n w := by
    unfold total v
    rw [mul_sum]
  have hz : 0 ≤ total n v := by
    rw [ht]
    exact mul_nonneg hp (sum_nonneg fun i _ => hu i)
  refine ⟨n,k,v,by omega,Nat.le_add_left _ _,normalized hc hu hs,?_,?_⟩
  · have := Nat.lt_floor_add_one (total n v)
    unfold k
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) T]
  have he : ((T:ℝ)+2)*Q ≤ Real.sqrt n := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (by omega : ((T+2)*Q)^2 ≤ n)
  have he' : (T:ℝ)+2 ≤ (1/(Q:ℝ))*Real.sqrt n := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity : 0 < (Q:ℝ))]
    exact he
  have hw := ht.le.trans (mul_le_mul_of_nonneg_left ha hp)
  have h₁ := Nat.floor_le hz
  unfold stretch at hw
  unfold k
  push_cast
  linarith

end
end Rohrbach
end

-- === Conjectures.RohrbachProfile ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


/-- One atom and the heights on unit cells. Bound each endpoint of
each affine piece separately. -/
structure Profile (L : ℕ) (a : ℝ) (w : ℕ → ℝ) (b : ℝ) : Prop where
  nonempty : 0 < L
  positive : 0 ≤ a
  heights : ∀ i, 0 ≤ w i
  left : ∀ i < L, b ≤ 2*a*w i + prev w i
  right : ∀ i < L, b ≤ 2*a*w i + square w i

variable {D R : ℕ} {B₀ : ℝ}

def refined (R : ℕ) (a : ℝ) (w : ℕ → ℝ) :=
  atom (R*a) (flat R w)

theorem Profile.rich (p : Profile D a w B₀) (hi : i < D) (hr : r < R) :
    (R:ℝ)*B₀ ≤ square (refined R a w) (i*R+r) := by
  apply le_trans _ (square_atom _ _ _)
  rw [triangle w i hr,flat_at w i hr]
  have h₁ := mul_le_mul_of_nonneg_left (p.right _ hi) (Nat.cast_nonneg (α:=ℝ) (r+1))
  have h₂ := mul_le_mul_of_nonneg_left (p.left _ hi) (Nat.cast_nonneg (α:=ℝ) (R-(r+1)))
  rw [Nat.cast_sub (show r+1 ≤ R from hr)] at h₂ ⊢
  linarith

theorem Profile.grids (p : Profile D a w B₀) :
    Grids (a + total D w) (D * B₀) := by
  intro N
  let R := N+1
  have hr : 0 < R := Nat.succ_pos _
  have hd := p.nonempty
  have hR : 0 < (R:ℝ) := by exact_mod_cast hr
  refine ⟨D*R,(Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ hd),
    fun i => refined R a w i / R,fun i => ?_,?_,fun s hs => ?_⟩
  · have ha := p.positive
    have hh := p.heights (i/R)
    dsimp only [refined,atom,flat]
    split <;> positivity
  · rw [total_div,refined,total_atom _ _ (mul_pos hd hr),total_flat]
    exact le_of_eq (by field_simp;ring)
  rw [square_div,Nat.cast_mul]
  have hi := (Nat.div_lt_iff_lt_mul hr).mpr hs
  have hm := p.rich hi (Nat.mod_lt s hr)
  rw [Nat.mul_comm,Nat.div_add_mod] at hm
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hm (sq_nonneg (R:ℝ))) (by positivity : 0 ≤ (D:ℝ)*R))
  exact le_of_eq (by field_simp)

end
end Rohrbach
end

-- === Conjectures.RohrbachLimit ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


def Limit (C : ℝ) := Tendsto (ratio true 2) atTop (𝓝 C)

theorem Limit.nonneg (h : Limit C) : 0 ≤ C :=
  ge_of_tendsto h (Eventually.of_forall (ratio_nonneg true 2))

theorem scale_large (hn : 0 < n) (hb : 0 < b) (hd : 0 < d) :
    Tendsto (fun u : ℕ => n * (scale b d u)^2) atTop atTop := by
  apply tendsto_atTop_mono (f:=fun x => x) _ tendsto_id
  intro u
  have h : u ≤ scale b d u := (Nat.le_self_pow hd.ne' u).trans (Nat.le_mul_of_pos_left _ hb)
  exact (h.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)).trans
    (Nat.le_mul_of_pos_left _ hn)

theorem lifted (hn : 0 < n) (hu : 0 < t) (hQ : 0 < Q)
    (h : Q * F true 2 (n*t^2) ≤ (Q+2*2+4)*k*t) :
    ratio true 2 (n*t^2) ≤ (1+8/(Q:ℝ))^2 * ((k:ℝ)^2/n) := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hl : (Q:ℝ)*F true 2 (n*t^2) ≤ ((Q:ℝ)+8)*k*t := by
    norm_num at h
    exact_mod_cast h
  have hs : (F true 2 (n*t^2):ℝ) ≤ (1+8/(Q:ℝ))*k*t := by
    apply le_of_mul_le_mul_left _ hq
    refine hl.trans_eq ?_
    have hq0 : (Q:ℝ) ≠ 0 := hq.ne'
    field_simp
  rw [ratio,Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ ((1+8/(Q:ℝ))*k*t)^2 / ((n:ℝ)*t^2) := by gcongr
    _ = _ := by field_simp

theorem Limit.via (h : Limit C) (hn : 0 < n) (hQ : 0 < Q) (hb : Boost true 2 n k Q) :
    C ≤ (1+8/(Q:ℝ))^2 * ((k:ℝ)^2/n) := by
  obtain ⟨b,d,hb,hd,he⟩ := hb
  unfold Limit at h
  apply le_of_tendsto (h.comp (scale_large hn hb hd))
  filter_upwards [he,eventually_gt_atTop 0] with u hu hp
  exact lifted hn (scale_pos hb hp d) hQ hu

end
end Rohrbach
end

-- === Conjectures.RohrbachRecovery ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


/-- A finite relaxation with real, nonnegative weights. -/
def Recovery (C : ℝ) : Prop :=
  ∀ {n Q k : ℕ} {w : ℕ → ℝ}, 0 < n → 0 < Q → threshold 2 Q ≤ k →
    Weights n w → total n w < k → C ≤ (1+8/(Q:ℝ))^2 * ((k:ℝ)^2/n)

theorem Limit.recovery (h : Limit C) (hd : Dirichlet) (hl : Lifts 2) : Recovery C := by
  intro n Q k w hn hQ hk p hw
  have hu := (max_le_iff.mp hk).1
  have hx := p.place hd hn hQ hk hw
  exact h.via hn hQ ((hx.near hl).boost (by decide) hQ (by omega))

end
end Rohrbach
end

-- === Conjectures.RohrbachSharp ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


theorem Recovery.upper (h : Recovery C) (p : Grids a c) (hc : 0 < c) :
    C*c ≤ 2*a^2 := by
  let l := a * Real.sqrt (2/c)
  have hl : Tendsto (fun Q : ℕ => l + 1/(Q:ℝ)) atTop (𝓝 l) := by
    simpa only [add_zero] using (tendsto_const_nhds (x:=l)).add
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have ht := ((small 8).pow 2).mul (hl.pow 2)
  rw [one_pow,one_mul] at ht
  have hu : C ≤ l^2 := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with Q hQ
    obtain ⟨n,k,w,hn,hk,hw,ha,hm⟩ := pick_grid p hc Q (threshold 2 Q) hQ
    have hv : 0 < (n:ℝ) := by exact_mod_cast hn
    apply (h hn hQ hk hw ha).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (div_le_iff₀ hv).mpr
    have ho := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k) hm 2
    rw [mul_pow,Real.sq_sqrt hv.le] at ho
    exact ho
  apply (mul_le_mul_of_nonneg_right hu hc.le).trans
  rw [show l^2 = a^2 * (2/c) by unfold l;rw [mul_pow,Real.sq_sqrt (by positivity)],
    mul_assoc,div_mul_cancel₀ _ hc.ne',mul_comm]

end
end Rohrbach
end

-- === Conjectures.RohrbachBasis ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


/-- Ordinary bases, with 0 counted and repeated summands allowed. -/
def BasisAt (n : ℕ) (A : Finset ℤ) :=
  A ⊆ Icc (0:ℤ) n ∧ ∀ i : ℕ, i ≤ n → ∃ x ∈ A, ∃ y ∈ A, x+y = (i:ℤ)

def g (n : ℕ) := sInf {k : ℕ | ∃ A, BasisAt n A ∧ A.card = k}

def reach (k : ℕ) := sSup {n : ℕ | ∃ A, BasisAt n A ∧ A.card ≤ k}

theorem rep_two {x : ℤ} : Rep A 2 x ↔ ∃ a ∈ A, ∃ b ∈ A, a+b=x := by
  constructor
  · rintro ⟨f,hf,h⟩
    rw [Fin.sum_univ_two] at h
    exact ⟨_,hf 0,_,hf 1,h⟩
  rintro ⟨a,ha,b,hb,h⟩
  refine ⟨fun i => if i = 0 then a else b,fun i => ?_,?_⟩
  · dsimp only; split <;> assumption
  simpa [Fin.sum_univ_two] using h

theorem BasisAt.zero (h : BasisAt n A) : 0 ∈ A := by
  obtain ⟨x,hx,y,hy,he⟩ := h.2 0 (Nat.zero_le _)
  have h₁ := (mem_Icc.mp (h.1 hx)).1
  have h₂ := (mem_Icc.mp (h.1 hy)).1
  rwa [show (0:ℤ) = x by omega]

theorem BasisAt.lower (h : BasisAt n A) : F true 2 n + 1 ≤ A.card := by
  have he : Basis true (A.erase 0) 2 n := by
    refine ⟨fun _ _ hx => (mem_Icc.mp (h.1 (mem_erase.mp hx).2)).1,?_⟩
    rw [insert_erase h.zero]
    exact fun i hi => rep_two.mpr (h.2 i (by omega))
  exact (Nat.add_le_add_right (F_le he) 1).trans_eq (card_erase_add_one h.zero)

theorem BasisAt.truncate (h : Basis true A 2 n) : BasisAt n (insert 0 A ∩ Icc (0:ℤ) n) := by
  refine ⟨inter_subset_right,fun i hi => ?_⟩
  obtain ⟨x,hx,y,hy,he⟩ := rep_two.mp (h.2 i (by omega))
  have hx' := h.1.zero rfl x hx
  have hy' := h.1.zero rfl y hy
  exact ⟨x,mem_inter.mpr ⟨hx,mem_Icc.mpr (by omega)⟩,
    y,mem_inter.mpr ⟨hy,mem_Icc.mpr (by omega)⟩,he⟩

theorem optimal (n : ℕ) : ∃ A, BasisAt n A ∧ A.card = g n := by
  have h := BasisAt.truncate (full true (by decide : 0 < 2) n)
  exact Nat.sInf_mem (s:={k : ℕ | ∃ A, BasisAt n A ∧ A.card = k}) ⟨_,_,h,rfl⟩

theorem BasisAt.g_le (h : BasisAt n A) : g n ≤ A.card :=
  Nat.sInf_le (show A.card ∈ {k : ℕ | ∃ B, BasisAt n B ∧ B.card = k} from ⟨A,h,rfl⟩)

theorem zero_counted (n : ℕ) : g n = F true 2 n + 1 := by
  obtain ⟨B,hB,hek⟩ := optimal n
  obtain ⟨A,hA,he⟩ := attained true (by decide : 0 < 2) n
  refine le_antisymm ?_ (hB.lower.trans_eq hek)
  exact (BasisAt.truncate hA).g_le.trans ((card_le_card inter_subset_left).trans
    ((card_insert_le _ _).trans_eq (by rw [he])))

end
end Rohrbach
end

-- === Conjectures.RohrbachInverse ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


theorem g_pos (n : ℕ) : 0 < g n := by rw [zero_counted];omega

theorem g_mono : Monotone g := by
  intro n m h
  rw [zero_counted,zero_counted]
  exact Nat.add_le_add_right (Postage.monotone true (by decide : 0 < 2) h) _

theorem g_sq (n : ℕ) : n+1 ≤ g n ^ 2 := by
  rw [zero_counted]
  exact F_lower true (by decide) n

def targets (k : ℕ) := {n : ℕ | ∃ A, BasisAt n A ∧ A.card ≤ k}

theorem mem_targets : n ∈ targets k ↔ g n ≤ k := by
  constructor
  · rintro ⟨A,ha,h⟩
    exact ha.g_le.trans h
  intro h
  obtain ⟨A,ha,he⟩ := optimal n
  exact ⟨A,ha,he.le.trans h⟩

theorem bounded (k : ℕ) : BddAbove (targets k) :=
  ⟨k^2,fun n h => (Nat.le_succ n).trans ((g_sq n).trans
    (Nat.pow_le_pow_left (mem_targets.mp h) 2))⟩

theorem zero_target (hk : 0 < k) : 0 ∈ targets k := by
  refine ⟨{0},⟨by simp,fun i hi => ?_⟩,by rw [card_singleton];exact hk⟩
  exact ⟨0,mem_singleton_self _,0,mem_singleton_self _,by omega⟩

theorem range_mem (hk : 0 < k) : reach k ∈ targets k :=
  Nat.sSup_mem (show (targets k).Nonempty from ⟨0,zero_target hk⟩) (bounded k)

theorem inverse (hk : 0 < k) : g n ≤ k ↔ n ≤ reach k := by
  constructor
  · exact fun h => le_csSup (bounded k) (mem_targets.mpr h)
  exact fun h => (g_mono h).trans (mem_targets.mp (range_mem hk))

theorem range_large : Tendsto reach atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (g n)] with k hk
  exact (inverse ((g_pos n).trans_le hk)).mp hk

end
end Rohrbach
end

-- === Conjectures.RohrbachAsymptotic ===
section
namespace Rohrbach
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N : ℕ} {C L c a : ℝ}
  {w u v : ℕ → ℝ} {A B : Finset ℤ}


theorem Limit.counted (hc : Limit C) :
    Tendsto (fun n : ℕ => (g n:ℝ)^2/n) atTop (𝓝 C) := by
  have hf : Tendsto (F true 2) atTop atTop :=
    tendsto_atTop.mpr (eventually_large true (by decide))
  have ht := (((small 1).comp hf).pow 2).mul hc
  rw [one_pow,one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_large true (by decide : 0 < 2) 1] with n hn
  have h : 0 < (F true 2 n:ℝ) := by exact_mod_cast hn
  rw [zero_counted,Nat.cast_add,Nat.cast_one]
  simp only [Function.comp_apply,ratio]
  rw [← mul_div_assoc,← mul_pow]
  congr 2
  field_simp

theorem Limit.one_le (hc : Limit C) : 1 ≤ C := by
  apply ge_of_tendsto hc.counted
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)),one_mul]
  exact_mod_cast (Nat.le_succ n).trans (g_sq n)

theorem Limit.reverse (hc : Limit C) :
    Tendsto (fun n : ℕ => (n:ℝ)/(g n:ℝ)^2) atTop (𝓝 (1/C)) := by
  have hp : 0 < C := zero_lt_one.trans_le hc.one_le
  simpa [one_div] using hc.counted.inv₀ hp.ne'

theorem range_lower (hk : 0 < k) :
    ((reach k + 1 : ℕ):ℝ) / (g (reach k+1) : ℝ)^2 - 1/(k:ℝ)^2 ≤
      (reach k : ℝ) / (k:ℝ)^2 := by
  have hn : k < g (reach k+1) := lt_of_not_ge (by rw [inverse hk];omega)
  rw [sub_le_iff_le_add,← add_div,Nat.cast_add,Nat.cast_one]
  gcongr

theorem range_upper (hk : 0 < k) :
    (reach k : ℝ) / (k:ℝ)^2 ≤ (reach k:ℝ) / (g (reach k):ℝ)^2 := by
  have hu := mem_targets.mp (range_mem hk)
  have hp := g_pos (reach k)
  gcongr

theorem Limit.range_limit (hc : Limit C) :
    Tendsto (fun k : ℕ => (reach k:ℝ) / (k:ℝ)^2) atTop (𝓝 (1/C)) := by
  have ht : Tendsto (fun k : ℕ => reach k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ _) range_large
  have hz : Tendsto (fun k : ℕ => (1:ℝ)/(k:ℝ)^2) atTop (𝓝 0) := by
    simpa [div_pow] using
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop).pow 2
  have hl := (hc.reverse.comp ht).sub hz
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (hc.reverse.comp range_large)
    ((eventually_gt_atTop 0).mono fun _ hk => range_lower hk)
    ((eventually_gt_atTop 0).mono fun _ hk => range_upper hk)

end
end Rohrbach
end

-- === Conjectures.RohrbachBracket ===
section
namespace Rohrbach
open Finset
noncomputable section

open Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

/-- Subprobabilities suffice: adding the unused mass to coordinate
zero only increases the coefficients. -/
structure Fits (n : ℕ) (w : ℕ → ℝ) (c : ℝ) : Prop where
  pos : ∀ i, 0 ≤ w i
  mass : total n w ≤ 1
  bound : ∀ i < n, c ≤ n * square w i

def levels (n : ℕ) := { c | ∃ w, Fits n w c }

def peak (n : ℕ) := sSup (levels n)

theorem zero_fits (n : ℕ) : Fits n (fun _ => 0) 0 := by
  constructor <;> simp [total,square]

theorem levels_nonempty (n : ℕ) : (levels n).Nonempty :=
  ⟨_,_,zero_fits n⟩

theorem padded_square (w : ℕ → ℝ) (hi : i < n) :
    square w i = ∑ j ∈ range n, w j * translate j w i := by
  rw [← sum_subset (range_mono (show i+1 ≤ n from hi)) (by
    intro j _ hj
    rw [mem_range] at hj
    rw [translate_zero w (by omega : i < j),mul_zero])]
  exact sum_congr rfl fun j hj => by
    have := mem_range.mp hj
    rw [Rohrbach.translate,if_pos (by omega : j ≤ i)]

theorem square_total (hu : ∀ i, 0 ≤ u i) (n : ℕ) :
    total n (square u) ≤ (total n u)^2 := by
  rw [total,sq,total,sum_mul,
    sum_congr rfl (fun i hi => padded_square u (mem_range.mp hi)),sum_comm]
  apply sum_le_sum
  intro j _
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (total_translate hu j _) (hu _)

theorem Fits.one (h : Fits n w c) (hn : 0 < n) : c ≤ 1 := by
  have hl := sum_le_sum (s:=range n) fun i hi => h.bound i (mem_range.mp hi)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at hl
  have hm : 0 ≤ total n w := sum_nonneg fun i _ => h.pos _
  have hu := (square_total h.pos n).trans (pow_le_pow_left₀ hm h.mass 2)
  rw [one_pow] at hu
  exact ((mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp hl).trans hu

theorem levels_bdd (hn : 0 < n) : BddAbove (levels n) := by
  refine ⟨1,?_⟩
  rintro b ⟨w,h⟩
  exact h.one hn

theorem Fits.le_peak (h : Fits n w c) (hn : 0 < n) : c ≤ peak n :=
  le_csSup (levels_bdd hn) (show c ∈ levels n from ⟨_,h⟩)

theorem peak_bounds (hn : 0 < n) : 0 ≤ peak n ∧ peak n ≤ 1 :=
  ⟨(zero_fits n).le_peak hn,csSup_le (levels_nonempty n)
    (by rintro c ⟨w,h⟩;exact h.one hn)⟩

end
end Rohrbach
end

-- === Conjectures.SumCurveCurve ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

def values (c : ℝ) : Set ℝ :=
  {z | ∃ n w, 0 < n ∧ Profile n w ∧ total n w ≤ c * Real.sqrt n ∧ z = score n w / n}

def curve (c : ℝ) := sSup (values c)

theorem zero_profile (n : ℕ) : Profile n (fun _ => 0) :=
  ⟨fun _ => le_rfl,fun _ _ => rfl⟩

theorem zero_mem (hc : 0 ≤ c) : 0 ∈ values c := by
  refine ⟨1,_,by decide,zero_profile _,?_,?_⟩
  · simpa [total] using hc
  simp [score,capped,Rohrbach.square]

theorem values_bdd (c : ℝ) : ∀ z ∈ values c, z ≤ 2 := by
  rintro _ ⟨n,w,hn,_,_,rfl⟩
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (score_upper _ _)

theorem curve_nonneg (hc : 0 ≤ c) : 0 ≤ curve c :=
  le_csSup ⟨2,values_bdd c⟩ (zero_mem hc)

theorem curve_bdd (hc : 0 ≤ c) : curve c ≤ 2 :=
  csSup_le ⟨0,zero_mem hc⟩ (values_bdd c)

theorem Profile.le_curve (h : Profile n w) (hn : 0 < n)
    (ha : total n w ≤ c * Real.sqrt n) : score n w ≤ curve c * n := by
  rw [← div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  exact le_csSup ⟨2,values_bdd c⟩ (show score n w / n ∈ values c from ⟨n,w,hn,h,ha,rfl⟩)

theorem Density.lower_curve {k : ℕ → ℕ} (hk : Density k c) (hd : Dirichlet) :
    curve c ≤ lower k := by
  apply csSup_le ⟨0,zero_mem hk.pos.le⟩
  rintro _ ⟨n,w,hn,h,ha,rfl⟩
  exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (hk.without_slack hd h hn ha)

theorem Profile.total_eq (h : Profile n w) (hm : n ≤ m) : total m w = total n w := by
  symm
  apply sum_subset (range_mono hm)
  intro i _ hi
  exact h.stop _ (by simpa using hi)

theorem Profile.score_le (h : Profile n w) : score n w ≤ (total n w)^2 / 2 := by
  have hb := square_total h.pos (2*n)
  rw [h.total_eq (by omega : n ≤ 2*n)] at hb
  refine le_trans ?_ (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 2))
  rw [total,divide_sum]
  exact sum_le_sum fun _ _ => min_le_right _ _

theorem curve_pairs (hc : 0 ≤ c) : curve c ≤ c^2/2 := by
  apply csSup_le ⟨0,zero_mem hc⟩
  rintro _ ⟨n,w,hn,h,hb,rfl⟩
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  have he := pow_le_pow_left₀ (by exact sum_nonneg fun i _ => h.pos i : 0 ≤ total n w) hb 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at he
  linarith only [he,h.score_le]

end
end SumCurve
end

-- === Conjectures.SumCurveMass ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

theorem Profile.shift_mass (h : Profile n w) (hi : n+i ≤ m) :
    total m (translate i w) = total n w := by
  rw [← h.total_eq (show n ≤ m-i by omega),total,total]
  conv_lhs => rw [← Nat.add_sub_of_le (by omega : i ≤ m),sum_range_add]
  have hz : (∑ j ∈ range i, translate i w j) = 0 :=
    sum_eq_zero fun _ hj => translate_zero _ (mem_range.mp hj)
  rw [hz,zero_add]
  exact sum_congr rfl fun j _ => by
    rw [Rohrbach.translate,if_pos (by omega : i ≤ i+j),show i+j-i=j by omega]

theorem Profile.total_square (h : Profile n w) :
    total (2*n) (Rohrbach.square w) = (total n w)^2 := by
  rw [total,sum_congr rfl fun i hi => padded_square w (mem_range.mp hi),sum_comm]
  simp_rw [← mul_sum]
  rw [← sum_subset (s₁:=range n) (range_mono (show n ≤ 2*n by omega)) (by
    intro i _ hi
    rw [h.stop i (by simpa using hi),zero_mul])]
  rw [sq,total,sum_mul]
  exact sum_congr rfl fun i hi => congrArg (w i * ·)
    (h.shift_mass (by have := mem_range.mp hi;omega : n+i ≤ 2*n))

theorem Profile.window (h : Profile n w) (m : ℕ) :
    Profile (n+m) (Rohrbach.window m w) := by
  refine ⟨window_pos h.pos m,fun i hi => sum_eq_zero fun t ht => ?_⟩
  have := mem_range.mp ht
  rw [Rohrbach.translate,if_pos (by omega : t ≤ i),h.stop _ (by omega)]

theorem Profile.window_mass (h : Profile n w) (m : ℕ) :
    total (n+m) (Rohrbach.window m w) = m*total n w := by
  rw [total]
  simp only [Rohrbach.window]
  rw [sum_comm]
  change ∑ t ∈ range m, total (n+m) (translate t w) = _
  rw [sum_congr rfl (fun t ht => h.shift_mass
    (by have := mem_range.mp ht;omega : n+t ≤ n+m)),sum_const,card_range,nsmul_eq_mul]

end
end SumCurve
end

-- === Conjectures.SumCurveInfimum ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

/-- A probability vector extended by zero. -/
structure Law (n : ℕ) (w : ℕ → ℝ) : Prop extends Profile n w where
  length : 0 < n
  mass : total n w = 1

def Caps (n : ℕ) (w : ℕ → ℝ) (a : ℝ) :=
  ∀ s, (n:ℝ)*Rohrbach.square w s ≤ a

def bounds : Set ℝ := {a | ∃ n w, Law n w ∧ Caps n w a}

def height := sInf bounds

theorem unit_law : Law 1 (fun i => if i=0 then 1 else 0) := by
  refine ⟨⟨fun i => by split <;> norm_num,?_⟩,by decide,by simp [total]⟩
  intro i hi
  simp [show i ≠ 0 by omega]

theorem first_bound : 1 ∈ bounds := by
  refine ⟨1,_,unit_law,fun s => ?_⟩
  by_cases h : s=0
  · simp [h,Rohrbach.square]
  rw [unit_law.toProfile.last (by omega : 2*1 ≤ s+1)]
  simp

theorem Law.area (h : Law n w) : total (2*n) (Rohrbach.square w) = 1 := by
  rw [h.toProfile.total_square,h.mass,one_pow]

theorem average_le (ha : a ∈ bounds) : 1/2 ≤ a := by
  obtain ⟨n,w,h,hb⟩ := ha
  have hl := sum_le_sum (s:=range (2*n)) (fun i _ => hb i)
  rw [← mul_sum,← total,h.area,sum_const,card_range,nsmul_eq_mul] at hl
  push_cast at hl
  have := h.length
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp
  linarith only [hl]

theorem height_le (ha : a ∈ bounds) : height ≤ a := csInf_le ⟨1/2,fun _ => average_le⟩ ha

theorem height_pos : 0 < height := by
  have h : 1/2 ≤ height := le_csInf ⟨_,first_bound⟩ (fun _ => average_le)
  linarith

def threshold := Real.sqrt (2/height)

theorem threshold_pos : 0 < threshold :=
  Real.sqrt_pos_of_pos (div_pos (by norm_num) height_pos)

theorem threshold_sq : threshold^2 = 2/height :=
  Real.sq_sqrt (div_nonneg (by norm_num) height_pos.le)

end
end SumCurve
end

-- === Conjectures.SumCurveScale ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

def times (a : ℝ) (w : ℕ → ℝ) (i : ℕ) := a * w i

theorem times_total (a : ℝ) (n : ℕ) (w : ℕ → ℝ) : total n (times a w) = a * total n w := by
  simp only [total,times,mul_sum]

theorem times_square (a : ℝ) (w : ℕ → ℝ) (s : ℕ) :
    Rohrbach.square (times a w) s = a^2 * Rohrbach.square w s := by
  rw [Rohrbach.square,Rohrbach.square,mul_sum]
  exact sum_congr rfl fun _ _ => by unfold times;ring

theorem Profile.times (h : Profile n w) (ha : 0 ≤ a) :
    Profile n (SumCurve.times a w) :=
  ⟨fun i => mul_nonneg ha (h.pos i),fun i hi => by
    rw [SumCurve.times,h.stop _ hi,mul_zero]⟩

theorem Law.score (h : Law n w) (a : ℝ) (hb : ∀ s, a^2 * Rohrbach.square w s ≤ 2) :
    SumCurve.score n (times a w) = a^2/2 := by
  have he : ∀ i, capped (times a w) i = a^2 * Rohrbach.square w i / 2 := by
    intro i
    rw [capped,times_square,min_eq_right (by linarith [hb i])]
  rw [SumCurve.score]
  simp only [he]
  rw [← divide_sum,← mul_sum,← total,h.area,mul_one]

theorem Law.no_loss (h : Law n w) (hb : Caps n w a) (ha : 0 < a) :
    1/a ≤ curve threshold := by
  let z := Real.sqrt (2/a) * Real.sqrt n
  have hz : z^2 = (2/a)*n := by
    unfold z
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  have hs : ∀ s, z^2 * Rohrbach.square w s ≤ 2 := by
    intro s
    rw [hz,mul_assoc,div_mul_eq_mul_div,div_le_iff₀ ha]
    linarith only [hb s]
  have hl := (h.toProfile.times (show 0 ≤ z by unfold z;positivity)).le_curve
    (c:=threshold) h.length (by
      rw [times_total,h.mass,mul_one]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_left (by norm_num) height_pos (height_le ⟨n,w,h,hb⟩)))
        (Real.sqrt_nonneg _))
  rw [h.score _ hs,hz] at hl
  have hn0 : (0 : ℝ) < (n:ℝ) := by exact_mod_cast h.length
  apply le_of_mul_le_mul_right _ hn0
  have h1 : (1 / a) * (n:ℝ) = (2 / a) * (n:ℝ) / 2 := by ring
  have h2 : curve threshold * (n:ℝ) = (n:ℝ) * curve threshold := mul_comm _ _
  linarith

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureCore ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
/-- Work with half-open intervals. Endpoints have zero mass for densities. -/
def Based (μ : Measure ℝ) (c : ℝ) := ∀ᵐ x ∂μ, x ∈ Set.Ico 0 c

structure ContinuousLaw (μ : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure μ
  ac : μ ≪ volume
  support : Based μ 1

def cell (n i : ℕ) : Set ℝ := Set.Ico ((i:ℝ)/n) ((i+1:ℝ)/n)

def bins (n : ℕ) (μ : Measure ℝ) (i : ℕ) := μ.real (cell n i)

theorem cell_measurable (n i : ℕ) : MeasurableSet (cell n i) := measurableSet_Ico

theorem cell_spec (hn : 0 < n) {x : ℝ} :
    x ∈ cell n i ↔ (i:ℝ) ≤ n*x ∧ n*x < (i:ℝ)+1 := by
  have hp : 0 < (n:ℝ) := by positivity
  rw [cell,Set.mem_Ico,div_le_iff₀ hp,lt_div_iff₀ hp,mul_comm x]

theorem cell_unique (hn : 0 < n) {x : ℝ} (hi : x ∈ cell n i)
    (hj : x ∈ cell n j) : i = j := by
  rw [cell_spec hn] at hi hj
  have hu : i < j+1 := by exact_mod_cast hi.1.trans_lt hj.2
  have hv : j < i+1 := by exact_mod_cast hj.1.trans_lt hi.2
  omega

theorem cell_disjoint (hn : 0 < n) (S : Set ℕ) : S.PairwiseDisjoint (cell n) :=
  fun _ _ _ _ h => Set.disjoint_left.mpr fun _ hi hj => h (cell_unique hn hi hj)

theorem locate (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    x ∈ cell n ⌊n*x⌋₊ :=
  (cell_spec hn).mpr ⟨Nat.floor_le (by positivity),Nat.lt_floor_add_one _⟩

theorem volume_cell (n : ℕ) (i : ℕ) :
    volume (cell n i) = ENNReal.ofReal (1/(n:ℝ)) := by
  rw [cell,Real.volume_Ico]
  congr 1
  ring

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureDiagonal ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
theorem diagonal {Y : Type*} [AddCommMonoid Y] {g : ℕ → ℕ → Y}
    (hz : ∀ i j, n ≤ i ∨ n ≤ j → g i j = 0) :
    ∑ s ∈ range (2*n), (∑ i ∈ range (s+1), g i (s-i)) =
      ∑ i ∈ range n, ∑ j ∈ range n, g i j := by
  let p (s i : ℕ) := if i ≤ s then g i (s-i) else 0
  have hh (s : ℕ) :
      (∑ i ∈ range (s+1), g i (s-i)) = ∑ i ∈ range n, p s i := by
    have hp : (∑ i ∈ range (s+1), g i (s-i)) = ∑ i ∈ range (s+1), p s i :=
      sum_congr rfl (fun i hi => (if_pos (by have := mem_range.mp hi;omega : i ≤ s)).symm)
    rw [hp]
    rcases le_total (s+1) n with hl | hl
    · apply sum_subset (range_mono hl)
      intro i _ hi
      rw [mem_range] at hi
      exact if_neg (by omega : ¬i ≤ s)
    symm
    apply sum_subset (range_mono hl)
    intro i _ hi
    rw [mem_range] at hi
    simp [p,hz i _ (Or.inl (by omega))]
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  conv_lhs => rw [← Nat.add_sub_of_le (by omega : i ≤ 2*n),sum_range_add]
  have he : (∑ s ∈ range i, p s i) = 0 :=
    sum_eq_zero fun s hs => if_neg (by have := mem_range.mp hs;omega : ¬i ≤ s)
  rw [he,zero_add]
  have hp : ∀ j, p (i+j) i = g i j := fun j => by simp [p]
  simp_rw [hp]
  symm
  refine sum_subset (range_mono (by omega : n ≤ 2*n-i)) ?_
  intro j _ hj
  exact hz i j (Or.inr (by simpa using hj))

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureSpikes ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
def spikes (n k : ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ range k, ENNReal.ofReal (w i) • Measure.dirac ((i:ℝ)/n)

instance spikes_finite (n k : ℕ) (w : ℕ → ℝ) : IsFiniteMeasure (spikes n k w) := by
  constructor
  rw [spikes,Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

theorem finite_scaled (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal a • μ) := by
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem spikes_mass (hw : ∀ i, 0 ≤ w i) (n k : ℕ) :
    spikes n k w Set.univ = ENNReal.ofReal (total k w) := by
  rw [spikes,Measure.finsetSum_apply,total,ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)]
  simp [Measure.smul_apply]

theorem Law.prob (h : Law n w) : IsProbabilityMeasure (spikes n n w) := by
  constructor
  rw [spikes_mass h.pos,h.mass,ENNReal.ofReal_one]

theorem spikes_scale (n k : ℕ) (w : ℕ → ℝ) (ha : 0 ≤ a) :
    spikes n k (times a w) = ENNReal.ofReal a • spikes n k w := by
  simp only [spikes,times,ENNReal.ofReal_mul ha,mul_smul,Finset.smul_sum]

theorem spikes_mono (n k : ℕ) (hf : ∀ i, w i ≤ f i) : spikes n k w ≤ spikes n k f := by
  intro S
  rw [spikes,spikes,Measure.finsetSum_apply,Measure.finsetSum_apply]
  exact sum_le_sum fun i _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (hf i)) _

theorem spikes_conv [SFinite μ] (n k : ℕ) (w : ℕ → ℝ) :
    spikes n k w ∗ μ =
      ∑ i ∈ range k, ENNReal.ofReal (w i) • (Measure.dirac ((i:ℝ)/n) ∗ μ) := by
  induction k with
  | zero => simp [spikes,Measure.zero_conv]
  | succ k ih =>
    have := finite_scaled (Measure.dirac ((k:ℝ)/n)) (w k)
    rw [spikes,sum_range_succ,sum_range_succ,← spikes,Measure.add_conv,ih,Measure.conv_smul_left]

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureProduct ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
theorem Profile.product (h : Profile n w) :
    spikes n n w ∗ spikes n n w = spikes n (2*n) (Rohrbach.square w) := by
  let g (i j : ℕ) :=
    ENNReal.ofReal (w i * w j) • Measure.dirac (((i+j:ℕ):ℝ)/n)
  have hz (i j : ℕ) (hi : n ≤ i ∨ n ≤ j) : g i j = 0 := by
    rcases hi with hi | hj
    · simp [g,h.stop i hi]
    simp [g,h.stop j hj]
  rw [spikes_conv]
  refine Eq.trans ?_ ((diagonal hz).symm.trans ?_)
  · refine sum_congr rfl ?_
    intro i _
    rw [Measure.conv_comm,spikes_conv,Finset.smul_sum]
    apply sum_congr rfl
    intro j _
    rw [Measure.dirac_conv_dirac,smul_smul]
    unfold g
    rw [ENNReal.ofReal_mul (h.pos _),Nat.cast_add,add_div,add_comm ((i:ℝ)/n)]
  unfold spikes
  refine sum_congr rfl fun s _ => ?_
  rw [Rohrbach.square,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (h.pos _) (h.pos _)),Finset.sum_smul]
  exact sum_congr rfl fun i hi => by
    unfold g
    rw [Nat.add_sub_of_le (by have := mem_range.mp hi;omega : i ≤ s)]

theorem conv_mono [SFinite ξ] (he : μ ≤ ν) : μ ∗ ξ ≤ ν ∗ ξ :=
  Measure.map_mono (Measure.prod_mono he le_rfl) (by fun_prop)

theorem Profile.expand (h : Profile n w) [IsFiniteMeasure μ] :
    (spikes n n w ∗ μ) ∗ (spikes n n w ∗ μ) =
      (spikes n (2*n) (Rohrbach.square w) ∗ μ) ∗ μ := by
  rw [← h.product]
  simp only [← Measure.conv_assoc]
  rw [Measure.conv_assoc _ μ,Measure.conv_comm μ (spikes n n w),← Measure.conv_assoc]

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureUniform ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
def uniform (n : ℕ) : Measure ℝ := (n:ℝ≥0∞) • volume.restrict (cell n 0)

theorem uniform_prob (hn : 0 < n) : IsProbabilityMeasure (uniform n) := by
  constructor
  rw [uniform,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,volume_cell,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    mul_one_div_cancel (by positivity),ENNReal.ofReal_one]

theorem uniform_ac (n : ℕ) : uniform n ≪ volume := by
  intro S h
  rw [uniform,Measure.smul_apply,Measure.restrict_apply' (cell_measurable _ _),
    measure_mono_null Set.inter_subset_left h,smul_zero]

theorem uniform_shift (hn : 0 < n) (i : ℕ) :
    Measure.dirac ((i:ℝ)/n) ∗ uniform n = (n:ℝ≥0∞) • volume.restrict (cell n i) := by
  have := uniform_prob hn
  let f (x : ℝ) := (i:ℝ)/n+x
  have hf : Measurable f := by unfold f;fun_prop
  have hi : f ⁻¹' cell n i = cell n 0 := by
    ext x
    rw [Set.mem_preimage,cell_spec hn,cell_spec hn]
    unfold f
    rw [mul_add,mul_div_cancel₀ _ (by positivity),Nat.cast_zero]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have he : Measure.map f volume = volume :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self _
  rw [Measure.dirac_conv]
  ext S hs
  change (Measure.map f (uniform n)) S = _
  rw [Measure.map_apply hf hs,uniform,Measure.smul_apply,Measure.smul_apply,
    Measure.restrict_apply (hf hs),Measure.restrict_apply hs,← hi,← Set.preimage_inter,
    ← Measure.map_apply hf (hs.inter (cell_measurable n i)),he]

theorem conv_volume (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume : Measure ℝ) ∗ μ = volume := by
  rw [Measure.conv_comm]
  ext S hs
  rw [← lintegral_indicator_one hs,Measure.lintegral_conv (by measurability)]
  have he (x : ℝ) : ∫⁻ y, S.indicator (1 : ℝ → ℝ≥0∞) (x+y) = volume S := by
    change ∫⁻ y, S.indicator 1 ((fun t => x+t) y) = _
    simp only [← Set.indicator_comp_right,Pi.one_comp]
    rw [lintegral_indicator_one (hs.preimage (by fun_prop)),
      ← Measure.map_apply (by fun_prop) hs,Measure.IsAddLeftInvariant.map_add_left_eq_self]
  simp [he]

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureBins ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
theorem Based.sum (h : Based μ 1) : Based (μ ∗ μ) 2 := by
  rw [Based,Measure.conv]
  apply (ae_map_iff (by fun_prop) (p:=fun x : ℝ => x ∈ Set.Ico 0 2) measurableSet_Ico).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with p hx hy
  exact ⟨add_nonneg hx.1 hy.1,by
    change p.1+p.2 < 2
    linarith [show p.1 < 1 from hx.2,show p.2 < 1 from hy.2]⟩

theorem Based.of_le {b : ℝ≥0∞} (h : Based μ c) (he : ν ≤ b • μ) : Based ν c := by
  apply Eventually.filter_mono (ae_mono he)
  rw [ae_iff,Measure.smul_apply,smul_eq_mul,show μ {x | x ∉ Set.Ico 0 c} = 0 from
    ae_iff.mp h,mul_zero]

theorem Based.profile (h : Based μ k) (hn : 0 < n) : Profile (k*n) (bins n μ) := by
  refine ⟨fun _ => measureReal_nonneg,fun i hi => ?_⟩
  have he : μ (cell n i) = 0 := by
    refine le_antisymm ?_ bot_le
    rw [← measure_empty (μ:=μ)]
    apply measure_mono_ae
    filter_upwards [h] with x hx
    intro hc
    have hh := ((cell_spec hn).mp hc).1
    have hu : (k:ℝ)*n ≤ i := by exact_mod_cast hi
    have hv := mul_lt_mul_of_pos_left hx.2 (by positivity : 0 < (n:ℝ))
    exfalso
    linarith
  simp [bins,Measure.real,he]

theorem Based.total [IsFiniteMeasure μ] (h : Based μ k) (hn : 0 < n) :
    Rohrbach.total (k*n) (bins n μ) = μ.real Set.univ := by
  rw [Rohrbach.total]
  simp only [bins]
  rw [← measureReal_biUnion_finset (cell_disjoint hn ↑(range (k*n))) (fun i _ => cell_measurable n i)]
  apply measureReal_congr
  filter_upwards [h] with x hx
  have hl := locate hn hx.1
  have hi : ⌊n*x⌋₊ < k*n := by
    have hm := ((cell_spec hn).mp hl).1.trans_lt
      (mul_lt_mul_of_pos_left hx.2 (by positivity : 0 < (n:ℝ)))
    rw [mul_comm (n:ℝ) (k:ℝ)] at hm
    exact_mod_cast hm
  exact propext ⟨fun _ => trivial,fun _ => Set.mem_iUnion₂.mpr ⟨_,mem_range.mpr hi,hl⟩⟩

theorem ContinuousLaw.discrete (h : ContinuousLaw μ) (hn : 0 < n) : Law n (bins n μ) := by
  have := h.prob
  refine ⟨by simpa using Based.profile (μ:=μ) (k:=1) (by simpa using h.support) hn,hn,?_⟩
  simpa [Measure.real] using Based.total (k:=1) (μ:=μ) (by simpa using h.support) hn

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureBand ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
variable {α : Type*}

/-- The last m cells up to index s, clipped at zero. -/
def band (f : ℕ → Set α) (m s : ℕ) := ⋃ i ∈ range (min m (s+1)), f (s-i)

theorem mem_band {f : ℕ → Set α} {x : α} :
    x ∈ band f m s ↔ ∃ i, i ≤ s ∧ s < i+m ∧ x ∈ f i := by
  simp only [band,Set.mem_iUnion,mem_range,lt_min_iff]
  constructor
  · rintro ⟨i,⟨hm,hi⟩,hx⟩
    exact ⟨s-i,by omega,by omega,hx⟩
  rintro ⟨i,hi,hm,hx⟩
  exact ⟨s-i,⟨by omega,by omega⟩,by rwa [show s-(s-i)=i by omega]⟩

theorem window_clip (w : ℕ → ℝ) (m s : ℕ) :
    window m w s = ∑ i ∈ range (min m (s+1)), w (s-i) := by
  rw [← window_formula w (min_le_right m (s+1))]
  symm
  refine sum_subset (range_mono (min_le_left _ _)) ?_
  intro i hi hh
  rw [mem_range] at hi hh
  exact translate_zero _ (by omega)

variable [MeasurableSpace α] {μ' : Measure α} [IsFiniteMeasure μ'] {f' : ℕ → Set α}

theorem band_measurable (hm : ∀ i, MeasurableSet (f' i)) (m s : ℕ) :
    MeasurableSet (band f' m s) :=
  MeasurableSet.biUnion (countable_toSet _) fun _ _ => hm _

theorem window_measure (hm : ∀ i, MeasurableSet (f' i))
    (hd : ∀ {i j x}, x ∈ f' i → x ∈ f' j → i=j) (m s : ℕ) :
    window m (fun i => μ'.real (f' i)) s = μ'.real (band f' m s) := by
  rw [window_clip,band,measureReal_biUnion_finset _ (fun i _ => hm _)]
  intro i hi j hj hn
  simp only [mem_coe,mem_range,lt_min_iff] at hi hj
  exact Set.disjoint_left.mpr fun x h₁ h₂ => hn (by have := hd h₁ h₂;omega)

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureRows ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
def row (n s : ℕ) := ⋃ i ∈ range (s+1), cell n i ×ˢ cell n (s-i)

theorem row_measurable (n s : ℕ) : MeasurableSet (row n s) :=
  MeasurableSet.biUnion (countable_toSet _) fun _ _ =>
    (cell_measurable _ _).prod (cell_measurable _ _)

variable {p : ℝ × ℝ}

theorem row_iff : p ∈ row n s ↔
    ∃ i j, i+j=s ∧ p.1 ∈ cell n i ∧ p.2 ∈ cell n j := by
  simp only [row,Set.mem_iUnion,mem_range,Set.mem_prod]
  constructor
  · rintro ⟨i,hi,hp⟩
    exact ⟨i,s-i,by omega,hp⟩
  rintro ⟨i,j,rfl,hi,hj⟩
  exact ⟨i,by omega,hi,by rwa [show i+j-i=j by omega]⟩

theorem row_unique (hn : 0 < n) (hi : p ∈ row n i) (hj : p ∈ row n j) : i=j := by
  obtain ⟨a,b,rfl,ha,hb⟩ := row_iff.mp hi
  obtain ⟨c,d,rfl,hc,hd⟩ := row_iff.mp hj
  rw [cell_unique hn ha hc,cell_unique hn hb hd]

theorem row_measure [IsFiniteMeasure μ] (hn : 0 < n) (s : ℕ) :
    Rohrbach.square (bins n μ) s = (μ.prod μ).real (row n s) := by
  rw [row,measureReal_biUnion_finset _ (fun _ _ =>
    (cell_measurable _ _).prod (cell_measurable _ _))]
  · simp [measureReal_prod_prod,Rohrbach.square,bins]
  intro i _ j _ hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij (cell_unique hn hi.1 hj.1)

theorem row_window [IsFiniteMeasure μ] (hn : 0 < n) (m s : ℕ) :
    window m (Rohrbach.square (bins n μ)) s = (μ.prod μ).real (band (row n) m s) := by
  have he := funext (row_measure (μ:=μ) hn)
  rw [he]
  exact window_measure (row_measurable n) (fun hi hj => row_unique hn hi hj) _ _

theorem bin_window [IsFiniteMeasure μ] (hn : 0 < n) (m s : ℕ) :
    window m (bins n μ) s = μ.real (band (cell n) m s) :=
  window_measure (cell_measurable n) (fun hi hj => cell_unique hn hi hj) _ _

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureCarry ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
variable {p : ℝ × ℝ}

theorem carry (hn : 0 < n) (hr : p ∈ row n i) (hc : p.1+p.2 ∈ cell n j) :
    i ≤ j ∧ j ≤ i+1 := by
  obtain ⟨u,v,rfl,ha,hb⟩ := row_iff.mp hr
  rw [cell_spec hn] at ha hb hc
  have h₁ : u+v < j+1 := by
    exact_mod_cast (show (u:ℝ)+v < j+1 by linarith)
  have h₂ : j < u+v+2 := by
    exact_mod_cast (show (j:ℝ) < u+v+2 by linarith)
  omega

theorem rounded_up (hn : 0 < n) (hm : p ∈ band (row n) m s) :
    p.1+p.2 ∈ band (cell n) (m+1) (s+1) := by
  obtain ⟨i,hi,hl,hr⟩ := mem_band.mp hm
  have hp : 0 ≤ p.1+p.2 := by
    obtain ⟨u,v,_,ha,hb⟩ := row_iff.mp hr
    exact add_nonneg (le_trans (by positivity) ha.1) (le_trans (by positivity) hb.1)
  have hc := locate hn hp
  have := carry hn hr hc
  exact mem_band.mpr ⟨_,by omega,by omega,hc⟩

theorem rounded_down (hn : 0 < n) (ha : 0 ≤ p.1) (hb : 0 ≤ p.2)
    (hm : p.1+p.2 ∈ band (cell n) m s) : p ∈ band (row n) (m+1) s := by
  obtain ⟨i,hi,hl,hc⟩ := mem_band.mp hm
  have hr : p ∈ row n (⌊n*p.1⌋₊+⌊n*p.2⌋₊) :=
    row_iff.mpr ⟨_,_,rfl,locate hn ha,locate hn hb⟩
  have := carry hn hr hc
  exact mem_band.mpr ⟨_,by omega,by omega,hr⟩

theorem band_sum [IsFiniteMeasure μ] (n m s : ℕ) :
    (μ ∗ μ).real (band (cell n) m s) =
      (μ.prod μ).real {p | p.1+p.2 ∈ band (cell n) m s} := by
  rw [Measure.real,Measure.real,Measure.conv,
    Measure.map_apply (by fun_prop) (band_measurable (cell_measurable n) m s)]
  rfl

theorem window_upper [IsFiniteMeasure μ] (hn : 0 < n) (m s : ℕ) :
    window m (Rohrbach.square (bins n μ)) s ≤ (μ ∗ μ).real (band (cell n) (m+1) (s+1)) := by
  rw [row_window hn,band_sum]
  exact measureReal_mono (fun _ => rounded_up hn)

theorem ContinuousLaw.window_lower (h : ContinuousLaw μ) (hn : 0 < n) (m s : ℕ) :
    (μ ∗ μ).real (band (cell n) m s) ≤ window (m+1) (Rohrbach.square (bins n μ)) s := by
  have := h.prob
  rw [row_window hn,band_sum,Measure.real,Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.support,
    Measure.quasiMeasurePreserving_snd.ae h.support] with p ha hb
  exact fun hm => rounded_down hn ha.1 hb.1 hm

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureDominance ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
theorem real_domination (ha : 0 ≤ a) (he : μ ≤ ENNReal.ofReal a • ν) (S : Set ℝ)
    (ht : ν S ≠ ⊤) : μ.real S ≤ a * ν.real S := by
  have hb : μ S ≤ ENNReal.ofReal a * ν S := he S
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) hb
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] at hl

theorem bins_volume (n : ℕ) (ha : 0 ≤ a)
    (he : μ ≤ ENNReal.ofReal a • volume) (i : ℕ) : bins n μ i ≤ a / n := by
  have hl := real_domination ha he (cell n i) (by rw [volume_cell];finiteness)
  unfold Measure.real at hl
  rw [volume_cell,ENNReal.toReal_ofReal (by positivity),
    ← mul_div_assoc,mul_one] at hl
  exact hl

theorem window_const (ha : 0 ≤ a) (hu : ∀ i, w i ≤ a) (m s : ℕ) :
    window m w s ≤ m*a := by
  have he : ∀ t ∈ range m, translate t w s ≤ a := by
    intro t _
    rw [Rohrbach.translate]
    split
    · exact hu _
    exact ha
  simpa only [window,sum_const,card_range,nsmul_eq_mul] using sum_le_sum he

theorem window_comp (hu : ∀ i, w i ≤ f i) (m s : ℕ) :
    window m w s ≤ window m f s := by
  rw [window_clip,window_clip]
  exact sum_le_sum fun _ _ => hu _

theorem window_scale (a : ℝ) (w : ℕ → ℝ) (m s : ℕ) :
    window m (times a w) s = a * window m w s := by
  rw [window_clip,window_clip,mul_sum]
  rfl

theorem ContinuousLaw.bound (h : ContinuousLaw μ) (hn : 0 < n) (ha : 0 ≤ a)
    (he : μ ∗ μ ≤ ENNReal.ofReal a • volume) (m s : ℕ) :
    window m (Rohrbach.square (bins n μ)) s ≤ (m+1:ℝ)*(a/n) := by
  have := h.prob
  have hl := window_upper (μ:=μ) hn m s
  rw [← bin_window hn] at hl
  simpa only [Nat.cast_add,Nat.cast_one] using
    hl.trans (window_const (by positivity) (bins_volume n ha he) (m+1) (s+1))

end
end SumCurve
end

-- === Conjectures.SumCurveMarks ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

def flag (A : Finset ℤ) (a : ℤ) (i : ℕ) : ℝ :=
  if (i:ℤ) + a ∈ A then 1 else 0

def marks (A : Finset ℤ) := flag A 1

def double (A : Finset ℤ) := A.image (fun x => x+x)

theorem flag_nonneg (A : Finset ℤ) (a : ℤ) (i : ℕ) : 0 ≤ flag A a i := by
  unfold flag
  split <;> norm_num

theorem flag_total {a : ℤ} (ha : ∀ x ∈ A, a ≤ x ∧ x < n+a) :
    total n (flag A a) = A.card := by
  have hc : ((range n).filter (fun i : ℕ => (i:ℤ) + a ∈ A)).card = A.card := by
    apply card_bij (fun (i : ℕ) _ => (i:ℤ) + a)
    · exact fun _ hi => (mem_filter.mp hi).2
    · intro i _ j _ hij
      omega
    intro x hx
    have := ha x hx
    refine ⟨(x-a).toNat,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
    rwa [show (((x-a).toNat:ℕ):ℤ) + a = x by omega]
  simp only [total,flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one,hc]

theorem Inside.marks_profile (ha : Inside n A) : Profile n (marks A) := by
  refine ⟨flag_nonneg _ _,fun i hi => ?_⟩
  have h : (i:ℤ) + 1 ∉ A := fun hh => by
    have := mem_Icc.mp (ha hh)
    omega
  exact if_neg h

theorem Inside.total_marks (ha : Inside n A) : total n (marks A) = A.card := by
  apply flag_total
  intro x hx
  have := mem_Icc.mp (ha hx)
  omega

theorem Inside.total_sums (ha : Inside n A) : total (2*n) (flag (sums A) 2) = (sums A).card := by
  apply flag_total
  intro z hz
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hz
  have hx := mem_Icc.mp (ha (mem_product.mp hp).1)
  have hy := mem_Icc.mp (ha (mem_product.mp hp).2)
  omega

theorem Inside.total_double (ha : Inside n A) : total (2*n) (flag (double A) 2) ≤ A.card := by
  rw [flag_total]
  · exact_mod_cast (card_image_le (f:=fun x : ℤ => x+x) (s:=A))
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have := mem_Icc.mp (ha hx)
  omega

end
end SumCurve
end

-- === Conjectures.SumCurveCompare ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

theorem two_terms (hw : ∀ i, 0 ≤ w i) (hi : w i = 1) (hj : w j = 1) :
    (if i = j then 1 else 2 : ℝ) ≤ Rohrbach.square w (i+j) := by
  have hs : ({i,j} : Finset ℕ) ⊆ range (i+j+1) := by
    simp only [insert_subset_iff,mem_range,singleton_subset_iff]
    omega
  unfold Rohrbach.square
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun u _ _ =>
    mul_nonneg (hw u) (hw _))
  split
  · subst j
    simp [hi]
  rename_i h
  norm_num [sum_insert,h,hi,hj]

theorem Inside.gap (ha : Inside n A) (s : ℕ) :
    flag (sums A) 2 s ≤ capped (marks A) s + flag (double A) 2 s / 2 := by
  have h₀ := ha.marks_profile
  by_cases h : (s:ℤ)+2 ∈ sums A
  · rw [flag,if_pos h]
    obtain ⟨⟨x,y⟩,hp,hs⟩ := mem_image.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    change x+y=(s:ℤ)+2 at hs
    have hu := mem_Icc.mp (ha hx)
    have hv := mem_Icc.mp (ha hy)
    let i := (x-1).toNat
    let j := (y-1).toNat
    have hi : (i:ℤ)+1=x := by unfold i;omega
    have hj : (j:ℤ)+1=y := by unfold j;omega
    have hc : i+j=s := by omega
    have h₁ : marks A i = 1 := by simp [marks,flag,hi,hx]
    have h₂ : marks A j = 1 := by simp [marks,flag,hj,hy]
    have hh := two_terms h₀.pos h₁ h₂
    rw [hc] at hh
    rw [capped]
    split at hh
    · have hD : (s:ℤ)+2 ∈ double A :=
        mem_image.mpr ⟨x,hx,show x+x=(s:ℤ)+2 by omega⟩
      rw [flag,if_pos hD]
      linarith [show (1:ℝ)/2 ≤ min 1 (Rohrbach.square (marks A) s/2) by
        exact le_min (by norm_num) (by linarith)]
    rw [min_eq_left (show (1:ℝ) ≤ Rohrbach.square (marks A) s / 2 by linarith)]
    exact le_add_of_nonneg_right (div_nonneg (flag_nonneg _ _ _) (by norm_num))
  rw [flag,if_neg h]
  exact add_nonneg (le_min zero_le_one (div_nonneg (h₀.sq_pos _) (by norm_num)))
    (div_nonneg (flag_nonneg _ _ _) (by norm_num))

theorem Inside.score (ha : Inside n A) :
    ((sums A).card:ℝ) ≤ SumCurve.score n (marks A) + A.card / 2 := by
  have hh := sum_le_sum (s:=range (2*n)) fun i _ => ha.gap i
  rw [sum_add_distrib,← divide_sum,← total,ha.total_sums] at hh
  exact hh.trans (add_le_add le_rfl (div_le_div_of_nonneg_right ha.total_double (by norm_num)))

end
end SumCurve
end

-- === Conjectures.SumCurveBound ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

theorem Profile.upper (h : Profile n w) (hn : 0 < n)
    (ha : 1 ≤ a) (hw : total n w ≤ c * Real.sqrt n * a) :
    score n w ≤ curve c * n * a^2 := by
  have hp : 0 < a := by linarith
  refine (score_div w n ha).trans (mul_le_mul_of_nonneg_right
    ((h.shrink hp.le).le_curve hn ?_) (sq_nonneg a))
  rwa [total_div,div_le_iff₀ hp]

theorem cost_estimate (hn : 0 < n) (hk : k ≤ n) (ha : 1 ≤ a)
    (hf : (k:ℝ) / Real.sqrt n ≤ c*a) :
    ratio n k ≤ curve c * a^2 + (k:ℝ)/n/2 := by
  obtain ⟨A,h,hc,hu⟩ := optimum hk
  have h₁ := h.marks_profile.upper hn ha (c:=c) (by
    rw [h.total_marks,hc,mul_right_comm]
    exact (div_le_iff₀ (by positivity : 0 < Real.sqrt n)).mp hf)
  have h₂ := h.score
  rw [hu,hc] at h₂
  rw [ratio,div_le_iff₀ (by positivity : 0 < (n:ℝ)),add_mul,div_right_comm,
    div_mul_cancel₀ _ (by positivity)]
  linarith only [h₁,h₂]

variable {k : ℕ → ℕ}

theorem freq_over_root (k : ℕ → ℕ) (n : ℕ) :
    freq k n / Real.sqrt n = k n / (n:ℝ) := by
  rw [freq,div_div,← sq,Real.sq_sqrt (by positivity)]

theorem Density.cost (hk : Density k c) :
    ∀ᶠ n in atTop, ratio n (k n) ≤ curve c * (max 1 (freq k n / c))^2 +
      freq k n / Real.sqrt n / 2 := by
  filter_upwards [hk.fits,eventually_gt_atTop 0] with n hh hn
  rw [freq_over_root]
  apply cost_estimate hn hh (le_max_left _ _)
  rw [mul_comm,← div_le_iff₀ hk.pos]
  exact le_max_right _ _

end
end SumCurve
end

-- === Conjectures.SumCurveConvergence ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
variable {k : ℕ → ℕ}

theorem Density.sumset_limit (hk : Density k c) (hd : Dirichlet) :
    Tendsto (fun n => ratio n (k n)) atTop (𝓝 (curve c)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact eventually_lt_of_lt_liminf (hb.trans_le (hk.lower_curve hd))
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => ratio_nonneg n (k n)))
  intro b hb
  have hq := (tendsto_const_nhds (x:=(1:ℝ))).max (hk.tends.div_const c)
  rw [div_self hk.pos.ne',max_self] at hq
  have he := ((hq.pow 2).const_mul (curve c)).add ((hk.tends.div_atTop root_large).div_const 2)
  rw [one_pow,mul_one,zero_div,add_zero] at he
  filter_upwards [hk.cost,he.eventually (gt_mem_nhds hb)] with n ha hn
  exact ha.trans_lt hn

end
end SumCurve
end

-- === Conjectures.SumCurveAttain ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
theorem saturation : curve threshold = threshold^2 / 2 := by
  refine le_antisymm (curve_pairs threshold_pos.le) ?_
  rw [threshold_sq,show (2:ℝ) / height / 2 = 1/height by ring]
  have h : ∀ a ∈ bounds, 1/a ≤ curve threshold := by
    intro a ha
    have hp := height_pos.trans_le (height_le ha)
    obtain ⟨n,w,hw,hb⟩ := ha
    exact hw.no_loss hb hp
  have hp : 0 < curve threshold := lt_of_lt_of_le (by norm_num) (h 1 first_bound)
  rw [div_le_iff₀ height_pos,mul_comm,← div_le_iff₀ hp]
  apply le_csInf ⟨1,first_bound⟩
  intro a ha
  rw [div_le_iff₀ hp,mul_comm]
  exact (div_le_iff₀ (height_pos.trans_le (height_le ha))).mp (h a ha)

def countAt (c : ℝ) (n : ℕ) := ⌊c * Real.sqrt n⌋₊

theorem countAt_density (hc : 0 < c) : Density (countAt c) c := by
  refine ⟨hc,?_⟩
  have hl := (tendsto_const_nhds (x:=c) (f:=atTop (α:=ℕ))).sub
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop root_large)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < Real.sqrt n := by positivity
    change c - 1 / Real.sqrt n ≤ (⌊c*Real.sqrt n⌋₊:ℝ) / Real.sqrt n
    rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith [Nat.lt_floor_add_one (c*Real.sqrt n)]
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (div_le_iff₀ (by positivity : 0 < Real.sqrt n)).mpr
    (Nat.floor_le (by positivity : 0 ≤ c*Real.sqrt n))

variable {k : ℕ → ℕ}

theorem Density.grows (h : Density k c) : Tendsto (fun n => (k n:ℝ)) atTop atTop := by
  have ht := h.tends.pos_mul_atTop h.pos root_large
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_mul_cancel₀ _ (by positivity : Real.sqrt n ≠ 0)

end
end SumCurve
end

-- === Conjectures.SumCurveSequence ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
def distinctRatio (A : Finset ℤ) := ((sums A).card:ℝ) / (A.card:ℝ)^2

def sizes (U : ℕ → Finset ℤ) (n : ℕ) := (U n).card

structure QuasiSidon (U : ℕ → Finset ℤ) : Prop where
  contained : ∀ n, Inside n (U n)
  grows : Tendsto (fun n => ((U n).card:ℝ)) atTop atTop
  distinct : Tendsto (fun n => distinctRatio (U n)) atTop (𝓝 (1/2))

variable {k : ℕ → ℕ}

theorem freq_square (k : ℕ → ℕ) (n : ℕ) :
    (freq k n)^2 = (k n:ℝ)^2/n := by
  rw [freq,div_pow,Real.sq_sqrt (by positivity)]

theorem Density.normalized (hk : Density k threshold) (hd : Dirichlet) :
    Tendsto (fun n => (maximum n (k n):ℝ) / (k n:ℝ)^2) atTop (𝓝 (1/2)) := by
  have hh := (hk.sumset_limit hd).div (hk.tends.pow 2) (pow_ne_zero 2 threshold_pos.ne')
  rw [saturation,div_right_comm,div_self (pow_ne_zero 2 threshold_pos.ne')] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change ratio n (k n) / (freq k n)^2 = _
  rw [freq_square,ratio,div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0)]

theorem construct (hd : Dirichlet) :
    ∃ U, QuasiSidon U ∧ Density (sizes U) threshold := by
  let k := countAt threshold
  have hk : Density k threshold := countAt_density threshold_pos
  have hh : ∀ n, ∃ A, Inside n A ∧
      (k n ≤ n → A.card = k n ∧ (sums A).card = maximum n (k n)) := by
    intro n
    by_cases hn : k n ≤ n
    · obtain ⟨A,h,hc,hu⟩ := optimum hn
      exact ⟨_,h,fun _ => ⟨hc,hu⟩⟩
    exact ⟨∅,empty_subset _,fun h => (hn h).elim⟩
  choose U hu h using hh
  refine ⟨U,⟨hu,hk.grows.congr' ?_,(hk.normalized hd).congr' ?_⟩,
    threshold_pos,hk.tends.congr' ?_⟩
  · filter_upwards [hk.fits] with n hn using by rw [(h n hn).1]
  · filter_upwards [hk.fits] with n hn using by rw [distinctRatio,(h n hn).1,(h n hn).2]
  filter_upwards [hk.fits] with n hn using by rw [freq,freq,sizes,(h n hn).1]

end
end SumCurve
end

-- === Conjectures.SumCurveExcess ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

def spill (w : ℕ → ℝ) (s : ℕ) := Rohrbach.square w s - 2 * capped w s

def collisions (A : Finset ℤ) :=
  (A.card:ℝ)^2 + A.card - 2*(sums A).card

theorem Profile.spill (h : Profile n w) : Profile (2*n) (SumCurve.spill w) := by
  constructor
  · intro i
    rw [SumCurve.spill,capped]
    linarith [min_le_right (1:ℝ) (Rohrbach.square w i / 2)]
  intro i hi
  rw [SumCurve.spill,capped,h.last (by omega)]
  norm_num

theorem Inside.leftover (ha : Inside n A) :
    total (2*n) (spill (marks A)) ≤ collisions A := by
  rw [total]
  simp only [spill,sum_sub_distrib,← mul_sum]
  rw [← total,ha.marks_profile.total_square,ha.total_marks,← SumCurve.score,collisions]
  linarith only [ha.score]

theorem Inside.collision_pos (ha : Inside n A) : 0 ≤ collisions A :=
  le_trans (sum_nonneg fun _ _ => ha.marks_profile.spill.pos _) ha.leftover

theorem Profile.window_le (h : Profile n w) (m s : ℕ) :
    Rohrbach.window m w s ≤ total n w := by
  have hl : Rohrbach.window m w s ≤ Rohrbach.window (s+1) w s := by
    unfold Rohrbach.window
    rcases le_total m (s+1) with hm | hm
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hm)
        (fun i _ _ => translate_pos h.pos i s)
    exact (sum_subset (range_mono hm) (by
      intro i _ hi
      rw [mem_range] at hi
      exact translate_zero w (by omega))).ge
  rw [window_formula w le_rfl] at hl
  have hh : (∑ t ∈ range (s+1), w (s-t)) = total (s+1) w := by
    simpa [total] using sum_range_reflect w (s+1)
  rw [hh] at hl
  rcases le_total (s+1) n with h₁ | h₁
  · exact hl.trans (total_mono h.pos h₁)
  exact hl.trans_eq (h.total_eq h₁)

end
end SumCurve
end

-- === Conjectures.SumCurveSmooth ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

theorem Profile.normalized (h : Profile n w) (hn : 0 < n) (hp : 0 < total n w) :
    Law n (fun i => w i / total n w) :=
  ⟨h.shrink hp.le,hn,by rw [total_div,div_self hp.ne']⟩

theorem Profile.test (h : Profile n w) (hn : 0 < n) (hp : 0 < total n w)
    (hb : ∀ i, Rohrbach.square w i ≤ a) :
    height * (total n w)^2 ≤ n * a := by
  rw [← le_div_iff₀ (by positivity : 0 < (total n w)^2)]
  refine height_le ⟨n,_,h.normalized hn hp,fun i => ?_⟩
  rw [square_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb i) (by positivity))
    (sq_nonneg _)

theorem Inside.local_count (ha : Inside n A) (m s : ℕ) :
    window m (Rohrbach.square (marks A)) s ≤ 2*(m:ℝ)+collisions A := by
  have he := (ha.marks_profile.spill.window_le m s).trans ha.leftover
  have hh : window m (Rohrbach.square (marks A)) s ≤
      ∑ t ∈ range m, (2+translate t (spill (marks A)) s) := by
    apply sum_le_sum
    intro t _
    by_cases ht : t ≤ s
    · rw [Rohrbach.translate,Rohrbach.translate,if_pos ht,if_pos ht,spill,capped]
      linarith [min_le_left (1:ℝ) (Rohrbach.square (marks A) (s-t) / 2)]
    simp [Rohrbach.translate,ht]
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← window] at hh
  linarith only [he,hh]

theorem Inside.smooth (ha : Inside n A) (hm : 0 < m) (hp : 0 < A.card) :
    height * A.card^2 * m ≤ (n+m:ℝ) * (2*m+collisions A) := by
  have hv : 0 < total (n+m) (window m (marks A)) := by
    rw [ha.marks_profile.window_mass,ha.total_marks]
    positivity
  have hh (i) : Rohrbach.square (window m (marks A)) i ≤ m * (2*(m:ℝ)+collisions A) := by
    rw [square_window,window]
    have he : ∀ t ∈ range m, translate t (window m (Rohrbach.square (marks A))) i ≤
        2*(m:ℝ)+collisions A := by
      intro t _
      rw [Rohrbach.translate]
      split
      · exact ha.local_count _ _
      exact add_nonneg (by positivity) ha.collision_pos
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum he
  have hl := (ha.marks_profile.window m).test (by omega) hv hh
  rw [ha.marks_profile.window_mass,ha.total_marks,Nat.cast_add] at hl
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m:ℝ))).mp
  linarith only [hl]

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureHeight ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
theorem ContinuousLaw.approx_height (h : ContinuousLaw μ) (hn : 0 < n) (hm : 0 < m)
    (ha : 0 ≤ a) (he : μ ∗ μ ≤ ENNReal.ofReal a • volume) :
    height * (m:ℝ)^2 ≤ (n+m:ℝ)*(m*((m+1:ℝ)*(a/n))) := by
  have h₁ := h.discrete hn
  have hh := h₁.toProfile.window m
  have hmass : total (n+m) (window m (bins n μ)) = m := by
    rw [h₁.toProfile.window_mass,h₁.mass,mul_one]
  have hl := hh.test (by omega) (by rw [hmass];positivity)
    (fun s => by
      rw [square_window]
      exact window_const (by positivity) (h.bound hn ha he m) m s)
  rwa [hmass,Nat.cast_add] at hl

theorem ContinuousLaw.height_le (h : ContinuousLaw μ) (ha : 0 ≤ a)
    (he : μ ∗ μ ≤ ENNReal.ofReal a • volume) : height ≤ a := by
  have ht := ((small 1).pow 2).mul_const a
  rw [one_pow,one_mul] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hh := h.approx_height (by positivity : 0 < m*m) hm ha he
  rw [Nat.cast_mul] at hh
  change height ≤ (1+1/(m:ℝ))^2 * a
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)^2)
  refine hh.trans_eq ?_
  have hm0 : (m:ℝ) ≠ 0 := by positivity
  field_simp

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureSlice ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
/-- A measure below both Lebesgue measure and the scaled convolution. -/
structure Portion (μ ν : Measure ℝ) (c : ℝ) : Prop where
  finite : IsFiniteMeasure ν
  bounded : ν ≤ MeasureTheory.volume
  scale : ν ≤ ENNReal.ofReal (c^2/2) • (μ ∗ μ)

def slice (m : ℕ) (v : ℕ → ℝ) := window (m+1) (window m v)

theorem Portion.volume_le (h : Portion μ ν c) (n m s : ℕ) :
    slice m (bins n ν) s ≤ (m+1:ℝ) * (m*(1/n)) := by
  have h₀ : ν ≤ ENNReal.ofReal 1 • (volume : Measure ℝ) := by simpa using h.bounded
  have hu := window_const (by positivity) (bins_volume n zero_le_one h₀) m
  rw [slice]
  simpa only [Nat.cast_add,Nat.cast_one] using window_const (by positivity) hu (m+1) s

theorem Portion.sum_le (h : Portion μ ν c) (hu : ContinuousLaw μ) (hn : 0 < n)
    (m s : ℕ) : slice m (bins n ν) s ≤
      c^2/2 * Rohrbach.square (window (m+1) (bins n μ)) s := by
  have := h.finite
  have := hu.prob
  have hp : 0 ≤ c^2/2 := by positivity
  have hh : ∀ i, window m (bins n ν) i ≤
      times (c^2/2) (window (m+1) (Rohrbach.square (bins n μ))) i := by
    intro i
    rw [bin_window hn,times]
    exact (real_domination hp h.scale _ (measure_ne_top _ _)).trans
      (mul_le_mul_of_nonneg_left (hu.window_lower hn m i) hp)
  have hv := window_comp hh (m+1) s
  rwa [window_scale,← square_window] at hv

theorem Portion.total (h : Portion μ ν c) (hu : ContinuousLaw μ) (hn : 0 < n)
    (m : ℕ) : Rohrbach.total (2*(n+(m+1))) (slice m (bins n ν)) =
      (m+1:ℝ)*(m*ν.real Set.univ) := by
  have := h.finite
  have hb : Based ν (2:ℕ) := by simpa using hu.support.sum.of_le h.scale
  have hv := hb.profile hn
  rw [slice,((hv.window m).window (m+1)).total_eq (by omega), (hv.window m).window_mass,
    hv.window_mass,hb.total hn,Nat.cast_add,Nat.cast_one]

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureStep ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
def step (n k : ℕ) (w : ℕ → ℝ) := spikes n k w ∗ uniform n

theorem step_apply (hn : 0 < n) (k : ℕ) (w : ℕ → ℝ) (S : Set ℝ) :
    step n k w S =
      ∑ i ∈ range k, ENNReal.ofReal (w i) * n * (volume.restrict (cell n i)) S := by
  have := uniform_prob hn
  rw [step,spikes_conv,Measure.finsetSum_apply]
  exact sum_congr rfl fun i _ => by
    rw [uniform_shift hn,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem step_bound (hn : 0 < n) (k : ℕ)
    (hw : ∀ i, n * w i ≤ a) : step n k w ≤ ENNReal.ofReal a • volume := by
  apply Measure.le_iff.mpr
  intro S hs
  rw [step_apply hn,Measure.smul_apply,smul_eq_mul]
  have hd : Set.PairwiseDisjoint (↑(range k)) (fun i => S ∩ cell n i) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun x hi hj => hij (cell_unique hn hi.2 hj.2)
  have hl : ∑ i ∈ range k, volume (S ∩ cell n i) ≤ volume S := by
    rw [← measure_biUnion_finset hd (fun i _ => hs.inter (cell_measurable _ _))]
    exact measure_mono (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left)
  apply le_trans _ (mul_le_mul_right hl (ENNReal.ofReal a))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Measure.restrict_apply hs]
  refine mul_le_mul_left ?_ _
  rw [mul_comm,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hw i)

theorem Law.as_measure (h : Law n w) : ContinuousLaw (step n n w) := by
  have := uniform_prob h.length
  have := h.prob
  refine ⟨by unfold step;infer_instance,Measure.conv_absolutelyContinuous (uniform_ac _),?_⟩
  rw [Based,ae_iff,step_apply h.length]
  refine sum_eq_zero fun i hi => ?_
  have ht : {x : ℝ | x ∉ Set.Ico (0:ℝ) 1} ∩ cell n i = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hp := h.length
    have he := mem_range.mp hi
    apply hx.1
    refine ⟨le_trans (by positivity) hx.2.1,?_⟩
    have hl := ((cell_spec hp).mp hx.2).2
    have hh : (i:ℝ)+1 ≤ n := by exact_mod_cast he
    exact (mul_lt_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp
      (by rw [mul_one];exact hl.trans_le hh)
  rw [Measure.restrict_apply' (cell_measurable _ _),ht,measure_empty,mul_zero]

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureRepeat ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
def twice (n k : ℕ) (w : ℕ → ℝ) : Measure ℝ := step n k w ∗ uniform n

theorem twice_bound (hn : 0 < n) (k : ℕ) (hw : ∀ i, n * w i ≤ a) :
    twice n k w ≤ ENNReal.ofReal a • volume := by
  have := uniform_prob hn
  apply (conv_mono (step_bound hn k hw) (ξ:=uniform n)).trans
  rw [Measure.conv_smul_left,conv_volume]

theorem Law.bound (h : Law n w) (ha : Caps n w a) :
    ∃ μ : Measure ℝ, ContinuousLaw μ ∧ μ ∗ μ ≤ ENNReal.ofReal a • volume := by
  have := uniform_prob h.length
  refine ⟨step n n w,h.as_measure,?_⟩
  rw [step,h.toProfile.expand]
  exact twice_bound h.length (2*n) ha

theorem mass_conv (μ ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (μ ∗ ν) Set.univ = μ Set.univ := by
  rw [Measure.conv,Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,
    ← Set.univ_prod_univ,Measure.prod_prod]
  simp

theorem twice_mass (hn : 0 < n) (k : ℕ) (hw : ∀ i, 0 ≤ w i) :
    (twice n k w).real Set.univ = total k w := by
  have := uniform_prob hn
  rw [Measure.real,twice,step,mass_conv,mass_conv,spikes_mass hw,
    ENNReal.toReal_ofReal (show 0 ≤ total k w from sum_nonneg fun _ _ => hw _)]

theorem twice_le (hn : 0 < n) (k : ℕ) (ha : 0 ≤ a) (he : ∀ i, w i ≤ a * f i) :
    twice n k w ≤ ENNReal.ofReal a • twice n k f := by
  have := uniform_prob hn
  have hh := spikes_mono n k (f:=times a f) (w:=w) he
  rw [spikes_scale n k f ha] at hh
  unfold twice step
  rw [← Measure.conv_smul_left,← Measure.conv_smul_left]
  exact conv_mono (conv_mono hh)

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureSample ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
def sample (μ : Measure ℝ) (c : ℝ) (n m : ℕ) :=
  times (c * Real.sqrt (n+m:ℝ) / m) (window m (bins n μ))

theorem ContinuousLaw.sample_bound (h : ContinuousLaw μ) (hn : 0 < n)
    (hm : 0 < m) (hc : 0 ≤ c) :
    score (n+m) (sample μ c n m) ≤ curve c * (n+m:ℝ) := by
  have hu := h.discrete hn
  have ha := (hu.toProfile.window m).times
    (by positivity : 0 ≤ c * Real.sqrt (n+m:ℝ) / m)
  have hl := ha.le_curve (by omega) (c:=c) (by
    rw [times_total,hu.toProfile.window_mass,hu.mass,mul_one,Nat.cast_add,
      div_mul_cancel₀ _ (by positivity)])
  rwa [Nat.cast_add] at hl

theorem Portion.cap (h : Portion μ ν c) (hu : ContinuousLaw μ) (hn : 0 < n)
    (m s : ℕ) :
    n * slice m (bins n ν) s ≤ (m+1:ℝ)^2 * capped (sample μ c n (m+1)) s := by
  rw [capped,mul_min_of_nonneg _ _ (sq_nonneg _),mul_one]
  apply le_min
  · have he := mul_le_mul_of_nonneg_left (h.volume_le n m s) (Nat.cast_nonneg (α:=ℝ) n)
    apply he.trans
    have hh : (n:ℝ) * (1/(n:ℝ)) = 1 := mul_one_div_cancel (by positivity)
    linarith only [congrArg (fun z : ℝ => z * (m+1:ℝ) * m) hh,Nat.cast_nonneg (α:=ℝ) m]
  have he : 0 ≤ slice m (bins n ν) s :=
    window_pos (window_pos (fun _ => measureReal_nonneg) _) _ _
  apply (mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ n+(m+1:ℝ) by linarith) he).trans
  apply (mul_le_mul_of_nonneg_left (h.sum_le hu hn m s) (by positivity :
    0 ≤ (n:ℝ)+(m+1:ℝ))).trans
  rw [sample,times_square,div_pow,mul_pow,Real.sq_sqrt (by positivity),
    Nat.cast_add,Nat.cast_one]
  exact le_of_eq (by field_simp)

theorem Portion.value (h : Portion μ ν c) (hu : ContinuousLaw μ) (hn : 0 < n)
    (hc : 0 ≤ c) (m : ℕ) :
    n*((m+1:ℝ)*(m*ν.real Set.univ)) ≤ (m+1:ℝ)^2 * (curve c * (n+(m+1:ℝ))) := by
  have hl := sum_le_sum (s:=range (2*(n+(m+1)))) (fun i _ => h.cap hu hn m i)
  rw [← mul_sum,← mul_sum,← Rohrbach.total,h.total hu hn,← score] at hl
  have he := hu.sample_bound hn (Nat.succ_pos m) hc
  rw [Nat.cast_succ] at he
  exact hl.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))

theorem Portion.le_curve (h : Portion μ ν c) (hu : ContinuousLaw μ) (hc : 0 ≤ c) :
    ν.real Set.univ ≤ curve c := by
  have hl := overhead_limit.mul_const (curve c)
  rw [one_mul] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hh := h.value hu (by positivity : 0 < (m+1)^2) hc m
  push_cast at hh
  change ν.real Set.univ ≤ (1+2/(m:ℝ))*curve c
  rw [show (1:ℝ)+2/(m:ℝ) = ((m:ℝ)+2)/m by field_simp,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m+1:ℝ)^3)).mp
  linarith only [hh]

end
end SumCurve
end

-- === Conjectures.SumCurveMeasurePortion ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
def paid (n : ℕ) (w : ℕ → ℝ) (s : ℕ) := capped w s / n

theorem Profile.paid_pos (h : Profile n w) (s : ℕ) : 0 ≤ paid n w s :=
  div_nonneg (le_min zero_le_one (div_nonneg (h.sq_pos s) (by norm_num))) (by positivity)

theorem Law.portion (h : Law n w) (c : ℝ) :
    let v := times (c*Real.sqrt n) w
    ∃ ν, Portion (step n n w) ν c ∧ ν.real Set.univ = SumCurve.score n v / n := by
  intro v
  have := uniform_prob h.length
  have hp : 0 < (n:ℝ) := by exact_mod_cast h.length
  have hs (i) : Rohrbach.square v i = c^2*n*Rohrbach.square w i := by
    rw [show v = times (c*Real.sqrt n) w from rfl,times_square,mul_pow,
      Real.sq_sqrt (by positivity)]
  have hpos (i) : 0 ≤ paid n v i := by
    rw [paid,capped,hs]
    have := h.toProfile.sq_pos i
    positivity
  refine ⟨twice n (2*n) (paid n v),⟨by unfold twice step;infer_instance,?_,?_⟩,?_⟩
  · have hh : ∀ i, n * paid n v i ≤ 1 := fun i => by
      rw [paid,mul_div_cancel₀ _ hp.ne']
      exact min_le_left _ _
    simpa using twice_bound h.length (2*n) hh
  · rw [step,h.toProfile.expand]
    apply twice_le h.length (2*n) (by positivity)
    intro i
    rw [paid,capped,hs,div_le_iff₀ hp]
    exact (min_le_right _ _).trans_eq (by ring)
  rw [twice_mass h.length _ hpos,SumCurve.score,divide_sum]
  rfl

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureComplete ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}
theorem Profile.fill (h : Profile n w) (hn : 0 < n) (hc : 0 < c)
    (hw : total n w ≤ c * Real.sqrt n) :
    ∃ u, Law n u ∧ score n w ≤ score n (SumCurve.times (c * Real.sqrt n) u) := by
  let a := c * Real.sqrt n
  have hp : 0 < a := by unfold a;positivity
  let z := a - total n w
  have hz : 0 ≤ z := sub_nonneg.mpr hw
  have ha : Profile n (atom z w) := by
    constructor
    · intro i
      unfold atom
      exact add_nonneg (h.pos i) (by split <;> positivity)
    intro i hi
    simp [atom,h.stop i hi,show i ≠ 0 by omega]
  have he : total n (atom z w) = a := by
    rw [total_atom z w hn]
    unfold z
    ring
  refine ⟨_,⟨ha.shrink hp.le,hn,by rw [total_div,he,div_self hp.ne']⟩,?_⟩
  have hid : SumCurve.times a (fun i => atom z w i / a) = atom z w := by
    funext i
    rw [SumCurve.times,mul_div_cancel₀ _ hp.ne']
  change score n w ≤ score n (SumCurve.times a (fun i => atom z w i / a))
  rw [hid]
  apply sum_le_sum
  intro i _
  rw [capped,capped]
  have hh : Rohrbach.square w i ≤ Rohrbach.square (atom z w) i :=
    (le_add_of_nonneg_left
      (mul_nonneg (by positivity : 0 ≤ 2*z) (h.pos i))).trans (square_atom z w i)
  exact min_le_min le_rfl (div_le_div_of_nonneg_right hh (by norm_num))

def masses (c : ℝ) : Set ℝ :=
  {r | ∃ μ ν, ContinuousLaw μ ∧ Portion μ ν c ∧ r = ν.real Set.univ}

theorem Profile.realizes (h : Profile n w) (hn : 0 < n) (hc : 0 < c)
    (hw : total n w ≤ c * Real.sqrt n) :
    ∃ r ∈ masses c, score n w / n ≤ r := by
  obtain ⟨u,hu,hs⟩ := h.fill hn hc hw
  obtain ⟨ν,hν,he⟩ := hu.portion c
  exact ⟨_,⟨_,ν,hu.as_measure,hν,he.symm⟩,
    div_le_div_of_nonneg_right hs (by positivity)⟩

theorem curve_measures (hc : 0 < c) : IsLUB (masses c) (curve c) := by
  constructor
  · rintro _ ⟨μ,ν,hu,hν,rfl⟩
    exact hν.le_curve hu hc.le
  intro b hb
  refine csSup_le ⟨0,zero_mem hc.le⟩ ?_
  rintro _ ⟨n,w,hn,h,hw,rfl⟩
  obtain ⟨_,hr,he⟩ := h.realizes hn hc hw
  exact he.trans (hb hr)

end
end SumCurve
end

-- === Conjectures.SumCurveMeasurePDF ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}

variable {ρ σ ψ : ℝ → ℝ≥0∞}
/-- A probability density, zero almost everywhere outside the unit interval.
Changing the values at the endpoints is immaterial. -/
structure PDF (ρ : ℝ → ℝ≥0∞) : Prop where
  measurable : Measurable ρ
  mass : (∫⁻ x, ρ x) = 1
  support : ∀ᵐ x, ρ x ≠ 0 → x ∈ Set.Ico (0:ℝ) 1

def lawOf (ρ : ℝ → ℝ≥0∞) : Measure ℝ := volume.withDensity ρ

theorem law_mass (ρ : ℝ → ℝ≥0∞) : lawOf ρ Set.univ = ∫⁻ x, ρ x := by
  rw [lawOf,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

theorem PDF.law (h : PDF ρ) : ContinuousLaw (lawOf ρ) := by
  refine ⟨⟨(law_mass _).trans h.mass⟩,withDensity_absolutelyContinuous _ _,?_⟩
  exact (ae_withDensity_iff h.measurable).mpr h.support

theorem ContinuousLaw.pdf (h : ContinuousLaw μ) :
    ∃ ρ, PDF ρ ∧ lawOf ρ = μ := by
  have := h.prob
  have hh := μ.measurable_rnDeriv volume
  have he : lawOf (μ.rnDeriv volume) = μ := Measure.withDensity_rnDeriv_eq _ _ h.ac
  refine ⟨_,⟨hh,?_,?_⟩,he⟩
  · rw [← law_mass,he,measure_univ]
  apply (ae_withDensity_iff hh).mp
  exact show Based (lawOf (μ.rnDeriv volume)) 1 by rw [he];exact h.support

theorem law_order (hm : Measurable ρ) : lawOf ρ ≤ lawOf σ ↔ ρ ≤ᵐ[volume] σ := by
  refine ⟨fun h => ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm ?_,withDensity_mono⟩
  intro S hs _
  rw [← withDensity_apply _ hs,← withDensity_apply _ hs]
  exact h S

def autoConv (ρ : ℝ → ℝ≥0∞) (x : ℝ) := ∫⁻ y, ρ y * ρ (x-y)

theorem autoConv_measurable (h : Measurable ρ) : Measurable (autoConv ρ) := by
  unfold autoConv
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  fun_prop

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureConvolution ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}

variable {ρ σ ψ : ℝ → ℝ≥0∞}
theorem integrate_autoConv (hr : Measurable ρ) (hp : Measurable ψ) :
    (∫⁻ z, autoConv ρ z * ψ z) =
      ∫⁻ x, ρ x * ∫⁻ y, ρ y * ψ (x+y) := by
  have he (z) : autoConv ρ z * ψ z = ∫⁻ x, ρ x * ρ (z-x) * ψ z :=
    (lintegral_mul_const _ (by fun_prop)).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry;fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [← lintegral_add_left_eq_self (fun z => ρ x * ρ (z-x) * ψ z) x]
  simp only [add_sub_cancel_left,mul_assoc]
  exact lintegral_const_mul _ (by fun_prop)

theorem PDF.integral (h : PDF ρ) (hp : Measurable ψ) :
    (∫⁻ z, ψ z ∂lawOf (autoConv ρ)) = ∫⁻ z, ψ z ∂(lawOf ρ ∗ lawOf ρ) := by
  have hr := h.measurable
  have := h.law.prob
  have hm : Measurable (fun x => ∫⁻ y, ψ (x+y) ∂lawOf ρ) := by
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    fun_prop
  rw [Measure.lintegral_conv hp]
  unfold lawOf at *
  rw [lintegral_withDensity_eq_lintegral_mul _ (autoConv_measurable hr) hp,
    lintegral_withDensity_eq_lintegral_mul _ hr hm]
  simp only [Pi.mul_apply]
  rw [integrate_autoConv hr hp]
  refine lintegral_congr fun x => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hr (by fun_prop)]
  rfl

theorem PDF.convolution (h : PDF ρ) : lawOf (autoConv ρ) = lawOf ρ ∗ lawOf ρ := by
  ext S hs
  rw [← lintegral_indicator_one hs,← lintegral_indicator_one hs]
  exact h.integral (by measurability)

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureConstant ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}

variable {ρ σ ψ : ℝ → ℝ≥0∞}
/-- The essential supremum can be infinite for an individual density. -/
def bestHeight : ℝ≥0∞ :=
  ⨅ ρ : {ρ // PDF ρ}, essSup (autoConv ρ.val) volume

theorem PDF.limit_iff (h : PDF ρ) (b : ℝ≥0∞) :
    lawOf ρ ∗ lawOf ρ ≤ b • volume ↔ essSup (autoConv ρ) volume ≤ b := by
  rw [← h.convolution,← withDensity_const]
  change lawOf (autoConv ρ) ≤ lawOf (fun _ => b) ↔ _
  rw [law_order (autoConv_measurable h.measurable)]
  constructor
  · exact fun he => essSup_le_of_ae_le b he
  intro he
  filter_upwards [ENNReal.ae_le_essSup (μ:=volume) (autoConv ρ)] with x hx
  exact hx.trans he

theorem best_le (ha : a ∈ bounds) : bestHeight ≤ ENNReal.ofReal a := by
  obtain ⟨_,_,h,hb⟩ := ha
  obtain ⟨μ,hm,he⟩ := h.bound hb
  obtain ⟨ρ,hr,rfl⟩ := hm.pdf
  exact (iInf_le _ (⟨ρ,hr⟩ : {ρ // PDF ρ})).trans ((hr.limit_iff _).mp he)

theorem best_finite : bestHeight ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (best_le first_bound)

theorem best_eq : bestHeight = ENNReal.ofReal height := by
  refine le_antisymm ?_ (le_iInf fun ρ => ?_)
  · rw [← ENNReal.toReal_le_toReal best_finite ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal height_pos.le]
    refine le_csInf ⟨1,first_bound⟩ fun a ha => ?_
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top (best_le ha)
    rwa [ENNReal.toReal_ofReal (height_pos.trans_le (height_le ha)).le] at hl
  by_cases he : essSup (autoConv ρ.val) volume = ⊤
  · rw [he]
    exact le_top
  have hu := ρ.property.law.height_le
    (ENNReal.toReal_nonneg (a:=essSup (autoConv ρ.val) volume))
    ((ρ.property.limit_iff _).mpr (by rw [ENNReal.ofReal_toReal he]))
  exact (ENNReal.ofReal_le_ofReal hu).trans_eq (ENNReal.ofReal_toReal he)

theorem best_real : bestHeight.toReal = height := by
  rw [best_eq,ENNReal.toReal_ofReal height_pos.le]

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureIntegral ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}

variable {ρ σ ψ : ℝ → ℝ≥0∞}
def clipped (c : ℝ) (ρ : ℝ → ℝ≥0∞) (x : ℝ) :=
  min 1 (ENNReal.ofReal (c^2/2) * autoConv ρ x)

def value (c : ℝ) (ρ : ℝ → ℝ≥0∞) :=
  (∫⁻ x in Set.Ico (0:ℝ) 2, clipped c ρ x).toReal

def integralValues (c : ℝ) : Set ℝ := {r | ∃ ρ, PDF ρ ∧ r = value c ρ}

theorem PDF.scaled (h : PDF ρ) (c : ℝ) :
    ENNReal.ofReal (c^2/2) • (lawOf ρ ∗ lawOf ρ) =
      lawOf (ENNReal.ofReal (c^2/2) • autoConv ρ) := by
  rw [← h.convolution,lawOf,lawOf,withDensity_smul _ (autoConv_measurable h.measurable)]

theorem one_density : lawOf (fun _ => 1) = volume := by
  simp [lawOf,withDensity_const]

theorem PDF.portion (h : PDF ρ) (c : ℝ) :
    Portion (lawOf ρ) (lawOf (clipped c ρ)) c := by
  have hb : lawOf (clipped c ρ) ≤ volume := by
    apply le_trans _ one_density.le
    exact withDensity_mono (Eventually.of_forall fun _ => min_le_left _ _)
  have he : lawOf (clipped c ρ) ≤ ENNReal.ofReal (c^2/2) • (lawOf ρ ∗ lawOf ρ) := by
    rw [h.scaled]
    exact withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)
  have := h.law.prob
  have := finite_scaled (lawOf ρ ∗ lawOf ρ) (c^2/2)
  exact ⟨isFiniteMeasure_of_le _ he,hb,he⟩

theorem PDF.area (h : PDF ρ) (c : ℝ) :
    (lawOf (clipped c ρ)).real Set.univ = value c ρ := by
  have he := h.law.support.sum.of_le (h.portion c).scale
  have hh := congrArg (fun μ : Measure ℝ => μ Set.univ)
    (Measure.restrict_eq_self_of_ae_mem he)
  simp only [Measure.restrict_apply_univ] at hh
  rw [Measure.real,← hh,lawOf,withDensity_apply _ measurableSet_Ico,value]

theorem PDF.largest (h : PDF ρ) (hp : Portion (lawOf ρ) ν c) :
    ν ≤ lawOf (clipped c ρ) := by
  have := hp.finite
  have he : lawOf (ν.rnDeriv volume) = ν := Measure.withDensity_rnDeriv_eq _ _
    (Measure.absolutelyContinuous_of_le hp.bounded)
  have hm := ν.measurable_rnDeriv volume
  rw [← he,law_order hm]
  have hv := (law_order hm).mp (he.le.trans (hp.bounded.trans one_density.ge))
  have hs := (law_order hm).mp (he.le.trans (hp.scale.trans (h.scaled c).le))
  filter_upwards [hv,hs] with x hx hy
  exact le_min hx hy

end
end SumCurve
end

-- === Conjectures.SumCurveMeasureCurve ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}

variable {ρ σ ψ : ℝ → ℝ≥0∞}
theorem PDF.value_finite (h : PDF ρ) (c : ℝ) :
    (∫⁻ x in Set.Ico (0:ℝ) 2, clipped c ρ x) ≠ ⊤ := by
  have := (h.portion c).finite
  rw [← withDensity_apply _ measurableSet_Ico]
  exact measure_ne_top (lawOf (clipped c ρ)) _

theorem PDF.maximum (h : PDF ρ) (hp : Portion (lawOf ρ) ν c) :
    ν.real Set.univ ≤ value c ρ := by
  have := (h.portion c).finite
  rw [← h.area]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (h.largest hp _)

theorem integral_formula (hc : 0 < c) : IsLUB (integralValues c) (curve c) := by
  constructor
  · rintro _ ⟨ρ,hr,rfl⟩
    rw [← hr.area]
    exact (hr.portion c).le_curve hr.law hc.le
  intro b hb
  apply (curve_measures hc).2
  rintro _ ⟨μ,ν,h,hp,rfl⟩
  obtain ⟨ρ,hr,rfl⟩ := h.pdf
  exact (hr.maximum hp).trans (hb ⟨ρ,hr,rfl⟩)

theorem curve_eq (hc : 0 < c) : curve c = sSup (integralValues c) := by
  have h := integral_formula hc
  have hn : (integralValues c).Nonempty := by
    obtain ⟨ρ,hr,_⟩ := unit_law.as_measure.pdf
    exact ⟨_,ρ,hr,rfl⟩
  exact h.csSup_eq hn |>.symm

end
end SumCurve
end

-- === Conjectures.SumCurveFrequency ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
theorem width (hn : Q ≤ n) (hq : 0 < Q) :
    ∃ m : ℕ, 0 < m ∧ (n+m:ℝ) ≤ overhead Q*n ∧ (n:ℝ) ≤ Q*m := by
  let m := n/Q+1
  have hm : m*Q ≤ 2*n := by
    unfold m
    rw [add_mul,one_mul]
    exact (Nat.add_le_add (Nat.div_mul_le_self n Q) hn).trans (by omega)
  have ht : n < Q*m := by
    have := Nat.mod_lt n hq
    have := Nat.mod_add_div n Q
    unfold m
    rw [mul_add,mul_one]
    omega
  refine ⟨m,Nat.succ_pos _,?_,by exact_mod_cast ht.le⟩
  have hh : (m:ℝ)*Q ≤ 2*n := by exact_mod_cast hm
  rw [overhead,add_mul,one_mul,div_mul_eq_mul_div]
  exact add_le_add le_rfl ((le_div_iff₀ (by positivity : 0 < (Q:ℝ))).mpr hh)

theorem Inside.envelope (ha : Inside n A) (hp : 0 < A.card)
    (hn : Q ≤ n) (hq : 0 < Q) :
    height * A.card^2 ≤ overhead Q * (2*n+Q*collisions A) := by
  obtain ⟨m,hm,hh,he⟩ := width hn hq
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (m:ℝ))).mp
  refine (ha.smooth hm hp).trans ((mul_le_mul_of_nonneg_right hh
    (add_nonneg (by positivity) ha.collision_pos)).trans ?_)
  have hq₀ := zero_le_one.trans (one_overhead Q)
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he ha.collision_pos) hq₀]

def defect (A : Finset ℤ) := collisions A / (A.card:ℝ)^2

theorem Inside.upper (h : Inside n A) (hp : 0 < A.card)
    (hn : Q ≤ n) (hq : 0 < Q) (ha : 0 < a) (hf : a ≤ A.card / Real.sqrt n) :
    height ≤ overhead Q * (2/a^2 + Q*defect A) := by
  have hx : 0 < n := hq.trans_le hn
  have hl := pow_le_pow_left₀ (mul_nonneg ha.le (Real.sqrt_nonneg _)) ((le_div_iff₀ (by positivity : 0 < Real.sqrt n)).mp hf) 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hl
  have hu : (2*(n:ℝ)) ≤ 2/a^2*(A.card:ℝ)^2 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [hl]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (A.card:ℝ)^2)).mp
  refine (h.envelope hp hn hq).trans ?_
  rw [mul_assoc,add_mul,mul_assoc (Q:ℝ),defect,div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (add_le_add hu le_rfl) (zero_le_one.trans (one_overhead Q))

end
end SumCurve
end

-- === Conjectures.SumCurveSharp ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
variable {U : ℕ → Finset ℤ}

theorem QuasiSidon.defect_limit (h : QuasiSidon U) :
    Tendsto (fun n => defect (U n)) atTop (𝓝 0) := by
  have he := ((tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop h.grows)).sub (h.distinct.const_mul 2)
  rw [show (1:ℝ)+0-2*(1/2)=0 by norm_num] at he
  apply he.congr'
  filter_upwards [h.grows.eventually (eventually_gt_atTop 0)] with n hn
  have hp : 0 < ((U n).card:ℝ) := hn
  change 1 + 1/((U n).card:ℝ) - 2*distinctRatio (U n) = defect (U n)
  rw [distinctRatio,defect,collisions]
  field_simp

theorem QuasiSidon.eventual (h : QuasiSidon U) (ha : threshold < a) :
    ∀ᶠ n in atTop, freq (sizes U) n < a := by
  have hp := threshold_pos.trans ha
  have ht := pow_lt_pow_left₀ ha threshold_pos.le (by decide : 2 ≠ 0)
  rw [threshold_sq,div_lt_iff₀ height_pos,mul_comm] at ht
  have he := overhead_limit.mul_const (2/a^2)
  rw [one_mul] at he
  obtain ⟨Q,hq,hQ⟩ := ((eventually_gt_atTop 0).and
    (he.eventually (gt_mem_nhds ((div_lt_iff₀ (by positivity : 0 < a^2)).mpr ht)))).exists
  have hl := ((tendsto_const_nhds (x:=2/a^2)).add
    (h.defect_limit.const_mul (Q:ℝ))).const_mul (overhead Q)
  rw [mul_zero,add_zero] at hl
  filter_upwards [eventually_ge_atTop Q,hl.eventually (gt_mem_nhds hQ),
    h.grows.eventually (eventually_gt_atTop 0)] with n hn hh hk
  have hk' : 0 < (U n).card := by exact_mod_cast (show 0 < ((U n).card:ℝ) from hk)
  exact lt_of_not_ge fun hf => hh.not_ge ((h.contained n).upper hk' hn hq hp hf)

theorem QuasiSidon.upper (h : QuasiSidon U) :
    limsup (freq (sizes U)) atTop ≤ threshold := by
  apply (limsup_le_iff
    (isCoboundedUnder_le_of_le atTop (x:=(0:ℝ)) fun n => by unfold freq;positivity)
    (isBoundedUnder_of_eventually_le
      ((h.eventual (lt_add_one threshold)).mono fun _ hh => hh.le))).mpr
  exact fun _ => h.eventual

end
end SumCurve
end

-- === Conjectures.PostageDirichlet ===
section
namespace Postage
open Finset
noncomputable section

theorem primes_in_progressions : Dirichlet :=
  fun n _ _ hq ha => Nat.forall_exists_prime_gt_and_modEq n hq ha

end
end Postage
end

-- === Conjectures.SumCurveDiscrete ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
/-- Convergence for arbitrary integer cardinalities at a fixed positive
asymptotic density, with the finite-grid variational formula. -/
theorem pikhurko_discrete {k : ℕ → ℕ} (h : Density k c) :
    Tendsto (fun n => ratio n (k n)) atTop (𝓝 (curve c)) :=
  h.sumset_limit Postage.primes_in_progressions

/-- The sharp coefficient from finite probability vectors. The realizing
sequence is defined for every positive integer and has a genuine limit. -/
theorem sharp_discrete :
    (∀ U, QuasiSidon U → limsup (freq (sizes U)) atTop ≤ threshold) ∧
      ∃ U, QuasiSidon U ∧ Tendsto (freq (sizes U)) atTop (𝓝 threshold) := by
  obtain ⟨U,h,hf⟩ := construct Postage.primes_in_progressions
  exact ⟨fun _ => QuasiSidon.upper,U,h,hf.tends⟩

end
end SumCurve
end

-- === Conjectures.SumCurveContinuity ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

theorem Law.clipping (h : Law n w) (c a : ℝ) (s : ℕ) :
    capped (times (c * Real.sqrt n) w) s ≤
      capped (times (a * Real.sqrt n) w) s + (|c^2-a^2|/2 * n)*Rohrbach.square w s := by
  rw [capped,capped,times_square,times_square,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity),← min_add_add_right]
  have hp := h.toProfile.sq_pos s
  apply min_le_min
  · exact le_add_of_nonneg_right (by positivity)
  linarith only [mul_le_mul_of_nonneg_right (le_abs_self (c^2-a^2))
    (show 0 ≤ (n:ℝ)*Rohrbach.square w s by positivity)]

theorem curve_distance (hc : 0 < c) (ha : 0 < a) :
    curve c ≤ curve a + |c^2-a^2|/2 := by
  apply csSup_le ⟨0,zero_mem hc.le⟩
  rintro _ ⟨n,w,hn,h,hw,rfl⟩
  obtain ⟨u,hu,hl⟩ := h.fill hn hc hw
  have hh := sum_le_sum (s:=range (2*n)) (fun i _ => hu.clipping c a i)
  rw [sum_add_distrib,← mul_sum,← score,← score,← total,hu.area,mul_one] at hh
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)),add_mul]
  refine (hl.trans hh).trans (add_le_add ?_ le_rfl)
  exact (hu.toProfile.times (by positivity : 0 ≤ a*Real.sqrt n)).le_curve hn
    (by rw [times_total,hu.mass,mul_one])

theorem continuity (hc : 0 < c) (ha : 0 < a) :
    |curve c-curve a| ≤ |c^2-a^2|/2 := by
  have hh := curve_distance ha hc
  rw [abs_sub_comm (a^2) (c^2)] at hh
  exact abs_le.mpr ⟨by linarith,by linarith [curve_distance hc ha]⟩

end
end SumCurve
end

-- === Conjectures.SumCurveMain ===
section
namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}

open MeasureTheory
open scoped ENNReal
open Rohrbach
variable {μ ν ξ : Measure ℝ} {S : Set ℝ}

variable {ρ σ ψ : ℝ → ℝ≥0∞}
/-- Erdős 840. The constant is the infimum of the essential suprema of
the convolution squares of probability densities supported on [0,1].
The upper estimate holds for every quasi-Sidon family. The family giving
the reverse estimate is indexed by all natural numbers. -/
theorem erdos840 :
    0 < bestHeight.toReal ∧ bestHeight ≠ ⊤ ∧
    (∀ U, QuasiSidon U → limsup (freq (sizes U)) atTop ≤ Real.sqrt (2/bestHeight.toReal)) ∧
    ∃ U, QuasiSidon U ∧ Tendsto (freq (sizes U)) atTop (𝓝 (Real.sqrt (2/bestHeight.toReal))) := by
  rw [best_real]
  exact ⟨height_pos,best_finite,sharp_discrete⟩

/-- Pikhurko's Problem 11. Both repeated summands and sums greater than
the interval length are counted. The limit is the supremum of the
integrals of the clipped, scaled convolution squares on [0,2]. -/
theorem pikhurko {k : ℕ → ℕ} (hc : 0 < c)
    (hk : Tendsto (fun n => (k n:ℝ) / Real.sqrt n) atTop (𝓝 c)) :
    Tendsto (fun n => (maximum n (k n):ℝ) / n) atTop (𝓝 (sSup (integralValues c))) := by
  rw [← curve_eq hc]
  exact pikhurko_discrete (k:=k) ⟨hc,hk⟩

end
end SumCurve
end


namespace Erdos840Bridge

open Filter Asymptotics
open scoped Finset Pointwise Topology

noncomputable section

private lemma card_sums_image_ofNat (A : Finset ℕ) :
    (SumCurve.sums (A.image Int.ofNat)).card = #(A + A) := by
  have h : SumCurve.sums (A.image Int.ofNat) = (A + A).image Int.ofNat := by
    ext z
    simp only [SumCurve.sums, Finset.mem_image, Finset.mem_product, Finset.mem_add]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by push_cast; rfl⟩
    · rintro ⟨s, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨(Int.ofNat a, Int.ofNat b), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, by push_cast; rfl⟩
  rw [h, Finset.card_image_of_injective _ Int.ofNat_injective]

private lemma image_ofNat_toNat {n : ℕ} {U : Finset ℤ} (hU : SumCurve.Inside n U) :
    (U.image Int.toNat).image Int.ofNat = U := by
  ext z
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨a, ⟨w, hw, rfl⟩, rfl⟩
    have hw1 : (1 : ℤ) ≤ w := (Finset.mem_Icc.mp (hU hw)).1
    have : Int.ofNat w.toNat = w := Int.toNat_of_nonneg (by omega)
    rwa [this]
  · intro hz
    have hz1 : (1 : ℤ) ≤ z := (Finset.mem_Icc.mp (hU hz)).1
    exact ⟨z.toNat, ⟨z, hz, rfl⟩, Int.toNat_of_nonneg (by omega)⟩

private lemma choose_two_isEquivalent_half_sq {f : ℕ → ℕ}
    (hf : Tendsto (fun N => (f N : ℝ)) atTop atTop) :
    (fun N => ((f N).choose 2 : ℝ)) ~[atTop] (fun N => (f N : ℝ) ^ 2 / 2) := by
  have hpos : ∀ᶠ N in atTop, (0 : ℝ) < (f N : ℝ) :=
    hf.eventually (eventually_gt_atTop 0)
  have hne : ∀ᶠ N in atTop, (f N : ℝ) ^ 2 / 2 ≠ 0 := by
    filter_upwards [hpos] with N hN
    positivity
  rw [isEquivalent_iff_tendsto_one hne]
  have hinv : Tendsto (fun N => 1 / (f N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hf
  have h1 : Tendsto (fun N => (1 : ℝ) - 1 / (f N : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hpos] with N hN
  simp only [Pi.div_apply]
  have h1le : 1 ≤ f N := by
    have : (0 : ℕ) < f N := by exact_mod_cast hN
    omega
  rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self (f N)).two_dvd (by norm_num)]
  push_cast [h1le]
  have hne0 : (f N : ℝ) ≠ 0 := hN.ne'
  field_simp

theorem isLUB_of_erdos840 {bestVal : ℝ} (hpos : 0 < bestVal)
    (hupper : ∀ U, SumCurve.QuasiSidon U →
      limsup (SumCurve.freq (SumCurve.sizes U)) atTop ≤ bestVal)
    (hattain : ∃ U, SumCurve.QuasiSidon U ∧
      Tendsto (SumCurve.freq (SumCurve.sizes U)) atTop (𝓝 bestVal)) :
    IsLUB {c : ℝ | Erdos840.IsQuasiSidonConstant c} bestVal := by
  have hmem : Erdos840.IsQuasiSidonConstant bestVal := by
    obtain ⟨U, hU, htend⟩ := hattain
    refine ⟨fun N => (U N).image Int.toNat, ?_, ?_, ?_⟩
    · intro N a ha
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hU.contained N hz)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hcard : ∀ N, #((U N).image Int.toNat) = (U N).card := fun N => by
        have h := congrArg Finset.card (image_ofNat_toNat (hU.contained N))
        rw [Finset.card_image_of_injective _ Int.ofNat_injective] at h
        exact h
      have hne : ∀ᶠ N : ℕ in atTop, bestVal * Real.sqrt N ≠ 0 := by
        filter_upwards [eventually_gt_atTop 0] with N hN
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        positivity
      rw [isEquivalent_iff_tendsto_one hne]
      have hdiv : Tendsto (fun N => SumCurve.freq (SumCurve.sizes U) N / bestVal) atTop
          (𝓝 (bestVal / bestVal)) :=
        htend.div_const bestVal
      rw [div_self hpos.ne'] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      simp only [Pi.div_apply, SumCurve.freq, SumCurve.sizes, hcard]
      rw [div_div, mul_comm (Real.sqrt N) bestVal]
    · have hcard : ∀ N, #((U N).image Int.toNat) = (U N).card := fun N => by
        have h := congrArg Finset.card (image_ofNat_toNat (hU.contained N))
        rw [Finset.card_image_of_injective _ Int.ofNat_injective] at h
        exact h
      have hsum : ∀ N, #((U N).image Int.toNat + (U N).image Int.toNat) =
          (SumCurve.sums (U N)).card := fun N => by
        rw [← card_sums_image_ofNat, image_ofNat_toNat (hU.contained N)]
      have h1 : (fun N => (#((U N).image Int.toNat + (U N).image Int.toNat) : ℝ)) ~[atTop]
          (fun N => (#((U N).image Int.toNat) : ℝ) ^ 2 / 2) := by
        have hne : ∀ᶠ N in atTop, (#((U N).image Int.toNat) : ℝ) ^ 2 / 2 ≠ 0 := by
          filter_upwards [hU.grows.eventually (eventually_gt_atTop 0)] with N hN
          rw [hcard]
          positivity
        rw [isEquivalent_iff_tendsto_one hne]
        have h2 : Tendsto (fun N => SumCurve.distinctRatio (U N) * 2) atTop (𝓝 (1 / 2 * 2)) :=
          hU.distinct.mul_const 2
        norm_num at h2
        refine h2.congr' ?_
        filter_upwards [hU.grows.eventually (eventually_gt_atTop 0)] with N hN
        simp only [Pi.div_apply, SumCurve.distinctRatio, hsum, hcard]
        field_simp
      have h2 := choose_two_isEquivalent_half_sq (f := fun N => #((U N).image Int.toNat))
        (by simpa only [hcard] using hU.grows)
      exact h1.trans h2.symm
  refine ⟨fun c hc => ?_, fun b hb => hb hmem⟩
  by_cases hc0 : c ≤ 0
  · exact hc0.trans hpos.le
  push Not at hc0
  obtain ⟨A, hAsub, hAsize, hAsum⟩ := hc
  let U : ℕ → Finset ℤ := fun N => (A N).image Int.ofNat
  have hUcard : ∀ N, (U N).card = #(A N) := fun N =>
    Finset.card_image_of_injective _ Int.ofNat_injective
  have hUsum : ∀ N, (SumCurve.sums (U N)).card = #(A N + A N) := fun N =>
    card_sums_image_ofNat (A N)
  have hfreq : Tendsto (SumCurve.freq (SumCurve.sizes U)) atTop (𝓝 c) := by
    have hne : ∀ᶠ N : ℕ in atTop, c * Real.sqrt N ≠ 0 := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      positivity
    have ht := (isEquivalent_iff_tendsto_one hne).mp hAsize
    have ht' : Tendsto (fun N => ((#(A N) : ℝ) / (c * Real.sqrt N)) * c) atTop (𝓝 (1 * c)) :=
      ht.mul_const c
    rw [one_mul] at ht'
    refine ht'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    simp only [SumCurve.freq, SumCurve.sizes, hUcard]
    have hsq : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'
    field_simp
  have hgrows : Tendsto (fun N => ((U N).card : ℝ)) atTop atTop := by
    have hsq : Tendsto (fun N : ℕ => c * Real.sqrt N) atTop atTop :=
      Tendsto.const_mul_atTop hc0 (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have heq : (fun N => ((U N).card : ℝ)) ~[atTop] (fun N => c * Real.sqrt N) := by
      simpa only [hUcard] using hAsize
    exact heq.symm.tendsto_atTop hsq
  have hdist : Tendsto (fun N => SumCurve.distinctRatio (U N)) atTop (𝓝 (1 / 2)) := by
    have hch := choose_two_isEquivalent_half_sq (f := fun N => #(A N))
      (by simpa only [hUcard] using hgrows)
    have htot : (fun N => (#(A N + A N) : ℝ)) ~[atTop] (fun N => (#(A N) : ℝ) ^ 2 / 2) :=
      hAsum.trans hch
    have hne : ∀ᶠ N in atTop, (#(A N) : ℝ) ^ 2 / 2 ≠ 0 := by
      filter_upwards [hgrows.eventually (eventually_gt_atTop 0)] with N hN
      rw [hUcard] at hN
      positivity
    have ht := (isEquivalent_iff_tendsto_one hne).mp htot
    have ht' : Tendsto (fun N => ((#(A N + A N) : ℝ) / ((#(A N) : ℝ) ^ 2 / 2)) / 2) atTop
        (𝓝 (1 / 2)) :=
      ht.div_const 2
    refine ht'.congr' ?_
    filter_upwards [hgrows.eventually (eventually_gt_atTop 0)] with N hN
    simp only [SumCurve.distinctRatio, hUcard, hUsum]
    rw [hUcard] at hN
    field_simp
  have hQU : SumCurve.QuasiSidon U := ⟨fun N z hz => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hAsub N ha)
    simp only [Int.ofNat_eq_natCast]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hgrows, hdist⟩
  have hub := hupper U hQU
  rwa [hfreq.limsup_eq] at hub

end
end Erdos840Bridge

noncomputable def OMA.answer : ℝ := Real.sqrt (2 / SumCurve.bestHeight.toReal)

theorem OMA.solution : Erdos840.erdos_840.answer = OMA.answer → type_of% @Erdos840.erdos_840 := by
  intro h
  rw [h]
  obtain ⟨hpos, _, hupper, hattain⟩ := SumCurve.erdos840
  exact Erdos840Bridge.isLUB_of_erdos840 (Real.sqrt_pos.mpr (div_pos two_pos hpos)) hupper hattain
