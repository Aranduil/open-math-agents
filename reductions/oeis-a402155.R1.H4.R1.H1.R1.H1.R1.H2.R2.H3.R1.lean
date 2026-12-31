import OMAReductions.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1_H2_R2
import Mathlib

/-!
# A single interval at each scale and a one-sided terminal-arrow test

Credit: @Magicalliuning (Liuning Peng) with OpenAI Codex (GPT-6).
Source: https://oeis.org/A402155 and Alper Ferudun's notes, §§2.8, 3.5, 3.7.
This continues PR 400869 and @Zihanbubu's doubling argument.

H1 localizes any window of up to 4k² walks to the two endpoint arrow
patterns in a rectangle with radius and height 2k, even at arbitrarily
late starting times. The central cell contributes zero. H2 is bounded
single steps and bounded signed Cesàro averages. H3 remains open.

H3 asks for just one positive integer L. At each k, inspect the single
time interval [4Lk²,4(L+1)k²] and exclude L successive rises by at least
one in the rational observation P along any increasing subsequence.
It uses no colors, pair of disjoint windows, probabilities or exit counts.

Why only upward jumps? A large downward excursion of the discrepancy
would force successive first drops with bounded overshoot. The rise
exclusion therefore bounds all downward excursions in the interval.
Every sufficiently large n is at distance at least k² from both ends of
one such interval. Future and past means bound opposite sides of f(n).
See the Lean checks and credits at
https://github.com/Magicalliuning/math-research-supplements/blob/baba88aa4a9c8b4b3fd27c1884e7edaca8af34e4/increments/rotor/Ascent.md
https://github.com/Magicalliuning/math-research-supplements/blob/3a86726ce5c06a87dfef6c21ac30d9150e8ad880/increments/rotor/Horizon.md
-/

namespace OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1_H2_R2_H3_R1
open OMA.S_oeis_a402155 Finset

def H1 : Prop :=
  let f (n : ℕ) := Real.pi * ((c n 0:ℝ) - n*q 0)
  let T (n : ℕ) := if n=0 then 0 else Nat.nth (fun t => (st t).pos.2 = 0) (n-1)
  let P (k n : ℕ) : ℚ :=
    ∑ p ∈ Finset.Icc (-((2*k:ℕ):ℤ)) ((2*k:ℕ):ℤ) ×ˢ Finset.Icc (1:ℤ) ((2*k:ℕ):ℤ),
      let r := if 1 ≤ p.2 then (st (T n)).rot p else 0
      let X := (p.1:ℚ)
      let Y := ((p.2-1:ℤ):ℚ)
      ((if r=1 ∨ r=2 then X^2-Y^2 else 0) +
        (if r=2 ∨ r=3 then 2*X*Y else 0)) / (X^2+Y^2)^2
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 2 ≤ k → ∀ u v : ℕ, u ≤ v → v ≤ u+4*k^2 →
    |f v-f u + ((P k v:ℝ)-P k u)| ≤ C

def H2 : Prop :=
  let f (n : ℕ) := Real.pi * ((c n 0:ℝ) - n*q 0)
  ∃ B : ℝ, 0 ≤ B ∧ (∀ n : ℕ, |f (n+1)-f n| ≤ B) ∧
    ∀ m : ℕ, |∑ j ∈ Finset.range m, f j| ≤ B*m

def H3 : Prop :=
  let T (n : ℕ) := if n=0 then 0 else Nat.nth (fun t => (st t).pos.2 = 0) (n-1)
  let P (k n : ℕ) : ℚ :=
    ∑ p ∈ Finset.Icc (-((2*k:ℕ):ℤ)) ((2*k:ℕ):ℤ) ×ˢ Finset.Icc (1:ℤ) ((2*k:ℕ):ℤ),
      let r := if 1 ≤ p.2 then (st (T n)).rot p else 0
      let X := (p.1:ℚ)
      let Y := ((p.2-1:ℤ):ℚ)
      ((if r=1 ∨ r=2 then X^2-Y^2 else 0) +
        (if r=2 ∨ r=3 then 2*X*Y else 0)) / (X^2+Y^2)^2
  ∃ L : ℕ, 1 ≤ L ∧ ∀ k : ℕ, 2 ≤ k → ∀ t : ℕ → ℕ,
    (∀ i ≤ L, 4*L*k^2 ≤ t i ∧ t i ≤ 4*(L+1)*k^2) →
    (∀ i < L, t i < t (i+1)) → ∃ i < L, P k (t (i+1)) < P k (t i)+1

lemma first_drop {f : ℕ → ℝ} {B J : ℝ} (_hB : 0 ≤ B) (hJ : 0 < J)
    (step : ∀ i, |f (i+1)-f i| ≤ B) (a b : ℕ) (ab : a ≤ b)
    (h : J ≤ f a-f b) :
    ∃ k : ℕ, a < k ∧ k ≤ b ∧ J ≤ f a-f k ∧ f a-f k ≤ J+B := by
  induction b,ab using Nat.le_induction with
  | base => linarith
  | succ b ab ih =>
    by_cases earlier : J ≤ f a - f b
    · obtain ⟨k,l,r,x,y⟩ := ih earlier
      exact ⟨k,l,by omega,x,y⟩
    · exact ⟨b+1,by omega,le_rfl,h,by linarith only [earlier,(abs_le.mp (step b)).1]⟩

lemma staircase {f : ℕ → ℝ} {B J : ℝ} (hB : 0 ≤ B) (hJ : 0 < J)
    (step : ∀ i, |f (i+1)-f i| ≤ B) (a b L : ℕ) (ab : a ≤ b)
    (gap : L*(J+B) ≤ f a-f b) :
    ∃ t : ℕ → ℕ, t 0 = a ∧ (∀ i ≤ L, a ≤ t i ∧ t i ≤ b) ∧
      ∀ i < L, t i < t (i+1) ∧ J ≤ f (t i)-f (t (i+1)) := by
  induction L generalizing a with
  | zero => exact ⟨fun _ => a,rfl,fun _ _ => ⟨le_rfl,ab⟩,fun _ hi => by omega⟩
  | succ L ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at gap
    have nonneg : 0 ≤ (L:ℝ)*(J+B) := by positivity
    obtain ⟨k,ak,kb,x,y⟩ := first_drop hB hJ step a b ab (by linarith only [gap,nonneg,hB])
    obtain ⟨t,eq,scope,drop⟩ := ih k kb (by linarith only [gap,y])
    refine ⟨fun i => Nat.casesOn (motive:=fun _ => ℕ) i a t,rfl,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨le_rfl,ab⟩
      | succ i =>
        obtain ⟨l,r⟩ := scope i (by omega)
        exact ⟨ak.le.trans l,r⟩
    · intro i hi
      cases i with
      | zero =>
        change a < t 0 ∧ J ≤ f a-f (t 0)
        rw [eq];exact ⟨ak,x⟩
      | succ i => exact drop i (by omega)

lemma chain_rise {L : ℕ} {P : ℕ → ℝ} (t : ℕ → ℕ)
    (h : ∀ i < L, P (t i) + 1 ≤ P (t (i+1))) :
    P (t 0) + L ≤ P (t L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have a := ih (fun i hi => h i (by omega))
    have b := h L (by omega)
    rw [Nat.cast_succ];linarith

lemma no_rise {f : ℕ → ℝ} {P : ℕ → ℚ} {B C : ℝ} {A D L : ℕ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (step : ∀ i, |f (i+1)-f i| ≤ B)
    (cal : ∀ u v, A ≤ u → u ≤ v → v ≤ D →
      |f v-f u + ((P v:ℝ)-P u)| ≤ C)
    (ban : ∀ t : ℕ → ℕ, (∀ i ≤ L, A ≤ t i ∧ t i ≤ D) →
      (∀ i < L, t i < t (i+1)) → ∃ i < L, P (t (i+1)) < P (t i)+1)
    (u v : ℕ) (lo : A ≤ u) (le : u ≤ v) (hi : v ≤ D) :
    f u-f v ≤ (L:ℝ)*(C+1+B) := by
  by_contra! bad
  obtain ⟨t,_,scope,h⟩ := staircase hB (by positivity : 0 < C+1) step u v L le bad.le
  have inside (i : ℕ) (e : i ≤ L) : A ≤ t i ∧ t i ≤ D :=
    ⟨lo.trans (scope i e).1,(scope i e).2.trans hi⟩
  obtain ⟨i,r,g⟩ := ban t inside (fun i hi => (h i hi).1)
  have s := cal _ _ (inside i r.le).1 (h i r).1.le (inside (i+1) r).2
  have w : (P (t (i+1)):ℝ) < P (t i)+1 := by exact_mod_cast g
  linarith only [w,(abs_le.mp s).1,(h i r).2]

lemma average_segment {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (av : ∀ m : ℕ, |∑ j ∈ range m, f j| ≤ B*m) (u v : ℕ) (h : u ≤ v) :
    |∑ j ∈ Ico u v, f j| ≤ 2*B*v := by
  rw [sum_Ico_eq_sub _ h]
  have e := mul_le_mul_of_nonneg_left (show (u:ℝ) ≤ v by exact_mod_cast h) hB
  exact (abs_sub _ _).trans ((add_le_add (av v) (av u)).trans (by linarith))

lemma bound_slab {f : ℕ → ℝ} {B C : ℝ} (hB : 0 ≤ B)
    (av : ∀ m : ℕ, |∑ j ∈ range m, f j| ≤ B*m)
    (A n D r M : ℕ) (hr : 0 < r) (left : A+r ≤ n) (right : n+r ≤ D)
    (width : D ≤ M*r) (drop : ∀ u v, A ≤ u → u ≤ v → v ≤ D → f u-f v ≤ C) :
    |f n| ≤ 2*B*M+C := by
  have rr : 0 < (r:ℝ) := by exact_mod_cast hr
  have cost (u v : ℕ) (uv : u ≤ v) (vd : v ≤ D) :
      |∑ j ∈ Ico u v, f j| ≤ 2*B*(M*r) :=
    (average_segment hB av u v uv).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast vd.trans width) (by positivity))
  have a : ∑ j ∈ Ico (n-r) n, f j ≤ ∑ _j ∈ Ico (n-r) n, (f n+C) := by
    apply sum_le_sum
    intro j hj
    obtain ⟨p,q⟩ := mem_Ico.mp hj
    linarith only [drop j n (by omega) q.le (by omega)]
  have b : ∑ _j ∈ Ico n (n+r), (f n-C) ≤ ∑ j ∈ Ico n (n+r), f j := by
    apply sum_le_sum
    intro j hj
    obtain ⟨p,q⟩ := mem_Ico.mp hj
    linarith only [drop n j (by omega) p (by omega)]
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show n-(n-r)=r by omega] at a
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left] at b
  have u := (abs_le.mp (cost (n-r) n (by omega) (by omega))).1
  have v := (abs_le.mp (cost n (n+r) (by omega) right)).2
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ rr <;> linarith only [a,b,u,v]

lemma cover_late (L n : ℕ) (hn : (4*L+2)*(3*(4*L+2))^2 ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧ 4*L*k^2+k^2 ≤ n ∧ n+k^2 ≤ 4*(L+1)*k^2 := by
  let M := 4*L+2
  let k := Nat.sqrt (n/M)
  have hm : 0 < M := by unfold M;omega
  have hk : 3*M ≤ k := Nat.le_sqrt.mpr (by
    rw [← sq,Nat.le_div_iff_mul_le hm,mul_comm]
    exact hn)
  have pos : 2 ≤ k := by unfold M at hk;omega
  have low : M*k^2 ≤ n := by
    rw [mul_comm,← Nat.le_div_iff_mul_le hm,sq]
    exact Nat.sqrt_le _
  have high : n < M*(k+1)^2 := by
    rw [mul_comm,← Nat.div_lt_iff_lt_mul hm,sq]
    exact Nat.lt_succ_sqrt _
  have cost : M*(2*k+1) ≤ k^2 := by
    have z := Nat.mul_le_mul_right (2*k+1) hk
    nlinarith
  refine ⟨k,pos,?_,?_⟩
  · unfold M at low; nlinarith
  · have q : M*(k+1)^2 = M*k^2 + M*(2*k+1) := by ring
    rw [q] at high
    unfold M at high cost
    nlinarith

theorem slab_criterion (f : ℕ → ℝ) (P : ℕ → ℕ → ℚ)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (step : ∀ n, |f (n+1)-f n| ≤ B)
    (av : ∀ m : ℕ, |∑ j ∈ range m, f j| ≤ B*m)
    (cal : ∀ k : ℕ, 2 ≤ k → ∀ u v : ℕ, u ≤ v → v ≤ u+4*k^2 →
      |f v-f u + ((P k v:ℝ)-P k u)| ≤ C) :
    (∃ D : ℝ, ∀ n, |f n| ≤ D) ↔
      ∃ L : ℕ, 1 ≤ L ∧ ∀ k : ℕ, 2 ≤ k → ∀ t : ℕ → ℕ,
        (∀ i ≤ L, 4*L*k^2 ≤ t i ∧ t i ≤ 4*(L+1)*k^2) →
        (∀ i < L, t i < t (i+1)) → ∃ i < L, P k (t (i+1)) < P k (t i)+1 := by
  constructor
  · rintro ⟨D,bd⟩
    obtain ⟨L,hl⟩ := exists_nat_gt (2*D+C+1)
    have d := (abs_nonneg _).trans (bd 0)
    have lp : 1 ≤ L := by
      have z : (0:ℝ) < L := by linarith
      exact_mod_cast z
    refine ⟨L,lp,fun k hk t within' inc => ?_⟩
    by_contra! big
    have b (i : ℕ) (hi : i < L) : (P k (t i):ℝ)+1 ≤ P k (t (i+1)) := by
      exact_mod_cast big i hi
    have up := chain_rise (P:=fun j => (P k j:ℝ)) t b
    have x := (within' 0 (by omega)).1
    have y := (within' L le_rfl).2
    have mono : ∀ i ≤ L, t 0 ≤ t i := by
      intro i hi
      induction i with
      | zero => exact le_rfl
      | succ i ih => exact (ih (by omega)).trans (inc i (by omega)).le
    have width : t L ≤ t 0 + 4*k^2 := by linarith only [x,y]
    have test := cal k hk _ _ (mono L le_rfl) width
    linarith only [(abs_le.mp test).2,up,hl,(abs_le.mp (bd (t 0))).2,
      (abs_le.mp (bd (t L))).1]
  · rintro ⟨L,_,ban⟩
    let T := (4*L+2)*(3*(4*L+2))^2
    let K := 2*B*(4*(L+1:ℕ):ℕ)+(L:ℝ)*(C+1+B)
    have late (n : ℕ) (hn : T ≤ n) : |f n| ≤ K := by
      obtain ⟨k,hk,a,b⟩ := cover_late L n hn
      apply bound_slab hB av (4*L*k^2) n (4*(L+1)*k^2) (k^2) (4*(L+1))
        (by positivity) a b le_rfl
      apply no_rise hB hC step _ (ban k hk)
      intro u v lo le hi
      exact cal k hk u v le (by linarith only [lo,hi])
    let A := insert 0 (range T)
    obtain ⟨i,_,hi⟩ := exists_max_image A (fun j => |f j|) ⟨0,mem_insert_self _ _⟩
    refine ⟨max K |f i|,fun n => ?_⟩
    rcases le_or_gt T n with h|h
    · exact (late n h).trans (le_max_left _ _)
    · exact (hi n (mem_insert_of_mem (mem_range.mpr h))).trans (le_max_right _ _)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1_H2_R2.H3 := by
  intro localBound means rise
  obtain ⟨C,hC,v⟩ := localBound
  obtain ⟨B,hB,step,avg⟩ := means
  let f (n : ℕ) := Real.pi * ((c n 0:ℝ) - n*q 0)
  let T (n : ℕ) := if n=0 then 0 else Nat.nth (fun t => (st t).pos.2 = 0) (n-1)
  let P (k n : ℕ) : ℚ :=
    ∑ p ∈ Finset.Icc (-((2*k:ℕ):ℤ)) ((2*k:ℕ):ℤ) ×ˢ Finset.Icc (1:ℤ) ((2*k:ℕ):ℤ),
      let r := if 1 ≤ p.2 then (st (T n)).rot p else 0
      let X := (p.1:ℚ)
      let Y := ((p.2-1:ℤ):ℚ)
      ((if r=1 ∨ r=2 then X^2-Y^2 else 0) +
        (if r=2 ∨ r=3 then 2*X*Y else 0)) / (X^2+Y^2)^2
  have t : ∃ D : ℝ, ∀ n, |f n| ≤ D :=
    (slab_criterion f P hB hC step avg v).mpr rise
  obtain ⟨D,b⟩ := t
  obtain ⟨M,hM⟩ := exists_nat_gt (4*D/Real.pi)
  refine ⟨1,fun _ => 0,M,fun a b' h _ _ _ _ => ?_⟩
  have u (n : ℕ) : |(c n 0:ℝ)-n*q 0| ≤ D/Real.pi := by
    have g := b n
    unfold f at g
    rw [abs_mul,abs_of_pos Real.pi_pos,mul_comm] at g
    exact (le_div_iff₀ Real.pi_pos).mpr g
  have g := abs_le.mp (u a)
  have j := abs_le.mp (u (a+h))
  have r := abs_le.mp (u b')
  have s := abs_le.mp (u (b'+h))
  push_cast at j s
  have z : |((c (a+h) 0:ℝ)-c a 0)-((c (b'+h) 0:ℝ)-c b' 0)| ≤ (M:ℝ) := by
    rw [abs_le]
    rw [mul_div_assoc] at hM
    constructor <;> linarith only [g,j,r,s,hM]
  exact_mod_cast z

end OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1_H2_R2_H3_R1
