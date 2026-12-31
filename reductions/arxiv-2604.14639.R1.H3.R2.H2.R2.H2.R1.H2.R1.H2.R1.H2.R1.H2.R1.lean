import OMAReductions.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unit weight above 600 via a sparse set of candidate exponents

The short sum takes only a prefix of the ternary expansion of m.
For each segment 9^(t-1) ≤ l < 9^t the screen in H4 can output at most
(4t+4) * 2 * 3^t positive exponents across all rows. For a given run
length v and depth a ≤ t there are only 3^a choices of the prefix n.
The inner sum is a way to compute the sole possible exponent (zero if
none). It uses the shortened row n alone, without any comparison of
the two ratios. The remaining question is the comparison at these powers.

H1 isolates the adjacent indices, H2 gives the long-row divisibility
and H3 gives projection and separation. These inputs are based on
@GearoidDC #386553, including the unbounded comparisons and ternary
lemmas of @JinhyeokYun #363007.
-/

namespace OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset OMA.S_arxiv_2604_14639

def H1 : Prop :=
  ∀ l m r s : ℕ, 600 < l → 0 < l → l < 6*((m+3)/3) → 5 ≤ m →
    (m+3)/3 ≤ r+1 → r ≤ (m+3)/3+1 → (m+3)/3 ≤ s+1 → s ≤ (m+3)/3+1 → r < s →
    (m ≠ 3*r+1 ∨ s ≠ r+1) → x m l 1 r = x m l 1 s →
    ∃ t : ℕ, (m+3)/3 ≤ t+1 ∧ t ≤ (m+3)/3+1 ∧ x m l 1 r < x m l 1 t

def H2 : Prop :=
  ∀ l k : ℕ, 600 < l → 1 ≤ k →
    (∑ i ∈ range (k+1), ((3*k+1).choose i)^l) * (∑ i ∈ range (k+2), ((k+1).choose i)^l) =
    (∑ i ∈ range (k+2), ((3*k+1).choose i)^l) * (∑ i ∈ range (k+1), (k.choose i)^l) →
    Even k ∧ Odd l ∧ k+1 < 2*l^2 ∧ 3*l < 5*(k+1) ∧
    (3^l ∣ ∑ i ∈ range (k+1), ((3*k+1).choose i)^l) ∧
    ∃ v u d : ℕ, 3 ≤ v ∧ v%6+l%6=4 ∧ 2*u+1=3^v ∧
      (3*u+2)*3^d ≤ k ∧ k < (3*u+3)*3^d

def H3 : Prop :=
  let U (n j : ℕ) := ∑ i ∈ range (n/3+1), n.choose i ^ j
  ∀ v u a n : ℕ, 3 ≤ v → (v%6=1 ∨ v%6=3) → 2*u+1=3^v →
    (3*u+2)*3^a ≤ n → n < (3*u+3)*3^a →
    (∀ k b l q : ℕ, n*3^b ≤ 3*k+1 → 3*k+1 < (n+1)*3^b →
      7 ≤ l → Odd l → 3^l ∣ U (3*k+1) l → 2 ≤ q → q ≤ 2*a+2 → q ≤ l → 3^q ∣ U n l) ∧
    (∀ l j q : ℕ, 3 ≤ l → 3 ≤ j → Odd l → Odd j → 2 ≤ q → q ≤ l → q ≤ j →
      3^q ∣ U n l → 3^q ∣ U n j → 3^(q-1) ∣ Nat.dist j l)

def H4 : Prop :=
  ∀ l m r s : ℕ, 600 < l → 0 < l → l < 6*((m+3)/3) → 5 ≤ m →
    (m+3)/3 ≤ r+1 → r ≤ (m+3)/3+1 → (m+3)/3 ≤ s+1 → s ≤ (m+3)/3+1 → r < s →
    (let t := Nat.log 9 l + 1
     let q := 2*t+2
     m=3*r+1 ∧ s=r+1 ∧ Even r ∧ Odd l ∧ r+1 < 2*l^2 ∧ 3*l < 5*(r+1) ∧
     ∃ v ∈ range (4*t+4), 3 ≤ v ∧ v%6+l%6=4 ∧
       ∃ a ∈ range (t+1),
         let P := 3*((3^v-1)/2)+2
         ∃ n ∈ Ico (P*3^a) ((P+1)*3^a),
           (∃ b ∈ range (m+1), n*3^b ≤ m ∧ m < (n+1)*3^b) ∧
           l = ∑ j ∈ Icc q (3^(2*t+1)), if j%2=1 ∧
             3^q ∣ (∑ i ∈ range (n/3+1), n.choose i ^ j) then j else 0) →
    x m l 1 r = x m l 1 s →
    ∃ t : ℕ, (m+3)/3 ≤ t+1 ∧ t ≤ (m+3)/3+1 ∧ x m l 1 r < x m l 1 t

/-- Bound the number of outputs of any rule assigning one value to
each possible short row, including the sum in H4. -/
lemma prefix_count (t : ℕ) (pick : ℕ → ℕ) :
    ((range (4*t+4)).biUnion fun v => (range (t+1)).biUnion fun a =>
      let P := 3*((3^v-1)/2)+2
      (Ico (P*3^a) ((P+1)*3^a)).image pick).card ≤ (4*t+4)*(2*3^t) := by
  have geo (d : ℕ) : (∑ a ∈ range (d+1), 3^a) ≤ 2*3^d := by
    induction d with
    | zero => decide
    | succ d ih => rw [sum_range_succ, pow_succ]; omega
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _v ∈ range (4*t+4), 2*3^t := by
      refine sum_le_sum fun v _ => card_biUnion_le.trans (le_trans ?_ (geo t))
      refine sum_le_sum fun a _ => card_image_le.trans ?_
      rw [Nat.card_Ico,add_mul,one_mul,Nat.add_sub_cancel_left]
    _ = _ := by simp

lemma limits {l : ℕ} (hl : 600 < l) :
    2*(Nat.log 9 l+1)+2 ≤ l ∧ l ≤ 3^(2*(Nat.log 9 l+1)+1) := by
  have h : ∀ t : ℕ, 1 ≤ t → 2*(t+1)+2 ≤ 9^t := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ]; omega
  constructor
  · by_cases hz : Nat.log 9 l=0
    · omega
    exact (h _ (by omega)).trans (Nat.pow_log_le_self 9 (by omega))
  · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 9) l
    rw [pow_succ 3, pow_mul, show (3:ℕ)^2=9 by decide]
    omega

lemma single (n t l : ℕ) (hl : 2*t+2 ≤ l) (hu : l ≤ 3^(2*t+1)) (ho : Odd l)
    (hit : 3^(2*t+2) ∣ ∑ i ∈ range (n/3+1), n.choose i ^ l)
    (sep : ∀ j, 2*t+2 ≤ j → Odd j → (3^(2*t+2) ∣ ∑ i ∈ range (n/3+1), n.choose i ^ j) →
      3^(2*t+1) ∣ Nat.dist j l) :
    l = ∑ j ∈ Icc (2*t+2) (3^(2*t+1)), if j%2=1 ∧
        3^(2*t+2) ∣ (∑ i ∈ range (n/3+1), n.choose i ^ j) then j else 0 := by
  rw [sum_eq_single_of_mem l (mem_Icc.mpr ⟨hl,hu⟩)]
  · rw [if_pos ⟨Nat.odd_iff.mp ho,hit⟩]
  intro j hj hne
  obtain ⟨ha,hb⟩ := mem_Icc.mp hj
  apply if_neg
  rintro ⟨ho',hit'⟩
  have hd := sep j ha (Nat.odd_iff.mpr ho') hit'
  have h := Nat.le_of_dvd (show 0 < Nat.dist j l by unfold Nat.dist; omega) hd
  unfold Nat.dist at h
  omega

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro other localize digit residual l m r s hl hp hw hm hr hr' hs hs' hrs heq
  by_cases h : m ≠ 3*r+1 ∨ s ≠ r+1
  · exact other l m r s hl hp hw hm hr hr' hs hs' hrs h heq
  push Not at h
  obtain ⟨rfl,rfl⟩ := h
  refine residual l _ r _ hl hp hw hm hr hr' hs hs' hrs ?_ heq
  have htie := heq
  unfold x at htie
  rw [div_eq_div_iff
    (OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_pos 1 one_pos l r).ne'
    (OMA.R_arxiv_2604_14639_R1_H3_R2.tail_D_pos 1 one_pos l (r+1)).ne'] at htie
  simp only [one_pow,mul_one] at htie
  obtain ⟨he,ho,hsize,hhigh,hdiv,v,u,d,hv,hres,hu,ha,hb⟩ :=
    localize l r hl (by omega) (by exact_mod_cast htie)
  let t := Nat.log 9 l + 1
  obtain ⟨hql,hlt⟩ : 2*t+2 ≤ l ∧ l ≤ 3^(2*t+1) := limits hl
  let D := d+1
  let a := min t D
  let b := D-a
  let n := (3*r+1)/3^b
  have ha' : (3*u+2)*3^D ≤ 3*r+1 := by unfold D; rw [pow_succ,← mul_assoc]; omega
  have hb' : 3*r+1 < (3*u+3)*3^D := by unfold D; rw [pow_succ,← mul_assoc]; omega
  have hv' : v < 4*t+4 := by
    have h₁ := Nat.le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^d)) ha
    have h₂ := Nat.pow_le_pow_left hlt 2
    rw [← pow_mul] at h₂
    by_contra! hh
    have h₃ := Nat.pow_le_pow_right (by decide : 0 < 3) hh
    rw [show 4*t+4=(2*t+1)*2+2 by omega,pow_add] at h₃
    omega
  have hpow : 0 < 3^b := by positivity
  have hd : D=a+b := by unfold b a; omega
  have hn : (3*u+2)*3^a ≤ n := by
    apply (Nat.le_div_iff_mul_le hpow).2
    rw [mul_assoc,← pow_add,← hd]
    exact ha'
  have hn' : n < (3*u+3)*3^a := by
    apply (Nat.div_lt_iff_lt_mul hpow).2
    rw [mul_assoc,← pow_add,← hd]
    exact hb'
  have hm0 : n*3^b ≤ 3*r+1 := Nat.div_mul_le_self _ _
  have hm1 : 3*r+1 < (n+1)*3^b := (Nat.div_lt_iff_lt_mul hpow).1 (Nat.lt_succ_self n)
  have hB : b < 3*r+1+1 := by
    have hbi := Nat.lt_pow_self (by decide : 1 < 3) (n:=b)
    have hn0 := Nat.le_trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^a)) hn
    have hbm := (Nat.le_mul_of_pos_left (3^b) (by omega : 0 < n)).trans hm0
    omega
  have hv0 : v%6=1 ∨ v%6=3 := by obtain ⟨z,hz⟩ := ho; omega
  obtain ⟨proj,sep⟩ := digit v u a n hv hv0 hu hn hn'
  have hhit : 3^l ∣ ∑ i ∈ range ((3*r+1)/3+1), (3*r+1).choose i ^ l := by
    rwa [show (3*r+1)/3=r by omega]
  have hlocal : 3^(2*t+2) ∣ ∑ i ∈ range (n/3+1), n.choose i ^ l := by
    by_cases hbd : b = 0
    · have nn : n=3*r+1 := by simp [n,hbd]
      rw [nn]
      exact (pow_dvd_pow _ hql).trans hhit
    have hat : a=t := by unfold b at hbd; unfold a at *; omega
    exact proj r b l _ hm0 hm1 (by omega) ho hhit (by omega) (by omega) hql
  refine ⟨rfl,rfl,he,ho,hsize,hhigh,v,mem_range.mpr hv',hv,hres,a,
    mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)),n,?_,⟨b,mem_range.mpr hB,hm0,hm1⟩,?_⟩
  · rw [show (3^v-1)/2=u by omega]
    exact mem_Ico.mpr ⟨hn,hn'⟩
  apply single n t l hql hlt ho hlocal
  intro j hj hoj hlocal'
  exact sep l j (2*t+2) (by omega) (by unfold t at hj; omega) ho hoj
    (by omega) hql hj hlocal hlocal'

end OMA.R_arxiv_2604_14639_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
