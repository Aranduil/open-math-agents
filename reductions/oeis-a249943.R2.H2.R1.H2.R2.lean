import OMAReductions.R_oeis_a249943_R2_H2_R1

-- Reduction oeis-a249943.R2.H2.R1.H2.R2 of step oeis-a249943.R2.H2.R1.H2
-- Credit: @nlhoahiep
-- Source: https://oeis.org/A098550 (comment by Vladimir Shevelev, Feb 24 2015)
/-!
A parity-free version of reduction oeis-a249943.R2.H2.R1.H2.R1 by @mikkolaaks0.

When a new prime p first divides a term, that term is s * p, where s is the least prime factor
of the term two places back (Shevelev's comment in A098550; `entry` below proves it). Every
m < p that shares a factor with s * p is then a multiple of s. The coprime-certificate argument
of R1 works for any such s, not only s = 2, so no claim about parity is needed.

H1 is H2 of R1 word for word (the certificate for s = 2). H2 is the same certificate for an
odd prime s. Neither hypothesis asks that p be new: both can be tested on any step whose new
term is s * p.

The lemmas `product_bound` and `earlier_mem` are copied from R1 (@mikkolaaks0); `basics` and
`in_list` from reductions/oeis-a249943.R2.lean (dysfunctionalsapien), where they are private.
-/

namespace OMA.R_oeis_a249943_R2_H2_R1_H2_R2

open OMA.S_oeis_a249943

def H1 : Prop := ∀ j p : ℕ, 300 < p → 2 ∣ (terms j).getD 1 0 →
    OMA.S_oeis_a249943.next (terms j) = 2 * p →
    ∃ L : List ℕ, L.Pairwise Nat.Coprime ∧ p ≤ 2 * (L.map Nat.minFac).prod ∧
      ∀ a ∈ L, ∃ i ≤ j, 2 ∣ (terms i).getD 1 0 ∧
        p < OMA.S_oeis_a249943.next (terms i) ∧ a = (terms i).getD 0 0

def H2 : Prop := ∀ j p s : ℕ, p.Prime → 300 < p → s.Prime → 3 ≤ s →
    s ∣ (terms j).getD 1 0 → OMA.S_oeis_a249943.next (terms j) = s * p →
    ∃ L : List ℕ, L.Pairwise Nat.Coprime ∧ p ≤ s * (L.map Nat.minFac).prod ∧
      ∀ a ∈ L, ∃ i ≤ j, s ∣ (terms i).getD 1 0 ∧
        p < OMA.S_oeis_a249943.next (terms i) ∧ a = (terms i).getD 0 0

section

private lemma product_bound (L : List ℕ) (hL : L.Pairwise Nat.Coprime)
    (k : ℕ) (hk : 0 < k) (blocks : ∀ a ∈ L, ¬ Nat.Coprime k a) :
    (L.map Nat.minFac).prod ≤ k := by
  induction L generalizing k with
  | nil => simpa using (show 1 ≤ k by omega)
  | cons a L ih =>
    obtain ⟨pair,tail⟩ := List.pairwise_cons.mp hL
    let d := Nat.gcd k a
    have dpos : 0 < d := Nat.gcd_pos_of_pos_left a hk
    have dn : d ≠ 1 := blocks a List.mem_cons_self
    have da : d ∣ a := Nat.gcd_dvd_right k a
    have hd : a.minFac ≤ d := Nat.minFac_le_of_dvd (by omega) da
    obtain ⟨r,hr⟩ : d ∣ k := Nat.gcd_dvd_left k a
    have hrp : 0 < r := Nat.pos_of_ne_zero (fun e => by simp [e] at hr; omega)
    have rest : (L.map Nat.minFac).prod ≤ r := by
      apply ih tail r hrp
      intro b hb h
      have c : Nat.Coprime d b := Nat.Coprime.of_dvd_left da (pair b hb)
      apply blocks b (List.mem_cons_of_mem _ hb)
      rw [hr]
      exact Nat.coprime_mul_iff_left.mpr ⟨c,h⟩
    rw [List.map_cons,List.prod_cons,hr]
    exact Nat.mul_le_mul hd rest

private lemma earlier_mem {i j z : ℕ} (h : i ≤ j) (hz : z ∈ terms i) :
    z ∈ terms j := by
  induction h with
  | refl => exact hz
  | step h ih => rw [terms]; exact List.mem_cons_of_mem _ ih

private lemma basics (i : ℕ) :
    1 < (terms i).getD 0 0 ∧ 1 < (terms i).getD 1 0 ∧
      Nat.Coprime ((terms i).getD 0 0) ((terms i).getD 1 0) ∧
      (0 < OMA.S_oeis_a249943.next (terms i) ∧ OMA.S_oeis_a249943.next (terms i) ∉ terms i ∧
      Nat.gcd (OMA.S_oeis_a249943.next (terms i)) ((terms i).getD 0 0) = 1 ∧
      1 < Nat.gcd (OMA.S_oeis_a249943.next (terms i)) ((terms i).getD 1 0)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have ht : 1 < (terms i).getD 0 0 ∧ 1 < (terms i).getD 1 0 ∧
        Nat.Coprime ((terms i).getD 0 0) ((terms i).getD 1 0) := by
      cases i with
      | zero => decide
      | succ k =>
        obtain ⟨ha,_,_,hp,_,hc,hg⟩ := ih k (by omega)
        have hle := Nat.le_of_dvd hp (Nat.gcd_dvd_left _ ((terms k).getD 1 0))
        rw [terms]
        exact ⟨hg.trans_le hle,ha,hc⟩
    refine ⟨ht.1,ht.2.1,ht.2.2,?_⟩
    let l := terms i
    let a := l.getD 0 0
    let d := l.getD 1 0
    have ha : 1 < a := ht.1
    have hd : 1 < d := ht.2.1
    let r := a * (l.sum+1) + 1
    have hr : l.sum < r := by
      have hmul := Nat.le_mul_of_pos_left (l.sum+1) (by omega : 0 < a)
      unfold r
      omega
    have hbig : l.sum < d*r := hr.trans_le (Nat.le_mul_of_pos_left _ (by omega))
    have hc : Nat.Coprime a r := (Nat.coprime_mul_left_add_right _ _ _).mpr (by simp)
    unfold OMA.S_oeis_a249943.next
    refine Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ m.gcd a = 1 ∧ 1 < m.gcd d}) ?_
    refine ⟨d*r,by omega,fun h => hbig.not_ge (List.le_sum_of_mem h),?_,?_⟩
    · exact (Nat.coprime_mul_iff_left.mpr ⟨ht.2.2.symm,hc.symm⟩).gcd_eq_one
    · rwa [Nat.gcd_eq_right (dvd_mul_right _ _)]

private lemma in_list (j : ℕ) : (terms j).getD 1 0 ∈ terms j := by
  cases j with
  | zero => decide
  | succ j =>
    rw [terms]
    apply List.mem_cons_of_mem
    cases j with
    | zero => decide
    | succ j => rw [terms]; exact List.mem_cons_self

private lemma head_mem (j : ℕ) : (terms j).getD 0 0 ∈ terms j := by
  cases j with
  | zero => decide
  | succ i => rw [terms]; exact List.mem_cons_self

/-- A prime factor of the term two places back is coprime to the last term. -/
private lemma coprime_head {s i : ℕ} (hs : s ∣ (terms i).getD 1 0) :
    Nat.Coprime s ((terms i).getD 0 0) :=
  Nat.Coprime.of_dvd_left hs (basics i).2.2.1.symm

/-- The first term divisible by a new prime p is s * p, with s the least prime factor of the
term two places back. -/
private lemma entry (j p : ℕ) (hp : p.Prime)
    (hd : p ∣ OMA.S_oeis_a249943.next (terms j)) (fresh : ∀ z ∈ terms j, ¬ p ∣ z) :
    OMA.S_oeis_a249943.next (terms j) = ((terms j).getD 1 0).minFac * p := by
  obtain ⟨-, hb, hcop, hx, -, -, hg⟩ := basics j
  have hs : ((terms j).getD 1 0).minFac.Prime := Nat.minFac_prime (by omega)
  have hsd := Nat.minFac_dvd ((terms j).getD 1 0)
  have hpa : Nat.Coprime p ((terms j).getD 0 0) :=
    hp.coprime_iff_not_dvd.mpr (fresh _ (head_mem j))
  have hpd : ¬ p ∣ (terms j).getD 1 0 := fresh _ (in_list j)
  apply le_antisymm
  · unfold OMA.S_oeis_a249943.next
    apply Nat.sInf_le
    have pos := Nat.mul_pos hs.pos hp.pos
    exact ⟨pos, fun h => fresh _ h (dvd_mul_left p _),
      (Nat.coprime_mul_iff_left.mpr ⟨Nat.Coprime.of_dvd_left hsd hcop.symm, hpa⟩).gcd_eq_one,
      lt_of_lt_of_le hs.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos)
        (Nat.dvd_gcd (dvd_mul_right _ p) hsd))⟩
  · obtain ⟨q, hq, hqx, hqd⟩ : ∃ q, q.Prime ∧ q ∣ OMA.S_oeis_a249943.next (terms j) ∧
        q ∣ (terms j).getD 1 0 :=
      ⟨_, Nat.minFac_prime (show Nat.gcd (OMA.S_oeis_a249943.next (terms j))
          ((terms j).getD 1 0) ≠ 1 by omega),
        (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _),
        (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)⟩
    obtain ⟨r, hr⟩ := hd
    rw [hr] at hqx hx ⊢
    rcases (Nat.Prime.dvd_mul hq).mp hqx with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp h] at hqd
      exact absurd hqd hpd
    · have rpos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
      rw [Nat.mul_comm p r]
      exact Nat.mul_le_mul ((Nat.minFac_le_of_dvd hq.two_le hqd).trans (Nat.le_of_dvd rpos h)) le_rfl

theorem main : H1 → H2 → OMA.R_oeis_a249943_R2_H2_R1.H2 := by
  intro h1 h2 j p hp hlarge hd fresh m hm hmp hg
  have hx := entry j p hp hd fresh
  have hs : ((terms j).getD 1 0).minFac.Prime := Nat.minFac_prime (by have := (basics j).2.1; omega)
  have hsd := Nat.minFac_dvd ((terms j).getD 1 0)
  generalize ((terms j).getD 1 0).minFac = s at hx hs hsd
  have hsm : s ∣ m := by
    rw [hx] at hg
    obtain ⟨q, hq, hqm, hqx⟩ : ∃ q, q.Prime ∧ q ∣ m ∧ q ∣ s * p :=
      ⟨(Nat.gcd m (s * p)).minFac, Nat.minFac_prime (by omega),
        (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _),
        (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)⟩
    rcases (Nat.Prime.dvd_mul hq).mp hqx with h | h
    · rwa [(Nat.prime_dvd_prime_iff_eq hq hs).mp h] at hqm
    · have h1 := Nat.le_of_dvd hm hqm
      have h2 := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
      omega
  obtain ⟨k, rfl⟩ := hsm
  by_contra miss
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  obtain ⟨L, hL, hB, hW⟩ : ∃ L : List ℕ, L.Pairwise Nat.Coprime ∧
      p ≤ s * (L.map Nat.minFac).prod ∧
      ∀ a ∈ L, ∃ i ≤ j, s ∣ (terms i).getD 1 0 ∧
        p < OMA.S_oeis_a249943.next (terms i) ∧ a = (terms i).getD 0 0 := by
    rcases (show s = 2 ∨ 3 ≤ s by have := hs.two_le; omega) with h | h
    · subst h
      exact h1 j p hlarge hsd hx
    · exact h2 j p s hp hlarge hs h hsd hx
  suffices hP : (L.map Nat.minFac).prod ≤ k from
    (Nat.not_le.mpr hmp) (hB.trans (Nat.mul_le_mul le_rfl hP))
  apply product_bound L hL k hk
  intro a ha hka
  obtain ⟨i, hi, hsi, large, rfl⟩ := hW a ha
  have small : OMA.S_oeis_a249943.next (terms i) ≤ s * k := by
    unfold OMA.S_oeis_a249943.next
    apply Nat.sInf_le
    exact ⟨hm, fun h => miss (earlier_mem hi h),
      (Nat.coprime_mul_iff_left.mpr ⟨coprime_head hsi, hka⟩).gcd_eq_one,
      lt_of_lt_of_le hs.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm)
        (Nat.dvd_gcd (dvd_mul_right s k) hsi))⟩
  exact large.not_ge (small.trans hmp.le)

end

end OMA.R_oeis_a249943_R2_H2_R1_H2_R2
