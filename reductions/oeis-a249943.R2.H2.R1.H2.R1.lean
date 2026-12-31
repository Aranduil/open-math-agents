import OMAReductions.R_oeis_a249943_R2_H2_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A249943 and https://oeis.org/A098550
/-!
Coprime certificates for early coverage in the Yellowstone permutation.

H1 retains only the parity of the term two places before a new large
prime factor. This is the parity part of the 2b,2p,p conjecture in
A098550. The greedy rule then forces the *exact* new value 2p.

H2 concerns large even choices after an even two-back term, regardless
of primality or novelty. Its certificate is a list of pairwise coprime
intervening terms at such opportunities (the earlier choices need only
exceed p). We only use a product of least prime factors. No membership
queries about the numbers below p are required in either hypothesis.

If 2k was still missing, each listed term must share a factor with k.
Cancel one gcd at a time. Pairwise coprimality leaves all later
obstructions intact, forcing k to be at least that product.
-/

namespace OMA.R_oeis_a249943_R2_H2_R1_H2_R1

open OMA.S_oeis_a249943

def H1 : Prop := ∀ j p : ℕ, p.Prime → 300 < p →
  p ∣ OMA.S_oeis_a249943.next (terms j) → (∀ z ∈ terms j, ¬ p ∣ z) →
    2 ∣ (terms j).getD 1 0

def H2 : Prop := ∀ j p : ℕ, 300 < p → 2 ∣ (terms j).getD 1 0 →
    OMA.S_oeis_a249943.next (terms j) = 2 * p →
    ∃ L : List ℕ, L.Pairwise Nat.Coprime ∧ p ≤ 2 * (L.map Nat.minFac).prod ∧
      ∀ a ∈ L, ∃ i ≤ j, 2 ∣ (terms i).getD 1 0 ∧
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

-- Prefix legality and second-entry membership from dysfunctionalsapien,
-- reductions/oeis-a249943.R2.lean. Both declarations are private there.
private lemma legal (j : ℕ) :
    let l := terms j
    0 < OMA.S_oeis_a249943.next l ∧ OMA.S_oeis_a249943.next l ∉ l ∧
      Nat.gcd (OMA.S_oeis_a249943.next l) (l.getD 0 0) = 1 ∧
      1 < Nat.gcd (OMA.S_oeis_a249943.next l) (l.getD 1 0) := by
  suffices aux : ∀ i : ℕ,
      1 < (terms i).getD 0 0 ∧ 1 < (terms i).getD 1 0 ∧
      Nat.Coprime ((terms i).getD 0 0) ((terms i).getD 1 0) ∧
      (0 < OMA.S_oeis_a249943.next (terms i) ∧ OMA.S_oeis_a249943.next (terms i) ∉ terms i ∧
      Nat.gcd (OMA.S_oeis_a249943.next (terms i)) ((terms i).getD 0 0) = 1 ∧
      1 < Nat.gcd (OMA.S_oeis_a249943.next (terms i)) ((terms i).getD 1 0)) from (aux j).2.2.2
  intro i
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

private lemma coprime_even {i : ℕ} (he : 2 ∣ (terms i).getD 1 0) :
    Nat.Coprime 2 ((terms i).getD 0 0) := by
  cases i with
  | zero => decide
  | succ i =>
    have h : Nat.Coprime (OMA.S_oeis_a249943.next (terms i)) ((terms i).getD 0 0) :=
      (legal i).2.2.1
    rw [terms] at he ⊢
    exact Nat.Coprime.of_dvd_left he h.symm

private lemma two_gcd {x y : ℕ} (hx : 0 < x) (ex : 2 ∣ x) (ey : 2 ∣ y) :
    1 < Nat.gcd x y :=
  Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx) (Nat.dvd_gcd ex ey)

private lemma double (j p : ℕ) (hp : p.Prime) (he : 2 ∣ (terms j).getD 1 0)
    (hd : p ∣ OMA.S_oeis_a249943.next (terms j)) (fresh : ∀ z ∈ terms j, ¬ p ∣ z) :
    OMA.S_oeis_a249943.next (terms j) = 2 * p := by
  let l := terms j
  have hm : l.getD 0 0 ∈ l := by
    unfold l
    cases j with
    | zero => decide
    | succ i => rw [terms]; exact List.mem_cons_self
  have hb : l.getD 1 0 ∈ l := in_list j
  have c := hp.coprime_iff_not_dvd.mpr (fresh _ hm)
  have bd : OMA.S_oeis_a249943.next (terms j) ≤ 2 * p := by
    unfold OMA.S_oeis_a249943.next
    apply Nat.sInf_le
    have pos := Nat.mul_pos (by decide : 0 < 2) hp.pos
    exact ⟨pos, fun h => fresh _ h (dvd_mul_left p 2),
      (Nat.coprime_mul_iff_left.mpr ⟨coprime_even he,c⟩).gcd_eq_one,
      two_gcd pos (dvd_mul_right 2 p) he⟩
  apply bd.antisymm
  obtain ⟨r,hr⟩ := hd
  have hx := (legal j).1
  have hg := (legal j).2.2.2
  rw [hr] at hx hg ⊢
  have rpos : r ≠ 0 := by intro e; simp [e] at hx
  have rn : r ≠ 1 := by
    intro e
    rw [e,mul_one] at hg
    exact (ne_of_gt hg) (hp.coprime_iff_not_dvd.mpr (fresh _ hb)).gcd_eq_one
  rw [Nat.mul_comm 2]
  exact Nat.mul_le_mul_left p (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a249943_R2_H2_R1.H2 := by
  intro h1 h2 j p hp hlarge hd fresh m hm hmp hg
  have he := h1 j p hp hlarge hd fresh
  have hx := double j p hp he hd fresh
  obtain ⟨L,hL,hB,hW⟩ := h2 j p hlarge he hx
  have me : 2 ∣ m := by
    by_contra hn
    have pc := hp.coprime_iff_not_dvd.mpr
      (show ¬ p ∣ m from fun h => hmp.not_ge (Nat.le_of_dvd hm h))
    have tc := Nat.prime_two.coprime_iff_not_dvd.mpr hn
    rw [hx] at hg
    exact (ne_of_gt hg) (Nat.coprime_mul_iff_left.mpr ⟨tc,pc⟩).symm.gcd_eq_one
  obtain ⟨k,rfl⟩ := me
  by_contra miss
  suffices (L.map Nat.minFac).prod ≤ k by omega
  apply product_bound L hL k (by omega)
  intro a ha hka
  obtain ⟨i,hi,even,large,rfl⟩ := hW a ha
  have small : OMA.S_oeis_a249943.next (terms i) ≤ 2*k := by
    unfold OMA.S_oeis_a249943.next
    apply Nat.sInf_le
    exact ⟨hm,fun h => miss (earlier_mem hi h),
      (Nat.coprime_mul_iff_left.mpr ⟨coprime_even even,hka⟩).gcd_eq_one,
      two_gcd hm (dvd_mul_right 2 k) even⟩
  exact large.not_ge (small.trans hmp.le)

end
end OMA.R_oeis_a249943_R2_H2_R1_H2_R1
