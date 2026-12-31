import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib
open Real renaming eulerMascheroniConstant → γ
open Real renaming log → ℓ
open Real renaming exp → ξ
open _root_.Nat renaming Prime → Pr
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeCounting → pc
open _root_.Nat renaming totient → φ
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

noncomputable section
namespace H1AstraGood67
noncomputable def oddSievePrimes (z : ℝ) : Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)

theorem mem_oddSievePrimes {z : ℝ} {p : ℕ} :
    p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z := by
  constructor
  · exact fun hp => (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)), hp⟩

theorem mem_shell_interval {x : ℝ} {n : ℕ} (hx : 0 ≤ x) :
    n ∈ Ioc ⌊x⌋₊ ⌊2*x⌋₊ ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ 2*x := by
  rw [mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by linarith)]

def shellPrimes (x : ℝ) : Finset ℕ :=
  (Ioc ⌊x⌋₊ ⌊2*x⌋₊).filter Nat.Prime

theorem mem_shellPrimes {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ shellPrimes x ↔ (x < (p : ℝ) ∧ (p : ℝ) ≤ 2*x) ∧ p.Prime := by
  rw [shellPrimes, mem_filter, mem_shell_interval hx]

theorem not_two_dvd_shift {p : ℕ} (hp : p.Prime) (h : 2 < p) :
    ¬2 ∣ p+2 := by
  have hod := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hod
  rintro ⟨j, hj⟩
  omega

def switchingPrimes (w z : ℝ) : Finset ℕ :=
  oddSievePrimes z \ oddSievePrimes w

theorem mem_switchingPrimes {r : ℕ} {w z : ℝ} :
    r ∈ switchingPrimes w z ↔ r.Prime ∧ 2 < r ∧ w ≤ (r : ℝ) ∧ (r : ℝ) < z := by
  rw [switchingPrimes, Finset.mem_sdiff]
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨hp, h₂, hz⟩ := mem_oddSievePrimes.mp h
    exact ⟨hp, h₂, le_of_not_gt (fun hw => hn (mem_oddSievePrimes.mpr ⟨hp, h₂, hw⟩)), hz⟩
  · rintro ⟨hp, h₂, hw, hz⟩
    exact ⟨mem_oddSievePrimes.mpr ⟨hp, h₂, hz⟩, fun h => hw.not_gt (mem_oddSievePrimes.mp h).2.2⟩

def switchingMarks (m : ℕ) (w z : ℝ) : Finset ℕ :=
  (switchingPrimes w z).filter (· ∣ m)

private def leastPrime (S : Finset ℕ) : ℕ :=
  if h : S.Nonempty then S.min' h else 1

private theorem leastPrime_mem {S : Finset ℕ} (h : S.Nonempty) : leastPrime S ∈ S := by
  rw [leastPrime, dif_pos h]
  exact min'_mem S h

private theorem leastPrime_le {S : Finset ℕ} {q : ℕ} (hq : q ∈ S) : leastPrime S ≤ q := by
  rw [leastPrime, dif_pos ⟨q, hq⟩]
  exact min'_le S q hq

def switchFirst (m : ℕ) (w z : ℝ) : ℕ :=
  leastPrime (switchingMarks m w z)

def switchSecond (m : ℕ) (w z : ℝ) : ℕ :=
  leastPrime ((switchingMarks m w z).erase (switchFirst m w z))

def switchThirdPrimes (m : ℕ) (w z : ℝ) : Finset ℕ :=
  ((switchingMarks m w z).erase (switchFirst m w z)).erase (switchSecond m w z)

theorem switchThirdPrimes_card (m : ℕ) (w z : ℝ) :
    (switchThirdPrimes m w z).card = (switchingMarks m w z).card-2 := by
  let S := switchingMarks m w z
  by_cases h : S.Nonempty
  · have hf : switchFirst m w z ∈ S := leastPrime_mem h
    let T := S.erase (switchFirst m w z)
    have hT : T.card = S.card-1 := card_erase_of_mem hf
    by_cases h₂ : T.Nonempty
    · have hs : switchSecond m w z ∈ T := leastPrime_mem h₂
      change (T.erase _).card = _
      rw [card_erase_of_mem hs, hT, Nat.sub_sub]
    · have hT₀ : T = ∅ := not_nonempty_iff_eq_empty.mp h₂
      change (T.erase _).card = S.card-2
      rw [hT₀] at hT ⊢
      simp only [card_empty, erase_empty] at hT ⊢
      omega
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp h
    change ((S.erase _).erase _).card = S.card-2
    simp [he]

theorem switching_factorization {m c : ℕ} {w z : ℝ}
    (hm : 0 < m) (hw : 3 ≤ w)
    (hrough : ∀ p ∈ m.primeFactors, w ≤ (p : ℝ))
    (hsquare : ∀ p : ℕ, p.Prime → w ≤ (p : ℝ) → ¬ p^2 ∣ m)
    (hc : c ∈ switchThirdPrimes m w z) :
    let a := switchFirst m w z
    let b := switchSecond m w z
    let n := m/(a*b*c)
    a ∈ switchingPrimes w z ∧ b ∈ switchingPrimes w z ∧ c ∈ switchingPrimes w z ∧
      a < b ∧ b < c ∧ 0 < n ∧ n ≤ m ∧ a*b*c*n = m ∧ ∀ p ∈ n.primeFactors, b ≤ p := by
  dsimp only
  let S := switchingMarks m w z
  let a := switchFirst m w z
  let T := S.erase a
  let b := switchSecond m w z
  let d := a*b*c
  let n := m/d
  change c ∈ T.erase b at hc
  obtain ⟨hcb, hcT⟩ := mem_erase.mp hc
  have hbT : b ∈ T := leastPrime_mem ⟨c, hcT⟩
  obtain ⟨hba, hbS⟩ := mem_erase.mp hbT
  have haS : a ∈ S := leastPrime_mem ⟨b, hbS⟩
  have hcS : c ∈ S := (mem_erase.mp hcT).2
  have hab : a < b := lt_of_le_of_ne (leastPrime_le hbS) hba.symm
  have hbc : b < c := lt_of_le_of_ne (leastPrime_le hcT) hcb.symm
  obtain ⟨har, had⟩ := mem_filter.mp haS
  obtain ⟨hbr, hbd⟩ := mem_filter.mp hbS
  obtain ⟨hcr, hcd⟩ := mem_filter.mp hcS
  have hap := (mem_switchingPrimes.mp har).1
  have hbp := (mem_switchingPrimes.mp hbr).1
  have hcp := (mem_switchingPrimes.mp hcr).1
  have hAB : (a*b) ∣ m := ((Nat.coprime_primes hap hbp).mpr hab.ne).mul_dvd_of_dvd_of_dvd had hbd
  have hC : (a*b).Coprime c :=
    ((Nat.coprime_primes hap hcp).mpr (hab.trans hbc).ne).mul_left
      ((Nat.coprime_primes hbp hcp).mpr hbc.ne)
  have hd : d ∣ m := hC.mul_dvd_of_dvd_of_dvd hAB hcd
  have hdpos : 0 < d := mul_pos (mul_pos hap.pos hbp.pos) hcp.pos
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd hm hd) hdpos
  have hprod : d*n = m := by rw [mul_comm]; exact Nat.div_mul_cancel hd
  change a ∈ _ ∧ b ∈ _ ∧ c ∈ _ ∧ a < b ∧ b < c ∧ 0 < n ∧ n ≤ m ∧
    d*n = m ∧ ∀ p ∈ n.primeFactors, b ≤ p
  refine ⟨har, hbr, hcr, hab, hbc, hn, Nat.div_le_self _ _, hprod, ?_⟩
  intro p hp
  obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
  have hpm : p ∣ m := by
    rw [← hprod]
    exact hpn.trans (dvd_mul_left n d)
  have hpw := hrough p (Nat.mem_primeFactors.mpr ⟨hpp, hpm, hm.ne'⟩)
  by_contra! h
  have hp₂ : 2 < p := by
    exact_mod_cast (show (2 : ℝ) < p by linarith)
  have hpz : (p : ℝ) < z :=
    (by exact_mod_cast h : (p : ℝ) < b).trans (mem_switchingPrimes.mp hbr).2.2.2
  have hpS : p ∈ S := mem_filter.mpr ⟨mem_switchingPrimes.mpr ⟨hpp, hp₂, hpw, hpz⟩, hpm⟩
  have hpa : p ≠ a := by
    intro hpa
    have hpd : p ∣ d := by
      rw [hpa]
      exact (dvd_mul_right a b).trans (dvd_mul_right (a*b) c)
    exact hsquare p hpp hpw (by rw [pow_two, ← hprod]; exact Nat.mul_dvd_mul hpd hpn)
  exact (not_le_of_gt h) (leastPrime_le (mem_erase.mpr ⟨hpa, hpS⟩))

private theorem coprime_oddSieve_iff {n : ℕ} {w : ℝ} :
    n.Coprime ((oddSievePrimes w).prod id) ↔ ∀ r ∈ oddSievePrimes w, ¬ r ∣ n := by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h r hr
    exact (mem_oddSievePrimes.mp hr).1.coprime_iff_not_dvd.mp (h r hr).symm
  · intro h r hr
    exact ((mem_oddSievePrimes.mp hr).1.coprime_iff_not_dvd.mpr (h r hr)).symm

theorem primeFactors_ge_of_oddSieve {m : ℕ} {w : ℝ} (hodd : ¬ 2 ∣ m)
    (hs : m.Coprime ((oddSievePrimes w).prod id)) :
    ∀ r ∈ m.primeFactors, w ≤ (r : ℝ) := by
  intro r hr
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hr
  have hne : r ≠ 2 := fun he => hodd (he ▸ hd)
  have h₂ : 2 < r := lt_of_le_of_ne hp.two_le hne.symm
  exact le_of_not_gt (fun hw => coprime_oddSieve_iff.mp hs r
    (mem_oddSievePrimes.mpr ⟨hp, h₂, hw⟩) hd)

def switchingShellPairs (x z : ℝ) (Q : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Q ×ˢ shellPrimes x).filter (fun a =>
    a.1 ∣ a.2+2 ∧ ((a.2+2)/a.1).Coprime ((oddSievePrimes z).prod id))

abbrev SwitchedTuple := ℕ × ℕ × ℕ × ℕ × ℕ

def switchedProduct : SwitchedTuple → ℕ
  | (q, r₁, r₂, r₃, n) => q*(r₁*r₂*r₃*n)

def switchedShift (a : SwitchedTuple) : ℕ := switchedProduct a-2

private def switchedShellWith (x w z : ℝ) (Q : Finset ℕ) (keep : ℕ → Prop)
    [DecidablePred keep] : Finset SwitchedTuple :=
  let R := switchingPrimes w z
  (Q ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ Icc 1 (⌊2*x⌋₊+2))))).filter (fun a =>
    let (_, r₁, r₂, r₃, n) := a
    r₁ < r₂ ∧ r₂ < r₃ ∧
      (∀ p ∈ n.primeFactors, r₂ ≤ p) ∧ keep (switchedShift a))

def switchedShellTuples (x w z : ℝ) (Q : Finset ℕ) : Finset SwitchedTuple :=
  switchedShellWith x w z Q (fun p => p ∈ shellPrimes x)

def bad (y : ℝ) (a : ℕ × ℕ) : Prop :=
  ∃ r : ℕ, y < (r : ℝ) ∧ r^2 ∣ (a.2+2)/a.1

private theorem good_switching_excess_le {x w z y : ℝ}
    (hx : 2 ≤ x) (hw : 3 ≤ w) (hyw : y < w) (Q : Finset ℕ) :
    (∑ a ∈ (switchingShellPairs x w Q).filter (fun a => ¬ bad y a),
      ((switchThirdPrimes ((a.2+2)/a.1) w z).card : ℝ)) ≤
        ((switchedShellTuples x w z Q).card : ℝ) := by
  classical
  let G := (switchingShellPairs x w Q).filter (fun a => ¬ bad y a)
  let R := switchingPrimes w z
  let J (a : ℕ × ℕ) := switchThirdPrimes ((a.2+2)/a.1) w z
  let I := G.sigma J
  let f (a : (Σ _ : ℕ × ℕ, ℕ)) : ℕ × ℕ × ℕ × ℕ × ℕ :=
    let m := (a.1.2+2)/a.1.1
    let r₁ := switchFirst m w z
    let r₂ := switchSecond m w z
    (a.1.1, r₁, r₂, a.2, m/(r₁*r₂*a.2))
  have data (a : (Σ _ : ℕ × ℕ, ℕ)) (ha : a ∈ I) :
      f a ∈ switchedShellTuples x w z Q ∧ switchedShift (f a) = a.1.2 := by
    obtain ⟨haG, haJ⟩ := mem_sigma.mp ha
    obtain ⟨haW, hgood⟩ := mem_filter.mp haG
    obtain ⟨haP, hdiv, hs⟩ := mem_filter.mp haW
    obtain ⟨hqQ, hpP⟩ := mem_product.mp haP
    let p := a.1.2
    let q := a.1.1
    let m := (p+2)/q
    have hshift : q*m = p+2 := by rw [mul_comm]; exact Nat.div_mul_cancel hdiv
    have hq : 0 < q := Nat.pos_of_dvd_of_pos hdiv (by omega)
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < p+2) hdiv) hq
    have hmdvd : m ∣ p+2 := ⟨q, by rw [mul_comm]; exact hshift.symm⟩
    have hx₀ : 0 ≤ x := by linarith
    obtain ⟨⟨hpx, _⟩, hpp⟩ := (mem_shellPrimes hx₀).mp hpP
    have hp₂ : 2 < p := by exact_mod_cast (hx.trans_lt hpx)
    have hod : ¬ 2 ∣ m := fun h => not_two_dvd_shift hpp hp₂ (h.trans hmdvd)
    have hnosq (r : ℕ) (_ : r.Prime) (hrw : w ≤ (r : ℝ)) : ¬ r^2 ∣ m := by
      intro d
      exact hgood ⟨r, hyw.trans_le hrw, d⟩
    obtain ⟨h₁, h₂, h₃, h₁₂, h₂₃, hn, hnm, hprod, hrough⟩ :=
      switching_factorization hm hw (primeFactors_ge_of_oddSieve hod hs) hnosq haJ
    have he : switchedShift (f a) = p := by
      change q*(switchFirst m w z*switchSecond m w z*a.2*
        (m/(switchFirst m w z*switchSecond m w z*a.2)))-2 = p
      rw [hprod, hshift]
      omega
    refine ⟨?_, he⟩
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨hqQ, mem_product.mpr ⟨h₁, mem_product.mpr ⟨h₂,
      mem_product.mpr ⟨h₃, mem_Icc.mpr ⟨hn, hnm.trans ?_⟩⟩⟩⟩⟩, ?_⟩
    · exact (Nat.div_le_self _ _).trans
        (Nat.add_le_add_right (mem_Ioc.mp (mem_filter.mp hpP).1).2 _)
    · refine ⟨h₁₂, h₂₃, hrough, ?_⟩
      change switchedShift (f a) ∈ shellPrimes x
      rwa [he]
  have hinj : Set.InjOn f (↑I : Set (Σ _ : ℕ × ℕ, ℕ)) := by
    intro a ha b hb he
    have hq : a.1.1 = b.1.1 := congrArg (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => t.1) he
    have hp : a.1.2 = b.1.2 := (data a (mem_coe.mp ha)).2.symm.trans
      ((congrArg switchedShift he).trans (data b (mem_coe.mp hb)).2)
    have hr : a.2 = b.2 := congrArg (fun t => t.2.2.2.1) he
    rcases a with ⟨⟨qa, pa⟩, ra⟩
    rcases b with ⟨⟨qb, pb⟩, rb⟩
    dsimp only at hq hp hr
    subst qb
    subst pb
    subst rb
    rfl
  have hh := card_le_card_of_injOn f (fun a ha => (data a (mem_coe.mp ha)).1) hinj
  change I.card ≤ _ at hh
  rw [card_sigma] at hh
  exact_mod_cast hh


private def raw (x w z y:ℝ)(n:ℕ):ℝ :=
  ∑p∈(shellPrimes x).filter (fun p=>n∣p+2), let m:=(p+2)/n
    if m.Coprime ((oddSievePrimes w).prod id)∧¬(∃r:ℕ,y<(r:ℝ)∧r^2∣m)
    then ((((switchingPrimes w z).filter fun q=>q∣m).card-2:ℕ):ℝ) else 0

private theorem raw_eq (x w z y:ℝ)(n:ℕ) :
    raw x w z y n=∑a∈(switchingShellPairs x w {n}).filter (fun a=>¬bad y a),
          ((switchThirdPrimes ((a.2+2)/a.1) w z).card:ℝ) := by
  classical
  have flatten (X : Finset (ℕ × ℕ)) (P Q : ℕ × ℕ → Prop) [DecidablePred P] [DecidablePred Q] (v : ℕ × ℕ → ℝ) :
      (∑ a ∈ (X.filter P).filter Q, v a) =
        ∑ a ∈ X, if P a then (if Q a then v a else 0) else 0 := by
    rw [Finset.sum_filter, Finset.sum_filter]
  unfold raw switchingShellPairs
  rw [flatten, Finset.sum_product]
  simp only [Finset.sum_filter,Finset.sum_singleton,switchThirdPrimes_card,switchingMarks,bad]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hd : n ∣ p+2 <;> by_cases hc : ((p+2)/n).Coprime ((oddSievePrimes w).prod id) <;>
    by_cases he : ∃ r : ℕ, y < (r:ℝ) ∧ r^2 ∣ (p+2)/n <;>
      simp only [hd,hc,he,and_self,true_and,and_true,false_and,and_false,not_true_eq_false,
        not_false_eq_true,if_true,if_false,ite_self]

theorem bound (x w z y:ℝ)(hx:2≤x)(hw:3≤w)(hy:y<w)(n:ℕ) :
    raw x w z y n≤((switchedShellTuples x w z {n}).card:ℝ) :=
  (raw_eq x w z y n).le.trans (good_switching_excess_le hx hw hy {n})
end H1AstraGood67

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  exact H1AstraGood67.bound
end
