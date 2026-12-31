import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open Real renaming eulerMascheroniConstant → γ
open _root_.Nat renaming Prime → Pr
open _root_.Nat renaming Coprime → O
open _root_.Nat renaming primeCounting → pc
open _root_.Nat renaming totient → φ
open Filter Finset Real
open scoped Classical BigOperators Topology Interval

noncomputable section
namespace H1AstraSquare63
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

private theorem inv_sq_step {b : ℝ} (hb : 1 ≤ b) :
    1/(b+1)^2 ≤ 1/b - 1/(b+1) := by
  have hb' : 0 < b := by linarith
  have hs : 0 < b+1 := by linarith
  rw [show 1/b - 1/(b+1) = 1/(b*(b+1)) by
    field_simp
    ring]
  exact one_div_le_one_div_of_le (mul_pos hb' hs) (by nlinarith)

theorem sum_inv_sq_le {k N : ℕ} (hk : 0 < k) :
    (∑ q ∈ Ioc k N, 1/(q : ℝ)^2) ≤ 1/(k : ℝ) := by
  by_cases h : k ≤ N
  · have hstrong : (∑ q ∈ Ioc k N, 1/(q : ℝ)^2) ≤ 1/(k : ℝ)-1/(N : ℝ) := by
      induction N, h using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [sum_Ioc_succ_top hb]
        push_cast
        have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (hk.trans_le hb)
        linarith [inv_sq_step hb']
    exact hstrong.trans (sub_le_self _ (by positivity))
  · have he : Ioc k N = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      h ((mem_Ioc.mp hq).1.le.trans (mem_Ioc.mp hq).2)
    rw [he, sum_empty]
    positivity

theorem primeFactors_card_le_of_cutoff {n : ℕ} {x η : ℝ}
    (hx : 1 < x) (hη : 0 < η) (hn : 0 < n) (hnx : (n : ℝ) ≤ x^2)
    (h : ∀ r ∈ n.primeFactors, x^η ≤ (r : ℝ)) :
    (n.primeFactors.card : ℝ) ≤ 2/η := by
  have hxpos : 0 ≤ x := by linarith
  have hp : (x^η)^n.primeFactors.card ≤ x^2 := calc
    _ = ∏ _ ∈ n.primeFactors, x^η := (prod_const _).symm
    _ ≤ ∏ r ∈ n.primeFactors, (r : ℝ) := prod_le_prod (fun _ _ => rpow_nonneg hxpos _) h
    _ ≤ (n : ℝ) := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
    _ ≤ _ := hnx
  have hleft : (x^η)^n.primeFactors.card = x^(η*(n.primeFactors.card : ℝ)) := by
    rw [← rpow_natCast, ← rpow_mul hxpos]
  rw [hleft, ← rpow_two] at hp
  exact (le_div_iff₀ hη).mpr (by
    linarith [(rpow_le_rpow_left_iff hx).mp hp])

def bad (y : ℝ) (a : ℕ × ℕ) : Prop :=
  ∃ r : ℕ, y < (r : ℝ) ∧ r^2 ∣ (a.2+2)/a.1

def residualSquares (x w z y : ℝ) (Q : Finset ℕ) : ℝ :=
  ∑ a ∈ (switchingShellPairs x w Q).filter (bad y),
    ((switchThirdPrimes ((a.2+2)/a.1) w z).card : ℝ)

private def squareMultipleUnion (N k : ℕ) : Finset ℕ :=
  (Ioc k N).biUnion (fun q => (Ioc 0 N).filter (fun n => q^2 ∣ n))

private theorem squareMultipleUnion_card_le {N k : ℕ} (hk : 0 < k) :
    ((squareMultipleUnion N k).card : ℝ) ≤ (N : ℝ)/k := by
  calc
    _ ≤ ∑ q ∈ Ioc k N, ((N / q^2 : ℕ) : ℝ) := by
      unfold squareMultipleUnion
      have h :
        ((Ioc k N).biUnion (fun q => (Ioc 0 N).filter (fun n => q^2 ∣ n))).card ≤
          ∑ q ∈ Ioc k N, ((Ioc 0 N).filter (fun n => q^2 ∣ n)).card := card_biUnion_le
      simp_rw [Nat.Ioc_filter_dvd_card_eq_div] at h
      exact_mod_cast h
    _ ≤ ∑ q ∈ Ioc k N, (N : ℝ) * (1/(q : ℝ)^2) := by
      apply sum_le_sum
      intro q hq
      have hp : 0 < (q : ℝ)^2 := sq_pos_of_pos (by
        exact_mod_cast (hk.trans (mem_Ioc.mp hq).1))
      rw [mul_one_div]
      apply (le_div_iff₀ hp).2
      exact_mod_cast (Nat.div_mul_le_self N (q^2))
    _ ≤ _ := by
      rw [← mul_sum, ← mul_one_div]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_le hk) (Nat.cast_nonneg _)

private theorem bad_card {x w y : ℝ} {d : ℕ} (hy : 1 ≤ y) :
    (((switchingShellPairs x w {d}).filter (bad y)).card : ℝ) ≤
      (((⌊2*x⌋₊+2)/d : ℕ) : ℝ)/(⌊y⌋₊ : ℝ) := by
  let N := (⌊2*x⌋₊+2)/d
  let M (a : ℕ × ℕ) := (a.2+2)/a.1
  let B := (switchingShellPairs x w {d}).filter (bad y)
  have data (a : ℕ × ℕ) (ha : a ∈ B) :
      a.1 = d ∧ M a * d = a.2+2 ∧ 0 < M a ∧ M a ≤ N := by
    obtain ⟨hA,hd,_⟩ := mem_filter.mp (mem_filter.mp ha).1
    obtain ⟨hd',hp⟩ := mem_product.mp hA
    have he := mem_singleton.mp hd'
    refine ⟨he,?_,?_,?_⟩
    · rw [← he]
      exact Nat.div_mul_cancel hd
    · exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.pos_of_dvd_of_pos hd (by omega))
    · dsimp only [M,N]
      rw [he]
      exact Nat.div_le_div_right (Nat.add_le_add_right (mem_Ioc.mp (mem_filter.mp hp).1).2 _)
  have hmap (a : ℕ × ℕ) (ha : a ∈ B) : M a ∈ squareMultipleUnion N ⌊y⌋₊ := by
    obtain ⟨_,_,hpos,hle⟩ := data a ha
    obtain ⟨r,hr,hdiv⟩ := (mem_filter.mp ha).2
    have hrn : ⌊y⌋₊ < r := (Nat.floor_lt (by linarith : 0 ≤ y)).mpr hr
    have hrm : r ≤ M a := Nat.le_of_dvd hpos (dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hdiv)
    exact mem_biUnion.mpr ⟨r,mem_Ioc.mpr ⟨hrn,hrm.trans hle⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,hle⟩,hdiv⟩⟩
  have hinj : Set.InjOn M (↑B : Set (ℕ × ℕ)) := by
    intro a ha b hb hab
    obtain ⟨ha₁,ha₂,_⟩ := data a ha
    obtain ⟨hb₁,hb₂,_⟩ := data b hb
    exact Prod.ext (ha₁.trans hb₁.symm) (Nat.add_right_cancel
      (ha₂.symm.trans ((congrArg (· * d) hab).trans hb₂)))
  refine (Nat.cast_le.mpr (card_le_card_of_injOn M hmap hinj)).trans ?_
  exact squareMultipleUnion_card_le (Nat.le_floor (by simpa only [Nat.cast_one] using hy))

private theorem third_card {x w z u : ℝ} (hx : 3 ≤ x) (hu : 0 < u) (hw : x^u ≤ w)
    {Q : Finset ℕ} {a : ℕ × ℕ} (ha : a ∈ switchingShellPairs x w Q) :
    ((switchThirdPrimes ((a.2+2)/a.1) w z).card : ℝ) ≤ 2/u := by
  obtain ⟨hA,hd,hs⟩ := mem_filter.mp ha
  obtain ⟨⟨hpx,hp2x⟩,hpp⟩ := (mem_shellPrimes (by linarith : 0 ≤ x)).mp (mem_product.mp hA).2
  have hp₂ : 2 < a.2 := by exact_mod_cast (show (2 : ℝ) < a.2 by linarith)
  let m := (a.2+2)/a.1
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (Nat.pos_of_dvd_of_pos hd (by omega))
  have hmd : m ∣ a.2+2 := ⟨a.1,(Nat.div_mul_cancel hd).symm⟩
  have hod : ¬ 2 ∣ m := fun h => not_two_dvd_shift hpp hp₂ (h.trans hmd)
  have hnx : (m : ℝ) ≤ x^2 := by
    refine (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans ?_
    push_cast
    nlinarith only [hp2x,hx,mul_le_mul_of_nonneg_right hx (by linarith : 0 ≤ x)]
  have hsub : switchThirdPrimes m w z ⊆ m.primeFactors := by
    intro r hr
    rw [switchThirdPrimes,mem_erase,mem_erase] at hr
    obtain ⟨hR,hrd⟩ := mem_filter.mp hr.2.2
    exact Nat.mem_primeFactors.mpr ⟨(mem_switchingPrimes.mp hR).1,hrd,hm.ne'⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans
    (primeFactors_card_le_of_cutoff (by linarith) hu hm hnx
      (fun r hr => hw.trans (primeFactors_ge_of_oddSieve hod hs r hr)))

theorem residualSquares_bound {x w z y u : ℝ} {d : ℕ} (hx : 3 ≤ x) (hu : 0 < u)
    (hw : x^u ≤ w) (hy : 1 ≤ y) (hd : 0 < d) :
    residualSquares x w z y {d} ≤ (2/u)*(3*x/(⌊y⌋₊ : ℝ))*(1/(d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hN : (((⌊2*x⌋₊+2)/d : ℕ) : ℝ) ≤ 3*x/(d : ℝ) := by
    apply (le_div_iff₀ hd').mpr
    refine (show (((⌊2*x⌋₊+2)/d : ℕ) : ℝ)*d ≤ ((⌊2*x⌋₊+2 : ℕ) : ℝ)
      by exact_mod_cast Nat.div_mul_le_self (⌊2*x⌋₊+2) d).trans ?_
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ 2*x)]
  unfold residualSquares
  refine (sum_le_sum (fun a ha => third_card (z := z) hx hu hw (mem_filter.mp ha).1)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((bad_card hy).trans
    (div_le_div_of_nonneg_right hN (Nat.cast_nonneg _))) (by positivity : 0 ≤ 2/u)).trans_eq ?_
  ring


private def raw (x w z y:ℝ) (n:ℕ) : ℝ :=
  ∑ p ∈ (shellPrimes x).filter (fun p=>n∣p+2), let m:=(p+2)/n
    if m.Coprime ((oddSievePrimes w).prod id) ∧ (∃r:ℕ,y<(r:ℝ)∧r^2∣m)
    then ((((switchingPrimes w z).filter (fun q=>q∣m)).card-2:ℕ):ℝ) else 0

private theorem raw_eq (x w z y:ℝ) (n:ℕ) :
    raw x w z y n = residualSquares x w z y {n} := by
  classical
  have flatten (X : Finset (ℕ × ℕ)) (P Q : ℕ × ℕ → Prop) [DecidablePred P] [DecidablePred Q] (v : ℕ × ℕ → ℝ) :
      (∑ a ∈ (X.filter P).filter Q, v a) =
        ∑ a ∈ X, if P a then (if Q a then v a else 0) else 0 := by
    rw [Finset.sum_filter, Finset.sum_filter]
  unfold raw residualSquares switchingShellPairs
  rw [flatten, Finset.sum_product]
  simp only [Finset.sum_filter,Finset.sum_singleton,switchThirdPrimes_card,switchingMarks,bad]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hd : n ∣ p+2 <;> by_cases hc : ((p+2)/n).Coprime ((oddSievePrimes w).prod id) <;>
    by_cases he : ∃ r : ℕ, y < (r:ℝ) ∧ r^2 ∣ (p+2)/n <;>
      simp only [hd,hc,he,and_self,true_and,and_true,false_and,and_false,not_true_eq_false,
        not_false_eq_true,if_true,if_false,ite_self]

theorem uniform (u:ℝ) (hu:0<u) (δ:ℝ) (hδ:0<δ) :
    ∀ᶠ x:ℝ in atTop, ∀ w z:ℝ,x^u≤w→∀ n:ℕ,
      raw x w z (x^(u/2)) n ≤ (δ*(x/(log x)^2))*(1/(n:ℝ)) := by
  have hs : Tendsto (fun x : ℝ => (12/u)*(log x)^2/x^(u/2)) atTop (𝓝 0) := by
    simpa [Real.rpow_two,mul_div_assoc] using
      ((isLittleO_log_rpow_rpow_atTop 2 (half_pos hu)).tendsto_div_nhds_zero).const_mul (12/u)
  filter_upwards [eventually_ge_atTop (3:ℝ),hs.eventually_lt_const hδ,
    (tendsto_rpow_atTop (half_pos hu)).eventually_ge_atTop 2] with x hx he hy
  intro w z hw n
  by_cases hn : n=0
  · subst n
    simp [raw]
  have hp:0<n := Nat.pos_of_ne_zero hn
  have hxp:0<x := by linarith
  have hlog:0<log x := log_pos (by linarith)
  have hf : x^(u/2)/2≤(⌊x^(u/2)⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (x^(u/2))]
  have hc : 0≤x/(log x)^2 := div_nonneg hxp.le (sq_nonneg _)
  have hbase : (2/u)*(3*x/(⌊x^(u/2)⌋₊:ℝ)) ≤ δ*(x/(log x)^2) := calc
    _ ≤ (2/u)*(3*x/(x^(u/2)/2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by linarith) hf) (by positivity)
    _ = ((12/u)*(log x)^2/x^(u/2))*(x/(log x)^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he.le hc
  exact (raw_eq _ _ _ _ _).le.trans
    ((residualSquares_bound hx hu hw (by linarith : 1≤x^(u/2)) hp).trans
      (mul_le_mul_of_nonneg_right hbase (by positivity)))

end H1AstraSquare63
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  exact H1AstraSquare63.uniform
end
