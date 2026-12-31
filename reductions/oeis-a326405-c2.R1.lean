import OMAStatements.S_oeis_a326405_c2

-- Credit: @huynd2210
/- The two estimates below concern an explicit box of four polynomial
values. At scale X = 2^k the proposed lower and upper thresholds are
both X²/k⁴. The second sum can overcount a bad point. That is harmless
because a single surviving point suffices. -/
namespace OMA.R_oeis_a326405_c2_R1
open OMA.S_oeis_a326405_c2
open Finset hiding diag val

theorem coordinates (r c : ℕ) :
    row (val r c) = r ∧ col (val r c) = c := by
  have ht (d : ℕ) : 2 * (d * (d+1) / 2) = d * (d+1) := by
    have e : 2 ∣ d * (d+1) := by
      rcases Nat.even_or_odd d with ⟨k,h⟩|⟨k,h⟩
      · exact dvd_mul_of_dvd_left ⟨k,by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨k+1,by omega⟩ _
    omega
  have he : diag (val r c) = r+c := by
    unfold diag
    refine Nat.findGreatest_eq_iff.mpr ⟨?_,fun _ => ?_,?_⟩
    · unfold val
      have := ht (r+c)
      have hh : (r+c)*2 ≤ (r+c)*(r+c+1) := by
        by_cases e : r+c=0
        · simp [e]
        · exact Nat.mul_le_mul_left _ (by omega)
      omega
    · unfold val
      omega
    · intro d hd _
      unfold val
      have := ht (r+c)
      have := ht d
      have hh := Nat.mul_le_mul (show r+c+1 ≤ d by omega) (show r+c+2 ≤ d+1 by omega)
      rw [show (r+c+1)*(r+c+2)=(r+c)*(r+c+1)+2*(r+c+1) by ring] at hh
      omega
  unfold col row
  rw [he]
  unfold val
  omega

theorem notPrimeOfDvd {p u : ℕ} (h : p ∣ u) (hp : 1 < p) (hu : p < u) : ¬ u.Prime :=
  fun pr => (pr.eq_one_or_self_of_dvd p h).elim hp.ne' hu.ne

theorem four (r c : ℕ) (h : ¬ (val (r+1) (c+1)).Prime)
    (h00 : (val r c).Prime) (h01 : (val r (c+1)).Prime)
    (h02 : ¬ (val r (c+2)).Prime) (h10 : ¬ (val (r+1) c).Prime)
    (h12 : (val (r+1) (c+2)).Prime) (h20 : ¬ (val (r+2) c).Prime)
    (h21 : ¬ (val (r+2) (c+1)).Prime) (h22 : (val (r+2) (c+2)).Prime) :
    a (val (r+1) (c+1)) = 4 := by
  have tri (t : ℕ) : Icc t (t+2) = {t,t+1,t+2} := by
    ext x
    simp only [mem_Icc,mem_insert,mem_singleton]
    omega
  obtain ⟨hr,hc⟩ := coordinates (r+1) (c+1)
  unfold a
  rw [if_neg h,hr,hc,Nat.add_sub_cancel,Nat.add_sub_cancel,tri,tri]
  have grid : ({r,r+1,r+2} : Finset ℕ) ×ˢ ({c,c+1,c+2} : Finset ℕ) =
      {(r,c),(r,c+1),(r,c+2),(r+1,c),(r+1,c+1),(r+1,c+2),(r+2,c),(r+2,c+1),(r+2,c+2)} := by
    ext ⟨i,j⟩
    simp only [mem_product,mem_insert,mem_singleton,Prod.mk.injEq]
    simp only [or_and_right]
    simp only [and_or_left,or_assoc]
  rw [grid]
  simp [filter_insert,filter_singleton,h00,h01,h02,h10,h12,h20,h21,h22,h]


/-- Use diagonal 60*x+11. The center is 5 mod 30 and the four
possible primes occupy the NW, N, E and SE positions. -/
theorem cell (x y : ℕ) (hy : y < x)
    (pr : ∀ t ∈ ({1800*x^2+570*x+30*y+73, 1800*x^2+630*x+30*y+83,
        1800*x^2+750*x+30*y+107, 1800*x^2+810*x+30*y+121} : Finset ℕ), Nat.Prime t) :
    ∃ n > x, a n = 4 := by
  let r := 30*y+27
  let c := 60*x-30*y-18
  have add : r+c = 60*x+9 := by unfold r c; omega
  have e (i j : ℕ) :
      val (r+i) (c+j) = (60*x+9+i+j)*(60*x+9+i+j+1)/2+(30*y+27+i)+1 := by
    unfold val
    rw [show r+i+(c+j) = 60*x+9+i+j by omega]
  have middle : val (r+1) (c+1) = 1800*x^2+690*x+30*y+95 := by
    rw [e]
    ring_nf
    omega
  refine ⟨val (r+1) (c+1),by omega,?_⟩
  apply four
  · rw [middle]
    exact notPrimeOfDvd (p := 5) (by omega) (by omega) (by omega)
  · have eq := e 0 0
    simp only [Nat.add_zero] at eq
    rw [eq]
    convert pr (1800*x^2+570*x+30*y+73) (by simp) using 1
    ring_nf
    omega
  · have eq := e 0 1
    simp only [Nat.add_zero] at eq
    rw [eq]
    convert pr (1800*x^2+630*x+30*y+83) (by simp) using 1
    ring_nf
    omega
  · have eq := e 0 2
    simp only [Nat.add_zero] at eq
    rw [eq]
    ring_nf
    exact notPrimeOfDvd (p := 2) (by omega) (by omega) (by omega)
  · have eq := e 1 0
    simp only [Nat.add_zero] at eq
    rw [eq]
    ring_nf
    exact notPrimeOfDvd (p := 2) (by omega) (by omega) (by omega)
  · rw [e]
    convert pr (1800*x^2+750*x+30*y+107) (by simp) using 1
    ring_nf
    omega
  · have eq := e 2 0
    simp only [Nat.add_zero] at eq
    rw [eq]
    ring_nf
    exact notPrimeOfDvd (p := 2) (by omega) (by omega) (by omega)
  · rw [e]
    ring_nf
    exact notPrimeOfDvd (p := 2) (by omega) (by omega) (by omega)
  · rw [e]
    convert pr (1800*x^2+810*x+30*y+121) (by simp) using 1
    ring_nf
    omega


/-- If every prime factor exceeds X and the number is at most 10000 X²,
then for X ≥ 10000 a composite has precisely two prime factors with multiplicity. -/
theorem semiprime {t X : ℕ} (hX : 10000 ≤ X) (ht : 1 < t)
    (bound : t ≤ 10000 * X^2) (rough : X < t.minFac) (composite : ¬ t.Prime) :
    ∃ u ∈ Ioc X (10000*X), u.Prime ∧ (t/u).Prime ∧ u ∣ t := by
  have large {d : ℕ} (hd : d ∣ t) (hd' : 1 < d) : X < d :=
    rough.trans_le (Nat.minFac_le_of_dvd hd' hd)
  have hd := Nat.minFac_dvd t
  have hp := Nat.minFac_prime ht.ne'
  let v := t / t.minFac
  have he : t.minFac * v = t := Nat.mul_div_cancel' hd
  have hv : 1 < v := by
    by_contra! h
    by_cases hz : v = 0
    · rw [hz,mul_zero] at he
      omega
    · have ho := le_antisymm h (Nat.pos_of_ne_zero hz)
      rw [ho,mul_one] at he
      exact composite (he ▸ hp)
  have big := large (show v ∣ t from ⟨t.minFac,by rw [mul_comm,he]⟩) hv
  have upper : t.minFac ≤ 10000 * X := by
    by_contra! h
    have := Nat.mul_lt_mul_of_lt_of_lt h big
    nlinarith
  refine ⟨t.minFac,mem_Ioc.mpr ⟨rough,upper⟩,hp,?_,hd⟩
  change v.Prime
  by_contra bad
  have hm := Nat.minFac_prime hv.ne'
  have dd := Nat.minFac_dvd v
  obtain ⟨w,hw⟩ := dd
  have hw' : 1 < w := by
    by_contra! h
    interval_cases w
    · simp at hw; omega
    · rw [mul_one] at hw
      exact bad (by rwa [← hw] at hm)
  have dv : v ∣ t := ⟨t.minFac,by rw [mul_comm,he]⟩
  have h₁ := large ((Nat.minFac_dvd v).trans dv) hm.one_lt
  have h₂ := large (dvd_trans (show w ∣ v from ⟨v.minFac,by rw [mul_comm,← hw]⟩) dv) hw'
  have hv₂ : X^2 < v := by rw [hw, sq]; exact Nat.mul_lt_mul_of_lt_of_lt h₁ h₂
  have := Nat.mul_lt_mul_of_lt_of_lt (hX.trans_lt rough) hv₂
  omega


/-- Lower sieve estimate on arbitrarily large dyadic boxes. The two
parameters vary independently. Only primes up to the box width are sieved. -/
def H1 : Prop :=
  let S := fun z : ℕ × ℕ =>
    let x := z.1
    let y := z.2
    ({1800*x^2+570*x+30*y+73, 1800*x^2+630*x+30*y+83,
      1800*x^2+750*x+30*y+107, 1800*x^2+810*x+30*y+121} : Finset ℕ)
  ∀ B : ℕ, ∃ k ≥ B,
    let X := 2^k
    X^2 ≤ k^4 * (((Ico X (2*X)) ×ˢ range X).filter fun z =>
      ∀ t ∈ S z, X < t.minFac).card

/-- An upper sieve estimate for the exceptional factorizations.
Count a possible prime factor u separately. Its cofactor is also required
to be prime and the other three values have no small prime divisor. -/
def H2 : Prop :=
  let S := fun z : ℕ × ℕ =>
    let x := z.1
    let y := z.2
    ({1800*x^2+570*x+30*y+73, 1800*x^2+630*x+30*y+83,
      1800*x^2+750*x+30*y+107, 1800*x^2+810*x+30*y+121} : Finset ℕ)
  ∃ B : ℕ, ∀ k ≥ B,
    let X := 2^k
    k^4 * (∑ u ∈ Ioc X (10000*X), (((Ico X (2*X)) ×ˢ range X).filter fun z =>
      u.Prime ∧ ∃ t ∈ S z, u ∣ t ∧ (t/u).Prime ∧
        ∀ w ∈ S z, w ≠ t → X < w.minFac).card) < X^2


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326405_c2.main := by
  intro lower upper finite
  obtain ⟨M,hM⟩ := finite.bddAbove
  obtain ⟨B,hB⟩ := upper
  obtain ⟨k,hk,A⟩ := lower (B+M+10000)
  have D := hB k (by omega)
  let X := 2^k
  have huge : k < X := Nat.lt_two_pow_self
  have hX : 10000 ≤ X := by omega
  let S := fun z : ℕ × ℕ =>
    let x := z.1
    let y := z.2
    ({1800*x^2+570*x+30*y+73, 1800*x^2+630*x+30*y+83,
      1800*x^2+750*x+30*y+107, 1800*x^2+810*x+30*y+121} : Finset ℕ)
  let box := Ico X (2*X) ×ˢ range X
  let good := box.filter fun z => ∀ t ∈ S z, X < t.minFac
  let bad := fun u : ℕ => box.filter fun z =>
    u.Prime ∧ ∃ t ∈ S z, u ∣ t ∧ (t/u).Prime ∧ ∀ w ∈ S z, w ≠ t → X < w.minFac
  change X^2 ≤ k^4 * good.card at A
  change k^4 * (∑ u ∈ Ioc X (10000*X), (bad u).card) < X^2 at D
  have sub : good ⊆ (Ioc X (10000*X)).biUnion bad := by
    rintro ⟨x,y⟩ hz
    obtain ⟨hb,rough⟩ := mem_filter.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hb
    obtain ⟨hl,hu⟩ := mem_Ico.mp hx
    have yl := mem_range.mp hy
    by_cases pr : ∀ t ∈ S (x,y), Nat.Prime t
    · obtain ⟨n,hn,ha⟩ := cell x y (by omega) pr
      have := hM (show n ∈ {n : ℕ | 1 ≤ n ∧ a n = 4} from ⟨by omega,ha⟩)
      omega
    push Not at pr
    obtain ⟨t,ht,comp⟩ := pr
    have bound : 1 < t ∧ t ≤ 10000*X^2 := by
      have e : x^2 ≤ 4*X^2 := by nlinarith
      have f : X^2 ≥ 10000*X := by nlinarith
      have m := ht
      simp only [S,mem_insert,mem_singleton] at m
      omega
    obtain ⟨u,hu',hp,hq,hd⟩ := semiprime hX bound.1 bound.2 (rough t ht) comp
    exact mem_biUnion.mpr ⟨u,hu',mem_filter.mpr ⟨hb,hp,t,ht,hd,hq,fun w hw _ => rough w hw⟩⟩
  have count : good.card ≤ ∑ u ∈ Ioc X (10000*X), (bad u).card :=
    (card_le_card sub).trans card_biUnion_le
  exact D.not_ge (A.trans (Nat.mul_le_mul_left _ count))

end OMA.R_oeis_a326405_c2_R1
