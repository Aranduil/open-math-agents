import OMAReductions.R_OeisA67720_prime_add_one_of_a_R1_H1_R1_H2_R1_H2_R1

-- Step OeisA67720.prime_add_one_of_a.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA67720.prime_add_one_of_a.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ k : ℕ, 602 < k → k ≤ 1204 → Odd k →     (k ^ 2 + 1).totient = k * (k + 1).totient →     (∀ p d : ℕ, p.Prime → k = p * d → p ≤ d ^ 2) →     ¬ (k ^ 2 + 1).Prime →     (∀ p q : ℕ, p.Prime → q.Prime → k ^ 2 + 1 ≠ p * q) →     16 ∣ (k + 1).totient →     (∀ p : ℕ, p.Prime → k + 1 ≠ 2 * p ∧ k + 1 ≠ 4 * p ∧ k + 1 ≠ 8 * p) → False
-- Source: https://lefttosolve.com/r/175530#proofs/OeisA67720.prime_add_one_of_a.R1.H1.R1.H2.R1.H1.lean
-- Credit: @BAIPIAOKER (OddTotient), @LDJAI (reduction R1)
-- 先行証明のうち、今回の奇数 k = 2i+1 に必要な6区間を用いる。

namespace OddTotient

private theorem factor_estimate {p d a b : ℕ} (hp : Nat.Prime p)
    (hodd : Odd p) (hd : Odd d) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he : d^2*p = a*b*p + (a+b)) : 3*p ≤ d^2 + 8 := by
  wlog hab : a ≤ b generalizing a b
  · apply this hb ha _ (by omega)
    nlinarith only [he]
  have hdiv : p ∣ a+b := by
    apply (Nat.dvd_add_iff_right (dvd_mul_left p (a*b))).mpr
    rw [← he]
    exact dvd_mul_left _ _
  obtain ⟨c,hc⟩ := hdiv
  have hc1 : 1 ≤ c := by
    by_contra! h
    rw [show c = 0 by omega, mul_zero] at hc
    omega
  have hs : d^2 = a*b+c := by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    nlinarith only [he,hc]
  have hpab : p ≤ a+b := hc.symm ▸ Nat.le_mul_of_pos_right p hc1
  have hmod : d^2 % 4 = 1 ∧ p % 2 = 1 := by
    obtain ⟨x,hx⟩ := hd
    obtain ⟨y,hy⟩ := hodd
    have : d^2 = 4*(x*x+x)+1 := by rw [hx]; ring
    omega
  by_cases h1 : a = 1
  · rw [h1, one_mul] at hs
    rw [h1] at hc
    by_cases h : c = 1
    · rw [h, mul_one] at hc
      rw [h] at hs
      have heq : p = d*d := by rw [← sq]; omega
      have hdp : p ∣ d := (hp.dvd_mul.mp (show p ∣ d*d by rw [← heq])).elim id id
      have hpd := Nat.le_of_dvd (by rw [Nat.odd_iff] at hd; omega : 0 < d) hdp
      nlinarith only [heq,hpd,hp.two_le]
    by_cases h2 : c = 2
    · rw [h2, mul_two] at hc
      omega
    have : p * 3 ≤ p * c := Nat.mul_le_mul_left p (by omega)
    omega
  by_cases h2 : a = 2
  · rw [h2] at hs hc
    by_cases h : c = 1
    · rw [h, mul_one] at hc
      omega
    have : p * 2 ≤ p * c := Nat.mul_le_mul_left p (by omega)
    omega
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ a)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ b)
  nlinarith only [hs,hpab,hc1,Nat.zero_le (u*v)]

-- The factor extraction through heq follows @LDJAI's A067720 reduction R1.
/-- A prime dividing a totient without dividing its argument occurs in a prime divisor minus one. -/
private theorem exists_prime_factor_one_mod {p N : ℕ} (hp : Nat.Prime p) (hN : ¬ p ∣ N)
    (hφ : p ∣ N.totient) : ∃ q, Nat.Prime q ∧ q ∣ N ∧ p ∣ (q - 1) := by
  have hprod := dvd_mul_of_dvd_left hφ (∏ q ∈ N.primeFactors, q)
  rw [Nat.totient_mul_prod_primeFactors] at hprod
  have hf := (hp.dvd_mul.mp hprod).resolve_left hN
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hf
  exact ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq, hpq⟩

private theorem factor_bound {p d : ℕ} (hp : Nat.Prime p) (hodd : Odd (p*d))
    (hφ : p ∣ ((p * d)^2 + 1).totient) (hcomp : ¬ Nat.Prime ((p * d)^2 + 1)) : 3*p ≤ d^2+8 := by
  have hpd : p ∣ (p * d)^2 := dvd_pow (dvd_mul_right p d) (by decide)
  have hn : ¬ p ∣ (p * d)^2 + 1 := by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpd).mpr h)
  obtain ⟨q, hq, ⟨t, ht⟩, hqp⟩ := exists_prime_factor_one_mod hp hn hφ
  obtain ⟨a, ha⟩ := hqp
  have hqval : q = p*a+1 := by have := hq.two_le; omega
  have ht2 : 2 ≤ t := by
    by_contra! hsmall
    interval_cases t <;> simp_all
  have hφmod : (p * d)^2 + 1 ≡ 1 [MOD p] := by simpa using hpd.modEq_zero_nat.add_right 1
  have hqmod : q ≡ 1 [MOD p] := by rw [hqval]; exact Nat.ModEq.modulus_mul_add
  have htmod : 1 ≡ t [MOD p] := by
    rw [ht] at hφmod
    exact hφmod.symm.trans (by simpa using hqmod.mul_right t)
  obtain ⟨b, hb⟩ := htmod.dvd'
  have htval : t = p*b+1 := by omega
  have ha1 : 1 ≤ a := by
    by_contra! hall
    have : a = 0 := by omega
    simp_all
  have hb1 : 1 ≤ b := by
    by_contra! hall
    have : b = 0 := by omega
    simp_all
  have heq : d^2*p = a*b*p + (a+b) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [hqval,htval] at ht
    nlinarith only [ht]
  obtain ⟨hop, hod⟩ := Nat.odd_mul.mp hodd
  exact factor_estimate hp hop hod ha1 hb1 heq

private theorem prime_test {p : ℕ} (hlt : 1 < p)
    (hg : p.gcd (Nat.factorial p.sqrt) = 1) : p.Prime := by
  by_contra h
  have hm : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hle : p.minFac ≤ p.sqrt := Nat.le_sqrt.mpr (by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) h)
  exact hm.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial hm.pos hle))

private def phi : List ℕ → ℕ → ℕ
  | [], n => if n = 1 then 1 else 0
  | p :: ps, n =>
    if 1 < p ∧ Nat.gcd p (Nat.factorial p.sqrt) = 1 ∧ p ∣ n then
      (if p ∣ n / p then p else p - 1) * phi ps (n / p)
    else 0

private theorem phi_eq (ps : List ℕ) (n : ℕ) (h : phi ps n ≠ 0) : phi ps n = n.totient := by
  induction ps generalizing n with
  | nil =>
    simp only [phi] at h ⊢
    split at h <;> simp_all
  | cons p ps ih =>
    rw [phi] at h ⊢
    split at h
    · rename_i hc
      rw [if_pos hc]
      have hp := prime_test hc.1 hc.2.1
      have hrec : phi ps (n / p) ≠ 0 := right_ne_zero_of_mul h
      rw [ih _ hrec]
      conv_rhs => rw [← Nat.mul_div_cancel' hc.2.2]
      split
      · exact (Nat.totient_mul_of_prime_of_dvd hp ‹_›).symm
      · exact (Nat.totient_mul_of_prime_of_not_dvd hp ‹_›).symm
    · contradiction

private def valid (k : ℕ) (row : List ℕ) : Bool :=
  match row with
  | [p] => decide (1 < p ∧ Nat.gcd p (Nat.factorial p.sqrt) = 1 ∧ p ∣ k ∧
      (k / p)^2 + 8 < 3*p)
  | ps => decide (¬ k ∣ phi ps (k^2 + 1))

private theorem valid_sound {k : ℕ} (hk : 1 < k) (ho : Odd k) (row : List ℕ)
    (h : valid k row = true) : ¬ k ∣ (k^2 + 1).totient := by
  intro hd
  have hf (ps : List ℕ) (hv : decide (¬ k ∣ phi ps (k^2 + 1)) = true) : False := by
    have hnd := of_decide_eq_true hv
    have hn : phi ps (k^2 + 1) ≠ 0 := fun e => hnd (e.symm ▸ dvd_zero _)
    rw [phi_eq ps _ hn] at hnd
    exact hnd hd
  match row with
  | [] => exact hf [] h
  | p :: q :: ps => exact hf (p :: q :: ps) h
  | [p] =>
    simp only [valid, decide_eq_true_eq] at h
    obtain ⟨hlt,hg,hp,hbad⟩ := h
    have hcomp : ¬ (k^2 + 1).Prime := by
      intro he
      have ho2 : Odd (k^2) := ho.pow
      rw [Nat.odd_iff] at ho2
      rcases he.eq_two_or_odd' with e|e
      · nlinarith
      · rw [Nat.odd_iff] at e
        omega
    have hd' := dvd_trans hp hd
    rw [← Nat.mul_div_cancel' hp] at hcomp hd' ho
    exact Nat.not_le.mpr hbad (factor_bound (prime_test hlt hg) ho hd' hcomp)

private def Covers (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → 0 < i → ¬ (2*i+1) ∣ ((2*i+1)^2+1).totient

private def check (b : ℕ) : List (List ℕ) → ℕ → Bool
  | [], a => a == b
  | r :: rs, a => valid (2*a+1) r && check b rs (a+1)

private theorem sound (rows : List (List ℕ)) {a b : ℕ}
    (h : check b rows a = true) : Covers a b := by
  induction rows generalizing a with
  | nil =>
    simp only [check, beq_iff_eq] at h
    intro i hi hj
    omega
  | cons r rs ih =>
    rw [check, Bool.and_eq_true] at h
    intro i hi hj hp
    rcases hi.eq_or_lt with e|e
    · subst i
      exact valid_sound (by omega) ⟨a, rfl⟩ r h.1
    · exact ih h.2 i e hj hp

private theorem glue {a b c : ℕ} (h : Covers a b) (k : Covers b c) : Covers a c := by
  intro i hi hj
  exact (lt_or_ge i b).elim (fun e => h i hi e) (fun e => k i e hj)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem block257 : Covers 257 321 := by
  apply sound [
    [103],[47],[173],[521],[523],[2,13,10601],
    [2,5,27773],[2,139921],[59],[2,5,28409],[107],[179],
    [2,29,5009],[541],[181],[109],[547],[61],
    [2,13,11677],[79],[2,233,661],[557],[2,156241],[2,37,4253],
    [563],[113],[2,5,13,2473],[569],[571],[191],
    [2,165313],[577],[193],[83],[53],[2,137,1249],
    [587],[2,89,1949],[197],[593],[2,177013],[199],
    [599],[601],[67],[2,197,929],[607],[2,185441],
    [2,73,2557],[613],[2,281,673],[617],[619],[2,29,61,109],
    [89],[2,17,11489],[2,5,39313],[2,13,15217],[631],[211],
    [127],[2,5,40577],[71],[641]]
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem block321 : Covers 321 385 := by
  apply sound [
    [643],[2,13,16001],[647],[59],[2,313,677],[653],
    [131],[73],[659],[661],[2,5,113,389],[2,41,5393],
    [2,5,17,2617],[223],[61],[673],[2,409,557],[677],
    [97],[227],[683],[137],[229],[2,237361],
    [691],[2,5,5,5,17,113],[139],[2,5,13,37,101],[233],[701],
    [2,5,73,677],[2,181,1373],[101],[709],[79],[2,5,29,1753],
    [2,255613],[239],[719],[103],[241],[2,269,977],
    [727],[2,41,6481],[2,397,673],[733],[2,17,15889],[67],
    [739],[2,293,937],[743],[149],[83],[107],
    [751],[251],[151],[757],[2,13,22157],[761],
    [109],[2,53,5521],[2,5,89,661],[769]]
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem block385 : Covers 385 449 := by
  apply sound [
    [257],[773],[2,13,13,1777],[2,5,60373],[2,303421],[71],
    [2,5,37,1657],[157],[787],[263],[113],[61],
    [2,17,29,641],[797],[2,319201],[89],[73],[2,457,709],
    [269],[809],[811],[271],[163],[2,5,66749],
    [2,335381],[821],[823],[2,53,6421],[827],[829],
    [277],[2,5,69389],[167],[2,5,13,17,317],[839],[2,353641],
    [281],[2,37,9649],[2,5,71741],[283],[2,97,3733],[853],
    [2,365513],[857],[859],[2,370661],[863],[173],
    [2,5,75169],[79],[67],[97],[2,382813],[877],
    [293],[881],[883],[2,391613],[887],[127],
    [2,277,1433],[2,5,5,41,389],[179],[2,5,17,4733]]
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem block449 : Covers 449 513 := by
  apply sound [
    [2,101,4001],[2,405901],[2,5,73,1117],[181],[907],[101],
    [911],[83],[2,13,13,2477],[131],[919],[307],
    [71],[2,427813],[103],[929],[2,13,17,37,53],[311],
    [2,437113],[937],[313],[941],[2,5,5,5,3557],[2,29,89,173],
    [947],[73],[317],[953],[191],[2,5,5,13,1409],
    [137],[2,409,1129],[107],[193],[967],[2,29,16189],
    [971],[139],[2,41,11593],[977],[89],[109],
    [983],[197],[2,5,61,1597],[2,489061],[991],[331],
    [199],[997],[2,17,149,197],[2,501001],[2,5,29,3469],[2,37,13649],
    [2,5,5,17,1193],[1009],[337],[1013],[2,373,1381],[113],
    [1019],[1021],[2,5,229,457],[2,525313]]
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem block513 : Covers 513 577 := by
  apply sound [
    [79],[2,529421],[1031],[1033],[2,13,41201],[2,5,53,2029],
    [1039],[347],[149],[2,13,97,433],[349],[1049],
    [1051],[2,5,110881],[211],[151],[353],[1061],
    [1063],[2,317,1789],[97],[1069],[2,13,157,281],[2,5,115133],
    [2,17,41,829],[359],[83],[2,584281],[2,5,53,2213],[2,29,20297],
    [1087],[2,97,6113],[1091],[1093],[2,599513],[1097],
    [157],[367],[1103],[2,181,3373],[2,5,5,24509],[1109],
    [101],[2,5,13,13,733],[223],[1117],[373],[2,101,6221],
    [1123],[2,632813],[2,5,157,809],[1129],[2,173,3697],[103],
    [227],[379],[2,13,41,1217],[163],[127],[229],
    [2,5,131561],[383],[1151],[1153]]
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
private theorem block577 : Covers 577 641 := by
  apply sound [
    [2,667013],[89],[2,337,1993],[2,673961],[1163],[233],
    [389],[167],[1171],[2,5,137593],[2,13,53101],[107],
    [131],[1181],[2,5,349,401],[79],[1187],[2,53,13337],
    [397],[1193],[239],[2,5,143281],[109],[1201],
    [401],[241],[2,5,5,29137],[2,61,11981],[173],[1213],
    [2,37,19949],[1217],[2,742981],[2,41,18181],[1223],[2,750313],
    [409],[1229],[1231],[137],[2,29,26297],[1237],
    [2,41,97,193],[2,770041],[113],[83],[2,5,155501],[1249],
    [139],[179],[251],[419],[1259],[97],
    [421],[2,800113],[181],[2,13,241,257],[2,17,47513],[2,5,162053],
    [2,109,7457],[1277],[1279],[2,820481]]
  decide +kernel

private theorem covered : Covers 257 641 :=
  glue (glue (glue block257 block321) (glue block385 block449))
    (glue block513 block577)

theorem not_dvd {k : ℕ} (hlo : 602 < k) (hhi : k ≤ 1204) (ho : Odd k) :
    ¬ k ∣ (k^2 + 1).totient := by
  obtain ⟨i, rfl⟩ := ho
  exact covered i (by omega) (by omega) (by omega)

end OddTotient

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k hlo hhi hodd heq _ _ _ _ _
  exact OddTotient.not_dvd hlo hhi hodd ⟨_, heq⟩
