import OMAReductions.R_oeis_a210484_R1

-- Reduction of oeis-a210484.R1.H2
-- Credit: @PythonProgrammer77

/-!
# A size obstruction for common prime powers in A210484

Keep the full gcd D of the two norms V and W. In contrast to a
squarefree kernel it gives V = D*r², W = D*s² with coprime r and s.
Use two discriminants simultaneously to force every prime power P
in D to satisfy P^6 < 4*D^3*s^8. In the original coordinates this
implies P^21*d^8 < V^16. If V divides W, P^18*d^8 < V^13.

The primitive model is due to @minimumnz. See also @MBimrose on
squarefree kernels, the ratio bound in the notes by @Ho2ru and
@wzwzwz9394, and @treybeathard-jpg on the two discriminants for
square norms. The present bounds do not assume either norm square.
-/

namespace OMA.R_oeis_a210484_R1_H2_R2
lemma split_ratio {A B i j : ℕ} (hA : 0 < A) (_hB : 0 < B)
    (hi : 0 < i) (hj : 0 < j) (h : A*j^2 = B*i^2) :
    ∃ g m n : ℕ, 0 < g ∧ 0 < m ∧ 0 < n ∧ m.Coprime n ∧
      A = g*m^2 ∧ B = g*n^2 := by
  obtain ⟨m,n,hco,hmi,hnj⟩ := Nat.exists_coprime i j
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hmi; omega)
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hnj; omega)
  have hg := Nat.gcd_pos_of_pos_left j hi
  have h : A*(n * Nat.gcd i j)^2 = B*(m * Nat.gcd i j)^2 := by rw [← hnj, ← hmi]; exact h
  rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc] at h
  have h' : A*n^2 = B*m^2 := mul_right_cancel₀ (by positivity : Nat.gcd i j ^ 2 ≠ 0) h
  have hd : m^2 ∣ A := ((hco.pow_left 2).pow_right 2).dvd_of_dvd_mul_right
    (by rw [h']; exact dvd_mul_left _ _)
  obtain ⟨g,hg'⟩ := hd
  rw [mul_comm] at hg'
  refine ⟨g,m,n,Nat.pos_of_ne_zero (by rintro rfl; simp at hg'; omega),hm,hn,hco,hg',?_⟩
  apply mul_right_cancel₀ (by positivity : m^2 ≠ 0)
  rw [← h', hg']
  ring


lemma coprime_norm {a b : ℕ} (ab : a.Coprime b) :
    (a*b*(a+b)).Coprime (a^2+a*b+b^2) := by
  rw [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_left]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [show a^2+a*b+b^2 = b^2+a*(a+b) by ring, Nat.coprime_add_mul_left_right]
    exact ab.pow_right 2
  · rw [show a^2+a*b+b^2 = a^2+b*(a+b) by ring, Nat.coprime_add_mul_left_right]
    exact ab.symm.pow_right 2
  · rw [show a^2+a*b+b^2 = b^2+a*(a+b) by ring, Nat.coprime_add_mul_right_right]
    exact (Nat.coprime_add_self_left.mpr ab).pow_right 2

lemma no_nine {a b : ℕ} (co : a.Coprime b) : ¬ 9 ∣ a^2+a*b+b^2 := by
  intro h
  have dvd : 9 ∣ (2*a+b)^2+3*b^2 := by
    rw [show (2*a+b)^2+3*b^2 = 4*(a^2+a*b+b^2) by ring]
    exact dvd_mul_of_dvd_right h 4
  have pr : Nat.Prime 3 := by decide
  have d3 := (show 3 ∣ 9 by decide).trans dvd
  have t := pr.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_mul_right 3 (b^2))).mpr d3)
  have db : 3 ∣ b := by
    have hh : 9 ∣ (2*a+b)^2 := pow_dvd_pow_of_dvd t 2
    exact pr.dvd_of_dvd_pow (Nat.dvd_of_mul_dvd_mul_left (show 0 < 3 by decide)
      ((Nat.dvd_add_iff_right hh).mpr dvd))
  have da : 3 ∣ a := by omega
  have e := Nat.dvd_gcd da db
  rw [co.gcd_eq_one] at e
  exact pr.not_dvd_one e

lemma disc (a b : ℕ) (ha : b ≤ a) : ∃ A : ℕ,
    4*A^2+27*(a*b*(a+b))^2 = 4*(a^2+a*b+b^2)^3 := by
  have ev : 2 ∣ (a-b)*(2*a+b)*(a+2*b) := by
    by_cases h : 2 ∣ a
    · exact dvd_mul_of_dvd_right (by omega : 2 ∣ a+2*b) _
    by_cases g : 2 ∣ b
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : 2 ∣ 2*a+b) _) _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by omega : 2 ∣ a-b) _) _
  obtain ⟨A,e⟩ := ev
  refine ⟨A,?_⟩
  rw [show 4*A^2=(2*A)^2 by ring,← e]
  zify [ha]
  ring

lemma split_coprime {U T r s D : ℕ} (cr : r.Coprime s)
    (ht : T.Coprime D) (hu : U.Coprime D) (e : r*U = s*T) :
    D.Coprime (r*U) := by
  rw [Nat.coprime_mul_iff_right]
  have rd : r ∣ T := cr.dvd_of_dvd_mul_left (by rw [← e]; exact dvd_mul_right _ _)
  exact ⟨(ht.of_dvd_left rd).symm,hu.symm⟩

lemma common_base {p D A B F r : ℕ} (hp : p.Prime) (pd : p ∣ D)
    (co : D.Coprime F) (h : 4*A^2+27*F^2 = 4*D^3*r^8)
    (ha : A < B) (hd : p ∣ B-A) (hs : p ∣ B+A) : p = 3 := by
  have pa : p ∣ 2*A := by
    apply (Nat.dvd_add_iff_right hd).mpr
    rwa [show B-A+2*A=B+A by omega]
  have pp : p ∣ 4*A^2 := by
    rw [show 4*A^2=(2*A)^2 by ring]
    exact pa.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  have d27 : p ∣ 27*F^2 := by
    apply (Nat.dvd_add_iff_right pp).mpr
    rw [h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pd.trans (dvd_pow_self _ (by decide : 3 ≠ 0))) 4) _
  have nd := hp.coprime_iff_not_dvd.mp (co.of_dvd_left pd)
  have h27 := (hp.dvd_mul.mp d27).resolve_right (fun dv => nd (hp.dvd_of_dvd_pow dv))
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp
    (hp.dvd_of_dvd_pow (show p ∣ 3^3 from h27))).resolve_left hp.ne_one

set_option maxHeartbeats 600000 in
lemma force_side {P D A B F r s : ℕ} (pd : P ∣ D) (hp : IsPrimePow P)
    (d9 : ¬9 ∣ D) (co : D.Coprime F)
    (h : 4*A^2+27*F^2=4*D^3*r^8) (ha : A < B)
    (e : (B-A)*(B+A)=D^3*(s^8-r^8)) :
    P ≤ 3 ∨ P^3 ∣ B-A ∨ P^3 ∣ B+A := by
  obtain ⟨p,k,pr,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hp
  have pg := (dvd_pow_self p hk.ne').trans pd
  have he : (p^k)^3 ∣ (B-A)*(B+A) := by
    rw [e]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd pd 3) _
  by_cases h1 : p ∣ B-A
  · by_cases h2 : p ∣ B+A
    · have pp : p = 3 := common_base pr pg co h ha h1 h2
      subst p
      have e1 : k = 1 := by
        by_contra hn
        exact d9 ((pow_dvd_pow (3:ℕ) (by omega : 2 ≤ k)).trans pd)
      exact Or.inl (by rw [e1,pow_one])
    · exact Or.inr (Or.inl ((((pr.coprime_iff_not_dvd.mpr h2).pow_left k).pow_left 3).dvd_of_dvd_mul_right he))
  · exact Or.inr (Or.inr ((((pr.coprime_iff_not_dvd.mpr h1).pow_left k).pow_left 3).dvd_of_dvd_mul_left he))

set_option maxHeartbeats 600000 in
theorem obstruction {P D A B F r s : ℕ} (hd : 0 < D) (hr : 0 < r) (hrs : r < s)
    (pd : P ∣ D) (hp : IsPrimePow P) (d9 : ¬9 ∣ D) (co : D.Coprime F)
    (h1 : 4*A^2+27*F^2=4*D^3*r^8) (h2 : 4*B^2+27*F^2=4*D^3*s^8) :
    P^6 < 4*D^3*s^8 := by
  have hlt := Nat.pow_lt_pow_left hrs (by decide : 8 ≠ 0)
  have ha : A < B := by
    have t := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 4*D^3 by positivity)
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    omega
  have e : (B-A)*(B+A)=D^3*(s^8-r^8) := by
    zify [ha.le,hlt.le] at h1 h2 ⊢
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination h2 - h1
  have hc := force_side pd hp d9 co h1 ha e
  by_cases hsm : P ≤ 3
  · have t := Nat.le_of_dvd hd pd
    have pt : P^6 ≤ 27*D^3 := by
      calc
        _ = P^3*P^3 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hsm 3) (Nat.pow_le_pow_left t 3)
    have hs := Nat.pow_le_pow_left (by omega : 2 ≤ s) 8
    have h1' : 27*D^3 < 4*D^3*s^8 := by
      rw [mul_right_comm]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    exact lt_of_le_of_lt pt h1'
  have lt : P^3 < 2*B := by
    rcases hc.resolve_left hsm with h|h
    · have := Nat.le_of_dvd (by omega : 0 < B-A) h
      omega
    · have := Nat.le_of_dvd (by omega : 0 < B+A) h
      omega
  have t := Nat.pow_lt_pow_left lt (by decide : 2 ≠ 0)
  rw [show (P^3)^2=P^6 by ring,show (2*B)^2=4*B^2 by ring] at t
  omega

set_option maxHeartbeats 700000 in
lemma ratio {a b c d r s D : ℕ} (hb : 0 < b) (hd : 0 < d) (hc : d ≤ c)
    (hr : 0 < r) (hrs : r < s) (hD : 0 < D)
    (hv : a^2+a*b+b^2 = D*r^2) (hw : c^2+c*d+d^2 = D*s^2)
    (eq : r*(a*b*(a+b)) = s*(c*d*(c+d))) : s^3*d < r^3*b := by
  have hs : 0 < s := by omega
  have sd : 3*d^2 ≤ D*s^2 := by nlinarith only [hd,hc,hw]
  have sr := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hrs (by decide : 2 ≠ 0)) hD
  zify at hb hd hr hrs hs hD hv hw eq sd sr ⊢
  let v := (D:ℤ)*r^2
  let w := (D:ℤ)*s^2
  change 3*(d:ℤ)^2 ≤ w at sd
  change v < w at sr
  have e : (r:ℤ)*b*(v-b^2) = (s:ℤ)*d*(w-d^2) := by
    dsimp only [v,w]
    linear_combination eq - (r:ℤ)*b*hv + (s:ℤ)*d*hw
  have db : (d:ℤ) < b := by
    by_contra! h
    have hh : 0 ≤ w-d^2-d*b-b^2 := by nlinarith only [sd,h,hb,hd]
    have hlt : (b:ℤ)*(v-b^2) < (d:ℤ)*(w-d^2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) hh,
        mul_pos hb (sub_pos.mpr sr)]
    have ht : 0 < (d:ℤ)*(w-d^2) := mul_pos hd (by nlinarith only [sd,hd])
    nlinarith only [e,mul_lt_mul_of_pos_left hlt hr,mul_lt_mul_of_pos_right hrs ht]
  have mult : (s:ℤ)*d < (r:ℤ)*b := by
    by_contra! h
    have hlt : v-b^2 < w-d^2 := by nlinarith only [sr,db,hd]
    have hpos : 0 ≤ v-b^2 := by
      dsimp only [v]
      nlinarith only [hv, hb, show 0 ≤ (a:ℤ) by positivity]
    linarith only [e,mul_le_mul_of_nonneg_right h hpos,
      mul_lt_mul_of_pos_left hlt (mul_pos hs hd)]
  have hl : (d:ℤ)^2 < (b:ℤ)^2 := by nlinarith only [db,hd]
  apply lt_of_mul_lt_mul_left _ hD.le
  dsimp only [v,w] at e
  linarith only [e,mul_lt_mul_of_pos_right mult (show 0 < (b:ℤ)^2 by positivity),
    mul_lt_mul_of_pos_left hl (mul_pos hs hd)]

lemma reduced {U T D r s : ℕ} (hD : 0 < D)
    (eq : U^2*(D*r^2) = T^2*(D*s^2)) : r*U = s*T := by
  have he : (r*U)^2 = (s*T)^2 := by
    apply Nat.eq_of_mul_eq_mul_left hD
    linear_combination eq
  exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) he

set_option maxHeartbeats 600000 in
lemma sharpen {D r s b d P : ℕ} (hd : 0 < d) (_hr : 0 < r)
    (hD : 0 < D) (hp : P^6 < 4*D^3*s^8)
    (hb : 3*b^2 ≤ D*r^2) (ht : s^3*d < r^3*b) :
    P^18*d^8 < (D*r^2)^13*r^6 := by
  have he : 3*s^6*d^2 < r^6*(D*r^2) := by
    calc
      _ = 3*(s^3*d)^2 := by ring
      _ < 3*(r^3*b)^2 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left ht (by decide)) (by decide)
      _ = r^6*(3*b^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le 81)
  calc
    _ = (81*d^8)*(P^6)^3 := by ring
    _ < (81*d^8)*(4*D^3*s^8)^3 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hp (by decide)) (by positivity)
    _ = (64*D^9)*(3*s^6*d^2)^4 := by ring
    _ < (64*D^9)*(r^6*(D*r^2))^4 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left he (by decide)) (by positivity)
    _ = 64*((D*r^2)^13*r^6) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

lemma uniform_bound {P D r d : ℕ} (pd : P ∣ D) (hp : 0 < P) (hD : 0 < D)
    (he : P^18*d^8 < (D*r^2)^13*r^6) : P^21*d^8 < (D*r^2)^16 := by
  calc
    _ = P^3*(P^18*d^8) := by ring
    _ < P^3*((D*r^2)^13*r^6) := Nat.mul_lt_mul_of_pos_left he (by positivity)
    _ ≤ D^3*((D*r^2)^13*r^6) := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (Nat.le_of_dvd hD pd) 3)
    _ = _ := by ring

lemma prime_norm {D r : ℕ} (hne : D ≠ 1) (co : D.Coprime r) (hp : IsPrimePow (D*r^2)) :
    r = 1 := by
  obtain ⟨p,k,pr,_,eq⟩ := (isPrimePow_nat_iff _).mp hp
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd hne
  have qp : q ∣ p^k := by rw [eq]; exact dvd_mul_of_dvd_left dq _
  have e := ((Nat.dvd_prime pr).mp (hq.dvd_of_dvd_pow qp)).resolve_left hq.ne_one
  subst q
  have cr := (co.of_dvd_left dq).symm.pow_right k
  apply cr.eq_one_of_dvd
  rw [eq]
  exact dvd_mul_of_dvd_right (dvd_pow_self r (by decide : 2 ≠ 0)) _

set_option maxHeartbeats 700000 in
theorem common_estimate {a b c d D r s : ℕ} (hb : 0 < b) (ha : b ≤ a)
    (ab : a.Coprime b) (hd : 0 < d) (hc : d ≤ c) (cd : c.Coprime d)
    (hD : 0 < D) (hr : 0 < r) (hrs : r < s) (cr : r.Coprime s)
    (hv : a^2+a*b+b^2 = D*r^2) (hw : c^2+c*d+d^2 = D*s^2)
    (eq : r*(a*b*(a+b)) = s*(c*d*(c+d))) :
    D.Coprime r ∧ s^3*d < r^3*b ∧
    ∀ P : ℕ, IsPrimePow P → P ∣ D →
      P^6 < 4*D^3*s^8 ∧ P^18*d^8 < (D*r^2)^13*r^6 ∧ P^21*d^8 < (D*r^2)^16 := by
  have dv : D ∣ a^2+a*b+b^2 := ⟨r^2,hv⟩
  have dw : D ∣ c^2+c*d+d^2 := ⟨s^2,hw⟩
  have d9 : ¬ 9 ∣ D := fun e => no_nine ab (e.trans dv)
  have cop := split_coprime cr ((coprime_norm cd).of_dvd_right dw)
    ((coprime_norm ab).of_dvd_right dv) eq
  have ht := ratio hb hd hc hr hrs hD hv hw eq
  refine ⟨cop.of_dvd_right (dvd_mul_right _ _),ht,?_⟩
  intro P hp pd
  obtain ⟨A,hA⟩ := disc a b ha
  obtain ⟨B,hB⟩ := disc c d hc
  rw [hv] at hA
  rw [hw] at hB
  have e1 : 4*(r*A)^2+27*(r*(a*b*(a+b)))^2=4*D^3*r^8 := by
    linear_combination r^2*hA
  have e2 : 4*(s*B)^2+27*(r*(a*b*(a+b)))^2=4*D^3*s^8 := by
    rw [eq]
    linear_combination s^2*hB
  have he := obstruction hD hr hrs pd hp d9 cop e1 e2
  have hs := sharpen hd hr hD he (by nlinarith only [ha,hb,hv]) ht
  have pp : 0 < P := Nat.pos_of_ne_zero (by rintro rfl; simp at pd; omega)
  exact ⟨he,hs,uniform_bound pd pp hD hs⟩

theorem exclude_small_power {D r d : ℕ} (hd : 0 < d) (hD : 1 < D)
    (co : D.Coprime r)
    (bound : ∀ P : ℕ, IsPrimePow P → P ∣ D → P^18*d^8 < (D*r^2)^13*r^6) :
    ¬ IsPrimePow (D*r^2) := by
  intro hp
  have one := prime_norm hD.ne' co hp
  subst r
  simp only [one_pow,mul_one] at hp bound
  have lt := bound D hp (dvd_refl _)
  have ge := Nat.pow_le_pow_right (show 0 < D by omega) (by decide : 13 ≤ 18)
  exact (not_lt_of_ge (le_trans ge (Nat.le_mul_of_pos_right _ (by positivity : 0 < d^8)))) lt

theorem extract_ratio {a b c d : ℕ} (hb : 0 < b) (ha : b ≤ a) (hd : 0 < d) (hc : d ≤ c)
    (lt : a^2+a*b+b^2 < c^2+c*d+d^2) (ns : ¬IsSquare (a^2+a*b+b^2))
    (eq : (a*b*(a+b))^2*(a^2+a*b+b^2) = (c*d*(c+d))^2*(c^2+c*d+d^2)) :
    ∃ D r s : ℕ, 1 < D ∧ 0 < r ∧ r < s ∧ r.Coprime s ∧
      a^2+a*b+b^2 = D*r^2 ∧ c^2+c*d+d^2 = D*s^2 ∧
      r*(a*b*(a+b)) = s*(c*d*(c+d)) := by
  have a0 : 0 < a := by omega
  have c0 : 0 < c := by omega
  rw [mul_comm _ (a^2+a*b+b^2),mul_comm _ (c^2+c*d+d^2)] at eq
  obtain ⟨D,r,s,hD,hr,_,co,hv,hw⟩ := split_ratio
    (by positivity) (by positivity) (by positivity) (by positivity) eq
  have h1 : D ≠ 1 := by
    rintro rfl
    rw [one_mul,pow_two r] at hv
    exact ns ⟨r,hv⟩
  rw [hv,hw] at lt eq
  have hlt : r < s :=
    (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
      (lt_of_mul_lt_mul_left lt (Nat.zero_le _))
  rw [mul_comm (D*r^2),mul_comm (D*s^2)] at eq
  exact ⟨D,r,s,by omega,hr,hlt,co,hv,hw,reduced hD eq⟩

/-- In any equal-area pair with nonsquare smaller norm, that norm
    is divisible by at least two different primes. -/
theorem no_prime_power {a b c d : ℕ} (hb : 0 < b) (ha : b ≤ a)
    (ab : a.Coprime b) (hd : 0 < d) (hc : d ≤ c) (cd : c.Coprime d)
    (lt : a^2+a*b+b^2 < c^2+c*d+d^2) (ns : ¬IsSquare (a^2+a*b+b^2))
    (eq : (a*b*(a+b))^2*(a^2+a*b+b^2) = (c*d*(c+d))^2*(c^2+c*d+d^2)) :
    ¬ IsPrimePow (a^2+a*b+b^2) := by
  obtain ⟨D,r,s,hD,hr,hrs,cr,hv,hw,e⟩ := extract_ratio hb ha hd hc lt ns eq
  obtain ⟨co,_,he⟩ := common_estimate hb ha ab hd hc cd (by omega : 0 < D)
    hr hrs cr hv hw e
  rw [hv]
  exact exclude_small_power hd hD co (fun P hp pd => (he P hp pd).2.1)

/-- Integral ratio, where the stricter exponent holds for every prime
    power in the smaller norm. -/
def H1 : Prop := ∀ a b c d D s p : ℕ, 0 < b → b ≤ a → a.Coprime b →
  0 < d → d ≤ c → c.Coprime d → 1 < D → 1 < s →
  a^2+a*b+b^2 = D → c^2+c*d+d^2 = D*s^2 → ¬IsSquare D →
  p.Prime → p % 3 = 1 → p ∣ a*b*(a+b) → p^2 ∣ D*s^2 →
  ¬IsPrimePow D → s^3*d < b →
  (∀ P : ℕ, IsPrimePow P → P ∣ D → P^6 < 4*D^3*s^8 ∧ P^18*d^8 < D^13) →
  a*b*(a+b) ≠ s*(c*d*(c+d))

/-- Nonintegral reduced ratio. D is the full gcd of the norms. -/
def H2 : Prop := ∀ a b c d D r s p : ℕ, 0 < b → b ≤ a → a.Coprime b →
  0 < d → d ≤ c → c.Coprime d → 1 < D → 1 < r → r < s →
  r.Coprime s → D.Coprime r → a^2+a*b+b^2 = D*r^2 → c^2+c*d+d^2 = D*s^2 →
  ¬IsSquare (D*r^2) → ¬IsSquare (D*s^2) →
  p.Prime → p % 3 = 1 → p ∣ a*b*(a+b) → p^2 ∣ D*s^2 →
  ¬IsPrimePow (D*r^2) → s^3*d < r^3*b →
  (∀ P : ℕ, IsPrimePow P → P ∣ D →
    P^6 < 4*D^3*s^8 ∧ P^18*d^8 < (D*r^2)^13*r^6 ∧ P^21*d^8 < (D*r^2)^16) →
  r*(a*b*(a+b)) ≠ s*(c*d*(c+d))

theorem main : H1 → H2 → OMA.R_oeis_a210484_R1.H2 := by
  intro h1 h2 a b c d p hb ha ab hd hc cd lt ns ns' hp hp3 pu pw eq
  obtain ⟨D,r,s,hD,hr,hrs,cr,hv,hw,e⟩ := extract_ratio hb ha hd hc lt ns eq
  obtain ⟨co,ht,he⟩ := common_estimate hb ha ab hd hc cd (by omega : 0 < D)
    hr hrs cr hv hw e
  have hn := exclude_small_power hd hD co (fun P hp pd => (he P hp pd).2.1)
  rw [hv] at ns
  rw [hw] at ns' pw
  by_cases h : r = 1
  · subst r
    simp only [one_pow,mul_one,one_mul] at hv e ns ht he hn
    exact h1 a b c d D s p hb ha ab hd hc cd hD hrs hv hw ns hp hp3 pu pw hn ht
      (fun P pp pd => ⟨(he P pp pd).1,(he P pp pd).2.1⟩) e
  · exact h2 a b c d D r s p hb ha ab hd hc cd hD (by omega) hrs cr co hv hw
      ns ns' hp hp3 pu pw hn ht he e

end OMA.R_oeis_a210484_R1_H2_R2
