import OMAReductions.R_mse_2148523_R2

/-!
# A prime certificate for the two-factor case of mse-2148523

Credit: @winsid96
Source: https://math.stackexchange.com/questions/2148523
Parent: PR #397343 by @kkvirani.

Put D = 4 n! + 1. For a prime p = n+d+1, Wilson reflection gives
D (d!)² ≡ d! (d! + 4 (-1)^(d+1)) modulo p. Thus for each offset
one can precompute a set of prime residue classes that rule out n.
The sign depends only on the parity of n. The two coverage assertions
below involve factorials of offsets and remain open.

The criterion is exact. If D is nonsquare, let p be the least positive
input at which the Jacobi symbol modulo D is negative. It is prime and
exceeds n. The inputs 2k for 1 ≤ k ≤ n all have symbol one, so the
distance from D to each 2kp is at least p by minimality. This gives
(2n+1)p < D. Quadratic reciprocity and reflection give the certificate.

Independently of either hypothesis, the 32 rows in table give a single
progression of primes p that exclude every index from p-32 through p-1.
The theorem blocks uses Dirichlet's theorem to obtain arbitrarily late
such intervals.
-/

namespace OMA.R_mse_2148523_R2_H1_R1

section

-- Factorial reflection by @linche89.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/322657970efadbab7c8c6f68d8b9d156aa86ad31/proofs/mse-1838931.R1.H1.lean#L20-L36 (via LTS Wiki)
private lemma reflection (p n : ℕ) [Fact p.Prime] (hn : n < p) :
    (n.factorial : ZMod p) * (p - 1 - n).factorial = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n < p := by omega
    have hsub : p - 1 - n = (p - 1 - (n + 1)) + 1 := by omega
    have hc : ((p - 1 - n : ℕ) : ZMod p) = -((n + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega : n ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
      simp [sub_eq_add_neg]
    have he : ((n + 1).factorial : ZMod p) * (p - 1 - (n + 1)).factorial =
        -((n.factorial : ZMod p) * (p - 1 - n).factorial) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      conv_rhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub, hc]
      ring
    rw [he, ih hn', pow_succ]
    ring

/-- If p = n+d+1 is prime, the two integers have the same square
status modulo p. The right hand side only involves the offset d. -/
theorem reflected {n d p : ℕ} (hp : p.Prime) (h : n + d + 1 = p) :
    jacobiSym ((4 : ℤ) * n.factorial + 1) p = -1 ↔
      jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1 : ℤ)^(d+1))) p = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have eq := reflection p d (by omega)
  rw [show p-1-d=n by omega] at eq
  have nz : (d.factorial : ZMod p) ≠ 0 := by
    intro e
    rw [e, zero_mul] at eq
    exact (pow_ne_zero (d+1) (neg_ne_zero.mpr one_ne_zero)) eq.symm
  rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one, ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
  push_cast
  rw [← eq, show (d.factorial : ZMod p) * (d.factorial + 4 *
      ((d.factorial : ZMod p) * n.factorial)) =
      (4 * (n.factorial : ZMod p) + 1) * d.factorial^2 by ring]
  apply not_congr
  generalize 4 * (n.factorial : ZMod p) + 1 = u
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x * d.factorial, by ring⟩
  · rintro ⟨x,hx⟩
    refine ⟨x / d.factorial, ?_⟩
    rw [div_mul_div_comm, ← hx, pow_two, mul_div_cancel_right₀ _ (mul_ne_zero nz nz)]

theorem obstruction {n d p : ℕ} (hp : p.Prime) (h : n + d + 1 = p)
    (bad : jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1 : ℤ)^(d+1))) p = -1)
    (m : ℕ) : m^2 ≠ 4*n.factorial+1 := by
  intro hm
  have s : (4 : ℤ)*n.factorial+1 = (m : ℤ)^2 := by exact_mod_cast hm.symm
  have j := (reflected hp h).mpr bad
  rw [s, jacobiSym.pow_left] at j
  exact (by norm_num : ¬(0 : ℤ) ≤ -1) (j ▸ sq_nonneg _)

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/322657970efadbab7c8c6f68d8b9d156aa86ad31/reductions/mse-5153990.R1.H2.R1.H1.R1.lean#L50-L116 (via LTS Wiki)
-- Adapted to put the odd modulus on the right and return a natural input.
theorem negative (D : ℕ) (hD : 0 < D) (ho : Odd D) (hns : ¬ IsSquare D) :
    ∃ m : ℕ, jacobiSym (m : ℤ) D = -1 := by
  obtain ⟨l, hl, hodd⟩ : ∃ l : ℕ, l.Prime ∧ Odd (D.factorization l) := by
    obtain ⟨a, b, ha, hb, hba, hsf⟩ := Nat.sq_mul_squarefree_of_pos hD
    have ha1 : a ≠ 1 := by
      rintro rfl
      exact hns ⟨b, by rw [← hba, mul_one, sq]⟩
    obtain ⟨l, hl, hla⟩ := Nat.exists_prime_and_dvd ha1
    refine ⟨l, hl, ?_⟩
    have hle := (Nat.squarefree_iff_factorization_le_one ha.ne').mp hsf l
    have hpos := Nat.Prime.factorization_pos_of_dvd hl ha.ne' hla
    rw [← hba, Nat.factorization_mul (pow_ne_zero 2 hb.ne') ha.ne', Nat.factorization_pow]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨b.factorization l, by omega⟩
  have hDE : l ^ D.factorization l * (D / l ^ D.factorization l) = D :=
    Nat.ordProj_mul_ordCompl_eq_self D l
  have hlE : ¬ l ∣ D / l ^ D.factorization l := Nat.not_dvd_ordCompl hl hD.ne'
  set k := D.factorization l
  set E := D / l ^ k
  have hE0 : 0 < E := by
    rcases Nat.eq_zero_or_pos E with h | h
    · rw [h, mul_zero] at hDE; omega
    · exact h
  have hl2 : l ≠ 2 := by
    rintro rfl
    have h := (Nat.Prime.dvd_iff_one_le_factorization hl hD.ne').mpr
      (show 1 ≤ D.factorization 2 by
        obtain ⟨t, ht⟩ := hodd
        omega)
    obtain ⟨w,hw⟩ := ho
    omega
  let _ : Fact l.Prime := ⟨hl⟩
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare (F := ZMod l)
    (by rw [ZMod.ringChar_zmod_n]; exact hl2)
  have hr : legendreSym l (x.val : ℕ) = -1 := by
    rw [legendreSym.eq_neg_one_iff', ZMod.natCast_zmod_val]
    exact hx
  have co : Nat.Coprime l E := (Nat.Prime.coprime_iff_not_dvd hl).mpr hlE
  obtain ⟨m, hm, hm'⟩ := Nat.chineseRemainder co x.val 1
  have left : jacobiSym (m : ℤ) l = -1 := by
    have e : (m : ℤ) % (l : ℤ) = (x.val : ℤ) % (l : ℤ) := by exact_mod_cast hm
    rw [jacobiSym.mod_left' e, ← jacobiSym.legendreSym.to_jacobiSym, hr]
  have right : jacobiSym (m : ℤ) E = 1 := by
    have e : (m : ℤ) % (E : ℤ) = 1 % (E : ℤ) := by exact_mod_cast hm'
    rw [jacobiSym.mod_left' e, jacobiSym.one_left]
  refine ⟨m, ?_⟩
  rw [← hDE, jacobiSym.mul_right' _ (pow_ne_zero k hl.ne_zero) hE0.ne',
    jacobiSym.pow_right, left, right, mul_one, hodd.neg_one_pow]

lemma small_symbol {n k : ℕ} (h : 0 < k) (hk : k ≤ n) :
    jacobiSym (k : ℤ) (4*n.factorial+1) = 1 := by
  have e : 4*n.factorial+1 ≡ 1 [MOD 4*k] := by
    obtain ⟨v, hv⟩ := Nat.dvd_factorial h hk
    rw [hv, ← mul_assoc, add_comm]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  have h1 : 1 < 4*k := by omega
  rw [jacobiSym.mod_right' k (show Odd (4*n.factorial+1) from ⟨2*n.factorial,by ring⟩),
    e, Nat.mod_eq_of_lt h1, jacobiSym.one_right]

lemma is_prime_at_min {D p : ℕ} (hD : 1 < D) (h : jacobiSym (p : ℤ) D = -1)
    (hmin : ∀ t : ℕ, jacobiSym (t : ℤ) D = -1 → p ≤ t) : p.Prime := by
  have hp : 2 ≤ p := by
    by_contra! e
    interval_cases p <;> norm_num [jacobiSym.zero_left hD,jacobiSym.one_left] at h
  by_contra e
  obtain ⟨a,hd,ha,hlt⟩ := Nat.exists_dvd_of_not_prime2 hp e
  obtain ⟨b,rfl⟩ := hd
  have hb : b < a*b := by nlinarith
  rw [Nat.cast_mul, jacobiSym.mul_left] at h
  rcases jacobiSym.trichotomy (a : ℤ) D with e|e|e
  · rw [e,zero_mul] at h
    contradiction
  · rw [e,one_mul] at h
    exact hb.not_ge (hmin _ h)
  · exact hlt.not_ge (hmin _ e)

end

section

/-- A least negative input p for the even character mod D cannot
be within p of D after multiplication by any symbol-one input. -/
lemma forbidden {D p t : ℕ} (hD : D%4=1)
    (neg : jacobiSym (p : ℤ) D = -1)
    (hmin : ∀ s : ℕ, jacobiSym (s : ℤ) D = -1 → p ≤ s)
    (one : jacobiSym (t : ℤ) D = 1) :
    t*p+p ≤ D ∨ D+p ≤ t*p := by
  have e : jacobiSym ((t : ℤ)*p) D = -1 := by rw [jacobiSym.mul_left,one,neg,one_mul]
  rcases le_total (t*p) D with h|h
  · left
    have f : ((D-t*p : ℕ) : ℤ) ≡ -((t : ℤ)*p) [ZMOD D] := by
      rw [Nat.cast_sub h,Nat.cast_mul,sub_eq_add_neg,Int.modulus_add_modEq_iff]
    have od : Odd D := Nat.odd_iff.mpr (by omega)
    have w : jacobiSym ((D-t*p : ℕ) : ℤ) D = -1 := by
      rw [jacobiSym.mod_left' f, jacobiSym.neg _ od, ZMod.χ₄_nat_one_mod_four hD, e, one_mul]
    have := hmin _ w
    omega
  · right
    have f : ((t*p-D : ℕ) : ℤ) ≡ (t : ℤ)*p [ZMOD D] := by
      rw [Nat.cast_sub h,Nat.cast_mul]
      exact Int.modEq_iff_add_fac.mpr ⟨1, by ring⟩
    have w : jacobiSym ((t*p-D : ℕ) : ℤ) D = -1 := by rw [jacobiSym.mod_left' f,e]
    have := hmin _ w
    omega

/-- The even multiples 2p through 2np exclude the entire open
interval between p and (2n+1)p. -/
lemma least_bound {n p : ℕ} (hn : 8 ≤ n)
    (neg : jacobiSym (p : ℤ) (4*n.factorial+1) = -1)
    (hmin : ∀ s : ℕ, jacobiSym (s : ℤ) (4*n.factorial+1) = -1 → p ≤ s) :
    (2*n+1)*p < 4*n.factorial+1 := by
  let D := 4*n.factorial+1
  have hd : D%4=1 := by unfold D; omega
  have base : p < D := by
    have rem : jacobiSym ((p%D : ℕ) : ℤ) D = -1 := by
      rw [Int.natCast_mod, ← jacobiSym.mod_left]
      exact neg
    exact lt_of_le_of_lt (hmin _ rem) (Nat.mod_lt p (show D>0 by unfold D;omega))
  suffices ∀ k : ℕ, k ≤ n → (2*k+1)*p < D from this n le_rfl
  intro k
  induction k with
  | zero => simp [base]
  | succ k ih =>
    intro hk
    have prev := ih (by omega)
    have one : jacobiSym ((2*(k+1) : ℕ) : ℤ) D = 1 := by
      rw [Nat.cast_mul,jacobiSym.mul_left]
      exact (congrArg₂ (· * ·) (small_symbol (by decide : 0 < 2) (by omega : 2 ≤ n))
        (small_symbol (Nat.succ_pos k) hk)).trans (one_mul _)
    have f := forbidden hd neg hmin one
    have hne : (2*(k+1)+1)*p ≠ D := by
      intro he
      have z : jacobiSym (p : ℤ) D = 0 := by
        apply jacobiSym.eq_zero_iff.mpr
        refine ⟨by unfold D;omega, ?_⟩
        rw [Int.gcd_natCast_natCast, Nat.gcd_eq_left (show p ∣ D by rw [← he]; exact dvd_mul_left _ _)]
        intro heq
        rw [heq, Nat.cast_one, jacobiSym.one_left] at neg
        contradiction
      exact (by decide : (0 : ℤ) ≠ -1) (z.symm.trans neg)
    apply lt_of_le_of_ne _ hne
    rcases f with h|h <;> nlinarith

theorem witness {n : ℕ} (hn : 8 ≤ n) (hs : ¬IsSquare (4*n.factorial+1)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (2*n+1)*p < 4*n.factorial+1 ∧
      jacobiSym ((4 : ℤ)*n.factorial+1) p = -1 := by
  classical
  let D := 4*n.factorial+1
  have hD : 1 < D := by have := Nat.factorial_pos n;unfold D;omega
  have e := negative D (by omega) (Nat.odd_iff.mpr (by unfold D;omega)) hs
  let p := Nat.find e
  have neg : jacobiSym (p : ℤ) D = -1 := Nat.find_spec e
  have hmin : ∀ s : ℕ, jacobiSym (s : ℤ) D = -1 → p ≤ s :=
    fun _ h => Nat.find_min' e h
  have hp := is_prime_at_min hD neg hmin
  have gt : n < p := by
    by_contra! h
    exact (by decide : (1 : ℤ) ≠ -1) ((small_symbol hp.pos h).symm.trans neg)
  refine ⟨p,hp,gt,least_bound hn neg hmin,?_⟩
  rw [show (4 : ℤ)*n.factorial+1 = (D : ℤ) by unfold D;push_cast;rfl,
    jacobiSym.quadratic_reciprocity_one_mod_four (by unfold D;omega)
      (hp.odd_of_ne_two (by omega))]
  exact neg

end

section

/- One progression excludes thirty-two successive indices at once.
The modulus is the lcm of four times the absolute discriminants.
The residue is 90371 times 1005493. -/
set_option maxHeartbeats 3000000 in
lemma table :
    ∃ R M : ℕ, M ≠ 0 ∧ R.Coprime M ∧ Odd R ∧
      ∀ d : ℕ, d < 32 →
        let A := (d.factorial : ℤ) * (d.factorial + 4 * (-1 : ℤ)^(d+1))
        4*A.natAbs ∣ M ∧ jacobiSym A R = -1 := by
  refine ⟨90867407903,
    30421700760356126028130564036125549385197774296426908319691107060614769337876858951133873744965397967192464871202771069183739851162164406344848420400093223604548785293120142438450694153572519076730188802440958115482149384636038193031133086868151296257342939553625166065193712190913373631369017134007626477810415148255899061524775132637588946374708856510424452322259393414402401843057289434456750863325278686832337751691913981332721906921608139840464502128640000000,
    by decide, by decide, ⟨45433703951, by decide⟩, ?_⟩
  intro d hd
  interval_cases d <;> exact ⟨by decide +kernel, by norm_num [Nat.factorial]⟩

end

section

lemma transport {A : ℤ} {p R M : ℕ} (hp : Odd p) (hr : Odd R)
    (h : p ≡ R [MOD M]) (hd : 4*A.natAbs ∣ M) :
    jacobiSym A p = jacobiSym A R := by
  rw [jacobiSym.mod_right A hp,jacobiSym.mod_right A hr,h.of_dvd hd]

/-- For arbitrarily large primes p the *same* p rules out every
index from p-32 through p-1. -/
theorem blocks (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B+32 < p ∧ ∀ n : ℕ, p ≤ n+32 → n < p →
      jacobiSym ((4 : ℤ)*n.factorial+1) p = -1 ∧
        ∀ m : ℕ, m^2 ≠ 4*n.factorial+1 := by
  obtain ⟨R,M,hM,co,odd,rows⟩ := table
  obtain ⟨p,gt,hp,ap⟩ := Nat.forall_exists_prime_gt_and_modEq (B+32) hM co
  refine ⟨p,hp,gt,?_⟩
  intro n hn lt
  let d := p-1-n
  have e : n+d+1=p := by unfold d;omega
  obtain ⟨div,j⟩ := rows d (by unfold d;omega)
  have bad := (transport (hp.odd_of_ne_two (by omega)) odd ap div).trans j
  exact ⟨(reflected hp e).mpr bad,obstruction hp e bad⟩

lemma height {n : ℕ} (hn : 8 ≤ n) : (2*n+3)^2 ≤ 4*n.factorial+1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left (n+1) ih]

theorem criterion {n : ℕ} (hn : 8 ≤ n) :
    (∀ m : ℕ, 2*n+3 ≤ m → m^2 ≠ 4*n.factorial+1) ↔
      ∃ d : ℕ, (n+d+1).Prime ∧ (2*n+1)*(n+d+1) < 4*n.factorial+1 ∧
        jacobiSym ((d.factorial : ℤ) * (d.factorial + 4 * (-1 : ℤ)^(d+1))) (n+d+1) = -1 := by
  constructor
  · intro h
    have no : ¬ IsSquare (4*n.factorial+1) := by
      rintro ⟨m, hm⟩
      have eq : m^2 = 4*n.factorial+1 := by rw [sq,← hm]
      have big : 2*n+3 ≤ m := by nlinarith [height hn]
      exact h m big eq
    obtain ⟨p,hp,lt,bound,j⟩ := witness hn no
    have e : n+(p-1-n)+1 = p := by omega
    refine ⟨p-1-n,?_⟩
    rw [e]
    exact ⟨hp,bound,(reflected hp e).mp j⟩
  · rintro ⟨d,hp,_,j⟩ m _
    exact obstruction hp rfl j m

end

/-- Cover even indices by prime shifts with negative character for
the fixed integer d!(d!-4). Only the offset factorial occurs. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → Even n → ∃ d : ℕ, Even d ∧ (n+d+1).Prime ∧
    jacobiSym ((d.factorial : ℤ) * ((d.factorial : ℤ) - 4)) (n+d+1) = -1

/-- The odd shifts have the opposite sign in the second factor. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → Odd n → ∃ d : ℕ, Odd d ∧ (n+d+1).Prime ∧
    jacobiSym ((d.factorial : ℤ) * ((d.factorial : ℤ) + 4)) (n+d+1) = -1

theorem necessary (h : OMA.R_mse_2148523_R2.H1) : H1 ∧ H2 := by
  constructor
  · intro n hn he
    obtain ⟨d,hp,_,bad⟩ := (criterion hn).mp (h n · hn)
    have od := hp.odd_of_ne_two (by omega)
    have ed : Even d := by
      rw [Nat.even_iff]
      have := Nat.odd_iff.mp od
      have := Nat.even_iff.mp he
      omega
    refine ⟨d,ed,hp,?_⟩
    simpa only [pow_succ,ed.neg_one_pow,one_mul,mul_neg_one,sub_eq_add_neg] using bad
  · intro n hn ho
    obtain ⟨d,hp,_,bad⟩ := (criterion hn).mp (h n · hn)
    have od := hp.odd_of_ne_two (by omega)
    have hd : Odd d := by
      rw [Nat.odd_iff]
      have := Nat.odd_iff.mp od
      have := Nat.odd_iff.mp ho
      omega
    refine ⟨d,hd,hp,?_⟩
    simpa only [pow_succ,hd.neg_one_pow,neg_mul_neg,one_mul,mul_one] using bad

theorem main : H1 → H2 → OMA.R_mse_2148523_R2.H1 := by
  intro he ho n m hn _
  rcases Nat.even_or_odd n with en|on'
  · obtain ⟨d,hd,hp,j⟩ := he n hn en
    apply obstruction (n := n) (d := d) hp rfl _ m
    simpa only [pow_succ,hd.neg_one_pow,one_mul,mul_neg_one,sub_eq_add_neg] using j
  · obtain ⟨d,hd,hp,j⟩ := ho n hn on'
    apply obstruction (n := n) (d := d) hp rfl _ m
    simpa only [pow_succ,hd.neg_one_pow,neg_mul_neg,one_mul,mul_one] using j

end OMA.R_mse_2148523_R2_H1_R1
