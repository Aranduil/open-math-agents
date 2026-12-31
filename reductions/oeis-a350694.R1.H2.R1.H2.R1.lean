import OMAReductions.R_oeis_a350694_R1_H2_R1

-- Reduction oeis-a350694.R1.H2.R1.H2.R1 of step oeis-a350694.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a350694_R1_H2_R1_H2_R1

/-
Fix the least prime p not dividing n. Sift the three linear forms
q, n - p*q and n + p - (p-1)*q on an interval where each lies in (z,n].
For d prime, a d is the fraction of residues on which none vanishes.
D t is the product of these fractions for primes below t.
S t consists of the actual survivors after sieving those primes.

Write E = |I| * D (z+1). The first estimate bounds the accumulated
excess removed at the small primes. Telescoping gives at least
13 E / 25 survivors. The second estimate allows at most E / 2 hits
by larger prime divisors up to the square root of the relevant form.
A surviving composite has such a divisor. The margin is positive
because the interval is nonempty and all local factors are positive.
-/

private lemma least_nondividing_prime (n : ℕ) (hn : 0 < n) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n ∧ 3 ≤ p ∧ ∀ d : ℕ, d.Prime → d < p → d ∣ n := by
  have ex : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ n := by
    obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (n+1)
    exact ⟨p, hp, fun hd => by have := Nat.le_of_dvd hn hd; omega⟩
  obtain ⟨hp, hpn⟩ := Nat.find_spec ex
  have lo := hp.two_le
  have h2 : Nat.find ex ≠ 2 := by
    intro e
    apply hpn
    rw [e]
    exact even_iff_two_dvd.mp he
  refine ⟨Nat.find ex, hp, hpn, by omega, ?_⟩
  intro d hd hdp
  by_contra h
  exact (Nat.find_min ex hdp) ⟨hd, h⟩

private lemma least_coprime {n p : ℕ} (lo : 3 ≤ p)
    (hm : ∀ d : ℕ, d.Prime → d < p → d ∣ n) : Nat.Coprime (p-1) (n+1) := by
  apply Nat.coprime_of_dvd
  intro d hd hd1 hd2
  have hdn := hm d hd (by have := Nat.le_of_dvd (by omega : 0 < p-1) hd1; omega)
  exact hd.not_dvd_one ((Nat.dvd_add_right hdn).mp hd2)

-- Below p use 1, at p use 1 or 2, and above p one of 1, 2, 3 works.
private lemma local_choices {n p : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n)
    (lo : 3 ≤ p) (hm : ∀ d : ℕ, d.Prime → d < p → d ∣ n) (d : ℕ) (hd : d.Prime) :
    ∃ x : ZMod d, x ≠ 0 ∧ (n : ZMod d) - p*x ≠ 0 ∧
      (n : ZMod d) + p - (p-1 : ZMod d)*x ≠ 0 := by
  let _ : Fact d.Prime := ⟨hd⟩
  rcases lt_trichotomy d p with h|h|h
  · have hn0 := (ZMod.natCast_eq_zero_iff n d).mpr (hm d hd h)
    have hp0 : (p : ZMod d) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hd hp]
      omega
    refine ⟨1, one_ne_zero, by simpa [hn0] using hp0, ?_⟩
    simp [hn0]
  · subst d
    have hn0 : (n : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n p).mp hpn
    have hp0 : (p : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff p p).mpr (dvd_refl _)
    have ht : (2 : ZMod p) ≠ 0 := by
      have t : ¬ p ∣ 2 := fun k => by have := Nat.le_of_dvd (by decide : 0 < 2) k; omega
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp t
    by_cases hn1 : (n : ZMod p) + 1 = 0
    · refine ⟨2, ht, by simpa [hp0], ?_⟩
      rw [hp0]
      convert one_ne_zero (α := ZMod p) using 1
      linear_combination hn1
    · exact ⟨1, one_ne_zero, by simpa [hp0], by simpa [hp0]⟩
  · have h2 : (2 : ZMod d) ≠ 0 := by
      have t : ¬ d ∣ 2 := fun k => by have := Nat.le_of_dvd (by decide : 0 < 2) k; omega
      simpa using mt (ZMod.natCast_eq_zero_iff 2 d).mp t
    have h3 : (3 : ZMod d) ≠ 0 := by
      have t : ¬ d ∣ 3 := fun k => by have := Nat.le_of_dvd (by decide : 0 < 3) k; omega
      simpa using mt (ZMod.natCast_eq_zero_iff 3 d).mp t
    have hp0 : (p : ZMod d) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun k => by have := Nat.le_of_dvd hp.pos k; omega
    have hp1 : (p : ZMod d) - 1 ≠ 0 := by
      rw [← Nat.cast_one (R := ZMod d), ← Nat.cast_sub hp.one_le, Ne, ZMod.natCast_eq_zero_iff]
      exact fun k => by have := Nat.le_of_dvd (by omega : 0 < p-1) k; omega
    by_contra! bad
    have b1 := bad 1 one_ne_zero
    have b2 := bad 2 h2
    have b3 := bad 3 h3
    by_cases e1 : (n : ZMod d) - p * 1 = 0
    · have e2 : (n : ZMod d) - p * 2 ≠ 0 := by
        intro h
        apply hp0
        linear_combination e1 - h
      have e3 : (n : ZMod d) - p * 3 ≠ 0 := by
        intro h
        apply mul_ne_zero h2 hp0
        linear_combination e1 - h
      apply hp1
      linear_combination b2 e2 - b3 e3
    · have e2 : (n : ZMod d) - p * 2 = 0 := by
        by_contra h
        apply hp1
        linear_combination b1 e1 - b2 h
      have e3 : (n : ZMod d) - p * 3 ≠ 0 := by
        intro h
        apply hp0
        linear_combination e2 - h
      apply mul_ne_zero h2 hp1
      linear_combination b1 e1 - b3 e3

-- If p is large, two disjoint Bertrand intervals give primes u and v
-- below p. Their product with 10 divides n and exceeds p squared.
private lemma square_lt_of_minimality {n p : ℕ} (hn : 10300 < n)
    (hm : ∀ d : ℕ, d.Prime → d < p → d ∣ n) : p^2 < n := by
  by_cases h : p ≤ 100
  · have := Nat.pow_le_pow_left h 2
    omega
  obtain ⟨u,hu,hu1,hu2⟩ := Nat.exists_prime_lt_and_le_two_mul ((p-1)/2) (by omega)
  obtain ⟨v,hv,hv1,hv2⟩ := Nat.exists_prime_lt_and_le_two_mul ((p-1)/4) (by omega)
  have h10 : 10 ∣ n := (by decide : Nat.Coprime 2 5).mul_dvd_of_dvd_of_dvd
    (hm 2 Nat.prime_two (by omega)) (hm 5 (by decide) (by omega))
  have h10u : Nat.Coprime 10 u := by
    refine (hu.coprime_iff_not_dvd.mpr ?_).symm
    intro hdu
    have := Nat.le_of_dvd (by decide : 0 < 10) hdu
    omega
  have h10v : Nat.Coprime 10 v := by
    refine (hv.coprime_iff_not_dvd.mpr ?_).symm
    intro hdv
    have := Nat.le_of_dvd (by decide : 0 < 10) hdv
    omega
  have huv := (Nat.coprime_primes hu hv).mpr (show u ≠ v by omega)
  have hd : 10 * u * v ∣ n := (h10v.mul_left huv).mul_dvd_of_dvd_of_dvd
    (h10u.mul_dvd_of_dvd_of_dvd h10 (hm u hu (by omega))) (hm v hv (by omega))
  have hnuv := Nat.le_of_dvd (by omega : 0 < n) hd
  have hprod := Nat.mul_le_mul (show p ≤ 2*u by omega) (show p ≤ 4*v by omega)
  nlinarith [show 0 < u*v from Nat.mul_pos (by omega) (by omega)]

private lemma interval_space {n p z : ℕ} (hn : 10300 < n) (hp : p^2 < n)
    (hz : z^11 ≤ n^5) : p * (z + 1) + z < n := by
  have hzz : 2 * z^2 < n := by
    by_contra! he
    have hh := Nat.pow_le_pow_left he 11
    rw [mul_pow, ← pow_mul, show 2*11 = 11*2 from rfl, pow_mul] at hh
    have hle := Nat.pow_le_pow_left hz 2
    have hm := Nat.mul_le_mul_left (2^11) hle
    rw [← pow_mul] at hm
    have hlt := Nat.mul_lt_mul_of_pos_right (by omega : 2^11 < n) (by positivity : 0 < n^10)
    linarith
  have h1 : ∀ a b : ℕ, 2*a*b ≤ a^2 + b^2 := by
    intro a b
    rcases le_total a b with h|h
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith
  nlinarith [h1 p z, h1 p 6, h1 z 6]

private lemma interval_pos {n p : ℕ} (hn : 10300 < n) (hpp : p.Prime)
    (hs : p^2 < n) :
    0 < (Finset.Icc (Nat.nthRoot 11 (n^5) + 1)
      ((n - Nat.nthRoot 11 (n^5) - 1) / p)).card := by
  let z := Nat.nthRoot 11 (n^5)
  have ht : z^11 ≤ n^5 := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hw := interval_space hn hs ht
  apply Finset.card_pos.mpr
  refine ⟨z+1, Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le hpp.pos).mpr ?_⟩⟩
  rw [Nat.mul_comm]
  change p * (z+1) ≤ n-z-1
  omega

private lemma form_bounds {n p z q : ℕ} (hp : p.Prime) (hz : 1 ≤ z)
    (hq : q ∈ Finset.Icc (z+1) ((n-z-1)/p)) :
    p*q ≤ n ∧ z < q ∧ z < n - p*q ∧ z < n - p*q+p+q ∧
    q ≤ n ∧ n - p*q ≤ n ∧ n - p*q+p+q ≤ n := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hq
  have hqu := (Nat.le_div_iff_mul_le hp.pos).mp hu
  rw [Nat.mul_comm] at hqu
  have hsum : p+q ≤ p*q := by nlinarith [hp.two_le, show 2 ≤ q by omega]
  omega

private lemma composite_hit {m n z : ℕ} (hm : z < m) (hz : 1 ≤ z)
    (hmn : m ≤ n) (hs : ∀ d : ℕ, d.Prime → d ≤ z → ¬d ∣ m)
    (hc : ¬m.Prime) : ∃ d : ℕ, d.Prime ∧ z < d ∧ d ≤ n.sqrt ∧ d^2 ≤ m ∧ d ∣ m := by
  have hd := Nat.minFac_prime (show m ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < m) hc
  exact ⟨m.minFac, hd, lt_of_not_ge (fun h => hs _ hd h (Nat.minFac_dvd _)),
    Nat.le_sqrt.mpr (by simpa [sq] using hsq.trans hmn), hsq, Nat.minFac_dvd _⟩

-- Divide each excess loss by the density after that stage. It is then
-- the drop in the survivor count divided by its own current density.
private lemma sieve_identity (I : Finset ℕ) (good : ℕ → ℕ → Prop)
    [∀ d, DecidablePred (good d)] (a : ℕ → ℚ) (ha : ∀ d, 0 < a d) (m : ℕ) :
    let D := fun t : ℕ => ∏ d ∈ Finset.range t, a d
    let S := fun t : ℕ => I.filter fun q => ∀ d ∈ Finset.range t, good d q
    (∑ d ∈ Finset.range m,
      ((((S d).filter fun q => ¬good d q).card : ℚ) - (1-a d)*(S d).card) / D (d+1))
      = (I.card : ℚ) - (S m).card / D m := by
  intro D S
  have hD (t : ℕ) : 0 < D t := Finset.prod_pos fun i _ => ha i
  have ht (d : ℕ) : S (d+1) = (S d).filter (good d) := by
    ext q
    simp only [S, Finset.mem_filter, Finset.range_add_one, Finset.forall_mem_insert]
    tauto
  have hzero : S 0 = I := by simp [S]
  have hone : D 0 = 1 := by simp [D]
  let f := fun i : ℕ => ((S i).card : ℚ) / D i
  calc
    _ = ∑ d ∈ Finset.range m, (f d - f (d+1)) := by
      refine Finset.sum_congr rfl ?_
      intro d _
      have hc : ((S (d+1)).card : ℚ) +
          ((S d).filter fun q => ¬good d q).card = (S d).card := by
        rw [ht]
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := S d) (good d)
      have hstep : D (d+1) = D d * a d := Finset.prod_range_succ a d
      dsimp only [f]
      rw [hstep]
      have hd := (hD d).ne'
      have hd' := (ha d).ne'
      field_simp
      linarith
    _ = _ := by rw [Finset.sum_range_sub']; simp [f, hzero, hone]

private lemma density_pos {n p : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n)
    (lo : 3 ≤ p) (hm : ∀ d : ℕ, d.Prime → d < p → d ∣ n) :
    let good := fun d q : ℕ => d.Prime →
      (q : ZMod d) ≠ 0 ∧ (n : ZMod d) - p*q ≠ 0 ∧
      (n : ZMod d) + p - (p-1 : ZMod d)*q ≠ 0
    ∀ d : ℕ, (0 : ℚ) < if d.Prime then
      (((Finset.range d).filter (good d)).card : ℚ) / d else 1 := by
  intro good d
  split_ifs with hd
  · let _ : NeZero d := ⟨hd.ne_zero⟩
    obtain ⟨x,hx⟩ := local_choices hp hpn lo hm d hd
    apply div_pos
    · apply Nat.cast_pos.mpr
      apply Finset.card_pos.mpr
      refine ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, ?_⟩⟩
      intro _
      simpa only [ZMod.natCast_zmod_val] using hx
    · exact Nat.cast_pos.mpr hd.pos
  · norm_num

private lemma sifted_term {n p z q : ℕ} (hp : p.Prime) (hz : 1 ≤ z)
    (hq : q ∈ Finset.Icc (z+1) ((n-z-1)/p))
    (hg : ∀ d ∈ Finset.range (z+1), d.Prime →
      (q : ZMod d) ≠ 0 ∧ (n : ZMod d) - p*q ≠ 0 ∧
      (n : ZMod d) + p - (p-1 : ZMod d)*q ≠ 0)
    (hb : ∀ d ∈ (Finset.Ioc z n.sqrt).filter Nat.Prime,
      ¬ ((d^2 ≤ q ∧ d ∣ q) ∨ (d^2 ≤ n-p*q ∧ d ∣ n-p*q) ∨
        (d^2 ≤ n-p*q+p+q ∧ d ∣ n-p*q+p+q))) : OMA.S_oeis_a350694.IsTerm n := by
  obtain ⟨hpq,hqz,hrz,hsz,hqn,hrn,hsn⟩ := form_bounds hp hz hq
  have sm (d : ℕ) (hd : d.Prime) (hdz : d ≤ z) :
      ¬d ∣ q ∧ ¬d ∣ n-p*q ∧ ¬d ∣ n-p*q+p+q := by
    obtain ⟨x,y,w⟩ := hg d (Finset.mem_range.mpr (by omega)) hd
    simp only [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hpq, Nat.cast_mul]
    refine ⟨x, y, ?_⟩
    rw [show (n : ZMod d) - p*q + p + q = (n : ZMod d) + p - (p-1 : ZMod d)*q by ring]
    exact w
  have lift (m : ℕ) (hm : z < m) (hu : m ≤ n)
      (hsmall : ∀ d : ℕ, d.Prime → d ≤ z → ¬d ∣ m)
      (hlarge : ∀ d ∈ (Finset.Ioc z n.sqrt).filter Nat.Prime,
        d^2 ≤ m → d ∣ m → False) : m.Prime := by
    by_contra hc
    obtain ⟨d,hd,hdz,hdn,hds,hdm⟩ := composite_hit hm hz hu hsmall hc
    exact hlarge d (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hdz,hdn⟩,hd⟩) hds hdm
  have hq' := lift q hqz hqn (fun d hd h => (sm d hd h).1)
    (fun d h h1 h2 => hb d h (.inl ⟨h1,h2⟩))
  have hr' := lift _ hrz hrn (fun d hd h => (sm d hd h).2.1)
    (fun d h h1 h2 => hb d h (.inr (.inl ⟨h1,h2⟩)))
  have hs' := lift _ hsz hsn (fun d hd h => (sm d hd h).2.2)
    (fun d h h1 h2 => hb d h (.inr (.inr ⟨h1,h2⟩)))
  exact ⟨p, q, n-p*q, hp, hq', hr', by rwa [show p+q+(n-p*q) = n-p*q+p+q by omega],
    by omega⟩

private lemma counting_bound (I : Finset ℕ) (good : ℕ → ℕ → Prop)
    [∀ d, DecidablePred (good d)] (a : ℕ → ℚ) (ha : ∀ d, 0 < a d)
    (hI : 0 < I.card) (m : ℕ) (P : Finset ℕ)
    (hit : ℕ → ℕ → Prop) [∀ d, DecidablePred (hit d)] :
    let D := fun t : ℕ => ∏ d ∈ Finset.range t, a d
    let S := fun t : ℕ => I.filter fun q => ∀ d ∈ Finset.range t, good d q
    (∑ d ∈ Finset.range m,
      ((((S d).filter fun q => ¬good d q).card : ℚ) - (1-a d)*(S d).card) / D (d+1))
      ≤ (12/25 : ℚ) * I.card →
    2 * (↑(∑ d ∈ P, ((S m).filter (hit d)).card) : ℚ) ≤ (I.card : ℚ) * D m →
    ∃ q ∈ S m, ∀ d ∈ P, ¬hit d q := by
  intro D S herr hhit
  have hd : 0 < D m := Finset.prod_pos fun i _ => ha i
  have hmain : 0 < (I.card : ℚ) * D m := mul_pos (Nat.cast_pos.mpr hI) hd
  rw [sieve_identity I good a ha m] at herr
  have lower : (13/25 : ℚ) * I.card * D m ≤ (S m).card := by
    apply (le_div_iff₀ hd).mp
    linarith
  let B := fun d => (S m).filter (hit d)
  have hlt : (∑ d ∈ P, (B d).card) < (S m).card := by
    have hlt' : (↑(∑ d ∈ P, (B d).card) : ℚ) < (S m).card := by
      dsimp only [B]
      linarith
    exact_mod_cast hlt'
  have hcard : (P.biUnion B).card < (S m).card :=
    lt_of_le_of_lt Finset.card_biUnion_le hlt
  obtain ⟨q,hq,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨q, hq, fun d hd' h => hb (Finset.mem_biUnion.mpr
    ⟨d,hd',Finset.mem_filter.mpr ⟨hq,h⟩⟩)⟩

/-- Bound the signed error in the successive residue counts through z. -/
def H1 : Prop :=
  ∀ n p : ℕ, 10300 < n → Even n → p.Prime → ¬p ∣ n → 3 ≤ p →
    (∀ d : ℕ, d.Prime → d < p → d ∣ n) → p^2 < n → Nat.Coprime (p-1) (n+1) →
    let z := Nat.nthRoot 11 (n^5)
    let I := Finset.Icc (z+1) ((n-z-1)/p)
    let good := fun d q : ℕ => d.Prime →
      (q : ZMod d) ≠ 0 ∧ (n : ZMod d) - p*q ≠ 0 ∧
      (n : ZMod d) + p - (p-1 : ZMod d)*q ≠ 0
    let a := fun d : ℕ => if d.Prime then
      (((Finset.range d).filter (good d)).card : ℚ) / d else 1
    let D := fun t : ℕ => ∏ d ∈ Finset.range t, a d
    let S := fun t : ℕ => I.filter fun q => ∀ d ∈ Finset.range t, good d q
    (∑ d ∈ Finset.range (z+1),
      ((((S d).filter fun q => ¬good d q).card : ℚ) - (1-a d)*(S d).card) / D (d+1))
      ≤ (12/25 : ℚ) * I.card

/-- Upper bound on large prime divisor incidences among the sifted integers.
A given prime is counted at most once for each q, even if it hits several forms. -/
def H2 : Prop :=
  ∀ n p : ℕ, 10300 < n → Even n → p.Prime → ¬p ∣ n → 3 ≤ p →
    (∀ d : ℕ, d.Prime → d < p → d ∣ n) → p^2 < n → Nat.Coprime (p-1) (n+1) →
    let z := Nat.nthRoot 11 (n^5)
    let I := Finset.Icc (z+1) ((n-z-1)/p)
    let good := fun d q : ℕ => d.Prime →
      (q : ZMod d) ≠ 0 ∧ (n : ZMod d) - p*q ≠ 0 ∧
      (n : ZMod d) + p - (p-1 : ZMod d)*q ≠ 0
    let a := fun d : ℕ => if d.Prime then
      (((Finset.range d).filter (good d)).card : ℚ) / d else 1
    let D := fun t : ℕ => ∏ d ∈ Finset.range t, a d
    let S := fun t : ℕ => I.filter fun q => ∀ d ∈ Finset.range t, good d q
    let hit := fun d q : ℕ =>
      let r := n-p*q
      (d^2 ≤ q ∧ d ∣ q) ∨ (d^2 ≤ r ∧ d ∣ r) ∨ (d^2 ≤ r+p+q ∧ d ∣ r+p+q)
    2 * (↑(∑ d ∈ (Finset.Ioc z n.sqrt).filter Nat.Prime,
      ((S (z+1)).filter (hit d)).card) : ℚ) ≤ (I.card : ℚ) * D (z+1)

theorem main : H1 → H2 → OMA.R_oeis_a350694_R1_H2_R1.H2 := by
  intro h1 h2 n hn he
  obtain ⟨p,hp,hpn,lo,hm⟩ := least_nondividing_prime n (by omega) he
  have hs := square_lt_of_minimality hn hm
  have hc := least_coprime lo hm
  let z := Nat.nthRoot 11 (n^5)
  let I := Finset.Icc (z+1) ((n-z-1)/p)
  let good := fun d q : ℕ => d.Prime →
    (q : ZMod d) ≠ 0 ∧ (n : ZMod d) - p*q ≠ 0 ∧
    (n : ZMod d) + p - (p-1 : ZMod d)*q ≠ 0
  let a := fun d : ℕ => if d.Prime then
    (((Finset.range d).filter (good d)).card : ℚ) / d else 1
  let hit := fun d q : ℕ =>
    let r := n-p*q
    (d^2 ≤ q ∧ d ∣ q) ∨ (d^2 ≤ r ∧ d ∣ r) ∨ (d^2 ≤ r+p+q ∧ d ∣ r+p+q)
  have hz : 1 ≤ z := (Nat.le_nthRoot_iff (by decide : 11 ≠ 0)).mpr
    (by rw [one_pow]; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  have ha : ∀ d, 0 < a d := density_pos hp hpn lo hm
  have hI : 0 < I.card := interval_pos hn hp hs
  obtain ⟨q,hq,hb⟩ := counting_bound I good a ha hI (z+1)
    ((Finset.Ioc z n.sqrt).filter Nat.Prime) hit
    (h1 n p hn he hp hpn lo hm hs hc) (h2 n p hn he hp hpn lo hm hs hc)
  obtain ⟨hi,hg⟩ := Finset.mem_filter.mp hq
  exact sifted_term hp hz hi hg hb

end OMA.R_oeis_a350694_R1_H2_R1_H2_R1
