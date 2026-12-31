import OMAStatements.S_oeis_a189027

-- Reduction oeis-a189027.R1 of A189027: There appear to be at least n primes in the range (x-2*sqrt(x), x] for all x >= a(n).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a189027_R1

open Finset OMA.S_oeis_a189027

/- Use blocks (a,b] with endpoints floor(k^2/4) and floor((k+1)^2/4).
In units k/(4 log k), the three budgets are 4.35, 2.40 and 1.90.
The remaining 0.05 absorbs both the square-divisor contribution
and any prescribed constant number of primes.

At sieve level just below the square root of b, the cutoff b^(1/8)
corresponds to the dimension-one lower sieve parameter tending to 4.
The two upper estimates concern separate products with ordered factors.
All three estimates are hypotheses. -/

/-- Lower sieve weights for removing prime factors up to the eighth root.
The loss per coefficient pays for the endpoint rounding on any block
of the indicated length. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let a : ℕ := k^2/4
    let b : ℕ := (k+1)^2/4
    ∃ (D : Finset ℕ) (w : ℕ → ℝ), (∀ d ∈ D, 0 < d) ∧
      (∀ m : ℕ, 2 ≤ m → (∑ d ∈ D, if d ∣ m then w d else 0) ≤
        if b < m.minFac ^ 8 then (1:ℝ) else 0) ∧
      87 * ((k:ℝ) / (80 * Real.log k)) ≤
        ∑ d ∈ D, (w d * ((b:ℝ) - a) / d - |w d|)

/-- Upper bound for products of two distinct primes with both factors large. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let a : ℕ := k^2/4
    let b : ℕ := (k+1)^2/4
    let P := (range (b+1)).filter (fun p => Nat.Prime p ∧ b < p^8)
    ((∑ p ∈ P, ((Ioc (a/p) (b/p)).filter (fun q => Nat.Prime q ∧ p < q)).card : ℕ) : ℝ)
      ≤ 48 * ((k:ℝ) / (80 * Real.log k))

/-- Upper bound for products p*q*r with primes p < q and every prime factor
of r strictly above q. The two smallest factors are simple. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let a : ℕ := k^2/4
    let b : ℕ := (k+1)^2/4
    let P := (range (b+1)).filter (fun p => Nat.Prime p ∧ b < p^8)
    ((∑ p ∈ P, ∑ q ∈ (Ioc p (b/p)).filter Nat.Prime,
      ((Ioc (a/(p*q)) (b/(p*q))).filter (fun r => q < r.minFac)).card : ℕ) : ℝ)
      ≤ 38 * ((k:ℝ) / (80 * Real.log k))


/-- Count exact multiples by their cofactors. -/
lemma multiples_Ioc {a b d : ℕ} (hd : 0 < d) :
    ((Ioc a b).filter (d ∣ ·)).card = b/d - a/d := by
  rw [← Nat.card_Ioc]
  symm
  apply card_bij' (fun j _ => j*d) (fun m _ => m/d)
  · intro j hj
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hl,
      (Nat.le_div_iff_mul_le hd).mp hu⟩, dvd_mul_left d j⟩
  · intro m hm
    obtain ⟨h,hdm⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    apply mem_Ioc.mpr
    rw [Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd, Nat.div_mul_cancel hdm]
    exact ⟨hl,hu⟩
  · intro j _
    exact Nat.mul_div_cancel j hd
  · intro m hm
    exact Nat.div_mul_cancel (mem_filter.mp hm).2

lemma floor_err (m d : ℕ) (hd : 0 < d) :
    (m:ℝ)/d ≤ ↑(m/d) + (1:ℝ) := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < d)).mpr
  rw [add_mul,one_mul]
  exact_mod_cast (Nat.lt_div_mul_add (a := m) hd).le

lemma divisor_err {a b d : ℕ} (hab : a ≤ b) (hd : 0 < d) (w : ℝ) :
    w * ((b:ℝ) - a) / d - |w| ≤ ∑ m ∈ Ioc a b, if d ∣ m then w else 0 := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, multiples_Ioc hd,
    Nat.cast_sub (Nat.div_le_div_right (c := d) hab), mul_div_assoc, sub_div]
  have fa := floor_err a d hd
  have fb := floor_err b d hd
  have ga : ((a/d:ℕ):ℝ) ≤ (a:ℝ)/d := Nat.cast_div_le
  have gb : ((b/d:ℕ):ℝ) ≤ (b:ℝ)/d := Nat.cast_div_le
  rcases le_total 0 w with hw | hw
  · rw [abs_of_nonneg hw]
    nlinarith only [mul_le_mul_of_nonneg_left fb hw, mul_le_mul_of_nonneg_left ga hw]
  · rw [abs_of_nonpos hw]
    nlinarith only [mul_le_mul_of_nonpos_left fa hw, mul_le_mul_of_nonpos_left gb hw]


/-- Sum the divisor minorant and charge at most one rounding unit per divisor. -/
lemma sift {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (D : Finset ℕ) (w : ℕ → ℝ) (hD : ∀ d ∈ D, 0 < d)
    (hw : ∀ m : ℕ, 2 ≤ m →
      (∑ d ∈ D, if d ∣ m then w d else 0) ≤ if b < m.minFac ^ 8 then (1:ℝ) else 0) :
    (∑ d ∈ D, (w d * ((b:ℝ) - a) / d - |w d|)) ≤
      ((Ioc a b).filter (fun m => b < m.minFac ^ 8)).card := by
  calc
    _ ≤ ∑ d ∈ D, ∑ m ∈ Ioc a b, if d ∣ m then w d else 0 :=
      sum_le_sum fun d hd => divisor_err hab (hD d hd) (w d)
    _ = ∑ m ∈ Ioc a b, ∑ d ∈ D, if d ∣ m then w d else 0 := sum_comm
    _ ≤ ∑ m ∈ Ioc a b, if b < m.minFac ^ 8 then (1:ℝ) else 0 :=
      sum_le_sum fun m hm => hw m (by have := (mem_Ioc.mp hm).1; omega)
    _ = _ := sum_boole _ _


lemma block_bounds {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ k^2/4 ∧ k^2/4 ≤ (k+1)^2/4 ∧ (k+1)^2/4 ≤ k^2/4 + k ∧ (k+1)^2/4 ≤ k^2 := by
  have h1 : 2*k ≤ k^2 := by nlinarith
  have h2 : (k+1)^2 = k^2 + 2*k + 1 := by ring
  omega

lemma eighth {k : ℕ} (hk : 2 ≤ k) :
    ∃ t : ℕ, 1 ≤ t ∧ k ≤ t^8 ∧ t^8 ≤ 256*k := by
  have hex : ∃ t : ℕ, k ≤ t^8 := ⟨k, Nat.le_self_pow (by decide) k⟩
  let t := Nat.find hex
  have h : k ≤ t^8 := Nat.find_spec hex
  have ht : 2 ≤ t := by
    by_contra! hlt
    have hu := Nat.pow_le_pow_left (show t ≤ 1 by omega) 8
    rw [one_pow] at hu
    omega
  have hp : (t-1)^8 < k := lt_of_not_ge (Nat.find_min hex (show t-1 < t by omega))
  refine ⟨t,by omega,h,?_⟩
  calc
    t^8 ≤ (2*(t-1))^8 := Nat.pow_le_pow_left (by omega) 8
    _ = 256*(t-1)^8 := by rw [mul_pow]; norm_num
    _ ≤ _ := by omega

lemma square_spacing {k u p q : ℕ} (hu : 1 ≤ u) (hp : k^2/4 < u*p^2)
    (hq : u*q^2 ≤ k^2/4+k) : q ≤ p := by
  have h1 : k^2 < (u*p^2)*4 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp hp
  have h2 : k < 2*u*p := by
    by_contra! h
    have hu2 := Nat.mul_le_mul_right (p^2) (show u ≤ u^2 by nlinarith)
    nlinarith only [h1, hu2, Nat.pow_le_pow_left h 2]
  by_contra! h
  have h3 := Nat.mul_le_mul_left u (Nat.pow_le_pow_left (show p+1 ≤ q by omega) 2)
  nlinarith only [h2, h3, hp, hq, hu]

lemma small_squares {a b k M : ℕ} (hb : b ≤ a+k) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p ∧ k ≤ M*p^2) :
    (P.biUnion (fun p => (Ioc a b).filter (p^2 ∣ ·))).card ≤ P.card * (M+1) := by
  apply card_biUnion_le.trans
  rw [← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpos,hk⟩ := hP p hp
  have hd : 0 < p^2 := by positivity
  rw [multiples_Ioc hd]
  have hq : b/p^2 ≤ a/p^2 + M + 1 := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [add_mul,add_mul,one_mul]
    have h1 := Nat.lt_div_mul_add (a := a) hd
    have h2 := Nat.div_mul_le_self b (p^2)
    omega
  omega


/-- With t the ceiling of the eighth root of k, split the square bases at t^3 and t^5.
For larger bases, the cofactor is at most t^6 and determines at most one product. -/
lemma square_cover {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hkt : k ≤ t^8) (htk : t^8 ≤ 256*k)
    (E : Finset ℕ) (hE : ∀ m ∈ E, m ∈ Ioc (k^2/4) ((k+1)^2/4) ∧
      ∃ p : ℕ, (k+1)^2/4 < p^8 ∧ p^2 ∣ m) : E.card ≤ 29*t^7 := by
  classical
  let a := k^2/4
  let b := (k+1)^2/4
  obtain ⟨ha, _, hb, hb'⟩ := block_bounds hk
  let P := (Icc 1 (t^3)).filter (fun p : ℕ => b < p^8)
  let Q := Ioc (t^3) (t^5)
  let S (p : ℕ) := (Ioc a b).filter (p^2 ∣ ·)
  let U := Icc 1 (t^6)
  let T (u : ℕ) := (Ioc a b).filter (fun m => ∃ p : ℕ, m = u*p^2)
  have hP : (P.biUnion S).card ≤ 26*t^7 := by
    have hp : ∀ p ∈ P, 0 < p ∧ k ≤ (25*t^4)*p^2 := by
      intro p hp
      obtain ⟨hp,hpb⟩ := mem_filter.mp hp
      have hp1 := (mem_Icc.mp hp).1
      have h1 : k < 2*p^4 := by
        by_contra! h
        have h2 : k^2 < (p^8)*4 :=
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp (lt_of_le_of_lt (block_bounds hk).2.1 hpb)
        nlinarith only [Nat.pow_le_pow_left h 2, h2]
      have h3 : t^2 ≤ 5*p := by
        by_contra! h
        nlinarith only [Nat.pow_lt_pow_left h (by decide : 4 ≠ 0), htk, h1,
          show 0 ≤ p^4 by positivity]
      refine ⟨hp1,hkt.trans ?_⟩
      have h4 := Nat.mul_le_mul_left (t^4) (Nat.pow_le_pow_left h3 2)
      nlinarith only [h4]
    have hcard : P.card ≤ t^3 := by
      apply (card_filter_le _ _).trans
      rw [Nat.card_Icc]; omega
    apply (small_squares hb P hp).trans
    have h4 : 0 < t^4 := by positivity
    calc
      _ ≤ t^3 * (26*t^4) := Nat.mul_le_mul hcard (by omega)
      _ = _ := by ring
  have hQ : (Q.biUnion S).card ≤ 2*t^7 := by
    have hq : ∀ p ∈ Q, 0 < p ∧ k ≤ t^2*p^2 := by
      intro p hp
      have h := (mem_Ioc.mp hp).1
      refine ⟨by omega,hkt.trans ?_⟩
      calc
        _ = t^2*(t^3)^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le 2)
    have hcard : Q.card ≤ t^5 := by dsimp [Q]; rw [Nat.card_Ioc]; omega
    apply (small_squares hb Q hq).trans
    have h2 : 0 < t^2 := by positivity
    calc
      _ ≤ t^5 * (2*t^2) := Nat.mul_le_mul hcard (by omega)
      _ = _ := by ring
  have hU : (U.biUnion T).card ≤ t^6 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _u ∈ U, 1 := by
        apply sum_le_sum
        intro u hu
        have hu1 := (mem_Icc.mp hu).1
        apply card_le_one_iff.mpr
        intro m n hm hn
        obtain ⟨hm, p, rfl⟩ := mem_filter.mp hm
        obtain ⟨hn, q, rfl⟩ := mem_filter.mp hn
        have h1 := square_spacing hu1 (mem_Ioc.mp hm).1 ((mem_Ioc.mp hn).2.trans hb)
        have h2 := square_spacing hu1 (mem_Ioc.mp hn).1 ((mem_Ioc.mp hm).2.trans hb)
        rw [le_antisymm h1 h2]
      _ = t^6 := by simp [U, Nat.card_Icc]
  have sub : E ⊆ (P.biUnion S ∪ Q.biUnion S) ∪ U.biUnion T := by
    intro m hm
    obtain ⟨hi, p, hp, hd⟩ := hE m hm
    have hp1 : 0 < p := by
      by_contra! h
      rw [show p = 0 by omega] at hp
      simp at hp
    by_cases hs : p ≤ t^3
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨p,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1,hs⟩,hp⟩,mem_filter.mpr ⟨hi,hd⟩⟩))
    by_cases hq : p ≤ t^5
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨p,
        mem_Ioc.mpr ⟨lt_of_not_ge hs,hq⟩,mem_filter.mpr ⟨hi,hd⟩⟩))
    obtain ⟨u,hu⟩ := hd
    rw [mul_comm] at hu
    have hu1 : 1 ≤ u := by
      have hm1 := (mem_Ioc.mp hi).1
      by_contra! h
      rw [show u = 0 by omega, zero_mul] at hu
      omega
    have hu2 : u ≤ t^6 := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (t^5)^2)
      calc
        _ ≤ u*p^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_of_not_ge hq) 2)
        _ = m := hu.symm
        _ ≤ k^2 := (mem_Ioc.mp hi).2.trans hb'
        _ ≤ (t^8)^2 := Nat.pow_le_pow_left hkt 2
        _ = _ := by ring
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨u,mem_Icc.mpr ⟨hu1,hu2⟩,mem_filter.mpr ⟨hi,p,hu⟩⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  have hd := card_union_le (P.biUnion S) (Q.biUnion S)
  have h67 := Nat.pow_le_pow_right ht (show 6 ≤ 7 by decide)
  omega


/-- The square-divisor estimate is small compared with the remaining budget. -/
lemma loss_small {n k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hkt : k ≤ t^8)
    (htk : t^8 ≤ 256*k) (hlarge : ((327680*(n+29))^2)^8 ≤ k) :
    (n:ℝ) + 29*(t:ℝ)^7 ≤ (k:ℝ)/(80 * Real.log k) := by
  have hlt : (327680*(n+29))^2 ≤ t := by
    by_contra! h
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_left h (by decide : 8 ≠ 0))) (hlarge.trans hkt)
  have hc : 327680*((n:ℝ)+29) ≤ Real.sqrt t := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hlt
  have ts : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ks : (1:ℝ) < k := by exact_mod_cast (show 1 < k from hk)
  have tp : (0:ℝ) < t := by linarith
  have kp : (0:ℝ) < k := by linarith
  have kl : Real.log k ≤ 16*Real.sqrt t := by
    have hlog := Real.log_le_log kp (show (k:ℝ) ≤ (t:ℝ)^8 by exact_mod_cast hkt)
    rw [Real.log_pow] at hlog
    have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 tp)
    rw [Real.log_sqrt tp.le] at hs
    norm_num at hlog
    linarith
  have pp := Real.log_pos ks
  have hbound : (t:ℝ)^8 ≤ 256*k := by exact_mod_cast htk
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 80 * Real.log k)).2
  have hprod : (n:ℝ)+29*(t:ℝ)^7 ≤ (n+29:ℝ)*(t:ℝ)^7 := by
    nlinarith only [mul_le_mul_of_nonneg_left (one_le_pow₀ ts (n := 7)) (Nat.cast_nonneg (α := ℝ) n)]
  calc
    _ ≤ ((n:ℝ)+29)*(t:ℝ)^7 * (80*(16*Real.sqrt t)) :=
      mul_le_mul hprod (by linarith) (by positivity) (by positivity)
    _ = (327680*((n:ℝ)+29)) * ((t:ℝ)^7 * Real.sqrt t / 256) := by ring
    _ ≤ Real.sqrt t * ((t:ℝ)^7 * Real.sqrt t / 256) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (t:ℝ)^8 / 256 := by
      rw [show Real.sqrt t * ((t:ℝ)^7 * Real.sqrt t / 256) =
        (t:ℝ)^7 * (Real.sqrt t)^2 / 256 by ring, Real.sq_sqrt tp.le]
      ring
    _ ≤ _ := by linarith


/-- Outside the square exception, peel off the first two prime factors in strict order. -/
lemma factor_cases {m b : ℕ} (hm : 2 ≤ m) (hr : b < m.minFac^8)
    (hs : ¬ ∃ d : ℕ, b < d^8 ∧ d^2 ∣ m) :
    m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ b < p^8 ∧
      (m = p*q ∨ ∃ r : ℕ, 2 ≤ r ∧ q < r.minFac ∧ m = p*q*r) := by
  by_cases hpr : m.Prime
  · exact Or.inl hpr
  right
  let p := m.minFac
  let s := m/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hps : p ≤ s := Nat.minFac_le_div (by omega) hpr
  have hsm : p*s = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hd : s ∣ m := Nat.div_dvd_of_dvd (Nat.minFac_dvd m)
  have hs2 := hp.two_le.trans hps
  let q := s.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqs : q ∣ s := Nat.minFac_dvd s
  have hpq : p < q := by
    have hl : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hqs.trans hd)
    refine lt_of_le_of_ne hl (fun he => hs ⟨p,hr,?_⟩)
    have h : p ∣ s := he.symm ▸ hqs
    rw [pow_two, ← hsm]
    exact mul_dvd_mul_left _ h
  refine ⟨p, q, hp, hq, hpq, hr, ?_⟩
  by_cases h : s.Prime
  · exact Or.inl (by rw [show q = s from h.minFac_eq, hsm])
  right
  let r := s/q
  have hqr : q ≤ r := Nat.minFac_le_div (by omega) h
  have hr2 := hq.two_le.trans hqr
  have hsq : q*r = s := Nat.mul_div_cancel' hqs
  refine ⟨r, hr2, ?_, by rw [mul_assoc,hsq,hsm]⟩
  have hq' : q ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le
    ((Nat.minFac_dvd r).trans (Nat.div_dvd_of_dvd hqs))
  refine lt_of_le_of_ne hq' (fun he => hs ⟨q,hr.trans_le (Nat.pow_le_pow_left hpq.le 8),?_⟩)
  have hdiv : q ∣ r := he.symm ▸ Nat.minFac_dvd r
  apply dvd_trans _ hd
  rw [pow_two, ← hsq]
  exact mul_dvd_mul_left _ hdiv

lemma factor_Ioc {a b m p q : ℕ} (h : m ∈ Ioc a b) (hp : 0 < p) (he : m = p*q) :
    q ∈ Ioc (a/p) (b/p) := by
  rw [he, mul_comm] at h
  rw [mem_Ioc, Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp]
  exact mem_Ioc.mp h


/-- Map the ordered pairs and triples to their products, bounding the images by the sums. -/
lemma product_cover {a b : ℕ} (ha : 1 ≤ a) (E : Finset ℕ)
    (hE : ∀ m ∈ Ioc a b, (∃ d : ℕ, b < d^8 ∧ d^2 ∣ m) → m ∈ E) :
    let P := (range (b+1)).filter (fun p => Nat.Prime p ∧ b < p^8)
    ((Ioc a b).filter (fun m => b < m.minFac ^ 8)).card ≤
      ((Ioc a b).filter Nat.Prime).card + E.card +
      (∑ p ∈ P, ((Ioc (a/p) (b/p)).filter (fun q => Nat.Prime q ∧ p < q)).card) +
      (∑ p ∈ P, ∑ q ∈ (Ioc p (b/p)).filter Nat.Prime,
        ((Ioc (a/(p*q)) (b/(p*q))).filter (fun r => q < r.minFac)).card) := by
  intro P
  let W := (Ioc a b).filter Nat.Prime
  let A (p : ℕ) := (Ioc (a/p) (b/p)).filter (fun q => Nat.Prime q ∧ p < q)
  let B (p : ℕ) := (Ioc p (b/p)).filter Nat.Prime
  let C (p q : ℕ) := (Ioc (a/(p*q)) (b/(p*q))).filter (fun r => q < r.minFac)
  let U (p : ℕ) := (A p).image (fun q => p*q)
  let V (p q : ℕ) := (C p q).image (fun r => p*q*r)
  let T (p : ℕ) := (B p).biUnion (V p)
  have sub : (Ioc a b).filter (fun m => b < m.minFac ^ 8) ⊆
      ((W ∪ E) ∪ P.biUnion U) ∪ P.biUnion T := by
    intro m hm
    obtain ⟨hi,hrough⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    by_cases hs : ∃ d : ℕ, b < d^8 ∧ d^2 ∣ m
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hE m hi hs)))
    rcases factor_cases (by omega : 2 ≤ m) hrough hs with h | ⟨p,q,hp,hq,hpq,hpb,h⟩
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)))
    have hle : p*q ≤ m := by
      rcases h with h | ⟨r,hr,_,h⟩
      · exact h.ge
      · rw [h]; simpa using Nat.mul_le_mul_left (p*q) (show 1 ≤ r by omega)
    have hpm : p ≤ b := le_trans (by simpa using Nat.mul_le_mul_left p hq.one_lt.le)
      (hle.trans hu)
    have hP : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hpb⟩
    rcases h with h | ⟨r,hr,hqr,h⟩
    · have hA : q ∈ A p := mem_filter.mpr ⟨factor_Ioc hi hp.pos h, hq,hpq⟩
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨p,hP,mem_image.mpr ⟨q,hA,h.symm⟩⟩))
    · have hB : q ∈ B p := by
        apply mem_filter.mpr
        refine ⟨mem_Ioc.mpr ⟨hpq, (Nat.le_div_iff_mul_le hp.pos).mpr ?_⟩, hq⟩
        rw [mul_comm]
        exact hle.trans hu
      have hC : r ∈ C p q := mem_filter.mpr ⟨factor_Ioc hi (Nat.mul_pos hp.pos hq.pos) h,hqr⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨p,hP,mem_biUnion.mpr
        ⟨q,hB,mem_image.mpr ⟨r,hC,h.symm⟩⟩⟩)
  have hU : (P.biUnion U).card ≤ ∑ p ∈ P, (A p).card :=
    card_biUnion_le.trans (sum_le_sum fun p _ => card_image_le)
  have hT : (P.biUnion T).card ≤ ∑ p ∈ P, ∑ q ∈ B p, (C p q).card :=
    card_biUnion_le.trans (sum_le_sum fun p _ =>
      card_biUnion_le.trans (sum_le_sum fun q _ => card_image_le))
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ hT
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_union_le _ _) hU


lemma block_count (h₁ : H1) (h₂ : H2) (h₃ : H3) (n : ℕ) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      n ≤ ((Ioc (k^2/4) ((k+1)^2/4)).filter Nat.Prime).card := by
  classical
  obtain ⟨K₁, hw⟩ := h₁
  obtain ⟨K₂, hp⟩ := h₂
  obtain ⟨K₃, hq⟩ := h₃
  refine ⟨K₁ + K₂ + K₃ + 2 + ((327680*(n+29))^2)^8, ?_⟩
  intro k hk
  have h2 : 2 ≤ k := by omega
  let a := k^2/4
  let b := (k+1)^2/4
  have ha : 1 ≤ a := (block_bounds h2).1
  have hab : a ≤ b := (block_bounds h2).2.1
  obtain ⟨t, ht, hkt, htk⟩ := eighth h2
  let E := (Ioc a b).filter (fun m => ∃ d : ℕ, b < d^8 ∧ d^2 ∣ m)
  have hE := square_cover h2 ht hkt htk E (fun _ h => mem_filter.mp h)
  have hL := loss_small (n := n) h2 ht hkt htk (by omega)
  obtain ⟨D,w,hD,hW,hMass⟩ := hw k (by omega)
  have hs := hMass.trans (sift ha hab D w hD hW)
  have hC := product_cover (b := b) ha E (fun _ h g => mem_filter.mpr ⟨h,g⟩)
  have hCr := Nat.cast_le (α := ℝ) |>.mpr hC
  have hEr := Nat.cast_le (α := ℝ) |>.mpr hE
  specialize hp k (by omega)
  specialize hq k (by omega)
  dsimp only at hCr hp hq
  push_cast only [Nat.cast_add] at hCr
  push_cast at hEr
  apply (Nat.cast_le (α := ℝ)).mp
  linarith only [hs, hCr, hEr, hL, hp, hq]


lemma least_of_tail {n M : ℕ} (hm : ∀ x, M ≤ x → n ≤ count x) :
    ∃ R : ℕ, IsLeast {R | IsThreshold n R} R := by
  classical
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes M
  have hex : ∃ R, IsThreshold n R := ⟨p, hpr, fun x hx => hm x (hp.trans hx)⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩


/-- Use the complete preceding block even when x is the first point of the next block. -/
lemma in_window {k x : ℕ} (hk : (k+1)^2 ≤ 4*x) (hx : 4*x < (k+2)^2) :
    (((Ioc (k^2/4) ((k+1)^2/4)).filter Nat.Prime).card) ≤ count x := by
  apply card_le_card
  intro p hp
  obtain ⟨h, hpr⟩ := mem_filter.mp hp
  obtain ⟨hl, hu⟩ := mem_Ioc.mp h
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), hpr, ?_⟩
  have hp4 : (k:ℝ)^2 < (p:ℝ)*4 := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mp hl
  have hx4 : 4*(x:ℝ) < ((k:ℝ)+2)^2 := by exact_mod_cast hx
  have hs := Real.sq_sqrt (Nat.cast_nonneg x)
  have hs' : 2*Real.sqrt (x:ℝ) < (k:ℝ)+2 := by
    by_contra! h
    nlinarith [sq_le_sq₀ (by positivity : (0:ℝ) ≤ (k:ℝ)+2) (by positivity : (0:ℝ) ≤ 2*Real.sqrt x) |>.2 h]
  have ht : 1 ≤ Real.sqrt (x:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    have : 0 < x := by omega
    exact_mod_cast this
  nlinarith [mul_nonneg (sub_nonneg.mpr hs'.le)
    (show (0:ℝ) ≤ (k:ℝ) + (2*Real.sqrt x - 2) by linarith [Nat.cast_nonneg (α := ℝ) k])]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a189027.main := by
  intro h₁ h₂ h₃ n _
  obtain ⟨K, h⟩ := block_count h₁ h₂ h₃ n
  apply least_of_tail (M := (K+1)^2)
  intro x hx
  have h0 : K+1 ≤ Nat.sqrt (4*x) := Nat.le_sqrt'.mpr (by omega)
  let k := Nat.sqrt (4*x) - 1
  have h1 : k+1 = Nat.sqrt (4*x) := by dsimp [k]; omega
  have h2 : (k+1)^2 ≤ 4*x := by rw [h1]; exact Nat.le_sqrt'.mp le_rfl
  have h3 : 4*x < (k+2)^2 := by
    rw [show k+2 = (Nat.sqrt (4*x)).succ by omega, pow_two]
    exact Nat.lt_succ_sqrt _
  exact (h k (by omega)).trans (in_window h2 h3)

end OMA.R_oeis_a189027_R1
