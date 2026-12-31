import OMAReductions.R_oeis_a308342_R1

-- Reduction oeis-a308342.R1.H2.R1 of step oeis-a308342.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a308342_R1_H2_R1
open OMA.S_oeis_a308342

/-
Write B(x) = x φ(2x). The kernel certificates below cover n through
one million and give all-even witnesses for even n through two million
in the requested tail. Doubling all three even arguments multiplies
the represented integer by four, removing every further multiple of 8
by descent.

For the remaining n put w = 1 for odd n and 2 for even n. Form the
set s of odd triangular indices t for which the residual is a sum
B(x) + B(y). Keep the indicated congruence and remove indices with
a proper divisor at most 10 or at most the fourth root of k.
A prime index p gives the desired triple (p,2x,2y) or (2p,2x,2y).

The two estimates are open. H1 is a sieve estimate on s with no
primality requirement. Only divisors between the fourth and cube
roots of k can contribute. H2 is a separate upper bound on products
of two primes p ≤ q with p above the cube root of k. Each product
is counted once, including squares. Together the bounds leave an
index outside both classes. In particular they allow the additive
support B+B to be studied independently of the ordering of triples.

Numerical tests of both bounds passed for every required n with
1000000 < n/w ≤ 2000000, and for samples beyond. The proof of
the reduction uses only the formal hypotheses and kernel checks.
-/

def H1 : Prop :=
  ∀ n : ℕ, 1000000 * (if 2 ∣ n then 2 else 1) < n → ¬8 ∣ n →
    let w := if 2 ∣ n then 2 else 1
    let k := Nat.sqrt (2*n / w) + 1
    let s : Set ℕ := {t | 3 ≤ t ∧ t ≤ k ∧ Odd t ∧
      (∀ d : ℕ, 1 < d → d ∣ t → (d ≤ 10 ∨ d^4 ≤ k) → d = t) ∧
      (2*w) ∣ n - w * (t*(t-1)/2) ∧
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
        w * (t*(t-1)/2) + x*(2*x).totient + y*(2*y).totient = n}
    2 * {t ∈ s | ∃ d : ℕ, 1 < d ∧ d < t ∧ d ∣ t ∧ d^3 ≤ k}.ncard < s.ncard

def H2 : Prop :=
  ∀ n : ℕ, 1000000 * (if 2 ∣ n then 2 else 1) < n → ¬8 ∣ n →
    let w := if 2 ∣ n then 2 else 1
    let k := Nat.sqrt (2*n / w) + 1
    let s : Set ℕ := {t | 3 ≤ t ∧ t ≤ k ∧ Odd t ∧
      (∀ d : ℕ, 1 < d → d ∣ t → (d ≤ 10 ∨ d^4 ≤ k) → d = t) ∧
      (2*w) ∣ n - w * (t*(t-1)/2) ∧
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
        w * (t*(t-1)/2) + x*(2*x).totient + y*(2*y).totient = n}
    2 * {ab : ℕ × ℕ | ab.1.Prime ∧ ab.2.Prime ∧ ab.1 ≤ ab.2 ∧
      k < ab.1^3 ∧ ab.1 * ab.2 ∈ s}.ncard ≤ s.ncard

lemma mul_dvd {x y : ℕ} (hx : 0 < x) (h : x ∣ y) :
    Nat.totient (x*y) = x * Nat.totient y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases he : x = 1
    · simp [he]
    obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨k, rfl⟩ := hp'
    have hk : 0 < k := Nat.pos_of_mul_pos_left hx
    have hk' : k < p*k := by nlinarith [hp.two_le]
    have hd : k ∣ y := dvd_trans (dvd_mul_left k p) h
    have hpd : p ∣ y := dvd_trans (dvd_mul_right p k) h
    rw [mul_assoc, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_right hpd k),
      ih k hk' hk hd, mul_assoc]

lemma formula {x : ℕ} (hx : 0 < x) : Nat.totient (x^2) = x * Nat.totient x := by
  rw [sq, mul_dvd hx (dvd_refl x)]

lemma bound {x : ℕ} (hx : 0 < x) : x ≤ Nat.totient (x^2) := by
  rw [formula hx]
  exact Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr hx)

lemma finite (n : ℕ) : Set.Finite {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2} := by
  have h := Set.finite_Iic (2*n)
  apply (h.prod (h.prod h)).subset
  rintro ⟨x,y,z⟩ ⟨hx,hxy,hyz,he⟩
  change 0 < x at hx
  change x ≤ y at hxy
  change y ≤ z at hyz
  change Nat.totient (x^2) + Nat.totient (y^2) + Nat.totient (z^2) = 2*n at he
  change x ≤ 2*n ∧ y ≤ 2*n ∧ z ≤ 2*n
  have := bound (show 0 < z by omega)
  omega

lemma ordered {n x y z : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z)
    (he : Nat.totient (x^2) + Nat.totient (y^2) + Nat.totient (z^2) = 2*n) : 0 < a n :=
  (Set.ncard_pos (finite n)).2 ⟨(x,y,z), hx, hxy, hyz, he⟩

lemma witness {n x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : Nat.totient (x^2) + Nat.totient (y^2) + Nat.totient (z^2) = 2*n) : 0 < a n := by
  rcases le_total x y with hxy|hyx
  · rcases le_total y z with hyz|hzy
    · exact ordered hx hxy hyz he
    rcases le_total x z with hxz|hzx
    · exact ordered hx hxz hzy (by omega)
    · exact ordered hz hzx hxy (by omega)
  · rcases le_total x z with hxz|hzx
    · exact ordered hy hyx hxz (by omega)
    rcases le_total y z with hyz|hzy
    · exact ordered hy hyz hzx (by omega)
    · exact ordered hz hzy hyx (by omega)

lemma twice_even (x : ℕ) : (2*x) * (2*(2*x)).totient = 4 * (x * (2*x).totient) := by
  rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_right 2 x)]
  ring

lemma by_halves {n x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x*x.totient + y*y.totient + z*z.totient = 2*n) : 0 < a n := by
  apply witness hx hy hz
  rw [formula hx,formula hy,formula hz]
  exact h

lemma half_eq {x : ℕ} (hx : 2 ≤ x) : 2 * (x*x.totient/2) = x*x.totient := by
  have he := Nat.totient_even (show 2 < x^2 by nlinarith)
  rw [formula (by omega)] at he
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp he)

lemma even_eq {x : ℕ} (hx : 2 ≤ x) : 2 * (x*(2*x).totient/2) = x*(2*x).totient := by
  have hd := even_iff_two_dvd.mp (Nat.totient_even (show 2 < 2*x by omega))
  exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right hd x)

lemma even_witness {n : ℕ} (h : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    x*(2*x).totient + y*(2*y).totient + z*(2*z).totient = n) : 0 < a n := by
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
  apply by_halves (by positivity : 0 < 2*x) (by positivity : 0 < 2*y) (by positivity : 0 < 2*z)
  rw [mul_assoc 2 x, mul_assoc 2 y, mul_assoc 2 z]
  omega

/- A kernel check of two intervals by bit sets. Adding a summand
   amounts to shifting the previous bit set by its weight. -/
set_option maxHeartbeats 3800000 in
set_option maxRecDepth 12000 in
lemma certificates :
    (∀ n : ℕ, 5 ≤ n → n ≤ 1000000 → 0 < a n) ∧
    (∀ n : ℕ, 60 ≤ n → n ≤ 2000000 → 2 ∣ n →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x*(2*x).totient + y*(2*y).totient + z*(2*z).totient = n) := by
  let phi : ℕ → ℕ → ℕ := fun fuel x =>
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun _ prev m =>
        if m ≤ 1 then 1 else
        let p := m.minFac
        let k := m / p
        (if p ∣ k then p else p-1) * prev k)
      fuel x

  have step_phi (fuel x : ℕ) :
      phi (fuel+1) x = if x ≤ 1 then 1 else
        let p := x.minFac
        let k := x / p
        (if p ∣ k then p else p-1) * phi fuel k := rfl

  have phi_correct (fuel x : ℕ) (hx : 0 < x) (hu : x ≤ 2^fuel) :
      phi fuel x = x.totient := by
    induction fuel generalizing x with
    | zero =>
      rw [pow_zero] at hu
      have he : x = 1 := by omega
      rw [he, Nat.totient_one]
      rfl
    | succ f ih =>
      rw [step_phi]
      by_cases h : x ≤ 1
      · rw [if_pos h, show x = 1 by omega, Nat.totient_one]
      rw [if_neg h]
      let p := x.minFac
      let k := x/p
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have he : p*k=x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
      have hk : 0 < k := Nat.pos_of_mul_pos_left (he.symm ▸ hx)
      have hm : k ≤ 2^f := by
        have ht := Nat.mul_le_mul_right k hp.two_le
        rw [pow_succ] at hu
        omega
      change (if p ∣ k then p else p-1) * phi f k = _
      rw [ih k hk hm]
      by_cases hd : p ∣ k
      · rw [if_pos hd, ← Nat.totient_mul_of_prime_of_dvd hp hd, he]
      · have hpt : p.totient = p-1 := by
          simpa using Nat.totient_prime_pow hp (show 0 < 1 by decide)
        rw [if_neg hd, ← hpt, ← Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hd), he]

  let mix (b : ℕ) (xs : List ℕ) : ℕ :=
    xs.foldr (fun x acc => (b <<< x) ||| acc) 0

  let triple (u : List ℕ) := mix (mix (mix 1 u) u) u

  have read_bit {b n : ℕ} {u : List ℕ} (h : (mix b u).testBit n = true) :
      ∃ v ∈ u, ∃ r, n = v+r ∧ b.testBit r = true := by
    induction u with
    | nil => simp [mix] at h
    | cons x u ih =>
      change ((b <<< x) ||| mix b u).testBit n = true at h
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at h
      rcases h with h|h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨x,List.mem_cons_self, n-x,by omega,h.2⟩
      · obtain ⟨v,hv,r,hr,hbr⟩ := ih h
        exact ⟨v,List.mem_cons_of_mem _ hv,r,hr,hbr⟩

  have read_triple {u : List ℕ} {n : ℕ} (h : (triple u).testBit n = true) :
      ∃ x ∈ u, ∃ y ∈ u, ∃ z ∈ u, x+y+z = n := by
    obtain ⟨x,hx,i,he,hi⟩ := read_bit h
    obtain ⟨y,hy,j,hf,hj⟩ := read_bit hi
    obtain ⟨z,hz,k,hg,hk⟩ := read_bit hj
    have hk0 : k = 0 := by
      have : (2^0:ℕ).testBit k = true := hk
      rw [Nat.testBit_two_pow, decide_eq_true_eq] at this
      exact this.symm
    exact ⟨x,hx,y,hy,z,hz,by omega⟩

  have scanned {u : List ℕ} {n a b : ℕ}
      (h : ((triple u >>> a) &&& ((1 <<< b) - 1)) = ((1 <<< b) - 1))
      (lo : a ≤ n) (hi : n < a+b) : (triple u).testBit n = true := by
    have he := congrArg (fun j : ℕ => j.testBit (n-a)) h
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      Nat.add_sub_of_le lo, decide_eq_true (show n - a < b by omega), Bool.and_true] at he
    exact he

  let fshort : List ℕ := (List.range 1099).map (fun i => (i+2) * phi 13 (i+2) / 2)

  let feven : List ℕ := (List.range 1049).map (fun i => (i+2) * phi 13 (2*(i+2)) / 2)

  have cover_short : (triple fshort >>> 5) &&& ((1 <<< 999996) - 1) = ((1 <<< 999996) - 1) := by
    dsimp only [triple, mix, fshort, phi]
    decide +kernel

  have cover_even : (triple feven >>> 30) &&& ((1 <<< 999971) - 1) = ((1 <<< 999971) - 1) := by
    dsimp only [triple, mix, feven, phi]
    decide +kernel

  have small {n : ℕ} (hn : 5 ≤ n) (hu : n ≤ 1000000) : 0 < a n := by
    obtain ⟨a,ha,b,hb,c,hc,h⟩ := read_triple (scanned cover_short hn (by omega))
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hb
    obtain ⟨k,hk',rfl⟩ := List.mem_map.mp hc
    simp only [List.mem_range] at hi' hj' hk'
    rw [phi_correct _ _ (by omega) (by norm_num; omega),
      phi_correct _ _ (by omega) (by norm_num; omega),
      phi_correct _ _ (by omega) (by norm_num; omega)] at h
    apply by_halves (by omega : 0 < i+2) (by omega : 0 < j+2) (by omega : 0 < k+2)
    have hi := half_eq (show 2 ≤ i+2 by omega)
    have hj := half_eq (show 2 ≤ j+2 by omega)
    have hk := half_eq (show 2 ≤ k+2 by omega)
    omega

  have small_even {n : ℕ} (hn : 60 ≤ n) (hu : n ≤ 2000000) (he : 2 ∣ n) :
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x*(2*x).totient + y*(2*y).totient + z*(2*z).totient = n := by
    obtain ⟨m,rfl⟩ := he
    obtain ⟨a,ha,b,hb,c,hc,h⟩ := read_triple (scanned cover_even
      (show 30 ≤ m by omega) (by omega))
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hb
    obtain ⟨k,hk',rfl⟩ := List.mem_map.mp hc
    simp only [List.mem_range] at hi' hj' hk'
    rw [phi_correct _ _ (by omega) (by norm_num; omega),
      phi_correct _ _ (by omega) (by norm_num; omega),
      phi_correct _ _ (by omega) (by norm_num; omega)] at h
    refine ⟨i+2,j+2,k+2,by omega,by omega,by omega,?_⟩
    have hi := even_eq (show 2 ≤ i+2 by omega)
    have hj := even_eq (show 2 ≤ j+2 by omega)
    have hk := even_eq (show 2 ≤ k+2 by omega)
    omega

  exact ⟨fun _ => small,fun _ => small_even⟩

/- If the least divisor of a composite t is above the cube root of k,
   its cofactor must be prime. The square case is allowed. -/
lemma count_factor_pairs (s : Set ℕ) (k : ℕ) (hs : ∀ t ∈ s, 3 ≤ t ∧ t ≤ k)
    (lo : 2 * {t ∈ s | ∃ d : ℕ, 1 < d ∧ d < t ∧ d ∣ t ∧ d^3 ≤ k}.ncard < s.ncard)
    (hi : 2 * {ab : ℕ × ℕ | ab.1.Prime ∧ ab.2.Prime ∧ ab.1 ≤ ab.2 ∧
      k < ab.1^3 ∧ ab.1 * ab.2 ∈ s}.ncard ≤ s.ncard) :
    ∃ t ∈ s, t.Prime := by
  let u := {t ∈ s | ∃ d : ℕ, 1 < d ∧ d < t ∧ d ∣ t ∧ d^3 ≤ k}
  let w := {ab : ℕ × ℕ | ab.1.Prime ∧ ab.2.Prime ∧ ab.1 ≤ ab.2 ∧
    k < ab.1^3 ∧ ab.1 * ab.2 ∈ s}
  change 2 * u.ncard < s.ncard at lo
  change 2 * w.ncard ≤ s.ncard at hi
  have hf := Set.finite_Iic k
  have hu : u.Finite := hf.subset fun t ht => (hs t ht.1).2
  have hw : w.Finite := by
    apply (hf.prod hf).subset
    rintro ⟨a,b⟩ ⟨ha,hb,_,_,ht⟩
    have h := (hs _ ht).2
    exact ⟨(Nat.le_mul_of_pos_right a hb.pos).trans h, (Nat.le_mul_of_pos_left b ha.pos).trans h⟩
  by_contra! hn
  let mul := fun ab : ℕ × ℕ => ab.1*ab.2
  have sub : s ⊆ u ∪ mul '' w := by
    intro t ht
    obtain ⟨ht3,htk⟩ := hs t ht
    let p := t.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpt : p < t := (Nat.not_prime_iff_minFac_lt (by omega)).mp (hn t ht)
    by_cases hc : p^3 ≤ k
    · exact Or.inl ⟨ht,p,hp.one_lt,hpt,Nat.minFac_dvd t,hc⟩
    obtain ⟨q,he⟩ := Nat.minFac_dvd t
    change t = p*q at he
    have hq : 2 ≤ q := by
      by_contra! h
      have : q = 0 ∨ q = 1 := by omega
      rcases this with h0|h1
      · rw [h0, mul_zero] at he; omega
      · rw [h1, mul_one] at he; omega
    have hd : q ∣ t := he.symm ▸ dvd_mul_left q p
    have hpq : p ≤ q := Nat.minFac_le_of_dvd hq hd
    have hq' : q.Prime := by
      by_contra hnp
      have hr : q.minFac.Prime := Nat.minFac_prime (by omega)
      have hl : p ≤ q.minFac :=
        Nat.minFac_le_of_dvd hr.two_le ((Nat.minFac_dvd q).trans hd)
      have hsq : p^2 ≤ q := (Nat.pow_le_pow_left hl 2).trans
        (Nat.minFac_sq_le_self (by omega) hnp)
      apply hc
      calc
        p^3 = p*p^2 := by ring
        _ ≤ p*q := Nat.mul_le_mul_left p hsq
        _ = t := he.symm
        _ ≤ k := htk
    refine Or.inr ⟨(p,q), ⟨hp,hq',hpq,lt_of_not_ge hc,?_⟩, he.symm⟩
    change p*q ∈ s
    rw [← he]
    exact ht
  have hcard : s.ncard ≤ u.ncard + w.ncard :=
    ((Set.ncard_le_ncard sub (hu.union (hw.image mul))).trans (Set.ncard_union_le _ _)).trans
      (Nat.add_le_add_left (Set.ncard_image_le hw) _)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a308342_R1.H2 := by
  intro low high
  let E (n : ℕ) : Prop := ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    x*(2*x).totient + y*(2*y).totient + z*(2*z).totient = n
  have core (n : ℕ) (hn : 1000000 * (if 2 ∣ n then 2 else 1) < n) (hd : ¬8 ∣ n) :
      (2 ∣ n → E n) ∧ (¬2 ∣ n → 0 < a n) := by
    let w := if 2 ∣ n then 2 else 1
    let k := Nat.sqrt (2*n / w) + 1
    let s : Set ℕ := {t | 3 ≤ t ∧ t ≤ k ∧ Odd t ∧
      (∀ d : ℕ, 1 < d → d ∣ t → (d ≤ 10 ∨ d^4 ≤ k) → d = t) ∧
      (2*w) ∣ n - w * (t*(t-1)/2) ∧
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧
        w * (t*(t-1)/2) + x*(2*x).totient + y*(2*y).totient = n}
    obtain ⟨p,h,hp⟩ := count_factor_pairs s k (fun _ ht => ⟨ht.1,ht.2.1⟩)
      (low n hn hd) (high n hn hd)
    obtain ⟨_,_,ho,_,_,x,y,hx,hy,hs⟩ := h
    have ht : 2 * (p*(p-1)/2) = p*(p-1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self p))
    have hφ : p.totient = p-1 := by
      simpa using Nat.totient_prime_pow hp (show 0 < 1 by decide)
    unfold w at hs
    constructor
    · intro he
      rw [if_pos he, ht] at hs
      refine ⟨p,x,y,hp.pos,hx,hy,?_⟩
      rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho), Nat.totient_two, one_mul, hφ]
      exact hs
    · intro he
      rw [if_neg he, one_mul] at hs
      apply by_halves hp.pos (by positivity : 0 < 2*x) (by positivity : 0 < 2*y)
      rw [hφ, mul_assoc 2 x, mul_assoc 2 y]
      omega
  have lift (n : ℕ) (h : E n) : E (4*n) := by
    obtain ⟨x,y,z,hx,hy,hz,he⟩ := h
    refine ⟨2*x,2*y,2*z,by positivity,by positivity,by positivity,?_⟩
    rw [twice_even x, twice_even y, twice_even z]
    omega
  obtain ⟨hs,he⟩ := certificates
  have evens : ∀ n : ℕ, 60 ≤ n → 2 ∣ n → E n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hn2
      by_cases hb : n ≤ 2000000
      · exact he n hn hb hn2
      by_cases hd : 8 ∣ n
      · obtain ⟨j,rfl⟩ := hd
        rw [show 8*j = 4*(2*j) by omega]
        exact lift _ (ih (2*j) (by omega) (by omega) (dvd_mul_right 2 j))
      exact (core n (by rw [if_pos hn2]; omega) hd).1 hn2
  intro n hn
  by_cases hn2 : 2 ∣ n
  · exact even_witness (evens n (by omega) hn2)
  by_cases hb : n ≤ 1000000
  · exact hs n (by omega) hb
  exact (core n (by rw [if_neg hn2]; omega) (by omega)).2 hn2

end OMA.R_oeis_a308342_R1_H2_R1
