import OMAStatements.S_oeis_a133411
-- Problem: oeis-a133411
-- Credit: @drdedge

/-!
At index 20, A133411 has 7680 divisors. The divisor counts of A019505
increase strictly and pass from 6912 to 8064 at indices 47 and 48.
The finite computations below certify the minima in both OEIS recurrences.
-/
open Nat renaming mul_le_mul → mLE, le_of_succ_le_succ → unS, prime_of_mem_primeFactors → pfP, log → lg
open List
open OMA.S_oeis_a133411
open List renaming mem_cons_of_mem → pushM, pairwise_cons → pc


-- Moving the prime factors onto the first consecutive primes preserves the
-- divisor count and can only decrease the represented integer.
abbrev Lq := List ℕ
def ps : Lq := [2,3,5,7,11,13,17,19,23,29,31,37]
def wg (ps es : Lq) : ℕ := ((ps.zip es).map λ pe ↦ pe.1 ^ pe.2).prod
def wc (es : Lq) : ℕ := (es.map (· + 1)).prod

def ng (lo : ℕ) : Lq → Prop
  | [] => True
  | p :: t => (∀ q : Fin p, lo ≤ q.val → ¬ q.val.Prime) ∧ ng (p+1) t

lemma canonB (cs xs : Lq) (lo : ℕ) (f : ℕ → ℕ)
    (hg : ng lo cs) (ho : xs.Pairwise (· < ·))
    (hx : ∀ x ∈ xs, lo ≤ x ∧ x.Prime ∧ 0 < f x) :
    wg cs (xs.map f) ≤ (xs.map λ x ↦ x ^ f x).prod ∧
    (cs.length ≤ xs.length → cs.prod ≤ (xs.map λ x ↦ x ^ f x).prod) := by
  induction cs generalizing xs lo with
  | nil =>
    have hpos : 0 < (xs.map λ x ↦ x ^ f x).prod := by
      apply prod_pos
      intro z hz
      obtain ⟨x, hmem, rfl⟩ := mem_map.1 hz
      exact pow_pos (hx x hmem).2.1.pos _
    simp [wg]; exact hpos
  | cons p cs ih =>
    cases xs with
    | nil => simp [wg]
    | cons x xs =>
      obtain ⟨hgap, htail⟩ := hg
      obtain ⟨hl, hp, hf⟩ := hx x mem_cons_self
      have hpx : p ≤ x := by
        by_contra! hl'
        exact hgap ⟨x, hl'⟩ hl hp
      obtain ⟨hlt, hsorted⟩ := pc.1 ho
      obtain ⟨hweight,hprod⟩ := ih xs (p+1) htail hsorted (by
        intro y hy
        obtain ⟨_,hpy,hfy⟩ := hx y (pushM _ hy)
        exact ⟨by have := hlt y hy; omega, hpy,hfy⟩)
      constructor
      · exact mLE (Nat.pow_le_pow_left hpx _) hweight
      · intro hlen
        have he : p ≤ x ^ f x := hpx.trans (Nat.le_self_pow hf.ne' x)
        exact mLE he (hprod (unS hlen))

lemma cpr {n : ℕ} (hn : 0 < n) (hu : n ≤ 2300000000000) :
    ∃ es : Lq, es.length ≤ ps.length ∧ (∀ e ∈ es, 0 < e) ∧
      wg ps es ≤ n ∧ wc es = n.divisors.card := by
  let xs := n.primeFactors.sort
  let f := λ p ↦ n.factorization p
  have hmem {x : ℕ} (hx : x ∈ xs) : x ∈ n.primeFactors := (Finset.mem_sort _).1 hx
  have hfac (x : ℕ) (hx : x ∈ xs) : 0 < f x :=
    (pfP (hmem hx)).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors (hmem hx))
  have hprod (g : ℕ → ℕ) : (xs.map g).prod = n.primeFactors.prod g :=
    ((n.primeFactors.sort_perm_toList (· ≤ ·)).map g).prod_eq.trans
      (Finset.prod_map_toList _ _)
  have heq : (xs.map λ x ↦ x ^ f x).prod = n :=
    (hprod _).trans (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hg : ng 0 ps := by simp only [ps,ng]; decide +kernel
  obtain ⟨hweight,hlen⟩ := canonB ps xs 0 f hg n.primeFactors.sortedLT_sort.pairwise
    (λ x hx ↦ ⟨Nat.zero_le _,pfP (hmem hx), hfac x hx⟩)
  rw [heq] at hweight hlen
  refine ⟨xs.map f, ?_, ?_, hweight, ?_⟩
  · rw [length_map]
    by_contra! h
    have := hlen h.le
    have hlarge : 2300000000000 < ps.prod := by decide +kernel
    omega
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_map.1 he
    exact hfac _ hp
  · simpa only [wc, map_map, Nat.card_divisors hn.ne', Function.comp_def]
      using hprod (λ x ↦ f x + 1)

lemma pwB (p : ℕ) (qs es : Lq)
    (hl : es.length ≤ qs.length) (hq : ∀ q ∈ qs, p ≤ q) :
    p ^ es.sum ≤ wg qs es := by
  induction es generalizing qs with
  | nil => cases qs <;> simp [wg]
  | cons e es ih =>
    cases qs with
    | nil => simp at hl
    | cons q qs =>
      change p ^ (e + es.sum) ≤ q ^ e * wg qs es
      rw [pow_add]
      exact mLE (Nat.pow_le_pow_left (hq q mem_cons_self) _)
        (ih qs (unS hl) λ r hr ↦ hq r (pushM _ hr))

-- For each of the first twelve primes, fix the exponent that maximizes
-- (e+1)^5/p^e on the range of exponents under consideration.
def pk (p : ℕ) : ℕ :=
  if p = 2 then 6 else if p = 3 then 4 else if p ≤ 7 then 2 else if p ≤ 31 then 1 else 0
def n5 (qs : Lq) := (qs.map λ p ↦ (pk p + 1)^5).prod
def d5 (qs : Lq) := (qs.map λ p ↦ p ^ pk p).prod

lemma pkB {p e : ℕ} (hp : p ∈ ps) (he : e ≤ 41) :
    (e + 1)^5 * p ^ pk p ≤ p^e * (pk p + 1)^5 := by
  have h : ∀ p ∈ ps, ∀ e ∈ range 42,
      (e + 1)^5 * p ^ pk p ≤ p^e * (pk p + 1)^5 := by decide +kernel
  exact h p hp e (mem_range.2 (by omega))

lemma bd5 (qs es : Lq) (hs : qs ⊆ ps)
    (hl : es.length ≤ qs.length) (he : es.sum ≤ 41) :
    wc es ^ 5 * d5 qs ≤ wg qs es * n5 qs := by
  induction qs generalizing es with
  | nil =>
    have : es = [] := length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    subst es
    simp [wc, wg, n5, d5]
  | cons p qs ih =>
    have hp := hs mem_cons_self
    have hq : qs ⊆ ps := λ _ h ↦ hs (pushM _ h)
    cases es with
    | nil =>
      have h := mLE (pkB (e:=0) hp (by decide)) (ih [] hq (by simp) (by simp))
      simpa [wc, wg, n5, d5] using h
    | cons e es =>
      change e + es.sum ≤ 41 at he
      have h := mLE (pkB (e:=e) hp (by omega))
        (ih es hq (unS hl) (by omega))
      change ((e+1) * wc es)^5 * (p ^ pk p * d5 qs) ≤
        (p^e * wg qs es) * ((pk p + 1)^5 * n5 qs)
      simpa only [mul_pow, mul_comm, mul_left_comm, mul_assoc] using h

-- The residual budget b bounds the product of the remaining prime powers.
-- The fifth-power bound can rule out a whole branch. Otherwise enumerate
-- each feasible positive exponent of p.
def bc : Lq → ℕ → ℕ → ℕ → Bool
  | [], _, c, d => decide (c < d)
  | p :: qs, b, c, d =>
    let k := lg p b
    decide (c^5 * b * n5 (p::qs) < d^5 * d5 (p::qs)) ||
      (decide (c < d) && (range k).all λ i ↦
        bc qs (b / p ^ (i+1)) (c * (i+2)) d)

lemma okB (qs es : Lq) (b c d : ℕ)
    (hs : qs.Pairwise (· ≤ ·)) (hp : ∀ p ∈ qs, 1 < p)
    (hl : es.length ≤ qs.length) (he : ∀ e ∈ es, 0 < e)
    (hsub : qs ⊆ ps) (hcap : es.sum ≤ 41)
    (hw : wg qs es ≤ b) (hh : bc qs b c d = true) :
    c * wc es < d := by
  induction qs generalizing es b c with
  | nil =>
    have : es = [] := by simpa using hl
    subst es
    simpa [bc, wc] using hh
  | cons p qs ih =>
    have hp' := hp p mem_cons_self
    have hmin : ∀ q ∈ (p :: qs), p ≤ q := by
      simpa using (pc.1 hs).1
    have hpw := (pwB p (p :: qs) es hl hmin).trans hw
    have hb : b ≠ 0 := by have := Nat.pow_pos (show 0 < p by omega) (n:=es.sum); omega
    have hsum := (Nat.le_log_iff_pow_le hp' hb).2 hpw
    simp [bc] at hh
    rcases hh with h | ⟨hc,h⟩
    · by_contra! hge
      apply h.not_ge
      have f := bd5 _ _ hsub hl hcap
      calc
        _ ≤ (c * wc es)^5 * d5 (p::qs) := by gcongr
        _ ≤ _ := by rw [mul_pow, mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ (f.trans (Nat.mul_le_mul_right _ hw))
    · cases es with
      | nil => simpa [wc] using hc
      | cons e es =>
        have hepos := he e mem_cons_self
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hepos)
        have hi : i < lg p b := by
          change i + 1 + es.sum ≤ lg p b at hsum
          omega
        have hchk := h i hi
        change p ^ (i+1) * wg qs es ≤ b at hw
        have hw' : wg qs es ≤ b / p ^ (i+1) :=
          (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).2 (by simpa [mul_comm] using hw)
        have hrec := ih es _ _ (pc.1 hs).2
          (λ q hq ↦ hp q (pushM _ hq))
          (unS hl) (λ t ht ↦ he t (pushM _ ht))
          (λ _ ht ↦ hsub (pushM _ ht))
          ((Nat.le_add_left es.sum (i+1)).trans hcap) hw' hchk
        simpa [wc, mul_assoc] using hrec

lemma resB {N D : ℕ} (hcap : N ≤ 2300000000001)
    (hc : bc ps (N-1) 1 D = true) :
    ∀ m : ℕ, 0 < m → m < N → m.divisors.card < D := by
  intro m hm hn
  obtain ⟨es,hl,he,hw,hd⟩ := cpr hm (by omega)
  have hmin : ∀ p ∈ ps, 1 < p := by decide
  have hpow := (pwB 2 ps es hl hmin).trans hw
  have hsum : es.sum ≤ 41 := by
    by_contra! hlt
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hlt
    omega
  have := okB ps es (N-1) 1 D (by decide) hmin hl he (λ _ h ↦ h) hsum
    (hw.trans (by omega)) hc
  simpa [hd] using this

def fc (n : ℕ) := n.primeFactors.prod λ p ↦ n.factorization p + 1

lemma tf {n : ℕ} (h : 0 < n) : n.divisors.card = fc n := Nat.card_divisors h.ne'

-- Consecutive entries have small ratios. In each code the low byte
-- is the numerator and the remaining part is the denominator minus one.
def rt (m : Nat) (xs : Lq) :=
  xs.scanl (λ n c ↦ n * (c % 256) / (c / 256 + 1)) m

def L := rt 1 [2, 2, 259, 2, 2, 2, 773, 2, 2, 259, 2, 775, 2, 2, 2, 2, 1803, 2, 2, 2, 259, 2, 1805, 2, 2, 2, 2, 773, 2, 2321, 2, 2, 773, 2, 2323, 2, 2, 773, 2, 2, 775, 2, 3351, 2, 2, 775, 1548] ++
  rt 1680 [355, 564, 2, 1023, 19, 23, 1032, 783]

lemma hc : ∀ n ∈ L, IsHC n := λ n h ↦ by
  have ⟨x, y, z⟩ := (by decide +kernel : ∀ n ∈ L, 0 < n ∧ n ≤ 2300000000001 ∧ bc ps (n - 1) 1 (fc n)) n h
  exact ⟨x, λ m p q ↦ (resB y z m p q).trans_eq (tf x).symm⟩

lemma B : ∀ i < 47, b (i + 1) = L[i]!
  | 0, _ => rfl
  | i + 1, h => by
    have ⟨p, q⟩ := (by decide +kernel : ∀ i < 46, L[i+1]! ∈ L ∧ 0 < L[i]! ∧ fc L[i+1]! = fc (2 * L[i]!)) i (by omega)
    have r := hc _ p
    rw [← tf r.1, ← tf (by omega), ← B i (by omega)] at q
    exact IsLeast.csInf_eq ⟨⟨r.1, q.2⟩, λ m g ↦ le_of_not_gt λ l ↦ (r.2 m g.1 l).ne (g.2.trans q.2.symm)⟩

def I (i : ℕ) := L[[0,1,2,4,5,6,9,11,14,15,16,20,22,26,27,32,37,40,45,47][i]!]!

lemma A : ∀ i < 20, a (i + 1) = I i
  | 0, _ => rfl
  | i + 1, h => by
    have ⟨p, q, r, s⟩ := (by decide +kernel : ∀ i < 19, I (i+1) ∈ L ∧ I i ∣ I (i+1) ∧ I i < I (i+1) ∧ ∀ k < I (i+1) / I i, 1 < k → ∃ w ∈ L, w < I i * k ∧ fc (I i * k) ≤ fc w) i (by omega)
    rw [← A i (by omega)] at q r s
    refine IsLeast.csInf_eq ⟨⟨hc _ p, q, r⟩, ?_⟩
    rintro _ ⟨g, ⟨k, rfl⟩, l⟩
    by_contra! o
    have ⟨w, x, y, z⟩ := s k (by rwa [Nat.lt_div_iff_mul_lt' q]) (by by_contra! t; interval_cases k <;> omega)
    have x := (hc w x).1
    have := g.2 w x y
    have := tf x
    have := tf g.1
    omega

lemma D {i} (h : 0 < b (i + 47)) : 0 < b (i + 48) ∧ (b (i + 48)).divisors.card = (2 * b (i + 47)).divisors.card := Nat.sInf_mem (s := {m | 0 < m ∧ m.divisors.card = _}) ⟨2 * b (i + 47), by simp [h]⟩

lemma C : ∀ i, 0 < b (i + 47) ∧ 7680 < (2 * b (i + 47)).divisors.card
  | 0 => by
    rw [B 46 (by omega), tf (by decide)]
    decide +kernel
  | i + 1 => by
    have ⟨p, q⟩ := C i
    have ⟨r, s⟩ := D p
    exact ⟨r, (s ▸ q).trans_le (Finset.card_le_card (Nat.divisors_subset_of_dvd (mul_pos two_pos r).ne' ⟨2, by ring⟩))⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a133411.main) := by
  intro h
  obtain ⟨m, u, e⟩ := h 20 (by decide)
  rw [A 19 (by omega)] at e
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' u
  by_cases l : m < 47
  · rw [B m l] at e
    exact (by decide +kernel : ∀ m < 47, L[m]! ≠ I 19) m l e
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 l)
    have q : fc (I 19) = 7680 := by decide +kernel
    rw [← tf (by decide), ← e] at q
    exact ((C m).2.trans_eq ((D (C m).1).2.symm.trans q)).false
