import OMAStatements.S_oeis_a133411
-- Problem: oeis-a133411
-- Credit: @drdedge

/-!
At index 20, A133411 has 7680 divisors. The divisor counts of A019505
increase strictly and pass from 6912 to 8064 at indices 47 and 48.
The finite computations below certify the minima in both OEIS recurrences.
-/
open List
open OMA.S_oeis_a133411
abbrev tau (n : ℕ) := n.divisors.card

-- Moving the prime factors onto the first consecutive primes preserves the
-- divisor count and can only decrease the represented integer.
def ps : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37]
def weight (ps es : List ℕ) : ℕ := ((ps.zip es).map fun pe => pe.1 ^ pe.2).prod
def weightCount (es : List ℕ) : ℕ := (es.map (· + 1)).prod

def noGap (lo : ℕ) : List ℕ → Prop
  | [] => True
  | p :: t => (∀ q : Fin p, lo ≤ q.val → ¬ q.val.Prime) ∧ noGap (p+1) t

lemma canon_bounds (cs xs : List ℕ) (lo : ℕ) (f : ℕ → ℕ)
    (hg : noGap lo cs) (ho : xs.Pairwise (· < ·))
    (hx : ∀ x ∈ xs, lo ≤ x ∧ x.Prime ∧ 0 < f x) :
    weight cs (xs.map f) ≤ (xs.map fun x => x ^ f x).prod ∧
    (cs.length ≤ xs.length → cs.prod ≤ (xs.map fun x => x ^ f x).prod) := by
  induction cs generalizing xs lo with
  | nil =>
    have hpos : 0 < (xs.map fun x => x ^ f x).prod := by
      apply prod_pos
      intro z hz
      obtain ⟨x, hmem, rfl⟩ := mem_map.mp hz
      exact pow_pos (hx x hmem).2.1.pos _
    simp [weight]; exact hpos
  | cons p cs ih =>
    cases xs with
    | nil => simp [weight]
    | cons x xs =>
      obtain ⟨hgap, htail⟩ := hg
      obtain ⟨hl, hp, hf⟩ := hx x mem_cons_self
      have hpx : p ≤ x := by
        by_contra! hl'
        exact hgap ⟨x, hl'⟩ hl hp
      obtain ⟨hlt, hsorted⟩ := pairwise_cons.mp ho
      obtain ⟨hweight,hprod⟩ := ih xs (p+1) htail hsorted (by
        intro y hy
        obtain ⟨_,hpy,hfy⟩ := hx y (mem_cons_of_mem _ hy)
        exact ⟨by have := hlt y hy; omega, hpy,hfy⟩)
      constructor
      · exact Nat.mul_le_mul (Nat.pow_le_pow_left hpx _) hweight
      · intro hlen
        have he : p ≤ x ^ f x := hpx.trans (Nat.le_self_pow hf.ne' x)
        exact Nat.mul_le_mul he (hprod (Nat.le_of_succ_le_succ hlen))

lemma compress {n : ℕ} (hn : 0 < n) (hu : n ≤ 2300000000000) :
    ∃ es : List ℕ, es.length ≤ ps.length ∧ (∀ e ∈ es, 0 < e) ∧
      weight ps es ≤ n ∧ weightCount es = tau n := by
  let xs := n.primeFactors.sort
  let f := fun p => n.factorization p
  have hmem {x : ℕ} (hx : x ∈ xs) : x ∈ n.primeFactors := (Finset.mem_sort _).mp hx
  have hfac (x : ℕ) (hx : x ∈ xs) : 0 < f x :=
    (Nat.prime_of_mem_primeFactors (hmem hx)).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors (hmem hx))
  have hprod (g : ℕ → ℕ) : (xs.map g).prod = n.primeFactors.prod g :=
    ((n.primeFactors.sort_perm_toList (· ≤ ·)).map g).prod_eq.trans
      (Finset.prod_map_toList _ _)
  have heq : (xs.map fun x => x ^ f x).prod = n :=
    (hprod _).trans (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hg : noGap 0 ps := by simp only [ps,noGap]; decide +kernel
  obtain ⟨hweight,hlen⟩ := canon_bounds ps xs 0 f hg n.primeFactors.sortedLT_sort.pairwise
    (fun x hx => ⟨Nat.zero_le _,Nat.prime_of_mem_primeFactors (hmem hx), hfac x hx⟩)
  rw [heq] at hweight hlen
  refine ⟨xs.map f, ?_, ?_, hweight, ?_⟩
  · rw [length_map]
    by_contra! h
    have := hlen h.le
    have hlarge : 2300000000000 < ps.prod := by decide +kernel
    omega
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_map.mp he
    exact hfac _ hp
  · simpa only [weightCount, map_map, tau, Nat.card_divisors hn.ne', Function.comp_def]
      using hprod (fun x => f x + 1)

lemma pow_le_weight (p : ℕ) (qs es : List ℕ)
    (hl : es.length ≤ qs.length) (hq : ∀ q ∈ qs, p ≤ q) :
    p ^ es.sum ≤ weight qs es := by
  induction es generalizing qs with
  | nil => cases qs <;> simp [weight]
  | cons e es ih =>
    cases qs with
    | nil => simp at hl
    | cons q qs =>
      change p ^ (e + es.sum) ≤ q ^ e * weight qs es
      rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (hq q mem_cons_self) _)
        (ih qs (Nat.le_of_succ_le_succ hl) fun r hr => hq r (mem_cons_of_mem _ hr))

-- For each of the first twelve primes, fix the exponent that maximizes
-- (e+1)^5/p^e on the range of exponents under consideration.
def peak (p : ℕ) : ℕ :=
  if p = 2 then 6 else if p = 3 then 4 else if p ≤ 7 then 2 else if p ≤ 31 then 1 else 0
def num5 (qs : List ℕ) := (qs.map fun p => (peak p + 1)^5).prod
def den5 (qs : List ℕ) := (qs.map fun p => p ^ peak p).prod

lemma peak_bound {p e : ℕ} (hp : p ∈ ps) (he : e ≤ 41) :
    (e + 1)^5 * p ^ peak p ≤ p^e * (peak p + 1)^5 := by
  have h : ∀ p ∈ ps, ∀ e ∈ range 42,
      (e + 1)^5 * p ^ peak p ≤ p^e * (peak p + 1)^5 := by decide +kernel
  exact h p hp e (mem_range.mpr (by omega))

lemma fifth_bound (qs es : List ℕ) (hs : qs ⊆ ps)
    (hl : es.length ≤ qs.length) (he : es.sum ≤ 41) :
    weightCount es ^ 5 * den5 qs ≤ weight qs es * num5 qs := by
  induction qs generalizing es with
  | nil =>
    have : es = [] := length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst es
    simp [weightCount, weight, num5, den5]
  | cons p qs ih =>
    have hp := hs mem_cons_self
    have hq : qs ⊆ ps := fun _ h => hs (mem_cons_of_mem _ h)
    cases es with
    | nil =>
      have h := Nat.mul_le_mul (peak_bound (e:=0) hp (by decide)) (ih [] hq (by simp) (by simp))
      simpa [weightCount, weight, num5, den5] using h
    | cons e es =>
      change e + es.sum ≤ 41 at he
      have h := Nat.mul_le_mul (peak_bound (e:=e) hp (by omega))
        (ih es hq (Nat.le_of_succ_le_succ hl) (by omega))
      change ((e+1) * weightCount es)^5 * (p ^ peak p * den5 qs) ≤
        (p^e * weight qs es) * ((peak p + 1)^5 * num5 qs)
      simpa only [mul_pow, mul_comm, mul_left_comm, mul_assoc] using h

-- The residual budget b bounds the product of the remaining prime powers.
-- The fifth-power bound can rule out a whole branch. Otherwise enumerate
-- each feasible positive exponent of p.
def boundCheck : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, c, d => decide (c < d)
  | p :: qs, b, c, d =>
    let k := Nat.log p b
    decide (c^5 * b * num5 (p::qs) < d^5 * den5 (p::qs)) ||
      (decide (c < d) && (range k).all fun i =>
        boundCheck qs (b / p ^ (i+1)) (c * (i+2)) d)

lemma boundCheck_sound (qs es : List ℕ) (b c d : ℕ)
    (hs : qs.Pairwise (· ≤ ·)) (hp : ∀ p ∈ qs, 1 < p)
    (hl : es.length ≤ qs.length) (he : ∀ e ∈ es, 0 < e)
    (hsub : qs ⊆ ps) (hcap : es.sum ≤ 41)
    (hw : weight qs es ≤ b) (hh : boundCheck qs b c d = true) :
    c * weightCount es < d := by
  induction qs generalizing es b c with
  | nil =>
    have : es = [] := by simpa using hl
    subst es
    simpa [boundCheck, weightCount] using hh
  | cons p qs ih =>
    have hp' := hp p mem_cons_self
    have hmin : ∀ q ∈ (p :: qs), p ≤ q := by
      simpa using (pairwise_cons.mp hs).1
    have hpw := (pow_le_weight p (p :: qs) es hl hmin).trans hw
    have hb : b ≠ 0 := by have := Nat.pow_pos (show 0 < p by omega) (n:=es.sum); omega
    have hsum := (Nat.le_log_iff_pow_le hp' hb).2 hpw
    simp [boundCheck] at hh
    rcases hh with h | ⟨hc,h⟩
    · by_contra! hge
      apply h.not_ge
      have f := fifth_bound _ _ hsub hl hcap
      calc
        _ ≤ (c * weightCount es)^5 * den5 (p::qs) := by gcongr
        _ ≤ _ := by rw [mul_pow, mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ (f.trans (Nat.mul_le_mul_right _ hw))
    · cases es with
      | nil => simpa [weightCount] using hc
      | cons e es =>
        have hepos := he e mem_cons_self
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hepos)
        have hi : i < Nat.log p b := by
          change i + 1 + es.sum ≤ Nat.log p b at hsum
          omega
        have hchk := h i hi
        change p ^ (i+1) * weight qs es ≤ b at hw
        have hw' : weight qs es ≤ b / p ^ (i+1) :=
          (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).2 (by simpa [mul_comm] using hw)
        have hrec := ih es _ _ (pairwise_cons.mp hs).2
          (fun q hq => hp q (mem_cons_of_mem _ hq))
          (Nat.le_of_succ_le_succ hl) (fun t ht => he t (mem_cons_of_mem _ ht))
          (fun _ ht => hsub (mem_cons_of_mem _ ht))
          ((Nat.le_add_left es.sum (i+1)).trans hcap) hw' hchk
        simpa [weightCount, mul_assoc] using hrec

lemma boundCheck_result {N D : ℕ} (hcap : N ≤ 2300000000001)
    (hc : boundCheck ps (N-1) 1 D = true) :
    ∀ m : ℕ, 0 < m → m < N → tau m < D := by
  intro m hm hn
  obtain ⟨es,hl,he,hw,hd⟩ := compress hm (by omega)
  have hmin : ∀ p ∈ ps, 1 < p := by decide
  have hpow := (pow_le_weight 2 ps es hl fun p hp => hmin p hp).trans hw
  have hsum : es.sum ≤ 41 := by
    by_contra! hlt
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hlt
    omega
  have := boundCheck_sound ps es (N-1) 1 D (by decide) hmin hl he (fun _ h => h) hsum
    (hw.trans (by omega)) hc
  simpa [hd] using this

def fc (n : ℕ) := n.primeFactors.prod fun p => n.factorization p + 1

lemma tf {n : ℕ} (h : 0 < n) : n.divisors.card = fc n := Nat.card_divisors h.ne'

def L := [1,2,4,6,12,24,48,60,120,240,360,720,1260,2520,5040,10080,20160,27720,55440,110880,221760,332640,665280,1081080,2162160,4324320,8648640,17297280,21621600,43243200,73513440,147026880,294053760,367567200,735134400,1396755360,2793510720,5587021440,6983776800,13967553600,27935107200,48886437600,97772875200,160626866400,321253732800,642507465600,1124388064800,1927522396800,1680,83160,1441440,2882880,183783600,3491888400,80313433200,128501493120,481880599200]

lemma hc : ∀ n ∈ L, IsHC n := fun n h => by
  have ⟨x, y, z⟩ := (by decide +kernel : ∀ n ∈ L, 0 < n ∧ n ≤ 2300000000001 ∧ boundCheck ps (n - 1) 1 (fc n)) n h
  exact ⟨x, fun m p q => (boundCheck_result y z m p q).trans_eq (tf x).symm⟩

lemma B : ∀ i < 47, b (i + 1) = L[i]!
  | 0, _ => rfl
  | i + 1, h => by
    have ⟨p, q⟩ := (by decide +kernel : ∀ i < 46, L[i+1]! ∈ L ∧ 0 < L[i]! ∧ fc L[i+1]! = fc (2 * L[i]!)) i (by omega)
    have r := hc _ p
    rw [← tf r.1, ← tf (by omega)] at q
    rw [← B i (by omega)] at q
    exact IsLeast.csInf_eq ⟨⟨r.1, q.2⟩, fun m g => le_of_not_gt fun l => (r.2 m g.1 l).ne (g.2.trans q.2.symm)⟩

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
