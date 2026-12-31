import OMAStatements.S_oeis_a224534

/-!
Helfgott's weighted ternary Goldbach estimate in §7.4 gives the counting input.
https://arxiv.org/abs/1312.7748

The prime ladder is from Helfgott and Platt (§4).
https://arxiv.org/abs/1305.3062

The minimal binary partition data are from Oliveira e Silva, Herzog and Pardi.
https://sweet.ua.pt/tos/goldbach.html

The finite joins and removal of repeated primes are checked here.
-/

namespace OMA.R_oeis_a224534_R1

-- The modular-power and Lucas arguments follow the checked A196778 finite certificate.
private def pm (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e =>
    if e = 0 then 1 % m else
      let b := pm m a f (e / 2)
      if e % 2 = 1 then (b * b % m) * a % m else b * b % m

private theorem pm_spec (m a : ℕ) : ∀ f e, e < 2 ^ f → pm m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero => intro e he; simp at he; subst e; simp [pm]
  | succ f ih =>
    intro e he
    simp only [pm]
    have h2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    rw [ih _ h2]
    split_ifs with h0 h1
    · subst e; simp
    · rw [← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← pow_succ]
      congr 1; congr 1; omega
    · rw [← Nat.mul_mod, ← pow_add]
      congr 1; congr 1; omega

private structure Certificate where
  p : ℕ
  a : ℕ
  factors : List (ℕ × ℕ)
  deriving DecidableEq

private def lucasTest (p a : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && decide (p < 2 ^ 64) && (pm p a 64 (p - 1) == 1) &&
    ((xs.map fun x => x.1 ^ x.2).prod == p - 1) &&
    xs.all (fun x => pm p a 64 ((p - 1) / x.1) != 1)

private theorem cast_pow_eq_one {p : ℕ} (hp : 1 < p) (a e : ℕ) :
    (a : ZMod p) ^ e = 1 ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

private theorem certify (p a : ℕ) (xs : List (ℕ × ℕ)) (h : lucasTest p a xs = true)
    (hprime : ∀ q ∈ xs.map Prod.fst, q.Prime) : p.Prime := by
  simp only [lucasTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hp, hpbound⟩, ha⟩, hprod⟩, hall⟩ := h
  apply lucas_primality p (a : ZMod p)
  · rw [cast_pow_eq_one hp, ← pm_spec p a 64 _ (by omega)]
    exact ha
  · intro q hq hqd
    rw [← hprod] at hqd
    obtain ⟨_, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxprime := hprime _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqy)
    subst q
    rw [ne_eq, cast_pow_eq_one hp, ← pm_spec p a 64 _ ((Nat.div_le_self _ _).trans_lt (by omega))]
    exact hall x hx

private theorem contains_prime {known : List ℕ} {p : ℕ}
    (hk : ∀ q ∈ known, q.Prime) (h : known.contains p = true) : p.Prime :=
  hk p (List.contains_iff_mem.mp h)

private def certScan (known : List ℕ) : List Certificate → Bool
  | [] => true
  | c :: cs =>
      (lucasTest c.p c.a c.factors && c.factors.all (fun x => known.contains x.1)) &&
        certScan (c.p :: known) cs

private theorem certScan_sound {known : List ℕ} {cs : List Certificate}
    (hk : ∀ q ∈ known, q.Prime) (h : certScan known cs = true) :
    ∀ c ∈ cs, c.p.Prime := by
  induction cs generalizing known with
  | nil => simp
  | cons c cs ih =>
      change ((lucasTest c.p c.a c.factors && c.factors.all (fun x => known.contains x.1)) &&
        certScan (c.p :: known) cs) = true at h
      obtain ⟨hcur, hnext⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hlucas, hfac⟩ := Bool.and_eq_true_iff.mp hcur
      have hc : c.p.Prime := certify c.p c.a c.factors hlucas (by
        intro q hq
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        exact contains_prime hk (List.all_eq_true.mp hfac x hx))
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact hc
      · exact ih (fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hc
          · exact hk q hq) hnext d hmem

private def primeCertificates : List Certificate :=
  [⟨2, 1, []⟩,
   ⟨3, 2, [(2, 1)]⟩,
   ⟨5, 2, [(2, 2)]⟩,
   ⟨11, 2, [(2, 1), (5, 1)]⟩,
   ⟨19, 2, [(2, 1), (3, 2)]⟩,
   ⟨3529696207951626241, 17, [(2, 50), (3, 1), (5, 1), (11, 1), (19, 1)]⟩,
   ⟨7, 3, [(2, 1), (3, 1)]⟩,
   ⟨491, 2, [(2, 1), (5, 1), (7, 2)]⟩,
   ⟨983, 5, [(2, 1), (491, 1)]⟩,
   ⟨5533798042131496961, 3, [(2, 50), (5, 1), (983, 1)]⟩,
   ⟨23, 5, [(2, 1), (11, 1)]⟩,
   ⟨211, 2, [(2, 1), (3, 1), (5, 1), (7, 1)]⟩,
   ⟨13, 2, [(2, 2), (3, 1)]⟩,
   ⟨41, 6, [(2, 3), (5, 1)]⟩,
   ⟨239851, 3, [(2, 1), (3, 2), (5, 2), (13, 1), (41, 1)]⟩,
   ⟨151, 6, [(2, 1), (3, 1), (5, 2)]⟩,
   ⟨73, 5, [(2, 3), (3, 2)]⟩,
   ⟨439, 15, [(2, 1), (3, 1), (73, 1)]⟩,
   ⟨265157, 2, [(2, 2), (151, 1), (439, 1)]⟩,
   ⟨6363769, 7, [(2, 3), (3, 1), (265157, 1)]⟩,
   ⟨399999999999999979, 2, [(2, 1), (3, 3), (23, 1), (211, 1), (239851, 1), (6363769, 1)]⟩,
   ⟨3999999999999999791, 11, [(2, 1), (5, 1), (399999999999999979, 1)]⟩,
   ⟨29, 2, [(2, 2), (7, 1)]⟩,
   ⟨97, 5, [(2, 5), (3, 1)]⟩,
   ⟨389, 2, [(2, 2), (97, 1)]⟩,
   ⟨197, 2, [(2, 2), (7, 2)]⟩,
   ⟨18913, 7, [(2, 5), (3, 1), (197, 1)]⟩,
   ⟨641, 3, [(2, 7), (5, 1)]⟩,
   ⟨1283, 2, [(2, 1), (641, 1)]⟩,
   ⟨115471, 6, [(2, 1), (3, 2), (5, 1), (1283, 1)]⟩,
   ⟨37379684141669, 2, [(2, 2), (11, 1), (389, 1), (18913, 1), (115471, 1)]⟩,
   ⟨3999999999999999691, 3, [(2, 1), (3, 2), (5, 1), (29, 1), (41, 1), (37379684141669, 1)]⟩,
   ⟨883, 2, [(2, 1), (3, 2), (7, 2)]⟩,
   ⟨241, 7, [(2, 4), (3, 1), (5, 1)]⟩,
   ⟨401, 3, [(2, 4), (5, 2)]⟩,
   ⟨251, 6, [(2, 1), (5, 3)]⟩,
   ⟨131, 2, [(2, 1), (5, 1), (13, 1)]⟩,
   ⟨263, 5, [(2, 1), (131, 1)]⟩,
   ⟨1579, 3, [(2, 1), (3, 1), (263, 1)]⟩,
   ⟨5548607, 5, [(2, 1), (7, 1), (251, 1), (1579, 1)]⟩,
   ⟨244138709, 2, [(2, 2), (11, 1), (5548607, 1)]⟩,
   ⟨2929664509, 6, [(2, 2), (3, 1), (244138709, 1)]⟩,
   ⟨566251415628539, 2, [(2, 1), (241, 1), (401, 1), (2929664509, 1)]⟩,
   ⟨3999999999999999497, 3, [(2, 3), (883, 1), (566251415628539, 1)]⟩]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem primeCertificates_checked : certScan [] primeCertificates = true := by
  decide +kernel

private theorem lowAnchorPrime : Nat.Prime 3529696207951626241 :=
  certScan_sound (by simp) primeCertificates_checked ⟨3529696207951626241, 17, [(2, 50), (3, 1), (5, 1), (11, 1), (19, 1)]⟩ (by decide)

private theorem highAnchorPrime : Nat.Prime 5533798042131496961 :=
  certScan_sound (by simp) primeCertificates_checked ⟨5533798042131496961, 3, [(2, 50), (5, 1), (983, 1)]⟩ (by decide)

private theorem edgePrime1 : Nat.Prime 3999999999999999791 :=
  certScan_sound (by simp) primeCertificates_checked ⟨3999999999999999791, 11, [(2, 1), (5, 1), (399999999999999979, 1)]⟩ (by decide)

private theorem edgePrime2 : Nat.Prime 3999999999999999691 :=
  certScan_sound (by simp) primeCertificates_checked ⟨3999999999999999691, 3, [(2, 1), (3, 2), (5, 1), (29, 1), (41, 1), (37379684141669, 1)]⟩ (by decide)

private theorem edgePrime3 : Nat.Prime 3999999999999999497 :=
  certScan_sound (by simp) primeCertificates_checked ⟨3999999999999999497, 3, [(2, 3), (883, 1), (566251415628539, 1)]⟩ (by decide)

private def U : ℕ := 4000000000000000000

private def highAnchor : ℕ := 5533798042131496961

private def Pair (n : ℕ) : Prop :=
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ n = a + b

private def Triple (n : ℕ) : Prop :=
  ∃ a b c : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ a < b ∧ b < c ∧ n = a + b + c

private theorem arrange {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Triple (a + b + c) := by
  rcases lt_or_gt_of_ne hab with h | h <;>
    rcases lt_or_gt_of_ne hac with h' | h' <;>
    rcases lt_or_gt_of_ne hbc with h'' | h''
  all_goals first | omega | exact ⟨a,b,c,ha,hb,hc,by omega,by omega,by omega⟩ |
    exact ⟨a,c,b,ha,hc,hb,by omega,by omega,by omega⟩ |
    exact ⟨b,a,c,hb,ha,hc,by omega,by omega,by omega⟩ |
    exact ⟨b,c,a,hb,hc,ha,by omega,by omega,by omega⟩ |
    exact ⟨c,a,b,hc,ha,hb,by omega,by omega,by omega⟩ |
    exact ⟨c,b,a,hc,hb,ha,by omega,by omega,by omega⟩

private def blocker : ℕ := 33312720618553145840562713089120360606823375590405920630576000

set_option maxRecDepth 4000 in
private theorem blocker_dvd (d : ℕ) (hd : 1 ≤ d) (hu : d ≤ 140) : d ∣ blocker := by
  have h : ∀ j : Fin 140, j.val + 1 ∣ blocker := by decide +kernel
  have he : d - 1 + 1 = d := by omega
  simpa only [he] using h ⟨d - 1, by omega⟩

private def smallPrime (n : ℕ) : Bool :=
  if n ≤ 140 then decide n.Prime else decide (n < 141 ^ 2 ∧ n.gcd blocker = 1)

private theorem smallPrime_sound {p : ℕ} (h : smallPrime p = true) : p.Prime := by
  unfold smallPrime at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hp
    obtain ⟨hb, hg⟩ : p < 141 ^ 2 ∧ p.gcd blocker = 1 := of_decide_eq_true h
    by_contra hnp
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    have hmin := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
    have hbmin : p.minFac ≤ 140 := by
      by_contra! hgt
      have hsq := Nat.pow_le_pow_left (show 141 ≤ p.minFac by omega) 2
      omega
    have hd := Nat.dvd_gcd (Nat.minFac_dvd p) (blocker_dvd p.minFac (by omega) hbmin)
    rw [hg] at hd
    have := Nat.dvd_one.mp hd
    omega

private def seeds : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,103,109,127,139,151,157,173]

private def pairCheck (j : ℕ) : Bool :=
  let n := 2 * j + 10
  seeds.any fun a => decide (2 * a < n) && smallPrime a && smallPrime (n - a)

private def pairBlock (j : ℕ) : Bool :=
  (List.range' (64 * j) 64).all fun i => if i < 9777 then pairCheck i else true

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem pairBlock_true (j : ℕ) (h : j < 153) : pairBlock j = true := by
  interval_cases j <;> decide +kernel

private theorem pair_small {n : ℕ} (he : Even n) (hl : 10 ≤ n) (hu : n ≤ 19562) : Pair n := by
  let i := (n - 10) / 2
  have hn : n = 2 * i + 10 := by rcases he with ⟨k, hk⟩; dsimp [i]; omega
  have hm : i ∈ List.range' (64 * (i / 64)) 64 := List.mem_range'_1.mpr (by omega)
  have h := List.all_eq_true.mp (pairBlock_true (i / 64) (by omega)) i hm
  rw [if_pos (show i < 9777 by omega)] at h
  obtain ⟨a, _, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq, ← hn] at h
  obtain ⟨⟨hsize, ha⟩, hb⟩ := h
  exact ⟨a, n - a, smallPrime_sound ha, smallPrime_sound hb, by omega, by omega⟩

/-- Helfgott's weighted lower bound gives more ordered representations than
can lie in the union of the three repeated-coordinate families. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 10 ^ 27 ≤ n →
  3 * (n + 1) < (((Finset.range (n + 1)).product
    ((Finset.range (n + 1)).product (Finset.range (n + 1)))).filter
    (fun x => x.1.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime ∧ x.1 + x.2.1 + x.2.2 = n)).card

/-- Oliveira e Silva, Herzog and Pardi's bound on the smaller prime in a
minimal even Goldbach partition through four quintillion. -/
def H2 : Prop := ∀ n : ℕ, Even n → 19564 ≤ n → n ≤ U →
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ 9781 ∧ n = a + b

/-- The prime ladder of Helfgott and Platt, applied at the even-remainder
cutoff ten and with gaps at most four quintillion. -/
def H3 : Prop := ∀ n : ℕ, Odd n → 2 * U + 17 < n → n < 10 ^ 27 →
  ∃ p : ℕ, p.Prime ∧ Odd p ∧ p + 10 ≤ n ∧ n ≤ p + U + 8

theorem abundant {n : ℕ} (h : H1) (ho : Odd n) (hn : 10 ^ 27 ≤ n) : Triple n := by
  classical
  let R := Finset.range (n + 1)
  let S := (R.product (R.product R)).filter
    (fun x => x.1.Prime ∧ x.2.1.Prime ∧ x.2.2.Prime ∧ x.1 + x.2.1 + x.2.2 = n)
  let f (a : ℕ) := (a, a, n - 2 * a)
  let g (a : ℕ) := (a, n - 2 * a, a)
  let k (a : ℕ) := (n - 2 * a, a, a)
  by_contra hnone
  have hs : S ⊆ (R.image f ∪ R.image g) ∪ R.image k := by
    rintro ⟨a,b,c⟩ hx
    obtain ⟨hr, ha, hb, hc, hsum⟩ := Finset.mem_filter.mp hx
    change a + b + c = n at hsum
    have hr' := Finset.mem_product.mp hr
    have hr'' := Finset.mem_product.mp hr'.2
    by_cases hab : a = b
    · have hc' : n - 2 * a = c := by omega
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨a, hr'.1, by
          change (a, a, n - 2 * a) = (a, b, c)
          rw [hc', ← hab]⟩))
    by_cases hac : a = c
    · have hb' : n - 2 * a = b := by omega
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨a, hr'.1, by
          change (a, n - 2 * a, a) = (a, b, c)
          rw [hb', ← hac]⟩))
    by_cases hbc : b = c
    · have ha' : n - 2 * b = a := by omega
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨b, hr''.1, by
          change (n - 2 * b, b, b) = (a, b, c)
          rw [ha', ← hbc]⟩)
    exact (hnone (hsum ▸ arrange ha hb hc hab hac hbc)).elim
  have hcard := Finset.card_le_card hs
  have hf : (R.image f).card ≤ n + 1 := Finset.card_image_le.trans (by simp [R])
  have hg : (R.image g).card ≤ n + 1 := Finset.card_image_le.trans (by simp [R])
  have hk : (R.image k).card ≤ n + 1 := Finset.card_image_le.trans (by simp [R])
  have houter := Finset.card_union_le (R.image f ∪ R.image g) (R.image k)
  have hinner := Finset.card_union_le (R.image f) (R.image g)
  have habundant := h n ho hn
  change 3 * (n + 1) < S.card at habundant
  omega

private theorem bounded_pair (h : H2) {n : ℕ} (he : Even n) (hl : 10 ≤ n)
    (hu : n ≤ U + 8) : Pair n := by
  by_cases hs : n ≤ 19562
  · exact pair_small he hl hs
  by_cases hb : n ≤ U
  · obtain ⟨a,b,ha,hb',ha',hn⟩ := h n he (by rcases he with ⟨k,hk⟩; omega) hb
    exact ⟨a,b,ha,hb',by rcases he with ⟨k,hk⟩; omega,hn⟩
  have hr : n = U + 2 ∨ n = U + 4 ∨ n = U + 6 ∨ n = U + 8 := by
    rcases he with ⟨k,hk⟩; unfold U at *; omega
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨211,3999999999999999791,by norm_num,edgePrime1,by decide,rfl⟩
  · exact ⟨313,3999999999999999691,by norm_num,edgePrime2,by decide,rfl⟩
  · exact ⟨509,3999999999999999497,by norm_num,edgePrime3,by decide,rfl⟩
  · exact ⟨317,3999999999999999691,by norm_num,edgePrime2,by decide,rfl⟩

private theorem small_triple {n : ℕ} (ho : Odd n) (hl : 19 ≤ n) (hu : n < 33) : Triple n := by
  have h : n = 19 ∨ n = 21 ∨ n = 23 ∨ n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 31 := by
    rcases ho with ⟨j,hj⟩; omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨3,5,11,by decide,by decide,by decide,by decide,by decide,rfl⟩
  · exact ⟨3,5,13,by decide,by decide,by decide,by decide,by decide,rfl⟩
  · exact ⟨3,7,13,by decide,by decide,by decide,by decide,by decide,rfl⟩
  · exact ⟨3,5,17,by decide,by decide,by decide,by decide,by decide,rfl⟩
  · exact ⟨3,5,19,by decide,by decide,by decide,by decide,by decide,rfl⟩
  · exact ⟨3,7,19,by decide,by decide,by decide,by decide,by decide,rfl⟩
  · exact ⟨3,5,23,by decide,by decide,by decide,by decide,by decide,rfl⟩

private theorem low_triple (h : H2) {n : ℕ} (ho : Odd n) (hl : 33 ≤ n) (hu : n ≤ U + 3) :
    Triple n := by
  obtain ⟨a, hap, hao, ha, hres⟩ : ∃ a : ℕ, a.Prime ∧ Odd a ∧ a ≤ 7 ∧ n % 3 = 2 * a % 3 := by
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h₀ | h₁ | h₂
    · exact ⟨3,by decide,by decide,by decide,h₀⟩
    · exact ⟨5,by decide,by decide,by decide,h₁⟩
    · exact ⟨7,by decide,by decide,by decide,h₂⟩
  obtain ⟨b,c,hbp,hcp,hbc,hs⟩ := bounded_pair h (n := n - a)
    (by rcases ho with ⟨i,hi⟩; rcases hao with ⟨j,hj⟩; exact ⟨i-j,by omega⟩)
    (by omega) (by omega)
  have hn : n = a + b + c := by omega
  have hac : a ≠ c := by omega
  have hab : a ≠ b := by
    intro hEq
    have hmod : c % 3 = 0 := by omega
    have h3 : 3 ∣ c := Nat.dvd_of_mod_eq_zero hmod
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : (3 : ℕ).Prime) hcp).mp h3
    omega
  exact hn ▸ arrange hap hbp hcp hab hac hbc.ne

private theorem with_large_prime (h : H2) {n p : ℕ} (ho : Odd n) (hp : p.Prime) (hop : Odd p)
    (hl : p + 10 ≤ n) (hu : n ≤ p + U + 8) (hlarge : n < 2 * p) : Triple n := by
  have he : Even (n-p) := by
    rcases ho with ⟨i,hi⟩; rcases hop with ⟨j,hj⟩; exact ⟨i-j,by omega⟩
  obtain ⟨a,b,ha,hb,hab,hs⟩ := bounded_pair h he (by omega) (by omega)
  exact ⟨a,b,p,ha,hb,hp,hab,by omega,by omega⟩

private theorem cutoff_bridge (h : H2) {n : ℕ} (ho : Odd n) (hl : U+3 < n)
    (hu : n ≤ 2 * U + 17) : Triple n := by
  by_cases hc : n < highAnchor + 10
  · apply with_large_prime h ho lowAnchorPrime (by decide)
    all_goals simp only [U, highAnchor] at *; omega
  · apply with_large_prime h ho highAnchorPrime (by decide)
    all_goals simp only [U, highAnchor] at *; omega

private theorem lower_bound {n : ℕ} (hp : n.Prime) (ht : Triple n) : 19 ≤ n := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hbc,hn⟩ := ht
  have ha' := ha.two_le
  have hb' := hb.two_le
  have hc' := hc.two_le
  by_contra! h
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨y, hy⟩ := hb.odd_of_ne_two (by omega)
  obtain ⟨z, hz⟩ := hc.odd_of_ne_two (by omega)
  obtain ⟨x, hx⟩ := ha.odd_of_ne_two (by omega)
  have hC : c = 7 ∨ c = 9 := by omega
  rcases hC with hC | hC
  · have hn' : n = 15 := by omega
    exact (by decide : ¬ Nat.Prime 15) (hn' ▸ hp)
  · exact (by decide : ¬ Nat.Prime 9) (hC ▸ hc)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a224534.main := by
  intro hcount hbinary hladder n hp
  constructor
  · intro hn
    have ho : Odd n := hp.odd_of_ne_two (by omega)
    by_cases hsmall : n < 33
    · exact small_triple ho hn hsmall
    by_cases hlow : n ≤ U + 3
    · exact low_triple hbinary ho (by omega) hlow
    by_cases hmid : n ≤ 2 * U + 17
    · exact cutoff_bridge hbinary ho (by omega) hmid
    by_cases hlarge : 10 ^ 27 ≤ n
    · exact abundant hcount ho hlarge
    obtain ⟨p,hp,hop,hl,hu⟩ := hladder n ho (by omega) (by omega)
    exact with_large_prime hbinary ho hp hop hl hu (by omega)
  · exact lower_bound hp

end OMA.R_oeis_a224534_R1
