import OMAReductions.R_oeis_a391205_R2_H2_R1_H2_R2

-- Credit: @Aranduil
-- Source: https://oeis.org/A391205
-- Based on the sparse four-digit decomposition by @artifint-eu.
-- The leading-prefix test refines the idea in OMA.R_oeis_a391205_R2.prefix_hit.
-- For an unbounded leading gap after 4 we use truncated binomial expansions.

namespace SparseFour

private def Good (n : ℕ) : Prop :=
  n = 9980001 ∨ ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧ 7 ∈ Nat.digits 10 (n^k)

-- A prefix m with exactly g nonzero digits still to be appended.
private inductive Tail : ℕ → ℕ → ℕ → Prop where
  | done (m) : Tail m 0 m
  | zero {m g n} : Tail (10*m) (g+1) n → Tail m (g+1) n
  | step {m g n d} : 1 ≤ d → d ≤ 9 → d ≠ 7 → Tail (10*m+d) g n → Tail m (g+1) n

private theorem appendGap {m g n d : ℕ} (hd : 1 ≤ d ∧ d ≤ 9 ∧ d ≠ 7)
    {r : ℕ} (hr : 1 ≤ r) (ht : Tail (d + 10^r*m) g n) : Tail m (g+1) n := by
  induction r generalizing m with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      apply Tail.step hd.1 hd.2.1 hd.2.2
      simpa only [Nat.zero_add, pow_one, Nat.add_comm d] using ht
    | succ r =>
      apply Tail.zero
      apply ih (by omega)
      rwa [← Nat.mul_assoc, ← pow_succ]

private theorem span {m g n : ℕ} (h : Tail m g n) :
    ∃ j : ℕ, m*10^j ≤ n ∧ n < (m+1)*10^j ∧ (g = 0 → j = 0 ∧ n = m*10^j) := by
  induction h with
  | done m => exact ⟨0, by simp⟩
  | @zero m g n _ ih =>
    obtain ⟨j,h₁,h₂,_⟩ := ih
    refine ⟨j+1, ?_, ?_, by simp⟩
    · rw [pow_succ', ← Nat.mul_assoc, Nat.mul_comm m]
      exact h₁
    · rw [pow_succ', ← Nat.mul_assoc]
      exact h₂.trans_le (Nat.mul_le_mul_right _ (by omega))
  | @step m g n d _ _ _ _ ih =>
    obtain ⟨j,h₁,h₂,_⟩ := ih
    refine ⟨j+1, ?_, ?_, by simp⟩
    · rw [pow_succ', ← Nat.mul_assoc]
      exact le_trans (Nat.mul_le_mul_right _ (by omega)) h₁
    · rw [pow_succ', ← Nat.mul_assoc]
      exact h₂.trans_le (Nat.mul_le_mul_right _ (by omega))

private inductive Cert where
  | L (v : ℕ)
  | B (a b c d e f g h i : Cert)

private def verify (ok : ℕ → ℕ → ℕ → ℕ → Bool) : Cert → ℕ → ℕ → ℕ → Bool
  | .L v, m, w, g => ok m w g v
  | .B a b c d e f q h i, m, w, g =>
    g != 0 &&
    verify ok a (10*m) (w+1) g &&
    verify ok b (10*m+1) (w+1) (g-1) &&
    verify ok c (10*m+2) (w+1) (g-1) &&
    verify ok d (10*m+3) (w+1) (g-1) &&
    verify ok e (10*m+4) (w+1) (g-1) &&
    verify ok f (10*m+5) (w+1) (g-1) &&
    verify ok q (10*m+6) (w+1) (g-1) &&
    verify ok h (10*m+8) (w+1) (g-1) &&
    verify ok i (10*m+9) (w+1) (g-1)

private theorem sound (ok : ℕ → ℕ → ℕ → ℕ → Bool) (P : ℕ → ℕ → ℕ → Prop)
    (leaf : ∀ m w g v, ok m w g v = true → P m w g)
    (fork : ∀ m w g, P (10*m) (w+1) (g+1) →
      (∀ d, 1 ≤ d → d ≤ 9 → d ≠ 7 → P (10*m+d) (w+1) g) → P m w (g+1))
    (c : Cert) (m w g : ℕ) (h : verify ok c m w g = true) : P m w g := by
  induction c generalizing m w g with
  | L v => exact leaf m w g v h
  | B a b c d e f q i j A B C D E F Q I J =>
    cases g with
    | zero => simp [verify] at h
    | succ g =>
      simp only [verify, Bool.and_eq_true, Nat.add_sub_cancel] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,ha⟩,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hq⟩,hi⟩,hj⟩ := h
      apply fork m w g (A _ _ _ ha)
      intro u hu hu' hu''
      interval_cases u
      · exact B _ _ _ hb
      · exact C _ _ _ hc
      · exact D _ _ _ hd
      · exact E _ _ _ he
      · exact F _ _ _ hf
      · exact Q _ _ _ hq
      · contradiction
      · exact I _ _ _ hi
      · exact J _ _ _ hj

private theorem digit (m i : ℕ) (h : m / 10^i % 10 = 7) : 7 ∈ Nat.digits 10 m := by
  induction i generalizing m with
  | zero =>
    simp only [pow_zero, Nat.div_one] at h
    rw [Nat.digits_def' (by decide) (by by_contra! h'; simp [show m = 0 by omega] at h)]
    exact List.mem_cons.mpr (.inl h.symm)
  | succ i ih =>
    rw [Nat.digits_def' (by decide) (by by_contra! h'; simp [show m = 0 by omega] at h)]
    apply List.mem_cons_of_mem
    apply ih
    rwa [Nat.div_div_eq_div_mul, ← pow_succ']

private theorem fromBounds (n k r q : ℕ) (hk : 1 ≤ k ∧ k ≤ 7)
    (lo : q * 10^r ≤ n^k) (hi : n^k < (q+1) * 10^r) (hq : q % 10 = 7) : Good n := by
  exact Or.inr ⟨k, hk.1, hk.2, digit _ r (by rwa [Nat.div_eq_of_lt_le lo hi])⟩

private def small (m _w g v : ℕ) : Bool :=
  if v = 0 then m == 400000000000 && g == 3 else
  if v = 1 then m == 9980001 && g == 0 else
  let k := v % 8
  let t := 10^(v/8)
  let q := m^k / t
  1 ≤ k && q % 10 == 7 &&
    (if g = 0 then m^k < (q+1)*t else (m+1)^k ≤ (q+1)*t)

private def Ready (m g : ℕ) := ∀ n, Tail m g n → Good n

private theorem next (m g : ℕ) (hz : Ready (10*m) (g+1))
    (hd : ∀ d, 1 ≤ d → d ≤ 9 → d ≠ 7 → Ready (10*m+d) g) : Ready m (g+1) := by
  intro n hn
  cases hn with
  | zero h => exact hz _ h
  | step h1 h2 h3 h => exact hd _ h1 h2 h3 _ h

private theorem ordinary (far : Ready 400000000000 3) (m w g v : ℕ)
    (test : small m w g v = true) : Ready m g := by
  unfold small at test
  split at test
  · simp only [Bool.and_eq_true, beq_iff_eq] at test
    rw [test.1, test.2]
    exact far
  split at test
  · simp only [Bool.and_eq_true, beq_iff_eq] at test
    rw [test.1, test.2]
    intro n hn
    cases hn
    exact .inl rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at test
  obtain ⟨⟨hk,hq⟩,ht⟩ := test
  intro n hn
  obtain ⟨j,h₁,h₂,h₃⟩ := span hn
  let k := v % 8
  let q := m^k / 10^(v/8)
  apply fromBounds n k (v/8+j*k) q ⟨hk, by unfold k; omega⟩ _ _ hq
  · rw [pow_add, pow_mul, ← Nat.mul_assoc]
    have h := Nat.pow_le_pow_left h₁ k
    rw [mul_pow] at h
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans h
  · rw [pow_add, pow_mul, ← Nat.mul_assoc]
    split at ht
    · rename_i h0
      rw [(h₃ h0).2, mul_pow]
      exact Nat.mul_lt_mul_of_pos_right (of_decide_eq_true ht) (by positivity)
    · have h := Nat.pow_lt_pow_left h₂ (show k ≠ 0 by omega)
      rw [mul_pow] at h
      exact h.trans_le (Nat.mul_le_mul_right _ (of_decide_eq_true ht))

private theorem runSmall (far : Ready 400000000000 3) {m w g : ℕ}
    (c : Cert) (h : verify small c m w g = true) : Ready m g :=
  sound small (fun m _ g => Ready m g) (ordinary far)
    (fun m _ g => next m g) c m w g h

-- Finite initial segment of the binomial theorem in increasing order
-- of the exponent of the leading term.
private def term (a r k i : ℕ) : ℕ := a^i * r^(k-i) * k.choose i

private def partialSum (a r k : ℕ) : ℕ → ℕ
  | 0 => term a r k 0
  | u+1 => partialSum a r k u + term a r k (u+1)

private theorem full (a r k : ℕ) : (a+r)^k = partialSum a r k k := by
  rw [add_pow]
  simp only [Nat.cast_id]
  suffices ∀ u, ∑ i ∈ Finset.range (u+1), a^i * r^(k-i) * k.choose i =
      partialSum a r k u from this k
  intro u
  induction u with
  | zero => simp [partialSum, term]
  | succ u ih => rw [Finset.sum_range_succ, ih, partialSum, term]

private theorem discard (a r k u b : ℕ) (hu : u ≤ k) (hb : b ∣ a^(u+1)) :
    ∃ c, (a+r)^k = partialSum a r k u + b*c := by
  rw [full]
  suffices ∀ t, u ≤ t → ∃ c, partialSum a r k t = partialSum a r k u + b*c from
    this k hu
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ t ht ih =>
    obtain ⟨c,hc⟩ := ih
    have hdiv : b ∣ term a r k (t+1) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (hb.trans (pow_dvd_pow a (Nat.succ_le_succ ht))) _) _
    obtain ⟨d,hd⟩ := hdiv
    exact ⟨c+d, by rw [partialSum, hc, hd, Nat.mul_add, Nat.add_assoc]⟩

private theorem scale (a l t D k i : ℕ) (hi : i ≤ k) :
    term (a*l*D) (t*D) k i = term a t k i * (l^i*D^k) := by
  have E : D^k = D^i * D^(k-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
  unfold term
  rw [E, mul_pow, mul_pow a, mul_pow]
  ring

private theorem monoTerm (a t r k i : ℕ) (ht : t ≤ r) : term a t k i ≤ term a r k i :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))

private theorem estimate (a l t D r k u : ℕ) (hl : 1 ≤ l) (hu : u ≤ k) (ht : r ≤ t*D) :
    partialSum (a*l*D) r k u ≤ partialSum a t k u * (l^u*D^k) := by
  have step (i : ℕ) (hi : i ≤ k) :
      term (a*l*D) r k i ≤ term a t k i * (l^i*D^k) :=
    (monoTerm _ _ _ _ _ ht).trans_eq (scale _ _ _ _ _ _ hi)
  induction u with
  | zero =>
    rw [partialSum, partialSum]
    exact step 0 hu
  | succ u ih =>
    rw [partialSum, partialSum, Nat.add_mul]
    refine Nat.add_le_add (le_trans (ih (by omega)) ?_) (step _ hu)
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hl (by omega)))

private theorem lastTerm (a r k u : ℕ) : term a r k u ≤ partialSum a r k u := by
  cases u with
  | zero => exact le_rfl
  | succ u =>
    rw [partialSum]
    exact Nat.le_add_left _ _

-- The leading digit 4 may be arbitrarily far left of the other three.
-- Write n = (4*10^w)*l*D + r, where l = 10^z accounts for the excess
-- gap, D = 10^j is the scale of the prefix and t*D ≤ r ≤ (t+1)*D.
-- For each witness we keep terms of degree at most u in l. The rest
-- vanish modulo the power of ten just beyond the desired digit.
private def large (t w g v : ℕ) : Bool :=
  let k := v % 8
  let u := v/8 % 8
  let i := v/64
  let a := 4*10^w
  let b := 10^(w*u+i)
  let q := term a t k u / b
  1 ≤ k && u ≤ k && (g == 0 || u+1 == k) && i < w && q % 10 == 7 &&
    partialSum a (if g = 0 then t else t+1) k u < (q+1)*b

private def Far (t w g : ℕ) : Prop := ∀ z, Ready (4*10^w*10^z + t) g

private theorem farLeaf (t w g v : ℕ) (ht : large t w g v = true) : Far t w g := by
  simp only [large, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨⟨hk,hu⟩,hc⟩,hi⟩,hq⟩,hmax⟩ := ht
  let k := v % 8
  let u := v / 8 % 8
  let i := v / 64
  let a := 4*10^w
  let b := 10^(w*u+i)
  let q := term a t k u / b
  intro z n h
  obtain ⟨j,hlo,hhi,hex⟩ := span h
  let l := 10^z
  let D := 10^j
  let r := n - a*l*D
  have h₁ : t*D ≤ r := by
    change (a*l+t)*D ≤ n at hlo
    rw [Nat.add_mul] at hlo
    unfold r
    omega
  have h₂ : r ≤ (if g = 0 then t else t+1)*D := by
    split
    · rename_i h0
      have hh : n = (a*l+t)*D := (hex h0).2
      rw [Nat.add_mul] at hh
      unfold r
      omega
    · change n < (a*l+t+1)*D at hhi
      rw [Nat.add_assoc, Nat.add_mul] at hhi
      unfold r
      omega
  have hn : n = a*l*D+r := by
    change (a*l+t)*D ≤ n at hlo
    rw [Nat.add_mul] at hlo
    exact (Nat.add_sub_of_le (by omega)).symm
  let e := w*u+i + (z*u+j*k)
  have he : 10^e = b * (l^u*D^k) := by
    unfold e b l D
    rw [pow_add, pow_add 10 (z*u), pow_mul 10 z, pow_mul 10 j]
  have low : q*10^e ≤ partialSum (a*l*D) r k u := by
    rw [he, ← Nat.mul_assoc]
    refine le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self (term a t k u) b)) ?_
    rw [← scale a l t D k u hu]
    exact (monoTerm _ _ _ _ _ h₁).trans (lastTerm _ _ _ _)
  have high : partialSum (a*l*D) r k u < (q+1)*10^e := by
    rw [he, ← Nat.mul_assoc]
    exact (estimate a l _ D r k u (by unfold l; exact Nat.pow_pos (by decide)) hu h₂).trans_lt
      (Nat.mul_lt_mul_of_pos_right hmax (by unfold l D; positivity))
  have hd : 10^e*10 ∣ (a*l*D)^(u+1) := by
    rw [← pow_succ]
    have shift : j*k = j*(u+1) := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with h0 | heq
      · rw [(hex h0).1]
        simp
      · exact congrArg (j * ·) heq.symm
    have H : e+1 ≤ (w+z+j)*(u+1) := by
      unfold e
      rw [shift]
      change i < w at hi
      nlinarith
    apply (pow_dvd_pow 10 H).trans
    rw [pow_mul]
    apply pow_dvd_pow_of_dvd
    unfold a l D
    rw [pow_add, pow_add]
    exact ⟨4, by ring⟩
  obtain ⟨c,hc⟩ := discard _ r k u _ hu hd
  refine Or.inr ⟨k, hk, by unfold k; omega, digit _ e ?_⟩
  rw [hn, hc, Nat.mul_assoc (10^e) 10 c, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt_le low high, Nat.add_mul_mod_self_left]
  exact hq

-- A two-variable test. The digits in the two gaps are independent
-- powers of ten U,V. All coefficients are nonnegative. At a given
-- target bidegree, smaller terms give an upper estimate, equal terms
-- give a lower estimate, and all other terms must be divisible by the
-- full modulus. These conditions are checked for every individual term.

private def band (T M v lo hi : ℕ) : Prop :=
  ∃ h c, v = h + M*c ∧ lo*T ≤ h ∧ h ≤ hi*T

private theorem combine {T M a b x y r s : ℕ}
    (h : band T M a x y) (i : band T M b r s) : band T M (a+b) (x+r) (y+s) := by
  obtain ⟨d,f,ha,h₁,h₂⟩ := h
  obtain ⟨e,g,hb,h₃,h₄⟩ := i
  exact ⟨d+e,f+g, by rw [ha,hb,Nat.mul_add]; omega,
    by rw [Nat.add_mul]; omega, by rw [Nat.add_mul]; omega⟩

private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => total f n + f (n+1)

private def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => every f n && f (n+1)

private theorem addBand (T M : ℕ) (u l h : ℕ → ℕ) (p : ℕ → Bool) (n : ℕ)
    (test : every p n = true)
    (ok : ∀ i, i ≤ n → p i = true → band T M (u i) (l i) (h i)) :
    band T M (total u n) (total l n) (total h n) := by
  induction n with
  | zero => exact ok 0 le_rfl test
  | succ n ih =>
    rw [every, Bool.and_eq_true] at test
    exact combine (ih test.1 (fun i hi => ok i (by omega))) (ok _ le_rfl test.2)

private theorem total_eq (n : ℕ) (f : ℕ → ℕ) :
    total f n = ∑ i ∈ Finset.range (n+1), f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Finset.sum_range_succ, ih]

private structure Piece where
  c : ℕ
  a : ℕ
  b : ℕ

private def val (U V : ℕ) (p : Piece) := p.c * U^p.a * V^p.b
private def lower (a b : ℕ) (p : Piece) := if p.a = a ∧ p.b = b then p.c else 0
private def upper (a b : ℕ) (p : Piece) := if p.a ≤ a ∧ p.b ≤ b then p.c else 0
private def checkPiece (a b w : ℕ) (p : Piece) : Bool :=
  (p.a ≤ a && p.b ≤ b) || (a ≤ p.a && b ≤ p.b && p.c % 10^(w+1) == 0)

private theorem boundPiece (U V a b w : ℕ) (hu : 1 ≤ U) (hv : 1 ≤ V) (p : Piece)
    (test : checkPiece a b w p = true) :
    band (U^a*V^b) (10^(w+1)*(U^a*V^b)) (val U V p) (lower a b p) (upper a b p) := by
  simp only [checkPiece, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at test
  by_cases h : p.a ≤ a ∧ p.b ≤ b
  · refine ⟨val U V p, 0, by simp, ?_, ?_⟩
    · simp only [lower, val]
      split
      · rename_i h'
        rw [h'.1, h'.2, Nat.mul_assoc]
      · simp
    · rw [upper, if_pos h, val, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right hu h.1) (Nat.pow_le_pow_right hv h.2))
  · obtain ⟨⟨ha,hb⟩,hc⟩ := test.resolve_left h
    have ne : ¬(p.a = a ∧ p.b = b) := by omega
    obtain ⟨r,hr⟩ := Nat.dvd_of_mod_eq_zero hc
    obtain ⟨s,hs⟩ := pow_dvd_pow U ha
    obtain ⟨t,ht⟩ := pow_dvd_pow V hb
    exact ⟨0, r*s*t, by rw [val,hr,hs,ht]; ring, by simp [lower,ne], by simp⟩

private def tri (k : ℕ) (f : ℕ → ℕ → ℕ) :=
  total (fun i => total (f i) (k-i)) k

private def mono (p q : Piece) (d k i j : ℕ) : Piece :=
  ⟨p.c^i * (q.c^j * d^(k-i-j) * (k-i).choose j) * k.choose i,
    p.a*i+q.a*j, p.b*i+q.b*j⟩

private theorem expand (p q : Piece) (d k U V : ℕ) :
    (val U V p + val U V q + d)^k =
    tri k (fun i j => val U V (mono p q d k i j)) := by
  rw [Nat.add_assoc, add_pow, tri, total_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_pow, total_eq, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mono, val, Nat.cast_id, mul_pow, pow_add, pow_mul]
  ring

private def inspect (p q : Piece) (d k a b w : ℕ) : Bool :=
  let f := mono p q d k
  let L := tri k (fun i j => lower a b (f i j))
  let H := tri k (fun i j => upper a b (f i j))
  1 ≤ k && k ≤ 7 && L / 10^w % 10 == 7 && H < (L / 10^w+1)*10^w &&
    every (fun i => every (fun j => checkPiece a b w (f i j)) (k-i)) k

private theorem inspect_ok (p q : Piece) (d k a b w : ℕ)
    (test : inspect p q d k a b w = true) (u v : ℕ) :
    Good (val (10^u) (10^v) p + val (10^u) (10^v) q + d) := by
  let U := 10^u
  let V := 10^v
  let T := U^a*V^b
  let M := 10^(w+1)*T
  let f := mono p q d k
  let L := tri k (fun i j => lower a b (f i j))
  let H := tri k (fun i j => upper a b (f i j))
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at test
  obtain ⟨⟨⟨⟨hk,hk'⟩,hL⟩,hH⟩,ht⟩ := test
  have hh : band T M ((val U V p + val U V q + d)^k) L H := by
    rw [expand]
    unfold L H tri f
    apply addBand _ _ _ _ _ _ _ ht
    intro i _ hi
    apply addBand _ _ _ _ _ _ _ hi
    intro j _ hj
    exact boundPiece U V a b w (by unfold U; exact Nat.pow_pos (by decide))
      (by unfold V; exact Nat.pow_pos (by decide)) _ hj
  obtain ⟨n,c,he,hn,hn'⟩ := hh
  let e := w+(u*a+v*b)
  have heq : 10^e = 10^w*T := by
    unfold e T U V
    rw [pow_add, pow_add 10 (u*a), pow_mul 10 u, pow_mul 10 v]
  have hM : M = 10^e*10 := by rw [heq]; unfold M; rw [pow_succ]; ring
  have hdiv : n / 10^e = L / 10^w := by
    apply Nat.div_eq_of_lt_le
    · rw [heq, ← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans hn
    · rw [heq, ← Nat.mul_assoc]
      exact hn'.trans_lt (Nat.mul_lt_mul_of_pos_right hH (by unfold T U V; positivity))
  refine Or.inr ⟨k, hk, hk', digit _ e ?_⟩
  change (val U V p + val U V q + d)^k / 10^e % 10 = 7
  rw [he, hM, Nat.mul_assoc (10^e) 10 c, Nat.add_mul_div_left _ _ (by positivity),
    hdiv, Nat.add_mul_mod_self_left]
  exact hL

-- Maps the two free variables to the two gaps. The two diagonal cones
-- and the strips between them are needed only for a few digit pairs.
private def boxTest (B d x s A C D E k a b w : ℕ) :=
  inspect ⟨4*10^(s+x), A+C, D+E⟩ ⟨B*10^x,A,D⟩ d k a b w

private theorem box (B d x s A C D E k a b w : ℕ)
    (test : boxTest B d x s A C D E k a b w = true) (u v X S : ℕ)
    (hx : X = x+A*u+D*v) (hs : S = s+C*u+E*v) :
    Good ((4*10^S+B)*10^X+d) := by
  have hh := inspect_ok ⟨4*10^(s+x), A+C, D+E⟩ ⟨B*10^x,A,D⟩ d k a b w test u v
  convert hh using 1
  subst X S
  simp only [val, pow_add, pow_mul]
  ring

private def Strip (B d : ℕ) : Prop :=
  ∀ x s, 8 ≤ x → 13 ≤ s → Good ((4*10^s+B)*10^x+d)

private def LongGap (B : ℕ) := ∀ d, 1 ≤ d → d ≤ 9 → d ≠ 7 → Strip B d

private theorem pair18_1 : Strip 18 1 := by
  intro x s hx hs
  exact box 18 1 8 13 1 0 0 1 4 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair18_2 : Strip 18 2 := by
  intro x s hx hs
  exact box 18 2 8 13 1 0 0 1 2 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair18_3 : Strip 18 3 := by
  intro x s hx hs
  exact box 18 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair18_4 : Strip 18 4 := by
  intro x s hx hs
  by_cases left : s+1 ≤ x
  · exact box 18 4 14 13 1 1 1 0 5 2 2 31 (by decide +kernel) (s-13) (x-(s+1)) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 18 4 8 13 1 1 0 1 3 3 1 31 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+0 ∨ s = x+1 ∨ s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h0 | h1 | h2 | h3 | h4
  · exact box 18 4 13 13 1 1 0 0 3 3 0 42 (by decide +kernel) (x-13) 0 x s (by omega) (by omega)
  · exact box 18 4 12 13 1 1 0 0 5 3 0 38 (by decide +kernel) (x-12) 0 x s (by omega) (by omega)
  · exact box 18 4 11 13 1 1 0 0 3 3 0 37 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 18 4 10 13 1 1 0 0 3 3 0 35 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 18 4 9 13 1 1 0 0 3 3 0 33 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair18_5 : Strip 18 5 := by
  intro x s hx hs
  exact box 18 5 8 13 1 0 0 1 6 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair18_6 : Strip 18 6 := by
  intro x s hx hs
  exact box 18 6 8 13 1 0 0 1 5 0 0 1 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair18_8 : Strip 18 8 := by
  intro x s hx hs
  exact box 18 8 8 13 1 0 0 1 5 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair18_9 : Strip 18 9 := by
  intro x s hx hs
  exact box 18 9 8 13 1 0 0 1 3 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long18 : LongGap 18 := by
  intro d hd hu hn
  interval_cases d
  · exact pair18_1
  · exact pair18_2
  · exact pair18_3
  · exact pair18_4
  · exact pair18_5
  · exact pair18_6
  · contradiction
  · exact pair18_8
  · exact pair18_9

private theorem pair23_1 : Strip 23 1 := by
  intro x s hx hs
  by_cases left : s ≤ x+0
  · exact box 23 1 13 13 1 1 1 0 6 2 2 29 (by decide +kernel) (s-13) (x+0-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 23 1 8 13 1 1 0 1 3 2 0 16 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+1 ∨ s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h1 | h2 | h3 | h4
  · exact box 23 1 12 13 1 1 0 0 3 2 0 24 (by decide +kernel) (x-12) 0 x s (by omega) (by omega)
  · exact box 23 1 11 13 1 1 0 0 3 2 0 22 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 23 1 10 13 1 1 0 0 3 2 0 20 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 23 1 9 13 1 1 0 0 3 2 0 18 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair23_2 : Strip 23 2 := by
  intro x s hx hs
  exact box 23 2 8 13 1 0 0 1 3 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair23_3 : Strip 23 3 := by
  intro x s hx hs
  exact box 23 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair23_4 : Strip 23 4 := by
  intro x s hx hs
  by_cases left : s+1 ≤ x
  · exact box 23 4 14 13 1 1 1 0 6 2 1 28 (by decide +kernel) (s-13) (x-(s+1)) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 23 4 8 13 1 1 0 1 4 2 0 18 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+0 ∨ s = x+1 ∨ s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h0 | h1 | h2 | h3 | h4
  · exact box 23 4 13 13 1 1 0 0 3 3 0 40 (by decide +kernel) (x-13) 0 x s (by omega) (by omega)
  · exact box 23 4 12 13 1 1 0 0 3 3 0 36 (by decide +kernel) (x-12) 0 x s (by omega) (by omega)
  · exact box 23 4 11 13 1 1 0 0 2 2 0 24 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 23 4 10 13 1 1 0 0 3 3 0 30 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 23 4 9 13 1 1 0 0 3 3 0 27 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair23_5 : Strip 23 5 := by
  intro x s hx hs
  exact box 23 5 8 13 1 0 0 1 3 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair23_6 : Strip 23 6 := by
  intro x s hx hs
  exact box 23 6 8 13 1 0 0 1 2 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair23_8 : Strip 23 8 := by
  intro x s hx hs
  exact box 23 8 8 13 1 0 0 1 4 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair23_9 : Strip 23 9 := by
  intro x s hx hs
  exact box 23 9 8 13 1 0 0 1 3 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long23 : LongGap 23 := by
  intro d hd hu hn
  interval_cases d
  · exact pair23_1
  · exact pair23_2
  · exact pair23_3
  · exact pair23_4
  · exact pair23_5
  · exact pair23_6
  · contradiction
  · exact pair23_8
  · exact pair23_9

private theorem pair35_1 : Strip 35 1 := by
  intro x s hx hs
  exact box 35 1 8 13 1 0 0 1 2 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair35_2 : Strip 35 2 := by
  intro x s hx hs
  exact box 35 2 8 13 1 0 0 1 6 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair35_3 : Strip 35 3 := by
  intro x s hx hs
  exact box 35 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair35_4 : Strip 35 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+1
  · exact box 35 4 12 13 1 1 1 0 6 2 1 26 (by decide +kernel) (s-13) (x+1-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 35 4 8 13 1 1 0 1 3 2 0 18 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h2 | h3 | h4
  · exact box 35 4 11 13 1 1 0 0 3 3 0 34 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 35 4 10 13 1 1 0 0 3 2 0 22 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 35 4 9 13 1 1 0 0 3 2 0 20 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair35_5 : Strip 35 5 := by
  intro x s hx hs
  exact box 35 5 8 13 1 0 0 1 4 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair35_6 : Strip 35 6 := by
  intro x s hx hs
  exact box 35 6 8 13 1 0 0 1 3 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair35_8 : Strip 35 8 := by
  intro x s hx hs
  exact box 35 8 8 13 1 0 0 1 3 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair35_9 : Strip 35 9 := by
  intro x s hx hs
  exact box 35 9 8 13 1 0 0 1 3 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long35 : LongGap 35 := by
  intro d hd hu hn
  interval_cases d
  · exact pair35_1
  · exact pair35_2
  · exact pair35_3
  · exact pair35_4
  · exact pair35_5
  · exact pair35_6
  · contradiction
  · exact pair35_8
  · exact pair35_9

private theorem pair43_1 : Strip 43 1 := by
  intro x s hx hs
  exact box 43 1 8 13 1 0 0 1 4 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair43_2 : Strip 43 2 := by
  intro x s hx hs
  exact box 43 2 8 13 1 0 0 1 2 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair43_3 : Strip 43 3 := by
  intro x s hx hs
  exact box 43 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair43_4 : Strip 43 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+1
  · exact box 43 4 12 13 1 1 1 0 6 2 2 30 (by decide +kernel) (s-13) (x+1-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 43 4 8 13 1 1 0 1 4 2 0 19 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h2 | h3 | h4
  · exact box 43 4 11 13 1 1 0 0 3 3 0 33 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 43 4 10 13 1 1 0 0 3 3 0 30 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 43 4 9 13 1 1 0 0 3 3 0 27 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair43_5 : Strip 43 5 := by
  intro x s hx hs
  exact box 43 5 8 13 1 0 0 1 5 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair43_6 : Strip 43 6 := by
  intro x s hx hs
  exact box 43 6 8 13 1 0 0 1 4 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair43_8 : Strip 43 8 := by
  intro x s hx hs
  exact box 43 8 8 13 1 0 0 1 5 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair43_9 : Strip 43 9 := by
  intro x s hx hs
  exact box 43 9 8 13 1 0 0 1 2 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long43 : LongGap 43 := by
  intro d hd hu hn
  interval_cases d
  · exact pair43_1
  · exact pair43_2
  · exact pair43_3
  · exact pair43_4
  · exact pair43_5
  · exact pair43_6
  · contradiction
  · exact pair43_8
  · exact pair43_9

private theorem pair52_1 : Strip 52 1 := by
  intro x s hx hs
  by_cases left : s ≤ x+1
  · exact box 52 1 12 13 1 1 1 0 2 2 2 26 (by decide +kernel) (s-13) (x+1-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 52 1 8 13 1 1 0 1 2 2 0 18 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h2 | h3 | h4
  · exact box 52 1 11 13 1 1 0 0 3 4 0 49 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 52 1 10 13 1 1 0 0 2 2 0 22 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 52 1 9 13 1 1 0 0 2 2 0 20 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair52_2 : Strip 52 2 := by
  intro x s hx hs
  by_cases left : s ≤ x+1
  · exact box 52 2 12 13 1 1 1 0 5 8 5 104 (by decide +kernel) (s-13) (x+1-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 52 2 8 13 1 1 0 1 2 2 0 18 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h2 | h3 | h4
  · exact box 52 2 11 13 1 1 0 0 4 2 0 25 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 52 2 10 13 1 1 0 0 2 2 0 22 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 52 2 9 13 1 1 0 0 2 2 0 20 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair52_3 : Strip 52 3 := by
  intro x s hx hs
  exact box 52 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair52_4 : Strip 52 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+1
  · exact box 52 4 12 13 1 1 1 0 5 2 2 29 (by decide +kernel) (s-13) (x+1-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 52 4 8 13 1 1 0 1 2 2 0 18 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h2 | h3 | h4
  · exact box 52 4 11 13 1 1 0 0 4 4 0 51 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 52 4 10 13 1 1 0 0 2 2 0 22 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 52 4 9 13 1 1 0 0 2 2 0 20 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair52_5 : Strip 52 5 := by
  intro x s hx hs
  exact box 52 5 8 13 1 0 0 1 6 1 0 12 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair52_6 : Strip 52 6 := by
  intro x s hx hs
  exact box 52 6 8 13 1 0 0 1 5 0 0 1 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair52_8 : Strip 52 8 := by
  intro x s hx hs
  exact box 52 8 8 13 1 0 0 1 5 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair52_9 : Strip 52 9 := by
  intro x s hx hs
  exact box 52 9 8 13 1 0 0 1 3 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long52 : LongGap 52 := by
  intro d hd hu hn
  interval_cases d
  · exact pair52_1
  · exact pair52_2
  · exact pair52_3
  · exact pair52_4
  · exact pair52_5
  · exact pair52_6
  · contradiction
  · exact pair52_8
  · exact pair52_9

private theorem pair65_1 : Strip 65 1 := by
  intro x s hx hs
  by_cases left : s ≤ x+1
  · exact box 65 1 12 13 1 1 1 0 5 8 5 104 (by decide +kernel) (s-13) (x+1-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 65 1 8 13 1 1 0 1 3 2 0 17 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h2 | h3 | h4
  · exact box 65 1 11 13 1 1 0 0 3 2 0 23 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 65 1 10 13 1 1 0 0 3 2 0 21 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 65 1 9 13 1 1 0 0 3 2 0 19 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair65_2 : Strip 65 2 := by
  intro x s hx hs
  exact box 65 2 8 13 1 0 0 1 3 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair65_3 : Strip 65 3 := by
  intro x s hx hs
  exact box 65 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair65_4 : Strip 65 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+1
  · exact box 65 4 12 13 1 1 1 0 5 2 2 29 (by decide +kernel) (s-13) (x+1-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 65 4 8 13 1 1 0 1 3 2 0 18 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h2 | h3 | h4
  · exact box 65 4 11 13 1 1 0 0 2 2 0 25 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 65 4 10 13 1 1 0 0 3 2 0 22 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 65 4 9 13 1 1 0 0 3 2 0 20 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair65_5 : Strip 65 5 := by
  intro x s hx hs
  exact box 65 5 8 13 1 0 0 1 3 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair65_6 : Strip 65 6 := by
  intro x s hx hs
  exact box 65 6 8 13 1 0 0 1 2 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair65_8 : Strip 65 8 := by
  intro x s hx hs
  exact box 65 8 8 13 1 0 0 1 5 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair65_9 : Strip 65 9 := by
  intro x s hx hs
  exact box 65 9 8 13 1 0 0 1 2 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long65 : LongGap 65 := by
  intro d hd hu hn
  interval_cases d
  · exact pair65_1
  · exact pair65_2
  · exact pair65_3
  · exact pair65_4
  · exact pair65_5
  · exact pair65_6
  · contradiction
  · exact pair65_8
  · exact pair65_9

private theorem pair66_1 : Strip 66 1 := by
  intro x s hx hs
  by_cases left : s ≤ x+1
  · exact box 66 1 12 13 1 1 1 0 6 10 6 129 (by decide +kernel) (s-13) (x+1-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 66 1 8 13 1 1 0 1 3 4 1 38 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h2 | h3 | h4
  · exact box 66 1 11 13 1 1 0 0 3 4 0 47 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 66 1 10 13 1 1 0 0 3 3 0 34 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 66 1 9 13 1 1 0 0 3 3 0 30 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair66_2 : Strip 66 2 := by
  intro x s hx hs
  exact box 66 2 8 13 1 0 0 1 3 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair66_3 : Strip 66 3 := by
  intro x s hx hs
  exact box 66 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair66_4 : Strip 66 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+0
  · exact box 66 4 13 13 1 1 1 0 5 2 2 31 (by decide +kernel) (s-13) (x+0-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 66 4 8 13 1 1 0 1 3 2 0 17 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+1 ∨ s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h1 | h2 | h3 | h4
  · exact box 66 4 12 13 1 1 0 0 2 2 0 25 (by decide +kernel) (x-12) 0 x s (by omega) (by omega)
  · exact box 66 4 11 13 1 1 0 0 2 2 0 25 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 66 4 10 13 1 1 0 0 3 2 0 21 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 66 4 9 13 1 1 0 0 3 2 0 19 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair66_5 : Strip 66 5 := by
  intro x s hx hs
  exact box 66 5 8 13 1 0 0 1 6 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair66_6 : Strip 66 6 := by
  intro x s hx hs
  exact box 66 6 8 13 1 0 0 1 2 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair66_8 : Strip 66 8 := by
  intro x s hx hs
  exact box 66 8 8 13 1 0 0 1 3 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair66_9 : Strip 66 9 := by
  intro x s hx hs
  exact box 66 9 8 13 1 0 0 1 3 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long66 : LongGap 66 := by
  intro d hd hu hn
  interval_cases d
  · exact pair66_1
  · exact pair66_2
  · exact pair66_3
  · exact pair66_4
  · exact pair66_5
  · exact pair66_6
  · contradiction
  · exact pair66_8
  · exact pair66_9

private theorem pair82_1 : Strip 82 1 := by
  intro x s hx hs
  exact box 82 1 8 13 1 0 0 1 7 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair82_2 : Strip 82 2 := by
  intro x s hx hs
  exact box 82 2 8 13 1 0 0 1 6 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair82_3 : Strip 82 3 := by
  intro x s hx hs
  exact box 82 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair82_4 : Strip 82 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+0
  · exact box 82 4 13 13 1 1 1 0 2 2 2 28 (by decide +kernel) (s-13) (x+0-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 82 4 8 13 1 1 0 1 2 2 0 18 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+1 ∨ s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h1 | h2 | h3 | h4
  · exact box 82 4 12 13 1 1 0 0 2 2 0 27 (by decide +kernel) (x-12) 0 x s (by omega) (by omega)
  · exact box 82 4 11 13 1 1 0 0 4 2 0 25 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 82 4 10 13 1 1 0 0 2 2 0 22 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 82 4 9 13 1 1 0 0 2 2 0 20 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair82_5 : Strip 82 5 := by
  intro x s hx hs
  exact box 82 5 8 13 1 0 0 1 6 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair82_6 : Strip 82 6 := by
  intro x s hx hs
  exact box 82 6 8 13 1 0 0 1 4 1 0 12 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair82_8 : Strip 82 8 := by
  intro x s hx hs
  exact box 82 8 8 13 1 0 0 1 3 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair82_9 : Strip 82 9 := by
  intro x s hx hs
  exact box 82 9 8 13 1 0 0 1 2 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long82 : LongGap 82 := by
  intro d hd hu hn
  interval_cases d
  · exact pair82_1
  · exact pair82_2
  · exact pair82_3
  · exact pair82_4
  · exact pair82_5
  · exact pair82_6
  · contradiction
  · exact pair82_8
  · exact pair82_9

private theorem pair102_1 : Strip 102 1 := by
  intro x s hx hs
  exact box 102 1 8 13 1 0 0 1 7 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair102_2 : Strip 102 2 := by
  intro x s hx hs
  by_cases left : s ≤ x+0
  · exact box 102 2 13 13 1 1 1 0 7 12 7 161 (by decide +kernel) (s-13) (x+0-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 102 2 8 13 1 1 0 1 4 6 2 60 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+1 ∨ s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h1 | h2 | h3 | h4
  · exact box 102 2 12 13 1 1 0 0 4 2 0 25 (by decide +kernel) (x-12) 0 x s (by omega) (by omega)
  · exact box 102 2 11 13 1 1 0 0 3 2 0 25 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 102 2 10 13 1 1 0 0 3 3 0 33 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 102 2 9 13 1 1 0 0 2 2 0 22 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair102_3 : Strip 102 3 := by
  intro x s hx hs
  exact box 102 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair102_4 : Strip 102 4 := by
  intro x s hx hs
  by_cases left : s+1 ≤ x
  · exact box 102 4 14 13 1 1 1 0 6 2 1 28 (by decide +kernel) (s-13) (x-(s+1)) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 102 4 8 13 1 1 0 1 4 2 0 18 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+0 ∨ s = x+1 ∨ s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h0 | h1 | h2 | h3 | h4
  · exact box 102 4 13 13 1 1 0 0 3 3 0 43 (by decide +kernel) (x-13) 0 x s (by omega) (by omega)
  · exact box 102 4 12 13 1 1 0 0 2 2 0 26 (by decide +kernel) (x-12) 0 x s (by omega) (by omega)
  · exact box 102 4 11 13 1 1 0 0 5 2 0 26 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 102 4 10 13 1 1 0 0 4 2 0 22 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 102 4 9 13 1 1 0 0 4 2 0 20 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair102_5 : Strip 102 5 := by
  intro x s hx hs
  exact box 102 5 8 13 1 0 0 1 3 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair102_6 : Strip 102 6 := by
  intro x s hx hs
  exact box 102 6 8 13 1 0 0 1 5 0 0 1 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair102_8 : Strip 102 8 := by
  intro x s hx hs
  exact box 102 8 8 13 1 0 0 1 5 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair102_9 : Strip 102 9 := by
  intro x s hx hs
  exact box 102 9 8 13 1 0 0 1 3 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long102 : LongGap 102 := by
  intro d hd hu hn
  interval_cases d
  · exact pair102_1
  · exact pair102_2
  · exact pair102_3
  · exact pair102_4
  · exact pair102_5
  · exact pair102_6
  · contradiction
  · exact pair102_8
  · exact pair102_9

private theorem pair103_1 : Strip 103 1 := by
  intro x s hx hs
  exact box 103 1 8 13 1 0 0 1 7 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair103_2 : Strip 103 2 := by
  intro x s hx hs
  exact box 103 2 8 13 1 0 0 1 6 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair103_3 : Strip 103 3 := by
  intro x s hx hs
  exact box 103 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair103_4 : Strip 103 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+0
  · exact box 103 4 13 13 1 1 1 0 3 2 2 29 (by decide +kernel) (s-13) (x+0-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 103 4 8 13 1 1 0 1 3 2 0 19 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+1 ∨ s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h1 | h2 | h3 | h4
  · exact box 103 4 12 13 1 1 0 0 3 3 0 36 (by decide +kernel) (x-12) 0 x s (by omega) (by omega)
  · exact box 103 4 11 13 1 1 0 0 3 3 0 33 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 103 4 10 13 1 1 0 0 3 3 0 30 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 103 4 9 13 1 1 0 0 3 2 0 21 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair103_5 : Strip 103 5 := by
  intro x s hx hs
  exact box 103 5 8 13 1 0 0 1 3 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair103_6 : Strip 103 6 := by
  intro x s hx hs
  exact box 103 6 8 13 1 0 0 1 5 0 0 1 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair103_8 : Strip 103 8 := by
  intro x s hx hs
  exact box 103 8 8 13 1 0 0 1 3 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair103_9 : Strip 103 9 := by
  intro x s hx hs
  exact box 103 9 8 13 1 0 0 1 3 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long103 : LongGap 103 := by
  intro d hd hu hn
  interval_cases d
  · exact pair103_1
  · exact pair103_2
  · exact pair103_3
  · exact pair103_4
  · exact pair103_5
  · exact pair103_6
  · contradiction
  · exact pair103_8
  · exact pair103_9

private theorem pair105_1 : Strip 105 1 := by
  intro x s hx hs
  exact box 105 1 8 13 1 0 0 1 7 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair105_2 : Strip 105 2 := by
  intro x s hx hs
  exact box 105 2 8 13 1 0 0 1 7 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair105_3 : Strip 105 3 := by
  intro x s hx hs
  exact box 105 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair105_4 : Strip 105 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+2
  · exact box 105 4 11 13 1 1 1 0 5 2 2 28 (by decide +kernel) (s-13) (x+2-s) x s (by omega) (by omega)
  by_cases right : x+6 ≤ s
  · exact box 105 4 8 14 1 1 0 1 5 2 0 22 (by decide +kernel) (x-8) (s-(x+6)) x s (by omega) (by omega)
  have cases : s = x+3 ∨ s = x+4 ∨ s = x+5 := by omega
  rcases cases with h3 | h4 | h5
  · exact box 105 4 10 13 1 1 0 0 3 3 0 33 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 105 4 9 13 1 1 0 0 3 3 0 30 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)
  · exact box 105 4 8 13 1 1 0 0 3 3 0 27 (by decide +kernel) (x-8) 0 x s (by omega) (by omega)

private theorem pair105_5 : Strip 105 5 := by
  intro x s hx hs
  exact box 105 5 8 13 1 0 0 1 3 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair105_6 : Strip 105 6 := by
  intro x s hx hs
  exact box 105 6 8 13 1 0 0 1 4 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair105_8 : Strip 105 8 := by
  intro x s hx hs
  exact box 105 8 8 13 1 0 0 1 5 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair105_9 : Strip 105 9 := by
  intro x s hx hs
  exact box 105 9 8 13 1 0 0 1 3 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long105 : LongGap 105 := by
  intro d hd hu hn
  interval_cases d
  · exact pair105_1
  · exact pair105_2
  · exact pair105_3
  · exact pair105_4
  · exact pair105_5
  · exact pair105_6
  · contradiction
  · exact pair105_8
  · exact pair105_9

private theorem pair402_1 : Strip 402 1 := by
  intro x s hx hs
  by_cases left : s ≤ x+2
  · exact box 402 1 11 13 1 1 1 0 7 12 7 149 (by decide +kernel) (s-13) (x+2-s) x s (by omega) (by omega)
  by_cases right : x+6 ≤ s
  · exact box 402 1 8 14 1 1 0 1 4 4 1 43 (by decide +kernel) (x-8) (s-(x+6)) x s (by omega) (by omega)
  have cases : s = x+3 ∨ s = x+4 ∨ s = x+5 := by omega
  rcases cases with h3 | h4 | h5
  · exact box 402 1 10 13 1 1 0 0 3 3 0 37 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 402 1 9 13 1 1 0 0 4 4 0 40 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)
  · exact box 402 1 8 13 1 1 0 0 3 3 0 29 (by decide +kernel) (x-8) 0 x s (by omega) (by omega)

private theorem pair402_2 : Strip 402 2 := by
  intro x s hx hs
  exact box 402 2 8 13 1 0 0 1 6 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair402_3 : Strip 402 3 := by
  intro x s hx hs
  exact box 402 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair402_4 : Strip 402 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+1
  · exact box 402 4 12 13 1 1 1 0 7 2 2 31 (by decide +kernel) (s-13) (x+1-s) x s (by omega) (by omega)
  by_cases right : x+8 ≤ s
  · exact box 402 4 8 16 1 1 0 1 4 5 2 58 (by decide +kernel) (x-8) (s-(x+8)) x s (by omega) (by omega)
  have cases : s = x+2 ∨ s = x+3 ∨ s = x+4 ∨ s = x+5 ∨ s = x+6 ∨ s = x+7 := by omega
  rcases cases with h2 | h3 | h4 | h5 | h6 | h7
  · exact box 402 4 11 13 1 1 0 0 4 3 0 40 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 402 4 10 13 1 1 0 0 4 2 0 23 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 402 4 9 13 1 1 0 0 4 2 0 23 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)
  · exact box 402 4 8 13 1 1 0 0 4 2 0 22 (by decide +kernel) (x-8) 0 x s (by omega) (by omega)
  · exact box 402 4 8 14 1 1 0 0 4 3 0 31 (by decide +kernel) (x-8) 0 x s (by omega) (by omega)
  · exact box 402 4 8 15 1 1 0 0 4 4 0 40 (by decide +kernel) (x-8) 0 x s (by omega) (by omega)

private theorem pair402_5 : Strip 402 5 := by
  intro x s hx hs
  exact box 402 5 8 13 1 0 0 1 6 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair402_6 : Strip 402 6 := by
  intro x s hx hs
  exact box 402 6 8 13 1 0 0 1 4 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair402_8 : Strip 402 8 := by
  intro x s hx hs
  exact box 402 8 8 13 1 0 0 1 3 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair402_9 : Strip 402 9 := by
  intro x s hx hs
  exact box 402 9 8 13 1 0 0 1 2 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long402 : LongGap 402 := by
  intro d hd hu hn
  interval_cases d
  · exact pair402_1
  · exact pair402_2
  · exact pair402_3
  · exact pair402_4
  · exact pair402_5
  · exact pair402_6
  · contradiction
  · exact pair402_8
  · exact pair402_9

private theorem pair405_1 : Strip 405 1 := by
  intro x s hx hs
  by_cases left : s ≤ x+2
  · exact box 405 1 11 13 1 1 1 0 4 6 4 75 (by decide +kernel) (s-13) (x+2-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 405 1 8 13 1 1 0 1 3 2 0 17 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+3 ∨ s = x+4 := by omega
  rcases cases with h3 | h4
  · exact box 405 1 10 13 1 1 0 0 2 2 0 24 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 405 1 9 13 1 1 0 0 3 2 0 19 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair405_2 : Strip 405 2 := by
  intro x s hx hs
  exact box 405 2 8 13 1 0 0 1 6 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair405_3 : Strip 405 3 := by
  intro x s hx hs
  exact box 405 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair405_4 : Strip 405 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+1
  · exact box 405 4 12 13 1 1 1 0 4 2 2 29 (by decide +kernel) (s-13) (x+1-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 405 4 8 13 1 1 0 1 5 2 0 20 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h2 | h3 | h4
  · exact box 405 4 11 13 1 1 0 0 2 2 0 25 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 405 4 10 13 1 1 0 0 4 2 0 24 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 405 4 9 13 1 1 0 0 4 3 0 34 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair405_5 : Strip 405 5 := by
  intro x s hx hs
  exact box 405 5 8 13 1 0 0 1 3 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair405_6 : Strip 405 6 := by
  intro x s hx hs
  exact box 405 6 8 13 1 0 0 1 3 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair405_8 : Strip 405 8 := by
  intro x s hx hs
  exact box 405 8 8 13 1 0 0 1 3 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair405_9 : Strip 405 9 := by
  intro x s hx hs
  exact box 405 9 8 13 1 0 0 1 2 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long405 : LongGap 405 := by
  intro d hd hu hn
  interval_cases d
  · exact pair405_1
  · exact pair405_2
  · exact pair405_3
  · exact pair405_4
  · exact pair405_5
  · exact pair405_6
  · contradiction
  · exact pair405_8
  · exact pair405_9

private theorem pair406_1 : Strip 406 1 := by
  intro x s hx hs
  by_cases left : s ≤ x+2
  · exact box 406 1 11 13 1 1 1 0 6 2 2 26 (by decide +kernel) (s-13) (x+2-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 406 1 8 13 1 1 0 1 3 4 1 41 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+3 ∨ s = x+4 := by omega
  rcases cases with h3 | h4
  · exact box 406 1 10 13 1 1 0 0 2 2 0 24 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 406 1 9 13 1 1 0 0 4 3 0 31 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair406_2 : Strip 406 2 := by
  intro x s hx hs
  exact box 406 2 8 13 1 0 0 1 3 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair406_3 : Strip 406 3 := by
  intro x s hx hs
  exact box 406 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair406_4 : Strip 406 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+1
  · exact box 406 4 12 13 1 1 1 0 3 2 2 28 (by decide +kernel) (s-13) (x+1-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 406 4 8 13 1 1 0 1 3 2 0 20 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+2 ∨ s = x+3 ∨ s = x+4 := by omega
  rcases cases with h2 | h3 | h4
  · exact box 406 4 11 13 1 1 0 0 3 2 0 25 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 406 4 10 13 1 1 0 0 3 2 0 24 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 406 4 9 13 1 1 0 0 4 4 0 45 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair406_5 : Strip 406 5 := by
  intro x s hx hs
  exact box 406 5 8 13 1 0 0 1 5 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair406_6 : Strip 406 6 := by
  intro x s hx hs
  exact box 406 6 8 13 1 0 0 1 2 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair406_8 : Strip 406 8 := by
  intro x s hx hs
  exact box 406 8 8 13 1 0 0 1 3 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair406_9 : Strip 406 9 := by
  intro x s hx hs
  exact box 406 9 8 13 1 0 0 1 2 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long406 : LongGap 406 := by
  intro d hd hu hn
  interval_cases d
  · exact pair406_1
  · exact pair406_2
  · exact pair406_3
  · exact pair406_4
  · exact pair406_5
  · exact pair406_6
  · contradiction
  · exact pair406_8
  · exact pair406_9

private theorem pair502_1 : Strip 502 1 := by
  intro x s hx hs
  by_cases left : s ≤ x+3
  · exact box 502 1 10 13 1 1 1 0 3 2 2 25 (by decide +kernel) (s-13) (x+3-s) x s (by omega) (by omega)
  by_cases right : x+6 ≤ s
  · exact box 502 1 8 14 1 1 0 1 3 2 0 21 (by decide +kernel) (x-8) (s-(x+6)) x s (by omega) (by omega)
  have cases : s = x+4 ∨ s = x+5 := by omega
  rcases cases with h4 | h5
  · exact box 502 1 9 13 1 1 0 0 3 2 0 22 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)
  · exact box 502 1 8 13 1 1 0 0 3 4 0 43 (by decide +kernel) (x-8) 0 x s (by omega) (by omega)

private theorem pair502_2 : Strip 502 2 := by
  intro x s hx hs
  by_cases left : s ≤ x+1
  · exact box 502 2 12 13 1 1 1 0 6 10 6 130 (by decide +kernel) (s-13) (x+1-s) x s (by omega) (by omega)
  by_cases right : x+6 ≤ s
  · exact box 502 2 8 14 1 1 0 1 6 9 4 102 (by decide +kernel) (x-8) (s-(x+6)) x s (by omega) (by omega)
  have cases : s = x+2 ∨ s = x+3 ∨ s = x+4 ∨ s = x+5 := by omega
  rcases cases with h2 | h3 | h4 | h5
  · exact box 502 2 11 13 1 1 0 0 4 5 0 61 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 502 2 10 13 1 1 0 0 4 2 0 24 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 502 2 9 13 1 1 0 0 3 3 0 33 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)
  · exact box 502 2 8 13 1 1 0 0 4 4 0 40 (by decide +kernel) (x-8) 0 x s (by omega) (by omega)

private theorem pair502_3 : Strip 502 3 := by
  intro x s hx hs
  exact box 502 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair502_4 : Strip 502 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+1
  · exact box 502 4 12 13 1 1 1 0 6 2 2 30 (by decide +kernel) (s-13) (x+1-s) x s (by omega) (by omega)
  by_cases right : x+7 ≤ s
  · exact box 502 4 8 15 1 1 0 1 5 7 3 81 (by decide +kernel) (x-8) (s-(x+7)) x s (by omega) (by omega)
  have cases : s = x+2 ∨ s = x+3 ∨ s = x+4 ∨ s = x+5 ∨ s = x+6 := by omega
  rcases cases with h2 | h3 | h4 | h5 | h6
  · exact box 502 4 11 13 1 1 0 0 4 2 0 24 (by decide +kernel) (x-11) 0 x s (by omega) (by omega)
  · exact box 502 4 10 13 1 1 0 0 3 3 0 37 (by decide +kernel) (x-10) 0 x s (by omega) (by omega)
  · exact box 502 4 9 13 1 1 0 0 2 2 0 22 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)
  · exact box 502 4 8 13 1 1 0 0 3 3 0 29 (by decide +kernel) (x-8) 0 x s (by omega) (by omega)
  · exact box 502 4 8 14 1 1 0 0 4 4 0 39 (by decide +kernel) (x-8) 0 x s (by omega) (by omega)

private theorem pair502_5 : Strip 502 5 := by
  intro x s hx hs
  exact box 502 5 8 13 1 0 0 1 3 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair502_6 : Strip 502 6 := by
  intro x s hx hs
  exact box 502 6 8 13 1 0 0 1 4 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair502_8 : Strip 502 8 := by
  intro x s hx hs
  exact box 502 8 8 13 1 0 0 1 5 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair502_9 : Strip 502 9 := by
  intro x s hx hs
  exact box 502 9 8 13 1 0 0 1 3 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long502 : LongGap 502 := by
  intro d hd hu hn
  interval_cases d
  · exact pair502_1
  · exact pair502_2
  · exact pair502_3
  · exact pair502_4
  · exact pair502_5
  · exact pair502_6
  · contradiction
  · exact pair502_8
  · exact pair502_9

private theorem pair805_1 : Strip 805 1 := by
  intro x s hx hs
  by_cases left : s ≤ x+3
  · exact box 805 1 10 13 1 1 1 0 3 4 3 49 (by decide +kernel) (s-13) (x+3-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 805 1 8 13 1 1 0 1 3 2 0 17 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+4 := by omega
  exact box 805 1 9 13 1 1 0 0 2 2 0 23 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair805_2 : Strip 805 2 := by
  intro x s hx hs
  exact box 805 2 8 13 1 0 0 1 4 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair805_3 : Strip 805 3 := by
  intro x s hx hs
  exact box 805 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair805_4 : Strip 805 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+3
  · exact box 805 4 10 13 1 1 1 0 3 2 2 26 (by decide +kernel) (s-13) (x+3-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 805 4 8 13 1 1 0 1 3 2 0 20 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+4 := by omega
  exact box 805 4 9 13 1 1 0 0 4 2 0 25 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair805_5 : Strip 805 5 := by
  intro x s hx hs
  exact box 805 5 8 13 1 0 0 1 3 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair805_6 : Strip 805 6 := by
  intro x s hx hs
  exact box 805 6 8 13 1 0 0 1 5 0 0 1 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair805_8 : Strip 805 8 := by
  intro x s hx hs
  exact box 805 8 8 13 1 0 0 1 5 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair805_9 : Strip 805 9 := by
  intro x s hx hs
  exact box 805 9 8 13 1 0 0 1 3 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long805 : LongGap 805 := by
  intro d hd hu hn
  interval_cases d
  · exact pair805_1
  · exact pair805_2
  · exact pair805_3
  · exact pair805_4
  · exact pair805_5
  · exact pair805_6
  · contradiction
  · exact pair805_8
  · exact pair805_9

private theorem pair806_1 : Strip 806 1 := by
  intro x s hx hs
  by_cases left : s ≤ x+3
  · exact box 806 1 10 13 1 1 1 0 3 4 3 49 (by decide +kernel) (s-13) (x+3-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 806 1 8 13 1 1 0 1 4 2 0 19 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+4 := by omega
  exact box 806 1 9 13 1 1 0 0 2 2 0 23 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair806_2 : Strip 806 2 := by
  intro x s hx hs
  exact box 806 2 8 13 1 0 0 1 3 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair806_3 : Strip 806 3 := by
  intro x s hx hs
  exact box 806 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair806_4 : Strip 806 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+3
  · exact box 806 4 10 13 1 1 1 0 3 2 2 26 (by decide +kernel) (s-13) (x+3-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 806 4 8 13 1 1 0 1 5 2 0 19 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  have cases : s = x+4 := by omega
  exact box 806 4 9 13 1 1 0 0 3 2 0 23 (by decide +kernel) (x-9) 0 x s (by omega) (by omega)

private theorem pair806_5 : Strip 806 5 := by
  intro x s hx hs
  exact box 806 5 8 13 1 0 0 1 5 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair806_6 : Strip 806 6 := by
  intro x s hx hs
  exact box 806 6 8 13 1 0 0 1 2 1 0 9 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair806_8 : Strip 806 8 := by
  intro x s hx hs
  exact box 806 8 8 13 1 0 0 1 3 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair806_9 : Strip 806 9 := by
  intro x s hx hs
  exact box 806 9 8 13 1 0 0 1 3 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long806 : LongGap 806 := by
  intro d hd hu hn
  interval_cases d
  · exact pair806_1
  · exact pair806_2
  · exact pair806_3
  · exact pair806_4
  · exact pair806_5
  · exact pair806_6
  · contradiction
  · exact pair806_8
  · exact pair806_9

private theorem pair8002_1 : Strip 8002 1 := by
  intro x s hx hs
  by_cases left : s ≤ x+5
  · exact box 8002 1 8 13 1 1 1 0 3 4 3 45 (by decide +kernel) (s-13) (x+5-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 8002 1 8 13 1 1 0 1 4 6 2 62 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  omega

private theorem pair8002_2 : Strip 8002 2 := by
  intro x s hx hs
  by_cases left : s ≤ x+5
  · exact box 8002 2 8 13 1 1 1 0 3 4 3 45 (by decide +kernel) (s-13) (x+5-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 8002 2 8 13 1 1 0 1 4 6 2 62 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  omega

private theorem pair8002_3 : Strip 8002 3 := by
  intro x s hx hs
  exact box 8002 3 8 13 1 0 0 1 3 0 0 0 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair8002_4 : Strip 8002 4 := by
  intro x s hx hs
  by_cases left : s ≤ x+5
  · exact box 8002 4 8 13 1 1 1 0 3 4 3 45 (by decide +kernel) (s-13) (x+5-s) x s (by omega) (by omega)
  by_cases right : x+5 ≤ s
  · exact box 8002 4 8 13 1 1 0 1 4 2 0 20 (by decide +kernel) (x-8) (s-(x+5)) x s (by omega) (by omega)
  omega

private theorem pair8002_5 : Strip 8002 5 := by
  intro x s hx hs
  exact box 8002 5 8 13 1 0 0 1 6 1 0 11 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair8002_6 : Strip 8002 6 := by
  intro x s hx hs
  exact box 8002 6 8 13 1 0 0 1 4 1 0 10 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair8002_8 : Strip 8002 8 := by
  intro x s hx hs
  exact box 8002 8 8 13 1 0 0 1 5 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem pair8002_9 : Strip 8002 9 := by
  intro x s hx hs
  exact box 8002 9 8 13 1 0 0 1 3 0 0 2 (by decide +kernel) (x-8) (s-13) x s (by omega) (by omega)

private theorem long8002 : LongGap 8002 := by
  intro d hd hu hn
  interval_cases d
  · exact pair8002_1
  · exact pair8002_2
  · exact pair8002_3
  · exact pair8002_4
  · exact pair8002_5
  · exact pair8002_6
  · contradiction
  · exact pair8002_8
  · exact pair8002_9

private def permitted (t : ℕ) : Bool :=
  t == 18 || t == 23 || t == 35 || t == 43 || t == 52 || t == 65 || t == 66 || t == 82 || t == 102 || t == 103 || t == 105 || t == 402 || t == 405 || t == 406 || t == 502 || t == 805 || t == 806 || t == 8002

private theorem allowed (t : ℕ) (ht : permitted t = true) : LongGap t := by
  simp only [permitted, Bool.or_eq_true, beq_iff_eq, or_assoc] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact long18
  · exact long23
  · exact long35
  · exact long43
  · exact long52
  · exact long65
  · exact long66
  · exact long82
  · exact long102
  · exact long103
  · exact long105
  · exact long402
  · exact long405
  · exact long406
  · exact long502
  · exact long805
  · exact long806
  · exact long8002

private theorem peel {m g n : ℕ} (h : Tail m (g+1) n) :
    ∃ d v, 1 ≤ d ∧ d ≤ 9 ∧ d ≠ 7 ∧ Tail (m*10^(v+1)+d) g n := by
  generalize he : g+1 = G at h
  induction h with
  | done m => omega
  | @zero m j n _ ih =>
    obtain ⟨d,v,h₁,h₂,h₃,hv⟩ := ih he
    exact ⟨d,v+1,h₁,h₂,h₃, by rw [pow_succ]; rw [show m * (10^(v+1)*10) = 10*m*10^(v+1) by ring]; exact hv⟩
  | @step m j n d h₁ h₂ h₃ ht =>
    have : g = j := by omega
    subst j
    exact ⟨d,0,h₁,h₂,h₃, by rw [Nat.zero_add,pow_one,Nat.mul_comm m]; exact ht⟩

private theorem fromStrip (B w : ℕ) (hw : 20 ≤ w) (h : LongGap B) :
    Far (B*10^7) w 1 := by
  intro z n hn
  obtain ⟨d,v,h₁,h₂,h₃,ht⟩ := peel hn
  cases ht
  have hh := h d h₁ h₂ h₃ (v+8) (w-7+z) (by omega) (by omega)
  convert hh using 1
  have E : 10^(w-7)*10^7 = (10:ℕ)^w := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [pow_add 10 (w-7), pow_add 10 v 8, pow_succ 10 v, ← E]
  ring

private def mixed (t w g v : ℕ) : Bool :=
  if v = 0 then g == 1 && 20 ≤ w && t == t/10^7*10^7 && permitted (t/10^7)
  else large t w g v

private theorem mix (t w g v : ℕ) (ht : mixed t w g v = true) : Far t w g := by
  unfold mixed at ht
  split at ht
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
    obtain ⟨⟨⟨hg,hw⟩,he⟩,hp⟩ := ht
    have hh := fromStrip (t/10^7) w hw (allowed _ hp)
    rw [← he] at hh
    rwa [hg]
  · exact farLeaf _ _ _ _ ht

private theorem farFork (m w g : ℕ) (hz : Far (10*m) (w+1) (g+1))
    (hd : ∀ d, 1 ≤ d → d ≤ 9 → d ≠ 7 → Far (10*m+d) (w+1) g) : Far m w (g+1) := by
  intro z
  apply next
  · rw [show 10*(4*10^w*10^z+m) = 4*10^(w+1)*10^z+10*m by rw [pow_succ];ring]
    exact hz z
  · intro d h1 h2 h3
    rw [show 10*(4*10^w*10^z+m)+d = 4*10^(w+1)*10^z+(10*m+d) by rw [pow_succ];ring]
    exact hd d h1 h2 h3 z

private theorem runMixed {m : ℕ} (c : Cert) (h : verify mixed c m 12 2 = true) :
    Far m 12 2 := sound mixed Far mix farFork c m 12 2 h

open Cert

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem ordinary9 (far : Ready 400000000000 3) : Ready 9 3 := by
  apply runSmall far (w := 0)
    (B (L 43) (L 43) (L 60) (L 60) (L 77) (L 94) (B (L 142) (L 142) (L 142) (L 167) (L 159) (L 167) (L 84) (B (L 42) (L 18) (L 42) (L 42) (L 34) (L 42) (L 67) (L 26) (L 18)) (B (B (L 222) (L 19) (L 26) (L 3) (L 35) (L 34) (L 34) (L 59) (L 27)) (L 11) (L 43) (L 3) (L 34) (L 11) (L 28) (L 35) (L 34))) (B (B (B (B (B (B (B (B (L 349) (L 333) (L 349) (L 349) (L 349) (L 349) (B (L 187) (L 18) (L 187) (L 3) (L 28) (L 90) (L 27) (L 12) (L 18)) 
      (B (B (B (B (L 695) (L 147) (L 219) (L 3) (L 114) (L 123) (L 106) (L 155) (L 114)) (L 131) (L 76) (L 3) (L 106) (L 115) (L 98) (L 51) (L 106)) (L 195) (L 106) (L 106) (L 106) (L 98) (L 90) (L 51) (L 35)) (L 82) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 98) (L 98) (L 35) (L 3) (L 91) (L 11) (L 19) (L 83) (L 35))) (B (B (B (L 308) (L 116) (L 91) (L 3) (L 98) (L 35) (L 90) (L 106) (L 98)) (L 90) (L 83) (L 3) (L 107) (L 27) (L 82) (L 19) (L 124)) (L 75) (L 19) (L 3) (L 82) (L 11) (L 99) (L 12) (L 82)) (B (L 252) (L 252) (L 100) (L 3) (L 10) (L 83) (L 10) (L 18) (L 91)) (L 228) (L 228) (B (L 260) (L 107) (L 18) (L 3) (L 27) (L 82) (L 74) (L 163) (L 11)) (L 447) (B (B (B (B (B (L 461) (L 155) (L 107) (L 3) (L 114) (L 235) (L 106) (L 139) (L 114)) (L 139) (L 203) (L 3) (L 106) (L 99) (L 98) (L 91) (L 106)) (L 123) (L 83) (L 3) (L 98) (L 107) (L 90) (L 51) (L 98)) (L 179) (L 98) (L 98) (L 98) (L 90) (L 82) (L 51) (L 35)) (L 74) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) 
      (B (L 90) (L 90) (L 35) (L 3) (L 83) (L 11) (L 19) (L 75) (L 35))) (B (B (B (L 284) (L 100) (L 75) (L 3) (L 90) (L 35) (L 82) (L 98) (L 90)) (L 82) (L 75) (L 3) (L 99) (L 27) (L 74) (L 19) (L 116)) (L 67) (L 19) (L 3) (L 74) (L 11) (L 91) (L 12) (L 74)) (B (B (L 171) (L 91) (L 75) (L 82) (L 155) (L 68) (L 74) (L 82) (L 147)) (L 46) (L 92) (L 3) (L 10) (L 75) (L 10) (L 18) (L 83)) (L 399) (B (L 455) (L 20) (L 18) (L 3) (L 131) (L 100) (L 27) (L 67) (L 27)) (B (B (L 333) (L 43) (L 67) (L 3) (L 82) (L 27) (L 74) (L 67) (L 82)) (L 99) (L 18) (L 3) (L 27) (L 74) (L 66) (L 147) (L 11)) (L 334) (B (B (B (L 365) (L 115) (L 116) (L 3) (L 90) (L 99) (L 82) (L 51) (L 90)) (L 163) (L 90) (L 90) (L 90) (L 82) (L 74) (L 51) (L 35)) (L 66) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 82) (L 82) (L 35) (L 3) (L 75) (L 11) (L 19) (L 67) (L 35))) (B (B 
      (B (B (B (L 413) (L 82) (L 123) (L 3) (L 98) (L 51) (L 82) (L 139) (L 98)) (L 116) (L 83) (L 3) (L 90) (L 43) (L 82) (L 123) (L 90)) (L 116) (L 91) (L 3) (L 82) (L 35) (L 74) (L 90) (L 82)) (L 74) (L 67) (L 3) (L 91) (L 27) (L 66) (L 19) (L 108)) (L 59) (L 19) (L 3) (L 66) (L 11) (L 83) (L 12) (L 66)) (B (L 269) (L 100) (L 84) (L 3) (L 10) (L 67) (L 10) (L 18) (L 75)) (B (L 407) (L 58) (L 58) (L 3) (L 131) (L 11) (L 74) (L 74) (L 74)) (B (B (L 90) (L 90) (L 74) (L 90) (L 90) (L 90) (L 66) (L 90) (L 26)) (L 20) (L 18) (L 3) (L 115) (L 92) (L 27) (L 59) (L 27)) (L 188) (L 188) (L 188) (L 188)) (L 156) (L 156) (B (L 188) (L 50) (L 50) (L 3) (L 115) (L 11) (L 66) (L 66) (L 66)) (B (B (L 82) (L 82) (L 66) (L 82) (L 82) (L 82) (L 58) (L 82) (L 26)) (L 20) (L 18) (L 3) (L 99) (L 84) (L 27) (L 43) (L 27)) (B (B (B (B (B 
      (B (L 203) (L 99) (L 91) (L 3) (L 99) (L 59) (L 90) (L 115) (L 19)) (L 228) (L 83) (L 3) (L 91) (L 51) (L 155) (L 123) (L 19)) (L 156) (L 66) (L 3) (L 171) (L 43) (L 115) (L 155) (L 82)) (L 115) (L 164) (L 3) (L 74) (L 35) (L 66) (L 66) (L 74)) (L 43) (L 148) (L 3) (L 66) (L 27) (L 58) (L 51) (L 66)) (L 180) (L 18) (L 3) (L 27) (L 58) (L 50) (L 43) (L 11)) (B (L 302) (L 18) (L 36) (L 3) (L 28) (L 58) (L 27) (L 12) (L 18)) (B (L 359) (L 50) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 66) (L 66) (L 35) (L 3) (L 59) (L 11) (L 19) (L 140) (L 35))) (B (B (B (L 407) (L 50) (L 83) (L 3) (L 66) (L 35) (L 50) (L 74) (L 66)) (L 58) (L 59) (L 3) (L 75) (L 27) (L 50) (L 19) (L 52)) (L 43) (L 19) (L 3) (L 50) (L 11) (L 116) (L 12) (L 50)) (B (B (B (B (B (L 333) (L 115) (L 82) (L 3) (L 196) (L 140) (L 74) (L 171) (L 19)) (L 123) (L 133) (L 3) (L 107) (L 83) (L 91) (L 67) (L 19)) (L 148) (L 84) (L 3) (L 66) (L 139) (L 83) (L 58) (L 66)) (L 51) (L 53) (L 58) (L 91) (L 92) (L 50) (L 58) (L 20)) (L 68) (L 35) (L 3) (L 10) (L 51) (L 10) (L 18) (L 59)) (B (B (L 131) (L 35) (L 131) (L 3) (L 75) (L 58) (L 50) (L 91) (L 59)) (L 42) (L 42) (L 3) (L 35) (L 11) (L 58) (L 58) (L 58)) (B (L 303) (L 20) (L 18) (L 3) (L 83) (L 76) (L 27) (L 35) (L 27)) 
      (B (B (B (B (B (L 171) (L 83) (L 75) (L 3) (L 83) (L 51) (L 74) (L 99) (L 19)) (L 155) (L 67) (L 3) (L 75) (L 43) (L 68) (L 99) (L 19)) (L 124) (L 50) (L 3) (L 76) (L 35) (L 83) (L 123) (L 66)) (L 44) (L 116) (L 3) (L 58) (L 27) (L 50) (L 50) (L 58)) (L 35) (L 18) (L 3) (L 27) (L 50) (L 42) (L 84) (L 11)) (B (B (L 66) (L 58) (L 66) (L 3) (L 42) (L 60) (L 26) (L 50) (L 34)) (L 18) (L 67) (L 3) (L 107) (L 50) (L 27) (L 35) (L 18)) (B (B (L 302) (L 66) (L 66) (L 66) (L 66) (L 58) (L 66) (L 50) (L 50)) (L 42) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (L 132)) (B (L 132) (L 35) (L 19) (L 3) (L 42) (L 11) (L 50) (L 50) (L 42)) (B (L 91) (L 75) (L 92) (L 3) (L 10) (L 43) (L 10) (L 18) (L 35)) (B (L 222) (L 34) (L 34) (L 3) (L 51) (L 11) (L 26) (L 11) (L 116)) (L 215) (L 215) (L 215) (L 215) (L 215)) (B (L 215) (L 18) (L 34) (L 3) (L 108) (L 11) (L 20) (L 51) (L 18)) (B (B (L 214) (L 117) (L 99) (L 3) (L 99) (L 99) (L 67) (L 75) (L 26)) (L 75) (L 34) (L 3) (L 10) (L 101) (L 10) (L 52) (L 19)) 
      (B (B (L 132) (L 59) (L 68) (L 34) (L 34) (L 34) (L 36) (L 21) (L 27)) (L 20) (L 35) (L 26) (L 26) (L 26) (L 42) (L 42) (L 19)) (B (L 108) (L 108) (L 35) (L 3) (L 54) (L 51) (L 18) (L 36) (L 50)) (L 34) (L 34) (L 34) (B (L 50) (L 50) (L 50) (L 34) (L 50) (L 50) (L 50) (L 34) (L 50))) (B (L 59) (L 59) (L 59) (L 84) (L 109) (L 134) (L 159) (B (B (B (B (B (L 399) (L 116) (L 51) (L 3) (L 66) (L 75) (L 50) (L 83) (L 66)) (L 1) (L 43) (L 3) (L 58) (L 67) (L 42) (L 84) (L 58)) (L 52) (L 50) (L 3) (L 132) (L 45) (L 34) (L 51) (L 19)) (L 59) (L 27) (L 3) (L 35) (L 108) (L 26) (L 44) (L 51)) (L 36) (L 43) (L 3) (L 35) (L 42) (L 42) (L 42) (L 42)) (B (L 75) (L 11) (L 75) (L 3) (L 19) (L 11) (L 35) (L 45) (L 67))))
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem ordinary8 (far : Ready 400000000000 3) : Ready 8 3 := by
  apply runSmall far (w := 0)
    (B (B (B (L 141) (B (L 181) (L 181) (L 181) (L 181) (L 181) (B (L 221) (L 67) (L 116) (L 3) (L 18) (L 11) (L 83) (L 51) (L 11)) (B (B (L 123) (L 51) (L 35) (L 3) (L 34) (L 34) (L 34) (L 66) (L 66)) (L 50) (L 28) (L 3) (L 68) (L 26) (L 26) (L 67) (L 58)) (B (B (B (L 204) (L 83) (L 34) (L 3) (L 67) (L 131) (L 59) (L 83) (L 66)) (L 43) (L 26) (L 3) (L 50) (L 43) (L 116) (L 123) (L 34)) (L 18) (L 12) (L 3) (L 20) (L 60) (L 50) (L 11) (L 18)) (B (B (L 294) (L 19) (L 26) (L 3) (L 50) (L 99) (L 13) (L 83) (L 50)) (L 11) (L 50) (L 26) (L 26) (L 11) (L 107) (L 51) (L 83))) (B (B 
      (B (L 294) (L 294) (B (L 342) (L 66) (L 36) (L 3) (L 10) (L 51) (L 10) (L 18) (L 28)) (B (B (L 155) (L 66) (L 107) (L 3) (L 51) (L 35) (L 66) (L 51) (L 67)) (L 19) (L 19) (L 3) (L 91) (L 11) (L 51) (L 11) (L 52)) (B (B (L 228) (L 66) (L 51) (L 3) (L 42) (L 123) (L 66) (L 27) (L 26)) (L 67) (L 18) (L 42) (L 42) (L 74) (L 66) (L 76) (L 27)) (B (L 204) (L 131) (L 18) (L 3) (L 27) (L 11) (L 115) (L 75) (L 11)) (B (B (B (L 503) (L 147) (L 35) (L 82) (L 140) (L 83) (L 34) (L 139) (L 58)) (L 42) (L 27) (L 3) (L 75) (L 83) (L 26) (L 19) (L 34)) (L 18) (L 35) (L 3) (L 28) (L 35) (L 27) (L 42) (L 18)) (B (B (B (L 495) (L 115) (L 58) (L 58) (L 123) (L 163) (L 115) (L 75) (L 82)) (L 59) (L 44) (L 3) (L 66) (L 140) (L 67) (L 21) (L 66)) (L 83) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (B 
      (B (B (B (L 203) (L 43) (L 107) (L 3) (L 50) (L 51) (L 106) (L 106) (L 106)) (L 90) (L 131) (L 3) (L 42) (L 43) (L 43) (L 51) (L 19)) (L 27) (L 107) (L 3) (L 34) (L 35) (L 35) (L 43) (L 50)) (L 19) (L 35) (L 3) (L 26) (L 27) (L 27) (L 51) (L 66)) (L 11) (L 36) (L 42) (L 42) (L 11) (L 66) (L 51) (L 83))) (B (B (B (B (B (L 543) (L 82) (L 195) (L 3) (L 123) (L 51) (L 82) (L 115) (L 19)) (L 123) (L 82) (L 3) (L 163) (L 43) (L 51) (L 67) (L 19)) (L 148) (L 132) (L 3) (L 52) (L 35) (L 43) (L 68) (L 19)) (L 83) (L 66) (L 3) (L 34) (L 74) (L 74) (L 74) (L 34)) (L 27) (L 19) (L 3) (L 19) (L 11) (L 51) (L 34) (L 34)) (B (B (L 147) (L 59) (L 66) (L 3) (L 107) (L 60) (L 196) (L 44) (L 20)) (L 156) (L 52) (L 58) (L 10) (L 43) (L 10) (L 18) (L 35)) (B (B (B (L 463) (L 51) (L 139) (L 3) (L 74) (L 116) (L 155) (L 35) (L 19)) (L 58) (L 34) (L 3) (L 115) (L 35) (L 58) (L 99) (L 99)) (L 19) (L 19) (L 3) (L 26) (L 11) (L 28) (L 11) (L 26)) (B (B (L 139) (L 58) (L 66) (L 3) (L 115) (L 51) (L 58) (L 27) (L 26)) (L 107) (L 18) (L 34) (L 26) (L 66) (L 66) (L 58) (L 66)) 
      (B (L 294) (L 43) (L 18) (L 3) (L 92) (L 11) (L 26) (L 35) (L 11)) (B (B (B (L 374) (L 67) (L 35) (L 50) (L 50) (L 108) (L 34) (L 147) (L 42)) (L 68) (L 66) (L 3) (L 74) (L 74) (L 26) (L 66) (L 42)) (L 18) (L 60) (L 3) (L 164) (L 84) (L 107) (L 34) (L 18)) (B (L 351) (L 27) (L 18) (L 3) (L 19) (L 26) (L 100) (L 18) (L 91)) (B (B (B (B (L 422) (L 35) (L 139) (L 3) (L 42) (L 43) (L 43) (L 83) (L 50)) (L 27) (L 45) (L 3) (L 34) (L 35) (L 35) (L 100) (L 42)) (L 19) (L 66) (L 3) (L 26) (L 50) (L 50) (L 50) (L 50)) (L 34) (L 34) (L 3) (L 44) (L 11) (L 19) (L 58) (L 35))) (B (B (L 294) (L 99) (L 28) (L 3) (L 107) (L 27) (L 66) (L 66) (L 26)) (L 50) (L 59) (L 3) (L 18) (L 11) (L 27) (L 26) (L 26)) (B (L 254) (L 75) (L 68) (L 18) (L 10) (L 157) (L 10) (L 59) (L 59)) (B (L 156) (L 43) (L 58) (L 58) (L 18) (L 58) (L 50) (L 11) (L 26)) (B (L 205) (L 27) (L 50) (L 3) (L 19) (L 43) (L 107) (L 75) (L 51)) (B (L 303) (L 83) (L 84) (L 3) (L 27) (L 11) (L 27) (L 35) (L 26)) 
      (B (B (B (L 204) (L 35) (L 68) (L 3) (L 75) (L 58) (L 83) (L 75) (L 19)) (L 42) (L 34) (L 34) (L 42) (L 42) (L 42) (L 66) (L 66)) (L 50) (L 19) (L 3) (L 19) (L 34) (L 18) (L 34) (L 34)) (B (L 156) (L 34) (L 34) (L 3) (L 51) (L 99) (L 18) (L 11) (L 27)) (L 214)) (B (L 214) (L 214) (L 214) (B (L 156) (L 42) (L 59) (L 3) (L 19) (L 11) (L 42) (L 11) (L 52)) (B (L 205) (L 42) (L 50) (L 26) (L 27) (L 67) (L 18) (L 43) (L 83)) (B (L 107) (L 42) (L 75) (L 3) (L 43) (L 11) (L 18) (L 58) (L 58)) (B (L 58) (L 42) (L 58) (L 18) (L 93) (L 27) (L 42) (L 51) (L 115)) (L 91) (L 91)) (B (L 91) (B (L 115) (L 42) (L 18) (L 34) (L 34) (L 34) (L 34) (L 18) (L 34)) (B (L 58) (L 26) (L 34) (L 34) (L 10) (L 43) (L 10) (L 19) (L 51)) (B (B (B 
      (B (B (L 333) (L 139) (L 50) (L 3) (L 100) (L 82) (L 115) (L 147) (L 50)) (L 75) (L 42) (L 66) (L 75) (L 172) (L 131) (L 66) (L 42)) (L 51) (L 34) (L 3) (L 115) (L 67) (L 92) (L 67) (L 34)) (L 28) (L 26) (L 3) (L 67) (L 35) (L 83) (L 51) (L 26)) (L 18) (L 59) (L 26) (L 91) (L 11) (L 42) (L 66) (L 18)) (L 50) (L 50) (L 50) (L 50) (B (L 66) (L 66) (L 50) (L 66) (L 66) (L 66) (L 66) (L 50) (L 66))) (B (L 173) (L 173) (L 173) (L 173) (L 132) (L 132) (L 132) (B (L 164) (L 26) (L 18) (L 3) (L 42) (L 52) (L 50) (L 18) (L 42)) (B (B (B (B (B (L 252) (L 43) (L 59) (L 3) (L 50) (L 91) (L 58) (L 75) (L 19)) (L 66) (L 51) (L 3) (L 42) (L 164) (L 50) (L 116) (L 19)) (L 27) (L 43) (L 3) (L 34) (L 75) (L 42) (L 66) (L 19)) (L 19) (L 156) (L 3) (L 26) (L 99) (L 27) (L 35) (L 58)) (L 11) (L 50) (L 3) (L 42) (L 11) (L 19) (L 26) (L 42))) (B (B (B (B (B 
      (B (B (B (B (B (B (B (B (B (L 589) (B (L 935) (L 154) (L 19) (L 3) (L 19) (L 11) (L 259) (L 163) (L 155)) (B (L 774) (L 156) (L 139) (L 130) (L 10) (L 259) (L 10) (L 18) (L 299)) (B (B (L 331) (L 35) (L 51) (L 3) (L 154) (L 35) (L 138) (L 187) (L 146)) (L 130) (L 19) (L 3) (L 163) (L 11) (L 154) (L 11) (L 131)) (B (L 315) (L 155) (L 18) (L 3) (L 162) (L 162) (L 162) (L 130) (L 162)) (B 
      (B (B (L 1023) (L 170) (L 147) (L 3) (L 100) (L 35) (L 146) (L 163) (L 19)) (L 43) (L 139) (L 3) (L 162) (L 27) (L 138) (L 331) (L 35)) (L 155) (L 18) (L 3) (L 27) (L 11) (L 130) (L 163) (L 138)) (B (B (B (B (L 186) (L 186) (L 186) (L 186) (L 186) (L 227) (L 42) (L 171) (L 19)) (L 332) (L 35) (L 3) (L 323) (L 196) (L 34) (L 340) (L 19)) (L 51) (L 27) (L 3) (L 162) (L 154) (L 26) (L 170) (L 34)) (L 18) (L 138) (L 138) (L 138) (L 138) (L 138) (L 299) (L 18)) (B (B (B (B (B (B (B (L 813) (L 307) (L 235) (L 3) (L 131) (L 307) (L 178) (L 195) (L 19)) (L 283) (L 163) (L 3) (L 115) (L 283) (L 170) (L 163) (L 19)) (L 259) (L 163) (L 3) (L 99) (L 243) (L 162) (L 194) (L 194)) (L 178) (L 155) (L 3) (L 83) (L 235) (L 154) (L 171) (L 19)) (L 211) (L 147) (L 3) (L 67) (L 170) (L 146) (L 51) (L 19)) (L 163) (L 139) (L 154) (L 162) (L 323) (L 138) (L 154) (L 146)) (L 130) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 315) (L 146) (L 154) (L 3) (L 299) (L 11) (L 146) (L 130) (L 35))) (B 
      (B (B (B (L 1031) (L 331) (L 147) (L 3) (L 203) (L 43) (L 146) (L 163) (L 19)) (L 324) (L 139) (L 3) (L 162) (L 35) (L 138) (L 196) (L 19)) (L 146) (L 131) (L 3) (L 155) (L 27) (L 130) (L 162) (L 162)) (L 146) (L 19) (L 3) (L 19) (L 11) (L 243) (L 155) (L 147)) (B (L 734) (L 148) (L 131) (L 122) (L 10) (L 243) (L 10) (L 18) (L 283)) (B (B (L 315) (L 35) (L 51) (L 3) (L 146) (L 35) (L 130) (L 179) (L 138)) (L 122) (L 19) (L 3) (L 155) (L 11) (L 146) (L 11) (L 123)) (B (L 299) (L 147) (L 18) (L 3) (L 154) (L 154) (L 154) (L 122) (L 154)) (L 420) (L 420) (L 420) (L 694)) (B (L 694) (L 138) (L 19) (L 3) (L 19) (L 11) (L 227) (L 147) (L 139)) (B (B (B (B (B (L 347) (L 187) (L 147) (L 3) (L 227) (L 227) (L 146) (L 163) (L 19)) (L 171) (L 162) (L 3) (L 220) (L 323) (L 138) (L 155) (L 19)) (L 307) (L 131) (L 154) (L 155) (L 291) (L 130) (L 76) (L 19)) (L 171) (L 123) (L 3) (L 259) (L 68) (L 122) (L 131) (L 235)) (L 140) (L 123) (L 114) (L 10) (L 227) (L 10) (L 18) (L 267)) (L 799) (L 799) (L 799) (L 799) (L 799) (L 799)) (L 743) (L 743) (L 743) (L 743) (L 743) (L 743) (L 743) (L 743)) (L 687) (L 687) (L 687) (L 687) (B (L 743) (L 123) (L 18) (L 3) (L 27) (L 11) (L 98) (L 131) (L 106)) (B 
      (B (B (L 420) (L 268) (L 35) (L 3) (L 259) (L 164) (L 34) (L 276) (L 19)) (L 51) (L 27) (L 3) (L 130) (L 122) (L 26) (L 138) (L 34)) (L 18) (L 106) (L 106) (L 106) (L 106) (L 106) (L 235) (L 18)) (B (B (B (B (B (B (B (B (B (B (B (B (B 
      (B (B (B (L 491) (L 491) (L 219) (L 3) (L 275) (L 508) (L 218) (L 235) (L 19)) (L 451) (L 211) (L 3) (L 251) (L 459) (L 210) (L 227) (L 19)) (L 228) (L 226) (L 3) (L 234) (L 234) (L 202) (L 234) (L 234)) (L 435) (L 195) (L 3) (L 213) (L 548) (L 194) (L 219) (L 19)) (L 212) (L 187) (L 3) (L 210) (L 307) (L 186) (L 195) (L 19)) (L 387) (L 291) (L 178) (L 267) (L 186) (L 186) (L 186) (L 186)) (L 170) (L 283) (L 3) (L 267) (L 347) (L 292) (L 275) (L 170)) (L 155) (L 227) (L 3) (L 251) (L 324) (L 162) (L 179) (L 19)) (L 299) (L 155) (L 3) (L 211) (L 363) (L 154) (L 147) (L 19)) (L 204) (L 147) (L 3) (L 131) (L 179) (L 146) (L 163) (L 19)) (L 163) (L 139) (L 3) (L 115) (L 251) (L 138) (L 211) (L 19)) (L 227) (L 171) (L 3) (L 99) (L 211) (L 130) (L 162) (L 162)) (L 146) (L 115) (L 3) (L 83) (L 203) (L 122) (L 115) (L 19)) (L 179) (L 115) (L 3) (L 67) (L 138) (L 114) (L 51) (L 19)) (L 131) (L 107) (L 122) (L 130) (L 259) (L 106) (L 122) (L 114)) (L 98) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 251) (L 114) (L 122) (L 3) (L 235) (L 11) (L 114) (L 98) (L 35))) (B (B (B (B (B (B (L 782) (L 180) (L 131) (L 3) (L 291) (L 59) (L 130) (L 428) (L 19)) (L 204) (L 163) (L 3) (L 155) (L 51) (L 122) (L 139) (L 19)) (L 267) (L 115) (L 3) (L 171) (L 43) (L 114) (L 131) (L 19)) (L 260) (L 107) (L 3) (L 130) (L 35) (L 106) (L 164) (L 19)) (L 114) (L 99) (L 3) (L 123) (L 27) (L 98) (L 130) (L 130)) (L 114) (L 19) (L 3) (L 19) (L 11) (L 179) (L 123) (L 115)) (B (L 348) (L 116) (L 99) (L 90) (L 10) (L 179) (L 10) (L 18) (L 219)) (B (B (L 251) (L 35) (L 51) (L 3) (L 114) (L 35) (L 98) (L 147) (L 106)) (L 90) (L 19) (L 3) (L 123) (L 11) (L 114) (L 11) (L 91)) (B (L 235) (L 115) (L 18) (L 3) (L 122) (L 122) (L 122) (L 90) (L 122)) (B 
      (B (L 614) (L 43) (L 99) (L 3) (L 122) (L 27) (L 98) (L 251) (L 35)) (L 115) (L 18) (L 3) (L 27) (L 11) (L 90) (L 123) (L 98)) (L 219) (L 219) (L 219)) (B (B (L 243) (L 106) (L 91) (L 3) (L 115) (L 27) (L 90) (L 122) (L 122)) (L 106) (L 19) (L 3) (L 19) (L 11) (L 163) (L 115) (L 107)) (B (L 429) (L 108) (L 91) (L 82) (L 10) (L 163) (L 10) (L 18) (L 203)) (B (L 324) (L 82) (L 19) (L 3) (L 115) (L 11) (L 106) (L 11) (L 83)) (B (L 639) (L 107) (L 18) (L 3) (L 114) (L 114) (L 114) (L 82) (L 114)) (B (B (B (B (B (B (B (L 468) (L 388) (L 123) (L 3) (L 195) (L 67) (L 130) (L 147) (L 19)) (L 107) (L 123) (L 3) (L 179) (L 59) (L 122) (L 139) (L 19)) (L 91) (L 115) (L 3) (L 123) (L 51) (L 114) (L 108) (L 19)) (L 75) (L 99) (L 3) (L 147) (L 43) (L 106) (L 138) (L 138)) (L 122) (L 99) (L 3) (L 140) (L 35) (L 98) (L 115) (L 19)) (L 43) (L 91) (L 3) (L 114) (L 27) (L 90) (L 235) (L 35)) (L 107) (L 18) (L 3) (L 27) (L 11) (L 82) (L 115) (L 90)) (L 591) (L 591) (L 494)) (B (L 494) (L 98) (L 19) (L 3) (L 19) (L 11) (L 147) (L 107) (L 99)) (B 
      (B (B (B (B (L 267) (L 147) (L 107) (L 3) (L 187) (L 187) (L 106) (L 187) (L 19)) (L 131) (L 122) (L 3) (L 244) (L 243) (L 98) (L 115) (L 19)) (L 163) (L 91) (L 114) (L 115) (L 211) (L 90) (L 171) (L 19)) (L 131) (L 83) (L 3) (L 179) (L 68) (L 82) (L 91) (L 155)) (L 100) (L 83) (L 74) (L 10) (L 147) (L 10) (L 18) (L 187)) (B (L 203) (L 74) (L 19) (L 3) (L 107) (L 11) (L 98) (L 11) (L 75)) (B (L 300) (L 99) (L 18) (L 3) (L 106) (L 106) (L 106) (L 74) (L 106)) (B (B (B (L 574) (L 114) (L 171) (L 3) (L 116) (L 35) (L 90) (L 107) (L 19)) (L 43) (L 83) (L 3) (L 106) (L 27) (L 82) (L 155) (L 35)) (L 99) (L 18) (L 3) (L 27) (L 11) (L 74) (L 107) (L 82)) (L 365) (L 365) (L 365)) (B (B (L 405) (L 90) (L 75) (L 3) (L 99) (L 27) (L 74) (L 106) (L 106)) (L 90) (L 19) (L 3) (L 19) (L 11) (L 131) (L 99) (L 91)) (B (B (B (L 534) (L 211) (L 187) (L 106) (L 107) (L 195) (L 82) (L 124) (L 19)) (L 123) (L 75) (L 3) (L 163) (L 68) (L 74) (L 83) (L 195)) (L 92) (L 75) (L 66) (L 10) (L 131) (L 10) (L 18) (L 179)) (B (L 276) (L 66) (L 19) (L 3) (L 99) (L 11) (L 90) (L 11) (L 67)) 
      (B (B (B (L 639) (L 187) (L 131) (L 3) (L 147) (L 179) (L 82) (L 106) (L 34)) (L 179) (L 75) (L 3) (L 139) (L 139) (L 74) (L 27) (L 26)) (L 91) (L 18) (L 3) (L 98) (L 98) (L 98) (L 66) (L 98)) (B (B (L 203) (L 43) (L 75) (L 3) (L 98) (L 27) (L 74) (L 52) (L 35)) (L 91) (L 18) (L 3) (L 27) (L 11) (L 66) (L 99) (L 74)) (B (B (B (L 534) (L 155) (L 35) (L 3) (L 147) (L 227) (L 34) (L 163) (L 19)) (L 51) (L 27) (L 3) (L 98) (L 90) (L 26) (L 106) (L 34)) (L 18) (L 74) (L 74) (L 74) (L 74) (L 74) (L 12) (L 18)) (B (L 187) (L 66) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (B (B (B (B (B 
      (B (L 436) (L 59) (L 195) (L 3) (L 66) (L 114) (L 67) (L 75) (L 19)) (L 51) (L 147) (L 98) (L 58) (L 59) (L 59) (L 98) (L 19)) (L 43) (L 147) (L 3) (L 50) (L 51) (L 51) (L 59) (L 19)) (L 35) (L 91) (L 3) (L 42) (L 43) (L 90) (L 51) (L 19)) (L 27) (L 115) (L 3) (L 34) (L 35) (L 82) (L 43) (L 19)) (L 19) (L 35) (L 3) (L 26) (L 27) (L 74) (L 99) (L 91)) (L 82) (L 90) (L 3) (L 123) (L 11) (L 82) (L 66) (L 35))) (B (L 495) (L 82) (L 19) (L 3) (L 19) (L 11) (L 115) (L 91) (L 83)) (B (L 252) (L 107) (L 67) (L 58) (L 10) (L 115) (L 10) (L 18) (L 163)) (B (B (L 365) (L 35) (L 51) (L 3) (L 82) (L 35) (L 66) (L 139) (L 74)) (L 58) (L 19) (L 3) (L 91) (L 11) (L 82) (L 11) (L 59)) (L 155) (L 155) (L 155) (L 82) (L 82)) (L 399) (L 399) (L 269) (L 269) (L 269) (L 269) (B (B (L 252) (L 83) (L 51) (L 74) (L 82) (L 59) (L 58) (L 74) (L 66)) (L 50) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (B (L 171) (L 19) (L 35) (L 3) (L 26) (L 27) (L 58) (L 75) (L 75)) (L 66) (L 74) (L 3) (L 91) (L 11) (L 66) (L 50) (L 35))) (B (B (B (B (B (B 
      (B (L 695) (L 148) (L 91) (L 3) (L 114) (L 67) (L 90) (L 107) (L 19)) (L 98) (L 83) (L 3) (L 179) (L 59) (L 82) (L 203) (L 19)) (L 116) (L 75) (L 3) (L 107) (L 51) (L 74) (L 155) (L 19)) (L 140) (L 132) (L 3) (L 147) (L 66) (L 212) (L 83) (L 19)) (L 107) (L 59) (L 50) (L 82) (L 35) (L 58) (L 50) (L 19)) (L 66) (L 52) (L 3) (L 75) (L 27) (L 50) (L 19) (L 51)) (L 43) (L 19) (L 3) (L 19) (L 11) (L 99) (L 83) (L 164)) (B (B (B (B (L 454) (L 92) (L 90) (L 66) (L 75) (L 131) (L 171) (L 92) (L 19)) (L 107) (L 155) (L 82) (L 116) (L 139) (L 58) (L 115) (L 19)) (L 139) (L 107) (L 3) (L 51) (L 115) (L 50) (L 131) (L 20)) (L 67) (L 74) (L 42) (L 10) (L 74) (L 10) (L 18) (L 91)) (B (B (B (L 268) (L 155) (L 132) (L 3) (L 50) (L 75) (L 107) (L 35) (L 50)) (L 35) (L 43) (L 3) (L 66) (L 35) (L 50) (L 36) (L 58)) (L 42) (L 66) (L 3) (L 123) (L 11) (L 59) (L 11) (L 36)) (B (B (B (B (B (L 591) (L 90) (L 75) (L 3) (L 171) (L 131) (L 74) (L 59) (L 50)) (L 66) (L 83) (L 3) (L 163) (L 84) (L 90) (L 51) (L 42)) (L 84) (L 163) (L 3) (L 147) (L 58) (L 91) (L 82) (L 34)) (L 92) (L 147) (L 42) (L 43) (L 132) (L 50) (L 42) (L 26)) (L 99) (L 18) (L 3) (L 139) (L 83) (L 27) (L 42) (L 27)) (B (B (L 301) (L 51) (L 43) (L 3) (L 74) (L 27) (L 50) (L 82) (L 82)) (L 66) (L 18) (L 3) (L 27) (L 11) (L 42) (L 43) (L 50)) (L 294) (L 294) (L 294)) 
      (B (B (L 342) (L 58) (L 43) (L 34) (L 188) (L 27) (L 42) (L 34) (L 35)) (L 35) (L 19) (L 3) (L 19) (L 58) (L 59) (L 27) (L 67)) (B (B (L 139) (L 66) (L 139) (L 3) (L 139) (L 59) (L 42) (L 75) (L 74)) (L 58) (L 43) (L 34) (L 10) (L 67) (L 10) (L 18) (L 108)) (B (B (B (L 382) (L 91) (L 99) (L 3) (L 82) (L 82) (L 82) (L 82) (L 82)) (L 66) (L 75) (L 3) (L 34) (L 35) (L 139) (L 50) (L 34)) (L 34) (L 19) (L 26) (L 27) (L 11) (L 35) (L 26) (L 27)) (B (B (L 74) (L 74) (L 74) (L 3) (L 91) (L 42) (L 51) (L 27) (L 26)) (L 115) (L 18) (L 26) (L 66) (L 66) (L 58) (L 34) (L 140)) (B (B (L 334) (L 34) (L 51) (L 3) (L 42) (L 27) (L 34) (L 148) (L 115)) (L 59) (L 18) (L 3) (L 99) (L 11) (L 34) (L 27) (L 42)) (B (L 294) (L 18) (L 26) (L 42) (L 34) (L 42) (L 42) (L 74) (L 18)) (L 58) (L 58)) (B (L 58) (L 34) (L 34) (L 18) (L 34) (L 34) (L 34) (L 83) (L 42)) (B (L 156) (L 51) (L 67) (L 50) (L 10) (L 67) (L 10) (L 35) (L 42)) (B (L 205) (L 51) (L 59) (L 3) (L 132) (L 11) (L 51) (L 26) (L 27)) 
      (B (B (B (B (L 163) (L 99) (L 51) (L 3) (L 43) (L 74) (L 50) (L 115) (L 19)) (L 83) (L 43) (L 58) (L 66) (L 131) (L 42) (L 50) (L 50)) (L 34) (L 58) (L 3) (L 27) (L 115) (L 50) (L 91) (L 34)) (L 19) (L 50) (L 3) (L 18) (L 67) (L 26) (L 50) (L 43)) (B (B (B (B (B (B (B (L 203) (L 123) (L 75) (L 3) (L 131) (L 67) (L 74) (L 91) (L 66)) (L 107) (L 67) (L 3) (L 115) (L 59) (L 66) (L 83) (L 58)) (L 83) (L 59) (L 3) (L 99) (L 51) (L 58) (L 82) (L 50)) (L 115) (L 66) (L 74) (L 123) (L 43) (L 50) (L 67) (L 42)) (L 75) (L 43) (L 66) (L 83) (L 35) (L 42) (L 59) (L 34)) (L 43) (L 34) (L 3) (L 115) (L 27) (L 28) (L 58) (L 26)) (L 75) (L 27) (L 3) (L 18) (L 11) (L 43) (L 124) (L 11)) (B (B (B (B 
      (B (B (L 187) (L 147) (L 67) (L 3) (L 107) (L 276) (L 66) (L 98) (L 98)) (L 82) (L 59) (L 3) (L 115) (L 140) (L 58) (L 51) (L 90)) (L 74) (L 51) (L 3) (L 107) (L 92) (L 50) (L 43) (L 19)) (L 84) (L 58) (L 3) (L 83) (L 75) (L 42) (L 50) (L 50)) (L 34) (L 58) (L 3) (L 50) (L 66) (L 66) (L 58) (L 34)) (L 19) (L 27) (L 3) (L 107) (L 35) (L 91) (L 27) (L 26)) (B (L 205) (L 18) (L 12) (L 3) (L 26) (L 60) (L 34) (L 34) (L 18)) (B (B (B (B (L 82) (L 66) (L 42) (L 3) (L 91) (L 43) (L 66) (L 212) (L 19)) (L 27) (L 34) (L 3) (L 59) (L 35) (L 66) (L 51) (L 19)) (L 19) (L 26) (L 3) (L 115) (L 34) (L 43) (L 42) (L 42)) (L 26) (L 34) (L 3) (L 189) (L 11) (L 99) (L 26) (L 28))) (B (L 214) (L 214) (L 214) (L 214) (B (B (B (L 74) (L 74) (L 58) (L 74) (L 34) (L 74) (L 50) (L 50) (L 50)) (L 34) (L 107) (L 3) (L 26) (L 100) (L 27) (L 28) (L 42)) (L 26) (L 50) (L 3) (L 51) (L 42) (L 18) (L 50) (L 68)) (B (B (B (L 74) (L 34) (L 74) (L 66) (L 74) (L 35) (L 68) (L 59) (L 19)) (L 26) (L 36) (L 3) (L 59) (L 27) (L 116) (L 107) (L 61)) (L 85) (L 35) (L 26) (L 50) (L 42) (L 18) (L 58) (L 26)) (B (L 58) (L 58) (L 58) (L 18) (L 35) (L 42) (L 156) (L 35) (L 107)) 
      (B (B (L 302) (L 26) (L 34) (L 3) (L 43) (L 50) (L 58) (L 92) (L 75)) (L 34) (L 26) (L 34) (L 27) (L 42) (L 115) (L 11) (L 59)) (L 91)) (B (L 91) (L 91) (L 91) (B (L 115) (L 18) (L 27) (L 34) (L 34) (L 34) (L 34) (L 34) (L 18)) (B (B (L 294) (L 34) (L 26) (L 3) (L 35) (L 91) (L 34) (L 132) (L 67)) (L 27) (L 26) (L 3) (L 51) (L 100) (L 28) (L 18) (L 35)) (B (B (L 294) (L 35) (L 83) (L 26) (L 108) (L 58) (L 123) (L 59) (L 67)) (L 21) (L 132) (L 42) (L 50) (L 11) (L 91) (L 18) (L 11)) (B (B (L 294) (L 34) (L 66) (L 26) (L 66) (L 58) (L 34) (L 19) (L 59)) (L 51) (L 27) (L 26) (L 148) (L 116) (L 59) (L 26) (L 91)) (B (L 254) (L 58) (L 58) (L 42) (L 58) (L 34) (L 34) (L 34) (L 34)) (L 173))) (B (B (L 173) (L 173) (L 173) (L 132) (L 132) (L 132) (L 132) (L 50) (L 50)) (B (L 50) (L 34) (L 50) (L 18) (L 36) (L 11) (L 34) (L 12) (L 38)) (B 
      (B (B (L 123) (L 123) (L 58) (L 34) (L 35) (L 67) (L 51) (L 58) (L 19)) (L 43) (L 92) (L 26) (L 50) (L 99) (L 36) (L 156) (L 35)) (L 34) (L 35) (L 3) (L 10) (L 67) (L 10) (L 27) (L 67)) (B (L 214) (L 26) (L 26) (L 26) (L 26) (L 11) (L 34) (L 11) (L 43)) (B (B (L 156) (L 59) (L 35) (L 42) (L 34) (L 34) (L 34) (L 42) (L 59)) (L 34) (L 42) (L 3) (L 18) (L 91) (L 52) (L 42) (L 27)) (B (L 173) (L 59) (L 35) (L 3) (L 18) (L 11) (L 76) (L 21) (L 11)) (B (B (B (L 131) (L 58) (L 131) (L 3) (L 43) (L 131) (L 43) (L 35) (L 19)) (L 67) (L 42) (L 50) (L 34) (L 34) (L 34) (L 58) (L 58)) (L 42) (L 67) (L 3) (L 36) (L 26) (L 26) (L 59) (L 50)) (B (L 214) (L 18) (L 43) (L 3) (L 34) (L 76) (L 42) (L 11) (L 18)) (B (B (B (B (L 269) (L 35) (L 42) (L 3) (L 66) (L 75) (L 74) (L 74) (L 74)) (L 50) (L 34) (L 3) (L 67) (L 123) (L 50) (L 84) (L 19)) (L 19) (L 26) (L 3) (L 75) (L 59) (L 67) (L 107) (L 107)) (L 11) (L 42) (L 26) (L 26) (L 11) (L 51) (L 42) (L 34))) (B 
      (B (L 132) (L 132) (L 132) (L 132) (B (L 164) (L 42) (L 18) (L 34) (L 26) (L 58) (L 42) (L 92) (L 67)) (B (B (B (B (L 301) (L 99) (L 66) (L 74) (L 124) (L 43) (L 91) (L 21) (L 19)) (L 60) (L 83) (L 3) (L 131) (L 50) (L 50) (L 204) (L 19)) (L 99) (L 43) (L 34) (L 52) (L 27) (L 43) (L 34) (L 43)) (L 59) (L 18) (L 3) (L 52) (L 11) (L 26) (L 50) (L 11)) (B (B (B (B (B (L 414) (L 82) (L 51) (L 3) (L 91) (L 139) (L 50) (L 83) (L 58)) (L 91) (L 43) (L 3) (L 52) (L 91) (L 42) (L 100) (L 50)) (L 84) (L 66) (L 50) (L 50) (L 107) (L 34) (L 66) (L 42)) (L 83) (L 27) (L 58) (L 52) (L 67) (L 26) (L 19) (L 42)) (L 18) (L 52) (L 3) (L 107) (L 107) (L 59) (L 34) (L 18)) (B (L 156) (L 27) (L 18) (L 50) (L 42) (L 26) (L 51) (L 18) (L 42)) (B (B (L 180) (L 19) (L 83) (L 3) (L 26) (L 50) (L 27) (L 28) (L 59)) (L 34) (L 34) (L 3) (L 42) (L 11) (L 50) (L 91) (L 35))) (B 
      (B (B (L 180) (L 50) (L 58) (L 3) (L 51) (L 35) (L 50) (L 75) (L 34)) (L 69) (L 50) (L 3) (L 58) (L 58) (L 58) (L 50) (L 26)) (L 22) (L 142) (L 3) (L 18) (L 11) (L 27) (L 26) (L 26)) (B (B (L 311) (L 75) (L 75) (L 3) (L 26) (L 43) (L 27) (L 34) (L 34)) (L 125) (L 83) (L 18) (L 10) (L 76) (L 10) (L 36) (L 51)) (B (B (L 303) (L 35) (L 27) (L 3) (L 42) (L 141) (L 26) (L 67) (L 42)) (L 50) (L 34) (L 50) (L 18) (L 50) (L 50) (L 11) (L 26)) (B (B (B (L 180) (L 35) (L 44) (L 3) (L 51) (L 84) (L 58) (L 66) (L 66)) (L 50) (L 91) (L 34) (L 34) (L 42) (L 75) (L 59) (L 101)) (L 27) (L 34) (L 3) (L 19) (L 43) (L 43) (L 42) (L 35)) (L 174) (L 75) (L 75) (L 75)) (B (L 75) (B (L 99) (L 18) (L 26) (L 26) (L 52) (L 11) (L 20) (L 27) (L 18)) (B (B (B (B (L 334) (L 75) (L 66) (L 3) (L 117) (L 99) (L 59) (L 83) (L 42)) (L 75) (L 132) (L 58) (L 59) (L 107) (L 107) (L 99) (L 34)) (L 107) (L 35) (L 3) (L 107) (L 34) (L 34) (L 35) (L 26)) (L 75) (L 51) (L 42) (L 10) (L 78) (L 10) (L 26) (L 42)) 
      (B (B (B (B (B (L 155) (L 83) (L 115) (L 3) (L 91) (L 51) (L 67) (L 147) (L 19)) (L 91) (L 60) (L 3) (L 107) (L 66) (L 59) (L 21) (L 19)) (L 165) (L 156) (L 50) (L 92) (L 35) (L 84) (L 50) (L 19)) (L 35) (L 35) (L 42) (L 50) (L 27) (L 35) (L 42) (L 107)) (L 20) (L 12) (L 3) (L 19) (L 42) (L 34) (L 11) (L 100)) (B (L 173) (L 34) (L 28) (L 26) (L 27) (L 51) (L 18) (L 51) (L 43)) (B (L 91) (L 91) (L 35) (L 3) (L 42) (L 11) (L 18) (L 50) (L 50)) (L 108) (L 108) (L 108)) (L 134) (L 134) (L 134) (B (L 75) (L 75) (L 182) (L 182) (L 108) (L 108) (L 108) (B (L 140) (L 42) (L 26) (L 3) (L 27) (L 51) (L 13) (L 11) (L 59)) (B (B (B (L 131) (L 34) (L 131) (L 3) (L 42) (L 35) (L 91) (L 51) (L 19)) (L 26) (L 91) (L 3) (L 27) (L 50) (L 84) (L 67) (L 34)) (L 11) (L 100) (L 26) (L 75) (L 11) (L 52) (L 19) (L 84))) (B (B (B (L 107) (L 107) 
      (B (L 131) (L 42) (L 131) (L 58) (L 10) (L 43) (L 10) (L 18) (L 28)) (B (B (L 204) (L 66) (L 148) (L 3) (L 50) (L 35) (L 123) (L 99) (L 180)) (L 19) (L 42) (L 3) (L 91) (L 11) (L 99) (L 66) (L 66)) (B (L 66) (L 66) (L 18) (L 42) (L 115) (L 100) (L 27) (L 58) (L 27)) (B (B (B (B (L 495) (L 59) (L 107) (L 3) (L 74) (L 43) (L 67) (L 171) (L 19)) (L 75) (L 83) (L 58) (L 50) (L 35) (L 66) (L 180) (L 50)) (L 68) (L 51) (L 3) (L 50) (L 66) (L 58) (L 83) (L 35)) (L 116) (L 18) (L 50) (L 42) (L 11) (L 108) (L 35) (L 11)) (B (B (L 74) (L 74) (L 74) (L 42) (L 50) (L 74) (L 26) (L 42) (L 34)) (L 18) (L 123) (L 3) (L 123) (L 42) (L 50) (L 43) (L 18)) (B (B (B (B (B (L 543) (L 67) (L 187) (L 3) (L 74) (L 75) (L 75) (L 147) (L 19)) (L 59) (L 66) (L 3) (L 82) (L 74) (L 123) (L 107) (L 19)) (L 92) (L 74) (L 3) (L 83) (L 91) (L 58) (L 74) (L 19)) (L 59) (L 66) (L 3) (L 50) (L 107) (L 75) (L 66) (L 35)) (L 75) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) 
      (B (B (B (B (L 495) (L 35) (L 155) (L 3) (L 42) (L 43) (L 43) (L 74) (L 66)) (L 27) (L 50) (L 3) (L 34) (L 58) (L 66) (L 82) (L 82)) (L 66) (L 35) (L 3) (L 26) (L 27) (L 27) (L 123) (L 50)) (L 58) (L 140) (L 42) (L 83) (L 50) (L 19) (L 83) (L 66))) (B (B (L 66) (L 66) (L 34) (L 66) (L 42) (L 66) (L 91) (L 50) (L 75)) (L 42) (L 19) (L 3) (L 19) (L 34) (L 67) (L 67) (L 42)) (B (L 205) (L 34) (L 35) (L 3) (L 10) (L 53) (L 10) (L 18) (L 50)) (B (B (L 351) (L 34) (L 99) (L 3) (L 28) (L 68) (L 34) (L 59) (L 42)) (L 19) (L 26) (L 3) (L 51) (L 50) (L 84) (L 11) (L 91)) (B (L 303) (L 50) (L 18) (L 34) (L 27) (L 43) (L 36) (L 83) (L 107)) (B (L 107) (L 43) (L 18) (L 42) (L 34) (L 11) (L 58) (L 26) (L 58)) (B (L 58) (L 18) (L 67) (L 26) (L 91) (L 34) (L 42) (L 43) (L 18)) (L 173) (L 173)) (B (L 173) (L 51) (L 18) (L 3) (L 34) (L 26) (L 50) (L 18) (L 50)) (L 207) (L 141) (L 141) (L 141) (B (L 181) (L 67) (L 27) (L 26) (L 67) (L 91) (L 83) (L 26) (L 34)) (B (L 50) (L 50) (L 43) (L 3) (L 116) (L 34) (L 42) (L 11) (L 36)) 
      (B (B (L 303) (L 19) (L 35) (L 3) (L 132) (L 76) (L 42) (L 43) (L 35)) (L 11) (L 42) (L 3) (L 19) (L 11) (L 27) (L 34) (L 51)))) (B (B (B (L 255) (B (L 311) (L 50) (L 19) (L 3) (L 19) (L 11) (L 107) (L 51) (L 42)) (L 173) (L 173) (L 173) (B (L 156) (L 156) (L 18) (L 3) (L 50) (L 11) (L 42) (L 43) (L 11)) (B (B (L 66) (L 66) (L 42) (L 66) (L 66) (L 108) (L 26) (L 19) (L 34)) (L 18) (L 52) (L 3) (L 28) (L 51) (L 27) (L 107) (L 18)) (B (B (L 180) (L 58) (L 59) (L 3) (L 99) (L 75) (L 50) (L 43) (L 35)) (L 43) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 205) (L 50) (L 44) (L 3) (L 59) (L 11) (L 19) (L 42) (L 51))) (B (B (B 
      (B (L 147) (L 131) (L 59) (L 3) (L 66) (L 43) (L 58) (L 75) (L 19)) (L 50) (L 76) (L 3) (L 164) (L 35) (L 83) (L 59) (L 19)) (L 60) (L 43) (L 34) (L 91) (L 58) (L 42) (L 34) (L 58)) (L 42) (L 19) (L 3) (L 19) (L 11) (L 91) (L 27) (L 34)) (B (B (B (B (L 139) (L 91) (L 66) (L 3) (L 107) (L 59) (L 58) (L 91) (L 19)) (L 172) (L 132) (L 3) (L 75) (L 51) (L 51) (L 75) (L 19)) (L 91) (L 50) (L 3) (L 116) (L 60) (L 42) (L 50) (L 20)) (L 35) (L 83) (L 42) (L 10) (L 92) (L 10) (L 18) (L 27)) (B (B (B (L 294) (L 91) (L 67) (L 50) (L 58) (L 43) (L 66) (L 66) (L 66)) (L 42) (L 77) (L 3) (L 34) (L 59) (L 75) (L 43) (L 34)) (L 19) (L 19) (L 26) (L 27) (L 34) (L 35) (L 26) (L 50)) (B (L 50) (L 50) (L 18) (L 26) (L 75) (L 51) (L 52) (L 34) (L 100)) (B (L 173) (L 35) (L 18) (L 3) (L 42) (L 11) (L 34) (L 58) (L 58)) (L 42) (L 42) (L 42)) (B (L 42) (L 42) (L 28) (L 18) (L 45) (L 11) (L 44) (L 12) (L 37)) (B (B (L 132) (L 75) (L 42) (L 26) (L 27) (L 92) (L 68) (L 42) (L 59)) (L 76) (L 67) (L 3) (L 10) (L 59) (L 10) (L 59) (L 75)) (B (L 75) (L 75) (L 35) (L 3) (L 44) (L 34) (L 92) (L 26) (L 52)) (B (L 141) (L 34) (L 43) (L 3) (L 18) (L 51) (L 26) (L 19) (L 92)) 
      (B (B (B (L 205) (L 51) (L 43) (L 3) (L 67) (L 52) (L 42) (L 132) (L 34)) (L 84) (L 34) (L 42) (L 60) (L 60) (L 28) (L 21) (L 26)) (L 28) (L 27) (L 34) (L 18) (L 11) (L 13) (L 52) (L 11)) (B (B (B (L 213) (L 50) (L 43) (L 3) (L 156) (L 92) (L 42) (L 35) (L 58)) (L 42) (L 83) (L 3) (L 60) (L 34) (L 13) (L 19) (L 68)) (L 27) (L 27) (L 3) (L 51) (L 26) (L 51) (L 42) (L 42)) (B (L 75) (L 18) (L 67) (L 3) (L 26) (L 43) (L 50) (L 50) (L 18)) (L 34)) (B (L 34) (L 34) (L 34) (L 34) (B (L 50) (L 50) (L 50) (L 26) (L 50) (L 50) (L 50) (L 51) (L 126)) (B (B (B (B (B (B (L 301) (L 59) (L 115) (L 3) (L 123) (L 59) (L 147) (L 21) (L 19)) (L 51) (L 99) (L 3) (L 107) (L 51) (L 123) (L 139) (L 19)) (L 43) (L 83) (L 3) (L 91) (L 43) (L 76) (L 123) (L 19)) (L 35) (L 67) (L 3) (L 91) (L 35) (L 83) (L 21) (L 19)) (L 27) (L 157) (L 42) (L 75) (L 34) (L 50) (L 34) (L 42)) (L 34) (L 76) (L 3) (L 35) (L 11) (L 67) (L 43) (L 11)) 
      (B (L 174) (L 67) (L 19) (L 26) (L 19) (L 93) (L 18) (L 12) (L 34)) (L 84) (L 84)) (B (L 59) (L 59) (L 59) (B (L 83) (L 43) (L 35) (L 3) (L 19) (L 34) (L 27) (L 11) (L 83)) (B (B (B (B (L 196) (L 140) (L 67) (L 3) (L 42) (L 99) (L 66) (L 66) (L 66)) (L 50) (L 75) (L 3) (L 34) (L 75) (L 35) (L 75) (L 58)) (L 42) (L 37) (L 3) (L 26) (L 44) (L 27) (L 28) (L 50)) (L 34) (L 27) (L 3) (L 35) (L 51) (L 18) (L 67) (L 42)) (B (L 42) (L 42) (L 42) (L 34) (L 42) (L 11) (L 18) (L 19) (L 34)) (B (B (B (L 107) (L 34) (L 44) (L 3) (L 67) (L 43) (L 13) (L 34) (L 19)) (L 26) (L 43) (L 3) (L 51) (L 42) (L 13) (L 26) (L 59)) (L 43) (L 37) (L 18) (L 109) (L 34) (L 35) (L 58) (L 58)) (L 42) (L 42)) (L 26) (L 26) (L 26) (L 26) (L 43))
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem ordinary6 (far : Ready 400000000000 3) : Ready 6 3 := by
  apply runSmall far (w := 0)
    (B (B (L 109) (L 109) (L 109) (B (L 133) (L 149) (L 149) (L 149) (B (L 189) (L 59) (L 91) (L 26) (L 27) (L 75) (L 18) (L 91) (L 91)) (B (B (B (B (L 391) (L 42) (L 66) (L 3) (L 83) (L 123) (L 51) (L 51) (L 19)) (L 34) (L 172) (L 3) (L 58) (L 51) (L 50) (L 43) (L 19)) (L 26) (L 43) (L 34) (L 34) (L 99) (L 35) (L 35) (L 67)) (L 44) (L 125) (L 3) (L 108) (L 42) (L 18) (L 19) (L 11)) (B (L 132) (L 116) (L 34) (L 18) (L 51) (L 27) (L 27) (L 12) (L 67)) (B (B (L 58) (L 26) (L 58) (L 58) (L 34) (L 34) (L 51) (L 59) (L 28)) (L 84) (L 12) (L 3) (L 26) (L 51) (L 43) (L 42) (L 108)) (B (B (B 
      (B (B (B (L 171) (L 58) (L 83) (L 3) (L 59) (L 171) (L 82) (L 60) (L 66)) (L 50) (L 75) (L 3) (L 51) (L 139) (L 74) (L 131) (L 58)) (L 42) (L 91) (L 3) (L 43) (L 66) (L 60) (L 44) (L 50)) (L 34) (L 52) (L 50) (L 35) (L 51) (L 83) (L 50) (L 42)) (L 26) (L 50) (L 3) (L 66) (L 66) (L 66) (L 34) (L 66)) (L 34) (L 50) (L 50) (L 50) (L 50) (L 34) (L 50) (L 43))) (B (B (B (B (B (L 204) (L 204) (L 204) (L 204) (L 204) (L 204) (L 204) (L 204) (B (L 236) (L 11) (L 35) (L 3) (L 131) (L 66) (L 19) (L 155) (L 35))) (B (L 326) (L 125) (L 19) (L 58) (L 19) (L 11) (L 51) (L 58) (L 131)) (L 286) (B (L 334) (L 66) (L 19) (L 3) (L 50) (L 11) (L 36) (L 11) (L 66)) (L 237) (L 237) (L 237) (L 237) (L 66)) (B (L 66) (L 66) (L 66) (L 50) (L 66) (L 66) (L 66) (L 50) (L 67)) (L 295) (L 295) (B (L 343) (L 43) (L 18) (L 3) (L 107) (L 115) (L 27) (L 58) (L 27)) (B (B 
      (B (L 439) (L 51) (L 83) (L 3) (L 50) (L 35) (L 58) (L 220) (L 50)) (L 123) (L 107) (L 66) (L 51) (L 27) (L 43) (L 51) (L 50)) (L 91) (L 18) (L 3) (L 27) (L 11) (L 58) (L 35) (L 42)) (B (B (L 269) (L 99) (L 66) (L 42) (L 59) (L 91) (L 26) (L 42) (L 34)) (L 18) (L 75) (L 3) (L 58) (L 35) (L 50) (L 51) (L 18)) (L 246) (B (B (L 139) (L 19) (L 35) (L 3) (L 26) (L 27) (L 27) (L 50) (L 68)) (L 11) (L 66) (L 66) (L 66) (L 50) (L 66) (L 66) (L 66))) (B (B (B (L 399) (L 52) (L 140) (L 3) (L 83) (L 35) (L 131) (L 50) (L 19)) (L 60) (L 34) (L 3) (L 51) (L 27) (L 51) (L 19) (L 42)) (L 51) (L 19) (L 42) (L 19) (L 11) (L 35) (L 42) (L 36)) (B (L 107) (L 51) (L 34) (L 42) (L 10) (L 107) (L 10) (L 18) (L 132)) (B (B (L 180) (L 34) (L 99) (L 3) (L 58) (L 35) (L 34) (L 42) (L 83)) (L 19) (L 26) (L 3) (L 34) (L 11) (L 59) (L 11) (L 28)) (L 206) (B (L 58) (L 50) (L 18) (L 3) (L 59) (L 11) (L 27) (L 26) (L 34)) (B (B (L 229) (L 59) (L 58) (L 3) (L 107) (L 42) (L 26) (L 19) (L 50)) (L 18) (L 67) (L 26) (L 60) (L 35) (L 42) (L 12) (L 18)) (B 
      (B (B (B (B (B (B (B (L 219) (L 163) (L 107) (L 3) (L 155) (L 219) (L 106) (L 187) (L 90)) (L 147) (L 99) (L 3) (L 139) (L 187) (L 98) (L 115) (L 82)) (L 131) (L 91) (L 3) (L 107) (L 228) (L 90) (L 99) (L 74)) (L 115) (L 99) (L 82) (L 107) (L 90) (L 90) (L 90) (L 66)) (L 74) (L 99) (L 3) (L 67) (L 91) (L 91) (L 68) (L 58)) (L 59) (L 66) (L 3) (L 50) (L 74) (L 74) (L 74) (L 74)) (L 42) (L 59) (L 3) (L 51) (L 67) (L 50) (L 99) (L 34)) (L 51) (L 18) (L 34) (L 34) (L 26) (L 76) (L 18) (L 132)) (L 124)) (B (B (L 156) (L 67) (L 36) (L 3) (L 43) (L 27) (L 60) (L 34) (L 50)) (L 59) (L 18) (L 42) (L 27) (L 34) (L 35) (L 18) (L 59)) (B (B (L 148) (L 43) (L 107) (L 3) (L 34) (L 51) (L 35) (L 26) (L 67)) (L 26) (L 35) (L 3) (L 10) (L 60) (L 10) (L 19) (L 37)) (B (B (L 58) (L 58) (L 26) (L 3) (L 51) (L 35) (L 42) (L 43) (L 26)) (L 18) (L 59) (L 26) (L 91) (L 11) (L 91) (L 42) (L 18)) (L 166) (L 133) (B (L 173) (L 43) (L 117) (L 34) (L 27) (L 76) (L 26) (L 34) (L 19)) (B (L 50) (L 50) (L 34) (L 3) (L 59) (L 85) (L 35) (L 42) (L 43)) 
      (B (B (B (L 237) (L 27) (L 59) (L 50) (L 91) (L 35) (L 58) (L 42) (L 19)) (L 19) (L 99) (L 50) (L 91) (L 27) (L 44) (L 75) (L 44)) (L 11) (L 75) (L 3) (L 19) (L 11) (L 42) (L 77) (L 53))) (B (B (B (L 156) (L 156) (L 156) (L 156) (L 156) (L 156) (L 303) (L 303) (L 303)) (L 247) (L 247) (B (L 107) (L 19) (L 42) (L 3) (L 35) (L 50) (L 13) (L 58) (L 58)) (B (L 58) (L 58) (L 18) (L 50) (L 58) (L 58) (L 27) (L 35) (L 92)) (B (B (B (L 277) (L 107) (L 50) (L 3) (L 99) (L 35) (L 66) (L 75) (L 19)) (L 44) (L 58) (L 3) (L 107) (L 42) (L 76) (L 50) (L 91)) (L 42) (L 18) (L 3) (L 27) (L 11) (L 42) (L 68) (L 11)) (B (L 246) (L 18) (L 51) (L 3) (L 28) (L 75) (L 27) (L 50) (L 18)) (B (L 254) (L 43) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (B (L 286) (L 19) (L 35) (L 50) (L 26) (L 27) (L 27) (L 50) (L 42)) (L 11) (L 77) (L 50) (L 42) (L 11) (L 19) (L 67) (L 42))) (L 199) (L 199) 
      (B (L 91) (L 43) (L 19) (L 3) (L 108) (L 11) (L 26) (L 11) (L 34)) (B (B (B (B (L 269) (L 66) (L 123) (L 3) (L 108) (L 83) (L 139) (L 139) (L 42)) (L 67) (L 44) (L 3) (L 83) (L 58) (L 28) (L 75) (L 34)) (L 34) (L 140) (L 42) (L 35) (L 44) (L 52) (L 27) (L 26)) (L 20) (L 18) (L 3) (L 34) (L 26) (L 44) (L 83) (L 51)) (B (B (B (L 180) (L 50) (L 44) (L 3) (L 58) (L 52) (L 50) (L 67) (L 19)) (L 51) (L 34) (L 3) (L 51) (L 59) (L 50) (L 51) (L 27)) (L 28) (L 18) (L 3) (L 42) (L 11) (L 50) (L 34) (L 50)) (B (L 50) (L 18) (L 42) (L 34) (L 50) (L 150) (L 83) (L 35) (L 18)) (B (B (B (B (L 139) (L 43) (L 139) (L 66) (L 51) (L 74) (L 74) (L 74) (L 74)) (L 58) (L 99) (L 3) (L 43) (L 99) (L 91) (L 75) (L 58)) (L 27) (L 44) (L 34) (L 43) (L 132) (L 74) (L 74) (L 74)) (L 26) (L 18) (L 58) (L 58) (L 58) (L 58) (L 18) (L 58)) (L 42)) (B (L 42) (L 42) (L 42) (L 42) (L 42) (L 42) (B (L 58) (L 42) (L 34) (L 58) (L 60) (L 35) (L 83) (L 27) (L 26)) 
      (B (B (L 156) (L 50) (L 26) (L 3) (L 156) (L 59) (L 83) (L 100) (L 50)) (L 18) (L 12) (L 3) (L 26) (L 67) (L 42) (L 11) (L 18)) (B (B (B (L 66) (L 58) (L 34) (L 50) (L 197) (L 35) (L 28) (L 21) (L 58)) (L 19) (L 26) (L 3) (L 53) (L 34) (L 59) (L 50) (L 27)) (L 26) (L 61) (L 3) (L 42) (L 11) (L 52) (L 26) (L 43))) (B (L 199) (L 199) (B (L 255) (L 27) (L 59) (L 26) (L 10) (L 59) (L 10) (L 66) (L 26)) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50)) (L 34)) (B (L 34) (L 34) (L 34) (L 34) (L 34) (L 34) (B (L 50) (L 26) (L 34) (L 50) (L 50) (L 26) (L 28) (L 35) (L 59)) (B (L 166) (L 18) (L 26) (L 3) (L 27) (L 68) (L 51) (L 11) (L 18)) (B (L 75) (L 11) (L 75) (L 3) (L 43) (L 34) (L 27) (L 51) (L 26))) (B (B (L 108) (L 108) (B (L 140) (L 83) (L 42) (L 3) (L 10) (L 50) (L 10) (L 18) (L 50)) (B (L 50) (L 50) (L 50) (L 3) (L 26) (L 11) (L 91) (L 42) (L 26)) (L 174) (L 174) (L 174) (L 174) (L 174)) (L 126) 
      (B (L 174) (L 42) (L 42) (L 18) (L 10) (L 42) (L 10) (L 26) (L 51)) (B (B (B (B (B (B (L 293) (L 99) (L 59) (L 66) (L 123) (L 67) (L 58) (L 155) (L 19)) (L 83) (L 51) (L 58) (L 107) (L 59) (L 50) (L 83) (L 19)) (L 67) (L 43) (L 50) (L 91) (L 51) (L 42) (L 67) (L 19)) (L 60) (L 35) (L 42) (L 51) (L 43) (L 34) (L 92) (L 19)) (L 108) (L 27) (L 3) (L 42) (L 92) (L 26) (L 75) (L 59)) (L 44) (L 26) (L 3) (L 18) (L 34) (L 26) (L 11) (L 93)) (B (B (B (L 58) (L 50) (L 58) (L 42) (L 107) (L 107) (L 99) (L 107) (L 50)) (L 27) (L 51) (L 3) (L 75) (L 60) (L 67) (L 42) (L 59)) (L 51) (L 29) (L 34) (L 26) (L 69) (L 35) (L 26) (L 60)) (L 151) (B (L 207) (L 27) (L 19) (L 3) (L 26) (L 61) (L 18) (L 26) (L 59)) (B (L 75) (L 67) (L 19) (L 34) (L 43) (L 60) (L 18) (L 11) (L 67)) (B (B (B 
      (B (B (B (B (B (L 365) (L 67) (L 91) (L 74) (L 155) (L 75) (L 90) (L 83) (L 19)) (L 59) (L 83) (L 66) (L 139) (L 67) (L 82) (L 75) (L 19)) (L 51) (L 75) (L 58) (L 123) (L 59) (L 74) (L 67) (L 19)) (L 43) (L 67) (L 50) (L 107) (L 51) (L 66) (L 59) (L 19)) (L 35) (L 59) (L 42) (L 91) (L 43) (L 58) (L 51) (L 19)) (L 27) (L 76) (L 34) (L 67) (L 50) (L 28) (L 43) (L 19)) (L 19) (L 52) (L 26) (L 124) (L 50) (L 50) (L 50) (L 50)) (L 34) (L 100) (L 3) (L 85) (L 26) (L 59) (L 60) (L 26))) (B (B (L 108) (L 42) (L 42) (L 42) (L 42) (L 42) (L 42) (L 199) (B (L 255) (L 34) (L 35) (L 42) (L 75) (L 34) (L 19) (L 26) (L 75))) (B (B (B (B (B (B (B 
      (B (B (L 405) (L 293) (L 83) (L 90) (L 171) (L 99) (L 82) (L 21) (L 19)) (L 325) (L 75) (L 82) (L 155) (L 91) (L 74) (L 21) (L 19)) (L 285) (L 67) (L 74) (L 139) (L 83) (L 66) (L 172) (L 19)) (L 197) (L 59) (L 66) (L 123) (L 75) (L 58) (L 172) (L 19)) (L 124) (L 51) (L 58) (L 107) (L 67) (L 50) (L 164) (L 19)) (L 115) (L 43) (L 50) (L 91) (L 59) (L 42) (L 75) (L 19)) (L 91) (L 35) (L 42) (L 52) (L 50) (L 34) (L 58) (L 58)) (L 42) (L 27) (L 3) (L 59) (L 77) (L 26) (L 19) (L 42)) (L 18) (L 59) (L 3) (L 27) (L 34) (L 20) (L 26) (L 18)) (B (L 166) (L 101) (L 26) (L 3) (L 10) (L 35) (L 10) (L 43) (L 158)) (B (L 199) (L 67) (L 59) (L 3) (L 19) (L 11) (L 60) (L 34) (L 67)) (B (B (L 247) (L 35) (L 37) (L 3) (L 26) (L 44) (L 27) (L 34) (L 42)) (L 43) (L 92) (L 3) (L 43) (L 92) (L 18) (L 26) (L 21)) (B (B (B (B (L 123) (L 42) (L 59) (L 3) (L 83) (L 59) (L 58) (L 91) (L 19)) (L 34) (L 50) (L 3) (L 67) (L 52) (L 76) (L 99) (L 19)) (L 26) (L 83) (L 3) (L 42) (L 69) (L 13) (L 124) (L 67)) (L 44) (L 26) (L 3) (L 34) (L 11) (L 18) (L 19) (L 11)) (B (L 75) (L 75) (L 34) (L 18) (L 67) (L 27) (L 75) (L 12) (L 52)) (B (L 42) (L 26) (L 42) (L 42) (L 42) (L 42) (L 42) (L 11) (L 67)) (B (B (L 132) (L 26) (L 132) (L 3) (L 42) (L 59) (L 34) (L 21) (L 75)) (L 11) (L 26) (L 34) (L 51) (L 11) (L 27) (L 19) (L 26))) (B 
      (B (L 108) (L 108) (L 141) (L 141) (L 133) (L 141) (L 141) (B (B (B (L 343) (L 58) (L 132) (L 3) (L 59) (L 221) (L 75) (L 132) (L 58)) (L 51) (L 50) (L 3) (L 42) (L 67) (L 43) (L 68) (L 34)) (L 34) (L 18) (L 3) (L 42) (L 26) (L 50) (L 18) (L 50)) (B (L 50) (L 50) (L 42) (L 50) (L 67) (L 11) (L 26) (L 92) (L 43))) (B (B (B (L 107) (L 107) (L 99) (L 3) (L 43) (L 50) (L 51) (L 35) (L 19)) (L 51) (L 59) (L 3) (L 43) (L 27) (L 34) (L 19) (L 27)) (L 52) (L 18) (L 3) (L 85) (L 11) (L 13) (L 18) (L 20)) (L 134) (L 84) (L 84) (L 84) (L 84) (L 59) (L 59)) (B (L 59) (L 59) (L 59) (L 59) (L 134) (L 134) (B (L 182) (L 18) (L 53) (L 34) (L 51) (L 100) (L 43) (L 12) (L 18)) (B (L 108) (L 20) (L 18) (L 3) (L 19) (L 77) (L 34) (L 18) (L 118)) (B (B (B (L 303) (L 27) (L 91) (L 3) (L 34) (L 50) (L 35) (L 59) (L 19)) (L 19) (L 34) (L 3) (L 26) (L 84) (L 27) (L 28) (L 132)) (L 11) (L 28) (L 26) (L 67) (L 11) (L 26) (L 43) (L 19))) (B 
      (B (L 75) (L 75) (L 75) (L 199) (B (L 255) (L 20) (L 18) (L 26) (L 59) (L 37) (L 34) (L 67) (L 34)) (B (L 173) (L 42) (L 18) (L 3) (L 53) (L 11) (L 100) (L 27) (L 42)) (B (B (B (L 343) (L 51) (L 35) (L 58) (L 75) (L 99) (L 34) (L 21) (L 19)) (L 173) (L 27) (L 3) (L 50) (L 99) (L 26) (L 19) (L 59)) (L 18) (L 26) (L 3) (L 35) (L 76) (L 42) (L 12) (L 18)) (B (B (B (B (L 139) (L 139) (L 139) (L 66) (L 59) (L 74) (L 74) (L 50) (L 74)) (L 50) (L 91) (L 66) (L 66) (L 66) (L 66) (L 42) (L 66)) (L 50) (L 43) (L 3) (L 75) (L 75) (L 75) (L 50) (L 75)) (L 51) (L 18) (L 3) (L 50) (L 26) (L 50) (L 18) (L 42)) (B (L 132) (L 11) (L 36) (L 3) (L 91) (L 11) (L 19) (L 83) (L 26))) (B (B (B (B 
      (B (L 139) (L 99) (L 67) (L 3) (L 59) (L 51) (L 66) (L 50) (L 19)) (L 83) (L 59) (L 3) (L 51) (L 43) (L 58) (L 42) (L 19)) (L 67) (L 99) (L 3) (L 43) (L 50) (L 52) (L 34) (L 19)) (L 75) (L 34) (L 3) (L 42) (L 34) (L 58) (L 26) (L 58)) (L 42) (L 42) (L 18) (L 42) (L 42) (L 34) (L 26) (L 35)) (B (L 141) (L 26) (L 52) (L 3) (L 10) (L 59) (L 10) (L 59) (L 101)) (B (B (B (B (B (B (B (L 171) (L 115) (L 83) (L 66) (L 147) (L 75) (L 82) (L 83) (L 19)) (L 99) (L 75) (L 58) (L 131) (L 67) (L 74) (L 75) (L 19)) (L 83) (L 67) (L 50) (L 115) (L 59) (L 66) (L 67) (L 19)) (L 67) (L 59) (L 42) (L 107) (L 51) (L 58) (L 74) (L 74)) (L 58) (L 58) (L 34) (L 58) (L 58) (L 58) (L 58) (L 19)) (L 75) (L 60) (L 26) (L 116) (L 51) (L 59) (L 42) (L 43)) (L 34) (L 27) (L 3) (L 52) (L 11) (L 27) (L 11) (L 34)) (B (L 166) (L 19) (L 36) (L 3) (L 18) (L 43) (L 35) (L 19) (L 27)) (B (L 207) (L 101) (L 100) (L 3) (L 18) (L 11) (L 59) (L 76) (L 11)) (B (L 174) (L 19) (L 59) (L 3) (L 108) (L 59) (L 51) (L 59) (L 34)) (B (B (B (L 107) (L 59) (L 34) (L 3) (L 67) (L 84) (L 13) (L 84) (L 19)) (L 34) (L 26) (L 3) (L 34) (L 59) (L 75) (L 67) (L 43)) (L 18) (L 12) (L 3) (L 34) (L 51) (L 42) (L 42) (L 18)) 
      (B (L 42) (L 42) (L 42) (L 42) (L 43) (L 11) (L 44) (L 43) (L 34))) (B (L 151) (B (L 207) (L 18) (L 35) (L 3) (L 59) (L 11) (L 26) (L 35) (L 18)) (B (L 75) (L 75) (L 43) (L 3) (L 10) (L 43) (L 10) (L 35) (L 19)) (B (L 108) (L 67) (L 34) (L 3) (L 42) (L 26) (L 42) (L 42) (L 34)) (L 159) (L 159) (L 34) (L 34) (L 34)) (B (L 34) (L 34) (L 159) (L 159) (L 159) (L 159) (L 159) (B (L 42) (L 42) (L 42) (L 42) (L 34) (L 42) (L 52) (L 11) (L 44)) (B (B (L 132) (L 19) (L 36) (L 3) (L 35) (L 42) (L 43) (L 50) (L 50)) (L 34) (L 29) (L 3) (L 19) (L 11) (L 68) (L 34) (L 36))))
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem ordinary5 (far : Ready 400000000000 3) : Ready 5 3 := by
  apply runSmall far (w := 0)
    (B (B (L 151) (B (L 207) (L 207) (L 207) (L 207) (L 207) (L 133) (L 133) (B (B (B (B (L 196) (L 75) (L 42) (L 66) (L 148) (L 67) (L 68) (L 75) (L 19)) (L 51) (L 34) (L 3) (L 99) (L 58) (L 59) (L 67) (L 19)) (L 28) (L 26) (L 3) (L 50) (L 60) (L 76) (L 76) (L 34)) (L 18) (L 59) (L 3) (L 20) (L 85) (L 13) (L 11) (L 18)) (B (B (B (B (B (L 301) (L 43) (L 50) (L 3) (L 116) (L 75) (L 124) (L 91) (L 19)) (L 35) (L 42) (L 3) (L 99) (L 164) (L 66) (L 83) (L 74)) (L 58) (L 34) (L 3) (L 59) (L 67) (L 107) (L 51) (L 19)) (L 19) (L 26) (L 3) (L 50) (L 43) (L 59) (L 75) (L 59)) (L 11) (L 27) (L 26) (L 26) (L 11) (L 67) (L 69) (L 61))) (B (B 
      (B (B (L 286) (B (L 334) (L 76) (L 19) (L 3) (L 19) (L 11) (L 60) (L 50) (L 50)) (B (B (L 220) (L 107) (L 139) (L 3) (L 67) (L 68) (L 43) (L 36) (L 91)) (L 115) (L 91) (L 3) (L 10) (L 123) (L 10) (L 18) (L 123)) (B (B (L 366) (L 35) (L 115) (L 3) (L 83) (L 35) (L 74) (L 36) (L 91)) (L 19) (L 19) (L 3) (L 124) (L 11) (L 51) (L 11) (L 52)) (B (B (L 293) (L 59) (L 83) (L 3) (L 68) (L 67) (L 74) (L 27) (L 26)) (L 83) (L 18) (L 50) (L 50) (L 91) (L 27) (L 131) (L 27)) (B (B (L 301) (L 43) (L 147) (L 3) (L 228) (L 74) (L 99) (L 100) (L 35)) (L 43) (L 18) (L 3) (L 27) (L 11) (L 35) (L 99) (L 11)) (B (B (B (L 487) (L 58) (L 35) (L 82) (L 75) (L 139) (L 34) (L 67) (L 19)) (L 115) (L 27) (L 3) (L 99) (L 74) (L 26) (L 19) (L 34)) (L 18) (L 115) (L 3) (L 51) (L 35) (L 27) (L 50) (L 18)) (B (L 261) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) 
      (B (L 196) (L 11) (L 35) (L 50) (L 50) (L 11) (L 19) (L 139) (L 35))) (B (B (L 139) (L 59) (L 131) (L 3) (L 43) (L 27) (L 43) (L 19) (L 59)) (L 76) (L 19) (L 3) (L 19) (L 11) (L 99) (L 42) (L 42)) (L 148) (B (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66)) (B (B (B (B (B (L 179) (L 179) (L 171) (L 3) (L 147) (L 147) (L 90) (L 59) (L 50)) (L 147) (L 107) (L 66) (L 66) (L 92) (L 83) (L 51) (L 42)) (L 74) (L 124) (L 3) (L 261) (L 108) (L 28) (L 43) (L 34)) (L 44) (L 51) (L 3) (L 42) (L 107) (L 66) (L 27) (L 26)) (L 83) (L 18) (L 42) (L 42) (L 68) (L 27) (L 109) (L 27)) (B (L 286) (L 59) (L 18) (L 3) (L 27) (L 11) (L 91) (L 36) (L 11)) (B (B (B (L 366) (L 140) (L 35) (L 74) (L 147) (L 147) (L 34) (L 131) (L 58)) (L 42) (L 27) (L 3) (L 99) (L 66) (L 26) (L 19) (L 34)) (L 18) (L 35) (L 3) (L 28) (L 35) (L 27) (L 42) (L 18)) (B (B (L 399) (L 91) (L 75) (L 3) (L 66) (L 84) (L 67) (L 107) (L 35)) (L 91) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) 
      (B (B (L 196) (L 19) (L 35) (L 3) (L 26) (L 27) (L 27) (L 51) (L 107)) (L 11) (L 75) (L 42) (L 42) (L 11) (L 19) (L 51) (L 36))) (B (B (B (B (L 228) (L 180) (L 139) (L 3) (L 115) (L 43) (L 51) (L 67) (L 19)) (L 131) (L 84) (L 66) (L 52) (L 35) (L 43) (L 115) (L 19)) (L 83) (L 83) (L 3) (L 34) (L 27) (L 28) (L 19) (L 34)) (L 27) (L 19) (L 50) (L 19) (L 11) (L 51) (L 34) (L 34)) (B (L 246) (L 100) (L 52) (L 50) (L 10) (L 60) (L 10) (L 18) (L 35)) (B (L 295) (L 19) (L 19) (L 50) (L 26) (L 11) (L 28) (L 11) (L 26)) (B (B (L 229) (L 51) (L 124) (L 3) (L 46) (L 100) (L 58) (L 27) (L 26)) (L 75) (L 18) (L 34) (L 26) (L 43) (L 43) (L 60) (L 84)) (B (B (B (B (B (L 325) (L 91) (L 82) (L 3) (L 147) (L 51) (L 68) (L 155) (L 19)) (L 99) (L 123) (L 3) (L 107) (L 74) (L 60) (L 92) (L 19)) (L 91) (L 67) (L 3) (L 67) (L 50) (L 50) (L 131) (L 19)) (L 99) (L 43) (L 34) (L 100) (L 58) (L 43) (L 34) (L 43)) (L 36) (L 18) (L 50) (L 75) (L 11) (L 26) (L 35) (L 11)) 
      (B (B (B (L 261) (L 91) (L 35) (L 50) (L 50) (L 92) (L 34) (L 99) (L 42)) (L 91) (L 27) (L 3) (L 107) (L 58) (L 26) (L 19) (L 42)) (L 18) (L 148) (L 50) (L 68) (L 93) (L 58) (L 34) (L 18)) (B (B (B (B (L 374) (L 74) (L 99) (L 3) (L 100) (L 107) (L 52) (L 164) (L 50)) (L 68) (L 83) (L 3) (L 51) (L 66) (L 59) (L 50) (L 42)) (L 107) (L 42) (L 42) (L 58) (L 59) (L 43) (L 34) (L 75)) (L 27) (L 18) (L 50) (L 19) (L 26) (L 59) (L 18) (L 43)) (B (L 107) (L 34) (L 34) (L 50) (L 99) (L 11) (L 19) (L 36) (L 35))) (B (B (B (B (L 269) (L 108) (L 99) (L 3) (L 44) (L 43) (L 66) (L 115) (L 42)) (L 140) (L 67) (L 58) (L 91) (L 35) (L 107) (L 52) (L 34)) (L 43) (L 28) (L 50) (L 28) (L 27) (L 27) (L 19) (L 26)) (L 51) (L 67) (L 3) (L 18) (L 11) (L 27) (L 26) (L 26)) (B (B (L 148) (L 75) (L 91) (L 50) (L 26) (L 67) (L 27) (L 34) (L 34)) (L 52) (L 83) (L 18) (L 10) (L 52) (L 10) (L 75) (L 59)) (B (L 91) (L 35) (L 27) (L 3) (L 18) (L 11) (L 51) (L 11) (L 26)) (L 100) 
      (B (L 132) (L 132) (L 92) (L 3) (L 27) (L 11) (L 27) (L 35) (L 26)) (B (L 165) (L 67) (L 19) (L 3) (L 19) (L 34) (L 18) (L 34) (L 34)) (L 75) (L 75)) (B (L 75) (L 75) (L 75) (L 75) (L 75) (L 75) (L 67) (L 75) (B (L 99) (L 11) (L 99) (L 3) (L 83) (L 11) (L 42) (L 19) (L 35))) (B (B (B (B (B (B (B (B (B (B (B (L 566) (L 566) 
      (B (B (B (B (L 758) (L 283) (L 276) (L 3) (L 188) (L 147) (L 75) (L 139) (L 130)) (L 138) (L 196) (L 3) (L 171) (L 139) (L 59) (L 131) (L 122)) (L 243) (L 332) (L 3) (L 227) (L 68) (L 130) (L 36) (L 114)) (L 115) (L 106) (L 3) (L 10) (L 45) (L 10) (L 18) (L 131)) (B (B (B (L 831) (L 51) (L 75) (L 138) (L 75) (L 75) (L 75) (L 35) (L 122)) (L 35) (L 51) (L 3) (L 147) (L 130) (L 131) (L 227) (L 114)) (L 19) (L 19) (L 3) (L 106) (L 11) (L 211) (L 11) (L 115)) (B (B (B (B (B (B (B (B 
      (B (B (B (B (B (L 1086) (L 316) (L 324) (L 3) (L 315) (L 340) (L 218) (L 123) (L 114)) (L 299) (L 194) (L 3) (L 308) (L 220) (L 211) (L 115) (L 106)) (L 395) (L 292) (L 3) (L 387) (L 389) (L 195) (L 107) (L 98)) (L 339) (L 170) (L 3) (L 172) (L 195) (L 283) (L 99) (L 90)) (L 363) (L 323) (L 3) (L 260) (L 187) (L 243) (L 91) (L 82)) (L 315) (L 236) (L 3) (L 228) (L 179) (L 227) (L 83) (L 74)) (L 331) (L 179) (L 3) (L 212) (L 340) (L 211) (L 75) (L 66)) (L 315) (L 428) (L 3) (L 244) (L 212) (L 147) (L 67) (L 58)) (L 172) (L 299) (L 3) (L 196) (L 155) (L 179) (L 59) (L 50)) (L 132) (L 172) (L 3) (L 180) (L 147) (L 124) (L 51) (L 42)) (L 139) (L 267) (L 3) (L 52) (L 138) (L 267) (L 43) (L 34)) (L 268) (L 61) (L 3) (L 130) (L 388) (L 60) (L 27) (L 26)) (L 107) (L 18) (L 3) (L 123) (L 140) (L 27) (L 227) (L 27)) (B (B (B (B (B (B (B (B (B (B (L 1159) (L 379) (L 347) (L 3) (L 347) (L 91) (L 171) (L 259) (L 178)) (L 155) (L 331) (L 3) (L 331) (L 83) (L 251) (L 171) (L 170)) (L 139) (L 380) (L 3) (L 325) (L 75) (L 235) (L 171) (L 162)) (L 123) (L 283) (L 3) (L 283) (L 67) (L 179) (L 163) (L 154)) (L 107) (L 163) (L 3) (L 259) (L 59) (L 203) (L 259) (L 146)) (L 91) (L 235) (L 3) (L 235) (L 51) (L 187) (L 147) (L 138)) (L 75) (L 211) (L 3) (L 211) (L 43) (L 171) (L 139) (L 130)) (L 59) (L 187) (L 3) (L 187) (L 35) (L 147) (L 131) (L 122)) (L 43) (L 268) (L 130) (L 139) (L 27) (L 155) (L 123) (L 114)) (L 115) (L 18) (L 3) (L 27) (L 11) (L 35) (L 211) (L 106)) 
      (B (L 606) (L 18) (L 203) (L 3) (L 203) (L 35) (L 27) (L 12) (L 18)) (B (B (L 646) (L 130) (L 163) (L 3) (L 43) (L 163) (L 132) (L 51) (L 114)) (L 235) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (B (B (L 146) (L 146) (L 146) (L 146) (L 34) (L 138) (L 146) (L 43) (L 122)) (L 19) (L 35) (L 3) (L 26) (L 27) (L 27) (L 67) (L 114)) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114))) (B (B (L 251) (L 251) (L 139) (L 3) (L 115) (L 27) (L 219) (L 19) (L 106)) (L 293) (L 19) (L 3) (L 19) (L 11) (L 99) (L 219) (L 211)) (B (B (B (B (B (B (B 
      (B (B (L 886) (L 347) (L 323) (L 3) (L 323) (L 179) (L 339) (L 155) (L 162)) (L 331) (L 292) (L 3) (L 148) (L 171) (L 139) (L 163) (L 154)) (L 315) (L 308) (L 3) (L 268) (L 163) (L 123) (L 155) (L 146)) (L 299) (L 307) (L 3) (L 244) (L 300) (L 107) (L 155) (L 138)) (L 428) (L 372) (L 3) (L 220) (L 147) (L 91) (L 131) (L 130)) (L 267) (L 132) (L 3) (L 180) (L 139) (L 75) (L 131) (L 122)) (L 130) (L 188) (L 3) (L 163) (L 131) (L 59) (L 123) (L 114)) (L 227) (L 308) (L 3) (L 211) (L 68) (L 122) (L 36) (L 106)) (L 107) (L 98) (L 3) (L 10) (L 45) (L 10) (L 18) (L 123)) (B (B (B (L 775) (L 51) (L 75) (L 130) (L 75) (L 75) (L 75) (L 35) (L 114)) (L 35) (L 51) (L 3) (L 139) (L 122) (L 123) (L 211) (L 106)) (L 19) (L 19) (L 3) (L 98) (L 11) (L 195) (L 11) (L 107)) (B (B (B (B (B (B (B (B (B (B 
      (B (B (L 1207) (L 292) (L 300) (L 3) (L 291) (L 316) (L 202) (L 115) (L 106)) (L 275) (L 178) (L 3) (L 284) (L 204) (L 195) (L 107) (L 98)) (L 363) (L 268) (L 3) (L 355) (L 357) (L 179) (L 99) (L 90)) (L 307) (L 154) (L 3) (L 156) (L 179) (L 259) (L 91) (L 82)) (L 331) (L 291) (L 3) (L 236) (L 171) (L 219) (L 83) (L 74)) (L 283) (L 212) (L 3) (L 204) (L 163) (L 203) (L 75) (L 66)) (L 155) (L 156) (L 3) (L 188) (L 404) (L 187) (L 67) (L 58)) (L 131) (L 283) (L 3) (L 188) (L 147) (L 171) (L 59) (L 50)) (L 140) (L 132) (L 3) (L 148) (L 139) (L 124) (L 51) (L 42)) (L 131) (L 251) (L 3) (L 52) (L 130) (L 251) (L 43) (L 34)) (L 252) (L 61) (L 3) (L 122) (L 364) (L 60) (L 27) (L 26)) (L 99) (L 18) (L 3) (L 115) (L 132) (L 27) (L 211) (L 27)) (B (L 566) (L 107) (L 18) (L 3) (L 27) (L 11) (L 35) (L 195) (L 98)) (B (B (L 243) (L 51) (L 27) (L 122) (L 115) (L 60) (L 26) (L 19) (L 34)) (L 18) (L 187) (L 3) (L 187) (L 35) (L 27) (L 12) (L 18)) (B (B (B (B (B (L 436) (L 219) (L 219) (L 3) (L 99) (L 219) (L 219) (L 147) (L 130)) (L 115) (L 187) (L 3) (L 83) (L 139) (L 115) (L 123) (L 122)) (L 171) (L 259) (L 130) (L 67) (L 131) (L 138) (L 138) (L 114)) (L 122) (L 155) (L 3) (L 43) (L 155) (L 124) (L 51) (L 106)) (L 219) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (B (B (L 138) (L 138) (L 138) (L 138) (L 34) (L 130) (L 138) (L 43) (L 114)) (L 19) (L 35) (L 3) (L 26) (L 27) (L 27) (L 67) (L 106)) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106))) (B (B (L 235) (L 235) (L 131) (L 3) (L 107) (L 27) (L 203) (L 19) (L 98)) (L 269) (L 19) (L 3) (L 19) (L 11) (L 91) (L 203) (L 195)) (L 292) 
      (B (L 324) (L 19) (L 19) (L 3) (L 90) (L 11) (L 179) (L 11) (L 99)) (B (B (B (B (B (L 823) (L 124) (L 267) (L 3) (L 204) (L 180) (L 123) (L 59) (L 50)) (L 140) (L 116) (L 3) (L 164) (L 131) (L 324) (L 51) (L 42)) (L 123) (L 235) (L 3) (L 52) (L 122) (L 235) (L 43) (L 34)) (L 180) (L 61) (L 3) (L 114) (L 340) (L 60) (L 27) (L 26)) (L 91) (L 18) (L 3) (L 107) (L 124) (L 27) (L 195) (L 27)) (B (B (B (L 485) (L 59) (L 171) (L 3) (L 171) (L 35) (L 131) (L 115) (L 106)) (L 43) (L 236) (L 114) (L 123) (L 27) (L 139) (L 107) (L 98)) (L 99) (L 18) (L 3) (L 27) (L 11) (L 35) (L 179) (L 90)) (B (B (L 227) (L 51) (L 27) (L 114) (L 107) (L 60) (L 26) (L 19) (L 34)) (L 18) (L 171) (L 3) (L 171) (L 35) (L 27) (L 12) (L 18)) (B (B (B (L 606) (L 163) (L 243) (L 122) (L 67) (L 123) (L 130) (L 130) (L 106)) (L 114) (L 147) (L 3) (L 43) (L 147) (L 116) (L 51) (L 98)) (L 203) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B 
      (B (B (L 130) (L 130) (L 130) (L 130) (L 34) (L 122) (L 130) (L 43) (L 106)) (L 19) (L 35) (L 3) (L 26) (L 27) (L 27) (L 67) (L 98)) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98))) (B (B (L 219) (L 219) (L 123) (L 3) (L 99) (L 27) (L 187) (L 19) (L 90)) (L 245) (L 19) (L 3) (L 19) (L 11) (L 83) (L 187) (L 179)) (B (L 389) (L 91) (L 82) (L 3) (L 10) (L 45) (L 10) (L 18) (L 107)) (L 268) (L 446) (L 446) (L 446) (B (L 494) (L 187) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (L 357)) (B (L 357) (L 196) (L 19) (L 3) (L 19) (L 11) (L 75) (L 171) (L 163)) (L 325) (L 325) (B (L 357) (L 75) (L 18) (L 3) (L 91) (L 108) (L 27) (L 163) (L 27)) (B (B (B (L 631) (L 59) (L 155) (L 3) (L 155) (L 35) (L 115) (L 99) (L 90)) (L 43) (L 204) (L 98) (L 107) (L 27) (L 123) (L 91) (L 82)) (L 83) (L 18) (L 3) (L 27) (L 11) (L 35) (L 147) (L 74)) (B (B (L 195) (L 51) (L 27) (L 98) (L 91) (L 60) (L 26) (L 19) (L 34)) (L 18) (L 139) (L 3) (L 139) (L 35) (L 27) (L 12) (L 18)) (B (B (L 583) (L 98) (L 131) (L 3) (L 43) (L 131) (L 84) (L 51) (L 82)) (L 171) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (L 244)) 
      (B (B (L 187) (L 187) (L 107) (L 3) (L 83) (L 27) (L 155) (L 19) (L 74)) (L 181) (L 19) (L 3) (L 19) (L 11) (L 67) (L 155) (L 147)) (B (B (B (B (B (B (B (B (B (L 726) (L 284) (L 275) (L 146) (L 155) (L 147) (L 92) (L 139) (L 130)) (L 131) (L 132) (L 3) (L 140) (L 308) (L 203) (L 267) (L 122)) (L 236) (L 171) (L 3) (L 114) (L 227) (L 227) (L 123) (L 19)) (L 235) (L 107) (L 3) (L 125) (L 123) (L 227) (L 116) (L 106)) (L 164) (L 195) (L 3) (L 195) (L 115) (L 211) (L 91) (L 98)) (L 203) (L 164) (L 3) (L 84) (L 195) (L 75) (L 107) (L 90)) (L 98) (L 260) (L 3) (L 131) (L 99) (L 59) (L 83) (L 82)) (L 163) (L 101) (L 3) (L 147) (L 68) (L 90) (L 36) (L 74)) (L 75) (L 66) (L 3) (L 10) (L 45) (L 10) (L 18) (L 91)) (B (B (L 276) (L 35) (L 51) (L 3) (L 107) (L 90) (L 91) (L 147) (L 74)) (L 19) (L 19) (L 3) (L 66) (L 11) (L 131) (L 11) (L 75)) (L 147) (B (L 171) (L 75) (L 18) (L 3) (L 27) (L 11) (L 35) (L 131) (L 66)) (B 
      (B (L 179) (L 51) (L 27) (L 90) (L 83) (L 60) (L 26) (L 19) (L 34)) (L 18) (L 123) (L 3) (L 123) (L 35) (L 27) (L 12) (L 18)) (L 155) (L 155)) (L 131) (B (L 293) (L 67) (L 58) (L 3) (L 10) (L 172) (L 10) (L 18) (L 83)) (L 261) (L 261) (L 261) (L 326) (L 326) (L 196)) (B (B (L 228) (L 108) (L 91) (L 3) (L 67) (L 27) (L 123) (L 19) (L 58)) (L 123) (L 19) (L 3) (L 19) (L 11) (L 51) (L 12) (L 83)) (B (B (B (B (L 535) (L 171) (L 75) (L 3) (L 108) (L 91) (L 52) (L 179) (L 74)) (L 82) (L 131) (L 3) (L 131) (L 91) (L 44) (L 59) (L 66)) (L 115) (L 99) (L 3) (L 123) (L 68) (L 74) (L 59) (L 58)) (L 59) (L 50) (L 3) (L 10) (L 45) (L 10) (L 18) (L 75)) (B (L 391) (L 19) (L 19) (L 3) (L 50) (L 11) (L 83) (L 11) (L 59)) (B (B (L 439) (L 59) (L 155) (L 3) (L 74) (L 155) (L 99) (L 27) (L 26)) (L 51) (L 18) (L 3) (L 67) (L 84) (L 27) (L 115) (L 27)) (B (B (B (B 
      (B (B (B (B (L 251) (L 139) (L 251) (L 3) (L 220) (L 75) (L 179) (L 115) (L 106)) (L 123) (L 114) (L 3) (L 196) (L 67) (L 163) (L 107) (L 98)) (L 155) (L 147) (L 3) (L 316) (L 106) (L 116) (L 99) (L 90)) (L 123) (L 99) (L 82) (L 99) (L 51) (L 123) (L 91) (L 19)) (L 67) (L 84) (L 3) (L 66) (L 43) (L 74) (L 91) (L 66)) (L 100) (L 123) (L 3) (L 75) (L 35) (L 59) (L 123) (L 66)) (L 43) (L 59) (L 74) (L 83) (L 27) (L 107) (L 107) (L 58)) (L 59) (L 18) (L 3) (L 27) (L 11) (L 35) (L 84) (L 50)) (L 343) (L 343) (L 343)) (B (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66)) (B (B (L 391) (L 115) (L 59) (L 3) (L 51) (L 91) (L 66) (L 43) (L 50)) (L 51) (L 42) (L 3) (L 10) (L 45) (L 10) (L 18) (L 107)) (B (L 286) (L 19) (L 19) (L 3) (L 42) (L 11) (L 99) (L 11) (L 35)) (L 99) (B (L 123) (L 51) (L 18) (L 3) (L 27) (L 11) (L 13) (L 35) (L 42)) (L 148) (B (L 229) (L 20) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 172) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50))) (B (B (L 343) (L 115) (L 34) (L 3) (L 67) (L 27) (L 83) (L 19) (L 42)) (L 50) (L 19) (L 3) (L 19) (L 11) (L 35) (L 91) (L 51)) (B (B 
      (B (L 196) (L 66) (L 83) (L 3) (L 50) (L 107) (L 13) (L 59) (L 19)) (L 59) (L 43) (L 3) (L 108) (L 100) (L 58) (L 35) (L 42)) (L 50) (L 34) (L 3) (L 10) (L 45) (L 10) (L 18) (L 76)) (B (B (B (B (B (B (L 535) (L 99) (L 131) (L 3) (L 108) (L 91) (L 99) (L 59) (L 74)) (L 107) (L 115) (L 3) (L 171) (L 91) (L 171) (L 82) (L 66)) (L 91) (L 68) (L 3) (L 108) (L 76) (L 131) (L 43) (L 58)) (L 59) (L 92) (L 66) (L 51) (L 91) (L 131) (L 35) (L 19)) (L 34) (L 107) (L 3) (L 123) (L 58) (L 34) (L 42) (L 66)) (L 50) (L 26) (L 3) (L 34) (L 11) (L 51) (L 11) (L 59)) (B (B (L 294) (L 59) (L 51) (L 3) (L 58) (L 164) (L 51) (L 66) (L 26)) (L 50) (L 18) (L 3) (L 27) (L 108) (L 34) (L 43) (L 75)) (B (B (L 172) (L 35) (L 52) (L 58) (L 34) (L 27) (L 42) (L 66) (L 34)) (L 50) (L 18) (L 3) (L 58) (L 58) (L 58) (L 26) (L 34)) (B (L 58) (L 18) (L 58) (L 26) (L 107) (L 35) (L 67) (L 107) (L 18)) (B (B (L 286) (L 42) (L 83) (L 3) (L 66) (L 66) (L 66) (L 66) (L 34)) (L 50) (L 18) (L 34) (L 34) (L 26) (L 100) (L 18) (L 42)) (L 124)) (B (L 247) (L 35) (L 18) (L 34) (L 34) (L 34) (L 34) (L 18) (L 34)) 
      (B (B (L 107) (L 67) (L 107) (L 3) (L 34) (L 75) (L 35) (L 26) (L 42)) (L 26) (L 34) (L 34) (L 10) (L 59) (L 10) (L 19) (L 108)) (B (B (L 156) (L 75) (L 26) (L 3) (L 156) (L 35) (L 99) (L 51) (L 26)) (L 18) (L 59) (L 26) (L 20) (L 11) (L 42) (L 11) (L 18)) (L 100) (B (L 132) (L 132) (L 51) (L 3) (L 35) (L 26) (L 26) (L 18) (L 11)) (L 133) (B (L 173) (L 92) (L 12) (L 3) (L 35) (L 42) (L 44) (L 11) (L 91)) (L 67)) (B (B (L 91) (L 247) (L 247) (B (L 303) (L 19) (L 50) (L 3) (L 35) (L 11) (L 44) (L 11) (L 35)) (B (L 197) (L 43) (L 18) (L 3) (L 60) (L 58) (L 58) (L 58) (L 58)) (B (L 58) (L 58) (L 18) (L 58) (L 58) (L 11) (L 83) (L 52) (L 11)) (B (B (B (B (L 374) (L 107) (L 43) (L 3) (L 74) (L 59) (L 42) (L 59) (L 19)) (L 50) (L 35) (L 3) (L 124) (L 51) (L 34) (L 83) (L 19)) (L 58) (L 27) (L 3) (L 42) (L 99) (L 26) (L 19) (L 34)) (L 18) (L 50) (L 3) (L 43) (L 59) (L 27) (L 35) (L 18)) (L 165) (L 165)) 
      (B (L 165) (L 83) (L 19) (L 3) (L 19) (L 42) (L 43) (L 51) (L 52)) (B (B (B (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66)) (L 116) (L 59) (L 34) (L 43) (L 116) (L 67) (L 60) (L 99)) (L 34) (L 34) (L 34) (L 10) (L 34) (L 10) (L 18) (L 34)) (B (B (B (L 123) (L 83) (L 83) (L 3) (L 83) (L 35) (L 43) (L 35) (L 19)) (L 43) (L 76) (L 3) (L 75) (L 27) (L 51) (L 34) (L 50)) (L 35) (L 19) (L 3) (L 35) (L 42) (L 26) (L 11) (L 43)) (B (L 165) (L 20) (L 18) (L 3) (L 108) (L 26) (L 35) (L 100) (L 59)) (B (L 83) (L 51) (L 18) (L 3) (L 42) (L 11) (L 35) (L 59) (L 11)) (L 166) (L 166) (L 166)) (B (B (L 165) (L 165) (L 214) (L 214) (L 214) (L 214) (L 214) (B (B (B (L 261) (L 66) (L 91) (L 50) (L 82) (L 58) (L 58) (L 42) (L 58)) (L 42) (L 66) (L 50) (L 50) (L 50) (L 50) (L 50) (L 42)) (L 34) (L 18) (L 3) (L 19) (L 26) (L 43) (L 18) (L 34)) (B 
      (B (L 66) (L 66) (L 66) (L 34) (L 26) (L 66) (L 66) (L 42) (L 66)) (L 11) (L 67) (L 3) (L 35) (L 11) (L 19) (L 29) (L 26))) (B (B (B (L 66) (L 66) (L 66) (L 66) (L 66) (L 58) (L 42) (L 34) (L 19)) (L 108) (L 83) (L 3) (L 44) (L 34) (L 68) (L 26) (L 75)) (L 34) (L 34) (L 18) (L 34) (L 34) (L 34) (L 12) (L 91)) (L 67) (L 100) (B (L 132) (L 19) (L 75) (L 42) (L 18) (L 59) (L 26) (L 19) (L 108)) (B (B (B (L 229) (L 75) (L 43) (L 3) (L 83) (L 58) (L 42) (L 59) (L 34)) (L 116) (L 34) (L 3) (L 91) (L 50) (L 75) (L 67) (L 26)) (L 28) (L 27) (L 42) (L 18) (L 11) (L 43) (L 21) (L 11)) (B (B (B (L 237) (L 115) (L 58) (L 3) (L 60) (L 67) (L 42) (L 50) (L 50)) (L 34) (L 75) (L 3) (L 50) (L 51) (L 43) (L 19) (L 34)) (L 19) (L 27) (L 42) (L 51) (L 51) (L 50) (L 50) (L 26)) (B (B (L 295) (L 50) (L 26) (L 3) (L 91) (L 75) (L 67) (L 107) (L 107)) (L 18) (L 12) (L 42) (L 26) (L 52) (L 34) (L 34) (L 18)) (B (B 
      (B (L 66) (L 58) (L 34) (L 66) (L 59) (L 35) (L 123) (L 51) (L 19)) (L 19) (L 26) (L 3) (L 84) (L 34) (L 43) (L 42) (L 42)) (L 26) (L 34) (L 42) (L 59) (L 11) (L 58) (L 26) (L 58))) (L 126) (L 76)) (B (L 126) (B (L 174) (L 28) (L 54) (L 18) (L 67) (L 11) (L 34) (L 12) (L 44)) (B (L 100) (L 36) (L 35) (L 3) (L 10) (L 86) (L 10) (L 27) (L 43)) (B (B (B (B (L 180) (L 67) (L 68) (L 42) (L 68) (L 43) (L 67) (L 92) (L 19)) (L 58) (L 58) (L 34) (L 58) (L 58) (L 58) (L 50) (L 58)) (L 42) (L 43) (L 26) (L 43) (L 27) (L 59) (L 51) (L 67)) (L 26) (L 26) (L 26) (L 26) (L 11) (L 34) (L 11) (L 51)) (B (B (L 247) (L 59) (L 35) (L 3) (L 34) (L 34) (L 34) (L 42) (L 93)) (L 59) (L 60) (L 3) (L 18) (L 34) (L 59) (L 19) (L 116)) (L 84) (L 84) (L 84) (L 84)) (L 52) (B (L 84) (B (L 116) (L 18) (L 26) (L 26) (L 100) (L 11) (L 20) (L 27) (L 18)) (B (B (L 206) (L 35) (L 35) (L 3) (L 67) (L 34) (L 34) (L 35) (L 26)) (L 28) (L 67) (L 3) (L 10) (L 43) (L 10) (L 26) (L 29)) (B (L 100) (L 35) (L 12) (L 3) (L 19) (L 11) (L 34) (L 11) (L 35)) 
      (B (B (B (L 107) (L 50) (L 107) (L 3) (L 34) (L 99) (L 35) (L 75) (L 19)) (L 36) (L 34) (L 3) (L 26) (L 44) (L 27) (L 67) (L 52)) (L 52) (L 28) (L 26) (L 27) (L 67) (L 18) (L 43) (L 21)) (B (B (B (B (L 229) (L 42) (L 91) (L 3) (L 83) (L 75) (L 51) (L 51) (L 19)) (L 34) (L 50) (L 3) (L 67) (L 52) (L 43) (L 43) (L 19)) (L 26) (L 75) (L 34) (L 34) (L 42) (L 35) (L 35) (L 43)) (L 21) (L 35) (L 3) (L 59) (L 34) (L 18) (L 42) (L 42)) (B (L 42) (L 42) (L 42) (L 18) (L 34) (L 42) (L 42) (L 12) (L 51)) (B (B (L 91) (L 26) (L 91) (L 42) (L 34) (L 34) (L 43) (L 91) (L 91)) (L 43) (L 12) (L 34) (L 26) (L 76) (L 13) (L 11) (L 35)) (B (B (B (B (B 
      (B (B (B (B (B (L 631) (L 90) (L 203) (L 3) (L 91) (L 187) (L 171) (L 195) (L 98)) (L 82) (L 187) (L 3) (L 83) (L 171) (L 155) (L 179) (L 90)) (L 74) (L 171) (L 3) (L 75) (L 155) (L 139) (L 163) (L 82)) (L 66) (L 155) (L 3) (L 67) (L 139) (L 123) (L 147) (L 74)) (L 58) (L 139) (L 3) (L 59) (L 123) (L 107) (L 131) (L 66)) (L 50) (L 68) (L 3) (L 51) (L 107) (L 91) (L 115) (L 58)) (L 42) (L 60) (L 3) (L 43) (L 91) (L 156) (L 44) (L 50)) (L 34) (L 108) (L 3) (L 35) (L 83) (L 50) (L 51) (L 42)) (L 26) (L 44) (L 3) (L 27) (L 42) (L 52) (L 34) (L 43)) (L 11) (L 34) (L 3) (L 43) (L 11) (L 75) (L 19) (L 59))) (B (B (L 75) (L 75) (L 75) (L 75) (L 75) (L 75) (B (L 99) (L 18) (L 52) (L 26) (L 22) (L 43) (L 59) (L 12) (L 18)) (B (B (B (L 237) (L 58) (L 91) (L 3) (L 50) (L 157) (L 91) (L 59) (L 19)) (L 42) (L 76) (L 50) (L 125) (L 58) (L 58) (L 58) (L 34)) (L 42) (L 18) (L 34) (L 34) (L 26) (L 43) (L 18) (L 101)) (B (B (L 58) (L 58) (L 34) (L 58) (L 26) (L 58) (L 58) (L 67) (L 84)) (L 11) (L 51) (L 3) (L 67) (L 11) (L 26) (L 43) (L 42))) (B (B (L 206) (L 36) (L 50) (L 50) (L 50) (L 50) (L 50) (L 34) (L 42)) (L 34) (L 18) (L 3) (L 27) (L 11) (L 51) (L 18) (L 35)) 
      (B (L 199) (L 26) (L 36) (L 3) (L 10) (L 52) (L 10) (L 19) (L 34)) (L 101) (B (L 108) (L 51) (L 68) (L 3) (L 26) (L 108) (L 108) (L 18) (L 67)) (B (L 42) (L 42) (L 42) (L 42) (L 42) (L 26) (L 26) (L 18) (L 11)) (B (B (L 91) (L 59) (L 34) (L 26) (L 75) (L 42) (L 27) (L 19) (L 108)) (L 27) (L 35) (L 3) (L 27) (L 44) (L 26) (L 51) (L 19)) (L 126) (L 126)) (B (L 126) (B (L 75) (L 34) (L 19) (L 3) (L 19) (L 11) (L 75) (L 12) (L 60)) (B (B (L 50) (L 50) (L 50) (L 34) (L 50) (L 50) (L 42) (L 50) (L 83)) (L 19) (L 59) (L 3) (L 10) (L 35) (L 10) (L 18) (L 44)) (B (L 133) (L 52) (L 19) (L 3) (L 59) (L 11) (L 26) (L 11) (L 53)) (L 59) (L 59) (L 59) (L 59) (L 59)) (B (L 59) (L 59) (L 59) (L 59) (L 101) (B (L 141) (L 51) (L 27) (L 3) (L 18) (L 34) (L 51) (L 21) (L 11)) (B (B (B (L 197) (L 50) (L 43) (L 3) (L 124) (L 84) (L 42) (L 35) (L 19)) (L 34) (L 42) (L 3) (L 69) (L 37) (L 83) (L 19) (L 34)) (L 19) (L 27) (L 3) (L 67) (L 45) (L 43) (L 27) (L 26)) 
      (B (B (L 247) (L 28) (L 26) (L 3) (L 133) (L 53) (L 13) (L 50) (L 50)) (L 18) (L 35) (L 3) (L 26) (L 43) (L 43) (L 11) (L 18)) (B (B (L 50) (L 42) (L 26) (L 50) (L 30) (L 34) (L 83) (L 67) (L 27)) (L 26) (L 53) (L 3) (L 43) (L 11) (L 13) (L 26) (L 34))) (B (B (B (B (B (L 359) (L 229) (L 359) (L 359) (L 359) (B (L 391) (L 59) (L 18) (L 3) (L 27) (L 11) (L 35) (L 66) (L 11)) (B (B (B (B (B 
      (B (B (B (L 606) (L 115) (L 75) (L 3) (L 123) (L 252) (L 74) (L 139) (L 130)) (L 114) (L 67) (L 3) (L 211) (L 227) (L 66) (L 123) (L 19)) (L 98) (L 59) (L 106) (L 115) (L 107) (L 58) (L 99) (L 19)) (L 252) (L 51) (L 3) (L 132) (L 179) (L 50) (L 187) (L 19)) (L 163) (L 43) (L 3) (L 74) (L 179) (L 42) (L 99) (L 74)) (L 76) (L 35) (L 3) (L 123) (L 123) (L 34) (L 91) (L 90)) (L 74) (L 27) (L 3) (L 90) (L 90) (L 26) (L 90) (L 34)) (L 18) (L 74) (L 74) (L 74) (L 74) (L 74) (L 74) (L 18)) (B (B (L 366) (L 131) (L 59) (L 3) (L 43) (L 99) (L 75) (L 74) (L 35)) (L 123) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (B (B (B (B (L 494) (L 82) (L 171) (L 3) (L 50) (L 51) (L 82) (L 59) (L 19)) (L 35) (L 91) (L 3) (L 42) (L 43) (L 90) (L 51) (L 19)) (L 27) (L 99) (L 3) (L 34) (L 35) (L 35) (L 43) (L 19)) (L 19) (L 35) (L 74) (L 26) (L 27) (L 27) (L 28) (L 91)) (L 11) (L 58) (L 66) (L 75) (L 11) (L 19) (L 83) (L 35))) (B (B (L 204) (L 66) (L 51) (L 3) (L 196) (L 27) (L 115) (L 19) (L 75)) (L 50) (L 19) (L 3) (L 19) (L 58) (L 91) (L 51) (L 99)) (B (B (L 391) (L 67) (L 125) (L 3) (L 107) (L 66) (L 43) (L 75) (L 20)) (L 59) (L 76) (L 3) (L 10) (L 59) (L 10) (L 18) (L 28)) (L 197) (L 254) (L 254) (L 254) (L 156) (L 156)) (L 206) (B (L 254) (L 51) (L 35) (L 3) (L 10) (L 51) (L 10) (L 18) (L 28)) 
      (B (B (L 351) (L 35) (L 51) (L 3) (L 28) (L 35) (L 13) (L 58) (L 140)) (L 19) (L 50) (L 3) (L 35) (L 11) (L 42) (L 11) (L 109)) (B (B (B (B (L 155) (L 66) (L 115) (L 3) (L 75) (L 74) (L 155) (L 51) (L 42)) (L 99) (L 67) (L 3) (L 59) (L 140) (L 66) (L 43) (L 34)) (L 42) (L 59) (L 58) (L 107) (L 107) (L 42) (L 66) (L 26)) (L 50) (L 18) (L 3) (L 43) (L 75) (L 27) (L 35) (L 27)) (B (B (B (L 261) (L 131) (L 50) (L 58) (L 115) (L 35) (L 66) (L 67) (L 19)) (L 75) (L 140) (L 3) (L 148) (L 27) (L 83) (L 107) (L 35)) (L 35) (L 18) (L 3) (L 27) (L 11) (L 132) (L 50) (L 11)) (B (L 107) (L 18) (L 58) (L 58) (L 58) (L 58) (L 58) (L 58) (L 18)) (B (B (L 180) (L 59) (L 180) (L 3) (L 50) (L 83) (L 108) (L 58) (L 35)) (L 35) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (B (B 
      (B (B (B (L 268) (L 51) (L 124) (L 3) (L 58) (L 59) (L 59) (L 67) (L 19)) (L 43) (L 108) (L 3) (L 50) (L 51) (L 82) (L 59) (L 19)) (L 35) (L 115) (L 3) (L 42) (L 43) (L 43) (L 74) (L 19)) (L 50) (L 108) (L 3) (L 34) (L 35) (L 50) (L 43) (L 19)) (L 19) (L 35) (L 58) (L 26) (L 27) (L 27) (L 91) (L 115)) (L 11) (L 42) (L 50) (L 35) (L 11) (L 19) (L 36) (L 43))) (B (B (B (B (B (L 301) (L 67) (L 148) (L 3) (L 75) (L 51) (L 156) (L 59) (L 19)) (L 59) (L 123) (L 3) (L 115) (L 43) (L 66) (L 51) (L 19)) (L 140) (L 59) (L 3) (L 50) (L 35) (L 58) (L 43) (L 66)) (L 34) (L 68) (L 3) (L 83) (L 27) (L 34) (L 19) (L 59)) (L 34) (L 19) (L 3) (L 19) (L 42) (L 83) (L 67) (L 117)) (B (L 173) (L 43) (L 36) (L 3) (L 10) (L 43) (L 10) (L 18) (L 50)) (B (L 50) (L 50) (L 42) (L 50) (L 50) (L 11) (L 26) (L 11) (L 43)) (B (B (L 156) (L 156) (L 83) (L 50) (L 35) (L 68) (L 58) (L 58) (L 26)) (L 26) (L 18) (L 3) (L 76) (L 68) (L 83) (L 34) (L 116)) (B (B (B (L 123) (L 123) (L 99) (L 3) (L 58) (L 35) (L 59) (L 50) (L 19)) (L 51) (L 34) (L 42) (L 83) (L 27) (L 50) (L 67) (L 67)) (L 43) (L 18) (L 58) (L 58) (L 58) (L 58) (L 42) (L 26)) (L 42) (L 42) (L 42)) 
      (B (L 42) (L 18) (L 34) (L 42) (L 69) (L 11) (L 35) (L 12) (L 18)) (B (L 75) (L 75) (L 35) (L 26) (L 10) (L 75) (L 10) (L 75) (L 26)) (L 101) (B (L 141) (L 26) (L 27) (L 3) (L 53) (L 43) (L 18) (L 68) (L 35)) (L 76) (B (L 199) (L 101) (L 68) (L 18) (L 52) (L 67) (L 60) (L 12) (L 101)) (L 109) (L 109)) (L 69))
  decide +kernel

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem ordinary4 (far : Ready 400000000000 3) : Ready 4 3 := by
  apply runSmall far (w := 0)
    (B (B (B (B (B (B (B (B (B (B (B (L 0) (B (B (B 
      (B (L 767) (L 767) (B (L 823) (L 68) (L 138) (L 3) (L 10) (L 51) (L 10) (L 18) (L 83)) (B (L 412) (L 19) (L 19) (L 3) (L 138) (L 50) (L 50) (L 50) (L 50)) (B (B (B (B (L 806) (L 228) (L 116) (L 3) (L 84) (L 420) (L 156) (L 51) (L 42)) (L 59) (L 203) (L 58) (L 59) (L 76) (L 171) (L 58) (L 34)) (L 51) (L 59) (L 3) (L 67) (L 203) (L 59) (L 27) (L 26)) (L 139) (L 18) (L 3) (L 52) (L 51) (L 27) (L 155) (L 27)) (L 638) (B (L 549) (L 18) (L 267) (L 3) (L 267) (L 35) (L 27) (L 51) (L 18)) (B (B (B (B (L 959) (L 235) (L 268) (L 74) (L 74) (L 74) (L 74) (L 83) (L 162)) (L 108) (L 83) (L 3) (L 187) (L 67) (L 115) (L 51) (L 154)) (L 180) (L 51) (L 3) (L 43) (L 171) (L 179) (L 147) (L 146)) (L 147) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 146) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146))) (L 719) (L 719) (L 719) (L 364) (L 364) (L 364) (B (B 
      (B (B (L 911) (L 219) (L 155) (L 3) (L 75) (L 67) (L 227) (L 163) (L 154)) (L 203) (L 148) (L 58) (L 58) (L 58) (L 58) (L 67) (L 146)) (L 116) (L 51) (L 3) (L 179) (L 163) (L 83) (L 43) (L 138)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138))) (B (B (B (B (L 863) (L 140) (L 99) (L 3) (L 164) (L 43) (L 60) (L 147) (L 146)) (L 260) (L 51) (L 3) (L 92) (L 35) (L 76) (L 147) (L 138)) (L 51) (L 260) (L 34) (L 139) (L 27) (L 35) (L 34) (L 130)) (L 68) (L 19) (L 3) (L 19) (L 11) (L 35) (L 27) (L 84)) (B (B (B (B (B (B (B (B 
      (B (B (B (B (B (L 1295) (L 332) (L 219) (L 3) (L 347) (L 131) (L 227) (L 331) (L 218)) (L 308) (L 204) (L 3) (L 210) (L 123) (L 411) (L 203) (L 19)) (L 308) (L 203) (L 3) (L 213) (L 115) (L 187) (L 21) (L 202)) (L 379) (L 267) (L 3) (L 180) (L 107) (L 171) (L 194) (L 19)) (L 356) (L 178) (L 3) (L 164) (L 99) (L 155) (L 195) (L 186)) (L 308) (L 339) (L 3) (L 148) (L 91) (L 139) (L 179) (L 178)) (L 244) (L 219) (L 3) (L 171) (L 83) (L 123) (L 180) (L 170)) (L 420) (L 268) (L 3) (L 219) (L 75) (L 107) (L 156) (L 162)) (L 155) (L 148) (L 3) (L 203) (L 67) (L 91) (L 164) (L 154)) (L 180) (L 220) (L 3) (L 187) (L 59) (L 75) (L 67) (L 146)) (L 124) (L 83) (L 3) (L 171) (L 51) (L 100) (L 67) (L 138)) (L 163) (L 68) (L 3) (L 259) (L 67) (L 60) (L 67) (L 130)) (L 124) (L 122) (L 3) (L 10) (L 59) (L 10) (L 18) (L 27)) (B (B (B (B (B (B (B (B (B (B 
      (B (B (L 419) (L 195) (L 210) (L 3) (L 291) (L 115) (L 291) (L 107) (L 19)) (L 179) (L 267) (L 3) (L 267) (L 107) (L 267) (L 202) (L 202)) (L 163) (L 243) (L 3) (L 243) (L 99) (L 243) (L 194) (L 19)) (L 147) (L 178) (L 3) (L 171) (L 91) (L 219) (L 83) (L 186)) (L 131) (L 195) (L 3) (L 155) (L 83) (L 195) (L 75) (L 178)) (L 115) (L 187) (L 3) (L 139) (L 75) (L 179) (L 67) (L 170)) (L 99) (L 147) (L 3) (L 123) (L 67) (L 147) (L 59) (L 162)) (L 83) (L 123) (L 3) (L 107) (L 59) (L 139) (L 51) (L 154)) (L 67) (L 115) (L 3) (L 91) (L 51) (L 115) (L 43) (L 146)) (L 51) (L 91) (L 3) (L 179) (L 43) (L 59) (L 35) (L 138)) (L 147) (L 155) (L 3) (L 34) (L 179) (L 43) (L 59) (L 34)) (L 19) (L 19) (L 26) (L 122) (L 34) (L 34) (L 26) (L 34)) (B (B (B (B (L 726) (L 99) (L 107) (L 3) (L 83) (L 59) (L 179) (L 147) (L 42)) (L 195) (L 51) (L 3) (L 67) (L 50) (L 50) (L 50) (L 34)) (L 68) (L 36) (L 3) (L 116) (L 51) (L 52) (L 27) (L 26)) (L 123) (L 18) (L 26) (L 51) (L 364) (L 76) (L 147) (L 109)) (B (B (B (B (B (B (B (B (B 
      (B (B (L 805) (L 187) (L 211) (L 3) (L 229) (L 99) (L 108) (L 202) (L 19)) (L 171) (L 186) (L 3) (L 267) (L 91) (L 267) (L 194) (L 19)) (L 155) (L 178) (L 3) (L 243) (L 83) (L 243) (L 195) (L 186)) (L 139) (L 219) (L 3) (L 219) (L 75) (L 219) (L 179) (L 178)) (L 123) (L 195) (L 3) (L 195) (L 67) (L 195) (L 187) (L 170)) (L 107) (L 236) (L 3) (L 220) (L 59) (L 68) (L 228) (L 162)) (L 91) (L 180) (L 3) (L 133) (L 51) (L 60) (L 123) (L 154)) (L 75) (L 123) (L 3) (L 123) (L 43) (L 123) (L 123) (L 146)) (L 59) (L 99) (L 3) (L 75) (L 35) (L 99) (L 99) (L 138)) (L 34) (L 117) (L 3) (L 108) (L 27) (L 34) (L 59) (L 130)) (L 148) (L 18) (L 3) (L 59) (L 11) (L 51) (L 27) (L 122)) (L 340) (L 340) (B (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 26))) (B (B (L 606) (L 260) (L 35) (L 3) (L 35) (L 156) (L 147) (L 26) (L 122)) (L 27) (L 219) (L 18) (L 219) (L 11) (L 115) (L 131) (L 227)) (L 518) (B (L 671) (L 26) (L 26) (L 26) (L 26) (L 11) (L 132) (L 11) (L 219)) (B (L 227) (L 115) (L 228) (L 3) (L 18) (L 140) (L 123) (L 19) (L 27)) (L 211) (B (L 235) (L 35) (L 219) (L 3) (L 123) (L 26) (L 26) (L 43) (L 123)) (B (B (B (B (B (B (B 
      (B (B (B (B (B (B (L 837) (L 219) (L 114) (L 3) (L 210) (L 428) (L 219) (L 235) (L 19)) (L 108) (L 106) (L 3) (L 315) (L 315) (L 202) (L 395) (L 19)) (L 100) (L 98) (L 3) (L 285) (L 194) (L 283) (L 379) (L 19)) (L 171) (L 90) (L 178) (L 275) (L 363) (L 332) (L 178) (L 186)) (L 155) (L 82) (L 3) (L 259) (L 260) (L 171) (L 155) (L 178)) (L 139) (L 74) (L 3) (L 243) (L 268) (L 228) (L 139) (L 170)) (L 123) (L 66) (L 3) (L 227) (L 284) (L 228) (L 123) (L 162)) (L 107) (L 58) (L 3) (L 211) (L 204) (L 308) (L 107) (L 154)) (L 91) (L 50) (L 3) (L 195) (L 172) (L 332) (L 91) (L 146)) (L 75) (L 42) (L 3) (L 179) (L 132) (L 108) (L 75) (L 138)) (L 59) (L 34) (L 3) (L 163) (L 188) (L 75) (L 59) (L 130)) (L 43) (L 26) (L 3) (L 59) (L 43) (L 252) (L 243) (L 34)) (L 18) (L 131) (L 3) (L 114) (L 123) (L 132) (L 11) (L 18)) (B (B (L 598) (L 19) (L 26) (L 3) (L 244) (L 364) (L 52) (L 60) (L 122)) (L 11) (L 27) (L 26) (L 26) (L 11) (L 51) (L 43) (L 51))) (B (B (L 671) (L 671) (B (L 364) (L 251) (L 122) (L 3) (L 10) (L 43) (L 10) (L 18) (L 35)) (L 227) (B (L 251) (L 123) (L 18) (L 34) (L 26) (L 100) (L 43) (L 100) (L 60)) (B (B (L 775) (L 180) (L 43) (L 34) (L 100) (L 27) (L 43) (L 34) (L 130)) (L 43) (L 18) (L 3) (L 92) (L 11) (L 26) (L 35) (L 122)) (B (L 364) (L 18) (L 51) (L 3) (L 67) (L 131) (L 123) (L 34) (L 18)) 
      (B (L 606) (L 27) (L 18) (L 3) (L 122) (L 26) (L 51) (L 18) (L 130)) (B (L 130) (L 34) (L 34) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130))) (B (B (L 364) (L 59) (L 51) (L 3) (L 131) (L 27) (L 27) (L 19) (L 26)) (L 244) (L 219) (L 122) (L 18) (L 122) (L 122) (L 26) (L 26)) (B (L 122) (L 122) (L 114) (L 18) (L 10) (L 131) (L 10) (L 68) (L 68)) (B (B (B (B (B (B (B (B (B (B 
      (B (B (B (L 1247) (L 220) (L 115) (L 3) (L 211) (L 123) (L 114) (L 219) (L 19)) (L 194) (L 107) (L 3) (L 299) (L 115) (L 106) (L 403) (L 19)) (L 179) (L 99) (L 194) (L 267) (L 107) (L 98) (L 187) (L 19)) (L 163) (L 91) (L 3) (L 178) (L 99) (L 90) (L 243) (L 178)) (L 147) (L 83) (L 3) (L 219) (L 91) (L 82) (L 187) (L 178)) (L 131) (L 75) (L 3) (L 195) (L 83) (L 74) (L 179) (L 170)) (L 115) (L 67) (L 3) (L 132) (L 75) (L 66) (L 179) (L 162)) (L 99) (L 59) (L 3) (L 116) (L 67) (L 58) (L 76) (L 154)) (L 83) (L 51) (L 3) (L 123) (L 59) (L 50) (L 123) (L 146)) (L 67) (L 43) (L 3) (L 99) (L 51) (L 42) (L 147) (L 138)) (L 51) (L 35) (L 3) (L 83) (L 43) (L 34) (L 67) (L 130)) (L 35) (L 27) (L 3) (L 155) (L 155) (L 26) (L 243) (L 122)) (L 52) (L 27) (L 3) (L 18) (L 11) (L 13) (L 11) (L 26)) (B (B (L 485) (L 42) (L 42) (L 34) (L 34) (L 42) (L 42) (L 42) (L 122)) (L 27) (L 35) (L 3) (L 19) (L 43) (L 147) (L 147) (L 147)) (L 623) (L 623) (L 316) (L 316)) (B (L 316) (B (L 348) (L 18) (L 26) (L 26) (L 219) (L 11) (L 115) (L 27) (L 18)) (B (B (L 719) (L 43) (L 35) (L 3) (L 139) (L 34) (L 34) (L 35) (L 26)) (L 35) (L 114) (L 3) (L 10) (L 131) (L 10) (L 26) (L 227)) (B (B (B (L 646) (L 51) (L 52) (L 3) (L 179) (L 35) (L 163) (L 139) (L 130)) (L 35) (L 35) (L 3) (L 51) (L 27) (L 35) (L 243) (L 122)) (L 123) (L 12) (L 3) (L 114) (L 11) (L 51) (L 122) (L 122)) (B (L 122) (L 122) (L 122) (L 26) (L 122) (L 122) (L 18) (L 122) (L 122)) (B (B 
      (B (B (B (B (B (B (B (B (B (L 773) (L 98) (L 203) (L 3) (L 275) (L 187) (L 194) (L 107) (L 19)) (L 90) (L 251) (L 3) (L 251) (L 171) (L 99) (L 186) (L 19)) (L 82) (L 170) (L 3) (L 163) (L 155) (L 91) (L 91) (L 178)) (L 74) (L 155) (L 3) (L 147) (L 139) (L 83) (L 83) (L 170)) (L 66) (L 139) (L 3) (L 131) (L 123) (L 75) (L 75) (L 162)) (L 58) (L 123) (L 3) (L 115) (L 107) (L 67) (L 67) (L 154)) (L 50) (L 107) (L 3) (L 99) (L 91) (L 59) (L 59) (L 146)) (L 42) (L 91) (L 3) (L 83) (L 75) (L 51) (L 51) (L 138)) (L 34) (L 187) (L 3) (L 67) (L 51) (L 43) (L 43) (L 130)) (L 26) (L 163) (L 34) (L 34) (L 163) (L 35) (L 35) (L 122)) (L 139) (L 132) (L 3) (L 123) (L 11) (L 18) (L 19) (L 114)) (L 211) (B (L 340) (L 147) (L 43) (L 3) (L 26) (L 51) (L 51) (L 11) (L 219)) (B (L 227) (L 11) (L 148) (L 3) (L 124) (L 11) (L 123) (L 19) (L 437))) (B (B (B (B (L 646) (L 646) (L 638) (L 646) (L 646) (L 646) (L 775) (L 775) (L 775)) (L 719) (L 719) 
      (B (L 388) (L 19) (L 19) (L 3) (L 42) (L 11) (L 83) (L 11) (L 35)) (B (B (B (B (L 766) (L 107) (L 66) (L 3) (L 140) (L 75) (L 100) (L 51) (L 42)) (L 268) (L 100) (L 3) (L 195) (L 195) (L 67) (L 43) (L 34)) (L 83) (L 42) (L 3) (L 116) (L 108) (L 59) (L 27) (L 26)) (L 43) (L 18) (L 3) (L 220) (L 132) (L 27) (L 59) (L 27)) (B (B (L 678) (L 91) (L 252) (L 3) (L 51) (L 27) (L 43) (L 51) (L 50)) (L 188) (L 18) (L 3) (L 27) (L 11) (L 59) (L 35) (L 42)) (B (L 517) (L 18) (L 251) (L 3) (L 43) (L 35) (L 27) (L 12) (L 18)) (B (B (L 815) (L 179) (L 91) (L 3) (L 195) (L 83) (L 99) (L 50) (L 50)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 138) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50))) (B (B (L 767) (L 171) (L 34) (L 3) (L 139) (L 27) (L 28) (L 19) (L 42)) (L 139) (L 19) (L 3) (L 19) (L 11) (L 35) (L 51) (L 36)) (B (B 
      (B (B (B (B (B (B (B (B (B (L 1199) (L 212) (L 211) (L 3) (L 324) (L 307) (L 187) (L 115) (L 114)) (L 299) (L 186) (L 3) (L 188) (L 203) (L 171) (L 107) (L 106)) (L 324) (L 267) (L 3) (L 188) (L 267) (L 155) (L 99) (L 98)) (L 235) (L 170) (L 3) (L 180) (L 356) (L 139) (L 91) (L 90)) (L 235) (L 323) (L 3) (L 171) (L 284) (L 123) (L 83) (L 82)) (L 292) (L 132) (L 3) (L 163) (L 171) (L 107) (L 75) (L 74)) (L 155) (L 123) (L 3) (L 123) (L 292) (L 91) (L 67) (L 66)) (L 164) (L 139) (L 3) (L 108) (L 148) (L 75) (L 59) (L 58)) (L 179) (L 75) (L 3) (L 50) (L 99) (L 91) (L 59) (L 138)) (L 124) (L 43) (L 3) (L 259) (L 171) (L 36) (L 35) (L 42)) (L 36) (L 34) (L 3) (L 10) (L 51) (L 10) (L 18) (L 155)) (B (L 606) (L 19) (L 26) (L 3) (L 34) (L 11) (L 67) (L 11) (L 155)) (B (L 485) (L 123) (L 18) (L 3) (L 27) (L 92) (L 34) (L 43) (L 155)) (B (B (B (B 
      (B (B (B (B (B (B (B (L 604) (L 187) (L 299) (L 3) (L 202) (L 99) (L 107) (L 210) (L 114)) (L 194) (L 275) (L 3) (L 196) (L 91) (L 99) (L 99) (L 106)) (L 155) (L 356) (L 3) (L 276) (L 83) (L 91) (L 91) (L 98)) (L 139) (L 170) (L 3) (L 165) (L 75) (L 83) (L 83) (L 90)) (L 123) (L 323) (L 3) (L 156) (L 67) (L 75) (L 75) (L 82)) (L 107) (L 212) (L 3) (L 140) (L 59) (L 67) (L 67) (L 74)) (L 91) (L 155) (L 3) (L 124) (L 51) (L 59) (L 59) (L 66)) (L 75) (L 155) (L 3) (L 108) (L 43) (L 51) (L 51) (L 58)) (L 59) (L 220) (L 50) (L 92) (L 35) (L 43) (L 43) (L 138)) (L 35) (L 52) (L 3) (L 34) (L 27) (L 42) (L 35) (L 34)) (L 59) (L 18) (L 3) (L 51) (L 11) (L 27) (L 26) (L 34)) (B (B (B (B (B (B (B (B 
      (B (B (B (B (L 427) (L 339) (L 107) (L 202) (L 227) (L 227) (L 106) (L 202) (L 122)) (L 195) (L 99) (L 202) (L 203) (L 307) (L 98) (L 210) (L 114)) (L 194) (L 91) (L 3) (L 195) (L 195) (L 90) (L 107) (L 106)) (L 252) (L 83) (L 3) (L 364) (L 179) (L 82) (L 99) (L 98)) (L 331) (L 170) (L 3) (L 163) (L 163) (L 74) (L 91) (L 90)) (L 171) (L 67) (L 3) (L 147) (L 147) (L 66) (L 83) (L 82)) (L 219) (L 59) (L 3) (L 131) (L 131) (L 58) (L 75) (L 74)) (L 203) (L 51) (L 3) (L 115) (L 115) (L 50) (L 67) (L 66)) (L 187) (L 43) (L 3) (L 179) (L 187) (L 42) (L 59) (L 58)) (L 171) (L 50) (L 3) (L 163) (L 59) (L 34) (L 83) (L 138)) (L 187) (L 27) (L 3) (L 139) (L 42) (L 26) (L 19) (L 130)) (L 18) (L 75) (L 26) (L 75) (L 35) (L 75) (L 75) (L 18)) (B (B (B (L 686) (L 99) (L 67) (L 3) (L 50) (L 123) (L 123) (L 58) (L 58)) (L 42) (L 75) (L 3) (L 75) (L 99) (L 59) (L 59) (L 34)) (L 51) (L 18) (L 34) (L 34) (L 26) (L 51) (L 18) (L 42)) (L 671)) (B (L 671) (L 131) (L 18) (L 34) (L 34) (L 34) (L 34) (L 18) (L 34)) (B (L 340) (L 26) (L 34) (L 34) (L 10) (L 43) (L 10) (L 19) (L 59)) (B (B (B (B (B (B 
      (B (B (B (B (L 918) (L 163) (L 90) (L 3) (L 243) (L 179) (L 195) (L 171) (L 90)) (L 147) (L 82) (L 3) (L 219) (L 163) (L 219) (L 155) (L 82)) (L 131) (L 74) (L 3) (L 195) (L 147) (L 195) (L 139) (L 74)) (L 115) (L 66) (L 3) (L 203) (L 131) (L 203) (L 123) (L 66)) (L 99) (L 58) (L 3) (L 179) (L 115) (L 179) (L 107) (L 58)) (L 83) (L 50) (L 3) (L 123) (L 99) (L 123) (L 91) (L 50)) (L 67) (L 42) (L 3) (L 92) (L 83) (L 60) (L 75) (L 42)) (L 51) (L 34) (L 3) (L 107) (L 67) (L 107) (L 107) (L 34)) (L 83) (L 26) (L 3) (L 67) (L 35) (L 83) (L 83) (L 26)) (L 18) (L 227) (L 26) (L 114) (L 11) (L 13) (L 11) (L 18)) (L 518) (B (L 453) (L 43) (L 68) (L 3) (L 35) (L 26) (L 26) (L 18) (L 114)) (B (B (L 364) (L 75) (L 34) (L 26) (L 75) (L 43) (L 27) (L 19) (L 122)) (L 35) (L 219) (L 122) (L 122) (L 122) (L 26) (L 122) (L 122)) (B (L 671) (L 139) (L 131) (L 3) (L 114) (L 123) (L 43) (L 11) (L 219)) (B (B (L 485) (L 19) (L 67) (L 3) (L 51) (L 27) (L 43) (L 36) (L 122)) (L 11) (L 123) (L 3) (L 19) (L 11) (L 36) (L 139) (L 332))) (B (B (L 558) (B (L 606) (L 60) (L 19) (L 3) (L 19) (L 11) (L 123) (L 12) (L 52)) (B (B 
      (B (B (B (B (B (B (B (B (B (B (L 1046) (L 235) (L 331) (L 3) (L 315) (L 123) (L 339) (L 203) (L 210)) (L 203) (L 492) (L 3) (L 196) (L 115) (L 187) (L 196) (L 19)) (L 203) (L 196) (L 194) (L 299) (L 107) (L 171) (L 492) (L 19)) (L 179) (L 267) (L 3) (L 178) (L 99) (L 186) (L 187) (L 178)) (L 347) (L 324) (L 3) (L 235) (L 91) (L 139) (L 259) (L 178)) (L 155) (L 172) (L 3) (L 171) (L 83) (L 123) (L 323) (L 170)) (L 139) (L 268) (L 3) (L 171) (L 75) (L 107) (L 100) (L 162)) (L 124) (L 187) (L 3) (L 164) (L 67) (L 91) (L 155) (L 154)) (L 139) (L 68) (L 3) (L 139) (L 59) (L 67) (L 203) (L 146)) (L 91) (L 99) (L 50) (L 59) (L 51) (L 44) (L 147) (L 138)) (L 35) (L 92) (L 3) (L 259) (L 68) (L 59) (L 36) (L 130)) (L 348) (L 122) (L 3) (L 10) (L 139) (L 10) (L 18) (L 51)) (B (L 364) (L 19) (L 19) (L 3) (L 122) (L 11) (L 67) (L 11) (L 35)) (B (B (B (B (L 726) (L 164) (L 260) (L 3) (L 147) (L 59) (L 155) (L 51) (L 42)) (L 50) (L 324) (L 3) (L 99) (L 51) (L 163) (L 43) (L 34)) (L 52) (L 52) (L 3) (L 163) (L 59) (L 42) (L 27) (L 26)) (L 123) (L 18) (L 3) (L 52) (L 60) (L 27) (L 35) (L 67)) 
      (B (B (L 638) (L 59) (L 51) (L 3) (L 171) (L 42) (L 155) (L 139) (L 130)) (L 27) (L 18) (L 3) (L 27) (L 11) (L 51) (L 163) (L 122)) (B (L 485) (L 18) (L 51) (L 3) (L 43) (L 131) (L 27) (L 35) (L 18)) (B (B (B (B (L 863) (L 219) (L 211) (L 3) (L 75) (L 211) (L 67) (L 59) (L 146)) (L 99) (L 195) (L 50) (L 67) (L 188) (L 58) (L 58) (L 58)) (L 42) (L 179) (L 3) (L 75) (L 155) (L 179) (L 51) (L 130)) (L 59) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130))) (B (B (B (B (L 815) (L 91) (L 196) (L 3) (L 68) (L 156) (L 187) (L 51) (L 138)) (L 116) (L 84) (L 3) (L 68) (L 60) (L 75) (L 43) (L 130)) (L 67) (L 51) (L 3) (L 131) (L 155) (L 34) (L 19) (L 122)) (L 36) (L 19) (L 3) (L 19) (L 11) (L 51) (L 12) (L 43)) (B (B (B 
      (B (B (B (B (B (B (B (B (L 194) (L 194) (L 195) (L 3) (L 197) (L 492) (L 300) (L 187) (L 19)) (L 363) (L 188) (L 3) (L 380) (L 178) (L 186) (L 371) (L 19)) (L 162) (L 162) (L 162) (L 162) (L 162) (L 162) (L 162) (L 162)) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146)) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130)) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114)) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98)) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66)) (L 50) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 50)) (L 34) (L 34) (L 34) (L 10) (L 34) (L 10) (L 18) (L 34)) (B (L 453) (L 43) (L 19) (L 3) (L 114) (L 11) (L 26) (L 11) (L 219)) (B (B (B (L 646) (L 67) (L 99) (L 3) (L 99) (L 67) (L 99) (L 99) (L 34)) (L 34) (L 75) (L 3) (L 35) (L 75) (L 75) (L 27) (L 26)) (L 115) (L 18) (L 3) (L 60) (L 26) (L 35) (L 116) (L 156)) (L 421) (L 421) (L 421) (L 421)) (B (L 421) (L 421) (B (L 461) (L 131) (L 114) (L 3) (L 10) (L 131) (L 10) (L 35) (L 131)) (B (L 558) (L 131) (L 147) (L 3) (L 114) (L 11) (L 51) (L 26) (L 27)) 
      (B (L 227) (L 19) (L 60) (L 3) (L 18) (L 60) (L 26) (L 19) (L 59)) (B (B (B (B (B (B (B (B (B (B (B (L 773) (L 195) (L 107) (L 3) (L 291) (L 99) (L 106) (L 220) (L 98)) (L 171) (L 99) (L 3) (L 186) (L 91) (L 98) (L 195) (L 90)) (L 155) (L 91) (L 3) (L 163) (L 83) (L 90) (L 259) (L 82)) (L 139) (L 83) (L 3) (L 147) (L 75) (L 82) (L 171) (L 74)) (L 123) (L 75) (L 3) (L 131) (L 67) (L 74) (L 203) (L 66)) (L 107) (L 67) (L 3) (L 115) (L 59) (L 66) (L 179) (L 58)) (L 91) (L 59) (L 3) (L 99) (L 51) (L 58) (L 235) (L 50)) (L 75) (L 51) (L 3) (L 83) (L 43) (L 50) (L 147) (L 42)) (L 59) (L 43) (L 3) (L 67) (L 35) (L 42) (L 91) (L 34)) (L 43) (L 34) (L 3) (L 83) (L 27) (L 83) (L 83) (L 26)) (L 59) (L 27) (L 3) (L 18) (L 11) (L 36) (L 52) (L 114)) (B (B (B 
      (B (B (B (B (B (B (B (B (L 958) (L 379) (L 107) (L 3) (L 186) (L 194) (L 106) (L 99) (L 186)) (L 347) (L 99) (L 178) (L 186) (L 275) (L 98) (L 178) (L 19)) (L 251) (L 91) (L 3) (L 155) (L 243) (L 90) (L 83) (L 178)) (L 219) (L 83) (L 3) (L 139) (L 219) (L 82) (L 75) (L 170)) (L 195) (L 75) (L 3) (L 123) (L 195) (L 74) (L 67) (L 162)) (L 171) (L 67) (L 3) (L 107) (L 163) (L 66) (L 59) (L 154)) (L 227) (L 59) (L 3) (L 91) (L 147) (L 58) (L 51) (L 146)) (L 99) (L 51) (L 3) (L 75) (L 123) (L 50) (L 43) (L 138)) (L 99) (L 43) (L 3) (L 59) (L 99) (L 42) (L 50) (L 50)) (L 34) (L 51) (L 3) (L 131) (L 251) (L 43) (L 19) (L 34)) (L 19) (L 27) (L 3) (L 43) (L 35) (L 115) (L 27) (L 26)) (L 316) (L 316)) (B (B (B (B (L 767) (B (L 823) (L 50) (L 19) (L 3) (L 19) (L 11) (L 91) (L 51) (L 227)) (B (B (L 863) (L 251) (L 83) (L 3) (L 67) (L 251) (L 43) (L 99) (L 146)) (L 227) (L 138) (L 3) (L 10) (L 155) (L 10) (L 18) (L 227)) 
      (B (L 412) (L 19) (L 19) (L 3) (L 138) (L 11) (L 50) (L 11) (L 107)) (B (L 815) (L 91) (L 18) (L 3) (L 58) (L 58) (L 58) (L 58) (L 58)) (B (B (L 718) (L 43) (L 187) (L 3) (L 107) (L 27) (L 123) (L 51) (L 146)) (L 99) (L 18) (L 3) (L 27) (L 11) (L 35) (L 43) (L 138)) (B (L 549) (L 18) (L 139) (L 3) (L 227) (L 35) (L 27) (L 51) (L 18)) (B (B (B (B (L 959) (L 147) (L 299) (L 3) (L 299) (L 235) (L 171) (L 75) (L 162)) (L 187) (L 115) (L 3) (L 66) (L 91) (L 67) (L 51) (L 154)) (L 51) (L 75) (L 3) (L 43) (L 107) (L 51) (L 251) (L 146)) (L 67) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 146) (L 146) (L 50) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146))) (B (B (B (B (L 911) (L 187) (L 275) (L 3) (L 66) (L 43) (L 211) (L 67) (L 154)) (L 50) (L 75) (L 3) (L 115) (L 35) (L 50) (L 163) (L 146)) (L 227) (L 59) (L 3) (L 91) (L 27) (L 51) (L 58) (L 58)) (L 42) (L 19) (L 3) (L 19) (L 11) (L 75) (L 43) (L 203)) (B 
      (B (B (B (B (B (B (B (B (L 395) (L 387) (L 283) (L 3) (L 194) (L 395) (L 155) (L 202) (L 202)) (L 186) (L 172) (L 3) (L 195) (L 275) (L 139) (L 171) (L 19)) (L 348) (L 347) (L 3) (L 179) (L 235) (L 123) (L 178) (L 178)) (L 171) (L 140) (L 3) (L 155) (L 323) (L 107) (L 99) (L 170)) (L 147) (L 155) (L 3) (L 211) (L 171) (L 115) (L 131) (L 162)) (L 99) (L 66) (L 3) (L 131) (L 275) (L 275) (L 275) (L 154)) (L 251) (L 147) (L 3) (L 163) (L 251) (L 251) (L 75) (L 146)) (L 59) (L 51) (L 3) (L 83) (L 91) (L 171) (L 227) (L 138)) (L 203) (L 130) (L 3) (L 10) (L 147) (L 10) (L 18) (L 75)) (L 598) (B (L 646) (L 75) (L 18) (L 3) (L 50) (L 50) (L 50) (L 50) (L 50)) (B (B (L 678) (L 227) (L 227) (L 3) (L 67) (L 27) (L 107) (L 83) (L 138)) (L 35) (L 18) (L 3) (L 27) (L 11) (L 83) (L 51) (L 130)) (B (L 517) (L 18) (L 43) (L 3) (L 67) (L 35) (L 27) (L 35) (L 18)) (B (B (B 
      (B (L 911) (L 115) (L 66) (L 3) (L 74) (L 74) (L 74) (L 74) (L 74)) (L 115) (L 123) (L 3) (L 139) (L 203) (L 139) (L 59) (L 146)) (L 227) (L 227) (L 3) (L 50) (L 67) (L 83) (L 75) (L 138)) (L 35) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 138) (L 138) (L 42) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138))) (B (B (B (B (L 863) (L 251) (L 115) (L 3) (L 107) (L 43) (L 147) (L 51) (L 146)) (L 227) (L 227) (L 3) (L 50) (L 35) (L 179) (L 43) (L 138)) (L 34) (L 203) (L 3) (L 139) (L 27) (L 34) (L 50) (L 50)) (L 34) (L 19) (L 3) (L 19) (L 11) (L 59) (L 43) (L 35)) (B (B (L 646) (L 195) (L 195) (L 3) (L 67) (L 195) (L 195) (L 155) (L 130)) (L 139) (L 122) (L 3) (L 10) (L 139) (L 10) (L 18) (L 75)) (B (L 485) (L 19) (L 19) (L 3) (L 122) (L 11) (L 26) (L 11) (L 171)) (B (B (B (L 686) (L 50) (L 115) (L 3) (L 115) (L 115) (L 59) (L 83) (L 34)) (L 43) (L 75) (L 3) (L 35) (L 179) (L 51) (L 27) (L 26)) (L 26) (L 18) (L 3) (L 42) (L 42) (L 42) (L 34) (L 42)) (B (B (B 
      (B (B (B (B (B (B (B (L 395) (L 171) (L 379) (L 194) (L 211) (L 91) (L 291) (L 202) (L 202)) (L 186) (L 363) (L 3) (L 204) (L 83) (L 204) (L 267) (L 19)) (L 139) (L 331) (L 3) (L 163) (L 75) (L 331) (L 178) (L 178)) (L 123) (L 307) (L 3) (L 147) (L 67) (L 307) (L 307) (L 170)) (L 107) (L 283) (L 3) (L 131) (L 59) (L 211) (L 171) (L 162)) (L 91) (L 163) (L 3) (L 115) (L 51) (L 259) (L 259) (L 154)) (L 75) (L 235) (L 3) (L 195) (L 43) (L 235) (L 235) (L 146)) (L 51) (L 211) (L 3) (L 99) (L 35) (L 91) (L 50) (L 138)) (L 83) (L 34) (L 42) (L 75) (L 27) (L 59) (L 139) (L 130)) (L 163) (L 18) (L 3) (L 171) (L 11) (L 51) (L 147) (L 26)) (B (B (B (B (B (B (B (B 
      (B (B (L 395) (L 186) (L 91) (L 194) (L 187) (L 324) (L 90) (L 202) (L 202)) (L 186) (L 83) (L 3) (L 187) (L 187) (L 82) (L 91) (L 19)) (L 156) (L 75) (L 3) (L 172) (L 171) (L 74) (L 178) (L 178)) (L 171) (L 67) (L 3) (L 155) (L 155) (L 66) (L 75) (L 170)) (L 147) (L 59) (L 3) (L 139) (L 139) (L 58) (L 67) (L 162)) (L 267) (L 51) (L 3) (L 163) (L 139) (L 50) (L 59) (L 154)) (L 243) (L 43) (L 3) (L 123) (L 123) (L 42) (L 66) (L 66)) (L 50) (L 35) (L 3) (L 59) (L 171) (L 34) (L 43) (L 138)) (L 195) (L 27) (L 3) (L 50) (L 50) (L 26) (L 50) (L 50)) (L 18) (L 171) (L 3) (L 139) (L 35) (L 59) (L 51) (L 18)) (B (L 251) (L 67) (L 18) (L 3) (L 122) (L 26) (L 131) (L 18) (L 130)) (L 340)) (B (L 340) (L 18) (L 27) (L 3) (L 155) (L 11) (L 115) (L 51) (L 18)) (B (B (B (B (B (B (B (B (B (B (B 
      (B (L 210) (L 210) (L 210) (L 210) (L 210) (L 210) (L 202) (L 210) (L 106)) (L 299) (L 283) (L 3) (L 202) (L 202) (L 202) (L 202) (L 98)) (L 186) (L 172) (L 3) (L 188) (L 178) (L 283) (L 99) (L 90)) (L 162) (L 162) (L 162) (L 162) (L 162) (L 162) (L 162) (L 82)) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146) (L 74)) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 66)) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 58)) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 50)) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 42)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 34)) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 34) (L 26)) (L 34) (L 34) (L 26) (L 10) (L 131) (L 10) (L 51) (L 26)) (B (B (B (L 783) (L 51) (L 107) (L 3) (L 59) (L 107) (L 107) (L 107) (L 130)) (L 83) (L 83) (L 3) (L 35) (L 34) (L 51) (L 83) (L 122)) (L 59) (L 59) (L 3) (L 114) (L 26) (L 27) (L 42) (L 42)) (B (L 122) (L 26) (L 42) (L 42) (L 42) (L 42) (L 18) (L 42) (L 42)) (B (L 340) (L 42) (L 42) (L 26) (L 42) (L 42) (L 18) (L 42) (L 26)) (B (B (B (B (L 823) (L 42) (L 90) (L 90) (L 90) (L 90) (L 90) (L 42) (L 90)) (L 34) (L 74) (L 74) (L 74) (L 74) (L 50) (L 34) (L 50)) (L 26) (L 58) (L 58) (L 58) (L 58) (L 58) (L 26) (L 58)) (L 42) (L 42) (L 18) (L 42) (L 42) (L 42) (L 42) (L 42)) (L 114) (L 114)) (B (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (B (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130)))) (B (B (B 
      (B (L 719) (L 719) (B (L 775) (L 68) (L 130) (L 3) (L 10) (L 51) (L 10) (L 18) (L 83)) (B (L 388) (L 19) (L 19) (L 3) (L 130) (L 50) (L 50) (L 50) (L 50)) (B (B (B (B (L 766) (L 212) (L 116) (L 3) (L 84) (L 404) (L 187) (L 51) (L 42)) (L 59) (L 195) (L 58) (L 59) (L 76) (L 28) (L 58) (L 34)) (L 51) (L 59) (L 3) (L 67) (L 195) (L 59) (L 27) (L 26)) (L 131) (L 18) (L 3) (L 52) (L 51) (L 27) (L 147) (L 27)) (L 598) (B (L 517) (L 18) (L 251) (L 3) (L 251) (L 35) (L 27) (L 51) (L 18)) (B (B (B (B (L 911) (L 227) (L 196) (L 74) (L 74) (L 74) (L 74) (L 83) (L 154)) (L 108) (L 83) (L 3) (L 171) (L 67) (L 115) (L 51) (L 146)) (L 164) (L 51) (L 3) (L 43) (L 163) (L 147) (L 275) (L 138)) (L 139) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138))) (L 671) (L 671) (L 671) (L 340) (L 340) (L 340) (B (B 
      (B (B (L 863) (L 211) (L 211) (L 3) (L 75) (L 67) (L 147) (L 171) (L 146)) (L 195) (L 164) (L 58) (L 58) (L 58) (L 58) (L 67) (L 138)) (L 116) (L 51) (L 3) (L 171) (L 155) (L 83) (L 43) (L 130)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130))) (B (B (B (B (L 815) (L 276) (L 99) (L 3) (L 140) (L 43) (L 60) (L 139) (L 138)) (L 324) (L 51) (L 3) (L 92) (L 35) (L 76) (L 139) (L 130)) (L 51) (L 244) (L 34) (L 131) (L 27) (L 35) (L 34) (L 122)) (L 68) (L 19) (L 3) (L 19) (L 11) (L 35) (L 27) (L 84)) (B (B (B (B (B (B (B (B 
      (B (B (B (B (L 1199) (L 308) (L 203) (L 3) (L 323) (L 123) (L 211) (L 307) (L 202)) (L 284) (L 188) (L 3) (L 194) (L 115) (L 379) (L 187) (L 19)) (L 284) (L 187) (L 3) (L 197) (L 107) (L 171) (L 21) (L 186)) (L 347) (L 243) (L 3) (L 164) (L 99) (L 155) (L 178) (L 19)) (L 324) (L 162) (L 3) (L 148) (L 91) (L 139) (L 179) (L 170)) (L 276) (L 307) (L 3) (L 132) (L 83) (L 123) (L 163) (L 162)) (L 324) (L 195) (L 3) (L 211) (L 75) (L 107) (L 155) (L 154)) (L 204) (L 180) (L 3) (L 195) (L 67) (L 91) (L 148) (L 146)) (L 180) (L 196) (L 3) (L 179) (L 59) (L 75) (L 67) (L 138)) (L 172) (L 83) (L 3) (L 163) (L 51) (L 100) (L 67) (L 130)) (L 155) (L 68) (L 3) (L 243) (L 67) (L 60) (L 67) (L 122)) (L 116) (L 114) (L 3) (L 10) (L 59) (L 10) (L 18) (L 27)) (B (B (B (B (B (B (B (B (B (B (B (L 387) (L 179) (L 194) (L 3) (L 267) (L 107) (L 267) (L 99) (L 19)) (L 163) (L 243) (L 3) (L 243) (L 99) (L 243) (L 186) (L 186)) (L 147) (L 219) (L 3) (L 219) (L 91) (L 219) (L 178) (L 19)) (L 131) (L 162) (L 3) (L 155) (L 83) (L 195) (L 75) (L 170)) (L 115) (L 171) (L 3) (L 139) (L 75) (L 187) (L 67) (L 162)) (L 99) (L 155) (L 3) (L 123) (L 67) (L 267) (L 59) (L 154)) (L 83) (L 123) (L 3) (L 107) (L 59) (L 243) (L 51) (L 146)) (L 67) (L 115) (L 3) (L 91) (L 51) (L 115) (L 43) (L 138)) (L 51) (L 91) (L 3) (L 171) (L 43) (L 59) (L 35) (L 130)) (L 139) (L 147) (L 3) (L 34) (L 171) (L 43) (L 59) (L 34)) (L 19) (L 19) (L 26) (L 114) (L 34) (L 34) (L 26) (L 34)) 
      (B (B (B (B (L 686) (L 99) (L 107) (L 3) (L 83) (L 59) (L 171) (L 211) (L 42)) (L 187) (L 51) (L 3) (L 67) (L 50) (L 50) (L 50) (L 34)) (L 68) (L 36) (L 3) (L 156) (L 51) (L 52) (L 27) (L 26)) (L 115) (L 18) (L 26) (L 51) (L 340) (L 76) (L 139) (L 109)) (B (B (B (B (B (B (B (B (B (B (L 741) (L 171) (L 195) (L 3) (L 213) (L 91) (L 100) (L 186) (L 19)) (L 155) (L 170) (L 3) (L 243) (L 83) (L 243) (L 178) (L 19)) (L 139) (L 162) (L 3) (L 219) (L 75) (L 219) (L 179) (L 170)) (L 123) (L 195) (L 3) (L 195) (L 67) (L 195) (L 163) (L 162)) (L 107) (L 155) (L 3) (L 147) (L 59) (L 147) (L 228) (L 154)) (L 91) (L 156) (L 3) (L 155) (L 51) (L 60) (L 123) (L 146)) (L 75) (L 123) (L 3) (L 123) (L 43) (L 123) (L 123) (L 138)) (L 59) (L 99) (L 3) (L 75) (L 35) (L 99) (L 99) (L 130)) (L 34) (L 117) (L 3) (L 108) (L 27) (L 34) (L 59) (L 122)) (L 140) (L 18) (L 3) (L 59) (L 11) (L 51) (L 27) (L 114)) (L 316) (L 316) (B (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 26))) 
      (B (B (L 566) (L 244) (L 35) (L 3) (L 35) (L 148) (L 139) (L 26) (L 114)) (L 27) (L 203) (L 18) (L 203) (L 11) (L 107) (L 123) (L 211)) (L 478) (B (L 623) (L 26) (L 26) (L 26) (L 26) (L 11) (L 124) (L 11) (L 203)) (B (L 211) (L 107) (L 212) (L 3) (L 18) (L 132) (L 115) (L 19) (L 27)) (L 195) (B (L 219) (L 35) (L 203) (L 3) (L 115) (L 26) (L 26) (L 43) (L 115)) (B (B (B (B (B (B (B (B (B (B 
      (B (B (L 773) (L 203) (L 106) (L 3) (L 194) (L 396) (L 203) (L 219) (L 19)) (L 100) (L 98) (L 3) (L 291) (L 291) (L 186) (L 363) (L 19)) (L 92) (L 90) (L 3) (L 261) (L 178) (L 259) (L 347) (L 19)) (L 155) (L 82) (L 162) (L 251) (L 331) (L 300) (L 162) (L 170)) (L 139) (L 74) (L 3) (L 235) (L 236) (L 155) (L 139) (L 162)) (L 123) (L 66) (L 3) (L 219) (L 228) (L 180) (L 123) (L 154)) (L 107) (L 58) (L 3) (L 203) (L 220) (L 155) (L 107) (L 146)) (L 91) (L 50) (L 3) (L 139) (L 164) (L 156) (L 91) (L 138)) (L 75) (L 42) (L 3) (L 123) (L 132) (L 123) (L 75) (L 130)) (L 59) (L 34) (L 3) (L 155) (L 180) (L 75) (L 59) (L 122)) (L 43) (L 26) (L 3) (L 59) (L 43) (L 108) (L 227) (L 34)) (L 18) (L 123) (L 3) (L 106) (L 115) (L 124) (L 11) (L 18)) (B (B (L 558) (L 19) (L 26) (L 3) (L 228) (L 340) (L 52) (L 60) (L 114)) (L 11) (L 27) (L 26) (L 26) (L 11) (L 51) (L 43) (L 51))) (B (B (L 623) (L 623) (B (L 340) (L 235) (L 114) (L 3) (L 10) (L 43) (L 10) (L 18) (L 35)) (L 211) (B (L 235) (L 115) (L 18) (L 34) (L 26) (L 100) (L 43) (L 100) (L 60)) (B (B (L 727) (L 132) (L 43) (L 34) (L 100) (L 27) (L 43) (L 34) (L 122)) (L 43) (L 18) (L 3) (L 92) (L 11) (L 26) (L 35) (L 114)) (B (L 340) (L 18) (L 51) (L 3) (L 67) (L 123) (L 115) (L 34) (L 18)) (B (L 566) (L 27) (L 18) (L 3) (L 114) (L 26) (L 51) (L 18) (L 122)) (B (L 122) (L 34) (L 34) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122))) (B (B (L 340) (L 59) (L 51) (L 3) (L 123) (L 27) (L 27) (L 19) (L 26)) (L 228) (L 203) (L 114) (L 18) (L 114) (L 114) (L 26) (L 26)) 
      (B (L 114) (L 114) (L 106) (L 18) (L 10) (L 123) (L 10) (L 68) (L 68)) (B (B (B (B (B (B (B (B (B (B (B (B (L 1151) (L 204) (L 107) (L 3) (L 195) (L 115) (L 106) (L 203) (L 19)) (L 178) (L 99) (L 3) (L 275) (L 107) (L 98) (L 371) (L 19)) (L 163) (L 91) (L 178) (L 243) (L 99) (L 90) (L 171) (L 19)) (L 147) (L 83) (L 3) (L 162) (L 91) (L 82) (L 219) (L 162)) (L 131) (L 75) (L 3) (L 195) (L 83) (L 74) (L 171) (L 162)) (L 115) (L 67) (L 3) (L 171) (L 75) (L 66) (L 163) (L 154)) (L 99) (L 59) (L 3) (L 116) (L 67) (L 58) (L 76) (L 146)) (L 83) (L 51) (L 3) (L 123) (L 59) (L 50) (L 123) (L 138)) (L 67) (L 43) (L 3) (L 99) (L 51) (L 42) (L 139) (L 130)) (L 51) (L 35) (L 3) (L 83) (L 43) (L 34) (L 67) (L 122)) (L 35) (L 27) (L 3) (L 147) (L 147) (L 26) (L 227) (L 114)) (L 52) (L 27) (L 3) (L 18) (L 11) (L 13) (L 11) (L 26)) (B (B (L 453) (L 42) (L 42) (L 34) (L 34) (L 42) (L 42) (L 42) (L 114)) (L 27) (L 35) (L 3) (L 19) (L 43) (L 139) (L 139) (L 139)) (L 575) (L 575) (L 292) (L 292)) 
      (B (L 292) (B (L 324) (L 18) (L 26) (L 26) (L 203) (L 11) (L 107) (L 27) (L 18)) (B (B (L 671) (L 43) (L 35) (L 3) (L 131) (L 34) (L 34) (L 35) (L 26)) (L 35) (L 106) (L 3) (L 10) (L 123) (L 10) (L 26) (L 211)) (B (B (B (L 606) (L 51) (L 52) (L 3) (L 171) (L 35) (L 155) (L 131) (L 122)) (L 35) (L 35) (L 3) (L 51) (L 27) (L 35) (L 227) (L 114)) (L 115) (L 12) (L 3) (L 106) (L 11) (L 51) (L 114) (L 114)) (B (L 114) (L 114) (L 114) (L 26) (L 114) (L 114) (L 18) (L 114) (L 114)) (B (B (B (B (B (B (B 
      (B (B (B (L 709) (L 90) (L 187) (L 3) (L 251) (L 171) (L 178) (L 99) (L 19)) (L 82) (L 227) (L 3) (L 227) (L 155) (L 91) (L 170) (L 19)) (L 74) (L 154) (L 3) (L 147) (L 139) (L 83) (L 83) (L 162)) (L 66) (L 139) (L 3) (L 131) (L 123) (L 75) (L 75) (L 154)) (L 58) (L 123) (L 3) (L 115) (L 107) (L 67) (L 67) (L 146)) (L 50) (L 107) (L 3) (L 99) (L 91) (L 59) (L 59) (L 138)) (L 42) (L 91) (L 3) (L 83) (L 75) (L 51) (L 51) (L 130)) (L 34) (L 179) (L 3) (L 67) (L 51) (L 43) (L 43) (L 122)) (L 26) (L 155) (L 34) (L 34) (L 155) (L 35) (L 35) (L 114)) (L 131) (L 124) (L 3) (L 115) (L 11) (L 18) (L 19) (L 106)) (L 195) (B (L 316) (L 139) (L 43) (L 3) (L 26) (L 51) (L 51) (L 11) (L 203)) (B (L 211) (L 11) (L 140) (L 3) (L 116) (L 11) (L 115) (L 19) (L 405))) (B (B (B (B (L 606) (L 606) (L 598) (L 606) (L 606) (L 606) (L 727) (L 727) (L 727)) (L 671) (L 671) (B (L 364) (L 19) (L 19) (L 3) (L 42) (L 11) (L 83) (L 11) (L 35)) (B (B (B (B (L 726) (L 107) (L 66) (L 3) (L 372) (L 75) (L 100) (L 51) (L 42)) (L 164) (L 131) (L 3) (L 187) (L 147) (L 67) (L 43) (L 34)) (L 83) (L 42) (L 3) (L 116) (L 108) (L 59) (L 27) (L 26)) (L 43) (L 18) (L 3) (L 212) (L 132) (L 27) (L 59) (L 27)) (B 
      (B (L 638) (L 91) (L 284) (L 3) (L 51) (L 27) (L 43) (L 51) (L 50)) (L 180) (L 18) (L 3) (L 27) (L 11) (L 59) (L 35) (L 42)) (B (L 485) (L 18) (L 235) (L 3) (L 43) (L 35) (L 27) (L 12) (L 18)) (B (B (L 767) (L 131) (L 91) (L 3) (L 147) (L 83) (L 99) (L 50) (L 50)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 130) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50))) (B (B (L 719) (L 163) (L 34) (L 3) (L 131) (L 27) (L 28) (L 19) (L 42)) (L 131) (L 19) (L 3) (L 19) (L 11) (L 35) (L 51) (L 36)) (B (B (B (B (B (B (B (B 
      (B (B (L 1103) (L 196) (L 195) (L 3) (L 300) (L 283) (L 171) (L 107) (L 106)) (L 275) (L 170) (L 3) (L 172) (L 187) (L 155) (L 99) (L 98)) (L 292) (L 243) (L 3) (L 172) (L 243) (L 139) (L 91) (L 90)) (L 211) (L 154) (L 3) (L 164) (L 244) (L 123) (L 83) (L 82)) (L 211) (L 291) (L 3) (L 148) (L 252) (L 107) (L 75) (L 74)) (L 204) (L 123) (L 3) (L 123) (L 228) (L 91) (L 67) (L 66)) (L 132) (L 68) (L 3) (L 108) (L 147) (L 75) (L 59) (L 58)) (L 131) (L 75) (L 3) (L 50) (L 99) (L 91) (L 59) (L 130)) (L 132) (L 43) (L 3) (L 243) (L 163) (L 36) (L 35) (L 42)) (L 36) (L 34) (L 3) (L 10) (L 51) (L 10) (L 18) (L 147)) (B (L 566) (L 19) (L 26) (L 3) (L 34) (L 11) (L 67) (L 11) (L 147)) (B (L 453) (L 115) (L 18) (L 3) (L 27) (L 92) (L 34) (L 43) (L 147)) (B (B (B (B (B (B (B (B (B (B (L 556) (L 171) (L 275) (L 3) (L 186) (L 91) (L 99) (L 194) (L 106)) (L 178) (L 251) (L 3) (L 180) (L 83) (L 91) (L 91) (L 98)) (L 139) (L 324) (L 3) (L 252) (L 75) (L 83) (L 83) (L 90)) (L 123) (L 154) (L 3) (L 171) (L 67) (L 75) (L 75) (L 82)) (L 107) (L 155) (L 3) (L 140) (L 59) (L 67) (L 67) (L 74)) (L 91) (L 260) (L 3) (L 124) (L 51) (L 59) (L 59) (L 66)) (L 75) (L 132) (L 3) (L 108) (L 43) (L 51) (L 51) (L 58)) (L 59) (L 212) (L 50) (L 92) (L 35) (L 43) (L 43) (L 130)) (L 35) (L 52) (L 3) (L 34) (L 27) (L 42) (L 35) (L 34)) (L 59) (L 18) (L 3) (L 51) (L 11) (L 27) (L 26) (L 34)) (B 
      (B (B (B (B (B (B (B (B (B (B (L 395) (L 315) (L 99) (L 186) (L 211) (L 211) (L 98) (L 186) (L 114)) (L 179) (L 91) (L 186) (L 187) (L 283) (L 90) (L 194) (L 106)) (L 178) (L 83) (L 3) (L 179) (L 179) (L 82) (L 99) (L 98)) (L 228) (L 75) (L 3) (L 260) (L 163) (L 74) (L 91) (L 90)) (L 299) (L 154) (L 3) (L 147) (L 147) (L 66) (L 83) (L 82)) (L 275) (L 59) (L 3) (L 131) (L 131) (L 58) (L 75) (L 74)) (L 195) (L 51) (L 3) (L 115) (L 115) (L 50) (L 67) (L 66)) (L 147) (L 43) (L 3) (L 171) (L 179) (L 42) (L 59) (L 58)) (L 131) (L 50) (L 3) (L 155) (L 59) (L 34) (L 83) (L 130)) (L 179) (L 27) (L 3) (L 131) (L 42) (L 26) (L 19) (L 122)) (L 18) (L 75) (L 26) (L 75) (L 35) (L 75) (L 75) (L 18)) (B (B (B (L 646) (L 99) (L 67) (L 3) (L 50) (L 123) (L 163) (L 58) (L 58)) (L 42) (L 75) (L 3) (L 75) (L 99) (L 59) (L 59) (L 34)) (L 51) (L 18) (L 34) (L 34) (L 26) (L 51) (L 18) (L 42)) (L 623)) (B (L 623) (L 123) (L 18) (L 34) (L 34) (L 34) (L 34) (L 18) (L 34)) (B (L 316) (L 26) (L 34) (L 34) (L 10) (L 43) (L 10) (L 19) (L 59)) 
      (B (B (B (B (B (B (B (B (B (L 838) (L 147) (L 82) (L 3) (L 219) (L 163) (L 179) (L 155) (L 82)) (L 131) (L 74) (L 3) (L 195) (L 147) (L 195) (L 139) (L 74)) (L 115) (L 66) (L 3) (L 171) (L 131) (L 171) (L 123) (L 66)) (L 99) (L 58) (L 3) (L 179) (L 115) (L 179) (L 107) (L 58)) (L 83) (L 50) (L 3) (L 123) (L 99) (L 123) (L 91) (L 50)) (L 67) (L 42) (L 3) (L 131) (L 83) (L 60) (L 75) (L 42)) (L 51) (L 34) (L 3) (L 107) (L 67) (L 107) (L 107) (L 34)) (L 83) (L 26) (L 3) (L 67) (L 35) (L 83) (L 83) (L 26)) (L 18) (L 211) (L 26) (L 106) (L 11) (L 13) (L 11) (L 18)) (L 478) (B (L 421) (L 43) (L 68) (L 3) (L 35) (L 26) (L 26) (L 18) (L 106)) (B (B (L 340) (L 75) (L 34) (L 26) (L 75) (L 43) (L 27) (L 19) (L 114)) (L 35) (L 203) (L 114) (L 114) (L 114) (L 26) (L 114) (L 114)) (B (L 623) (L 131) (L 123) (L 3) (L 106) (L 115) (L 43) (L 11) (L 203)) (B (B (L 453) (L 19) (L 67) (L 3) (L 51) (L 27) (L 43) (L 36) (L 114)) (L 11) (L 115) (L 3) (L 19) (L 11) (L 36) (L 131) (L 308))) 
      (B (B (L 518) (B (L 566) (L 60) (L 19) (L 3) (L 19) (L 11) (L 115) (L 12) (L 52)) (B (B (B (B (B (B (B (B (B (B (B (L 966) (L 219) (L 307) (L 3) (L 291) (L 115) (L 315) (L 187) (L 194)) (L 187) (L 452) (L 3) (L 180) (L 107) (L 171) (L 180) (L 19)) (L 187) (L 180) (L 178) (L 275) (L 99) (L 155) (L 452) (L 19)) (L 163) (L 243) (L 3) (L 162) (L 91) (L 170) (L 171) (L 162)) (L 315) (L 252) (L 3) (L 211) (L 83) (L 123) (L 235) (L 162)) (L 139) (L 147) (L 3) (L 156) (L 75) (L 107) (L 163) (L 154)) (L 147) (L 236) (L 3) (L 140) (L 67) (L 91) (L 196) (L 146)) (L 180) (L 163) (L 3) (L 100) (L 59) (L 67) (L 195) (L 138)) (L 91) (L 99) (L 50) (L 59) (L 51) (L 44) (L 21) (L 130)) (L 35) (L 92) (L 3) (L 243) (L 68) (L 59) (L 36) (L 122)) (L 324) (L 114) (L 3) (L 10) (L 131) (L 10) (L 18) (L 51)) (B (L 340) (L 19) (L 19) (L 3) (L 114) (L 11) (L 67) (L 11) (L 35)) 
      (B (B (B (B (L 686) (L 163) (L 252) (L 3) (L 124) (L 59) (L 163) (L 51) (L 42)) (L 50) (L 131) (L 3) (L 99) (L 51) (L 155) (L 43) (L 34)) (L 52) (L 52) (L 3) (L 155) (L 59) (L 42) (L 27) (L 26)) (L 115) (L 18) (L 3) (L 52) (L 60) (L 27) (L 35) (L 67)) (B (B (L 598) (L 59) (L 51) (L 3) (L 163) (L 42) (L 147) (L 131) (L 122)) (L 27) (L 18) (L 3) (L 27) (L 11) (L 51) (L 155) (L 114)) (B (L 453) (L 18) (L 51) (L 3) (L 43) (L 123) (L 27) (L 35) (L 18)) (B (B (B (B (L 815) (L 211) (L 131) (L 3) (L 75) (L 203) (L 67) (L 59) (L 138)) (L 99) (L 131) (L 50) (L 67) (L 244) (L 58) (L 58) (L 58)) (L 42) (L 171) (L 3) (L 75) (L 147) (L 171) (L 51) (L 122)) (L 59) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122))) (B (B (B 
      (B (L 767) (L 91) (L 156) (L 3) (L 68) (L 180) (L 179) (L 51) (L 130)) (L 124) (L 84) (L 3) (L 68) (L 60) (L 75) (L 43) (L 122)) (L 67) (L 51) (L 3) (L 123) (L 147) (L 34) (L 19) (L 114)) (L 36) (L 19) (L 3) (L 19) (L 11) (L 51) (L 12) (L 43)) (B (B (B (B (B (B (B (B (B (B (L 178) (L 178) (L 179) (L 3) (L 181) (L 452) (L 276) (L 171) (L 19)) (L 331) (L 172) (L 3) (L 348) (L 162) (L 170) (L 339) (L 19)) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146)) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130)) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114)) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98)) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66)) (L 50) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 50)) (L 34) (L 34) (L 34) (L 10) (L 34) (L 10) (L 18) (L 34)) (B (L 421) (L 43) (L 19) (L 3) (L 106) (L 11) (L 26) (L 11) (L 203)) (B (B (B (L 606) (L 67) (L 99) (L 3) (L 99) (L 67) (L 99) (L 99) (L 34)) (L 34) (L 75) (L 3) (L 35) (L 75) (L 75) (L 27) (L 26)) (L 107) (L 18) (L 3) (L 60) (L 26) (L 35) (L 108) (L 148)) (L 389) (L 389) (L 389) (L 389)) 
      (B (L 389) (L 389) (B (L 429) (L 123) (L 106) (L 3) (L 10) (L 123) (L 10) (L 35) (L 123)) (B (L 518) (L 123) (L 139) (L 3) (L 106) (L 11) (L 51) (L 26) (L 27)) (B (L 211) (L 19) (L 60) (L 3) (L 18) (L 60) (L 26) (L 19) (L 59)) (B (B (B (B (B (B (B (B (B (B (L 709) (L 179) (L 99) (L 3) (L 267) (L 91) (L 98) (L 204) (L 90)) (L 155) (L 91) (L 3) (L 170) (L 83) (L 90) (L 179) (L 82)) (L 139) (L 83) (L 3) (L 147) (L 75) (L 82) (L 235) (L 74)) (L 123) (L 75) (L 3) (L 131) (L 67) (L 74) (L 155) (L 66)) (L 107) (L 67) (L 3) (L 115) (L 59) (L 66) (L 163) (L 58)) (L 91) (L 59) (L 3) (L 99) (L 51) (L 58) (L 227) (L 50)) (L 75) (L 51) (L 3) (L 83) (L 43) (L 50) (L 203) (L 42)) (L 59) (L 43) (L 3) (L 67) (L 35) (L 42) (L 91) (L 34)) (L 43) (L 34) (L 3) (L 83) (L 27) (L 83) (L 83) (L 26)) (L 59) (L 27) (L 3) (L 18) (L 11) (L 36) (L 52) (L 106)) (B 
      (B (B (B (B (B (B (B (B (B (L 878) (L 347) (L 99) (L 3) (L 170) (L 178) (L 98) (L 91) (L 170)) (L 315) (L 91) (L 162) (L 170) (L 251) (L 90) (L 162) (L 19)) (L 227) (L 83) (L 3) (L 139) (L 219) (L 82) (L 75) (L 162)) (L 195) (L 75) (L 3) (L 123) (L 195) (L 74) (L 67) (L 154)) (L 147) (L 67) (L 3) (L 107) (L 171) (L 66) (L 59) (L 146)) (L 147) (L 59) (L 3) (L 91) (L 195) (L 58) (L 51) (L 138)) (L 99) (L 51) (L 3) (L 75) (L 123) (L 50) (L 43) (L 130)) (L 99) (L 43) (L 3) (L 59) (L 99) (L 42) (L 50) (L 50)) (L 34) (L 51) (L 3) (L 123) (L 235) (L 43) (L 19) (L 34)) (L 19) (L 27) (L 3) (L 43) (L 35) (L 107) (L 27) (L 26)) (L 292) (L 292)) (B (B (B (B (L 719) (B (L 775) (L 50) (L 19) (L 3) (L 19) (L 11) (L 91) (L 51) (L 219)) (B 
      (B (L 815) (L 243) (L 83) (L 3) (L 67) (L 243) (L 43) (L 99) (L 138)) (L 219) (L 130) (L 3) (L 10) (L 219) (L 10) (L 18) (L 219)) (B (L 388) (L 19) (L 19) (L 3) (L 130) (L 11) (L 50) (L 11) (L 107)) (B (L 767) (L 91) (L 18) (L 3) (L 58) (L 58) (L 58) (L 58) (L 58)) (B (B (L 678) (L 43) (L 131) (L 3) (L 107) (L 27) (L 123) (L 51) (L 138)) (L 99) (L 18) (L 3) (L 27) (L 11) (L 35) (L 43) (L 130)) (B (L 517) (L 18) (L 219) (L 3) (L 219) (L 35) (L 27) (L 51) (L 18)) (B (B (B (B (B (L 959) (L 155) (L 82) (L 3) (L 90) (L 90) (L 90) (L 90) (L 90)) (L 179) (L 147) (L 3) (L 156) (L 187) (L 179) (L 75) (L 154)) (L 267) (L 115) (L 3) (L 66) (L 91) (L 67) (L 51) (L 146)) (L 51) (L 75) (L 3) (L 43) (L 107) (L 51) (L 243) (L 138)) (L 67) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 138) (L 138) (L 50) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138))) (B (B (B 
      (B (L 863) (L 267) (L 267) (L 3) (L 66) (L 43) (L 203) (L 67) (L 146)) (L 50) (L 75) (L 3) (L 115) (L 35) (L 50) (L 131) (L 138)) (L 219) (L 59) (L 3) (L 91) (L 27) (L 51) (L 58) (L 58)) (L 42) (L 19) (L 3) (L 19) (L 11) (L 75) (L 43) (L 115)) (B (B (B (B (B (B (B (B (L 363) (L 355) (L 259) (L 3) (L 178) (L 195) (L 139) (L 186) (L 186)) (L 170) (L 156) (L 3) (L 227) (L 251) (L 123) (L 155) (L 19)) (L 156) (L 155) (L 3) (L 132) (L 211) (L 107) (L 162) (L 162)) (L 195) (L 147) (L 3) (L 219) (L 227) (L 115) (L 131) (L 154)) (L 99) (L 66) (L 3) (L 131) (L 187) (L 147) (L 267) (L 146)) (L 243) (L 155) (L 3) (L 243) (L 243) (L 139) (L 75) (L 138)) (L 59) (L 51) (L 3) (L 83) (L 91) (L 139) (L 219) (L 130)) (L 115) (L 122) (L 3) (L 10) (L 139) (L 10) (L 18) (L 75)) (L 558) (B (L 606) (L 75) (L 18) (L 3) (L 50) (L 50) (L 50) (L 50) (L 50)) (B (B (L 638) (L 219) (L 219) (L 3) (L 67) (L 27) (L 107) (L 83) (L 130)) (L 35) (L 18) (L 3) (L 27) (L 11) (L 83) (L 51) (L 122)) (B (L 485) (L 18) (L 43) (L 3) (L 67) (L 35) (L 27) (L 35) (L 18)) (B (B 
      (B (B (L 863) (L 115) (L 66) (L 3) (L 74) (L 74) (L 74) (L 74) (L 74)) (L 115) (L 123) (L 3) (L 203) (L 195) (L 147) (L 59) (L 138)) (L 139) (L 219) (L 3) (L 50) (L 67) (L 83) (L 75) (L 130)) (L 35) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 130) (L 130) (L 42) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130))) (B (B (B (B (L 815) (L 243) (L 115) (L 3) (L 107) (L 43) (L 243) (L 51) (L 138)) (L 219) (L 219) (L 3) (L 50) (L 35) (L 171) (L 43) (L 130)) (L 34) (L 195) (L 3) (L 115) (L 27) (L 34) (L 50) (L 50)) (L 34) (L 19) (L 3) (L 19) (L 11) (L 59) (L 43) (L 35)) (B (B (L 606) (L 115) (L 187) (L 3) (L 67) (L 187) (L 115) (L 123) (L 122)) (L 131) (L 114) (L 3) (L 10) (L 131) (L 10) (L 18) (L 75)) (B (L 453) (L 19) (L 19) (L 3) (L 114) (L 11) (L 26) (L 11) (L 163)) (B (B (B (L 646) (L 50) (L 115) (L 3) (L 115) (L 115) (L 59) (L 83) (L 34)) (L 43) (L 75) (L 3) (L 35) (L 171) (L 51) (L 27) (L 26)) (L 26) (L 18) (L 3) (L 42) (L 42) (L 42) (L 34) (L 42)) (B (B 
      (B (B (B (B (B (B (B (L 363) (L 155) (L 347) (L 178) (L 195) (L 83) (L 267) (L 186) (L 186)) (L 170) (L 331) (L 3) (L 188) (L 75) (L 188) (L 243) (L 19)) (L 123) (L 299) (L 3) (L 147) (L 67) (L 299) (L 162) (L 162)) (L 107) (L 155) (L 3) (L 131) (L 59) (L 275) (L 275) (L 154)) (L 91) (L 251) (L 3) (L 115) (L 51) (L 163) (L 147) (L 146)) (L 75) (L 227) (L 3) (L 187) (L 43) (L 227) (L 227) (L 138)) (L 51) (L 203) (L 3) (L 99) (L 35) (L 91) (L 50) (L 130)) (L 83) (L 34) (L 42) (L 75) (L 27) (L 59) (L 123) (L 122)) (L 155) (L 18) (L 3) (L 163) (L 11) (L 51) (L 139) (L 26)) (B (B (B (B (B (B (B (B 
      (B (L 363) (L 170) (L 83) (L 178) (L 171) (L 292) (L 82) (L 186) (L 186)) (L 170) (L 75) (L 3) (L 171) (L 171) (L 74) (L 83) (L 19)) (L 140) (L 67) (L 3) (L 156) (L 155) (L 66) (L 162) (L 162)) (L 195) (L 59) (L 3) (L 139) (L 139) (L 58) (L 67) (L 154)) (L 147) (L 51) (L 3) (L 203) (L 139) (L 50) (L 59) (L 146)) (L 139) (L 43) (L 3) (L 123) (L 123) (L 42) (L 66) (L 66)) (L 50) (L 35) (L 3) (L 59) (L 163) (L 34) (L 43) (L 130)) (L 115) (L 27) (L 3) (L 50) (L 50) (L 26) (L 50) (L 50)) (L 18) (L 163) (L 3) (L 131) (L 35) (L 59) (L 51) (L 18)) (B (L 235) (L 67) (L 18) (L 3) (L 114) (L 26) (L 123) (L 18) (L 122)) (L 316)) (B (L 316) (L 18) (L 27) (L 3) (L 147) (L 11) (L 107) (L 51) (L 18)) (B (B (B (B (B (B (B (B (B (B (B (L 194) (L 194) (L 194) (L 194) (L 194) (L 194) (L 186) (L 194) (L 98)) (L 275) (L 259) (L 3) (L 186) (L 186) (L 186) (L 186) (L 90)) (L 170) (L 156) (L 3) (L 172) (L 162) (L 259) (L 91) (L 82)) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146) (L 146) (L 74)) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 66)) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 58)) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 50)) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 42)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 34)) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 34) (L 26)) (L 34) (L 34) (L 26) (L 10) (L 123) (L 10) (L 51) (L 26)) (B 
      (B (B (L 735) (L 51) (L 107) (L 3) (L 59) (L 107) (L 107) (L 107) (L 122)) (L 83) (L 83) (L 3) (L 35) (L 34) (L 51) (L 83) (L 114)) (L 59) (L 59) (L 3) (L 106) (L 26) (L 27) (L 42) (L 42)) (B (L 114) (L 26) (L 42) (L 42) (L 42) (L 42) (L 18) (L 42) (L 42)) (B (L 316) (L 42) (L 42) (L 26) (L 42) (L 42) (L 18) (L 42) (L 26)) (B (B (B (B (L 775) (L 42) (L 90) (L 90) (L 90) (L 90) (L 90) (L 42) (L 90)) (L 34) (L 74) (L 74) (L 74) (L 74) (L 50) (L 34) (L 50)) (L 26) (L 58) (L 58) (L 58) (L 58) (L 58) (L 26) (L 58)) (L 42) (L 42) (L 18) (L 42) (L 42) (L 42) (L 42) (L 42)) (L 106) (L 106)) (B (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (B (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122)))) (B (B (B (B (L 671) (L 671) (B (L 727) (L 68) (L 122) (L 3) (L 10) (L 51) (L 10) (L 18) (L 83)) 
      (B (L 364) (L 19) (L 19) (L 3) (L 122) (L 50) (L 50) (L 50) (L 50)) (B (B (B (B (L 726) (L 139) (L 275) (L 3) (L 84) (L 340) (L 171) (L 51) (L 42)) (L 59) (L 187) (L 58) (L 59) (L 76) (L 163) (L 58) (L 34)) (L 51) (L 59) (L 3) (L 67) (L 187) (L 59) (L 27) (L 26)) (L 20) (L 18) (L 3) (L 52) (L 51) (L 27) (L 139) (L 27)) (L 558) (B (L 485) (L 18) (L 235) (L 3) (L 235) (L 35) (L 27) (L 51) (L 18)) (B (B (B (B (L 863) (L 219) (L 139) (L 74) (L 74) (L 74) (L 74) (L 83) (L 146)) (L 108) (L 83) (L 3) (L 195) (L 67) (L 115) (L 51) (L 138)) (L 163) (L 51) (L 3) (L 43) (L 147) (L 163) (L 131) (L 130)) (L 131) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130))) (L 623) (L 623) (L 623) (L 316) (L 316) (L 316) (B (B (B (B (L 815) (L 203) (L 131) (L 3) (L 75) (L 67) (L 211) (L 131) (L 138)) (L 187) (L 131) (L 58) (L 58) (L 58) (L 58) (L 67) (L 130)) (L 188) (L 51) (L 3) (L 139) (L 147) (L 83) (L 43) (L 122)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) 
      (B (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122))) (B (B (B (B (L 767) (L 124) (L 99) (L 3) (L 300) (L 43) (L 60) (L 139) (L 130)) (L 308) (L 51) (L 3) (L 92) (L 35) (L 76) (L 123) (L 122)) (L 51) (L 228) (L 34) (L 123) (L 27) (L 35) (L 34) (L 114)) (L 68) (L 19) (L 3) (L 19) (L 11) (L 35) (L 27) (L 84)) (B (B (B (B (B (B (B (B (B (B 
      (B (L 1103) (L 284) (L 187) (L 3) (L 299) (L 115) (L 195) (L 283) (L 186)) (L 260) (L 172) (L 3) (L 178) (L 107) (L 347) (L 171) (L 19)) (L 260) (L 171) (L 3) (L 181) (L 99) (L 155) (L 21) (L 170)) (L 315) (L 219) (L 3) (L 148) (L 91) (L 139) (L 162) (L 19)) (L 292) (L 146) (L 3) (L 132) (L 83) (L 123) (L 163) (L 154)) (L 212) (L 275) (L 3) (L 147) (L 75) (L 107) (L 156) (L 146)) (L 356) (L 171) (L 3) (L 187) (L 67) (L 91) (L 196) (L 138)) (L 131) (L 124) (L 3) (L 171) (L 59) (L 75) (L 67) (L 130)) (L 148) (L 83) (L 3) (L 155) (L 51) (L 100) (L 67) (L 122)) (L 147) (L 68) (L 3) (L 227) (L 67) (L 60) (L 67) (L 114)) (L 100) (L 106) (L 3) (L 10) (L 59) (L 10) (L 18) (L 27)) (B (B (B (B (B (B (B (B (B (B (L 355) (L 163) (L 178) (L 3) (L 243) (L 99) (L 243) (L 91) (L 19)) (L 147) (L 219) (L 3) (L 219) (L 91) (L 219) (L 170) (L 170)) (L 131) (L 195) (L 3) (L 195) (L 83) (L 195) (L 162) (L 19)) (L 115) (L 146) (L 3) (L 139) (L 75) (L 171) (L 67) (L 154)) (L 99) (L 163) (L 3) (L 123) (L 67) (L 155) (L 59) (L 146)) (L 83) (L 123) (L 3) (L 107) (L 59) (L 147) (L 51) (L 138)) (L 67) (L 115) (L 3) (L 91) (L 51) (L 115) (L 43) (L 130)) (L 51) (L 91) (L 3) (L 163) (L 43) (L 59) (L 35) (L 122)) (L 131) (L 139) (L 3) (L 34) (L 163) (L 43) (L 59) (L 34)) (L 19) (L 19) (L 26) (L 106) (L 34) (L 34) (L 26) (L 34)) (B (B (B (B (L 646) (L 99) (L 107) (L 3) (L 83) (L 59) (L 163) (L 203) (L 42)) (L 179) (L 51) (L 3) (L 67) (L 50) (L 50) (L 50) (L 34)) (L 68) (L 36) (L 3) (L 148) (L 51) (L 52) (L 27) (L 26)) (L 107) (L 18) (L 26) (L 51) (L 316) (L 76) (L 131) (L 125)) 
      (B (B (B (B (B (B (B (B (B (L 677) (L 155) (L 179) (L 3) (L 197) (L 83) (L 92) (L 170) (L 19)) (L 139) (L 154) (L 3) (L 219) (L 75) (L 219) (L 162) (L 19)) (L 123) (L 146) (L 3) (L 195) (L 67) (L 195) (L 163) (L 154)) (L 107) (L 171) (L 3) (L 171) (L 59) (L 171) (L 163) (L 146)) (L 91) (L 164) (L 3) (L 188) (L 51) (L 60) (L 123) (L 138)) (L 75) (L 172) (L 3) (L 140) (L 43) (L 52) (L 21) (L 130)) (L 59) (L 99) (L 3) (L 75) (L 35) (L 99) (L 99) (L 122)) (L 34) (L 132) (L 3) (L 164) (L 27) (L 34) (L 59) (L 114)) (L 100) (L 18) (L 3) (L 59) (L 11) (L 51) (L 27) (L 106)) (L 292) (L 292) (B (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 26))) (B (B (L 526) (L 100) (L 35) (L 3) (L 35) (L 140) (L 131) (L 26) (L 106)) (L 27) (L 187) (L 18) (L 187) (L 11) (L 99) (L 115) (L 195)) (L 438) (B (L 575) (L 26) (L 26) (L 26) (L 26) (L 11) (L 116) (L 11) (L 187)) (B (L 195) (L 99) (L 196) (L 3) (L 18) (L 124) (L 107) (L 19) (L 27)) (L 179) (B (L 203) (L 35) (L 187) (L 3) (L 107) (L 26) (L 26) (L 43) (L 107)) 
      (B (B (B (B (B (B (B (B (B (B (B (L 709) (L 187) (L 98) (L 3) (L 178) (L 364) (L 187) (L 203) (L 19)) (L 92) (L 90) (L 3) (L 267) (L 267) (L 170) (L 331) (L 19)) (L 84) (L 82) (L 3) (L 237) (L 162) (L 235) (L 315) (L 19)) (L 139) (L 74) (L 146) (L 227) (L 299) (L 268) (L 146) (L 154)) (L 123) (L 66) (L 3) (L 211) (L 212) (L 139) (L 123) (L 146)) (L 107) (L 58) (L 3) (L 195) (L 236) (L 196) (L 107) (L 138)) (L 91) (L 50) (L 3) (L 179) (L 164) (L 260) (L 91) (L 130)) (L 75) (L 42) (L 3) (L 163) (L 132) (L 108) (L 75) (L 122)) (L 59) (L 34) (L 3) (L 147) (L 172) (L 75) (L 59) (L 114)) (L 43) (L 26) (L 3) (L 59) (L 43) (L 220) (L 211) (L 34)) (L 18) (L 115) (L 3) (L 98) (L 107) (L 116) (L 11) (L 18)) (B (B (L 518) (L 19) (L 26) (L 3) (L 100) (L 316) (L 52) (L 60) (L 106)) (L 11) (L 27) (L 26) (L 26) (L 11) (L 51) (L 43) (L 51))) (B (B (L 575) (L 575) 
      (B (L 316) (L 219) (L 106) (L 3) (L 10) (L 43) (L 10) (L 18) (L 35)) (L 195) (B (L 219) (L 107) (L 18) (L 34) (L 26) (L 100) (L 43) (L 172) (L 60)) (B (B (L 679) (L 164) (L 43) (L 34) (L 100) (L 27) (L 43) (L 34) (L 114)) (L 43) (L 18) (L 3) (L 92) (L 11) (L 26) (L 35) (L 106)) (B (L 316) (L 18) (L 51) (L 3) (L 67) (L 115) (L 107) (L 34) (L 18)) (B (L 526) (L 27) (L 18) (L 3) (L 106) (L 26) (L 51) (L 18) (L 114)) (B (L 114) (L 34) (L 34) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114))) (B (B (L 316) (L 59) (L 51) (L 3) (L 115) (L 27) (L 27) (L 19) (L 26)) (L 212) (L 187) (L 106) (L 18) (L 106) (L 106) (L 26) (L 26)) (B (L 106) (L 106) (L 98) (L 18) (L 10) (L 115) (L 10) (L 68) (L 68)) (B (B (B (B (B 
      (B (B (B (B (B (B (L 1055) (L 188) (L 99) (L 3) (L 179) (L 107) (L 98) (L 187) (L 19)) (L 162) (L 91) (L 3) (L 251) (L 99) (L 90) (L 339) (L 19)) (L 147) (L 83) (L 162) (L 219) (L 91) (L 82) (L 155) (L 19)) (L 131) (L 75) (L 3) (L 146) (L 83) (L 74) (L 195) (L 146)) (L 115) (L 67) (L 3) (L 171) (L 75) (L 66) (L 155) (L 146)) (L 99) (L 59) (L 3) (L 116) (L 67) (L 58) (L 155) (L 138)) (L 83) (L 51) (L 3) (L 100) (L 59) (L 50) (L 68) (L 130)) (L 67) (L 43) (L 3) (L 99) (L 51) (L 42) (L 60) (L 122)) (L 51) (L 35) (L 3) (L 83) (L 43) (L 34) (L 67) (L 114)) (L 35) (L 27) (L 3) (L 139) (L 139) (L 26) (L 211) (L 106)) (L 52) (L 27) (L 3) (L 18) (L 11) (L 13) (L 11) (L 26)) (B (B (L 421) (L 42) (L 42) (L 34) (L 34) (L 42) (L 42) (L 42) (L 106)) (L 27) (L 35) (L 3) (L 19) (L 43) (L 131) (L 131) (L 131)) (L 527) (L 527) (L 268) (L 268)) (B (L 268) (B (L 300) (L 18) (L 26) (L 26) (L 187) (L 11) (L 99) (L 27) (L 18)) (B (B (L 623) (L 43) (L 35) (L 3) (L 123) (L 34) (L 34) (L 35) (L 26)) (L 35) (L 98) (L 3) (L 10) (L 115) (L 10) (L 26) (L 195)) (B (B (B (L 566) (L 51) (L 52) (L 3) (L 163) (L 35) (L 147) (L 115) (L 114)) (L 35) (L 35) (L 3) (L 51) (L 27) (L 35) (L 211) (L 106)) (L 107) (L 12) (L 3) (L 98) (L 11) (L 51) (L 106) (L 106)) 
      (B (L 106) (L 106) (L 106) (L 26) (L 106) (L 106) (L 18) (L 106) (L 106)) (B (B (B (B (B (B (B (B (B (L 645) (L 82) (L 171) (L 3) (L 227) (L 155) (L 162) (L 91) (L 19)) (L 74) (L 203) (L 3) (L 203) (L 139) (L 83) (L 154) (L 19)) (L 66) (L 138) (L 3) (L 131) (L 123) (L 75) (L 75) (L 146)) (L 58) (L 123) (L 3) (L 115) (L 107) (L 67) (L 67) (L 138)) (L 50) (L 107) (L 3) (L 99) (L 91) (L 59) (L 59) (L 130)) (L 42) (L 91) (L 3) (L 83) (L 75) (L 51) (L 51) (L 122)) (L 34) (L 171) (L 3) (L 67) (L 51) (L 43) (L 43) (L 114)) (L 26) (L 147) (L 34) (L 34) (L 147) (L 35) (L 35) (L 106)) (L 123) (L 116) (L 3) (L 107) (L 11) (L 18) (L 19) (L 98)) (L 179) (B (L 292) (L 131) (L 43) (L 3) (L 26) (L 51) (L 51) (L 11) (L 187)) (B (L 195) (L 11) (L 132) (L 3) (L 108) (L 11) (L 107) (L 19) (L 373))) (B (B (B 
      (B (L 566) (L 566) (L 558) (L 566) (L 566) (L 566) (L 679) (L 679) (L 679)) (L 623) (L 623) (B (L 340) (L 19) (L 19) (L 3) (L 42) (L 11) (L 83) (L 11) (L 35)) (B (B (B (B (L 686) (L 107) (L 66) (L 3) (L 220) (L 75) (L 163) (L 51) (L 42)) (L 196) (L 100) (L 3) (L 179) (L 179) (L 67) (L 43) (L 34)) (L 83) (L 42) (L 3) (L 228) (L 108) (L 59) (L 27) (L 26)) (L 43) (L 18) (L 3) (L 116) (L 148) (L 27) (L 59) (L 27)) (B (B (L 598) (L 91) (L 180) (L 3) (L 51) (L 27) (L 43) (L 51) (L 50)) (L 124) (L 18) (L 3) (L 27) (L 11) (L 59) (L 35) (L 42)) (B (L 453) (L 18) (L 219) (L 3) (L 43) (L 35) (L 27) (L 12) (L 18)) (B (B (L 719) (L 163) (L 91) (L 3) (L 139) (L 83) (L 99) (L 50) (L 50)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 122) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50))) (B (B (L 671) (L 155) (L 34) (L 3) (L 123) (L 27) (L 28) (L 19) (L 42)) (L 123) (L 19) (L 3) (L 19) (L 11) (L 35) (L 51) (L 36)) (B 
      (B (B (B (B (B (B (B (B (L 1007) (L 180) (L 179) (L 3) (L 276) (L 259) (L 155) (L 99) (L 98)) (L 251) (L 154) (L 3) (L 156) (L 171) (L 139) (L 91) (L 90)) (L 260) (L 219) (L 3) (L 156) (L 219) (L 123) (L 83) (L 82)) (L 187) (L 138) (L 3) (L 172) (L 284) (L 107) (L 75) (L 74)) (L 187) (L 123) (L 3) (L 123) (L 147) (L 91) (L 67) (L 66)) (L 131) (L 68) (L 3) (L 123) (L 212) (L 75) (L 59) (L 58)) (L 163) (L 75) (L 3) (L 50) (L 99) (L 91) (L 59) (L 122)) (L 260) (L 43) (L 3) (L 227) (L 155) (L 36) (L 35) (L 42)) (L 36) (L 34) (L 3) (L 10) (L 51) (L 10) (L 18) (L 139)) (B (L 526) (L 19) (L 26) (L 3) (L 34) (L 11) (L 67) (L 11) (L 139)) (B (L 421) (L 107) (L 18) (L 3) (L 27) (L 92) (L 34) (L 43) (L 139)) (B (B (B (B (B 
      (B (B (B (B (L 508) (L 155) (L 251) (L 3) (L 170) (L 83) (L 91) (L 178) (L 98)) (L 162) (L 227) (L 3) (L 164) (L 75) (L 83) (L 83) (L 90)) (L 123) (L 244) (L 3) (L 372) (L 67) (L 75) (L 75) (L 82)) (L 107) (L 138) (L 3) (L 212) (L 59) (L 67) (L 67) (L 74)) (L 91) (L 259) (L 3) (L 124) (L 51) (L 59) (L 59) (L 66)) (L 75) (L 131) (L 3) (L 108) (L 43) (L 51) (L 51) (L 58)) (L 59) (L 131) (L 50) (L 92) (L 35) (L 43) (L 43) (L 122)) (L 35) (L 52) (L 3) (L 34) (L 27) (L 42) (L 35) (L 34)) (L 59) (L 18) (L 3) (L 51) (L 11) (L 27) (L 26) (L 34)) (B (B (B (B (B (B (B (B (B (B (L 363) (L 291) (L 91) (L 170) (L 195) (L 195) (L 90) (L 170) (L 106)) (L 163) (L 83) (L 170) (L 171) (L 259) (L 82) (L 178) (L 98)) (L 162) (L 75) (L 3) (L 163) (L 163) (L 74) (L 91) (L 90)) (L 204) (L 67) (L 3) (L 252) (L 147) (L 66) (L 83) (L 82)) (L 147) (L 138) (L 3) (L 131) (L 131) (L 58) (L 75) (L 74)) (L 243) (L 51) (L 3) (L 115) (L 115) (L 50) (L 67) (L 66)) (L 171) (L 43) (L 3) (L 147) (L 147) (L 42) (L 59) (L 58)) (L 155) (L 50) (L 3) (L 147) (L 59) (L 34) (L 83) (L 122)) (L 171) (L 27) (L 3) (L 123) (L 42) (L 26) (L 19) (L 114)) (L 18) (L 75) (L 26) (L 75) (L 35) (L 75) (L 75) (L 18)) (B 
      (B (B (L 606) (L 99) (L 67) (L 3) (L 50) (L 123) (L 155) (L 58) (L 58)) (L 42) (L 75) (L 3) (L 75) (L 99) (L 59) (L 59) (L 34)) (L 51) (L 18) (L 34) (L 34) (L 26) (L 51) (L 18) (L 42)) (L 575)) (B (L 575) (L 115) (L 18) (L 34) (L 34) (L 34) (L 34) (L 18) (L 34)) (B (L 292) (L 26) (L 34) (L 34) (L 10) (L 43) (L 10) (L 19) (L 59)) (B (B (B (B (B (B (B (B (L 758) (L 131) (L 74) (L 3) (L 195) (L 147) (L 163) (L 139) (L 74)) (L 115) (L 66) (L 3) (L 171) (L 131) (L 171) (L 123) (L 66)) (L 99) (L 58) (L 3) (L 124) (L 115) (L 76) (L 107) (L 58)) (L 83) (L 50) (L 3) (L 155) (L 99) (L 155) (L 91) (L 50)) (L 67) (L 42) (L 3) (L 115) (L 83) (L 115) (L 75) (L 42)) (L 51) (L 34) (L 3) (L 132) (L 67) (L 76) (L 115) (L 34)) (L 83) (L 26) (L 3) (L 67) (L 35) (L 83) (L 83) (L 26)) (L 18) (L 195) (L 26) (L 98) (L 11) (L 13) (L 11) (L 18)) (L 438) (B (L 389) (L 43) (L 68) (L 3) (L 35) (L 26) (L 26) (L 18) (L 98)) (B (B (L 316) (L 75) (L 34) (L 26) (L 75) (L 43) (L 27) (L 19) (L 106)) (L 35) (L 187) (L 106) (L 106) (L 106) (L 26) (L 106) (L 106)) 
      (B (L 575) (L 123) (L 115) (L 3) (L 98) (L 107) (L 43) (L 11) (L 187)) (B (B (L 421) (L 19) (L 67) (L 3) (L 51) (L 27) (L 43) (L 36) (L 106)) (L 11) (L 107) (L 3) (L 19) (L 11) (L 36) (L 123) (L 284))) (B (B (L 478) (B (L 526) (L 60) (L 19) (L 3) (L 19) (L 11) (L 107) (L 12) (L 52)) (B (B (B (B (B (B (B (B (B 
      (B (L 886) (L 203) (L 283) (L 3) (L 267) (L 107) (L 291) (L 171) (L 178)) (L 171) (L 292) (L 3) (L 164) (L 99) (L 155) (L 164) (L 19)) (L 171) (L 164) (L 162) (L 251) (L 91) (L 139) (L 196) (L 19)) (L 147) (L 219) (L 3) (L 146) (L 83) (L 154) (L 155) (L 146)) (L 283) (L 260) (L 3) (L 187) (L 75) (L 107) (L 211) (L 146)) (L 179) (L 172) (L 3) (L 147) (L 67) (L 91) (L 139) (L 138)) (L 189) (L 68) (L 3) (L 100) (L 59) (L 67) (L 131) (L 130)) (L 91) (L 99) (L 50) (L 59) (L 51) (L 115) (L 180) (L 122)) (L 35) (L 92) (L 3) (L 227) (L 68) (L 59) (L 36) (L 114)) (L 300) (L 106) (L 3) (L 10) (L 123) (L 10) (L 18) (L 51)) (B (L 316) (L 19) (L 19) (L 3) (L 106) (L 11) (L 67) (L 11) (L 35)) (B (B (B (B (L 646) (L 132) (L 131) (L 3) (L 132) (L 59) (L 92) (L 51) (L 42)) (L 50) (L 172) (L 3) (L 99) (L 51) (L 131) (L 43) (L 34)) (L 52) (L 52) (L 3) (L 147) (L 59) (L 42) (L 27) (L 26)) (L 107) (L 18) (L 3) (L 52) (L 60) (L 27) (L 35) (L 67)) (B (B (L 558) (L 59) (L 51) (L 3) (L 155) (L 42) (L 139) (L 123) (L 114)) (L 27) (L 18) (L 3) (L 27) (L 11) (L 51) (L 147) (L 106)) (B (L 421) (L 18) (L 51) (L 3) (L 43) (L 115) (L 27) (L 35) (L 18)) (B (B (B (B (L 767) (L 203) (L 155) (L 3) (L 75) (L 163) (L 67) (L 59) (L 130)) (L 99) (L 179) (L 50) (L 67) (L 236) (L 58) (L 58) (L 58)) (L 42) (L 163) (L 3) (L 75) (L 139) (L 163) (L 51) (L 114)) (L 59) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114))) (B 
      (B (B (B (L 719) (L 91) (L 123) (L 3) (L 68) (L 220) (L 131) (L 51) (L 122)) (L 252) (L 84) (L 3) (L 68) (L 60) (L 75) (L 43) (L 114)) (L 67) (L 51) (L 3) (L 115) (L 139) (L 34) (L 19) (L 106)) (L 36) (L 19) (L 3) (L 19) (L 11) (L 51) (L 12) (L 43)) (B (B (B (B (B (B (B (B (B (L 162) (L 162) (L 163) (L 3) (L 165) (L 412) (L 252) (L 155) (L 19)) (L 299) (L 156) (L 3) (L 316) (L 146) (L 154) (L 307) (L 19)) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130)) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114)) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98)) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66)) (L 50) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 50)) (L 34) (L 34) (L 34) (L 10) (L 34) (L 10) (L 18) (L 34)) (B (L 389) (L 43) (L 19) (L 3) (L 98) (L 11) (L 26) (L 11) (L 187)) (B (B 
      (B (L 566) (L 67) (L 99) (L 3) (L 99) (L 67) (L 99) (L 99) (L 34)) (L 34) (L 75) (L 3) (L 35) (L 75) (L 75) (L 27) (L 26)) (L 99) (L 18) (L 3) (L 60) (L 26) (L 35) (L 100) (L 140)) (L 357) (L 357) (L 357) (L 357)) (B (L 357) (L 357) (B (L 397) (L 115) (L 98) (L 3) (L 10) (L 115) (L 10) (L 35) (L 115)) (B (L 478) (L 115) (L 131) (L 3) (L 98) (L 11) (L 51) (L 26) (L 27)) (B (L 195) (L 19) (L 60) (L 3) (L 18) (L 60) (L 26) (L 19) (L 59)) (B (B (B (B (B (B (B (B (B (L 645) (L 163) (L 91) (L 3) (L 243) (L 83) (L 90) (L 188) (L 82)) (L 139) (L 83) (L 3) (L 154) (L 75) (L 82) (L 163) (L 74)) (L 123) (L 75) (L 3) (L 131) (L 67) (L 74) (L 211) (L 66)) (L 107) (L 67) (L 3) (L 115) (L 59) (L 66) (L 139) (L 58)) (L 91) (L 59) (L 3) (L 99) (L 51) (L 58) (L 155) (L 50)) (L 75) (L 51) (L 3) (L 83) (L 43) (L 50) (L 195) (L 42)) (L 59) (L 43) (L 3) (L 67) (L 35) (L 42) (L 91) (L 34)) (L 43) (L 34) (L 3) (L 83) (L 27) (L 83) (L 83) (L 26)) (L 59) (L 27) (L 3) (L 18) (L 11) (L 36) (L 52) (L 98)) (B 
      (B (B (B (B (B (B (B (B (L 798) (L 315) (L 91) (L 3) (L 154) (L 162) (L 90) (L 83) (L 154)) (L 283) (L 83) (L 146) (L 154) (L 227) (L 82) (L 146) (L 19)) (L 203) (L 75) (L 3) (L 123) (L 195) (L 74) (L 67) (L 146)) (L 171) (L 67) (L 3) (L 107) (L 171) (L 66) (L 59) (L 138)) (L 147) (L 59) (L 3) (L 91) (L 139) (L 58) (L 51) (L 130)) (L 99) (L 51) (L 3) (L 75) (L 123) (L 50) (L 43) (L 122)) (L 99) (L 43) (L 3) (L 59) (L 99) (L 42) (L 50) (L 50)) (L 34) (L 51) (L 3) (L 115) (L 219) (L 43) (L 19) (L 34)) (L 19) (L 27) (L 3) (L 43) (L 35) (L 99) (L 27) (L 26)) (L 268) (L 268)) (B (B (B (B (L 671) (B (L 727) (L 50) (L 19) (L 3) (L 19) (L 11) (L 91) (L 51) (L 211)) (B (B (L 767) (L 235) (L 83) (L 3) (L 67) (L 235) (L 43) (L 99) (L 130)) (L 211) (L 122) (L 3) (L 10) (L 211) (L 10) (L 18) (L 211)) 
      (B (L 364) (L 19) (L 19) (L 3) (L 122) (L 11) (L 50) (L 11) (L 107)) (B (L 719) (L 91) (L 18) (L 3) (L 58) (L 58) (L 58) (L 58) (L 58)) (B (B (L 638) (L 43) (L 171) (L 3) (L 107) (L 27) (L 195) (L 51) (L 130)) (L 99) (L 18) (L 3) (L 27) (L 11) (L 35) (L 43) (L 122)) (B (L 485) (L 18) (L 211) (L 3) (L 123) (L 35) (L 27) (L 51) (L 18)) (B (B (B (B (B (B (L 331) (L 179) (L 219) (L 3) (L 162) (L 331) (L 243) (L 170) (L 170)) (L 154) (L 82) (L 3) (L 90) (L 90) (L 90) (L 90) (L 90)) (L 148) (L 171) (L 3) (L 203) (L 211) (L 155) (L 146) (L 146)) (L 139) (L 115) (L 3) (L 66) (L 91) (L 67) (L 51) (L 138)) (L 51) (L 75) (L 3) (L 43) (L 107) (L 51) (L 235) (L 130)) (L 67) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 130) (L 130) (L 50) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130))) (B (B (B 
      (B (L 815) (L 187) (L 148) (L 3) (L 66) (L 43) (L 187) (L 67) (L 138)) (L 50) (L 75) (L 3) (L 115) (L 35) (L 50) (L 163) (L 130)) (L 139) (L 59) (L 3) (L 91) (L 27) (L 51) (L 58) (L 58)) (L 42) (L 19) (L 3) (L 19) (L 11) (L 75) (L 43) (L 187)) (B (B (B (B (B (B (B (L 331) (L 171) (L 235) (L 3) (L 162) (L 171) (L 123) (L 170) (L 170)) (L 154) (L 140) (L 3) (L 203) (L 171) (L 107) (L 99) (L 19)) (L 132) (L 283) (L 3) (L 116) (L 187) (L 115) (L 146) (L 146)) (L 99) (L 66) (L 3) (L 292) (L 147) (L 187) (L 163) (L 138)) (L 235) (L 235) (L 3) (L 131) (L 163) (L 123) (L 75) (L 130)) (L 59) (L 51) (L 3) (L 83) (L 91) (L 155) (L 211) (L 122)) (L 187) (L 114) (L 3) (L 10) (L 131) (L 10) (L 18) (L 75)) (L 518) (B (L 566) (L 75) (L 18) (L 3) (L 50) (L 50) (L 50) (L 50) (L 50)) (B (B (L 598) (L 139) (L 115) (L 3) (L 67) (L 27) (L 107) (L 83) (L 122)) (L 35) (L 18) (L 3) (L 27) (L 11) (L 83) (L 51) (L 114)) (B (L 453) (L 18) (L 43) (L 3) (L 67) (L 35) (L 27) (L 35) (L 18)) (B (B (B 
      (B (B (L 863) (L 171) (L 171) (L 3) (L 91) (L 155) (L 171) (L 146) (L 146)) (L 115) (L 66) (L 3) (L 74) (L 74) (L 74) (L 74) (L 74)) (L 115) (L 147) (L 3) (L 139) (L 155) (L 131) (L 59) (L 130)) (L 115) (L 211) (L 3) (L 50) (L 67) (L 83) (L 75) (L 122)) (L 35) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 122) (L 122) (L 42) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122))) (B (B (B (B (L 767) (L 163) (L 115) (L 3) (L 107) (L 43) (L 235) (L 51) (L 130)) (L 211) (L 115) (L 3) (L 50) (L 35) (L 123) (L 43) (L 122)) (L 34) (L 187) (L 3) (L 187) (L 27) (L 34) (L 50) (L 50)) (L 34) (L 19) (L 3) (L 19) (L 11) (L 59) (L 43) (L 35)) (B (B (L 566) (L 179) (L 179) (L 3) (L 67) (L 179) (L 179) (L 139) (L 114)) (L 123) (L 106) (L 3) (L 10) (L 123) (L 10) (L 18) (L 75)) (B (L 421) (L 19) (L 19) (L 3) (L 106) (L 11) (L 26) (L 11) (L 155)) (B (B (B (L 606) (L 50) (L 139) (L 3) (L 187) (L 115) (L 59) (L 83) (L 34)) (L 43) (L 75) (L 3) (L 35) (L 163) (L 51) (L 27) (L 26)) (L 26) (L 18) (L 3) (L 42) (L 42) (L 42) (L 34) (L 42)) (B (B 
      (B (B (B (B (B (B (L 331) (L 139) (L 315) (L 162) (L 179) (L 75) (L 243) (L 170) (L 170)) (L 154) (L 299) (L 3) (L 172) (L 67) (L 172) (L 171) (L 19)) (L 107) (L 267) (L 3) (L 131) (L 59) (L 155) (L 146) (L 146)) (L 91) (L 243) (L 3) (L 115) (L 51) (L 243) (L 147) (L 138)) (L 75) (L 139) (L 3) (L 179) (L 43) (L 163) (L 219) (L 130)) (L 51) (L 195) (L 3) (L 99) (L 35) (L 91) (L 50) (L 122)) (L 83) (L 34) (L 42) (L 75) (L 27) (L 59) (L 163) (L 114)) (L 147) (L 18) (L 3) (L 155) (L 11) (L 51) (L 131) (L 26)) (B (B (B (B (B (B (B (B (L 331) (L 154) (L 75) (L 162) (L 155) (L 292) (L 74) (L 170) (L 170)) (L 154) (L 67) (L 3) (L 155) (L 155) (L 66) (L 75) (L 19)) (L 124) (L 59) (L 3) (L 140) (L 139) (L 58) (L 146) (L 146)) (L 139) (L 51) (L 3) (L 195) (L 139) (L 50) (L 59) (L 138)) (L 227) (L 43) (L 3) (L 139) (L 123) (L 42) (L 66) (L 66)) (L 50) (L 35) (L 3) (L 59) (L 155) (L 34) (L 43) (L 122)) (L 179) (L 27) (L 3) (L 50) (L 50) (L 26) (L 50) (L 50)) (L 18) (L 155) (L 3) (L 123) (L 35) (L 59) (L 51) (L 18)) (B (L 219) (L 67) (L 18) (L 3) (L 106) (L 26) (L 115) (L 18) (L 114)) (L 292)) 
      (B (L 292) (L 18) (L 27) (L 3) (L 139) (L 11) (L 99) (L 51) (L 18)) (B (B (B (B (B (B (B (B (B (B (L 178) (L 178) (L 178) (L 178) (L 178) (L 178) (L 170) (L 178) (L 90)) (L 251) (L 235) (L 3) (L 170) (L 170) (L 170) (L 170) (L 82)) (L 154) (L 140) (L 3) (L 156) (L 146) (L 235) (L 83) (L 74)) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 66)) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 58)) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 50)) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 42)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 34)) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 34) (L 26)) (L 34) (L 34) (L 26) (L 10) (L 115) (L 10) (L 51) (L 26)) (B (B (B (L 687) (L 51) (L 163) (L 3) (L 59) (L 107) (L 163) (L 148) (L 114)) (L 83) (L 83) (L 3) (L 35) (L 34) (L 51) (L 83) (L 106)) (L 59) (L 59) (L 3) (L 98) (L 26) (L 27) (L 42) (L 42)) (B (L 106) (L 26) (L 42) (L 42) (L 42) (L 42) (L 18) (L 42) (L 42)) 
      (B (L 292) (L 42) (L 42) (L 26) (L 42) (L 42) (L 18) (L 42) (L 26)) (B (B (B (B (L 727) (L 42) (L 90) (L 90) (L 90) (L 90) (L 90) (L 42) (L 90)) (L 34) (L 74) (L 74) (L 74) (L 74) (L 50) (L 34) (L 50)) (L 26) (L 58) (L 58) (L 58) (L 58) (L 58) (L 26) (L 58)) (L 42) (L 42) (L 18) (L 42) (L 42) (L 42) (L 42) (L 42)) (L 98) (L 98)) (B (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (B (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114)))) (B (B (B (B (L 623) (L 623) (B (L 679) (L 68) (L 114) (L 3) (L 10) (L 51) (L 10) (L 18) (L 83)) (B (L 340) (L 19) (L 19) (L 3) (L 114) (L 50) (L 50) (L 50) (L 50)) (B (B 
      (B (B (L 686) (L 195) (L 130) (L 3) (L 84) (L 372) (L 195) (L 51) (L 42)) (L 59) (L 179) (L 58) (L 59) (L 76) (L 147) (L 58) (L 34)) (L 51) (L 59) (L 3) (L 67) (L 147) (L 59) (L 27) (L 26)) (L 115) (L 18) (L 3) (L 52) (L 51) (L 27) (L 123) (L 27)) (L 518) (B (L 453) (L 18) (L 219) (L 3) (L 219) (L 35) (L 27) (L 51) (L 18)) (B (B (B (B (B (L 871) (L 139) (L 227) (L 3) (L 91) (L 83) (L 139) (L 146) (L 19)) (L 131) (L 130) (L 74) (L 74) (L 74) (L 74) (L 83) (L 138)) (L 108) (L 83) (L 3) (L 155) (L 67) (L 115) (L 51) (L 130)) (L 155) (L 51) (L 3) (L 43) (L 155) (L 164) (L 243) (L 122)) (L 139) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122))) (L 575) (L 575) (L 575) (L 292) (L 292) (L 292) (B (B (B (B (L 767) (L 195) (L 195) (L 3) (L 75) (L 67) (L 203) (L 187) (L 130)) (L 179) (L 148) (L 58) (L 58) (L 58) (L 58) (L 67) (L 122)) (L 156) (L 51) (L 3) (L 131) (L 139) (L 83) (L 43) (L 114)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114))) (B 
      (B (B (B (L 719) (L 196) (L 99) (L 3) (L 147) (L 43) (L 131) (L 123) (L 122)) (L 228) (L 51) (L 3) (L 92) (L 35) (L 76) (L 115) (L 114)) (L 51) (L 116) (L 34) (L 115) (L 27) (L 35) (L 34) (L 106)) (L 68) (L 19) (L 3) (L 19) (L 11) (L 35) (L 27) (L 84)) (B (B (B (B (B (B (B (B (B (B (L 1007) (L 260) (L 171) (L 3) (L 275) (L 107) (L 179) (L 259) (L 170)) (L 236) (L 156) (L 3) (L 162) (L 99) (L 315) (L 155) (L 19)) (L 236) (L 155) (L 3) (L 165) (L 91) (L 139) (L 21) (L 154)) (L 283) (L 195) (L 3) (L 132) (L 83) (L 123) (L 146) (L 19)) (L 260) (L 130) (L 3) (L 116) (L 75) (L 107) (L 164) (L 138)) (L 212) (L 243) (L 3) (L 100) (L 67) (L 91) (L 131) (L 130)) (L 172) (L 147) (L 3) (L 163) (L 59) (L 75) (L 67) (L 122)) (L 124) (L 83) (L 3) (L 147) (L 51) (L 100) (L 67) (L 114)) (L 139) (L 68) (L 3) (L 211) (L 67) (L 60) (L 67) (L 106)) (L 164) (L 98) (L 3) (L 10) (L 59) (L 10) (L 18) (L 27)) (B (B 
      (B (B (B (B (B (B (B (L 323) (L 147) (L 162) (L 3) (L 219) (L 91) (L 219) (L 83) (L 19)) (L 131) (L 195) (L 3) (L 195) (L 83) (L 195) (L 154) (L 154)) (L 115) (L 171) (L 3) (L 171) (L 75) (L 171) (L 146) (L 19)) (L 99) (L 130) (L 3) (L 123) (L 67) (L 163) (L 59) (L 138)) (L 83) (L 131) (L 3) (L 107) (L 59) (L 227) (L 51) (L 130)) (L 67) (L 123) (L 3) (L 91) (L 51) (L 203) (L 43) (L 122)) (L 51) (L 91) (L 3) (L 155) (L 43) (L 59) (L 35) (L 114)) (L 123) (L 131) (L 3) (L 34) (L 155) (L 43) (L 59) (L 34)) (L 19) (L 19) (L 26) (L 98) (L 34) (L 34) (L 26) (L 34)) (B (B (B (B (L 606) (L 99) (L 107) (L 3) (L 83) (L 59) (L 147) (L 195) (L 42)) (L 171) (L 51) (L 3) (L 67) (L 50) (L 50) (L 50) (L 34)) (L 68) (L 36) (L 3) (L 140) (L 51) (L 52) (L 27) (L 26)) (L 99) (L 18) (L 26) (L 51) (L 292) (L 76) (L 123) (L 109)) (B (B (B (B 
      (B (B (B (B (L 613) (L 139) (L 163) (L 3) (L 181) (L 75) (L 84) (L 154) (L 19)) (L 123) (L 138) (L 3) (L 195) (L 67) (L 195) (L 146) (L 19)) (L 107) (L 130) (L 3) (L 147) (L 59) (L 171) (L 171) (L 138)) (L 91) (L 131) (L 3) (L 147) (L 51) (L 60) (L 171) (L 130)) (L 75) (L 156) (L 3) (L 131) (L 43) (L 52) (L 196) (L 122)) (L 59) (L 99) (L 3) (L 75) (L 35) (L 99) (L 99) (L 114)) (L 34) (L 109) (L 3) (L 100) (L 27) (L 34) (L 59) (L 106)) (L 124) (L 18) (L 3) (L 59) (L 11) (L 51) (L 27) (L 98)) (L 268) (L 268) (B (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 26))) (B (B (L 486) (L 212) (L 35) (L 3) (L 35) (L 132) (L 123) (L 26) (L 98)) (L 27) (L 171) (L 18) (L 171) (L 11) (L 91) (L 107) (L 179)) (L 398) (B (L 527) (L 26) (L 26) (L 26) (L 26) (L 11) (L 108) (L 11) (L 171)) (B (L 179) (L 91) (L 180) (L 3) (L 18) (L 116) (L 99) (L 19) (L 27)) (L 163) (B (L 187) (L 35) (L 171) (L 3) (L 99) (L 26) (L 26) (L 43) (L 99)) (B (B (B (B (B 
      (B (B (B (B (B (L 645) (L 171) (L 90) (L 3) (L 162) (L 332) (L 171) (L 187) (L 19)) (L 84) (L 82) (L 3) (L 243) (L 243) (L 154) (L 299) (L 19)) (L 76) (L 74) (L 3) (L 213) (L 146) (L 211) (L 283) (L 19)) (L 123) (L 66) (L 130) (L 203) (L 267) (L 236) (L 130) (L 138)) (L 107) (L 58) (L 3) (L 187) (L 188) (L 123) (L 107) (L 130)) (L 91) (L 50) (L 3) (L 171) (L 164) (L 131) (L 91) (L 122)) (L 75) (L 42) (L 3) (L 115) (L 188) (L 228) (L 75) (L 114)) (L 59) (L 34) (L 3) (L 99) (L 124) (L 75) (L 59) (L 106)) (L 43) (L 26) (L 3) (L 59) (L 43) (L 204) (L 195) (L 34)) (L 18) (L 107) (L 3) (L 90) (L 99) (L 108) (L 11) (L 18)) (B (B (L 478) (L 19) (L 26) (L 3) (L 180) (L 292) (L 52) (L 60) (L 98)) (L 11) (L 27) (L 26) (L 26) (L 11) (L 51) (L 43) (L 51))) (B (B (L 527) (L 527) (B (L 292) (L 203) (L 98) (L 3) (L 10) (L 43) (L 10) (L 18) (L 35)) (L 179) (B (L 203) (L 99) (L 18) (L 34) (L 26) (L 100) (L 43) (L 92) (L 60)) (B (B (L 631) (L 156) (L 43) (L 34) (L 108) (L 27) (L 43) (L 34) (L 106)) (L 43) (L 18) (L 3) (L 180) (L 11) (L 26) (L 35) (L 98)) (B (L 292) (L 18) (L 51) (L 3) (L 67) (L 107) (L 99) (L 34) (L 18)) (B (L 486) (L 27) (L 18) (L 3) (L 98) (L 26) (L 51) (L 18) (L 106)) 
      (B (L 106) (L 34) (L 34) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106))) (B (B (L 292) (L 59) (L 51) (L 3) (L 107) (L 27) (L 27) (L 19) (L 26)) (L 196) (L 171) (L 98) (L 18) (L 98) (L 98) (L 26) (L 26)) (B (L 98) (L 98) (L 90) (L 18) (L 10) (L 107) (L 10) (L 68) (L 68)) (B (B (B (B (B (B (B (B (B (B (L 959) (L 172) (L 91) (L 3) (L 163) (L 99) (L 90) (L 171) (L 19)) (L 146) (L 83) (L 3) (L 227) (L 91) (L 82) (L 307) (L 19)) (L 131) (L 75) (L 146) (L 195) (L 83) (L 74) (L 139) (L 19)) (L 115) (L 67) (L 3) (L 130) (L 75) (L 66) (L 171) (L 130)) (L 99) (L 59) (L 3) (L 147) (L 67) (L 58) (L 139) (L 130)) (L 83) (L 51) (L 3) (L 100) (L 59) (L 50) (L 155) (L 122)) (L 67) (L 43) (L 3) (L 99) (L 51) (L 42) (L 60) (L 114)) (L 51) (L 35) (L 3) (L 83) (L 43) (L 34) (L 67) (L 106)) (L 35) (L 27) (L 3) (L 131) (L 131) (L 26) (L 195) (L 98)) (L 52) (L 27) (L 3) (L 18) (L 11) (L 13) (L 11) (L 26)) (B 
      (B (L 389) (L 42) (L 42) (L 34) (L 34) (L 42) (L 42) (L 42) (L 98)) (L 27) (L 35) (L 3) (L 19) (L 43) (L 123) (L 123) (L 123)) (L 479) (L 479) (L 244) (L 244)) (B (L 244) (B (L 276) (L 18) (L 26) (L 26) (L 171) (L 11) (L 91) (L 27) (L 18)) (B (B (L 575) (L 43) (L 35) (L 3) (L 115) (L 34) (L 34) (L 35) (L 26)) (L 35) (L 90) (L 3) (L 10) (L 107) (L 10) (L 26) (L 179)) (B (B (B (L 526) (L 51) (L 52) (L 3) (L 99) (L 35) (L 99) (L 155) (L 106)) (L 35) (L 35) (L 3) (L 51) (L 27) (L 35) (L 195) (L 98)) (L 99) (L 12) (L 3) (L 90) (L 11) (L 51) (L 98) (L 98)) (B (L 98) (L 98) (L 98) (L 26) (L 98) (L 98) (L 18) (L 98) (L 98)) (B (B (B (B (B (B 
      (B (B (L 581) (L 74) (L 155) (L 3) (L 203) (L 139) (L 146) (L 83) (L 19)) (L 66) (L 179) (L 3) (L 179) (L 123) (L 75) (L 138) (L 19)) (L 58) (L 122) (L 3) (L 115) (L 107) (L 67) (L 67) (L 130)) (L 50) (L 107) (L 3) (L 99) (L 91) (L 59) (L 59) (L 122)) (L 42) (L 91) (L 3) (L 83) (L 75) (L 51) (L 51) (L 114)) (L 34) (L 163) (L 3) (L 67) (L 51) (L 43) (L 43) (L 106)) (L 26) (L 139) (L 34) (L 34) (L 139) (L 35) (L 35) (L 98)) (L 115) (L 108) (L 3) (L 99) (L 11) (L 18) (L 19) (L 90)) (L 163) (B (L 268) (L 123) (L 43) (L 3) (L 26) (L 51) (L 51) (L 11) (L 171)) (B (L 179) (L 11) (L 124) (L 3) (L 100) (L 11) (L 99) (L 19) (L 341))) (B (B (B (B (L 526) (L 526) (L 518) (L 526) (L 526) (L 526) (L 631) (L 631) (L 631)) (L 575) (L 575) (B (L 316) (L 19) (L 19) (L 3) (L 42) (L 11) (L 83) (L 11) (L 35)) (B (B (B (B (L 646) (L 107) (L 66) (L 3) (L 284) (L 75) (L 243) (L 51) (L 42)) (L 139) (L 123) (L 3) (L 163) (L 171) (L 67) (L 43) (L 34)) (L 83) (L 42) (L 3) (L 164) (L 123) (L 59) (L 27) (L 26)) (L 43) (L 18) (L 3) (L 69) (L 196) (L 27) (L 59) (L 27)) (B (B (L 558) (L 91) (L 115) (L 3) (L 51) (L 27) (L 43) (L 51) (L 50)) (L 107) (L 18) (L 3) (L 27) (L 11) (L 59) (L 35) (L 42)) 
      (B (L 421) (L 18) (L 203) (L 3) (L 43) (L 35) (L 27) (L 12) (L 18)) (B (B (L 671) (L 155) (L 91) (L 3) (L 171) (L 83) (L 99) (L 50) (L 50)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 114) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50))) (B (B (L 623) (L 107) (L 34) (L 3) (L 148) (L 27) (L 28) (L 19) (L 42)) (L 115) (L 19) (L 3) (L 19) (L 11) (L 35) (L 51) (L 36)) (B (B (B (B (B (B (B (B (L 911) (L 164) (L 163) (L 3) (L 252) (L 235) (L 139) (L 91) (L 90)) (L 227) (L 138) (L 3) (L 140) (L 155) (L 123) (L 83) (L 82)) (L 228) (L 195) (L 3) (L 140) (L 195) (L 107) (L 75) (L 74)) (L 163) (L 122) (L 3) (L 124) (L 260) (L 91) (L 67) (L 66)) (L 163) (L 115) (L 3) (L 108) (L 148) (L 75) (L 59) (L 58)) (L 155) (L 75) (L 3) (L 50) (L 99) (L 91) (L 59) (L 114)) (L 107) (L 43) (L 3) (L 211) (L 147) (L 36) (L 35) (L 42)) (L 36) (L 34) (L 3) (L 10) (L 51) (L 10) (L 18) (L 131)) (B (L 486) (L 19) (L 26) (L 3) (L 34) (L 11) (L 67) (L 11) (L 131)) 
      (B (L 389) (L 99) (L 18) (L 3) (L 27) (L 92) (L 34) (L 43) (L 131)) (B (B (B (B (B (B (B (B (L 460) (L 139) (L 227) (L 3) (L 154) (L 75) (L 83) (L 162) (L 90)) (L 146) (L 203) (L 3) (L 148) (L 67) (L 75) (L 75) (L 82)) (L 107) (L 260) (L 3) (L 212) (L 59) (L 67) (L 67) (L 74)) (L 91) (L 122) (L 3) (L 117) (L 51) (L 59) (L 59) (L 66)) (L 75) (L 227) (L 3) (L 108) (L 43) (L 51) (L 51) (L 58)) (L 59) (L 196) (L 50) (L 92) (L 35) (L 43) (L 43) (L 114)) (L 35) (L 52) (L 3) (L 34) (L 27) (L 42) (L 35) (L 34)) (L 59) (L 18) (L 3) (L 51) (L 11) (L 27) (L 26) (L 34)) (B (B (B (B (B (B 
      (B (B (B (L 331) (L 267) (L 83) (L 154) (L 179) (L 179) (L 82) (L 154) (L 98)) (L 147) (L 75) (L 154) (L 155) (L 235) (L 74) (L 162) (L 90)) (L 146) (L 67) (L 3) (L 147) (L 147) (L 66) (L 83) (L 82)) (L 180) (L 59) (L 3) (L 268) (L 131) (L 58) (L 75) (L 74)) (L 235) (L 122) (L 3) (L 115) (L 115) (L 50) (L 67) (L 66)) (L 211) (L 43) (L 3) (L 211) (L 163) (L 42) (L 59) (L 58)) (L 123) (L 50) (L 3) (L 163) (L 59) (L 34) (L 83) (L 114)) (L 107) (L 27) (L 3) (L 123) (L 42) (L 26) (L 19) (L 106)) (L 18) (L 75) (L 26) (L 75) (L 35) (L 75) (L 75) (L 18)) (B (B (B (L 566) (L 99) (L 67) (L 3) (L 50) (L 131) (L 147) (L 58) (L 58)) (L 42) (L 75) (L 3) (L 75) (L 99) (L 59) (L 59) (L 34)) (L 51) (L 18) (L 34) (L 34) (L 26) (L 51) (L 18) (L 42)) (L 527)) (B (L 527) (L 107) (L 18) (L 34) (L 34) (L 34) (L 34) (L 18) (L 34)) (B (L 268) (L 26) (L 34) (L 34) (L 10) (L 43) (L 10) (L 19) (L 59)) (B (B (B (B (B (B (B (L 678) (L 115) (L 66) (L 3) (L 171) (L 131) (L 147) (L 123) (L 66)) (L 99) (L 58) (L 3) (L 147) (L 115) (L 147) (L 107) (L 58)) (L 83) (L 50) (L 3) (L 108) (L 99) (L 68) (L 91) (L 50)) (L 67) (L 42) (L 3) (L 92) (L 83) (L 60) (L 75) (L 42)) (L 51) (L 34) (L 3) (L 107) (L 67) (L 76) (L 99) (L 34)) (L 83) (L 26) (L 3) (L 67) (L 35) (L 83) (L 83) (L 26)) (L 18) (L 179) (L 26) (L 90) (L 11) (L 13) (L 11) (L 18)) (L 398) 
      (B (L 357) (L 43) (L 68) (L 3) (L 35) (L 26) (L 26) (L 18) (L 90)) (B (B (L 292) (L 75) (L 34) (L 26) (L 75) (L 43) (L 27) (L 19) (L 98)) (L 35) (L 171) (L 98) (L 98) (L 98) (L 26) (L 98) (L 98)) (B (L 527) (L 115) (L 107) (L 3) (L 90) (L 99) (L 43) (L 11) (L 171)) (B (B (L 389) (L 19) (L 67) (L 3) (L 51) (L 27) (L 43) (L 36) (L 98)) (L 11) (L 99) (L 3) (L 19) (L 11) (L 36) (L 115) (L 260))) (B (B (L 438) (B (L 486) (L 60) (L 19) (L 3) (L 19) (L 11) (L 99) (L 12) (L 52)) (B (B (B (B (B (B 
      (B (B (B (L 806) (L 187) (L 259) (L 3) (L 243) (L 99) (L 267) (L 155) (L 162)) (L 155) (L 372) (L 3) (L 148) (L 91) (L 139) (L 148) (L 19)) (L 155) (L 148) (L 146) (L 227) (L 83) (L 123) (L 236) (L 19)) (L 131) (L 195) (L 3) (L 130) (L 75) (L 138) (L 139) (L 130)) (L 123) (L 131) (L 3) (L 163) (L 67) (L 91) (L 187) (L 130)) (L 123) (L 68) (L 3) (L 100) (L 59) (L 67) (L 179) (L 122)) (L 91) (L 99) (L 50) (L 59) (L 51) (L 44) (L 131) (L 114)) (L 35) (L 107) (L 3) (L 211) (L 68) (L 59) (L 36) (L 106)) (L 276) (L 98) (L 3) (L 10) (L 115) (L 10) (L 18) (L 51)) (B (L 292) (L 19) (L 19) (L 3) (L 98) (L 11) (L 67) (L 11) (L 35)) (B (B (B (B (L 606) (L 204) (L 140) (L 3) (L 212) (L 59) (L 115) (L 51) (L 42)) (L 50) (L 116) (L 3) (L 99) (L 51) (L 28) (L 43) (L 34)) (L 115) (L 107) (L 3) (L 115) (L 59) (L 42) (L 27) (L 26)) (L 99) (L 18) (L 3) (L 52) (L 60) (L 27) (L 35) (L 67)) (B (B (L 518) (L 59) (L 51) (L 3) (L 147) (L 42) (L 131) (L 148) (L 106)) (L 27) (L 18) (L 3) (L 27) (L 11) (L 51) (L 139) (L 98)) (B (L 389) (L 18) (L 51) (L 3) (L 43) (L 107) (L 27) (L 35) (L 18)) (B (B (B (B (L 719) (L 115) (L 187) (L 3) (L 75) (L 187) (L 67) (L 59) (L 122)) (L 99) (L 107) (L 50) (L 67) (L 139) (L 58) (L 58) (L 58)) (L 42) (L 107) (L 3) (L 75) (L 131) (L 115) (L 51) (L 106)) (L 59) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) 
      (B (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106))) (B (B (B (B (L 671) (L 91) (L 132) (L 3) (L 107) (L 156) (L 107) (L 51) (L 114)) (L 100) (L 84) (L 3) (L 68) (L 60) (L 75) (L 43) (L 106)) (L 67) (L 51) (L 3) (L 107) (L 131) (L 34) (L 19) (L 98)) (L 36) (L 19) (L 3) (L 19) (L 11) (L 51) (L 12) (L 43)) (B (B (B (B (B (B (B (B (L 146) (L 146) (L 147) (L 3) (L 149) (L 372) (L 228) (L 139) (L 19)) (L 267) (L 140) (L 3) (L 284) (L 130) (L 138) (L 275) (L 19)) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114)) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98)) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66)) (L 50) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 50)) (L 34) (L 34) (L 34) (L 10) (L 34) (L 10) (L 18) (L 34)) (B (L 357) (L 43) (L 19) (L 3) (L 90) (L 11) (L 26) (L 11) (L 171)) (B 
      (B (B (L 526) (L 67) (L 44) (L 3) (L 147) (L 67) (L 131) (L 76) (L 34)) (L 34) (L 75) (L 3) (L 35) (L 75) (L 75) (L 27) (L 26)) (L 91) (L 18) (L 3) (L 60) (L 26) (L 35) (L 365) (L 132)) (L 325) (L 325) (L 325) (L 325)) (B (L 325) (L 325) (B (L 365) (L 107) (L 90) (L 3) (L 10) (L 107) (L 10) (L 35) (L 107)) (B (L 438) (L 107) (L 123) (L 3) (L 90) (L 11) (L 51) (L 26) (L 27)) (B (L 179) (L 19) (L 60) (L 3) (L 18) (L 60) (L 26) (L 19) (L 59)) (B (B (B (B (B (B (B (B (L 581) (L 147) (L 83) (L 3) (L 219) (L 75) (L 82) (L 172) (L 74)) (L 123) (L 75) (L 3) (L 138) (L 67) (L 74) (L 147) (L 66)) (L 107) (L 67) (L 3) (L 115) (L 59) (L 66) (L 187) (L 58)) (L 91) (L 59) (L 3) (L 99) (L 51) (L 58) (L 139) (L 50)) (L 75) (L 51) (L 3) (L 83) (L 43) (L 50) (L 187) (L 42)) (L 59) (L 43) (L 3) (L 67) (L 35) (L 42) (L 91) (L 34)) (L 43) (L 34) (L 3) (L 83) (L 27) (L 83) (L 83) (L 26)) (L 59) (L 27) (L 3) (L 18) (L 11) (L 36) (L 52) (L 90)) (B 
      (B (B (B (B (B (B (B (L 718) (L 283) (L 83) (L 3) (L 138) (L 146) (L 82) (L 75) (L 138)) (L 251) (L 75) (L 130) (L 138) (L 203) (L 74) (L 130) (L 19)) (L 179) (L 67) (L 3) (L 107) (L 171) (L 66) (L 59) (L 130)) (L 123) (L 59) (L 3) (L 91) (L 147) (L 58) (L 51) (L 122)) (L 99) (L 51) (L 3) (L 75) (L 163) (L 50) (L 43) (L 114)) (L 155) (L 43) (L 3) (L 59) (L 99) (L 42) (L 50) (L 50)) (L 34) (L 51) (L 3) (L 107) (L 203) (L 43) (L 19) (L 34)) (L 19) (L 27) (L 3) (L 43) (L 35) (L 91) (L 27) (L 26)) (L 244) (L 244)) (B (B (B (B (L 623) (B (L 679) (L 50) (L 19) (L 3) (L 19) (L 11) (L 91) (L 51) (L 203)) (B (B (L 719) (L 115) (L 83) (L 3) (L 67) (L 227) (L 43) (L 99) (L 122)) (L 203) (L 114) (L 3) (L 10) (L 123) (L 10) (L 18) (L 107)) (B (L 340) (L 19) (L 19) (L 3) (L 114) (L 11) (L 50) (L 11) (L 171)) 
      (B (L 671) (L 91) (L 18) (L 3) (L 58) (L 58) (L 58) (L 58) (L 58)) (B (B (B (L 646) (L 123) (L 251) (L 3) (L 91) (L 35) (L 84) (L 130) (L 130)) (L 43) (L 68) (L 3) (L 107) (L 27) (L 187) (L 51) (L 122)) (L 99) (L 18) (L 3) (L 27) (L 11) (L 35) (L 43) (L 114)) (B (L 453) (L 18) (L 131) (L 3) (L 203) (L 35) (L 27) (L 51) (L 18)) (B (B (B (B (L 686) (L 138) (L 84) (L 3) (L 164) (L 147) (L 84) (L 75) (L 19)) (L 68) (L 115) (L 3) (L 66) (L 91) (L 67) (L 130) (L 130)) (L 51) (L 75) (L 3) (L 43) (L 107) (L 51) (L 243) (L 122)) (L 67) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 122) (L 122) (L 50) (L 122) (L 122) (L 122) (L 122) (L 122) (L 122))) (B (B (B (B (B 
      (B (L 299) (L 235) (L 235) (L 3) (L 146) (L 59) (L 219) (L 154) (L 154)) (L 138) (L 324) (L 3) (L 140) (L 51) (L 348) (L 147) (L 19)) (L 228) (L 155) (L 3) (L 66) (L 43) (L 131) (L 130) (L 130)) (L 50) (L 75) (L 3) (L 179) (L 35) (L 50) (L 131) (L 122)) (L 139) (L 59) (L 3) (L 91) (L 27) (L 51) (L 58) (L 58)) (L 42) (L 19) (L 3) (L 19) (L 11) (L 75) (L 43) (L 179)) (B (B (B (B (B (B (L 299) (L 291) (L 211) (L 3) (L 146) (L 299) (L 107) (L 154) (L 154)) (L 138) (L 140) (L 3) (L 179) (L 203) (L 115) (L 187) (L 19)) (L 99) (L 66) (L 3) (L 148) (L 163) (L 52) (L 130) (L 130)) (L 147) (L 163) (L 3) (L 172) (L 227) (L 44) (L 75) (L 122)) (L 59) (L 51) (L 3) (L 83) (L 91) (L 115) (L 107) (L 114)) (L 179) (L 106) (L 3) (L 10) (L 179) (L 10) (L 18) (L 75)) (L 478) (B (L 526) (L 75) (L 18) (L 3) (L 50) (L 50) (L 50) (L 50) (L 50)) (B (B (L 558) (L 203) (L 139) (L 3) (L 67) (L 27) (L 123) (L 83) (L 114)) (L 35) (L 18) (L 3) (L 27) (L 11) (L 83) (L 51) (L 106)) (B (L 421) (L 18) (L 43) (L 3) (L 67) (L 35) (L 27) (L 35) (L 18)) (B (B (B (B 
      (B (B (L 299) (L 163) (L 138) (L 3) (L 146) (L 171) (L 163) (L 154) (L 154)) (L 138) (L 195) (L 3) (L 91) (L 171) (L 131) (L 67) (L 19)) (L 115) (L 66) (L 3) (L 74) (L 74) (L 74) (L 74) (L 74)) (L 139) (L 115) (L 3) (L 123) (L 179) (L 139) (L 59) (L 122)) (L 203) (L 203) (L 3) (L 50) (L 67) (L 83) (L 75) (L 114)) (L 35) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 114) (L 114) (L 42) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114))) (B (B (B (B (L 719) (L 115) (L 123) (L 3) (L 107) (L 43) (L 115) (L 51) (L 122)) (L 139) (L 203) (L 3) (L 50) (L 35) (L 155) (L 43) (L 114)) (L 34) (L 179) (L 3) (L 179) (L 27) (L 34) (L 50) (L 50)) (L 34) (L 19) (L 3) (L 19) (L 11) (L 59) (L 43) (L 35)) (B (B (L 526) (L 99) (L 171) (L 3) (L 67) (L 171) (L 99) (L 131) (L 106)) (L 91) (L 98) (L 3) (L 10) (L 115) (L 10) (L 18) (L 75)) (B (L 389) (L 19) (L 19) (L 3) (L 98) (L 11) (L 26) (L 11) (L 91)) (B (B (B (L 566) (L 50) (L 179) (L 3) (L 179) (L 115) (L 59) (L 83) (L 34)) (L 43) (L 75) (L 3) (L 35) (L 155) (L 51) (L 27) (L 26)) (L 26) (L 18) (L 3) (L 42) (L 42) (L 42) (L 34) (L 42)) (B (B 
      (B (B (B (B (B (L 299) (L 123) (L 283) (L 146) (L 163) (L 67) (L 219) (L 154) (L 154)) (L 138) (L 267) (L 3) (L 156) (L 59) (L 156) (L 195) (L 19)) (L 91) (L 235) (L 3) (L 115) (L 51) (L 131) (L 130) (L 130)) (L 75) (L 211) (L 3) (L 171) (L 43) (L 139) (L 139) (L 122)) (L 51) (L 187) (L 3) (L 99) (L 35) (L 91) (L 50) (L 114)) (L 83) (L 34) (L 42) (L 75) (L 27) (L 59) (L 123) (L 106)) (L 91) (L 18) (L 3) (L 91) (L 11) (L 51) (L 99) (L 26)) (B (B (B (B (B (B (B (L 299) (L 138) (L 67) (L 146) (L 139) (L 171) (L 66) (L 154) (L 154)) (L 138) (L 59) (L 3) (L 139) (L 139) (L 58) (L 67) (L 19)) (L 123) (L 51) (L 3) (L 148) (L 147) (L 50) (L 130) (L 130)) (L 147) (L 43) (L 3) (L 171) (L 123) (L 42) (L 66) (L 66)) (L 50) (L 35) (L 3) (L 59) (L 139) (L 34) (L 43) (L 114)) (L 171) (L 27) (L 3) (L 50) (L 50) (L 26) (L 50) (L 50)) (L 18) (L 147) (L 3) (L 91) (L 35) (L 59) (L 51) (L 18)) (B (L 203) (L 67) (L 18) (L 3) (L 98) (L 26) (L 91) (L 18) (L 106)) (L 268)) (B (L 268) (L 18) (L 27) (L 3) (L 131) (L 11) (L 91) (L 51) (L 18)) (B 
      (B (B (B (B (B (B (B (B (L 162) (L 162) (L 162) (L 162) (L 162) (L 162) (L 154) (L 162) (L 82)) (L 227) (L 211) (L 3) (L 154) (L 154) (L 154) (L 154) (L 74)) (L 138) (L 124) (L 3) (L 140) (L 130) (L 211) (L 75) (L 66)) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 58)) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 50)) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 42)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 34)) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 34) (L 26)) (L 34) (L 34) (L 26) (L 10) (L 107) (L 10) (L 51) (L 26)) (B (B (B (L 639) (L 51) (L 155) (L 3) (L 59) (L 107) (L 155) (L 123) (L 106)) (L 83) (L 83) (L 3) (L 35) (L 34) (L 51) (L 83) (L 98)) (L 59) (L 59) (L 3) (L 90) (L 26) (L 27) (L 42) (L 42)) (B (L 98) (L 26) (L 42) (L 42) (L 42) (L 42) (L 18) (L 42) (L 42)) (B (L 268) (L 42) (L 42) (L 26) (L 42) (L 42) (L 18) (L 42) (L 26)) (B (B 
      (B (B (L 679) (L 42) (L 90) (L 90) (L 90) (L 90) (L 90) (L 42) (L 90)) (L 34) (L 74) (L 74) (L 74) (L 74) (L 50) (L 34) (L 50)) (L 26) (L 58) (L 58) (L 58) (L 58) (L 58) (L 26) (L 58)) (L 42) (L 42) (L 18) (L 42) (L 42) (L 42) (L 42) (L 42)) (L 90) (L 90)) (B (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (B (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106)))) (B (B (B (B (L 575) (L 575) (B (L 631) (L 68) (L 106) (L 3) (L 10) (L 51) (L 10) (L 18) (L 83)) (B (L 316) (L 19) (L 19) (L 3) (L 106) (L 50) (L 50) (L 50) (L 50)) (B (B (B (L 719) (L 59) (L 114) (L 58) (L 59) (L 76) (L 28) (L 58) (L 34)) (L 51) (L 59) (L 3) (L 67) (L 171) (L 59) (L 27) (L 26)) (L 107) (L 18) (L 3) (L 52) (L 51) (L 27) (L 196) (L 27)) (L 478) (B (L 421) (L 18) (L 123) (L 3) (L 203) (L 35) (L 27) (L 51) (L 18)) (B 
      (B (B (B (B (L 815) (L 227) (L 147) (L 3) (L 91) (L 83) (L 227) (L 171) (L 138)) (L 140) (L 252) (L 74) (L 74) (L 74) (L 74) (L 130) (L 19)) (L 108) (L 114) (L 3) (L 155) (L 67) (L 147) (L 51) (L 122)) (L 147) (L 51) (L 3) (L 43) (L 139) (L 115) (L 227) (L 114)) (L 115) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114))) (L 527) (L 527) (L 527) (L 268) (L 268) (L 268) (B (B (B (B (B (L 775) (L 219) (L 219) (L 3) (L 99) (L 75) (L 219) (L 130) (L 19)) (L 187) (L 114) (L 3) (L 75) (L 67) (L 123) (L 115) (L 122)) (L 171) (L 107) (L 58) (L 58) (L 58) (L 58) (L 67) (L 114)) (L 276) (L 51) (L 3) (L 147) (L 123) (L 83) (L 43) (L 106)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106))) (B (B (B (B (L 671) (L 108) (L 99) (L 3) (L 155) (L 43) (L 60) (L 92) (L 114)) (L 164) (L 51) (L 3) (L 123) (L 35) (L 76) (L 115) (L 106)) (L 51) (L 100) (L 34) (L 68) (L 27) (L 35) (L 34) (L 98)) (L 68) (L 19) (L 3) (L 19) (L 11) (L 35) (L 27) (L 108)) 
      (B (B (B (B (B (B (B (B (B (L 911) (L 236) (L 155) (L 3) (L 251) (L 99) (L 163) (L 235) (L 154)) (L 212) (L 140) (L 3) (L 146) (L 91) (L 283) (L 139) (L 19)) (L 212) (L 139) (L 3) (L 149) (L 83) (L 123) (L 21) (L 138)) (L 251) (L 171) (L 3) (L 116) (L 75) (L 107) (L 130) (L 19)) (L 180) (L 114) (L 3) (L 100) (L 67) (L 91) (L 123) (L 122)) (L 180) (L 211) (L 3) (L 84) (L 59) (L 75) (L 67) (L 114)) (L 107) (L 83) (L 3) (L 139) (L 51) (L 13) (L 67) (L 106)) (L 131) (L 68) (L 3) (L 195) (L 67) (L 60) (L 67) (L 98)) (L 156) (L 90) (L 3) (L 10) (L 59) (L 10) (L 18) (L 27)) (B (B (B (B (B (B 
      (B (B (L 291) (L 131) (L 146) (L 3) (L 195) (L 83) (L 195) (L 75) (L 19)) (L 115) (L 171) (L 3) (L 171) (L 75) (L 171) (L 138) (L 138)) (L 99) (L 147) (L 3) (L 147) (L 67) (L 147) (L 130) (L 19)) (L 83) (L 114) (L 3) (L 107) (L 59) (L 131) (L 51) (L 122)) (L 67) (L 195) (L 3) (L 91) (L 51) (L 123) (L 43) (L 114)) (L 51) (L 91) (L 3) (L 147) (L 43) (L 59) (L 35) (L 106)) (L 115) (L 123) (L 3) (L 34) (L 147) (L 43) (L 59) (L 34)) (L 19) (L 19) (L 26) (L 90) (L 34) (L 34) (L 26) (L 34)) (B (B (B (B (L 566) (L 99) (L 187) (L 3) (L 83) (L 59) (L 139) (L 147) (L 42)) (L 123) (L 51) (L 3) (L 67) (L 50) (L 50) (L 50) (L 34)) (L 68) (L 36) (L 3) (L 45) (L 51) (L 52) (L 27) (L 26)) (L 91) (L 18) (L 26) (L 51) (L 268) (L 76) (L 115) (L 164)) (B (B (B (B (B (B (B (L 549) (L 123) (L 147) (L 3) (L 228) (L 67) (L 76) (L 138) (L 19)) (L 107) (L 122) (L 3) (L 171) (L 59) (L 171) (L 130) (L 19)) (L 91) (L 114) (L 3) (L 147) (L 51) (L 131) (L 139) (L 122)) (L 75) (L 211) (L 3) (L 140) (L 43) (L 52) (L 147) (L 114)) (L 59) (L 140) (L 3) (L 75) (L 35) (L 44) (L 204) (L 106)) (L 34) (L 100) (L 3) (L 108) (L 27) (L 34) (L 59) (L 98)) (L 116) (L 18) (L 3) (L 59) (L 11) (L 51) (L 27) (L 90)) (L 244) (L 244) (B (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 26))) (B 
      (B (L 446) (L 196) (L 35) (L 3) (L 35) (L 124) (L 115) (L 26) (L 90)) (L 27) (L 155) (L 18) (L 155) (L 11) (L 83) (L 99) (L 163)) (L 358) (B (L 479) (L 26) (L 26) (L 26) (L 26) (L 11) (L 100) (L 11) (L 155)) (B (L 163) (L 83) (L 164) (L 3) (L 18) (L 108) (L 91) (L 19) (L 27)) (L 147) (B (L 171) (L 35) (L 155) (L 3) (L 91) (L 26) (L 26) (L 43) (L 91)) (B (B (B (B (B (B (B (B (B (L 581) (L 155) (L 82) (L 3) (L 146) (L 300) (L 155) (L 171) (L 19)) (L 76) (L 74) (L 3) (L 219) (L 219) (L 138) (L 267) (L 19)) (L 68) (L 66) (L 3) (L 189) (L 130) (L 187) (L 251) (L 19)) (L 107) (L 58) (L 114) (L 179) (L 235) (L 204) (L 114) (L 122)) (L 91) (L 50) (L 3) (L 163) (L 212) (L 107) (L 91) (L 114)) (L 75) (L 42) (L 3) (L 147) (L 132) (L 196) (L 75) (L 106)) (L 59) (L 34) (L 3) (L 131) (L 156) (L 75) (L 59) (L 98)) (L 43) (L 26) (L 3) (L 59) (L 43) (L 188) (L 179) (L 34)) (L 18) (L 99) (L 3) (L 82) (L 91) (L 76) (L 11) (L 18)) (B (B (L 438) (L 19) (L 26) (L 3) (L 164) (L 268) (L 52) (L 60) (L 90)) (L 11) (L 27) (L 26) (L 26) (L 11) (L 51) (L 43) (L 51))) 
      (B (B (L 479) (L 479) (B (L 268) (L 187) (L 90) (L 3) (L 10) (L 43) (L 10) (L 18) (L 35)) (L 163) (B (L 187) (L 91) (L 18) (L 34) (L 26) (L 100) (L 43) (L 156) (L 60)) (B (B (L 583) (L 132) (L 43) (L 34) (L 99) (L 27) (L 43) (L 34) (L 98)) (L 43) (L 18) (L 3) (L 108) (L 11) (L 26) (L 35) (L 90)) (B (L 268) (L 18) (L 51) (L 3) (L 67) (L 99) (L 91) (L 34) (L 18)) (B (L 446) (L 27) (L 18) (L 3) (L 90) (L 26) (L 51) (L 18) (L 98)) (B (L 98) (L 34) (L 34) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98))) (B (B (L 268) (L 59) (L 51) (L 3) (L 99) (L 27) (L 27) (L 19) (L 26)) (L 76) (L 155) (L 90) (L 18) (L 90) (L 90) (L 26) (L 26)) (B (L 90) (L 90) (L 82) (L 18) (L 10) (L 99) (L 10) (L 68) (L 68)) (B (B (B 
      (B (B (B (B (B (B (L 863) (L 156) (L 83) (L 3) (L 147) (L 91) (L 82) (L 155) (L 19)) (L 130) (L 75) (L 3) (L 203) (L 83) (L 74) (L 275) (L 19)) (L 115) (L 67) (L 130) (L 171) (L 75) (L 66) (L 123) (L 19)) (L 99) (L 59) (L 3) (L 114) (L 67) (L 58) (L 147) (L 114)) (L 83) (L 51) (L 3) (L 100) (L 59) (L 50) (L 131) (L 114)) (L 67) (L 43) (L 3) (L 84) (L 51) (L 42) (L 131) (L 106)) (L 51) (L 35) (L 3) (L 83) (L 43) (L 34) (L 67) (L 98)) (L 35) (L 27) (L 3) (L 123) (L 123) (L 26) (L 179) (L 90)) (L 52) (L 27) (L 3) (L 18) (L 11) (L 13) (L 11) (L 26)) (B (B (L 357) (L 42) (L 42) (L 34) (L 34) (L 42) (L 42) (L 42) (L 90)) (L 27) (L 35) (L 3) (L 19) (L 43) (L 115) (L 115) (L 115)) (L 431) (L 431) (L 220) (L 220)) (B (L 220) (B (L 252) (L 18) (L 26) (L 26) (L 155) (L 11) (L 83) (L 27) (L 18)) (B (B (L 527) (L 43) (L 35) (L 3) (L 107) (L 34) (L 34) (L 35) (L 26)) (L 35) (L 82) (L 3) (L 10) (L 99) (L 10) (L 26) (L 163)) (B (B (B (L 486) (L 51) (L 91) (L 3) (L 147) (L 35) (L 107) (L 91) (L 98)) (L 35) (L 35) (L 3) (L 51) (L 27) (L 35) (L 91) (L 90)) (L 91) (L 12) (L 3) (L 82) (L 11) (L 51) (L 90) (L 90)) 
      (B (L 90) (L 90) (L 90) (L 26) (L 90) (L 90) (L 18) (L 90) (L 90)) (B (B (B (B (B (B (B (L 517) (L 66) (L 139) (L 3) (L 179) (L 123) (L 130) (L 75) (L 19)) (L 58) (L 155) (L 3) (L 155) (L 107) (L 67) (L 122) (L 19)) (L 50) (L 106) (L 3) (L 99) (L 91) (L 59) (L 59) (L 114)) (L 42) (L 91) (L 3) (L 83) (L 75) (L 51) (L 51) (L 106)) (L 34) (L 99) (L 3) (L 67) (L 51) (L 43) (L 43) (L 98)) (L 26) (L 131) (L 34) (L 34) (L 131) (L 35) (L 35) (L 90)) (L 107) (L 100) (L 3) (L 91) (L 11) (L 18) (L 19) (L 82)) (L 147) (B (L 244) (L 115) (L 43) (L 3) (L 26) (L 51) (L 51) (L 11) (L 155)) (B (L 163) (L 11) (L 116) (L 3) (L 92) (L 11) (L 91) (L 19) (L 148))) (B (B (B (B (L 486) (L 486) (L 478) (L 486) (L 486) (L 486) (L 583) (L 583) (L 583)) (L 527) (L 527) (B (L 292) (L 19) (L 19) (L 3) (L 42) (L 11) (L 83) (L 11) (L 35)) 
      (B (B (B (L 671) (L 211) (L 106) (L 3) (L 188) (L 163) (L 67) (L 43) (L 34)) (L 83) (L 42) (L 3) (L 115) (L 108) (L 59) (L 27) (L 26)) (L 43) (L 18) (L 3) (L 99) (L 124) (L 27) (L 59) (L 27)) (B (B (L 518) (L 91) (L 195) (L 3) (L 51) (L 27) (L 43) (L 51) (L 50)) (L 124) (L 18) (L 3) (L 27) (L 11) (L 59) (L 35) (L 42)) (B (L 389) (L 18) (L 99) (L 3) (L 43) (L 35) (L 27) (L 12) (L 18)) (B (B (L 623) (L 99) (L 91) (L 3) (L 107) (L 83) (L 163) (L 50) (L 50)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 106) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50))) (B (B (L 575) (L 139) (L 34) (L 3) (L 91) (L 27) (L 91) (L 19) (L 42)) (L 107) (L 19) (L 3) (L 19) (L 11) (L 35) (L 51) (L 36)) (B (B (B (B 
      (B (L 719) (L 188) (L 171) (L 3) (L 148) (L 171) (L 91) (L 67) (L 66)) (L 107) (L 106) (L 3) (L 116) (L 132) (L 75) (L 59) (L 58)) (L 99) (L 75) (L 3) (L 50) (L 99) (L 91) (L 59) (L 106)) (L 92) (L 43) (L 3) (L 195) (L 139) (L 36) (L 35) (L 42)) (L 36) (L 34) (L 3) (L 10) (L 51) (L 10) (L 18) (L 123)) (B (L 446) (L 19) (L 26) (L 3) (L 34) (L 11) (L 67) (L 11) (L 123)) (B (L 357) (L 91) (L 18) (L 3) (L 27) (L 92) (L 34) (L 43) (L 123)) (B (B (B (B (B (B (B (L 412) (L 123) (L 203) (L 3) (L 138) (L 67) (L 75) (L 146) (L 82)) (L 130) (L 179) (L 3) (L 147) (L 59) (L 67) (L 67) (L 74)) (L 91) (L 180) (L 3) (L 164) (L 51) (L 59) (L 59) (L 66)) (L 75) (L 106) (L 3) (L 156) (L 43) (L 51) (L 51) (L 58)) (L 59) (L 107) (L 50) (L 92) (L 35) (L 43) (L 43) (L 106)) (L 35) (L 107) (L 3) (L 34) (L 27) (L 42) (L 35) (L 34)) (L 59) (L 18) (L 3) (L 51) (L 11) (L 27) (L 26) (L 34)) (B (B (B (B (B 
      (B (B (B (L 299) (L 243) (L 75) (L 138) (L 163) (L 163) (L 74) (L 138) (L 90)) (L 131) (L 67) (L 138) (L 139) (L 211) (L 66) (L 146) (L 82)) (L 130) (L 59) (L 3) (L 131) (L 131) (L 58) (L 75) (L 74)) (L 132) (L 51) (L 3) (L 84) (L 115) (L 50) (L 67) (L 66)) (L 203) (L 106) (L 3) (L 203) (L 203) (L 42) (L 59) (L 58)) (L 179) (L 50) (L 3) (L 99) (L 59) (L 34) (L 83) (L 106)) (L 155) (L 27) (L 3) (L 155) (L 42) (L 26) (L 19) (L 98)) (L 18) (L 75) (L 26) (L 75) (L 35) (L 75) (L 75) (L 18)) (B (B (B (L 526) (L 147) (L 67) (L 3) (L 50) (L 147) (L 171) (L 58) (L 58)) (L 42) (L 75) (L 3) (L 75) (L 99) (L 59) (L 59) (L 34)) (L 51) (L 18) (L 34) (L 34) (L 26) (L 51) (L 18) (L 42)) (L 479)) (B (L 479) (L 99) (L 18) (L 34) (L 34) (L 34) (L 34) (L 18) (L 34)) (B (L 244) (L 26) (L 34) (L 34) (L 10) (L 43) (L 10) (L 19) (L 59)) (B (B (B (B (B (B (L 598) (L 99) (L 58) (L 3) (L 147) (L 115) (L 131) (L 107) (L 58)) (L 83) (L 50) (L 3) (L 147) (L 99) (L 155) (L 91) (L 50)) (L 67) (L 42) (L 3) (L 115) (L 83) (L 60) (L 75) (L 42)) (L 51) (L 34) (L 3) (L 91) (L 67) (L 91) (L 115) (L 34)) (L 28) (L 26) (L 3) (L 67) (L 35) (L 156) (L 91) (L 26)) (L 18) (L 163) (L 26) (L 82) (L 11) (L 92) (L 11) (L 18)) (L 358) (B (L 325) (L 43) (L 68) (L 3) (L 35) (L 26) (L 26) (L 18) (L 82)) 
      (B (B (L 268) (L 75) (L 34) (L 26) (L 75) (L 43) (L 27) (L 19) (L 90)) (L 35) (L 155) (L 90) (L 90) (L 90) (L 26) (L 90) (L 90)) (B (L 479) (L 107) (L 99) (L 3) (L 82) (L 91) (L 43) (L 11) (L 155)) (B (B (L 357) (L 19) (L 67) (L 3) (L 51) (L 27) (L 43) (L 91) (L 90)) (L 11) (L 91) (L 3) (L 19) (L 11) (L 36) (L 107) (L 148))) (B (B (L 398) (B (L 446) (L 60) (L 19) (L 3) (L 19) (L 11) (L 179) (L 12) (L 52)) (B (B (B (B (B (B (B 
      (B (L 726) (L 171) (L 235) (L 3) (L 219) (L 91) (L 243) (L 139) (L 146)) (L 139) (L 332) (L 3) (L 132) (L 83) (L 123) (L 132) (L 19)) (L 139) (L 132) (L 130) (L 203) (L 75) (L 107) (L 100) (L 19)) (L 115) (L 123) (L 3) (L 114) (L 67) (L 122) (L 180) (L 114)) (L 219) (L 68) (L 3) (L 139) (L 59) (L 67) (L 163) (L 114)) (L 91) (L 155) (L 50) (L 59) (L 51) (L 44) (L 195) (L 106)) (L 35) (L 180) (L 3) (L 91) (L 68) (L 59) (L 36) (L 98)) (L 100) (L 90) (L 3) (L 10) (L 107) (L 10) (L 18) (L 51)) (B (L 268) (L 19) (L 19) (L 3) (L 90) (L 11) (L 67) (L 11) (L 35)) (B (B (B (B (L 566) (L 147) (L 147) (L 3) (L 116) (L 59) (L 92) (L 51) (L 42)) (L 50) (L 107) (L 3) (L 301) (L 51) (L 139) (L 43) (L 34)) (L 52) (L 52) (L 3) (L 99) (L 59) (L 42) (L 27) (L 26)) (L 20) (L 18) (L 3) (L 52) (L 60) (L 27) (L 35) (L 67)) (B (B (L 478) (L 59) (L 51) (L 3) (L 139) (L 42) (L 107) (L 196) (L 98)) (L 27) (L 18) (L 3) (L 27) (L 11) (L 51) (L 131) (L 90)) (B (L 357) (L 18) (L 51) (L 3) (L 43) (L 99) (L 27) (L 35) (L 18)) (B (B (B (B (B (B 
      (B (L 412) (L 147) (L 284) (L 3) (L 203) (L 219) (L 187) (L 83) (L 19)) (L 139) (L 130) (L 3) (L 115) (L 131) (L 123) (L 75) (L 19)) (L 211) (L 179) (L 3) (L 114) (L 115) (L 122) (L 67) (L 114)) (L 115) (L 123) (L 3) (L 75) (L 147) (L 67) (L 59) (L 114)) (L 163) (L 163) (L 50) (L 67) (L 236) (L 58) (L 58) (L 58)) (L 42) (L 107) (L 3) (L 75) (L 115) (L 147) (L 51) (L 98)) (L 59) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98))) (B (B (B (B (L 623) (L 91) (L 115) (L 3) (L 68) (L 204) (L 99) (L 51) (L 106)) (L 244) (L 99) (L 3) (L 115) (L 60) (L 75) (L 43) (L 98)) (L 67) (L 51) (L 3) (L 156) (L 123) (L 34) (L 19) (L 90)) (L 36) (L 19) (L 3) (L 19) (L 11) (L 51) (L 12) (L 43)) (B (B (B (B (B (B (B (L 130) (L 130) (L 131) (L 3) (L 133) (L 332) (L 204) (L 123) (L 19)) (L 235) (L 124) (L 3) (L 252) (L 114) (L 122) (L 243) (L 19)) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98)) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66)) (L 50) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 50)) (L 34) (L 34) (L 34) (L 10) (L 34) (L 10) (L 18) (L 34)) (B (L 325) (L 43) (L 19) (L 3) (L 82) (L 11) (L 26) (L 11) (L 155)) (B 
      (B (B (L 486) (L 67) (L 44) (L 3) (L 107) (L 67) (L 91) (L 123) (L 34)) (L 34) (L 75) (L 3) (L 35) (L 75) (L 75) (L 27) (L 26)) (L 83) (L 18) (L 3) (L 60) (L 26) (L 35) (L 93) (L 84)) (L 293) (L 293) (L 293) (L 293)) (B (L 293) (L 293) (B (L 333) (L 99) (L 82) (L 3) (L 10) (L 99) (L 10) (L 35) (L 99)) (B (L 398) (L 99) (L 115) (L 3) (L 82) (L 11) (L 51) (L 26) (L 27)) (B (L 163) (L 19) (L 60) (L 3) (L 18) (L 60) (L 26) (L 19) (L 59)) (B (B (B (B (B (B (B (L 517) (L 131) (L 75) (L 3) (L 195) (L 67) (L 74) (L 156) (L 66)) (L 107) (L 67) (L 3) (L 122) (L 59) (L 66) (L 131) (L 58)) (L 91) (L 59) (L 3) (L 99) (L 51) (L 58) (L 163) (L 50)) (L 75) (L 51) (L 3) (L 83) (L 43) (L 50) (L 131) (L 42)) (L 59) (L 43) (L 3) (L 67) (L 35) (L 42) (L 155) (L 34)) (L 43) (L 34) (L 3) (L 131) (L 27) (L 131) (L 99) (L 26)) (L 59) (L 27) (L 3) (L 18) (L 11) (L 36) (L 52) (L 82)) (B (B 
      (B (B (B (B (B (L 638) (L 251) (L 75) (L 3) (L 122) (L 130) (L 74) (L 67) (L 122)) (L 219) (L 67) (L 114) (L 122) (L 179) (L 66) (L 114) (L 19)) (L 155) (L 59) (L 3) (L 91) (L 147) (L 58) (L 51) (L 114)) (L 123) (L 51) (L 3) (L 75) (L 123) (L 50) (L 43) (L 106)) (L 91) (L 43) (L 3) (L 59) (L 99) (L 42) (L 50) (L 50)) (L 34) (L 51) (L 3) (L 68) (L 187) (L 43) (L 19) (L 34)) (L 19) (L 27) (L 3) (L 43) (L 35) (L 83) (L 27) (L 26)) (L 220) (L 220)) (B (B (B (B (L 575) (B (L 631) (L 50) (L 19) (L 3) (L 19) (L 11) (L 91) (L 51) (L 220)) (B (B (B (L 719) (L 122) (L 92) (L 3) (L 147) (L 179) (L 67) (L 91) (L 19)) (L 115) (L 83) (L 3) (L 67) (L 147) (L 43) (L 114) (L 114)) (L 123) (L 106) (L 3) (L 10) (L 195) (L 10) (L 18) (L 99)) (B (L 316) (L 19) (L 19) (L 3) (L 106) (L 11) (L 50) (L 11) (L 163)) (B (L 623) (L 91) (L 18) (L 3) (L 58) (L 58) (L 58) (L 58) (L 58)) 
      (B (B (B (L 719) (L 122) (L 276) (L 3) (L 91) (L 35) (L 84) (L 179) (L 19)) (L 43) (L 107) (L 3) (L 131) (L 27) (L 107) (L 114) (L 114)) (L 139) (L 18) (L 3) (L 27) (L 11) (L 35) (L 43) (L 106)) (B (L 421) (L 18) (L 99) (L 3) (L 107) (L 35) (L 27) (L 51) (L 18)) (B (B (B (L 719) (L 122) (L 179) (L 3) (L 66) (L 91) (L 67) (L 51) (L 19)) (L 51) (L 75) (L 3) (L 43) (L 107) (L 51) (L 114) (L 114)) (L 67) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 114) (L 114) (L 50) (L 114) (L 114) (L 114) (L 114) (L 114) (L 114))) (B (B (B (B (B (L 267) (L 259) (L 147) (L 3) (L 130) (L 51) (L 195) (L 138) (L 138)) (L 122) (L 123) (L 3) (L 66) (L 43) (L 187) (L 67) (L 19)) (L 50) (L 75) (L 3) (L 115) (L 35) (L 50) (L 114) (L 114)) (L 52) (L 59) (L 3) (L 91) (L 27) (L 51) (L 58) (L 58)) (L 42) (L 19) (L 3) (L 19) (L 11) (L 75) (L 43) (L 171)) (B (B 
      (B (B (B (L 267) (L 147) (L 123) (L 3) (L 130) (L 267) (L 115) (L 138) (L 138)) (L 122) (L 66) (L 3) (L 155) (L 252) (L 155) (L 163) (L 19)) (L 140) (L 219) (L 3) (L 115) (L 139) (L 44) (L 114) (L 114)) (L 59) (L 51) (L 3) (L 83) (L 91) (L 99) (L 99) (L 106)) (L 171) (L 98) (L 3) (L 10) (L 171) (L 10) (L 18) (L 75)) (L 438) (B (L 486) (L 75) (L 18) (L 3) (L 50) (L 50) (L 50) (L 50) (L 50)) (B (B (B (L 566) (L 172) (L 50) (L 58) (L 139) (L 35) (L 107) (L 114) (L 114)) (L 107) (L 123) (L 3) (L 67) (L 27) (L 139) (L 83) (L 106)) (L 35) (L 18) (L 3) (L 27) (L 11) (L 83) (L 51) (L 98)) (B (L 389) (L 18) (L 43) (L 3) (L 67) (L 35) (L 27) (L 35) (L 18)) (B (B (B (B (L 606) (L 122) (L 66) (L 3) (L 74) (L 74) (L 74) (L 74) (L 74)) (L 123) (L 131) (L 3) (L 179) (L 171) (L 163) (L 114) (L 114)) (L 115) (L 244) (L 3) (L 50) (L 67) (L 83) (L 75) (L 106)) (L 35) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 106) (L 106) (L 42) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106))) (B (B 
      (B (B (B (B (L 267) (L 243) (L 122) (L 3) (L 130) (L 59) (L 243) (L 138) (L 138)) (L 122) (L 116) (L 3) (L 123) (L 51) (L 171) (L 59) (L 19)) (L 115) (L 139) (L 3) (L 84) (L 43) (L 107) (L 114) (L 114)) (L 123) (L 107) (L 3) (L 50) (L 35) (L 147) (L 43) (L 106)) (L 34) (L 91) (L 3) (L 171) (L 27) (L 34) (L 50) (L 50)) (L 34) (L 19) (L 3) (L 19) (L 11) (L 59) (L 43) (L 35)) (B (B (L 486) (L 99) (L 163) (L 3) (L 67) (L 163) (L 163) (L 163) (L 98)) (L 107) (L 90) (L 3) (L 10) (L 107) (L 10) (L 18) (L 75)) (B (L 357) (L 19) (L 19) (L 3) (L 90) (L 11) (L 26) (L 11) (L 139)) (B (B (B (L 526) (L 50) (L 107) (L 3) (L 139) (L 171) (L 59) (L 83) (L 34)) (L 43) (L 75) (L 3) (L 35) (L 123) (L 51) (L 27) (L 26)) (L 26) (L 18) (L 3) (L 42) (L 42) (L 42) (L 34) (L 42)) (B (B (B (B (L 671) (L 75) (L 203) (L 3) (L 203) (L 43) (L 203) (L 114) (L 114)) (L 51) (L 115) (L 3) (L 147) (L 35) (L 91) (L 50) (L 106)) (L 83) (L 34) (L 42) (L 75) (L 27) (L 59) (L 147) (L 98)) (L 131) (L 18) (L 3) (L 139) (L 11) (L 51) (L 115) (L 26)) (B 
      (B (B (B (B (B (L 267) (L 122) (L 59) (L 130) (L 123) (L 69) (L 58) (L 138) (L 138)) (L 122) (L 51) (L 3) (L 139) (L 139) (L 50) (L 59) (L 19)) (L 92) (L 43) (L 3) (L 76) (L 211) (L 42) (L 66) (L 66)) (L 50) (L 35) (L 3) (L 59) (L 163) (L 34) (L 43) (L 106)) (L 163) (L 27) (L 3) (L 50) (L 50) (L 26) (L 50) (L 50)) (L 18) (L 139) (L 3) (L 107) (L 35) (L 59) (L 51) (L 18)) (B (L 187) (L 67) (L 18) (L 3) (L 90) (L 26) (L 147) (L 18) (L 98)) (L 244)) (B (L 244) (L 18) (L 27) (L 3) (L 123) (L 11) (L 83) (L 51) (L 18)) (B (B (B (B (B (B (B (B (L 146) (L 146) (L 146) (L 146) (L 146) (L 146) (L 138) (L 146) (L 74)) (L 203) (L 187) (L 3) (L 138) (L 138) (L 138) (L 138) (L 66)) (L 122) (L 108) (L 3) (L 124) (L 114) (L 187) (L 67) (L 58)) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 50)) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 42)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 34)) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 34) (L 26)) (L 34) (L 34) (L 26) (L 10) (L 99) (L 10) (L 51) (L 26)) 
      (B (B (B (L 591) (L 51) (L 107) (L 3) (L 59) (L 139) (L 147) (L 91) (L 98)) (L 115) (L 115) (L 3) (L 35) (L 34) (L 51) (L 115) (L 90)) (L 59) (L 59) (L 3) (L 82) (L 26) (L 27) (L 42) (L 42)) (B (L 90) (L 26) (L 42) (L 42) (L 42) (L 42) (L 18) (L 42) (L 42)) (B (L 244) (L 42) (L 42) (L 26) (L 42) (L 42) (L 18) (L 42) (L 26)) (B (B (B (B (L 631) (L 42) (L 90) (L 90) (L 90) (L 90) (L 90) (L 42) (L 90)) (L 34) (L 74) (L 74) (L 74) (L 74) (L 50) (L 34) (L 50)) (L 26) (L 58) (L 58) (L 58) (L 58) (L 58) (L 26) (L 58)) (L 42) (L 42) (L 18) (L 42) (L 42) (L 42) (L 42) (L 42)) (L 82) (L 82)) (B (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (B (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98)))) (B (B (B (B (L 527) (L 527) 
      (B (L 583) (L 68) (L 98) (L 3) (L 10) (L 51) (L 10) (L 18) (L 83)) (B (L 292) (L 19) (L 19) (L 3) (L 98) (L 50) (L 50) (L 50) (L 50)) (B (B (B (B (B (B (B (L 436) (L 203) (L 203) (L 3) (L 156) (L 99) (L 147) (L 75) (L 66)) (L 268) (L 196) (L 3) (L 228) (L 91) (L 139) (L 138) (L 58)) (L 131) (L 83) (L 3) (L 195) (L 82) (L 82) (L 82) (L 50)) (L 244) (L 156) (L 3) (L 84) (L 340) (L 139) (L 51) (L 42)) (L 59) (L 163) (L 58) (L 59) (L 76) (L 171) (L 58) (L 34)) (L 51) (L 98) (L 3) (L 67) (L 163) (L 59) (L 27) (L 26)) (L 20) (L 18) (L 3) (L 52) (L 51) (L 27) (L 115) (L 27)) (L 438) (B (L 389) (L 18) (L 179) (L 3) (L 99) (L 35) (L 27) (L 51) (L 18)) (B (B (B (B (B 
      (B (B (B (B (B (L 846) (L 170) (L 292) (L 3) (L 188) (L 123) (L 188) (L 180) (L 19)) (L 340) (L 259) (L 3) (L 315) (L 115) (L 155) (L 162) (L 162)) (L 211) (L 212) (L 3) (L 219) (L 107) (L 211) (L 227) (L 154)) (L 148) (L 146) (L 3) (L 131) (L 99) (L 203) (L 187) (L 19)) (L 196) (L 187) (L 3) (L 115) (L 91) (L 148) (L 99) (L 19)) (L 211) (L 122) (L 3) (L 91) (L 83) (L 131) (L 203) (L 130)) (L 115) (L 163) (L 74) (L 74) (L 74) (L 74) (L 83) (L 122)) (L 172) (L 83) (L 3) (L 68) (L 67) (L 60) (L 114) (L 19)) (L 139) (L 98) (L 3) (L 43) (L 115) (L 139) (L 115) (L 106)) (L 107) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106))) (L 479) (L 479) (L 479) (L 244) (L 244) (L 244) (B (B (B (B (B (B (L 388) (L 235) (L 179) (L 3) (L 115) (L 83) (L 139) (L 147) (L 19)) (L 211) (L 114) (L 3) (L 99) (L 75) (L 139) (L 83) (L 122)) (L 179) (L 179) (L 3) (L 75) (L 67) (L 187) (L 114) (L 19)) (L 99) (L 98) (L 58) (L 58) (L 58) (L 58) (L 67) (L 106)) (L 188) (L 51) (L 3) (L 115) (L 131) (L 83) (L 43) (L 98)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98))) (B (B 
      (B (B (L 623) (L 131) (L 98) (L 3) (L 147) (L 43) (L 115) (L 92) (L 106)) (L 260) (L 51) (L 3) (L 131) (L 35) (L 107) (L 99) (L 98)) (L 51) (L 100) (L 34) (L 68) (L 27) (L 35) (L 34) (L 90)) (L 68) (L 19) (L 3) (L 19) (L 11) (L 35) (L 27) (L 156)) (B (B (B (B (B (B (B (B (L 815) (L 212) (L 139) (L 3) (L 227) (L 91) (L 147) (L 211) (L 138)) (L 188) (L 124) (L 3) (L 130) (L 83) (L 251) (L 123) (L 19)) (L 188) (L 123) (L 3) (L 133) (L 75) (L 107) (L 21) (L 122)) (L 219) (L 147) (L 3) (L 100) (L 67) (L 91) (L 114) (L 19)) (L 204) (L 98) (L 3) (L 84) (L 59) (L 75) (L 67) (L 106)) (L 124) (L 83) (L 3) (L 139) (L 51) (L 188) (L 67) (L 98)) (L 123) (L 99) (L 3) (L 179) (L 67) (L 60) (L 67) (L 90)) (L 100) (L 82) (L 3) (L 10) (L 59) (L 10) (L 18) (L 27)) (B (B (B (B (B 
      (B (B (L 259) (L 115) (L 130) (L 3) (L 171) (L 75) (L 171) (L 67) (L 19)) (L 99) (L 147) (L 3) (L 147) (L 67) (L 147) (L 122) (L 122)) (L 83) (L 139) (L 3) (L 139) (L 59) (L 139) (L 114) (L 19)) (L 67) (L 98) (L 3) (L 91) (L 51) (L 107) (L 43) (L 106)) (L 51) (L 99) (L 3) (L 139) (L 43) (L 59) (L 35) (L 98)) (L 107) (L 83) (L 3) (L 34) (L 139) (L 43) (L 59) (L 34)) (L 19) (L 19) (L 26) (L 82) (L 34) (L 34) (L 26) (L 34)) (B (B (B (B (L 526) (L 107) (L 98) (L 3) (L 83) (L 59) (L 179) (L 99) (L 42)) (L 115) (L 51) (L 3) (L 67) (L 50) (L 50) (L 50) (L 34)) (L 99) (L 36) (L 3) (L 99) (L 51) (L 52) (L 27) (L 26)) (L 83) (L 18) (L 26) (L 51) (L 244) (L 84) (L 107) (L 149)) (B (B (B (B (B (B (L 485) (L 107) (L 131) (L 3) (L 149) (L 59) (L 68) (L 122) (L 19)) (L 91) (L 106) (L 3) (L 147) (L 51) (L 147) (L 114) (L 19)) (L 75) (L 98) (L 3) (L 123) (L 43) (L 107) (L 139) (L 106)) (L 59) (L 179) (L 3) (L 75) (L 35) (L 44) (L 123) (L 98)) (L 34) (L 132) (L 3) (L 83) (L 27) (L 34) (L 59) (L 90)) (L 108) (L 18) (L 3) (L 59) (L 11) (L 51) (L 27) (L 82)) (L 220) (L 220) (B (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 26))) (B (B (L 406) (L 148) (L 35) (L 3) (L 35) (L 116) (L 107) (L 26) (L 82)) (L 27) (L 139) (L 18) (L 139) (L 11) (L 75) (L 91) (L 147)) (L 318) 
      (B (L 431) (L 26) (L 26) (L 26) (L 26) (L 11) (L 92) (L 11) (L 139)) (B (L 147) (L 75) (L 148) (L 3) (L 18) (L 100) (L 83) (L 19) (L 27)) (L 131) (B (L 155) (L 35) (L 139) (L 3) (L 83) (L 26) (L 26) (L 43) (L 83)) (B (B (B (B (B (B (B (B (L 517) (L 139) (L 74) (L 3) (L 130) (L 268) (L 139) (L 155) (L 19)) (L 68) (L 66) (L 3) (L 195) (L 195) (L 122) (L 235) (L 19)) (L 60) (L 58) (L 3) (L 165) (L 114) (L 163) (L 219) (L 19)) (L 91) (L 50) (L 98) (L 155) (L 203) (L 132) (L 98) (L 106)) (L 75) (L 42) (L 3) (L 139) (L 132) (L 91) (L 75) (L 98)) (L 59) (L 34) (L 3) (L 91) (L 148) (L 75) (L 59) (L 90)) (L 43) (L 26) (L 3) (L 59) (L 43) (L 75) (L 83) (L 34)) (L 18) (L 91) (L 3) (L 74) (L 83) (L 68) (L 11) (L 18)) (B (B (L 398) (L 19) (L 26) (L 3) (L 244) (L 244) (L 52) (L 83) (L 82)) (L 11) (L 27) (L 26) (L 26) (L 11) (L 51) (L 43) (L 51))) (B (B (L 431) (L 431) 
      (B (L 244) (L 171) (L 82) (L 3) (L 10) (L 43) (L 10) (L 18) (L 35)) (L 147) (B (L 171) (L 171) (L 18) (L 34) (L 26) (L 108) (L 43) (L 108) (L 60)) (B (B (L 535) (L 91) (L 43) (L 34) (L 148) (L 27) (L 43) (L 34) (L 90)) (L 43) (L 18) (L 3) (L 99) (L 11) (L 26) (L 35) (L 82)) (B (L 244) (L 18) (L 51) (L 3) (L 67) (L 91) (L 20) (L 34) (L 18)) (B (L 406) (L 27) (L 18) (L 3) (L 82) (L 26) (L 51) (L 18) (L 90)) (B (L 90) (L 34) (L 34) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90))) (B (B (L 244) (L 59) (L 51) (L 3) (L 28) (L 27) (L 27) (L 19) (L 26)) (L 132) (L 139) (L 82) (L 18) (L 82) (L 82) (L 26) (L 26)) (B (L 82) (L 82) (L 74) (L 18) (L 10) (L 91) (L 10) (L 92) (L 132)) (B (B (B (B (B (L 623) (L 83) (L 51) (L 3) (L 98) (L 59) (L 50) (L 123) (L 98)) (L 67) (L 43) (L 3) (L 84) (L 51) (L 42) (L 60) (L 98)) (L 51) (L 35) (L 3) (L 68) (L 43) (L 34) (L 67) (L 90)) (L 35) (L 27) (L 3) (L 115) (L 115) (L 26) (L 163) (L 82)) (L 52) (L 27) (L 3) (L 18) (L 11) (L 68) (L 11) (L 26)) 
      (B (B (L 325) (L 42) (L 42) (L 34) (L 34) (L 42) (L 42) (L 42) (L 82)) (L 27) (L 35) (L 3) (L 19) (L 43) (L 107) (L 107) (L 107)) (L 383) (L 383) (L 196) (L 196)) (B (L 196) (B (L 228) (L 18) (L 26) (L 26) (L 139) (L 11) (L 75) (L 27) (L 18)) (B (B (L 479) (L 43) (L 35) (L 3) (L 99) (L 34) (L 34) (L 35) (L 26)) (L 35) (L 74) (L 3) (L 10) (L 91) (L 10) (L 26) (L 147)) (B (B (B (L 446) (L 51) (L 107) (L 3) (L 83) (L 35) (L 83) (L 139) (L 90)) (L 35) (L 35) (L 3) (L 51) (L 27) (L 35) (L 163) (L 82)) (L 83) (L 12) (L 3) (L 74) (L 11) (L 51) (L 82) (L 82)) (B (L 82) (L 82) (L 82) (L 26) (L 82) (L 82) (L 18) (L 82) (L 82)) (B (B (B (B (B 
      (B (L 453) (L 58) (L 123) (L 3) (L 155) (L 107) (L 114) (L 67) (L 19)) (L 50) (L 131) (L 3) (L 131) (L 91) (L 59) (L 106) (L 19)) (L 42) (L 90) (L 3) (L 83) (L 75) (L 51) (L 51) (L 98)) (L 34) (L 147) (L 3) (L 67) (L 51) (L 43) (L 43) (L 90)) (L 26) (L 123) (L 34) (L 34) (L 123) (L 35) (L 35) (L 82)) (L 99) (L 92) (L 3) (L 83) (L 11) (L 18) (L 19) (L 74)) (L 131) (B (L 220) (L 107) (L 43) (L 3) (L 26) (L 51) (L 51) (L 11) (L 139)) (B (L 147) (L 11) (L 108) (L 3) (L 92) (L 11) (L 83) (L 19) (L 68))) (B (B (B (B (L 446) (L 446) (L 438) (L 446) (L 446) (L 446) (L 535) (L 535) (L 535)) (L 479) (L 479) (B (L 268) (L 19) (L 19) (L 3) (L 42) (L 11) (L 179) (L 11) (L 35)) (B (B (B (B (B (L 606) (L 195) (L 115) (L 114) (L 123) (L 235) (L 171) (L 114) (L 50)) (L 139) (L 66) (L 3) (L 108) (L 75) (L 100) (L 51) (L 42)) (L 164) (L 276) (L 3) (L 107) (L 115) (L 67) (L 43) (L 34)) (L 83) (L 42) (L 3) (L 180) (L 108) (L 59) (L 27) (L 26)) (L 43) (L 18) (L 3) (L 140) (L 99) (L 27) (L 59) (L 27)) (B (B 
      (B (L 526) (L 51) (L 68) (L 3) (L 50) (L 35) (L 58) (L 203) (L 50)) (L 179) (L 90) (L 3) (L 51) (L 27) (L 43) (L 51) (L 50)) (L 107) (L 18) (L 3) (L 27) (L 11) (L 59) (L 35) (L 42)) (B (L 357) (L 18) (L 83) (L 3) (L 43) (L 35) (L 27) (L 12) (L 18)) (B (B (B (L 623) (L 58) (L 139) (L 3) (L 147) (L 83) (L 123) (L 187) (L 19)) (L 139) (L 90) (L 3) (L 155) (L 83) (L 155) (L 50) (L 50)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 98) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50))) (B (B (L 527) (L 131) (L 34) (L 3) (L 115) (L 27) (L 28) (L 19) (L 42)) (L 99) (L 19) (L 3) (L 19) (L 11) (L 35) (L 51) (L 36)) (B (B (B (B (B (L 679) (L 179) (L 106) (L 3) (L 108) (L 219) (L 91) (L 67) (L 66)) (L 132) (L 147) (L 3) (L 196) (L 147) (L 75) (L 59) (L 58)) (L 115) (L 90) (L 3) (L 50) (L 99) (L 179) (L 59) (L 98)) (L 148) (L 43) (L 3) (L 179) (L 99) (L 99) (L 35) (L 42)) (L 75) (L 34) (L 3) (L 10) (L 51) (L 10) (L 18) (L 75)) (B (L 406) (L 19) (L 26) (L 3) (L 34) (L 11) (L 67) (L 11) (L 75)) (B (L 325) (L 75) (L 18) (L 3) (L 27) (L 92) (L 34) (L 43) (L 83)) 
      (B (B (B (B (B (B (L 364) (L 107) (L 179) (L 3) (L 122) (L 59) (L 67) (L 130) (L 74)) (L 114) (L 155) (L 3) (L 116) (L 51) (L 59) (L 59) (L 66)) (L 75) (L 107) (L 3) (L 156) (L 43) (L 51) (L 51) (L 58)) (L 59) (L 90) (L 50) (L 124) (L 35) (L 43) (L 43) (L 98)) (L 35) (L 163) (L 3) (L 34) (L 27) (L 42) (L 35) (L 34)) (L 59) (L 18) (L 3) (L 51) (L 11) (L 27) (L 26) (L 34)) (B (B (B (L 478) (L 171) (L 50) (L 3) (L 147) (L 59) (L 34) (L 83) (L 98)) (L 147) (L 27) (L 3) (L 147) (L 42) (L 26) (L 19) (L 90)) (L 18) (L 123) (L 26) (L 155) (L 35) (L 20) (L 12) (L 18)) (B (B (B (L 486) (L 123) (L 90) (L 3) (L 50) (L 139) (L 139) (L 58) (L 58)) (L 42) (L 75) (L 3) (L 75) (L 164) (L 59) (L 59) (L 34)) (L 51) (L 18) (L 34) (L 34) (L 26) (L 51) (L 18) (L 42)) (L 431)) (B (L 431) (L 91) (L 18) (L 34) (L 34) (L 34) (L 34) (L 18) (L 34)) (B (L 220) (L 26) (L 34) (L 34) (L 10) (L 43) (L 10) (L 19) (L 59)) (B 
      (B (B (B (B (L 518) (L 83) (L 50) (L 3) (L 123) (L 99) (L 115) (L 91) (L 50)) (L 67) (L 42) (L 3) (L 123) (L 83) (L 131) (L 75) (L 42)) (L 51) (L 34) (L 3) (L 156) (L 67) (L 76) (L 99) (L 34)) (L 28) (L 26) (L 3) (L 67) (L 35) (L 91) (L 75) (L 26)) (L 18) (L 147) (L 26) (L 74) (L 11) (L 68) (L 11) (L 18)) (L 318) (B (L 293) (L 43) (L 116) (L 3) (L 35) (L 26) (L 26) (L 18) (L 74)) (B (B (L 244) (L 36) (L 34) (L 26) (L 28) (L 43) (L 27) (L 19) (L 82)) (L 35) (L 139) (L 82) (L 82) (L 82) (L 26) (L 82) (L 82)) (B (L 431) (L 99) (L 91) (L 3) (L 74) (L 83) (L 43) (L 11) (L 139)) (B (B (L 325) (L 19) (L 67) (L 3) (L 51) (L 27) (L 43) (L 36) (L 82)) (L 11) (L 83) (L 3) (L 19) (L 11) (L 36) (L 99) (L 212))) (B (B (L 358) (B (L 406) (L 75) (L 19) (L 3) (L 19) (L 11) (L 163) (L 12) (L 52)) (B (B 
      (B (B (B (L 566) (L 219) (L 116) (L 114) (L 179) (L 67) (L 91) (L 131) (L 19)) (L 148) (L 99) (L 3) (L 98) (L 59) (L 106) (L 123) (L 98)) (L 99) (L 147) (L 50) (L 59) (L 51) (L 91) (L 132) (L 98)) (L 35) (L 164) (L 3) (L 179) (L 68) (L 59) (L 163) (L 90)) (L 92) (L 82) (L 3) (L 10) (L 99) (L 10) (L 18) (L 51)) (B (L 244) (L 19) (L 19) (L 3) (L 82) (L 11) (L 67) (L 11) (L 35)) (B (B (B (L 575) (L 50) (L 123) (L 3) (L 100) (L 51) (L 107) (L 43) (L 34)) (L 52) (L 52) (L 3) (L 83) (L 59) (L 42) (L 27) (L 26)) (L 20) (L 18) (L 3) (L 52) (L 60) (L 27) (L 35) (L 67)) (B (B (L 438) (L 59) (L 51) (L 3) (L 91) (L 42) (L 52) (L 123) (L 90)) (L 27) (L 18) (L 3) (L 27) (L 11) (L 51) (L 75) (L 82)) (B (L 325) (L 18) (L 51) (L 3) (L 43) (L 123) (L 27) (L 35) (L 18)) (B (B (B (B (B 
      (B (L 364) (L 131) (L 164) (L 3) (L 179) (L 195) (L 163) (L 75) (L 19)) (L 203) (L 114) (L 3) (L 99) (L 115) (L 107) (L 67) (L 19)) (L 171) (L 115) (L 3) (L 98) (L 123) (L 106) (L 59) (L 98)) (L 155) (L 155) (L 50) (L 67) (L 123) (L 58) (L 58) (L 58)) (L 42) (L 139) (L 3) (L 75) (L 123) (L 99) (L 51) (L 90)) (L 59) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90))) (B (B (B (B (B (L 623) (L 108) (L 147) (L 3) (L 117) (L 163) (L 106) (L 59) (L 19)) (L 187) (L 99) (L 3) (L 107) (L 187) (L 131) (L 51) (L 98)) (L 83) (L 204) (L 3) (L 68) (L 60) (L 75) (L 43) (L 90)) (L 67) (L 51) (L 3) (L 85) (L 115) (L 34) (L 19) (L 82)) (L 36) (L 19) (L 3) (L 19) (L 11) (L 51) (L 12) (L 43)) (B (B (B (B (B (B (L 114) (L 114) (L 115) (L 3) (L 117) (L 292) (L 180) (L 107) (L 19)) (L 203) (L 108) (L 3) (L 172) (L 98) (L 106) (L 211) (L 19)) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66)) (L 50) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 50)) (L 34) (L 34) (L 34) (L 10) (L 34) (L 10) (L 18) (L 34)) (B (L 293) (L 43) (L 19) (L 3) (L 74) (L 11) (L 26) (L 11) (L 139)) (B 
      (B (B (L 446) (L 67) (L 99) (L 3) (L 131) (L 67) (L 123) (L 163) (L 34)) (L 34) (L 107) (L 3) (L 35) (L 75) (L 76) (L 27) (L 26)) (L 75) (L 18) (L 3) (L 60) (L 26) (L 35) (L 76) (L 92)) (L 261) (L 261) (L 261) (L 261)) (B (L 261) (L 261) (B (L 301) (L 91) (L 74) (L 3) (L 10) (L 91) (L 10) (L 35) (L 91)) (B (L 358) (L 91) (L 107) (L 3) (L 74) (L 11) (L 51) (L 26) (L 27)) (B (L 147) (L 19) (L 75) (L 3) (L 18) (L 60) (L 26) (L 19) (L 59)) (B (B (B (B (B (B (L 453) (L 115) (L 67) (L 3) (L 171) (L 59) (L 66) (L 140) (L 58)) (L 91) (L 59) (L 3) (L 106) (L 51) (L 58) (L 115) (L 50)) (L 75) (L 51) (L 3) (L 83) (L 43) (L 50) (L 115) (L 42)) (L 59) (L 43) (L 3) (L 67) (L 35) (L 42) (L 147) (L 34)) (L 43) (L 34) (L 3) (L 75) (L 27) (L 75) (L 52) (L 26)) (L 59) (L 27) (L 3) (L 18) (L 11) (L 36) (L 75) (L 74)) (B (B (B 
      (B (B (B (L 558) (L 219) (L 67) (L 3) (L 106) (L 114) (L 66) (L 59) (L 106)) (L 187) (L 59) (L 98) (L 106) (L 155) (L 58) (L 98) (L 19)) (L 131) (L 51) (L 3) (L 75) (L 123) (L 50) (L 43) (L 98)) (L 99) (L 43) (L 3) (L 59) (L 139) (L 42) (L 50) (L 50)) (L 34) (L 51) (L 3) (L 68) (L 171) (L 43) (L 19) (L 34)) (L 19) (L 27) (L 3) (L 43) (L 35) (L 75) (L 27) (L 26)) (L 196) (L 196)) (B (B (B (B (B (L 575) (L 575) (L 583) (L 583) (L 583) (L 583) (L 583) (L 98) (B (L 114) (L 114) (L 58) (L 3) (L 36) (L 11) (L 19) (L 203) (L 35))) (B (B (B (L 340) (L 187) (L 139) (L 3) (L 114) (L 35) (L 115) (L 122) (L 122)) (L 106) (L 51) (L 3) (L 115) (L 27) (L 28) (L 66) (L 66)) (L 50) (L 19) (L 3) (L 19) (L 11) (L 99) (L 51) (L 276)) (B (B (L 316) (L 106) (L 83) (L 3) (L 67) (L 114) (L 114) (L 114) (L 114)) (L 98) (L 139) (L 3) (L 10) (L 115) (L 10) (L 18) (L 28)) (B 
      (B (B (B (L 727) (L 107) (L 163) (L 66) (L 74) (L 83) (L 139) (L 66) (L 122)) (L 51) (L 219) (L 3) (L 114) (L 99) (L 83) (L 122) (L 122)) (L 106) (L 147) (L 3) (L 123) (L 35) (L 75) (L 67) (L 59)) (L 19) (L 19) (L 98) (L 98) (L 11) (L 50) (L 11) (L 155)) (B (L 478) (L 155) (L 18) (L 3) (L 58) (L 58) (L 58) (L 58) (L 58)) (B (B (L 623) (L 106) (L 68) (L 3) (L 171) (L 27) (L 147) (L 51) (L 35)) (L 220) (L 18) (L 3) (L 27) (L 11) (L 35) (L 98) (L 98)) (B (B (B (L 340) (L 123) (L 35) (L 3) (L 58) (L 123) (L 34) (L 122) (L 58)) (L 106) (L 27) (L 3) (L 91) (L 91) (L 26) (L 66) (L 34)) (L 18) (L 115) (L 3) (L 123) (L 35) (L 27) (L 51) (L 18)) (L 438) (B (L 106) (L 106) (L 50) (L 106) (L 106) (L 106) (L 98) (L 106) (L 106))) (B (B (B (B (L 235) (L 227) (L 211) (L 3) (L 66) (L 43) (L 235) (L 122) (L 122)) (L 50) (L 75) (L 3) (L 132) (L 35) (L 50) (L 60) (L 19)) (L 52) (L 59) (L 3) (L 107) (L 27) (L 51) (L 58) (L 58)) (L 42) (L 19) (L 3) (L 19) (L 11) (L 75) (L 43) (L 37)) (B 
      (B (B (L 623) (L 106) (L 140) (L 3) (L 123) (L 219) (L 131) (L 75) (L 19)) (L 59) (L 51) (L 3) (L 83) (L 91) (L 100) (L 98) (L 98)) (L 115) (L 90) (L 3) (L 10) (L 99) (L 10) (L 18) (L 75)) (L 398) (B (L 446) (L 75) (L 18) (L 3) (L 50) (L 50) (L 50) (L 50) (L 50)) (B (B (B (L 623) (L 106) (L 50) (L 58) (L 124) (L 35) (L 140) (L 75) (L 19)) (L 91) (L 187) (L 3) (L 67) (L 27) (L 155) (L 98) (L 98)) (L 35) (L 18) (L 3) (L 27) (L 11) (L 131) (L 51) (L 90)) (B (L 357) (L 18) (L 43) (L 3) (L 67) (L 35) (L 27) (L 35) (L 18)) (B (B (B (L 623) (L 106) (L 171) (L 3) (L 148) (L 115) (L 195) (L 59) (L 19)) (L 172) (L 187) (L 3) (L 50) (L 67) (L 83) (L 98) (L 98)) (L 35) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 98) (L 98) (L 42) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98))) (B (B (B (B 
      (B (L 235) (L 187) (L 106) (L 3) (L 114) (L 51) (L 211) (L 122) (L 122)) (L 106) (L 108) (L 3) (L 84) (L 43) (L 99) (L 51) (L 19)) (L 276) (L 115) (L 3) (L 50) (L 35) (L 99) (L 98) (L 98)) (L 34) (L 252) (L 3) (L 60) (L 27) (L 34) (L 50) (L 50)) (L 34) (L 19) (L 3) (L 19) (L 11) (L 59) (L 43) (L 35)) (B (B (L 446) (L 155) (L 155) (L 3) (L 67) (L 155) (L 155) (L 99) (L 90)) (L 99) (L 82) (L 3) (L 10) (L 131) (L 10) (L 18) (L 107)) (B (L 325) (L 19) (L 19) (L 3) (L 82) (L 11) (L 26) (L 11) (L 83)) (B (B (B (B (B (L 235) (L 187) (L 187) (L 114) (L 114) (L 235) (L 107) (L 122) (L 50)) (L 106) (L 187) (L 3) (L 187) (L 115) (L 147) (L 66) (L 42)) (L 50) (L 99) (L 3) (L 147) (L 115) (L 59) (L 98) (L 34)) (L 43) (L 75) (L 3) (L 35) (L 139) (L 51) (L 27) (L 26)) (L 26) (L 18) (L 3) (L 42) (L 42) (L 42) (L 34) (L 42)) (B (B (B (B (B (L 235) (L 91) (L 219) (L 114) (L 235) (L 51) (L 171) (L 122) (L 122)) (L 106) (L 203) (L 3) (L 196) (L 43) (L 115) (L 147) (L 19)) (L 51) (L 171) (L 3) (L 99) (L 35) (L 115) (L 50) (L 98)) (L 91) (L 34) (L 42) (L 75) (L 27) (L 59) (L 139) (L 90)) (L 91) (L 18) (L 3) (L 131) (L 11) (L 51) (L 107) (L 26)) (B 
      (B (B (B (L 623) (L 106) (L 43) (L 3) (L 99) (L 123) (L 42) (L 66) (L 66)) (L 50) (L 35) (L 3) (L 59) (L 155) (L 34) (L 98) (L 98)) (L 91) (L 27) (L 3) (L 50) (L 50) (L 26) (L 50) (L 50)) (L 18) (L 131) (L 3) (L 83) (L 35) (L 59) (L 51) (L 18)) (B (L 171) (L 67) (L 18) (L 3) (L 82) (L 26) (L 139) (L 18) (L 90)) (L 220)) (B (L 220) (L 18) (L 27) (L 3) (L 67) (L 11) (L 67) (L 51) (L 18)) (B (B (B (B (B (B (B (L 130) (L 130) (L 130) (L 130) (L 130) (L 130) (L 122) (L 130) (L 66)) (L 179) (L 163) (L 3) (L 122) (L 122) (L 122) (L 122) (L 58)) (L 106) (L 92) (L 3) (L 108) (L 98) (L 163) (L 59) (L 50)) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 42)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 34)) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 34) (L 26)) (L 34) (L 34) (L 26) (L 10) (L 91) (L 10) (L 51) (L 26)) (B (B (B (L 543) (L 51) (L 139) (L 3) (L 59) (L 107) (L 44) (L 92) (L 90)) (L 91) (L 107) (L 3) (L 35) (L 34) (L 51) (L 107) (L 82)) (L 59) (L 59) (L 3) (L 74) (L 26) (L 27) (L 42) (L 42)) 
      (B (L 82) (L 26) (L 42) (L 42) (L 42) (L 42) (L 18) (L 42) (L 42)) (B (L 220) (L 42) (L 42) (L 26) (L 42) (L 42) (L 18) (L 42) (L 26)) (B (B (B (B (B (L 316) (L 50) (L 91) (L 98) (L 107) (L 123) (L 115) (L 50) (L 19)) (L 42) (L 75) (L 3) (L 83) (L 90) (L 171) (L 42) (L 98)) (L 34) (L 74) (L 74) (L 74) (L 74) (L 50) (L 34) (L 50)) (L 26) (L 58) (L 58) (L 58) (L 58) (L 58) (L 26) (L 58)) (L 42) (L 42) (L 18) (L 42) (L 42) (L 42) (L 42) (L 42)) (L 74) (L 74)) (B (L 74) (L 74) (L 74) (L 74) (L 74) (L 74) (L 74) (L 74) (B (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90)))) (B (B (B (B (L 479) (L 479) (B (L 535) (L 68) (L 82) (L 3) (L 10) (L 51) (L 10) (L 18) (L 91)) (B 
      (B (L 300) (L 35) (L 83) (L 3) (L 59) (L 35) (L 163) (L 98) (L 59)) (L 19) (L 82) (L 3) (L 90) (L 50) (L 50) (L 50) (L 50)) (B (B (B (B (B (B (L 388) (L 179) (L 179) (L 3) (L 140) (L 91) (L 131) (L 67) (L 58)) (L 123) (L 83) (L 3) (L 148) (L 82) (L 82) (L 82) (L 50)) (L 171) (L 139) (L 3) (L 84) (L 340) (L 171) (L 51) (L 42)) (L 59) (L 155) (L 58) (L 59) (L 76) (L 115) (L 58) (L 34)) (L 51) (L 59) (L 3) (L 67) (L 155) (L 59) (L 98) (L 26)) (L 20) (L 18) (L 3) (L 123) (L 51) (L 27) (L 99) (L 27)) (L 398) (B (L 357) (L 18) (L 82) (L 3) (L 123) (L 35) (L 27) (L 51) (L 18)) (B (B (B (L 316) (L 132) (L 83) (L 3) (L 131) (L 67) (L 60) (L 51) (L 106)) (L 131) (L 51) (L 3) (L 43) (L 139) (L 132) (L 98) (L 35)) (L 91) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 98) (L 98) (L 82) (L 98) (L 98) (L 98) (L 98) (L 98) (L 98))) (L 431) (L 431) (L 431) (L 220) (L 220) (L 220) (B (B (B 
      (B (B (L 340) (L 195) (L 131) (L 3) (L 99) (L 75) (L 195) (L 83) (L 19)) (L 179) (L 98) (L 3) (L 75) (L 67) (L 107) (L 115) (L 106)) (L 91) (L 179) (L 58) (L 58) (L 58) (L 58) (L 98) (L 19)) (L 69) (L 82) (L 3) (L 131) (L 99) (L 179) (L 43) (L 90)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90) (L 90))) (B (B (B (B (B (L 526) (L 139) (L 108) (L 3) (L 196) (L 51) (L 139) (L 132) (L 106)) (L 187) (L 131) (L 3) (L 139) (L 43) (L 131) (L 98) (L 19)) (L 107) (L 82) (L 3) (L 123) (L 35) (L 107) (L 108) (L 90)) (L 51) (L 83) (L 34) (L 68) (L 27) (L 35) (L 34) (L 82)) (L 84) (L 19) (L 3) (L 19) (L 11) (L 35) (L 27) (L 141)) (B (B (B (B (B (B (B (L 719) (L 188) (L 123) (L 3) (L 203) (L 83) (L 131) (L 187) (L 122)) (L 164) (L 108) (L 3) (L 114) (L 75) (L 219) (L 107) (L 19)) (L 236) (L 107) (L 3) (L 117) (L 67) (L 91) (L 188) (L 106)) (L 187) (L 123) (L 3) (L 84) (L 59) (L 75) (L 98) (L 19)) (L 172) (L 82) (L 3) (L 131) (L 51) (L 91) (L 67) (L 90)) (L 83) (L 91) (L 3) (L 163) (L 67) (L 60) (L 67) (L 82)) (L 92) (L 74) (L 3) (L 10) (L 59) (L 10) (L 18) (L 27)) 
      (B (B (B (B (B (B (L 227) (L 99) (L 114) (L 3) (L 147) (L 67) (L 147) (L 59) (L 19)) (L 83) (L 123) (L 3) (L 101) (L 59) (L 155) (L 106) (L 106)) (L 67) (L 115) (L 3) (L 115) (L 51) (L 115) (L 98) (L 19)) (L 51) (L 82) (L 3) (L 83) (L 43) (L 59) (L 35) (L 90)) (L 131) (L 107) (L 3) (L 34) (L 99) (L 43) (L 59) (L 34)) (L 19) (L 19) (L 26) (L 74) (L 34) (L 34) (L 26) (L 34)) (B (B (B (B (B (B (B (B (L 267) (L 267) (L 130) (L 3) (L 252) (L 91) (L 147) (L 220) (L 74)) (L 195) (L 132) (L 3) (L 196) (L 83) (L 132) (L 235) (L 66)) (L 211) (L 106) (L 3) (L 115) (L 75) (L 179) (L 123) (L 58)) (L 155) (L 116) (L 3) (L 100) (L 67) (L 107) (L 106) (L 50)) (L 171) (L 107) (L 3) (L 83) (L 59) (L 171) (L 98) (L 42)) (L 147) (L 82) (L 3) (L 67) (L 50) (L 50) (L 50) (L 34)) (L 75) (L 83) (L 3) (L 91) (L 51) (L 52) (L 27) (L 26)) (L 20) (L 18) (L 26) (L 51) (L 220) (L 92) (L 99) (L 77)) (B 
      (B (B (B (B (L 421) (L 91) (L 115) (L 3) (L 133) (L 51) (L 123) (L 106) (L 19)) (L 75) (L 90) (L 3) (L 99) (L 43) (L 123) (L 98) (L 19)) (L 59) (L 82) (L 3) (L 75) (L 35) (L 44) (L 115) (L 90)) (L 34) (L 147) (L 3) (L 156) (L 27) (L 34) (L 59) (L 82)) (L 68) (L 18) (L 3) (L 59) (L 11) (L 51) (L 27) (L 74)) (L 196) (L 196) (B (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 26))) (B (B (L 366) (L 92) (L 35) (L 3) (L 35) (L 108) (L 99) (L 26) (L 74)) (L 27) (L 123) (L 18) (L 123) (L 11) (L 67) (L 83) (L 131)) (L 278) (B (L 383) (L 26) (L 26) (L 26) (L 26) (L 11) (L 84) (L 11) (L 123)) (B (L 131) (L 67) (L 132) (L 3) (L 18) (L 92) (L 75) (L 19) (L 27)) (L 115) (B (L 139) (L 35) (L 123) (L 3) (L 75) (L 26) (L 26) (L 43) (L 75)) (B (B (B (B (B 
      (B (B (L 453) (L 123) (L 66) (L 3) (L 114) (L 236) (L 123) (L 139) (L 19)) (L 60) (L 58) (L 3) (L 171) (L 171) (L 106) (L 203) (L 19)) (L 52) (L 50) (L 3) (L 141) (L 98) (L 139) (L 187) (L 19)) (L 75) (L 42) (L 82) (L 131) (L 171) (L 244) (L 82) (L 90)) (L 59) (L 34) (L 3) (L 75) (L 164) (L 220) (L 59) (L 82)) (L 43) (L 26) (L 3) (L 59) (L 43) (L 156) (L 67) (L 34)) (L 18) (L 83) (L 3) (L 66) (L 75) (L 84) (L 11) (L 18)) (B (B (L 358) (L 19) (L 26) (L 3) (L 108) (L 156) (L 52) (L 67) (L 74)) (L 11) (L 27) (L 26) (L 26) (L 11) (L 51) (L 43) (L 51))) (B (B (L 383) (L 383) (B (L 220) (L 75) (L 74) (L 3) (L 10) (L 43) (L 10) (L 18) (L 35)) (L 131) (B (L 155) (L 67) (L 18) (L 34) (L 26) (L 148) (L 43) (L 83) (L 60)) (B (B (L 487) (L 180) (L 43) (L 34) (L 107) (L 27) (L 43) (L 34) (L 82)) (L 43) (L 18) (L 3) (L 75) (L 11) (L 26) (L 35) (L 74)) (B (L 220) (L 18) (L 51) (L 3) (L 139) (L 83) (L 20) (L 34) (L 18)) (B (L 366) (L 27) (L 18) (L 3) (L 74) (L 26) (L 51) (L 18) (L 82)) (B (L 82) (L 34) (L 34) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82))) (B (B (L 220) (L 59) (L 51) (L 3) (L 28) (L 27) (L 27) (L 19) (L 26)) (L 148) (L 123) (L 74) (L 18) (L 74) (L 74) (L 26) (L 26)) 
      (B (L 74) (L 74) (L 66) (L 18) (L 10) (L 83) (L 10) (L 84) (L 133)) (B (B (B (B (B (L 575) (L 83) (L 51) (L 98) (L 123) (L 59) (L 50) (L 91) (L 19)) (L 67) (L 43) (L 3) (L 82) (L 51) (L 42) (L 107) (L 82)) (L 51) (L 35) (L 3) (L 68) (L 43) (L 34) (L 67) (L 82)) (L 35) (L 27) (L 3) (L 107) (L 107) (L 26) (L 147) (L 74)) (L 52) (L 27) (L 3) (L 18) (L 11) (L 116) (L 11) (L 26)) (B (B (L 293) (L 42) (L 42) (L 34) (L 34) (L 42) (L 42) (L 42) (L 74)) (L 27) (L 35) (L 3) (L 19) (L 43) (L 99) (L 99) (L 99)) (L 335) (L 335) (L 172) (L 172)) (B (L 172) (B (L 204) (L 18) (L 26) (L 26) (L 123) (L 11) (L 67) (L 27) (L 18)) (B (B (L 431) (L 43) (L 35) (L 3) (L 83) (L 34) (L 34) (L 35) (L 26)) (L 35) (L 66) (L 3) (L 10) (L 83) (L 10) (L 26) (L 131)) (B (B (B (L 406) (L 51) (L 74) (L 3) (L 131) (L 35) (L 115) (L 91) (L 82)) (L 35) (L 35) (L 3) (L 51) (L 27) (L 35) (L 83) (L 74)) (L 75) (L 12) (L 3) (L 66) (L 11) (L 51) (L 74) (L 74)) 
      (B (L 74) (L 74) (L 74) (L 26) (L 74) (L 74) (L 18) (L 74) (L 74)) (B (B (B (B (B (L 389) (L 50) (L 107) (L 3) (L 131) (L 91) (L 98) (L 59) (L 19)) (L 42) (L 107) (L 3) (L 107) (L 75) (L 51) (L 90) (L 19)) (L 34) (L 74) (L 3) (L 67) (L 51) (L 43) (L 43) (L 82)) (L 26) (L 67) (L 34) (L 34) (L 83) (L 35) (L 35) (L 74)) (L 91) (L 108) (L 3) (L 75) (L 11) (L 18) (L 19) (L 66)) (L 115) (B (L 196) (L 59) (L 43) (L 3) (L 26) (L 51) (L 51) (L 11) (L 59)) (B (L 131) (L 11) (L 67) (L 3) (L 132) (L 11) (L 75) (L 19) (L 76))) (B (B (B (B (L 406) (L 398) (L 406) (L 406) (L 406) (L 487) (L 487) (L 487) (L 487)) (L 431) (L 431) (B (L 487) (L 19) (L 74) (L 3) (L 42) (L 11) (L 91) (L 11) (L 35)) (B (B 
      (B (B (B (B (B (B (L 686) (L 260) (L 172) (L 3) (L 227) (L 227) (L 147) (L 83) (L 74)) (L 252) (L 122) (L 3) (L 251) (L 259) (L 195) (L 75) (L 66)) (L 123) (L 140) (L 3) (L 100) (L 260) (L 348) (L 67) (L 58)) (L 220) (L 204) (L 3) (L 115) (L 114) (L 155) (L 59) (L 50)) (L 68) (L 66) (L 98) (L 171) (L 75) (L 147) (L 98) (L 42)) (L 187) (L 98) (L 3) (L 108) (L 116) (L 67) (L 43) (L 34)) (L 91) (L 42) (L 3) (L 115) (L 99) (L 59) (L 27) (L 26)) (L 43) (L 18) (L 3) (L 99) (L 155) (L 27) (L 59) (L 27)) (B (L 398) (L 75) (L 18) (L 3) (L 27) (L 11) (L 59) (L 35) (L 42)) (B (L 325) (L 18) (L 74) (L 3) (L 43) (L 35) (L 27) (L 12) (L 18)) (B (B (B (L 486) (L 58) (L 98) (L 3) (L 115) (L 83) (L 92) (L 171) (L 19)) (L 83) (L 107) (L 3) (L 147) (L 83) (L 147) (L 50) (L 50)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 90) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50))) (B (B (B (L 268) (L 115) (L 131) (L 3) (L 212) (L 35) (L 139) (L 50) (L 19)) (L 123) (L 34) (L 3) (L 76) (L 27) (L 147) (L 19) (L 42)) (L 67) (L 19) (L 3) (L 19) (L 11) (L 35) (L 51) (L 36)) 
      (B (B (B (L 357) (L 244) (L 75) (L 3) (L 50) (L 107) (L 132) (L 59) (L 19)) (L 91) (L 74) (L 3) (L 83) (L 123) (L 147) (L 35) (L 42)) (L 36) (L 34) (L 3) (L 10) (L 51) (L 10) (L 18) (L 83)) (B (L 366) (L 19) (L 26) (L 3) (L 34) (L 11) (L 99) (L 11) (L 107)) (B (L 293) (L 20) (L 18) (L 3) (L 27) (L 172) (L 34) (L 43) (L 75)) (B (B (B (B (B (L 316) (L 91) (L 155) (L 3) (L 106) (L 51) (L 59) (L 114) (L 66)) (L 98) (L 131) (L 3) (L 100) (L 43) (L 51) (L 51) (L 58)) (L 59) (L 108) (L 50) (L 132) (L 35) (L 43) (L 43) (L 19)) (L 35) (L 74) (L 3) (L 34) (L 27) (L 42) (L 35) (L 34)) (L 59) (L 18) (L 3) (L 51) (L 11) (L 27) (L 26) (L 34)) (B (B (B (L 268) (L 52) (L 50) (L 3) (L 99) (L 59) (L 34) (L 140) (L 19)) (L 139) (L 74) (L 3) (L 91) (L 42) (L 26) (L 19) (L 82)) (L 18) (L 83) (L 26) (L 139) (L 35) (L 20) (L 12) (L 18)) (B (B 
      (B (B (B (B (B (L 251) (L 122) (L 219) (L 3) (L 131) (L 139) (L 131) (L 91) (L 82)) (L 196) (L 220) (L 114) (L 114) (L 211) (L 107) (L 122) (L 74)) (L 106) (L 139) (L 3) (L 99) (L 114) (L 114) (L 114) (L 66)) (L 98) (L 83) (L 3) (L 147) (L 123) (L 228) (L 115) (L 58)) (L 99) (L 67) (L 3) (L 50) (L 123) (L 155) (L 58) (L 58)) (L 42) (L 74) (L 3) (L 131) (L 156) (L 59) (L 59) (L 34)) (L 51) (L 18) (L 34) (L 34) (L 26) (L 51) (L 18) (L 42)) (L 383)) (B (L 383) (L 83) (L 18) (L 34) (L 34) (L 34) (L 34) (L 18) (L 34)) (B (L 196) (L 26) (L 34) (L 34) (L 10) (L 43) (L 10) (L 19) (L 164)) (B (B (B (B (B (B (L 316) (L 98) (L 58) (L 106) (L 132) (L 147) (L 98) (L 163) (L 58)) (L 83) (L 50) (L 3) (L 123) (L 99) (L 107) (L 123) (L 50)) (L 67) (L 42) (L 3) (L 212) (L 83) (L 115) (L 75) (L 42)) (L 51) (L 34) (L 3) (L 91) (L 67) (L 83) (L 204) (L 34)) (L 67) (L 26) (L 3) (L 83) (L 35) (L 76) (L 67) (L 26)) (L 18) (L 131) (L 26) (L 66) (L 11) (L 172) (L 11) (L 18)) (L 278) (B (L 261) (L 43) (L 59) (L 3) (L 35) (L 26) (L 26) (L 18) (L 66)) (B 
      (B (L 220) (L 36) (L 34) (L 26) (L 67) (L 43) (L 27) (L 19) (L 74)) (L 35) (L 59) (L 74) (L 74) (L 74) (L 26) (L 74) (L 74)) (B (L 383) (L 91) (L 83) (L 3) (L 66) (L 75) (L 43) (L 11) (L 123)) (B (B (L 293) (L 19) (L 100) (L 3) (L 51) (L 27) (L 43) (L 83) (L 74)) (L 11) (L 67) (L 3) (L 19) (L 11) (L 36) (L 91) (L 188))) (B (B (L 318) (B (L 366) (L 83) (L 19) (L 3) (L 19) (L 11) (L 139) (L 131) (L 52)) (B (B (B (L 357) (L 139) (L 123) (L 50) (L 82) (L 51) (L 90) (L 91) (L 82)) (L 35) (L 163) (L 3) (L 164) (L 155) (L 59) (L 91) (L 82)) (L 67) (L 74) (L 3) (L 10) (L 83) (L 10) (L 18) (L 51)) (B (L 220) (L 19) (L 19) (L 3) (L 74) (L 11) (L 147) (L 11) (L 35)) (B (B (B (L 438) (L 50) (L 172) (L 3) (L 82) (L 51) (L 90) (L 43) (L 34)) (L 99) (L 75) (L 3) (L 84) (L 59) (L 42) (L 27) (L 26)) (L 139) (L 18) (L 3) (L 52) (L 60) (L 27) (L 35) (L 44)) (B 
      (B (B (L 543) (L 59) (L 50) (L 3) (L 82) (L 35) (L 90) (L 164) (L 82)) (L 59) (L 51) (L 3) (L 99) (L 42) (L 52) (L 76) (L 82)) (L 27) (L 18) (L 3) (L 27) (L 11) (L 51) (L 115) (L 74)) (B (L 293) (L 18) (L 51) (L 3) (L 43) (L 115) (L 27) (L 35) (L 18)) (B (B (B (B (B (L 316) (L 115) (L 123) (L 3) (L 155) (L 171) (L 139) (L 67) (L 19)) (L 171) (L 98) (L 3) (L 75) (L 155) (L 67) (L 59) (L 19)) (L 99) (L 141) (L 50) (L 82) (L 115) (L 58) (L 58) (L 58)) (L 42) (L 131) (L 3) (L 131) (L 99) (L 83) (L 51) (L 82)) (L 59) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82))) (B (B (B (B (B (B (L 631) (L 123) (L 98) (L 3) (L 147) (L 155) (L 123) (L 67) (L 106)) (L 107) (L 98) (L 3) (L 180) (L 188) (L 92) (L 59) (L 19)) (L 92) (L 123) (L 3) (L 68) (L 99) (L 90) (L 51) (L 19)) (L 83) (L 91) (L 3) (L 83) (L 155) (L 99) (L 43) (L 82)) (L 83) (L 51) (L 3) (L 76) (L 107) (L 34) (L 19) (L 74)) (L 36) (L 19) (L 3) (L 19) (L 11) (L 51) (L 12) (L 43)) 
      (B (B (B (B (B (L 98) (L 98) (L 99) (L 3) (L 101) (L 252) (L 156) (L 91) (L 19)) (L 171) (L 92) (L 3) (L 261) (L 82) (L 90) (L 179) (L 19)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66)) (L 50) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 50)) (L 34) (L 34) (L 34) (L 10) (L 34) (L 10) (L 18) (L 34)) (B (L 261) (L 43) (L 19) (L 3) (L 66) (L 11) (L 26) (L 11) (L 59)) (B (B (B (L 406) (L 67) (L 115) (L 3) (L 123) (L 67) (L 28) (L 124) (L 34)) (L 34) (L 213) (L 3) (L 35) (L 75) (L 13) (L 27) (L 26)) (L 59) (L 18) (L 3) (L 76) (L 26) (L 35) (L 92) (L 108)) (L 229) (L 229) (L 229) (L 229)) (B (L 229) (L 229) (B (L 269) (L 75) (L 66) (L 3) (L 10) (L 83) (L 10) (L 35) (L 75)) (B (L 318) (L 59) (L 99) (L 3) (L 66) (L 11) (L 51) (L 26) (L 27)) (B (L 131) (L 19) (L 100) (L 3) (L 18) (L 60) (L 26) (L 19) (L 100)) (B (B 
      (B (L 479) (L 59) (L 43) (L 3) (L 67) (L 35) (L 42) (L 115) (L 34)) (L 43) (L 34) (L 3) (L 115) (L 27) (L 115) (L 52) (L 26)) (L 28) (L 27) (L 3) (L 18) (L 11) (L 36) (L 52) (L 66)) (B (B (B (B (B (L 478) (L 187) (L 59) (L 3) (L 90) (L 98) (L 58) (L 51) (L 90)) (L 99) (L 51) (L 82) (L 90) (L 131) (L 50) (L 82) (L 19)) (L 107) (L 43) (L 3) (L 59) (L 99) (L 42) (L 50) (L 50)) (L 34) (L 51) (L 3) (L 75) (L 155) (L 43) (L 19) (L 34)) (L 19) (L 27) (L 3) (L 43) (L 35) (L 75) (L 27) (L 26)) (L 172) (L 172)) (B (B (B (B (B (B (L 203) (L 195) (L 203) (L 203) (L 203) (L 203) (B (L 227) (L 18) (L 203) (L 3) (L 123) (L 35) (L 27) (L 67) (L 18)) (L 106) (L 106)) (B (L 106) (L 58) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106) (L 106)) (B 
      (B (B (B (B (B (L 686) (L 139) (L 98) (L 3) (L 260) (L 340) (L 227) (L 108) (L 19)) (L 213) (L 171) (L 3) (L 268) (L 130) (L 60) (L 108) (L 19)) (L 227) (L 115) (L 114) (L 188) (L 220) (L 83) (L 114) (L 122)) (L 115) (L 75) (L 3) (L 179) (L 292) (L 59) (L 123) (L 114)) (L 171) (L 91) (L 3) (L 75) (L 68) (L 43) (L 107) (L 106)) (L 204) (L 195) (L 3) (L 10) (L 180) (L 10) (L 18) (L 98)) (B (B (B (B (B (B (B (B (B (B (L 846) (L 162) (L 339) (L 3) (L 211) (L 219) (L 162) (L 170) (L 19)) (L 147) (L 219) (L 3) (L 195) (L 203) (L 219) (L 83) (L 162)) (L 131) (L 195) (L 3) (L 179) (L 187) (L 195) (L 75) (L 154)) (L 115) (L 251) (L 3) (L 155) (L 260) (L 123) (L 67) (L 146)) (L 243) (L 243) (L 3) (L 243) (L 98) (L 139) (L 59) (L 19)) (L 211) (L 179) (L 82) (L 90) (L 99) (L 251) (L 82) (L 19)) (L 67) (L 99) (L 3) (L 99) (L 99) (L 99) (L 43) (L 122)) (L 51) (L 108) (L 3) (L 99) (L 75) (L 108) (L 35) (L 114)) (L 35) (L 51) (L 3) (L 83) (L 35) (L 83) (L 75) (L 106)) (L 19) (L 19) (L 3) (L 67) (L 11) (L 58) (L 11) (L 108)) (L 268) (L 268) (L 268) 
      (B (B (B (L 671) (L 115) (L 106) (L 3) (L 107) (L 83) (L 179) (L 51) (L 114)) (L 67) (L 59) (L 3) (L 43) (L 171) (L 99) (L 51) (L 106)) (L 75) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (B (B (B (B (L 517) (L 82) (L 179) (L 3) (L 50) (L 51) (L 82) (L 59) (L 19)) (L 35) (L 220) (L 3) (L 42) (L 43) (L 43) (L 122) (L 19)) (L 27) (L 106) (L 3) (L 34) (L 35) (L 35) (L 43) (L 114)) (L 19) (L 35) (L 3) (L 26) (L 27) (L 27) (L 83) (L 106)) (L 11) (L 58) (L 3) (L 36) (L 11) (L 19) (L 108) (L 35))) (B (B (L 292) (L 68) (L 51) (L 3) (L 98) (L 27) (L 147) (L 66) (L 66)) (L 50) (L 19) (L 3) (L 90) (L 11) (L 52) (L 51) (L 107)) (B (L 179) (L 171) (L 139) (L 3) (L 10) (L 45) (L 10) (L 18) (L 28)) (B (B (L 397) (L 35) (L 123) (L 3) (L 98) (L 35) (L 75) (L 67) (L 59)) (L 19) (L 19) (L 3) (L 59) (L 11) (L 50) (L 11) (L 90)) (B (B 
      (B (B (B (B (B (B (B (B (B (B (B (B (L 781) (L 420) (L 564) (L 3) (L 275) (L 307) (L 347) (L 131) (L 122)) (L 396) (L 508) (L 3) (L 259) (L 291) (L 348) (L 123) (L 114)) (L 372) (L 300) (L 3) (L 243) (L 275) (L 308) (L 115) (L 106)) (L 324) (L 299) (L 3) (L 227) (L 259) (L 275) (L 107) (L 98)) (L 251) (L 162) (L 3) (L 211) (L 171) (L 315) (L 99) (L 90)) (L 227) (L 267) (L 3) (L 195) (L 244) (L 163) (L 91) (L 82)) (L 283) (L 138) (L 3) (L 179) (L 292) (L 203) (L 83) (L 74)) (L 267) (L 219) (L 3) (L 163) (L 195) (L 228) (L 75) (L 66)) (L 211) (L 147) (L 3) (L 130) (L 155) (L 155) (L 98) (L 58)) (L 82) (L 123) (L 3) (L 100) (L 316) (L 91) (L 59) (L 50)) (L 75) (L 211) (L 3) (L 75) (L 236) (L 155) (L 114) (L 42)) (L 58) (L 84) (L 3) (L 91) (L 83) (L 58) (L 43) (L 34)) (L 99) (L 83) (L 3) (L 98) (L 131) (L 115) (L 27) (L 26)) (L 179) (L 18) (L 3) (L 58) (L 58) (L 58) (L 58) (L 58)) (B (L 446) (L 90) (L 18) (L 3) (L 27) (L 11) (L 35) (L 43) (L 11)) (B (B (L 389) (L 139) (L 27) (L 3) (L 98) (L 91) (L 26) (L 66) (L 34)) (L 18) (L 179) (L 3) (L 90) (L 35) (L 27) (L 51) (L 18)) (L 82) 
      (B (L 98) (L 98) (L 50) (L 3) (L 51) (L 11) (L 19) (L 171) (L 35))) (B (B (B (L 292) (L 50) (L 75) (L 3) (L 98) (L 35) (L 50) (L 106) (L 106)) (L 90) (L 59) (L 3) (L 99) (L 27) (L 51) (L 58) (L 58)) (L 42) (L 19) (L 3) (L 19) (L 11) (L 83) (L 43) (L 108)) (B (B (L 268) (L 90) (L 51) (L 3) (L 108) (L 98) (L 98) (L 98) (L 98)) (L 82) (L 35) (L 3) (L 10) (L 155) (L 10) (L 18) (L 28)) (L 358) (B (L 406) (L 131) (L 18) (L 3) (L 50) (L 50) (L 50) (L 50) (L 50)) (B (B (B (L 203) (L 115) (L 50) (L 58) (L 98) (L 35) (L 91) (L 106) (L 106)) (L 90) (L 123) (L 3) (L 67) (L 27) (L 147) (L 131) (L 35)) (L 35) (L 18) (L 3) (L 27) (L 11) (L 75) (L 82) (L 82)) (B (B (B (L 292) (L 91) (L 35) (L 3) (L 98) (L 75) (L 34) (L 106) (L 106)) (L 90) (L 27) (L 3) (L 42) (L 83) (L 26) (L 58) (L 34)) (L 18) (L 43) (L 3) (L 67) (L 35) (L 27) (L 35) (L 18)) (B (B 
      (B (B (B (B (B (L 388) (L 156) (L 155) (L 3) (L 172) (L 219) (L 123) (L 130) (L 130)) (L 187) (L 131) (L 3) (L 164) (L 155) (L 227) (L 75) (L 19)) (L 163) (L 187) (L 3) (L 91) (L 227) (L 114) (L 67) (L 19)) (L 115) (L 66) (L 3) (L 74) (L 74) (L 74) (L 74) (L 74)) (L 195) (L 90) (L 3) (L 98) (L 157) (L 68) (L 106) (L 106)) (L 90) (L 115) (L 3) (L 50) (L 67) (L 163) (L 75) (L 35)) (L 35) (L 18) (L 82) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 90) (L 90) (L 42) (L 90) (L 90) (L 90) (L 82) (L 90) (L 90))) (B (B (L 479) (L 34) (L 107) (L 3) (L 91) (L 27) (L 34) (L 50) (L 50)) (L 34) (L 19) (L 3) (L 19) (L 11) (L 59) (L 43) (L 35)) (B (B (L 398) (L 163) (L 155) (L 3) (L 67) (L 147) (L 75) (L 82) (L 82)) (L 123) (L 74) (L 3) (L 10) (L 123) (L 10) (L 18) (L 67)) (B (B (L 244) (L 59) (L 155) (L 34) (L 42) (L 35) (L 67) (L 34) (L 82)) (L 19) (L 19) (L 3) (L 74) (L 11) (L 26) (L 11) (L 67)) (B (B (B 
      (B (L 203) (L 203) (L 155) (L 98) (L 98) (L 179) (L 91) (L 66) (L 42)) (L 50) (L 155) (L 3) (L 155) (L 155) (L 59) (L 155) (L 34)) (L 43) (L 131) (L 3) (L 35) (L 147) (L 51) (L 82) (L 26)) (L 26) (L 18) (L 3) (L 42) (L 42) (L 42) (L 34) (L 42)) (B (B (B (B (L 203) (L 75) (L 187) (L 98) (L 203) (L 43) (L 147) (L 106) (L 106)) (L 90) (L 171) (L 3) (L 164) (L 35) (L 107) (L 50) (L 19)) (L 139) (L 34) (L 42) (L 131) (L 27) (L 59) (L 82) (L 82)) (L 115) (L 18) (L 3) (L 123) (L 11) (L 51) (L 123) (L 26)) (B (B (L 325) (L 107) (L 27) (L 3) (L 50) (L 50) (L 26) (L 50) (L 50)) (L 18) (L 67) (L 3) (L 139) (L 35) (L 59) (L 51) (L 18)) (B (L 155) (L 155) (L 18) (L 3) (L 74) (L 26) (L 60) (L 18) (L 82)) (L 196)) (B (L 196) (L 18) (L 27) (L 3) (L 107) (L 11) (L 107) (L 51) (L 18)) (B (B (B (B (B (B (L 114) (L 114) (L 114) (L 114) (L 114) (L 114) (L 106) (L 114) (L 58)) (L 155) (L 139) (L 3) (L 106) (L 106) (L 106) (L 106) (L 50)) (L 90) (L 107) (L 3) (L 99) (L 82) (L 139) (L 51) (L 42)) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 34)) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 34) (L 26)) (L 34) (L 34) (L 26) (L 10) (L 83) (L 10) (L 51) (L 26)) 
      (B (B (B (L 495) (L 51) (L 83) (L 3) (L 59) (L 131) (L 155) (L 82) (L 82)) (L 36) (L 75) (L 3) (L 35) (L 34) (L 51) (L 147) (L 74)) (L 75) (L 75) (L 3) (L 66) (L 26) (L 27) (L 42) (L 42)) (B (L 74) (L 26) (L 42) (L 42) (L 42) (L 42) (L 18) (L 42) (L 42)) (B (L 196) (L 42) (L 42) (L 26) (L 42) (L 42) (L 18) (L 42) (L 26)) (B (B (B (B (L 268) (L 42) (L 75) (L 82) (L 91) (L 107) (L 107) (L 42) (L 19)) (L 34) (L 51) (L 3) (L 67) (L 74) (L 50) (L 34) (L 50)) (L 26) (L 58) (L 58) (L 58) (L 58) (L 58) (L 26) (L 58)) (L 42) (L 42) (L 18) (L 42) (L 42) (L 42) (L 42) (L 42)) (L 66) (L 66)) (B (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (L 66) (B (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82)))) (B (B (B (B (L 431) (L 431) 
      (B (L 82) (L 82) (L 155) (L 3) (L 10) (L 51) (L 10) (L 18) (L 131)) (B (B (L 527) (L 35) (L 91) (L 3) (L 59) (L 35) (L 155) (L 99) (L 90)) (L 19) (L 19) (L 82) (L 163) (L 50) (L 50) (L 50) (L 50)) (B (B (L 357) (L 51) (L 59) (L 3) (L 67) (L 76) (L 59) (L 27) (L 26)) (L 20) (L 18) (L 3) (L 52) (L 82) (L 82) (L 92) (L 27)) (B (L 325) (L 67) (L 18) (L 3) (L 27) (L 11) (L 35) (L 82) (L 11)) (B (B (L 438) (L 60) (L 27) (L 3) (L 44) (L 115) (L 26) (L 19) (L 34)) (L 18) (L 99) (L 3) (L 83) (L 35) (L 27) (L 51) (L 18)) (B (L 479) (L 20) (L 18) (L 82) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 90) (L 90) (L 90) (L 90) (L 90) (L 82) (L 82) (L 90) (L 35))) (L 383) (L 383) (L 383) (L 196) (L 196) (L 196) (B (B (B (B (L 292) (L 163) (L 123) (L 3) (L 75) (L 67) (L 276) (L 99) (L 19)) (L 163) (L 82) (L 58) (L 58) (L 58) (L 58) (L 67) (L 90)) (L 148) (L 51) (L 3) (L 163) (L 163) (L 75) (L 82) (L 35)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 82) (L 82) (L 66) (L 82) (L 82) (L 82) (L 82) (L 82) (L 82))) 
      (B (B (B (B (B (B (L 324) (L 163) (L 98) (L 3) (L 147) (L 59) (L 211) (L 195) (L 106)) (L 99) (L 139) (L 3) (L 147) (L 51) (L 107) (L 156) (L 19)) (L 115) (L 99) (L 3) (L 116) (L 43) (L 115) (L 124) (L 90)) (L 155) (L 51) (L 3) (L 115) (L 35) (L 107) (L 82) (L 19)) (L 51) (L 66) (L 34) (L 67) (L 27) (L 35) (L 34) (L 74)) (L 76) (L 19) (L 3) (L 19) (L 11) (L 35) (L 27) (L 59)) (B (B (L 358) (L 67) (L 66) (L 3) (L 99) (L 67) (L 60) (L 84) (L 74)) (L 148) (L 66) (L 3) (L 10) (L 59) (L 10) (L 18) (L 27)) (B (B (B (L 398) (L 51) (L 148) (L 3) (L 84) (L 43) (L 59) (L 82) (L 19)) (L 123) (L 66) (L 3) (L 34) (L 91) (L 43) (L 59) (L 34)) (L 19) (L 19) (L 26) (L 66) (L 34) (L 34) (L 26) (L 34)) (B (B (B (B 
      (B (L 486) (L 179) (L 90) (L 3) (L 99) (L 67) (L 155) (L 107) (L 50)) (L 99) (L 107) (L 3) (L 107) (L 59) (L 91) (L 90) (L 42)) (L 139) (L 51) (L 3) (L 67) (L 50) (L 50) (L 50) (L 34)) (L 76) (L 66) (L 3) (L 100) (L 51) (L 52) (L 27) (L 26)) (L 20) (L 18) (L 26) (L 51) (L 84) (L 116) (L 75) (L 59)) (L 343) (L 172) (L 172) (L 343)) (L 287) (L 238) (B (L 335) (L 26) (L 26) (L 26) (L 26) (L 11) (L 76) (L 11) (L 107)) (B (L 115) (L 59) (L 59) (L 3) (L 18) (L 84) (L 67) (L 19) (L 27)) (L 99) (B (L 123) (L 35) (L 107) (L 3) (L 67) (L 26) (L 26) (L 43) (L 67)) (L 246) (L 246)) (L 198) (B (L 148) (L 246) (B (L 294) (L 35) (L 58) (L 3) (L 10) (L 75) (L 10) (L 26) (L 51)) (B (B (B (L 366) (L 51) (L 52) (L 3) (L 91) (L 35) (L 123) (L 74) (L 19)) (L 35) (L 58) (L 3) (L 51) (L 27) (L 35) (L 59) (L 66)) (L 67) (L 67) (L 3) (L 58) (L 11) (L 67) (L 66) (L 66)) (B (L 66) (L 66) (L 66) (L 26) (L 66) (L 66) (L 18) (L 66) (L 66)) (B (B (B (B (L 325) (L 42) (L 91) (L 3) (L 107) (L 75) (L 82) (L 51) (L 19)) (L 34) (L 75) (L 3) (L 107) (L 51) (L 43) (L 74) (L 19)) (L 26) (L 58) (L 34) (L 34) (L 107) (L 35) (L 35) (L 66)) (L 83) (L 99) (L 3) (L 61) (L 11) (L 18) (L 19) (L 58)) (L 99) (B (L 172) (L 51) (L 43) (L 3) (L 26) (L 51) (L 91) (L 11) (L 107)) 
      (B (L 115) (L 11) (L 99) (L 3) (L 156) (L 11) (L 28) (L 19) (L 59))) (B (B (B (L 383) (L 383) (B (L 439) (L 100) (L 42) (L 3) (L 10) (L 59) (L 10) (L 18) (L 28)) (B (B (B (B (B (B (L 687) (L 99) (L 124) (L 3) (L 195) (L 147) (L 179) (L 59) (L 82)) (L 83) (L 84) (L 3) (L 106) (L 179) (L 115) (L 51) (L 74)) (L 116) (L 228) (L 3) (L 67) (L 163) (L 98) (L 43) (L 19)) (L 50) (L 147) (L 3) (L 123) (L 75) (L 50) (L 58) (L 90)) (L 35) (L 82) (L 3) (L 51) (L 35) (L 107) (L 147) (L 50)) (L 19) (L 74) (L 3) (L 42) (L 11) (L 91) (L 11) (L 35)) (B (B (L 398) (L 115) (L 42) (L 3) (L 75) (L 228) (L 59) (L 27) (L 26)) (L 43) (L 18) (L 3) (L 164) (L 74) (L 27) (L 59) (L 27)) (B (L 293) (L 140) (L 18) (L 3) (L 27) (L 11) (L 59) (L 35) (L 42)) (B 
      (B (L 163) (L 155) (L 82) (L 42) (L 123) (L 131) (L 26) (L 42) (L 34)) (L 18) (L 52) (L 3) (L 43) (L 35) (L 27) (L 67) (L 18)) (B (B (B (B (B (L 219) (L 179) (L 131) (L 3) (L 106) (L 219) (L 212) (L 114) (L 74)) (L 98) (L 147) (L 3) (L 66) (L 139) (L 107) (L 74) (L 74)) (L 58) (L 83) (L 3) (L 60) (L 83) (L 147) (L 90) (L 90)) (L 139) (L 82) (L 3) (L 139) (L 83) (L 115) (L 50) (L 50)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 82) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50))) (B (B (L 220) (L 75) (L 34) (L 3) (L 83) (L 27) (L 28) (L 19) (L 42)) (L 115) (L 58) (L 3) (L 19) (L 11) (L 35) (L 51) (L 36)) (L 278) (B (L 326) (L 19) (L 26) (L 3) (L 34) (L 11) (L 91) (L 11) (L 99)) (B (L 261) (L 67) (L 18) (L 3) (L 27) (L 123) (L 34) (L 43) (L 99)) (B (B (B (B (L 268) (L 75) (L 131) (L 3) (L 90) (L 43) (L 51) (L 98) (L 58)) (L 82) (L 75) (L 50) (L 84) (L 35) (L 43) (L 43) (L 19)) (L 35) (L 67) (L 3) (L 34) (L 27) (L 42) (L 35) (L 34)) (L 115) (L 18) (L 3) (L 51) (L 11) (L 27) (L 26) (L 34)) 
      (B (B (L 293) (L 68) (L 27) (L 3) (L 91) (L 42) (L 26) (L 19) (L 107)) (L 18) (L 58) (L 26) (L 52) (L 35) (L 115) (L 12) (L 18)) (L 335) (L 335)) (B (L 335) (L 75) (L 18) (L 34) (L 34) (L 34) (L 34) (L 18) (L 34)) (B (L 172) (L 26) (L 34) (L 34) (L 10) (L 43) (L 10) (L 19) (L 59)) (B (B (B (B (B (L 268) (L 82) (L 50) (L 90) (L 116) (L 123) (L 82) (L 139) (L 50)) (L 67) (L 42) (L 3) (L 115) (L 83) (L 91) (L 107) (L 42)) (L 51) (L 34) (L 3) (L 92) (L 67) (L 91) (L 115) (L 34)) (L 123) (L 26) (L 3) (L 148) (L 35) (L 83) (L 99) (L 26)) (L 18) (L 115) (L 26) (L 58) (L 11) (L 13) (L 11) (L 18)) (L 238) (B (L 229) (L 43) (L 67) (L 3) (L 35) (L 26) (L 26) (L 18) (L 58)) (L 287) (B (L 335) (L 83) (L 75) (L 3) (L 58) (L 77) (L 43) (L 11) (L 107)) (B (B (L 261) (L 19) (L 59) (L 3) (L 51) (L 27) (L 43) (L 91) (L 66)) (L 11) (L 51) (L 3) (L 19) (L 11) (L 36) (L 59) (L 148))) (B (B (L 278) 
      (B (L 326) (L 148) (L 19) (L 3) (L 19) (L 11) (L 131) (L 91) (L 67)) (B (B (L 293) (L 35) (L 116) (L 3) (L 66) (L 83) (L 74) (L 36) (L 66)) (L 66) (L 66) (L 3) (L 10) (L 157) (L 10) (L 18) (L 51)) (B (B (L 147) (L 51) (L 91) (L 3) (L 66) (L 60) (L 74) (L 123) (L 66)) (L 19) (L 19) (L 3) (L 66) (L 11) (L 131) (L 11) (L 35)) (B (B (L 366) (L 52) (L 52) (L 3) (L 66) (L 59) (L 42) (L 27) (L 26)) (L 20) (L 18) (L 3) (L 52) (L 83) (L 66) (L 35) (L 44)) (B (B (B (B (B (B (B (B 
      (B (B (L 283) (L 171) (L 243) (L 3) (L 236) (L 91) (L 227) (L 147) (L 138)) (L 155) (L 372) (L 3) (L 227) (L 83) (L 211) (L 139) (L 130)) (L 139) (L 195) (L 3) (L 235) (L 75) (L 212) (L 131) (L 122)) (L 123) (L 212) (L 114) (L 179) (L 67) (L 171) (L 123) (L 19)) (L 99) (L 116) (L 3) (L 98) (L 59) (L 106) (L 116) (L 98)) (L 172) (L 156) (L 3) (L 155) (L 51) (L 91) (L 147) (L 98)) (L 75) (L 107) (L 90) (L 179) (L 43) (L 180) (L 91) (L 19)) (L 59) (L 50) (L 82) (L 74) (L 35) (L 75) (L 115) (L 74)) (L 59) (L 51) (L 3) (L 66) (L 42) (L 74) (L 196) (L 66)) (L 27) (L 18) (L 3) (L 27) (L 11) (L 51) (L 107) (L 66)) (B (L 261) (L 18) (L 51) (L 3) (L 43) (L 107) (L 27) (L 35) (L 18)) (B (L 383) (L 20) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 74) (L 74) (L 74) (L 74) (L 74) (L 74) (L 66) (L 74) (L 74))) (B (B (B (B (B (B (L 292) (L 123) (L 148) (L 3) (L 116) (L 187) (L 148) (L 98) (L 19)) (L 107) (L 82) (L 3) (L 123) (L 131) (L 107) (L 59) (L 90)) (L 91) (L 82) (L 3) (L 68) (L 132) (L 132) (L 51) (L 19)) (L 108) (L 83) (L 3) (L 132) (L 91) (L 74) (L 43) (L 19)) (L 123) (L 51) (L 3) (L 100) (L 99) (L 34) (L 19) (L 66)) (L 36) (L 19) (L 3) (L 19) (L 11) (L 107) (L 99) (L 43)) (B (B (B (L 293) (L 75) (L 52) (L 3) (L 52) (L 66) (L 74) (L 67) (L 19)) (L 50) (L 50) (L 34) (L 50) (L 50) (L 50) (L 50) (L 50)) (L 34) (L 34) (L 34) (L 10) (L 34) (L 10) (L 18) (L 34)) (B (L 229) (L 43) (L 19) (L 3) (L 58) (L 11) (L 26) (L 11) (L 107)) 
      (B (B (B (B (B (B (L 308) (L 115) (L 98) (L 3) (L 171) (L 107) (L 148) (L 131) (L 58)) (L 99) (L 107) (L 3) (L 117) (L 68) (L 156) (L 99) (L 50)) (L 131) (L 74) (L 3) (L 99) (L 83) (L 147) (L 91) (L 42)) (L 66) (L 44) (L 3) (L 107) (L 67) (L 66) (L 67) (L 34)) (L 34) (L 141) (L 3) (L 35) (L 123) (L 99) (L 27) (L 26)) (L 107) (L 18) (L 3) (L 70) (L 26) (L 35) (L 99) (L 51)) (L 197) (L 197) (L 197) (L 197)) (B (L 197) (L 197) (B (L 237) (L 75) (L 58) (L 3) (L 10) (L 67) (L 10) (L 35) (L 75)) (B (L 278) (L 83) (L 91) (L 3) (L 58) (L 11) (L 116) (L 26) (L 27)) (B (L 115) (L 19) (L 52) (L 3) (L 18) (L 60) (L 26) (L 19) (L 99)) (B (B (B (B (L 325) (L 83) (L 51) (L 3) (L 123) (L 43) (L 50) (L 108) (L 42)) (L 59) (L 43) (L 3) (L 74) (L 35) (L 42) (L 68) (L 34)) (L 43) (L 34) (L 3) (L 75) (L 27) (L 67) (L 91) (L 26)) (L 51) (L 27) (L 3) (L 18) (L 11) (L 36) (L 21) (L 58)) (B 
      (B (B (L 358) (L 123) (L 43) (L 66) (L 74) (L 107) (L 42) (L 50) (L 50)) (L 34) (L 51) (L 3) (L 139) (L 139) (L 43) (L 19) (L 34)) (L 19) (L 27) (L 3) (L 43) (L 35) (L 51) (L 27) (L 26)) (L 148) (L 148)) (B (B (B (B (L 366) (L 358) (L 366) (L 366) (L 220) (L 220) (L 220) (B (B (B (B (B (L 558) (L 163) (L 82) (L 3) (L 90) (L 90) (L 90) (L 90) (L 90)) (L 236) (L 84) (L 3) (L 139) (L 115) (L 106) (L 75) (L 19)) (L 115) (L 107) (L 3) (L 66) (L 91) (L 67) (L 98) (L 19)) (L 51) (L 82) (L 3) (L 43) (L 147) (L 51) (L 76) (L 90)) (L 67) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (B (B (B (L 421) (L 66) (L 147) (L 3) (L 42) (L 43) (L 66) (L 51) (L 19)) (L 27) (L 83) (L 3) (L 34) (L 35) (L 35) (L 98) (L 19)) (L 19) (L 82) (L 3) (L 26) (L 27) (L 27) (L 75) (L 90)) (L 11) (L 50) (L 3) (L 51) (L 11) (L 19) (L 164) (L 35))) 
      (B (B (L 244) (L 52) (L 59) (L 3) (L 82) (L 27) (L 51) (L 58) (L 58)) (L 42) (L 19) (L 3) (L 74) (L 11) (L 44) (L 43) (L 91)) (B (L 147) (L 139) (L 35) (L 3) (L 10) (L 45) (L 10) (L 18) (L 28)) (B (B (L 333) (L 35) (L 51) (L 3) (L 82) (L 35) (L 67) (L 67) (L 68)) (L 19) (L 19) (L 3) (L 35) (L 11) (L 42) (L 11) (L 74)) (B (B (B (B (B (L 623) (L 171) (L 123) (L 3) (L 106) (L 131) (L 116) (L 82) (L 50)) (L 66) (L 99) (L 3) (L 84) (L 188) (L 75) (L 51) (L 42)) (L 59) (L 163) (L 3) (L 59) (L 132) (L 75) (L 90) (L 34)) (L 42) (L 83) (L 3) (L 82) (L 67) (L 42) (L 27) (L 26)) (L 147) (L 18) (L 3) (L 50) (L 50) (L 50) (L 50) (L 50)) (B (L 358) (L 74) (L 18) (L 3) (L 27) (L 11) (L 131) (L 51) (L 11)) (B (B (L 325) (L 124) (L 27) (L 3) (L 42) (L 83) (L 26) (L 58) (L 34)) (L 18) (L 43) (L 3) (L 74) (L 35) (L 27) (L 35) (L 18)) (L 66) (B (L 82) (L 82) (L 42) (L 3) (L 35) (L 11) (L 19) (L 67) (L 44))) (B 
      (B (B (L 244) (L 75) (L 74) (L 3) (L 50) (L 35) (L 107) (L 90) (L 90)) (L 34) (L 92) (L 3) (L 83) (L 27) (L 34) (L 50) (L 50)) (L 34) (L 19) (L 3) (L 19) (L 11) (L 67) (L 43) (L 35)) (L 343) (L 343) (L 343) (L 343) (L 343) (L 343) (L 172)) (L 287) (L 287) (B (L 343) (L 75) (L 75) (L 3) (L 58) (L 26) (L 27) (L 42) (L 42)) (B (L 66) (L 26) (L 42) (L 42) (L 42) (L 42) (L 18) (L 42) (L 42)) (B (L 172) (L 42) (L 42) (L 26) (L 42) (L 42) (L 18) (L 42) (L 26)) (B (B (L 383) (L 26) (L 59) (L 3) (L 156) (L 58) (L 67) (L 26) (L 66)) (L 42) (L 42) (L 18) (L 42) (L 42) (L 42) (L 42) (L 42)) (L 58) (L 58)) (B (L 58) (L 58) (L 58) (L 58) (L 58) (L 58) (L 58) (L 58) (B (L 74) (L 74) (L 74) (L 74) (L 74) (L 74) (L 74) (L 74) (L 74)))) (B (B (B (B (B (L 366) (L 366) (B (L 414) (L 116) (L 82) (L 3) (L 10) (L 59) (L 10) (L 18) (L 99)) 
      (B (L 325) (L 19) (L 19) (L 3) (L 82) (L 58) (L 58) (L 58) (L 58)) (B (B (L 438) (L 163) (L 99) (L 3) (L 115) (L 99) (L 155) (L 27) (L 26)) (L 75) (L 18) (L 3) (L 75) (L 59) (L 27) (L 107) (L 27)) (L 293) (L 293) (L 293) (L 293)) (B (L 293) (L 83) (L 19) (L 3) (L 19) (L 11) (L 59) (L 51) (L 44)) (B (B (L 244) (L 99) (L 83) (L 3) (L 123) (L 148) (L 43) (L 75) (L 82)) (L 116) (L 74) (L 3) (L 10) (L 51) (L 10) (L 18) (L 83)) (L 391) (L 391) (L 391) (L 391) (L 391) (L 391)) (L 335) (L 335) (B (L 391) (L 19) (L 19) (L 66) (L 43) (L 42) (L 42) (L 42) (L 42)) (L 172) (L 172) (L 172) (B (L 318) (L 51) (L 18) (L 66) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 74) (L 74) (L 74) (L 74) (L 74) (L 66) (L 66) (L 74) (L 123))) (B (B (B (B (B (L 276) (L 139) (L 82) (L 3) (L 101) (L 51) (L 179) (L 92) (L 90)) (L 83) (L 99) (L 3) (L 107) (L 43) (L 91) (L 116) (L 19)) (L 91) (L 51) (L 3) (L 68) (L 35) (L 75) (L 220) (L 74)) (L 51) (L 83) (L 34) (L 196) (L 27) (L 35) (L 34) (L 43)) (L 52) (L 50) (L 3) (L 19) (L 11) (L 35) (L 27) (L 52)) (B (L 278) (L 156) (L 50) (L 3) (L 10) (L 59) (L 10) (L 18) (L 27)) 
      (B (B (B (L 228) (L 51) (L 99) (L 3) (L 83) (L 43) (L 59) (L 74) (L 74)) (L 123) (L 75) (L 3) (L 34) (L 75) (L 43) (L 66) (L 34)) (L 19) (L 50) (L 26) (L 58) (L 34) (L 34) (L 26) (L 34)) (B (B (B (B (B (B (B (L 526) (L 203) (L 164) (L 3) (L 131) (L 83) (L 155) (L 163) (L 66)) (L 100) (L 98) (L 3) (L 117) (L 75) (L 115) (L 172) (L 58)) (L 147) (L 100) (L 3) (L 140) (L 67) (L 100) (L 163) (L 50)) (L 99) (L 74) (L 3) (L 83) (L 59) (L 131) (L 91) (L 42)) (L 75) (L 51) (L 3) (L 68) (L 50) (L 50) (L 50) (L 34)) (L 115) (L 75) (L 3) (L 84) (L 51) (L 75) (L 66) (L 26)) (L 20) (L 18) (L 26) (L 84) (L 107) (L 172) (L 67) (L 101)) (B (B (B (L 293) (L 59) (L 76) (L 3) (L 83) (L 35) (L 44) (L 74) (L 19)) (L 34) (L 58) (L 3) (L 124) (L 27) (L 34) (L 66) (L 76)) (L 59) (L 18) (L 3) (L 92) (L 11) (L 115) (L 27) (L 58)) (L 148) (L 148) (L 238)) (B (B (L 286) (L 67) (L 50) (L 3) (L 35) (L 148) (L 13) (L 26) (L 58)) (L 27) (L 83) (L 18) (L 91) (L 11) (L 43) (L 67) (L 99)) 
      (B (B (L 123) (L 123) (L 50) (L 26) (L 27) (L 99) (L 123) (L 43) (L 58)) (L 35) (L 50) (L 3) (L 10) (L 67) (L 10) (L 27) (L 59)) (B (B (B (B (B (B (B (L 292) (L 115) (L 171) (L 66) (L 157) (L 67) (L 155) (L 107) (L 98)) (L 99) (L 100) (L 58) (L 220) (L 59) (L 139) (L 100) (L 90)) (L 172) (L 90) (L 50) (L 90) (L 90) (L 90) (L 90) (L 90)) (L 66) (L 108) (L 42) (L 92) (L 43) (L 66) (L 100) (L 19)) (L 51) (L 69) (L 34) (L 52) (L 35) (L 60) (L 67) (L 19)) (L 35) (L 50) (L 26) (L 42) (L 42) (L 42) (L 42) (L 42)) (L 26) (L 26) (L 26) (L 26) (L 11) (L 43) (L 11) (L 51)) (B (L 99) (L 91) (L 52) (L 3) (L 18) (L 84) (L 107) (L 19) (L 27)) (L 83) (B (L 107) (L 35) (L 51) (L 3) (L 59) (L 26) (L 26) (L 59) (L 59)) (L 198) (B (L 246) (L 11) (L 27) (L 26) (L 26) (L 11) (L 43) (L 75) (L 75))) (B (B (B 
      (B (B (B (L 398) (B (L 446) (L 75) (L 19) (L 3) (L 19) (L 11) (L 91) (L 66) (L 66)) (B (B (B (B (B (L 372) (L 91) (L 100) (L 3) (L 123) (L 244) (L 187) (L 171) (L 122)) (L 140) (L 220) (L 3) (L 108) (L 108) (L 75) (L 171) (L 19)) (L 131) (L 155) (L 3) (L 148) (L 100) (L 59) (L 106) (L 19)) (L 179) (L 92) (L 3) (L 171) (L 68) (L 43) (L 91) (L 98)) (L 229) (L 90) (L 3) (L 10) (L 75) (L 10) (L 18) (L 83)) (B (L 527) (L 19) (L 19) (L 3) (L 90) (L 11) (L 67) (L 11) (L 147)) (B (B (B (L 623) (L 83) (L 84) (L 3) (L 52) (L 131) (L 115) (L 43) (L 34)) (L 99) (L 90) (L 3) (L 99) (L 139) (L 123) (L 27) (L 26)) (L 20) (L 18) (L 66) (L 66) (L 100) (L 27) (L 107) (L 27)) (B (L 357) (L 83) (L 18) (L 3) (L 27) (L 11) (L 35) (L 131) (L 90)) (B (L 438) (L 18) (L 131) (L 3) (L 67) (L 35) (L 27) (L 66) (L 18)) (L 325) (L 325)) 
      (B (L 325) (L 67) (L 19) (L 3) (L 19) (L 11) (L 83) (L 58) (L 58)) (B (B (B (B (B (B (L 727) (L 235) (L 211) (L 3) (L 99) (L 107) (L 219) (L 98) (L 98)) (L 252) (L 124) (L 3) (L 171) (L 204) (L 203) (L 123) (L 114)) (L 75) (L 147) (L 3) (L 148) (L 132) (L 147) (L 108) (L 19)) (L 123) (L 84) (L 3) (L 75) (L 203) (L 59) (L 98) (L 19)) (L 163) (L 123) (L 3) (L 115) (L 68) (L 43) (L 83) (L 90)) (L 99) (L 82) (L 3) (L 10) (L 67) (L 10) (L 18) (L 75)) (B (B (B (L 389) (L 51) (L 180) (L 3) (L 67) (L 155) (L 67) (L 98) (L 19)) (L 35) (L 82) (L 3) (L 131) (L 35) (L 131) (L 83) (L 90)) (L 19) (L 19) (L 3) (L 82) (L 11) (L 59) (L 11) (L 131)) (B (B (B (B (B 
      (B (B (L 525) (L 219) (L 122) (L 3) (L 132) (L 259) (L 195) (L 75) (L 66)) (L 187) (L 155) (L 98) (L 98) (L 133) (L 171) (L 67) (L 58)) (L 212) (L 124) (L 3) (L 123) (L 123) (L 155) (L 59) (L 50)) (L 171) (L 106) (L 3) (L 74) (L 83) (L 107) (L 51) (L 42)) (L 155) (L 68) (L 3) (L 67) (L 83) (L 107) (L 43) (L 34)) (L 91) (L 82) (L 3) (L 91) (L 180) (L 163) (L 27) (L 26)) (L 147) (L 18) (L 58) (L 58) (L 155) (L 27) (L 68) (L 27)) (B (B (L 446) (L 43) (L 188) (L 3) (L 99) (L 27) (L 123) (L 59) (L 90)) (L 75) (L 18) (L 3) (L 27) (L 11) (L 35) (L 115) (L 82)) (B (L 406) (L 18) (L 115) (L 3) (L 59) (L 35) (L 27) (L 58) (L 18)) (B (B (B (B (B (L 340) (L 163) (L 90) (L 90) (L 123) (L 172) (L 163) (L 123) (L 114)) (L 260) (L 195) (L 3) (L 83) (L 179) (L 115) (L 75) (L 19)) (L 67) (L 67) (L 3) (L 147) (L 98) (L 67) (L 51) (L 19)) (L 59) (L 67) (L 82) (L 43) (L 179) (L 100) (L 82) (L 90)) (L 83) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 90) (L 90) (L 90) (L 58) (L 58) (L 90) (L 90) (L 90) (L 90))) (B (B (B (L 268) (L 171) (L 91) (L 3) (L 59) (L 35) (L 59) (L 139) (L 90)) (L 51) (L 123) (L 3) (L 51) (L 27) (L 51) (L 19) (L 82)) (L 59) (L 19) (L 3) (L 19) (L 11) (L 75) (L 50) (L 50)) (B 
      (B (L 171) (L 99) (L 163) (L 3) (L 67) (L 147) (L 43) (L 75) (L 82)) (L 180) (L 74) (L 3) (L 10) (L 59) (L 10) (L 18) (L 67)) (B (B (L 479) (L 35) (L 74) (L 3) (L 99) (L 35) (L 115) (L 75) (L 82)) (L 19) (L 19) (L 3) (L 74) (L 11) (L 51) (L 82) (L 82)) (B (L 82) (L 82) (L 18) (L 50) (L 50) (L 82) (L 82) (L 82) (L 82)) (L 131) (L 318) (B (B (B (L 357) (L 116) (L 60) (L 3) (L 67) (L 90) (L 107) (L 51) (L 19)) (L 180) (L 67) (L 74) (L 43) (L 59) (L 107) (L 74) (L 82)) (L 51) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 293) (L 11) (L 35) (L 50) (L 50) (L 11) (L 19) (L 29) (L 35))) (B (B (B (B (B (B (B 
      (B (B (B (B (B (B (L 798) (L 268) (L 267) (L 3) (L 284) (L 115) (L 243) (L 171) (L 162)) (L 252) (L 251) (L 3) (L 268) (L 107) (L 227) (L 163) (L 154)) (L 236) (L 235) (L 3) (L 291) (L 99) (L 211) (L 155) (L 146)) (L 220) (L 219) (L 3) (L 236) (L 91) (L 195) (L 147) (L 138)) (L 204) (L 203) (L 3) (L 148) (L 83) (L 179) (L 139) (L 130)) (L 188) (L 187) (L 3) (L 219) (L 75) (L 163) (L 243) (L 122)) (L 116) (L 293) (L 3) (L 188) (L 67) (L 147) (L 114) (L 19)) (L 147) (L 98) (L 3) (L 252) (L 59) (L 131) (L 115) (L 106)) (L 140) (L 139) (L 3) (L 147) (L 51) (L 115) (L 83) (L 98)) (L 164) (L 164) (L 3) (L 90) (L 43) (L 123) (L 100) (L 19)) (L 131) (L 83) (L 3) (L 50) (L 35) (L 116) (L 92) (L 50)) (L 75) (L 91) (L 3) (L 43) (L 27) (L 43) (L 19) (L 74)) (L 51) (L 19) (L 3) (L 19) (L 11) (L 44) (L 42) (L 42)) (B (B (L 431) (L 43) (L 100) (L 3) (L 59) (L 107) (L 59) (L 51) (L 74)) (L 83) (L 115) (L 3) (L 10) (L 51) (L 10) (L 18) (L 66)) (B (B (B (B (B (B (L 421) (L 98) (L 131) (L 3) (L 68) (L 147) (L 98) (L 106) (L 19)) (L 83) (L 115) (L 3) (L 147) (L 220) (L 148) (L 51) (L 98)) (L 67) (L 131) (L 3) (L 67) (L 179) (L 155) (L 43) (L 19)) (L 83) (L 50) (L 3) (L 44) (L 75) (L 59) (L 82) (L 19)) (L 35) (L 66) (L 3) (L 51) (L 35) (L 92) (L 51) (L 74)) (L 19) (L 19) (L 3) (L 83) (L 11) (L 51) (L 11) (L 52)) (B (L 261) (L 20) (L 18) (L 42) (L 42) (L 75) (L 27) (L 91) (L 27)) 
      (B (L 383) (L 59) (L 18) (L 3) (L 66) (L 11) (L 67) (L 83) (L 11)) (L 229) (L 229) (L 229)) (B (L 229) (L 27) (L 19) (L 3) (L 19) (L 11) (L 83) (L 34) (L 34)) (L 99) (L 99) (B (B (L 147) (L 75) (L 58) (L 3) (L 66) (L 51) (L 51) (L 27) (L 26)) (L 59) (L 18) (L 34) (L 26) (L 76) (L 58) (L 51) (L 148)) (B (B (B (B (B (B (B (L 324) (L 123) (L 211) (L 3) (L 195) (L 67) (L 155) (L 115) (L 106)) (L 107) (L 179) (L 98) (L 171) (L 59) (L 139) (L 107) (L 19)) (L 83) (L 123) (L 3) (L 82) (L 51) (L 90) (L 171) (L 82)) (L 99) (L 139) (L 3) (L 107) (L 43) (L 75) (L 21) (L 82)) (L 59) (L 156) (L 3) (L 101) (L 50) (L 50) (L 76) (L 19)) (L 108) (L 43) (L 34) (L 66) (L 27) (L 43) (L 34) (L 43)) (L 43) (L 18) (L 3) (L 51) (L 11) (L 26) (L 35) (L 58)) (B (L 278) (L 18) (L 99) (L 3) (L 68) (L 83) (L 20) (L 34) (L 18)) (B (L 335) (L 27) (L 18) (L 3) (L 58) (L 26) (L 76) (L 18) (L 66)) (B (L 66) (L 34) (L 34) (L 66) (L 66) (L 66) (L 58) (L 66) (L 66))) (B 
      (B (B (B (B (B (B (B (B (B (B (L 646) (L 292) (L 100) (L 3) (L 100) (L 99) (L 203) (L 139) (L 98)) (L 268) (L 92) (L 3) (L 92) (L 91) (L 187) (L 131) (L 90)) (L 244) (L 227) (L 3) (L 84) (L 83) (L 171) (L 123) (L 82)) (L 220) (L 195) (L 3) (L 76) (L 75) (L 155) (L 115) (L 74)) (L 187) (L 68) (L 3) (L 68) (L 67) (L 139) (L 107) (L 66)) (L 188) (L 155) (L 3) (L 60) (L 59) (L 123) (L 163) (L 58)) (L 147) (L 52) (L 3) (L 52) (L 51) (L 107) (L 82) (L 50)) (L 115) (L 66) (L 3) (L 74) (L 43) (L 75) (L 131) (L 42)) (L 115) (L 36) (L 3) (L 66) (L 35) (L 115) (L 52) (L 34)) (L 83) (L 28) (L 3) (L 28) (L 27) (L 27) (L 19) (L 26)) (L 44) (L 44) (L 58) (L 18) (L 58) (L 58) (L 26) (L 26)) (B (L 58) (L 58) (L 50) (L 18) (L 10) (L 67) (L 10) (L 124) (L 76)) (B (B (B (L 261) (L 51) (L 35) (L 66) (L 115) (L 43) (L 34) (L 75) (L 19)) (L 35) (L 27) (L 3) (L 50) (L 91) (L 26) (L 99) (L 50)) (L 60) (L 27) (L 3) (L 18) (L 11) (L 13) (L 11) (L 26)) (L 165) (L 165) (L 165) (L 124) (L 124)) (B (L 124) (L 239) (L 239) 
      (B (L 295) (L 20) (L 42) (L 3) (L 50) (L 11) (L 13) (L 58) (L 58)) (B (L 58) (L 58) (L 42) (L 26) (L 58) (L 58) (L 18) (L 58) (L 58)) (B (L 246) (L 75) (L 42) (L 3) (L 83) (L 11) (L 18) (L 19) (L 50)) (L 83) (B (L 148) (L 52) (L 42) (L 3) (L 26) (L 51) (L 43) (L 11) (L 140)) (B (L 99) (L 11) (L 42) (L 3) (L 60) (L 11) (L 28) (L 19) (L 43))) (L 100) (L 100) (L 100) (B (B (B (L 335) (B (L 74) (L 42) (L 74) (L 74) (L 74) (L 74) (L 74) (L 74) (L 74)) (B (B (B (L 244) (L 244) (L 107) (L 3) (L 180) (L 82) (L 99) (L 99) (L 19)) (L 59) (L 51) (L 66) (L 91) (L 147) (L 123) (L 66) (L 74)) (L 115) (L 35) (L 3) (L 10) (L 196) (L 10) (L 18) (L 66)) (B (L 318) (L 19) (L 19) (L 3) (L 35) (L 11) (L 42) (L 11) (L 91)) (B (L 383) (L 20) (L 18) (L 3) (L 50) (L 50) (L 50) (L 50) (L 50)) (B (L 261) (L 35) (L 18) (L 3) (L 66) (L 11) (L 59) (L 51) (L 11)) 
      (B (B (L 293) (L 66) (L 27) (L 3) (L 42) (L 91) (L 26) (L 58) (L 34)) (L 18) (L 43) (L 3) (L 131) (L 35) (L 27) (L 35) (L 18)) (B (B (B (B (B (B (B (B (L 719) (L 172) (L 171) (L 3) (L 147) (L 243) (L 188) (L 91) (L 122)) (L 187) (L 155) (L 3) (L 114) (L 187) (L 124) (L 122) (L 122)) (L 106) (L 139) (L 3) (L 108) (L 317) (L 172) (L 75) (L 19)) (L 171) (L 116) (L 3) (L 123) (L 139) (L 131) (L 98) (L 98)) (L 131) (L 66) (L 3) (L 74) (L 74) (L 74) (L 74) (L 74)) (L 123) (L 68) (L 3) (L 107) (L 91) (L 82) (L 59) (L 19)) (L 77) (L 108) (L 3) (L 50) (L 67) (L 68) (L 74) (L 35)) (L 35) (L 18) (L 3) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (B (L 220) (L 19) (L 35) (L 3) (L 26) (L 27) (L 27) (L 74) (L 69)) (L 11) (L 42) (L 3) (L 35) (L 11) (L 19) (L 115) (L 59))) (B (B (L 196) (L 34) (L 58) (L 3) (L 66) (L 27) (L 34) (L 50) (L 50)) (L 34) (L 19) (L 3) (L 58) (L 11) (L 28) (L 43) (L 35)) (B (L 115) (L 115) (L 91) (L 3) (L 10) (L 107) (L 10) (L 18) (L 45)) 
      (B (B (B (L 293) (L 91) (L 100) (L 74) (L 204) (L 50) (L 43) (L 35) (L 19)) (L 83) (L 67) (L 34) (L 42) (L 35) (L 13) (L 34) (L 123)) (L 19) (L 19) (L 3) (L 43) (L 11) (L 26) (L 11) (L 58)) (B (B (B (L 431) (L 50) (L 75) (L 3) (L 92) (L 107) (L 59) (L 107) (L 34)) (L 43) (L 67) (L 66) (L 66) (L 139) (L 51) (L 27) (L 26)) (L 26) (L 18) (L 3) (L 42) (L 42) (L 42) (L 34) (L 42)) (L 99) (B (L 123) (L 18) (L 83) (L 3) (L 50) (L 35) (L 123) (L 12) (L 18)) (L 50) (L 148)) (B (L 287) (L 18) (L 27) (L 3) (L 53) (L 11) (L 59) (L 12) (L 18)) (B (B (B (B (L 82) (L 82) (L 82) (L 82) (L 82) (L 82) (L 74) (L 82) (L 42)) (L 84) (L 91) (L 3) (L 74) (L 74) (L 74) (L 74) (L 34)) (L 58) (L 34) (L 3) (L 35) (L 50) (L 66) (L 34) (L 26)) (L 34) (L 34) (L 26) (L 10) (L 75) (L 10) (L 68) (L 26)) (L 198) (B (L 58) (L 26) (L 58) (L 58) (L 58) (L 42) (L 18) (L 58) (L 58)) (B (B 
      (B (L 74) (L 34) (L 74) (L 74) (L 74) (L 74) (L 66) (L 74) (L 74)) (L 26) (L 36) (L 3) (L 36) (L 27) (L 124) (L 21) (L 101)) (L 51) (L 35) (L 26) (L 91) (L 42) (L 18) (L 50) (L 26)) (B (B (B (L 74) (L 34) (L 74) (L 74) (L 66) (L 66) (L 50) (L 34) (L 50)) (L 26) (L 51) (L 3) (L 67) (L 37) (L 99) (L 26) (L 51)) (L 27) (L 100) (L 18) (L 35) (L 42) (L 52) (L 35) (L 189)) (L 50) (L 50)) (B (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 50) (L 198))) (B (B (L 239) (L 239) (L 165) (L 165) (L 165) (L 165) (L 124) (B (L 148) (L 20) (L 18) (L 34) (L 34) (L 26) (L 34) (L 18) (L 58)) (B (L 58) (L 58) (L 42) (L 58) (L 58) (L 50) (L 58) (L 58) (L 26))) (L 191) (L 158) (L 191) (B (L 83) (L 83) (L 158) (L 3) (L 18) (L 124) (L 42) (L 19) (L 27)) (L 67) (B (L 83) (L 83) (L 67) (L 3) (L 91) (L 26) (L 26) (L 67) (L 20)) (B (L 165) (L 18) (L 75) (L 34) (L 42) (L 84) (L 51) (L 34) (L 18)) (B (B (B 
      (B (L 196) (L 35) (L 42) (L 3) (L 84) (L 99) (L 123) (L 66) (L 19)) (L 27) (L 34) (L 3) (L 75) (L 67) (L 28) (L 115) (L 19)) (L 19) (L 26) (L 3) (L 75) (L 50) (L 51) (L 52) (L 91)) (L 11) (L 27) (L 26) (L 26) (L 11) (L 42) (L 34) (L 36))) (B (B (B (B (B (L 261) (L 261) (L 261) (L 261) (L 261) (B (L 301) (L 139) (L 18) (L 3) (L 27) (L 11) (L 35) (L 52) (L 74)) (B (L 147) (L 18) (L 36) (L 3) (L 59) (L 35) (L 27) (L 58) (L 18)) (L 196) (L 196)) (B (B (L 228) (L 51) (L 75) (L 3) (L 51) (L 27) (L 51) (L 19) (L 74)) (L 140) (L 19) (L 3) (L 19) (L 11) (L 59) (L 50) (L 50)) (B (L 383) (L 83) (L 66) (L 3) (L 10) (L 59) (L 10) (L 18) (L 28)) (B (B (B (L 244) (L 51) (L 91) (L 3) (L 147) (L 188) (L 107) (L 35) (L 19)) (L 35) (L 148) (L 3) (L 67) (L 35) (L 44) (L 74) (L 123)) (L 19) (L 58) (L 3) (L 66) (L 11) (L 51) (L 11) (L 107)) (B 
      (B (B (L 244) (L 131) (L 82) (L 3) (L 58) (L 67) (L 83) (L 43) (L 34)) (L 59) (L 60) (L 3) (L 172) (L 99) (L 91) (L 27) (L 26)) (L 67) (L 18) (L 50) (L 50) (L 132) (L 27) (L 75) (L 27)) (B (B (L 366) (L 43) (L 99) (L 3) (L 92) (L 27) (L 83) (L 99) (L 35)) (L 43) (L 18) (L 3) (L 27) (L 11) (L 35) (L 92) (L 66)) (B (B (B (L 244) (L 58) (L 35) (L 3) (L 82) (L 116) (L 34) (L 67) (L 19)) (L 99) (L 27) (L 3) (L 99) (L 59) (L 26) (L 19) (L 34)) (L 18) (L 36) (L 3) (L 51) (L 35) (L 27) (L 50) (L 18)) (B (L 261) (L 51) (L 18) (L 58) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 74) (L 74) (L 74) (L 50) (L 50) (L 74) (L 66) (L 58) (L 74))) (B (L 229) (L 84) (L 19) (L 3) (L 19) (L 11) (L 51) (L 42) (L 42)) (B (L 335) (L 36) (L 58) (L 3) (L 10) (L 51) (L 10) (L 18) (L 28)) (B (B (B (B 
      (B (L 357) (L 82) (L 115) (L 3) (L 139) (L 179) (L 82) (L 90) (L 19)) (L 67) (L 107) (L 3) (L 67) (L 116) (L 139) (L 43) (L 82)) (L 107) (L 50) (L 3) (L 44) (L 75) (L 59) (L 35) (L 19)) (L 35) (L 131) (L 3) (L 51) (L 35) (L 116) (L 66) (L 180)) (L 19) (L 50) (L 3) (L 58) (L 11) (L 172) (L 66) (L 66)) (L 287) (L 99) (L 148) (B (L 180) (L 115) (L 18) (L 50) (L 26) (L 26) (L 26) (L 18) (L 26)) (B (L 229) (L 11) (L 59) (L 42) (L 42) (L 11) (L 58) (L 50) (L 75))) (B (B (B (L 261) (L 148) (L 99) (L 3) (L 66) (L 35) (L 43) (L 99) (L 19)) (L 91) (L 59) (L 3) (L 34) (L 27) (L 51) (L 19) (L 34)) (L 27) (L 19) (L 3) (L 19) (L 11) (L 43) (L 34) (L 34)) (L 83) (L 239) (B (L 295) (L 75) (L 18) (L 34) (L 26) (L 84) (L 99) (L 43) (L 43)) (B (B (B (L 326) (L 116) (L 75) (L 3) (L 131) (L 50) (L 50) (L 91) (L 66)) (L 51) (L 43) (L 34) (L 60) (L 27) (L 43) (L 34) (L 43)) (L 36) (L 18) (L 3) (L 50) (L 11) (L 26) (L 35) (L 11)) (B (B (B (L 318) (L 60) (L 35) (L 50) (L 50) (L 92) (L 34) (L 58) (L 42)) (L 75) (L 27) (L 3) (L 67) (L 156) (L 26) (L 19) (L 42)) (L 18) (L 83) (L 3) (L 108) (L 59) (L 50) (L 34) (L 18)) (B (B (L 335) (L 83) (L 42) (L 42) (L 35) (L 58) (L 43) (L 34) (L 59)) (L 27) (L 18) (L 42) (L 58) (L 26) (L 58) (L 18) (L 58)) 
      (B (L 58) (L 34) (L 34) (L 42) (L 58) (L 11) (L 19) (L 36) (L 35))) (B (B (L 238) (L 91) (L 59) (L 3) (L 50) (L 27) (L 27) (L 19) (L 26)) (L 36) (L 50) (L 50) (L 18) (L 50) (L 50) (L 26) (L 26)) (L 199) (L 199) (L 199) (L 199) (L 199) (L 158) (L 199)) (L 143) (L 143) (B (L 199) (L 199) (L 199) (L 199) (L 108) (L 108) (L 67) (L 108) (L 108)) (L 76) (L 76) (B (L 42) (L 42) (L 42) (L 42) (L 42) (L 42) (L 42) (L 166) (L 166))) (B (B (L 166) (L 166) (L 166) (L 158) (L 166) (L 166) (L 166) (L 191) (L 133)) (B (L 133) (L 51) (L 51) (L 18) (L 101) (L 11) (L 67) (L 26) (L 27)) (B (B (L 50) (L 50) (L 50) (L 26) (L 42) (L 50) (L 50) (L 35) (L 20)) (L 61) (L 83) (L 3) (L 10) (L 50) (L 10) (L 50) (L 50)) (L 34) (L 34) (L 34) (L 34) (L 34) (L 34)) (L 35) (B (L 143) (B (L 199) (L 18) (L 59) (L 3) (L 36) (L 11) (L 26) (L 12) (L 18)) (B (B (B (L 295) (L 59) (L 42) (L 3) (L 50) (L 75) (L 59) (L 75) (L 34)) (L 75) (L 67) (L 3) (L 29) (L 34) (L 42) (L 28) (L 26)) (L 34) (L 34) (L 3) (L 10) (L 42) (L 10) (L 42) (L 42)) 
      (B (L 42) (L 26) (L 42) (L 34) (L 42) (L 42) (L 84) (L 11) (L 109)) (B (B (L 91) (L 91) (L 42) (L 3) (L 26) (L 67) (L 27) (L 35) (L 59)) (L 21) (L 30) (L 3) (L 34) (L 34) (L 18) (L 52) (L 28)) (B (L 166) (L 60) (L 92) (L 3) (L 26) (L 11) (L 18) (L 19) (L 11)) (B (L 133) (L 27) (L 26) (L 18) (L 52) (L 27) (L 13) (L 34) (L 35)) (L 126) (L 76)) (B (L 76) (L 126) (L 126) (L 101) (L 101) (L 101) (L 101) (B (L 34) (L 34) (L 12) (L 26) (L 28) (L 43) (L 51) (L 11) (L 52)) (B (B (L 247) (L 19) (L 36) (L 34) (L 35) (L 27) (L 60) (L 42) (L 83)) (L 11) (L 34) (L 26) (L 19) (L 11) (L 13) (L 86) (L 53))) (B (L 143) (B (L 67) (L 67) (L 19) (L 26) (L 34) (L 11) (L 44) (L 35) (L 100)) (B (L 100) (L 19) (L 52) (L 26) (L 10) (L 34) (L 10) (L 18) (L 27)) (B (B (L 165) (L 44) (L 34) (L 3) (L 28) (L 27) (L 13) (L 21) (L 93)) (L 84) (L 19) (L 3) (L 26) (L 11) (L 34) (L 11) (L 60)) (B (L 166) (L 20) (L 18) (L 3) (L 26) (L 26) (L 100) (L 59) (L 21)) (L 26) 
      (B (L 133) (L 18) (L 133) (L 3) (L 69) (L 84) (L 20) (L 43) (L 18)) (B (B (L 50) (L 42) (L 50) (L 50) (L 35) (L 101) (L 59) (L 34) (L 84)) (L 20) (L 18) (L 3) (L 19) (L 101) (L 44) (L 18) (L 84)) (B (L 67) (L 26) (L 37) (L 3) (L 77) (L 11) (L 19) (L 75) (L 19))) (B (L 51) (B (B (L 83) (L 43) (L 99) (L 3) (L 34) (L 34) (L 42) (L 26) (L 35)) (L 60) (L 34) (L 18) (L 27) (L 11) (L 26) (L 27) (L 51)) (B (L 166) (L 35) (L 67) (L 34) (L 10) (L 52) (L 10) (L 36) (L 26)) (B (B (L 165) (L 42) (L 34) (L 26) (L 59) (L 124) (L 76) (L 44) (L 51)) (L 35) (L 12) (L 3) (L 34) (L 11) (L 76) (L 11) (L 43)) (B (B (B (L 99) (L 99) (L 50) (L 42) (L 42) (L 59) (L 59) (L 36) (L 19)) (L 38) (L 70) (L 3) (L 27) (L 52) (L 92) (L 42) (L 42)) (L 19) (L 27) (L 26) (L 18) (L 34) (L 35) (L 19) (L 35)) (L 143) (L 76) (B (B (L 124) (L 28) (L 26) (L 3) (L 51) (L 42) (L 35) (L 43) (L 59)) (L 18) (L 43) (L 3) (L 67) (L 60) (L 51) (L 26) (L 18)) 
      (B (B (B (B (L 115) (L 35) (L 42) (L 3) (L 50) (L 43) (L 100) (L 58) (L 19)) (L 27) (L 34) (L 3) (L 42) (L 35) (L 28) (L 116) (L 19)) (L 42) (L 26) (L 3) (L 35) (L 34) (L 34) (L 84) (L 27)) (L 11) (L 43) (L 3) (L 27) (L 11) (L 28) (L 34) (L 43))) (B (B (L 191) (B (B (L 303) (L 34) (L 50) (L 3) (L 59) (L 27) (L 34) (L 19) (L 75)) (L 92) (L 19) (L 3) (L 19) (L 11) (L 91) (L 42) (L 59)) (L 67) (B (L 206) (L 34) (L 34) (L 50) (L 50) (L 50) (L 26) (L 50) (L 42)) (B (L 50) (L 26) (L 18) (L 3) (L 36) (L 84) (L 60) (L 51) (L 42)) (B (B (L 246) (L 51) (L 34) (L 3) (L 67) (L 27) (L 84) (L 50) (L 116)) (L 35) (L 18) (L 3) (L 69) (L 11) (L 34) (L 34) (L 26)) (B (B (L 58) (L 50) (L 58) (L 58) (L 93) (L 51) (L 26) (L 19) (L 83)) (L 18) (L 35) (L 3) (L 116) (L 35) (L 20) (L 35) (L 18)) (B 
      (B (B (B (B (L 366) (L 189) (L 67) (L 3) (L 59) (L 131) (L 66) (L 74) (L 19)) (L 99) (L 59) (L 3) (L 66) (L 99) (L 58) (L 74) (L 74)) (L 58) (L 92) (L 3) (L 43) (L 84) (L 59) (L 75) (L 19)) (L 83) (L 58) (L 58) (L 58) (L 58) (L 58) (L 58) (L 50)) (L 42) (L 18) (L 34) (L 34) (L 26) (L 51) (L 18) (L 44)) (L 133)) (B (L 133) (L 18) (L 44) (L 3) (L 34) (L 11) (L 67) (L 12) (L 18)) (B (B (L 124) (L 51) (L 68) (L 3) (L 36) (L 42) (L 13) (L 28) (L 26)) (L 35) (L 29) (L 3) (L 10) (L 76) (L 10) (L 35) (L 19)) (B (B (B (L 107) (L 107) (L 43) (L 3) (L 52) (L 59) (L 42) (L 42) (L 50)) (L 102) (L 68) (L 34) (L 34) (L 34) (L 91) (L 91) (L 42)) (L 67) (L 12) (L 26) (L 26) (L 26) (L 13) (L 11) (L 19)) (B (B (B (L 156) (L 67) (L 50) (L 3) (L 34) (L 59) (L 35) (L 42) (L 42)) (L 60) (L 42) (L 3) (L 26) (L 165) (L 27) (L 43) (L 68)) (L 101) (L 126) (L 3) (L 84) (L 34) (L 18) (L 52) (L 35)) (B (B 
      (B (B (B (B (L 366) (L 58) (L 180) (L 3) (L 115) (L 59) (L 13) (L 66) (L 66)) (L 50) (L 156) (L 3) (L 99) (L 51) (L 123) (L 58) (L 58)) (L 42) (L 173) (L 3) (L 83) (L 43) (L 132) (L 50) (L 50)) (L 34) (L 140) (L 50) (L 67) (L 35) (L 13) (L 42) (L 42)) (L 26) (L 92) (L 3) (L 101) (L 42) (L 43) (L 76) (L 51)) (L 27) (L 85) (L 3) (L 27) (L 34) (L 18) (L 19) (L 11)) (L 101) (L 101) (L 76)) (B (B (L 75) (L 67) (L 75) (L 75) (L 108) (L 108) (L 108) (B (L 206) (L 51) (L 18) (L 3) (L 19) (L 26) (L 36) (L 18) (L 42)) (B (L 124) (L 11) (L 28) (L 3) (L 43) (L 11) (L 26) (L 43) (L 42))) (B (B (L 83) (L 27) (L 45) (L 3) (L 35) (L 108) (L 59) (L 19) (L 59)) (L 26) (L 18) (L 26) (L 26) (L 26) (L 26) (L 18) (L 20)) (B (B (L 247) (L 42) (L 61) (L 3) (L 92) (L 45) (L 44) (L 26) (L 51)) (L 36) (L 43) (L 3) (L 10) (L 37) (L 10) (L 19) (L 27)) (L 151) (L 151) (L 151) (L 151) (L 151) (L 151)))
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem far1 : Far 1 12 2 := by
  apply runMixed
    (B (B (B (B (L 375) (L 375) (B (L 439) (L 92) (L 74) (L 439) (L 165) (L 439) (L 174) (L 220) (L 220)) (B (L 220) (L 220) (L 247) (L 174) (L 74) (L 386) (L 147) (L 156) (L 83)) (B (B (B (B (L 366) (L 366) (L 302) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 375) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 174) (L 596) (L 302) (L 229) (L 523) (L 267) (L 174) (L 74)) (L 311) (L 156) (L 212) (L 302) (L 229) (L 92) (L 311) (L 165)) (L 302) (B (L 293) (L 293) (L 83) (L 110) (L 83) (L 366) (L 75) (L 220) (L 220)) (B (B (B 
      (B (L 375) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 276) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 238) (L 229) (L 110) (L 267) (L 331) (L 147) (L 74)) (L 156) (L 130) (L 119) (L 74) (L 156) (L 183) (L 138) (L 138)) (B (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138))) (L 375) (L 375) (L 375) (L 220) (L 220) (L 220) (B (B (B (B (L 375) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 276) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 238) (L 229) (L 110) (L 267) (L 404) (L 147) (L 74)) (L 156) (L 311) (L 119) (L 74) (L 156) (L 183) (L 138) (L 138)) (B (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138))) (B (B (B (B (L 375) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 340) (L 156) (L 220) (L 220) (L 220) (L 119) (L 74)) (L 119) (L 148) (L 302) (L 110) (L 375) (L 220) (L 220) (L 74)) (L 247) (L 83) (L 110) (L 83) (L 147) (L 147) (L 212) (L 174)) (B (B (B (B 
      (B (B (B (L 0) (L 1044) (L 247) (L 156) (L 110) (L 174) (L 229) (L 532) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 366) (L 156) (L 110) (L 174) (L 229) (L 293) (L 74)) (L 229) (L 156) (L 147) (L 147) (L 183) (L 156) (L 238) (L 74)) (L 92) (L 74) (L 148) (L 165) (L 238) (L 174) (L 311) (L 229)) (B (B (B (B (B (B (B (L 0) (L 523) (L 247) (L 156) (L 1099) (L 174) (L 229) (L 523) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 311) (L 156) (L 110) (L 174) (L 229) (L 284) (L 74)) (L 220) (L 220) (L 220) (L 220) (L 459) (L 459) (L 147) (L 74)) (L 331) (L 331) (L 174) (L 74) (L 311) (L 147) (L 156) (L 83)) (B (B (B (B (L 366) (L 366) (L 302) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 523) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 174) (L 404) (L 311) (L 229) (L 285) (L 294) (L 174) (L 74)) (L 247) (L 156) (L 220) (L 220) (L 220) (L 92) (L 267) (L 165)) (B 
      (B (B (B (B (B (B (L 0) (L 1309) (L 247) (L 156) (L 669) (L 174) (L 229) (L 733) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 669) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 238) (L 130) (L 229) (L 110) (L 284) (L 284) (L 147) (L 74)) (L 220) (L 220) (B (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138))) (B (B (L 366) (L 366) (L 302) (L 302) (L 110) (L 366) (L 366) (L 238) (L 74)) (L 203) (L 83) (L 110) (L 83) (L 229) (L 174) (L 366) (L 147)) (L 302) (B (L 375) (L 229) (L 156) (L 293) (L 74) (L 293) (L 293) (L 293) (L 83)) (B (L 147) (L 147) (L 165) (L 302) (L 174) (L 220) (L 211) (L 211) (L 211)) (L 147) (B (L 211) (L 147) (L 83) (L 211) (L 83) (L 211) (L 211) (L 340) (L 139)) (B (B (B 
      (B (B (B (B (L 0) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 660) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 258) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 302) (L 229) (L 110) (L 375) (L 375) (L 147) (L 74)) (L 130) (L 147) (L 147) (L 74) (L 220) (L 220) (L 110) (L 83)) (B (B (L 302) (L 174) (L 194) (L 220) (L 220) (L 220) (L 220) (L 174) (L 74)) (L 302) (L 165) (L 229) (L 194) (L 431) (L 92) (L 247) (L 165)))
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem far2 : Far 2 12 2 := by
  apply runMixed
    (B (B (L 375) (L 375) (B (L 220) (L 211) (L 74) (L 211) (L 211) (L 211) (L 211) (L 211) (L 211)) (L 147) (B (L 211) (L 211) (L 156) (L 311) (L 194) (L 229) (L 92) (L 375) (L 165)) (B (B (L 439) (L 119) (L 439) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 238) (L 229) (L 110) (L 267) (L 194) (L 147) (L 74)) (B (L 220) (L 220) (L 83) (L 110) (L 83) (L 238) (L 75) (L 229) (L 366)) (B (L 366) (L 156) (L 366) (L 238) (L 74) (L 156) (L 293) (L 138) (L 138)) (B (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138))) (B (B (L 220) (L 220) (L 148) (L 247) (L 110) (L 267) (L 340) (L 119) (L 74)) (L 293) (L 83) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138)) (B (L 138) (L 138) (L 74) (L 138) (L 138) (L 220) (L 220) (L 247) (L 110)) (B (B 
      (B (B (B (B (B (L 0) (L 1044) (L 247) (L 156) (L 110) (L 174) (L 229) (L 1044) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 532) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 238) (L 340) (L 229) (L 110) (L 331) (L 247) (L 147) (L 74)) (L 303) (L 212) (L 119) (L 74) (L 247) (L 375) (L 110) (L 83)) (B (B (L 293) (L 293) (L 293) (L 293) (L 229) (L 293) (L 293) (L 174) (L 74)) (L 174) (L 165) (L 247) (L 147) (L 147) (L 92) (L 229) (L 156)) (L 375) (L 375) (L 220) (L 220))
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem far3 : Far 3 12 2 := by
  apply runMixed
    (B (L 220) (B (L 284) (L 284) (L 83) (L 110) (L 83) (L 139) (L 75) (L 229) (L 130)) (B (B (L 375) (L 229) (L 156) (L 147) (L 147) (L 183) (L 156) (L 366) (L 74)) (L 92) (L 74) (L 285) (L 165) (L 203) (L 229) (L 147) (L 147)) (B (B (B (L 366) (L 366) (L 366) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 238) (L 229) (L 110) (L 375) (L 375) (L 147) (L 74)) (L 156) (L 477) (L 119) (L 74) (L 156) (L 183) (L 138) (L 138)) (B (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138)) (B (B (B (B (B (B 
      (B (L 0) (L 514) (L 247) (L 156) (L 1035) (L 174) (L 229) (L 587) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 395) (L 156) (L 220) (L 220) (L 220) (L 119) (L 74)) (L 119) (L 148) (L 157) (L 110) (L 211) (L 211) (L 211) (L 74)) (L 147) (B (L 220) (L 220) (L 156) (L 119) (L 74) (L 183) (L 302) (L 110) (L 83)) (B (L 147) (L 147) (L 165) (L 212) (L 174) (L 267) (L 92) (L 148) (L 165)))
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem far4 : Far 4 12 2 := by
  apply runMixed
    (B (B (B (B (L 366) (L 366) (L 302) (L 366) (L 366) (L 366) (L 439) (L 439) (L 439)) (L 375) (L 375) (B (L 220) (L 220) (L 247) (L 174) (L 74) (L 302) (L 147) (L 156) (L 83)) (B (B (B (B (L 366) (L 366) (L 302) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 375) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 174) (L 322) (L 302) (L 229) (L 340) (L 267) (L 174) (L 74)) (L 75) (L 156) (L 212) (L 614) (L 229) (L 92) (L 203) (L 165)) (B (B (L 302) (L 302) (L 340) (L 156) (L 110) (L 174) (L 229) (L 366) (L 74)) (L 302) (L 302) (L 229) (L 110) (L 293) (L 293) (L 147) (L 74)) (B (L 293) (L 293) (L 83) (L 110) (L 83) (L 375) (L 311) (L 220) (L 220)) (B (B (L 375) (L 119) (L 238) (L 229) (L 110) (L 267) (L 523) (L 147) (L 74)) (L 156) (L 130) (L 119) (L 74) (L 156) (L 183) (L 138) (L 138)) 
      (B (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138))) (B (B (L 375) (L 119) (L 258) (L 203) (L 110) (L 404) (L 220) (L 220) (L 74)) (L 203) (L 83) (L 220) (L 83) (L 147) (L 147) (L 331) (L 174)) (B (B (B (B (B (B (B (L 0) (L 660) (L 247) (L 156) (L 903) (L 174) (L 229) (L 651) (L 74)) (L 596) (L 247) (L 156) (L 532) (L 174) (L 229) (L 587) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 395) (L 156) (L 110) (L 174) (L 229) (L 293) (L 74)) (L 229) (L 156) (L 147) (L 147) (L 430) (L 156) (L 238) (L 74)) (L 92) (L 74) (L 238) (L 165) (L 366) (L 174) (L 366) (L 229)) (B (L 366) (L 366) (L 302) (L 174) (L 74) (L 366) (L 147) (L 156) (L 83)) (B (L 293) (L 293) (L 156) (L 293) (L 293) (L 229) (L 92) (L 302) (L 165)) (B (B (B 
      (B (B (B (B (L 0) (L 587) (L 247) (L 156) (L 1236) (L 174) (L 229) (L 587) (L 74)) (L 523) (L 247) (L 156) (L 1108) (L 174) (L 229) (L 523) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 311) (L 156) (L 110) (L 174) (L 229) (L 284) (L 74)) (L 220) (L 220) (L 220) (L 220) (L 395) (L 395) (L 147) (L 74)) (B (B (B (B (B (B (B (L 0) (L 587) (L 247) (L 156) (L 1163) (L 174) (L 229) (L 651) (L 74)) (L 523) (L 247) (L 156) (L 459) (L 174) (L 229) (L 587) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 302) (L 302) (L 156) (L 220) (L 220) (L 220) (L 119) (L 74)) (L 119) (L 293) (L 293) (L 293) (L 293) (L 293) (L 293) (L 74)) (L 174) (L 83) (L 110) (L 83) (L 302) (L 75) (L 229) (L 130)) (B (B (B (L 366) (L 366) (L 366) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 238) (L 229) (L 110) (L 366) (L 366) (L 147) (L 74)) (L 156) (L 302) (L 119) (L 74) (L 156) (L 183) (L 138) (L 138)) (L 375)) (B (L 375) (L 147) (L 83) (L 156) (L 83) (L 174) (L 247) (L 220) (L 220)) 
      (B (L 220) (L 92) (L 74) (L 258) (L 165) (L 203) (L 238) (L 229) (L 110)) (B (B (B (B (B (B (B (L 0) (L 1108) (L 247) (L 156) (L 1108) (L 174) (L 229) (L 1108) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 258) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 194) (L 229) (L 110) (L 276) (L 212) (L 147) (L 74)) (L 247) (L 147) (L 147) (L 74) (L 302) (L 174) (L 110) (L 83)) (L 302) (B (L 293) (L 229) (L 156) (L 147) (L 147) (L 366) (L 156) (L 220) (L 74)) (B (B (L 220) (L 220) (L 284) (L 284) (L 284) (L 284) (L 284) (L 284) (L 74)) (L 183) (L 83) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138)) (B (L 375) (L 375) (L 203) (L 238) (L 74) (L 302) (L 276) (L 110) (L 83)) (B (B (L 293) (L 293) (L 293) (L 293) (L 229) (L 293) (L 293) (L 174) (L 74)) (L 174) (L 165) (L 148) (L 147) (L 147) (L 92) (L 220) (L 156)))
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem far5 : Far 5 12 2 := by
  apply runMixed
    (B (B (L 302) (B (L 366) (L 238) (L 83) (L 110) (L 83) (L 147) (L 147) (L 311) (L 174)) (B (B (B (B (B (B (B (L 0) (L 1318) (L 247) (L 156) (L 733) (L 1318) (L 229) (L 724) (L 74)) (L 1190) (L 247) (L 156) (L 669) (L 174) (L 229) (L 660) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 404) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 459) (L 156) (L 110) (L 174) (L 229) (L 293) (L 74)) (L 229) (L 156) (L 147) (L 147) (L 183) (L 156) (L 238) (L 74)) (L 92) (L 74) (L 331) (L 165) (L 302) (L 174) (L 220) (L 220)) (B (L 220) (L 220) (L 247) (L 174) (L 74) (L 139) (L 147) (L 156) (L 83)) (B (B (B 
      (B (L 366) (L 366) (L 302) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 375) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 174) (L 340) (L 302) (L 229) (L 395) (L 322) (L 174) (L 74)) (L 302) (L 156) (L 212) (L 422) (L 229) (L 92) (L 375) (L 165)) (B (B (L 302) (L 302) (L 439) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 130) (L 229) (L 110) (L 293) (L 293) (L 147) (L 74)) (B (L 293) (L 293) (L 83) (L 110) (L 83) (L 139) (L 75) (L 220) (L 220)) (B (B (B (B (L 375) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 523) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 238) (L 229) (L 110) (L 267) (L 375) (L 147) (L 74)) (L 156) (L 375) (L 119) (L 74) (L 156) (L 183) (L 138) (L 138)) (B (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138))) (B (B (B (B (L 375) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 532) (L 156) (L 220) (L 220) (L 220) (L 119) (L 74)) (L 119) (L 148) (L 203) (L 110) (L 311) (L 220) (L 220) (L 74)) (L 212) (L 83) (L 110) (L 83) (L 147) (L 147) (L 340) (L 174)) (B (B 
      (B (B (B (B (B (L 0) (L 1026) (L 247) (L 156) (L 1026) (L 174) (L 229) (L 1026) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 898) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 514) (L 156) (L 110) (L 174) (L 229) (L 293) (L 74)) (L 229) (L 156) (L 147) (L 147) (L 302) (L 156) (L 238) (L 74)) (L 92) (L 74) (L 258) (L 165) (L 293) (L 293) (L 293) (L 229)) (B (L 293) (L 293) (L 276) (L 174) (L 74) (L 238) (L 147) (L 156) (L 83)) (B (B (B (L 366) (L 366) (L 366) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 174) (L 267) (L 276) (L 229) (L 311) (L 541) (L 174) (L 74)) (L 75) (L 156) (L 349) (L 247) (L 229) (L 92) (L 357) (L 165)) (L 293) (L 293) (L 293) (L 293))
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem far6 : Far 6 12 2 := by
  apply runMixed
    (B (L 293) (L 293) (B (L 357) (L 92) (L 74) (L 229) (L 156) (L 439) (L 119) (L 156) (L 110)) (B (L 302) (L 229) (L 156) (L 119) (L 74) (L 183) (L 238) (L 110) (L 83)) (B (L 147) (L 147) (L 165) (L 221) (L 174) (L 422) (L 92) (L 311) (L 165)) (B (B (B (B (B (B (B (L 0) (L 1035) (L 247) (L 156) (L 1035) (L 174) (L 229) (L 1035) (L 74)) (L 907) (L 247) (L 156) (L 110) (L 174) (L 229) (L 907) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 302) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 258) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 174) (L 477) (L 220) (L 220) (L 220) (L 220) (L 174) (L 74)) (B (B (B 
      (B (B (B (B (L 0) (L 971) (L 247) (L 156) (L 971) (L 174) (L 229) (L 523) (L 74)) (L 843) (L 247) (L 156) (L 110) (L 174) (L 229) (L 459) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 459) (L 156) (L 220) (L 220) (L 220) (L 119) (L 74)) (L 119) (L 148) (L 157) (L 110) (L 211) (L 211) (L 211) (L 74)) (L 147) (L 83) (L 156) (L 83) (L 284) (L 284) (L 284) (L 284)) (L 220) (L 220))
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem far8 : Far 8 12 2 := by
  apply runMixed
    (B (B (B (B (L 375) (B (L 439) (L 238) (L 83) (L 110) (L 83) (L 147) (L 147) (L 779) (L 174)) (B (B (L 375) (L 229) (L 156) (L 147) (L 147) (L 183) (L 156) (L 238) (L 74)) (L 92) (L 74) (L 779) (L 165) (L 203) (L 174) (L 220) (L 220)) (B (L 220) (L 220) (L 247) (L 174) (L 74) (L 139) (L 147) (L 156) (L 83)) (B (L 375) (L 311) (L 156) (L 779) (L 302) (L 229) (L 92) (L 311) (L 165)) (B (B (L 302) (L 302) (L 395) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 130) (L 229) (L 110) (L 293) (L 293) (L 147) (L 74)) (B (L 293) (L 293) (L 83) (L 110) (L 83) (L 139) (L 75) (L 220) (L 220)) (B (B 
      (B (B (L 375) (L 375) (L 247) (L 156) (L 311) (L 174) (L 229) (L 1163) (L 74)) (L 1035) (L 1035) (L 156) (L 110) (L 174) (L 229) (L 651) (L 74)) (L 119) (L 238) (L 229) (L 110) (L 267) (L 331) (L 147) (L 74)) (L 156) (L 366) (L 366) (L 74) (L 156) (L 366) (L 138) (L 138)) (B (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138))) (B (B (B (B (L 375) (L 375) (L 247) (L 156) (L 110) (L 174) (L 229) (L 1035) (L 74)) (L 119) (L 375) (L 156) (L 220) (L 220) (L 220) (L 119) (L 74)) (L 119) (L 779) (L 203) (L 110) (L 779) (L 220) (L 220) (L 74)) (L 238) (L 83) (L 110) (L 83) (L 147) (L 147) (L 311) (L 174)) (B (B (B (B (B (B (B (L 0) (L 1172) (L 1172) (L 1172) (L 779) (L 852) (L 1172) (L 1172) (L 74)) (L 1291) (L 1291) (L 156) (L 715) (L 1291) (L 229) (L 1291) (L 74)) (L 1163) (L 247) (L 156) (L 1163) (L 174) (L 229) (L 1163) (L 74)) (L 523) (L 247) (L 156) (L 110) (L 174) (L 229) (L 1035) (L 74)) (L 119) (L 907) (L 156) (L 110) (L 174) (L 229) (L 293) (L 74)) (L 229) (L 156) (L 147) (L 147) (L 183) (L 156) (L 238) (L 74)) (L 92) (L 74) (L 651) (L 165) (L 302) (L 174) (L 220) (L 220)) (L 302) (B (L 366) (L 302) (L 156) (L 366) (L 366) (L 229) (L 92) (L 386) (L 165)) 
      (B (B (L 302) (L 302) (L 779) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 130) (L 229) (L 110) (L 293) (L 293) (L 147) (L 74)) (B (L 293) (L 293) (L 83) (L 110) (L 83) (L 139) (L 75) (L 220) (L 220)) (B (B (B (B (L 375) (L 375) (L 247) (L 156) (L 110) (L 174) (L 229) (L 578) (L 74)) (L 119) (L 587) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 238) (L 229) (L 110) (L 267) (L 375) (L 147) (L 74)) (L 156) (L 130) (L 119) (L 74) (L 156) (L 183) (L 138) (L 138)) (B (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138))) (B (B (B (B (L 375) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 779) (L 156) (L 220) (L 220) (L 220) (L 119) (L 74)) (L 119) (L 651) (L 375) (L 110) (L 311) (L 220) (L 220) (L 74)) (L 258) (L 83) (L 110) (L 83) (L 147) (L 147) (L 459) (L 174)) (B (B (L 366) (L 229) (L 156) (L 147) (L 147) (L 302) (L 156) (L 238) (L 74)) (L 92) (L 74) (L 459) (L 165) (L 293) (L 293) (L 293) (L 229)) (B (L 293) (L 293) (L 459) (L 174) (L 74) (L 238) (L 147) (L 156) (L 83)) 
      (B (B (B (L 366) (L 366) (L 366) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 174) (L 267) (L 331) (L 229) (L 311) (L 587) (L 174) (L 74)) (L 194) (L 156) (L 267) (L 247) (L 229) (L 92) (L 375) (L 165)) (B (B (B (B (B (B (B (L 0) (L 1163) (L 1163) (L 156) (L 651) (L 1163) (L 229) (L 1163) (L 74)) (L 1035) (L 247) (L 156) (L 587) (L 174) (L 229) (L 1035) (L 74)) (L 907) (L 247) (L 156) (L 110) (L 174) (L 229) (L 907) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 258) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 302) (L 229) (L 110) (L 459) (L 331) (L 147) (L 74)) (B (B (B (B (B 
      (B (B (L 0) (L 1227) (L 1227) (L 156) (L 651) (L 587) (L 229) (L 1227) (L 74)) (L 1099) (L 247) (L 156) (L 587) (L 174) (L 229) (L 523) (L 74)) (L 971) (L 247) (L 156) (L 110) (L 174) (L 229) (L 459) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 302) (L 302) (L 156) (L 220) (L 220) (L 220) (L 119) (L 74)) (L 119) (L 293) (L 293) (L 293) (L 293) (L 293) (L 293) (L 74)) (L 174) (L 83) (L 211) (L 83) (L 211) (L 211) (L 211) (L 211)) (B (L 211) (L 211) (L 211) (L 211) (L 74) (L 156) (L 284) (L 138) (L 138)) (L 220)) (B (L 220) (L 220) (L 83) (L 110) (L 83) (L 238) (L 75) (L 229) (L 130)) (B (B (B (B (B (B (B (L 0) (L 1026) (L 247) (L 156) (L 1026) (L 174) (L 229) (L 1026) (L 74)) (L 898) (L 247) (L 156) (L 110) (L 174) (L 229) (L 898) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 514) (L 156) (L 110) (L 174) (L 229) (L 293) (L 74)) (L 229) (L 156) (L 147) (L 147) (L 183) (L 156) (L 119) (L 74)) (L 92) (L 74) (L 247) (L 165) (L 203) (L 229) (L 147) (L 147)) (B (B (B (L 503) (L 119) (L 503) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 238) (L 229) (L 110) (L 258) (L 267) (L 147) (L 74)) (L 156) (L 451) (L 238) (L 74) (L 156) (L 293) (L 138) (L 138)) (B (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138)) 
      (B (L 220) (L 220) (L 322) (L 247) (L 110) (L 322) (L 130) (L 302) (L 74)) (B (B (B (B (L 439) (L 119) (L 247) (L 156) (L 110) (L 174) (L 229) (L 119) (L 74)) (L 119) (L 578) (L 156) (L 220) (L 220) (L 220) (L 119) (L 74)) (L 119) (L 450) (L 450) (L 110) (L 375) (L 302) (L 238) (L 74)) (L 322) (L 83) (L 110) (L 83) (L 229) (L 174) (L 247) (L 147)) (L 138) (L 138))
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
private theorem far9 : Far 9 12 2 := by
  apply runMixed
    (B (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (L 138) (B (L 202) (L 202) (L 202) (L 202) (L 202) (L 202) (L 202) (L 202) (L 202)))
  decide +kernel

private theorem far : Ready 400000000000 3 := by
  intro n hn
  obtain ⟨d,v,h1,h2,h3,ht⟩ := peel hn
  have hh : Far d 12 2 := by
    interval_cases d
    · exact far1
    · exact far2
    · exact far3
    · exact far4
    · exact far5
    · exact far6
    · contradiction
    · exact far8
    · exact far9
  apply hh v n
  rw [pow_succ, show 400000000000*(10^v*10) = 4*10^12*10^v by ring] at ht
  exact ht

private theorem allPrefixes (p : ℕ) (hp : 1 ≤ p ∧ p ≤ 9 ∧ p ≠ 7) (h4 : 4 ≤ p) : Ready p 3 := by
  obtain ⟨_,hu,hn⟩ := hp
  interval_cases p
  · exact ordinary4 far
  · exact ordinary5 far
  · exact ordinary6 far
  · contradiction
  · exact ordinary8 far
  · exact ordinary9 far

end SparseFour

open SparseFour in
theorem OMA.solution : OMA.R_oeis_a391205_R2_H2_R1_H2_R2.H3 := by
  intro p b c d x y z hp hb hc hd h4 hx hy hz
  exact allPrefixes p hp h4 _
    (appendGap hb hz (appendGap hc hy (appendGap hd hx (Tail.done _))))
