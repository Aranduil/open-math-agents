import OMAStatements.S_oeis_a355971_c2

-- Reduction oeis-a355971-c2.R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A355971

namespace OMA.R_oeis_a355971_c2_R1

/-!
# Diameters, isolated prime patterns and a finite computation

Let a,b,c be the successive gaps and D their sum. A cross-ratio m
means ac=(m-1)bD. Since the middle primes are odd, b is at least two.
The discriminant forces D≥8m−4. For primes greater than three, equality
forces m=2 modulo 3 and gaps 4m−2,2,4m−4 up to reflection.

For this residue class use that optimal shape. Otherwise triple every
gap. The resulting pattern is admissible. The lemma install builds a
progression where every unwanted offset has a fixed proper divisor,
and for every cutoff B there exists a shift where the four desired
values have no prime factor up to B. This is unconditional and does
not rely on a prime tuple conjecture.

The finite certificates below verify all m from 2 through 47
and also 49, 50, 51. Each endpoint has a
Lucas certificate or is small enough for norm_num. Each gap stores one
proper factor per interior position in successive 20-bit blocks, low
block first. The table comes from a segmented sieve, and only the
verified certificates enter the proof.

For the remaining m the two OPEN hypotheses compare counts of rough
values at three cutoffs. The union bound leaves a simultaneous prime
value. The theorem viaLinearForms also gives an independent route from
the corresponding special case of Dickson's conjecture.
-/

open OMA.S_oeis_a355971_c2 Finset

/-- The gap identity forces a sharp minimum diameter. -/
lemma span (a b c m : ℕ) (ha : 0 < a) (hb : 2 ≤ b) (hm : 2 ≤ m)
    (e : a*c = (m-1)*b*(a+b+c)) : 8*m-4 ≤ a+b+c := by
  let D := a+b+c
  have big : b < D := by dsimp [D]; omega
  have bound : (4*(m-1)*b+b)*D + b*D ≤ D*D + b*b := by
    dsimp [D]
    nlinarith only [e, sq_nonneg ((a:ℤ)-c), sq_nonneg ((c:ℤ)-a)]
  have rough : 4*(m-1)*b+b < D := by
    by_contra! hn
    have := Nat.mul_le_mul_right D hn
    nlinarith only [this, bound, Nat.mul_lt_mul_of_pos_left big (by omega : 0 < b)]
  change 8*m-4 ≤ D
  by_cases two : b=2
  · rw [two] at bound rough
    by_contra! h
    have aux : D+1 ≤ 4*(m-1)*2+2+2 := by omega
    nlinarith only [bound, Nat.mul_le_mul_right D aux, show 4 < D by omega]
  · have := Nat.mul_le_mul_left (4*(m-1)) (show 3 ≤ b by omega)
    omega


/-- Rigidity at minimum span. For primes greater than three, equality
forces the scale-two shape up to reversal and m congruent to 2 mod 3. -/
theorem equalityCase (x a b c m : ℕ) (hx : 3 < x) (ha : 0 < a) (hb : 2 ≤ b)
    (hm : 2 ≤ m) (e : a*c = (m-1)*b*(a+b+c)) (eq : a+b+c = 8*m-4)
    (p₁ : x.Prime) (p₂ : (x+a).Prime) (p₃ : (x+a+b).Prime) (p₄ : (x+a+b+c).Prime) :
    b = 2 ∧ m%3 = 2 ∧
    ((a = 4*m-2 ∧ c = 4*m-4) ∨ (a = 4*m-4 ∧ c = 4*m-2)) := by
  have b2 : b = 2 := by
    by_contra ne
    have h : 3 ≤ b := by omega
    have u : 3*(m-1)*(a+b+c) ≤ a*c := by
      rw [e,mul_comm 3]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    have l : a+c < 12*(m-1) := by omega
    have v := Nat.mul_lt_mul_of_pos_right l (show 0 < a+c by omega)
    nlinarith only [u,v, sq_nonneg ((a:ℤ)-c), Nat.zero_le ((m-1)*b)]
  subst b
  have u : (a:ℤ)*c = ((m:ℤ)-1)*2*(a+2+c) := by
    zify [show 1 ≤ m by omega] at e
    exact e
  have v : (a:ℤ)+2+c = 8*m-4 := by omega
  have w : ((a:ℤ)-c-2) * ((a:ℤ)-c+2) = 0 := by
    linear_combination (a+c+2:ℤ)*v - 4*u
  have skip (y : ℕ) (hy : 3 < y) (py : y.Prime) : ¬ 3 ∣ y := by
    intro d
    have := py.eq_one_or_self_of_dvd 3 d
    omega
  have := skip _ hx p₁
  have := skip _ (by omega) p₂
  have := skip _ (by omega) p₃
  have := skip _ (by omega) p₄
  have m3 : m%3=0 ∨ m%3=1 ∨ m%3=2 := by omega
  have x3 : x%3=1 ∨ x%3=2 := by omega
  rcases mul_eq_zero.mp w with h|h <;> rcases m3 with u|u|u <;> rcases x3 with t|t <;> omega

private lemma gap_eq {x y z w m : ℕ} (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (hm : 2 ≤ m) :
    (((x:ℚ) - z) / (x - (w:ℚ))) * ((y - (w:ℚ)) / (y - (z:ℚ))) = m ↔
    (y-x)*(w-z) = (m-1)*(z-y)*(w-x) := by
  have n₁ : (x:ℚ) - w ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show x ≠ w by omega))
  have n₂ : (y:ℚ) - z ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hyz.ne)
  rw [div_mul_div_comm,div_eq_iff (mul_ne_zero n₁ n₂)]
  have h : (y-x)*(w-z) = (m-1)*(z-y)*(w-x) ↔
      ((y:ℚ)-x)*(w-z:ℚ) = ((m:ℚ)-1)*(z-y:ℚ)*(w-x:ℚ) := by
    rw [← Nat.cast_sub hxy.le, ← Nat.cast_sub hzw.le, ← Nat.cast_sub hyz.le,
      ← Nat.cast_sub (show x ≤ w by omega), show (m:ℚ)-1 = ↑(m-1) by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp]
    norm_cast
  rw [h]
  constructor <;> intro g <;> linarith only [g]

private lemma monoP : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem minimumSpan (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m) (e : cr n = m) :
    8*m-4 ≤ Nat.nth Nat.Prime (n+2) - Nat.nth Nat.Prime (n-1) := by
  let P := Nat.nth Nat.Prime
  have hxy : P (n-1) < P n := monoP (by omega)
  have hyz : P n < P (n+1) := monoP (by omega)
  have hzw : P (n+1) < P (n+2) := monoP (by omega)
  have h2 : 2 ≤ P (n+1) - P n := by
    have two : P 0 = 2 := Nat.nth_prime_zero_eq_two
    have : P 0 < P n := monoP hn
    have A : (P n) % 2 = 1 := (Nat.prime_nth_prime n).eq_two_or_odd.resolve_left (by change P n ≠ 2; omega)
    have B : (P (n+1)) % 2 = 1 := (Nat.prime_nth_prime (n+1)).eq_two_or_odd.resolve_left (by change P (n+1) ≠ 2; omega)
    omega
  have g := (gap_eq hxy hyz hzw hm).mp e
  rw [show P (n+2)-P (n-1) = P n-P (n-1)+(P (n+1)-P n)+(P (n+2)-P (n+1)) by omega] at g
  exact (span _ _ _ _ (Nat.sub_pos_of_lt hxy) h2 hm g).trans (by change _ ≤ P (n+2)-P (n-1); omega)


/-- Plant a proper divisor at every forbidden offset without ruining any
allowed residue class at the distinguished offsets. -/
lemma isolate (D : ℕ) (S J : Finset ℕ) (hs : ∀ s ∈ S, s ≤ D)
    (hj : ∀ j ∈ J, j ≤ D ∧ j ∉ S) :
    ∃ a M : ℕ, 0 < M ∧ M < a ∧
      (∀ s ∈ S, Nat.Coprime M (a+s)) ∧
      ∀ j ∈ J, ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q ∣ a+j := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨2,1,by decide,by decide,by simp,by simp⟩
  | @insert j J hj' ih =>
    obtain ⟨hjD, hjS⟩ := hj j (mem_insert_self _ _)
    obtain ⟨a,M,hM,ha,good,bad⟩ := ih (fun i hi => hj i (mem_insert_of_mem hi))
    obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (D+M+1)
    have co : M.Coprime q := (pq.coprime_iff_not_dvd.mpr fun d =>
      (not_le_of_gt (show M < q by omega)) (Nat.le_of_dvd hM d)).symm
    obtain ⟨x,hx,hx'⟩ := Nat.chineseRemainder co a (q-j)
    let y := x+2*(M*q)
    have pos : 0 < M*q := Nat.mul_pos hM pq.pos
    have r : y ≡ a [MOD M] := by
      apply Nat.ModEq.trans _ hx
      dsimp [y]; simp [← mul_assoc, dvd_mul_of_dvd_left (dvd_mul_left M 2) q]
    have r' : y ≡ q-j [MOD q] := by
      apply Nat.ModEq.trans _ hx'
      dsimp [y]; simp [← mul_assoc]
    refine ⟨y,M*q,pos,by dsimp [y]; omega,?_,?_⟩
    · intro s h
      apply Nat.coprime_mul_iff_left.mpr
      constructor
      · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, (r.add_right s).gcd_eq, Nat.gcd_comm]
        exact good s h
      · apply pq.coprime_iff_not_dvd.mpr
        rw [(r'.add_right s).dvd_iff (dvd_refl q)]
        have bound := hs s h
        have ne : s ≠ j := by rintro rfl; contradiction
        rintro ⟨u,hu⟩
        rcases le_or_gt 2 u with hu'|hu'
        · have := Nat.mul_le_mul_left q hu'
          omega
        · interval_cases u <;> simp at hu <;> omega
    · intro i hi
      rcases mem_insert.mp hi with rfl|h
      · refine ⟨q,pq,dvd_mul_left _ _,?_⟩
        rw [(r'.add_right i).dvd_iff (dvd_refl q), Nat.sub_add_cancel (by omega)]
      · obtain ⟨p,hp,d1,d2⟩ := bad i h
        exact ⟨p,hp,dvd_mul_of_dvd_left d1 _, ((r.add_right i).dvd_iff d1).mpr d2⟩

lemma local_test (S : Finset ℕ) (p : ℕ) (_hp : p.Prime) (h : S.card < p) :
    ∃ x : ℕ, ∀ s ∈ S, ¬ p ∣ x+s := by
  obtain ⟨z,hz,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show (S.image (· % p)).card < (range p).card by rw [card_range]; exact card_image_le.trans_lt h)
  refine ⟨p-z,fun s hs hdiv => miss (mem_image.mpr ⟨s,hs,?_⟩)⟩
  have hz' := mem_range.mp hz
  have r : p-z+s ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdiv
  have eq := r.add_right z
  rw [show p-z+s+z = s+p by omega,zero_add] at eq
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hz'] using eq

lemma admissible (m h : ℕ) (hm : 2 ≤ m) (hh : h = if m%3=2 then 2 else 6) :
    ∀ q : ℕ, q.Prime →
      ∃ x : ℕ, ∀ s ∈ ({0,h*(2*m-1),h*(2*m),h*(4*m-2)} : Finset ℕ), ¬ q ∣ x+s := by
  intro q pq
  by_cases large : 5 ≤ q
  · apply local_test _ _ pq
    apply lt_of_le_of_lt _ large
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  have q2 := pq.two_le
  have q4 : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) pq
  rcases (show q=2 ∨ q=3 by omega) with rfl|rfl
  · refine ⟨1,?_⟩
    intro s hs
    simp only [mem_insert,mem_singleton] at hs
    split at hh <;> subst h <;> rcases hs with rfl|rfl|rfl|rfl <;> omega
  · split at hh
    · subst h
      refine ⟨2,?_⟩
      intro s hs
      simp only [mem_insert,mem_singleton] at hs
      rcases hs with rfl|rfl|rfl|rfl <;> omega
    · subst h
      refine ⟨1,?_⟩
      intro s hs
      simp only [mem_insert,mem_singleton] at hs
      rcases hs with rfl|rfl|rfl|rfl <;> omega

/-- Simultaneous local solubility holds even after fixing the
progression used to remove all unwanted primes. -/
lemma avoid (S : Finset ℕ) (a M : ℕ) (ma : M < a) (pos : 0 < M)
    (good : ∀ s ∈ S, Nat.Coprime M (a+s))
    (loc : ∀ q : ℕ, q.Prime → ∃ x : ℕ, ∀ s ∈ S, ¬ q ∣ x+s) (B : ℕ) :
    ∃ t : ℕ, ∀ s ∈ S, B < (a+M*t+s).minFac := by
  have raw (n : ℕ) : ∃ y : ℕ, y ≡ a [MOD M] ∧ a ≤ y ∧
      ∀ s ∈ S, ∀ p : ℕ, p.Prime → p ≤ n → ¬ p ∣ y+s := by
    induction n with
    | zero => exact ⟨a, Nat.ModEq.refl _, le_rfl, fun _ _ _ pp hn => by have := pp.pos; omega⟩
    | succ n ih =>
      obtain ⟨y,mod,ay,ok⟩ := ih
      by_cases live : (n+1).Prime ∧ ¬ (n+1) ∣ M
      · have pp := live.1
        obtain ⟨z,hz⟩ := loc (n+1) pp
        let T := M * n.factorial
        have pT : 0 < T := Nat.mul_pos pos (Nat.factorial_pos _)
        have cop : T.Coprime (n+1) := by
          apply Nat.Coprime.symm
          rw [pp.coprime_iff_not_dvd, pp.dvd_mul]
          exact not_or.mpr ⟨live.2, fun h => by have := (pp.dvd_factorial.mp h); omega⟩
        obtain ⟨r,hy,hr⟩ := Nat.chineseRemainder cop y z
        let w := r + a*(T*(n+1))
        have lt : a ≤ w := by
          have := Nat.mul_le_mul_left a (Nat.mul_pos pT pp.pos)
          dsimp [w]; omega
        have wy : w ≡ y [MOD T] := by
          apply Nat.ModEq.trans _ hy
          dsimp [w]; simp [dvd_mul_of_dvd_right (dvd_mul_right T (n+1)) a]
        have wz : w ≡ z [MOD n+1] := by
          apply Nat.ModEq.trans _ hr
          dsimp [w]; simp [← mul_assoc]
        refine ⟨w,(wy.of_dvd (dvd_mul_right M _)).trans mod,lt,?_⟩
        intro s hs p hp hle
        rcases hle.eq_or_lt with rfl|h
        · rw [(wz.add_right s).dvd_iff (dvd_refl _)]
          exact hz s hs
        · have hpT : p ∣ T := dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos (by omega)) _
          rw [(wy.add_right s).dvd_iff hpT]
          exact ok s hs p hp (by omega)
      · refine ⟨y,mod,ay,?_⟩
        intro s hs p hp hle
        by_cases h : p ≤ n
        · exact ok s hs p hp h
        have en : p = n+1 := by omega
        subst p
        have d : n+1 ∣ M := by by_contra g; exact live ⟨hp,g⟩
        rw [(mod.add_right s).dvd_iff d]
        exact hp.coprime_iff_not_dvd.mp ((good s hs).of_dvd_left d)
  obtain ⟨y,hy,ay,ok⟩ := raw B
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' ay).mp hy.symm
  refine ⟨t,fun s hs => ?_⟩
  rw [show a+M*t=y by omega]
  by_contra! h
  exact ok s hs _ (Nat.minFac_prime (by omega : y+s ≠ 1)) h (Nat.minFac_dvd _)

private lemma nextPrime (k x y : ℕ) (ex : Nat.nth Nat.Prime k = x)
    (lt : x < y) (py : y.Prime)
    (none : ∀ z : ℕ, x < z → z < y → ¬ z.Prime) :
    Nat.nth Nat.Prime (k+1) = y := by
  have idx : k < Nat.count Nat.Prime y := monoP.lt_iff_lt.mp (by
    rw [Nat.nth_count py,ex]; exact lt)
  have upper := monoP.monotone (show k+1 ≤ Nat.count Nat.Prime y from idx)
  rw [Nat.nth_count py] at upper
  refine upper.eq_or_lt.resolve_right fun h => ?_
  exact none _ (ex ▸ monoP (Nat.lt_succ_self k)) h (Nat.prime_nth_prime _)

/-- In an isolated interval it suffices to test four specified positions. -/
lemma realize (m h x : ℕ) (hm : 2 ≤ m) (hh : 0 < h)
    (ok : ∀ s ∈ ({0,h*(2*m-1),h*(2*m),h*(4*m-2)} : Finset ℕ), Nat.Prime (x+s))
    (no : ∀ j : ℕ, j ≤ h*(4*m-2) → j ∉ ({0,h*(2*m-1),h*(2*m),h*(4*m-2)} : Finset ℕ) →
      ¬ Nat.Prime (x+j)) : ∃ n : ℕ, 1 ≤ n ∧ cr n = m := by
  let a := h*(2*m-1)
  let b := h*(2*m)
  let c := h*(4*m-2)
  have pos : 0 < a := Nat.mul_pos hh (by omega)
  have ab : a < b := Nat.mul_lt_mul_of_pos_left (by omega) hh
  have bc : b < c := Nat.mul_lt_mul_of_pos_left (by omega) hh
  have px : x.Prime := by simpa using ok 0 (by simp)
  have pa : (x+a).Prime := ok a (by simp [a])
  have pb : (x+b).Prime := ok b (by simp [b])
  have pc : (x+c).Prime := ok c (by simp [c])
  have block (z : ℕ) (lo : x < z) (hi : z < x+c) (ne : z ≠ x+a) (ne' : z ≠ x+b) :
      ¬ z.Prime := by
    have h0 : z-x ∉ ({0,a,b,c} : Finset ℕ) := by
      simp only [mem_insert,mem_singleton]; omega
    simpa [Nat.add_sub_of_le lo.le] using no (z-x) (show z-x ≤ c by omega) h0
  let k := Nat.count Nat.Prime x
  have ex : Nat.nth Nat.Prime k = x := Nat.nth_count px
  have ea := nextPrime k x (x+a) ex (by omega) pa (fun z h t => block z h (by omega) (by omega) (by omega))
  have eb := nextPrime (k+1) (x+a) (x+b) ea (by omega) pb (fun z h t => block z (by omega) (by omega) (by omega) (by omega))
  have ec := nextPrime (k+2) (x+b) (x+c) eb (by omega) pc (fun z h t => block z (by omega) t (by omega) (by omega))
  refine ⟨k+1,by omega,?_⟩
  change ((↑(Nat.nth Nat.Prime k) - (Nat.nth Nat.Prime (k+2):ℚ)) /
    (↑(Nat.nth Nat.Prime k) - (Nat.nth Nat.Prime (k+3):ℚ))) *
    ((↑(Nat.nth Nat.Prime (k+1)) - (Nat.nth Nat.Prime (k+3):ℚ)) /
    (↑(Nat.nth Nat.Prime (k+1)) - (Nat.nth Nat.Prime (k+2):ℚ))) = m
  rw [ex,ea,eb,ec]
  apply (gap_eq (show x < x+a by omega) (show x+a < x+b by omega) (show x+b < x+c by omega) hm).mpr
  have e : b = a+h := by dsimp [a,b]; rw [← Nat.mul_succ]; congr 1; omega
  have f : c = b + 2*h*(m-1) := by
    dsimp [b,c]
    rw [show 4*m-2 = 2*m+2*(m-1) by omega]; ring
  have g : c = 2*a := by
    dsimp [a,c]
    rw [show 4*m-2 = 2*(2*m-1) by omega]; ring
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
    show x+c-(x+b)=2*h*(m-1) by omega, show x+b-(x+a)=h by omega,g]
  ring

lemma install (m h : ℕ) (hm : 2 ≤ m) (hh : h = if m%3=2 then 2 else 6) :
    let S := ({0,h*(2*m-1),h*(2*m),h*(4*m-2)} : Finset ℕ)
    ∃ a M : ℕ, 0 < M ∧ M < a ∧
      (∀ B : ℕ, ∃ t : ℕ, ∀ s ∈ S, B < (a+M*t+s).minFac) ∧
      ∀ t j : ℕ, j ≤ h*(4*m-2) → j ∉ S → ¬ Nat.Prime (a+M*t+j) := by
  intro S
  let D := h*(4*m-2)
  let J := range (D+1) \ S
  have small : ∀ s ∈ S, s ≤ D := by
    intro s hs
    simp only [S,mem_insert,mem_singleton] at hs
    rcases hs with rfl|rfl|rfl|rfl
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_left _ (by omega)
    · exact Nat.mul_le_mul_left _ (by omega)
    · exact le_rfl
  have hj : ∀ j ∈ J, j ≤ D ∧ j ∉ S := by simp [J]
  obtain ⟨a,M,p,q,g,b⟩ := isolate D S J small hj
  refine ⟨a,M,p,q,avoid S a M q p g (admissible m h hm hh),?_⟩
  intro t j bound nj prime
  obtain ⟨r,pr,dM,dd⟩ := b j (mem_sdiff.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le bound),nj⟩)
  have d : r ∣ a+M*t+j := by rw [Nat.add_right_comm]; exact dvd_add dd (dvd_mul_of_dvd_left dM _)
  have := prime.eq_one_or_self_of_dvd r d
  have := Nat.le_of_dvd p dM
  have := pr.two_le
  omega


private lemma findFactor (L : List ℕ) (q : ℕ) (pq : q.Prime)
    (pl : ∀ p ∈ L, Nat.Prime p) (d : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => simp at d; have := pq.two_le; omega
  | cons p L ih =>
    rw [List.prod_cons,pq.dvd_mul] at d
    rcases d with d|d
    · have := (pl p (by simp)).eq_one_or_self_of_dvd q d
      exact List.mem_cons.mpr (Or.inl (this.resolve_left pq.ne_one))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => pl r (List.mem_cons_of_mem p hr)) d))

private lemma certify (p a : ℕ) (L : List ℕ) (hp : 2 ≤ p) (sz : p < 2^40)
    (pl : ∀ q ∈ L, Nat.Prime q) (pr : L.prod = p-1)
    (test :
      let g := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f e =>
        (f (e/2) ^ 2 * (if e % 2 = 0 then 1 else a)) % p) 40
      g (p-1) = 1 ∧ (L.all fun q => g ((p-1)/q) != 1) = true) : Nat.Prime p := by
  have : NeZero p := ⟨by omega⟩
  let F : ℕ → ℕ → ℕ := fun r : ℕ => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f e =>
      (f (e/2) ^ 2 * (if e % 2 = 0 then 1 else a)) % p) r
  have eq (r e : ℕ) (lt : e < 2^r) : (Nat.cast (F r e) : ZMod p) = (↑a : ZMod p)^e := by
    induction r generalizing e with
    | zero =>
      have : e = 0 := by simpa using lt
      subst e
      change (↑(1 : ℕ) : ZMod p) = _
      simp
    | succ r ih =>
      change (Nat.cast ((F r (e/2) ^ 2 * (if e % 2 = 0 then 1 else a)) % p) : ZMod p) = _
      rw [pow_succ] at lt
      rw [ZMod.natCast_mod, Nat.cast_mul,Nat.cast_pow,ih _ (by omega), ← pow_mul]
      split
      · rw [Nat.cast_one,mul_one,show e/2*2 = e by omega]
      · rw [← pow_succ,show e/2*2+1 = e by omega]
  have bound (r e : ℕ) : F r e < p := by
    cases r
    · exact hp
    · exact Nat.mod_lt _ (by omega)
  change F 40 (p-1) = 1 ∧ (L.all fun q => F 40 ((p-1)/q) != 1) = true at test
  apply lucas_primality p (↑a : ZMod p)
  · rw [← eq 40 (p-1) (by omega),test.1,Nat.cast_one]
  intro q hq d
  rw [← eq 40 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  have mem := findFactor L q hq pl (pr ▸ d)
  have ne := (List.all_eq_true.mp test.2) q mem
  intro e
  have ev := congrArg ZMod.val e
  have : Fact (1 < p) := ⟨hp⟩
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (bound _ _),ZMod.val_one] at ev
  simp [ev] at ne

private lemma emptyInterval (x y W : ℕ)
    (ok : ((List.range (y-x-1)).all (fun i =>
      let d := (W / (2^20)^i) % (2^20)
      decide (1 < d ∧ d < x+1+i ∧ (x+1+i)%d = 0))) = true) :
    ∀ z : ℕ, x < z → z < y → ¬ z.Prime := by
  intro z lo hi hp
  obtain ⟨d1,d2,dv⟩ := of_decide_eq_true (List.all_eq_true.mp ok (z-x-1) (List.mem_range.mpr (by omega)))
  rw [show x+1+(z-x-1)=z by omega] at d2 dv
  have := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero dv)
  omega

private lemma consP {p : ℕ} {L : List ℕ} (a : p.Prime) (b : ∀ q ∈ L, Nat.Prime q) :
    ∀ q ∈ p::L, Nat.Prime q := by
  intro q h
  rcases List.mem_cons.mp h with rfl|h
  · exact a
  · exact b q h

private lemma nilP : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

private lemma useCertificate (m x y z w : ℕ)
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (g₁ : ∀ i : ℕ, x < i → i < y → ¬ i.Prime)
    (g₂ : ∀ i : ℕ, y < i → i < z → ¬ i.Prime)
    (g₃ : ∀ i : ℕ, z < i → i < w → ¬ i.Prime)
    (h : x < y ∧ y < z ∧ z < w ∧ 2 ≤ m ∧ (y-x)*(w-z) = (m-1)*(z-y)*(w-x)) :
    ∃ n : ℕ, 1 ≤ n ∧ cr n = m := by
  obtain ⟨xy,yz,zw,hm,e⟩ := h
  let k := Nat.count Nat.Prime x
  have ex : Nat.nth Nat.Prime k = x := Nat.nth_count px
  have ey := nextPrime k x y ex xy py g₁
  have ez := nextPrime (k+1) y z ey yz pz g₂
  have ew := nextPrime (k+2) z w ez zw pw g₃
  refine ⟨k+1,by omega,?_⟩
  change ((↑(Nat.nth Nat.Prime k) - (Nat.nth Nat.Prime (k+2):ℚ)) /
    (↑(Nat.nth Nat.Prime k) - (Nat.nth Nat.Prime (k+3):ℚ))) *
    ((↑(Nat.nth Nat.Prime (k+1)) - (Nat.nth Nat.Prime (k+3):ℚ)) /
    (↑(Nat.nth Nat.Prime (k+1)) - (Nat.nth Nat.Prime (k+2):ℚ))) = m
  rw [ex,ey,ez,ew]
  exact (gap_eq xy yz zw hm).mpr e
private lemma prime67 : Nat.Prime 67 := by norm_num
private lemma prime71 : Nat.Prime 71 := by norm_num
private lemma prime73 : Nat.Prime 73 := by norm_num
private lemma prime79 : Nat.Prime 79 := by norm_num

lemma witness2 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 2 := by
  exact useCertificate 2 67 71 73 79 prime67 prime71 prime73 prime79
    (emptyInterval 67 71 0x20000300002 (by decide +kernel))
    (emptyInterval 71 73 0x2 (by decide +kernel))
    (emptyInterval 73 79 0x200007000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime2 : Nat.Prime 2 := by norm_num
private lemma prime3 : Nat.Prime 3 := by norm_num
private lemma prime11 : Nat.Prime 11 := by norm_num
private lemma prime2113 : Nat.Prime 2113 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime11 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime7 : Nat.Prime 7 := by norm_num
private lemma prime19 : Nat.Prime 19 := by norm_num
private lemma prime2129 : Nat.Prime 2129 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime7 (consP prime19 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime5 : Nat.Prime 5 := by norm_num
private lemma prime2131 : Nat.Prime 2131 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime71 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime89 : Nat.Prime 89 := by norm_num
private lemma prime2137 : Nat.Prime 2137 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime89 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness3 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 3 := by
  exact useCertificate 3 2113 2129 2131 2137 prime2113 prime2129 prime2131 prime2137
    (emptyInterval 2113 2129 0x2000030000200005000020000b0000200003000020000d000020001d000020000300002 (by decide +kernel))
    (emptyInterval 2129 2131 0x2 (by decide +kernel))
    (emptyInterval 2131 2137 0x200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime1901 : Nat.Prime 1901 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime5 (consP prime19 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime3803 : Nat.Prime 3803 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime1901 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime191 : Nat.Prime 191 := by norm_num
private lemma prime3821 : Nat.Prime 3821 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime191 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime13 : Nat.Prime 13 := by norm_num
private lemma prime3823 : Nat.Prime 3823 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime7 (consP prime13 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime479 : Nat.Prime 479 := by norm_num
private lemma prime3833 : Nat.Prime 3833 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime479 nilP)))) (by decide +kernel) (by decide +kernel)

lemma witness4 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 4 := by
  exact useCertificate 4 3803 3821 3823 3833 prime3803 prime3821 prime3823 prime3833
    (emptyInterval 3803 3821 0x200003000020000b000020000500002000030000200025000020000d0000200003000020000500002 (by decide +kernel))
    (emptyInterval 3821 3823 0x2 (by decide +kernel))
    (emptyInterval 3823 3833 0x2000030000200007000020002b000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime239 : Nat.Prime 239 := by norm_num
private lemma prime1913 : Nat.Prime 1913 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime239 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime193 : Nat.Prime 193 := by norm_num
private lemma prime1931 : Nat.Prime 1931 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime193 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime23 : Nat.Prime 23 := by norm_num
private lemma prime1933 : Nat.Prime 1933 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime7 (consP prime23 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime487 : Nat.Prime 487 := by norm_num
private lemma prime1949 : Nat.Prime 1949 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime487 nilP))) (by decide +kernel) (by decide +kernel)

lemma witness5 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 5 := by
  exact useCertificate 5 1913 1931 1933 1949 prime1913 prime1931 prime1933 prime1949
    (emptyInterval 1913 1931 0x200003000020002900002000050000200003000020001100002000130000200003000020000500002 (by decide +kernel))
    (emptyInterval 1931 1933 0x2 (by decide +kernel))
    (emptyInterval 1933 1949 0x2000030000200005000020001d00002000030000200007000020000d000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime37 : Nat.Prime 37 := by norm_num
private lemma prime3109 : Nat.Prime 3109 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime7 (consP prime37 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime31091 : Nat.Prime 31091 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime3109 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime389 : Nat.Prime 389 := by norm_num
private lemma prime31121 : Nat.Prime 31121 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime389 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime31123 : Nat.Prime 31123 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime13 (consP prime19 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime139 : Nat.Prime 139 := by norm_num
private lemma prime15569 : Nat.Prime 15569 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime7 (consP prime139 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime31139 : Nat.Prime 31139 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime15569 nilP)) (by decide +kernel) (by decide +kernel)

lemma witness6 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 6 := by
  exact useCertificate 6 31091 31121 31123 31139 prime31091 prime31121 prime31123 prime31139
    (emptyInterval 31091 31121 0x200003000020001d000020000500002000030000200035000020000d00002000030000200005000020001300002000030000200089000020000b0000200003000020001100002 (by decide +kernel))
    (emptyInterval 31121 31123 0x2 (by decide +kernel))
    (emptyInterval 31123 31139 0x200003000020000500002000a3000020000300002000070000200011000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime433 : Nat.Prime 433 := by norm_num
private lemma prime5197 : Nat.Prime 5197 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime433 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime20789 : Nat.Prime 20789 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5197 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime101 : Nat.Prime 101 := by norm_num
private lemma prime103 : Nat.Prime 103 := by norm_num
private lemma prime20807 : Nat.Prime 20807 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime101 (consP prime103 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime17 : Nat.Prime 17 := by norm_num
private lemma prime20809 : Nat.Prime 20809 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime17 (consP prime17 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime1303 : Nat.Prime 1303 := by norm_num
private lemma prime20849 : Nat.Prime 20849 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime1303 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness7 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 7 := by
  exact useCertificate 7 20789 20807 20809 20849 prime20789 prime20807 prime20809 prime20849
    (emptyInterval 20789 20807 0x2000030000200047000020000b0000200003000020000700002000050000200003000020001100002 (by decide +kernel))
    (emptyInterval 20807 20809 0x2 (by decide +kernel))
    (emptyInterval 20809 20849 0x200003000020000500002000130000200003000020000700002000430000200003000020005300002000250000200003000020003b00002000050000200003000020002f000020006d00002000030000200005000020000d000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime29 : Nat.Prime 29 := by norm_num
private lemma prime27551 : Nat.Prime 27551 := by
  exact certify _ 17 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime19 (consP prime29 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime197 : Nat.Prime 197 := by norm_num
private lemma prime27581 : Nat.Prime 27581 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime7 (consP prime197 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime383 : Nat.Prime 383 := by norm_num
private lemma prime4597 : Nat.Prime 4597 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime383 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime27583 : Nat.Prime 27583 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime4597 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime251 : Nat.Prime 251 := by norm_num
private lemma prime27611 : Nat.Prime 27611 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime11 (consP prime251 nilP)))) (by decide +kernel) (by decide +kernel)

lemma witness8 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 8 := by
  exact useCertificate 8 27551 27581 27583 27611 prime27551 prime27581 prime27583 prime27611
    (emptyInterval 27551 27581 0x200003000020000b00002000050000200003000020004f000020001300002000030000200005000020002b0000200003000020000700002000110000200003000020003b00002 (by decide +kernel))
    (emptyInterval 27581 27583 0x2 (by decide +kernel))
    (emptyInterval 27583 27611 0x2000030000200013000020000500002000030000200007000020000b0000200003000020000500002000290000200003000020002f0000200007000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime181 : Nat.Prime 181 := by norm_num
private lemma prime62989 : Nat.Prime 62989 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime29 (consP prime181 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime2251 : Nat.Prime 2251 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime5 (consP prime5 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime63029 : Nat.Prime 63029 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime2251 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime63031 : Nat.Prime 63031 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime11 (consP prime191 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime41 : Nat.Prime 41 := by norm_num
private lemma prime769 : Nat.Prime 769 := by norm_num
private lemma prime63059 : Nat.Prime 63059 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime41 (consP prime769 nilP))) (by decide +kernel) (by decide +kernel)

lemma witness9 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 9 := by
  exact useCertificate 9 62989 63029 63031 63059 prime62989 prime63029 prime63031 prime63059
    (emptyInterval 62989 63029 0x200003000020000500002000130000200003000020000b000020001d0000200003000020003d000020000d000020000300002000070000200005000020000300002000fb0000200049000020000300002000050000200007000020000300002 (by decide +kernel))
    (emptyInterval 63029 63031 0x2 (by decide +kernel))
    (emptyInterval 63031 63059 0x2000030000200005000020001100002000030000200007000020004300002000030000200017000020000b0000200003000020000d0000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime293 : Nat.Prime 293 := by norm_num
private lemma prime1093 : Nat.Prime 1093 := by norm_num
private lemma prime640499 : Nat.Prime 640499 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime293 (consP prime1093 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime43 : Nat.Prime 43 := by norm_num
private lemma prime640529 : Nat.Prime 640529 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime7 (consP prime7 (consP prime19 (consP prime43 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime647 : Nat.Prime 647 := by norm_num
private lemma prime640531 : Nat.Prime 640531 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime11 (consP prime647 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime241 : Nat.Prime 241 := by norm_num
private lemma prime443 : Nat.Prime 443 := by norm_num
private lemma prime640579 : Nat.Prime 640579 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime241 (consP prime443 nilP)))) (by decide +kernel) (by decide +kernel)

lemma witness10 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 10 := by
  exact useCertificate 10 640499 640529 640531 640579 prime640499 prime640529 prime640531 prime640579
    (emptyInterval 640499 640529 0x2000030000200005000020000d0000200003000020000b00002000e9000020000300002000e50000200053000020000300002000070000200005000020000300002001b700002 (by decide +kernel))
    (emptyInterval 640529 640531 0x2 (by decide +kernel))
    (emptyInterval 640531 640579 0x20000700002000030000200017000020002b000020000300002000c100002000050000200003000020003d00002000b500002000030000200005000020001f00002000030000200007000020001300002000030000200011000020000b000020000300002002230000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime1229 : Nat.Prime 1229 := by norm_num
private lemma prime378533 : Nat.Prime 378533 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime11 (consP prime1229 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime757067 : Nat.Prime 757067 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime378533 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime17207 : Nat.Prime 17207 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime1229 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime757109 : Nat.Prime 757109 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime11 (consP prime17207 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime701 : Nat.Prime 701 := by norm_num
private lemma prime25237 : Nat.Prime 25237 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime701 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime757111 : Nat.Prime 757111 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime25237 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime797 : Nat.Prime 797 := by norm_num
private lemma prime757151 : Nat.Prime 757151 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime19 (consP prime797 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness11 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 11 := by
  exact useCertificate 11 757067 757109 757111 757151 prime757067 prime757109 prime757111 prime757151
    (emptyInterval 757067 757109 0x2000030000200005000020001d00002000030000200007000020000b000020000300002000130000200017000020000300002001bb00002000050000200003000020000d000020018d0000200003000020000500002000470000200003000020009500002 (by decide +kernel))
    (emptyInterval 757109 757111 0x2 (by decide +kernel))
    (emptyInterval 757111 757151 0x200003000020002900002000050000200003000020000700002000c100002000030000200005000020000d0000200003000020001100002000070000200003000020002f000020016f000020000300002002e70000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime109 : Nat.Prime 109 := by norm_num
private lemma prime1884611 : Nat.Prime 1884611 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime7 (consP prime13 (consP prime19 (consP prime109 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime31 : Nat.Prime 31 := by norm_num
private lemma prime149 : Nat.Prime 149 := by norm_num
private lemma prime15199 : Nat.Prime 15199 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime17 (consP prime149 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime1884677 : Nat.Prime 1884677 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime31 (consP prime15199 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime409 : Nat.Prime 409 := by norm_num
private lemma prime314113 : Nat.Prime 314113 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime409 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime1884679 : Nat.Prime 1884679 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime314113 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime569 : Nat.Prime 569 := by norm_num
private lemma prime10243 : Nat.Prime 10243 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime569 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime1884713 : Nat.Prime 1884713 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime23 (consP prime10243 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness12 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 12 := by
  exact useCertificate 12 1884611 1884677 1884679 1884713 prime1884611 prime1884677 prime1884679 prime1884713
    (emptyInterval 1884611 1884677 0x20000300002000070000200011000020000300002000130000200005000020000300002004cf000020000700002000030000200005000020002f0000200003000020000d000020002900002000030000200017000020000b00002000030000200011000020000500002000030000200007000020001300002000030000200005000020000d0000200003000020000b00002000070000200003000020006100002 (by decide +kernel))
    (emptyInterval 1884677 1884679 0x2 (by decide +kernel))
    (emptyInterval 1884679 1884713 0x2000030000200089000020000b0000200003000020004f0000200007000020000300002000830000200005000020000300002000b300002000170000200003000020000500002003c7000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime461 : Nat.Prime 461 := by norm_num
private lemma prime5588243 : Nat.Prime 5588243 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime19 (consP prime29 (consP prime461 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime53 : Nat.Prime 53 := by norm_num
private lemma prime14629 : Nat.Prime 14629 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime23 (consP prime53 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime5588279 : Nat.Prime 5588279 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime191 (consP prime14629 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime5588281 : Nat.Prime 5588281 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime19 (consP prime19 (consP prime43 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime5588357 : Nat.Prime 5588357 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime19 (consP prime23 (consP prime23 (consP prime139 nilP)))))) (by decide +kernel) (by decide +kernel)

lemma witness13 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 13 := by
  exact useCertificate 13 5588243 5588279 5588281 5588357 prime5588243 prime5588279 prime5588281 prime5588357
    (emptyInterval 5588243 5588279 0x2000030000200005000020014b000020000300002000430000200035000020000300002004cd00002000070000200003000020001100002000050000200003000020045500002003df0000200003000020000500002 (by decide +kernel))
    (emptyInterval 5588279 5588281 0x2 (by decide +kernel))
    (emptyInterval 5588281 5588357 0x200003000020017f000020045d0000200003000020002f00002000050000200003000020000b000020001f0000200003000020000500002000170000200003000020001d000020092f0000200003000020000d000020006d000020000300002000070000200005000020000300002001fd000020016f00002000030000200005000020000700002000030000200013000020000b000020000300002003c70000200011000020000300002000170000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime47 : Nat.Prime 47 := by norm_num
private lemma prime3963041 : Nat.Prime 3963041 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime17 (consP prime31 (consP prime47 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime6763 : Nat.Prime 6763 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime7 (consP prime23 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime3963119 : Nat.Prime 3963119 := by
  exact certify _ 17 _ (by decide) (by decide) (consP prime2 (consP prime293 (consP prime6763 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime337 : Nat.Prime 337 := by norm_num
private lemma prime3963121 : Nat.Prime 3963121 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime7 (consP prime337 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime99079 : Nat.Prime 99079 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime7 (consP prime337 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime3963161 : Nat.Prime 3963161 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime99079 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness14 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 14 := by
  exact useCertificate 14 3963041 3963119 3963121 3963161 prime3963041 prime3963119 prime3963121 prime3963161
    (emptyInterval 3963041 3963119 0x200003000020000500002000070000200003000020003d00002000170000200003000020025f00002000290000200003000020004900002000050000200003000020000b000020000d0000200003000020000500002001910000200003000020044f00002000130000200003000020013700002000070000200003000020046300002000050000200003000020001700002000bf00002000030000200005000020001d000020000300002000c5000020000b0000200003000020000700002 (by decide +kernel))
    (emptyInterval 3963119 3963121 0x2 (by decide +kernel))
    (emptyInterval 3963121 3963161 0x200003000020000b00002000050000200003000020009d00002000470000200003000020000500002000830000200003000020006500002001f70000200003000020001f0000200067000020000300002000070000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime1301 : Nat.Prime 1301 := by norm_num
private lemma prime6564847 : Nat.Prime 6564847 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime29 (consP prime29 (consP prime1301 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime136769 : Nat.Prime 136769 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2137 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime1641229 : Nat.Prime 1641229 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime136769 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime6564917 : Nat.Prime 6564917 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime1641229 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime59 : Nat.Prime 59 := by norm_num
private lemma prime61 : Nat.Prime 61 := by norm_num
private lemma prime28793 : Nat.Prime 28793 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime59 (consP prime61 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime57587 : Nat.Prime 57587 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime28793 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime6564919 : Nat.Prime 6564919 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime19 (consP prime57587 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime97 : Nat.Prime 97 := by norm_num
private lemma prime1094161 : Nat.Prime 1094161 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime47 (consP prime97 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime6564967 : Nat.Prime 6564967 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime1094161 nilP))) (by decide +kernel) (by decide +kernel)

lemma witness15 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 15 := by
  exact useCertificate 15 6564847 6564917 6564919 6564967 prime6564847 prime6564917 prime6564919 prime6564967
    (emptyInterval 6564847 6564917 0x2000030000200017000020006700002000030000200011000020000500002000030000200007000020000b00002000030000200005000020015b0000200003000020031d00002000070000200003000020000d000020003d0000200003000020000b00002000050000200003000020003b00002002a500002000030000200005000020006100002000030000200007000020000d0000200003000020002b000020033d000020000300002 (by decide +kernel))
    (emptyInterval 6564917 6564919 0x2 (by decide +kernel))
    (emptyInterval 6564919 6564967 0x2000050000200003000020000d0000200017000020000300002000050000200301000020000300002006170000200025000020000300002000070000200011000020000300002000130000200005000020000300002003cb00002000070000200003000020000500002004cf000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime1283 : Nat.Prime 1283 := by norm_num
private lemma prime41057 : Nat.Prime 41057 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime1283 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime4762613 : Nat.Prime 4762613 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime29 (consP prime41057 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime9525227 : Nat.Prime 9525227 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime4762613 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime1609 : Nat.Prime 1609 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime67 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime9525281 : Nat.Prime 9525281 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime37 (consP prime1609 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime421 : Nat.Prime 421 := by norm_num
private lemma prime4211 : Nat.Prime 4211 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime421 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime9525283 : Nat.Prime 9525283 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime13 (consP prime29 (consP prime4211 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime353 : Nat.Prime 353 := by norm_num
private lemma prime281 : Nat.Prime 281 := by norm_num
private lemma prime3373 : Nat.Prime 3373 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime281 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime9525353 : Nat.Prime 9525353 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime353 (consP prime3373 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness16 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 16 := by
  exact useCertificate 16 9525227 9525281 9525283 9525353 prime9525227 prime9525281 prime9525283 prime9525353
    (emptyInterval 9525227 9525281 0x200003000020001f000020000500002000030000200007000020000d00002000030000200005000020000b0000200003000020004900002000070000200003000020001100002000130000200003000020006b00002000050000200003000020000b00002003f50000200003000020000500002001e70000200003000020000700002 (by decide +kernel))
    (emptyInterval 9525281 9525283 0x2 (by decide +kernel))
    (emptyInterval 9525283 9525353 0x200003000020002f000020000d00002000030000200a990000200007000020000300002000670000200005000020000300002002f5000020000b00002000030000200005000020004300002000030000200035000020002500002000030000200007000020001d0000200003000020000b0000200005000020000300002001750000200007000020000300002000050000200409000020000300002000130000200011000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime27919 : Nat.Prime 27919 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime11 (consP prime47 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime24122017 : Nat.Prime 24122017 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime27919 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime107 : Nat.Prime 107 := by norm_num
private lemma prime1409 : Nat.Prime 1409 := by norm_num
private lemma prime24122081 : Nat.Prime 24122081 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime107 (consP prime1409 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime173 : Nat.Prime 173 := by norm_num
private lemma prime1367 : Nat.Prime 1367 := by norm_num
private lemma prime24122083 : Nat.Prime 24122083 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime17 (consP prime173 (consP prime1367 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime167 : Nat.Prime 167 := by norm_num
private lemma prime12037 : Nat.Prime 12037 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime17 (consP prime59 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime24122149 : Nat.Prime 24122149 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime167 (consP prime12037 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness17 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 17 := by
  exact useCertificate 17 24122017 24122081 24122083 24122149 prime24122017 prime24122081 prime24122083 prime24122149
    (emptyInterval 24122017 24122081 0x200003000020000700002000050000200003000020011b0000200c950000200003000020000500002000070000200003000020000d000020006100002000030000200c8900002000b500002000030000200049000020000500002000030000200053000020001300002000030000200005000020000d00002000030000200fa1000020006d0000200003000020003d0000200007000020000300002 (by decide +kernel))
    (emptyInterval 24122081 24122083 0x2 (by decide +kernel))
    (emptyInterval 24122083 24122149 0x20000700002000030000200fad0000200e570000200003000020000d00002000050000200003000020000b00002007d300002000030000200005000020001f00002000030000200007000020018d0000200003000020001d000020000d00002000030000200923000020000500002000030000200017000020001100002000030000200005000020013700002000030000200347000020000b000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime83 : Nat.Prime 83 := by norm_num
private lemma prime211 : Nat.Prime 211 := by norm_num
private lemma prime34570663 : Nat.Prime 34570663 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime47 (consP prime83 (consP prime211 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime223 : Nat.Prime 223 := by norm_num
private lemma prime9689 : Nat.Prime 9689 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime7 (consP prime173 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime77513 : Nat.Prime 77513 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime9689 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime34570799 : Nat.Prime 34570799 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime223 (consP prime77513 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime34570801 : Nat.Prime 34570801 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime5 (consP prime11 (consP prime97 nilP)))))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime151 : Nat.Prime 151 := by norm_num
private lemma prime349 : Nat.Prime 349 := by norm_num
private lemma prime114473 : Nat.Prime 114473 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime41 (consP prime349 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime34570847 : Nat.Prime 34570847 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime151 (consP prime114473 nilP))) (by decide +kernel) (by decide +kernel)

lemma witness18 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 18 := by
  exact useCertificate 18 34570663 34570799 34570801 34570847 prime34570663 prime34570799 prime34570801 prime34570847
    (emptyInterval 34570663 34570799 0x200003000020000500002008410000200003000020000b00002000350000200003000020000d00002000070000200003000020012500002000050000200003000020001700002000830000200003000020000500002000ad00002000030000200175000020000d000020000300002000070000200e2f0000200003000020001300002000050000200003000020001100002000070000200003000020000500002002390000200003000020017f00002000430000200003000020000b00002008690000200003000020008900002000050000200003000020000700002000130000200003000020000500002000610000200003000020165500002000070000200003000020078b0000200025000020000300002001f7000020000500002000030000200035000020000b000020000300002000050000200011000020000300002000070000200029000020000300002 (by decide +kernel))
    (emptyInterval 34570799 34570801 0x2 (by decide +kernel))
    (emptyInterval 34570801 34570847 0x200003000020001100002011c3000020000300002000070000200005000020000300002000290000200049000020000300002000050000200007000020000300002000b500002000170000200003000020001d000020000b000020000300002000b30000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime5981 : Nat.Prime 5981 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime13 (consP prime23 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime18541 : Nat.Prime 18541 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime103 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime221787443 : Nat.Prime 221787443 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5981 (consP prime18541 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime157 : Nat.Prime 157 := by norm_num
private lemma prime1571 : Nat.Prime 1571 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime157 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime2521 : Nat.Prime 2521 := by
  exact certify _ 17 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime7 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime221787497 : Nat.Prime 221787497 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime7 (consP prime1571 (consP prime2521 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime7669 : Nat.Prime 7669 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime71 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime18482291 : Nat.Prime 18482291 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime241 (consP prime7669 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime36964583 : Nat.Prime 36964583 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime18482291 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime221787499 : Nat.Prime 221787499 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime36964583 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime599 : Nat.Prime 599 := by norm_num
private lemma prime118603 : Nat.Prime 118603 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime11 (consP prime599 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime221787611 : Nat.Prime 221787611 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime11 (consP prime17 (consP prime118603 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness19 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 19 := by
  exact useCertificate 19 221787443 221787497 221787499 221787611 prime221787443 prime221787497 prime221787499 prime221787611
    (emptyInterval 221787443 221787497 0x20000300002000610000200011000020000300002000430000200005000020000300002000bf000020015b000020000300002000050000200071000020000300002004b1000020000b0000200003000020009d000020000700002000030000200011000020000500002000030000200151000020000d0000200003000020000500002 (by decide +kernel))
    (emptyInterval 221787497 221787499 0x2 (by decide +kernel))
    (emptyInterval 221787499 221787611 0x20000300002006c5000020000500002000030000200007000020000b000020000300002000050000200011000020000300002000130000200007000020000300002000250000200b2d0000200003000020000b000020000500002000030000200b6f000020159b00002000030000200005000020001d0000200003000020000700002000ad0000200003000020000d00002000130000200003000020001f00002000050000200003000020010d000020051700002000030000200005000020000b00002000030000200115000020000d0000200003000020004f000020003d0000200003000020000700002000050000200003000020000b0000200025000020000300002000050000200007000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime641 : Nat.Prime 641 := by norm_num
private lemma prime3847 : Nat.Prime 3847 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime641 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime107717 : Nat.Prime 107717 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime3847 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime58167181 : Nat.Prime 58167181 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime107717 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime419 : Nat.Prime 419 := by norm_num
private lemma prime58167257 : Nat.Prime 58167257 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime7 (consP prime37 (consP prime67 (consP prime419 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime1439 : Nat.Prime 1439 := by norm_num
private lemma prime6737 : Nat.Prime 6737 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime421 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime58167259 : Nat.Prime 58167259 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime1439 (consP prime6737 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime23761 : Nat.Prime 23761 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime11 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime142567 : Nat.Prime 142567 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime23761 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime58167337 : Nat.Prime 58167337 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime17 (consP prime142567 nilP)))))) (by decide +kernel) (by decide +kernel)

lemma witness20 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 20 := by
  exact useCertificate 20 58167181 58167257 58167259 58167337 prime58167181 prime58167257 prime58167259 prime58167337
    (emptyInterval 58167181 58167257 0x200003000020001700002000110000200003000020002f00002000050000200003000020000b000020000d000020000300002000050000200029000020000300002001bb00002000130000200003000020051700002000070000200003000020001100002000050000200003000020015100002004690000200003000020000500002000490000200003000020023b000020000b00002000030000200007000020001f0000200003000020000d0000200005000020000300002 (by decide +kernel))
    (emptyInterval 58167257 58167259 0x2 (by decide +kernel))
    (emptyInterval 58167259 58167337 0x200005000020000300002000bf000020000b00002000030000200005000020004300002000030000200007000020000d0000200003000020005300002000610000200003000020000b00002000050000200003000020001d000020001700002000030000200005000020002500002000030000200e8f0000201093000020000300002005fb0000200119000020000300002000070000200005000020000300002000ad00002000a7000020000300002000050000200007000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime3329 : Nat.Prime 3329 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime13 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime6659 : Nat.Prime 6659 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3329 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime1851203 : Nat.Prime 1851203 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime139 (consP prime6659 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime25916843 : Nat.Prime 25916843 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime1851203 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime359 : Nat.Prime 359 := by norm_num
private lemma prime3239617 : Nat.Prime 3239617 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime47 (consP prime359 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime12958469 : Nat.Prime 12958469 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3239617 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime25916939 : Nat.Prime 25916939 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime12958469 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime307 : Nat.Prime 307 := by norm_num
private lemma prime25916941 : Nat.Prime 25916941 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime7 (consP prime67 (consP prime307 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime751 : Nat.Prime 751 := by norm_num
private lemma prime25917011 : Nat.Prime 25917011 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime7 (consP prime17 (consP prime29 (consP prime751 nilP)))))) (by decide +kernel) (by decide +kernel)

lemma witness21 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 21 := by
  exact useCertificate 21 25916843 25916939 25916941 25917011 prime25916843 prime25916939 prime25916941 prime25917011
    (emptyInterval 25916843 25916939 0x200003000020000500002000070000200003000020001700002001c90000200003000020001d00002000ef0000200003000020000d00002000050000200003000020009500002000250000200003000020000500002000650000200003000020001f00002000a70000200003000020001300002000070000200003000020003d00002000050000200003000020002f00002000290000200003000020000500002000430000200003000020000b0000200f170000200003000020000700002006fb000020000300002000110000200005000020000300002009ad00002000070000200003000020000500002 (by decide +kernel))
    (emptyInterval 25916939 25916941 0x2 (by decide +kernel))
    (emptyInterval 25916941 25917011 0x200003000020001300002000050000200003000020000b00002000530000200003000020000500002000110000200003000020000700002005d500002000030000200025000020001d0000200003000020004f000020000500002000030000200049000020000d00002000030000200005000020006700002000030000200011000020000b000020000300002005570000200115000020000300002000070000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime523 : Nat.Prime 523 := by norm_num
private lemma prime20921 : Nat.Prime 20921 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime523 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime45984359 : Nat.Prime 45984359 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime157 (consP prime20921 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime1451 : Nat.Prime 1451 := by norm_num
private lemma prime2903 : Nat.Prime 2903 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime1451 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime58061 : Nat.Prime 58061 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime2903 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime348367 : Nat.Prime 348367 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime58061 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime2090203 : Nat.Prime 2090203 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime348367 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime45984467 : Nat.Prime 45984467 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime2090203 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime9851 : Nat.Prime 9851 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime197 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime45984469 : Nat.Prime 45984469 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime389 (consP prime9851 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime1381 : Nat.Prime 1381 := by norm_num
private lemma prime2081 : Nat.Prime 2081 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime13 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime16649 : Nat.Prime 16649 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2081 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime45984539 : Nat.Prime 45984539 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime1381 (consP prime16649 nilP))) (by decide +kernel) (by decide +kernel)

lemma witness22 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 22 := by
  exact useCertificate 22 45984359 45984467 45984469 45984539 prime45984359 prime45984467 prime45984469 prime45984539
    (emptyInterval 45984359 45984467 0x2000030000200007000020008900002000030000200653000020000500002000030000200025000020000700002000030000200005000020003500002000030000200011000020122b0000200003000020000b000020005900002000030000200013000020000500002000030000200007000020000d0000200003000020000500002003fb0000200003000020159100002000070000200003000020041b000020001d0000200003000020008b000020000500002000030000200065000020000b00002000030000200005000020001700002000030000200007000020001f000020000300002000c100002000110000200003000020000b00002000050000200003000020029300002 (by decide +kernel))
    (emptyInterval 45984467 45984469 0x2 (by decide +kernel))
    (emptyInterval 45984469 45984539 0x200003000020000500002000070000200003000020009500002016a90000200003000020000d000020000b0000200003000020001d00002000050000200003000020032b000020031d0000200003000020000500002000130000200003000020000b000020000d000020000300002000290000200007000020000300002000f10000200005000020000300002002ef00002001df000020000300002000050000200011000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime1493 : Nat.Prime 1493 := by norm_num
private lemma prime143329 : Nat.Prime 143329 := by
  exact certify _ 22 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime1493 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime47298571 : Nat.Prime 47298571 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime11 (consP prime143329 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime11497 : Nat.Prime 11497 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime479 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime47298659 : Nat.Prime 47298659 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime11 (consP prime17 (consP prime11497 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime3271 : Nat.Prime 3271 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime109 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime47298661 : Nat.Prime 47298661 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime241 (consP prime3271 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime1051 : Nat.Prime 1051 := by norm_num
private lemma prime12613 : Nat.Prime 12613 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime1051 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime47298751 : Nat.Prime 47298751 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime5 (consP prime5 (consP prime5 (consP prime12613 nilP))))))) (by decide +kernel) (by decide +kernel)

lemma witness23 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 23 := by
  exact useCertificate 23 47298571 47298659 47298661 47298751 prime47298571 prime47298659 prime47298661 prime47298751
    (emptyInterval 47298571 47298659 0x2000030000200005000020001f00002000030000200017000020000b00002000030000200007000020000d000020000300002002e7000020000500002000030000200035000020000700002000030000200005000020001d00002000030000200013000020002500002000030000201541000020033b0000200003000020001100002000050000200003000020000700002001f700002000030000200005000020016f0000200003000020000d000020000700002000030000200043000020000b0000200003000020078d0000200005000020000300002 (by decide +kernel))
    (emptyInterval 47298659 47298661 0x2 (by decide +kernel))
    (emptyInterval 47298661 47298751 0x2000710000200003000020000500002000110000200003000020001d00002000350000200003000020001300002002ef00002000030000200007000020000500002000030000200581000020000d000020000300002000050000200007000020000300002000110000200029000020000300002000c10000200c830000200003000020006d00002000050000200003000020000b00002013810000200003000020000500002007f700002000030000201a2300002003e500002000030000200bcb00002000070000200003000020000d0000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime269 : Nat.Prime 269 := by norm_num
private lemma prime377318231 : Nat.Prime 377318231 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime17 (consP prime37 (consP prime223 (consP prime269 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime5749 : Nat.Prime 5749 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime479 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime377318369 : Nat.Prime 377318369 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime7 (consP prime293 (consP prime5749 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime313 : Nat.Prime 313 := by norm_num
private lemma prime377318371 : Nat.Prime 377318371 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime11 (consP prime13 (consP prime281 (consP prime313 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime9432961 : Nat.Prime 9432961 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime17 (consP prime17 (consP prime17 nilP)))))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime377318441 : Nat.Prime 377318441 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime9432961 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness24 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 24 := by
  exact useCertificate 24 377318231 377318369 377318371 377318441 prime377318231 prime377318369 prime377318371 prime377318441
    (emptyInterval 377318231 377318369 0x200003000020000500002000ad0000200003000020000b000020000d0000200003000020004700002001f30000200003000020000700002000050000200003000020002500002000430000200003000020000500002000070000200003000020001f000020035b000020000300002002f500002000130000200003000020024b00002000050000200003000020465d000020030100002000030000200005000020002f0000200003000020004f00002000a70000200003000020000b000020000700002000030000201d41000020000500002000030000200011000020000d00002000030000200005000020006b00002000030000200377000020001f000020000300002000070000200c110000200003000020009d0000200005000020000300002009eb00002000070000200003000020000500002000170000200003000020004900002000c50000200003000020107300002 (by decide +kernel))
    (emptyInterval 377318369 377318371 0x2 (by decide +kernel))
    (emptyInterval 377318371 377318441 0x200003000020005900002000050000200003000020000700002000d300002000030000200005000020091d0000200003000020008b000020000700002000030000200071000020058f0000200003000020350900002000050000200003000020214900002000bf00002000030000200005000020003b000020000300002000070000203a670000200003000020000d000020000b0000200003000020017b0000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime1559 : Nat.Prime 1559 := by
  exact certify _ 19 _ (by decide) (by decide) (consP prime2 (consP prime19 (consP prime41 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime3119 : Nat.Prime 3119 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime1559 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime149713 : Nat.Prime 149713 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3119 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime3593113 : Nat.Prime 3593113 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime149713 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime691 : Nat.Prime 691 := by norm_num
private lemma prime3593201 : Nat.Prime 3593201 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime5 (consP prime13 (consP prime691 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime661 : Nat.Prime 661 := by norm_num
private lemma prime598867 : Nat.Prime 598867 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime151 (consP prime661 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime3593203 : Nat.Prime 3593203 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime598867 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime3593311 : Nat.Prime 3593311 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime71 (consP prime241 nilP)))))) (by decide +kernel) (by decide +kernel)

lemma witness25 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 25 := by
  exact useCertificate 25 3593113 3593201 3593203 3593311 prime3593113 prime3593201 prime3593203 prime3593311
    (emptyInterval 3593113 3593201 0x200003000020002f000020000500002000030000200007000020010f00002000030000200005000020000b0000200003000020001f0000200007000020000300002001bb00002000110000200003000020006b00002000050000200003000020000b000020003b00002000030000200005000020005300002000030000200007000020001300002000030000200043000020055d0000200003000020001100002000050000200003000020061f000020001700002000030000200005000020002b000020000300002000d3000020000b000020000300002 (by decide +kernel))
    (emptyInterval 3593201 3593203 0x2 (by decide +kernel))
    (emptyInterval 3593203 3593311 0x2005cb00002000030000200005000020000700002000030000200013000020016f0000200003000020000b000020000d000020000300002000710000200005000020000300002000290000200049000020000300002000050000200011000020000300002005ad0000200017000020000300002002ab0000200007000020000300002005fb00002000050000200003000020011b000020000b0000200003000020000500002002230000200003000020000d00002003770000200003000020000700002001670000200003000020000b000020000500002000030000200017000020000700002000030000200005000020000d0000200003000020002b000020022d000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime347 : Nat.Prime 347 := by norm_num
private lemma prime482416751 : Nat.Prime 482416751 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime5 (consP prime67 (consP prime83 (consP prime347 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime4259 : Nat.Prime 4259 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2129 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime482416931 : Nat.Prime 482416931 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime47 (consP prime241 (consP prime4259 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime131 : Nat.Prime 131 := by norm_num
private lemma prime397 : Nat.Prime 397 := by norm_num
private lemma prime773 : Nat.Prime 773 := by norm_num
private lemma prime482416933 : Nat.Prime 482416933 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime131 (consP prime397 (consP prime773 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime1618849 : Nat.Prime 1618849 := by
  exact certify _ 17 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime11 (consP prime73 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime482417003 : Nat.Prime 482417003 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime149 (consP prime1618849 nilP))) (by decide +kernel) (by decide +kernel)

lemma witness26 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 26 := by
  exact useCertificate 26 482416751 482416931 482416933 482417003 prime482416751 prime482416931 prime482416933 prime482417003
    (emptyInterval 482416751 482416931 0x200003000020001700002000050000200003000020000700002000a300002000030000200005000020000b0000200003000020000d00002000070000200003000020094f00002000ad0000200003000020001300002000050000200003000020000b000020065b00002000030000200005000020000d000020000300002000070000200067000020000300002013ed000020001100002000030000200089000020000500002000030000201f0d000020001300002000030000200005000020003d00002000030000204a45000020000b000020000300002001e700002000250000200003000020000700002000050000200003000020000d000020011500002000030000200005000020000700002000030000204a5700002000430000200003000020004700002001bb000020000300002011a7000020000500002000030000200083000020010d0000200003000020000500002000610000200003000020001700002002870000200003000020001300002000070000200003000020004900002000050000200003000020285d00002000110000200003000020000500002000970000200003000020000b00002000590000200003000020000700002 (by decide +kernel))
    (emptyInterval 482416931 482416933 0x2 (by decide +kernel))
    (emptyInterval 482416933 482417003 0x20000300002000530000200e9b0000200003000020007f00002000070000200003000020000d00002000050000200003000020003b000020000b000020000300002000050000200011000020000300002001c9000020296f00002000030000200007000020000d0000200003000020000b000020000500002000030000200043000020000700002000030000200005000020001d000020000300002000110000203ea1000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime571 : Nat.Prime 571 := by norm_num
private lemma prime524787829 : Nat.Prime 524787829 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime19 (consP prime29 (consP prime139 (consP prime571 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime106751 : Nat.Prime 106751 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime5 (consP prime7 (consP prime61 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime524787917 : Nat.Prime 524787917 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime1229 (consP prime106751 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime45817 : Nat.Prime 45817 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime23 (consP prime83 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime524787919 : Nat.Prime 524787919 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime23 (consP prime83 (consP prime45817 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime113 : Nat.Prime 113 := by norm_num
private lemma prime2939 : Nat.Prime 2939 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime13 (consP prime113 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime2733271 : Nat.Prime 2733271 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime31 (consP prime2939 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime32799253 : Nat.Prime 32799253 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime2733271 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime524788049 : Nat.Prime 524788049 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime32799253 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness27 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 27 := by
  exact useCertificate 27 524787829 524787917 524787919 524788049 prime524787829 prime524787917 prime524787919 prime524788049
    (emptyInterval 524787829 524787917 0x200003000020000d00002009a90000200003000020000700002000050000200003000020000b00002003e5000020000300002000050000200007000020000300002006cd000020000d000020000300002002f900002048190000200003000020005900002000050000200003000020001f000020092f0000200003000020000500002000f100002000030000200b03000020000b0000200003000020002f0000200007000020000300002000130000200005000020000300002000110000200c07000020000300002000050000200107000020000300002 (by decide +kernel))
    (emptyInterval 524787917 524787919 0x2 (by decide +kernel))
    (emptyInterval 524787919 524788049 0x2000030000200005000020000d0000200003000020002b000020001300002000030000200007000020001d0000200003000020006b00002000050000200003000020004900002000070000200003000020000500002001190000200003000020123700002001390000200003000020007f0000200053000020000300002000e9000020000500002000030000200007000020000b0000200003000020000500002000250000200003000020024b00002000070000200003000020001d00002000bf0000200003000020000b0000200005000020000300002000130000201b5900002000030000200005000020002b00002000030000200007000020002f0000200003000020001100002000170000200003000020064d0000200005000020000300002001370000200a8100002000030000200005000020000b000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime2549 : Nat.Prime 2549 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime7 (consP prime13 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime5099 : Nat.Prime 5099 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2549 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime71387 : Nat.Prime 71387 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime5099 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime20273909 : Nat.Prime 20273909 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime71 (consP prime71387 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime1013695451 : Nat.Prime 1013695451 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime20273909 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime2333 : Nat.Prime 2333 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime11 (consP prime53 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime13999 : Nat.Prime 13999 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime2333 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime1013695589 : Nat.Prime 1013695589 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime43 (consP prime421 (consP prime13999 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime431 : Nat.Prime 431 := by norm_num
private lemma prime3449 : Nat.Prime 3449 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime431 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime1013695591 : Nat.Prime 1013695591 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime97 (consP prime101 (consP prime3449 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime43997 : Nat.Prime 43997 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime17 (consP prime647 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime263983 : Nat.Prime 263983 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime43997 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime1055933 : Nat.Prime 1055933 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime263983 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime1013695681 : Nat.Prime 1013695681 := by
  exact certify _ 14 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime1055933 nilP))))))))) (by decide +kernel) (by decide +kernel)

lemma witness28 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 28 := by
  exact useCertificate 28 1013695451 1013695589 1013695591 1013695681 prime1013695451 prime1013695589 prime1013695591 prime1013695681
    (emptyInterval 1013695451 1013695589 0x200003000020000500002000170000200003000020000d000020002f0000200003000020000b000020000700002000030000200011000020000500002000030000200b11000020295d00002000030000200005000020000d0000200003000020002500002002930000200003000020000700002000710000200003000020001700002000050000200003000020004f00002000070000200003000020000500002001eb000020000300002001910000200053000020000300002000e300002000a70000200003000020000b000020000500002000030000200007000020001100002000030000200005000020001d0000200003000020006500002000070000200003000020002f000020013700002000030000200223000020000500002000030000200047000020008900002000030000200005000020000b000020000300002000070000200199000020000300002000c700002 (by decide +kernel))
    (emptyInterval 1013695589 1013695591 0x2 (by decide +kernel))
    (emptyInterval 1013695591 1013695681 0x2004a900002000030000200005000020085100002000030000200007000020001d00002000030000200151000020000b0000200003000020000d00002000050000200003000020028d00002000350000200003000020000500002004b10000200003000020000b000020006b00002000030000200209000020000d0000200003000020000700002000050000200003000020003d00002000130000200003000020000500002000070000200003000020001d000020032900002000030000200029000020001100002000030000205d050000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime6791 : Nat.Prime 6791 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime7 (consP prime97 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime811986289 : Nat.Prime 811986289 := by
  exact certify _ 31 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime47 (consP prime53 (consP prime6791 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime541 : Nat.Prime 541 := by norm_num
private lemma prime15149 : Nat.Prime 15149 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime541 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime811986401 : Nat.Prime 811986401 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime5 (consP prime67 (consP prime15149 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime727 : Nat.Prime 727 := by norm_num
private lemma prime7960651 : Nat.Prime 7960651 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime5 (consP prime73 (consP prime727 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime811986403 : Nat.Prime 811986403 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime17 (consP prime7960651 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime11519 : Nat.Prime 11519 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime13 (consP prime443 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime23039 : Nat.Prime 23039 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime11519 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime811986517 : Nat.Prime 811986517 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime11 (consP prime89 (consP prime23039 nilP))))))) (by decide +kernel) (by decide +kernel)

lemma witness29 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 29 := by
  exact useCertificate 29 811986289 811986401 811986403 811986517 prime811986289 prime811986401 prime811986403 prime811986517
    (emptyInterval 811986289 811986401 0x20000300002003a9000020000500002000030000201ef7000020006700002000030000200005000020000d0000200003000020001f00002000950000200003000020000b000020000700002000030000205ba300002000050000200003000020014b000020021d0000200003000020000500002002a5000020000300002000250000204e2b00002000030000200007000020001d0000200003000020001300002000050000200003000020000d000020000700002000030000200005000020050300002000030000200017000020001100002000030000205c77000020003d0000200003000020000b00002000050000200003000020000700002000130000200003000020000500002000a3000020000300002 (by decide +kernel))
    (emptyInterval 811986401 811986403 0x2 (by decide +kernel))
    (emptyInterval 811986403 811986517 0x200005000020000300002000070000200029000020000300002000050000200017000020000300002001cd00002000070000200003000020061f00002000e30000200003000020000d000020000500002000030000204609000020013700002000030000200005000020007100002000030000200007000020004300002000030000200107000020000b0000200003000020001700002000050000200003000020001300002001330000200003000020000500002001150000200003000020000b0000200e590000200003000020003d000020008b0000200003000020000700002000050000200003000020044500002000110000200003000020000500002000070000200003000020000d0000200fad000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime271 : Nat.Prime 271 := by norm_num
private lemma prime2711 : Nat.Prime 2711 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime271 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime2082049 : Nat.Prime 2082049 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime2711 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime20820491 : Nat.Prime 20820491 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime2082049 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime41640983 : Nat.Prime 41640983 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime20820491 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime3081432743 : Nat.Prime 3081432743 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime37 (consP prime41640983 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime41659 : Nat.Prime 41659 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime53 (consP prime131 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime770358229 : Nat.Prime 770358229 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime23 (consP prime67 (consP prime41659 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime3081432917 : Nat.Prime 3081432917 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime770358229 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime513572153 : Nat.Prime 513572153 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime23 (consP prime67 (consP prime41659 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime3081432919 : Nat.Prime 3081432919 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime513572153 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime6299 : Nat.Prime 6299 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime47 (consP prime67 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime244597 : Nat.Prime 244597 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime11 (consP prime17 (consP prime109 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime3081433007 : Nat.Prime 3081433007 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime6299 (consP prime244597 nilP))) (by decide +kernel) (by decide +kernel)

lemma witness30 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 30 := by
  exact useCertificate 30 3081432743 3081432917 3081432919 3081433007 prime3081432743 prime3081432917 prime3081432919 prime3081433007
    (emptyInterval 3081432743 3081432917 0x200003000020000d00002000b300002000030000200007000020000500002000030000200013000020a69900002000030000200005000020000700002000030000200017000020000d000020000300002003b300002068e10000200003000020007f00002000050000200003000020000b00002000110000200003000020000500002000130000200003000020002900002000490000200003000020002500002000070000200003000020002b00002000050000200003000020004f0000200dab00002000030000200005000020c7190000200003000020001f000020000b000020000300002000070000200071000020000300002000d300002000050000200003000020051500002000070000200003000020000500002005b3000020000300002007130000200017000020000300002000950000200a7f00002000030000200013000020000500002000030000200007000020002500002000030000200005000020003500002000030000200067000020000700002000030000200469000020000b0000200003000020000d00002000050000200003000020001700002000130000200003000020000500002 (by decide +kernel))
    (emptyInterval 3081432917 3081432919 0x2 (by decide +kernel))
    (emptyInterval 3081432919 3081433007 0x200003000020000b0000200025000020000300002019ed00002000050000200003000020000700002000f10000200003000020000500002005fb0000200003000020004300002000070000200003000020006b0000200011000020000300002050a100002000050000200003000020001d000020000b00002000030000200005000020001f0000200003000020000700002054490000200003000020003b00002000290000200003000020000b0000200005000020000300002000e5000020010d0000200003000020000500002000ad000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime563 : Nat.Prime 563 := by norm_num
private lemma prime7883 : Nat.Prime 7883 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime563 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime94597 : Nat.Prime 94597 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime7883 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime7778522117 : Nat.Prime 7778522117 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime61 (consP prime337 (consP prime94597 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime5281 : Nat.Prime 5281 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime11 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime8093 : Nat.Prime 8093 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime17 (consP prime17 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime7778522207 : Nat.Prime 7778522207 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime13 (consP prime5281 (consP prime8093 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime2532071 : Nat.Prime 2532071 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime23 (consP prime101 (consP prime109 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime81026273 : Nat.Prime 81026273 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2532071 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime7778522209 : Nat.Prime 7778522209 := by
  exact certify _ 14 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime81026273 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime229 : Nat.Prime 229 := by norm_num
private lemma prime6871 : Nat.Prime 6871 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime229 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime10924891 : Nat.Prime 10924891 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime53 (consP prime6871 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime7778522393 : Nat.Prime 7778522393 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime89 (consP prime10924891 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness31 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 31 := by
  exact useCertificate 31 7778522117 7778522207 7778522209 7778522393 prime7778522117 prime7778522207 prime7778522209 prime7778522393
    (emptyInterval 7778522117 7778522207 0x2000030000200095000020001f000020000300002010b100002000050000200003000020000b000020018500002000030000200005000020006b00002000030000201051000020003d0000200003000020002500002000070000200003000020000d0000200005000020000300002002a50000200011000020000300002000050000200c9d0000200003000020008b000020000b00002000030000200007000020000d0000200003000020002f00002000050000200003000020141b0000200007000020000300002000050000202f090000200003000020001300002 (by decide +kernel))
    (emptyInterval 7778522207 7778522209 0x2 (by decide +kernel))
    (emptyInterval 7778522209 7778522393 0x200003000020000b000020001f0000200003000020004300002000070000200003000020015b0000200005000020000300002000530000200035000020000300002000050000200011000020000300002005db0000201feb0000200003000020000700002002cf00002000030000200013000020000500002000030000201085000020000700002000030000200005000020040f000020000300002000110000202eb10000200003000020000b000020002500002000030000200139000020000500002000030000200007000020001300002000030000200005000020001d0000200003000020003b00002000070000200003000020025f000020feb30000200003000020016700002000050000200003000020002b000020000b00002000030000200005000020063d00002000030000200007000020022d0000200003000020001f00002000110000200003000020000b0000200005000020000300002005ab00002000430000200003000020000500002011fb00002000030000200529000020001700002000030000200013000020002f00002000030000200007000020000500002000030000200047000020000d000020000300002000050000200007000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime15438641 : Nat.Prime 15438641 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime7 (consP prime19 (consP prime1451 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime11208453367 : Nat.Prime 11208453367 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime11 (consP prime11 (consP prime15438641 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime683 : Nat.Prime 683 := by norm_num
private lemma prime823 : Nat.Prime 823 := by norm_num
private lemma prime997 : Nat.Prime 997 := by norm_num
private lemma prime11208453461 : Nat.Prime 11208453461 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime683 (consP prime823 (consP prime997 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime39163 : Nat.Prime 39163 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime61 (consP prime107 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime3916301 : Nat.Prime 3916301 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime5 (consP prime39163 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime11208453463 : Nat.Prime 11208453463 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime53 (consP prime3916301 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime1091 : Nat.Prime 1091 := by norm_num
private lemma prime595687 : Nat.Prime 595687 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime13 (consP prime1091 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime2382749 : Nat.Prime 2382749 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime595687 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime4765499 : Nat.Prime 4765499 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2382749 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime11208453649 : Nat.Prime 11208453649 := by
  exact certify _ 31 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime7 (consP prime7 (consP prime4765499 nilP)))))))) (by decide +kernel) (by decide +kernel)

lemma witness32 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 32 := by
  exact useCertificate 32 11208453367 11208453461 11208453463 11208453649 prime11208453367 prime11208453461 prime11208453463 prime11208453649
    (emptyInterval 11208453367 11208453461 0x200003000020001300002000050000200003000020000d000020001700002000030000200005000020000b00002000030000210d89000020065b0000200003000020002900002000070000200003000020112700002000050000200003000020000b000020001300002000030000200005000020001100002000030000200035000020006b0000200003000020000700002000250000200003000020001d00002000050000200003000020ae23000020000700002000030000200005000020004300002000030000200011000020000b0000200003000020000d0000200dc9000020000300002 (by decide +kernel))
    (emptyInterval 11208453461 11208453463 0x2 (by decide +kernel))
    (emptyInterval 11208453463 11208453649 0x2000130000200003000020392900002000070000200003000020015d000020000500002000030000200277000020001d0000200003000020000500002000250000200003000020000b000020001100002000030000200007000020041b0000200003000020000d00002000050000200003000020003d000020000700002000030000200005000020015b0000200003000020001f000020001700002000030000200011000020000d000020000300002000ad000020000500002000030000200007000020011b0000200003000020000500002000d30000200003000020e65300002000070000200003000020000b000020003b00002000030000200053000020000500002000030000200017000020034700002000030000200005000020001300002000030000200007000020001f000020000300002009fd000020016700002000030000200043000020000500002000030000200067000020000b00002000030000200005000020000d00002000030000200061000020010f00002000030000203fad00002000c500002000030000200007000020000500002000030000200011000020003d000020000300002000050000200007000020000300002000e30000200269000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime10137779933 : Nat.Prime 10137779933 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime7 (consP prime17 (consP prime43 (consP prime173 (consP prime409 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime379 : Nat.Prime 379 := by norm_num
private lemma prime668719 : Nat.Prime 668719 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime97 (consP prime383 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime10137780041 : Nat.Prime 10137780041 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime379 (consP prime668719 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime3389 : Nat.Prime 3389 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime11 (consP prime11 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime38351 : Nat.Prime 38351 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime13 (consP prime59 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime10137780043 : Nat.Prime 10137780043 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime13 (consP prime3389 (consP prime38351 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime63211 : Nat.Prime 63211 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime7 (consP prime43 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime460808191 : Nat.Prime 460808191 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime63211 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime10137780203 : Nat.Prime 10137780203 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime460808191 nilP))) (by decide +kernel) (by decide +kernel)

lemma witness33 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 33 := by
  exact useCertificate 33 10137779933 10137780041 10137780043 10137780203 prime10137779933 prime10137780041 prime10137780043 prime10137780203
    (emptyInterval 10137779933 10137780041 0x20000300002000070000200005000020000300002000df000020000d000020000300002000050000200007000020000300002029ed000020001100002000030000200b110000200013000020000300002000290000200005000020000300002001a3000020c38300002000030000200005000020000b0000200003000020001700002043250000200003000020001100002000070000200003000020000d00002000050000200003000020000b00002056d50000200003000020000500002043690000200003000020006500002000f100002000030000200007000020000d000020000300002000a300002000050000200003000020005300002000070000200003000020000500002 (by decide +kernel))
    (emptyInterval 10137780041 10137780043 0x2 (by decide +kernel))
    (emptyInterval 10137780043 10137780203 0x2000030000200c6d000020002f0000200003000020010f0000200007000020000300002000110000200005000020000300002000c700002002d70000200003000020000500002000170000200003000020000b000020009700002000030000200007000020006500002000030000200095000020000500002000030000203ca7000020000700002000030000200005000020013d000020000300002001e7000020003d0000200003000020000d000020219500002000030000200017000020000500002000030000200007000020001100002000030000200005000020006d0000200003000020002500002000070000200003000020000b000020023b000020000300002000b30000200005000020000300002011630000200029000020000300002000050000206e29000020000300002000070000200a8100002000030000200c7300002001b10000200003000020001d00002000050000200003000020002b000020000b00002000030000200005000020001f000020000300002000130000200067000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime1039 : Nat.Prime 1039 := by norm_num
private lemma prime1069639 : Nat.Prime 1069639 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime23 (consP prime23 (consP prime337 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime10696391 : Nat.Prime 10696391 := by
  exact certify _ 29 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime1069639 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime22227100499 : Nat.Prime 22227100499 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime1039 (consP prime10696391 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime2879 : Nat.Prime 2879 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime1439 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime829 : Nat.Prime 829 := by norm_num
private lemma prime9949 : Nat.Prime 9949 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime829 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime22227100697 : Nat.Prime 22227100697 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime97 (consP prime2879 (consP prime9949 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime373 : Nat.Prime 373 := by norm_num
private lemma prime28064521 : Nat.Prime 28064521 := by
  exact certify _ 34 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime11 (consP prime19 (consP prime373 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime336774253 : Nat.Prime 336774253 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime28064521 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime22227100699 : Nat.Prime 22227100699 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime11 (consP prime336774253 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime971 : Nat.Prime 971 := by norm_num
private lemma prime22227100799 : Nat.Prime 22227100799 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime7 (consP prime37 (consP prime59 (consP prime107 (consP prime971 nilP))))))) (by decide +kernel) (by decide +kernel)

lemma witness34 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 34 := by
  exact useCertificate 34 22227100499 22227100697 22227100699 22227100799 prime22227100499 prime22227100697 prime22227100699 prime22227100799
    (emptyInterval 22227100499 22227100697 0x2000030000200007000020006b0000200003000020000b000020000500002000030000210f7b000020000700002000030000200005000020a1a50000200003000020016f000020028d00002000030000200017000020008b00002000030000200013000020000500002000030000200007000020000d00002000030000200005000020000b0000200003000020003d00002000070000200003000020312d000020002b000020000300002000c700002000050000200003000020000b00002000110000200003000020000500002000250000200003000020000700002007c300002000030000200065000021682b0000200003000020000d00002000050000200003000020023b00002049550000200003000020000500002049df00002000030000200067000020000b0000200003000020009d000020000d000020000300002000070000200005000020000300002002b30000200251000020000300002000050000200007000020000300002004bd000020001d00002000030000200013000020e7e90000200003000020004f0000200005000020000300002005cf00002024d90000200003000020000500002000290000200003000020000d00002000110000200003000020008300002000070000200003000020059f00002000050000200003000020019900002 (by decide +kernel))
    (emptyInterval 22227100697 22227100699 0x2 (by decide +kernel))
    (emptyInterval 22227100699 22227100799 0x20000300002000050000200061000020000300002000110000200257000020000300002003a9000020001f0000200003000020000700002000050000200003000020001300002000290000200003000020000500002000070000200003000020028700002001150000200003000020000b00002001b70000200003000020004700002000050000200003000020317f000020002f0000200003000020000500002000130000200003000020013d000020000d000020000300002000ad00002000070000200003000020002b0000200005000020000300002001cf000020000b0000200003000020000500002000a3000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime283 : Nat.Prime 283 := by norm_num
private lemma prime36791 : Nat.Prime 36791 := by
  exact certify _ 17 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime13 (consP prime283 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime246426119 : Nat.Prime 246426119 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime17 (consP prime197 (consP prime36791 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime1971408953 : Nat.Prime 1971408953 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime246426119 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime1613 : Nat.Prime 1613 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime13 (consP prime31 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime4693831 : Nat.Prime 4693831 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime97 (consP prime1613 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime28162987 : Nat.Prime 28162987 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime4693831 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime1971409091 : Nat.Prime 1971409091 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime7 (consP prime28162987 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime4483 : Nat.Prime 4483 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime83 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime2250467 : Nat.Prime 2250467 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime251 (consP prime4483 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime1971409093 : Nat.Prime 1971409093 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime73 (consP prime2250467 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime4549 : Nat.Prime 4549 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime379 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime463 : Nat.Prime 463 := by norm_num
private lemma prime108343 : Nat.Prime 108343 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime13 (consP prime463 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime1971409229 : Nat.Prime 1971409229 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime4549 (consP prime108343 nilP)))) (by decide +kernel) (by decide +kernel)

lemma witness35 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 35 := by
  exact useCertificate 35 1971408953 1971409091 1971409093 1971409229 prime1971408953 prime1971409091 prime1971409093 prime1971409229
    (emptyInterval 1971408953 1971409091 0x20000300002000130000200005000020000300002000d300002025f90000200003000020000500002004b100002000030000200007000020001d0000200003000020000d000020008b0000200003000020540d00002000050000200003000020001700002000130000200003000020000500002008f500002000030000200089000020000d0000200003000020000b000020002f0000200003000020000700002000050000200003000020271700002000490000200003000020000500002000070000200003000020001d00002000590000200003000020002b00002000650000200003000020673f0000200005000020000300002005fb000020000b0000200003000020000500002000bf0000200003000020006700002000df0000200003000020001300002000070000200003000020000b000020000500002000030000200011000020000d0000200003000020000500002 (by decide +kernel))
    (emptyInterval 1971409091 1971409093 0x2 (by decide +kernel))
    (emptyInterval 1971409093 1971409229 0x200003000020000500002000070000200003000020000d00002000470000200003000020004f00002001d30000200003000020006d000020000500002000030000200013000020001100002000030000200005000020000d00002000030000200017000020000b0000200003000020001d00002000070000200003000020036d0000200005000020000300002001190000200301000020000300002000050000200013000020000300002041ab000020197900002000030000200007000020026b0000200003000020003500002000050000200003000020000d000020000700002000030000200005000020001f0000200003000020016f000020107300002000030000200407000020000b0000200003000020475100002000050000200003000020000700002000290000200003000020000500002000b50000200003000020000b0000200007000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime106033 : Nat.Prime 106033 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime47 (consP prime47 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime468665861 : Nat.Prime 468665861 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime13 (consP prime17 (consP prime106033 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime2811995167 : Nat.Prime 2811995167 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime468665861 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime1634881 : Nat.Prime 1634881 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime13 (consP prime131 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime2811995321 : Nat.Prime 2811995321 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime43 (consP prime1634881 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime5783 : Nat.Prime 5783 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime7 (consP prime59 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime468665887 : Nat.Prime 468665887 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime13 (consP prime1039 (consP prime5783 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime2811995323 : Nat.Prime 2811995323 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime468665887 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime761 : Nat.Prime 761 := by norm_num
private lemma prime1031 : Nat.Prime 1031 := by norm_num
private lemma prime131969 : Nat.Prime 131969 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime1031 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime2811995453 : Nat.Prime 2811995453 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime761 (consP prime131969 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness36 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 36 := by
  exact useCertificate 36 2811995167 2811995321 2811995323 2811995453 prime2811995167 prime2811995321 prime2811995323 prime2811995453
    (emptyInterval 2811995167 2811995321 0x200003000020005900002000050000200003000020085f00002000b300002000030000200005000020000d000020000300002007cf000020940900002000030000200043000020000700002000030000200a3900002000050000200003000020008900002000110000200003000020000500002081b3000020000300002000130000206f110000200003000020000700002006c50000200003000020004700002000050000200003000020000d0000200007000020000300002000050000200b6f000020000300002001f3000020001d0000200003000020179b000020001300002000030000200025000020000500002000030000200007000020000b00002000030000200005000020001f0000200003000020002900002000070000200003000020001700002001d30000200003000020000b00002000050000200003000020002b00002000350000200003000020000500002006a10000200003000020000700002000110000200003000020000d00002000c7000020000300002 (by decide +kernel))
    (emptyInterval 2811995321 2811995323 0x2 (by decide +kernel))
    (emptyInterval 2811995323 2811995453 0x200003000020001100002006df0000200003000020009d000020004f0000200003000020008b0000200005000020000300002000070000200053000020000300002000050000201993000020000300002000fb000020000700002000030000201c33000020001d0000200003000020000d000020000500002000030000200035000020001f00002000030000200005000020026900002000030000200007000020001700002000030000200013000020000d000020000300002007db00002000050000200003000020006100002000ef00002000030000200005000020002b000020000300002024bb000020033d0000200003000020001d000020000b0000200003000020000700002000050000200003000020001700002002cf0000200003000020000500002000070000200003000020000b00002008f5000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime2437 : Nat.Prime 2437 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime7 (consP prime29 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime9749 : Nat.Prime 9749 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2437 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime877411 : Nat.Prime 877411 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime9749 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime46715116463 : Nat.Prime 46715116463 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime3803 (consP prime877411 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime811 : Nat.Prime 811 := by norm_num
private lemma prime1721 : Nat.Prime 1721 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime43 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime3347 : Nat.Prime 3347 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime239 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime46715116571 : Nat.Prime 46715116571 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime811 (consP prime1721 (consP prime3347 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime7151 : Nat.Prime 7151 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime11 (consP prime13 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime14303 : Nat.Prime 14303 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime7151 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime28607 : Nat.Prime 28607 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime14303 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime45361 : Nat.Prime 45361 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime7 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime46715116573 : Nat.Prime 46715116573 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime28607 (consP prime45361 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime1427 : Nat.Prime 1427 := by norm_num
private lemma prime5039 : Nat.Prime 5039 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime229 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime10079 : Nat.Prime 10079 := by
  exact certify _ 11 _ (by decide) (by decide) (consP prime2 (consP prime5039 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime5839389599 : Nat.Prime 5839389599 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime29 (consP prime1427 (consP prime10079 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime46715116793 : Nat.Prime 46715116793 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5839389599 nilP)))) (by decide +kernel) (by decide +kernel)

lemma witness37 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 37 := by
  exact useCertificate 37 46715116463 46715116571 46715116573 46715116793 prime46715116463 prime46715116571 prime46715116573 prime46715116793
    (emptyInterval 46715116463 46715116571 0x2000030000200007000020000500002000030000200011000020006d000020000300002000050000200007000020000300002015c1000020000b00002000030000200071000020009d0000200003000020002b00002000050000200003000020004f000020001700002000030000200005000020001d0000200003000020004900002000130000200003000020000d00002000070000200003000020005300002000050000200003000020007f00002002b30000200003000020000500002000110000200003000020011b000020000d00002000030000200007000020000b0000200003000020004700002000050000200003000020001f00002000070000200003000020000500002 (by decide +kernel))
    (emptyInterval 46715116571 46715116573 0x2 (by decide +kernel))
    (emptyInterval 46715116573 46715116793 0x200003000020000b000020011500002000030000200013000020001f0000200003000020000700002000050000200003000022772500002000670000200003000020000500002000070000200003000020001700002006d9000020000300002000fb00002000250000200003000020000d00002000050000200003000020003500002002950000200003000020000500002000bf0000200003000021fa2d00002001190000200003000020000b00002000070000200003000020e339000020000500002000030000220a4d000020002b0000200003000020000500002005fb00002000030000207e6b000020001100002000030000200007000020002f0000200003000020194900002000050000200003000022f0a500002000070000200003000020000500002000530000200003000020000d00002000170000200003000020001100002000890000200003000020000b000020000500002000030000200007000020002900002000030000200005000020000d0000200003000020001d000020000700002000030000217a130000200013000020000300002000b5000020000500002000030000200017000020004700002000030000200005000020000b0000200003000020000700002000650000200003000020002500002001990000200003000020002f00002000050000200003000020000b000020026900002000030000200005000020003b000020000300002000a70000200281000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime4603 : Nat.Prime 4603 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime13 (consP prime59 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime5741 : Nat.Prime 5741 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime7 (consP prime41 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime52851647 : Nat.Prime 52851647 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime4603 (consP prime5741 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime14269944691 : Nat.Prime 14269944691 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime52851647 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime881 : Nat.Prime 881 := by norm_num
private lemma prime1033 : Nat.Prime 1033 := by norm_num
private lemma prime72805841 : Nat.Prime 72805841 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime881 (consP prime1033 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime7134972419 : Nat.Prime 7134972419 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime7 (consP prime72805841 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime14269944839 : Nat.Prime 14269944839 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime7134972419 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime38861 : Nat.Prime 38861 := by
  exact certify _ 14 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime29 (consP prime67 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime77723 : Nat.Prime 77723 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime38861 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime6995071 : Nat.Prime 6995071 := by
  exact certify _ 12 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime77723 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime14269944841 : Nat.Prime 14269944841 := by
  exact certify _ 14 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime17 (consP prime6995071 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime46993 : Nat.Prime 46993 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime11 (consP prime89 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime281959 : Nat.Prime 281959 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime46993 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime14269944991 : Nat.Prime 14269944991 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime241 (consP prime281959 nilP)))))) (by decide +kernel) (by decide +kernel)

lemma witness38 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 38 := by
  exact useCertificate 38 14269944691 14269944839 14269944841 14269944991 prime14269944691 prime14269944839 prime14269944841 prime14269944991
    (emptyInterval 14269944691 14269944839 0x2000030000200005000020010f00002000030000200007000020001d00002000030000200011000020000b000020000300002000430000200005000020000300002000e30000200017000020000300002000050000202eeb0000200003000020000b00002000890000200003000020000d00002001b70000200003000020000700002000050000200003000020003d00002009590000200003000020000500002000070000200003000020001d000020000d000020000300002000170000200071000020000300002000a7000020000500002000030000208c5300002000f1000020000300002000050000200c830000200003000020011b00002000130000200003000020000b000020000700002000030000200047000020000500002000030000200011000020012500002000030000200005000020096b00002000030000200095000020001f0000200003000020000700002000e5000020000300002000250000200005000020000300002 (by decide +kernel))
    (emptyInterval 14269944839 14269944841 0x2 (by decide +kernel))
    (emptyInterval 14269944841 14269944991 0x2003a9000020000300002000050000200007000020000300002006d300002000b30000200003000020040f000020dc93000020000300002000e90000200005000020000300002074a7000020001100002000030000200005000020000b0000200003000020000d00002000170000200003000020001d00002000070000200003000020023b00002000050000200003000020000b0000204eb500002000030000200005000020000d00002000030000200025000020002900002000030000200007000021b97f0000200003000020003b000020000500002000030000200017000020000700002000030000200005000020001f00002000030000200013000020000b00002000030000200065000020004900002000030000200b3f000020000500002000030000200007000020002b00002000030000200005000020157f000020000300002005570000200007000020000300002046390000200013000020000300002020470000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime7691 : Nat.Prime 7691 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime769 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime29881 : Nat.Prime 29881 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime83 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime108012942371 : Nat.Prime 108012942371 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime47 (consP prime7691 (consP prime29881 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime216025884743 : Nat.Prime 216025884743 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime108012942371 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime105883 : Nat.Prime 105883 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime2521 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime216025884857 : Nat.Prime 216025884857 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime181 (consP prime1409 (consP prime105883 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime6959 : Nat.Prime 6959 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime7 (consP prime71 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime739111 : Nat.Prime 739111 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime71 (consP prime347 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime216025884859 : Nat.Prime 216025884859 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime6959 (consP prime739111 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime179 : Nat.Prime 179 := by norm_num
private lemma prime587 : Nat.Prime 587 := by norm_num
private lemma prime5711 : Nat.Prime 5711 := by
  exact certify _ 19 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime571 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime21602588509 : Nat.Prime 21602588509 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime179 (consP prime587 (consP prime5711 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime216025885091 : Nat.Prime 216025885091 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime21602588509 nilP))) (by decide +kernel) (by decide +kernel)

lemma witness39 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 39 := by
  exact useCertificate 39 216025884743 216025884857 216025884859 216025885091 prime216025884743 prime216025884857 prime216025884859 prime216025885091
    (emptyInterval 216025884743 216025884857 0x20000300002070ed00002000070000200003000020001100002000050000200003000020000d00002002e300002000030000200005000020000b0000200003000024da1f000020035900002000030000200007000020006b0000200003000024f7ff00002000050000200003000020000b0000200007000020000300002000050000217e870000200003000020001f0000200095000020000300002049190000215a5b0000200003000020002f00002000050000200003000020000700002000110000200003000020000500002001e70000200003000020006100002000070000200003000020000d0000200067000020000300002001a50000200005000020000300002001c900002000530000200003000020000500002 (by decide +kernel))
    (emptyInterval 216025884857 216025884859 0x2 (by decide +kernel))
    (emptyInterval 216025884859 216025885091 0x2000030000200685000020000500002000030000200053000020001d00002000030000200005000020013d0000200003000020002f000020007f000020000300002001df00002000070000200003000020296f000020000500002000030000200011000020000d00002000030000200005000020314b00002000030000203611000020001300002000030000200007000020000b0000200003000020004900002000050000200003000020001d000020000700002000030000200005000020002b0000200003000020000b000020009d0000200003000021e8b300002003370000200003000020000d00002000050000200003000020000700002000c7000020000300002000050000200011000020000300002138cd00002000070000200003000020063d000020000d0000200003000020004f000020000500002000030000200013000020055700002000030000200005000020025f0000200003000020000700002000250000200003000020000b00002019db000020000300002032350000200005000020000300002058c700002000350000200003000020000500002000130000200003000020000d00002000170000200003000020004300002008f5000020000300002000070000200005000020000300002000ad000020000b0000200003000020000500002000070000200003000020003d0000200047000020000300002001bb00002000110000200003000020000b0000200005000020000300002000170000200a7b000020000300002000050000200665000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime15274807 : Nat.Prime 15274807 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime17 (consP prime17 (consP prime23 (consP prime383 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime42158467321 : Nat.Prime 42158467321 := by
  exact certify _ 14 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime23 (consP prime15274807 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime5839 : Nat.Prime 5839 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime139 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime47501 : Nat.Prime 47501 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime5 (consP prime5 (consP prime5 (consP prime19 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime42158467529 : Nat.Prime 42158467529 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime19 (consP prime5839 (consP prime47501 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime4547839 : Nat.Prime 4547839 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime29 (consP prime59 (consP prime443 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime42158467531 : Nat.Prime 42158467531 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime103 (consP prime4547839 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime521 : Nat.Prime 521 := by norm_num
private lemma prime2153 : Nat.Prime 2153 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime269 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime6730279 : Nat.Prime 6730279 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime521 (consP prime2153 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime42158467657 : Nat.Prime 42158467657 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime29 (consP prime6730279 nilP)))))))) (by decide +kernel) (by decide +kernel)

lemma witness40 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 40 := by
  exact useCertificate 40 42158467321 42158467529 42158467531 42158467657 prime42158467321 prime42158467529 prime42158467531 prime42158467657
    (emptyInterval 42158467321 42158467529 0x2000030000200005000020003b000020000300002000070000200025000020000300002001c1000020001d0000200003000020000d000020000500002000030000200011000020003500002000030000200005000020ff4d0000200003000021f415000020013d0000200003000020000b000020000d0000200003000020000700002000050000200003000020001300002000490000200003000020000500002000070000200003000020c65900002008150000200003000020001d000020037100002000030000200185000020000500002000030000200251000020000b0000200003000020000500002000110000200003000020000d00002000670000200003000020002900002000070000200003000020000b0000200005000020000300002086870000201eef00002000030000200005000020000d00002000030000200011000020085d00002000030000200007000020001f0000200003000020254f000020000500002000030000200407000020000700002000030000200005000020000b0000200003000020002500002002bd0000200003000020010d000020018d00002000030000200013000020000500002000030000200007000020002f0000200003000020000500002000170000200003000020002b0000200007000020000300002011fb0000200011000020000300002027b90000200005000020000300002 (by decide +kernel))
    (emptyInterval 42158467529 42158467531 0x2 (by decide +kernel))
    (emptyInterval 42158467531 42158467657 0x200005000020000300002223cd000020da5900002000030000200005000022cf7d0000200003000020001f000020000b0000200003000020006700002000070000200003000020001d00002000050000200003000020015b000020001700002000030000200005000021309f0000200003000021cf8d000022899d00002000030000200007000020026b0000200003000020002b000020000500002000030000200025000020000700002000030000200005000020005900002000030000220f6b000020001f00002000030000200017000020000b00002000030000200c95000020000500002000030000200007000020000d0000200003000020000500002000430000200003000020000b00002000070000200003000020004700002004550000200003000020002f0000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime2971 : Nat.Prime 2971 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime11 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime7351 : Nat.Prime 7351 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime5 (consP prime7 (consP prime7 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime131038927 : Nat.Prime 131038927 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime2971 (consP prime7351 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime55822582903 : Nat.Prime 55822582903 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime71 (consP prime131038927 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime2543 : Nat.Prime 2543 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime31 (consP prime41 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime7919 : Nat.Prime 7919 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime37 (consP prime107 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime2537390143 : Nat.Prime 2537390143 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime2543 (consP prime7919 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime55822583147 : Nat.Prime 55822583147 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime2537390143 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime2111 : Nat.Prime 2111 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime211 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime115981 : Nat.Prime 115981 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime1933 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime55822583149 : Nat.Prime 55822583149 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime19 (consP prime2111 (consP prime115981 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime163 : Nat.Prime 163 := by norm_num
private lemma prime3539 : Nat.Prime 3539 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime29 (consP prime61 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime49547 : Nat.Prime 49547 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime3539 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime396377 : Nat.Prime 396377 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime49547 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime3171017 : Nat.Prime 3171017 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime396377 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime55822583269 : Nat.Prime 55822583269 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime163 (consP prime3171017 nilP))))))) (by decide +kernel) (by decide +kernel)

lemma witness41 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 41 := by
  exact useCertificate 41 55822582903 55822583147 55822583149 55822583269 prime55822582903 prime55822583147 prime55822583149 prime55822583269
    (emptyInterval 55822582903 55822583147 0x200003000020003b000020000d000020000300002000110000200005000020000300002000070000200013000020000300002000050000216cc7000020000300002014cb00002000070000200003000020000b000020001d000020000300002000c700002000050000200003000020002b00002010c100002000030000200005000020003d00002000030000200007000020004900002000030000203491000022fb0f0000200003000020016f000020000500002000030000209271000020000b00002000030000200005000020000d00002000030000200061000020002500002000030000200013000020002f000020000300002000070000200005000020000300002000b5000020015100002000030000200005000020000700002000030000205a9d000020004300002000030000230803000020001700002000030000200b2900002000050000200003000020000d000020035500002000030000200005000020000b00002000030000200035000020014b00002000030000206bff00002000070000200003000020051100002000050000200003000020000b00002000fb00002000030000200005000020001f00002000030000202ccb000020001100002000030000200007000020010f0000200003000020002f00002000050000200003000020d2fb0000200007000020000300002000050000200cf700002000030000200013000020000b0000200003000020000d0000216ab100002000030000205afd000020000500002000030000200007000020007f000020000300002000050000217fcb000020000300002000250000200007000020000300002 (by decide +kernel))
    (emptyInterval 55822583147 55822583149 0x2 (by decide +kernel))
    (emptyInterval 55822583149 55822583269 0x20000b000020000300002005cb00002000290000200003000020000700002000050000200003000020001700002002650000200003000020000500002000070000200003000020001100002001910000200003000020004900002000e50000200003000020001d00002000050000200003000020001f000020000d0000200003000020000500002003290000200003000020013d000020008900002000030000200293000020000700002000030000200a6f0000200005000020000300002002830000200a4900002000030000200005000020004f0000200003000020000b00002003cb0000200003000020000700002000110000200003000020000d00002000050000200003000020004300002000070000200003000020000500002326cf000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime1063 : Nat.Prime 1063 := by norm_num
private lemma prime234547 : Nat.Prime 234547 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime13 (consP prime31 (consP prime97 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime137127903551 : Nat.Prime 137127903551 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5 (consP prime11 (consP prime1063 (consP prime234547 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime29630057 : Nat.Prime 29630057 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime79 (consP prime173 (consP prime271 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime137127903797 : Nat.Prime 137127903797 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime13 (consP prime89 (consP prime29630057 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime127 : Nat.Prime 127 := by norm_num
private lemma prime8689 : Nat.Prime 8689 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime181 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime137127903799 : Nat.Prime 137127903799 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime127 (consP prime139 (consP prime149 (consP prime8689 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime3301 : Nat.Prime 3301 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime5 (consP prime11 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime21391 : Nat.Prime 21391 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime23 (consP prime31 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime137127903923 : Nat.Prime 137127903923 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime971 (consP prime3301 (consP prime21391 nilP)))) (by decide +kernel) (by decide +kernel)

lemma witness42 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 42 := by
  exact useCertificate 42 137127903551 137127903797 137127903799 137127903923 prime137127903551 prime137127903797 prime137127903799 prime137127903923
    (emptyInterval 137127903551 137127903797 0x200003000020026b0000201fe10000200003000020000700002000050000200003000020000b00002000170000200003000020000500002000070000200003000021f8c500002000130000200003000020009700002001f70000200003000020000d0000200005000020000300002003c700002007cf00002000030000200005000020001100002000030000212f49000020000b00002000030000200017000020000700002000030000200c4100002000050000200003000020008300002013df0000200003000020000500002000610000200003000020001100002000590000200003000020000700002002510000200003000020002900002000050000200003000020001300002000070000200003000020000500002000250000200003000020000d00002002ab0000200003000022ccb1000020000b000020000300002019fd000020000500002000030000200007000020008b00002000030000200005000020000d0000200003000020000b00002000070000200003000020004300002000110000200003000020002f00002000050000200003000020024b000020001d000020000300002000050000200071000020000300002000070000200119000020000300002000c500002000530000200003000020001100002000050000200003000020000d0000200107000020000300002000050000205e130000200003000025678500002000b50000200003000020000b00002113db0000200003000020000700002000050000200003000020001d0000204a410000200003000020000500002000070000200003000020002b00002000a70000200003000020025f00002 (by decide +kernel))
    (emptyInterval 137127903797 137127903799 0x2 (by decide +kernel))
    (emptyInterval 137127903799 137127903923 0x200003000020001300002000170000200003000020000700002000430000200003000020006100002000050000200003000020001f000020000700002000030000200005000020041b0000200003000020202d000020000d00002000030000200283000020001300002000030000201b25000020000500002000030000200007000020000b00002000030000200005000020017500002000030000202363000020000700002000030000249537000020011b0000200003000020000b000020000500002000030000200d8b000020001f000020000300002000050000214f8f0000200003000020000700002003550000200003000020009d000024c7d10000200003000020002b000020000500002000030000200011000020000d00002000030000200005000020000b000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime1151 : Nat.Prime 1151 := by norm_num
private lemma prime631 : Nat.Prime 631 := by norm_num
private lemma prime7573 : Nat.Prime 7573 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime631 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime122031323 : Nat.Prime 122031323 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime1151 (consP prime7573 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime288482047573 : Nat.Prime 288482047573 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime197 (consP prime122031323 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime8867 : Nat.Prime 8867 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime13 (consP prime31 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime1241381 : Nat.Prime 1241381 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime7 (consP prime8867 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime288482047829 : Nat.Prime 288482047829 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime13 (consP prime41 (consP prime109 (consP prime1241381 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime2221 : Nat.Prime 2221 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime37 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime1068452029 : Nat.Prime 1068452029 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime7 (consP prime23 (consP prime83 (consP prime2221 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime288482047831 : Nat.Prime 288482047831 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime5 (consP prime1068452029 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime331 : Nat.Prime 331 := by norm_num
private lemma prime7283 : Nat.Prime 7283 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime11 (consP prime331 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime15497 : Nat.Prime 15497 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime13 (consP prime149 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime288482047957 : Nat.Prime 288482047957 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime71 (consP prime7283 (consP prime15497 nilP))))))) (by decide +kernel) (by decide +kernel)

lemma witness43 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 43 := by
  exact useCertificate 43 288482047573 288482047829 288482047831 288482047957 prime288482047573 prime288482047829 prime288482047831 prime288482047957
    (emptyInterval 288482047573 288482047829 0x200003000020000500002000ef00002000030000200007000020002f00002000030000200017000020002500002000030000215ef900002000050000200003000020040f000020000b0000200003000020000500002005fb0000200003000020000d0000200013000020000300002008e1000020860f00002000030000200007000020000500002000030000210e6500002000c5000020000300002000050000200007000020000300002524570000200011000020000300002009f5000020001d0000200003000020003b000020000500002000030000200161000020652f00002000030000200005000020000b0000200003000020004900002001cd0000200003000020001100002000070000200003000020001f00002000050000200003000020000b00002091130000200003000020000500002366e3000020000300002002dd000020051b0000200003000020000700002003fb000020000300002000970000200005000020000300002002690000200007000020000300002000050000200013000020000300002000c7000020000b00002000030000200025000020010d000020000300002000e500002000050000200003000020000700002000890000200003000020000500002000530000200003000022b04f00002000070000200003000020000d000020004f000020000300002005ad00002000050000200003000020001100002000a300002000030000200005000020040900002000030000200007000020000d00002000030000200bfb000020000b000020000300002000130000200005000020000300002153af00002000250000200003000020000500002000170000200003000020000b000020001d000020000300002 (by decide +kernel))
    (emptyInterval 288482047829 288482047831 0x2 (by decide +kernel))
    (emptyInterval 288482047831 288482047957 0x2000050000200003000020001700002005d100002000030000200005000020065500002000030000200013000020006d00002000030000269425000020000700002000030000200011000020000500002000030000229803000020000d0000200003000020000500002006170000200003000020000b00002000610000200003000020000700002000130000200003000020fa210000200005000020000300002764f5000020000700002000030000200005000024f63d0000200003000020058f0000222387000020000300002001bb00002000350000200003000020000d000020000500002000030000200007000020001100002000030000200005000020062b00002000030000200c3100002000070000200003000020000b000020000d000020000300002022630000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime863 : Nat.Prime 863 := by norm_num
private lemma prime66304291 : Nat.Prime 66304291 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime13 (consP prime197 (consP prime863 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime55165170113 : Nat.Prime 55165170113 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime13 (consP prime66304291 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime11212433 : Nat.Prime 11212433 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime7 (consP prime11 (consP prime19 (consP prime479 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime5516517037 : Nat.Prime 5516517037 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime41 (consP prime11212433 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime55165170371 : Nat.Prime 55165170371 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime5516517037 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime919 : Nat.Prime 919 := by norm_num
private lemma prime25733 : Nat.Prime 25733 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime919 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime353622887 : Nat.Prime 353622887 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime6871 (consP prime25733 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime55165170373 : Nat.Prime 55165170373 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime13 (consP prime353622887 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime6247 : Nat.Prime 6247 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime347 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime14767 : Nat.Prime 14767 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime23 (consP prime107 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime55165170503 : Nat.Prime 55165170503 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime13 (consP prime23 (consP prime6247 (consP prime14767 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness44 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 44 := by
  exact useCertificate 44 55165170113 55165170371 55165170373 55165170503 prime55165170113 prime55165170371 prime55165170373 prime55165170503
    (emptyInterval 55165170113 55165170371 0x2000030000201777000020000500002000030000200007000020000d0000200003000020000500002001b10000200003000020008900002000070000200003000020042500002000170000200003000020001d00002000050000200003000020008b000020094f0000200003000020000500002000110000200003000020000700002000430000200003000020000b00002000b30000200003000020000d0000200005000020000300002001d300002001eb0000200003000020000500002001670000200003000020001100002000a70000200003000020f8e7000020000d000020000300002000070000200005000020000300002000bf000020000b00002000030000200005000020000700002000030000200047000020003500002000030000200185000020001f0000200003000020000b000020000500002000030000206779000020002500002000030000200005000020003d0000200003000020000d000020009d0000200003000020013d0000200007000020000300002000e300002000050000200003000020006d000020001300002000030000200005000020000b00002000030000200049000020005900002000030000200007000022c2df0000200003000020001100002000050000200003000020000b00002000070000200003000020000500002002650000200003000020044300002071c90000200003000020001d00002000f1000020000300002000170000200005000020000300002000070000224e8300002000030000200005000020035f00002000030000200083000020000700002000030000200013000020170f0000200003000020001f0000200005000020000300002000c100002000110000200003000020000500002 (by decide +kernel))
    (emptyInterval 55165170371 55165170373 0x2 (by decide +kernel))
    (emptyInterval 55165170373 55165170503 0x200003000020001f000020023b00002000030000200011000020004900002000030000200007000020000500002000030000204b59000020001700002000030000200005000020000700002000030000200035000020000b0000200003000020000d00002000250000200003000020002f00002000050000200003000020003b00002062d700002000030000200005000022b35d000020000300002001a5000020000d0000200003000020001700002000070000200003000020010d0000200005000020000300002001f7000020071f000020000300002000050000200aab00002000030000200061000020009500002000030000200007000020000b0000200003000020032900002000050000200003000020001100002000070000200003000020000500002003470000200003000020000b000020002b000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime1783 : Nat.Prime 1783 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime3 (consP prime11 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime6869 : Nat.Prime 6869 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime17 (consP prime101 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime2204536861 : Nat.Prime 2204536861 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime1783 (consP prime6869 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime92590548163 : Nat.Prime 92590548163 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime2204536861 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime15319 : Nat.Prime 15319 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime23 (consP prime37 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime1499 : Nat.Prime 1499 := by norm_num
private lemma prime35977 : Nat.Prime 35977 := by
  exact certify _ 10 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime1499 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime215863 : Nat.Prime 215863 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime35977 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime92590548317 : Nat.Prime 92590548317 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime7 (consP prime15319 (consP prime215863 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime11109977 : Nat.Prime 11109977 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime17 (consP prime151 (consP prime541 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime92590548319 : Nat.Prime 92590548319 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime463 (consP prime11109977 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime4657 : Nat.Prime 4657 := by
  exact certify _ 15 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime97 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime2017 : Nat.Prime 2017 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime7 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime8069 : Nat.Prime 8069 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2017 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime6613610609 : Nat.Prime 6613610609 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime11 (consP prime4657 (consP prime8069 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime92590548527 : Nat.Prime 92590548527 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime6613610609 nilP))) (by decide +kernel) (by decide +kernel)

lemma witness45 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 45 := by
  exact useCertificate 45 92590548163 92590548317 92590548319 92590548527 prime92590548163 prime92590548317 prime92590548319 prime92590548527
    (emptyInterval 92590548163 92590548317 0x20000300002002c5000020001f0000200003000020001300002000050000200003000020003d000020001700002000030000200005000020003b0000200003000020006b00002000250000200003000020001d00002000070000200003000020425b00002000050000200003000020000d00002000130000200003000020000500002000110000200003000020000b00002074410000200003000020000700002000c50000200003000020033d0000200005000020000300002003590000200007000020000300002000050000201835000020000300002000110000200043000020000300002001e7000020012500002000030000223da9000020000500002000030000200007000020002b000020000300002000050000202b6f000020000300002000a300002000070000200003000020000b00002000e90000200003000020001f000020000500002000030000200c5f000020003d00002000030000200005000020002900002000030000200007000020000d000020000300002 (by decide +kernel))
    (emptyInterval 92590548317 92590548319 0x2 (by decide +kernel))
    (emptyInterval 92590548319 92590548527 0x200003000020000b0000205f77000020000300002004ff00002000050000200003000020018d000020002500002000030000200005000020006b0000200003000020007f0000200013000020000300002000350000200007000020000300002003ad000020000500002000030000206a37000020000b00002000030000200005000020009500002000030000200293000020001100002000030000200007000020004f0000200003000020000b0000200005000020000300002280d3000020000700002000030000200005000020002f00002000030000211ca700002000170000200003000020001100002000e50000200003000020000d000020000500002000030000200007000020002900002000030000200005000020000b00002000030000201709000020000700002000030000200065000020000d000020000300002000fb00002000050000200003000020000b00002000670000200003000020000500002000130000200003000020000700002007e10000200003000020001f00002000b50000200003000020008b000020000500002000030000200025000020022d0000200003000020000500002006fd0000200003000020000d000020000b0000200003000020b54b000020001d000020000300002000070000200005000020000300002000110000200239000020000300002000050000200007000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime8693 : Nat.Prime 8693 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime41 (consP prime53 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime512389 : Nat.Prime 512389 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime43 (consP prime331 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime195984693389 : Nat.Prime 195984693389 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime11 (consP prime8693 (consP prime512389 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime947 : Nat.Prime 947 := by norm_num
private lemma prime263 : Nat.Prime 263 := by norm_num
private lemma prime1579 : Nat.Prime 1579 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime263 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime195984693659 : Nat.Prime 195984693659 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime13 (consP prime71 (consP prime71 (consP prime947 (consP prime1579 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime601 : Nat.Prime 601 := by norm_num
private lemma prime195984693661 : Nat.Prime 195984693661 := by
  exact certify _ 18 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime113 (consP prime601 (consP prime6871 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime13729 : Nat.Prime 13729 := by
  exact certify _ 23 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime11 (consP prime13 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime5821097 : Nat.Prime 5821097 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime53 (consP prime13729 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime195984693797 : Nat.Prime 195984693797 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime19 (consP prime443 (consP prime5821097 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness46 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 46 := by
  exact useCertificate 46 195984693389 195984693659 195984693661 195984693797 prime195984693389 prime195984693659 prime195984693661 prime195984693797
    (emptyInterval 195984693389 195984693659 0x20000300002000050000200007000020000300002002f500002000110000200003000023433d000020000b0000200003000020386f0000200005000020000300002007b5000021ac150000200003000020000500002000610000200003000020000b000020de5b0000200003000020001100002000070000200003000020001d000020000500002000030000200059000020139100002000030000200005000020000d00002000030000200b2300002000130000200003000020000700002001c90000200003000020011b000020000500002000030000200035000020000700002000030000200005000022e8b90000200003000020001700002000290000200003000020000b0000200a1f0000200003000020007100002000050000200003000020000700002014b1000020000300002000050000200025000020000300002000a30000200007000020000300002005b3000020010f00002000030000200049000020000500002000030000200011000020000b00002000030000200005000020094900002000030000200007000020001f00002000030000200043000020001d0000200003000020000b000020000500002000030000202f830000200277000020000300002000050000200013000020000300002000c100002000170000200003000020000d000020005300002000030000200007000020000500002000030000207b710000216471000020000300002000050000200007000020000300002095cf000020000d0000200003000020001d0000200b110000200003000020009700002000050000200003000020000b0000202b99000020000300002000050000200115000020000300002000110000203ee100002000030000204bd900002000070000200003000020001300002000050000200003000020031d00002 (by decide +kernel))
    (emptyInterval 195984693659 195984693661 0x2 (by decide +kernel))
    (emptyInterval 195984693661 195984693797 0x200003000020000700002004b10000200003000022288300002000050000200003000020001d000020000700002000030000200005000020000b000020000300002002ab00002000df000020000300002000fb000020004300002000030000202f81000020000500002000030000200007000020000d0000200003000020000500002000170000200003000020001300002000070000200003000020025700002013c30000200003000020023b00002000050000200003000020002900002001fd00002000030000200005000020016f00002000030000200007000020000b000020000300002000b300002000130000200003000020000d00002000050000200003000020003d000020017f00002000030000200005000020001f0000200003000020024b0000200035000020000300002000ad000020000d000020000300002000070000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime19211 : Nat.Prime 19211 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime17 (consP prime113 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime23629 : Nat.Prime 23629 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime11 (consP prime179 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime9078734381 : Nat.Prime 9078734381 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime19211 (consP prime23629 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime181574687621 : Nat.Prime 181574687621 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime5 (consP prime9078734381 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime659 : Nat.Prime 659 := by norm_num
private lemma prime23671 : Nat.Prime 23671 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime263 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime1420261 : Nat.Prime 1420261 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime5 (consP prime23671 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime181574687807 : Nat.Prime 181574687807 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime97 (consP prime659 (consP prime1420261 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime14449 : Nat.Prime 14449 := by
  exact certify _ 22 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime7 (consP prime43 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime21817 : Nat.Prime 21817 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime101 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime181574687809 : Nat.Prime 181574687809 := by
  exact certify _ 29 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime14449 (consP prime21817 nilP)))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime3217 : Nat.Prime 3217 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime67 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime94965841 : Nat.Prime 94965841 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime5 (consP prime41 (consP prime3217 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime181574687993 : Nat.Prime 181574687993 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime239 (consP prime94965841 nilP))))) (by decide +kernel) (by decide +kernel)

lemma witness47 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 47 := by
  exact useCertificate 47 181574687621 181574687807 181574687809 181574687993 prime181574687621 prime181574687807 prime181574687809 prime181574687993
    (emptyInterval 181574687621 181574687807 0x2000030000200053000020000d000020000300002016b5000020000500002000030000200007000020000b00002000030000200005000020001f000020000300002000110000200007000020000300002008c300002005290000200003000020000b00002000050000200003000020002900002000590000200003000020000500002000ef00002000030000200007000020001300002000030000200017000020001d000020000300002000ad000020000500002000030000203cb500002024cb00002000030000200005000020000b0000200003000020667300002062dd000020000300002001b700002000110000200003000020000700002000050000200003000020000b00002004e1000020000300002000050000200007000020000300002004070000211b550000200003000020001d00002004c10000200003000020001100002000050000200003000020000d000020002f00002000030000200005000020008b0000200003000020001f000020000b000020000300002004090000200007000020000300002015c500002000050000200003000020014b0000200fd30000200003000020000500002000130000200003000020023b00002003710000200003000020000700002 (by decide +kernel))
    (emptyInterval 181574687807 181574687809 0x2 (by decide +kernel))
    (emptyInterval 181574687809 181574687993 0x200003000020004900002000070000200003000020000d000022b87100002000030000200035000020000500002000030000209f7d000020001f00002000030000200005000020002500002000030000200007000020000d0000200003000022f2df000020002f00002000030000254e450000200005000020000300002000470000200107000020000300002000050000201763000020000300002006fb00002000170000200003000020002b000020000b000020000300002000070000200005000020000300002000e3000020004f0000200003000020000500002000070000200003000020000b000020003b0000200003000020011b000020214100002000030000200065000020000500002000030000200011000020000d000020000300002000050000202e9d0000200003000020e7f10000213e8f000020000300002001a300002000070000200003000020001d0000200005000020000300002000b500002000b300002000030000200005000020002900002000030000204645000020002b0000200003000020000700002000c50000200003000020000d0000200005000020000300002002330000200007000020000300002000050000200011000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime6481 : Nat.Prime 6481 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime3 (consP prime5 nilP))))))))) (by decide +kernel) (by decide +kernel)
private lemma prime7879 : Nat.Prime 7879 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime13 (consP prime101 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime3451003 : Nat.Prime 3451003 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime73 (consP prime7879 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime134195702659 : Nat.Prime 134195702659 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime6481 (consP prime3451003 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime1289 : Nat.Prime 1289 := by norm_num
private lemma prime128294171 : Nat.Prime 128294171 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime37 (consP prime269 (consP prime1289 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime134195702867 : Nat.Prime 134195702867 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime523 (consP prime128294171 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime5009 : Nat.Prime 5009 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime313 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime5449793 : Nat.Prime 5449793 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime17 (consP prime5009 nilP)))))))) (by decide +kernel) (by decide +kernel)
private lemma prime3727658413 : Nat.Prime 3727658413 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime19 (consP prime5449793 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime134195702869 : Nat.Prime 134195702869 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3727658413 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime2609 : Nat.Prime 2609 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime163 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime1377553 : Nat.Prime 1377553 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime11 (consP prime2609 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime134195703049 : Nat.Prime 134195703049 := by
  exact certify _ 13 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime3 (consP prime3 (consP prime3 (consP prime11 (consP prime41 (consP prime1377553 nilP))))))))) (by decide +kernel) (by decide +kernel)

lemma witness49 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 49 := by
  exact useCertificate 49 134195702659 134195702867 134195702869 134195703049 prime134195702659 prime134195702867 prime134195702869 prime134195703049
    (emptyInterval 134195702659 134195702867 0x20000300002000b5000020000b0000200003000020002b000020000500002000030000200007000020000d0000200003000020000500002000290000200003000020000b00002000070000200003000020006d000020878f0000200003000020004900002000050000200003000021f3a90000200025000020000300002000050000200013000020000300002000070000200011000020000300002000670000206c190000200003000020000d00002000050000200003000020004700002003d700002000030000200005000020001d000020000300002000170000206a910000200003000020000b000020000d00002000030000200007000020000500002000030000200029000020025900002000030000200005000020000700002000030000200089000020001f0000200003000020009d000020006100002000030000200013000020000500002000030000200a21000020000b0000200003000020000500002000350000200003000020000d00002002ab0000200003000020009700002000070000200003000020000b0000200005000020000300002000d3000020001300002000030000200005000020000d000020000300002084af0000200017000020000300002000070000200049000020000300002000b3000020000500002000030000200011000020000700002000030000200005000020000b000020000300002 (by decide +kernel))
    (emptyInterval 134195702867 134195702869 0x2 (by decide +kernel))
    (emptyInterval 134195702869 134195703049 0x2000070000200003000020006b00002000130000200003000020000b00002000050000200003000020000d000020002b000020000300002000050000200089000020000300002000070000200053000020000300002009e3000020001100002000030000200029000020000500002000030000202a6d000020028300002000030000200005000020000b000020000300002146cf000020021d000020000300002000ef000020002f0000200003000020000700002000050000200003000020000b00002002bd000020000300002000050000200007000020000300002000e9000020001d0000200003000020000d0000201ebb0000200003000020a89700002000050000200003000020151700002000c100002000030000200005000020001f0000200003000020011b000020000b000020000300002000a30000200007000020000300002000170000200005000020000300002014d50000200011000020000300002000050000202e5b0000200003000020001d000020038b0000200003000020000700002020690000200003000020002f00002000050000200003000020013d00002000070000200003000020000500002000bf000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime2927 : Nat.Prime 2927 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime7 (consP prime11 (consP prime19 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime5227 : Nat.Prime 5227 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime13 (consP prime67 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime393929697893 : Nat.Prime 393929697893 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime41 (consP prime157 (consP prime2927 (consP prime5227 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime317 : Nat.Prime 317 := by norm_num
private lemma prime109049 : Nat.Prime 109049 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime43 (consP prime317 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime821 : Nat.Prime 821 := by norm_num
private lemma prime361241 : Nat.Prime 361241 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime11 (consP prime821 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime393929698091 : Nat.Prime 393929698091 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime109049 (consP prime361241 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime3967 : Nat.Prime 3967 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime661 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime63473 : Nat.Prime 63473 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime3967 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime35798773 : Nat.Prime 35798773 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime47 (consP prime63473 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime393929698093 : Nat.Prime 393929698093 := by
  exact certify _ 5 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime7 (consP prime131 (consP prime35798773 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime12329 : Nat.Prime 12329 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime23 (consP prime67 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime285281 : Nat.Prime 285281 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime5 (consP prime1783 nilP))))))) (by decide +kernel) (by decide +kernel)
private lemma prime393929698289 : Nat.Prime 393929698289 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime2 (consP prime7 (consP prime12329 (consP prime285281 nilP))))))) (by decide +kernel) (by decide +kernel)

lemma witness50 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 50 := by
  exact useCertificate 50 393929697893 393929698091 393929698093 393929698289 prime393929697893 prime393929698091 prime393929698093 prime393929698289
    (emptyInterval 393929697893 393929698091 0x2000030000200059000020000500002000030000208153000026f75b0000200003000020000500002000950000200003000021302b000020002b0000200003000020000b000029703300002000030000200007000020000500002000030000223b8d000020009d0000200003000020000500002000070000200003000020001d000020003b0000200003000020021d0000200167000020000300002009f700002000050000200003000020035f000020000b0000200003000020000500002000e3000020000300002000110000200a130000200003000020001f00002000070000200003000020000b000020000500002000030000200dab00002000a70000200003000020000500002000350000200003000020001700002000430000200003000020000700002056e70000200003000020000d00002000050000200003000020003d000020000700002000030000200005000020000b00002000030000263997000020753b00002000030000200013000020000d0000200003000020005300002000050000200003000020000700002002a500002000030000200005000020001d0000200003000020003b0000200007000020000300002001070000201f0d0000200003000020001100002000050000200003000020139300002026ef0000200003000020000500002 (by decide +kernel))
    (emptyInterval 393929698091 393929698093 0x2 (by decide +kernel))
    (emptyInterval 393929698093 393929698289 0x2000030000200005000020000b0000200003000020000d000020071f0000200003000020003b000020001d0000200003000020000700002000050000200003000020000b00002001c900002000030000200005000020000700002000030000201c4b0000200011000020000300002095cf000020078d0000200003000020002500002000050000200003000020006700002003fb00002000030000200005000020008300002000030000200557000020000b0000200003000020001100002000070000200003000020011900002000050000200003000020000d0000205aa300002000030000200005000020017f0000200003000020001f00002027ef0000200003000020000700002008510000200003000020146f00002000050000200003000020001300002000070000200003000020000500002000170000200003000020d1d500002224b90000200003000020002b000020000b000020000300002017f5000020000500002000030000200007000020170f0000200003000020000500002000130000200003000020000b00002000070000200003000020000d0000203fcd000020000300002000170000200005000020000300002000110000205a1100002000030000200005000020005300002000030000200007000020000d000020000300002 (by decide +kernel))
    (by decide +kernel)

private lemma prime953 : Nat.Prime 953 := by norm_num
private lemma prime1907 : Nat.Prime 1907 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime953 nilP)) (by decide +kernel) (by decide +kernel)
private lemma prime9929 : Nat.Prime 9929 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime17 (consP prime73 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime79433 : Nat.Prime 79433 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime2 (consP prime9929 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime120880027339 : Nat.Prime 120880027339 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime19 (consP prime1907 (consP prime79433 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime1433 : Nat.Prime 1433 := by norm_num
private lemma prime19709 : Nat.Prime 19709 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime13 (consP prime379 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime282429971 : Nat.Prime 282429971 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime1433 (consP prime19709 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime120880027589 : Nat.Prime 120880027589 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime107 (consP prime282429971 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime277 : Nat.Prime 277 := by norm_num
private lemma prime1663 : Nat.Prime 1663 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime277 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime7211 : Nat.Prime 7211 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime5 (consP prime7 (consP prime103 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime86533 : Nat.Prime 86533 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime7211 nilP)))) (by decide +kernel) (by decide +kernel)
private lemma prime346133 : Nat.Prime 346133 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime86533 nilP))) (by decide +kernel) (by decide +kernel)
private lemma prime120880027591 : Nat.Prime 120880027591 := by
  exact certify _ 7 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime7 (consP prime1663 (consP prime346133 nilP)))))) (by decide +kernel) (by decide +kernel)
private lemma prime3877 : Nat.Prime 3877 := by
  exact certify _ 2 _ (by decide) (by decide) (consP prime2 (consP prime2 (consP prime3 (consP prime17 (consP prime19 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime581551 : Nat.Prime 581551 := by
  exact certify _ 3 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime5 (consP prime5 (consP prime3877 nilP))))) (by decide +kernel) (by decide +kernel)
private lemma prime120880027759 : Nat.Prime 120880027759 := by
  exact certify _ 6 _ (by decide) (by decide) (consP prime2 (consP prime3 (consP prime7 (consP prime7 (consP prime7 (consP prime101 (consP prime581551 nilP))))))) (by decide +kernel) (by decide +kernel)

lemma witness51 : ∃ n : ℕ, 1 ≤ n ∧ cr n = 51 := by
  exact useCertificate 51 120880027339 120880027589 120880027591 120880027759 prime120880027339 prime120880027589 prime120880027591 prime120880027759
    (emptyInterval 120880027339 120880027589 0x2000030000200005000020000700002000030000200017000020001d0000200003000020005900002016db0000200003000020000d00002000050000200003000020003500002000ad0000200003000020000500002001250000200003000020004f00002000130000200003000020000b00002000070000200003000020001f0000200005000020000300002001af00002000470000200003000020000500002001390000200003000020001d000020009d00002000030000200007000020055700002000030000200115000020000500002000030000200011000020000700002000030000200005000020274d0000200003000020000d000020001700002000030000242e15000020006b0000200003000020000b0000200005000020000300002000070000204e2b00002000030000200005000020000d0000200003000020005300002000070000200003000020002500002000490000200003000020002b00002000050000200003000020001700002013f900002000030000200005000020000b00002000030000200007000021afa50000200003000022ae6b00002074dd0000200003000020030100002000050000200003000020000b0000202add00002000030000200005000020001d0000200003000020001100002000670000200003000020006d0000200029000020000300002000070000200005000020000300002006790000200025000020000300002000050000200007000020000300002000df000020000b00002000030000206253000020002b0000200003000020001300002000050000200003000020001f000020001700002000030000200005000020033d000020000300002 (by decide +kernel))
    (emptyInterval 120880027589 120880027591 0x2 (by decide +kernel))
    (emptyInterval 120880027591 120880027759 0x21c09f0000200003000020008900002000070000200003000020085100002000050000200003000020000b00002000110000200003000020000500002005b300002000030000206e7700002290990000200003000020000700002095050000200003000020001700002000050000200003000020003b0000200007000020000300002000050000201c4b00002000030000200013000020000b0000200003000020001d00002000c100002000030000205957000020000500002000030000200007000020032b00002000030000200005000022afd7000020000300002004810000200007000020000300002080cb00002000130000200003000020006500002000050000200003000020010700002005810000200003000020000500002000b30000200003000020000700002000110000200003000020d0e7000020000b000020000300002016af00002000050000200003000020062b000020000d0000200003000020000500002002dd0000200003000020000b000020002f000020000300002000110000200025000020000300002000070000200005000020000300002 (by decide +kernel))
    (by decide +kernel)

lemma initial (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 47) : ∃ n : ℕ, 1 ≤ n ∧ cr n = m := by
  interval_cases m
  · exact witness2
  · exact witness3
  · exact witness4
  · exact witness5
  · exact witness6
  · exact witness7
  · exact witness8
  · exact witness9
  · exact witness10
  · exact witness11
  · exact witness12
  · exact witness13
  · exact witness14
  · exact witness15
  · exact witness16
  · exact witness17
  · exact witness18
  · exact witness19
  · exact witness20
  · exact witness21
  · exact witness22
  · exact witness23
  · exact witness24
  · exact witness25
  · exact witness26
  · exact witness27
  · exact witness28
  · exact witness29
  · exact witness30
  · exact witness31
  · exact witness32
  · exact witness33
  · exact witness34
  · exact witness35
  · exact witness36
  · exact witness37
  · exact witness38
  · exact witness39
  · exact witness40
  · exact witness41
  · exact witness42
  · exact witness43
  · exact witness44
  · exact witness45
  · exact witness46
  · exact witness47

/- Two sieve questions. For each m the constants h,S,D prescribe the
four forms. We work only on a progression passing every finite sieve.
R e counts indices where all four values have least factor above N^e,
with the last value at most N^18. Neither test requires us to check
that a quadruple is consecutive, or to evaluate any cross-ratio. -/

/-- Retain over one quarter when raising the cutoff from N⁶ to N⁸. -/
def H1 : Prop :=
  ∀ m : ℕ, 47 < m → m ≠ 49 → m ≠ 50 → m ≠ 51 →
    let h : ℕ := if m%3=2 then 2 else 6
    let D := h*(4*m-2)
    let S := ({0,h*(2*m-1),h*(2*m),D} : Finset ℕ)
    ∀ a M : ℕ, 0 < M → M < a →
      (∀ B : ℕ, ∃ t : ℕ, ∀ s ∈ S, B < (a+M*t+s).minFac) →
      ∀ L : ℕ, ∃ N ≥ L,
        let I := (range (N^18)).filter (fun t => a+M*t+D ≤ N^18)
        let R := fun e : ℕ => I.filter (fun t => ∀ s ∈ S, N^e < (a+M*t+s).minFac)
        (R 6).card < 4*(R 8).card

/-- Count incidences, so a shift hit twice is charged twice. -/
def H2 : Prop :=
  ∀ m : ℕ, 47 < m → m ≠ 49 → m ≠ 50 → m ≠ 51 →
    let h : ℕ := if m%3=2 then 2 else 6
    let D := h*(4*m-2)
    let S := ({0,h*(2*m-1),h*(2*m),D} : Finset ℕ)
    ∀ a M : ℕ, 0 < M → M < a →
      (∀ B : ℕ, ∃ t : ℕ, ∀ s ∈ S, B < (a+M*t+s).minFac) →
      ∃ L : ℕ, ∀ N ≥ L,
        let I := (range (N^18)).filter (fun t => a+M*t+D ≤ N^18)
        let R := fun e : ℕ => I.filter (fun t => ∀ s ∈ S, N^e < (a+M*t+s).minFac)
        4*(∑ s ∈ S, ((R 8).filter (fun t => (a+M*t+s).minFac ≤ N^9)).card) ≤ (R 6).card

lemma sift (S : Finset ℕ) (a M D N : ℕ) (ma : M < a) (hs : ∀ s ∈ S, s ≤ D) :
    let I := (range (N^18)).filter (fun t => a+M*t+D ≤ N^18)
    let R := fun e : ℕ => I.filter (fun t => ∀ s ∈ S, N^e < (a+M*t+s).minFac)
    (R 6).card < 4*(R 8).card →
    4*(∑ s ∈ S, ((R 8).filter (fun t => (a+M*t+s).minFac ≤ N^9)).card) ≤ (R 6).card →
    ∃ t : ℕ, ∀ s ∈ S, (a+M*t+s).Prime := by
  intro I R h₁ h₂
  let bad := fun s : ℕ => (R 8).filter (fun t => (a+M*t+s).minFac ≤ N^9)
  have small : (S.biUnion bad).card < (R 8).card := by
    apply lt_of_le_of_lt card_biUnion_le
    change 4*(∑ s ∈ S, (bad s).card) ≤ (R 6).card at h₂
    omega
  obtain ⟨t,ht,miss⟩ := exists_mem_notMem_of_card_lt_card small
  have bound := (mem_filter.mp (show t ∈ I from (mem_filter.mp ht).1)).2
  refine ⟨t,?_⟩
  intro s h
  by_contra composite
  have co := Nat.minFac_sq_le_self (by omega) composite
  have u := hs s h
  have l : (a+M*t+s).minFac ≤ N^9 := by
    by_contra! hg
    have strict : (N^9)^2 < (a+M*t+s).minFac^2 := Nat.pow_lt_pow_left hg (by decide)
    rw [← pow_mul] at strict
    norm_num at strict
    omega
  exact miss (mem_biUnion.mpr ⟨s,h,mem_filter.mpr ⟨ht,l⟩⟩)

/-- An alternative sufficient condition involving only one simultaneous
prime value for four locally admissible linear forms. -/
theorem viaLinearForms (m : ℕ) (hm : 2 ≤ m) :
    let h : ℕ := if m%3=2 then 2 else 6
    let S := ({0,h*(2*m-1),h*(2*m),h*(4*m-2)} : Finset ℕ)
    (∀ a M : ℕ, 0 < M → M < a →
      (∀ B : ℕ, ∃ t : ℕ, ∀ s ∈ S, B < (a+M*t+s).minFac) →
      ∃ t : ℕ, ∀ s ∈ S, (a+M*t+s).Prime) →
    ∃ n : ℕ, 1 ≤ n ∧ cr n = m := by
  intro h S supply
  obtain ⟨a,M,p,q,loc,block⟩ := install m h hm rfl
  obtain ⟨t,ht⟩ := supply a M p q loc
  exact realize m h (a+M*t) hm (by dsimp [h]; split <;> decide) ht (block t)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355971_c2.main := by
  intro h₁ h₂ m hm
  by_cases small : m ≤ 47
  · exact initial m hm small
  by_cases h49 : m = 49
  · subst m; exact witness49
  by_cases h50 : m = 50
  · subst m; exact witness50
  by_cases h51 : m = 51
  · subst m; exact witness51
  apply viaLinearForms m hm
  intro a M p q loc
  obtain ⟨L,upper⟩ := h₂ m (by omega) h49 h50 h51 a M p q loc
  obtain ⟨N,hn,lower⟩ := h₁ m (by omega) h49 h50 h51 a M p q loc L
  let h : ℕ := if m%3=2 then 2 else 6
  let S := ({0,h*(2*m-1),h*(2*m),h*(4*m-2)} : Finset ℕ)
  refine sift S a M (h*(4*m-2)) N q ?_ lower (upper N hn)
  intro s hs
  simp only [S,mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact Nat.zero_le _
  · exact Nat.mul_le_mul_left _ (by omega)
  · exact Nat.mul_le_mul_left _ (by omega)
  · exact le_rfl

end OMA.R_oeis_a355971_c2_R1
