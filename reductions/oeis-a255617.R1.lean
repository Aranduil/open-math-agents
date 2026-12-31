import OMAStatements.S_oeis_a255617

-- Reduction oeis-a255617.R1 of A255617: a(n) is the smallest even term in A098550 less than 2*prime(n) but occurring after 2*prime(n); a(n)=0 if no such term exists.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a255617_R1

open OMA.S_oeis_a255617

/- By the time a multiple of p is first chosen, there is a choice of size at least
   3p/2 whose term two places earlier is even. The choice can occur earlier than
   the first multiple and need not itself be even.

   One sufficient condition is an even first multiple of some prime r in [3p/4,p].
   Indeed, first multiples occur in prime order by the comparison of s*r with s*p,
   for s a prime shared with the term two places earlier. The same comparison
   shows that the first multiple of r is s*r, so if even it is 2r. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 150 ≤ p →
    ∃ i : ℕ, (∀ y ∈ ysList i, ¬ p ∣ y) ∧
      Even (yellowstone (i+2)) ∧ 3*p ≤ 2*yellowstone (i+4)

/- Count prime bases r above sqrt p with an even multiple 2^e*r in (p,3p/2).
   Once the prefix has at least this many evens above p, allowing two exceptions,
   consider any odd prime q at most p/2 dividing the last term. Find earlier
   choices above p with an even term two places earlier. Their immediate
   predecessors must avoid q and be pairwise coprime, with product of their
   least prime factors above p/(2q). The family may depend on q. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 150 ≤ p →
    ((Finset.range (p+1)).filter (fun r =>
      r.Prime ∧ p < r*r ∧ ∃ d ∈ Finset.range p, p < 2^(d+1)*r ∧ 2*(2^(d+1)*r) < 3*p)).card ≤
        ((ysList k).toFinset.filter (fun v => Even v ∧ p < v)).card + 2 →
    ∀ q : ℕ, q.Prime → 2 < q → 2*q ≤ p → q ∣ yellowstone (k+3) →
    ∃ S : Finset ℕ,
      (∀ i ∈ S, ¬ q ∣ yellowstone (i+3)) ∧
      (∀ j ∈ S, j < k ∧ Even (yellowstone (j+2)) ∧ p < yellowstone (j+4)) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (yellowstone (i+3)).Coprime (yellowstone (j+3))) ∧
      p < 2*q * ∏ j ∈ S, (yellowstone (j+3)).minFac

/- Prefix consistency and existence of every greedy choice. -/
lemma ylength (k : ℕ) : (ysList k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ysList, List.length_append, ih]; simp

lemma ysubset {i j : ℕ} (h : i ≤ j) : ysList i ⊆ ysList j := by
  induction h with
  | refl => exact List.Subset.refl _
  | step h ih =>
    intro x hx
    rw [ysList]
    exact List.mem_append_left _ (ih hx)

lemma yget {k j : ℕ} (hj : j < k + 3) :
    (ysList k).getD j 0 = yellowstone (j + 1) := by
  have stable (n m : ℕ) (h : n ≤ m) (b : j < n + 3) :
      (ysList m).getD j 0 = (ysList n).getD j 0 := by
    induction h with
    | refl => rfl
    | @step m h ih =>
      have hm : n ≤ m := h
      rw [ysList, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ylength]; omega)]
      exact ih
  unfold yellowstone
  simp only [Nat.add_sub_cancel]
  exact (stable k (k + j + 1) (by omega) hj).symm.trans
    (stable (j + 1) (k + j + 1) (by omega) (by omega))

lemma nextY (k : ℕ) :
    yellowstone (k + 4) =
      sInf {m : ℕ | 0 < m ∧ m ∉ ysList k ∧ Nat.Coprime m (yellowstone (k + 3)) ∧
        1 < Nat.gcd m (yellowstone (k + 2))} := by
  rw [← yget (k := k+1) (j := k+3) (by omega)]
  rw [ysList, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ylength])]
  rw [ylength, Nat.sub_self, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
    yget (by omega), yget (by omega)]
  rfl

lemma yappend (k : ℕ) : ysList (k+1) = ysList k ++ [yellowstone (k+4)] := by
  rw [ysList, ylength, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega,
    yget (by omega), yget (by omega), nextY]

lemma ygcd {a b d : ℕ} (hd : 1 < d) (ha : d ∣ a) (hb : d ∣ b) (hp : 0 < b) :
    1 < a.gcd b := by
  exact lt_of_lt_of_le hd (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hp) (Nat.dvd_gcd ha hb))

lemma ylegal (k : ℕ) :
    1 < yellowstone (k+2) ∧ 1 < yellowstone (k+3) ∧
    Nat.Coprime (yellowstone (k+2)) (yellowstone (k+3)) ∧
    1 < yellowstone (k+4) ∧ yellowstone (k+4) ∉ ysList k ∧
    Nat.Coprime (yellowstone (k+4)) (yellowstone (k+3)) ∧
    1 < Nat.gcd (yellowstone (k+4)) (yellowstone (k+2)) := by
  have prior : 1 < yellowstone (k+2) ∧ 1 < yellowstone (k+3) ∧
      Nat.Coprime (yellowstone (k+2)) (yellowstone (k+3)) := by
    cases k with
    | zero =>
      rw [← yget (k:=0) (j:=1) (by decide), ← yget (k:=0) (j:=2) (by decide)]
      rw [ysList]
      decide
    | succ k =>
      have ih := ylegal k
      exact ⟨ih.2.1,ih.2.2.2.1,ih.2.2.2.2.2.1.symm⟩
  obtain ⟨ha,hb,hc⟩ := prior
  refine ⟨ha,hb,hc,?_⟩
  let M := (ysList k).sum
  have hp : M < yellowstone (k+2)^M :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left ha _)
  have hd : yellowstone (k+2) ∣ yellowstone (k+2)^(M+1) := dvd_pow_self _ (by omega)
  have hx : M < yellowstone (k+2)^(M+1) := by
    rw [pow_succ]
    exact lt_of_lt_of_le hp (Nat.le_mul_of_pos_right _ (by omega))
  have hn : yellowstone (k+2)^(M+1) ∉ ysList k := fun h =>
    (not_le.mpr hx) (List.single_le_sum (fun _ _ => Nat.zero_le _) _ h)
  rw [nextY]
  have hh := Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ ysList k ∧ Nat.Coprime m (yellowstone (k+3)) ∧
      1 < Nat.gcd m (yellowstone (k+2))})
    ⟨yellowstone (k+2)^(M+1), by omega, hn, hc.pow_left _, ygcd ha hd (dvd_refl _) (by omega)⟩
  exact ⟨lt_of_lt_of_le hh.2.2.2 (Nat.le_of_dvd hh.1 (Nat.gcd_dvd_left _ _)), hh.2⟩

lemma ymem {i k : ℕ} (hi : 0 < i) (hik : i ≤ k + 3) : yellowstone i ∈ ysList k := by
  obtain _|j := i
  · omega
  rw [← yget (k:=k) (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [ylength]; omega)]
  exact List.getElem_mem _

lemma ychoose {k x : ℕ} (hx : 0 < x) (hn : x ∉ ysList k)
    (hc : x.Coprime (yellowstone (k+3))) (hg : 1 < x.gcd (yellowstone (k+2))) :
    yellowstone (k+4) ≤ x := by
  rw [nextY]
  apply Nat.sInf_le
  exact ⟨hx,hn,hc,hg⟩

lemma yfrom {x k : ℕ} (hx : x ∈ ysList k) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ k + 3 ∧ yellowstone i = x := by
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem hx
  have h : j < k + 3 := by rwa [← ylength]
  refine ⟨j+1, by omega, by omega, ?_⟩
  rw [← yget h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact he

lemma ylater {k i : ℕ} (hi : k+4 < i) : yellowstone i ∉ ysList (k+1) := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+4 := ⟨i-4, by omega⟩
  exact fun h => (ylegal j).2.2.2.2.1 (ysubset (by omega : k+1 ≤ j) h)

lemma ylate (b : ℕ) : ∃ n : ℕ, ∀ k ≥ n, b < yellowstone (k+4) := by
  induction b with
  | zero => exact ⟨0, fun k _ => Nat.zero_lt_of_lt (ylegal k).2.2.2.1⟩
  | succ b ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases h : ∃ m : ℕ, yellowstone (m+4) = b+1
    · obtain ⟨m,hm⟩ := h
      refine ⟨max n (m+1),fun k hk => ?_⟩
      have h1 := hn k (by omega)
      have h2 : yellowstone (k+4) ≠ b+1 := by
        intro he
        apply ylater (k:=m) (i:=k+4) (by omega)
        rw [he, ←hm]
        exact ymem (by omega) (by omega)
      omega
    · refine ⟨n, fun k hk => ?_⟩
      have h1 := hn k hk
      have h2 : yellowstone (k+4) ≠ b+1 := fun he => h ⟨k,he⟩
      omega

lemma yfactor (k : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ∣ yellowstone (k+2) ∧ q ∣ yellowstone (k+4) := by
  have hg := (ylegal k).2.2.2.2.2.2
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hg.ne'
  exact ⟨q,hq,dvd_trans hd (Nat.gcd_dvd_right _ _),dvd_trans hd (Nat.gcd_dvd_left _ _)⟩

lemma ypos {k x : ℕ} (h : x ∈ ysList k) : 0 < x := by
  induction k with
  | zero => simp [ysList] at h; omega
  | succ k ih =>
    rw [yappend, List.mem_append, List.mem_singleton] at h
    rcases h with he|rfl
    · exact ih he
    · exact Nat.zero_lt_of_lt (ylegal k).2.2.2.1

/- For the permutation argument see Applegate, Havermann, Selcoe, Shevelev,
   Sloane and Zumkeller, The Yellowstone Permutation, Theorem 1 (arXiv 1501.01669).
   The power exceeding the prefix sum is the argument of @vavo, board 3390047.
   If p disappears, each later shared prime q gives the candidate q*B. This
   bounds the cofactor by B, hence all prime factors by B and all values by B². -/
lemma yescape (p : ℕ) (hp : p.Prime) (n : ℕ) :
    ∃ j ≥ n, p ∣ yellowstone (j+2) := by
  by_contra! h
  let M := (ysList n).sum
  let B := p^(M+1)
  have hB : M < B := by
    have hm : M < p^M := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.two_le _)
    unfold B
    rw [pow_succ]
    exact lt_of_lt_of_le hm (Nat.le_mul_of_pos_right _ hp.pos)
  have hb : 0 < B := by omega
  have hb1 : p ∣ B := dvd_pow_self p (by omega)
  have miss (k q : ℕ) (hq : q.Prime) : q*B ∉ ysList k := by
    intro hx
    obtain ⟨i,hi,hik,he⟩ := yfrom hx
    by_cases hit : i ≤ n+3
    · have hmp : yellowstone i ≤ M := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (ymem hi hit)
      rw [he] at hmp
      exact (not_le.mpr hB) ((Nat.le_mul_of_pos_left B hq.pos).trans hmp)
    · apply h (i-2) (by omega)
      rw [Nat.sub_add_cancel (by omega : 2 ≤ i),he]
      exact dvd_trans hb1 (Nat.dvd_mul_left _ _)
  have bound (k : ℕ) (hk : n ≤ k) :
      ∀ x ∈ ysList k, x ≤ B*B ∧ ∀ r : ℕ, r.Prime → r ∣ x → r ≤ B := by
    induction k, hk using Nat.le_induction with
    | base =>
      intro x hx
      have hm : x ≤ M := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hx
      have hxB := hm.trans hB.le
      exact ⟨hxB.trans (Nat.le_mul_of_pos_left _ hb),fun _ _ hr => (Nat.le_of_dvd (ypos hx) hr).trans hxB⟩
    | succ k hk ih =>
      intro x hx
      rw [yappend, List.mem_append, List.mem_singleton] at hx
      rcases hx with h0|rfl
      · exact ih _ h0
      obtain ⟨q,hq,hqa,hqw⟩ := yfactor k
      have hqB := (ih _ (ymem (by omega : 0 < k+2) (by omega))).2 q hq hqa
      have ha := ylegal k
      have hc := (ha.2.2.1.of_dvd_left hqa).mul_left
        ((hp.coprime_iff_not_dvd.mpr (h (k+1) (by omega))).pow_left (M+1))
      have hg := ygcd hq.one_lt (Nat.dvd_mul_right q B) hqa (Nat.zero_lt_of_lt ha.1)
      have hw := ychoose (Nat.mul_pos hq.pos hb) (miss k q hq) hc hg
      refine ⟨hw.trans (Nat.mul_le_mul_right _ hqB), ?_⟩
      intro r hr hd
      obtain ⟨t,ht⟩ := hqw
      rw [ht] at hd hw
      rcases hr.dvd_mul.mp hd with hrq|hrt
      · exact (Nat.le_of_dvd hq.pos hrq).trans hqB
      · have ht0 : 0 < t := by
          have hw0 := ha.2.2.2.1
          rw [ht] at hw0
          by_contra! hn
          simp [Nat.eq_zero_of_le_zero hn] at hw0
        exact (Nat.le_of_dvd ht0 hrt).trans (Nat.le_of_mul_le_mul_left hw hq.pos)
  obtain ⟨l,hl⟩ := ylate (B*B)
  let k := max n l
  exact (not_le.mpr (hl k (le_max_right _ _)))
    (bound (k+1) (by unfold k; omega) _ (ymem (by omega) (by omega))).1

lemma yprime (p : ℕ) (hp : p.Prime) : ∃ n, p ∈ ysList n := by
  obtain ⟨n,hn⟩ := ylate p
  obtain ⟨k,hk,hd⟩ := yescape p hp n
  refine ⟨k,?_⟩
  by_contra h
  have ha := ylegal k
  exact (not_le.mpr (hn k hk)) (ychoose hp.pos h (ha.2.2.1.of_dvd_left hd)
    (ygcd hp.one_lt (dvd_refl _) hd (Nat.zero_lt_of_lt ha.1)))

lemma yonto {x : ℕ} (hx : 1 < x) :
    ∃ i, 1 ≤ i ∧ yellowstone i = x := by
  by_contra! h
  have miss (k : ℕ) : x ∉ ysList k := by
    intro hm
    obtain ⟨i,hi,_,he⟩ := yfrom hm
    exact h i hi he
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hx.ne'
  obtain ⟨n,hn⟩ := ylate x
  obtain ⟨j,hj,hpY⟩ := yescape p hp n
  have persist (k : ℕ) (hk : j ≤ k) : 1 < x.gcd (yellowstone (k+2)) := by
    induction k, hk using Nat.le_induction with
    | base => exact ygcd hp.one_lt hd hpY (Nat.zero_lt_of_lt (ylegal j).1)
    | succ k hk ih =>
      have hne : x.gcd (yellowstone (k+3)) ≠ 1 :=
        fun hc => (not_le.mpr (hn k (by omega))) (ychoose (by omega) (miss k) hc ih)
      have hpos := Nat.gcd_pos_of_pos_left (yellowstone (k+3)) (by omega : 0 < x)
      change 1 < x.gcd (yellowstone (k+3))
      omega
  obtain ⟨r,hr,hrp⟩ := Nat.exists_infinite_primes ((ysList j).sum+x+1)
  obtain ⟨m,hm⟩ := yprime r hrp
  obtain ⟨i,hi,_,he⟩ := yfrom hm
  have hjr : j+3 < i := by
    by_contra! hc
    have hm' := ymem hi hc
    rw [he] at hm'
    have hb := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm'
    omega
  have hg := persist (i-2) (by omega)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ i),he] at hg
  have hc : Nat.Coprime r x := hrp.coprime_iff_not_dvd.mpr fun hdiv =>
    (not_le.mpr (by omega : x < r)) (Nat.le_of_dvd (by omega) hdiv)
  exact hg.ne' hc.symm

/- Translate a bound on the prefix at 2p into the two infima in the question. -/
lemma cover_to_goal
    (cover : ∀ p k : ℕ, p.Prime → 11 ≤ p → yellowstone (k+4) = 2*p →
      ∀ x : ℕ, 0 < x → Even x → x ≤ p → x ∈ ysList k) :
    ∀ n : ℕ, 5 ≤ n → 0 < a n → prime n < a n := by
  intro n hn ha
  have hp : (prime n).Prime := Nat.prime_nth_prime _
  have h11 : 11 ≤ prime n := by
    rw [← Nat.nth_prime_four_eq_eleven]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : 4 ≤ n-1)
  have hs : 1 ≤ posTwoP n ∧ yellowstone (posTwoP n) = 2*prime n := by
    unfold posTwoP
    exact Nat.sInf_mem (show {k : ℕ | 1 ≤ k ∧ yellowstone k = 2*prime n}.Nonempty from
      yonto (by omega))
  have hi : 4 ≤ posTwoP n := by
    by_contra! hlt
    have hm := ymem (k:=0) hs.1 (by omega)
    rw [hs.2] at hm
    simp [ysList] at hm
    omega
  let S := {v : ℕ | Even v ∧ v < 2*prime n ∧ ∃ i : ℕ, posTwoP n < i ∧ yellowstone i = v}
  have hne : S.Nonempty := by
    by_contra hem
    change 0 < sInf S at ha
    rw [Set.not_nonempty_iff_eq_empty.mp hem, Nat.sInf_empty] at ha
    omega
  have hh : a n ∈ S := Nat.sInf_mem hne
  obtain ⟨he,_,i,hlt,hv⟩ := hh
  let k := posTwoP n - 4
  have hpos : k+4 = posTwoP n := by unfold k; omega
  by_contra! h
  have hm := cover (prime n) k hp h11 (hpos ▸ hs.2) (a n) ha he h
  apply ylater (k:=k) (i:=i) (by omega)
  rw [hv]
  exact ysubset (Nat.le_succ k) hm

/- A missing even would have been eligible unless the intervening term
   shared a prime factor with it. -/
lemma yblock_gcd {k x : ℕ} (hu : Even (yellowstone (k+2))) (hx : 0 < x)
    (he : Even x) (hn : x ∉ ysList k) (hlt : x < yellowstone (k+4)) :
    (yellowstone (k+3)).minFac ≤ x.gcd (yellowstone (k+3)) := by
  have hg := ygcd (by decide : 1 < 2) (even_iff_two_dvd.mp he)
    (even_iff_two_dvd.mp hu) (lt_trans Nat.zero_lt_one (ylegal k).1)
  have hh : x.gcd (yellowstone (k+3)) ≠ 1 := fun h => (not_le.mpr hlt) (ychoose hx hn h hg)
  have hz := Nat.gcd_pos_of_pos_left (yellowstone (k+3)) hx
  exact Nat.minFac_le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)

lemma yprod {S : Finset ℕ} {f : ℕ → ℕ} {x : ℕ}
    (hd : ∀ i ∈ S, f i ∣ x)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i).Coprime (f j)) :
    (∏ i ∈ S, f i) ∣ x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at hd hc
    rw [Finset.prod_insert ha]
    have cp : (f a).Coprime (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi => hc.1.2 i hi (by rintro rfl; contradiction)
    exact cp.mul_dvd_of_dvd_of_dvd hd.1 (ih hd.2 fun i hi => (hc.2 i hi).2)

/- Each predecessor contributes a divisor of x. Pairwise coprimality lets
   us multiply these divisors together with the already known divisor 2q. -/
lemma ypack {k p q : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (h2q : Nat.Coprime 2 q) (havoid : ∀ i ∈ S, ¬ q ∣ yellowstone (i+3))
    (hs : ∀ i ∈ S, i ≤ k ∧ Even (yellowstone (i+2)) ∧ p < yellowstone (i+4))
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (yellowstone (i+3)).Coprime (yellowstone (j+3)))
    (hb : p < 2*q * ∏ i ∈ S, (yellowstone (i+3)).minFac)
    {x : ℕ} (hx : 0 < x) (he : Even x) (hp : x ≤ p) (hdx : q ∣ x) : x ∈ ysList k := by
  by_contra hn
  let f := fun i : ℕ => x.gcd (yellowstone (i+3))
  have hle : (∏ i ∈ S, (yellowstone (i+3)).minFac) ≤ ∏ i ∈ S, f i := by
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro i hi
    obtain ⟨hik,ei,li⟩ := hs i hi
    exact yblock_gcd ei hx he (fun h => hn (ysubset hik h)) (hp.trans_lt li)
  have hd : (∏ i ∈ S, f i) ∣ x := by
    refine yprod (fun i _ => Nat.gcd_dvd_left _ _) ?_
    intro i hi j hj hne
    exact ((hc i hi j hj hne).of_dvd_left (Nat.gcd_dvd_right _ _)).of_dvd_right
      (Nat.gcd_dvd_right _ _)
  have h2 : Nat.Coprime 2 (∏ i ∈ S, f i) := by
    refine Nat.Coprime.prod_right fun i hi => ?_
    exact ((ylegal i).2.2.1.of_dvd_left (even_iff_two_dvd.mp (hs i hi).2.1)).of_dvd_right
      (Nat.gcd_dvd_right _ _)
  have hqf : q.Coprime (∏ i ∈ S, f i) := by
    refine Nat.Coprime.prod_right fun i hi => ?_
    exact (hq.coprime_iff_not_dvd.mpr (havoid i hi)).of_dvd_right (Nat.gcd_dvd_right _ _)
  have hdx' := h2q.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp he) hdx
  have hl := Nat.le_of_dvd hx ((h2.mul_left hqf).mul_dvd_of_dvd_of_dvd hdx' hd)
  exact (not_le.mpr hb) ((Nat.mul_le_mul_left (2*q) hle).trans (hl.trans hp))

lemma yshared {i p x : ℕ}
    (ha : Even (yellowstone (i+2))) (hb : 3*p ≤ 2*yellowstone (i+4))
    (hx : 0 < x) (he : Even x) (hxp : x ≤ p) (hn : x ∉ ysList i) :
    ∃ q : ℕ, q.Prime ∧ 2 < q ∧ 2*q ≤ p ∧ q ∣ yellowstone (i+3) ∧
      Nat.Coprime 2 q ∧ q ∣ x := by
  have hg := yblock_gcd ha hx he hn (by omega)
  have h2 := (Nat.minFac_prime (ylegal i).2.1.ne').two_le
  have hh : x.gcd (yellowstone (i+3)) ≠ 1 := by omega
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hh
  have hqb := dvd_trans hd (Nat.gcd_dvd_right _ _)
  have hqx := dvd_trans hd (Nat.gcd_dvd_left _ _)
  have hc : Nat.Coprime 2 q :=
    ((ylegal i).2.2.1.of_dvd_left (even_iff_two_dvd.mp ha)).of_dvd_right hqb
  have hne : q ≠ 2 := by
    rintro rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mp hc) (dvd_refl _)
  have h2q := Nat.le_of_dvd hx (hc.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp he) hqx)
  exact ⟨q,hq,lt_of_le_of_ne hq.two_le (Ne.symm hne),h2q.trans hxp,hqb,hc,hqx⟩

/- Compare with s*p as in the first-entry argument of @vavo, board 3390269.
   At most two distinct primes above sqrt p can divide the predecessor s*t. -/
lemma ycofactor {i p : ℕ} (hp : p.Prime)
    (hnew : ∀ y ∈ ysList i, ¬ p ∣ y) :
    ∃ s t : ℕ, s.Prime ∧ 0 < t ∧ t ≤ p ∧ yellowstone (i+3) = s*t := by
  cases i with
  | zero =>
    refine ⟨3,1,by decide,by decide,hp.pos,?_⟩
    rw [← yget (k:=0) (j:=2) (by decide)]
    rfl
  | succ i =>
    obtain ⟨s,hs,hd,hw⟩ := yfactor i
    obtain ⟨t,ht⟩ := hw
    have ht0 : 0 < t := by
      have ht1 := (ylegal i).2.2.2.1
      rw [ht] at ht1
      by_contra! he
      simp [Nat.eq_zero_of_le_zero he] at ht1
    have hn : s*p ∉ ysList i := fun h => hnew _ (ysubset (Nat.le_succ i) h) (Nat.dvd_mul_left _ _)
    have hm : ¬ p ∣ yellowstone (i+3) := hnew _ (ymem (by omega) (by omega))
    have hc := ((ylegal i).2.2.1.of_dvd_left hd).mul_left (hp.coprime_iff_not_dvd.mpr hm)
    have hg := ygcd hs.one_lt (Nat.dvd_mul_right s p) hd (Nat.zero_lt_of_lt (ylegal i).1)
    have hu := ychoose (Nat.mul_pos hs.pos hp.pos) hn hc hg
    rw [ht] at hu
    exact ⟨s,t,hs,ht0,Nat.le_of_mul_le_mul_left hu hs.pos,ht⟩

lemma yexception {p t r u : ℕ} (ht : 0 < t) (htp : t ≤ p)
    (hr : r.Prime) (hu : u.Prime) (hrl : p < r*r) (hul : p < u*u)
    (hrd : r ∣ t) (hud : u ∣ t) : r = u := by
  by_contra hn
  have hc : r.Coprime u := hr.coprime_iff_not_dvd.mpr
    (fun h => hn ((Nat.prime_dvd_prime_iff_eq hr hu).mp h))
  have hb := (Nat.le_of_dvd ht (hc.mul_dvd_of_dvd_of_dvd hrd hud)).trans htp
  rcases le_total r u with h|h
  · exact (not_le.mpr hrl) ((Nat.mul_le_mul_left _ h).trans hb)
  · exact (not_le.mpr hul) ((Nat.mul_le_mul_right _ h).trans hb)

lemma ybad {i p : ℕ} (hp : p.Prime) (hnew : ∀ y ∈ ysList i, ¬ p ∣ y)
    {R : Finset ℕ} (hR : ∀ r ∈ R, r.Prime ∧ p < r*r) :
    (R.filter fun r => r ∣ yellowstone (i+3)).card ≤ 2 := by
  obtain ⟨s,t,hs,ht,hb,he⟩ := ycofactor hp hnew
  let D := R.filter (fun r => r ∣ t)
  have hD : D.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro r hr u hu
    obtain ⟨hrR,hrd⟩ := Finset.mem_filter.mp hr
    obtain ⟨huR,hud⟩ := Finset.mem_filter.mp hu
    exact yexception ht hb (hR _ hrR).1 (hR _ huR).1 (hR _ hrR).2 (hR _ huR).2 hrd hud
  have hsD : (R.filter fun r => r ∣ yellowstone (i+3)) ⊆ insert s D := by
    intro r hr
    obtain ⟨hrR,hrd⟩ := Finset.mem_filter.mp hr
    rw [he] at hrd
    have hpr := (hR _ hrR).1
    rcases hpr.dvd_mul.mp hrd with h|h
    · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hpr hs).mp h))
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hrR,h⟩))
  exact (Finset.card_le_card hsD).trans ((Finset.card_insert_le s D).trans (by omega))

lemma yforce {i p r d : ℕ}
    (ha : Even (yellowstone (i+2))) (hb : 3*p ≤ 2*yellowstone (i+4))
    (hr : r.Prime) (hm : ¬ r ∣ yellowstone (i+3))
    (lo : p < 2^(d+1)*r) (hi : 2*(2^(d+1)*r) < 3*p) :
    2^(d+1)*r ∈ (ysList i).toFinset.filter (fun v => Even v ∧ p < v) := by
  have h2 := even_iff_two_dvd.mp ha
  have he : 2 ∣ 2^(d+1)*r :=
    dvd_trans (dvd_pow_self 2 (by omega : d+1 ≠ 0)) (Nat.dvd_mul_right _ _)
  refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ?_,even_iff_two_dvd.mpr he,lo⟩
  by_contra hn
  have hc := (((ylegal i).2.2.1.of_dvd_left h2).pow_left (d+1)).mul_left
    (hr.coprime_iff_not_dvd.mpr hm)
  have hg := ygcd (by decide : 1 < 2) he h2 (Nat.zero_lt_of_lt (ylegal i).1)
  have hw := ychoose (by omega) hn hc hg
  omega

/- For every unblocked prime base choose a representative. Unique odd
   prime divisors make the resulting map into used evens injective. -/
lemma ycount {i p : ℕ} (hp : p.Prime) (hp0 : 150 ≤ p)
    (hnew : ∀ y ∈ ysList i, ¬ p ∣ y)
    (ha : Even (yellowstone (i+2))) (hb : 3*p ≤ 2*yellowstone (i+4))
    {R : Finset ℕ} (hR : ∀ r ∈ R, r.Prime ∧ p < r*r ∧
      ∃ d : ℕ, p < 2^(d+1)*r ∧ 2*(2^(d+1)*r) < 3*p) :
    R.card ≤ ((ysList i).toFinset.filter (fun v => Even v ∧ p < v)).card + 2 := by
  have hbad := ybad (R:=R) hp hnew (fun r h => ⟨(hR r h).1,(hR r h).2.1⟩)
  let T := R.filter (fun r => ¬ r ∣ yellowstone (i+3))
  have ht : ∀ r : ℕ, ∃ d : ℕ, r ∈ T → p < 2^(d+1)*r ∧ 2*(2^(d+1)*r) < 3*p := by
    intro r
    by_cases h : r ∈ T
    · obtain ⟨d,hd⟩ := (hR r (Finset.mem_filter.mp h).1).2.2
      exact ⟨d,fun _ => hd⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using ht
  have hmap : T.card ≤ ((ysList i).toFinset.filter (fun v => Even v ∧ p < v)).card := by
    apply Finset.card_le_card_of_injOn (fun r => 2^(f r+1)*r)
    · intro r hr
      obtain ⟨hrR,hm⟩ := Finset.mem_filter.mp hr
      exact yforce ha hb (hR _ hrR).1 hm (hf r hr).1 (hf r hr).2
    · intro r hr s hs he
      obtain ⟨hrp,hrl,_⟩ := hR r (Finset.mem_filter.mp hr).1
      have hsp := (hR s (Finset.mem_filter.mp hs).1).1
      have hd : r ∣ 2^(f s+1)*s := by
        change 2^(f r+1)*r = 2^(f s+1)*s at he
        rw [← he]
        exact Nat.dvd_mul_left _ _
      rcases hrp.dvd_mul.mp hd with hd|hd
      · have h2 := Nat.le_of_dvd (by decide : 0 < 2) (hrp.dvd_of_dvd_pow hd)
        have h4 := Nat.mul_le_mul h2 h2
        omega
      · exact (Nat.prime_dvd_prime_iff_eq hrp hsp).mp hd
  have heq : (R.filter (fun r => r ∣ yellowstone (i+3))).card + T.card = R.card :=
    Finset.card_filter_add_card_filter_not _
  omega

/- Check a proposed prefix by proving eligibility and excluding every
   smaller unused candidate at every step. Five initial segments then
   cover the ranges [11,18), [18,30), [30,54), [54,108) and [108,150). -/
lemma ycert {L : List ℕ} {m : ℕ} (hlen : m+3 ≤ L.length) (h0 : L.take 3 = [1,2,3])
    (ht : ∀ i ∈ List.range m,
      let v := L.getD (i+3) 0
      let b := L.getD (i+2) 0
      let a₀ := L.getD (i+1) 0
      (0 < v ∧ v ∉ L.take (i+3) ∧ v.gcd b = 1 ∧ 1 < v.gcd a₀) ∧
        ∀ z ∈ List.range v, 0 < z → z.gcd b = 1 → 1 < z.gcd a₀ → z ∈ L.take (i+3)) :
    ∀ n ≤ m, ysList n = L.take (n+3) := by
  intro n hn
  induction n with
  | zero => exact h0.symm
  | succ n ih =>
    have he := ih (by omega)
    have get (j : ℕ) (hj : j < n+3) : yellowstone (j+1) = L.getD j 0 := by
      rw [← yget hj, he, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]
      rfl
    have hc := ht n (List.mem_range.mpr hn)
    dsimp only at hc
    rw [← get (n+2) (by omega), ← get (n+1) (by omega), ← he] at hc
    obtain ⟨⟨hv,hm,hb,ha⟩,hl⟩ := hc
    have hupper := ychoose hv hm hb ha
    have hy : yellowstone (n+4) = L.getD (n+3) 0 := by
      apply le_antisymm hupper
      by_contra! hlt
      obtain ⟨_,_,_,h1,h2,h3,h4⟩ := ylegal n
      exact h2 (hl _ (List.mem_range.mpr hlt) (by omega) h3 h4)
    rw [yappend,he,hy,show n+1+3 = n+3+1 by omega,
      List.take_succ_eq_append_getElem (by omega : n+3 < L.length),
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
    rfl

lemma yslice {L : List ℕ} {k p lo hi x : ℕ}
    (hL : L = ysList (L.length-3))
    (bound : ∀ z ∈ L, z % 2 = 0 → z < 2*lo)
    (covered : ∀ z ∈ List.range hi, 0 < z → z % 2 = 0 → z ∈ L)
    (hp : lo ≤ p) (ph : p < hi) (hw : yellowstone (k+4) = 2*p)
    (hx : 0 < x) (he : Even x) (hxp : x ≤ p) : x ∈ ysList k := by
  have hl : L.length - 3 ≤ k := by
    by_contra! hlt
    have hmem : 2*p ∈ L := by
      rw [hL, ←hw]
      exact ymem (by omega) (by omega)
    have hbad := bound _ hmem (by omega)
    omega
  apply ysubset hl
  rw [←hL]
  exact covered x (List.mem_range.mpr (by omega)) hx (Nat.even_iff.mp he)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
lemma ysmall {p k x : ℕ} (hp : 11 ≤ p) (hsmall : p < 150)
    (hw : yellowstone (k+4) = 2*p) (hx : 0 < x) (he : Even x) (hxp : x ≤ p) :
    x ∈ ysList k := by
  let L : List ℕ :=
    [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10,
     21, 20, 27, 22, 39, 11, 13, 33, 26, 45, 28, 51, 32, 17, 18, 85,
     24, 55, 34, 65, 36, 91, 30, 49, 38, 63, 19, 42, 95, 44, 57, 40,
     69, 50, 23, 48, 115, 52, 75, 46, 81, 56, 87, 62, 29, 31, 58, 93,
     64, 99, 68, 77, 54, 119, 60, 133, 66, 161, 72, 175, 74, 105, 37, 70,
     111, 76, 117, 80, 123, 86, 41, 43, 82, 129, 88, 135, 92, 125, 78, 145,
     84, 155, 94, 165, 47, 90, 329, 96, 203, 100, 147, 104, 141, 98, 153, 106,
     171, 53, 102, 265, 108, 185, 112, 195, 116, 143, 114, 121, 118, 187, 59, 110,
     177, 122, 159, 61, 120, 427, 124, 183, 128, 189, 130, 201, 136, 67, 126, 335,
     132, 205, 134, 215, 138, 235, 142, 225, 71, 140, 213, 146, 207, 73, 144, 365,
     148]
  have h := ycert (m:=158) (L:=L) (by decide) (by decide) (by decide +kernel)
  by_cases h18 : p < 18
  · exact yslice (lo:=11) (hi:=18) (L:=L.take 16) (h 13 (by decide)).symm
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) hw hx he hxp
  by_cases h30 : p < 30
  · exact yslice (lo:=18) (hi:=30) (L:=L.take 33) (h 30 (by decide)).symm
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) hw hx he hxp
  by_cases h54 : p < 54
  · exact yslice (lo:=30) (hi:=54) (L:=L.take 56) (h 53 (by decide)).symm
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) hw hx he hxp
  by_cases h108 : p < 108
  · exact yslice (lo:=54) (hi:=108) (L:=L.take 115) (h 112 (by decide)).symm
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) hw hx he hxp
  exact yslice (lo:=108) (hi:=150) (L:=L.take 161) (h 158 (by decide)).symm
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) hw hx he hxp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a255617.main := by
  intro h₁ h₂
  apply cover_to_goal
  intro p k hp hp11 hw x hx he hxp
  by_cases hsmall : p < 150
  · exact ysmall hp11 hsmall hw hx he hxp
  have hp0 : 150 ≤ p := Nat.le_of_not_gt hsmall
  obtain ⟨i,hn,ha,hb⟩ := h₁ p hp hp0
  have hik : i ≤ k := by
    by_contra! hlt
    have hm := ymem (k:=i) (by omega : 0 < k+4) (by omega)
    rw [hw] at hm
    exact hn _ hm (Nat.dvd_mul_left _ _)
  have hcount := ycount (R:=((Finset.range (p+1)).filter (fun r =>
      r.Prime ∧ p < r*r ∧ ∃ d ∈ Finset.range p, p < 2^(d+1)*r ∧ 2*(2^(d+1)*r) < 3*p))) hp hp0 hn ha hb (by
    intro r hr
    obtain ⟨_,hrp,hrl,d,_,hlo,hhi⟩ := Finset.mem_filter.mp hr
    exact ⟨hrp,hrl,d,hlo,hhi⟩)
  by_contra hnx
  have hni : x ∉ ysList i := fun hm => hnx (ysubset hik hm)
  obtain ⟨q,hq,hq2,hqp,hqb,hc,hqx⟩ := yshared ha hb hx he hxp hni
  obtain ⟨S,havoid,hS,hcop,hbig⟩ := h₂ p i hp hp0 hcount q hq hq2 hqp hqb
  apply hni
  refine ypack hq hc havoid ?_ hcop hbig hx he hxp hqx
  intro j hj
  exact ⟨(hS j hj).1.le,(hS j hj).2⟩

end OMA.R_oeis_a255617_R1
