import OMAReductions.R_oeis_a035026_R1

-- Reduction oeis-a035026.R1.H1.R1 of step oeis-a035026.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a035026_R1_H1_R1

open OMA.S_oeis_a035026

/- We certify the last indices up to 2047 and handle larger n by a sieve.
   For each prime p < n put q = 2*n - p. Keep p if q has no prime factor
   at most the sixth root of 2*n. A composite q in this pool either has an
   even number of prime factors or can be split at its first two factors
   with a nontrivial cofactor. The two exceptional sets may overlap.
   The three bounds leave at least (1 - 3/5 - 5/16) * 138 > 12 strict pairs.
   Reflection gives at least 26 ordered pairs, more than every row index. -/

/-- At least 138 primes below n survive sieving their complements
by the primes up to the sixth root of 2n. -/
def H1 : Prop := ∀ n : ℕ, 2048 ≤ n →
    138 ≤ ((Finset.range n).filter fun p => p.Prime ∧ 2*n < (2*n-p).minFac ^ 6).card

/-- One-sided parity estimate on the sifted sequence. Count factors
with multiplicity, so the sign measured here is the Liouville sign. -/
def H2 : Prop := ∀ n : ℕ, 2048 ≤ n →
    let S := ((Finset.range n).filter fun p => p.Prime ∧ 2*n < (2*n-p).minFac ^ 6)
    5 * (S.filter fun p => Even (2*n-p).primeFactorsList.length).card ≤ 3 * S.card

/-- Upper bound for the contribution of products with at least three factors.
The first two prime factors are ordered, and the cofactor has no smaller prime
divisor. This includes repeated factors and avoids multiple choices of a split. -/
def H3 : Prop := ∀ n : ℕ, 2048 ≤ n →
    16 * (((Finset.range (2*n)) ×ˢ ((Finset.range (2*n)) ×ˢ (Finset.range (2*n)))).filter
      fun x =>
        let r := x.1
        let s := x.2.1
        let t := x.2.2
        r.Prime ∧ s.Prime ∧ 2*n < r^6 ∧ r ≤ s ∧ 2 ≤ t ∧ s ≤ t.minFac ∧
        n < r*(s*t) ∧ r*(s*t) < 2*n ∧ (2*n-r*(s*t)).Prime).card ≤
      5 * ((Finset.range n).filter fun p => p.Prime ∧ 2*n < (2*n-p).minFac ^ 6).card

lemma peel_composite {q : ℕ} (hq : 2 ≤ q) (hc : ¬q.Prime) :
    q.minFac.Prime ∧ q.minFac * (q / q.minFac) = q ∧
    2 ≤ q / q.minFac ∧ q.minFac ≤ (q / q.minFac).minFac := by
  have hpr := Nat.minFac_prime (show q ≠ 1 by omega)
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd q)
  have hu : 2 ≤ q / q.minFac := by
    generalize q / q.minFac = u at he ⊢
    by_contra! h
    rcases (show u = 0 ∨ u = 1 by omega) with h0 | h1
    · rw [h0, mul_zero] at he
      omega
    · rw [h1, mul_one] at he
      exact hc (he ▸ hpr)
  refine ⟨hpr, he, hu, Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show q / q.minFac ≠ 1 by omega)).two_le ?_⟩
  exact (Nat.minFac_dvd _).trans ⟨q.minFac, (mul_comm ..).trans he |>.symm⟩

lemma three_factors {q : ℕ} (hq : 2 ≤ q) (hc : ¬ q.Prime)
    (ho : ¬ Even q.primeFactorsList.length) :
    ∃ s t : ℕ, s.Prime ∧ q.minFac ≤ s ∧ 2 ≤ t ∧ s ≤ t.minFac ∧
      s ≤ q ∧ t ≤ q ∧ q.minFac * (s*t) = q := by
  obtain ⟨hr, he, hu, hrs⟩ := peel_composite hq hc
  have huc : ¬ (q / q.minFac).Prime := by
    intro hp
    have hl := (Nat.perm_primeFactorsList_mul hr.ne_zero hp.ne_zero).length_eq
    rw [he, Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hp] at hl
    apply ho
    rw [hl]
    exact ⟨1, rfl⟩
  obtain ⟨hs, het, ht, hst⟩ := peel_composite hu huc
  exact ⟨_, _, hs, hrs, ht, hst, (Nat.minFac_le (by omega)).trans (Nat.div_le_self ..),
    (Nat.div_le_self ..).trans (Nat.div_le_self ..), by rw [het, he]⟩

lemma sifted_bound (h₁ : H1) (h₂ : H2) (h₃ : H3) {n : ℕ} (hn : 2048 ≤ n) :
    13 ≤ ((Finset.range n).filter fun p => p.Prime ∧ (2*n-p).Prime).card := by
  let S := ((Finset.range n).filter fun p => p.Prime ∧ 2*n < (2*n-p).minFac ^ 6)
  let E := S.filter fun p => Even (2*n-p).primeFactorsList.length
  let T := (((Finset.range (2*n)) ×ˢ ((Finset.range (2*n)) ×ˢ (Finset.range (2*n)))).filter
      fun x =>
        let r := x.1
        let s := x.2.1
        let t := x.2.2
        r.Prime ∧ s.Prime ∧ 2*n < r^6 ∧ r ≤ s ∧ 2 ≤ t ∧ s ≤ t.minFac ∧
        n < r*(s*t) ∧ r*(s*t) < 2*n ∧ (2*n-r*(s*t)).Prime)
  let G := (Finset.range n).filter fun p => p.Prime ∧ (2*n-p).Prime
  let f : ℕ × ℕ × ℕ → ℕ := fun x => 2*n - x.1*(x.2.1*x.2.2)
  have hcover : S ⊆ (G ∪ E) ∪ T.image f := by
    intro p hp
    obtain ⟨hlt, hpr, hrough⟩ := Finset.mem_filter.mp hp
    have hpn := Finset.mem_range.mp hlt
    have hpos := hpr.pos
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hg : (2*n-p).Prime
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hlt, hpr, hg⟩))
    by_cases ho : Even (2*n-p).primeFactorsList.length
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hp, ho⟩))
    obtain ⟨s,t,hs,hrs,ht,hst,hsq,htq,he⟩ := three_factors (by omega) hg ho
    have hr := Nat.minFac_prime (show 2*n-p ≠ 1 by omega)
    have hrq := Nat.minFac_le (show 0 < 2*n-p by omega)
    have hf : 2*n - (2*n-p).minFac * (s*t) = p := by omega
    refine Or.inr (Finset.mem_image.mpr ⟨((2*n-p).minFac,s,t), ?_, hf⟩)
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · exact ⟨hr, hs, hrough, hrs, ht, hst, by dsimp; omega, by dsimp; omega,
        by dsimp; rw [hf]; exact hpr⟩
  have hcard : S.card ≤ G.card + E.card + T.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le))
  have hS : 138 ≤ S.card := h₁ n hn
  have hE : 5 * E.card ≤ 3 * S.card := h₂ n hn
  have hT : 16 * T.card ≤ 5 * S.card := h₃ n hn
  change 13 ≤ G.card
  omega

lemma strict_count (n : ℕ) :
    a n = 2 * ((Finset.range n).filter fun p => p.Prime ∧ (2*n-p).Prime).card +
      if n.Prime then 1 else 0 := by
  let s := (Finset.range n).filter fun p => p.Prime ∧ (2*n-p).Prime
  let t := s.image fun p => 2*n-p
  let d := if n.Prime then ({n} : Finset ℕ) else ∅
  have hs : ∀ p, p ∈ s ↔ p < n ∧ p.Prime ∧ (2*n-p).Prime := by
    intro p
    simp [s]
  have ht : ∀ p, p ∈ t ↔ n < p ∧ p < 2*n ∧ p.Prime ∧ (2*n-p).Prime := by
    intro p
    unfold t
    rw [Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hlt, hp, hq'⟩ := (hs q).mp hq
      have := hp.pos
      exact ⟨by omega, by omega, hq', by rwa [show 2*n-(2*n-q) = q by omega]⟩
    · rintro ⟨hp, hlt, h₁, h₂⟩
      have he : 2*n-(2*n-p) = p := by omega
      exact ⟨2*n-p, (hs _).mpr ⟨by omega, h₂, by rw [he]; exact h₁⟩, he⟩
  have hd : ∀ p, p ∈ d ↔ p = n ∧ n.Prime := by
    intro p
    by_cases h : n.Prime <;> simp [d, h]
  have he : ((Finset.Ico 1 (2*n)).filter fun p => p.Prime ∧ (2*n-p).Prime) =
      (s ∪ t) ∪ d := by
    ext p
    rw [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union, Finset.mem_union, hs, ht, hd]
    constructor
    · rintro ⟨⟨_,hlt⟩,h₁,h₂⟩
      rcases lt_trichotomy p n with hl | rfl | hr
      · exact Or.inl (Or.inl ⟨hl,h₁,h₂⟩)
      · exact Or.inr ⟨rfl,h₁⟩
      · exact Or.inl (Or.inr ⟨hr,hlt,h₁,h₂⟩)
    · rintro ((⟨hl,h₁,h₂⟩ | ⟨hr,hlt,h₁,h₂⟩) | ⟨rfl,h⟩)
      · exact ⟨⟨h₁.pos, by omega⟩,h₁,h₂⟩
      · exact ⟨⟨h₁.pos, hlt⟩,h₁,h₂⟩
      · have := h.pos
        exact ⟨⟨this, by omega⟩,h, by rwa [show 2*p-p = p by omega]⟩
  have hst : Disjoint s t := Finset.disjoint_left.mpr fun {p} hp hq =>
    (not_lt.mpr ((hs p).mp hp).1.le) ((ht p).mp hq).1
  have hd' : Disjoint (s ∪ t) d := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have := ((hd p).mp hq).1
    rcases Finset.mem_union.mp hp with hp|hp
    · have := ((hs p).mp hp).1
      omega
    · have := ((ht p).mp hp).1
      omega
  have hc : t.card = s.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq heq
    have hp' := ((hs p).mp hp).1
    have hq' := ((hs q).mp hq).1
    change 2*n-p = 2*n-q at heq
    omega
  unfold a
  rw [he, Finset.card_union_of_disjoint hd', Finset.card_union_of_disjoint hst, hc, two_mul]
  by_cases h : n.Prime <;> simp [d,h,s]

/-- Clearing a bit gives a strictly smaller set of positions. Only
strict decrease is needed, so no description of the removed bit is required. -/
lemma clear_bit {n x : ℕ} (hx : x < 2^n) (hpos : 0 < x) :
    ((Finset.range n).filter fun p => (x &&& (x-1)).testBit p = true).card <
      ((Finset.range n).filter fun p => x.testBit p = true).card := by
  have hlt : x &&& (x-1) < x := Nat.and_le_right.trans_lt (by omega)
  apply Finset.card_lt_card
  constructor
  · intro p hp
    rw [Finset.mem_filter, Nat.testBit_and, Bool.and_eq_true] at hp
    exact Finset.mem_filter.mpr ⟨hp.1,hp.2.1⟩
  · intro hs
    apply hlt.ne
    apply Nat.eq_of_testBit_eq
    intro p
    by_cases hn : p < n
    · by_cases hp : x.testBit p = true
      · rw [hp]
        exact (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hn,hp⟩))).2
      · simp [Nat.testBit_and, hp]
    · have h : x < 2^p := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow h, Nat.testBit_lt_two_pow (hlt.trans h)]

lemma many_bits (k : ℕ) {n x : ℕ} (hx : x < 2^n)
    (hc : 0 < (fun v : ℕ => v &&& (v-1))^[k] x) :
    k+1 ≤ ((Finset.range n).filter fun p => x.testBit p = true).card := by
  induction k generalizing x with
  | zero =>
    change 0 < x at hc
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (clear_bit hx hc))
  | succ k ih =>
    have hp : 0 < x := by
      by_contra! h
      have hz : x = 0 := by omega
      subst x
      rw [Function.iterate_fixed (f := fun v : ℕ => v &&& (v-1)) (x := 0) (by rfl)] at hc
      omega
    rw [Function.iterate_succ_apply] at hc
    exact (ih (Nat.and_le_left.trans_lt hx) hc).trans_lt (clear_bit hx hp)

-- Trial division and a packed finite table, adapted from @TeranUpchurch.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dc1594ee7c27a1c1ac956bb2fd75b7f77ec3c7b4/proofs/oeis-a035026.R2.H1.lean#L25-L36 (via LTS Wiki)
lemma trial {p : ℕ} (hp : p < 4096) : p.Prime ↔
    2 ≤ p ∧ ∀ d ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61], d*d ≤ p → p % d ≠ 0 := by
  let D : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
  have small : ∀ d < 64, d.Prime ↔ d ∈ D := by unfold D; decide +kernel
  have two : ∀ d ∈ D, 2 ≤ d := by unfold D; decide +kernel
  constructor
  · intro h
    refine ⟨h.two_le, fun d hd hsq hmod => ?_⟩
    exact (Nat.prime_def_le_sqrt.mp h).2 d (two d hd)
      (Nat.le_sqrt.mpr hsq) (Nat.dvd_of_mod_eq_zero hmod)
  · rintro ⟨h,hdiv⟩
    by_contra hc
    have hsq := Nat.minFac_sq_le_self (show 0 < p by omega) hc
    have hlt : p.minFac < 64 := by nlinarith
    exact hdiv _ ((small _ hlt).mp (Nat.minFac_prime (by omega)))
      (by rwa [← pow_two]) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dc1594ee7c27a1c1ac956bb2fd75b7f77ec3c7b4/proofs/oeis-a035026.R2.H1.lean#L38-L40 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dc1594ee7c27a1c1ac956bb2fd75b7f77ec3c7b4/proofs/oeis-a035026.R2.H1.lean#L75-L82 (via LTS Wiki)
-- M has prime bits and R has the same bits reflected about index 2048.
-- For each n, the intersection below bit n indexes the strict pairs.
-- The base-128 digits of T are the exact ordered counts through n = 346.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma certificate :
    ∃ M R T : ℕ,
      (∀ p < 4096, ((2 ≤ p ∧ ∀ d ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
        d*d ≤ p → p % d ≠ 0) ↔ M.testBit p = true)) ∧
      (∀ p < 4096, R.testBit (4096-p) = M.testBit p) ∧
      (∀ n < 347,
        2 * ((Finset.range n).filter fun p =>
          ((M &&& (R >>> (4096-2*n))) % 2^n).testBit p = true).card +
          (if M.testBit n = true then 1 else 0) = T / 128^n % 128) ∧
      (∀ i : Fin lastIndices.length, 0 < lastIndices[i] ∧ lastIndices[i] < 347 ∧
        T / 128^lastIndices[i] % 128 = i.val ∧
        ∀ n < 347, T / 128^n % 128 = i.val → n ≤ lastIndices[i]) ∧
      (∀ n < 2048, 347 ≤ n →
        0 < (fun v : ℕ => v &&& (v-1))^[12] ((M &&& (R >>> (4096-2*n))) % 2^n)) := by
  refine ⟨163193855278418835435057299906717850165496711423575385164412688607884949790162838248285432310037499969124403391127222696065488988947022695512143604555054316038223072046268822527156159625751707370980000370242850753141571308738852174004122508998801292485437001906508147608177228198439902508930430611415825361573890726870028095058845926140127505929299995775827193927646865545351824568459027499785347463446882100689354746387362659452069012392237609044530517698229962836535939505275074404680385818626623765836717975601405368217001445376542847417146529485340869071644484885292505766138507999158414205566527612203982588140427597055763508027692265536337342476778409130779433031245282306562409231400218151477544146164545234986959271773581847739064253237503417048779317411886932732821897351403160883288443711773131661459087775707700502771498191618609974926507417383563797890905733712098992318878178926813714115631641659639540494743019215585014923895402484238298183868977710937909590627134122170585857847984216858284648818857112533241202544731191196354144707916688012054085064815999373953676374463059208894263167253873860960011517917312879814804729466516270575001923744346000702346441210649030135955448318191184835692196527208113822621332285612,
    433089802605001101878789610240677094103562583133421648211043901086986835271511717072488620612180632042832880571809893067465280096304734903500066091291943040948406863977603162080906842916481485188374735118728438524547023454362600684380137610075500213165372093103016018985485087348912080497466984579883834669252347469549003718403090089684798620217377157687190361771238941913678152909544138941448128971553312864514119667899709647510273241107993214116642327569660588245209697503817845633232833116622467923580166618863228189940308819513867535180297036414570591677577569606101506989135760085628114315946417489274672946033558071819197786417541334719223647888259736528183305194156290152502672417486295802049384252429775929116715305739900415591105991459384637893262856864583422722846557171137501701782403486223186932383201652641464261554172418517004737622416111767576673634775212200440692422616547093555013864564303309682714728809623554750812468391932935166985947051468387490243415732413958429456211247720658151855028310957605878393988856737689213958740475333340613996898050240173460921414854346254629362356178132849105863250816408371095547890763197326399900146074631129271610470443189905966662932540928091333789573228056959335356094432280616,
    28117445878205839748227162575425557447308631297666909298834092695945634149621760680692761864177056130533767244603017328644276477516880756344995362063824789947742867695121526717072460612052233958918050482866080197266193190063282729272957252042364445410356217869780752672961151001183703614903299103560524880797116648517933909052996526438482782757625117479521787061540790572699504420679700071396203769611751858263406399397200055434693390830204733685904110880937832452144747003600885878881766473726369808112230318410679028407269175006659595933735289148460635003628870647152072051685269911037352834349168877163210567659637309638062893098286882816448807088208880964664471704959004432209797259283027876767186417463247522590069916319105024,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

lemma initial_range :
    (∀ i : Fin lastIndices.length, lastIndices[i] ∈ occurrences i.val ∧
        ∀ n < 347, a n = i.val → n ≤ lastIndices[i]) ∧
    (∀ n : ℕ, 347 ≤ n → n < 2048 → 26 ≤ a n) := by
  obtain ⟨M, R, T, hM, hR, hT, hlast, hbits⟩ := certificate
  let W : ℕ → ℕ := fun n => (M &&& (R >>> (4096-2*n))) % 2^n
  have prime {p : ℕ} (hp : p < 4096) : p.Prime ↔ M.testBit p = true :=
    (trial hp).trans (hM p hp)
  have pairs (n : ℕ) (hn : n < 2048) :
      ((Finset.range n).filter fun p => p.Prime ∧ (2*n-p).Prime) =
      ((Finset.range n).filter fun p => (W n).testBit p = true) := by
    apply Finset.filter_congr
    intro p hp
    have hpn := Finset.mem_range.mp hp
    have hq : 2*n-p < 4096 := by omega
    unfold W
    rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight,
      show 4096-2*n+p = 4096-(2*n-p) by omega, hR _ hq,
      prime (by omega : p < 4096), prime hq]
    simp [hpn]
  have tab (n : ℕ) (hn : n < 347) : a n = T / 128^n % 128 := by
    rw [strict_count, pairs n (by omega), ← hT n hn]
    by_cases h : n.Prime
    · rw [if_pos h, if_pos ((prime (by omega)).mp h)]
    · rw [if_neg h, if_neg (mt (prime (by omega)).mpr h)]
  constructor
  · intro i
    obtain ⟨hpos, hlt, hval, hub⟩ := hlast i
    exact ⟨⟨hpos, (tab _ hlt).trans hval⟩,
      fun n hn he => hub n hn ((tab n hn).symm.trans he)⟩
  · intro n hlo hn
    have h : W n < 2^n := Nat.mod_lt _ (by positivity)
    have h13 := many_bits 12 h (hbits n hn hlo)
    rw [strict_count, pairs n hn]
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a035026_R1.H1 := by
  intro h₁ h₂ h₃ i
  obtain ⟨htab, hmid⟩ := initial_range
  obtain ⟨hmem, hub⟩ := htab i
  refine ⟨hmem, ?_⟩
  intro n hn
  have hi : i.val < 26 := i.isLt
  have he : a n = i.val := hn.2
  by_cases hs : n < 347
  · exact hub n hs he
  by_cases hm : n < 2048
  · have := hmid n (by omega) hm
    omega
  have h := sifted_bound h₁ h₂ h₃ (show 2048 ≤ n by omega)
  rw [strict_count] at he
  omega

end OMA.R_oeis_a035026_R1_H1_R1
