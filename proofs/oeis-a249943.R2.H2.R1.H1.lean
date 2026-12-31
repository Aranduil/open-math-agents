import OMAReductions.R_oeis_a249943_R2_H2_R1
import Mathlib

-- Step oeis-a249943.R2.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: Sudharsan Rajendiran (statement of A249943)
-- Source: https://oeis.org/A249943
-- Source: https://oeis.org/A098550
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf483a8c38888a8f7b83790e86d1f8250849bc9a/statements/oeis-a249943.lean
-- Credit: @dysfunctionalsapien (first-appearance reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf483a8c38888a8f7b83790e86d1f8250849bc9a/reductions/oeis-a249943.R2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/276931
-- Credit: @Pampasgras (split at 300)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/412792
-- Credit: @charlesbreeze (Yellowstone replay and prefix), @max-otc (A253609 formalization)
-- Source: https://oeis.org/A253609
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/409486
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/412096
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/412129
-- Credit: Gemini Neon (first-multiple checker and induction), GPT-6 (design and verification)

/-!
The prefix contains 1 through 300. Before its end, test every prime
divisor of the next term that lies in the band and is itself unused.
This condition includes every first occurrence as a prime factor.
The mask records all smaller positive numbers sharing a factor.
-/

open OMA.S_oeis_a249943

-- A geometric progression whose set bits are 0, p, ..., (n-1)p.
private def periodic (p n : ℕ) : ℕ := (2^(p*n)-1)/(2^p-1)

private def marked (u x : ℕ) : ℕ :=
  u.primeFactorsList.foldr (fun p b => periodic p (x / p + 1) ||| b) 0

-- The bits of s encode terms strictly older than u (in the newest-first list v :: u :: l).
-- A smaller positive choice for x must either be used already or share a factor with v.
-- For each prime factor p of x in [8, 300] not yet seen, every positive m < p sharing
-- a factor with x must already be in used.
private def valid (u v s x : ℕ) : Bool :=
  let used := s ||| 2^u ||| 2^v
  let bad := used ||| marked v x
  let h := u.gcd x
  0 < u && 0 < v && 0 < x && !(used.testBit x) && 1 < h && v.gcd x == 1 &&
    ((marked u x &&& (2^x - 1)) ||| bad == bad) &&
    x.primeFactorsList.all (fun p =>
      !(7 < p && p ≤ 300) || used.testBit p ||
        ((marked x p &&& (2^p - 1)) ||| used == (used ||| 1)))

private def replay : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, s => (s ||| 1) % 2^301 == 2^301 - 1
  | x :: xs, u, v, s => valid u v s x && replay xs v x (s ||| 2^u)

private lemma period_eq {p : ℕ} (hp : 0 < p) (n : ℕ) :
    (2^p - 1) * periodic p n = 2^(p*n) - 1 := by
  have h : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
  induction n with
  | zero => simp [periodic]
  | succ n ih =>
    have aux : 2^(p*(n+1)) - 1 = (2^p - 1) * (2^p * periodic p n + 1) := by
      rw [Nat.mul_succ, pow_add, mul_add, mul_one, mul_left_comm, ih]
      have h' : 0 < 2^(p*n) := Nat.two_pow_pos _
      have hx := Nat.sub_add_cancel (show 1 ≤ 2^(p*n) by omega)
      have hxx := congrArg (fun z : ℕ => 2^p * z) hx
      simp only [mul_add, mul_one] at hxx
      rw [mul_comm (2^(p*n))]
      omega
    unfold periodic at *
    rw [aux, Nat.mul_div_cancel_left _ (by omega)]

private lemma period_bit {p : ℕ} (hp : 0 < p) (n i : ℕ) (hi : i < p*n) :
    (periodic p n).testBit i = true ↔ p ∣ i := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    have h : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
    have step : periodic p (n+1) = 2^p * periodic p n + 1 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^p-1 by omega)
      rw [period_eq hp, Nat.mul_succ, pow_add, mul_add, mul_one, mul_left_comm, period_eq hp]
      have h' : 0 < 2^(p*n) := Nat.two_pow_pos _
      have hx := Nat.sub_add_cancel (show 1 ≤ 2^(p*n) by omega)
      have hxx := congrArg (fun z : ℕ => 2^p * z) hx
      simp only [mul_add, mul_one] at hxx
      rw [mul_comm (2^(p*n))]
      omega
    rw [step, Nat.testBit_two_pow_mul_add _ h i]
    split
    next hl =>
      rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e ▸ dvd_zero _, fun hd => by
        by_contra hn
        exact (Nat.not_le_of_gt hl) (Nat.le_of_dvd (by omega) hd)⟩
    next hn =>
      rw [Nat.mul_succ] at hi
      rw [ih (i-p) (by omega)]
      exact (Nat.dvd_sub_iff_left (show p ≤ i by omega) (dvd_refl p))

private lemma fold_bit (l : List ℕ) (pos : ∀ p ∈ l, 0 < p)
    (i x : ℕ) (hx : i < x) :
    (l.foldr (fun p b => periodic p (x/p+1) ||| b) 0).testBit i = true ↔
    ∃ p ∈ l, p ∣ i := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := pos p (by simp)
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true,
      period_bit hp _ _ (hx.trans (Nat.lt_mul_div_succ x hp)),
      ih (fun q h => pos q (by simp [h])), List.mem_cons]
    constructor
    · rintro (e|⟨q,h,d⟩)
      · exact ⟨p, Or.inl rfl, e⟩
      · exact ⟨q, Or.inr h, d⟩
    · rintro ⟨q,rfl|h,d⟩
      · exact Or.inl d
      · exact Or.inr ⟨q,h,d⟩

private lemma marked_bit {u i x : ℕ} (hu : 0 < u) (hi : i < x) :
    (marked u x).testBit i = true ↔ 1 < u.gcd i := by
  unfold marked
  rw [fold_bit _ (fun _ h => Nat.pos_of_mem_primeFactorsList h) _ _ hi]
  constructor
  · rintro ⟨q,h,d⟩
    have ⟨hq,hd⟩ := (Nat.mem_primeFactorsList hu.ne').mp h
    exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left i hu) (Nat.dvd_gcd hd d))
  · intro h
    obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (show u.gcd i ≠ 1 by omega)
    exact ⟨q,(Nat.mem_primeFactorsList hu.ne').mpr ⟨hq, dvd_trans d (Nat.gcd_dvd_left u i)⟩,
      dvd_trans d (Nat.gcd_dvd_right u i)⟩

private lemma bit_cons (s u : ℕ) (l : List ℕ)
    (correct : ∀ z, s.testBit z = true ↔ z ∈ l) :
    ∀ z, (s ||| 2^u).testBit z = true ↔ z ∈ u :: l := by
  intro z
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      correct, List.mem_cons, eq_comm (a := u), or_comm]

private lemma step_min {u v s x : ℕ} {l : List ℕ}
    (correct : ∀ z, s.testBit z = true ↔ z ∈ l)
    (h : valid u v s x = true) : OMA.S_oeis_a249943.next (v :: u :: l) = x := by
  simp only [valid, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hu, hv⟩, hxpos⟩, fresh⟩, hx⟩, hc⟩, mask⟩, _⟩
  have good := bit_cons _ v _ (bit_cons _ u _ correct)
  let A := {m : ℕ | 0 < m ∧ m ∉ v :: u :: l ∧ Nat.gcd m v = 1 ∧ 1 < Nat.gcd m u}
  have here : x ∈ A := by
    refine ⟨hxpos, fun hx' => ?_, (Nat.gcd_comm v x) ▸ hc, (Nat.gcd_comm u x) ▸ hx⟩
    have := (good x).mpr hx'
    simp [fresh] at this
  have least : sInf A = x := by
    apply le_antisymm (Nat.sInf_le here)
    by_contra! hlt
    obtain ⟨_, unused, copr, divs⟩ := Nat.sInf_mem (show A.Nonempty from ⟨x, here⟩)
    rw [Nat.gcd_comm] at divs copr
    have bit := congrArg (fun z : ℕ => z.testBit (sInf A)) mask
    have one := (marked_bit hu hlt).mpr divs
    have no : ¬(marked v x).testBit (sInf A) = true :=
      fun e => Nat.ne_of_gt ((marked_bit hv hlt).mp e) copr
    have no' : ¬(s ||| 2^u ||| 2^v).testBit (sInf A) = true := fun e => unused ((good _).mp e)
    have bad : (s ||| 2^u ||| 2^v ||| marked v x).testBit (sInf A) = false := by
      rw [Nat.testBit_or, Bool.or_eq_false_iff]
      exact ⟨Bool.eq_false_iff.mpr no', Bool.eq_false_iff.mpr no⟩
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, one, bad,
        decide_eq_true hlt] at bit
    contradiction
  unfold OMA.S_oeis_a249943.next
  simpa [A] using least

private lemma step_H1 {u v s x : ℕ} {l : List ℕ}
    (correct : ∀ z, s.testBit z = true ↔ z ∈ l)
    (h : valid u v s x = true) :
    ∀ p : ℕ, p.Prime → 7 < p → p ≤ 300 → p ∣ x → (∀ z ∈ v :: u :: l, ¬ p ∣ z) →
      ∀ m : ℕ, 0 < m → m < p → 1 < Nat.gcd m x → m ∈ v :: u :: l := by
  simp only [valid, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hxpos⟩, _⟩, _⟩, _⟩, _⟩, hall⟩
  have good := bit_cons _ v _ (bit_cons _ u _ correct)
  intro p hp hlo hhi hpdvd hfresh m hmpos hmlt hgcd
  have hmem : p ∈ x.primeFactorsList := (Nat.mem_primeFactorsList hxpos.ne').mpr ⟨hp, hpdvd⟩
  have hp_ok := List.all_eq_true.mp hall p hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_iff_eq] at hp_ok
  have hp_not_used : ¬ (s ||| 2^u ||| 2^v).testBit p = true := by
    intro hused
    exact hfresh p ((good p).mp hused) (dvd_refl p)
  have hmask :
      (marked x p &&& (2^p - 1)) ||| (s ||| 2^u ||| 2^v) = (s ||| 2^u ||| 2^v) ||| 1 := by
    rcases hp_ok with (hbad | hused) | hmask
    · exfalso; rcases hbad with h1 | h2 <;> omega
    · exact absurd hused hp_not_used
    · exact hmask
  have hbit := congrArg (fun z : ℕ => z.testBit m) hmask
  have hmx : (marked x p).testBit m = true :=
    (marked_bit hxpos hmlt).mpr (Nat.gcd_comm m x ▸ hgcd)
  have h1m : (1 : ℕ).testBit m = false := by
    rw [Bool.eq_false_iff, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hmx,
      decide_eq_true hmlt] at hbit
  simp only [Bool.and_true, Bool.true_or] at hbit
  rw [Nat.testBit_or, h1m, Bool.or_false] at hbit
  exact (good m).mp hbit.symm

private lemma all_le_300_of_mod {s : ℕ} (h : (s ||| 1) % 2^301 = 2^301 - 1)
    {m : ℕ} (hmpos : 0 < m) (hmle : m ≤ 300) : s.testBit m = true := by
  have bits (b i : ℕ) (lt : i < b) (mask : ℕ) (e : mask % 2^b = 2^b - 1) :
      mask.testBit i = true := by
    have hb := congrArg (fun z : ℕ => z.testBit i) e
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true lt] at hb
    exact hb
  have hbit := bits 301 m (by omega) _ h
  rw [Nat.testBit_or] at hbit
  have h1m : (1 : ℕ).testBit m = false := by
    rw [Bool.eq_false_iff, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  rw [h1m, Bool.or_false] at hbit
  exact hbit

private lemma replay_correct (xs : List ℕ) :
    ∀ (j u v s : ℕ) (l : List ℕ),
      terms j = v :: u :: l →
      (∀ z, s.testBit z = true ↔ z ∈ l) →
      replay xs u v s = true →
      (∀ k < xs.length,
        ∀ p : ℕ, p.Prime → 7 < p → p ≤ 300 →
          p ∣ OMA.S_oeis_a249943.next (terms (j + k)) → (∀ z ∈ terms (j + k), ¬ p ∣ z) →
          ∀ m : ℕ, 0 < m → m < p → 1 < Nat.gcd m (OMA.S_oeis_a249943.next (terms (j + k))) →
            m ∈ terms (j + k)) ∧
      (∀ m : ℕ, 0 < m → m ≤ 300 → m ∈ terms (j + xs.length)) := by
  induction xs with
  | nil =>
    intro j u v s l hterms correct hrep
    simp only [replay, beq_iff_eq] at hrep
    refine ⟨fun k hk => by simp at hk, fun m hmpos hmle => ?_⟩
    rw [List.length_nil, Nat.add_zero, hterms]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      ((correct m).mp (all_le_300_of_mod hrep hmpos hmle)))
  | cons x xs ih =>
    intro j u v s l hterms correct hrep
    simp only [replay, Bool.and_eq_true] at hrep
    rcases hrep with ⟨hval, hrest⟩
    have hnext : OMA.S_oeis_a249943.next (terms j) = x := by
      rw [hterms]
      exact step_min correct hval
    have hterms' : terms (j + 1) = x :: v :: u :: l := by
      rw [terms, hnext, hterms]
    have ⟨ih1, ih2⟩ := ih (j + 1) v x (s ||| 2^u) (u :: l) hterms' (bit_cons s u l correct) hrest
    refine ⟨?_, ?_⟩
    · intro k hk
      cases k with
      | zero =>
        rw [Nat.add_zero, hnext, hterms]
        exact step_H1 correct hval
      | succ k =>
        rw [show j + (k + 1) = (j + 1) + k by omega]
        exact ih1 k (by simp at hk; omega)
    · rw [List.length_cons, show j + (xs.length + 1) = (j + 1) + xs.length by omega]
      exact ih2

private lemma terms_subset_of_le {a b : ℕ} (h : a ≤ b) : ∀ m, m ∈ terms a → m ∈ terms b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    intro m hm
    exact hm
  | succ b ih =>
    intro m hm
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact hm
    · exact List.mem_cons_of_mem _ (ih (by omega) m hm)

private def table : List ℕ :=
  [[4,9,8,15,14,5,6,25,12,35,16,7,10,21,20,27,22,39,11,13,33,26,45,28,51,32,17,18,85,24,55,34,65,36,91,30,49,38,63,19,42,95,44,57,40,69,50,23,48,115,52,75,46,81,56,87,62,29,31,58],
   [93,64,99,68,77,54,119,60,133,66,161,72,175,74,105,37,70,111,76,117,80,123,86,41,43,82,129,88,135,92,125,78,145,84,155,94,165,47,90,329,96,203,100,147,104,141,98,153,106,171,53,102,265,108,185,112,195,116,143,114],
   [121,118,187,59,110,177,122,159,61,120,427,124,183,128,189,130,201,136,67,126,335,132,205,134,215,138,235,142,225,71,140,213,146,207,73,144,365,148,219,152,231,158,209,79,154,237,160,243,164,249,170,83,150,581,156,217,162,245,166,255],
   [172,221,168,169,174,247,176,273,178,259,89,182,267,184,261,188,279,190,291,196,97,180,679,186,287,192,301,194,315,202,275,101,198,505,204,295,206,285,103,200,309,208,297,212,253,210,299,214,325,107,220,321,218,303,109,216,545,222,305,224],
   [345,226,327,113,228,565,232,339,230,333,236,351,238,363,244,319,234,341,240,403,242,377,246,455,248,343,250,357,254,289,127,272,381,256,369,260,387,262,375,131,252,655,258,355,264,395,266,405,268,385,274,371,137,280,411,278,393,139,270,973],
   [276,413,282,469,284,399,286,323,288,361,290,437,292,391,294,425,296,415,298,435,149,300,1043,302,441,151,306,755,304,445,308,465,314,417,157,312,785,316,471,310,423,320,429,322,407,318,451,324,473,326,495,163,330,1141,328,483,332,447,334,453],
   [167,336,835,338,475,344,485,342,515,346,525,173,340,519,350,459,352,477,356,489,358,501,179,348,895,354,535,362,555,181,360,1267,366,497,368,511,370,539,372,517,364,561,376,493,378,527,380,629,382,481,191,390,1337,374,553,384,595,386,567,193],
   [392,579,388,507,394,513,197,396,985,398,575,199,400,597,404,531,406,537,410,543,412,549,416,573,418,585,422,533,211,442,633,424,591,428,603,430,609,436,551,402,589,408,665,414,605,426,583,420,649,432,671,434,627,446,615,223,438,1115,444,625],
   [448,635,452,645,454,559,227,468,1135,456,685,458,675,229,440,687,460,639,464,621,466,529,233,506,699,470,651,472,623,450,637,474,611,462,689,476,715,478,663,239,480,1673,482,693,241,484,723,488,657,490,669,494,681,496,705,502,695,251,500,753],
   [508,711,512,717,514,729,257,486,1285,492,725,498,667,504,713,510,851,516,703,520,777,524,707,522,721,526,735,263,518,789,530,741,536,747,532,759,538,737,269,528,1345,534,745,542,765,271,540,1897,544,749,548,763,550,791,552,833,554,697,277,574],
   [831,556,771,560,783,562,795,281,546,1405,558,805,564,775,566,815,283,570,1981,568,819,578,767,576,793,580,871,582,845,584,825,586,781,293,572,879]].flatten

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem replay_ok : replay table 2 3 2 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a249943_R2_H2_R1.H1 := by
  have h0 : ∀ z, (2 : ℕ).testBit z = true ↔ z ∈ ([1] : List ℕ) := by
    intro z
    rw [show (2 : ℕ) = 2 ^ 1 by norm_num, Nat.testBit_two_pow, decide_eq_true_eq,
        List.mem_singleton, eq_comm]
  have ⟨hprefix, hcover⟩ := replay_correct table 0 2 3 2 [1] rfl h0 replay_ok
  intro j p hp hlo hhi hpdvd hfresh m hmpos hmlt hgcd
  by_cases hj : j < table.length
  · simpa using hprefix j hj p hp hlo hhi (by simpa using hpdvd) (by simpa using hfresh)
      m hmpos hmlt (by simpa using hgcd)
  · exact terms_subset_of_le (by omega) m (hcover m hmpos (by omega))
