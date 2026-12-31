import OMAStatements.S_oeis_a351903_c2

/-!
A351903. Divisor reflection and the Mersenne factor of every part.

Source: https://oeis.org/A351903, Omar E. Pol and Hartmut F. W. Hoft.
Corrected formalization credited to @trnorga. The odd outer-value and
divisor-sum arguments adapt @sunidhiashtekar's R1 for the older statement,
which also credits earlier finite searches by @Orion258:
https://github.com/lefttosolve2/open-math-agents/blob/767afb02de7714a93b1f35be8d0a614004646331/reductions/oeis-a351903.R1.lean

The family always gives mutual occurrences. Leastness needs separate
arithmetic: row 45 already has an interior part 32. Rank reflection pairs
a divisor e with n/e in the opposite block. Factoring every dyadic chain
then gives the Mersenne factor of each part, with exact halving.
-/

namespace OMA.R_oeis_a351903_c2_R1
open OMA.S_oeis_a351903_c2 Finset

lemma startD {n d : ℕ} (hd : d ∈ blockStarts n) : d ∈ n.divisors :=
  (mem_filter.mp hd).1

lemma firstS {n : ℕ} (hn : n ≠ 0) : 1 ∈ blockStarts n := by
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩, ?_⟩
  intro e he
  have := Nat.pos_of_mem_divisors he
  omega

lemma revD {n e : ℕ} (he : e ∈ n.divisors) : n / e ∈ n.divisors :=
  Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1, (Nat.mem_divisors.mp he).2⟩

lemma rev2 {n e : ℕ} (he : e ∈ n.divisors) : n / (n / e) = e :=
  Nat.div_div_self (Nat.mem_divisors.mp he).1 (Nat.mem_divisors.mp he).2

/-- Each gap just before f reflects to the gap just before g. -/
lemma flipGap {n f : ℕ} (hf : f ∈ blockStarts n) (h1 : 1 < f) :
    ∃ g ∈ blockStarts n, 1 < g ∧
      (∀ e ∈ n.divisors, e < f ↔ g ≤ n / e) ∧
      (∀ e ∈ n.divisors, e < g ↔ f ≤ n / e) := by
  have hn := (Nat.mem_divisors.mp (startD hf)).2
  let A := n.divisors.filter (· < f)
  have hA : A.Nonempty := ⟨1, mem_filter.mpr ⟨startD (firstS hn), h1⟩⟩
  let p := A.max' hA
  obtain ⟨hp, hpf⟩ := mem_filter.mp (A.max'_mem hA)
  have hmax : ∀ e ∈ n.divisors, e < f ↔ e ≤ p := by
    intro e he
    exact ⟨fun h => A.le_max' e (mem_filter.mpr ⟨he,h⟩), fun h => lt_of_le_of_lt h hpf⟩
  have hgap := (mem_filter.mp hf).2 p hp hpf
  have hpg : ∀ e ∈ n.divisors, e < f ↔ n / p ≤ n / e := by
    intro e he
    rw [hmax e he]
    refine ⟨fun h => Nat.div_le_div_left h (Nat.pos_of_mem_divisors he), fun h => ?_⟩
    have := Nat.div_le_div_left (a := n) h (Nat.pos_of_mem_divisors (revD hp))
    rwa [rev2 he, rev2 hp] at this
  have hgf : ∀ e ∈ n.divisors, e < n / p ↔ f ≤ n / e := by
    intro e he
    have hh := hpg _ (revD he)
    rw [rev2 he] at hh
    omega
  refine ⟨n / p, mem_filter.mpr ⟨revD hp, ?_⟩, ?_, hpg, hgf⟩
  · intro e he he'
    have hl := (hgf e he).mp he'
    have hmul := (Nat.le_div_iff_mul_le (Nat.pos_of_mem_divisors he)).mp hl
    have hpp := Nat.mul_div_cancel' (Nat.mem_divisors.mp hp).1
    apply lt_of_not_ge
    intro h
    have heq : n / p ≤ 2 * e := by omega
    have := Nat.mul_le_mul_left p heq
    nlinarith
  · have := (hgf _ (startD (firstS hn))).mpr (by simpa using Nat.divisor_le (startD hf))
    exact this

/-- Each cut above e corresponds to a noninitial cut at or below n/e. -/
lemma rankMirror {n e : ℕ} (he : e ∈ n.divisors) :
    ((blockStarts n).filter (· ≤ e)).card +
    ((blockStarts n).filter (· ≤ n/e)).card = numBlocks n + 1 := by
  let F (f : ℕ) := if h : f ∈ blockStarts n ∧ 1 < f then
    (flipGap h.1 h.2).choose else 0
  have gap (f : ℕ) (hf : f ∈ blockStarts n) (h1 : 1 < f) :
      F f ∈ blockStarts n ∧ 1 < F f ∧
      (∀ d ∈ n.divisors, d < f ↔ F f ≤ n / d) ∧
      (∀ d ∈ n.divisors, d < F f ↔ f ≤ n / d) := by
    dsimp [F]
    rw [dif_pos ⟨hf,h1⟩]
    exact (flipGap hf h1).choose_spec
  have inv (f : ℕ) (hf : f ∈ blockStarts n) (h1 : 1 < f) : F (F f) = f := by
    obtain ⟨hg,hg1,_,hr⟩ := gap f hf h1
    obtain ⟨hh,_,hs,_⟩ := gap (F f) hg hg1
    have hx (d : ℕ) (hd : d ∈ n.divisors) : F (F f) ≤ d ↔ f ≤ d := by
      have ha := (hs _ (revD hd)).symm.trans (hr _ (revD hd))
      rwa [rev2 hd] at ha
    exact le_antisymm ((hx _ (startD hf)).mpr le_rfl) ((hx _ (startD hh)).mp le_rfl)
  have hcard : ((blockStarts n).filter (e < ·)).card =
      (((blockStarts n).filter (· ≤ n / e)).erase 1).card := by
    have fw (f : ℕ) (hf : f ∈ (blockStarts n).filter (e < ·)) :
        F f ∈ ((blockStarts n).filter (· ≤ n / e)).erase 1 ∧ F (F f) = f := by
      obtain ⟨hs,he'⟩ := mem_filter.mp hf
      have h1 : 1 < f := lt_of_le_of_lt (Nat.pos_of_mem_divisors he) he'
      obtain ⟨hg,hg1,hl,_⟩ := gap f hs h1
      exact ⟨mem_erase.mpr ⟨ne_of_gt hg1,mem_filter.mpr ⟨hg,(hl e he).mp he'⟩⟩, inv f hs h1⟩
    have bw (f : ℕ) (hf : f ∈ ((blockStarts n).filter (· ≤ n / e)).erase 1) :
        F f ∈ (blockStarts n).filter (e < ·) ∧ F (F f) = f := by
      obtain ⟨hne,h⟩ := mem_erase.mp hf
      obtain ⟨hs,he'⟩ := mem_filter.mp h
      have hp := Nat.pos_of_mem_divisors (startD hs)
      have h1 : 1 < f := by omega
      obtain ⟨hg,_,_,hr⟩ := gap f hs h1
      exact ⟨mem_filter.mpr ⟨hg,(hr e he).mpr he'⟩,inv f hs h1⟩
    exact card_bij' (fun x _ => F x) (fun x _ => F x)
      (fun x h => (fw x h).1) (fun x h => (bw x h).1)
      (fun x h => (fw x h).2) (fun x h => (bw x h).2)
  have ho : 1 ∈ (blockStarts n).filter (· ≤ n / e) :=
    mem_filter.mpr ⟨firstS (Nat.mem_divisors.mp he).2, Nat.pos_of_mem_divisors (revD he)⟩
  rw [card_erase_of_mem ho] at hcard
  have hm := card_filter_add_card_filter_not (s := blockStarts n) (· ≤ e)
  simp only [not_le] at hm
  have hp := card_pos.mpr (show ((blockStarts n).filter (· ≤ n / e)).Nonempty from ⟨1,ho⟩)
  unfold numBlocks
  omega

lemma nthRank {s : Finset ℕ} {i : ℕ} (hi : i < s.card) :
    (s.filter (· ≤ s.orderEmbOfFin rfl ⟨i,hi⟩)).card = i + 1 := by
  let F := s.orderEmbOfFin rfl
  symm
  rw [← card_range (i + 1)]
  apply card_bij (fun j hj => F ⟨j, lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) hi⟩)
  · intro j hj
    exact mem_filter.mpr ⟨s.orderEmbOfFin_mem _ _, F.monotone (Fin.mk_le_mk.mpr
      (Nat.le_of_lt_succ (mem_range.mp hj)))⟩
  · intro j hj k hk h
    exact congrArg Fin.val (F.injective h)
  · intro f hf
    obtain ⟨hs,hl⟩ := mem_filter.mp hf
    obtain ⟨j,hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨f,hs⟩
    have hj' : F j = f := congrArg Subtype.val hj
    rw [← hj'] at hl
    have hjl : j.val ≤ i := F.le_iff_le.mp hl
    exact ⟨j.val, mem_range.mpr (Nat.lt_succ_of_le hjl), hj'⟩

lemma atRank {n e i : ℕ} (hi : i < numBlocks n) :
    let d := (blockList n).getD i 0
    (d ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (d < f ∧ f ≤ e)) ↔
      ((blockStarts n).filter (· ≤ e)).card = i + 1 := by
  let d := (blockList n).getD i 0
  have hd : d = (blockStarts n).orderEmbOfFin rfl ⟨i,hi⟩ := by
    rw [orderEmbOfFin_apply]
    exact List.getD_eq_getElem _ _ (by simpa [blockList, numBlocks] using hi)
  have hs : d ∈ blockStarts n := hd.symm ▸ (blockStarts n).orderEmbOfFin_mem rfl ⟨i,hi⟩
  have hr : ((blockStarts n).filter (· ≤ d)).card = i + 1 := by rw [hd]; exact nthRank hi
  change (d ≤ e ∧ _) ↔ _
  rw [← hr]
  constructor
  · rintro ⟨hl,hg⟩
    congr 1
    ext f
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1,le_of_not_gt fun ha => hg f h.1 ⟨ha,h.2⟩⟩,
      fun h => ⟨h.1,le_trans h.2 hl⟩⟩
  · intro hc
    have hl : d ≤ e := by
      by_contra! h
      have hss : (blockStarts n).filter (· ≤ e) ⊂ (blockStarts n).filter (· ≤ d) := by
        refine ⟨fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, le_trans (mem_filter.mp hx).2 h.le⟩, fun hx => ?_⟩
        exact h.not_ge (mem_filter.mp (hx (mem_filter.mpr ⟨hs,le_refl d⟩))).2
      exact (card_lt_card hss).ne hc
    refine ⟨hl, fun f hf h => ?_⟩
    have hss : (blockStarts n).filter (· ≤ d) ⊂ (blockStarts n).filter (· ≤ e) := by
      refine ⟨fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, le_trans (mem_filter.mp hx).2 hl⟩, fun hx => ?_⟩
      exact h.1.not_ge (mem_filter.mp (hx (mem_filter.mpr ⟨hf,h.2⟩))).2
    exact (card_lt_card hss).ne hc.symm

lemma blockRank {n i : ℕ} (hi : i < numBlocks n) :
    blockSumAt n i = ∑ e ∈ n.divisors.filter
      (fun e => ((blockStarts n).filter (· ≤ e)).card = i + 1), e := by
  unfold blockSumAt blockSum
  congr 1
  ext e
  rw [mem_filter,mem_filter]
  exact and_congr_right fun _ => atRank (e := e) hi

lemma opposing {n i : ℕ} (hi : i < numBlocks n) :
    blockSumAt n (numBlocks n - 1 - i) =
    ∑ e ∈ n.divisors.filter (fun e => ((blockStarts n).filter (· ≤ e)).card = i + 1), n / e := by
  have hj : numBlocks n - 1 - i < numBlocks n := by omega
  rw [blockRank hj]
  symm
  refine sum_bij' (fun e _ => n/e) (fun e _ => n/e) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    have := rankMirror he
    exact mem_filter.mpr ⟨revD he, by omega⟩
  · intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    have := rankMirror he
    exact mem_filter.mpr ⟨revD he, by omega⟩
  · exact fun _ he => rev2 (mem_filter.mp he).1
  · exact fun _ he => rev2 (mem_filter.mp he).1

/-- A block boundary cannot bisect a doubling step starting at a divisor. -/
lemma sameRank {n x : ℕ} (hx : x ∈ n.divisors) :
    (blockStarts n).filter (· ≤ 2*x) = (blockStarts n).filter (· ≤ x) := by
  ext f
  rw [mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.1, le_of_not_gt fun h' =>
    ((mem_filter.mp h.1).2 x hx h').not_ge h.2⟩, fun h => ⟨h.1, by omega⟩⟩

lemma scaledRank {a m d b : ℕ} (hd : d ∈ m.divisors) (hb : b ∈ (2 ^ a).divisors) :
    (blockStarts (2 ^ a * m)).filter (· ≤ b*d) =
    (blockStarts (2 ^ a * m)).filter (· ≤ d) := by
  obtain ⟨i,hi,rfl⟩ := (Nat.mem_divisors_prime_pow Nat.prime_two a).mp hb
  induction i with
  | zero => simp
  | succ i ih =>
    have hdv := (Nat.mem_divisors.mp hd).1
    have hpow : 2 ^ i ∣ 2 ^ a := pow_dvd_pow 2 (by omega)
    have hm : m ≠ 0 := (Nat.mem_divisors.mp hd).2
    have he : 2 ^ i * d ∈ (2 ^ a * m).divisors :=
      Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hpow hdv, by positivity⟩
    rw [pow_succ',mul_assoc,sameRank he]
    apply ih (by omega)
    exact (Nat.mem_divisors_prime_pow Nat.prime_two a).mpr ⟨i,by omega,rfl⟩

lemma reverseProduct {a m d b : ℕ} (hd : d ∈ m.divisors) (hb : b ∈ (2 ^ a).divisors) :
    2 ^ a * m / (b * d) = (2 ^ a / b) * (m / d) := by
  apply Nat.div_eq_of_eq_mul_left (Nat.mul_pos (Nat.pos_of_mem_divisors hb) (Nat.pos_of_mem_divisors hd))
  rw [mul_mul_mul_comm, Nat.div_mul_cancel (Nat.mem_divisors.mp hb).1,
    Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1]

lemma chains {a m i : ℕ} (hm : Odd m) (hi : i < numBlocks (2 ^ a * m)) :
    blockSumAt (2 ^ a * m) i + blockSumAt (2 ^ a * m) (numBlocks (2 ^ a * m) - 1 - i) =
      (2 ^ (a + 1) - 1) * ∑ d ∈ m.divisors.filter
        (fun d => ((blockStarts (2 ^ a * m)).filter (· ≤ d)).card = i + 1), (d + m/d) := by
  let P := fun d => ((blockStarts (2 ^ a * m)).filter (· ≤ d)).card = i + 1
  have hco := (Nat.coprime_two_left.mpr hm).pow_left a
  have hs : (∑ b ∈ (2 ^ a).divisors, b) = 2 ^ (a + 1) - 1 := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    have h := geom_sum_mul_add (1 : ℕ) (a + 1)
    simp at h
    omega
  have hs' : (∑ b ∈ (2 ^ a).divisors, 2 ^ a / b) = 2 ^ (a + 1) - 1 := by
    rw [← hs]
    exact sum_bij' (fun b _ => 2 ^ a / b) (fun b _ => 2 ^ a / b)
      (fun _ h => revD h) (fun _ h => revD h) (fun _ h => rev2 h) (fun _ h => rev2 h)
      (fun _ _ => rfl)
  rw [blockRank hi, opposing hi, ← sum_add_distrib, sum_filter, hco.divisors_mul, sum_map]
  let G := fun x : ℕ × ℕ => if P (x.1 * x.2) then
    x.1 * x.2 + 2 ^ a * m / (x.1 * x.2) else 0
  change (∑ x ∈ ((2 ^ a).divisors ×ˢ m.divisors).attach, G x.val) = _
  rw [sum_attach _ G, sum_product_right, sum_filter, mul_sum]
  apply sum_congr rfl
  intro d hd
  have hh : (∑ b ∈ (2 ^ a).divisors, G (b,d)) =
      ∑ b ∈ (2 ^ a).divisors, (b * (if P d then d else 0) +
        (2 ^ a / b) * (if P d then m / d else 0)) := by
    apply sum_congr rfl
    intro b hb
    dsimp [G,P]
    rw [scaledRank hd hb, reverseProduct hd hb]
    split <;> simp
  rw [hh,sum_add_distrib,← sum_mul,← sum_mul,hs,hs']
  change _ = _ * (if P d then d + m / d else 0)
  split <;> simp [mul_add]

/-- The odd parts of paired divisors sum to an even number. Thus the
Mersenne factor survives division by two without a rounding error. -/
lemma partFactor {a m i : ℕ} (hm : Odd m) (hi : i < numBlocks (2 ^ a * m)) :
    part (2 ^ a * m) i =
      (2 ^ (a + 1) - 1) * ((∑ d ∈ m.divisors.filter
        (fun d => ((blockStarts (2 ^ a * m)).filter (· ≤ d)).card = i + 1), (d + m/d)) / 2) := by
  unfold part
  rw [chains hm hi]
  let S := m.divisors.filter
    (fun d => ((blockStarts (2 ^ a * m)).filter (· ≤ d)).card = i + 1)
  have h2 : 2 ∣ ∑ d ∈ S, (d + m/d) := by
    apply dvd_sum
    intro d hd
    have he := (mem_filter.mp hd).1
    have h1 := Nat.odd_iff.mp (hm.of_dvd_nat (Nat.mem_divisors.mp he).1)
    have h2 := Nat.odd_iff.mp (hm.of_dvd_nat (Nat.mem_divisors.mp (revD he)).1)
    omega
  exact Nat.mul_div_assoc _ h2

lemma mersenneDvd {a m y : ℕ} (hm : Odd m) (hy : hasPart (2 ^ a * m) y) :
    2 ^ (a + 1) - 1 ∣ y := by
  obtain ⟨i,hi,rfl⟩ := hy
  rw [partFactor hm hi]
  exact dvd_mul_right _ _

/- The odd outer-part and divisor-sum arguments below are adapted from
   reductions/oeis-a351903.R1.lean for the original statement. -/
lemma start_last {n : ℕ} (hn : n ≠ 0) (ho : ¬ 2 ∣ n) : n ∈ blockStarts n := by
  refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl,hn⟩,?_⟩
  intro e he hlt
  have ep := Nat.pos_of_mem_divisors he
  obtain ⟨k,hk⟩ := (Nat.mem_divisors.mp he).1
  have ek : 2 < k := by
    have h0 : k ≠ 0 := by rintro rfl; simp_all
    have h1 : k ≠ 1 := by rintro rfl; simp_all
    have h2 : k ≠ 2 := by rintro rfl; exact ho ⟨e,by omega⟩
    omega
  rw [hk]
  nlinarith

lemma first_sum {n : ℕ} (hn : 1 < n) (ho : ¬ 2 ∣ n) : blockSum n 1=1 := by
  let p := n.minFac
  have hp : 2 < p := by
    have h := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have h' : n.minFac ≠ 2 := fun he => ho ((Nat.minFac_eq_two_iff n).mp he)
    dsimp [p]; omega
  have start : p ∈ blockStarts n := by
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.minFac_dvd n,by omega⟩,?_⟩
    intro e he hl
    by_cases hu : 2 ≤ e
    · have hh := Nat.minFac_le_of_dvd hu (Nat.mem_divisors.mp he).1
      change e < n.minFac at hl
      omega
    · omega
  unfold blockSum
  have hf : n.divisors.filter (fun e => 1 ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (1 < f ∧ f ≤ e)) = {1} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨he,_,hh⟩
      by_contra h
      have pos := Nat.pos_of_mem_divisors he
      exact hh p start ⟨by omega,Nat.minFac_le_of_dvd (by omega) (Nat.mem_divisors.mp he).1⟩
    · rintro rfl
      exact ⟨Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,le_rfl,by intro f _; omega⟩
  rw [hf]; simp

lemma last_sum {n : ℕ} (hn : 0<n) : blockSum n n = n := by
  unfold blockSum
  have hf : n.divisors.filter (fun e => n ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (n < f ∧ f ≤ e)) = {n} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun ⟨he,h,_⟩ => le_antisymm (Nat.le_of_dvd hn (Nat.mem_divisors.mp he).1) h,
      by rintro rfl; exact ⟨Nat.mem_divisors.mpr ⟨dvd_rfl,hn.ne'⟩,le_rfl,by intro f _; omega⟩⟩
  rw [hf]; simp

set_option maxHeartbeats 800000 in
theorem odd_outer_value {n : ℕ} (hn : 1 < n) (ho : ¬ 2 ∣ n) : part n 0 = (n+1)/2 := by
  have h1 := firstS (by omega : n ≠ 0)
  have hN := start_last (by omega : n ≠ 0) ho
  let s := blockStarts n
  have ne : s.Nonempty := ⟨1,h1⟩
  have p : 0 < s.card := Finset.card_pos.mpr ne
  have len : s.sort.length = s.card := s.length_sort _
  have mn : s.min' ne = 1 := le_antisymm (s.min'_le _ h1)
    (Nat.pos_of_mem_divisors (startD (s.min'_mem ne)))
  have mx : s.max' ne = n := le_antisymm
    (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp (startD (s.max'_mem ne))).1) (s.le_max' _ hN)
  have left : s.sort.getD 0 0 = 1 := by
    have hh : 0 < s.sort.length := by omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
    exact (Finset.sorted_zero_eq_min'_aux s hh ne).trans mn
  have right : s.sort.getD (s.card-1) 0 = n := by
    rw [← len]
    have hh : s.sort.length-1 < s.sort.length := by omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
    exact (Finset.sorted_last_eq_max'_aux s hh ne).trans mx
  have left' : (blockList n).getD 0 0 = 1 := left
  have right' : (blockList n).getD (numBlocks n-1) 0 = n := right
  simp only [part,blockSumAt,Nat.sub_zero,left',right',first_sum hn ho,last_sum (by omega : 0<n)]
  rw [Nat.add_comm]

theorem odd_outer {n : ℕ} (hn : 1 < n) (ho : ¬ 2 ∣ n) : hasPart n ((n+1)/2) :=
  ⟨0,Finset.card_pos.mpr ⟨1,firstS (by omega)⟩,odd_outer_value hn ho⟩

/-- A least source for a part of size x is at most 2*x-1. -/
theorem least_bound {x y : ℕ} (hx : 1 ≤ x) (h : IsLeast {n : ℕ | hasPart n x} y) :
    y < 2*x := by
  by_cases one : x = 1
  · subst x
    have hp : hasPart 1 1 := ⟨0,by decide +kernel,by decide +kernel⟩
    have := h.2 hp
    omega
  have hp := odd_outer (n := 2*x-1) (by omega) (by omega)
  have eq : (2*x-1+1)/2=x := by omega
  rw [eq] at hp
  have := h.2 hp
  omega

lemma starts_power_two (k : ℕ) : blockStarts (2^k) = {1} := by
  ext d
  rw [Finset.mem_singleton]
  constructor
  · intro hd
    obtain ⟨hd,hbefore⟩ := Finset.mem_filter.mp hd
    obtain ⟨j,hj,rfl⟩ := (Nat.mem_divisors_prime_pow Nat.prime_two k).mp hd
    cases j with
    | zero => rfl
    | succ j =>
      have prev : 2^j ∈ (2^k).divisors :=
        (Nat.mem_divisors_prime_pow Nat.prime_two k).mpr ⟨j,by omega,rfl⟩
      have pos : 0 < (2:ℕ)^j := pow_pos (by decide) _
      have bound := hbefore (2^j) prev (by rw [pow_succ]; omega)
      rw [pow_succ] at bound
      omega
  · rintro rfl
    exact firstS (by positivity)

lemma one_start {n : ℕ} (hn : n ≠ 0) (hc : numBlocks n = 1) :
    blockStarts n = {1} := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
  have h := firstS hn
  rw [ha, Finset.mem_singleton] at h
  simpa [← h] using ha

theorem one_block_value {n y : ℕ} (hn : n ≠ 0) (hc : numBlocks n = 1) (hp : hasPart n y) :
    y = ∑ d ∈ n.divisors, d := by
  obtain ⟨i,hi,eq⟩ := hp
  have ss := one_start hn hc
  have list : blockList n = [1] := by simp [blockList,ss]
  have iz : i=0 := by omega
  subst i
  have val : blockSum n 1 = ∑ e ∈ n.divisors, e := by
    unfold blockSum
    congr 1
    ext e
    simp only [Finset.mem_filter]
    exact ⟨And.left,fun h => ⟨h,Nat.pos_of_mem_divisors h,by simp [ss]⟩⟩
  simp [part,hc,blockSumAt,list,val] at eq
  omega

lemma pair_sigma {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hlt : d < n) :
    d+n ≤ ∑ e ∈ n.divisors, e := by
  have sub : ({d,n} : Finset ℕ) ⊆ n.divisors := by
    intro a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨hd,hn⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl,hn⟩
  simpa only [Finset.sum_pair hlt.ne] using Finset.sum_le_sum_of_subset (f:=fun e : ℕ => e) sub

/-- A positive one-block integer that is not a power of two is nondeficient. -/
theorem dense_sigma {n : ℕ} (hn : n ≠ 0) (hc : numBlocks n = 1)
    (hpow : ∀ k : ℕ, n ≠ 2^k) : 2*n ≤ ∑ e ∈ n.divisors,e := by
  obtain ⟨k,m,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have hm : m ≠ 1 := by intro h; exact hpow k (by simp [h])
  have mp : 0 < m := by by_contra! h; simp_all
  have pr := Nat.minFac_prime hm
  let p := m.minFac
  let c : ℕ := 2^k
  have pc : 0<c := pow_pos (by decide) _
  have dp : p ∣ m := Nat.minFac_dvd m
  have p2 : 2 ≤ p := pr.two_le
  have bound : p ≤ 2*c := by
    by_contra! large
    have hs : p ∈ blockStarts (c*m) := by
      apply Finset.mem_filter.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right dp c, hn⟩,?_⟩
      intro e he hlt
      have ep := Nat.pos_of_mem_divisors he
      have cp := (Nat.coprime_of_lt_minFac ep.ne' hlt).symm
      have le := Nat.le_of_dvd pc (cp.dvd_of_dvd_mul_right (Nat.mem_divisors.mp he).1)
      omega
    rw [one_start hn hc, Finset.mem_singleton] at hs
    omega
  have po : Odd p := odd.of_dvd_nat dp
  obtain ⟨z,hz⟩ := po
  have bp : p ≤ 2*c-1 := by omega
  have cop : c.Coprime m := odd.coprime_two_left.pow_left k
  change 2*(c*m) ≤ _
  rw [cop.sum_divisors_mul]
  have sc : ∑ d ∈ c.divisors,d = 2*c-1 := by
    dsimp [c]
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
    have g := geom_sum_mul_add (1:ℕ) (k+1)
    simp [pow_succ] at g
    omega
  rw [sc]
  obtain ⟨t,ht⟩ := dp
  have tp : 0<t := by by_contra! h; simp_all
  have small : t < m := by nlinarith
  have low := pair_sigma mp.ne' (Dvd.intro_left p ht.symm) small
  have mul := Nat.mul_le_mul_left (2*c-1) low
  have extra := Nat.mul_le_mul_right t bp
  have cc : (2*c-1)+1=2*c := by omega
  calc
    2*(c*m) = ((2*c-1)+1)*m := by rw [cc]; ring
    _ ≤ (2*c-1)*(t+m) := by rw [add_mul,one_mul,mul_add]; nlinarith only [extra,ht]
    _ ≤ _ := mul

lemma powerRow (k : ℕ) : hasPart (2 ^ k) (2 ^ (k + 1) - 1) := by
  have hb : numBlocks (2 ^ k) = 1 := by simp [numBlocks, starts_power_two k]
  have hp : hasPart (2 ^ k) (part (2 ^ k) 0) := ⟨0, by omega, rfl⟩
  have hs := one_block_value (by positivity : (2 : ℕ) ^ k ≠ 0) hb hp
  rw [Nat.sum_divisors_prime_pow Nat.prime_two] at hs
  have h := geom_sum_mul_add (1 : ℕ) (k + 1)
  simp at h
  exact ⟨0,by omega,by omega⟩

lemma powerRowUnique {y k : ℕ} (h : hasPart (2 ^ k) y) : y = 2 ^ (k + 1) - 1 := by
  obtain ⟨i,hi,he⟩ := h
  have hb : numBlocks (2 ^ k) = 1 := by simp [numBlocks, starts_power_two k]
  obtain ⟨j,hj,hj'⟩ := powerRow k
  have hh : i = j := by omega
  exact he.symm.trans (hh ▸ hj')

lemma group_sub (n d : ℕ) : (n.divisors.filter (fun e => d ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (d < f ∧ f ≤ e))) ⊆ n.divisors := Finset.filter_subset _ _

lemma groups_disjoint {n a b : ℕ} (ha : a ∈ blockStarts n) (hb : b ∈ blockStarts n)
    (hne : a ≠ b) : Disjoint ((n.divisors.filter (fun e => a ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (a < f ∧ f ≤ e)))) ((n.divisors.filter (fun e => b ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (b < f ∧ f ≤ e)))) := by
  apply Finset.disjoint_left.mpr
  intro e h1 h2
  obtain ⟨_,h1a,h1b⟩ := Finset.mem_filter.mp h1
  obtain ⟨_,h2a,h2b⟩ := Finset.mem_filter.mp h2
  rcases lt_or_gt_of_ne hne with h | h
  · exact h1b b hb ⟨h,h2a⟩
  · exact h2b a ha ⟨h,h1a⟩

lemma start_at {n i : ℕ} (hi : i < numBlocks n) :
    (blockList n).getD i 0 ∈ blockStarts n := by
  have len : (blockList n).length = numBlocks n := (blockStarts n).length_sort _
  have bound : i < (blockList n).length := by omega
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound]
  exact (Finset.mem_sort _).mp (List.getElem_mem bound)

lemma start_increases {n i j : ℕ} (hij : i < j) (hj : j < numBlocks n) :
    (blockList n).getD i 0 < (blockList n).getD j 0 := by
  have len : (blockList n).length = numBlocks n := (blockStarts n).length_sort _
  have hi' : i < (blockList n).length := by omega
  have hj' : j < (blockList n).length := by omega
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj',Option.getD_some]
  exact ((blockStarts n).sortedLT_sort.pairwise).rel_get_of_lt
    (a:=⟨i,hi'⟩) (b:=⟨j,hj'⟩) hij

theorem sparse_sigma {n y : ℕ} (hn : 0 < n) (hcount : 2 ≤ numBlocks n)
    (hpart : hasPart n y) (hy : n ≤ y) : 2*n ≤ ∑ e ∈ n.divisors,e := by
  obtain ⟨i,hi,eq⟩ := hpart
  let j := numBlocks n-1-i
  have hj : j < numBlocks n := by dsimp [j]; omega
  let a := (blockList n).getD i 0
  let b := (blockList n).getD j 0
  have eq' : (blockSum n a + blockSum n b)/2=y := eq
  have sa : blockSum n a = ∑ e ∈ (n.divisors.filter (fun e => a ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (a < f ∧ f ≤ e))),e := rfl
  have sb : blockSum n b = ∑ e ∈ (n.divisors.filter (fun e => b ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (b < f ∧ f ≤ e))),e := rfl
  let group := fun (n d : ℕ) =>
    n.divisors.filter (fun e => d ≤ e ∧ ∀ f ∈ blockStarts n, ¬ (d < f ∧ f ≤ e))
  by_cases same : a=b
  · have ieq : i=j := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with h | h
      · exact (start_increases h hj).ne same
      · exact (start_increases h hi).ne same.symm
    have next : i+1 < numBlocks n := by dsimp [j] at ieq; omega
    let d := (blockList n).getD (i+1) 0
    have sd : d ∈ blockStarts n := start_at next
    have ad : a < d := start_increases (Nat.lt_succ_self _) next
    have dn := Nat.le_of_dvd hn (Nat.mem_divisors.mp (startD sd)).1
    have missing : n ∉ (group n a) := by
      intro inc
      exact (Finset.mem_filter.mp inc).2.2 d sd ⟨ad,dn⟩
    have sub : insert n ((group n a)) ⊆ n.divisors := by
      apply Finset.insert_subset
      · exact Nat.mem_divisors.mpr ⟨dvd_rfl,hn.ne'⟩
      · exact group_sub _ _
    have les := Finset.sum_le_sum_of_subset (f:=fun e : ℕ => e) sub
    rw [Finset.sum_insert missing, ← sa] at les
    rw [← same] at eq'
    omega
  · have dis := groups_disjoint (start_at hi) (start_at hj) same
    have sub : (group n a) ∪ (group n b) ⊆ n.divisors :=
      Finset.union_subset (group_sub _ _) (group_sub _ _)
    have les := Finset.sum_le_sum_of_subset (f:=fun e : ℕ => e) sub
    rw [Finset.sum_union dis, ← sa, ← sb] at les
    omega

lemma left_part {n v : ℕ} (hp : hasPart n v) :
    ∃ i, i < numBlocks n ∧ i ≤ numBlocks n-1-i ∧ part n i=v := by
  obtain ⟨i,hi,eq⟩ := hp
  by_cases le : i ≤ numBlocks n-1-i
  · exact ⟨i,hi,le,eq⟩
  let j := numBlocks n-1-i
  have rev : numBlocks n-1-j=i := by dsimp [j]; omega
  refine ⟨j,by dsimp [j]; omega,by rw [rev]; dsimp [j]; omega,?_⟩
  unfold part at eq ⊢
  rw [rev,Nat.add_comm]
  exact eq

lemma posRow {n y : ℕ} (h : hasPart n y) : 0 < n := by
  obtain ⟨i,hi,_⟩ := h
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (blockStarts n).card from Nat.zero_lt_of_lt hi)
  exact Nat.pos_of_ne_zero (Nat.mem_divisors.mp (startD hd)).2

lemma mersenneIndex {a k : ℕ} (h : 2 ^ (a + 1) - 1 ∣ 2 ^ (k + 1) - 1) :
    a + 1 ∣ k + 1 := by
  have h0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.pow_sub_one_mod_pow_sub_one] at h0
  apply Nat.dvd_of_mod_eq_zero
  by_contra he
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ (k + 1) % (a + 1) by omega)
  rw [pow_one] at hpow
  omega

/-- The second target can only have a smaller source at an exponent
indexed by a proper divisor. For prime k+1 this forces a=0. -/
lemma smallerRow {a m k : ℕ} (hm : Odd m) (h : 2 ^ a * m < 2 ^ k)
    (hp : hasPart (2 ^ a * m) (2 ^ (k + 1) - 1)) : a < k ∧ a + 1 ∣ k + 1 := by
  refine ⟨?_, mersenneIndex (mersenneDvd hm hp)⟩
  have := Nat.mul_le_mul_left (2 ^ a) (show 1 ≤ m from by obtain ⟨w,hw⟩ := hm; omega)
  rw [mul_one] at this
  by_contra! hle
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hle).not_gt (lt_of_le_of_lt this h)

/-- An even source would force a nontrivial odd divisor of a power of two. -/
lemma oddSource {n k : ℕ} (hp : hasPart n (2 ^ k)) : Odd n := by
  obtain ⟨a,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (posRow hp).ne'
  have hd := mersenneDvd hm hp
  have hh : Odd (2 ^ (a + 1) - 1 : ℕ) := by
    rw [Nat.odd_iff,pow_succ]
    have := Nat.pow_pos (n := a) (by decide : 0 < 2)
    omega
  have h1 := (hh.coprime_two_left.symm.pow_right k).eq_one_of_dvd hd
  rw [pow_succ] at h1
  have ha : a = 0 := by
    by_contra h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ a by omega)
    rw [pow_one] at this
    omega
  simpa [ha] using hm

lemma earlierOdd {n x : ℕ} (hx : 1 < x) (hn : Odd n) (hlt : n < 2 * x - 1)
    (hp : hasPart n x) : ∃ i, i < numBlocks n ∧ i ≤ numBlocks n - 1 - i ∧ 0 < i ∧ part n i = x := by
  obtain ⟨i,hi,hil,hi'⟩ := left_part hp
  refine ⟨i,hi,hil,?_,hi'⟩
  by_contra! h
  have iz : i = 0 := by omega
  subst i
  by_cases h1 : n = 1
  · subst n
    have := powerRowUnique (k := 0) (y := x) (by simpa using hp)
    simp at this
    omega
  have hpos := posRow hp
  rw [odd_outer_value (by omega) (by have := Nat.odd_iff.mp hn; omega)] at hi'
  omega

/-- Both end divisors are omitted by an interior block and its reflection. -/
lemma interiorSigma {n i : ℕ} (hn : 1 < n)
    (hi : i < numBlocks n) (hi' : i ≤ numBlocks n - 1 - i) (hi0 : 0 < i) :
    n + 1 + part n i ≤ ∑ d ∈ n.divisors, d := by
  have hr1 : (blockStarts n).filter (· ≤ 1) = {1} := by
    ext d
    simp only [mem_filter,mem_singleton]
    exact ⟨fun h => le_antisymm h.2 (Nat.pos_of_mem_divisors (startD h.1)),
      by rintro rfl; exact ⟨firstS (by omega),le_rfl⟩⟩
  have hrn : (blockStarts n).filter (· ≤ n) = blockStarts n :=
    filter_true_of_mem fun _ h => Nat.divisor_le (startD h)
  have h1 : 1 ∈ n.divisors := startD (firstS (by omega))
  have hn' : n ∈ n.divisors.erase 1 := mem_erase.mpr ⟨hn.ne',Nat.mem_divisors.mpr ⟨dvd_rfl,by omega⟩⟩
  let T := (n.divisors.erase 1).erase n
  have hS (j : ℕ) (hj : j < numBlocks n) (h0 : 0 < j) (h1' : j + 1 < numBlocks n) :
      blockSumAt n j ≤ ∑ d ∈ T, d := by
    rw [blockRank hj]
    apply sum_le_sum_of_subset
    intro d hd
    obtain ⟨hd,hr⟩ := mem_filter.mp hd
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hd⟩⟩
    · intro he
      subst d
      rw [hrn] at hr
      unfold numBlocks at h1'
      omega
    · intro he
      subst d
      rw [hr1,card_singleton] at hr
      omega
  have hs1 := hS i hi hi0 (by omega)
  have hs2 := hS (numBlocks n - 1 - i) (by omega) (by omega) (by omega)
  have hsn : (∑ d ∈ T, d) + n = ∑ d ∈ n.divisors.erase 1, d := sum_erase_add _ _ hn'
  have hso : (∑ d ∈ n.divisors.erase 1, d) + 1 = ∑ d ∈ n.divisors, d := sum_erase_add _ _ h1
  unfold part
  omega

lemma mersenneOdd {k : ℕ} : Odd (2 ^ (k + 1) - 1 : ℕ) := by
  rw [Nat.odd_iff, pow_succ]
  have := Nat.pow_pos (n := k) (by decide : 0 < 2)
  omega

lemma mersenneRow {k : ℕ} (hk : 0 < k) : hasPart (2 ^ (k + 1) - 1) (2 ^ k) := by
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rw [pow_succ]
  have h := odd_outer (n := 2 ^ k * 2 - 1) (by omega) (by omega)
  rwa [show (2 ^ k * 2 - 1 + 1)/2 = 2 ^ k by omega] at h

lemma blockConstraint {n y a m : ℕ} (hn : n = 2 ^ a * m) (hm : Odd m) (hy : hasPart n y) :
    2 ^ (a + 1) - 1 ∣ y := by
  subst n
  exact mersenneDvd hm hy

/-- At unbounded exponents, exclude earlier odd interior parts and the
    earlier even Mersenne competitors indexed by nontrivial proper divisors. -/
def H1 : Prop := ∀ B : ℕ, ∃ k : ℕ, B < k ∧
  (∀ n : ℕ, Odd n → ∀ i : ℕ, i < numBlocks n → i ≤ numBlocks n - 1 - i → 0 < i →
    ((n < 2 ^ (k + 1) - 1 → n + 1 + 2 ^ k ≤ ∑ d ∈ n.divisors, d →
      part n i ≠ 2 ^ k) ∧
     (n < 2 ^ k → n + 1 + (2 ^ (k + 1) - 1) ≤ ∑ d ∈ n.divisors, d →
      part n i ≠ 2 ^ (k + 1) - 1))) ∧
  (∀ a m : ℕ, 0 < a → a < k → a + 1 ∣ k + 1 → Odd m →
    2 ^ a * m < 2 ^ k → ¬ hasPart (2 ^ a * m) (2 ^ (k + 1) - 1))

/-- An earlier occurrence for each ordered sparse candidate with both
    divisibility constraints. The parameters m and t are the odd parts. -/
def H2 : Prop := ∀ x y a b m t : ℕ,
  1 < x → x ≤ y → y < 2*x → 2 ≤ numBlocks x → 2 ≤ numBlocks y →
  2*x ≤ ∑ d ∈ x.divisors, d →
  Odd m → Odd t → x = 2 ^ a * m → y = 2 ^ b * t →
  2 ^ (a + 1) - 1 ∣ t → 2 ^ (b + 1) - 1 ∣ m →
  hasPart x y → hasPart y x →
  (∃ r < y, hasPart r x) ∨ (∃ r < x, hasPart r y)

/-- The two least-index requirements follow from the restricted exclusions. -/
lemma checkedCycle (h1 : H1) (B : ℕ) :
    ∃ k > B, IsLeast {n : ℕ | hasPart n (2 ^ k)} (2 ^ (k + 1) - 1) ∧
      IsLeast {n : ℕ | hasPart n (2 ^ (k + 1) - 1)} (2 ^ k) := by
  obtain ⟨k,hk,ho,he⟩ := h1 B
  have hk' : 0 < k := by omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hk'
  rw [pow_one] at hpow
  have hm : 2 ^ (k + 1) - 1 = 2 * 2 ^ k - 1 := by rw [pow_succ']
  have hi : ∀ n y, Odd n → 1 < y → n < 2 * y - 1 → hasPart n y →
      ∃ i, i < numBlocks n ∧ i ≤ numBlocks n - 1 - i ∧ 0 < i ∧
      n + 1 + y ≤ ∑ d ∈ n.divisors, d ∧ part n i = y := by
    intro n y hn hy hlt hp
    obtain ⟨i,hii,hil,hip,hp'⟩ := earlierOdd hy hn hlt hp
    have hn' : 1 < n := by
      have hpos := posRow hp
      by_contra! hle
      have hne : n = 1 := by omega
      subst n
      have hw := powerRowUnique (k := 0) (y := y) (by simpa using hp)
      simp at hw
      omega
    exact ⟨i,hii,hil,hip,hp' ▸ interiorSigma hn' hii hil hip,hp'⟩
  refine ⟨k,hk,⟨mersenneRow hk',?_⟩,⟨powerRow k,?_⟩⟩
  · intro n hp
    change hasPart n (2 ^ k) at hp
    by_contra! hlt
    have hn := oddSource hp
    obtain ⟨i,hii,hil,hip,hs,hp'⟩ := hi n _ hn (by omega) (by omega) hp
    exact (ho n hn i hii hil hip).1 hlt hs hp'
  · intro n hp
    change hasPart n (2 ^ (k + 1) - 1) at hp
    by_contra! hlt
    by_cases hn : Odd n
    · obtain ⟨i,hii,hil,hip,hs,hp'⟩ := hi n _ hn (by omega) (by omega) hp
      exact (ho n hn i hii hil hip).2 hlt hs hp'
    obtain ⟨a,m,hm',rfl⟩ := Nat.exists_eq_two_pow_mul_odd (posRow hp).ne'
    obtain ⟨ha,hd⟩ := smallerRow hm' hlt hp
    have ha' : 0 < a := Nat.pos_of_ne_zero (fun hz => hn (by simpa [hz] using hm'))
    exact he a m ha' ha hd hm' hlt hp

lemma unboundedCycles (h1 : H1) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧
      IsLeast {n : ℕ | hasPart n p.1} p.2 ∧ IsLeast {n : ℕ | hasPart n p.2} p.1}.Infinite := by
  intro hf
  obtain ⟨B,hB⟩ := (hf.image Prod.fst).bddAbove
  obtain ⟨k,hk,h1',h2'⟩ := checkedCycle h1 B
  have hpow := Nat.lt_two_pow_self (n := k)
  have hm : 2 ^ (k + 1) - 1 = 2 * 2 ^ k - 1 := by rw [pow_succ']
  have hlim : 2 ^ k ≤ B := by
    apply hB
    refine ⟨(2 ^ k,2 ^ (k + 1) - 1), ?_, rfl⟩
    exact ⟨by change 1 ≤ 2 ^ k; omega,by change 1 ≤ 2 ^ (k + 1) - 1; omega,
      by change 2 ^ k ≠ 2 ^ (k + 1) - 1; omega,h1',h2'⟩
  omega

lemma classify (h2 : H2) {x y : ℕ} (hx : 1 ≤ x) (xy : x ≤ y)
    (hyx : IsLeast {n : ℕ | hasPart n x} y) (hxy : IsLeast {n : ℕ | hasPart n y} x) :
    ∃ k : ℕ, x = 2 ^ k ∧ y = 2 ^ (k + 1) - 1 := by
  by_cases hp : ∃ k : ℕ, x = 2 ^ k
  · obtain ⟨k,rfl⟩ := hp
    exact ⟨k,rfl,powerRowUnique hxy.1⟩
  push Not at hp
  have h1 : 1 < x := by have := hp 0; simp at this; omega
  have hb := least_bound hx hyx
  have hsx : 2 ≤ numBlocks x := by
    have hpos : 0 < numBlocks x := by obtain ⟨i,hi,_⟩ := hxy.1; omega
    by_contra! hsmall
    have hsing : numBlocks x = 1 := by omega
    have := one_block_value (by omega : x ≠ 0) hsing hxy.1
    have := dense_sigma (by omega : x ≠ 0) hsing hp
    omega
  have hsy : 2 ≤ numBlocks y := by
    have hpos : 0 < numBlocks y := by obtain ⟨i,hi,_⟩ := hyx.1; omega
    by_contra! hsmall
    have hsing : numBlocks y = 1 := by omega
    have := one_block_value (by omega : y ≠ 0) hsing hyx.1
    have := pair_sigma (by omega : y ≠ 0) (one_dvd y) (by omega)
    omega
  obtain ⟨a,m,hm,hxm⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x ≠ 0)
  obtain ⟨b,t,ht,hyt⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : y ≠ 0)
  have hdiv (u v r s w t : ℕ) (hs : Odd s) (hu : u = 2 ^ r * s)
      (hv : v = 2 ^ w * t) (h : hasPart u v) : 2 ^ (r+1) - 1 ∣ t := by
    have hv' := blockConstraint hu hs h
    rw [hv] at hv'
    exact (mersenneOdd (k := r)).coprime_two_left.symm.pow_right w |>.dvd_of_dvd_mul_left hv'
  have hmt := hdiv x y a m b t hm hxm hyt hxy.1
  have htm := hdiv y x b t a m ht hyt hxm hyx.1
  rcases h2 x y a b m t h1 xy hb hsx hsy (sparse_sigma hx hsx hxy.1 xy)
    hm ht hxm hyt hmt htm hxy.1 hyx.1 with ⟨r,hr,hp'⟩ | ⟨r,hr,hp'⟩
  · exact False.elim (hr.not_ge (hyx.2 hp'))
  · exact False.elim (hr.not_ge (hxy.2 hp'))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351903_c2.main := by
  intro h1 h2
  refine ⟨unboundedCycles h1,?_⟩
  intro x y hx hy hyx hxy
  rcases le_total x y with h | h
  · obtain ⟨k,hk⟩ := classify h2 hx h hyx hxy
    exact ⟨k,Or.inl hk⟩
  · obtain ⟨k,hk⟩ := classify h2 hy h hxy hyx
    exact ⟨k,Or.inr hk⟩

end OMA.R_oeis_a351903_c2_R1


