import OMAStatements.S_mo_309877

/-!
# A first-return sieve for all exponents at once

A maximal whole-period prefix is the only possible rightmost copy for a
given start and period. The dyadic prefix returns identify the least period
without iterating over exponents or assuming a bound on the number of runs.
-/

open OMA.S_mo_309877

namespace ReturnSieve

variable {α : Type} {w : ℕ → α} {n i j L p q d e : ℕ} {T : Index}

/-- A length maximum, allowing no positive match. -/
lemma maxLength (P : ℕ → Prop) (N : ℕ) (bound : ∀ t, P t → t ≤ N)
    (down : ∀ t u, t ≤ u → P u → P t) :
    ∃ b, ∀ t, 0 < t → (t ≤ b ↔ P t) := by
  classical
  let A := fun u => u = 0 ∨ P u
  let b := Nat.findGreatest A N
  have hb : A b := Nat.findGreatest_spec (Nat.zero_le N) (Or.inl rfl : A 0)
  refine ⟨b, fun t ht => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact down t b h (hb.resolve_left (by omega))
  · exact Nat.le_findGreatest (bound t h) (Or.inr h : A t)

lemma shorten {u t : ℕ} (ht : t ≤ u) (h : MatchAt w n i d u) :
    MatchAt w n i d t :=
  ⟨Nat.le_trans (Nat.add_le_add_left ht _) h.1,
    fun a ha => h.2 a (lt_of_lt_of_le ha ht)⟩

/-- The three query specifications are jointly realizable on every text. -/
lemma indexed (w : ℕ → α) (n : ℕ) : ∃ T, Valid w n T := by
  classical
  let A := fun i e d => 0 < d ∧ MatchAt w n i d (2^(e+1))
  let g := fun i e => if h : ∃ d, A i e d then Nat.find h else 0
  have ext : ∀ i d, ∃ b, ∀ t, 0 < t → (t ≤ b ↔ MatchAt w n i d t) := by
    intro i d
    exact maxLength _ n (fun t h => by have := h.1; omega)
      (fun _ _ h => shorten h)
  have occ : ∀ i, ∃ b, ∀ t, 0 < t →
      (t ≤ b ↔ ∃ d, 0 < d ∧ MatchAt w n i d t) := by
    intro i
    apply maxLength _ n
    · rintro t ⟨d, _, h⟩
      have := h.1
      omega
    · rintro t u h ⟨d, hd, h'⟩
      exact ⟨d, hd, shorten h h'⟩
  let X : Index := ⟨g, fun i d => (ext i d).choose, fun i => (occ i).choose⟩
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro i e
    change 0 < g i e → MatchAt w n i (g i e) _
    unfold g
    split
    · rename_i h
      exact fun _ => (Nat.find_spec h).2
    · intro h
      omega
  · intro i e d hd hm
    have he : ∃ d, A i e d := ⟨d,hd,hm⟩
    change 0 < g i e ∧ g i e ≤ d
    unfold g
    rw [dif_pos he]
    exact ⟨(Nat.find_spec he).1, Nat.find_min' he ⟨hd,hm⟩⟩
  · exact fun i d => (ext i d).choose_spec
  · intro i t ht
    exact (not_le.symm.trans (not_congr ((occ i).choose_spec t ht)))

/-- Euclidean subtraction with enough room on at least one side. -/
lemma subtract (hp : Period w i L p) (hq : Period w i L q) (hle : p ≤ q)
    (room : p + q ≤ L) : Period w i L (q - p) := by
  intro a ha
  by_cases h : a + q < L
  · have hp' := hp (a + (q-p)) (by omega)
    rw [show a + (q-p) + p = a + q by omega] at hp'
    exact (hq a h).trans hp'.symm
  · have hp' := hp (a-p) (by omega)
    have hq' := hq (a-p) (by omega)
    rw [show a-p+p = a by omega] at hp'
    rw [show a-p+q = a+(q-p) by omega] at hq'
    exact hp'.symm.trans hq'

def Least (w : ℕ → α) (i L p : ℕ) : Prop :=
  0 < p ∧ Period w i L p ∧ ∀ q, 0 < q → Period w i L q → p ≤ q

lemma divides (hp : Least w i L p) (hq : 0 < q) (per : Period w i L q)
    (room : p + q ≤ L) : p ∣ q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    have pos := hp.1
    have le := hp.2.2 q hq per
    by_cases eq : p = q
    · exact eq ▸ Nat.dvd_refl p
    have hd := ih (q-p) (by omega) (by omega) (subtract hp.2.1 per le room) (by omega)
    simpa only [Nat.sub_add_cancel le] using Nat.dvd_add hd (Nat.dvd_refl p)

lemma primitive (h : Power w n i L) :
    ∃ p, Least w i L p ∧ p ∣ L ∧ 3*p ≤ L := by
  classical
  obtain ⟨_, d, hd, hdL, hd3, hper⟩ := h
  have he : ∃ p, 0 < p ∧ Period w i L p := ⟨d, hd, hper⟩
  let p := Nat.find he
  have hp : Least w i L p :=
    ⟨(Nat.find_spec he).1, (Nat.find_spec he).2,
      fun _ ha hb => Nat.find_min' he ⟨ha,hb⟩⟩
  have := hp.2.2 d hd hper
  exact ⟨p, hp, Nat.dvd_trans (divides hp hd hper (by omega)) hdL, by omega⟩

/-- A shift agreeing on a complete period propagates to the right. -/
lemma propagate (hp : 0 < p) (per : Period w i L p) (h : Same w i (i+q) p) :
    Period w i L q := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro ha
    by_cases small : a < p
    · simpa only [Nat.add_assoc, Nat.add_comm q a] using h a small
    have h₁ := per (a-p) (by omega)
    have h₂ := per (a-p+q) (by omega)
    rw [show a-p+p = a by omega] at h₁
    rw [show a-p+q+p = a+q by omega] at h₂
    exact h₁.symm.trans ((ih (a-p) (by omega) (by omega)).trans h₂)

lemma periodMatch (bound : i + L ≤ n) (per : Period w i L d)
    {t : ℕ} (ht : d + t ≤ L) : MatchAt w n i d t := by
  refine ⟨by omega, ?_⟩
  intro a ha
  rw [show i+d+a = i+(a+d) by omega]
  exact per a (by omega)

lemma recover (v : Valid w n T) (bound : i + L ≤ n)
    (hp : Least w i L p) (h3 : 3*p ≤ L)
    (lo : 2^e ≤ p) (hi : p < 2^(e+1)) : T.gap i e = p := by
  have room : p + 2^(e+1) ≤ L := by rw [pow_succ]; omega
  obtain ⟨pos, le⟩ := v.first i e p hp.1 (periodMatch bound hp.2.1 room)
  have same := (v.hit i e pos).2
  exact le_antisymm le (hp.2.2 _ pos
    (propagate hp.1 hp.2.1 (fun a ha => same a (by omega))))
end ReturnSieve

open OMA.S_mo_309877

namespace ReturnSieve

variable {α : Type} {w : ℕ → α} {n i j r c t d e : ℕ} {S : SuffixData}

lemma seenHit (key : ℕ → ℕ) (hr : r ≤ n) (h : seen key n r c < n) :
    n-r ≤ seen key n r c ∧ c = key (seen key n r c) := by
  induction r with
  | zero => rw [seen] at h; omega
  | succ r ih =>
    rw [seen] at h ⊢
    split
    · rename_i eq
      exact ⟨le_rfl,eq⟩
    · rename_i ne
      rw [if_neg ne] at h
      obtain ⟨le, eq⟩ := ih (by omega) h
      exact ⟨by omega,eq⟩

lemma seenMin (key : ℕ → ℕ) (hr : r ≤ n) (lo : n-r ≤ j) (hi : j < n)
    (eq : c = key j) : seen key n r c ≤ j := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [seen]
    split
    · exact lo
    · rename_i ne
      have hn : n-(r+1) ≠ j := by intro h; rw [h] at ne; contradiction
      exact ih (by omega) (by omega)

lemma gapHit (s : OrderedData w n S) (h : 0 < firstGap (S.key e) n i) :
    MatchAt w n i (firstGap (S.key e) n i) (2^(e+1)) := by
  unfold firstGap at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i lt
    rw [if_pos lt]
    exact (s.names _ _ e (by omega) lt).mp
      (seenHit (S.key e) (by omega) lt).2
  · omega

lemma gapMin (s : OrderedData w n S) (hd : 0 < d)
    (hm : MatchAt w n i d (2^(e+1))) :
    0 < firstGap (S.key e) n i ∧ firstGap (S.key e) n i ≤ d := by
  have pos : 0 < (2:ℕ)^(e+1) := Nat.pow_pos (by decide)
  have := hm.1
  have hj : i+d < n := by omega
  have eq := (s.names i (i+d) e (by omega) hj).mpr (by simpa using hm)
  have le := seenMin (r := n-(i+1)) (S.key e) (by omega) (by omega) hj eq
  have lt := lt_of_le_of_lt le hj
  have lower := (seenHit (S.key e) (by omega) lt).1
  unfold firstGap
  dsimp only
  rw [if_pos lt]
  omega

/-- A surviving suffix that shares a prefix forces a neighbour to
share it, by the suffix array interval property. -/
lemma neighbours (s : OrderedData w n S) (hi : i < n) (ht : 0 < t) :
    t ≤ max (S.lcp i (S.left i)) (S.lcp i (S.right i)) ↔
      ∃ d, 0 < d ∧ MatchAt w n i d t := by
  constructor
  · intro h
    rcases le_max_iff.mp h with a | a
    · have lt := s.leftPos i hi
      exact ⟨_,Nat.sub_pos_of_lt lt, (s.lengths i _ t lt ht).mp a⟩
    · have lt := s.rightPos i hi
      exact ⟨_,Nat.sub_pos_of_lt lt, (s.lengths i _ t lt ht).mp a⟩
  · rintro ⟨d,hd,h⟩
    have := h.1
    have hj : i+d < n := by omega
    have hl : t ≤ S.lcp i (i+d) :=
      (s.lengths i (i+d) t (by omega) ht).mpr (by simpa using h)
    rcases s.bracket i (i+d) (by omega) hj with ⟨lt,ord⟩ | ⟨lt,ord⟩
    · exact le_max_of_le_left (hl.trans (s.interval _ _ _ hi hj lt (Or.inl ord)))
    · exact le_max_of_le_right (hl.trans (s.interval _ _ _ hi hj lt (Or.inr ord)))

lemma prepareCorrect (s : OrderedData w n S) : Valid w n (prepare n S) := by
  refine ⟨fun _ _ => gapHit s, fun _ _ _ => gapMin s, ?_, ?_⟩
  · intro i d t ht
    change t ≤ S.lcp i (i+d) ↔ _
    by_cases hz : d = 0
    · subst d
      rw [Nat.add_zero, s.diagonal]
      constructor
      · intro h
        exact ⟨by omega, fun _ _ => rfl⟩
      · intro h
        have := h.1
        omega
    · simpa using s.lengths i (i+d) t (by omega) ht
  · intro i t ht
    change (if i < n then max (S.lcp i (S.left i)) (S.lcp i (S.right i)) else 0) < t ↔ _
    split
    · rename_i hi
      exact not_le.symm.trans (not_congr (neighbours s hi ht))
    · refine iff_of_true ht ?_
      rintro ⟨d, _, hm⟩
      have := hm.1
      omega

end ReturnSieve

open OMA.S_mo_309877

namespace ReturnSieve

variable {α : Type} {w : ℕ → α} {n i j L p q d e : ℕ} {T : Index}

lemma whole (v : Valid w n T) (bound : i + L ≤ n) (per : Period w i L p)
    (pos : 0 < p) (div : p ∣ L) (h3 : 3*p ≤ L) (last : LastCopy w n i L) :
    rounded p (T.lce i p) = L := by
  have lo : L - p ≤ T.lce i p :=
    (v.extend i p (L-p) (by omega)).2 (periodMatch bound per (by omega))
  have hi : T.lce i p < L := by
    by_contra! he
    exact last ⟨p, pos, (v.extend i p L (by omega)).1 he⟩
  have hdiv : p ∣ L - p := Nat.dvd_sub div (Nat.dvd_refl p)
  obtain ⟨k, hk⟩ := hdiv
  have he : T.lce i p / p = k := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]; omega
  unfold rounded
  rw [he]
  omega

lemma sound (v : Valid w n T) (h : cell n T (i,e) = some (j,L)) :
    i = j ∧ Power w n i L ∧ LastCopy w n i L ∧
      ∃ p, Least w i L p ∧ Nat.log 2 p = e := by
  let d := T.gap i e
  let t := T.lce i d
  change emit n i e d t (T.later i) = some (j,L) at h
  unfold emit at h
  dsimp only at h
  split at h
  · rename_i he
    obtain ⟨_, _, hd, lo, hi, h3, hb⟩ := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have hlen : rounded d t ≤ d + t :=
      Nat.add_le_add_left (Nat.mul_div_le t d) d
    have hm : MatchAt w n i d t := (v.extend i d t (by omega)).1 le_rfl
    have bound := hm.1
    have hfit : i + rounded d t ≤ n := by omega
    have per : Period w i (rounded d t) d := by
      intro a ha
      rw [show i + (a + d) = i + d + a by omega]
      exact hm.2 a (by omega)
    have div : d ∣ rounded d t := Nat.dvd_add (Nat.dvd_refl d) (Nat.dvd_mul_right _ _)
    refine ⟨rfl, ⟨hfit,d,hd,div,h3,per⟩, (v.last i _ (by omega)).1 hb,
      d, ⟨hd,per,?_⟩, Nat.log_eq_of_pow_le_of_lt_pow lo hi⟩
    intro q hq hper
    by_cases hqd : d ≤ q
    · exact hqd
    have room : q + 2^(e+1) ≤ rounded d t := by rw [pow_succ]; omega
    exact (v.first i e q hq (periodMatch hfit hper room)).2
  · contradiction

lemma obtainCell (v : Valid w n T) (h : Power w n i L) (hl : LastCopy w n i L) :
    ∃ e, (i,e) ∈ grid n ∧ cell n T (i,e) = some (i,L) := by
  obtain ⟨p, hp, div, h3⟩ := primitive h
  have pos := hp.1
  have bound := h.1
  let e := Nat.log 2 p
  have logle : e ≤ Nat.log 2 n := Nat.log_mono_right (by omega : p ≤ n)
  have lo : 2^e ≤ p := Nat.pow_log_le_self _ (by omega)
  have hi : p < 2^(e+1) := Nat.lt_pow_succ_log_self (by decide) p
  have first := recover v bound hp h3 lo hi
  have wholeLen := whole v bound hp.2.1 pos div h3 hl
  refine ⟨e, List.mem_product.mpr ⟨List.mem_range.mpr (by omega),
    List.mem_range.mpr (by omega)⟩, ?_⟩
  change emit n i e (T.gap i e) (T.lce i (T.gap i e)) (T.later i) = _
  rw [first]
  unfold emit
  dsimp only
  rw [wholeLen, if_pos ⟨by omega, logle, pos, lo, hi, h3, (v.last i L (by omega)).2 hl⟩]

lemma exactReport (v : Valid w n T) :
    (i,L) ∈ report n T ↔ Power w n i L ∧ LastCopy w n i L := by
  rw [report, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a,b⟩, _, h⟩
    obtain ⟨rfl, hpow, last, _⟩ := sound v h
    exact ⟨hpow, last⟩
  · rintro ⟨h,hl⟩
    obtain ⟨e,mem,ok⟩ := obtainCell v h hl
    exact ⟨(i,e),mem,ok⟩

lemma noDuplicates (v : Valid w n T) : (report n T).Nodup := by
  apply List.Nodup.filterMap _ (List.nodup_range.product List.nodup_range)
  rintro ⟨a,e⟩ ⟨b,f⟩ ⟨j,L⟩ ha hb
  obtain ⟨rfl, _, _, p, hp, hpe⟩ := sound v (Option.mem_def.mp ha)
  obtain ⟨rfl, _, _, q, hq, hqf⟩ := sound v (Option.mem_def.mp hb)
  have heq := le_antisymm (hp.2.2 q hq.1 hq.2.1) (hq.2.2 p hp.1 hp.2.1)
  subst q
  rw [← hpe, ← hqf]

end ReturnSieve

open OMA.S_mo_309877

namespace ReturnSieve

variable {α : Type} {w : ℕ → α} {n i j L : ℕ} {T : Index}

/-- Moving to the last occurrence preserves both period and exponent. -/
lemma representative (v : Valid w n T) (h : Power w n i L) :
    ∃! j, (j,L) ∈ report n T ∧ Same w i j L := by
  classical
  let A := fun j => j + L ≤ n ∧ Same w i j L
  have hi : A i := ⟨h.1, fun _ _ => rfl⟩
  let j := Nat.findGreatest A n
  have hj : A j := Nat.findGreatest_spec (by have := h.1; omega : i ≤ n) hi
  have maxj : ∀ k, A k → k ≤ j := fun k hk =>
    Nat.le_findGreatest (by have := hk.1; omega) hk
  have last : LastCopy w n j L := by
    rintro ⟨d, hd, hm⟩
    have le := maxj (j+d) ⟨hm.1, fun a ha => (hj.2 a ha).trans (hm.2 a ha)⟩
    omega
  obtain ⟨_,d,hd,div,h3,per⟩ := h
  have pow : Power w n j L := by
    refine ⟨hj.1,d,hd,div,h3,?_⟩
    intro a ha
    exact (hj.2 a (by omega)).symm.trans ((per a ha).trans (hj.2 (a+d) ha))
  refine ⟨j, ⟨(exactReport v).2 ⟨pow,last⟩, hj.2⟩, ?_⟩
  rintro k ⟨hk,eq⟩
  obtain ⟨hp,hl⟩ := (exactReport v).1 hk
  have hle := maxj k ⟨hp.1, eq⟩
  by_contra hne
  apply hl
  refine ⟨j-k, by omega, ?_⟩
  rw [MatchAt, Nat.add_sub_of_le hle]
  exact ⟨hj.1, fun a ha => (eq a ha).symm.trans (hj.2 a ha)⟩

lemma sizeGrid (n : ℕ) : (grid n).length = n * (Nat.log 2 n + 1) := by
  rw [grid, List.length_product, List.length_range, List.length_range]

lemma cost (n : ℕ) (T : Index) :
    (reads n T).length = 3 * (n * (Nat.log 2 n + 1)) := by
  rw [← sizeGrid, reads]
  induction grid n with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    change 3 + 3 * xs.length = 3 * (xs.length + 1)
    omega

end ReturnSieve

open ReturnSieve

theorem OMA.solution : type_of% @OMA.S_mo_309877.main := by
  intro α w n
  refine ⟨indexed w n, fun _ s => prepareCorrect s, ?_⟩
  intro T v
  refine ⟨cost n T, ?_, noDuplicates v, fun _ _ => exactReport v,
    fun _ _ h => representative v h⟩
  rw [← sizeGrid]
  exact List.length_filterMap_le _ _
