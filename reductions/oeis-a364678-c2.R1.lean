import OMAStatements.S_oeis_a364678_c2

-- Reduction oeis-a364678-c2.R1
-- Credit: @PythonProgrammer77

/-!
For every m, all possible witnesses lie below an explicit O(m log m)
bound. We test a witness with subsets of just two sizes and primes at
most m+1. See finiteSearch.

Take the least n for which an admissible m-set fits in (0,n), ignoring
coprimality. Its endpoints force n even, and the unrestricted maximum
is m at both n and n+1. A failure at both lengths requires a prime ≥ 5
dividing each of the consecutive integers n and n+1. The two remaining
finite searches per m distinguish the obstructions at n+1.
-/

namespace OMA.R_oeis_a364678_c2_R1

open Finset OMA.S_oeis_a364678_c2

lemma largePrime {S : Finset ℕ} {p : ℕ} (hp : S.card < p) :
    ∃ r < p, ∀ x ∈ S, x % p ≠ r := by
  have h : (S.image (fun x => x % p)).card < (Iio p).card := by
    rw [Nat.card_Iio]
    exact lt_of_le_of_lt card_image_le hp
  obtain ⟨r, hr, hnot⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨r, mem_Iio.mp hr, fun x hx he => hnot (mem_image.mpr ⟨x,hx,he⟩)⟩

lemma bounded (n : ℕ) : BddAbove {k : ℕ | ∃ S : Finset ℕ, S ⊆ Ioo 0 n ∧
    (∀ x ∈ S, Nat.Coprime x n) ∧ Admissible S ∧ S.card = k} := by
  refine ⟨(Ioo 0 n).card, ?_⟩
  rintro k ⟨S,h,_,_,rfl⟩
  exact card_le_card h

lemma achieve (n : ℕ) : ∃ S : Finset ℕ, S ⊆ Ioo 0 n ∧
    (∀ x ∈ S, Nat.Coprime x n) ∧ Admissible S ∧ S.card = a n := by
  apply Nat.sSup_mem _ (bounded n)
  refine ⟨0, ∅, empty_subset _, by simp, ?_, rfl⟩
  intro p hp
  exact ⟨0,hp.pos,by simp⟩

lemma pack {n : ℕ} {S : Finset ℕ} (hs : S ⊆ Ioo 0 n)
    (hc : ∀ x ∈ S, Nat.Coprime x n) (ha : Admissible S) : S.card ≤ a n :=
  le_csSup (bounded n) ⟨S,hs,hc,ha,rfl⟩

/- Primes beyond m+1 miss 0 modulo every small prime. For larger
moduli, mere cardinality suffices. -/
lemma cap {n m : ℕ} (hn : 1 ≤ n) (h : a n = m) :
    (n.primesLE \ ((m+1).primesLE ∪ n.primeFactors)).card ≤ m := by
  by_contra! ht
  obtain ⟨S, hs, hcard⟩ := exists_subset_card_eq (Nat.succ_le_of_lt ht)
  have spec : ∀ x ∈ S, x.Prime ∧ m+1 < x ∧ x < n ∧ ¬ x ∣ n := by
    intro x hx
    have hx' := hs hx
    simp only [mem_sdiff,Nat.mem_primesLE,mem_union,Nat.mem_primeFactors] at hx'
    obtain ⟨⟨hle,hp⟩, hh⟩ := hx'
    have nd : ¬ x ∣ n := fun hd => hh (.inr ⟨hp,hd,by omega⟩)
    exact ⟨hp,lt_of_not_ge (fun hm => hh (.inl ⟨hm,hp⟩)),
      lt_of_le_of_ne hle (fun he => nd (dvd_of_eq he)),nd⟩
  have ha : Admissible S := by
    intro p hp
    rcases lt_or_ge (m+1) p with hgt | hle
    · exact largePrime (by omega)
    refine ⟨0,hp.pos,?_⟩
    intro x hx he
    have hpx := ((spec x hx).1.dvd_iff_eq hp.ne_one).mp (Nat.dvd_of_mod_eq_zero he)
    have := (spec x hx).2.1
    omega
  have hi : S ⊆ Ioo 0 n := fun x hx =>
    mem_Ioo.mpr ⟨(spec x hx).1.pos,(spec x hx).2.2.1⟩
  have hc : ∀ x ∈ S, Nat.Coprime x n := fun x hx =>
    (spec x hx).1.coprime_iff_not_dvd.mpr (spec x hx).2.2.2
  have := pack hi hc ha
  omega

lemma count {n m : ℕ} (hn : 1 ≤ n) (h : a n = m) :
    n.primeCounting ≤ 2*m+1+n.primeFactors.card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hpr : (m+1).primesLE ⊆ Ioc 0 (m+1) := fun x hx =>
    mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp hx).2.pos,(Nat.mem_primesLE.mp hx).1⟩
  have hb := card_le_card hpr
  rw [Nat.card_Ioc, Nat.sub_zero] at hb
  exact le_trans card_le_card_sdiff_add_card <|
    le_trans (Nat.add_le_add (cap hn h) (card_union_le _ _)) (by omega)

open Real

lemma factors (n : ℕ) (hn : 1 ≤ n) :
    (n.primeFactors.card : ℝ) * log 2 ≤ log n := by
  have h : 2^n.primeFactors.card ≤ n := by
    calc
      _ = ∏ _p ∈ n.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod' fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hc : (2:ℝ)^n.primeFactors.card ≤ n := by exact_mod_cast h
  simpa only [log_pow] using log_le_log (by positivity) hc

lemma logSq {x : ℝ} (hx : 1 ≤ x) : log x ^ 2 ≤ x/8 + 10 := by
  have hx' : 0 < x := by linarith
  have hs : 0 < √x := sqrt_pos.mpr hx'
  have h := log_le_sub_one_of_pos (show 0 < √x / 8 by positivity)
  rw [log_div hs.ne' (by norm_num), log_sqrt hx'.le,
    show (8:ℝ) = 2^3 by norm_num, log_pow] at h
  norm_num at h
  have hh : log x ≤ √x/4 + 11/5 := by linarith [log_two_lt_d9]
  have hsq := pow_le_pow_left₀ (log_nonneg hx) hh 2
  nlinarith only [hsq, sq_sqrt hx'.le, sq_nonneg (√x / 4 - 11/5)]

lemma scaleLog {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * log x ≤ y * log y + x := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hy.ne'] at hh
  linarith

lemma cutoff (n m : ℕ) (hn : 2 ≤ n) (h : a n = m) :
    (n:ℝ) ≤ 8*(m+2:ℝ)*log (8*(m+2:ℝ)) + 60 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hl : 0 < log n := log_pos (by linarith)
  have hpi := (div_le_iff₀ hl).mp (Chebyshev.pi_ge n)
  have hlog : log (n+1:ℝ) ≤ 2*log n := by
    have hh := log_le_log (show (0:ℝ) < n+1 by positivity)
      (show (n+1:ℝ) ≤ (n:ℝ)^2 by nlinarith)
    simpa using hh
  have hc : (n.primeCounting:ℝ) ≤ 2*(m:ℝ)+1+n.primeFactors.card := by
    exact_mod_cast count (by omega) h
  have hf : (n.primeFactors.card:ℝ) ≤ 3/2*log n := by
    have hh := factors n (by omega)
    nlinarith [mul_nonneg (show (0:ℝ) ≤ n.primeFactors.card by positivity)
      (show 0 ≤ log 2 - 2/3 by linarith [log_two_gt_d9])]
  have hsq := logSq (show (1:ℝ) ≤ n by linarith)
  have hc' : (n.primeCounting:ℝ)*log n ≤ (2*(m:ℝ)+1+3/2*log n)*log n := by
    exact mul_le_mul_of_nonneg_right (by linarith) hl.le
  have hnlog := mul_le_mul_of_nonneg_left
    (show 11/16 ≤ log 2 by linarith [log_two_gt_d9]) hp.le
  have hb : (n:ℝ) ≤ 4*(m+2:ℝ)*log n + 30 := by
    linarith only [hpi,hlog,hsq,hc',hnlog,hl]
  have hs := scaleLog hp (show 0 < 8*(m+2:ℝ) by positivity)
  linarith

lemma natCut {n m : ℕ} (hn : 2 ≤ n) (h : a n ≤ m) :
    n ≤ 8*(m+2)*(Nat.log 2 (8*(m+2)) + 1)+60 := by
  have hs : (a n:ℝ) ≤ m := by exact_mod_cast h
  have hs' : (8*(a n+2):ℝ) ≤ 8*(m+2:ℝ) := by linarith
  let k := Nat.log 2 (8*(m+2))+1
  have hh : (8*(m+2):ℝ) ≤ 2^k := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (8*(m+2))).le
  have hl : log (8*(a n+2):ℝ) ≤ (k:ℝ) := by
    have ht := log_le_log (by positivity) (hs'.trans hh)
    rw [log_pow] at ht
    exact ht.trans (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9]))
  have he : (n:ℝ) ≤ 8*(m+2:ℝ)*k+60 := by
    apply (cutoff n (a n) hn rfl).trans
    gcongr
    all_goals first | exact hl | exact hs | apply log_nonneg; linarith
  exact_mod_cast he

lemma subAdm {S T : Finset ℕ} (ha : Admissible S) (ht : T ⊆ S) : Admissible T := by
  intro p hp
  obtain ⟨r,hr,h⟩ := ha p hp
  exact ⟨r,hr,fun x hx => h x (ht hx)⟩

lemma down {S : Finset ℕ} (hpos : ∀ x ∈ S, 0 < x) (ha : Admissible S) :
    Admissible (S.image (fun x => x-1)) ∧ (S.image (fun x => x-1)).card = S.card := by
  constructor
  · intro p hp
    obtain ⟨r,hr,h⟩ := ha p hp
    refine ⟨(r+p-1)%p, Nat.mod_lt _ hp.pos, ?_⟩
    intro y hy he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have ht := congrArg (fun v => (v+1)%p) he
    change ((x-1)%p+1)%p = ((r+p-1)%p+1)%p at ht
    rw [Nat.mod_add_mod,Nat.mod_add_mod,Nat.sub_add_cancel (hpos x hx),
      Nat.sub_add_cancel (by have := hp.pos; omega), Nat.add_mod_right, Nat.mod_eq_of_lt hr] at ht
    exact h x hx ht
  · apply card_image_of_injOn
    intro x hx y hy he
    have := hpos x hx
    have := hpos y hy
    change x-1 = y-1 at he
    omega

lemma up {S : Finset ℕ} (ha : Admissible S) :
    Admissible (S.image (fun x => x+1)) ∧ (S.image (fun x => x+1)).card = S.card := by
  constructor
  · intro p hp
    obtain ⟨r,hr,h⟩ := ha p hp
    refine ⟨(r+1)%p,Nat.mod_lt _ hp.pos,?_⟩
    intro y hy he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have ht := congrArg (fun v => (v+(p-1))%p) he
    change ((x+1)%p+(p-1))%p = ((r+1)%p+(p-1))%p at ht
    rw [Nat.mod_add_mod,Nat.mod_add_mod,add_assoc,add_assoc,
      show 1+(p-1)=p by have := hp.pos; omega,
      Nat.add_mod_right,Nat.add_mod_right,Nat.mod_eq_of_lt hr] at ht
    exact h x hx ht
  · exact card_image_of_injective _ (fun x y h => Nat.add_right_cancel h)

lemma endpoints {n m : ℕ} {S : Finset ℕ} (hs : S ⊆ Ioo 0 n)
    (ha : Admissible S) (hc : m ≤ S.card)
    (hmin : ∀ T : Finset ℕ, T ⊆ Ioo 0 (n-1) → Admissible T → T.card < m) :
    1 ∈ S ∧ n-1 ∈ S ∧ n % 2 = 0 ∧ S.card = m ∧
      (∀ T : Finset ℕ, T ⊆ Ioo 0 n → Admissible T → T.card ≤ m) := by
  have h1 : 1 ∈ S := by
    by_contra h
    have hd := down (fun x hx => (mem_Ioo.mp (hs hx)).1) ha
    have ht : S.image (fun x => x-1) ⊆ Ioo 0 (n-1) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have he : x ≠ 1 := fun he => h (he ▸ hx)
      have := mem_Ioo.mp (hs hx)
      apply mem_Ioo.mpr
      omega
    have := hmin _ ht hd.1
    omega
  have hn : n-1 ∈ S := by
    by_contra h
    apply (hmin S _ ha).not_ge hc
    intro x hx
    have he : x ≠ n-1 := fun he => h (he ▸ hx)
    have := mem_Ioo.mp (hs hx)
    apply mem_Ioo.mpr
    omega
  have hev : n % 2 = 0 := by
    obtain ⟨r,hr,h⟩ := ha 2 Nat.prime_two
    have := h 1 h1
    have := h (n-1) hn
    have := mem_Ioo.mp (hs h1)
    omega
  have hub : ∀ T : Finset ℕ, T ⊆ Ioo 0 n → Admissible T → T.card ≤ m := by
    intro T ht hat
    have hh : T.erase (n-1) ⊆ Ioo 0 (n-1) := by
      intro x hx
      obtain ⟨he,hx⟩ := mem_erase.mp hx
      have := mem_Ioo.mp (ht hx)
      apply mem_Ioo.mpr
      omega
    have := hmin _ hh (subAdm hat (erase_subset _ _))
    have := card_le_card (show T ⊆ insert (n-1) (T.erase (n-1)) by
      intro x hx
      simp only [mem_insert,mem_erase]
      by_cases e : x=n-1 <;> simp [e,hx])
    have := card_insert_le (n-1) (T.erase (n-1))
    omega
  exact ⟨h1,hn,hev,le_antisymm (hub _ hs ha) hc,hub⟩

lemma nextBound {n m : ℕ} (h : n % 2 = 0)
    (hub : ∀ T : Finset ℕ, T ⊆ Ioo 0 n → Admissible T → T.card ≤ m) : a (n+1) ≤ m := by
  obtain ⟨T,ht,_,ha,hc⟩ := achieve (n+1)
  rw [← hc]
  by_cases hlast : n ∈ T
  · have ho : 1 ∉ T := by
      intro h1
      obtain ⟨r,hr,hmiss⟩ := ha 2 Nat.prime_two
      have := hmiss 1 h1
      have := hmiss n hlast
      omega
    obtain ⟨had,hcard⟩ := down (fun x hx => (mem_Ioo.mp (ht hx)).1) ha
    rw [← hcard]
    apply hub _ _ had
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have : x ≠ 1 := fun e => ho (e ▸ hx)
    have := mem_Ioo.mp (ht hx)
    apply mem_Ioo.mpr
    omega
  · apply hub T _ ha
    intro x hx
    have : x ≠ n := fun e => hlast (e ▸ hx)
    have := mem_Ioo.mp (ht hx)
    apply mem_Ioo.mpr
    omega

lemma misses {N m : ℕ} {S : Finset ℕ} (hs : S ⊆ Ioo 0 N) (ha : Admissible S)
    (hc : S.card = m) (hb : a N < m) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ ∃ x ∈ S, p ∣ x := by
  by_contra! h
  have cop : ∀ x ∈ S, x.Coprime N := by
    intro x hx
    by_contra he
    obtain ⟨p,hp,hx',hn⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
    exact h p hp hn x hx hx'
  have := pack hs cop ha
  omega

lemma obstruction {n m : ℕ} {S : Finset ℕ} (hs : S ⊆ Ioo 0 n) (ha : Admissible S)
    (hc : S.card = m) (h1 : 1 ∈ S) (hl : n-1 ∈ S)
    (hb : a n < m) (hb' : a (n+1) < m) :
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧ ∃ x ∈ S, p ∣ x) ∧
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 3 ≤ q ∧ 3 ≤ r ∧ (5 ≤ q ∨ 5 ≤ r) ∧
      q ∣ n+1 ∧ r ∣ n+1 ∧ (∃ y ∈ S, q ∣ y) ∧ ∃ z ∈ S, r ∣ z+1) := by
  have hn := mem_Ioo.mp (hs h1)
  obtain ⟨i,hi,he⟩ := ha 2 Nat.prime_two
  have hi1 := he 1 h1
  have hin := he (n-1) hl
  obtain ⟨j,hj,hf⟩ := ha 3 Nat.prime_three
  have hj1 := hf 1 h1
  have hjn := hf (n-1) hl
  constructor
  · obtain ⟨p,hp,hd,x,hx,hpx⟩ := misses hs ha hc hb
    refine ⟨p,hp,?_,hd,x,hx,hpx⟩
    have := he x hx
    have := hf x hx
    by_contra! h
    have : p = 2 ∨ p = 3 := by revert hp; interval_cases p <;> decide
    rcases this with rfl|rfl <;> omega
  · have ht : S ⊆ Ioo 0 (n+1) := hs.trans (Ioo_subset_Ioo le_rfl (by omega))
    have hu : S.image (fun x => x+1) ⊆ Ioo 0 (n+1) := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      have := mem_Ioo.mp (hs hx)
      apply mem_Ioo.mpr
      omega
    obtain ⟨q,hq,hqn,y,hy,hqy⟩ := misses ht ha hc hb'
    obtain ⟨r,hr,hrn,w,hw,hrw⟩ := misses hu (up ha).1 ((up ha).2.trans hc) hb'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    have hq3 : 3 ≤ q := by
      rcases hq.eq_two_or_odd with rfl|hodd
      · omega
      · have := hq.two_le; omega
    have hr3 : 3 ≤ r := by
      rcases hr.eq_two_or_odd with rfl|hodd
      · omega
      · have := hr.two_le; omega
    refine ⟨q,r,hq,hr,hq3,hr3,?_,hqn,hrn,⟨y,hy,hqy⟩,z,hz,hrw⟩
    have := hf y hy
    have := hf z hz
    by_contra! h
    have := hq.eq_two_or_odd
    have := hr.eq_two_or_odd
    have eq : q = 3 := by omega
    have er : r = 3 := by omega
    subst q r
    omega

/- Tests up to m+1 suffice, and the two cardinalities m and m+1
determine whether the maximum is exactly m. -/
lemma exactTest (m N : ℕ) :
    let fits := fun (L : ℕ) (T : Finset ℕ) =>
      (∀ x ∈ T, Nat.Coprime x L) ∧
      ∀ p ∈ Icc 2 (m+1), Nat.Prime p → ∃ r ∈ range p, ∀ x ∈ T, x % p ≠ r
    a N = m ↔ (∃ U ∈ (Ioo 0 N).powerset, U.card = m ∧ fits N U) ∧
      ∀ V ∈ (Ioo 0 N).powerset, V.card = m+1 → ¬ fits N V := by
  intro fits
  have test : ∀ T : Finset ℕ, T.card ≤ m+1 →
      (fits N T ↔ (∀ x ∈ T, Nat.Coprime x N) ∧ Admissible T) := by
    intro T ht
    constructor
    · rintro ⟨hc,h⟩
      refine ⟨hc,?_⟩
      intro p hp
      by_cases hle : p ≤ m+1
      · obtain ⟨r,hr,hu⟩ := h p (mem_Icc.mpr ⟨hp.two_le,hle⟩) hp
        exact ⟨r,mem_range.mp hr,hu⟩
      · exact largePrime (by omega)
    · rintro ⟨hc,ha⟩
      refine ⟨hc,?_⟩
      intro p _ hp
      obtain ⟨r,hr,h⟩ := ha p hp
      exact ⟨r,mem_range.mpr hr,h⟩
  obtain ⟨S,hs,hc,ha,hk⟩ := achieve N
  constructor
  · intro he
    refine ⟨⟨S,mem_powerset.mpr hs,hk.trans he,(test S (by omega)).mpr ⟨hc,ha⟩⟩,?_⟩
    intro V hv hvk hf
    have hh := (test V hvk.le).mp hf
    have := pack (mem_powerset.mp hv) hh.1 hh.2
    omega
  · rintro ⟨⟨U,hu,huk,hf⟩,hno⟩
    have hh := (test U (by omega)).mp hf
    have := pack (mem_powerset.mp hu) hh.1 hh.2
    by_contra he
    obtain ⟨V,hv,hvk⟩ := exists_subset_card_eq (show m+1 ≤ S.card by omega)
    exact hno V (mem_powerset.mpr (hv.trans hs)) hvk
      ((test V hvk.le).mpr ⟨fun x hx => hc x (hv hx),subAdm ha hv⟩)

lemma finiteSearch (m : ℕ) :
    let B := 8*(m+2)*(Nat.log 2 (8*(m+2))+1)+60
    let fits := fun (L : ℕ) (T : Finset ℕ) =>
      (∀ x ∈ T, Nat.Coprime x L) ∧
      ∀ p ∈ Icc 2 (m+1), Nat.Prime p → ∃ r ∈ range p, ∀ x ∈ T, x % p ≠ r
    (∃ n : ℕ, 1 ≤ n ∧ a n = m) ↔
      ∃ N ∈ Icc 1 B, (∃ U ∈ (Ioo 0 N).powerset, U.card = m ∧ fits N U) ∧
        ∀ V ∈ (Ioo 0 N).powerset, V.card = m+1 → ¬ fits N V := by
  intro B fits
  constructor
  · rintro ⟨N,hN,he⟩
    refine ⟨N,mem_Icc.mpr ⟨hN,?_⟩,(exactTest m N).mp he⟩
    rcases hN.eq_or_lt with h|h
    · unfold B
      omega
    · exact natCut h he.le
  · rintro ⟨N,hN,hU⟩
    exact ⟨N,(mem_Icc.mp hN).1,(exactTest m N).mpr hU⟩

lemma noHit {m L : ℕ} (hlt : a L < m) :
    let fits := fun (L : ℕ) (T : Finset ℕ) =>
      (∀ x ∈ T, Nat.Coprime x L) ∧
      ∀ p ∈ Icc 2 (m+1), Nat.Prime p → ∃ r ∈ range p, ∀ x ∈ T, x % p ≠ r
    ∀ T ∈ (Ioo 0 L).powerset, T.card = m → ¬ fits L T := by
  intro fits T ht hcard hf
  have ha : Admissible T := by
    intro p hp
    by_cases hle : p ≤ m+1
    · obtain ⟨r,hr,h⟩ := hf.2 p (mem_Icc.mpr ⟨hp.two_le,hle⟩) hp
      exact ⟨r,mem_range.mp hr,h⟩
    · exact largePrime (by omega)
  have := pack (mem_powerset.mp ht) hf.1 ha
  omega

/- The first unrestricted m-tuple fills (0,n) end to end. If neither n
nor n+1 works then a prime at least five obstructs n. At n+1, consider
the original tuple and its translate by one. The two obstacles can come
from a common prime (H1), or from two different primes (H2).
Each remaining search for fixed m is bounded in length and modulus. -/

def H1 : Prop :=
  ∀ m n : ℕ, ∀ S : Finset ℕ,
    let B := 8*(m+2)*(Nat.log 2 (8*(m+2))+1)+60
    let fits := fun (L : ℕ) (T : Finset ℕ) =>
      (∀ x ∈ T, Nat.Coprime x L) ∧
      ∀ p ∈ Icc 2 (m+1), Nat.Prime p → ∃ r ∈ range p, ∀ x ∈ T, x % p ≠ r
    0 < m → 2 ≤ n → n ≤ B → n % 2 = 0 →
    S ⊆ Ioo 0 n → S.card = m → Admissible S → 1 ∈ S → n-1 ∈ S →
    (∀ T : Finset ℕ, T ⊆ Ioo 0 (n-1) → Admissible T → T.card < m) →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧ ∃ x ∈ S, p ∣ x) →
    (∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ n+1 ∧
      (∃ y ∈ S, q ∣ y) ∧ ∃ z ∈ S, q ∣ z+1) →
    (∀ L ∈ Icc n (n+1), ∀ T ∈ (Ioo 0 L).powerset, T.card = m → ¬ fits L T) →
    ∃ N ∈ Icc (n+2) B, (∃ U ∈ (Ioo 0 N).powerset, U.card = m ∧ fits N U) ∧
      ∀ V ∈ (Ioo 0 N).powerset, V.card = m+1 → ¬ fits N V

def H2 : Prop :=
  ∀ m n : ℕ, ∀ S : Finset ℕ,
    let B := 8*(m+2)*(Nat.log 2 (8*(m+2))+1)+60
    let fits := fun (L : ℕ) (T : Finset ℕ) =>
      (∀ x ∈ T, Nat.Coprime x L) ∧
      ∀ p ∈ Icc 2 (m+1), Nat.Prime p → ∃ r ∈ range p, ∀ x ∈ T, x % p ≠ r
    0 < m → 2 ≤ n → n ≤ B → n % 2 = 0 →
    S ⊆ Ioo 0 n → S.card = m → Admissible S → 1 ∈ S → n-1 ∈ S →
    (∀ T : Finset ℕ, T ⊆ Ioo 0 (n-1) → Admissible T → T.card < m) →
    (∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ n ∧ ∃ x ∈ S, p ∣ x) →
    (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ r ∧ 3 ≤ q ∧ 3 ≤ r ∧
      q ∣ n+1 ∧ r ∣ n+1 ∧ (∃ y ∈ S, q ∣ y) ∧ ∃ z ∈ S, r ∣ z+1) →
    (∀ L ∈ Icc n (n+1), ∀ T ∈ (Ioo 0 L).powerset, T.card = m → ¬ fits L T) →
    ∃ N ∈ Icc (n+2) B, (∃ U ∈ (Ioo 0 N).powerset, U.card = m ∧ fits N U) ∧
      ∀ V ∈ (Ioo 0 N).powerset, V.card = m+1 → ¬ fits N V

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364678_c2.main := by
  classical
  intro h1 h2 m
  by_cases hm : m = 0
  · obtain ⟨S,hs,_,_,hc⟩ := achieve 1
    have h := card_le_card hs
    rw [Nat.card_Ioo] at h
    exact ⟨1,le_rfl,by omega⟩
  let B := 8*(m+2)*(Nat.log 2 (8*(m+2))+1)+60
  have hhigh : m < a (B+1) := by
    by_contra! h
    have hB : B+1 ≤ B := natCut (by unfold B; omega) h
    omega
  have he : ∃ n : ℕ, ∃ S : Finset ℕ, S ⊆ Ioo 0 n ∧ Admissible S ∧ m ≤ S.card := by
    obtain ⟨T,ht,_,ha,hc⟩ := achieve (B+1)
    exact ⟨B+1,T,ht,ha,by omega⟩
  let n := Nat.find he
  obtain ⟨S,hs,ha,hc⟩ := Nat.find_spec he
  change S ⊆ Ioo 0 n at hs
  have hn : 2 ≤ n := by
    have h := card_le_card hs
    rw [Nat.card_Ioo] at h
    omega
  have hmin : ∀ T : Finset ℕ, T ⊆ Ioo 0 (n-1) → Admissible T → T.card < m := by
    intro T ht hat
    by_contra! h
    have : n ≤ n-1 := Nat.find_min' he ⟨T,ht,hat,h⟩
    omega
  obtain ⟨hl,hr,hev,hcard,hub⟩ := endpoints hs ha hc hmin
  have hnle : a n ≤ m := by
    obtain ⟨T,ht,_,hat,hct⟩ := achieve n
    exact hct ▸ hub T ht hat
  have hble : n ≤ B := natCut hn hnle
  have hnext := nextBound hev hub
  rcases hnle.eq_or_lt with hn0 | hn0
  · exact ⟨n,by omega,hn0⟩
  rcases hnext.eq_or_lt with hn1 | hn1
  · exact ⟨n+1,by omega,hn1⟩
  obtain ⟨hp, q,r,hq,hr',hq3,hr3,h5,hqn,hrn,hy,hz⟩ :=
    obstruction hs ha hcard hl hr hn0 hn1
  have hno : ∀ L ∈ Icc n (n+1), a L < m := by
    intro L hL
    have := mem_Icc.mp hL
    rcases (show L = n ∨ L = n+1 by omega) with rfl|rfl
    · exact hn0
    · exact hn1
  by_cases heq : q = r
  · subst r
    obtain ⟨N,hN,hU⟩ := h1 m n S (by omega) hn hble hev hs hcard ha hl hr hmin hp
      ⟨q,hq,by omega,hqn,hy,hz⟩ (fun L hL => noHit (hno L hL))
    apply (finiteSearch m).mpr
    exact ⟨N,mem_Icc.mpr ⟨by have := mem_Icc.mp hN; omega,(mem_Icc.mp hN).2⟩,hU⟩
  · obtain ⟨N,hN,hU⟩ := h2 m n S (by omega) hn hble hev hs hcard ha hl hr hmin hp
      ⟨q,r,hq,hr',heq,hq3,hr3,hqn,hrn,hy,hz⟩ (fun L hL => noHit (hno L hL))
    apply (finiteSearch m).mpr
    exact ⟨N,mem_Icc.mpr ⟨by have := mem_Icc.mp hN; omega,(mem_Icc.mp hN).2⟩,hU⟩

end OMA.R_oeis_a364678_c2_R1
