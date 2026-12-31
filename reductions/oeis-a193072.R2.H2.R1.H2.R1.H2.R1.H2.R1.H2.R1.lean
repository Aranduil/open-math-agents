import OMAReductions.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a193072.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1
open OMA.R_oeis_a193072_R2_H2_R1
open OMA.R_oeis_a193072_R2_H2_R1.PrimitiveDivisors

/-
The primitive divisor lemmas are from the earlier R2.H2.R1 reduction.
We use the geometric sum criterion of @ddanila, and the minimal support,
balance and cubic congruence lemmas of @MonMothma1ABY in the parent.

Write G(p,n) = 1 + p + ... + p^(n-1). Fix a possible largest prime P.
Every length is less than P by the existence of a prime of that order.
Every supported p has a prime length d with G(p,d) supported, by taking
any prime divisor of its length. So pruning by prime lengths cannot
delete a supported prime. Starting with primes from 5 to P, P rounds
suffice for stability. The certificate below excludes P at most 503
without imposing any bound on the input exponents.

The cofactor b in the balance is less than w and hence less than P.
Thus P must receive at least its full exponent. If p sends a factor
of P, the exact order d of p modulo P is odd and greater than one.
Passing to G(p,d) preserves the entire P-valuation by lifting, since
the original length is less than P. There is at most one contribution
of order three, of valuation one, and only for P congruent to 1 mod 3.
B sums the remaining possible contributions, counting each base once.

The two remaining tests take only the prime P as unbounded input.
They require no choice of the support or its exponents. Both are open.
-/

/-- A length-three block at P forces at most one long incoming factor. -/
def H1 : Prop :=
  ∀ P : ℕ, P.Prime → 503 < P → P%3 = 2 →
    let G (p n : ℕ) := ∑ i ∈ range n, p^i
    let prune (T : Finset ℕ) := T.filter (fun p =>
      ((Ico 3 P).filter (fun d => d.Prime ∧ (G p d).primeFactors ⊆ T)).Nonempty)
    let T := prune^[P] ((Icc 4 P).filter Nat.Prime)
    let B := ∑ p ∈ T,
      let d := orderOf (p : ZMod P)
      if p < P ∧ 5 ≤ d ∧ d%2 = 1 ∧ d ∣ P-1 ∧ (G p d).primeFactors ⊆ T
      then (G p d).factorization P else 0
    (P^2+P+1).primeFactors ⊆ T → B ≤ 1

/-- No larger prime length at P fits the incoming valuation bound. -/
def H2 : Prop :=
  ∀ P : ℕ, P.Prime → 503 < P →
    let G (p n : ℕ) := ∑ i ∈ range n, p^i
    let prune (T : Finset ℕ) := T.filter (fun p =>
      ((Ico 3 P).filter (fun d => d.Prime ∧ (G p d).primeFactors ⊆ T)).Nonempty)
    let T := prune^[P] ((Icc 4 P).filter Nat.Prime)
    let B := ∑ p ∈ T,
      let d := orderOf (p : ZMod P)
      if p < P ∧ 5 ≤ d ∧ d%2 = 1 ∧ d ∣ P-1 ∧ (G p d).primeFactors ⊆ T
      then (G p d).factorization P else 0
    ∀ d : ℕ, d.Prime → 5 ≤ d → d < P →
      d ≤ B + (if P%3 = 1 then 1 else 0) + 1 → ¬ (G P d).primeFactors ⊆ T

theorem narrow :
    let G (p e : ℕ) := ∑ i ∈ range (2*e+1), p^i
    let fits (w : ℕ) (f : ℕ → ℕ) (Z : Finset ℕ) :=
      w ∈ Z ∧ (∏ p ∈ Z, G p (f p)) ∣ w * ∏ p ∈ Z, p^(2*f p)
    (∀ (w : ℕ) (f : ℕ → ℕ) (Z : Finset ℕ), 3 < w →
      (∀ p ∈ Z, Nat.Prime p ∧ 3 < p ∧ 0 < f p) → fits w f Z →
      (∀ U, U ⊆ Z → fits w f U → Z.card ≤ U.card) → False) →
    OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro G fits exclude H _ g hp A S hs Z f L N w E k B J hw _ _ _ _ _ hz
  have good (p) (h : p ∈ Z) : Nat.Prime p ∧ 3 < p ∧ 0 < f p := by
    dsimp only [f]
    split
    next m =>
      obtain ⟨pr,l,v⟩ := hp p m
      exact ⟨pr,l,by omega⟩
    next m =>
      have s := (mem_union.mp h).resolve_left m
      exact ⟨Nat.prime_of_mem_primeFactors (mem_sdiff.mp s).1,
        lt_of_lt_of_le (by decide : 3 < 5) (hs p s).1,by decide⟩
  have ds : Disjoint H S := by
    exact disjoint_left.mpr (fun _ h m => (mem_sdiff.mp m).2 h)
  have eq : (∏ p ∈ Z, G p (f p)) = N := by
    rw [show Z = H ∪ S from rfl,prod_union ds]
    refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
    · intro p m
      simp only [f,if_pos m,G]
    · intro p m
      simp only [f,if_neg (mem_sdiff.mp m).2]
      exact simpGeom p
  have dv : (∏ p ∈ Z, G p (f p)) ∣ w * L := by
    rw [eq]
    have eqn : w * Nat.gcd N L = N := Nat.div_mul_cancel (Nat.gcd_dvd_left N L)
    exact eqn ▸ (Nat.mul_dvd_mul_left w (Nat.gcd_dvd_right N L))
  obtain ⟨Y,sub,hy,dy,mn⟩ := chooseCore (g:=f) hz dv
  exact exclude w f Y hw (fun p h => good p (sub h)) ⟨hy,dy⟩
    (fun U h m => mn U h m.1 m.2)

theorem oneSource {p r q : ℕ} (hq : q.Prime) (big : 3 < q)
    (hp : p < q) (hr : r < q) (ap : p%3 = 2) (ar : r%3 = 2)
    (dp : q ∣ p^2+p+1) (dr : q ∣ r^2+r+1) : p = r := by
  have cc := (congruence3 hq dp).resolve_left big.ne'
  wlog hle : r ≤ p generalizing p r
  · exact (this hr hp ar ap dr dp (by omega)).symm
  have d : q ∣ (p-r)*(p+r+1) := by
    have eq : (p-r)*(p+r+1) = p^2+p+1 - (r^2+r+1) := by
      apply Nat.eq_sub_of_add_eq
      have e := Nat.sub_add_cancel hle
      nlinarith [congrArg (fun x : ℕ => x*(p+r+1)) e]
    rw [eq]
    exact Nat.dvd_sub dp dr
  rcases hq.dvd_mul.mp d with a|a
  · by_contra ne
    have := Nat.le_of_dvd (by omega : 0 < p-r) a
    omega
  obtain ⟨t,ht⟩ := a
  have lt : t < 2 := by
    by_contra! ht'
    have := Nat.mul_le_mul_left q ht'
    omega
  interval_cases t
  · simp at ht
  · rw [mul_one] at ht
    omega

theorem highestMass {Z : Finset ℕ} {P w b : ℕ} (f : ℕ → ℕ)
    (hz : P ∈ Z) (pw : w ∈ Z) (le : w ≤ P)
    (pr : ∀ p ∈ Z, Nat.Prime p)
    (pb : 0 < b) (bl : b < w)
    (he : b * (∏ p ∈ Z, ∑ i ∈ range (2*f p+1), p^i) =
      w * ∏ p ∈ Z, p^(2*f p)) :
    (∑ p ∈ Z, (∑ i ∈ range (2*f p+1), p^i).factorization P) =
       2*f P + (if P = w then 1 else 0) := by
  have po : ∀ p ∈ Z, (∑ i ∈ range (2*f p+1), p^i) ≠ 0 :=
    fun p _ => (geo_pos p _).ne'
  have lo : 0 < ∏ p ∈ Z, p^(2*f p) := prod_pos fun p h => pow_pos (pr p h).pos _
  have nb : ¬ P ∣ b := fun d => bl.not_ge (le.trans (Nat.le_of_dvd pb d))
  have eq := congrArg (fun u : ℕ => u.factorization P) he
  have mp := massPrime Z (fun p => 2*f p) pr (fun _ => 1) P
  simp only [pow_one,if_pos hz,mul_one] at mp
  change (b * (∏ p ∈ Z, ∑ i ∈ range (2*f p+1), p^i)).factorization P =
    (w * ∏ p ∈ Z, p^(2*f p)).factorization P at eq
  rw [Nat.factorization_mul pb.ne' (prod_ne_zero_iff.mpr po), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nb, zero_add, Nat.factorization_prod_apply po,
    Nat.factorization_mul (pr w pw).ne_zero lo.ne', Finsupp.add_apply, mp,
    (pr w pw).factorization, Finsupp.single_apply, add_comm] at eq
  simpa [eq_comm] using eq

theorem allowedLength {Z : Finset ℕ} {P p n : ℕ} (hp : 3 ≤ p) (hn : 1 < n)
    (odd : Odd n) (mx : ∀ q ∈ Z, q ≤ P)
    (closed : ∀ q : ℕ, q.Prime → q ∣ ∑ i ∈ range n, p^i → q ∈ Z) :
    ∃ q ∈ Z, orderOf (p : ZMod q) = n ∧ n < P := by
  obtain ⟨q,hq,ho⟩ := exists_prime_of_exact_odd_order hp hn odd
  have qz := closed q hq (prime_dvd_geometric_sum_of_exact_order hn hq ho (dvd_refl _))
  let _ : Fact q.Prime := ⟨hq⟩
  have nz : (p : ZMod q) ≠ 0 := by
    intro e
    rw [e,orderOf_zero] at ho
    omega
  have d := ZMod.orderOf_dvd_card_sub_one nz
  rw [ho] at d
  have := hq.one_lt
  have := Nat.le_of_dvd (by omega : 0 < q-1) d
  exact ⟨q,qz,ho,by have := mx q qz; omega⟩

theorem orderCut {p P n : ℕ} (pp : p.Prime) (hP : P.Prime) (small : p < P)
    (pn : 0 < n) (nn : n < P) (on' : Odd n) (hit : P ∣ ∑ i ∈ range n, p^i) :
    let d := orderOf (p : ZMod P)
    1 < d ∧ Odd d ∧ d ∣ P-1 ∧ d ∣ n ∧
    (∑ i ∈ range n, p^i).factorization P = (∑ i ∈ range d, p^i).factorization P := by
  intro d
  let _ : Fact P.Prime := ⟨hP⟩
  have ne : p % P ≠ 1 := by rw [Nat.mod_eq_of_lt small]; exact pp.ne_one
  have nz : (p : ZMod P) ≠ 0 := fun h =>
    small.not_ge (Nat.le_of_dvd pp.pos ((ZMod.natCast_eq_zero_iff p P).mp h))
  obtain ⟨_,dn⟩ := ((prime_dvd_geometric_sum_iff hP).mp hit).resolve_left (fun h => ne h.1)
  change d ∣ n at dn
  have dp : 0 < d := Nat.pos_of_dvd_of_pos dn pn
  have hd : 1 < d := by
    by_contra! lo
    have h := pow_orderOf_eq_one (p : ZMod P)
    rw [show orderOf (p : ZMod P) = 1 by change d = 1; omega, pow_one] at h
    exact ne (by simpa [Nat.ModEq,Nat.mod_eq_of_lt hP.one_lt] using
      (ZMod.natCast_eq_natCast_iff p 1 P).mp (by simpa using h))
  refine ⟨hd,on'.of_dvd_nat dn,ZMod.orderOf_dvd_card_sub_one nz,dn,?_⟩
  obtain ⟨k,hk⟩ := dn
  have pk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
  have kl : k < P := lt_of_le_of_lt (Nat.le_of_dvd pn (show k ∣ n by rw [hk]; exact dvd_mul_left _ _)) nn
  have nk : ¬ P ∣ k := fun h => kl.not_ge (Nat.le_of_dvd pk h)
  have ord : P ∣ p^d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub (one_le_pow₀ pp.one_lt.le),Nat.cast_one,Nat.cast_pow]
    exact sub_eq_zero.mpr (pow_orderOf_eq_one _)
  have la := padicValNat.pow_sub_pow (hP.odd_of_ne_two (by have := pp.two_le; omega))
    (one_lt_pow₀ pp.one_lt hd.ne_zero) ord
    (fun h => small.not_ge (Nat.le_of_dvd pp.pos (hP.dvd_of_dvd_pow h))) pk.ne'
  rw [one_pow,← pow_mul,← hk,padicValNat.eq_zero_of_not_dvd nk,add_zero] at la
  have ev (j : ℕ) (hj : 0 < j) :
      (∑ i ∈ range j, p^i).factorization P = padicValNat P (p^j-1) := by
    have nl : ¬ P ∣ p-1 := fun h => small.not_ge
      ((Nat.le_of_dvd (Nat.sub_pos_of_lt pp.one_lt) h).trans (Nat.sub_le _ _))
    rw [← Nat.factorization_def _ hP,← geom_sum_mul_of_one_le pp.one_lt.le,
      Nat.factorization_mul (sum_pos (fun i _ => pow_pos pp.pos i) ⟨0,mem_range.mpr hj⟩).ne'
        (Nat.sub_pos_of_lt pp.one_lt).ne', Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nl,add_zero]
  rw [ev _ pn,ev _ dp,la]

theorem thirdContribution {P p : ℕ} (big : 3 < P) (pr : P.Prime)
    (sm : p < P) (dp : P ∣ p^2+p+1) :
    (p^2+p+1).factorization P = 1 := by
  have pos : 0 < p^2+p+1 := by omega
  have lb := pr.factorization_pos_of_dvd pos.ne' dp
  by_contra hh
  have t := (pr.pow_dvd_iff_le_factorization pos.ne').mpr
    (show 2 ≤ (p^2+p+1).factorization P by omega)
  have := Nat.le_of_dvd pos t
  nlinarith [Nat.pow_le_pow_left (show p+1 ≤ P from sm) 2]

theorem threeFree {p : ℕ} (pr : p.Prime) (lo : 3 < p)
    (nd : ¬ 3 ∣ p^2+p+1) : p%3 = 2 := by
  have not0 : p%3 ≠ 0 := fun e => lo.ne
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero e))
  have not1 : p%3 ≠ 1 := fun e => nd (divThreeGeom e)
  omega

theorem incomingBound {Z T : Finset ℕ} {P : ℕ} (f : ℕ → ℕ)
    (pr : P.Prime) (lo : 3 < P)
    (hz : Z ⊆ T) (mx : ∀ p ∈ Z, p ≤ P)
    (ok : ∀ p ∈ Z, Nat.Prime p ∧ 3 < p ∧ 0 < f p)
    (ll : ∀ p ∈ Z, 2*f p+1 < P)
    (cl : ∀ p ∈ Z, (∑ i ∈ range (2*f p+1), p^i).primeFactors ⊆ Z) :
    let G (p n : ℕ) := ∑ i ∈ range n, p^i
    let B := ∑ p ∈ T,
      let d := orderOf (p : ZMod P)
      if p < P ∧ 5 ≤ d ∧ d%2 = 1 ∧ d ∣ P-1 ∧ (G p d).primeFactors ⊆ T
      then (G p d).factorization P else 0
    (∑ p ∈ Z, (G p (2*f p+1)).factorization P) ≤ B + if P%3 = 1 then 1 else 0 := by
  intro G B
  let A := fun p : ℕ =>
    let d := orderOf (p : ZMod P)
    if p < P ∧ 5 ≤ d ∧ d%2 = 1 ∧ d ∣ P-1 ∧ (G p d).primeFactors ⊆ T
    then (G p d).factorization P else 0
  let R := Z.filter (fun p => p < P ∧ p%3 = 2 ∧ P ∣ p^2+p+1)
  have cr : R.card ≤ if P%3 = 1 then 1 else 0 := by
    split
    next =>
      apply card_le_one.mpr
      intro p hp r hr
      obtain ⟨_,a,b,c⟩ := mem_filter.mp hp
      obtain ⟨_,e,g,h⟩ := mem_filter.mp hr
      exact oneSource pr lo a e b g c h
    next h =>
      have emp : R = ∅ := eq_empty_iff_forall_notMem.mpr fun p m =>
        h ((congruence3 pr (mem_filter.mp m).2.2.2).resolve_left lo.ne')
      simp [emp]
  have each (p) (m : p ∈ Z) :
      (G p (2*f p+1)).factorization P ≤ A p + if p ∈ R then 1 else 0 := by
    obtain ⟨pp,bp,fp⟩ := ok p m
    by_cases hit : P ∣ G p (2*f p+1)
    case neg =>
      rw [Nat.factorization_eq_zero_of_not_dvd hit]
      exact Nat.zero_le _
    have sm : p < P := lt_of_le_of_ne (mx p m) fun e =>
      geomNondiv pr (f P) (by subst p; exact hit)
    let d := orderOf (p : ZMod P)
    obtain ⟨hd,od,dp,dn,eq⟩ := orderCut pp pr sm (by omega : 0 < 2*f p+1)
      (ll p m) ⟨f p,rfl⟩ hit
    have closed : (G p d).primeFactors ⊆ Z :=
      (Nat.primeFactors_mono (OMA.R_oeis_a193072_R2_H2_R1_H2_R1.geom_dvd pp dn)
        (geo_pos p (f p)).ne').trans (cl p m)
    change (G p (2*f p+1)).factorization P = (G p d).factorization P at eq
    rw [eq]
    by_cases long : 5 ≤ d
    · have ae : A p = (G p d).factorization P :=
        if_pos ⟨sm,long,Nat.odd_iff.mp od,dp,closed.trans hz⟩
      rw [ae]
      exact Nat.le_add_right _ _
    have three : d = 3 := by
      change 1 < d at hd
      have odd : d%2 = 1 := Nat.odd_iff.mp od
      omega
    have eg : G p d = p^2+p+1 := by rw [three]; exact simpGeom p
    have div : P ∣ p^2+p+1 := eg ▸
      (show P ∣ G p d from prime_dvd_geometric_sum_of_exact_order hd pr rfl (dvd_refl _))
    have miss : ¬ 3 ∣ p^2+p+1 := by
      intro h
      rw [eg] at closed
      have m3 := closed (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,by omega⟩)
      exact (lt_irrefl 3) (ok 3 m3).2.1
    have mr : p ∈ R := mem_filter.mpr ⟨m,sm,threeFree pp bp miss,div⟩
    rw [eg,thirdContribution lo pr sm div,if_pos mr]
    omega
  have rz : R ⊆ Z := filter_subset _ _
  have count : (∑ p ∈ Z, if p ∈ R then 1 else 0) = R.card := by
    rw [← sum_filter,show Z.filter (fun p => p ∈ R) = R by
      ext p; simp only [mem_filter]; exact and_iff_right_of_imp (fun m => rz m)]
    simp
  apply (sum_le_sum each).trans
  rw [sum_add_distrib,count]
  exact Nat.add_le_add (sum_le_sum_of_subset hz) cr

theorem pickLength {p n : ℕ} {T : Finset ℕ} (pp : p.Prime)
    (hn : 1 < n) (on' : Odd n)
    (h : (∑ i ∈ range n, p^i).primeFactors ⊆ T) :
    ∃ d : ℕ, Nat.Prime d ∧ 3 ≤ d ∧ d ≤ n ∧ (∑ i ∈ range d, p^i).primeFactors ⊆ T := by
  obtain ⟨d,hd,dn⟩ := Nat.exists_prime_and_dvd hn.ne'
  have dl : 3 ≤ d := by
    have := Nat.odd_iff.mp (on'.of_dvd_nat dn)
    have := hd.two_le
    omega
  have nz : (∑ i ∈ range n, p^i) ≠ 0 :=
    (sum_pos (fun i _ => pow_pos pp.pos i) ⟨0,mem_range.mpr (by omega)⟩).ne'
  exact ⟨d,hd,dl,Nat.le_of_dvd (by omega) dn,
    (Nat.primeFactors_mono (OMA.R_oeis_a193072_R2_H2_R1_H2_R1.geom_dvd pp dn) nz).trans h⟩

theorem retain {Z : Finset ℕ} {P : ℕ} (f : ℕ → ℕ)
    (mx : ∀ p ∈ Z, p ≤ P)
    (ok : ∀ p ∈ Z, Nat.Prime p ∧ 3 < p ∧ 0 < f p)
    (ll : ∀ p ∈ Z, 2*f p+1 < P)
    (cl : ∀ p ∈ Z, (∑ i ∈ range (2*f p+1), p^i).primeFactors ⊆ Z) :
    let G (p n : ℕ) := ∑ i ∈ range n, p^i
    let prune := fun T : Finset ℕ => T.filter (fun p =>
      ((Ico 3 P).filter (fun d => d.Prime ∧ (G p d).primeFactors ⊆ T)).Nonempty)
    ∀ j : ℕ, Z ⊆ prune^[j] ((Icc 4 P).filter Nat.Prime) := by
  intro G prune j
  induction j with
  | zero =>
    intro p m
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(ok p m).2.1,mx p m⟩,(ok p m).1⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    intro p m
    have h := (ok p m).2.2
    obtain ⟨d,pr,dl,du,ds⟩ := pickLength (ok p m).1 (by omega : 1 < 2*f p+1)
      ⟨f p,rfl⟩ (cl p m)
    exact mem_filter.mpr ⟨ih m,d,mem_filter.mpr ⟨mem_Ico.mpr ⟨dl,du.trans_lt (ll p m)⟩,pr,ds.trans ih⟩⟩

theorem consequence :
    let G (p n : ℕ) := ∑ i ∈ range n, p^i
    let prune (P : ℕ) (T : Finset ℕ) := T.filter (fun p =>
      ((Ico 3 P).filter (fun d => d.Prime ∧ (G p d).primeFactors ⊆ T)).Nonempty)
    let pool (P : ℕ) := (prune P)^[P] ((Icc 4 P).filter Nat.Prime)
    let long (P : ℕ) (T : Finset ℕ) := ∑ p ∈ T,
      let d := orderOf (p : ZMod P)
      if p < P ∧ 5 ≤ d ∧ d%2 = 1 ∧ d ∣ P-1 ∧ (G p d).primeFactors ⊆ T
      then (G p d).factorization P else 0
    (∀ (Z : Finset ℕ) (P : ℕ), P ∈ Z →
      (∀ p ∈ Z, Nat.Prime p ∧ 3 < p ∧ p ≤ P) →
      (∀ p ∈ Z, ∃ d : ℕ, Nat.Prime d ∧ 3 ≤ d ∧ d < P ∧ (G p d).primeFactors ⊆ Z) →
      ∀ d : ℕ, d.Prime → 3 ≤ d → d < P → (G P d).primeFactors ⊆ Z → Z ⊆ pool P →
        d ≤ long P (pool P) + (if P%3 = 1 then 1 else 0) + 1 → False) →
    OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro G prune pool long avoid
  apply narrow
  intro w f Z hw ok fits mn
  have odd (p) (m : p ∈ Z) : p.Prime ∧ Odd p ∧ 0 < f p := by
    obtain ⟨pp,b,fpos⟩ := ok p m
    exact ⟨pp,pp.odd_of_ne_two (by omega),fpos⟩
  obtain ⟨b,pb,bl,_,he⟩ := coreEq (g:=f) (w:=w) odd
    ⟨fits.1,fits.2,fun U h u v => mn U h ⟨u,v⟩⟩
  have ne : Z.Nonempty := ⟨w,fits.1⟩
  let P := Z.max' ne
  have hz : P ∈ Z := Z.max'_mem ne
  have mx (p) (m : p ∈ Z) : p ≤ P := Z.le_max' p m
  have pr := (ok P hz).1
  have lo := (ok P hz).2.1
  have cl := (supportInfo f fits.1 odd he).2.1
  have closed (p) (m : p ∈ Z) : (G p (2*f p+1)).primeFactors ⊆ Z := by
    intro q qm
    obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp qm
    exact cl p m q pq dq
  have lengths (p) (m : p ∈ Z) : 2*f p+1 < P := by
    have h := ok p m
    obtain ⟨q,_,_,a⟩ := allowedLength (by omega : 3 ≤ p) (by omega : 1 < 2*f p+1)
      ⟨f p,rfl⟩ mx (cl p m)
    exact a
  have small (p) (m : p ∈ Z) : ∃ d : ℕ, Nat.Prime d ∧ 3 ≤ d ∧ d < P ∧
      (G p d).primeFactors ⊆ Z := by
    have h := ok p m
    obtain ⟨d,dp,dl,le,sub⟩ := pickLength h.1 (by omega : 1 < 2*f p+1)
      ⟨f p,rfl⟩ (closed p m)
    exact ⟨d,dp,dl,le.trans_lt (lengths p m),sub⟩
  have sub : Z ⊆ pool P := retain f mx ok lengths closed P
  have bound := incomingBound f pr lo sub mx ok lengths closed
  change (∑ p ∈ Z, (∑ i ∈ range (2*f p+1), p^i).factorization P) ≤
    long P (pool P) + (if P%3 = 1 then 1 else 0) at bound
  rw [highestMass f hz fits.1 (mx w fits.1) (fun p m => (ok p m).1) pb bl he] at bound
  have h := ok P hz
  obtain ⟨d,dp,dl,le,dsub⟩ := pickLength h.1 (by omega : 1 < 2*f P+1)
    ⟨f P,rfl⟩ (closed P hz)
  apply avoid Z P hz (fun p m => ⟨(ok p m).1,(ok p m).2.1,mx p m⟩) small
    d dp dl (le.trans_lt (lengths P hz)) dsub sub
  omega

theorem sweepSound {Z : Finset ℕ} {P : ℕ}
    (ok : ∀ p ∈ Z, Nat.Prime p ∧ 3 < p ∧ p ≤ P)
    (cl : ∀ p ∈ Z, ∃ d : ℕ, Nat.Prime d ∧ 3 ≤ d ∧ d < P ∧
      (∑ i ∈ range d, p^i).primeFactors ⊆ Z)
    (R : List ℕ) (cover : ∀ q : ℕ, q.Prime → 3 < q → q ≤ P → q ∈ R) :
    let step := fun T : List ℕ =>
      let C := T.prod
      T.filter (fun p => (3::R).any (fun d =>
        let a := (p^d-1)/(p-1)
        let y := a / Nat.gcd a (C^2)
        y == 1 || 1 < Nat.gcd y C))
    ∀ T : List ℕ, (∀ q ∈ Z, q ∈ T) → ∀ p ∈ Z, p ∈ step T := by
  intro step T incl p m
  obtain ⟨d,pr,l,u,s⟩ := cl p m
  have dm : d ∈ 3::R := by
    rcases eq_or_lt_of_le l with e|e
    · exact List.mem_cons.mpr (Or.inl e.symm)
    · exact List.mem_cons.mpr (Or.inr (cover d pr e u.le))
  refine List.mem_filter.mpr ⟨incl p m,List.any_eq_true.mpr ⟨d,dm,?_⟩⟩
  let a := (p^d-1)/(p-1)
  let y := a / Nat.gcd a (T.prod^2)
  have pp := (ok p m).1
  have eq : a = ∑ i ∈ range d, p^i := by
    unfold a
    rw [← geom_sum_mul_of_one_le pp.one_lt.le,Nat.mul_div_cancel _ (Nat.sub_pos_of_lt pp.one_lt)]
  have nz : a ≠ 0 := by
    rw [eq]
    exact (sum_pos (fun i _ => pow_pos pp.pos i) ⟨0,mem_range.mpr (by omega)⟩).ne'
  change (y == 1 || decide (1 < Nat.gcd y T.prod)) = true
  rw [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  by_cases ey : y = 1
  · exact Or.inl ey
  right
  obtain ⟨q,hq,dy⟩ := Nat.exists_prime_and_dvd ey
  have da : q ∣ a := dy.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have qm : q ∈ Z := s (eq ▸ (show q ∈ a.primeFactors from Nat.mem_primeFactors.mpr ⟨hq,da,nz⟩))
  have qt : q ∣ T.prod := List.dvd_prod (incl q qm)
  have pos : 0 < y := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
    (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero nz))
  exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ pos) (Nat.dvd_gcd dy qt))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
theorem certified :
    ∃ R : List ℕ,
    let step := fun T : List ℕ =>
      let C := T.prod
      T.filter (fun p => (3::R).any (fun d =>
        let a := (p^d-1)/(p-1)
        let y := a / Nat.gcd a (C^2)
        y == 1 || 1 < Nat.gcd y C))
    (List.range 504).all (fun p => decide (p.Prime → 3 < p → p ∈ R)) = true ∧
    step (step R) = [] := by
  refine ⟨[5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503], ?_⟩
  decide +kernel

theorem initialRange {Z : Finset ℕ} {P : ℕ} (hz : P ∈ Z)
    (ok : ∀ p ∈ Z, Nat.Prime p ∧ 3 < p ∧ p ≤ P)
    (cl : ∀ p ∈ Z, ∃ d : ℕ, Nat.Prime d ∧ 3 ≤ d ∧ d < P ∧
      (∑ i ∈ range d, p^i).primeFactors ⊆ Z) : 503 < P := by
  by_contra! le
  obtain ⟨R,h⟩ := certified
  let step := fun T : List ℕ =>
    let C := T.prod
    T.filter (fun p => (3::R).any (fun d =>
      let a := (p^d-1)/(p-1)
      let y := a / Nat.gcd a (C^2)
      y == 1 || 1 < Nat.gcd y C))
  have cover (q : ℕ) (pr : q.Prime) (l : 3 < q) (u : q ≤ P) : q ∈ R :=
    of_decide_eq_true (List.all_eq_true.mp h.1 q (List.mem_range.mpr (by omega))) pr l
  have first : ∀ q ∈ Z, q ∈ R := fun q m => cover q (ok q m).1 (ok q m).2.1 (ok q m).2.2
  have second : ∀ q ∈ Z, q ∈ step R := sweepSound ok cl R cover R first
  have last : P ∈ step (step R) := sweepSound ok cl R cover (step R) second P hz
  have emp : step (step R) = [] := h.2
  rw [emp] at last
  exact List.not_mem_nil last

theorem main : H1 → H2 → OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro a b
  apply consequence
  intro Z P hz good cl d pr dl du sub inc le
  have big := initialRange hz good cl
  have pp := (good P hz).1
  by_cases short : d = 3
  · subst d
    change (∑ i ∈ range 3, P^i).primeFactors ⊆ _ at sub
    rw [show (∑ i ∈ range 3, P^i) = P^2+P+1 from simpGeom P] at sub
    have miss : ¬ 3 ∣ P^2+P+1 := by
      intro h
      have hm := sub (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,by omega⟩)
      exact (lt_irrefl 3) (good 3 hm).2.1
    have r := threeFree pp (by omega) miss
    have bound := a P pp big r (sub.trans inc)
    rw [if_neg (show P%3 ≠ 1 by omega)] at le
    exact (by omega : ¬ (3 ≤ 1 + 0 + 1)) (le.trans (Nat.add_le_add_right (Nat.add_le_add_right bound 0) 1))
  have h5 : 5 ≤ d := by
    have := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
    omega
  exact b P pp big d pr h5 du le (sub.trans inc)

end OMA.R_oeis_a193072_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
