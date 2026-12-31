import OMAReductions.R_mo_508497_R2

/-!
# Sparse witnesses for the odd-seed case of MO 508497

An infinite failure set for any divisibility-preserving sequence admits
a much smaller witness. Either infinitely many prime powers fail, or one
fixed seed survives infinitely many prime multipliers, or it survives
every power of one other prime. In the last two cases only two distinct
primes are needed in the index.

For p^n - q^n the extension tests can ignore old factors. After v_s(l-1)
steps of the s-tower the l-part stays fixed, and every new
prime requiring a test is 1 modulo the entire enlarged index.
-/

-- Reduction mo-508497.R2.H2.R1 of step mo-508497.R2.H2
-- Credit: @kumagi

namespace OMA.R_mo_508497_R2_H2_R1

open OMA.S_mo_508497 OMA.R_mo_508497_R2

/-- General sparsification theorem, proved below for arbitrary sequences. -/
def H1 : Prop :=
  ∀ F : ℕ → ℕ, (∀ m n : ℕ, m ∣ n → F m ∣ F n) →
    let S := {a : ℕ | (∃ l e : ℕ, l.Prime ∧ a = l^(e+1)) ∧ ¬ a ∣ F a}
    {n : ℕ | 0 < n ∧ ¬ n ∣ F n}.Infinite ↔ S.Infinite ∨
      ∃ a ∈ S, {s : ℕ | s.Prime ∧ ¬ a ∣ F (a*s)}.Infinite ∨
        ∃ s : ℕ, s.Prime ∧ ¬ s ∣ a ∧ ∀ j : ℕ, ¬ a ∣ F (a*s^j)

/-- The remaining arithmetic question for a finite nonempty list of odd seeds.
Only newly appearing primes in one residue class enter the repeated tests. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → q < p →
    let F := fun n => ord p q n p
    let S := {a : ℕ | (∃ l e : ℕ, l.Prime ∧ a = l^(e+1)) ∧ ¬ a ∣ F a}
    let D := fun n : ℕ => p^n - q^n
    let fresh := fun (a s j : ℕ) =>
      ∀ r : ℕ, r.Prime → r ∣ D (a*s^(j+1)) → ¬ r ∣ D (a*s^j) →
        a*s^(j+1) ∣ r-1 → ¬ a ∣ orderOf (p : ZMod r)
    S.Finite → S.Nonempty → (∀ a ∈ S, Odd a) →
    ∃ l e : ℕ, l.Prime ∧
      let a := l^(e+1)
      a ∈ S ∧
        ({s : ℕ | s.Prime ∧ l < s ∧ fresh a s 0}.Infinite ∨
          ∃ s : ℕ, s.Prime ∧ s ≠ l ∧ ¬ a ∣ F (a*s^((l-1).factorization s)) ∧
            ∀ j : ℕ, (l-1).factorization s ≤ j → fresh a s j)

/-- Boundedly many primes and a forbidden power for each give a finite
divisor-closed family. A single factorial supplies a common multiple. -/
lemma branches (T : Set ℕ) (hi : T.Infinite)
    (hd : ∀ n ∈ T, ∀ m : ℕ, m ∣ n → m ∈ T) :
    {s : ℕ | s.Prime ∧ s ∈ T}.Infinite ∨
    ∃ s : ℕ, s.Prime ∧ ∀ j : ℕ, s^j ∈ T := by
  by_contra! h
  let P := {s : ℕ | s.Prime ∧ s ∈ T}
  have hfin : P.Finite := h.1
  have hstop : ∀ s : ℕ, ∃ j : ℕ, s ∈ P → s^j ∉ T := by
    intro s
    by_cases hs : s ∈ P
    · obtain ⟨j,hj⟩ := h.2 s hs.1
      exact ⟨j,fun _ => hj⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose J hJ using hstop
  obtain ⟨B,hB⟩ := (hfin.image (fun s => s ^ J s)).bddAbove
  apply hi
  apply (Set.finite_Iic B.factorial).subset
  intro n hn
  apply Nat.le_of_dvd (Nat.factorial_pos B)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro s j hs hj
  by_cases hz : j = 0
  · simp [hz]
  have hsP : s ∈ P := ⟨hs, hd n hn s ((dvd_pow_self s hz).trans hj)⟩
  have hlt : j < J s := by
    by_contra! hle
    exact hJ s hsP (hd n hn _ ((pow_dvd_pow s hle).trans hj))
  exact Nat.dvd_factorial (Nat.pow_pos hs.pos)
    ((Nat.pow_le_pow_right hs.pos hlt.le).trans (hB ⟨s,hsP,rfl⟩))

theorem sparse : H1 := by
  intro F hF S
  let T := fun a : ℕ => {j : ℕ | 0 < j ∧ ¬ a ∣ F (a*j)}
  have ha (a : ℕ) (h : a ∈ S) : 0 < a := by
    obtain ⟨⟨l,e,hl,rfl⟩,_⟩ := h
    exact Nat.pow_pos hl.pos
  have add (a : ℕ) (h : a ∈ S) (j : ℕ) (hj : j ∈ T a) :
      0 < a*j ∧ ¬ a*j ∣ F (a*j) :=
    ⟨Nat.mul_pos (ha a h) hj.1, fun hd => hj.2 ((dvd_mul_right _ _).trans hd)⟩
  constructor
  · intro hi
    by_cases hs : S.Infinite
    · exact Or.inl hs
    have hs' : S.Finite := not_not.mp hs
    have hex : ∃ a ∈ S, (T a).Infinite := by
      by_contra! h
      apply hi
      refine (hs'.biUnion (t := fun a => (fun j => a*j) '' T a)
        (fun a hmem => (show (T a).Finite from h a hmem).image _)).subset ?_
      rintro n ⟨hn,hd⟩
      rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hd
      push Not at hd
      obtain ⟨l,k,hl,hln,hmiss⟩ := hd
      cases k with
      | zero => simp at hmiss
      | succ e =>
        have hseed : l^(e+1) ∈ S := ⟨⟨l,e,hl,rfl⟩,
          fun h => hmiss (h.trans (hF _ _ hln))⟩
        obtain ⟨j,hj⟩ := hln
        have hj0 : 0 < j := by by_contra! h; simp [hj,show j = 0 by omega] at hn
        exact Set.mem_iUnion₂.mpr ⟨_,hseed,j,⟨hj0,by rwa [← hj]⟩,hj.symm⟩
    obtain ⟨a,hmem,hinf⟩ := hex
    refine Or.inr ⟨a,hmem,?_⟩
    have hdown : ∀ n ∈ T a, ∀ j : ℕ, j ∣ n → j ∈ T a := by
      intro n hn j hd
      exact ⟨Nat.pos_of_dvd_of_pos hd hn.1,fun h => hn.2 (h.trans (hF _ _ (Nat.mul_dvd_mul_left a hd)))⟩
    rcases branches _ hinf hdown with h | ⟨s,hs,hsurv⟩
    · exact Or.inl (h.mono fun _ hh => ⟨hh.1,hh.2.2⟩)
    refine Or.inr ⟨s,hs,?_,fun j => (hsurv j).2⟩
    intro hsa
    obtain ⟨l,e,hl,he⟩ := hmem.1
    rw [he] at hsa
    have hsl : s = l := (Nat.prime_dvd_prime_iff_eq hs hl).mp (hs.dvd_of_dvd_pow hsa)
    subst l
    obtain ⟨B,hB⟩ := hs'.bddAbove
    have hh : a*s^B ∈ S := by
      refine ⟨⟨s,e+B,hs,?_⟩,(add a hmem _ (hsurv B)).2⟩
      rw [he, ← pow_add, show e+1+B = e+B+1 by omega]
    have hgt := Nat.lt_pow_self hs.one_lt (n := B)
    exact (not_lt_of_ge (hB hh)) (hgt.trans_le (Nat.le_mul_of_pos_left _ (ha a hmem)))
  · rintro (hs | ⟨a,hmem,h⟩)
    · exact hs.mono (fun a h => ⟨ha a h,h.2⟩)
    apply Set.infinite_of_not_bddAbove
    rw [not_bddAbove_iff]
    intro B
    rcases h with hi | ⟨s,hs,_,hj⟩
    · obtain ⟨s,hs,hgt⟩ := (not_bddAbove_iff.mp (mt BddAbove.finite hi)) B
      exact ⟨_,add a hmem s ⟨hs.1.pos,hs.2⟩, hgt.trans_le (Nat.le_mul_of_pos_left _ (ha a hmem))⟩
    · exact ⟨_,add a hmem (s^B) ⟨Nat.pow_pos hs.pos,hj B⟩,
        (Nat.lt_pow_self hs.one_lt).trans_le (Nat.le_mul_of_pos_left _ (ha a hmem))⟩

lemma coprime_gap {p q : ℕ} (hc : p.Coprime q) (hqp : q < p) {n : ℕ} (hn : 0 < n) :
    p.Coprime (p^n - q^n) ∧ q.Coprime (p^n - q^n) := by
  have hle := Nat.pow_le_pow_left hqp.le n
  have h := (hc.pow_left n).pow_right n
  exact ⟨(Nat.coprime_pow_left_iff hn _ _).mp ((Nat.coprime_self_sub_right hle).mpr h),
    (Nat.coprime_pow_left_iff hn _ _).mp ((Nat.coprime_sub_self_right hle).mpr h.symm)⟩

lemma fresh_prime {p q r s a j : ℕ} (hc : p.Coprime q) (hqp : q < p) (ha : 0 < a)
    (hs : s.Prime) (hr : r.Prime) (hd : r ∣ p^(a*s^(j+1)) - q^(a*s^(j+1)))
    (hold : ¬ r ∣ p^(a*s^j) - q^(a*s^j)) : s^(j+1) ∣ r-1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hn := Nat.mul_pos ha (Nat.pow_pos (n := j+1) hs.pos)
  have cp := coprime_gap hc hqp hn
  have hp : (p : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hr.coprime_iff_not_dvd.mp (cp.1.of_dvd_right hd).symm
  have hq : (q : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hr.coprime_iff_not_dvd.mp (cp.2.of_dvd_right hd).symm
  let z := ((p : ZMod r) / (q : ZMod r))^a
  have hz (i : ℕ) : orderOf z ∣ s^i ↔ r ∣ p^(a*s^i) - q^(a*s^i) := by
    rw [orderOf_dvd_iff_pow_eq_one]
    unfold z
    rw [← pow_mul, div_pow, div_eq_one_iff_eq (pow_ne_zero _ hq), ← Nat.cast_pow,
      ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
      Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hqp.le _)]
  obtain ⟨d,hle,he⟩ := (Nat.dvd_prime_pow hs).mp ((hz (j+1)).mpr hd)
  have heq : d = j+1 := by
    by_contra h
    exact hold ((hz j).mp (by rw [he]; exact pow_dvd_pow s (by omega)))
  rw [← heq, ← he]
  exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero _ (div_ne_zero hp hq))

/-- Past the last possible entry of l itself, only fresh primes that
are one modulo the enlarged index can destroy the witness. -/
lemma extend {p q l s e j : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (hl : l.Prime) (ho : Odd l) (hs : s.Prime) (hne : s ≠ l)
    (hbig : ¬ s^(j+1) ∣ l-1) :
    let a := l^(e+1)
    let D := fun n : ℕ => p^n - q^n
    (¬ a ∣ ord p q (a*s^j) p) →
    (∀ r : ℕ, r.Prime → r ∣ D (a*s^(j+1)) → ¬ r ∣ D (a*s^j) →
        a*s^(j+1) ∣ r-1 → ¬ a ∣ orderOf (p : ZMod r)) →
    ¬ a ∣ ord p q (a*s^(j+1)) p := by
  intro a D hprev hnew
  let m := a*s^j
  let n := a*s^(j+1)
  have hc := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have ha : 0 < a := Nat.pow_pos hl.pos
  have hm : 0 < m := Nat.mul_pos ha (Nat.pow_pos hs.pos)
  have hn : 0 < n := Nat.mul_pos ha (Nat.pow_pos hs.pos)
  have hrel : n = m*s := by unfold n m; rw [pow_succ,mul_assoc]
  have crit (b : ℕ) (hb : 0 < b) := local_criterion (x := p) (M := D b) (e := e)
    (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hqp hb.ne')) hp.pos (coprime_gap hc hqp hb).1 hl
  obtain ⟨ht,hram⟩ := (crit m hm).mp hprev
  apply (crit n hn).mpr
  constructor
  · intro r hr hd hdiv
    by_cases hold : r ∣ D m
    · exact ht r hr hold hdiv
    have hsdiv := fresh_prime hc hqp ha hs hr hd hold
    have hboth := (((Nat.coprime_primes hl hs).mpr hne.symm).pow_left (e+1)).pow_right (j+1)
    have hmiss := hnew r hr hd hold (hboth.mul_dvd_of_dvd_of_dvd hdiv hsdiv)
    apply orderOf_dvd_iff_pow_eq_one.mp
    apply truncate (k := (r-1).factorization l) hl _ hmiss
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact order_dvd_iff.mpr
      (Nat.ModEq.pow_card_sub_one_eq_one hr ((coprime_gap hc hqp hn).1.of_dvd_right hd))
  · have hfac : (D n).factorization l = (D m).factorization l := by
      rw [Nat.factorization_def _ hl, Nat.factorization_def _ hl]
      by_cases hmL : l ∣ D m
      · let _ : Fact l.Prime := ⟨hl⟩
        have hpL := hl.coprime_iff_not_dvd.mp ((coprime_gap hc hqp hm).1.of_dvd_right hmL).symm
        have h := padicValNat.pow_sub_pow ho (Nat.pow_lt_pow_left hqp hm.ne') hmL
          (fun h => hpL (hl.dvd_of_dvd_pow h)) hs.ne_zero
        have hls : ¬ l ∣ s := fun h => hne ((Nat.prime_dvd_prime_iff_eq hl hs).mp h).symm
        unfold D
        rw [hrel,pow_mul p m s,pow_mul q m s,h,padicValNat.eq_zero_of_not_dvd hls,add_zero]
      · have hnL : ¬ l ∣ D n := by
          intro hd
          exact hbig (fresh_prime hc hqp ha hs hl hd hmL)
        rw [padicValNat.eq_zero_of_not_dvd hnL, padicValNat.eq_zero_of_not_dvd hmL]
    have proj : ordProj[l] (D n) = ordProj[l] (D m) := congrArg (l ^ ·) hfac
    rw [proj]
    exact hram

/-- Translate the parent local formulation back into a statement about
failures of divisibility, keeping the restriction on dyadic seeds. -/
lemma parent_iff : OMA.R_mo_508497_R2.H2 ↔
    ∀ p q : ℕ, p.Prime → q.Prime → q < p →
    let F := fun n => ord p q n p
    let S := {a : ℕ | (∃ l e : ℕ, l.Prime ∧ a = l^(e+1)) ∧ ¬ a ∣ F a}
    S.Nonempty → (∀ a ∈ S, Odd a) → {n : ℕ | 0 < n ∧ ¬ n ∣ F n}.Infinite := by
  unfold OMA.R_mo_508497_R2.H2
  refine forall_congr' fun p => forall_congr' fun q => forall_congr' fun hp =>
    forall_congr' fun hq => forall_congr' fun hqp => ?_
  let test := fun (x ℓ e n : ℕ) =>
    ∀ r : ℕ, r.Prime → r ∣ p ^ n - q ^ n → ℓ ^ (e + 1) ∣ r - 1 →
      (x : ZMod r) ^ (ℓ ^ e * ordCompl[ℓ] (r - 1)) = 1
  let seed := fun (x ℓ e : ℕ) =>
    test x ℓ e (ℓ ^ (e + 1)) ∧
    (ℓ ∣ p - q →
      if ℓ = 2 then
        let s := padicValNat 2 (p - q) + padicValNat 2 (p + q)
        if e = 0 then s ≤ padicValNat 2 (x - 1)
        else s < padicValNat 2 (x - 1) + padicValNat 2 (x + 1)
      else padicValNat ℓ (p - q) < padicValNat ℓ (x ^ (ℓ - 1) - 1))
  let bad := fun (x : ℕ) => {n : ℕ | 1 ≤ n ∧ ∃ ℓ e : ℕ, ℓ.Prime ∧ ℓ ^ (e + 1) ∣ n ∧
    test x ℓ e n ∧ (x : ZMod (ordProj[ℓ] (p ^ n - q ^ n))) ^ (ℓ ^ e * (ℓ - 1)) = 1}
  let F := fun n => ord p q n p
  let S := {a : ℕ | (∃ l e : ℕ, l.Prime ∧ a = l^(e+1)) ∧ ¬ a ∣ F a}
  have hc := (Nat.coprime_primes hp hq).mpr hqp.ne'
  have crit (n : ℕ) (hn : 0 < n) (l e : ℕ) (hl : l.Prime) :
      (¬ l^(e+1) ∣ F n) ↔ test p l e n ∧
      (p : ZMod (ordProj[l] (p^n - q^n)))^(l^e*(l-1)) = 1 :=
    local_criterion (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hqp hn.ne'))
      hp.pos (coprime_gap hc hqp hn).1 hl
  have se (l e : ℕ) (hl : l.Prime) : (¬ l^(e+1) ∣ F (l^(e+1))) ↔ seed p l e := by
    have cp := (Nat.coprime_self_sub_right hqp.le).mpr hc
    exact (crit _ (Nat.pow_pos hl.pos) l e hl).trans
      (and_congr_right' (seed_ramification hqp cp hp.one_lt cp hl))
  have eb : bad p = {n : ℕ | 0 < n ∧ ¬ n ∣ F n} := by
    ext n
    constructor
    · rintro ⟨hn,l,e,hl,hd,ht⟩
      exact ⟨hn, fun h => (crit n hn l e hl).mpr ht (hd.trans h)⟩
    · rintro ⟨hn,h⟩
      rw [Nat.dvd_iff_prime_pow_dvd_dvd] at h
      push Not at h
      obtain ⟨l,k,hl,hd,hk⟩ := h
      cases k with
      | zero => simp at hk
      | succ e => exact ⟨hn,l,e,hl,hd,(crit n hn l e hl).mp hk⟩
  change ((¬ ∃ e, seed p 2 e) → (∃ l e, Nat.Prime l ∧ Odd l ∧ seed p l e) →
    (bad p).Infinite) ↔ S.Nonempty → (∀ a ∈ S, Odd a) → {n : ℕ | 0 < n ∧ ¬ n ∣ F n}.Infinite
  rw [eb]
  constructor
  · rintro h ⟨a,ha⟩ ho
    apply h
    · rintro ⟨e,he⟩
      have hodd := ho _ ⟨⟨2,e,Nat.prime_two,rfl⟩,(se _ e Nat.prime_two).mpr he⟩
      exact (Nat.not_even_iff_odd.mpr hodd) (even_two.pow_of_ne_zero (Nat.succ_ne_zero e))
    · obtain ⟨⟨l,e,hl,rfl⟩,hmiss⟩ := ha
      exact ⟨l,e,hl,hl.odd_of_ne_two (by
        intro he
        subst l
        have hodd := ho _ ⟨⟨2,e,hl,rfl⟩,hmiss⟩
        exact (Nat.not_even_iff_odd.mpr hodd) (even_two.pow_of_ne_zero (Nat.succ_ne_zero e))),
        (se l e hl).mp hmiss⟩
  · rintro h htwo ⟨l,e,hl,_,he⟩
    apply h ⟨_,⟨l,e,hl,rfl⟩,(se l e hl).mpr he⟩
    rintro _ ⟨⟨r,j,hr,rfl⟩,hm⟩
    apply Odd.pow
    apply hr.odd_of_ne_two
    rintro rfl
    exact htwo ⟨j,(se 2 j hr).mp hm⟩

lemma monotone_orders (p q m n : ℕ) (hd : m ∣ n) :
    ord p q m p ∣ ord p q n p :=
  order_mono (Nat.pow_sub_pow_dvd_pow_sub_pow p q hd)

/-- The restricted arithmetic alternative is also necessary. -/
theorem necessary (h : OMA.R_mo_508497_R2.H2) : H2 := by
  intro p q hp hq hqp F S D fresh hfin hne ho
  have hi := parent_iff.mp h p q hp hq hqp hne ho
  have hh := (sparse F (monotone_orders p q)).mp hi
  rcases hh with hi | ⟨a,ha,ht⟩
  · exact (hi hfin).elim
  obtain ⟨l,e,hl,he⟩ := ha.1
  refine ⟨l,e,hl,?_⟩
  subst a
  let a := l^(e+1)
  have hf (s j : ℕ) (hmiss : ¬ a ∣ F (a*s^(j+1))) : fresh a s j := by
    intro r _ hd _ _ hdiv
    exact hmiss (hdiv.trans (order_mono hd))
  refine And.intro ha ?_
  rcases ht with hi | ⟨s,hs,hsa,hsurv⟩
  · left
    apply Set.infinite_of_not_bddAbove
    rw [not_bddAbove_iff]
    intro B
    obtain ⟨s,hs,hg⟩ := (not_bddAbove_iff.mp (mt BddAbove.finite hi)) (max B l)
    exact ⟨s,⟨hs.1,by omega,hf s 0 (by simpa only [Nat.zero_add,pow_one,a] using hs.2)⟩,by omega⟩
  · right
    have hsl : s ≠ l := by
      rintro rfl
      exact hsa (dvd_pow_self _ (Nat.succ_ne_zero _))
    exact ⟨s,hs,hsl,hsurv ((l-1).factorization s),fun j _ => hf s j (hsurv (j+1))⟩

theorem main : H1 → H2 → OMA.R_mo_508497_R2.H2 := by
  intro h1 h2
  apply parent_iff.mpr
  intro p q hp hq hqp F S hne ho
  apply (h1 F (monotone_orders p q)).mpr
  by_cases hi : S.Infinite
  · exact Or.inl hi
  have hfin : S.Finite := not_not.mp hi
  obtain ⟨l,e,hl,h⟩ := h2 p q hp hq hqp hfin hne ho
  let a := l^(e+1)
  have ha : a ∈ S := h.1
  have hol : Odd l := hl.odd_of_ne_two (by
    intro h2
    subst l
    exact (Nat.not_even_iff_odd.mpr (ho a ha)) (even_two.pow_of_ne_zero (Nat.succ_ne_zero e)))
  refine Or.inr ⟨a,ha,?_⟩
  rcases h.2 with hi | ⟨s,hs,hsl,hstart,hstep⟩
  · left
    refine hi.mono ?_
    rintro s ⟨hs,hg,hfresh⟩
    refine ⟨hs,?_⟩
    have hm : ¬ a ∣ F (a*s^0) := by simpa using ha.2
    have hlarge : ¬ s^(0+1) ∣ l-1 := by
      intro hd
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl.one_lt) hd
      simp only [Nat.zero_add,pow_one] at this
      omega
    have he := extend (e := e) (j := 0) hp hq hqp hl hol hs hg.ne'
      hlarge hm hfresh
    simpa only [Nat.zero_add,pow_one,a,F] using he
  · right
    have hsna : ¬ s ∣ a :=
      fun h => hsl ((Nat.prime_dvd_prime_iff_eq hs hl).mp (hs.dvd_of_dvd_pow h))
    refine ⟨s,hs,hsna,?_⟩
    intro j
    rcases le_total j ((l-1).factorization s) with hle|hge
    · intro h
      exact hstart (h.trans (monotone_orders p q _ _ (Nat.mul_dvd_mul_left a (pow_dvd_pow s hle))))
    · induction j, hge using Nat.le_induction with
      | base => exact hstart
      | succ j hj ih =>
        have hg : ¬ s^(j+1) ∣ l-1 := by
          rw [hs.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hl.one_lt)]
          omega
        exact extend hp hq hqp hl hol hs hsl hg ih (hstep j hj)

end OMA.R_mo_508497_R2_H2_R1
