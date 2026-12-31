import OMAStatements.S_oeis_a256366

/-!
# Coverage and the two possible obstructions to ordered prime debuts

This proves coverage unconditionally. For the ordering, consider the first
multiple of a prime p > 7. We show it is p*q for the incoming gcd q.
A smaller competing term z = q*k below p two steps later would have
been chosen already, unless one of the two previous entries blocked it.
H1 and H2 ask for an earlier window admitting z in each of these cases.
Any prime gcd at that earlier window suffices, even a prime other than q.
These are sufficient conditions for order. Their conclusions concern only
windows *before* the first multiple of p.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f21aba5076513847bef3d0cd8965132dfd9d1dfb/reductions/oeis-a256366.R1.lean
-- Credit: @brennanmceachran
namespace OMA.R_oeis_a256366_R2
open OMA.S_oeis_a256366 Finset

private theorem step_cons (l : List ℕ) : step l = (step l).headI :: l := by
  cases l with
  | nil => rfl
  | cons x l =>
    cases l with
    | nil => rfl
    | cons y rest =>
      simp only [step]
      split <;> rfl

private theorem hist (n : ℕ) : L (n+1) = A (n+1) :: L n := step_cons _
private theorem length_hist (n : ℕ) : (L n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hist, ih]

private theorem in_hist {v n : ℕ} : v ∈ L n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ A i = v := by
  induction n with
  | zero => simp [L]
  | succ n ih =>
    rw [hist, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i,hi,hi',he⟩)
      · exact ⟨_,by omega,le_rfl,rfl⟩
      · exact ⟨i,hi,by omega,he⟩
    · rintro ⟨i,hi,hi',he⟩
      rcases Nat.lt_or_eq_of_le hi' with h | rfl
      · exact Or.inr ⟨i, hi, by omega, he⟩
      · exact Or.inl he.symm

private theorem greedy (n : ℕ) : A (n+4) = sInf (({m : ℕ | m ∉ L (n+3) ∧ (Nat.gcd (A (n+2)) m).Prime ∧ Nat.Coprime (A (n+3)) m} : Set ℕ)) := by
  have hh := length_hist (n+3)
  rw [hist (n+2), hist (n+1)] at hh
  change (step (L (n+3))).headI = _
  rw [hist (n+2), hist (n+1)]
  simp only [step, hh, show ¬ n+3 < 3 by omega, if_false]
  rfl

private theorem extendible {n : ℕ} (hy : 2 ≤ A (n+2)) (hx : 2 ≤ A (n+3))
    (hc : Nat.Coprime (A (n+2)) (A (n+3))) : (({m : ℕ | m ∉ L (n+3) ∧ (Nat.gcd (A (n+2)) m).Prime ∧ Nat.Coprime (A (n+3)) m} : Set ℕ)).Nonempty := by
  classical
  let M := (range (n+4)).sup A
  have bound {j : ℕ} (hj : j < n+4) : A j ≤ M := le_sup (f := A) (mem_range.mpr hj)
  obtain ⟨P,hP,primeP⟩ := Nat.exists_infinite_primes (M+1)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (by omega : A (n+2) ≠ 1)
  have cpy := primeP.coprime_iff_not_dvd.mpr (fun d =>
    (Nat.lt_of_le_of_lt (bound (by omega)) (by omega : M < P)).not_ge (Nat.le_of_dvd (by omega : 0 < A (n+2)) d))
  have cpx := primeP.coprime_iff_not_dvd.mpr (fun d =>
    (Nat.lt_of_le_of_lt (bound (by omega)) (by omega : M < P)).not_ge (Nat.le_of_dvd (by omega : 0 < A (n+3)) d))
  refine ⟨P*q, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨i,_,hi,eq⟩ := in_hist.mp h
    have bb := bound (j := i) (by omega)
    have := Nat.le_mul_of_pos_right P hq.pos
    omega
  · rwa [Nat.gcd_comm, Nat.gcd_mul_of_coprime_of_dvd cpy dq]
  · exact cpx.symm.mul_right (hc.of_dvd_left dq).symm

private theorem properties (n : ℕ) : 2 ≤ A (n+2) ∧ 2 ≤ A (n+3) ∧
    Nat.Coprime (A (n+2)) (A (n+3)) ∧ A (n+4) ∈ ({m : ℕ | m ∉ L (n+3) ∧ (Nat.gcd (A (n+2)) m).Prime ∧ Nat.Coprime (A (n+3)) m} : Set ℕ) := by
  have step_spec (k : ℕ) (hy : 2 ≤ A (k+2)) (hx : 2 ≤ A (k+3))
      (c : Nat.Coprime (A (k+2)) (A (k+3))) : A (k+4) ∈ ({m : ℕ | m ∉ L (k+3) ∧ (Nat.gcd (A (k+2)) m).Prime ∧ Nat.Coprime (A (k+3)) m} : Set ℕ) := by
    rw [greedy]; exact Nat.sInf_mem (extendible hy hx c)
  induction n with
  | zero =>
    have hy : A 2 = 2 := rfl
    have hx : A 3 = 3 := rfl
    have cp : Nat.Coprime (A 2) (A 3) := by rw [hy,hx]; decide
    have hx2 : 2 ≤ A 3 := by omega
    exact ⟨hy.ge,hx2,cp,step_spec 0 hy.ge hx2 cp⟩
  | succ k ih =>
    obtain ⟨hy,hx,_,_,prime,c⟩ := ih
    have hz : 2 ≤ A (k+4) := by
      by_contra! small
      interval_cases h : A (k+4) <;> simp_all [Nat.Coprime, Nat.not_prime_one]
    exact ⟨hx,hz,c,step_spec (k+1) hx hz c⟩

private theorem late_large (B : ℕ) : ∃ N, ∀ n ≥ N, B < A (n+4) := by
  let f := fun n => A (n+4)
  have neq {i j : ℕ} (hlt : i < j) : f i ≠ f j := by
    intro h
    apply (properties j).2.2.2.1
    exact in_hist.mpr ⟨i+4,by omega,by omega,h⟩
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with l | e | l
    · exact (neq l eq).elim
    · exact e
    · exact (neq l eq.symm).elim
  exact Filter.eventually_atTop.mp (inj.nat_tendsto_atTop.eventually_gt_atTop B)

/-- A direct uniform version of the Yellowstone argument. If p disappears,
choose P = p^e beyond the whole initial segment. Every later transition
from y admits the fresh candidate P*q for every prime q dividing y.
Once the output exceeds P², no such q can be at most P. Applying this
again to the output, it must itself be prime. Two successive outputs on
the same parity would then be equal, contrary to the greedy rule.
See Applegate et al., https://arxiv.org/abs/1501.01669 and the prior
occurrence result credited in A256366.R1 to @brennanmceachran. -/
theorem recurrence : ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ i ≥ N, p ∣ A (i+2) := by
  intro p hp N
  by_contra! h
  let M := (range (N+2)).sup A
  let P := p^(M+1)
  have hP : M < P := by
    have H (k : ℕ) : k < p^k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ]; nlinarith [hp.two_le]
    exact lt_trans (by omega : M < M+1) (H _)
  have dP : p ∣ P := by unfold P; rw [pow_succ]; exact dvd_mul_left _ _
  have fresh {q j : ℕ} (hq : q.Prime) : P*q ∉ L j := by
    intro mem
    obtain ⟨i,hi,_,he⟩ := in_hist.mp mem
    by_cases sm : i < N+2
    · have hle : A i ≤ M := le_sup (f := A) (mem_range.mpr sm)
      have := Nat.le_mul_of_pos_right P hq.pos
      omega
    · apply h (i-2) (by omega)
      rw [Nat.sub_add_cancel (by omega), he]
      exact dP.trans (dvd_mul_right _ _)
  have bound (n : ℕ) (hn : N ≤ n) {q : ℕ} (hq : q.Prime)
      (dq : q ∣ A (n+2)) : A (n+4) ≤ P*q := by
    have cp (i : ℕ) (hi : N ≤ i) : Nat.Coprime P (A (i+2)) :=
      (hp.coprime_iff_not_dvd.mpr (h i hi)).pow_left _
    rw [greedy]
    apply Nat.sInf_le (s := ({m : ℕ | m ∉ L (n+3) ∧ (Nat.gcd (A (n+2)) m).Prime ∧ Nat.Coprime (A (n+3)) m} : Set ℕ))
    refine ⟨fresh hq, ?_, ?_⟩
    · rwa [Nat.gcd_comm, Nat.gcd_mul_of_coprime_of_dvd (cp n hn) dq]
    · exact (cp (n+1) (by omega)).symm.mul_right ((properties n).2.2.1.of_dvd_left dq).symm
  obtain ⟨K,hK⟩ := late_large (P*P)
  have prime (n : ℕ) (hn : N ≤ n) (hk : K ≤ n) : (A (n+4)).Prime := by
    let s := a (n+2)
    have ps : s.Prime := (properties n).2.2.2.2.1
    have ds : s ∣ A (n+2) := Nat.gcd_dvd_left ..
    have dt : s ∣ A (n+4) := Nat.gcd_dvd_right ..
    have upper := bound n hn ps ds
    obtain ⟨u,hu⟩ := dt
    by_cases he : u = 1
    · rwa [hu, he, mul_one]
    obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd he
    have ule : u ≤ P := by
      rw [hu, mul_comm P] at upper
      exact Nat.le_of_mul_le_mul_left upper ps.pos
    have upos : 0 < u := by
      have hh : 2 ≤ A (n+4) := (properties (n+2)).1
      by_contra! hz
      rw [show u = 0 by omega, mul_zero] at hu
      omega
    have d : q ∣ A (n+4) := by rw [hu]; exact dq.trans (dvd_mul_left _ _)
    exact False.elim ((hK (n+2) (by omega)).not_ge
      ((bound (n+2) (by omega) hq d).trans (Nat.mul_le_mul_left P ((Nat.le_of_dvd upos dq).trans ule))))
  let n := N + K
  have ps : (a (n+4)).Prime := (properties (n+2)).2.2.2.2.1
  have e1 : a (n+4) = A (n+4) :=
    (Nat.prime_dvd_prime_iff_eq ps (prime n (by unfold n; omega) (by unfold n; omega))).mp (Nat.gcd_dvd_left ..)
  have e2 : a (n+4) = A (n+6) :=
    (Nat.prime_dvd_prime_iff_eq ps (prime (n+2) (by unfold n; omega) (by unfold n; omega))).mp (Nat.gcd_dvd_right ..)
  exact (properties (n+2)).2.2.2.1 (in_hist.mpr ⟨n+4, by omega, by omega, e1.symm.trans e2⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f21aba5076513847bef3d0cd8965132dfd9d1dfb/reductions/oeis-a256366.R1.lean
-- Credit: @brennanmceachran
theorem every_prime_occurs (recurrence : ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ i ≥ N, p ∣ A (i+2)) {p : ℕ} (hp : p.Prime) : ∃ k ≥ 2, a k = p := by
  by_contra! missing
  have unused (n : ℕ) : p ∉ L n := by
    intro mem
    obtain ⟨j,hj,_,e⟩ := in_hist.mp mem
    match j with
    | 0 => omega
    | 1 => exact hp.ne_one e.symm
    | 2 | 3 =>
      first
      | exact missing 2 (by decide) ((Nat.prime_dvd_prime_iff_eq (properties 0).2.2.2.2.1 hp).mp
          (e ▸ (Nat.gcd_dvd_left (A 2) (A 4))))
      | exact missing 3 (by decide) ((Nat.prime_dvd_prime_iff_eq (properties 1).2.2.2.2.1 hp).mp
          (e ▸ (Nat.gcd_dvd_left (A 3) (A 5))))
    | i+4 =>
      apply missing (i+2) (by omega)
      apply (Nat.prime_dvd_prime_iff_eq (properties i).2.2.2.2.1 hp).mp
      rw [← e]
      exact Nat.gcd_dvd_right .. 
  obtain ⟨N,hN⟩ := late_large p
  obtain ⟨i,hi,d⟩ := recurrence p hp N
  apply (hN i hi).not_ge
  rw [greedy]
  apply Nat.sInf_le (s := ({m : ℕ | m ∉ L (i+3) ∧ (Nat.gcd (A (i+2)) m).Prime ∧ Nat.Coprime (A (i+3)) m} : Set ℕ))
  exact ⟨unused _, by rwa [Nat.gcd_eq_right d], ((properties i).2.2.1.of_dvd_left d).symm⟩

/-- At the first entry divisible by a fresh prime q, every smaller prime has
appeared as a divisor strictly earlier. The replacement argument in the
OEIS A256366 comment is due to Danny Rorabaugh (2015). -/
theorem earlier_divisor {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p < q) (lo : 2 ≤ n) (dq : q ∣ A n) :
    ∃ i, 2 ≤ i ∧ i < n ∧ p ∣ A i := by
  by_contra! missing
  have noP {j : ℕ} (hj : 1 ≤ j) (hj' : j < n) : ¬p ∣ A j := by
    rcases eq_or_lt_of_le hj with e | h
    · subst j; exact fun d => hp.not_dvd_one d
    · exact missing j (by omega) hj'
  have noQ (j : ℕ) (h : 2 ≤ j) (hj : j ≤ n) : ¬q ∣ A j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hit
      by_cases sm : j ≤ 3
      · interval_cases j
        · change q ∣ 2 at hit
          have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hit
          have := hp.two_le; omega
        · change q ∣ 3 at hit
          have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hit
          have hp2 : p = 2 := by have := hp.two_le; omega
          exact noP (j := 2) (by decide) (by omega) (by rw [hp2]; exact dvd_refl 2)
      obtain ⟨k,rfl⟩ : ∃ k, j=k+4 := ⟨j-4,by omega⟩
      let s := a (k+2)
      have ps : s.Prime := (properties k).2.2.2.2.1
      have ds : s ∣ A (k+2) := Nat.gcd_dvd_left ..
      have dt : s ∣ A (k+4) := Nat.gcd_dvd_right ..
      have dis : q ≠ s := fun eq => ih (k+2) (by omega) (by omega) (by omega) (eq ▸ ds)
      have both := ((Nat.coprime_primes hq ps).mpr dis).mul_dvd_of_dvd_of_dvd hit dt
      have pos : 2 ≤ A (k+4) := (properties (k+2)).1
      have lower := Nat.le_of_dvd (by omega : 0 < A (k+4)) both
      have member : p*s ∈ ({m : ℕ | m ∉ L (k+3) ∧ (Nat.gcd (A (k+2)) m).Prime ∧ Nat.Coprime (A (k+3)) m} : Set ℕ) := by
        refine ⟨?_,?_,?_⟩
        · intro mem
          obtain ⟨t,ht,ht',he⟩ := in_hist.mp mem
          exact noP ht (by omega) (he ▸ dvd_mul_right p s)
        · rw [Nat.gcd_comm, Nat.gcd_mul_of_coprime_of_dvd
            (hp.coprime_iff_not_dvd.mpr (noP (by omega) (by omega))) ds]
          exact ps
        · exact (hp.coprime_iff_not_dvd.mpr (noP (by omega) (by omega))).symm.mul_right
            ((properties k).2.2.1.of_dvd_left ds).symm
      have upper : A (k+4) ≤ p*s := by rw [greedy]; exact Nat.sInf_le member
      exact (Nat.mul_lt_mul_of_pos_right lt ps.pos).not_ge (lower.trans upper)
  exact noQ n lo le_rfl dq

/-- Any counterexample to first-gcd ordering must involve a smaller prime
whose very first multiple fails to transmit it across the next two slots. -/
theorem delayed_of_inversion {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hlt : p < q) (hk : 2 ≤ k) (eq : a k = q)
    (miss : ∀ j, 2 ≤ j → j < k → a j ≠ p) :
    ∃ t, 2 ≤ t ∧ t < k ∧ p ∣ A t ∧
      (∀ j, 2 ≤ j → j < t → ¬p ∣ A j) ∧ a t ≠ p ∧ A (t+2) < p := by
  classical
  have dq : q ∣ A k := eq ▸ Nat.gcd_dvd_left (A k) (A (k+2))
  let F (t : ℕ) := 2 ≤ t ∧ t < k ∧ p ∣ A t
  have ex : ∃ t, F t := earlier_divisor hp hq hlt hk dq
  let t := Nat.find ex
  obtain ⟨ht,htk,dt⟩ := Nat.find_spec ex
  change 2 ≤ t at ht
  change t < k at htk
  change p ∣ A t at dt
  have first (j : ℕ) (j2 : 2 ≤ j) (jt : j < t) : ¬p ∣ A j :=
    fun d => (Nat.find_min ex jt) ⟨j2,by omega,d⟩
  have differing := miss t ht htk
  refine ⟨t, ht, htk, dt, first, differing, ?_⟩
  obtain ⟨i,hi⟩ : ∃ i, t=i+2 := ⟨t-2,by omega⟩
  rw [hi] at first differing dt ⊢
  have unused : p ∉ L (i+3) := by
    intro mem
    obtain ⟨j,hj,hj',ej⟩ := in_hist.mp mem
    have divj : p ∣ A j := ej ▸ dvd_refl _
    by_cases old : j < i+2
    · rcases eq_or_lt_of_le hj with e | e
      · subst j; exact hp.not_dvd_one divj
      · exact first j (by omega) old divj
    rcases (by omega : j = i+2 ∨ j = i+3) with e | e
    · subst j
      have prime := (properties i).2.2.2.2.1
      apply differing
      apply (Nat.prime_dvd_prime_iff_eq prime hp).mp
      exact ej ▸ Nat.gcd_dvd_left (A (i+2)) (A (i+4))
    · subst j
      have c := ((properties i).2.2.1.of_dvd_left dt).of_dvd_right divj
      exact hp.ne_one (by simpa [Nat.Coprime] using c)
  have le : A (i+4) ≤ p := by
    rw [greedy]; apply Nat.sInf_le (s := ({m : ℕ | m ∉ L (i+3) ∧ (Nat.gcd (A (i+2)) m).Prime ∧ Nat.Coprime (A (i+3)) m} : Set ℕ))
    exact ⟨unused,by rwa [Nat.gcd_eq_right dt],((properties i).2.2.1.of_dvd_left dt).symm⟩
  apply lt_of_le_of_ne le
  intro e
  apply differing
  change Nat.gcd (A (i+2)) (A (i+4)) = p
  rw [e, Nat.gcd_eq_right dt]

private theorem certified_step (x y z : ℕ) (l : List ℕ)
    (len : 3 ≤ (x :: y :: l).length)
    (ok : z ∉ x :: y :: l ∧ (Nat.gcd y z).Prime ∧ Nat.gcd x z = 1)
    (minimal : ∀ w : Fin z, ¬(w.val ∉ x :: y :: l ∧
      (Nat.gcd y w.val).Prime ∧ Nat.gcd x w.val = 1)) :
    step (x :: y :: l) = z :: x :: y :: l := by
  let S := {v : ℕ | v ∉ x :: y :: l ∧ (Nat.gcd y v).Prime ∧ Nat.gcd x v = 1}
  have present : sInf S ∈ S := Nat.sInf_mem ⟨z,ok⟩
  have e : sInf S = z := le_antisymm (Nat.sInf_le ok) (Nat.le_of_not_gt
    (fun small => minimal ⟨_,small⟩ present))
  simp only [step,not_lt.mpr len,if_false]
  exact congrArg (fun v => v :: x :: y :: l) e

private theorem prefix3 : L 3 = [3,2,1] := rfl
private theorem prefix4 : L 4 = [4, 3, 2, 1] := by
  change step (L 3) = _
  rw [prefix3]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix5 : L 5 = [9, 4, 3, 2, 1] := by
  change step (L 4) = _
  rw [prefix4]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix6 : L 6 = [10, 9, 4, 3, 2, 1] := by
  change step (L 5) = _
  rw [prefix5]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix7 : L 7 = [21, 10, 9, 4, 3, 2, 1] := by
  change step (L 6) = _
  rw [prefix6]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix8 : L 8 = [5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 7) = _
  rw [prefix7]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix9 : L 9 = [6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 8) = _
  rw [prefix8]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix10 : L 10 = [25, 6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 9) = _
  rw [prefix9]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix11 : L 11 = [8, 25, 6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 10) = _
  rw [prefix10]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix12 : L 12 = [15, 8, 25, 6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 11) = _
  rw [prefix11]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix13 : L 13 = [14, 15, 8, 25, 6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 12) = _
  rw [prefix12]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix14 : L 14 = [27, 14, 15, 8, 25, 6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 13) = _
  rw [prefix13]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)
private theorem prefix15 : L 15 = [7, 27, 14, 15, 8, 25, 6, 5, 21, 10, 9, 4, 3, 2, 1] := by
  change step (L 14) = _
  rw [prefix14]
  exact certified_step _ _ _ _ (by decide) (by decide) (by decide)

private theorem small_order {p q k : ℕ} (hp : p.Prime) (small : p ≤ 7)
    (lt : p < q) (hk : 2 ≤ k) (eq : a k = q) : ∃ j, 2 ≤ j ∧ j < k ∧ a j = p := by
  have g2 : a 2 = 2 := by
    change Nat.gcd (L 2).headI (L 4).headI = _
    rw [show L 2 = [2,1] by rfl, prefix4]
    decide
  have g3 : a 3 = 3 := by
    change Nat.gcd (L 3).headI (L 5).headI = _
    rw [prefix3, prefix5]
    decide
  have g4 : a 4 = 2 := by
    change Nat.gcd (L 4).headI (L 6).headI = _
    rw [prefix4, prefix6]
    decide
  have g5 : a 5 = 3 := by
    change Nat.gcd (L 5).headI (L 7).headI = _
    rw [prefix5, prefix7]
    decide
  have g6 : a 6 = 5 := by
    change Nat.gcd (L 6).headI (L 8).headI = _
    rw [prefix6, prefix8]
    decide
  have g7 : a 7 = 3 := by
    change Nat.gcd (L 7).headI (L 9).headI = _
    rw [prefix7, prefix9]
    decide
  have g8 : a 8 = 5 := by
    change Nat.gcd (L 8).headI (L 10).headI = _
    rw [prefix8, prefix10]
    decide
  have g9 : a 9 = 2 := by
    change Nat.gcd (L 9).headI (L 11).headI = _
    rw [prefix9, prefix11]
    decide
  have g10 : a 10 = 5 := by
    change Nat.gcd (L 10).headI (L 12).headI = _
    rw [prefix10, prefix12]
    decide
  have g11 : a 11 = 2 := by
    change Nat.gcd (L 11).headI (L 13).headI = _
    rw [prefix11, prefix13]
    decide
  have g12 : a 12 = 3 := by
    change Nat.gcd (L 12).headI (L 14).headI = _
    rw [prefix12, prefix14]
    decide
  have g13 : a 13 = 7 := by
    change Nat.gcd (L 13).headI (L 15).headI = _
    rw [prefix13, prefix15]
    decide
  have possibilities : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
    interval_cases p <;> first | decide | contradiction
  rcases possibilities with rfl | rfl | rfl | rfl
  · refine ⟨2,by decide,?_,g2⟩
    by_contra! h
    interval_cases k <;> omega
  · refine ⟨3,by decide,?_,g3⟩
    by_contra! h
    interval_cases k <;> omega
  · refine ⟨6,by decide,?_,g6⟩
    by_contra! h
    interval_cases k <;> omega
  · refine ⟨13,by decide,?_,g13⟩
    by_contra! h
    interval_cases k <;> omega


theorem coverage : ∀ p : ℕ, p.Prime → ∃ k ≥ 2, a k = p := fun _ hp => every_prime_occurs recurrence hp

/-- The immediately preceding term blocks the cofactor. -/
def H1 : Prop := ∀ n p q k : ℕ, p.Prime → 7 < p → q = a (n+2) →
    A (n+4) = p*q → (∀ j, 2 ≤ j → j < n+4 → ¬p ∣ A j) →
    2 ≤ k → q*k < p → Nat.Coprime (A (n+5)) k →
    ¬ Nat.Coprime (A (n+3)) k →
    ∃ i : ℕ, i < n ∧ (Nat.gcd (A (i+2)) (q*k)).Prime ∧
      Nat.Coprime (A (i+3)) (q*k) ∧ q*k ≤ A (i+4)

/-- The term two steps back shares an extra factor. -/
def H2 : Prop := ∀ n p q k : ℕ, p.Prime → 7 < p → q = a (n+2) →
    A (n+4) = p*q → (∀ j, 2 ≤ j → j < n+4 → ¬p ∣ A j) →
    2 ≤ k → q*k < p → Nat.Coprime (A (n+5)) k →
    Nat.Coprime (A (n+3)) k → ¬ Nat.Coprime (A (n+2) / q) k →
    ∃ i : ℕ, i < n ∧ (Nat.gcd (A (i+2)) (q*k)).Prime ∧
      Nat.Coprime (A (i+3)) (q*k) ∧ q*k ≤ A (i+4)

/-- A later output cannot have qualified at a window with a larger output. -/
private theorem not_qualified (i j : ℕ) (hlt : i < j)
    (hg : (Nat.gcd (A (i+2)) (A (j+4))).Prime)
    (hc : Nat.Coprime (A (i+3)) (A (j+4))) : A (i+4) < A (j+4) := by
  have unused : A (j+4) ∉ L (i+3) := by
    intro hm
    obtain ⟨r,hr,hr',he⟩ := in_hist.mp hm
    exact (properties j).2.2.2.1 (in_hist.mpr ⟨r,hr,by omega,he⟩)
  have le : A (i+4) ≤ A (j+4) := by
    rw [greedy]
    apply Nat.sInf_le (s := ({m : ℕ | m ∉ L (i+3) ∧ (Nat.gcd (A (i+2)) m).Prime ∧ Nat.Coprime (A (i+3)) m} : Set ℕ))
    exact ⟨unused,hg,hc⟩
  exact lt_of_le_of_ne le (fun h => (properties j).2.2.2.1 (in_hist.mpr ⟨i+4,by omega,by omega,h⟩))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256366.main := by
  intro h1 h2
  refine ⟨coverage, ?_⟩
  intro p r hp hr hpr l hl heq
  by_cases small : p ≤ 7
  · exact small_order hp small hpr hl heq
  by_contra! miss
  obtain ⟨t,ht,_,dp,first,_,drop⟩ := delayed_of_inversion hp hr hpr hl heq miss
  have ht4 : 4 ≤ t := by
    by_contra! hs
    have hle := Nat.le_of_dvd (by have := (properties (t-2)).1; rw [Nat.sub_add_cancel ht] at this; omega : 0 < A t) dp
    interval_cases t
    · change p ≤ 2 at hle; omega
    · change p ≤ 3 at hle; omega
  obtain ⟨n,rfl⟩ : ∃ n, t = n+4 := ⟨t-4,by omega⟩
  let q := a (n+2)
  have hq : q.Prime := (properties n).2.2.2.2.1
  have dy : q ∣ A (n+2) := Nat.gcd_dvd_left ..
  have dt : q ∣ A (n+4) := Nat.gcd_dvd_right ..
  have ne : p ≠ q := by
    intro h
    exact first (n+2) (by omega) (by omega) (h.symm ▸ dy)
  have prod : p*q ∣ A (n+4) := ((Nat.coprime_primes hp hq).mpr ne).mul_dvd_of_dvd_of_dvd dp dt
  have pq : A (n+4) = p*q := by
    apply le_antisymm _ (Nat.le_of_dvd (by have h : 2 ≤ A (n+4) := (properties (n+2)).1; omega) prod)
    have cp (i : ℕ) (h : 2 ≤ i) (h' : i < n+4) : Nat.Coprime p (A i) :=
      hp.coprime_iff_not_dvd.mpr (first i h h')
    rw [greedy]
    apply Nat.sInf_le (s := ({m : ℕ | m ∉ L (n+3) ∧ (Nat.gcd (A (n+2)) m).Prime ∧ Nat.Coprime (A (n+3)) m} : Set ℕ))
    refine ⟨?_,?_,?_⟩
    · intro mem
      obtain ⟨j,hj,hj',e⟩ := in_hist.mp mem
      have d : p ∣ A j := by rw [e]; exact dvd_mul_right _ _
      rcases eq_or_lt_of_le hj with hj | hj
      · subst j; exact hp.not_dvd_one d
      · exact first j (by omega) (by omega) d
    · rwa [Nat.gcd_comm, Nat.gcd_mul_of_coprime_of_dvd (cp _ (by omega) (by omega)) dy]
    · exact (cp _ (by omega) (by omega)).symm.mul_right ((properties n).2.2.1.of_dvd_left dy).symm
  have dz : q ∣ A (n+6) := by
    let s := a (n+4)
    have hs : s.Prime := (properties (n+2)).2.2.2.2.1
    have ds : s ∣ A (n+4) := Nat.gcd_dvd_left ..
    have ez : s ∣ A (n+6) := Nat.gcd_dvd_right ..
    have hz : 2 ≤ A (n+6) := (properties (n+4)).1
    rw [pq] at ds
    rcases hs.dvd_mul.mp ds with h | h
    · have hsp := (Nat.prime_dvd_prime_iff_eq hs hp).mp h
      have hle := Nat.le_of_dvd (by omega) ez
      omega
    · rwa [← (Nat.prime_dvd_prime_iff_eq hs hq).mp h]
  obtain ⟨k,hk⟩ := dz
  have bad : q*k < p := by rw [← hk]; exact drop
  have no (hg : (Nat.gcd (A (n+2)) (q*k)).Prime)
      (hc : Nat.Coprime (A (n+3)) (q*k)) : False := by
    rw [← hk] at hg hc
    have hlt : A (n+4) < A (n+6) := not_qualified n (n+2) (by omega) hg hc
    have := Nat.le_mul_of_pos_right p hq.pos
    omega
  have cx : Nat.Coprime (A (n+3)) q := ((properties n).2.2.1.of_dvd_left dy).symm
  have hk2 : 2 ≤ k := by
    have hz : 2 ≤ A (n+6) := (properties (n+4)).1
    by_contra! hs
    interval_cases k
    · rw [mul_zero] at hk; omega
    · apply no
      · rwa [mul_one, Nat.gcd_eq_right dy]
      · rwa [mul_one]
  have ck : Nat.Coprime (A (n+5)) k :=
    ((properties (n+2)).2.2.2.2.2).of_dvd_right (by rw [hk]; exact dvd_mul_left _ _)
  have witness : ∃ i : ℕ, i < n ∧ (Nat.gcd (A (i+2)) (q*k)).Prime ∧
      Nat.Coprime (A (i+3)) (q*k) ∧ q*k ≤ A (i+4) := by
    by_cases h : Nat.Coprime (A (n+3)) k
    · apply h2 n p q k hp (by omega) rfl pq first hk2 bad ck h
      intro c
      apply no _ (cx.mul_right h)
      have hh := Nat.mul_div_cancel' dy
      have e : Nat.gcd (A (n+2)) (q*k) = q := by
        rw [← hh, Nat.gcd_mul_left, c.gcd_eq_one, mul_one]
      rwa [e]
    · exact h1 n p q k hp (by omega) rfl pq first hk2 bad ck h
  obtain ⟨i,hi,hg,hc,hle⟩ := witness
  rw [← hk] at hg hc hle
  exact (not_qualified i (n+2) (by omega) hg hc).not_ge hle

end OMA.R_oeis_a256366_R2
