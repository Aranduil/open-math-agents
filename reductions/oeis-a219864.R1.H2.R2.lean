import OMAReductions.R_oeis_a219864_R1

/-!
A translation by n! preserves obstructions at every possible least
factor. Conversely a successful position can be isolated among all
the offsets, including the composite offsets, by two uses of Dirichlet.
-/

-- Credit: @kumagi

namespace OMA.R_oeis_a219864_R1_H2_R2

open Finset

/-- A translated hit descends. Every original hit lifts in isolation. -/
def H1 : Prop :=
  ∀ n p : ℕ, 2 ≤ p → p < n →
    let F := fun t d : ℕ => 2*d*(n-d+n.factorial*t)+1
    (∀ t, (F t p).Prime → (F 0 p).Prime) ∧
    ((F 0 p).Prime → ∀ B : ℕ, ∃ t > B, (F t p).Prime ∧
      ∀ d, 2 ≤ d → d < n → d ≠ p → ¬ (F t d).Prime)

/-- Compare two unweighted counts on the same translated row.
Only the output is tested for primality in either count. -/
def H2 : Prop :=
  ∀ n : ℕ, 1007 < n → ∀ B : ℕ, ∃ t > B,
    let F := fun d : ℕ => 2*d*(n-d+n.factorial*t)+1
    let I := Ico 2 n
    ((I ×ˢ I).filter fun z => z.1*z.2 < n ∧ (F (z.1*z.2)).Prime).card <
      (I.filter fun d => (F d).Prime).card

theorem along {a b : ℕ} (hb : 0 < b) (co : a.Coprime b) (B : ℕ) :
    ∃ t > B, (a+b*t).Prime := by
  obtain ⟨r, lt, pr, h⟩ := Nat.forall_exists_prime_gt_and_modEq (a+b*B) hb.ne' co
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (show a ≤ r by omega)).mp h.symm
  refine ⟨t, ?_, by rwa [show a+b*t = r by omega]⟩
  by_contra! bad
  have := Nat.mul_le_mul_left b bad
  omega

/-- Two different affine forms have a nonzero constant resultant.
A sufficiently large prime value at one offset cannot divide the other. -/
theorem separate {p d n x : ℕ} (hp : p < n) (hd : d < n) (hne : d ≠ p)
    (big : n*(2*n*n+1) < 2*p*(n-p+x)+1) :
    ¬ (2*p*(n-p+x)+1) ∣ (2*d*(n-d+x)+1) := by
  let P := 2*p*(n-p+x)+1
  let D := 2*d*(n-d+x)+1
  let L := 2*p*d+1
  have eq : d*P+p*L = p*D+d*L := by
    unfold P D L
    obtain ⟨u, eu⟩ := Nat.exists_eq_add_of_le hp.le
    obtain ⟨v, ev⟩ := Nat.exists_eq_add_of_le hd.le
    rw [show n-p = u by omega, show n-d = v by omega]
    have e : p+u = d+v := by omega
    nlinarith only [congrArg (fun z : ℕ => 2*p*d*z) e]
  have bound : L ≤ 2*n*n+1 := by unfold L; nlinarith
  have lp : p*L < P := (Nat.mul_le_mul hp.le bound).trans_lt big
  have ld : d*L < P := (Nat.mul_le_mul hd.le bound).trans_lt big
  intro div
  have h : p*L ≡ d*L [MOD P] := calc
    _ ≡ d*P+p*L [MOD P] := by rw [mul_comm d]; exact Nat.ModEq.modulus_mul_add.symm
    _ = p*D+d*L := eq
    _ ≡ d*L [MOD P] := by
      obtain ⟨u, hu⟩ := (show P ∣ p*D from dvd_mul_of_dvd_right div p)
      rw [hu]
      exact Nat.ModEq.modulus_mul_add
  exact hne (Nat.eq_of_mul_eq_mul_right (by unfold L; omega) (h.eq_of_lt_of_lt lp ld).symm)

/-- Isolate any locally allowed offset along a progression of arbitrary positive step M. -/
theorem isolate {n p M : ℕ} (hp : 2 ≤ p) (lt : p < n) (hM : 0 < M)
    (localOK : (2*p*(n-p)+1).Coprime M) (B : ℕ) :
    ∃ t > B, (2*p*(n-p+M*t)+1).Prime ∧
      ∀ d, 2 ≤ d → d < n → d ≠ p → ¬ (2*d*(n-d+M*t)+1).Prime := by
  let F := fun t d : ℕ => 2*d*(n-d+M*t)+1
  have unit (t : ℕ) : (F t p).Coprime (2*p) := by
    unfold F
    rw [mul_comm (2*p), Nat.coprime_mul_right_add_left]
    simp
  have step (t v : ℕ) : F (t+v) p = F t p + 2*p*M*v := by unfold F; ring
  have co := (unit 0).mul_right (show (F 0 p).Coprime M by simpa [F] using localOK)
  obtain ⟨t, ht, prime⟩ := along (by positivity : 0 < 2*p*M) co (B+n*(2*n*n+1))
  rw [← step, zero_add] at prime
  have big : n*(2*n*n+1) < F t p := by
    have le := Nat.le_mul_of_pos_left t (by positivity : 0 < 2*p*M)
    rw [show F t p = F 0 p + 2*p*M*t by simpa using step 0 t]
    omega
  let S := (Ico 2 n).erase p
  let W := ∏ d ∈ S, F t d
  have wp : 0 < W := prod_pos (fun d _ => by unfold F; omega)
  have cw : (F t p).Coprime W := by
    apply Nat.coprime_prod_right_iff.mpr
    intro d hd
    have hh := mem_erase.mp hd
    exact prime.coprime_iff_not_dvd.mpr
      (separate lt (mem_Ico.mp hh.2).2 hh.1 big)
  have cm : (F t p).Coprime M := by
    rw [show F t p = (2*p*t)*M+(2*p*(n-p)+1) by unfold F; ring,
      Nat.coprime_mul_right_add_left]
    exact localOK
  obtain ⟨u, hu, pr⟩ := along (by positivity : 0 < 2*p*M*W)
    (((unit t).mul_right cm).mul_right cw) 0
  rw [mul_assoc (2*p*M), ← step] at pr
  refine ⟨t+W*u, by omega, pr, ?_⟩
  intro d hd hn ne hit
  have eq : F (t+W*u) d = F t d + (2*d*M*u)*W := by unfold F; ring
  have div : F t d ∣ W := dvd_prod_of_mem (F t) (mem_erase.mpr ⟨ne, mem_Ico.mpr ⟨hd,hn⟩⟩)
  have hdiv : F t d ∣ F (t+W*u) d := by
    rw [eq]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right div _)
  have one : 1 < F t d := by
    unfold F
    have h : 0 < n-d := by omega
    exact Nat.lt_add_of_pos_left (by positivity)
  have pos : 0 < (2*d*M*u)*W := by positivity
  rcases hit.eq_one_or_self_of_dvd _ hdiv with h|h
  · omega
  · change F t d = F (t+W*u) d at h
    omega

theorem transfer : H1 := by
  intro n p hp hn
  let F := fun t d : ℕ => 2*d*(n-d+n.factorial*t)+1
  have sum : p + (n-p) = n := by omega
  have low : n < F 0 p := by
    simp only [F, mul_zero, add_zero]
    nlinarith [show 0 < n-p by omega]
  have upper : F 0 p < n^2 := by
    simp only [F, mul_zero, add_zero]
    nlinarith [congrArg (fun x : ℕ => x^2) sum]
  constructor
  · intro t prime
    change (F t p).Prime at prime
    change (F 0 p).Prime
    by_contra bad
    let r := (F 0 p).minFac
    have sq : r^2 ≤ F 0 p := Nat.minFac_sq_le_self (by omega) bad
    have small : r < n := by nlinarith
    have pr : r.Prime := Nat.minFac_prime (by omega)
    have dv := Nat.dvd_factorial pr.pos small.le
    have dv' : r ∣ F t p := by
      rw [show F t p = F 0 p + 2*p*(n.factorial*t) by unfold F; ring]
      exact dvd_add (Nat.minFac_dvd _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left dv _) _)
    have le : F 0 p ≤ F t p := by
      rw [show F t p = F 0 p + 2*p*(n.factorial*t) by unfold F; ring]
      omega
    rcases prime.eq_one_or_self_of_dvd _ dv' with h|h
    · exact pr.ne_one h
    · omega
  · intro h B
    change (F 0 p).Prime at h
    have co : (F 0 p).Coprime n.factorial :=
      h.coprime_iff_not_dvd.mpr (fun dv => (not_le_of_gt low) (h.dvd_factorial.mp dv))
    exact isolate hp hn (Nat.factorial_pos _) (by simpa [F] using co) B

theorem prime_index {n : ℕ} (F : ℕ → ℕ)
    (lt : (((Ico 2 n) ×ˢ (Ico 2 n)).filter
      fun z => z.1*z.2 < n ∧ (F (z.1*z.2)).Prime).card <
      ((Ico 2 n).filter fun d => (F d).Prime).card) :
    ∃ p < n, p.Prime ∧ (F p).Prime := by
  let I := Ico 2 n
  let T := I.filter (fun d => (F d).Prime)
  let U := (I ×ˢ I).filter (fun z => z.1*z.2 < n ∧ (F (z.1*z.2)).Prime)
  by_contra! fail
  have fact : ∀ d ∈ T, ∃ z ∈ U, z.1*z.2 = d := by
    intro d hd
    obtain ⟨h, hit⟩ := mem_filter.mp hd
    obtain ⟨two, dn⟩ := mem_Ico.mp h
    have np : ¬d.Prime := fun hp => fail d dn hp hit
    have pr := Nat.minFac_prime (by omega : d ≠ 1)
    have eq := Nat.mul_div_cancel' (Nat.minFac_dvd d)
    have le := Nat.minFac_le_div (by omega : 0 < d) np
    have h2 := pr.two_le
    have ub : d/d.minFac < n := lt_of_le_of_lt (Nat.div_le_self _ _) dn
    refine ⟨(d.minFac, d/d.minFac), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Ico.mpr ⟨h2,by omega⟩, mem_Ico.mpr ⟨by omega,ub⟩⟩, ?_⟩, eq⟩
    simpa only [eq] using And.intro dn hit
  choose! f hf he using fact
  apply (not_le_of_gt lt)
  refine card_le_card_of_injOn f (fun d hd => hf d hd) ?_
  intro x hx y hy eq
  exact (he x hx).symm.trans ((congrArg (fun z : ℕ × ℕ => z.1*z.2) eq).trans (he y hy))

theorem main : H1 → H2 → OMA.R_oeis_a219864_R1.H2 := by
  intro tr test n _ hn
  obtain ⟨t, _, hit⟩ := test n hn 0
  obtain ⟨p, lt, pr, h⟩ := prime_index (n := n)
    (fun d => 2*d*(n-d+n.factorial*t)+1) hit
  exact ⟨p, n-p, by omega, pr, by simpa using (tr n p pr.two_le lt).1 t h⟩

theorem exact_iff : OMA.R_oeis_a219864_R1.H2 ↔ H2 := by
  refine ⟨?_, main transfer⟩
  intro h n hn B
  obtain ⟨p, q, eq, hp, prime⟩ := h n (by omega) hn
  have lt : p < n := by
    by_contra! bad
    rw [show q = 0 by omega, mul_zero, zero_add] at prime
    exact Nat.not_prime_one prime
  obtain ⟨t, ht, hit, alone⟩ := (transfer n p hp.two_le lt).2
    (by simpa [show n-p = q by omega] using prime) B
  refine ⟨t, ht, ?_⟩
  let F := fun d => 2*d*(n-d+n.factorial*t)+1
  let I := Ico 2 n
  have empty : ((I ×ˢ I).filter (fun z => z.1*z.2 < n ∧ (F (z.1*z.2)).Prime)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨a,b⟩ mem
    obtain ⟨ab, small, good⟩ := mem_filter.mp mem
    have ha : 2 ≤ a := (mem_Ico.mp (mem_product.mp ab).1).1
    have hb : 2 ≤ b := (mem_Ico.mp (mem_product.mp ab).2).1
    have ne : a*b ≠ p := by
      intro e
      have dv : a ∣ p := ⟨b,e.symm⟩
      rcases hp.eq_one_or_self_of_dvd _ dv with h|h <;> nlinarith
    exact alone (a*b) (by nlinarith) small ne good
  change ((I ×ˢ I).filter (fun z => z.1*z.2 < n ∧ (F (z.1*z.2)).Prime)).card <
    (I.filter (fun d => (F d).Prime)).card
  rw [empty, card_empty]
  exact card_pos.mpr ⟨p, mem_filter.mpr ⟨mem_Ico.mpr ⟨hp.two_le,lt⟩, hit⟩⟩

end OMA.R_oeis_a219864_R1_H2_R2
