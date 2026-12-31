import OMAStatements.S_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075
import Mathlib

-- Credit: @Qwert-ly

namespace OMA.R_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075_R3

/- The support divisors contain precisely the primes absent from the multiplier.
The diagonal case requires a common value of two scaled totients. -/

def H1 : Prop :=
  ∀ m n U V W : ℕ, 0 < n → n < m → Nat.Coprime m n → m % 2 ≠ n % 2 →
    Squarefree U → Squarefree V → Squarefree W →
    U ∣ 2 * m * n → V ∣ m ^ 2 - n ^ 2 → W ∣ m ^ 2 + n ^ 2 → 1 < W →
    (¬ ∃ p e : ℕ, Nat.Prime p ∧ Odd p ∧ 0 < e ∧ m = p ^ e ∧ U ∣ 2 * p) →
    let x := 2 * m * n
    let y := m ^ 2 - n ^ 2
    let z := m ^ 2 + n ^ 2
    let u := x / U * Nat.totient U
    let v := y / V * Nat.totient V
    let w := z / W * Nat.totient W
    v = w → x * u + y * v ≠ z * w

/- Off the diagonal the two scaled totients are distinct. -/
def H2 : Prop :=
  ∀ m n U V W : ℕ, 0 < n → n < m → Nat.Coprime m n → m % 2 ≠ n % 2 →
    Squarefree U → Squarefree V → Squarefree W →
    U ∣ 2 * m * n → V ∣ m ^ 2 - n ^ 2 → W ∣ m ^ 2 + n ^ 2 → 1 < W →
    (¬ ∃ p e : ℕ, Nat.Prime p ∧ Odd p ∧ 0 < e ∧ m = p ^ e ∧ U ∣ 2 * p) →
    let x := 2 * m * n
    let y := m ^ 2 - n ^ 2
    let z := m ^ 2 + n ^ 2
    let u := x / U * Nat.totient U
    let v := y / V * Nat.totient V
    let w := z / W * Nat.totient W
    v ≠ w → x * u + y * v ≠ z * w

open Nat

private theorem primes_squarefree (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have h := hs p (Finset.mem_insert_self _ _)
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have nz : (∏ q ∈ s, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hs' q hq).ne_zero
    rw [Finset.prod_insert hp, Nat.squarefree_mul_iff]
    refine ⟨h.coprime_iff_not_dvd.mpr ?_, h.prime.squarefree, ih hs'⟩
    intro hd
    have hm := Nat.mem_primeFactors.mpr ⟨h, hd, nz⟩
    rw [Nat.primeFactors_prod hs'] at hm
    exact hp hm

private theorem support_scale {a b : ℕ}
    (h : (a * b).primeFactors = a.primeFactors) :
    totient (a * b) = totient a * b := by
  apply Nat.eq_of_mul_eq_mul_right
    (show 0 < ∏ p ∈ a.primeFactors, p from
      Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp)
  have ht := Nat.totient_mul_prod_primeFactors (a * b)
  rw [h] at ht
  rw [ht, mul_right_comm (totient a), Nat.totient_mul_prod_primeFactors]
  ring

private theorem missing_primes {k x : ℕ} (hk : 0 < k) (hx : 0 < x) :
    ∃ U : ℕ, Squarefree U ∧ U ∣ x ∧ U.primeFactors = x.primeFactors \ k.primeFactors ∧
      totient ((k * x) ^ 2) = k * totient k * (x * (x / U * totient U)) := by
  let s := x.primeFactors \ k.primeFactors
  have hs : ∀ p ∈ s, Nat.Prime p := fun p hp =>
    (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hp).1).1
  let U := ∏ p ∈ s, p
  have hsf : Squarefree U := primes_squarefree s hs
  have hu : U.primeFactors = s := Nat.primeFactors_prod hs
  have hd : U ∣ x :=
    (Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset).trans x.prod_primeFactors_dvd
  refine ⟨U, hsf, hd, hu, ?_⟩
  have hc : k.Coprime U := by
    rw [← Nat.disjoint_primeFactors hk.ne' hsf.ne_zero, hu]
    exact Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_sdiff.mp h').2 h
  have he : (k * U) * (x / U * (k * x)) = (k * x) ^ 2 := by
    rw [← mul_assoc, mul_assoc k U, Nat.mul_div_cancel' hd, sq]
  have hsupp : ((k * U) * (x / U * (k * x))).primeFactors = (k * U).primeFactors := by
    rw [he, Nat.primeFactors_pow _ (by decide), Nat.primeFactors_mul hk.ne' hx.ne',
      Nat.primeFactors_mul hk.ne' hsf.ne_zero, hu]
    unfold s
    ext p
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [← he, support_scale hsupp,
    Nat.totient_mul hc]
  ring

private theorem full_support {k x U : ℕ} (hk : 0 < k) (hx : 0 < x)
    (hs : U.primeFactors = x.primeFactors \ k.primeFactors) (hu : U = 1) :
    (k * x).primeFactors = k.primeFactors ∧
    totient (totient ((k * x) ^ 2)) = totient (totient (k ^ 2)) * x ^ 2 := by
  have sub : x.primeFactors ⊆ k.primeFactors := by
    rw [hu, Nat.primeFactors_one] at hs
    exact Finset.sdiff_eq_empty_iff_subset.mp hs.symm
  have he : (k * x).primeFactors = k.primeFactors := by
    rw [Nat.primeFactors_mul hk.ne' hx.ne', Finset.union_eq_left.mpr sub]
  refine ⟨he, ?_⟩
  have h1 : (k ^ 2 * x ^ 2).primeFactors = (k ^ 2).primeFactors := by
    rw [← mul_pow, Nat.primeFactors_pow _ (by decide), he, Nat.primeFactors_pow _ (by decide)]
  rw [mul_pow, support_scale h1]
  have ht := Nat.totient_pos.mpr (show 0 < k ^ 2 by positivity)
  apply support_scale
  rw [Nat.primeFactors_mul ht.ne' (by positivity), Nat.primeFactors_pow _ (by decide)]
  apply Finset.union_eq_left.mpr
  apply sub.trans
  have hd : k ∣ totient (k ^ 2) := by
    rw [sq, support_scale (a := k) (b := k) (by rw [Nat.primeFactors_mul hk.ne' hk.ne', Finset.union_idempotent])]
    exact dvd_mul_left _ _
  exact Nat.primeFactors_mono hd ht.ne'

private theorem weight_bounds {x U : ℕ} (hx : 0 < x) (hd : U ∣ x) :
    0 < x / U * totient U ∧ x / U * totient U ≤ x ∧
    (1 < U → x / U * totient U < x) := by
  have hu := Nat.pos_of_dvd_of_pos hd hx
  have hq := Nat.div_pos (Nat.le_of_dvd hx hd) hu
  exact ⟨Nat.mul_pos hq (Nat.totient_pos.mpr hu),
    (Nat.mul_le_mul_left _ (Nat.totient_le U)).trans_eq (Nat.div_mul_cancel hd),
    fun ht => (Nat.mul_lt_mul_of_pos_left (Nat.totient_lt U ht) hq).trans_eq
      (Nat.div_mul_cancel hd)⟩

private theorem trivial_support {x y z U V : ℕ} (hx : 0 < x) (hy : 0 < y)
    (du : U ∣ x) (dv : V ∣ y) (hs : x ^ 2 + y ^ 2 = z ^ 2)
    (he : x * (x / U * totient U) + y * (y / V * totient V) = z * z) :
    U = 1 ∧ V = 1 := by
  obtain ⟨_, hu, hu'⟩ := weight_bounds hx du
  obtain ⟨_, hv, hv'⟩ := weight_bounds hy dv
  have pu := Nat.pos_of_dvd_of_pos du hx
  have pv := Nat.pos_of_dvd_of_pos dv hy
  rw [← sq, ← hs, sq, sq] at he
  constructor
  · by_contra h
    exact (Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left (hu' (by omega)) hx) (Nat.mul_le_mul_left y hv))) he
  · by_contra h
    exact (Nat.ne_of_lt (Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_left x hu) (Nat.mul_lt_mul_of_pos_left (hv' (by omega)) hy))) he

private theorem half_of_proper {a b : ℕ} (hd : a ∣ b) (hne : a ≠ b)
    (hb : 0 < b) : 2 * a ≤ b := by
  obtain ⟨q, rfl⟩ := hd
  have hq : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> simp_all
  rw [mul_comm]
  exact Nat.mul_le_mul_left a hq

private theorem prod_mod_one {p : ℕ} (s : Finset ℕ)
    (h : ∀ r ∈ s, r ≡ 1 [MOD p]) : (∏ r ∈ s, r) ≡ 1 [MOD p] := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; rfl
  | @insert r s hr ih =>
    rw [Finset.prod_insert hr]
    simpa using (h r (Finset.mem_insert_self _ _)).mul
      (ih fun t ht => h t (Finset.mem_insert_of_mem ht))

/- Each selected prime costs a factor of at least r / (r - 1) in the
ratio of a side to its weight. -/
private theorem prime_cost {a A r : ℕ} (hsf : Squarefree A) (hd : A ∣ a)
    (hr : Nat.Prime r) (dr : r ∣ A) :
    (a / A * totient A) * r ≤ a * (r - 1) := by
  obtain ⟨b, hb⟩ := dr
  have hc := Nat.coprime_of_squarefree_mul (hb ▸ hsf : Squarefree (r * b))
  calc
    _ = (a / A * ((r - 1) * totient b)) * r := by
      rw [show totient A = (r - 1) * totient b by rw [hb, totient_mul hc, totient_prime hr]]
    _ ≤ (a / A * ((r - 1) * b)) * r := by gcongr; exact totient_le _
    _ = (a / A * A) * (r - 1) := by rw [hb]; ring
    _ = _ := by rw [Nat.div_mul_cancel hd]

/- For a common weight p^e * p^(e-1) * (p-1), both odd cofactors
are small, and removing the selected primes preserves the residue. -/
private theorem small_cofactor {p t a A : ℕ} (hp : Nat.Prime p) (op : Odd p)
    (htp : ∀ b : ℕ, b.Coprime p → b.Coprime t)
    (ha : 0 < a) (oa : Odd a) (ca : p.Coprime a)
    (hsf : Squarefree A) (hd : A ∣ a)
    (he : a / A * totient A = t * (p - 1)) (bound : a < t * (p + 1)) :
    0 < a / A ∧ 2 * (a / A) ≤ p - 1 ∧ a ≡ a / A [MOD p] := by
  have pp := hp.one_lt
  have dp : ∀ b : ℕ, b ∣ t * (p - 1) → ¬ p ∣ b → b ∣ p - 1 := by
    intro b db nb
    exact (htp b (hp.coprime_iff_not_dvd.mpr nb).symm).dvd_of_dvd_mul_left db
  have da := Nat.div_dvd_of_dvd hd
  have hq := Nat.pos_of_dvd_of_pos da ha
  have dq := dp (a / A) (he ▸ dvd_mul_right (a / A) (totient A) : a / A ∣ t * (p - 1))
    (fun h => hp.coprime_iff_not_dvd.mp ca (h.trans da))
  have ne : a / A ≠ p - 1 := by
    intro h
    have hev : 2 ∣ p - 1 := by rw [Nat.dvd_iff_mod_eq_zero]; rw [Nat.odd_iff] at op; omega
    rw [h] at da
    exact Nat.prime_two.coprime_iff_not_dvd.mp oa.coprime_two_left (hev.trans da)
  refine ⟨hq, half_of_proper dq ne (by omega), ?_⟩
  have hmod : A ≡ 1 [MOD p] := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    apply prod_mod_one
    intro r hr
    obtain ⟨pr, dr, _⟩ := Nat.mem_primeFactors.mp hr
    have rp := pr.one_lt
    symm
    apply (Nat.modEq_iff_dvd' (show 1 ≤ r by omega)).mpr
    by_contra h
    have df : r - 1 ∣ t * (p - 1) := by
      rw [← he, ← Nat.totient_prime pr]
      exact dvd_mul_of_dvd_right (Nat.totient_dvd_of_dvd dr) _
    have nr : r - 1 ≠ p - 1 := by
      intro er
      have : r = p := by omega
      subst r
      exact hp.coprime_iff_not_dvd.mp ca (dr.trans hd)
    have small := half_of_proper (dp _ df h) nr (by omega)
    have cost := prime_cost hsf hd pr dr
    rw [he] at cost
    have hi := cost.trans_lt (Nat.mul_lt_mul_of_pos_right bound (show 0 < r - 1 by omega))
    rw [mul_assoc, mul_assoc] at hi
    have hi' := Nat.lt_of_mul_lt_mul_left hi
    have hr1 : r - 1 + 1 = r := by omega
    have weak : (p + 1) * (r - 1) ≤ (p - 1) * r := by
      calc
        _ = (p - 1) * (r - 1) + 2 * (r - 1) := by
          rw [← add_mul, show p - 1 + 2 = p + 1 by omega]
        _ ≤ (p - 1) * (r - 1) + (p - 1) := Nat.add_le_add_left small _
        _ = _ := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, hr1]
    exact hi'.not_ge weak
  simpa only [Nat.mul_div_cancel' hd, one_mul] using hmod.mul_right (a / A)

/- Here u = n*d with even d. Reducing modulo m² and modulo 4 determines
v+w in the whole interval (0, 2m²), without a signed parameter. -/
private theorem diagonal {m n d y z v w : ℕ} (hm : 0 < m) (om : Odd m)
    (en : Even n) (co : m.Coprime n) (oy : Odd y)
    (hy : y + n ^ 2 = m ^ 2) (hz : z = m ^ 2 + n ^ 2)
    (hd : d ≤ 2 * m) (ed : d = m ∨ Even d) (ew : Even w)
    (hv : v ≤ y) (hw : w < z) (pw : 0 < w)
    (eq : 2 * m * n * (n * d) + y * v = z * w) :
    d < m ∧ v = m * d ∧ w = m * d := by
  have sum : y + z = 2 * m ^ 2 := by omega
  have eq' : 2 * m * n * (n * d) + y * (v + w) = 2 * m ^ 2 * w := by
    rw [← sum, add_mul, mul_add, ← add_assoc, eq, add_comm]
  have div4 : 4 ∣ v + w := by
    apply (show Nat.Coprime 4 y from oy.coprime_two_left.pow_left 2).dvd_of_dvd_mul_left
    obtain ⟨b, hb⟩ := en
    obtain ⟨c, hc⟩ := ew
    have dx : 4 ∣ 2 * m * n * (n * d) := ⟨m * b * (n * d), by rw [hb]; ring⟩
    apply (Nat.dvd_add_iff_right dx).mpr
    rw [eq', hc]
    exact ⟨m ^ 2 * c, by ring⟩
  have modm : v + w ≡ 2 * m * d [MOD m ^ 2] := by
    apply Nat.ModEq.cancel_left_of_coprime (co.pow 2 2)
    have aux : n ^ 2 * (v + w) + m ^ 2 * w = n ^ 2 * (2 * m * d) + m ^ 2 * v := by
      linear_combination (norm := ring) -eq + v * hy - w * hz
    have van (a b : ℕ) : a + m ^ 2 * b ≡ a [MOD m ^ 2] := by simp
    exact (van _ w).symm.trans ((show _ ≡ _ [MOD m ^ 2] from
      congrArg (· % m ^ 2) aux).trans (van _ v))
  have dm : 4 ∣ 2 * m * d := by
    rcases ed with hd0 | ed
    · subst d
      have d0 : m ^ 2 ∣ v + w := Nat.modEq_zero_iff_dvd.mp
        (modm.trans (show m ^ 2 ∣ 2 * m * m from ⟨2, by ring⟩).modEq_zero_nat)
      have h := (show Nat.Coprime 4 (m ^ 2) from om.coprime_two_left.pow 2 2).mul_dvd_of_dvd_of_dvd div4 d0
      have := Nat.le_of_dvd (by omega : 0 < v + w) h
      omega
    · obtain ⟨a, rfl⟩ := ed
      exact ⟨m * a, by ring⟩
  have cop : Nat.Coprime 4 (m ^ 2) := om.coprime_two_left.pow 2 2
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨div4.modEq_zero_nat.trans dm.zero_modEq_nat, modm⟩
  have hs : v + w = 2 * m * d := by
    have hle : 2 * m * d ≤ 4 * m ^ 2 :=
      (Nat.mul_le_mul_left (2 * m) hd).trans_eq (by ring)
    have ha := hmod.le_of_lt_add (by omega)
    have hb := hmod.symm.le_of_lt_add (by omega)
    omega
  have hw' : w = m * d := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * m ^ 2 by positivity)
    rw [← eq', hs]
    linear_combination (norm := ring) 2 * m * d * hy
  have hd' : d < m := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * m)
    rw [← hs, show 2 * m * m = 2 * m ^ 2 by ring]
    omega
  exact ⟨hd', by rw [hw', mul_assoc] at hs; omega, hw'⟩

private theorem weight_choices {p t m n U : ℕ} (hp : Nat.Prime p) (op : Odd p)
    (hm : m = p * t) (du : U ∣ 2 * p) :
    ∃ d, 2 * m * n / U * totient U = n * d ∧ d ≤ 2 * m ∧ (d = m ∨ Even d) ∧
      (d < m → d = t * (p - 1)) := by
  have hp2 : 2 ≤ p := hp.two_le
  have h1 : t * (p - 1) + t = m := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), hm, mul_comm]
  have h2 : 2 * t ≤ m := by rw [hm]; exact Nat.mul_le_mul_right t hp2
  have ev : Even (t * (p - 1)) := by
    apply Even.mul_left
    rw [Nat.even_iff]
    rw [Nat.odd_iff] at op
    omega
  have casesU : U = 1 ∨ U = 2 ∨ U = p ∨ U = 2 * p := by
    by_cases h : 2 ∣ U
    · obtain ⟨b, rfl⟩ := h
      rcases (Nat.dvd_prime hp).mp ((Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp du)
        with rfl | rfl <;> simp
    · rcases (Nat.dvd_prime hp).mp
        (Nat.prime_two.coprime_iff_not_dvd.mpr h |>.symm |>.dvd_of_dvd_mul_left du)
        with rfl | rfl <;> simp
  rcases casesU with he | he | he | he <;> subst U
  · exact ⟨2 * m, by simp; ring, le_rfl, Or.inr (even_two_mul _), by omega⟩
  · refine ⟨m, ?_, by omega, Or.inl rfl, by omega⟩
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide), totient_two, mul_one, mul_comm]
  · refine ⟨2 * (t * (p - 1)), ?_, by omega, Or.inr (even_two_mul _), by omega⟩
    rw [show 2 * m * n = p * (2 * t * n) by rw [hm]; ring,
      Nat.mul_div_cancel_left _ hp.pos, totient_prime hp]
    ring
  · refine ⟨t * (p - 1), ?_, by omega, Or.inr ev, fun _ => rfl⟩
    rw [show 2 * m * n = 2 * p * (t * n) by rw [hm]; ring,
      Nat.mul_div_cancel_left _ (by positivity), totient_mul op.coprime_two_left,
      totient_two, totient_prime hp]
    ring

private theorem prime_power_exclusion {m n p e U V W : ℕ}
    (hn : 0 < n) (lt : n < m) (co : m.Coprime n) (par : m % 2 ≠ n % 2)
    (hp : Nat.Prime p) (op : Odd p) (ep : 0 < e) (me : m = p ^ e)
    (du : U ∣ 2 * p) (sv : Squarefree V) (sw : Squarefree W)
    (dv : V ∣ m ^ 2 - n ^ 2) (dw : W ∣ m ^ 2 + n ^ 2) (big : 1 < W) :
    2 * m * n * (2 * m * n / U * totient U) +
      (m ^ 2 - n ^ 2) * ((m ^ 2 - n ^ 2) / V * totient V) ≠
      (m ^ 2 + n ^ 2) * ((m ^ 2 + n ^ 2) / W * totient W) := by
  intro eq
  obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  let t := p ^ f
  let y := m ^ 2 - n ^ 2
  let z := m ^ 2 + n ^ 2
  have mp : m = p * t := me.trans (pow_succ' p f)
  have hm := hn.trans lt
  have om : Odd m := me.symm ▸ op.pow
  have en : Even n := by rw [Nat.even_iff]; rw [Nat.odd_iff] at om; omega
  have hlt : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left lt (by decide)
  have hy : y + n ^ 2 = m ^ 2 := Nat.sub_add_cancel hlt.le
  have hz : z = m ^ 2 + n ^ 2 := rfl
  have py : 0 < y := Nat.sub_pos_of_lt hlt
  have pz : 0 < z := by omega
  have oy : Odd y := (Nat.odd_sub hlt.le).mpr
    ⟨fun _ => en.pow_of_ne_zero (by decide), fun _ => om.pow⟩
  have oz : Odd z := om.pow.add_even (en.pow_of_ne_zero (by decide))
  have ew : Even (z / W * totient W) := by
    have h : W ≠ 2 := by
      intro h
      rw [h] at dw
      exact Nat.prime_two.coprime_iff_not_dvd.mp oz.coprime_two_left dw
    exact (Nat.totient_even (n := W) (by omega)).mul_left _
  obtain ⟨d, hd, bd, ed, fd⟩ := weight_choices (n := n) hp op mp du
  rw [hd] at eq
  obtain ⟨_, bv, strict⟩ := weight_bounds py dv
  obtain ⟨pw, _, bw⟩ := weight_bounds pz dw
  obtain ⟨dl, hv, hw⟩ := diagonal hm om en co oy hy hz bd ed ew bv (bw big) pw eq
  rw [fd dl, ← mul_assoc] at hv hw
  have bigV : 1 < V := by
    have pv := Nat.pos_of_dvd_of_pos dv py
    by_contra! h
    have h1 : V = 1 := by omega
    have e1 : y = z / W * totient W := by simpa [h1] using hv.trans hw.symm
    exact (Nat.not_even_iff_odd.mpr oy) (e1.symm ▸ ew)
  have sum : y + z = 2 * m ^ 2 := by omega
  have bound : z < m * t * (p + 1) := by
    have h : m * t * (p - 1) + m * t * (p + 1) = 2 * m ^ 2 := by
      rw [← mul_add, show p - 1 + (p + 1) = 2 * p by have := hp.pos; omega, mp]
      ring
    have := strict bigV
    omega
  have dm : p ∣ m := ⟨t, mp⟩
  have dm2 : p ∣ m ^ 2 := dvd_pow dm (by decide)
  have dn : ¬p ∣ n ^ 2 := fun h =>
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt dm (hp.dvd_of_dvd_pow h) co
  have cy : p.Coprime y := hp.coprime_iff_not_dvd.mpr fun h =>
    dn ((Nat.dvd_add_iff_right h).mpr (hy.symm ▸ dm2))
  have cz : p.Coprime z := hp.coprime_iff_not_dvd.mpr fun h =>
    dn ((Nat.dvd_add_iff_right dm2).mpr h)
  have ct : ∀ b : ℕ, b.Coprime p → b.Coprime (m * t) := by
    intro b cb
    rw [me]
    exact (cb.pow_right _).mul_right (cb.pow_right _)
  obtain ⟨qy, ly, ry⟩ := small_cofactor hp op ct py oy cy sv dv hv
    (by omega)
  obtain ⟨qz, lz, rz⟩ := small_cofactor hp op ct pz oz cz sw dw hw bound
  have ds : p ∣ y + z := by rw [sum]; exact dvd_mul_of_dvd_right dm2 _
  have dq := Nat.modEq_zero_iff_dvd.mp ((ry.add rz).symm.trans ds.modEq_zero_nat)
  have := Nat.le_of_dvd (by omega : 0 < y / V + z / W) dq
  omega

/- In particular every multiplier is covered when n is a power of two.
No choice of a squarefree divisor of the even leg can evade the bound. -/
private theorem power_two_support {p e a U : ℕ} (hp : Nat.Prime p)
    (hsf : Squarefree U) (hd : U ∣ 2 * p ^ e * 2 ^ a) : U ∣ 2 * p := by
  rw [← Nat.prod_primeFactors_of_squarefree hsf, Nat.prod_primeFactors_dvd_iff
    (show 2 * p ≠ 0 from mul_ne_zero (by decide) hp.ne_zero)]
  intro r hr
  obtain ⟨pr, dr, _⟩ := Nat.mem_primeFactors.mp hr
  refine Nat.mem_primeFactors.mpr ⟨pr, ?_, mul_ne_zero (by decide) hp.ne_zero⟩
  rcases pr.dvd_mul.mp (dr.trans hd) with h | h
  · rcases pr.dvd_mul.mp h with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow h) _
  · exact dvd_mul_of_dvd_left (pr.dvd_of_dvd_pow h) _

private theorem scaled {m n k : ℕ} (h₁ : H1) (h₂ : H2)
    (hk : 0 < k) (hn : 0 < n) (lt : n < m) (co : m.Coprime n)
    (par : m % 2 ≠ n % 2)
    (x y z : ℕ) (ex : x = 2 * m * n) (ey : y = m ^ 2 - n ^ 2) (ez : z = m ^ 2 + n ^ 2)
    (hs : x ^ 2 + y ^ 2 = z ^ 2)
    (he : totient ((k * x) ^ 2) + totient ((k * y) ^ 2) = totient ((k * z) ^ 2)) :
    totient (totient ((k * x) ^ 2)) + totient (totient ((k * y) ^ 2)) =
      totient (totient ((k * z) ^ 2)) := by
  have hm := hn.trans lt
  have hx : 0 < x := by rw [ex]; positivity
  have hy : 0 < y := ey.symm ▸ Nat.sub_pos_of_lt (Nat.pow_lt_pow_left lt (by decide))
  have hz : 0 < z := by rw [ez]; positivity
  obtain ⟨U, su, du, pu, eu⟩ := missing_primes hk hx
  obtain ⟨V, sv, dv, pv, ev⟩ := missing_primes hk hy
  obtain ⟨W, sw, dw, pw, ew⟩ := missing_primes hk hz
  rw [eu, ev, ew, ← mul_add] at he
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk (Nat.totient_pos.mpr hk)) he
  by_cases hw : W = 1
  · rw [hw, Nat.div_one, totient_one, mul_one] at eq
    obtain ⟨hu, hv⟩ := trivial_support hx hy du dv hs eq
    rw [(full_support hk hx pu hu).2, (full_support hk hy pv hv).2,
      (full_support hk hz pw hw).2, ← mul_add, hs]
  exfalso
  have big : 1 < W := by have := sw.ne_zero; omega
  subst x y z
  by_cases family : ∃ p e : ℕ, Nat.Prime p ∧ Odd p ∧ 0 < e ∧ m = p ^ e ∧ U ∣ 2 * p
  · obtain ⟨p, e, hp, op, ep, me, ds⟩ := family
    exact prime_power_exclusion hn lt co par hp op ep me ds sv sw dv dw big eq
  by_cases diag : (m ^ 2 - n ^ 2) / V * totient V = (m ^ 2 + n ^ 2) / W * totient W
  · exact h₁ m n U V W hn lt co par su sv sw du dv dw big family diag eq
  · exact h₂ m n U V W hn lt co par su sv sw du dv dw big family diag eq

private theorem odd_leg {x y z k : ℕ} (h₁ : H1) (h₂ : H2)
    (hk : 0 < k) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ht : PythagoreanTriple x y z) (co : Int.gcd x y = 1) (odd : (y : ℤ) % 2 = 1)
    (he : totient ((k * x) ^ 2) + totient ((k * y) ^ 2) = totient ((k * z) ^ 2)) :
    totient (totient ((k * x) ^ 2)) + totient (totient ((k * y) ^ 2)) =
      totient (totient ((k * z) ^ 2)) := by
  obtain ⟨m, n, ey, ex, ez, cop, par, hm⟩ :=
    ht.symm.coprime_classification' (by rw [Int.gcd_comm]; exact co) odd (by positivity)
  have hn : 0 < n := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * m by omega) h
    omega
  have lt : n < m := by
    by_contra! h
    have := pow_le_pow_left₀ hm h 2
    omega
  lift m to ℕ using hm
  lift n to ℕ using hn.le
  have hs : x ^ 2 + y ^ 2 = z ^ 2 := by
    simp only [sq]
    exact_mod_cast ht.eq
  refine scaled (m := m) (n := n) h₁ h₂ hk (by omega) (by omega) ?_ (by omega)
    x y z (by exact_mod_cast ex) ?_ (by exact_mod_cast ez) hs he
  · simpa only [Int.gcd_natCast_natCast, Nat.coprime_iff_gcd_eq_one] using cop
  · have h : y + n ^ 2 = m ^ 2 := by exact_mod_cast (sub_eq_iff_eq_add.mp ey.symm).symm
    omega

theorem main : H1 → H2 → type_of% @OMA.S_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075.main := by
  intro h₁ h₂ a b c ha hb hc hs he
  have ht : PythagoreanTriple a b c := by
    simp only [sq] at hs
    unfold PythagoreanTriple
    exact_mod_cast hs
  let k := a.gcd b
  have hk : 0 < k := Nat.gcd_pos_of_pos_left b ha
  have da : k ∣ a := Nat.gcd_dvd_left _ _
  have db : k ∣ b := Nat.gcd_dvd_right _ _
  have dc : k ∣ c := by
    have h := ht.gcd_dvd
    rw [Int.gcd_natCast_natCast] at h
    exact_mod_cast h
  let x := a / k
  let y := b / k
  let z := c / k
  have ax : k * x = a := Nat.mul_div_cancel' da
  have by' : k * y = b := Nat.mul_div_cancel' db
  have cz : k * z = c := Nat.mul_div_cancel' dc
  have hx : 0 < x := Nat.div_pos (Nat.le_of_dvd ha da) hk
  have hy : 0 < y := Nat.div_pos (Nat.le_of_dvd hb db) hk
  have hz : 0 < z := Nat.div_pos (Nat.le_of_dvd hc dc) hk
  have cp : Int.gcd x y = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact Nat.coprime_div_gcd_div_gcd hk
  have tri : PythagoreanTriple x y z := by
    apply (PythagoreanTriple.mul_iff (k : ℤ) (by positivity)).mp
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul, ax, by', cz]
    exact ht
  rw [← ax, ← by', ← cz] at he ⊢
  rcases tri.even_odd_of_coprime cp with h | h
  · exact odd_leg h₁ h₂ hk hx hy hz tri cp h.2 he
  · rw [add_comm] at he ⊢
    exact odd_leg h₁ h₂ hk hy hx hz tri.symm (by rw [Int.gcd_comm]; exact cp) h.1 he

end OMA.R_pythagorean_triples_that_survive_one_application_of_euler_s_p_0075_R3
