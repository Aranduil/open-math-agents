import OMAStatements.S_oeis_a305931_c2

/-!
For A305931, combine two consecutive decimal blocks of arbitrary width.
For T = 500 * 10^m and B = 10^(m+4), write k = r + T*q, r < T.
The residues q seen in [500*100^m,500*100^(m+1)) lie in [10^m,100*10^m).
The first block is fixed by r. An inverse affine map recovers q directly
from the second block. Thus the remaining search may enumerate nonzero
digit strings y instead of testing all q. The quotient above both blocks
is the only part still to control. H1 and H2 provide the arithmetic,
and the small initial interval is checked here.

The related A238939 discussion by @perturbedmuffin describes a one-digit
lifting count. This construction inverts a whole block at once.
-/

namespace OMA.R_oeis_a305931_c2_R1

/-- Every step length T produces a power congruent to 1+B modulo 10B. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ z : ℕ, 3^(500*10^m) = 1 + 10^(m+4)*(1+10*z)

/-- For fixed r, the second block determines q below one double-block
period. The multiplier u is independent of the second block and is the inverse
of a unit modulo B. -/
def H2 : Prop :=
  ∀ m r z : ℕ,
    let B := 10^(m+4)
    let T := 500*10^m
    3^T = 1 + B*(1+10*z) →
    ∃ u < B, (3^r*(3^T/B))*u % B = 1 ∧
      ∀ q < B,
        let x := 3^(r+T*q)
        x % B = 3^r % B ∧
        q = (B - ((3^r/B)*u)%B + (x/B%B)*u) % B

/-- Residual question. Choose a surviving lower block, then a string y of
nonzero digits for the second block. There is only one possible q. The
remaining high part must contain a zero. -/
def H3 : Prop :=
  ∀ m r u y : ℕ,
    let B := 10^(m+4)
    let T := 500*10^m
    let q := (B - ((3^r/B)*u)%B + y*u) % B
    r < T → u < B → (3^r*(3^T/B))*u % B = 1 → y < B →
    (∀ i < m+4, 3^r / 10^i % 10 ≠ 0) →
    (∀ i < m+4, y / 10^i % 10 ≠ 0) →
    10^m ≤ q → q < 100*10^m →
    0 ∈ Nat.digits 10 (3^(r+T*q)/(B*B))

lemma scale (k : ℕ) (hk : 500 ≤ k) :
    ∃ m : ℕ, 10^m ≤ k / (500*10^m) ∧ k / (500*10^m) < 100*10^m := by
  let m := Nat.log 100 (k/500)
  have hs : 100^m ≤ k/500 := Nat.pow_log_le_self 100 (by omega)
  have ht : k/500 < 100^(m+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 100) (k/500)
  have hp : 0 < 500*10^m := by positivity
  have he : 100^m = 10^m * 10^m := by
    rw [show (100:ℕ)=10*10 by decide, mul_pow]
  refine ⟨m,(Nat.le_div_iff_mul_le hp).mpr ?_,(Nat.div_lt_iff_lt_mul hp).mpr ?_⟩
  · rw [show 10^m * (500*10^m) = 100^m * 500 by rw [he]; ring]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 500)).mp hs
  · rw [show 100*10^m * (500*10^m) = 100^(m+1) * 500 by rw [pow_succ 100 m,he]; ring]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 500)).mp ht

lemma transfer (x i : ℕ) (hz : 0 ∈ Nat.digits 10 (x / 10^i)) : 0 ∈ Nat.digits 10 x := by
  induction i generalizing x with
  | zero => simpa using hz
  | succ i ih =>
    by_cases hx : x = 0
    · simp [hx] at hz
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx]
    apply List.mem_cons.mpr
    right
    apply ih
    rwa [Nat.div_div_eq_div_mul, ← pow_succ']

lemma noPadding (x d : ℕ) (h : 10^d ≤ x) (hz : 0 ∉ Nat.digits 10 x) :
    ∀ i < d, x / 10^i % 10 ≠ 0 := by
  intro i hi he
  have hp : 0 < x / 10^i := Nat.div_pos ((Nat.pow_le_pow_right (by decide) hi.le).trans h) (by positivity)
  apply hz
  apply transfer x i
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hp.ne']
  exact List.mem_cons.mpr (Or.inl he.symm)

lemma block (x d : ℕ) (h : ∀ i < d, x / 10^i % 10 ≠ 0) :
    ∀ i < d, x % 10^d / 10^i % 10 ≠ 0 := by
  intro i hi
  have hv : 10^i * 10 ∣ (10:ℕ)^d := by
    rw [← pow_succ]
    exact pow_dvd_pow 10 hi
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hv,
    Nat.mod_mul_right_div_self]
  exact h i hi

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
lemma initial : ∀ j : Fin 431, 0 ∈ Nat.digits 10 (3^(69+j.val)) := by decide +kernel

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a305931_c2.main := by
  intro h1 h2 h3 k hk
  by_cases hs : k < 500
  · have h := initial ⟨k-69,by omega⟩
    change 0 ∈ Nat.digits 10 (3^(69+(k-69))) at h
    rwa [show 69+(k-69)=k by omega] at h
  obtain ⟨m,hq,hq'⟩ := scale k (by omega)
  let b := 10^(m+4)
  let t := 500*10^m
  let q := k/t
  let r := k%t
  have eb : b = 10000*10^m := by unfold b; ring
  have hp : 0 < t := by unfold t; positivity
  have hqB : q < b := by change q < 100*10^m at hq'; omega
  have eq : r+t*q = k := Nat.mod_add_div k t
  obtain ⟨z,hz⟩ := h1 m
  obtain ⟨u,hu,hinv,hrec⟩ := h2 m r z hz
  obtain ⟨hl,hr⟩ := hrec q hqB
  change 3^(r+t*q) % b = 3^r % b at hl
  change q = (b-((3^r/b)*u)%b+(3^(r+t*q)/b%b)*u)%b at hr
  rw [eq] at hl hr
  have ht : t ≤ k := by
    have ha : 1 ≤ q := (Nat.one_le_pow m 10 (by decide)).trans hq
    exact (Nat.div_pos_iff.mp ha).2
  have hm : m < 10^m := Nat.lt_pow_self (by decide)
  have hlen : 10^((m+4)+(m+4)) ≤ (3:ℕ)^k := by
    calc
      _ ≤ (3^3)^((m+4)+(m+4)) := Nat.pow_le_pow_left (by decide) _
      _ ≤ 3^k := by rw [← pow_mul]; apply Nat.pow_le_pow_right (by decide); unfold t at ht; omega
  by_contra bad
  have hlower := block (3^k) (m+4)
    (noPadding _ _ ((Nat.pow_le_pow_right (by decide) (Nat.le_add_right (m+4) (m+4))).trans hlen) bad)
  change ∀ i < m+4, 3^k % b / 10^i % 10 ≠ 0 at hlower
  rw [hl] at hlower
  have hlower' : ∀ i < m+4, 3^r / 10^i % 10 ≠ 0 := by
    intro i hi
    have hd : 10^i * 10 ∣ b := by rw [← pow_succ]; exact pow_dvd_pow 10 hi
    have hh := hlower i hi
    rwa [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd, Nat.mod_mul_right_div_self] at hh
  have hh : 10^(m+4) ≤ 3^k / b := by
    rw [Nat.le_div_iff_mul_le (by unfold b; positivity)]
    simpa only [b, pow_add 10 (m+4) (m+4)] using hlen
  have hn : 0 ∉ Nat.digits 10 (3^k/b) := fun h => bad (transfer _ (m+4) h)
  have hhigh := block _ _ (noPadding _ _ hh hn)
  have a := h3 m r u (3^k/b%b) (Nat.mod_lt k hp) hu hinv
    (Nat.mod_lt _ (by unfold b; positivity)) hlower' hhigh
  change 10^m ≤ (b-((3^r/b)*u)%b+(3^k/b%b)*u)%b →
    (b-((3^r/b)*u)%b+(3^k/b%b)*u)%b < 100*10^m →
    0 ∈ Nat.digits 10 (3^(r+t*((b-((3^r/b)*u)%b+(3^k/b%b)*u)%b))/(b*b)) at a
  rw [← hr,eq] at a
  exact bad (transfer _ ((m+4)+(m+4)) (by rw [pow_add]; exact a hq hq'))

end OMA.R_oeis_a305931_c2_R1
