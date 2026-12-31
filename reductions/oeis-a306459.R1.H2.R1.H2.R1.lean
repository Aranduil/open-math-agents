import OMAReductions.R_oeis_a306459_R1_H2_R1

-- Reduction oeis-a306459.R1.H2.R1.H2.R1 of step oeis-a306459.R1.H2.R1.H2
-- Credit: @Cube-Oakley
-- Source: https://oeis.org/A306459 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/74d1a4ce3c20ae5159275afe32093af8bc461cf1/reductions/oeis-a306459.R1.H2.R1.lean (centering identity by @Alewawa)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406792 (our earlier interval arithmetic)

/-!
For Sun's conjecture, T(j) = choose(j+2,3). The finite proof
covers 0 ≤ n < T(2187). Any two indices of like parity give the
centered square required by the parent, in either range.

For larger n take m = 3^t with T(3m) ≤ n < T(9m). Choose the
modulus q to be the next multiple of 4m above 4n. The two
hypotheses are signed exponential sum estimates and remain open.
H1 concerns frequencies near rationals of small denominator.
H2 controls the loss away from these arcs. Only the real parts
enter. The range z < 3m allows exact cancellation at the nonzero
frequencies killed by m. This follows from the
permutation property of j ↦ T(3j+s) modulo 3^t, proved below.

The 75 finite blocks use balanced shift unions for the small
summands and clip the last shifts to the output window. Lean
recomputes the 626 extra four-tuples at their actual sums.
-/

namespace OMA.R_oeis_a306459_R1_H2_R1_H2_R1

open Finset

/- Real parts of the signed Fourier sums on the major and minor arcs.
The major arcs consist of the a/q with |da/q - b| ≤ √m/q for
some integers b and 1 ≤ d ≤ √m. The zero frequency and the other
frequencies annihilated by m are handled in the proof. -/
def H1 : Prop :=
  ∀ n t : ℕ, 6 ≤ t → (3*3^t+2).choose 3 ≤ n → n < (9*3^t+2).choose 3 →
    let m := (3:ℕ)^t
    let q := m * (4 * (n/m+1))
    let T := fun j : ℕ => (j+2).choose 3
    let W := (range (n+1)).filter (fun w => w^3 ≤ n)
    let B := (range (n+1)).filter (fun x => T x ≤ n)
    let K := (univ : Finset (ZMod q)).filter (fun a => (m : ZMod q)*a ≠ 0)
    let arc := fun a : ZMod q => ∃ d ∈ Icc 1 m.sqrt,
      ((d : ZMod q)*a).val ≤ m.sqrt ∨ (-((d : ZMod q)*a)).val ≤ m.sqrt
    let χ := fun (a : ZMod q) (x : ℕ) => ZMod.stdAddChar ((x : ZMod q)*a)
    let F := fun a : ZMod q => (ZMod.stdAddChar (-(n : ZMod q)*a) *
      (∑ w ∈ W, χ a (w^3)) * (∑ x ∈ B, χ a (T x))^2 *
      (∑ z ∈ range (3*m), χ a (T z))).re
    0 ≤ ∑ a ∈ K.filter arc, F a

def H2 : Prop :=
  ∀ n t : ℕ, 6 ≤ t → (3*3^t+2).choose 3 ≤ n → n < (9*3^t+2).choose 3 →
    let m := (3:ℕ)^t
    let q := m * (4 * (n/m+1))
    let T := fun j : ℕ => (j+2).choose 3
    let W := (range (n+1)).filter (fun w => w^3 ≤ n)
    let B := (range (n+1)).filter (fun x => T x ≤ n)
    let K := (univ : Finset (ZMod q)).filter (fun a => (m : ZMod q)*a ≠ 0)
    let arc := fun a : ZMod q => ∃ d ∈ Icc 1 m.sqrt,
      ((d : ZMod q)*a).val ≤ m.sqrt ∨ (-((d : ZMod q)*a)).val ≤ m.sqrt
    let χ := fun (a : ZMod q) (x : ℕ) => ZMod.stdAddChar ((x : ZMod q)*a)
    let F := fun a : ZMod q => (ZMod.stdAddChar (-(n : ZMod q)*a) *
      (∑ w ∈ W, χ a (w^3)) * (∑ x ∈ B, χ a (T x))^2 *
      (∑ z ∈ range (3*m), χ a (T z))).re
    let mass := (W.card : ℝ) * (B.card : ℝ)^2 * ((3*m : ℕ) : ℝ)
    (-mass) < ∑ a ∈ K.filter (fun a => ¬ arc a), F a

section ArcEstimates

/- Useful normalisations for sums and consecutive differences. -/
theorem tet_mul (j : ℕ) : 6 * (j+2).choose 3 = j*(j+1)*(j+2) := by
  have h : (j+2).choose 3 * 3 = (j+2).choose 2 * ((j+2)-2) :=
    Nat.choose_succ_right_eq (j+2) 2
  have k : (j+2).choose 2 * 2 = (j+2).choose 1 * ((j+2)-1) :=
    Nat.choose_succ_right_eq (j+2) 1
  rw [Nat.choose_one_right, show j+2-1=j+1 by omega] at k
  rw [Nat.add_sub_cancel] at h
  calc
    _ = (j+2).choose 3 * 3 * 2 := by ring
    _ = (j+2).choose 2 * 2 * j := by rw [h]; ring
    _ = _ := by rw [k]; ring

theorem tet_div (j : ℕ) : j*(j+1)*(j+2)/6 = (j+2).choose 3 :=
  Nat.div_eq_of_eq_mul_right (by decide) (tet_mul j).symm

/- Every one of the three subsequences indexed by 3j+s is a
permutation modulo 3^t on a full block. If j changes by d, the
change in twice the tetrahedral number is d times a unit mod 3. -/
set_option maxHeartbeats 900000 in
theorem ternary_inj (s t : ℕ) :
    Function.Injective (fun i : Fin (3^t) =>
      (⟨(3*i.val+s+2).choose 3 % 3^t,Nat.mod_lt _ (by positivity)⟩ : Fin (3^t))) := by
  have one (i j : ℕ) (hi : i < 3^t) (hj : j < 3^t) (hij : i ≤ j)
      (h : (3*i+s+2).choose 3 % 3^t = (3*j+s+2).choose 3 % 3^t) : i = j := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
    let F := fun k : ℕ => (3*k+s+2).choose 3
    let u := 3 * (9*i^2 + 9*i*d + 3*d^2 + 6*i*s + 3*d*s + 6*i + 3*d + s^2 + 2*s) + 2
    have step : 2*F (i+d) = 2*F i + d*u := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      unfold F u
      rw [Nat.mul_add 3 (2*_),
        ←Nat.mul_assoc,←Nat.mul_assoc 3 2]
      change 6 * (3*(i+d)+s+2).choose 3 = 6 * (3*i+s+2).choose 3 + _
      rw [tet_mul,tet_mul]
      ring
    have cop : Nat.Coprime (3^t) u := by
      apply Nat.Coprime.pow_left
      apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
      unfold u
      omega
    have le : F i ≤ F (i+d) := Nat.choose_le_choose 3 (by omega)
    have dvd : 3^t ∣ F (i+d) - F i := (Nat.modEq_iff_dvd' le).mp h
    have hd : 3^t ∣ d := by
      apply cop.dvd_of_dvd_mul_right
      rw [show d*u = 2*(F (i+d)-F i) by omega]
      exact dvd_mul_of_dvd_right dvd _
    have : d = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  intro a b h
  have eq : (3*a.val+s+2).choose 3 % 3^t =
      (3*b.val+s+2).choose 3 % 3^t := congrArg Fin.val h
  apply Fin.ext
  rcases le_total a.val b.val with hle|hle
  · exact one _ _ a.isLt b.isLt hle eq
  · exact (one _ _ b.isLt a.isLt hle eq.symm).symm

/- Orthogonality on each progression, even when its modulus is
strictly smaller than the ambient cyclic group. -/
set_option maxHeartbeats 1000000 in
theorem ternary_sum {q : ℕ} [NeZero q] (s t : ℕ) (a : ZMod q)
    (hz : a ≠ 0) (hp : ((3^t : ℕ) : ZMod q) * a = 0) :
    (∑ j ∈ range (3^t), ZMod.stdAddChar (((3*j+s+2).choose 3 : ZMod q)*a)) = 0 := by
  let m := (3:ℕ)^t
  let r := fun j : ℕ => (3*j+s+2).choose 3
  let u := fun i : Fin m => (⟨r i.val % m,Nat.mod_lt _ (by unfold m; positivity)⟩ : Fin m)
  have bij : Function.Bijective u := ⟨ternary_inj s t,Finite.surjective_of_injective (ternary_inj s t)⟩
  have phase (j : ℕ) : (r j : ZMod q)*a = ((r j % m : ℕ) : ZMod q)*a := by
    have h : ((r j % m : ℕ) : ZMod q) + (m : ZMod q)*((r j / m : ℕ) : ZMod q) = r j := by
      rw [←Nat.cast_mul,←Nat.cast_add,Nat.mod_add_div]
    calc
      _ = (((r j % m : ℕ) : ZMod q) + (m : ZMod q)*((r j / m : ℕ) : ZMod q))*a := by rw [h]
      _ = ((r j % m : ℕ) : ZMod q)*a + ((r j / m : ℕ) : ZMod q)*((m : ZMod q)*a) := by ring
      _ = _ := by rw [show (m : ZMod q)*a=0 from hp,mul_zero,add_zero]
  have pow (k : ℕ) : ZMod.stdAddChar ((k : ZMod q)*a) = ZMod.stdAddChar a ^ k := by
    rw [← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
  have gp : (∑ j ∈ range m, ZMod.stdAddChar a ^ j) = 0 := by
    have h := geom_sum_mul (ZMod.stdAddChar a) m
    rw [← pow,show (m : ZMod q)*a = 0 from hp,AddChar.map_zero_eq_one,sub_self] at h
    refine (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ?_)
    intro he
    exact hz (ZMod.injective_stdAddChar (he.trans (AddChar.map_zero_eq_one _).symm))
  refine Eq.trans ?_ gp
  apply Finset.sum_bij (fun j _ => r j % m)
  · exact fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (by unfold m; positivity))
  · intro j hj k hk he
    exact congrArg Fin.val (bij.1 (a₁ := ⟨j,mem_range.mp hj⟩) (a₂ := ⟨k,mem_range.mp hk⟩)
      (Fin.ext he))
  · intro j hj
    obtain ⟨x,hx⟩ := bij.2 ⟨j,mem_range.mp hj⟩
    exact ⟨x.val,mem_range.mpr x.isLt,congrArg Fin.val hx⟩
  · intro j _
    change ZMod.stdAddChar ((r j : ZMod q)*a) = _
    rw [phase,pow]

theorem ternary_cancel {q : ℕ} [NeZero q] (t : ℕ) (a : ZMod q)
    (hz : a ≠ 0) (hp : ((3^t : ℕ) : ZMod q) * a = 0) :
    (∑ i ∈ range (3*3^t), ZMod.stdAddChar (((i+2).choose 3 : ZMod q)*a)) = 0 := by
  let f := fun i : ℕ => ZMod.stdAddChar (((i+2).choose 3 : ZMod q)*a)
  have split (b : ℕ) : (∑ i ∈ range (3*b), f i) =
      ∑ j ∈ range b, ∑ s ∈ range 3, f (3*j+s) := by
    induction b with
    | zero => simp
    | succ b ih => rw [sum_range_succ (n := b),Nat.mul_succ,sum_range_add,ih]
  change (∑ i ∈ range (3*3^t), f i) = 0
  rw [split, sum_comm]
  exact Finset.sum_eq_zero (fun s _ => ternary_sum s t a hz hp)

/- Discrete Fourier inversion, in the direction needed here.
The summands are bounded to avoid identifying n with n+q. -/
set_option maxHeartbeats 1800000 in
theorem invert {q : ℕ} [NeZero q] (n : ℕ) (T : ℕ → ℕ) (W B C : Finset ℕ)
    (large : 4*n < q) (hw : ∀ w ∈ W, w^3 ≤ n)
    (hb : ∀ x ∈ B, T x ≤ n) (hc : ∀ z ∈ C, T z ≤ n) :
    let χ := fun (a : ZMod q) (x : ℕ) => ZMod.stdAddChar ((x : ZMod q)*a)
    let P := fun a : ZMod q => ZMod.stdAddChar (-(n : ZMod q)*a) *
      (∑ w ∈ W, χ a (w^3)) * (∑ x ∈ B, χ a (T x))^2 * (∑ z ∈ C, χ a (T z))
    0 < (∑ a : ZMod q, (P a).re) →
    ∃ w x y z : ℕ, w^3 + T x + T y + T z = n := by
  intro χ P pos
  by_contra miss
  push Not at miss
  have expand (a : ZMod q) : P a =
      ∑ z ∈ C, ∑ y ∈ B, ∑ x ∈ B, ∑ w ∈ W,
        ZMod.stdAddChar ((((w^3 + T x + T y + T z : ℕ) : ZMod q)-(n : ZMod q))*a) := by
    dsimp only [P,χ]
    rw [pow_two,←mul_assoc _ (∑ x ∈ B, _) (∑ x ∈ B, _)]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro w _
    simp only [←AddChar.map_add_eq_mul,Nat.cast_add]
    congr 1
    ring
  have zero : (∑ a : ZMod q, P a) = 0 := by
    simp_rw [expand]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro z hz
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro y hy
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro w hw'
    have ne : ((w^3 + T x + T y + T z : ℕ) : ZMod q) - (n : ZMod q) ≠ 0 := by
      intro he
      have he' := congrArg ZMod.val (sub_eq_zero.mp he)
      have bound : w^3 + T x + T y + T z < q := by
        have := hw w hw'
        have tx := hb x hx
        have ty := hb y hy
        have tz := hc z hz
        omega
      rw [ZMod.val_natCast_of_lt bound,ZMod.val_natCast_of_lt (show n < q by omega)] at he'
      exact miss w x y z he'
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q ne)
  rw [←Complex.re_sum,zero,Complex.zero_re] at pos
  exact (lt_irrefl _ pos)

set_option maxHeartbeats 2400000 in
theorem from_arcs (h1 : H1) (h2 : H2) (n t : ℕ) (ht : 6 ≤ t)
    (lo : (3*3^t+2).choose 3 ≤ n) (hi : n < (9*3^t+2).choose 3) :
    ∃ w x y z : ℕ, w^3 + (x+2).choose 3 + (y+2).choose 3 + (z+2).choose 3 = n := by
  let m := (3:ℕ)^t
  let q := m * (4 * (n/m+1))
  let T := fun j : ℕ => (j+2).choose 3
  let W := (range (n+1)).filter (fun w => w^3 ≤ n)
  let B := (range (n+1)).filter (fun x => T x ≤ n)
  let K := (univ : Finset (ZMod q)).filter (fun a => (m : ZMod q)*a ≠ 0)
  let arc := fun a : ZMod q => ∃ d ∈ Icc 1 m.sqrt,
    ((d : ZMod q)*a).val ≤ m.sqrt ∨ (-((d : ZMod q)*a)).val ≤ m.sqrt
  let χ := fun (a : ZMod q) (x : ℕ) => ZMod.stdAddChar ((x : ZMod q)*a)
  let F := fun a : ZMod q => (ZMod.stdAddChar (-(n : ZMod q)*a) *
    (∑ w ∈ W, χ a (w^3)) * (∑ x ∈ B, χ a (T x))^2 *
    (∑ z ∈ range (3*m), χ a (T z))).re
  let mass := (W.card : ℝ) * (B.card : ℝ)^2 * ((3*m : ℕ) : ℝ)
  have big : 4*n < q := by
    have hm : 0 < m := by unfold m; positivity
    have h := Nat.mod_lt n hm
    have nd := Nat.mod_add_div n m
    unfold q
    rw [show m*(4*(n/m+1)) = 4*(m*(n/m))+4*m by ring]
    omega
  have low : 0 ≤ ∑ a ∈ K.filter arc, F a := h1 n t ht lo hi
  have high : -mass < ∑ a ∈ K.filter (fun a => ¬ arc a), F a := h2 n t ht lo hi
  have mainFreq : F 0 = mass := by
    simp [F,χ,AddChar.map_zero_eq_one,mass,nsmul_eq_mul,pow_two]
  have zero : ∀ a : ZMod q, a ≠ 0 → (m : ZMod q)*a = 0 → F a = 0 := by
    intro a ha hm
    have he : (∑ z ∈ range (3*m), χ a (T z)) = 0 := ternary_cancel t a ha hm
    unfold F
    rw [he,mul_zero,Complex.zero_re]
  have killed : (∑ a ∈ univ.filter (fun a : ZMod q => ¬ (m : ZMod q)*a ≠ 0), F a) = mass := by
    rw [Finset.sum_eq_single_of_mem 0 (by simp)]
    · exact mainFreq
    · intro a ha ne
      exact zero a ne (not_ne_iff.mp (Finset.mem_filter.mp ha).2)
  have split : (∑ a ∈ K, F a) + mass = ∑ a, F a := by
    rw [←killed]
    exact sum_filter_add_sum_filter_not univ (fun a : ZMod q => (m : ZMod q)*a ≠ 0) F
  have rest := sum_filter_add_sum_filter_not K arc F
  have pos : 0 < ∑ a, F a := by linarith only [low,high,split,rest]
  refine invert (q := q) n T W B (range (3*m)) big (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_filter.mp h).2) ?_ pos
  intro z hz
  exact le_trans (Nat.choose_le_choose 3 (Nat.add_le_add_right (mem_range.mp hz).le 2)) lo

end ArcEstimates

theorem locate (n : ℕ) (hn : 1745784414 ≤ n) :
    ∃ t : ℕ, 6 ≤ t ∧ (3*3^t+2).choose 3 ≤ n ∧ n < (9*3^t+2).choose 3 := by
  let P := fun t : ℕ => (3*3^t+2).choose 3 ≤ n
  have init : P 6 := by
    show (3*3^6+2).choose 3 ≤ n
    rw [←tet_div]
    exact hn
  have n6 : 6 ≤ n := by omega
  let t := Nat.findGreatest P n
  have ht : 6 ≤ t := Nat.le_findGreatest n6 init
  have lo : (3*3^t+2).choose 3 ≤ n := Nat.findGreatest_spec n6 init
  have hb : t < n := by
    have he : t < 3^t := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by decide) t)
    have hg := tet_mul (3*3^t)
    have hm : 2 ≤ (3*3^t+1)*(3*3^t+2) := by
      exact Nat.le_trans (by decide : 2 ≤ 1*2) (Nat.mul_le_mul (by omega) (by omega))
    have := Nat.mul_le_mul_left (3*3^t) hm
    rw [←Nat.mul_assoc] at this
    omega
  have hi : ¬ P (t+1) := Nat.findGreatest_is_greatest (P := P) (n := n)
    (k := t+1) (Nat.lt_succ_self t) hb
  refine ⟨t,ht,lo,Nat.lt_of_not_ge ?_⟩
  unfold P at hi
  rwa [show 3*3^(t+1)=9*3^t by ring] at hi

/- The parity condition needed for centering is automatic. Of
three tetrahedral indices, two have the same parity. -/
private theorem pair_centered (c d : ℕ) (h : d ≤ c) :
    (c+d+2).choose 3 + (c-d+2).choose 3 =
      2*(c+2).choose 3 + (c+1)*d^2 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  rw [Nat.add_sub_cancel_left,Nat.mul_add,Nat.mul_add 6 (2*_),
    show 6*(2*((d+b+2).choose 3)) = 2*(6*((d+b+2).choose 3)) by ring,
    tet_mul,tet_mul,tet_mul]
  ring

theorem pair_of_parity (x y : ℕ) (h : x%2 = y%2) :
    ∃ c d : ℕ, d ≤ c ∧ (x+2).choose 3 + (y+2).choose 3 =
      2*(c+2).choose 3 + (c+1)*d^2 := by
  have ordered (a b : ℕ) (le : a ≤ b) (hm : a%2 = b%2) :
      ∃ c d : ℕ, d ≤ c ∧ (a+2).choose 3 + (b+2).choose 3 =
        2*(c+2).choose 3 + (c+1)*d^2 := by
    let c := (a+b)/2
    let d := (b-a)/2
    have hd : d ≤ c := by unfold d c; omega
    refine ⟨c,d,hd,?_⟩
    rw [←pair_centered c d hd,show c+d=b by unfold c d; omega,
        show c-d=a by unfold c d; omega,Nat.add_comm]
  rcases le_total x y with hxy|hyx
  · exact ordered x y hxy h
  rw [Nat.add_comm ((x+2).choose 3)]
  exact ordered y x hyx h.symm

theorem to_square (n w x y z : ℕ)
    (h : w^3 + (x+2).choose 3 + (y+2).choose 3 + (z+2).choose 3 = n) :
    ∃ a b c : ℕ,
      let base := a^3 + (b+2).choose 3 + 2*(c+2).choose 3
      let r := n - base
      let d := Nat.sqrt (r / (c+1))
      base ≤ n ∧ d ≤ c ∧ (c+1)*d^2 = r := by
  have center : ∃ b c d : ℕ, d ≤ c ∧
      w^3 + (b+2).choose 3 + 2*(c+2).choose 3 + (c+1)*d^2 = n := by
    rcases show x%2=y%2 ∨ x%2=z%2 ∨ y%2=z%2 by omega with h1|h1|h1
    · obtain ⟨c,d,hd,hc⟩ := pair_of_parity x y h1
      exact ⟨z,c,d,hd,by omega⟩
    · obtain ⟨c,d,hd,hc⟩ := pair_of_parity x z h1
      exact ⟨y,c,d,hd,by omega⟩
    · obtain ⟨c,d,hd,hc⟩ := pair_of_parity y z h1
      exact ⟨x,c,d,hd,by omega⟩
  obtain ⟨b,c,d,hd,hc⟩ := center
  refine ⟨w,b,c,?_⟩
  dsimp only
  rw [show n - (w^3 + (b+2).choose 3 + 2*(c+2).choose 3) = (c+1)*d^2 by omega,
    Nat.mul_div_cancel_left _ (Nat.succ_pos c), Nat.sqrt_eq']
  exact ⟨by omega,hd,rfl⟩

/- Compute small translates at each node. Splitting a range of indices
in half only needs shifts by the difference between the first values of
the two halves. We need soundness even when the depth is too small. -/
private theorem read_pool (f : ℕ → ℕ) (hf : Monotone f) (s depth a n j : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => s)
      (fun _ g i k => if k ≤ 1 then s else
        g i (k/2) ||| (g (i+k/2) (k-k/2) <<< (f (i+k/2)-f i))) depth a n).testBit j = true) :
    ∃ x y : ℕ, s.testBit y = true ∧ f x + y = j + f a := by
  induction depth generalizing a n j with
  | zero => exact ⟨a,j,h,by omega⟩
  | succ depth ih =>
    let g := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => s)
      (fun _ g i k => if k ≤ 1 then s else
        g i (k/2) ||| (g (i+k/2) (k-k/2) <<< (f (i+k/2)-f i))) depth
    change (if n ≤ 1 then s else g a (n/2) |||
      (g (a+n/2) (n-n/2) <<< (f (a+n/2)-f a))).testBit j = true at h
    split at h
    · exact ⟨a,j,h,by omega⟩
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih _ _ _ h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨x,y,hy,he⟩ := ih _ _ _ h.2
    have := hf (Nat.le_add_right a (n/2))
    exact ⟨x,y,hy,by omega⟩

/- The long fourth pass only keeps bits in the requested window. -/
private theorem read_rows (f : ℕ → ℕ) (s L base d k n mask : ℕ) (hl : L ≤ n) :
    let row := fun i => if base + f i ≤ L then (s >>> (L-(base+f i))) &&& mask
      else (s &&& mask) <<< (base+f i-L)
    (Nat.rec (motive := fun _ => ℕ) 0 (fun i v => v ||| row (d+i)) k).testBit (n-L) = true →
    ∃ x y : ℕ, s.testBit y = true ∧ f x + base + y = n := by
  intro row
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    change ((Nat.rec (motive := fun _ => ℕ) 0 (fun i v => v ||| row (d+i)) k) |||
      row (d+k)).testBit (n-L) = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    unfold row at h
    split at h
    · rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight] at h
      exact ⟨d+k,_,h.1,by omega⟩
    · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_and,Bool.and_eq_true] at h
      exact ⟨d+k,_,h.2.1,by omega⟩

/- The first pass uses cubes. The next three use T(i) = choose(i+2,3).
Individual tuples fill any holes in the much smaller search boxes. -/
set_option maxHeartbeats 1700000 in
private theorem mixed_block (L U a b h c d e : ℕ) (extra : List (ℕ × ℕ × ℕ × ℕ)) :
  let f := fun n : ℕ => n*(n+1)*(n+2)/6
  let cube := fun i : ℕ => i^3
  let pass := fun (g : ℕ → ℕ) (s t n : ℕ) =>
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => s)
      (fun _ r i k => if k ≤ 1 then s else
        r i (k/2) ||| (r (i+k/2) (k-k/2) <<< (g (i+k/2)-g i))) 12 t n
  let triple := pass f (pass f (pass cube 1 0 a) 0 b) h c
  let mask := (1 <<< (U-L)) - (1 : ℕ)
  let row := fun i => if f h + f i ≤ L then (triple >>> (L-(f h+f i))) &&& mask
    else (triple &&& mask) <<< (f h+f i-L)
  let arr := Nat.rec (motive := fun _ => ℕ) 0 (fun i v => v ||| row (d+i)) e
  let mark := fun r : ℕ × ℕ × ℕ × ℕ => cube r.1 + f r.2.1 + f r.2.2.1 + f r.2.2.2
  let rest := extra.foldr (fun r z =>
    if L ≤ mark r then z ||| (1 <<< (mark r-L)) else z) (0 : ℕ)
  ((arr ||| rest) &&& mask) = mask →
  ∀ n : ℕ, L ≤ n → n < U → ∃ w x y z : ℕ, w^3 + f x + f y + f z = n := by
  intro f cube pass triple mask row arr mark rest cert n hl hu
  have mono : Monotone f := by
    intro i j hij
    exact Nat.div_le_div_right (Nat.mul_le_mul
      (Nat.mul_le_mul hij (Nat.add_le_add_right hij _)) (Nat.add_le_add_right hij _))
  have mc : Monotone cube := fun _ _ h => Nat.pow_le_pow_left h 3
  have hit : mask.testBit (n-L) = true := by
    unfold mask
    rw [Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    omega
  rw [←cert,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit.1 with hw|hx
  · obtain ⟨r,i,hi,eq1⟩ := read_rows f triple L (f h) d e n mask hl hw
    obtain ⟨s,j,hj,eq2⟩ := read_pool f mono _ 12 h c _ hi
    obtain ⟨t,k,hk,eq3⟩ := read_pool f mono _ 12 0 b _ hj
    obtain ⟨w,l,hl',eq4⟩ := read_pool cube mc 1 12 0 a _ hk
    have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hl'
    have : f 0 = 0 := rfl
    have zc : cube 0 = 0 := rfl
    refine ⟨w,t,s,r,?_⟩
    change cube w + f t + f s + f r = n
    omega
  · have extract (xs : List (ℕ × ℕ × ℕ × ℕ)) (hs : (xs.foldr (fun r z =>
        if L ≤ mark r then z ||| (1 <<< (mark r-L)) else z) (0 : ℕ)).testBit (n-L) = true) :
        ∃ r, mark r = n := by
      induction xs with
      | nil => simp at hs
      | cons x xs ih =>
        rw [List.foldr_cons] at hs
        split at hs
        · rw [Nat.testBit_or,Bool.or_eq_true] at hs
          rcases hs with hs|hs
          · exact ih hs
          rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at hs
          exact ⟨x,by omega⟩
        · exact ih hs
    obtain ⟨r,hr⟩ := extract extra hx
    exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2,hr⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem mixed_interval (n : ℕ) (hu : n < 1745784414) :
    ∃ w x y z : ℕ, w^3 + x*(x+1)*(x+2)/6 + y*(y+1)*(y+2)/6 + z*(z+1)*(z+2)/6 = n := by
  by_cases h74 : 1723284414 ≤ n
  · refine mixed_block 1723284414 1745784414 158 349 156 697 2128 59
      [(2,134,1853,1583),(0,233,2050,1197),(0,785,1987,1263),(5,153,2054,1188),(4,12,2084,1091),
       (0,636,1784,1641),(1,419,2038,1221),(3,641,2090,993),(13,315,2011,1303),(2,965,1698,1661),
       (0,181,1805,1650),(3,46,2183,61),(0,295,1967,1408),(1,1282,1826,1307),(0,28,1939,1466),
       (1,689,1943,1406),(0,1073,1691,1635),(1,849,1878,1476),(2,1276,1817,1334),(3,413,1973,1393)] ?_ n h74 hu
    as_aux_lemma => decide +kernel
  by_cases h73 : 1700784414 ≤ n
  · refine mixed_block 1700784414 1723284414 158 348 156 695 2118 60
      [(1,411,2077,1053),(1,1042,1921,1255),(7,117,2112,926),(0,323,1942,1420),(0,454,2152,547),
       (3,219,1881,1529),(1,321,2101,978),(3,306,1893,1508),(0,1245,1787,1377),(3,462,2111,909),
       (0,1240,1706,1501),(2,957,2001,1115),(2,101,2118,923),(4,250,2065,1137),(2,941,1940,1292),
       (2,148,1768,1683),(1,71,2089,1058),(2,665,2121,778),(0,552,1892,1499),(0,46,2177,81),
       (0,1331,1774,1334),(14,327,2070,1123)] ?_ n h73 (Nat.lt_of_not_ge h74)
    as_aux_lemma => decide +kernel
  by_cases h72 : 1678284414 ≤ n
  · refine mixed_block 1678284414 1700784414 157 348 156 694 2108 61
      [(0,952,1974,1144),(0,865,1901,1369),(1,113,1948,1391),(8,162,1795,1628),(3,757,1769,1605),
       (0,219,2022,1224),(1,670,2009,1194),(1,417,2142,604),(0,1123,1854,1327),(1,35,1792,1637),
       (0,483,2041,1152),(0,402,2076,1043),(2,1171,1854,1295),(0,955,1688,1648),(0,355,1970,1352),
       (2,854,1934,1321),(0,124,2027,1224),(1,113,2030,1218),(2,72,1821,1605),(0,415,2141,672)] ?_ n h72 (Nat.lt_of_not_ge h73)
    as_aux_lemma => decide +kernel
  by_cases h71 : 1655784414 ≤ n
  · refine mixed_block 1655784414 1678284414 157 347 155 693 2098 61
      [(0,1083,1802,1409),(2,108,1875,1495),(3,246,1949,1361),(0,215,1872,1501),(3,166,1891,1473),
       (0,373,1709,1701),(3,1122,1720,1514),(0,539,1754,1642),(1,1301,1648,1489),(1,1065,1882,1282),
       (6,376,2037,1141),(0,202,1717,1701),(4,880,2008,1067),(2,419,1831,1558),(1,230,1971,1325),
       (2,347,1810,1591),(0,28,1970,1331),(0,120,2003,1253),(11,54,2042,1144),(2,273,2083,989),
       (2,37,2099,921),(0,137,1810,1601),(0,1136,1659,1588),(1,123,2046,1140)] ?_ n h71 (Nat.lt_of_not_ge h72)
    as_aux_lemma => decide +kernel
  by_cases h70 : 1633284414 ≤ n
  · refine mixed_block 1633284414 1655784414 157 346 155 691 2089 60
      [(0,404,1712,1675),(0,878,1771,1526),(1,593,1740,1628),(1,331,1765,1622),(1,429,2046,1051),
       (0,914,1998,1027),(1,848,1993,1093),(4,441,1987,1239),(5,346,1968,1296),(0,1127,1763,1431),
       (2,408,2129,513),(0,137,2035,1125),(2,370,2131,508),(1,1051,1794,1431),(0,379,2064,1007),
       (4,470,2127,531),(4,419,1750,1644),(7,1060,1840,1349),(0,728,2013,1101),(2,488,2005,1195),
       (1,614,2112,617),(2,522,2060,1003),(8,400,1940,1363),(2,565,1978,1256),(0,398,2130,571),
       (1,167,1793,1606),(1,131,2069,1018),(2,617,1731,1650),(1,209,1756,1650)] ?_ n h70 (Nat.lt_of_not_ge h71)
    as_aux_lemma => decide +kernel
  by_cases h69 : 1610784414 ≤ n
  · refine mixed_block 1610784414 1633284414 156 345 154 690 2079 60
      [(3,50,2066,941),(0,1206,1761,1345),(1,230,1849,1492),(0,203,1818,1538),(1,243,2016,1133),
       (0,1230,1721,1395),(7,587,1978,1204),(4,79,2029,1101),(5,673,2000,1116),(2,893,1754,1533),
       (3,1201,1739,1396),(2,852,1935,1229),(0,211,2062,983),(0,6,1731,1656),(2,25,1720,1668),
       (4,51,1742,1644),(2,415,2077,893),(2,925,1870,1341),(10,616,2007,1127),(3,16,1885,1452),
       (1,1195,1757,1382),(3,110,2021,1151),(4,1209,1839,1215)] ?_ n h69 (Nat.lt_of_not_ge h70)
    as_aux_lemma => decide +kernel
  by_cases h68 : 1588284414 ≤ n
  · refine mixed_block 1588284414 1610784414 156 345 154 689 2068 62
      [(0,232,1695,1667),(2,991,1875,1250),(0,312,2017,1089),(2,26,2025,1073),(1,1246,1676,1426),
       (6,836,1725,1565),(6,381,2034,1029),(4,1096,1863,1211),(0,601,2077,731),(0,977,1766,1463),
       (0,563,2056,894),(0,234,1803,1548),(3,348,2045,997),(0,21,1804,1549),(7,783,1991,1069),
       (0,906,1853,1357),(0,1280,1676,1411),(1,665,1824,1486)] ?_ n h68 (Nat.lt_of_not_ge h69)
    as_aux_lemma => decide +kernel
  by_cases h67 : 1565784414 ≤ n
  · refine mixed_block 1565784414 1588284414 156 344 154 687 2058 62
      [(2,395,2074,752),(0,995,1912,1130),(0,285,1904,1357),(1,234,1993,1145),(1,1,1826,1496),
       (0,664,1947,1208),(1,26,1943,1281),(0,906,1963,1046),(2,930,1947,1086),(4,750,1790,1491),
       (1,147,2017,1083),(1,592,2033,960),(0,913,1996,921),(0,206,2033,1031),(0,995,1690,1546),
       (3,69,1874,1431)] ?_ n h67 (Nat.lt_of_not_ge h68)
    as_aux_lemma => decide +kernel
  by_cases h66 : 1543284414 ≤ n
  · refine mixed_block 1543284414 1565784414 155 343 153 686 2048 62
      [(0,253,1814,1485),(6,423,2089,424),(1,367,2065,751),(0,251,1767,1554),(3,1153,1801,1241),
       (3,472,1786,1517),(0,374,2010,1043),(5,911,1902,1187),(0,127,1810,1501),(1,665,1951,1168),
       (12,108,2003,1086),(0,807,1867,1320),(0,439,1982,1139),(5,162,1691,1653),(11,521,2048,859),
       (1,516,2024,979)] ?_ n h66 (Nat.lt_of_not_ge h67)
    as_aux_lemma => decide +kernel
  by_cases h65 : 1520784414 ≤ n
  · refine mixed_block 1520784414 1543284414 155 342 153 684 2037 62
      [(0,147,1918,1272),(0,1024,1826,1251),(0,96,1931,1246),(0,830,1817,1369),(3,810,1947,1073),
       (1,268,1905,1304),(0,1053,1709,1441),(0,172,1936,1237),(0,1122,1580,1560),(0,109,1837,1436),
       (0,449,1975,1111),(2,1192,1724,1331),(0,221,1898,1326),(2,804,1891,1238),(1,644,1856,1361),
       (0,523,1833,1423),(2,681,1878,1310),(9,752,1677,1595),(0,549,1758,1533),(4,417,2082,481),
       (2,184,1895,1339),(2,1033,1913,1038),(1,371,1966,1165),(0,396,2083,514),(0,199,1734,1589),
       (0,1251,1609,1460)] ?_ n h65 (Nat.lt_of_not_ge h66)
    as_aux_lemma => decide +kernel
  by_cases h64 : 1498284414 ≤ n
  · refine mixed_block 1498284414 1520784414 155 342 153 682 2027 62
      [(5,1233,1696,1306),(2,255,1803,1461),(4,275,1932,1209),(0,676,1931,1143),(0,922,1850,1237),
       (1,393,1650,1647),(2,483,2052,649),(2,112,1805,1466),(2,747,1794,1418),(0,787,1996,846),
       (0,403,1978,1076),(0,771,1711,1532),(3,672,1798,1437),(2,378,1761,1529),(0,996,1867,1168),
       (1,762,1837,1349),(1,413,1655,1651)] ?_ n h64 (Nat.lt_of_not_ge h65)
    as_aux_lemma => decide +kernel
  by_cases h63 : 1475784414 ≤ n
  · refine mixed_block 1475784414 1498284414 154 341 153 680 2016 63
      [(1,370,1976,1026),(0,307,1967,1066),(1,621,1795,1414),(2,463,1885,1272),(12,562,1835,1358),
       (1,1268,1566,1441),(7,561,1977,993),(0,324,1971,1070),(0,164,1939,1175),(0,826,1778,1401),
       (2,669,1990,917),(3,761,1970,953),(1,49,1736,1550),(2,441,2063,465),(7,614,1919,1186),
       (5,592,1987,973)] ?_ n h63 (Nat.lt_of_not_ge h64)
    as_aux_lemma => decide +kernel
  by_cases h62 : 1453284414 ≤ n
  · refine mixed_block 1453284414 1475784414 154 340 152 679 2006 62
      [(1,1165,1738,1235),(0,842,1803,1314),(1,489,1984,935),(0,352,1968,1027),(1,44,2006,879),
       (0,528,1918,1158),(5,771,1781,1384),(0,12,2062,81),(1,152,1897,1247),(2,496,1995,892),
       (0,618,1910,1163),(2,340,2016,835),(5,184,1893,1267)] ?_ n h62 (Nat.lt_of_not_ge h63)
    as_aux_lemma => decide +kernel
  by_cases h61 : 1430784414 ≤ n
  · refine mixed_block 1430784414 1453284414 154 339 152 677 1995 63
      [(2,803,1730,1422),(5,761,1871,1166),(0,80,2050,147),(1,974,1805,1219),(0,192,1995,876),
       (1,1060,1766,1243),(6,487,1987,872),(2,407,1779,1431),(4,28,1779,1442),(4,185,1770,1457),
       (1,807,1964,817),(0,51,2053,73),(2,49,2053,99),(4,116,1809,1399),(0,553,1871,1250),
       (7,330,1725,1519),(7,319,1925,1148),(0,368,2043,486),(3,812,1679,1508),(1,177,1642,1622)] ?_ n h61 (Nat.lt_of_not_ge h62)
    as_aux_lemma => decide +kernel
  by_cases h60 : 1408284414 ≤ n
  · refine mixed_block 1408284414 1430784414 153 338 151 676 1984 63
      [(2,743,1923,976),(0,141,1701,1524),(0,101,1917,1126),(0,163,1866,1254),(0,627,1666,1535),
       (1,593,1999,674),(1,249,1639,1599),(1,372,1856,1275),(0,923,1889,997),(7,901,1711,1406),
       (0,619,1964,894),(1,1020,1586,1515),(2,315,1627,1614),(4,787,1951,858),(0,218,1991,869),
       (0,533,1794,1382),(0,597,1824,1317),(0,547,1748,1452)] ?_ n h60 (Nat.lt_of_not_ge h61)
    as_aux_lemma => decide +kernel
  by_cases h59 : 1385784414 ≤ n
  · refine mixed_block 1385784414 1408284414 153 337 151 673 1973 63
      [(1,812,1848,1134),(2,878,1589,1540),(0,522,1704,1483),(8,4,1962,931),(1,1188,1522,1467),
       (8,394,1663,1547),(4,548,1992,683),(2,643,1934,962),(1,1132,1563,1462),(0,540,1897,1122),
       (2,1122,1678,1313),(3,727,1871,1141),(2,31,2035,128)] ?_ n h59 (Nat.lt_of_not_ge h60)
    as_aux_lemma => decide +kernel
  by_cases h58 : 1363284414 ≤ n
  · refine mixed_block 1363284414 1385784414 152 336 150 672 1962 63
      [(4,38,1811,1308),(0,110,1790,1347),(0,873,1748,1297),(5,930,1817,1117),(3,341,1661,1532),
       (2,1321,1444,1427),(5,197,1798,1340),(1,291,1723,1456),(3,1241,1539,1387),(0,403,1919,1031),
       (4,98,1721,1465),(1,38,1753,1420),(1,699,1764,1343),(6,975,1591,1489),(4,616,1918,995),
       (0,11,1925,1049),(0,1330,1528,1333),(0,167,1653,1557),(1,215,1953,943)] ?_ n h58 (Nat.lt_of_not_ge h59)
    as_aux_lemma => decide +kernel
  by_cases h57 : 1340784414 ≤ n
  · refine mixed_block 1340784414 1363284414 152 335 150 670 1950 64
      [(0,5,1935,925),(1,1109,1726,1155),(12,294,1919,989),(1,393,1591,1584),(0,731,1873,1037),
       (2,915,1863,946),(0,284,1935,939),(1,773,1621,1500),(3,621,1941,825),(0,374,1955,842),
       (1,539,1669,1491),(3,200,1925,998),(0,665,1932,857)] ?_ n h57 (Nat.lt_of_not_ge h58)
    as_aux_lemma => decide +kernel
  by_cases h56 : 1318284414 ≤ n
  · refine mixed_block 1318284414 1340784414 151 335 150 668 1939 64
      [(7,544,1951,682),(1,905,1842,970),(1,600,1721,1374),(1,121,1843,1181),(2,268,1939,846),
       (0,1153,1537,1402),(1,786,1756,1265),(8,647,1929,785),(1,861,1715,1312),(0,51,1888,1070),
       (3,459,1905,982),(3,906,1756,1216),(0,679,1669,1442),(0,555,1664,1472),(0,209,1727,1413),
       (2,314,1883,1088),(0,595,1954,700),(0,883,1728,1295)] ?_ n h56 (Nat.lt_of_not_ge h57)
    as_aux_lemma => decide +kernel
  by_cases h55 : 1295784414 ≤ n
  · refine mixed_block 1295784414 1318284414 151 334 149 666 1927 65
      [(3,120,1801,1243),(3,1031,1725,1157),(4,918,1610,1419),(0,297,1920,899),(0,803,1801,1141),
       (2,109,1738,1376),(0,415,1924,875),(0,563,1902,936),(0,1087,1630,1315)] ?_ n h55 (Nat.lt_of_not_ge h56)
    as_aux_lemma => decide +kernel
  by_cases h54 : 1273284414 ≤ n
  · refine mixed_block 1273284414 1295784414 151 333 149 664 1916 65
      [(0,13,1909,884),(0,427,1847,1084),(0,1029,1532,1437),(0,947,1582,1418),(4,1288,1429,1381),
       (2,952,1596,1403),(0,610,1889,905),(0,1183,1452,1443),(0,342,1968,401),(2,568,1875,984),
       (1,941,1558,1461),(2,104,1979,124),(3,674,1879,933),(1,414,1797,1235)] ?_ n h54 (Nat.lt_of_not_ge h55)
    as_aux_lemma => decide +kernel
  by_cases h53 : 1250784414 ≤ n
  · refine mixed_block 1250784414 1273284414 150 332 148 662 1904 65
      [(2,629,1772,1191),(1,376,1593,1508),(1,956,1520,1465),(1,1166,1539,1326),(2,403,1727,1332),
       (0,108,1716,1363),(0,171,1710,1374),(0,416,1621,1485),(6,297,1883,972)] ?_ n h53 (Nat.lt_of_not_ge h54)
    as_aux_lemma => decide +kernel
  by_cases h52 : 1228284414 ≤ n
  · refine mixed_block 1228284414 1250784414 150 331 148 660 1892 65
      [(4,851,1682,1264),(0,143,1827,1090),(0,1060,1512,1401),(0,421,1551,1533),(0,658,1831,1005),
       (9,391,1921,663),(3,976,1709,1150),(4,213,1817,1131),(3,72,1748,1285),(7,505,1698,1347),
       (1,180,1881,932),(1,348,1906,806)] ?_ n h52 (Nat.lt_of_not_ge h53)
    as_aux_lemma => decide +kernel
  by_cases h51 : 1205784414 ≤ n
  · refine mixed_block 1205784414 1228284414 149 330 148 657 1880 66
      [(0,358,1763,1200),(1,289,1690,1340),(0,489,1820,1038),(0,803,1810,942),(1,135,1755,1238),
       (1,326,1797,1137),(0,609,1801,1078)] ?_ n h51 (Nat.lt_of_not_ge h52)
    as_aux_lemma => decide +kernel
  by_cases h50 : 1183284414 ≤ n
  · refine mixed_block 1183284414 1205784414 149 329 147 656 1867 67
      [(0,333,1865,827),(0,203,1831,989),(0,2,1747,1214),(0,936,1711,1091),(7,682,1703,1237),
       (3,667,1828,907),(3,475,1841,934),(0,176,1837,987),(2,763,1758,1090),(0,697,1657,1318),
       (3,509,1709,1273),(3,631,1868,765)] ?_ n h50 (Nat.lt_of_not_ge h51)
    as_aux_lemma => decide +kernel
  by_cases h49 : 1160784414 ≤ n
  · refine mixed_block 1160784414 1183284414 148 327 146 654 1855 66
      [(2,1063,1499,1342),(1,174,1819,989),(6,1,1601,1430),(0,330,1905,433),(3,829,1555,1393),
       (1,501,1672,1311),(0,9,1615,1418)] ?_ n h49 (Nat.lt_of_not_ge h50)
    as_aux_lemma => decide +kernel
  by_cases h48 : 1138284414 ≤ n
  · refine mixed_block 1138284414 1160784414 148 326 146 651 1842 67
      [(4,701,1797,876),(0,543,1851,686),(0,720,1776,955),(0,644,1584,1379),(2,485,1852,773),
       (1,276,1644,1353)] ?_ n h48 (Nat.lt_of_not_ge h49)
    as_aux_lemma => decide +kernel
  by_cases h47 : 1115784414 ≤ n
  · refine mixed_block 1115784414 1138284414 147 325 145 650 1830 67
      [(3,844,1531,1360),(0,342,1756,1083),(1,157,1822,885),(0,139,1769,1066),(1,760,1626,1267),
       (1,121,1560,1439),(2,722,1803,815),(1,533,1539,1441),(8,339,1758,1098),(7,637,1511,1458)] ?_ n h47 (Nat.lt_of_not_ge h48)
    as_aux_lemma => decide +kernel
  by_cases h46 : 1093284414 ≤ n
  · refine mixed_block 1093284414 1115784414 147 324 145 647 1817 67
      [(1,1065,1583,1126),(2,463,1771,989),(5,1001,1589,1171),(0,11,1811,883),(3,915,1658,1100),
       (1,130,1633,1320),(4,1004,1491,1327)] ?_ n h46 (Nat.lt_of_not_ge h47)
    as_aux_lemma => decide +kernel
  by_cases h45 : 1070784414 ≤ n
  · refine mixed_block 1070784414 1093284414 146 323 144 645 1804 67
      [(0,493,1757,972),(7,745,1653,1168)] ?_ n h45 (Nat.lt_of_not_ge h46)
    as_aux_lemma => decide +kernel
  by_cases h44 : 1048284414 ≤ n
  · refine mixed_block 1048284414 1070784414 146 322 144 642 1790 69
      [(2,906,1607,1117),(0,97,1723,1056),(0,91,1792,814),(3,555,1765,875),(2,763,1747,829),
       (1,1082,1497,1199),(1,223,1784,881),(1,85,1776,917),(2,146,1795,846),(1,253,1779,911)] ?_ n h44 (Nat.lt_of_not_ge h45)
    as_aux_lemma => decide +kernel
  by_cases h43 : 1025784414 ≤ n
  · refine mixed_block 1025784414 1048284414 145 320 143 640 1777 68
      [(1,500,1776,769),(9,294,1497,1414),(0,240,1466,1451),(0,398,1796,721),(2,713,1661,1099)] ?_ n h43 (Nat.lt_of_not_ge h44)
    as_aux_lemma => decide +kernel
  by_cases h42 : 1003284414 ≤ n
  · refine mixed_block 1003284414 1025784414 144 319 143 637 1763 69
      [(8,628,1761,682),(1,385,1776,720),(9,66,1766,808),(1,963,1407,1332),(0,488,1770,737),
       (2,613,1474,1381),(2,280,1697,1051),(2,211,1694,1068),(1,51,1531,1360),(2,204,1585,1284),
       (0,10,1644,1187),(0,227,1609,1247)] ?_ n h42 (Nat.lt_of_not_ge h43)
    as_aux_lemma => decide +kernel
  by_cases h41 : 980784414 ≤ n
  · refine mixed_block 980784414 1003284414 144 318 142 635 1749 70
      [(0,384,1738,833),(3,402,1765,702),(6,839,1509,1236),(2,314,1734,881),(0,170,1578,1259),
       (2,529,1529,1304),(7,110,1677,1080),(2,433,1728,905),(0,835,1554,1183)] ?_ n h41 (Nat.lt_of_not_ge h42)
    as_aux_lemma => decide +kernel
  by_cases h40 : 958284414 ≤ n
  · refine mixed_block 958284414 980784414 143 316 141 632 1735 70
      [(6,934,1569,1022),(0,1171,1314,1232),(0,588,1662,987),(0,214,1708,931),(2,426,1513,1319),
       (4,489,1684,985)] ?_ n h40 (Nat.lt_of_not_ge h41)
    as_aux_lemma => decide +kernel
  by_cases h39 : 935784414 ≤ n
  · refine mixed_block 935784414 958284414 143 315 141 629 1721 70
      [(8,483,1496,1292),(0,587,1430,1362),(3,632,1642,997),(1,1131,1397,1145),(0,177,1697,927),
       (1,323,1775,421),(4,505,1757,539),(8,386,1657,1041)] ?_ n h39 (Nat.lt_of_not_ge h40)
    as_aux_lemma => decide +kernel
  by_cases h38 : 913284414 ≤ n
  · refine mixed_block 913284414 935784414 142 314 140 627 1706 71
      [(0,165,1663,965),(4,888,1451,1204),(0,142,1490,1299),(3,404,1571,1163),(4,498,1656,955),
       (0,817,1602,961),(1,857,1384,1314),(0,635,1690,778),(1,137,1532,1255),(0,102,1530,1259)] ?_ n h38 (Nat.lt_of_not_ge h39)
    as_aux_lemma => decide +kernel
  by_cases h37 : 890784414 ≤ n
  · refine mixed_block 890784414 913284414 141 312 139 624 1692 71
      [(2,164,1633,1024),(0,576,1703,675),(0,226,1650,979),(2,341,1565,1162),(0,84,1534,1227)] ?_ n h37 (Nat.lt_of_not_ge h38)
    as_aux_lemma => decide +kernel
  by_cases h36 : 868284414 ≤ n
  · refine mixed_block 868284414 890784414 141 311 139 620 1677 71
      [(0,439,1642,883),(1,484,1689,646),(4,238,1430,1317),(1,793,1551,1006),(0,832,1519,1067),
       (1,159,1465,1292)] ?_ n h36 (Nat.lt_of_not_ge h37)
    as_aux_lemma => decide +kernel
  by_cases h35 : 845784414 ≤ n
  · refine mixed_block 845784414 868284414 140 309 138 618 1661 72
      [(3,544,1452,1229),(1,641,1492,1144),(4,87,1375,1354),(0,447,1535,1117),(4,337,1692,609),
       (3,111,1591,1029),(0,31,1380,1363),(2,573,1543,1092),(0,565,1669,708)] ?_ n h35 (Nat.lt_of_not_ge h36)
    as_aux_lemma => decide +kernel
  by_cases h34 : 823284414 ≤ n
  · refine mixed_block 823284414 845784414 139 308 138 614 1646 72
      [(0,434,1619,854),(2,46,1625,872),(0,75,1377,1332),(0,246,1555,1064)] ?_ n h34 (Nat.lt_of_not_ge h35)
    as_aux_lemma => decide +kernel
  by_cases h33 : 800784414 ≤ n
  · refine mixed_block 800784414 823284414 139 306 137 611 1630 73
      [(0,166,1445,1218),(1,561,1644,596),(1,381,1371,1302),(0,269,1533,1078),(4,1039,1337,1113),
       (1,465,1655,646),(0,770,1574,819)] ?_ n h33 (Nat.lt_of_not_ge h34)
    as_aux_lemma => decide +kernel
  by_cases h32 : 778284414 ≤ n
  · refine mixed_block 778284414 800784414 138 305 136 608 1614 73
      [(0,580,1551,923),(1,455,1625,712)] ?_ n h32 (Nat.lt_of_not_ge h33)
    as_aux_lemma => decide +kernel
  by_cases h31 : 755784414 ≤ n
  · refine mixed_block 755784414 778284414 137 303 135 605 1597 74
      [(0,698,1515,898),(0,330,1631,579),(3,365,1319,1316),(0,282,1531,1012)] ?_ n h31 (Nat.lt_of_not_ge h32)
    as_aux_lemma => decide +kernel
  by_cases h30 : 733284414 ≤ n
  · refine mixed_block 733284414 755784414 136 301 135 601 1580 75
      [(1,785,1324,1166),(1,89,1476,1058),(0,307,1493,1038),(2,587,1572,743),(0,783,1344,1171),
       (2,933,1285,1166)] ?_ n h30 (Nat.lt_of_not_ge h31)
    as_aux_lemma => decide +kernel
  by_cases h29 : 710784414 ≤ n
  · refine mixed_block 710784414 733284414 136 299 134 597 1563 75
      [(0,419,1485,987),(1,598,1299,1245),(1,53,1561,830)] ?_ n h29 (Nat.lt_of_not_ge h30)
    as_aux_lemma => decide +kernel
  by_cases h28 : 688284414 ≤ n
  · refine mixed_block 688284414 710784414 135 298 133 594 1546 75
      [(0,156,1335,1203),(1,33,1284,1266),(0,426,1375,1141),(2,155,1544,815),(3,779,1397,1011),
       (0,323,1603,451)] ?_ n h28 (Nat.lt_of_not_ge h29)
    as_aux_lemma => decide +kernel
  by_cases h27 : 665784414 ≤ n
  · refine mixed_block 665784414 688284414 134 296 132 590 1528 76
      [(0,716,1331,1092),(4,292,1483,920),(2,1018,1239,1035),(0,377,1484,913)] ?_ n h27 (Nat.lt_of_not_ge h28)
    as_aux_lemma => decide +kernel
  by_cases h26 : 643284414 ≤ n
  · refine mixed_block 643284414 665784414 133 294 131 587 1510 76
      [(2,202,1452,928),(2,401,1342,1121),(0,326,1563,383)] ?_ n h26 (Nat.lt_of_not_ge h27)
    as_aux_lemma => decide +kernel
  by_cases h25 : 620784414 ≤ n
  · refine mixed_block 620784414 643284414 132 292 130 583 1491 77
      [(4,181,1354,1077),(0,488,1339,1082),(0,459,1442,895),(0,160,1463,887)] ?_ n h25 (Nat.lt_of_not_ge h26)
    as_aux_lemma => decide +kernel
  by_cases h24 : 598284414 ≤ n
  · refine mixed_block 598284414 620784414 131 290 130 578 1472 78
      [(0,302,1456,779),(1,659,1419,811)] ?_ n h24 (Nat.lt_of_not_ge h25)
    as_aux_lemma => decide +kernel
  by_cases h23 : 575784414 ≤ n
  · refine mixed_block 575784414 598284414 130 288 129 573 1452 79
      [(2,813,1310,875),(1,611,1238,1101),(7,34,1280,1109),(3,346,1349,990),(6,557,1458,589),
       (1,534,1273,1094)] ?_ n h23 (Nat.lt_of_not_ge h24)
    as_aux_lemma => decide +kernel
  by_cases h22 : 553284414 ≤ n
  · refine mixed_block 553284414 575784414 129 285 127 570 1432 79
      [(3,724,1191,1093)] ?_ n h22 (Nat.lt_of_not_ge h23)
    as_aux_lemma => decide +kernel
  by_cases h21 : 530784414 ≤ n
  · refine mixed_block 530784414 553284414 128 283 126 565 1411 80
      [(0,476,1315,935),(9,269,1403,780),(0,5,1261,1086),(0,787,1159,1077)] ?_ n h21 (Nat.lt_of_not_ge h22)
    as_aux_lemma => decide +kernel
  by_cases h20 : 508284414 ≤ n
  · refine mixed_block 508284414 530784414 127 281 126 560 1390 81
      [(9,252,1273,1006),(1,91,1261,1032),(3,954,1053,1024),(0,599,1262,981)] ?_ n h20 (Nat.lt_of_not_ge h21)
    as_aux_lemma => decide +kernel
  by_cases h19 : 485784414 ≤ n
  · refine mixed_block 485784414 508284414 126 278 124 556 1368 82
      [(0,449,1260,947),(0,420,1341,776),(1,396,1193,1071)] ?_ n h19 (Nat.lt_of_not_ge h20)
    as_aux_lemma => decide +kernel
  by_cases h18 : 463284414 ≤ n
  · refine mixed_block 463284414 485784414 125 276 123 550 1345 83
      [(2,163,1216,1012),(0,348,1355,718)] ?_ n h18 (Nat.lt_of_not_ge h19)
    as_aux_lemma => decide +kernel
  by_cases h17 : 450000000 ≤ n
  · refine mixed_block 450000000 463284414 124 273 122 545 1332 74
      [] ?_ n h17 (Nat.lt_of_not_ge h18)
    as_aux_lemma => decide +kernel
  by_cases h16 : 420000000 ≤ n
  · refine mixed_block 420000000 450000000 123 271 121 542 1299 93
      [(1,438,1325,515),(0,512,1261,749),(0,506,1314,603),(2,835,1132,844)] ?_ n h16 (Nat.lt_of_not_ge h17)
    as_aux_lemma => decide +kernel
  by_cases h15 : 390000000 ≤ n
  · refine mixed_block 390000000 420000000 121 267 119 534 1265 95
      [(0,556,1252,589),(4,309,1309,434),(2,633,1217,671),(0,416,1090,1035),(0,645,1241,683),
       (2,601,1058,1034)] ?_ n h15 (Nat.lt_of_not_ge h16)
    as_aux_lemma => decide +kernel
  by_cases h14 : 360000000 ≤ n
  · refine mixed_block 360000000 390000000 119 263 117 526 1230 97
      [(0,499,1166,768),(1,658,1121,828),(2,351,1188,827),(0,654,1195,686),(0,567,1100,931)] ?_ n h14 (Nat.lt_of_not_ge h15)
    as_aux_lemma => decide +kernel
  by_cases h13 : 330000000 ≤ n
  · refine mixed_block 330000000 360000000 117 259 116 516 1192 100
      [] ?_ n h13 (Nat.lt_of_not_ge h14)
    as_aux_lemma => decide +kernel
  by_cases h12 : 300000000 ≤ n
  · refine mixed_block 300000000 330000000 115 254 113 508 1152 103
      [(1,57,1116,767),(2,303,1078,859),(1,436,1189,579)] ?_ n h12 (Nat.lt_of_not_ge h13)
    as_aux_lemma => decide +kernel
  by_cases h11 : 270000000 ≤ n
  · refine mixed_block 270000000 300000000 113 249 111 497 1110 106
      [(2,36,964,915),(5,521,956,906),(2,40,976,949)] ?_ n h11 (Nat.lt_of_not_ge h12)
    as_aux_lemma => decide +kernel
  by_cases h10 : 240000000 ≤ n
  · refine mixed_block 240000000 270000000 110 243 108 486 1064 110
      [] ?_ n h10 (Nat.lt_of_not_ge h11)
    as_aux_lemma => decide +kernel
  by_cases h9 : 210000000 ≤ n
  · refine mixed_block 210000000 240000000 108 237 106 474 1013 116
      [] ?_ n h9 (Nat.lt_of_not_ge h10)
    as_aux_lemma => decide +kernel
  by_cases h8 : 180000000 ≤ n
  · refine mixed_block 180000000 210000000 105 231 103 460 958 122
      [(0,242,1017,494)] ?_ n h8 (Nat.lt_of_not_ge h9)
    as_aux_lemma => decide +kernel
  by_cases h7 : 150000000 ≤ n
  · refine mixed_block 150000000 180000000 101 223 99 445 896 129
      [(1,423,936,441)] ?_ n h7 (Nat.lt_of_not_ge h8)
    as_aux_lemma => decide +kernel
  by_cases h6 : 120000000 ≤ n
  · refine mixed_block 120000000 150000000 97 214 95 428 824 141
      [(9,59,876,597)] ?_ n h6 (Nat.lt_of_not_ge h7)
    as_aux_lemma => decide +kernel
  by_cases h5 : 94000000 ≤ n
  · refine mixed_block 94000000 120000000 101 213 0 486 755 141
      [(2,7,815,501)] ?_ n h5 (Nat.lt_of_not_ge h6)
    as_aux_lemma => decide +kernel
  by_cases h4 : 65000000 ≤ n
  · refine mixed_block 65000000 94000000 87 208 0 468 649 177
      [] ?_ n h4 (Nat.lt_of_not_ge h5)
    as_aux_lemma => decide +kernel
  by_cases h3 : 38000000 ≤ n
  · refine mixed_block 38000000 65000000 86 196 0 423 519 211
      [] ?_ n h3 (Nat.lt_of_not_ge h4)
    as_aux_lemma => decide +kernel
  by_cases h2 : 18000000 ≤ n
  · refine mixed_block 18000000 38000000 79 186 0 371 361 249
      [] ?_ n h2 (Nat.lt_of_not_ge h3)
    as_aux_lemma => decide +kernel
  by_cases h1 : 4000000 ≤ n
  · refine mixed_block 4000000 18000000 79 186 0 327 0 476
      [] ?_ n h1 (Nat.lt_of_not_ge h2)
    as_aux_lemma => decide +kernel
  refine mixed_block 0 4000000 76 156 0 193 0 288
      [] ?_ n (Nat.zero_le n) (Nat.lt_of_not_ge h1)
  as_aux_lemma => decide +kernel

theorem finite_sum (n : ℕ) (hu : n < 1745784414) :
    ∃ w x y z : ℕ, w^3 + (x+2).choose 3 + (y+2).choose 3 + (z+2).choose 3 = n := by
  obtain ⟨w,x,y,z,h⟩ := mixed_interval n hu
  rw [tet_div,tet_div,tet_div] at h
  exact ⟨w,x,y,z,h⟩

theorem main : H1 → H2 → OMA.R_oeis_a306459_R1_H2_R1.H2 := by
  intro h1 h2 n _
  by_cases hu : n < 1745784414
  · obtain ⟨w,x,y,z,h⟩ := finite_sum n hu
    exact to_square n w x y z h
  obtain ⟨t,ht,lo,hi⟩ := locate n (Nat.le_of_not_gt hu)
  obtain ⟨w,x,y,z,h⟩ := from_arcs h1 h2 n t ht lo hi
  exact to_square n w x y z h

end OMA.R_oeis_a306459_R1_H2_R1_H2_R1
