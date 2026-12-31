import OMAReductions.R_oeis_a049048_R1

/-!
# Reflecting Wilson's factorial hits (OEIS A049048)

For p = 2m+1 use factorials only up to m. The lower test uses
the two digits of i!-1. For a reflected index r = p-1-j, the
signed factorial must be -1 modulo p and its next digit, corrected
by H_r, must equal the Wilson quotient. The latter can itself be
computed at m. The harmonic sums below are in the prime field.
-/
-- Reduction oeis-a049048.R1.H1.R2 of step oeis-a049048.R1.H1
-- Credit: @kumagi

namespace OMA.R_oeis_a049048_R1_H1_R2

open Finset

/-- Keep an exact integer error term, identifying only its residue. -/
lemma reflected {p : ℕ} [Fact p.Prime] (r : ℕ) (hr : r < p) :
    ∃ z : ℤ, ((p-1).descFactorial r : ℤ) = (-1)^r * (r.factorial : ℤ) + p*z ∧
      (z : ZMod p) = -((-1)^r * (r.factorial : ZMod p)) *
        ∑ i ∈ range r, ((i : ZMod p)+1)⁻¹ := by
  induction r with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨z,he,hz⟩ := ih (by omega)
    refine ⟨(-1)^r * (r.factorial : ℤ) + ((p:ℤ)-(r+1))*z,?_,?_⟩
    · rw [Nat.descFactorial_succ,Nat.cast_mul,he,Nat.factorial_succ,Nat.cast_mul,
        Nat.cast_succ,pow_succ,show ((p-1-r : ℕ) : ℤ) = (p:ℤ)-(r+1) by omega]
      ring
    · have hn : (r : ZMod p)+1 ≠ 0 := by
        rw [← Nat.cast_succ,ne_eq,ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hr
      push_cast
      rw [ZMod.natCast_self,hz,Finset.sum_range_succ,Nat.factorial_succ,Nat.cast_mul,
        Nat.cast_succ,pow_succ]
      have hinv := mul_inv_cancel₀ hn
      linear_combination -((-1 : ZMod p)^r * r.factorial) * hinv

/-- Comparing a multiple of p modulo p² needs just one field digit. -/
lemma digits {p : ℕ} [Fact p.Prime] (a b : ℤ) (hb : (b : ZMod p) = 0) :
    a ≡ b [ZMOD (p:ℤ)^2] ↔
      (a : ZMod p) = 0 ∧ ((a / (p:ℤ) : ℤ) : ZMod p) = ((b / (p:ℤ) : ℤ) : ZMod p) := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  by_cases ha : (a : ZMod p) = 0
  · simp only [ha,true_and]
    obtain ⟨u,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
    obtain ⟨v,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb
    rw [Int.mul_ediv_cancel_left _ hp,Int.mul_ediv_cancel_left _ hp,
      ZMod.intCast_eq_intCast_iff,pow_two,Int.ModEq.mul_left_cancel_iff' hp]
  · refine ⟨fun h => ?_, fun h => (ha h.1).elim⟩
    exact (ha (((ZMod.intCast_eq_intCast_iff a b p).mpr
      (h.of_dvd (dvd_pow_self _ (by decide)))).trans hb)).elim

lemma corrected {p : ℕ} [Fact p.Prime] {x a z : ℤ} {h : ZMod p}
    (he : x = a + p*z) (hz : (z : ZMod p) = -(a : ZMod p)*h) :
    (x : ZMod p) = (a : ZMod p) ∧
    ((x : ZMod p) = -1 →
      (((x+1) / (p:ℤ) : ℤ) : ZMod p) = (((a+1) / (p:ℤ) : ℤ) : ZMod p) + h) := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hl : (x : ZMod p) = (a : ZMod p) := by simp [he]
  refine ⟨hl,fun hx => ?_⟩
  have ha := hl.symm.trans hx
  rw [show x+1 = a+1+z*p by rw [he];ring,Int.add_mul_ediv_right _ _ hp,
    Int.cast_add,hz,ha,neg_neg,one_mul]

lemma lower {p : ℕ} [Fact p.Prime] (i : ℕ) :
    i.factorial ≡ 1 [MOD p^2] ↔ (i.factorial : ZMod p) = 1 ∧
      ((((i.factorial : ℤ)-1)/(p:ℤ) : ℤ) : ZMod p) = 0 := by
  rw [← Int.natCast_modEq_iff,Nat.cast_pow,Nat.cast_one]
  have h := digits (p := p) ((i.factorial : ℤ)-1) 0 (by simp)
  rw [show ((i.factorial : ℤ) ≡ 1 [ZMOD (p:ℤ)^2]) ↔
      (i.factorial : ℤ)-1 ≡ 0 [ZMOD (p:ℤ)^2] by
        simp only [Int.modEq_iff_dvd];rw [show (0:ℤ)-(i.factorial-1) = 1-i.factorial by ring],h]
  simp [sub_eq_zero]

lemma upper {p : ℕ} [Fact p.Prime] (hodd : p = 2*(p/2)+1) (r : ℕ) (hr : r < p) :
    let m := p/2
    let W : ZMod p := ((((-1:ℤ)^m * (m.factorial : ℤ)^2 + 1) / (p:ℤ) : ℤ) : ZMod p) +
      ∑ i ∈ range m, ((i : ZMod p)+1)⁻¹
    let U := fun r : ℕ => (-1 : ZMod p)^r * r.factorial = -1 ∧
      ((((-1:ℤ)^r * r.factorial + 1) / (p:ℤ) : ℤ) : ZMod p) +
        (∑ i ∈ range r, ((i : ZMod p)+1)⁻¹) = W
    (p-1-r).factorial ≡ 1 [MOD p^2] ↔ U r := by
  let m := p/2
  have hp := (Fact.out : p.Prime)
  have hm : p-1-m = m := by unfold m;omega
  have ht := Nat.factorial_mul_descFactorial (show r ≤ p-1 by omega)
  have hc : (p^2).Coprime ((p-1).descFactorial r) :=
    ((hp.coprime_factorial_of_lt (show p-1 < p by omega)).pow_left 2).of_dvd_right
      ⟨(p-1-r).factorial,by rw [mul_comm]; exact ht.symm⟩
  have hiff : (p-1-r).factorial ≡ 1 [MOD p^2] ↔
      (p-1).descFactorial r ≡ (p-1).factorial [MOD p^2] := by
    constructor
    · intro h
      simpa only [ht,one_mul] using (h.mul_right ((p-1).descFactorial r)).symm
    · intro h
      apply Nat.ModEq.cancel_right_of_coprime hc
      rw [ht,one_mul]; exact h.symm
  obtain ⟨z,he,hz⟩ := reflected r hr
  obtain ⟨v,he',hv⟩ := reflected (p := p) m (by unfold m;omega)
  have em : ((p-1).factorial : ℤ) =
      (-1:ℤ)^m * (m.factorial : ℤ)^2 + p*(m.factorial * v) := by
    have h := Nat.factorial_mul_descFactorial (show m ≤ p-1 by unfold m;omega)
    rw [hm] at h
    rw [← h,Nat.cast_mul,he']
    ring
  have hz' : (z : ZMod p) = -(((-1:ℤ)^r * r.factorial : ℤ) : ZMod p) *
      ∑ i ∈ range r, ((i : ZMod p)+1)⁻¹ := by push_cast; exact hz
  have hv' : (((m.factorial : ℤ)*v : ℤ) : ZMod p) =
      -(((-1:ℤ)^m * (m.factorial:ℤ)^2 : ℤ) : ZMod p) *
      ∑ i ∈ range m, ((i : ZMod p)+1)⁻¹ := by
    push_cast
    rw [hv]
    ring
  have hw : (((p-1).factorial : ℤ) : ZMod p) = -1 := by
    rw [Int.cast_natCast,ZMod.wilsons_lemma]
  obtain ⟨hl,hh⟩ := corrected he hz'
  have hw' := (corrected em hv').2 hw
  rw [hiff,← Int.natCast_modEq_iff,Nat.cast_pow]
  have hd := digits (p := p) (((p-1).descFactorial r : ℤ)+1)
    (((p-1).factorial : ℤ)+1) (by rw [Int.cast_add,hw];simp)
  rw [Int.cast_add,Int.cast_one,← eq_neg_iff_add_eq_zero,hw'] at hd
  have hlow : (((p-1).descFactorial r : ℤ) : ZMod p) = (-1 : ZMod p)^r * r.factorial := by
    rw [hl]; push_cast; rfl
  constructor
  · intro h
    obtain ⟨hlo,hhi⟩ := hd.mp (h.add_right 1)
    rw [hh hlo] at hhi
    exact ⟨hlow.symm.trans hlo,hhi⟩
  · rintro ⟨hlo,hhi⟩
    apply Int.ModEq.add_right_cancel' 1
    apply hd.mpr
    exact ⟨hlow.trans hlo,(hh (hlow.trans hlo)).trans hhi⟩

/-- A small positive index cannot represent either sign of one. -/
lemma noSign {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) (hl : n+1 < p) :
    (n : ZMod p)^2 ≠ 1 := by
  intro h
  rcases sq_eq_one_iff.mp h with h1|h1
  · have he : n ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h1)
    have := Nat.le_of_dvd (show 0 < n-1 by omega) he.symm.dvd'
    omega
  · have he : ((n+1 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add,Nat.cast_one,h1,neg_add_cancel]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hl ((ZMod.natCast_eq_zero_iff _ _).mp he)

/-- The three central diagonals in the mixed comparison have extra
constraints. The adjacent ones are impossible, and on the central
one the smaller index must be odd. -/
lemma nearReflection {p i r : ℕ} [Fact p.Prime] (hb : 251 < p)
    (hi : 2 ≤ i) (him : i ≤ p/2) (hr : r < p/2)
    (hf : (i.factorial : ZMod p) = 1)
    (hg : (-1 : ZMod p)^r * r.factorial = -1) :
    i+1 ≠ r ∧ r+1 ≠ i ∧ (i = r → Odd i) := by
  have hs : (r.factorial : ZMod p)^2 = 1 := by
    have h := congrArg (fun x : ZMod p => x^2) hg
    rw [mul_pow,← pow_mul,mul_comm r,pow_mul,neg_sq,one_pow,one_pow,one_mul] at h
    exact h
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    rw [Nat.factorial_succ,Nat.cast_mul,hf,mul_one] at hs
    exact noSign (n := i+1) (p := p) (by omega) (by omega) hs
  · rintro rfl
    rw [Nat.factorial_succ,Nat.cast_mul] at hf
    have h := congrArg (fun x : ZMod p => x^2) hf
    rw [mul_pow,hs,mul_one,one_pow] at h
    exact noSign hi (by omega) h
  · rintro rfl
    by_contra h
    have he : Even i := Nat.not_odd_iff_even.mp h
    rw [hf,mul_one,he.neg_one_pow] at hg
    have hh : ((2 : ℕ) : ZMod p) = 0 := by
      rw [show (2:ℕ) = 1+1 by rfl,Nat.cast_add,Nat.cast_one]
      exact eq_neg_iff_add_eq_zero.mp hg
    exact Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < p by omega)
      ((ZMod.natCast_eq_zero_iff _ _).mp hh)

def H1 : Prop := ∀ p : ℕ, p.Prime → 251 < p → ∀ i j : ℕ, 2 ≤ i → i < j → j ≤ p/2 →
    (i.factorial : ZMod p) = 1 → ((((i.factorial : ℤ)-1)/(p:ℤ) : ℤ) : ZMod p) = 0 →
    (j.factorial : ZMod p) = 1 → ((((j.factorial : ℤ)-1)/(p:ℤ) : ℤ) : ZMod p) ≠ 0

def H2 : Prop := ∀ p : ℕ, p.Prime → 251 < p →
    let m := p/2
    let W : ZMod p := ((((-1:ℤ)^m * (m.factorial : ℤ)^2 + 1) / (p:ℤ) : ℤ) : ZMod p) +
      ∑ i ∈ range m, ((i : ZMod p)+1)⁻¹
    let U := fun r : ℕ => (-1 : ZMod p)^r * r.factorial = -1 ∧
      ((((-1:ℤ)^r * r.factorial + 1) / (p:ℤ) : ℤ) : ZMod p) +
        (∑ i ∈ range r, ((i : ZMod p)+1)⁻¹) = W
    ∀ r s : ℕ, r < s → s < m → U r → ¬ U s

def H3 : Prop := ∀ p : ℕ, p.Prime → 251 < p →
    let m := p/2
    let W : ZMod p := ((((-1:ℤ)^m * (m.factorial : ℤ)^2 + 1) / (p:ℤ) : ℤ) : ZMod p) +
      ∑ i ∈ range m, ((i : ZMod p)+1)⁻¹
    let U := fun r : ℕ => (-1 : ZMod p)^r * r.factorial = -1 ∧
      ((((-1:ℤ)^r * r.factorial + 1) / (p:ℤ) : ℤ) : ZMod p) +
        (∑ i ∈ range r, ((i : ZMod p)+1)⁻¹) = W
    ∀ i r : ℕ, 2 ≤ i → i ≤ m → r < m →
      i+1 ≠ r → r+1 ≠ i → (i = r → Odd i) →
      (i.factorial : ZMod p) = 1 → ((((i.factorial : ℤ)-1)/(p:ℤ) : ℤ) : ZMod p) = 0 → ¬ U r

theorem main : H1 → H2 → H3 → OMA.R_oeis_a049048_R1.H1 := by
  intro h1 h2 h3 p i j hp hbig hi hgap hj _ hd he
  let _ : Fact p.Prime := ⟨hp⟩
  have ho : p = 2*(p/2)+1 := by
    obtain ⟨n,hn⟩ := hp.odd_of_ne_two (by omega)
    omega
  have fi : i.factorial ≡ 1 [MOD p^2] :=
    ((Nat.modEq_iff_dvd' (Nat.factorial_pos i)).mpr hd).symm
  have ft : (i+1).ascFactorial (j-i) ≡ 1 [MOD p^2] :=
    ((Nat.modEq_iff_dvd' (Nat.ascFactorial_pos i (j-i))).mpr he).symm
  have fj : j.factorial ≡ 1 [MOD p^2] := by
    have hh := fi.mul ft
    rwa [Nat.factorial_mul_ascFactorial,show i+(j-i) = j by omega,one_mul] at hh
  by_cases hu : j ≤ p/2
  · obtain ⟨a,b⟩ := (lower i).mp fi
    obtain ⟨c,d⟩ := (lower j).mp fj
    exact h1 p hp hbig i j hi (by omega) hu a b c d
  have uj := (upper ho (p-1-j) (by omega)).mp
    (by rwa [show p-1-(p-1-j) = j by omega])
  by_cases hl : i ≤ p/2
  · obtain ⟨a,b⟩ := (lower i).mp fi
    obtain ⟨hn,hn',ho'⟩ := nearReflection (r := p-1-j) hbig hi hl (by omega) a uj.1
    exact h3 p hp hbig i (p-1-j) hi hl (by omega) hn hn' ho' a b uj
  · have ui := (upper ho (p-1-i) (by omega)).mp
      (by rwa [show p-1-(p-1-i) = i by omega])
    exact h2 p hp hbig (p-1-j) (p-1-i) (by omega) (by omega) uj ui

/-- The gap and quadratic-residue filters in the parent are automatic
for pairs of distinct hits. -/
lemma unique (h : OMA.R_oeis_a049048_R1.H1) {p i j : ℕ}
    (hp : p.Prime) (hb : 251 < p) (hi : 2 ≤ i) (hij : i < j) (hj : j < p)
    (fi : i.factorial ≡ 1 [MOD p^2]) (fj : j.factorial ≡ 1 [MOD p^2]) : False := by
  have hprod := OMA.R_oeis_a049048_R1.block_hit hij.le fi fj
  have hbig : 1 < p^2 := by nlinarith
  have hn : ¬ (p^2).Prime := by
    intro hq
    have he := hq.eq_one_or_self_of_dvd p (dvd_pow_self _ (by decide))
    rcases he with he|he <;> nlinarith
  have hmin : (p^2).minFac = p := by
    have hq := Nat.minFac_prime (show p^2 ≠ 1 by omega)
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (Nat.minFac_dvd (p^2)))
  have hg := OMA.R_oeis_a049048_R1.gap_three hbig hn hi hij (by rwa [hmin]) hprod.symm.dvd'
  apply h p i j hp hb hi hg hj _ fi.symm.dvd' hprod.symm.dvd'
  intro he
  rw [show j-i = 4 by omega] at hprod
  exact OMA.R_oeis_a049048_R1.four_gap_prime hp (by omega) (dvd_pow_self _ (by decide)) hprod

theorem criterion : OMA.R_oeis_a049048_R1.H1 ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun h => ?_,fun ⟨a,b,c⟩ => main a b c⟩
  refine ⟨?_,?_,?_⟩
  · intro p hp hb i j hi hij hj a b c d
    let _ : Fact p.Prime := ⟨hp⟩
    exact unique h hp hb hi hij (by omega) ((lower i).mpr ⟨a,b⟩) ((lower j).mpr ⟨c,d⟩)
  · intro p hp hb
    let _ : Fact p.Prime := ⟨hp⟩
    have ho : p = 2*(p/2)+1 := by
      obtain ⟨n,hn⟩ := hp.odd_of_ne_two (by omega)
      omega
    dsimp only
    intro r s hrs hs ur us
    exact unique (i := p-1-s) (j := p-1-r) h hp hb (by omega) (by omega) (by omega)
      ((upper ho s (by omega)).mpr us) ((upper ho r (by omega)).mpr ur)
  · intro p hp hb
    let _ : Fact p.Prime := ⟨hp⟩
    have ho : p = 2*(p/2)+1 := by
      obtain ⟨n,hn⟩ := hp.odd_of_ne_two (by omega)
      omega
    dsimp only
    intro i r hi him hr _ _ _ a b ur
    exact unique (j := p-1-r) h hp hb hi (by omega) (by omega)
      ((lower i).mpr ⟨a,b⟩) ((upper ho r (by omega)).mpr ur)

end OMA.R_oeis_a049048_R1_H1_R2
