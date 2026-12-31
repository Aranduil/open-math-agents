import OMAReductions.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1

-- Credit: @Takagi-Masao
/-!
# Exclusion of the period-three F T T pattern

At m = M+3k let x be the input and c = m+2+R. The F inequality means
the next input is at least x-2. The two T inequalities then exclude
arbitrarily late blocks ending in an addition (FTTAda.lastDiv).

The remaining blocks have one or two additions. After a block with
two additions the next has only one, giving a linear upper bound.
At a large prime counter the upper bound either gives an immediate
contradiction or forces two additions with a large output.

FTTGrowth.conflict works from that output. It uses the parity of the
scaled divisor to distinguish the two block types. Small descents come
in runs of at most two followed by a large increase, forcing the values
above their upper bound. FTTFrames translates the recurrence into this
integer argument. No frequency hypothesis on odd divisors is needed.
-/

open OMA.S_oeis_a262922

namespace FTTAda

/-- A block ending in an addition starts the next block near or
above its increment and forces a nonincrease across that block. -/
def EndAdd (R c z x y : ℕ) : Prop :=
  c+2 ≤ x ∧ y ≤ x ∧
    (3*c+3 ≤ x ∨ ∃ g q, g ∣ c+1-R ∧ g*q = z+c ∧ x = q+c+2)

def Bands (c x y : ℕ) : Prop :=
  (x = c+2 ∧ y = c+1) ∨ (2*c+1 ≤ x ∧ x ≤ 2*c+5 ∧ 2*c+1 ≤ y ∧ y ≤ 2*c+3)

/-- The two possible bands when a final division follows a final addition. -/
lemma bands {c x y : ℕ} (hc : 50 ≤ c) (hx : c ≤ x+1)
    (hd : x ≤ y+2) (hy : y ≤ x)
    (h : 4*y ≤ x+c ∨ ∃ d, d*y = x+2*c+1) : Bands c x y := by
  rcases h with h | ⟨d, h⟩
  · omega
  unfold Bands
  by_cases h4 : 4 ≤ d
  · have := Nat.mul_le_mul_right y h4
    omega
  have : d ≤ 3 := by omega
  interval_cases d <;> omega

/-- Information at the start of a block with a final addition. Either
the preceding block ended in an addition, or it lay in one of the bands. -/
def Ready (c z x : ℕ) : Prop :=
  c ≤ z+2 ∧ (x ≤ z ∨ z+2 = c ∨ 2*c ≤ z+5)

lemma incompatible {R c z x y : ℕ} (hc : 4*R+100 ≤ c)
    (h : EndAdd R c z x y) (hd : z ≤ x+2) (hr : Ready c z x)
    (hb : Bands (c+3) x y) : False := by
  unfold Ready at hr
  rcases h with ⟨_, _, h | ⟨g, q, hg, hq, hx⟩⟩
  · unfold Bands at hb
    omega
  rcases hb with ⟨hl, _⟩ | ⟨hu, hu', _⟩
  · rw [show q = 3 by omega] at hq
    obtain ⟨j, hj⟩ := hg
    by_cases hj' : 2 ≤ j
    · have := Nat.mul_le_mul_left g hj'
      omega
    have : j ≤ 1 := by omega
    interval_cases j <;> omega
  · by_cases hg' : 3 ≤ g
    · have := Nat.mul_le_mul_right q hg'
      omega
    have : g ≤ 2 := by omega
    interval_cases g <;> omega

/-- Once a late block ends in an addition, the next block must
also do so, or be followed immediately by one that does. -/
lemma eventual {R : ℕ} (c x : ℕ → ℕ) (C : ℕ → Prop)
    (inc : ∀ k, c (k+1) = c k + 3) (dom : ∀ k, k ≤ c k)
    (drop : ∀ k, x k ≤ x (k+1) + 2)
    (add : ∀ k, C k → EndAdd R (c k) (x k) (x (k+1)) (x (k+2)))
    (div : ∀ k, ¬ C k →
      (4*x (k+1) ≤ x k+c k ∨
       ((∃ d, d*x (k+1) = x k+2*c k+1) ∧
        (¬ C (k+1) → 4*x (k+2) ≤ x (k+1)+c (k+1))))) :
    ∃ K, ∀ k ≥ K, ¬ C k := by
  have band (k : ℕ) (hk : 4*R+100 ≤ k) (ha : C k) (hb : ¬ C (k+1)) :
      Bands (c (k+1)) (x (k+1)) (x (k+2)) := by
    have h := add k ha
    have hi := inc k
    have hc := dom k
    refine bands (by omega) (by have := h.1; omega) (drop (k+1)) h.2.1 ?_
    exact (div (k+1) hb).imp_right And.left
  let good (k : ℕ) := C k ∧ Ready (c k) (x k) (x (k+1))
  have nextGood (k : ℕ) (ha : C k) (hb : C (k+1)) : good (k+1) := by
    have h := add k ha
    exact ⟨hb, by have := inc k; have := h.1; omega, Or.inl h.2.1⟩
  have closed (k : ℕ) (hk : 4*R+100 ≤ k) (ha : good k) : good (k+1) := by
    apply nextGood k ha.1
    by_contra hb
    have h := band k hk ha.1 hb
    rw [inc k] at h
    exact incompatible (by have := dom k; omega) (add k ha.1) (drop k) ha.2 h
  refine ⟨4*R+100, ?_⟩
  intro k hk ha
  obtain ⟨s, hs, hs'⟩ : ∃ s, k ≤ s ∧ good s := by
    by_cases hb : C (k+1)
    · exact ⟨k+1, by omega, nextGood k ha hb⟩
    have h := band k hk ha hb
    have hi := inc (k+1)
    change c (k+2) = c (k+1) + 3 at hi
    have hc := dom (k+1)
    unfold Bands at h
    have hc' : C (k+2) := by
      by_contra hneg
      have hd : 4*x (k+2) ≤ x (k+1)+c (k+1) := by
        rcases div (k+1) hb with h₁ | ⟨_, h₂⟩
        · exact h₁
        have h₂' : 4*x (k+3) ≤ x (k+2)+c (k+2) := h₂ hneg
        have h₃ : x (k+2) ≤ x (k+3) + 2 := drop (k+2)
        omega
      omega
    refine ⟨k+2, by omega, hc', ?_⟩
    unfold Ready
    omega
  have tail (j : ℕ) : good (s+j) ∧ x (s+j+1) ≤ x (s+1) := by
    induction j with
    | zero => exact ⟨hs', le_rfl⟩
    | succ j ih =>
      exact ⟨closed (s+j) (by omega) ih.1, (add (s+j) ih.1.1).2.1.trans ih.2⟩
  obtain ⟨hg, hb⟩ := tail (x (s+1))
  have h := (add _ hg.1).1
  have := dom (s+x (s+1))
  omega


lemma addStep {R u n : ℕ} (h : (sequence R u n).gcd (n+2) = 1) :
    sequence R u (n+1) = sequence R u n + ((n+2) + R) := by
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_pos h, Nat.add_assoc]

lemma divStep {R u n : ℕ} (h : (sequence R u n).gcd (n+2) ≠ 1) :
    ∃ d, 2 ≤ d ∧ d ∣ n+2 ∧ d * sequence R u (n+1) = sequence R u n := by
  have hp : 0 < (sequence R u n).gcd (n+2) := Nat.gcd_pos_of_pos_right _ (by omega)
  refine ⟨(sequence R u n).gcd (n+2), by omega, Nat.gcd_dvd_right _ _, ?_⟩
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_neg h, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

/-- For the F T T pattern the last step of each sufficiently late
three-step block is necessarily a division. -/
theorem lastDiv {R u M : ℕ} (_hr : 4 ≤ R) (_hu : 0 < u)
    (pat : ∀ k : ℕ,
      ((sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
          sequence R u (M + 3 * k + 1) < sequence R u (M + 3 * k + 4)) ∧
        ((sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) ≠ 1 ∨
          sequence R u (M + 3 * k + 5) ≤ sequence R u (M + 3 * k + 2)) ∧
        ((sequence R u (M + 3 * k + 2)).gcd (M + 3 * k + 4) ≠ 1 ∨
          sequence R u (M + 3 * k + 6) ≤ sequence R u (M + 3 * k + 3))) :
    ∃ K, ∀ k ≥ K, (sequence R u (M+3*k+2)).gcd (M+3*k+4) ≠ 1 := by
  let m (k : ℕ) := M+3*k
  let c (k : ℕ) := m k+2+R
  let x (k : ℕ) := sequence R u (m k)
  let y (k : ℕ) := sequence R u (m k+1)
  let z (k : ℕ) := sequence R u (m k+2)
  let B (k : ℕ) := (y k).gcd (m k+3) = 1
  let C (k : ℕ) := (z k).gcd (m k+4) = 1
  have inc (k : ℕ) : c (k+1) = c k + 3 := by dsimp [c, m]; omega
  have dom (k : ℕ) : k ≤ c k := by dsimp [c, m]; omega
  have grow (k : ℕ) : y k < y (k+1) := (pat k).1.2
  have a0 (k : ℕ) : y k = x k + c k := addStep (pat k).1.1
  have a1 (k : ℕ) (h : B k) : z k = y k + (c k+1) := by
    rw [show c k+1 = (m k+1+2)+R by dsimp [c]; omega]
    exact addStep (n := m k+1) h
  have a2 (k : ℕ) (h : C k) : x (k+1) = z k + (c k+2) := by
    rw [show c k+2 = (m k+2+2)+R by dsimp [c]; omega]
    exact addStep (n := m k+2) h
  have d1 (k : ℕ) (h : ¬ B k) : ∃ d, 2 ≤ d ∧ d ∣ c k+1-R ∧ d*z k = y k := by
    rw [show c k+1-R = m k+1+2 by dsimp [c]; omega]
    exact divStep (n := m k+1) h
  have d2 (k : ℕ) (h : ¬ C k) : ∃ d, 2 ≤ d ∧ d*x (k+1) = z k := by
    obtain ⟨d, hd, _, he⟩ := divStep (R := R) (u := u) (n := m k+2) h
    exact ⟨d, hd, he⟩
  have dd (k : ℕ) (hb : ¬ B k) (hc : ¬ C k) : 4*x (k+1) ≤ x k + c k := by
    obtain ⟨d, hd, _, he⟩ := d1 k hb
    obtain ⟨e, he', hm⟩ := d2 k hc
    have h₁ := Nat.mul_le_mul_right (z k) hd
    have h₂ := Nat.mul_le_mul_right (x (k+1)) he'
    rw [he, a0 k] at h₁
    rw [hm] at h₂
    omega
  apply eventual (R := R) c x C inc dom
  · intro k
    have h := grow k
    rw [a0 k, a0 (k+1), inc k] at h
    omega
  · intro k h
    have ha := a2 k h
    refine ⟨by omega, (pat k).2.2.resolve_left (fun hh => hh h), ?_⟩
    by_cases hb : B k
    · left
      rw [a1 k hb, a0 k] at ha
      omega
    obtain ⟨d, _, hd, he⟩ := d1 k hb
    rw [a0 k] at he
    exact Or.inr ⟨d, z k, hd, he, by omega⟩
  · intro k h
    by_cases hb : B k
    · have hn : ¬ B (k+1) := by
        intro hb'
        have hle : z (k+1) ≤ z k := (pat k).2.1.resolve_left (fun hh => hh hb)
        rw [a1 (k+1) hb', a1 k hb, inc k] at hle
        have := grow k
        omega
      refine Or.inr ⟨?_, dd (k+1) hn⟩
      obtain ⟨d, _, hd⟩ := d2 k h
      rw [a1 k hb, a0 k] at hd
      exact ⟨d, by omega⟩
    exact Or.inl (dd k hb h)

end FTTAda

namespace FTTGrowth

/-- The even coefficient is twice the product of the two divisors minus two.
The odd coefficient is one less than the final divisor of a two-addition block. -/
def Frame (R N x y z q : ℤ) : Prop :=
  (q % 2 = 0 ∧ q*y = N+2*(x-y)) ∨
  (q % 2 = 1 ∧ q*y = N+1+(x-y) ∧ x % 2 = 1 ∧ z % 2 = 1 ∧
    ∃ K : ℤ, K*(q+1)=x+2*R-3 ∧ y%2=K%2)

private lemma correction {R N x y z q : ℤ} (f : Frame R N x y z q) :
    q*y - N = 2*(x-y) ∨ q*y - N = 1+(x-y) := by
  rcases f with h | h
  · exact Or.inl (by have := h.2; omega)
  · exact Or.inr (by have := h.2.1; omega)

private lemma smallProduct {a b : ℤ} (hb : 0 < b) (lo : -b < a*b) (hi : a*b < b) :
    a = 0 := by
  by_cases ha : 1 ≤ a
  · have h := mul_le_mul_of_nonneg_right ha hb.le
    rw [one_mul] at h
    omega
  by_cases ha' : a ≤ -1
  · have h := mul_le_mul_of_nonneg_right ha' hb.le
    rw [neg_one_mul] at h
    omega
  omega

/-- A descent of w units forces an increase of the coefficient by at most w
when the output is close to or above the square root of N. -/
private lemma coefficient {R N x y z s q t : ℤ}
    (hr : 4 ≤ R) (hy : 9000 + 50*R ≤ y) (lower : 10*y ≤ N+106)
    (upper : N ≤ y*(y+2*R+100))
    (f : Frame R N x y z q) (g : Frame R (N+6) y z s t)
    (h : x ≤ y+2) (j : y ≤ z+2) (small : y ≤ x+20) (fall : z ≤ y) :
    1 ≤ t-q ∧ t-q ≤ y-z := by
  have e := correction f
  have e' := correction g
  have hqy : N-40 ≤ q*y ∧ q*y ≤ N+4 := by omega
  have htz : N+6 ≤ t*z ∧ t*z ≤ N+10 := by omega
  have hq : 0 ≤ q := by
    by_contra! neg
    have := mul_nonpos_of_nonpos_of_nonneg neg.le (show 0 ≤ y by omega)
    omega
  have uq : q ≤ y+2*R+101 := by
    by_contra! big
    have := mul_le_mul_of_nonneg_right big.le (show 0 ≤ y by omega)
    nlinarith only [this, hqy.2, upper, hy, hr]
  constructor
  · by_contra! ht
    have h₁ := mul_le_mul_of_nonneg_right (show t ≤ q by omega) (show 0 ≤ z by omega)
    have h₂ := mul_le_mul_of_nonneg_left fall hq
    omega
  · by_contra! ht
    have h₁ := mul_le_mul_of_nonneg_right (show y-z+1 ≤ t-q by omega)
      (show 0 ≤ z by omega)
    have h₂ := mul_le_mul_of_nonneg_left (show q-z ≤ 2*R+103 by omega)
      (show 0 ≤ y-z by omega)
    have h₃ := mul_le_mul_of_nonneg_right (show y-z ≤ 2 by omega)
      (show 0 ≤ 2*R+103 by omega)
    nlinarith only [h₁, h₂, h₃, htz.2, hqy.1, hy, j, hr]

/-- If the coefficient changes by one, exactly one block has two additions.
In that block the quotient K must equal the descent, contradicting parity. -/
private lemma noUnitChange {R N x y z s q t : ℤ}
    (hr : 4 ≤ R) (hy : 9000 + 50*R ≤ y)
    (f : Frame R N x y z q) (g : Frame R (N+6) y z s t)
    (h : x ≤ y+2) (j : y ≤ z+2) (small : y ≤ x+20) (fall : z ≤ y)
    (one : t-q = 1) : False := by
  have e := correction f
  have e' := correction g
  have ha : 2 ≤ t*z-q*y ∧ t*z-q*y ≤ 50 := by omega
  have ident : (y-z)*t = y-(t*z-q*y) := by
    rw [show t = q+1 by omega]
    ring
  have ht : 2*R+100 < t := by
    by_contra! ht
    have := mul_le_mul_of_nonneg_left ht (show 0 ≤ y-z by omega)
    have h₂ := mul_le_mul_of_nonneg_right (show y-z ≤ 2 by omega)
      (show 0 ≤ 2*R+100 by omega)
    omega
  rcases f with he | ho
  · rcases g with he' | ho'
    · have := he.1
      have := he'.1
      omega
    obtain ⟨_,_,odd,_,K,hK,modK⟩ := ho'
    have prod : (K-(y-z))*(t+1) = y+2*R-3-((y-z)*t+(y-z)) := by
      rw [sub_mul, hK, mul_add (y-z), mul_one]
    have eq : K-(y-z) = 0 := smallProduct (b := t+1) (by omega) (by omega) (by omega)
    omega
  · obtain ⟨_,_,_,odd,K,hK,modK⟩ := ho
    rw [show q+1 = t by omega] at hK
    have prod : (K-(y-z))*t = x+2*R-3-(y-z)*t := by rw [sub_mul,hK]
    have eq : K-(y-z) = 0 := smallProduct (b := t) (by omega) (by omega) (by omega)
    omega

/-- A small descent must use two successive even coefficients. Its size is two. -/
private lemma descent {R N x y z s q t : ℤ}
    (hr : 4 ≤ R) (hy : 9000 + 50*R ≤ y) (lower : 10*y ≤ N+106)
    (upper : N ≤ y*(y+2*R+100))
    (f : Frame R N x y z q) (g : Frame R (N+6) y z s t)
    (isolated : q%2 = 1 → t%2 = 0)
    (h : x ≤ y+2) (j : y ≤ z+2) (small : y ≤ x+20) (fall : z ≤ y) :
    y-z = 2 ∧ t%2 = 0 ∧ t*z = N+10 ∧ 1 ≤ z-t ∧ z-t ≤ 23 := by
  have c := coefficient hr hy lower upper f g h j small fall
  have ne : t-q ≠ 1 := noUnitChange hr hy f g h j small fall
  have step : t = q+2 := by omega
  have diff : y = z+2 := by omega
  have ev : q%2 = 0 ∧ t%2 = 0 := by
    by_cases hq : q%2=1
    · have := isolated hq
      omega
    omega
  have eq : q*y = N+2*(x-y) := by
    rcases f with h | h
    · exact h.2
    · have := h.1
      omega
  have eq' : t*z = N+10 := by
    rcases g with h | h
    · have := h.2
      omega
    · have := h.1
      omega
  have id : z-t = 3-(x-y) := by
    rw [diff] at eq ⊢
    rw [step] at eq' ⊢
    linarith
  exact ⟨by omega, ev.2, eq', by omega, by omega⟩

/-- Immediately after a descent, the next small change would have to be
one more descent. This can only happen when the old gap is five. -/
private lemma afterDescent {R N z s u t r : ℤ}
    (hr : 4 ≤ R) (hz : 5000 + 20*R ≤ z)
    (ev : t%2 = 0) (eq : t*z = N+4) (lo : 1 ≤ z-t) (hi : z-t ≤ 23)
    (g : Frame R (N+6) z s u r) (j : z ≤ s+2) (small : s ≤ z+20) :
    z-s = 2 ∧ r%2 = 0 ∧ r*s = N+10 ∧ z-t = 5 ∧ s-r = 1 := by
  let v := z-s
  let L := z-t
  have v₁ : -20 ≤ v := by unfold v; omega
  have v₂ : v ≤ 2 := by unfold v; omega
  have c := correction g
  have left : -43 ≤ v-L := by unfold L; omega
  have right : v-L ≤ 1 := by unfold L; omega
  have prod : -860 ≤ v*(v-L) ∧ v*(v-L) ≤ 860 := by
    constructor
    · nlinarith only [v₁,v₂,left,right, mul_nonneg (show 0 ≤ 20-v by omega)
        (show 0 ≤ 1-(v-L) by omega), mul_nonneg (show 0 ≤ v+20 by omega)
        (show 0 ≤ v-L+43 by omega)]
    · nlinarith only [v₁,v₂,left,right, mul_nonneg (show 0 ≤ 20-v by omega)
        (show 0 ≤ v-L+43 by omega), mul_nonneg (show 0 ≤ v+20 by omega)
        (show 0 ≤ 1-(v-L) by omega)]
  have id : (r-t-v)*s = r*s-t*z+v*(v-L) := by unfold v L; ring
  have de : r-t-v = 0 := smallProduct (b := s) (by omega) (by omega) (by omega)
  have zsv : z-s = v := rfl
  have vpos : 0 < v := by
    by_contra! neg
    by_cases hv : v = 0
    · rw [hv] at id de
      simp only [zero_mul] at id
      rw [de, zero_mul] at id
      omega
    have aux := mul_nonpos_of_nonpos_of_nonneg neg
      (show 0 ≤ L-v-2 by unfold L; omega)
    rw [de, zero_mul] at id
    have ne : v*(v-L)+2*v = -(v*(L-v-2)) := by ring
    omega
  have vne : v ≠ 1 := by
    intro hv
    have odd : r%2 = 1 := by omega
    rcases g with he | ho
    · have := he.1
      omega
    obtain ⟨_,_,_,_,K,hK,_⟩ := ho
    have hh : (K-1)*(r+1) = z+2*R-3-(r+1) := by rw [sub_mul,hK,one_mul]
    have hk : K-1 = 0 := smallProduct (b := r+1) (by omega) (by omega) (by omega)
    rw [hk, zero_mul] at hh
    omega
  have dv : v = 2 := by omega
  have ev' : r%2 = 0 := by omega
  have eq' : r*s = N+10 := by
    rcases g with he | ho
    · have := he.2
      omega
    · have := ho.1
      omega
  rw [de, zero_mul, dv] at id
  unfold L at id
  exact ⟨by omega, ev', eq', by omega, by omega⟩


private lemma persists {R N a y i : ℤ} (hr : 4 ≤ R) (big : 10000+100*R ≤ a)
    (start : N ≤ a*(a+2*R)) (low : a+i ≤ y+3) (pos : 0 ≤ i) :
    N+6*i ≤ y*(y+2*R+100) := by
  have le : a ≤ y+3 := by omega
  have m := mul_le_mul le (show a+2*R ≤ y+3+2*R by omega)
    (show 0 ≤ a+2*R by omega) (show 0 ≤ y+3 by omega)
  nlinarith only [m, low, pos, hr, big, start]

/-- Reserve three units after each jump of more than twenty, since
the next step need not satisfy the small-change estimates. -/
def Track (a i x y : ℤ) : Prop :=
  a+i ≤ y+3 ∧ (y ≤ x+20 ∨ a+i ≤ y)

private lemma advance {R N a i x y z s u v q t r d : ℤ}
    (hr : 4 ≤ R) (big : 10000+100*R ≤ a)
    (start : N ≤ a*(a+2*R)) (pos : 0 ≤ i)
    (lower : 10*y ≤ N+6*i+106)
    (f : Frame R (N+6*i) x y z q)
    (g : Frame R (N+6*i+6) y z s t)
    (g' : Frame R (N+6*i+6+6) z s u r)
    (g'' : Frame R (N+6*i+6+6+6) s u v d)
    (isolated : q%2 = 1 → t%2 = 0)
    (h : x ≤ y+2) (j : y ≤ z+2) (j' : z ≤ s+2) (j'' : s ≤ u+2)
    (old : Track a i x y) :
    Track a (i+1) y z ∨ Track a (i+2) z s ∨ Track a (i+3) s u := by
  obtain ⟨low,reserve⟩ := old
  by_cases small : y ≤ x+20
  · by_cases fall : z ≤ y
    · have hy : 9000+50*R ≤ y := by omega
      have upper := persists hr big start low pos
      obtain ⟨w,even,eq,lo,hi⟩ := descent hr hy lower upper f g isolated h j small fall
      by_cases small' : s ≤ z+20
      · have eq' : t*z = N+6*i+6+4 := by omega
        obtain ⟨w',even',eq'',_,gap⟩ :=
          afterDescent hr (by omega) even eq' lo hi g' j' small'
        by_cases small'' : u ≤ s+20
        · have eq''' : r*s = N+6*i+6+6+4 := by omega
          have := afterDescent hr (by omega) even' eq''' (by omega) (by omega) g'' j'' small''
          omega
        · right; right
          unfold Track
          omega
      · right; left
        unfold Track
        omega
    · left
      unfold Track
      omega
  · left
    unfold Track
    omega

theorem conflict (y B : ℕ → ℤ) (N R : ℤ) (hr : 4 ≤ R)
    (big : 10000 + 100*R ≤ y 1) (start : N ≤ y 1*(y 1+2*R))
    (bound : ∀ k : ℕ, 10*y k ≤ N+6*k+100)
    (drop : ∀ k : ℕ, y k ≤ y (k+1)+2)
    (law : ∀ k : ℕ,
      (B k % 2 = 0 ∧ B k*y (k+1) = N+6*k+2*(y k-y (k+1))) ∨
      (B k % 2 = 1 ∧ B k*y (k+1) = N+6*k+1+(y k-y (k+1)) ∧
        y k % 2 = 1 ∧ y (k+2) % 2 = 1 ∧
        ∃ K : ℤ, K*(B k+1)=y k+2*R-3 ∧ y (k+1)%2=K%2))
    (isolated : ∀ k : ℕ, B k % 2 = 1 → B (k+1) % 2 = 0) : False := by
  have f (k : ℕ) : Frame R (N+6*k) (y k) (y (k+1)) (y (k+2)) (B k) := law k
  have grow (j : ℕ) : ∃ k : ℕ, j ≤ k ∧ Track (y 1) k (y k) (y (k+1)) := by
    induction j with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      unfold Track
      norm_num
    | succ j ih =>
      obtain ⟨k,hk,ok⟩ := ih
      have g := f (k+1)
      have g' := f (k+2)
      have g'' := f (k+3)
      rw [show N+6*((k+1 : ℕ) : ℤ) = N+6*k+6 by omega] at g
      rw [show N+6*((k+2 : ℕ) : ℤ) = N+6*k+6+6 by omega] at g'
      rw [show N+6*((k+3 : ℕ) : ℤ) = N+6*k+6+6+6 by omega] at g''
      have lower := bound (k+1)
      rcases advance hr big start (i := k) (by omega) (by omega) (f k) g g' g'' (isolated k)
        (drop k) (drop (k+1)) (drop (k+2)) (drop (k+3)) ok with h | h | h
      · refine ⟨k+1, by omega, ?_⟩
        rw [show ((k+1 : ℕ) : ℤ) = k+1 by omega]
        exact h
      · refine ⟨k+2, by omega, ?_⟩
        rw [show ((k+2 : ℕ) : ℤ) = k+2 by omega]
        exact h
      · refine ⟨k+3, by omega, ?_⟩
        rw [show ((k+3 : ℕ) : ℤ) = k+3 by omega]
        exact h
  obtain ⟨k,hk,h⟩ := grow (N.toNat+1000)
  have := bound (k+1)
  have := h.1
  omega

end FTTGrowth

namespace FTTFrames

/-- Record a tail of three-step blocks with a division in the last position.
The counters of the middle and final positions are M+3k+3 and M+3k+4. -/
structure Tail (R M : ℕ) (x g d : ℕ → ℕ) : Prop where
  drop : ∀ k, x k ≤ x (k+1)+2
  odd : ∀ k, (M+3*k)%2 = 0 → x k % 2 = 1
  mid : ∀ k, g k ∣ M+3*k+3
  last : ∀ k, d k ∣ M+3*k+4
  div : ∀ k, 2 ≤ d k
  apart : ∀ k, g k = 1 → g (k+1) ≠ 1
  pair : ∀ k, g k = 1 → d k * x (k+1) = x k + 2*(M+3*k+2+R)+1
  parity : ∀ k, g k = 1 → (M+3*k)%2 = 0 → d k % 2 = 0
  unit : ∀ k, g k = 1 → (M+3*k)%2 = 1 → (x k + (M+3*k+2+R)) % 2 = 1
  single : ∀ k, g k ≠ 1 → g k * d k * x (k+1) = x k + (M+3*k+2+R)

variable {R M : ℕ} {x g d : ℕ → ℕ}

lemma Tail.small (s : Tail R M x g d) (k : ℕ) (h : g k ≠ 1) :
    5*x k ≤ M+3*k+2+R+12 := by
  have gpos := Nat.pos_of_dvd_of_pos (s.mid k) (by omega)
  have d2 := s.div k
  have p : 6 ≤ g k * d k := by
    by_cases h3 : 3 ≤ g k
    · exact Nat.mul_le_mul h3 d2
    have ge : g k = 2 := by omega
    have a := s.mid k
    have b := s.last k
    rw [ge] at a
    have d3 : 3 ≤ d k := by
      by_contra! hn
      rw [show d k = 2 by omega] at b
      omega
    rw [ge]; omega
  have h6 := Nat.mul_le_mul_right (x (k+1)) p
  rw [s.single k h] at h6
  have := s.drop k
  omega

lemma Tail.bound (s : Tail R M x g d) (k : ℕ) :
    5*x k ≤ M+3*k+2+R+25 := by
  by_cases h : g k = 1
  · have := s.small (k+1) (s.apart k h)
    have := s.drop k
    omega
  · have := s.small k h
    omega

lemma odd_product {a b : ℕ} (ha : a%2 = 1) (hb : b%2 = 1) : (a*b)%2 = 1 := by
  rw [Nat.mul_mod, ha, hb]

/-- If two additions occur, their first index must be even. At an odd
start the preceding block has just one addition and its output is odd. -/
lemma Tail.even (s : Tail R M x g d) {k : ℕ} (hk : 0 < k) (hg : g k = 1) :
    (M+3*k)%2 = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  by_contra bad
  have h1 := s.unit (j+1) hg (by omega)
  have h2 := s.odd (j+2) (by omega)
  have dd : d (j+1) % 2 = 1 := by
    have h := s.last (j+1)
    by_contra he
    have := dvd_trans (show 2 ∣ d (j+1) by omega) h
    omega
  have h3 := odd_product dd h2
  rw [s.pair (j+1) hg] at h3
  have h4 := s.odd j (by omega)
  have prev := s.single j (fun h => s.apart j h hg)
  have h5 : 2 ∣ g j * d j * x (j+1) :=
    dvd_mul_of_dvd_right (by omega) _
  omega

/-- The effective denominator is even after two divisions and odd after
one. This parity records which of the two recurrences applies. -/
def coeff (g d : ℕ) : ℤ :=
  if g = 1 then (d : ℤ)-1 else 2*((g : ℤ)*d-1)

lemma Tail.par (s : Tail R M x g d) {k : ℕ} (hk : 0 < k) :
    coeff (g k) (d k) % 2 = 1 ↔ g k = 1 := by
  unfold coeff
  split
  · rename_i h
    have := s.parity k h (s.even hk h)
    omega
  · omega

lemma Tail.law (s : Tail R M x g d) {k : ℕ} (hk : 0 < k) :
    let b := coeff (g k) (d k)
    let a : ℤ := x k
    let y : ℤ := x (k+1)
    let N : ℤ := 2*(M+3*k+2+R : ℕ)
    (b%2 = 0 ∧ b*y = N+2*(a-y)) ∨
    (b%2 = 1 ∧ b*y = N+1+(a-y) ∧ a%2 = 1 ∧ (x (k+2) : ℤ)%2 = 1 ∧
      ∃ K : ℤ, K*(b+1) = a+2*R-3 ∧ y%2 = K%2) := by
  dsimp only
  by_cases h : g k = 1
  · have hm := s.even hk h
    have h₁ := s.odd k hm
    have h₂ := s.odd (k+2) (by omega)
    have he := s.pair k h
    obtain ⟨t, ht⟩ := s.last k
    have ei : (d k : ℤ)*x (k+1) = (x k : ℤ)+2*((M:ℤ)+3*k+2+R)+1 := by exact_mod_cast he
    have ti : (M:ℤ)+3*k+4 = (d k : ℤ)*t := by exact_mod_cast ht
    refine Or.inr ⟨(s.par hk).mpr h, ?_, by omega, by omega, (x (k+1) : ℤ)-2*t, ?_, by omega⟩
    · simp only [coeff, if_pos h]
      push_cast
      linear_combination ei
    · simp only [coeff, if_pos h]
      linear_combination ei + 2*ti
  · have hp := (s.par hk).not.mpr h
    have hi : (g k:ℤ)*d k*x (k+1) = (x k:ℤ)+((M:ℤ)+3*k+2+R) := by
      exact_mod_cast s.single k h
    refine Or.inl ⟨by omega, ?_⟩
    simp only [coeff, if_neg h]
    push_cast
    linear_combination 2*hi

/-- A multiple of p cannot lie strictly between t*p and (t+1)*p. -/
lemma gap {p n t : ℕ} (h : p ∣ n) (lo : t*p < n) (hi : n < (t+1)*p) : False := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_comm p k] at lo hi
  rcases le_or_gt k t with h | h
  · exact lo.not_ge (Nat.mul_le_mul_right p h)
  · exact hi.not_ge (Nat.mul_le_mul_right p h)

/-- At a sufficiently large prime counter a division would put a multiple
of that prime in a gap of length one prime. If M is zero modulo three,
apply this at the final division. Otherwise the middle step must add. -/
lemma Tail.primePair (s : Tail R M x g d) (hr : 4 ≤ R)
    (primes : ∀ B r : ℕ, r = 1 ∨ r = 2 → ∃ p > B, p.Prime ∧ p%3 = r)
    (B : ℕ) : ∃ k > B, g k = 1 := by
  let r := if M%3 = 0 then 1 else M%3
  obtain ⟨p, hp, pp, hpmod⟩ := primes (M+3*B+10*R+100) r (by unfold r; split <;> omega)
  by_cases hM : M%3 = 0
  · rw [show r = 1 from if_pos hM] at hpmod
    obtain ⟨k, hk⟩ : ∃ k, M+3*k+4 = p := ⟨(p-M-4)/3, by omega⟩
    have dv := s.last k
    rw [hk] at dv
    have hd : d k = p := (pp.eq_one_or_self_of_dvd _ dv).resolve_left (by have := s.div k; omega)
    have hb := s.bound k
    exfalso
    by_cases hg : g k = 1
    · have h := s.pair k hg
      rw [hd] at h
      exact gap (t := 2) (p := p) (n := x k+2*(M+3*k+2+R)+1)
        ⟨x (k+1), h.symm⟩ (by omega) (by omega)
    · have h := s.single k hg
      rw [hd, mul_comm (g k) p, mul_assoc] at h
      exact gap (t := 1) (p := p) (n := x k+(M+3*k+2+R))
        ⟨_, h.symm⟩ (by omega) (by omega)
  · rw [show r = M%3 from if_neg hM] at hpmod
    obtain ⟨k, hk⟩ : ∃ k, M+3*k+3 = p := ⟨(p-M-3)/3, by omega⟩
    refine ⟨k, by omega, ?_⟩
    have dv := s.mid k
    rw [hk] at dv
    by_contra hg
    have he := (pp.eq_one_or_self_of_dvd _ dv).resolve_left hg
    have h := s.single k hg
    rw [he, mul_assoc] at h
    have hb := s.bound k
    exact gap (t := 1) (p := p) (n := x k+(M+3*k+2+R))
      ⟨_, h.symm⟩ (by omega) (by omega)

/-- On a two-addition block, d divides both m+4 and x+2m+5+2R.
Subtracting gives a bound for d in terms of the output alone. -/
lemma Tail.start (s : Tail R M x g d) (hr : 4 ≤ R) {k : ℕ} (hg : g k = 1) :
    2*(M+3*k+2+R) ≤ x (k+1)*(x (k+1)+2*R) := by
  have he := s.pair k hg
  have dv : d k ∣ x k + 2*(M+3*k+2+R)+1 := ⟨_, he.symm⟩
  have dv' := Nat.dvd_sub dv (dvd_mul_of_dvd_right (s.last k) 2)
  have hd := Nat.le_of_dvd (by omega) dv'
  have drop := s.drop k
  have h := Nat.mul_le_mul_right (x (k+1)) (show d k ≤ x (k+1)+2*R by omega)
  rw [he, Nat.mul_comm (x (k+1)+2*R)] at h
  omega

theorem Tail.impossible (s : Tail R M x g d) (hr : 4 ≤ R)
    (primes : ∀ B r : ℕ, r = 1 ∨ r = 2 → ∃ p > B, p.Prime ∧ p%3 = r) : False := by
  let L := 10000+100*R
  obtain ⟨i, hi, hg⟩ := s.primePair hr primes (L*(L+2*R))
  have hs := s.start hr hg
  have hbig : L ≤ x (i+1) := by
    by_contra! h
    have := Nat.mul_le_mul h.le (Nat.add_le_add_right h.le (2*R))
    omega
  let N : ℤ := 2*(M+3*i+2+R : ℕ)
  let y (k : ℕ) : ℤ := x (i+k)
  let B (k : ℕ) := coeff (g (i+k)) (d (i+k))
  apply FTTGrowth.conflict y B N R (by omega)
  · dsimp only [y]; unfold L at hbig; omega
  · dsimp only [y, N]; exact_mod_cast hs
  · intro k
    dsimp only [y,N]
    have := s.bound (i+k)
    omega
  · intro k
    dsimp only [y]
    exact_mod_cast s.drop (i+k)
  · intro k
    rw [show N+6*(k:ℤ) = 2*(M+3*(i+k)+2+R : ℕ) by unfold N; omega]
    exact s.law (k := i+k) (by omega)
  · intro k h
    have h1 := (s.par (k := i+k) (by omega)).mp h
    have h2 := (s.par (k := i+k+1) (by omega)).not.mpr (s.apart _ h1)
    change coeff (g (i+k+1)) (d (i+k+1)) % 2 = 0
    omega

end FTTFrames

namespace FTTFrames

open OMA.S_oeis_a262922

lemma odd_of_unit {a m : ℕ} (he : m%2 = 0) (h : a.gcd m = 1) :
    a%2 = 1 := by
  by_contra bad
  have : 2 ∣ a.gcd m := Nat.dvd_gcd (by omega) (by omega)
  omega

lemma quotient {R u n : ℕ} (h : (sequence R u n).gcd (n+2) ≠ 1) :
    (sequence R u n).gcd (n+2) * sequence R u (n+1) = sequence R u n := by
  rw [OMA.S_oeis_a262922.sequence.eq_2, if_neg h, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

/-- Start the block sequence after the last block ending in an addition.
A second consecutive middle addition would violate the middle T inequality. -/
lemma extract {R u M : ℕ}
    (first : ∀ k, (sequence R u (M+3*k)).gcd (M+3*k+2) = 1 ∧
      sequence R u (M+3*k+1) < sequence R u (M+3*k+4))
    (middle : ∀ k, (sequence R u (M+3*k+1)).gcd (M+3*k+3) ≠ 1 ∨
      sequence R u (M+3*k+5) ≤ sequence R u (M+3*k+2))
    (last : ∀ k, (sequence R u (M+3*k+2)).gcd (M+3*k+4) ≠ 1) :
    ∃ x g d, Tail R M x g d := by
  let m (k : ℕ) := M+3*k
  let x (k : ℕ) := sequence R u (m k)
  let y (k : ℕ) := sequence R u (m k+1)
  let z (k : ℕ) := sequence R u (m k+2)
  let g (k : ℕ) := (y k).gcd (m k+3)
  let d (k : ℕ) := (z k).gcd (m k+4)
  have grow (k : ℕ) : y k < y (k+1) := (first k).2
  have a (k : ℕ) : y k = x k + (m k+2+R) := FTTAda.addStep (first k).1
  have b (k : ℕ) (h : g k = 1) : z k = y k + (m k+3+R) :=
    FTTAda.addStep (n := m k+1) h
  have q (k : ℕ) : d k * x (k+1) = z k := quotient (n := m k+2) (last k)
  have even (k : ℕ) (h : (M+3*k)%2 = 0) : x k % 2 = 1 :=
    odd_of_unit (m := M+3*k+2) (by omega) (first k).1
  have shift (k : ℕ) : m (k+1) = m k+3 := by dsimp [m]; omega
  refine ⟨x, g, d, ?_, even, fun k => Nat.gcd_dvd_right _ _,
    fun k => Nat.gcd_dvd_right _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hg := grow k
    rw [a k, a (k+1), shift] at hg
    omega
  · intro k
    have hp : 0 < d k := Nat.gcd_pos_of_pos_right _ (by omega)
    have hn : d k ≠ 1 := last k
    omega
  · intro k h h'
    have hle : z (k+1) ≤ z k := (middle k).resolve_left (fun hn => hn h)
    rw [b k h, b (k+1) h', shift] at hle
    have := grow k
    omega
  · intro k h
    rw [q, b k h, a]
    dsimp only [m]; omega
  · intro k h he
    have hx := even k he
    have hz : 2 ∣ z k := by rw [b k h, a]; omega
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_gcd hz (show 2 ∣ m k+4 by dsimp [m]; omega))
  · intro k h he
    have hy : y k % 2 = 1 := odd_of_unit (m := M+3*k+3) (by omega) h
    rw [a] at hy
    exact hy
  · intro k h
    have hq : g k * z k = y k := quotient (n := m k+1) h
    rw [mul_assoc, q, hq, a]

theorem exclude {R u M : ℕ} (hr : 4 ≤ R) (hu : 0 < u)
    (primes : ∀ B r : ℕ, r = 1 ∨ r = 2 → ∃ p > B, p.Prime ∧ p%3 = r)
    (pat : ∀ k : ℕ,
      ((sequence R u (M + 3 * k)).gcd (M + 3 * k + 2) = 1 ∧
          sequence R u (M + 3 * k + 1) < sequence R u (M + 3 * k + 4)) ∧
        ((sequence R u (M + 3 * k + 1)).gcd (M + 3 * k + 3) ≠ 1 ∨
          sequence R u (M + 3 * k + 5) ≤ sequence R u (M + 3 * k + 2)) ∧
        ((sequence R u (M + 3 * k + 2)).gcd (M + 3 * k + 4) ≠ 1 ∨
          sequence R u (M + 3 * k + 6) ≤ sequence R u (M + 3 * k + 3))) : False := by
  obtain ⟨K, hK⟩ := FTTAda.lastDiv hr hu pat
  have shift (k : ℕ) : M+3*K+3*k = M+3*(K+k) := by omega
  obtain ⟨x,g,d,s⟩ := extract (R := R) (u := u) (M := M+3*K)
    (fun k => by rw [shift]; exact (pat (K+k)).1)
    (fun k => by rw [shift]; exact (pat (K+k)).2.1)
    (fun k => by rw [shift]; exact hK (K+k) (by omega))
  exact s.impossible hr primes

end FTTFrames

lemma FTTFrames.primeResidues (B r : ℕ) (hr : r = 1 ∨ r = 2) :
    ∃ p > B, p.Prime ∧ p%3 = r := by
  have hc : r.Coprime 3 := by rcases hr with rfl | rfl <;> decide
  obtain ⟨p, hp, pp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq B (by decide : (3 : ℕ) ≠ 0) hc
  exact ⟨p, hp, pp, (show p%3 = r%3 from hmod).trans (Nat.mod_eq_of_lt (by omega))⟩

theorem OMA.solution : OMA.R_oeis_a262922_R3_H1_R2_H2_R1_H2_R1.H1 := by
  intro R u M hr hu _ pat _
  exact FTTFrames.exclude hr hu FTTFrames.primeResidues pat
