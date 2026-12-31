import OMAReductions.R_mo_510833_R1_H1_R1
import Mathlib

-- Problem: MO 510833, the tail from arbitrarily large exponents
-- Source: https://mathoverflow.net/questions/510833
-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- The tail question was isolated by @TheBeems, and the final counting
-- argument is adapted from @qtyan0721's reduction, Apache-2.0, copyright 2026 qtyan0721.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/76eeec5c/reductions/mo-510833.R1.H1.R1.H2.R1.lean
-- The abc input is motivated by constantterm/gln. The elementary crossing
-- formulation follows OpenAI, Apache-2.0,
-- https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
-- via @laurilehtinen and @ddanila in ABC.abc.variants.lt_constant_mul.R3.

/- If M = max(x^a,y^b), a≥3 and b≥2, write g for the gcd of the two
powers. For the primitive sum formed from their difference k, the product
of the distinct primes is bounded by xy(k/g). Taking exponent 12/11 gives
(M/g)^11 ≤ C (xy(k/g))^12. Since (xy)^12 ≤ M^10 one obtains M ≤ C k^12,
uniformly even for noncoprime bases. The counting argument therefore
applies to all shifts with a sufficiently large exponent, in both orders.
This proves the large-exponent tail, not the full density assertion. -/

namespace GLNPillai

lemma integral_bound
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b →
      Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)) :
    ∃ C : ℕ, 0 < C ∧ ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      c^11 ≤ C * (∏ p ∈ (a * b * c).primeFactors, p : ℕ)^12 := by
  obtain ⟨K,hK,hf⟩ := h (1/11) (by norm_num)
  obtain ⟨C,hC⟩ := exists_nat_gt (K^11)
  refine ⟨C,by exact_mod_cast (pow_pos hK 11).trans hC,?_⟩
  intro a b c ha hb hc he
  have bound := hf a b c ha hb hc he
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) bound 11
  let r := ∏ p ∈ (a*b*c).primeFactors, p
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg r),
    show (1+1/11 : ℝ)*(↑(11 : ℕ):ℝ) = (↑(12 : ℕ):ℝ) by norm_num, Real.rpow_natCast] at hp
  exact_mod_cast hp.trans (mul_le_mul_of_nonneg_right hC.le (pow_nonneg (Nat.cast_nonneg r) 12))

lemma polynomial_height
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b →
      Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)) :
    ∃ C : ℕ, 0 < C ∧ ∀ x y a b k : ℕ, 0 < x → 0 < y → 3 ≤ a → 2 ≤ b → 0 < k →
      (x^a+k=y^b ∨ y^b+k=x^a) → max (x^a) (y^b) ≤ C*k^12 := by
  obtain ⟨C,hC,habc⟩ := integral_bound h
  refine ⟨C,hC,?_⟩
  intro x y a b k hx hy ha hb hk he
  let M := max (x^a) (y^b)
  let m := min (x^a) (y^b)
  have hm : 0 < m := lt_min (pow_pos hx _) (pow_pos hy _)
  have hM : 0 < M := (pow_pos hx a).trans_le (le_max_left _ _)
  have eqn : m + k = M := by unfold m M;omega
  let g := m.gcd k
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have h1 : g ∣ m := Nat.gcd_dvd_left _ _
  have h2 : g ∣ k := Nat.gcd_dvd_right _ _
  have h3 : g ∣ M := eqn ▸ dvd_add h1 h2
  have hk' : 0 < k / g := Nat.div_pos (Nat.le_of_dvd hk h2) hg
  have hm' : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm h1) hg
  have hsum : m / g + k / g = M / g := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [mul_add, Nat.mul_div_cancel' h1, Nat.mul_div_cancel' h2, Nat.mul_div_cancel' h3, eqn]
  have hr : (∏ p ∈ (m/g * (k/g) * (M/g)).primeFactors, p) ≤ x*y*(k/g) := by
    refine Nat.le_of_dvd (by positivity) (Finset.prod_primes_dvd _
      (fun _ h => (Nat.prime_of_mem_primeFactors h).prime) ?_)
    intro p hp
    obtain ⟨pp,hp,-⟩ := Nat.mem_primeFactors.mp hp
    have aux (h : p ∣ m ∨ p ∣ M) : p ∣ x*y := by
      have hpow : p ∣ x^a ∨ p ∣ y^b := by
        unfold m M at h
        rcases le_total (x^a) (y^b) with hl|hl
        · rwa [min_eq_left hl,max_eq_right hl] at h
        · rw [min_eq_right hl,max_eq_left hl] at h
          exact h.symm
      exact pp.dvd_mul.mpr (hpow.imp pp.dvd_of_dvd_pow pp.dvd_of_dvd_pow)
    rcases pp.dvd_mul.mp hp with hleft|hright
    · rcases pp.dvd_mul.mp hleft with hl|hr
      · exact dvd_mul_of_dvd_left (aux (.inl (hl.trans (Nat.div_dvd_of_dvd h1)))) _
      · exact dvd_mul_of_dvd_right hr _
    · exact dvd_mul_of_dvd_left (aux (.inr (hright.trans (Nat.div_dvd_of_dvd h3)))) _
  have hbound := (habc _ _ _ hm' hk' (Nat.coprime_div_gcd_div_gcd hg) hsum).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))
  have hx' : x^12 ≤ M^4 := by
    rw [show 12 = 3*4 by decide, pow_mul]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right hx ha).trans (le_max_left _ _)) _
  have hy' : y^12 ≤ M^6 := by
    rw [show 12 = 2*6 by decide, pow_mul]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right hy hb).trans (le_max_right _ _)) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hM 10)
  change M * M^10 ≤ C * k^12 * M^10
  calc
    M * M^10 = g^11 * (M/g)^11 := by rw [← mul_pow,Nat.mul_div_cancel' h3];ring
    _ ≤ g^12 * (C * (x*y*(k/g))^12) := Nat.mul_le_mul (Nat.pow_le_pow_right hg (by decide)) hbound
    _ = C * (g * (k/g))^12 * (x^12*y^12) := by ring
    _ ≤ C * k^12 * (M^4 * M^6) := by
      rw [Nat.mul_div_cancel' h2]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hx' hy')
    _ = C * k^12 * M^10 := by ring

lemma uniform_height
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b →
      Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ x y a b k : ℕ, 0 < x → 0 < y → D ≤ a → 2 ≤ b → 0 < k →
      (x^a+k=y^b ∨ y^b+k=x^a) → max (x^a) (y^b) ≤ (k+1)^D := by
  obtain ⟨C, -,hc⟩ := polynomial_height h
  refine ⟨C + 12, by omega, ?_⟩
  intro x y a b k hx hy ha hb hk he
  rw [pow_add]
  refine (hc _ _ _ _ _ hx hy (by omega) hb hk he).trans (Nat.mul_le_mul ?_ ?_)
  · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  · exact Nat.pow_le_pow_left (by omega) _

end GLNPillai

namespace OMA.R_mo_510833_R1_H1_R1_H2_R2

open Filter
open scoped Classical Topology

theorem spread {s t b : ℕ} (ht : 1 ≤ t) (hs : t ≤ s) (hb : 2 ≤ b) :
    (s-t)^2 + t^b ≤ s^b := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [Nat.add_sub_cancel_left, pow_add, pow_add]
  calc
    _ ≤ v^2*t^r + t^2*t^r := Nat.add_le_add_right
      (Nat.le_mul_of_pos_right _ (pow_pos ht _)) _
    _ = (v^2+t^2)*t^r := (add_mul _ _ _).symm
    _ ≤ (t+v)^2*(t+v)^r := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left (by omega) _)

private theorem fiber {n w b : ℕ} (F : Finset ℕ) (hb : 2 ≤ b)
    (hF : ∀ k ∈ F, k ≤ n^8 ∧ ∃ y : ℕ, 0 < y ∧ (w+k=y^b ∨ y^b+k=w)) :
    F.card ≤ 2*n^4+1 := by
  by_cases h : F.Nonempty
  · have ex : ∃ y : ℕ, ∃ k ∈ F, 0 < y ∧ (w+k=y^b ∨ y^b+k=w) := by
      obtain ⟨k,hk⟩ := h
      obtain ⟨y,hy,he⟩ := (hF k hk).2
      exact ⟨y,k,hk,hy,he⟩
    let t := Nat.find ex
    obtain ⟨j,hj,ht,hj'⟩ := (show ∃ j ∈ F, 0 < t ∧ (w+j=t^b ∨ t^b+j=w) from Nat.find_spec ex)
    have hl := (hF j hj).1
    let Y := Finset.Icc t (t+2*n^4)
    have hs : F ⊆ Y.image (fun s => (w-s^b)+(s^b-w)) := by
      intro k hk
      obtain ⟨hu,s,hp,he⟩ := hF k hk
      have hts : t ≤ s := Nat.find_min' ex ⟨k,hk,hp,he⟩
      have hd := spread ht hts hb
      have hq : (s-t)^2 ≤ (2*n^4)^2 := by
        rw [show (2*n^4)^2=4*n^8 by ring]
        omega
      have hst := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hq
      exact Finset.mem_image.mpr ⟨s,Finset.mem_Icc.mpr ⟨hts,by omega⟩,by omega⟩
    apply (Finset.card_le_card hs).trans
    apply Finset.card_image_le.trans
    unfold Y
    rw [Nat.card_Icc]
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem box {n L N : ℕ} (hN : N ≤ n^8)
    (F : Finset ℕ) (hF : ∀ k ∈ F, k ≤ N ∧ ∃ x a b y : ℕ,
      x ≤ n ∧ a ≤ L ∧ 2 ≤ b ∧ b ≤ L ∧ 0 < y ∧ (x^a+k=y^b ∨ y^b+k=x^a)) :
    F.card ≤ (n+1)*(L+1)*(L+1)*(2*n^4+1) := by
  let I := (Finset.range (n+1) ×ˢ Finset.range (L+1)) ×ˢ Finset.range (L+1)
  let T := fun z : (ℕ × ℕ) × ℕ => F.filter (fun k => k ≤ N ∧ 2 ≤ z.2 ∧
    ∃ y : ℕ, 0 < y ∧ (z.1.1^z.1.2+k=y^z.2 ∨ y^z.2+k=z.1.1^z.1.2))
  have sub : F ⊆ I.biUnion T := by
    intro k hk
    obtain ⟨hkn,x,a,b,y,hx,ha,hb,hbl,hy,he⟩ := hF k hk
    refine Finset.mem_biUnion.mpr ⟨((x,a),b), ?_, Finset.mem_filter.mpr ⟨hk,hkn,hb,y,hy,he⟩⟩
    simp [I,hx,ha,hbl]
  have bound : ∀ z ∈ I, (T z).card ≤ 2*n^4+1 := by
    intro z _
    by_cases hb : 2 ≤ z.2
    · apply fiber (w:=z.1.1^z.1.2) _ hb
      intro k hk
      obtain ⟨_,hu,_,hv⟩ := Finset.mem_filter.mp hk
      exact ⟨hu.trans hN,hv⟩
    · simp [T,hb]
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  exact (Finset.sum_le_sum bound).trans_eq (by simp [I])


private theorem label {x a n D : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D) (hx : 0 < x) (ha : 2 ≤ a)
    (hh : x^a ≤ n^(8*D)) :
    ∃ e : ℕ, 2 ≤ e ∧ e ≤ n*(8*D) ∧ x^e=x^a := by
  by_cases he : x=1
  · have hb := Nat.le_mul_of_pos_left (8*D) hn
    exact ⟨2,by decide,by omega, by simp [he]⟩
  have h1 : 2^a ≤ n^(8*D) := (Nat.pow_le_pow_left (by omega : 2 ≤ x) a).trans hh
  have h2 := h1.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : n ≤ 2^n) _)
  rw [← pow_mul] at h2
  exact ⟨a,ha,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2,rfl⟩

private theorem encode {D x y a b k n : ℕ} (hn : 1 ≤ n) (hD : 1 ≤ D)
    (hx : 0 < x) (hy : 0 < y) (ha : 8*D ≤ a) (hb : 2 ≤ b)
    (he : x^a+k=y^b ∨ y^b+k=x^a) (hh : max (x^a) (y^b) ≤ n^(8*D)) :
    ∃ t p q z : ℕ, t ≤ n ∧ p ≤ n*(8*D) ∧ 2 ≤ q ∧ q ≤ n*(8*D) ∧
      0 < z ∧ (t^p+k=z^q ∨ z^q+k=t^p) := by
  obtain ⟨h1,h2⟩ := max_le_iff.mp hh
  obtain ⟨p,_,hp,hpa⟩ := label hn hD hx (by omega) h1
  obtain ⟨q,hq,hq',hqb⟩ := label hn hD hy hb h2
  have hxn : x ≤ n := (Nat.pow_le_pow_iff_left (by omega : 8*D ≠ 0)).mp
    ((Nat.pow_le_pow_right hx ha).trans h1)
  exact ⟨x,p,q,y,hxn,hp,hq,hq',hy,by rw [hpa,hqb];exact he⟩

theorem count_height {D N n : ℕ} (hn : 1 ≤ n) (hN : N < n^8) (hD : 1 ≤ D)
    (F : Finset ℕ) (hf : ∀ k ∈ F, k ≤ N ∧ ∃ x y a b : ℕ, 0 < x ∧ 0 < y ∧
      8*D ≤ a ∧ 2 ≤ b ∧ (x^a+k=y^b ∨ y^b+k=x^a) ∧ max (x^a) (y^b) ≤ (k+1)^D) :
    F.card ≤ (6*(8*D+1)^2)*n^7 := by
  have hbox : F.card ≤ (n+1)*(n*(8*D)+1)*(n*(8*D)+1)*(2*n^4+1) := by
    apply box hN.le
    intro k hk
    obtain ⟨hkn,x,y,a,b,hx,hy,ha,hb,he,hh⟩ := hf k hk
    refine ⟨hkn,encode hn hD hx hy ha hb he (hh.trans ?_)⟩
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have h1 : n+1 ≤ 2*n := by omega
  have h2 : n*(8*D)+1 ≤ (8*D+1)*n := by rw [add_mul,one_mul,mul_comm (8*D)];omega
  have h3 : 2*n^4+1 ≤ 3*n^4 := by have := Nat.one_le_pow 4 n hn; omega
  apply hbox.trans
  calc
    _ ≤ 2*n*((8*D+1)*n)*((8*D+1)*n)*(3*n^4) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2) h3
    _ = _ := by ring


private theorem choose_scale {N : ℕ} (hN : 1 ≤ N) :
    ∃ n : ℕ, 1 ≤ n ∧ N < n^8 ∧ n^8 ≤ 2^8*N := by
  have ex : ∃ n : ℕ, N < n^8 :=
    ⟨N+1,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by decide) _)⟩
  let n := Nat.find ex
  have hh : N < n^8 := Nat.find_spec ex
  have hn : 1 ≤ n := by
    by_contra! h
    rw [show n=0 by omega] at hh
    norm_num at hh
  have hp : (n-1)^8 ≤ N := by
    by_contra! h
    have hn' : n ≤ n-1 := Nat.find_min' ex h
    omega
  refine ⟨n,hn,hh,?_⟩
  by_cases h : n=1
  · rw [h,one_pow]
    omega
  calc
    _ ≤ (2*(n-1))^8 := Nat.pow_le_pow_left (by omega) _
    _ = 2^8*(n-1)^8 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hp

theorem rate {D : ℕ} (hD : 1 ≤ D)
    (F : ℕ → Finset ℕ)
    (hf : ∀ N, ∀ k ∈ F N, k ≤ N ∧ ∃ x y a b : ℕ, 0 < x ∧ 0 < y ∧
      8*D ≤ a ∧ 2 ≤ b ∧ (x^a+k=y^b ∨ y^b+k=x^a) ∧ max (x^a) (y^b) ≤ (k+1)^D)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ N : ℕ in atTop, ((F N).card : ℝ) / N < ε := by
  let C := 6*(8*D+1)^2
  obtain ⟨M,hM⟩ := exists_nat_gt (((C*2^8 : ℕ) : ℝ) / ε)
  filter_upwards [eventually_ge_atTop (M^8+1)] with N h
  have hN : 1 ≤ N := by omega
  obtain ⟨n,hn,hh,hb⟩ := choose_scale hN
  have hm := (Nat.pow_le_pow_iff_left (by decide : 8 ≠ 0)).mp (show M^8 ≤ n^8 by omega)
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hnp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hx : ((C*2^8 : ℕ) : ℝ) < n*ε :=
    (div_lt_iff₀ he).mp (hM.trans_le (Nat.cast_le.mpr hm))
  have h1 : (F N).card*n ≤ C*2^8*N := calc
    _ ≤ C*n^7*n := Nat.mul_le_mul_right _ (count_height hn hh hD (F N) (hf N))
    _ = C*n^8 := by ring
    _ ≤ C*(2^8*N) := Nat.mul_le_mul_left _ hb
    _ = _ := (mul_assoc C (2^8) N).symm
  have h2 : ((F N).card:ℝ)*n ≤ ((C*2^8 : ℕ):ℝ)*N := by
    rw [← Nat.cast_mul,← Nat.cast_mul]
    exact Nat.cast_le.mpr h1
  rw [div_lt_iff₀ hp]
  apply lt_of_mul_lt_mul_right _ hnp.le
  calc
    _ ≤ _ := h2
    _ < (n:ℝ)*ε*N := mul_lt_mul_of_pos_right hx hp
    _ = ε*N*(n:ℝ) := by ring


def H1 : Prop :=
  ¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (f g h k : ∀ i, Fin (2 ^ w) → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, u i + v i ≤ w) ∧
      (∀ i, |e i| ≤ (C * w : ℕ) ∧
        (∀ x a b, |f i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |g i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |h i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |k i x a b| ≤ 2 ^ (C * w))) ∧
      ∀ x y z t : Fin (2 ^ w), ∃ n : ℤ,
        |(if x = z ∧ y = t then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ e i * ↑(∑ a, ∑ b, ∑ c, ∑ d,
             f i x a d * g i y a c * h i z b c * k i t b d))
         - 2 ^ (A * w) * n| ≤ (2 ^ (A * w))⁻¹

def H2 : Prop :=
  (¬ ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in Filter.atTop,
    ∃ (r : ℕ) (u v : Fin r → ℕ) (e : Fin r → ℤ)
      (f g h k : ∀ i, Fin (2 ^ w) → Fin (2 ^ u i) → Fin (2 ^ v i) → ℤ),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, u i + v i ≤ w) ∧
      (∀ i, |e i| ≤ (C * w : ℕ) ∧
        (∀ x a b, |f i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |g i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |h i x a b| ≤ 2 ^ (C * w)) ∧
        (∀ x a b, |k i x a b| ≤ 2 ^ (C * w))) ∧
      ∀ x y z t : Fin (2 ^ w), ∃ n : ℤ,
        |(if x = z ∧ y = t then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ e i * ↑(∑ a, ∑ b, ∑ c, ∑ d,
             f i x a d * g i y a c * h i z b c * k i t b d))
         - 2 ^ (A * w) * n| ≤ (2 ^ (A * w))⁻¹) →
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_mo_510833_R1_H1_R1.H2 := by
  intro h j
  obtain ⟨D,hD,hu⟩ := GLNPillai.uniform_height (j h)
  intro ε he
  refine ⟨8*D,by omega,?_⟩
  apply rate hD _ _ ε he
  intro N k hk
  obtain ⟨hi,_,x,y,a,b,hx,hy,ha,hb,heq,hlarge⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk',hkn⟩ := Finset.mem_Icc.mp hi
  refine ⟨hkn,?_⟩
  rcases hlarge with hlarge|hlarge
  · exact ⟨x,y,a,b,hx,hy,hlarge.le,hb,Or.inr heq,
      hu x y a b k hx hy (by omega) hb hk' (Or.inr heq)⟩
  · exact ⟨y,x,b,a,hy,hx,hlarge.le,ha,Or.inl heq,
      hu y x b a k hy hx (by omega) ha hk' (Or.inl heq)⟩

end OMA.R_mo_510833_R1_H1_R1_H2_R2
