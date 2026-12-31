import OMAStatements.S_mo_334975
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Source: https://mathoverflow.net/questions/334975
-- Use (12*|A|)^3, (108*|B|)^2. For A < 0 the difference in
-- absolute value is 27 times the model discriminant in absolute value.
-- For A >= 0 the sum itself is bounded. All nonsingular pairs are
-- covered, regardless of minimality. Signs are retained in the injection.
-- The square-cube estimates and scale selection are adapted from
-- @qtyan0721 on MO 510833 (24 December), after Chan and Koymans,
-- Counting elliptic curves by discriminant, arXiv:2611.31390.
-- Source: https://github.com/qtyan0721/open-math-agents/tree/mo510833-shifts24/papers/mo-510833-shifts24
-- Copyright 2026 qtyan0721. Apache 2.0. Prepared with OpenAI Codex.
-- This discharges the arithmetic input with rational abc following
-- constantterm/gln, using the Lean 4.33 port of OpenAI's proof by
-- @laurilehtinen, @ddanila and others on ABC.abc.variants.lt_constant_mul.R3.
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI
open Filter OMA.S_mo_334975
open scoped Topology Classical
namespace OMA.R_mo_334975_R2
private lemma sharper_integral_bound
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b →
      Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * ((∏ p ∈ (a * b * c).primeFactors, p : ℕ) : ℝ) ^ (1 + ε)) :
    ∃ C : ℕ, 0 < C ∧ ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      c^29 ≤ C * (∏ p ∈ (a * b * c).primeFactors, p : ℕ)^30 := by
  obtain ⟨K,hK,hf⟩ := h (1/29) (by norm_num)
  obtain ⟨C,hC⟩ := exists_nat_gt (K^29)
  refine ⟨C,by exact_mod_cast (pow_pos hK 29).trans hC,?_⟩
  intro a b c ha hb hc he
  have bound := hf a b c ha hb hc he
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) bound 29
  let r := ∏ p ∈ (a*b*c).primeFactors, p
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg r),
    show (1+1/29 : ℝ)*(↑(29 : ℕ):ℝ) = (↑(30 : ℕ):ℝ) by norm_num, Real.rpow_natCast] at hp
  exact_mod_cast hp.trans (mul_le_mul_of_nonneg_right hC.le (pow_nonneg (Nat.cast_nonneg r) 30))
/-- The first thirtieth-power scale covering N grows at most by a fixed
    factor. The lower cutoff B absorbs all finite exceptional scales. -/
theorem scale_exists (B N : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ 1 ≤ n ∧ N ≤ n^30 ∧
      ((B+1)^30 ≤ N → n^30 ≤ 2^30*N) := by
  have he : ∃ n : ℕ, B ≤ n ∧ 1 ≤ n ∧ N ≤ n^30 := by
    refine ⟨B+N+1, by omega, by omega, ?_⟩
    exact (show N ≤ B+N+1 by omega).trans (le_self_pow₀ (by omega) (by decide))
  let n := Nat.find he
  obtain ⟨hb,hn,hN⟩ := (show B ≤ n ∧ 1 ≤ n ∧ N ≤ n^30 from Nat.find_spec he)
  refine ⟨n,hb,hn,hN,?_⟩
  intro h
  have hbig := (Nat.pow_le_pow_iff_left (by decide : 30 ≠ 0)).mp (h.trans hN)
  by_cases hsmall : n=1
  · have hpos : 1 ≤ N := (Nat.pow_pos (show 0 < B+1 by omega) (n:=30)).trans_le h
    rw [hsmall, one_pow]
    exact hpos.trans (Nat.le_mul_of_pos_left _ (by decide))
  have hprev : (n-1)^30 ≤ N := by
    by_contra! hh
    have hmin : n ≤ n-1 := Nat.find_min' he ⟨by omega,by omega,hh.le⟩
    omega
  calc
    _ ≤ (2*(n-1))^30 := Nat.pow_le_pow_left (by omega) _
    _ = 2^30*(n-1)^30 := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hprev

theorem scale_limit {B C : ℕ} {n f : ℕ → ℕ}
    (hn : ∀ N, 1 ≤ n N) (hN : ∀ N, N ≤ (n N)^30)
    (hbound : ∀ N, (B+1)^30 ≤ N → (n N)^30 ≤ 2^30*N)
    (hf : ∀ N, f N ≤ C*(n N)^29) :
    Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨M,hM⟩ := exists_nat_gt (((C * 2^30 : ℕ) : ℝ) / ε)
  refine ⟨max ((B+1)^30) ((M+1)^30),fun N h => ?_⟩
  have hb := (le_max_left _ _).trans h
  have hm := (le_max_right _ _).trans h
  have hmn := (Nat.pow_le_pow_iff_left (by decide : 30 ≠ 0)).mp (hm.trans (hN N))
  have hp : 0 < (N:ℝ) := Nat.cast_pos.mpr ((Nat.pow_pos (show 0 < B+1 by omega) (n:=30)).trans_le hb)
  have hnp : 0 < (n N:ℝ) := Nat.cast_pos.mpr (hn N)
  have hx : ((C*2^30 : ℕ) : ℝ) < n N * ε :=
    (div_lt_iff₀ he).mp (hM.trans_le (Nat.cast_le.mpr (by omega)))
  have h1 : f N*n N ≤ C*2^30*N := calc
    _ ≤ C*(n N)^29*n N := Nat.mul_le_mul_right _ (hf N)
    _ = C*(n N)^30 := by ring
    _ ≤ C*(2^30*N) := Nat.mul_le_mul_left C (hbound N hb)
    _ = _ := by rw [mul_assoc]
  have h2 : (f N:ℝ)*n N ≤ ((C*2^30 : ℕ):ℝ)*N := by
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    exact Nat.cast_le.mpr h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hp]
  apply lt_of_mul_lt_mul_right _ hnp.le
  calc
    _ ≤ _ := h2
    _ < (n N:ℝ)*ε*N := mul_lt_mul_of_pos_right hx hp
    _ = ε*N*(n N:ℝ) := by ring

private theorem scale_curve (A B : ℤ) {n : ℕ}
    (hne : 4*A^3+27*B^2 ≠ 0)
    (h : 27*(16*|4*A^3+27*B^2|) ≤ (n:ℤ)^30) :
    let u := (12*A.natAbs)^3
    let v := (108*B.natAbs)^2
    u ≤ v+n^30 ∧ v ≤ u+n^30 ∧ (u=v → u ≤ n^30) := by
  let u := (12*A.natAbs)^3
  let v := (108*B.natAbs)^2
  have hu : (u : ℤ) = 1728*|A|^3 := by unfold u; push_cast; ring
  have hv : (v : ℤ) = 11664*B^2 := by
    unfold v; push_cast; rw [mul_pow,sq_abs]; ring
  have hcast : (u:ℤ) ≤ v+(n:ℤ)^30 ∧ (v:ℤ) ≤ u+(n:ℤ)^30 ∧
      ((u:ℤ)=(v:ℤ) → (u:ℤ) ≤ (n:ℤ)^30) := by
    rcases le_or_gt 0 A with ha|ha
    · rw [abs_of_nonneg ha] at hu
      have e : (u:ℤ)+v = 27*(16*(4*A^3+27*B^2)) := by rw [hu,hv]; ring
      rw [abs_of_nonneg (by positivity : 0 ≤ 4*A^3+27*B^2)] at h
      omega
    · rw [abs_of_neg ha] at hu
      have e : (v:ℤ)-u = 27*(16*(4*A^3+27*B^2)) := by rw [hu,hv]; ring
      have e₁ := le_abs_self (4*A^3+27*B^2)
      have e₂ := neg_le_abs (4*A^3+27*B^2)
      omega
  exact_mod_cast hcast

private theorem signed_injection {A B : ℤ} (he : A.natAbs=B.natAbs)
    (hs : decide (0 ≤ A) = decide (0 ≤ B)) : A = B := by
  have : (0 ≤ A ↔ 0 ≤ B) := by simpa using hs
  rcases Int.natAbs_eq_natAbs_iff.mp he with h|h <;> omega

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

/-- Count near misses of the square-cube equation at scale n^30.
Include the small exact solutions as well, for positive model coefficients. -/
def H3 : Prop :=
  ∀ K : ℕ, (∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b →
    (a+b)^29 ≤ K * (∏ p ∈ (a*b*(a+b)).primeFactors, p)^30) →
    ∃ D : ℕ, ∀ n : ℕ, 1 ≤ n → K ≤ n →
      ∃ F : Finset (ℕ × ℕ), F.card ≤ D*n^29 ∧
        ∀ x y : ℕ, x^3 ≤ y^2+n^30 → y^2 ≤ x^3+n^30 →
        (x^3 = y^2 → x^3 ≤ n^30) → (x^3,y^2) ∈ F

/-- The estimate does not require model minimality. -/
theorem all_models (hc : H1) (ht : H2) (hp : H3) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, {p : ℤ × ℤ | 4*p.1^3+27*p.2^2 ≠ 0 ∧
      ((16*|4*p.1^3+27*p.2^2| : ℤ) : ℝ) ≤ X}.encard ≤ ⌊ε*X⌋₊ := by
  obtain ⟨K,_,hK⟩ := sharper_integral_bound (ht hc)
  obtain ⟨D,hD⟩ := hp K (fun a b ha hb hab => hK a b _ ha hb hab rfl)
  choose n hn h1 hnN hs using scale_exists K
  have hz := scale_limit (B:=K) (C:=D*4) (n:=n)
    (f:=fun m => D*(n m)^29*4) h1 hnN hs (fun m => le_of_eq (by ring))
  have hlim : Tendsto (fun X : ℝ => ⌊27*X⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<27))
  filter_upwards [eventually_ge_atTop (1:ℝ),hlim.eventually
    (hz.eventually (gt_mem_nhds (show (0:ℝ)<ε/27 by positivity)))] with X hX hx
  let m := ⌊27*X⌋₊
  have hm : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hb : D*(n m)^29*4 ≤ ⌊ε*X⌋₊ := by
    apply Nat.le_floor
    calc
      _ ≤ (ε/27)*(m:ℝ) := (div_le_iff₀ hm').mp (le_of_lt hx)
      _ ≤ (ε/27)*(27*X) := mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by positivity)
      _ = _ := by ring
  obtain ⟨F,hf,hcov⟩ := hD (n m) (h1 m) (hn m)
  let T := F ×ˢ (Finset.univ : Finset (Bool × Bool))
  let φ := fun p : ℤ × ℤ => (((12*p.1.natAbs)^3,(108*p.2.natAbs)^2),
    decide (0 ≤ p.1),decide (0 ≤ p.2))
  refine (Set.encard_le_encard_of_injOn (t:=(↑T : Set _)) (f:=φ) ?_ ?_).trans ?_
  · rintro ⟨A,B⟩ ⟨hzero,hsize⟩
    change ((16*|4*A^3+27*B^2| : ℤ) : ℝ) ≤ X at hsize
    let z := 27*(16*|4*A^3+27*B^2|)
    have hz' : 0 ≤ z := by unfold z; positivity
    have hzz : z.toNat ≤ m := by
      apply Nat.le_floor
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hz']
      unfold z
      rw [Int.cast_mul,Int.cast_ofNat]
      exact mul_le_mul_of_nonneg_left hsize (by norm_num)
    have hbound : z ≤ (n m : ℤ)^30 := by
      have ht' : z.toNat ≤ (n m)^30 := hzz.trans (hnN m)
      have hv : (z.toNat:ℤ) ≤ (n m:ℤ)^30 := by exact_mod_cast ht'
      rwa [Int.toNat_of_nonneg hz'] at hv
    obtain ⟨hA,hB,heq⟩ := scale_curve A B hzero hbound
    exact Finset.mem_product.mpr ⟨hcov _ _ hA hB heq,Finset.mem_univ _⟩
  · rintro ⟨A,B⟩ _ ⟨C,D'⟩ _ h
    simp only [φ,Prod.mk.injEq] at h
    refine Prod.ext (signed_injection ?_ h.2.1) (signed_injection ?_ h.2.2)
    · exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12)
        (Nat.pow_left_injective (by decide : 3 ≠ 0) h.1.1)
    · exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 108)
        (Nat.pow_left_injective (by decide : 2 ≠ 0) h.1.2)
  · rw [Set.encard_coe_eq_coe_finsetCard, ENat.natCast_le_natCast]
    have heq : T.card = F.card * 4 := by simp [T,Finset.card_product]
    rw [heq]
    exact (Nat.mul_le_mul_right _ hf).trans hb

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_334975.main := by
  intro hc ht hp ε he
  filter_upwards [all_models hc ht hp ε he] with X hX
  refine le_trans (Set.encard_mono ?_) hX
  rintro ⟨A,B⟩ ⟨hz,_,hb⟩
  exact ⟨hz,hb⟩

end OMA.R_mo_334975_R2
