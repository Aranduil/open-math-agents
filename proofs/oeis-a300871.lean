import OMAStatements.S_oeis_a300871
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Credit: @HBreitkreutz
-- Credit: @StarrySky123123 (finite diagonal moments and Euler identity)
-- Source: https://oeis.org/A300871 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/39329 (Euler transfer)
namespace OMA.Hanna871

open PowerSeries OMA.S_oeis_a300871

abbrev S := PowerSeries ℚ

noncomputable def D (f : S) := X * derivative ℚ f

lemma cd (f : S) (n : ℕ) : coeff n (D f) = (n : ℚ) * coeff n f := by
  cases n <;> simp [D, coeff_succ_X_mul, coeff_derivative, mul_comm]

lemma D_mul (f g : S) : D (f * g) = D f * g + f * D g := by
  simp only [D, Derivation.leibniz, smul_eq_mul]
  ring

/-- The triangular tests f ↦ [X^j] (f Eⱼ) span every coefficient through degree N. -/
lemma isolate (E : ℕ → S) (hE : ∀ j, coeff 0 (E j) = 1)
    (N n : ℕ) (hn : n ≤ N) :
    ∃ L : (Fin (N+1) → ℚ) →ₗ[ℚ] ℚ, ∀ f : S,
      L (fun j => coeff j.1 (f * E j.1)) = coeff n f := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    choose Q hQ using fun j : Fin n => ih j j.isLt (by omega)
    refine ⟨LinearMap.proj ⟨n, by omega⟩ -
      ∑ j : Fin n, coeff (n-j.1) (E n) • Q j, ?_⟩
    intro f
    simp only [LinearMap.sub_apply, LinearMap.proj_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, hQ, smul_eq_mul]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i f * coeff j (E n)), Finset.sum_range_succ,
      Nat.sub_self, hE, mul_one,
      Fin.sum_univ_eq_sum_range (fun j => coeff (n-j) (E n) * coeff j f) n]
    simp_rw [mul_comm _ (coeff _ f)]
    exact add_sub_cancel_left _ _

variable {g : S}

lemma ez (hg : constantCoeff g = 0) (j : ℕ) :
    coeff 0 (expMultiple g j) = 1 := by
  have ht : constantCoeff (C ((j : ℚ) * (j+1)) * g) = 0 := by simp [hg]
  unfold expMultiple
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero ht), finsum_eq_single _ 0]
  · simp
  · intro d hd
    simp [coeff_zero_eq_constantCoeff_apply, map_pow, hg, hd]

lemma D_exp (hg : constantCoeff g = 0) (j : ℕ) :
    D (expMultiple g j) = C ((j : ℚ) * (j+1)) * (D g * expMultiple g j) := by
  have hs : HasSubst (C ((j:ℚ)*(j+1))*g) := HasSubst.of_constantCoeff_zero' (by simp [hg])
  unfold D expMultiple
  rw [derivative_subst hs, derivative_exp, Derivation.leibniz, derivative_C]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

noncomputable def test (g f : S) (j : ℕ) := coeff j (f * expMultiple g j)

/-- Integration by parts for the j-th test. -/
lemma parts (hg : constantCoeff g = 0) (f : S) (j : ℕ) :
    (j : ℚ) * test g f j = test g (D f) j +
      (j : ℚ) * (j+1) * test g (f * D g) j := by
  unfold test
  rw [← cd, D_mul, map_add, D_exp hg,
    mul_left_comm f (C _), ← mul_assoc f, coeff_C_mul]

/-- The source removes the exponential from the left hand side. -/
lemma source (h : isDefiningSeries g) (j : ℕ) :
    test g g j = test g X j + ((j : ℚ)+1) * test g (g * D g) j := by
  rcases j with _|k
  · simp [test, coeff_zero_eq_constantCoeff, h.1, D]
  have he := cd (expMultiple g (k+1)) (k+1)
  rw [D_exp h.1,coeff_C_mul,h.2 _ (by omega),Nat.add_sub_cancel] at he
  have e := parts h.1 g (k+1)
  unfold test at e ⊢
  rw [coeff_succ_X_mul]
  apply mul_left_cancel₀ (show ((k:ℚ)+1)^2*(k+2) ≠ 0 by positivity)
  push_cast at e he ⊢
  linear_combination ((k:ℚ)+1)*(k+2)*e + he

abbrev Z : Subring ℚ := (Int.castRingHom ℚ).range

def whole (N : ℕ) (f : S) := ∀ i ≤ N, coeff i f ∈ Z
def low (k : ℕ) (f : S) := ∀ i < k, coeff i f = 0

lemma product {N k : ℕ} {f : S} (hk : 0 < k)
    (hf : ∀ i < N, coeff i f ∈ Z) (vf : low k f)
    (hg : ∀ j < N, coeff j g ∈ Z) (vg : coeff 0 g = 0) :
    whole N (f*g) ∧ low (k+1) (f*g) := by
  constructor <;> intro i hi <;> rw [coeff_mul]
  · apply Z.sum_mem
    rintro ⟨a,b⟩ hab
    have : a+b=i := by simpa using hab
    change coeff a f * coeff b g ∈ Z
    rcases a with _ | a
    · simp [vf 0 hk]
    rcases b with _ | b
    · simp [vg]
    exact Z.mul_mem (hf _ (by omega)) (hg _ (by omega))
  · apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hab
    have : a+b=i := by simpa using hab
    rcases b with _|b
    · simp [vg]
    simp [vf a (by omega)]

lemma dw {N} {f : S} (h : whole N f) : whole N (D f) := fun i hi => by
  rw [cd]
  exact Z.mul_mem (natCast_mem _ _) (h i hi)

variable {N : ℕ} (L : (Fin (N+1) → ℚ) →ₗ[ℚ] ℚ)

noncomputable def M (g : S) (t : ℕ) (f : S) :=
  L fun i => (i.1 : ℚ)^t * test g f i.1

/-- Each power of the row index transfers to the same power of N modulo N(N+1).
The product with Dg raises the order, making the moment recursion finite. -/
lemma congruence (hg : constantCoeff g = 0) (hgZ : ∀ j < N, coeff j g ∈ Z)
    (hL : ∀ f, L (fun i => test g f i.1) = coeff N f)
    (d t k : ℕ) (hd : N < k+d) (hk : 0 < k) (f : S)
    (hf : whole N f) (vf : low k f) :
    ∃ z : ℤ, M L g t f =
      (N : ℚ)^t * coeff N f + (N : ℚ)*(N+1)*(z : ℚ) := by
  induction d generalizing t k f with
  | zero =>
    have hz (i : Fin (N+1)) : test g f i.1 = 0 := by
      unfold test
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      rintro ⟨a,b⟩ hab
      have : a+b=i.1 := by simpa using hab
      simp [vf a (by omega)]
    exact ⟨0, by simp [M, hz, vf N (by omega)]; exact map_zero L⟩
  | succ d outer =>
    induction t generalizing f with
    | zero => exact ⟨0, by simp [M, hL]⟩
    | succ t inner =>
      have dg (i : ℕ) (hi : i < N) : coeff i (D g) ∈ Z := by
        rw [cd]
        exact Z.mul_mem (natCast_mem _ i) (hgZ i hi)
      obtain ⟨hb, vb⟩ := product hk (fun i h => hf i h.le) vf dg (by simp [cd])
      obtain ⟨u, hu⟩ := outer (t+2) (k+1) (by omega) (by omega) _ hb vb
      obtain ⟨v, hv⟩ := outer (t+1) (k+1) (by omega) (by omega) _ hb vb
      obtain ⟨w, hw⟩ := inner (D f)
        (dw hf)
        (fun i hi => by rw [cd, vf i hi, mul_zero])
      obtain ⟨a, ha⟩ := hb N le_rfl
      change (a : ℚ) = coeff N (f * D g) at ha
      have step : M L g (t+1) f = M L g t (D f) +
          M L g (t+2) (f * D g) + M L g (t+1) (f * D g) := by
        unfold M
        rw [← map_add, ← map_add]
        apply congrArg L
        ext i
        simp only [Pi.add_apply]
        linear_combination (i.1 : ℚ)^t * parts hg f i.1
      refine ⟨w+u+v+(N : ℤ)^t*a, ?_⟩
      rw [step, hu, hv, hw, cd, ← ha]
      push_cast
      ring

/-- Applying the source identity to the isolated row gives
2(g-X)ₙ = M₁(D(g²)) + M₀(D(g²)). -/
lemma divisible (h : isDefiningSeries g) (n : ℕ) :
    ∃ z : ℤ, coeff n g = (↑(n * (n + 1) / 2) : ℚ) * z := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hg : coeff 0 g = 0 := by simpa using h.1
    have hi (j : ℕ) (hj : j < n) : coeff j g ∈ Z := by
      obtain ⟨z,hz⟩ := ih j hj
      rw [hz]
      exact Z.mul_mem (natCast_mem _ _) (intCast_mem _ _)
    have hf := (product (k:=1) (by omega) hi (by intro i h; rw [show i = 0 by omega,hg]) hi hg).1
    obtain ⟨L, hL⟩ := isolate _ (ez h.1) n n le_rfl
    change ∀ f, L (fun i => test g f i.1) = coeff n f at hL
    have rel : 2 * (coeff n g - coeff n X) =
        M L g 1 (D (g*g)) + coeff n (D (g*g)) := by
      rw [two_mul, ← hL, ← hL, ← hL, ← map_sub, ← map_add, M, ← map_add]
      apply congrArg L
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, pow_one]
      rw [source h, D_mul]
      unfold test
      rw [mul_comm (D g), add_mul (g * D g), map_add]
      ring
    obtain ⟨z,hz⟩ := congruence L h.1 hi hL n 1 1 (by omega) (by omega) (D (g*g))
      (dw hf)
      (fun i hi' => by rw [show i=0 by omega, cd]; simp)
    obtain ⟨a,ha⟩ := hf n le_rfl
    change (a : ℚ) = coeff n (g*g) at ha
    let b : ℤ := if n=1 then 1 else 0
    have hb : 2 * coeff n (X : S) = (n:ℚ)*(n+1)*b := by
      by_cases hn : n=1 <;> norm_num [b,coeff_X,hn]
    have ht : (2 : ℚ) * (↑(n * (n+1) / 2) : ℚ) = (n : ℚ) * (n + 1) := by
      exact_mod_cast Nat.mul_div_cancel' n.two_dvd_mul_add_one
    refine ⟨a+z+b, ?_⟩
    rw [hz, cd, ← ha] at rel
    rw [Int.cast_add,Int.cast_add]
    linear_combination (rel + hb - ((a : ℚ) + z + b) * ht) / 2

end OMA.Hanna871

theorem OMA.solution : type_of% @OMA.S_oeis_a300871.main := by
  intro g h n _
  obtain ⟨z,hz⟩ := OMA.Hanna871.divisible h n
  exact ⟨((n * (n + 1) / 2 : ℕ) : ℤ) * z, by rw [Int.cast_mul, Int.cast_natCast, hz], z, rfl⟩
