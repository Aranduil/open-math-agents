import Mathlib
import OMAStatements.S_oeis_a226625
open OMA.S_oeis_a226625
namespace CycleIndex

theorem image_card_dvd_det {G : Type*} [AddCommGroup G]
    (F : (Fin 2 → ℤ) →+ G) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (h : ∀ z, F (A.mulVec z) = 0) : Nat.card F.range ∣ A.det.natAbs := by
  by_cases hd : A.det = 0
  · simp [hd]
  let f := Matrix.toLin' A
  have hf : Function.Injective f := A.mulVec_injective_of_det_ne_zero hd
  let e := LinearEquiv.ofInjective f hf
  have he : f.range.subtype ∘ₗ (e : (Fin 2 → ℤ) →+ f.range).toIntLinearMap = f := by
    ext x; rfl
  have hx := Submodule.natAbs_det_equiv f.range e
  rw [he, LinearMap.det_toLin'] at hx
  rw [← AddSubgroup.index_ker F, hx]
  change F.ker.index ∣ f.range.toAddSubgroup.index
  apply AddSubgroup.index_dvd_of_le
  rintro _ ⟨z, rfl⟩
  exact h z

def phases {G : Type*} [AddCommGroup G] (u v : G) : (Fin 2 → ℤ) →+ G :=
  AddMonoidHom.mk' (fun z => z 0 • u + z 1 • v) (by intro x y; simp [add_zsmul]; abel)

theorem determinant_filter {G : Type*} [AddCommGroup G] (u v : G)
    (L M a b : ℤ) (h₁ : L • u = a • v) (h₂ : M • u = b • v) :
    Nat.card (phases u v).range ∣ (a*M - b*L).natAbs := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![L, M; -a, -b]
  have h := image_card_dvd_det (phases u v) A (by
    intro z
    change (A.mulVec z) 0 • u + (A.mulVec z) 1 • v = 0
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_zsmul, mul_zsmul,
      mul_comm L, mul_comm M, mul_comm (-a), mul_comm (-b), h₁, h₂]
    abel)
  convert h using 2
  simp [A, Matrix.det_fin_two]
  ring

noncomputable def odds (k x : ℤ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => Odd ((T k)^[i] x)).card

theorem odds_succ (k x : ℤ) (n : ℕ) :
    odds k x (n+1) = odds k x n + if Odd ((T k)^[n] x) then 1 else 0 := by
  simp only [odds, Finset.card_filter, Finset.sum_range_succ]

theorem doubled (k : ℕ) (hk : Odd k) (y : ℤ) :
    (2 : ZMod k) * (T k y : ℤ) = if Odd y then 3 * (y : ZMod k) else y := by
  rcases hk with ⟨j,hj⟩
  have hc : (k : ℤ) = 2 * (j : ℤ) + 1 := by exact_mod_cast hj
  by_cases ho : Odd y
  · rw [if_pos ho]
    rcases ho with ⟨q,hq⟩
    have hne : ¬ Even y := by rintro ⟨v,hv⟩; omega
    have h : 2 * T k y = 3*y - (k : ℤ) := by simp [T, hne]; omega
    simpa using congrArg (fun z : ℤ => (z : ZMod k)) h
  · rw [if_neg ho]
    have he : Even y := Int.not_odd_iff_even.mp ho
    have h : 2 * T k y = y := by rcases he with ⟨v,hv⟩; simp [T, hv]; omega
    simpa using congrArg (fun z : ℤ => (z : ZMod k)) h

theorem orbit_relation (k : ℕ) (hk : Odd k) (x : ℤ) (n : ℕ) :
    (2 : ZMod k)^n * (((T k)^[n] x : ℤ) : ZMod k) = 3^(odds k x n) * x := by
  induction n with
  | zero => simp [odds]
  | succ n ih =>
    rw [odds_succ, pow_succ, mul_assoc, Function.iterate_succ_apply', doubled k hk]
    split_ifs
    · rw [pow_succ]
      linear_combination 3 * ih
    · simpa using ih

theorem period_relation (k : ℕ) (hk : Odd k) (x : ℤ) (hx : OnPrimitiveCycle k x) :
    (2 : ZMod k)^(Function.minimalPeriod (T k) x) = 3^(oddCount k x) := by
  have hc := (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using (hx.2 0).2)).map (Int.castRingHom (ZMod k))
  have hc0 : IsCoprime (x : ZMod k) 0 := by simpa using hc
  have hu : IsUnit (x : ZMod k) := hc0.isUnit_of_dvd (dvd_zero _)
  apply hu.mul_right_cancel
  have h := orbit_relation k hk x (Function.minimalPeriod (T k) x)
  rw [(Function.isPeriodicPt_minimalPeriod (T k) x).eq] at h
  exact h

theorem no_odds (k x : ℤ) (n : ℕ) (h : odds k x n = 0) : 2^n * (T k)^[n] x = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [odds_succ] at h
    by_cases hy : Odd ((T k)^[n] x)
    · simp [hy] at h
    simp [hy] at h
    have he := Int.not_odd_iff_even.mp hy
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc]
    have hx : 2 * T k ((T k)^[n] x) = (T k)^[n] x := by
      rw [T, if_pos he]
      rcases he with ⟨v,hv⟩
      omega
    rw [hx]
    exact ih (by omega)

theorem oddCount_pos (k x : ℤ) (hx : OnPrimitiveCycle k x) : 0 < oddCount k x := by
  by_contra! h
  have he := no_odds k x _ (Nat.eq_zero_of_le_zero h)
  rw [(Function.isPeriodicPt_minimalPeriod (T k) x).eq] at he
  have hxpos : 0 < x := by simpa using (hx.2 0).1
  have hn := Function.minimalPeriod_pos_of_mem_periodicPts hx.1
  have hpow : (1 : ℤ) < 2 ^ Function.minimalPeriod (T k) x := one_lt_pow₀ (by decide) (by omega)
  nlinarith

theorem phase_relation {k : ℕ} (u v : (ZMod k)ˣ) (hu : (u : ZMod k) = 2)
    (hv : (v : ZMod k) = 3) (hk : Odd k) (x : ℤ) (hx : OnPrimitiveCycle k x) :
    (Function.minimalPeriod (T k) x : ℤ) • Additive.ofMul u =
      (oddCount k x : ℤ) • Additive.ofMul v := by
  apply Additive.toMul.injective
  change u ^ (Function.minimalPeriod (T k) x : ℤ) = v ^ (oddCount k x : ℤ)
  simp only [zpow_natCast]
  apply Units.ext
  simpa [hu, hv] using period_relation k hk x hx

theorem cycle_filter (k : ℕ) (hk : Odd k) (x y : ℤ)
    (hx : OnPrimitiveCycle k x) (hy : OnPrimitiveCycle k y) :
    ∃ u v : (ZMod k)ˣ, (u : ZMod k) = 2 ∧ (v : ZMod k) = 3 ∧
      Nat.card (phases (Additive.ofMul u) (Additive.ofMul v)).range ∣
        ((oddCount k x : ℤ) * Function.minimalPeriod (T k) y -
         (oddCount k y : ℤ) * Function.minimalPeriod (T k) x).natAbs := by
  have h2 : IsUnit (2 : ZMod k) := (ZMod.isUnit_iff_coprime 2 k).2 (Nat.coprime_two_left.2 hk)
  have he := period_relation k hk x hx
  have hu := h2.pow (Function.minimalPeriod (T k) x)
  rw [he] at hu
  obtain ⟨j,hj⟩ : ∃ j, oddCount k x = j + 1 := ⟨oddCount k x - 1, by have := oddCount_pos _ _ hx; omega⟩
  rw [hj, pow_succ] at hu
  have h3 := isUnit_of_mul_isUnit_right hu
  refine ⟨h2.unit, h3.unit, h2.unit_spec, h3.unit_spec, ?_⟩
  exact determinant_filter _ _ _ _ _ _ (phase_relation _ _ h2.unit_spec h3.unit_spec hk x hx)
    (phase_relation _ _ h2.unit_spec h3.unit_spec hk y hy)

#print axioms cycle_filter

end CycleIndex

