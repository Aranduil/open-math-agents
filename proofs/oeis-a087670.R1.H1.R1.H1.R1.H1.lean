import OMAReductions.R_oeis_a087670_R1_H1_R1_H1_R1
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith


namespace OMA.A087670

/-- Numerator evolution when a fixed denominator is retained. -/
def step (p u : ℕ) : ℕ := u * (u / p)

/-- None of the first `k+1` numerators is divisible by the denominator. -/
def Alive (p : ℕ) : ℕ → ℕ → Prop
  | 0, u => u % p ≠ 0
  | k + 1, u => u % p ≠ 0 ∧ Alive p k (step p u)

instance aliveDecidable (p k u : ℕ) : Decidable (Alive p k u) := by
  induction k generalizing u with
  | zero => unfold Alive; infer_instance
  | succ k ih =>
    change Decidable (u % p ≠ 0 ∧ Alive p k (step p u))
    exact instDecidableAnd

theorem step_modEq {p k a b : ℕ} (h : a ≡ b [MOD p ^ (k + 1)]) :
    step p a ≡ step p b [MOD p ^ k] := by
  have ha := h.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ k))
  have hdiv : a / p ≡ b / p [MOD p ^ k] := by
    change a % (p ^ (k + 1)) = b % (p ^ (k + 1)) at h
    rw [pow_succ] at h
    have h' := congrArg (· / p) h
    change (a / p) % (p ^ k) = (b / p) % (p ^ k)
    simpa only [Nat.mod_mul_left_div_self] using h'
  exact ha.mul hdiv

theorem alive_modEq {p k a b : ℕ} (h : a ≡ b [MOD p ^ (k + 1)]) : Alive p k a ↔ Alive p k b := by
  induction k generalizing a b with
  | zero =>
    change a % p ≠ 0 ↔ b % p ≠ 0
    change a % (p ^ (0 + 1)) = b % (p ^ (0 + 1)) at h
    have he : a % p = b % p := by simpa only [Nat.zero_add, pow_one] using h
    rw [he]
  | succ k ih =>
    have he := h.of_dvd (show p ∣ p ^ (k + 1 + 1) from dvd_pow_self p (by omega))
    change a % p = b % p at he
    change (a % p ≠ 0 ∧ Alive p k (step p a)) ↔ (b % p ≠ 0 ∧ Alive p k (step p b))
    rw [he, ih (step_modEq h)]

theorem alive_mod (p k u : ℕ) : Alive p k (u % p ^ (k + 1)) ↔ Alive p k u := by
  apply alive_modEq
  exact Nat.mod_mod _ _

theorem alive_iff_iterates (p k u : ℕ) : Alive p k u ↔ ∀ i ≤ k, ¬p ∣ (step p)^[i] u := by
  induction k generalizing u with
  | zero =>
    simp only [Alive, Nat.le_zero, forall_eq, Function.iterate_zero_apply, Nat.dvd_iff_mod_eq_zero]
  | succ k ih =>
    change (u % p ≠ 0 ∧ Alive p k (step p u)) ↔ _
    have hmod : u % p ≠ 0 ↔ ¬p ∣ u := not_congr Nat.dvd_iff_mod_eq_zero.symm
    rw [ih, hmod]
    constructor
    · rintro ⟨h0, hs⟩ (i | i) hi
      · exact h0
      · rw [Function.iterate_succ_apply]
        exact hs i (by omega)
    · intro h
      refine ⟨h 0 (Nat.zero_le _), fun i hi => ?_⟩
      simpa only [Function.iterate_succ_apply] using h (i + 1) (by omega)

end OMA.A087670

namespace OMA.A087670

private def branch (p k : ℕ) (hp : p.Prime) (r : Fin p) (q : Fin (p^k)) : Fin (p^k) :=
  ⟨((r.val + p*q.val)*q.val) % p^k, Nat.mod_lt _ (pow_pos hp.pos _)⟩

private theorem branch_injective (p k : ℕ) (hp : p.Prime) (r : Fin p)
    (hr : r.val ≠ 0) : Function.Injective (branch p k hp r) := by
  intro a b hab
  have hmod : (r.val+p*a.val)*a.val ≡ (r.val+p*b.val)*b.val [MOD p^k] :=
    congrArg Fin.val hab
  let c := r.val + p*(a.val+b.val)
  have hc : ¬ p ∣ c := by
    rw [Nat.dvd_iff_mod_eq_zero]
    simpa [c, Nat.mod_eq_of_lt r.isLt] using hr
  have hcop := (hp.coprime_iff_not_dvd.mpr hc).pow_left k
  have hfactor : c*a.val ≡ c*b.val [MOD p^k] := by
    rw [show c*a.val = (r.val+p*a.val)*a.val + p*a.val*b.val by dsimp [c]; ring,
      show c*b.val = (r.val+p*b.val)*b.val + p*a.val*b.val by dsimp [c]; ring]
    exact hmod.add_right _
  exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hcop hfactor).eq_of_lt_of_lt a.isLt b.isLt)

/-- The quadratic branch with nonzero residue is a permutation modulo every power of the prime. -/
noncomputable def branchEquiv (p k : ℕ) (hp : p.Prime) (r : Fin p) (hr : r.val ≠ 0) :
    Fin (p^k) ≃ Fin (p^k) :=
  Equiv.ofBijective (branch p k hp r)
    ⟨branch_injective p k hp r hr, Finite.surjective_of_injective (branch_injective p k hp r hr)⟩

@[simp] theorem branchEquiv_apply_val (p k : ℕ) (hp : p.Prime) (r : Fin p)
    (hr : r.val ≠ 0) (q : Fin (p^k)) :
    (branchEquiv p k hp r hr q).val = ((r.val + p*q.val)*q.val) % p^k := rfl

end OMA.A087670

namespace OMA.A087670

private abbrev NonzeroDigit (p : ℕ) := {r : Fin p // r.val ≠ 0}

private abbrev Survivors (p k : ℕ) := {x : Fin (p ^ (k + 1)) // Alive p k x.val}

private def merge (p k : ℕ) : Fin (p ^ k) × Fin p ≃ Fin (p ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ p k).symm)

private theorem alive_merge {p : ℕ} (hp : 0 < p) (k : ℕ) (q : Fin (p ^ (k + 1))) (r : Fin p) :
    Alive p (k + 1) (merge p (k + 1) (q, r)).val ↔
      r.val ≠ 0 ∧ Alive p k (((r.val + p * q.val) * q.val) % p ^ (k + 1)) := by
  change ((r.val + p*q.val) % p ≠ 0 ∧ Alive p k (step p (r.val + p*q.val))) ↔ _
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt, step, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt r.isLt, zero_add, alive_mod]

private noncomputable def successorEquiv {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Survivors p (k + 1) ≃ NonzeroDigit p × Survivors p k where
  toFun u := by
    let b := (merge p (k + 1)).symm u.val
    have hb : merge p (k + 1) (b.1, b.2) = u.val := by
      rw [Prod.eta]
      exact (merge p (k + 1)).apply_symm_apply u.val
    have h := (alive_merge hp.pos k b.1 b.2).1 (by rw [hb]; exact u.property)
    refine (⟨b.2, h.1⟩, ⟨branchEquiv p (k + 1) hp b.2 h.1 b.1, ?_⟩)
    rw [branchEquiv_apply_val]
    exact h.2
  invFun v := by
    let q := (branchEquiv p (k + 1) hp v.1.val v.1.property).symm v.2.val
    refine ⟨merge p (k + 1) (q, v.1.val), (alive_merge hp.pos k q v.1.val).2 ⟨v.1.property, ?_⟩⟩
    have hq := (branchEquiv p (k + 1) hp v.1.val v.1.property).apply_symm_apply v.2.val
    rw [← branchEquiv_apply_val p (k + 1) hp v.1.val v.1.property q, hq]
    exact v.2.property
  left_inv u := by
    apply Subtype.ext
    simp only [Equiv.symm_apply_apply, Prod.eta, Equiv.apply_symm_apply]
  right_inv v := by
    apply Prod.ext <;> apply Subtype.ext <;> simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

private theorem digit_card {p : ℕ} (hp : 0 < p) : Nat.card (NonzeroDigit p) = p - 1 := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q + 1 := ⟨p - 1, by omega⟩
  let e : Fin q ≃ NonzeroDigit (q + 1) :=
    { toFun := fun i => ⟨i.succ, by simp⟩
      invFun := fun r => ⟨r.val.val - 1, by have := r.val.isLt; have := r.property; omega⟩
      left_inv := fun i => Fin.ext (by simp)
      right_inv := fun r => Subtype.ext (Fin.ext (by have := r.property; change r.val.val - 1 + 1 = r.val.val; omega)) }
  rw [← Nat.card_congr e, Nat.card_fin, Nat.add_sub_cancel]

/-- Exactly `(p-1)^(k+1)` classes modulo `p^(k+1)` retain denominator `p`
through the first `k` updates. -/
theorem survivor_card {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card {u : Fin (p ^ (k + 1)) // Alive p k u.val} = (p - 1) ^ (k + 1) := by
  induction k with
  | zero =>
    let e := (finCongr (pow_one p)).subtypeEquiv (p := fun u => Alive p 0 u.val)
      (q := fun u => u.val ≠ 0) (fun u => by
      change u.val % p ≠ 0 ↔ u.val ≠ 0
      have hu : u.val < p := u.isLt.trans_le (le_of_eq (pow_one p))
      rw [Nat.mod_eq_of_lt hu])
    exact (Nat.card_congr e).trans (by rw [digit_card hp.pos, pow_one])
  | succ k ih =>
    rw [Nat.card_congr (successorEquiv hp k), Nat.card_prod, digit_card hp.pos, ih]
    exact (pow_succ' _ _).symm

end OMA.A087670

namespace OMA.A087670

private theorem previous_card {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card {u : Fin (p ^ (k + 1 + 1)) // Alive p k u.val} = p * (p - 1) ^ (k + 1) := by
  let e : Fin p × Fin (p ^ (k + 1)) ≃ Fin (p ^ (k + 1 + 1)) :=
    finProdFinEquiv.trans (finCongr (pow_succ' p (k + 1)).symm)
  have hr (q : Fin p × Fin (p ^ (k + 1))) : (e q).val ≡ q.2.val [MOD p ^ (k + 1)] := by
    change (q.2.val + p ^ (k + 1) * q.1.val) % p ^ (k + 1) = q.2.val % p ^ (k + 1)
    rw [Nat.add_mul_mod_self_left]
  let e' := e.subtypeEquiv (p := fun q => Alive p k q.2.val) (q := fun w => Alive p k w.val)
    fun q => (alive_modEq (hr q)).symm
  let e'' : {q : Fin p × Fin (p ^ (k + 1)) // Alive p k q.2.val} ≃
      Fin p × {u : Fin (p ^ (k + 1)) // Alive p k u.val} :=
    { toFun := fun q => (q.val.1, ⟨q.val.2, q.property⟩)
      invFun := fun q => ⟨(q.1, q.2.val), q.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e', Nat.card_congr e'', Nat.card_prod, Nat.card_fin, survivor_card hp]

private theorem nested_card {α : Type*} [Finite α] (P Q : α → Prop)
    (h : ∀ a, Q a → P a) :
    Nat.card {a // Q a} + Nat.card {a // P a ∧ ¬ Q a} = Nat.card {a // P a} := by
  classical
  let S : Set {a // P a} := {a | Q a.val}
  letI : DecidablePred S := Classical.decPred S
  have e1 : S ≃ ({a // Q a} : Type _) := Equiv.subtypeSubtypeEquivSubtype fun {a} => h a
  have e2 : (Sᶜ : Set {a // P a}) ≃ ({a // P a ∧ ¬ Q a} : Type _) :=
    Equiv.subtypeSubtypeEquivSubtypeInter P (fun a => ¬ Q a)
  rw [← Nat.card_congr e1, ← Nat.card_congr e2, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl S)

/-- Exactly `(p-1)^k` residue classes modulo `p^(k+1)` become divisible by `p`
for the first time at the `k`-th update. -/
theorem first_hit_card {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card {u : Fin (p ^ (k + 1)) //
      (∀ i < k, ¬p ∣ (step p)^[i] u.val) ∧ p ∣ (step p)^[k] u.val} = (p - 1) ^ k := by
  cases k with
  | zero =>
    letI : NeZero p := ⟨hp.ne_zero⟩
    let e := (finCongr (pow_one p)).subtypeEquiv
      (p := fun (u : Fin (p ^ (0 + 1))) => (∀ i < 0, ¬p ∣ (step p)^[i] u.val) ∧ p ∣ (step p)^[0] u.val)
      (q := fun u => u = (0 : Fin p)) (fun u => by
        change ((∀ i < 0, ¬p ∣ (step p)^[i] u.val) ∧ p ∣ u.val) ↔ _
        have hu : u.val < p := u.isLt.trans_le (le_of_eq (pow_one p))
        simp only [Nat.not_lt_zero, false_implies, implies_true, true_and, Nat.dvd_iff_mod_eq_zero,
          Nat.mod_eq_of_lt hu, Fin.ext_iff, Fin.val_zero]
        rfl)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_eq, pow_zero]
  | succ k =>
    let X := Fin (p ^ (k + 1 + 1))
    let P (u : X) := Alive p k u.val
    let Q (u : X) := Alive p (k + 1) u.val
    have hPQ (u : X) : Q u → P u := by
      intro h
      exact (alive_iff_iterates p k u.val).2
        (fun i hi => (alive_iff_iterates p (k + 1) u.val).1 h i (by omega))
    have hpred (u : X) :
        ((∀ i < k + 1, ¬p ∣ (step p)^[i] u.val) ∧ p ∣ (step p)^[k + 1] u.val) ↔
          P u ∧ ¬ Q u := by
      constructor
      · rintro ⟨pa, hd⟩
        exact ⟨(alive_iff_iterates _ _ _).2 (fun i hi => pa i (by omega)),
          fun h => (alive_iff_iterates _ _ _).1 h (k + 1) le_rfl hd⟩
      · rintro ⟨pa, nq⟩
        have a := (alive_iff_iterates _ _ _).1 pa
        refine ⟨fun i hi => a i (by omega), ?_⟩
        by_contra hn
        apply nq
        exact (alive_iff_iterates _ _ _).2 fun i hi => by
          by_cases h : i = k + 1
          · simpa only [h] using hn
          · exact a i (by omega)
    rw [Nat.card_congr (Equiv.subtypeEquivRight hpred)]
    have hc := nested_card P Q hPQ
    have h0 := previous_card hp k
    have h1 := survivor_card hp (k + 1)
    change Nat.card {u : X // P u} = p * (p - 1) ^ (k + 1) at h0
    change Nat.card {u : X // Q u} = (p - 1) ^ (k + 1 + 1) at h1
    rw [h0, h1, pow_succ' (p - 1) (k + 1)] at hc
    have hsum : p * (p - 1) ^ (k + 1) =
        (p - 1) * (p - 1) ^ (k + 1) + (p - 1) ^ (k + 1) := by
      calc
        p * (p - 1) ^ (k + 1) = ((p - 1) + 1) * (p - 1) ^ (k + 1) := by
          rw [Nat.sub_add_cancel hp.one_le]
        _ = _ := by rw [Nat.add_mul, Nat.one_mul]
    omega

end OMA.A087670

namespace OMA.A087670

open Filter
open scoped Topology

/-- Every iterate retains the prime denominator. -/
def Never (p u : ℕ) : Prop := ∀ k, Alive p k u

theorem never_iff_iterates (p u : ℕ) :
    Never p u ↔ ∀ i, ¬ p ∣ (step p)^[i] u := by
  constructor
  · intro h i
    exact (alive_iff_iterates p i u).mp (h i) i le_rfl
  · intro h k
    exact (alive_iff_iterates p k u).mpr (fun i _ => h i)

private theorem initial_bound {p : ℕ} (hp : p.Prime) (k N : ℕ)
    (hcard : Nat.card {r : Fin (p^(k+1)) // Alive p k r.val} = (p-1)^(k+1)) :
    Nat.card {u : Fin N // Never p u.val} ≤ (N / p^(k+1) + 1) * (p-1)^(k+1) := by
  let M := p^(k+1)
  have hM : 0 < M := pow_pos hp.pos _
  let f (u : {u : Fin N // Never p u.val}) :
      Fin (N/M+1) × {r : Fin M // Alive p k r.val} :=
    (⟨u.val.val / M, Nat.lt_succ_of_le (Nat.div_le_div_right u.val.isLt.le)⟩,
      ⟨⟨u.val.val % M, Nat.mod_lt _ hM⟩, (alive_mod p k u.val.val).mpr (u.property k)⟩)
  have hfinj : Function.Injective f := by
    intro a b hab
    have hdiv : a.val.val / M = b.val.val / M :=
      congrArg (fun (t : Fin (N/M+1) × {r : Fin M // Alive p k r.val}) => t.1.val) hab
    have hmod : a.val.val % M = b.val.val % M :=
      congrArg (fun (t : Fin (N/M+1) × {r : Fin M // Alive p k r.val}) => t.2.val.val) hab
    apply Subtype.ext
    apply Fin.ext
    calc
      a.val.val = a.val.val % M + M * (a.val.val / M) := (Nat.mod_add_div _ _).symm
      _ = b.val.val % M + M * (b.val.val / M) := by rw [hmod, hdiv]
      _ = b.val.val := Nat.mod_add_div _ _
  have hle := Nat.card_le_card_of_injective f hfinj
  change _ ≤ Nat.card (Fin (N/M+1) × {r : Fin M // Alive p k r.val}) at hle
  rw [Nat.card_prod, Nat.card_fin,
    show Nat.card {r : Fin M // Alive p k r.val} = (p-1)^(k+1) from hcard] at hle
  exact hle

/-- A geometrically shrinking proportion of surviving residue classes implies density zero. -/
theorem never_density_zero_of_count {p : ℕ} (hp : p.Prime)
    (hcount : ∀ k, Nat.card {u : Fin (p^(k+1)) // Alive p k u.val} = (p-1)^(k+1)) :
    Tendsto (fun N : ℕ => (Nat.card {u : Fin N // Never p u.val} : ℝ) / N) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (by positivity)
  intro ε hε
  have hεhalf : 0 < ε/2 := by positivity
  let ρ : ℝ := ((p : ℝ)-1)/(p : ℝ)
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hρ0 : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr hp1) hp0.le
  have hρ1 : ρ < 1 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hlim : Tendsto (fun k : ℕ => ρ^(k+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const ρ
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).2 (ε/2) hεhalf)
  have hsmall : ρ^(k+1) < ε/2 := hk k le_rfl
  let M : ℕ := p^(k+1)
  let B : ℕ := (p-1)^(k+1)
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < M from pow_pos hp.pos _)
  have hratio : (B : ℝ) / M = ρ^(k+1) := by
    dsimp [B, M, ρ]
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one, div_pow]
  have htail : Tendsto (fun n : ℕ => (B : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (B : ℝ)
  filter_upwards [(tendsto_order.1 htail).2 (ε/2) hεhalf, eventually_ge_atTop (1 : ℕ)]
    with n hn hn₁
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdiv : ((n/M : ℕ) : ℝ) ≤ (n : ℝ)/M :=
    (le_div_iff₀ hM).mpr (by exact_mod_cast Nat.div_mul_le_self n M)
  have hbound :
      (Nat.card {u : Fin n // Never p u.val} : ℝ) ≤ (((n/M : ℕ) : ℝ) + 1) * B := by
    exact_mod_cast initial_bound hp k n (hcount k)
  calc
    _ ≤ ((((n/M : ℕ) : ℝ) + 1) * B) / n := div_le_div_of_nonneg_right hbound hn0.le
    _ ≤ (((n : ℝ)/M + 1) * B) / n := by gcongr
    _ = (B : ℝ)/M + (B : ℝ)/n := by field_simp [hM.ne', hn0.ne']
    _ = ρ^(k+1) + (B : ℝ)/n := by rw [hratio]
    _ < ε := by linarith

/-- Numerators that retain a fixed prime denominator forever have natural density zero. -/
theorem never_density_zero {p : ℕ} (hp : p.Prime) :
    Tendsto (fun N : ℕ => (Nat.card {u : Fin N // Never p u.val} : ℝ) / N) atTop (𝓝 0) :=
  never_density_zero_of_count hp (survivor_card hp)

end OMA.A087670
namespace OMA.A087670

theorem base_three_survivor_card :
    Nat.card {u : Fin (3 ^ (17 : ℕ)) // ∀ i ≤ 16, ¬ 3 ∣ (step 3)^[i] u.val} =
      2 ^ (17 : ℕ) := by
  have he : {u : Fin (3 ^ (16 + 1)) // Alive 3 16 u.val} ≃
      {u : Fin (3 ^ (17 : ℕ)) // ∀ i ≤ 16, ¬ 3 ∣ (step 3)^[i] u.val} :=
    Equiv.subtypeEquivRight fun u => alive_iff_iterates 3 16 u.val
  exact (Nat.card_congr he).symm.trans (survivor_card Nat.prime_three 16)

end OMA.A087670

theorem OMA.solution : OMA.R_oeis_a087670_R1_H1_R1_H1_R1.H1 := by
  intro u hu h
  let hits (i : ℕ) : Prop := 3 ∣ (OMA.A087670.step 3)^[i] u
  have ex : ∃ i : ℕ, hits i := by
    by_contra hnone
    apply h
    intro i _ hi
    exact hnone ⟨i, hi⟩
  let i := Nat.find ex
  have hi : hits i := Nat.find_spec ex
  have hi0 : i ≠ 0 := by
    intro he
    rw [he] at hi
    exact hu hi
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hi0)
  have ht' : i = t + 1 := by omega
  have hprev : ¬ hits t := Nat.find_min ex (show t < i by omega)
  have hmul : 3 ∣ ((OMA.A087670.step 3)^[t] u) * (((OMA.A087670.step 3)^[t] u) / 3) := by
    rw [ht'] at hi
    simpa only [hits, Function.iterate_succ_apply', OMA.A087670.step] using hi
  exact ⟨t, Nat.mod_eq_zero_of_dvd ((Nat.prime_three.dvd_mul.mp hmul).resolve_left hprev)⟩

