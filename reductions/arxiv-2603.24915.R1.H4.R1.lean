import OMAReductions.R_arxiv_2603_24915_R1
import Mathlib

/-!
# The common-prime tail between a Chebotarev cutoff and the Hasse cutoff

Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

H1 consists of two estimates for individual division fields. For the
first estimate use the permutation action on pairs of nonzero vectors.
A common fixed pair gives at least (ℓ-1)^2 of them, and the transitive
action has degree (ℓ^2-1)^2. Dividing the GRH prime ideal error by
(ℓ-1)^2 gives the ℓ^2 error below. For the fixed-ℓ second estimate
use the trace congruence in the determinant fiber product. Both are
arithmetic inputs. Compare constantterm/gln at 9924a353, its GRH
and Serre uniformity statements, and arXiv:2603.24915, Conjecture 2.

H2 is the Hasse bound. H3 is the outstanding intermediate range. Only
unequal orders with no common factor at most n are tested, and a
witness must divide their difference. H4 handles the summable part
and the moving cutoff ℓ ≤ x^(1/6) / log x without a prime count bound.
-/

open Filter WeierstrassCurve OMA.S_arxiv_2603_24915
open scoped Topology Classical

namespace OMA.R_arxiv_2603_24915_R1_H4_R1

def H1 : Prop :=
  ∀ (E F : WeierstrassCurve ℚ) [E.IsElliptic] [F.IsElliptic],
    E.j ∉ cmJValues → F.j ∉ cmJValues →
    IsEmpty (OMA.S_arxiv_2603_24915.FunctionField E →ₐ[Qbar]
      OMA.S_arxiv_2603_24915.FunctionField F) →
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℕ,
      (∀ᶠ x : ℝ in atTop, ∀ ℓ : ℕ, L ≤ ℓ → ℓ.Prime →
        (((Finset.range (⌊x⌋₊+1)).filter (fun (p : ℕ) => ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
          (localModel E p).HasGoodReduction (PadicInt p) ∧
          (localModel F p).HasGoodReduction (PadicInt p) ∧
          ℓ ∣ reductionCard E p ∧ ℓ ∣ reductionCard F p)).card : ℝ) ≤
          C * (1 / (ℓ : ℝ)^2 * (x / Real.log x) + (ℓ : ℝ)^2 * (Real.sqrt x * Real.log x))) ∧
      ∀ ℓ : ℕ, L ≤ ℓ → ℓ.Prime → ∀ᶠ x : ℝ in atTop,
        (((Finset.range (⌊x⌋₊+1)).filter (fun (p : ℕ) => ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
          (localModel E p).HasGoodReduction (PadicInt p) ∧
          (localModel F p).HasGoodReduction (PadicInt p) ∧
          reductionCard E p ≡ reductionCard F p [MOD ℓ])).card : ℝ) ≤ C / ℓ * (x / Real.log x)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ p : ℕ, ∀ hp : p.Prime,
    letI : Fact p.Prime := ⟨hp⟩
    (localModel E p).HasGoodReduction (PadicInt p) →
      |(reductionCard E p : ℝ) - (p + 1 : ℝ)| ≤ 2 * Real.sqrt p

def H3 : Prop :=
  ∀ (E F : WeierstrassCurve ℚ) [E.IsElliptic] [F.IsElliptic],
    E.j ∉ cmJValues → F.j ∉ cmJValues →
    IsEmpty (OMA.S_arxiv_2603_24915.FunctionField E →ₐ[Qbar]
      OMA.S_arxiv_2603_24915.FunctionField F) →
    let middle := fun n : ℕ => fun x : ℝ =>
      (Finset.range (⌊x⌋₊+1)).filter (fun (p : ℕ) => ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
        (localModel E p).HasGoodReduction (PadicInt p) ∧
        (localModel F p).HasGoodReduction (PadicInt p) ∧
        (∀ l : ℕ, l.Prime → l ≤ n → ¬ (l ∣ reductionCard E p ∧ l ∣ reductionCard F p)) ∧
        reductionCard E p ≠ reductionCard F p ∧
        ∃ ℓ : ℕ, ℓ.Prime ∧ Real.sqrt x < (ℓ : ℝ)^3 * Real.log x ^ 3 ∧
          (ℓ : ℝ) ≤ |(reductionCard E p : ℝ) - reductionCard F p| ∧
          (ℓ : ℝ) ≤ 4 * Real.sqrt p ∧ ℓ ∣ reductionCard E p ∧ ℓ ∣ reductionCard F p)
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
      ((middle n x).card : ℝ) < ε * (x / Real.log x)

def H4 : Prop :=
  ∀ (P : ℕ → ℝ → Finset ℕ) (C : ℝ) (L : ℕ), 0 < C →
    (∀ᶠ x : ℝ in atTop, ∀ ℓ : ℕ, L ≤ ℓ → ℓ.Prime →
      ((P ℓ x).card : ℝ) ≤
        C * (1 / (ℓ : ℝ)^2 * (x / Real.log x) + (ℓ : ℝ)^2 * (Real.sqrt x * Real.log x))) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
      ∀ s : Finset ℕ, (∀ ℓ ∈ s, n < ℓ ∧ ℓ.Prime ∧ (ℓ : ℝ)^3 * Real.log x ^ 3 ≤ Real.sqrt x) →
        ((s.biUnion (fun ℓ => P ℓ x)).card : ℝ) < ε * (x / Real.log x)

theorem gap_le {a b ℓ : ℕ} (ne : a ≠ b) (d : ℓ ∣ a) (e : ℓ ∣ b) :
    (ℓ : ℝ) ≤ |(a : ℝ) - b| := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)),
      ← Nat.cast_sub h.le]
    exact_mod_cast Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub e d)
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)),← Nat.cast_sub h.le]
    exact_mod_cast Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub d e)

theorem cutoff {x : ℝ} {ℓ : ℕ} (hx : 1 ≤ x) (hl : 1 ≤ Real.log x)
    (h : (ℓ : ℝ)^3 * Real.log x ^ 3 ≤ Real.sqrt x) : ℓ ≤ ⌊x⌋₊ := by
  have u : (ℓ : ℝ) ≤ (ℓ : ℝ)^3 := by exact_mod_cast (Nat.le_self_pow (n := 3) (by decide) ℓ)
  have v : 1 ≤ Real.log x ^ 3 := one_le_pow₀ hl
  apply Nat.le_floor
  calc
    _ ≤ (ℓ : ℝ)^3 := u
    _ ≤ (ℓ : ℝ)^3 * Real.log x ^ 3 := le_mul_of_one_le_right (by positivity) v
    _ ≤ Real.sqrt x := h
    _ ≤ x := (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2603_24915_R1.H4 := by
  intro cheb hasse gaps summation E F iE iF hj hk sep
  obtain ⟨C,hc,L,small,residue⟩ := cheb E F hj hk sep
  let P := fun (ℓ : ℕ) (x : ℝ) =>
    (Finset.range (⌊x⌋₊+1)).filter (fun (p : ℕ) => ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
      (localModel E p).HasGoodReduction (PadicInt p) ∧
      (localModel F p).HasGoodReduction (PadicInt p) ∧
      ℓ ∣ reductionCard E p ∧ ℓ ∣ reductionCard F p)
  let middle := fun n : ℕ => fun x : ℝ =>
      (Finset.range (⌊x⌋₊+1)).filter (fun (p : ℕ) => ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
        (localModel E p).HasGoodReduction (PadicInt p) ∧
        (localModel F p).HasGoodReduction (PadicInt p) ∧
        (∀ l : ℕ, l.Prime → l ≤ n → ¬ (l ∣ reductionCard E p ∧ l ∣ reductionCard F p)) ∧
        reductionCard E p ≠ reductionCard F p ∧
        ∃ ℓ : ℕ, ℓ.Prime ∧ Real.sqrt x < (ℓ : ℝ)^3 * Real.log x ^ 3 ∧
          (ℓ : ℝ) ≤ |(reductionCard E p : ℝ) - reductionCard F p| ∧
          (ℓ : ℝ) ≤ 4 * Real.sqrt p ∧ ℓ ∣ reductionCard E p ∧ ℓ ∣ reductionCard F p)
  let S := fun n p : ℕ => ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    (localModel E p).HasGoodReduction (PadicInt p) ∧
    (localModel F p).HasGoodReduction (PadicInt p) ∧
    ∀ l : ℕ, l.Prime → l ≤ n → ¬ (l ∣ reductionCard E p ∧ l ∣ reductionCard F p)
  intro _ _ ε he
  have h₃ : 0 < ε/3 := by positivity
  obtain ⟨a,ha⟩ := exists_nat_gt (C / (ε/3))
  obtain ⟨q,hq,pr⟩ := Nat.exists_infinite_primes (max L a)
  have big : C / (q : ℝ) < ε/3 := by
    have lt : C / (ε/3) < (q : ℝ) :=
      ha.trans_le (by exact_mod_cast (le_max_right L a).trans hq)
    have qp : (0 : ℝ) < q := by exact_mod_cast pr.pos
    exact (div_lt_iff₀ qp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ h₃).mp lt)
  filter_upwards [summation P C L hc small _ h₃,gaps E F hj hk sep _ h₃] with n hn hg
  filter_upwards [hn,hg,residue q ((le_max_left _ _).trans hq) pr,
    eventually_gt_atTop (1 : ℝ),Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with x first gap last hx hl
  have xn : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos hx)
  let s := (Nat.primesLE ⌊x⌋₊).filter (fun (ℓ : ℕ) => n < ℓ ∧ (ℓ : ℝ)^3 * Real.log x ^ 3 ≤ Real.sqrt x)
  let same := (Finset.range (⌊x⌋₊+1)).filter (fun (p : ℕ) => ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    (localModel E p).HasGoodReduction (PadicInt p) ∧ (localModel F p).HasGoodReduction (PadicInt p) ∧
    reductionCard E p ≡ reductionCard F p [MOD q])
  let bad := ((Finset.range (⌊x⌋₊+1)).filter (S n)).filter (fun p => ¬ IsCountedPrime E F p)
  have cover : bad ⊆ s.biUnion (fun ℓ => P ℓ x) ∪ middle n x ∪ same := by
    intro p hp
    obtain ⟨hs,out⟩ := Finset.mem_filter.mp hp
    obtain ⟨px,u⟩ := Finset.mem_filter.mp hs
    obtain ⟨prime,ge,gf,avoid⟩ := u
    let : Fact p.Prime := ⟨prime⟩
    by_cases eq : reductionCard E p = reductionCard F p
    · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
        ⟨px,prime,ge,gf,eq ▸ Nat.ModEq.refl _⟩))
    have ne : Nat.gcd (reductionCard E p) (reductionCard F p) ≠ 1 :=
      fun e => out ⟨prime,ge,gf, Nat.coprime_iff_gcd_eq_one.mpr e⟩
    obtain ⟨ℓ,hℓ,d⟩ := Nat.exists_prime_and_dvd ne
    obtain ⟨d₁,d₂⟩ := Nat.dvd_gcd_iff.mp d
    have nℓ : n < ℓ := lt_of_not_ge (fun a => avoid ℓ hℓ a ⟨d₁,d₂⟩)
    apply Finset.mem_union.mpr
    left
    apply Finset.mem_union.mpr
    rcases le_or_gt ((ℓ : ℝ)^3 * Real.log x ^ 3) (Real.sqrt x) with le|gt
    · exact .inl (Finset.mem_biUnion.mpr ⟨ℓ,Finset.mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨cutoff hx.le hl le,hℓ⟩,nℓ,le⟩,
        Finset.mem_filter.mpr ⟨px,prime,ge,gf,d₁,d₂⟩⟩)
    have l := gap_le eq d₁ d₂
    have high : (ℓ : ℝ) ≤ 4 * Real.sqrt p := by
      have a := (abs_le.mp (hasse E p prime ge))
      have b := (abs_le.mp (hasse F p prime gf))
      exact l.trans (abs_le.mpr ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩)
    exact .inr (Finset.mem_filter.mpr ⟨px,prime,ge,gf,avoid,eq,ℓ,hℓ,gt,l,high,d₁,d₂⟩)
  have ub : bad.card ≤ (s.biUnion (fun ℓ => P ℓ x)).card + (middle n x).card + same.card :=
    (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have sf := first s (by
    intro ℓ h
    obtain ⟨m,d,t⟩ := Finset.mem_filter.mp h
    exact ⟨d,(Nat.mem_primesLE.mp m).2,t⟩)
  have se : ((same.card : ℝ)) < ε/3 * (x / Real.log x) :=
    last.trans_lt (mul_lt_mul_of_pos_right big xn)
  have mg : ((middle n x).card : ℝ) < ε/3 * (x / Real.log x) := gap
  change (bad.card : ℝ) / (x / Real.log x) < ε
  rw [div_lt_iff₀ xn]
  exact (show (bad.card : ℝ) ≤ ((s.biUnion (fun ℓ => P ℓ x)).card : ℝ) +
    ((middle n x).card : ℝ) + (same.card : ℝ) by exact_mod_cast ub).trans_lt
      ((add_lt_add (add_lt_add sf mg) se).trans_eq (by ring))

end OMA.R_arxiv_2603_24915_R1_H4_R1
