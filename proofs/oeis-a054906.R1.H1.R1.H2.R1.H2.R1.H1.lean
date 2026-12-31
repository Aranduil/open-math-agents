import OMAReductions.R_oeis_a054906_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Credit: @thehalvo for the cofactor bounds and minima argument (desk notes 686411, 686481)

/-!
For 603 ≤ n ≤ 1204, a prime pair starts at p ≤ 79.  We only have to
exclude nonprime collisions strictly below that witness, not find the
least prime pair. Even arguments have a large cofactor at the far end.
For odd arguments the square-root bound works except for x = 75, where
the only remaining far endpoint is 1807 = 13 * 139.
-/

namespace OMA.GapBand

open Finset ArithmeticFunction OMA.S_oeis_a054906

private def aliquot (x : ℕ) : ℕ := ∑ d ∈ x.properDivisors, d
private def defect (x : ℕ) : ℕ := x - x.totient

private theorem aq_bound {q d : ℕ} (hq : q.Prime) (hd : 0 < d) :
    d ≤ aliquot (q * d) := by
  have hm : d ∈ (q * d).properDivisors := Nat.mem_properDivisors.mpr
    ⟨dvd_mul_left d q, by simpa using Nat.mul_lt_mul_of_pos_right hq.one_lt hd⟩
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm

private theorem df_bound {q d : ℕ} (hq : q.Prime) (_hd : 0 < d) :
    d ≤ defect (q * d) := by
  have hs : (range d).image (q * ·) ⊆
      (range (q * d)).filter (fun i => ¬ (q * d).Coprime i) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) hq.pos),
      Nat.not_coprime_of_dvd_of_dvd hq.one_lt (dvd_mul_right q d) (dvd_mul_right q a)⟩
  have hc := card_le_card hs
  rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h),
    card_range] at hc
  have h := (range (q * d)).card_filter_add_card_filter_not (fun i => (q * d).Coprime i)
  rw [← Nat.totient_eq_card_coprime, card_range] at h
  unfold defect
  omega

private def choices : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 67, 71, 79]

private theorem good : ∀ p ∈ choices, p.Prime ∧ p ≤ 79 := by decide +kernel

private def test (n p : ℕ) : Bool :=
  decide (p ≤ 63 ∨ 821 ≤ n) && decide (p ≤ 75 ∨ n = 866) &&
    decide ((p + 2 * n).gcd (Nat.factorial 49) = 1)

set_option maxRecDepth 8192 in
private theorem covered : ∀ i : Fin 602, choices.any (test (603 + i.val)) = true := by
  decide +kernel

private theorem pair {n : ℕ} (lo : 602 < n) (hi : n ≤ 1204) :
    ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime ∧ p ≤ 79 ∧
      (p ≤ 63 ∨ 821 ≤ n) ∧ (p ≤ 75 ∨ n = 866) := by
  have h := covered ⟨n - 603, by omega⟩
  dsimp only at h
  rw [show 603 + (n - 603) = n by omega] at h
  simp only [List.any_eq_true, test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hm, ⟨h₁, h₂⟩, hg⟩ := h
  obtain ⟨hp, hb⟩ := good p hm
  refine ⟨p, hp, Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩, hb, h₁, h₂⟩
  intro d hd hs hdv
  have ht : (p + 2 * n).sqrt < 50 := Nat.sqrt_lt.mpr (by omega)
  have he := Nat.dvd_gcd hdv (Nat.dvd_factorial (by omega) (show d ≤ 49 by omega))
  rw [hg] at he
  have := Nat.eq_one_of_dvd_one he
  omega

set_option maxRecDepth 8192 in
private theorem small : ∀ i : Fin 79,
    let x := i.val
    let v := max (aliquot x) (defect x)
    v < 139 ∧ (x % 2 = 1 → x ≠ 75 → v ≤ if x < 63 then 33 else 41) := by
  decide +kernel

private theorem minimum {n p : ℕ} (lo : 602 < n) (hp : p.Prime) (hy : (p + 2 * n).Prime)
    (hb : p ≤ 79) (h₁ : p ≤ 63 ∨ 821 ≤ n) (h₂ : p ≤ 75 ∨ n = 866)
    (f : ℕ → ℕ) (hc : ∀ x, 0 < x → (f x = 1 ↔ x.Prime))
    (hs : ∀ x, f x ≤ max (aliquot x) (defect x))
    (hf : ∀ {q d : ℕ}, q.Prime → 0 < d → d ≤ f (q * d)) :
    sInf {x : ℕ | 0 < x ∧ f (x + 2*n) = f x} = aPrime n := by
  let A := {x : ℕ | 0 < x ∧ f (x + 2*n) = f x}
  let B := {x : ℕ | x.Prime ∧ (x + 2*n).Prime}
  change sInf A = sInf B
  have sub : B ⊆ A := by
    rintro x ⟨h, h'⟩
    exact ⟨h.pos, ((hc _ h'.pos).mpr h').trans ((hc _ h.pos).mpr h).symm⟩
  have mem : p ∈ B := ⟨hp, hy⟩
  refine Nat.le_antisymm (Nat.sInf_le (sub (Nat.sInf_mem ⟨p, mem⟩))) (Nat.sInf_le ?_)
  let x := sInf A
  change x.Prime ∧ (x + 2*n).Prime
  obtain ⟨hx, he⟩ : 0 < x ∧ f (x + 2*n) = f x := Nat.sInf_mem (show A.Nonempty from ⟨p, sub mem⟩)
  have hxp : x ≤ p := Nat.sInf_le (sub mem)
  have prime : (x + 2*n).Prime := by
    by_contra hn
    have hxlt : x < p := lt_of_le_of_ne hxp (fun h => hn (h.symm ▸ hy))
    have sm := small ⟨x, by omega⟩
    change max (aliquot x) (defect x) < 139 ∧
      (x % 2 = 1 → x ≠ 75 → max (aliquot x) (defect x) ≤ if x < 63 then 33 else 41) at sm
    have bound := hs x
    have fu : f (x + 2*n) < 139 := by omega
    by_cases ev : x % 2 = 0
    · have h := hf (d := x / 2 + n) Nat.prime_two (by omega)
      rw [show 2 * (x / 2 + n) = x + 2*n by omega] at h
      omega
    by_cases eq : x = 75
    · have h := hf (q := 13) (d := 139) (by decide) (by decide)
      rw [show 13 * 139 = x + 2*n by omega] at h
      omega
    have sm' := sm.2 (by omega) eq
    let q := (x + 2*n).minFac
    let d := (x + 2*n) / q
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqd : q * d = x + 2*n := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have hle : q ≤ d := Nat.minFac_le_div (by omega) hn
    have hd := hf (d := d) hq (lt_of_lt_of_le hq.pos hle)
    rw [hqd] at hd
    have hy' : x + 2*n ≤ d * d := hqd ▸ Nat.mul_le_mul_right d hle
    split at sm'
    · have := Nat.mul_le_mul (show d ≤ 33 by omega) (show d ≤ 33 by omega)
      omega
    · have := Nat.mul_le_mul (show d ≤ 41 by omega) (show d ≤ 41 by omega)
      omega
  exact ⟨(hc _ hx).mp (he.symm.trans ((hc _ prime.pos).mpr prime)), prime⟩

private theorem sigma_eq (n : ℕ) :
    aSigma n = sInf {x : ℕ | 0 < x ∧ aliquot (x + 2*n) = aliquot x} := by
  have split_sigma (x : ℕ) : sigma 1 x = aliquot x + x := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    rfl
  unfold aSigma
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, split_sigma]
  omega

private theorem phi_eq (n : ℕ) :
    aPhi n = sInf {x : ℕ | 0 < x ∧ defect (x + 2*n) = defect x} := by
  unfold aPhi
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, defect]
  have := Nat.totient_le x
  have := Nat.totient_le (x + 2*n)
  omega

end OMA.GapBand

open OMA.GapBand in
theorem OMA.solution : OMA.R_oeis_a054906_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨p, hp, hy, hb, h₁, h₂⟩ := pair lo hi
  rw [sigma_eq, phi_eq]
  refine (minimum lo hp hy hb h₁ h₂ aliquot (fun _ _ => Nat.sum_properDivisors_eq_one_iff_prime)
    (fun _ => le_max_left _ _) aq_bound).trans
    (minimum lo hp hy hb h₁ h₂ defect ?_ (fun _ => le_max_right _ _) df_bound).symm
  intro x hx
  rw [← Nat.totient_eq_iff_prime hx, defect]
  have := Nat.totient_le x
  omega
