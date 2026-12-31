import OMAReductions.R_mo_504306_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Source: https://mathoverflow.net/questions/504306
-- Refines @kkvirani's arithmetic step. See also Pasten, Powerful
-- values of polynomials, Theorem 2.1. An argument for the lower estimate
-- using bounded-degree truncated Vojta on the line and one order-index
-- correction appears at
-- https://github.com/mjkang-estrella/open-math-agents/blob/b99d2f0e0a0388ca33af6280a7c4b6ab023234d3/research/gln-applications/Repulsion.md
-- The proof below is a reduction. H1 is the substantial arithmetic input.
namespace OMA.R_mo_504306_R1_H2_R1

open OMA.S_mo_504306

/-- A product-of-radicals estimate for a monic separable cubic at eleven
fixed integers. The empty product is 1 when a value is zero. -/
def H1 : Prop :=
  ∀ S : Finset ℕ, S.card = 11 → ∃ K : ℕ, ∀ c d e : ℤ,
    c^2*d^2 - 4*d^3 - 4*c^3*e - 27*e^2 + 18*c*d*e ≠ 0 →
    (1 + c.natAbs + d.natAbs + e.natAbs)^23 ≤ K *
      (∏ t ∈ S, ∏ p ∈ ((t:ℤ)^3 + c*t^2 + d*t + e).natAbs.primeFactors, p)^4

/-- A complementary estimate at square values, without separability. -/
def H2 : Prop :=
  ∀ S : Finset ℕ, S.card = 11 → ∃ L : ℕ, ∀ c d e : ℤ,
    (∀ t ∈ S, ∃ y : ℤ, y^2 = (t:ℤ)^3 + c*t^2 + d*t + e) →
    (∏ t ∈ S, ∏ p ∈ ((t:ℤ)^3 + c*t^2 + d*t + e).natAbs.primeFactors, p)^2 ≤
      L * (1 + c.natAbs + d.natAbs + e.natAbs)^11

theorem bounded_coeff (ha : H1) (hb : H2) (D : ℕ) :
    ∃ M : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range D → S.card = 11 → ∀ c d e : ℤ,
    c^2*d^2 - 4*d^3 - 4*c^3*e - 27*e^2 + 18*c*d*e ≠ 0 →
    (∀ t ∈ S, ∃ y : ℤ, y^2 = (t:ℤ)^3 + c*t^2 + d*t + e) →
    1 + c.natAbs + d.natAbs + e.natAbs ≤ M := by
  classical
  choose! K hK using ha
  choose! L hL using hb
  let W := Finset.powersetCard 11 (Finset.range D)
  refine ⟨W.sup (fun S => K S * L S ^ 2), ?_⟩
  intro S hs hc c d e he hy
  have hmem : S ∈ W := Finset.mem_powersetCard.mpr ⟨hs,hc⟩
  let m := 1 + c.natAbs + d.natAbs + e.natAbs
  let R := ∏ t ∈ S, ∏ p ∈ ((t:ℤ)^3 + c*t^2 + d*t + e).natAbs.primeFactors, p
  have lower : m^23 ≤ K S * R^4 := hK S hc c d e he
  have upper : R^2 ≤ L S * m^11 := hL S hc c d e hy
  have h : m ≤ K S * L S ^ 2 := by
    apply Nat.le_of_mul_le_mul_right _ (by unfold m; positivity : 0 < m^22)
    calc
      m*m^22 = m^23 := (pow_succ' m 22).symm
      _ ≤ K S*R^4 := lower
      _ = K S*(R^2)^2 := by rw [← pow_mul]
      _ ≤ K S*(L S*m^11)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper 2)
      _ = K S * L S ^ 2 * m^22 := by rw [mul_pow, ← pow_mul, ← mul_assoc]
  exact h.trans (Finset.le_sup (f := fun s => K s * L s ^ 2) hmem)

private theorem sign_unique {y z : ℤ} (hy : y^2 = z^2) (hs : (0 ≤ y ↔ 0 ≤ z)) : y = z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h | h
  · exact h
  · omega

private theorem offsets {A B x : ℤ} {D : ℕ}
    (f : Fin 21 → IntegralPoints A B) (hf : Function.Injective f)
    (hw : ∀ i, x ≤ (f i).val.1 ∧ (f i).val.1 < x + (D:ℤ)) :
    ∃ S : Finset ℕ, S ⊆ Finset.range D ∧ S.card = 11 ∧
    ∀ t ∈ S, ∃ y : ℤ, y^2 = (t:ℤ)^3 + (3*x)*t^2 + (3*x^2+A)*t + (x^3+A*x+B) := by
  let u (i : Fin 21) := ((f i).val.1 - x).toNat
  let T := Finset.univ.image u
  have he (i : Fin 21) : (f i).val.1 = (u i : ℤ) + x := by
    unfold u
    have := hw i
    omega
  let tag (i : Fin 21) : T × Bool := (⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i)⟩,
    decide (0 ≤ (f i).val.2))
  have inj : Function.Injective tag := by
    intro i j hij
    have hu : u i = u j := congrArg (fun p : T × Bool => p.1.val) hij
    have hsign : decide (0 ≤ (f i).val.2) = decide (0 ≤ (f j).val.2) :=
      congrArg Prod.snd hij
    have hx : (f i).val.1 = (f j).val.1 := by rw [he i, he j, hu]
    apply hf
    refine Subtype.ext (Prod.ext hx (sign_unique ?_ ?_))
    · rw [(f i).property, (f j).property, hx]
    · simpa using hsign
  have hcard := Fintype.card_le_of_injective tag inj
  simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hcard
  obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq (s := T) (show 11 ≤ T.card by omega)
  refine ⟨S, ?_, hSc, ?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hS ht)
    rw [Finset.mem_range]
    have := hw i
    have := he i
    omega
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hS ht)
    refine ⟨(f i).val.2, ?_⟩
    rw [(f i).property, he i]
    ring

private theorem height_control (M : ℕ) (x A B : ℤ)
    (h : 1 + (3*x).natAbs + (3*x^2+A).natAbs + (x^3+A*x+B).natAbs ≤ M) :
    max A.natAbs B.natAbs ≤ max (M + 3*M^2) (M + (M^3 + (M+3*M^2)*M)) := by
  have hx : x.natAbs ≤ M := by omega
  have ha : A.natAbs ≤ M + 3*M^2 := by
    have h₀ : (3*x^2+A).natAbs ≤ M := by omega
    have h₁ : (3*x^2).natAbs ≤ 3*M^2 := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx 2)
    omega
  have hb : B.natAbs ≤ M + (M^3 + (M+3*M^2)*M) := by
    have h₀ : (x^3+A*x+B).natAbs ≤ M := by omega
    have h₁ : (x^3).natAbs ≤ M^3 := by rw [Int.natAbs_pow];exact Nat.pow_le_pow_left hx 3
    have h₂ : (A*x).natAbs ≤ (M+3*M^2)*M := by rw [Int.natAbs_mul];exact Nat.mul_le_mul ha hx
    omega
  exact max_le_max ha hb

theorem main : H1 → H2 → OMA.R_mo_504306_R1.H2 := by
  intro ha hb
  refine ⟨20, by decide, fun D => ?_⟩
  obtain ⟨M, hM⟩ := bounded_coeff ha hb D
  refine ⟨max (M + 3*M^2) (M + (M^3 + (M+3*M^2)*M)) + 1, ?_⟩
  intro A B ht hdisc _ x f hf
  by_contra! hw
  obtain ⟨S,hs,hc,hy⟩ := offsets f hf hw
  have hd :
      (3*x)^2*(3*x^2+A)^2 - 4*(3*x^2+A)^3 - 4*(3*x)^3*(x^3+A*x+B)
      - 27*(x^3+A*x+B)^2 + 18*(3*x)*(3*x^2+A)*(x^3+A*x+B) ≠ 0 := by
    rw [show (3*x)^2*(3*x^2+A)^2 - 4*(3*x^2+A)^3 - 4*(3*x)^3*(x^3+A*x+B)
      - 27*(x^3+A*x+B)^2 + 18*(3*x)*(3*x^2+A)*(x^3+A*x+B) =
        -(4*A^3 + 27*B^2) by ring]
    exact neg_ne_zero.mpr hdisc
  exact (Nat.not_succ_le_self _) (ht.trans (height_control M x A B (hM S hs hc _ _ _ hd hy)))

end OMA.R_mo_504306_R1_H2_R1
