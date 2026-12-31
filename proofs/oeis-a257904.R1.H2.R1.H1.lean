import OMAReductions.R_oeis_a257904_R1_H2_R1

-- Credit: @ordinarybob
-- Source: https://oeis.org/A257904

namespace OMA.P_oeis_a257904_R1_H2_R1_H1

open Finset

private lemma exists_chain {x : ℕ → ℤ} {s b : Finset ℕ} {k : ℕ}
    (hstep : ∀ i ∈ s, i ∉ b → ∃ j ∈ s, j < i ∧ x j = x i - (k : ℤ)) :
    ∀ i ∈ s, ∃ r ∈ b, ∃ t : ℕ,
      x i = x r + (t : ℤ) * (k : ℤ) ∧
      ∀ m ≤ t, ∃ u ∈ s, u ≤ i ∧ x u = x r + (m : ℤ) * (k : ℤ) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hib : i ∈ b
    · refine ⟨i, hib, 0, by simp, fun m hm => ?_⟩
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨i, hi, le_rfl, by simp⟩
    · obtain ⟨j, hjs, hji, hxj⟩ := hstep i hi hib
      obtain ⟨r, hrb, t, hxr, hch⟩ := ih j hji hjs
      refine ⟨r, hrb, t + 1, ?_, fun m hm => ?_⟩
      · push_cast
        linarith
      · by_cases hmt : m ≤ t
        · obtain ⟨u, hus, huj, hxu⟩ := hch m hmt
          exact ⟨u, hus, le_trans huj (le_of_lt hji), hxu⟩
        · have hmeq : m = t + 1 := by omega
          subst hmeq
          refine ⟨i, hi, le_rfl, ?_⟩
          push_cast
          linarith

private lemma chain_no_lt {x : ℕ → ℤ} {s f : Finset ℕ} {k : ℕ}
    (hk : 0 < k) (hinj : Function.Injective x) (hfs : f ⊆ s)
    (hdec : ∀ j ∈ f, ∀ i ∈ s, j < i → x i < x j)
    {i₁ i₂ r : ℕ} (hi₁ : i₁ ∈ f) (hi₂ : i₂ ∈ f) (hlt : i₁ < i₂)
    {t₁ t₂ : ℕ}
    (hx₁ : x i₁ = x r + (t₁ : ℤ) * (k : ℤ))
    (hch₁ : ∀ m ≤ t₁, ∃ u ∈ s, u ≤ i₁ ∧ x u = x r + (m : ℤ) * (k : ℤ))
    (hx₂ : x i₂ = x r + (t₂ : ℤ) * (k : ℤ)) : False := by
  have hlt_x : x i₂ < x i₁ := hdec i₁ hi₁ i₂ (hfs hi₂) hlt
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have ht : t₂ < t₁ := by
    have hmul : (t₂ : ℤ) * (k : ℤ) < (t₁ : ℤ) * (k : ℤ) := by linarith
    have hltZ : (t₂ : ℤ) < (t₁ : ℤ) := lt_of_mul_lt_mul_right hmul (le_of_lt hkZ)
    exact_mod_cast hltZ
  obtain ⟨u, _, hui₁, hxu⟩ := hch₁ t₂ (le_of_lt ht)
  have hu : u = i₂ := hinj (by linarith)
  omega

end OMA.P_oeis_a257904_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a257904_R1_H2_R1.H1 := by
  intro x s f b k hk hinj hfs hdec hstep
  classical
  have hchain := OMA.P_oeis_a257904_R1_H2_R1_H1.exists_chain hstep
  let g : ℕ → ℕ := fun i => if h : i ∈ s then (hchain i h).choose else 0
  apply Finset.card_le_card_of_injOn g
  · intro i hi
    have his : i ∈ s := hfs hi
    simp only [g, dif_pos his]
    exact (hchain i his).choose_spec.1
  · intro i₁ hi₁ i₂ hi₂ hgeq
    have h₁s : i₁ ∈ s := hfs hi₁
    have h₂s : i₂ ∈ s := hfs hi₂
    have hreq : (hchain i₁ h₁s).choose = (hchain i₂ h₂s).choose := by
      simpa only [g, dif_pos h₁s, dif_pos h₂s] using hgeq
    obtain ⟨_, t₁, hx₁, hch₁⟩ := (hchain i₁ h₁s).choose_spec
    obtain ⟨_, t₂, hx₂, hch₂⟩ := (hchain i₂ h₂s).choose_spec
    rw [← hreq] at hx₂ hch₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact OMA.P_oeis_a257904_R1_H2_R1_H1.chain_no_lt hk hinj hfs hdec hi₁ hi₂ hlt hx₁ hch₁ hx₂
    · exact OMA.P_oeis_a257904_R1_H2_R1_H1.chain_no_lt hk hinj hfs hdec hi₂ hi₁ hgt hx₂ hch₂ hx₁
