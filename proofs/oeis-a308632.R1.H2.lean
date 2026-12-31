import OMAReductions.R_oeis_a308632_R1

-- Step oeis-a308632.R1.H2
-- Credit: @charlesbreeze
-- Gemini Neon drafted this proof. GPT-6 repaired the two injectivity steps and verified it.
-- Credit: @thatoneguy006 for the reduction and the parity construction.
-- Source: https://lefttosolve.com/r/187360
-- Credit: Sudharsan Rajendiran and Dmitry Kamenetsky.
-- Source: https://oeis.org/A308632

open Finset OMA.S_oeis_a308632

private lemma bddAbove_coexist (n : ℕ) : BddAbove {m : ℕ | Coexist n m m} := by
  refine ⟨n * n, ?_⟩
  rintro m ⟨W, _, rfl, _, _⟩
  calc
    W.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ W
    _ = n * n := by simp

private lemma coexist_parity (n : ℕ) : Coexist n ((n / 2) * ((n + 1) / 4)) ((n / 2) * ((n + 1) / 4)) := by
  set r := n / 2 with hr
  set c := (n + 1) / 4 with hc
  let fW : Fin r × Fin c → Fin n × Fin n := fun x =>
    (⟨2 * x.1.1, by omega⟩, ⟨2 * x.2.1, by omega⟩)
  let fB : Fin r × Fin c → Fin n × Fin n := fun x =>
    (⟨2 * x.1.1 + 1, by omega⟩, ⟨2 * (x.2.1 + c), by omega⟩)
  have hfW : Function.Injective fW := by
    rintro ⟨⟨i1, hi1⟩, ⟨j1, hj1⟩⟩ ⟨⟨i2, hi2⟩, ⟨j2, hj2⟩⟩ h
    simp only [fW, Prod.mk.injEq, Fin.mk.injEq] at h
    have hi : i1 = i2 := by omega
    have hj : j1 = j2 := by omega
    subst i2
    subst j2
    rfl
  have hfB : Function.Injective fB := by
    rintro ⟨⟨i1, hi1⟩, ⟨j1, hj1⟩⟩ ⟨⟨i2, hi2⟩, ⟨j2, hj2⟩⟩ h
    simp only [fB, Prod.mk.injEq, Fin.mk.injEq] at h
    have hi : i1 = i2 := by omega
    have hj : j1 = j2 := by omega
    subst i2
    subst j2
    rfl
  refine ⟨Finset.univ.image fW, Finset.univ.image fB, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hfW]
    simp
  · rw [Finset.card_image_of_injective _ hfB]
    simp
  · intro p hp q hq
    rcases Finset.mem_image.mp hp with ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩, _, rfl⟩
    intro hline
    simp only [OnLine, fW, fB, Fin.ext_iff] at hline
    omega

theorem OMA.solution : OMA.R_oeis_a308632_R1.H2 := by
  intro n hn
  have hle : (n / 2) * ((n + 1) / 4) ≤ A250000 n :=
    le_csSup (bddAbove_coexist n) (coexist_parity n)
  set k := n / 4 with hk
  have hk2 : 2 ≤ k := by omega
  have hrem : n = 4 * k ∨ n = 4 * k + 1 ∨ n = 4 * k + 2 ∨ n = 4 * k + 3 := by omega
  rcases hrem with h0 | h1 | h2 | h3
  · have hr : n / 2 = 2 * k := by omega
    have hc : (n + 1) / 4 = k := by omega
    rw [hr, hc] at hle
    constructor <;> nlinarith
  · have hr : n / 2 = 2 * k := by omega
    have hc : (n + 1) / 4 = k := by omega
    rw [hr, hc] at hle
    constructor <;> nlinarith
  · have hr : n / 2 = 2 * k + 1 := by omega
    have hc : (n + 1) / 4 = k := by omega
    rw [hr, hc] at hle
    constructor <;> nlinarith
  · have hr : n / 2 = 2 * k + 1 := by omega
    have hc : (n + 1) / 4 = k + 1 := by omega
    rw [hr, hc] at hle
    constructor <;> nlinarith
