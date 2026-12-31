import OMAReductions.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1

namespace OMA.ProofA363381

open Polynomial
open OMA.S_oeis_a363381
open OMA.TranslationA363381

/-- Reflection at `N` preserves evaluation at `1` when `natDegree f ≤ N`. -/
lemma eval_one_reflect (N : ℕ) (f : ℤ[X]) (hf : f.natDegree ≤ N) :
    (Polynomial.reflect N f).eval 1 = f.eval 1 := by
  have hdeg_ref : (Polynomial.reflect N f).natDegree ≤ N :=
    le_trans Polynomial.natDegree_reflect_le (max_le le_rfl hf)
  rw [Polynomial.eval_eq_sum_range' (by omega : f.natDegree < N + 1),
    Polynomial.eval_eq_sum_range' (by omega : (Polynomial.reflect N f).natDegree < N + 1)]
  simp only [one_pow, mul_one]
  have hcongr : ∀ i ∈ Finset.range (N + 1),
      (Polynomial.reflect N f).coeff i = f.coeff (N - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by omega)]
  rw [Finset.sum_congr rfl hcongr]
  exact Finset.sum_range_reflect (fun i => f.coeff i) (N + 1)

/-- The `p`-th cyclotomic polynomial is palindromic for prime `p`. -/
lemma reflect_cyclotomic_prime {p : ℕ} (hp : p.Prime) :
    Polynomial.reflect (p - 1) (Polynomial.cyclotomic p ℤ) =
      Polynomial.cyclotomic p ℤ := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.cyclotomic_prime ℤ p]
  have hadd : ∀ s : Finset ℕ,
      Polynomial.reflect (p - 1) (∑ i ∈ s, (X : ℤ[X]) ^ i) =
        ∑ i ∈ s, Polynomial.reflect (p - 1) ((X : ℤ[X]) ^ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.reflect_add, ih]
  rw [hadd]
  simp_rw [Polynomial.reflect_monomial]
  have hcongr : ∀ i ∈ Finset.range p,
      (X : ℤ[X]) ^ (Polynomial.revAt (p - 1)) i = (X : ℤ[X]) ^ (p - 1 - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.revAt_le (by omega)]
  rw [Finset.sum_congr rfl hcongr]
  exact Finset.sum_range_reflect (fun j => (X : ℤ[X]) ^ j) p

/-- A polynomial over `ℤ` with nonnegative coefficients and value `0` at `1`
is zero. -/
lemma eq_zero_of_eval_one_eq_zero {f : ℤ[X]}
    (hcoeff : ∀ n, 0 ≤ f.coeff n) (heval : f.eval 1 = 0) : f = 0 := by
  ext n
  by_cases hn : n ≤ f.natDegree
  · have hmem : n ∈ Finset.range (f.natDegree + 1) := Finset.mem_range.mpr (by omega)
    have hsum : f.eval 1 = ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i := by
      rw [Polynomial.eval_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp
    rw [hsum] at heval
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => hcoeff i)).mp heval
    exact hzero n hmem
  · have hlt : f.natDegree < n := by omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt

/-- Evaluation at `1` of a polynomial with nonnegative coefficients is
nonnegative. -/
lemma eval_one_nonneg {f : ℤ[X]} (hcoeff : ∀ n, 0 ≤ f.coeff n) :
    0 ≤ f.eval 1 := by
  rw [Polynomial.eval_eq_sum_range]
  apply Finset.sum_nonneg
  intro i _
  simpa using hcoeff i

set_option maxHeartbeats 1000000 in
/-- One-dimensional profile obstruction. -/
lemma one_dim_obstruction {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {f A B : ℤ[X]} {d : ℕ}
    (hfdeg : f.natDegree = d) (hd1 : 1 ≤ d) (hdp : d < p - 1)
    (hfeval : f.eval 1 = (p : ℤ))
    (hfcoeff0 : (f.coeff 0 : ZMod p) ≠ 0)
    (hAdeg : A.natDegree ≤ p - 1 - d)
    (hBdeg : B.natDegree ≤ p - 1 - d)
    (hAcoeff : ∀ n, 0 ≤ A.coeff n) (hBcoeff : ∀ n, 0 ≤ B.coeff n)
    (hABeval : A.eval 1 + B.eval 1 = (p : ℤ))
    (hmain : A * f + B * Polynomial.reflect d f =
        Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ) :
    False := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpZpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpZne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨m, hm⟩ := hodd
  have hmZ : (p : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
  let Φ : ℤ[X] := Polynomial.cyclotomic p ℤ
  let n : ℕ := p - 1 - d
  let g : ℤ[X] := Polynomial.reflect d f
  let Astar : ℤ[X] := Polynomial.reflect n A
  let Bstar : ℤ[X] := Polynomial.reflect n B
  have hΦirr : Irreducible Φ := Polynomial.cyclotomic.irreducible hp.pos
  have hΦprime : Prime Φ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hΦirr
  have hΦne : Φ ≠ 0 := hΦirr.ne_zero
  have hΦeval : Φ.eval 1 = (p : ℤ) := by
    simpa [Φ] using Polynomial.eval_one_cyclotomic_prime (R := ℤ) (p := p)
  have hΦdeg : Φ.natDegree = p - 1 := by
    simp [Φ, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hfne : f ≠ 0 := by
    intro h
    rw [h] at hfeval
    simp at hfeval
    omega
  have hgdeg : g.natDegree ≤ d := by
    have := Polynomial.natDegree_reflect_le (N := d) (p := f)
    simpa [g, hfdeg] using this
  have hAstar_deg : Astar.natDegree ≤ n := by
    have := Polynomial.natDegree_reflect_le (N := n) (p := A)
    exact le_trans this (max_le le_rfl hAdeg)
  have hBstar_deg : Bstar.natDegree ≤ n := by
    have := Polynomial.natDegree_reflect_le (N := n) (p := B)
    exact le_trans this (max_le le_rfl hBdeg)
  have hnd : n + d = p - 1 := by
    dsimp [n]
    exact Nat.sub_add_cancel (by omega)
  have hrefl : Astar * g + Bstar * f = Polynomial.C (p : ℤ) * Φ := by
    have h := congrArg (Polynomial.reflect (p - 1)) hmain
    have h1 : Polynomial.reflect (p - 1) (A * f) = Astar * g := by
      have h' := Polynomial.reflect_mul A f (F := n) (G := d) hAdeg (le_of_eq hfdeg)
      rw [hnd] at h'
      simpa [Astar, g] using h'
    have h2 : Polynomial.reflect (p - 1) (B * Polynomial.reflect d f) =
        Bstar * f := by
      have h' := Polynomial.reflect_mul B (Polynomial.reflect d f) (F := n) (G := d)
        hBdeg hgdeg
      rw [hnd] at h'
      simpa [Bstar] using h'
    have hL : Polynomial.reflect (p - 1) (A * f + B * Polynomial.reflect d f) =
        Astar * g + Bstar * f := by
      rw [Polynomial.reflect_add, h1, h2]
    have hR : Polynomial.reflect (p - 1)
        (Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ) =
        Polynomial.C (p : ℤ) * Φ := by
      rw [Polynomial.reflect_C_mul, reflect_cyclotomic_prime hp]
    rw [hL, hR] at h
    exact h
  have hDf : (A * Astar - B * Bstar) * f =
      Polynomial.C (p : ℤ) * Φ * (Astar - B) := by
    have h1 : (A * f + B * g) * Astar =
        (Polynomial.C (p : ℤ) * Φ) * Astar := by
      rw [hmain]
    have h2 : (Astar * g + Bstar * f) * B =
        (Polynomial.C (p : ℤ) * Φ) * B := by rw [hrefl]
    calc (A * Astar - B * Bstar) * f
        = (A * f + B * g) * Astar - (Astar * g + Bstar * f) * B := by ring
      _ = (Polynomial.C (p : ℤ) * Φ) * Astar -
            (Polynomial.C (p : ℤ) * Φ) * B := by rw [h1, h2]
      _ = Polynomial.C (p : ℤ) * Φ * (Astar - B) := by ring
  have hnotf : ¬ Φ ∣ f := by
    intro hdiv
    have hle := Polynomial.natDegree_le_of_dvd hdiv hfne
    rw [hΦdeg, hfdeg] at hle
    omega
  have hdvd : Φ ∣ (A * Astar - B * Bstar) * f :=
    ⟨Polynomial.C (p : ℤ) * (Astar - B), by rw [hDf]; ring⟩
  have hDdiv : Φ ∣ (A * Astar - B * Bstar) := by
    rcases hΦprime.dvd_or_dvd hdvd with h | h
    · exact h
    · exact absurd h hnotf
  obtain ⟨Q, hQ⟩ := hDdiv
  have hQf : Q * f = Polynomial.C (p : ℤ) * (Astar - B) := by
    have h1 : Φ * (Q * f) =
        Φ * (Polynomial.C (p : ℤ) * (Astar - B)) := by
      calc Φ * (Q * f) = (Φ * Q) * f := by ring
        _ = (A * Astar - B * Bstar) * f := by rw [hQ]
        _ = Polynomial.C (p : ℤ) * Φ * (Astar - B) := hDf
        _ = Φ * (Polynomial.C (p : ℤ) * (Astar - B)) := by ring
    exact mul_left_cancel₀ hΦne h1
  have hAstar_eval : Astar.eval 1 = A.eval 1 := eval_one_reflect n A hAdeg
  have hBstar_eval : Bstar.eval 1 = B.eval 1 := eval_one_reflect n B hBdeg
  have hQeval : Q.eval 1 = A.eval 1 - B.eval 1 := by
    have hDeval : (A.eval 1 - B.eval 1) * (A.eval 1 + B.eval 1) =
        Φ.eval 1 * Q.eval 1 := by
      calc (A.eval 1 - B.eval 1) * (A.eval 1 + B.eval 1)
          = (A * Astar - B * Bstar).eval 1 := by
              simp only [Polynomial.eval_sub, Polynomial.eval_mul,
                hAstar_eval, hBstar_eval]
              ring
        _ = (Φ * Q).eval 1 := by rw [hQ]
        _ = Φ.eval 1 * Q.eval 1 := by rw [Polynomial.eval_mul]
    rw [hABeval, hΦeval] at hDeval
    have h' : (p : ℤ) * (A.eval 1 - B.eval 1) = (p : ℤ) * Q.eval 1 := by
      rw [mul_comm] at hDeval
      exact hDeval
    exact (mul_left_cancel₀ hpZne h').symm
  have hmapf_ne : Polynomial.map (Int.castRingHom (ZMod p)) f ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : (ZMod p)[X] => q.coeff 0) h0
    rw [Polynomial.coeff_map] at hc
    simp at hc
    exact hfcoeff0 hc
  have hdvd_AB : (p : ℤ) ∣ (A.eval 1 - B.eval 1) := by
    have hpz : ((p : ℤ) : ZMod p) = 0 := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (p : ℤ) p).mpr (dvd_refl _)
    have hpz' : (Int.castRingHom (ZMod p)) (p : ℤ) = 0 := by
      change ((p : ℤ) : ZMod p) = 0
      exact hpz
    have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hQf
    simp only [Polynomial.map_mul, Polynomial.map_C] at hmap
    rw [hpz', Polynomial.C_0, zero_mul] at hmap
    have hQmap : Polynomial.map (Int.castRingHom (ZMod p)) Q = 0 := by
      rcases mul_eq_zero.mp hmap with h | h
      · exact h
      · exact absurd h hmapf_ne
    have hQeval0 : (Polynomial.map (Int.castRingHom (ZMod p)) Q).eval 1 = 0 := by
      rw [hQmap]
      simp
    rw [Polynomial.eval_one_map] at hQeval0
    have hQcast : (((Q.eval 1 : ℤ)) : ZMod p) = 0 := by
      simpa using hQeval0
    have hQdvd : (p : ℤ) ∣ Q.eval 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (Q.eval 1) p).mp hQcast
    rw [← hQeval]
    exact hQdvd
  have hA_nonneg_eval : 0 ≤ A.eval 1 := eval_one_nonneg hAcoeff
  have hB_nonneg_eval : 0 ≤ B.eval 1 := eval_one_nonneg hBcoeff
  have hA_le_p : A.eval 1 ≤ (p : ℤ) := by
    rw [← hABeval]; linarith
  obtain ⟨k, hk⟩ := hdvd_AB
  have hk_eq : (p : ℤ) * (k + 1) = 2 * A.eval 1 := by
    have hb : B.eval 1 = (p : ℤ) - A.eval 1 := by linarith
    rw [hb] at hk
    linarith
  have hk_lower : 0 ≤ k + 1 := by
    by_contra h
    push_neg at h
    have : (p : ℤ) * (k + 1) < 0 := mul_neg_of_pos_of_neg hpZpos h
    omega
  have hk_upper : k + 1 ≤ 2 := by
    by_contra h
    push_neg at h
    have hlt : (2 : ℤ) < k + 1 := by omega
    have : (p : ℤ) * 2 < (p : ℤ) * (k + 1) :=
      mul_lt_mul_of_pos_left hlt hpZpos
    linarith
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  have hA_cases : A.eval 1 = 0 ∨ A.eval 1 = (p : ℤ) := by
    rcases hk_cases with h | h | h
    · left; rw [h] at hk_eq; linarith
    · rw [h] at hk_eq; omega
    · right; rw [h] at hk_eq; linarith
  have hgne : g ≠ 0 := by
    intro h
    have hg_eval : g.eval 1 = (p : ℤ) := by
      change (Polynomial.reflect d f).eval 1 = (p : ℤ)
      rw [eval_one_reflect d f (by omega)]
      exact hfeval
    rw [h] at hg_eval
    simp at hg_eval
    omega
  have hg_not_dvd : ¬ Φ ∣ g := by
    intro hdiv
    have hle := Polynomial.natDegree_le_of_dvd hdiv hgne
    rw [hΦdeg] at hle
    omega
  rcases hA_cases with hA0 | hAp
  · have hAeq0 : A = 0 := eq_zero_of_eval_one_eq_zero hAcoeff hA0
    have hB_eval : B.eval 1 = (p : ℤ) := by linarith
    have hBne : B ≠ 0 := by
      intro h; rw [h] at hB_eval; simp at hB_eval; omega
    have hmainB : B * g = Polynomial.C (p : ℤ) * Φ := by
      have := hmain
      rw [hAeq0, zero_mul, zero_add] at this
      exact this
    have hdvdBg : Φ ∣ B * g :=
      ⟨Polynomial.C (p : ℤ), by rw [hmainB]; ring⟩
    rcases hΦprime.dvd_or_dvd hdvdBg with hBdiv | hgdiv
    · have hle := Polynomial.natDegree_le_of_dvd hBdiv hBne
      rw [hΦdeg] at hle
      have := hBdeg
      omega
    · exact hg_not_dvd hgdiv
  · have hB0 : B.eval 1 = 0 := by linarith
    have hBeq0 : B = 0 := eq_zero_of_eval_one_eq_zero hBcoeff hB0
    have hAne : A ≠ 0 := by
      intro h; rw [h] at hAp; simp at hAp; omega
    have hmainA : A * f = Polynomial.C (p : ℤ) * Φ := by
      have := hmain
      rw [hBeq0, zero_mul, add_zero] at this
      exact this
    have hdvdAf : Φ ∣ A * f :=
      ⟨Polynomial.C (p : ℤ), by rw [hmainA]; ring⟩
    rcases hΦprime.dvd_or_dvd hdvdAf with hAdiv | hfdiv
    · have hle := Polynomial.natDegree_le_of_dvd hAdiv hAne
      rw [hΦdeg] at hle
      have := hAdeg
      omega
    · exact hnotf hfdiv

set_option maxHeartbeats 1000000 in
/-- If all swap flags are equal and the spans are small, no tiling exists. -/
theorem tiling_impossible_same_swap {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {P : Finset Cell} (hcard : P.card = p) (hsub : P ⊆ board p)
    (m : Fin p → Motion) (v : Fin p → Cell)
    (hfits : ∀ j, copy P (m j) (v j) ⊆ board p)
    (hdisj : ∀ i j, i ≠ j → copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅)
    (hcover : ∀ x, x ∈ board p → ∃ j, x ∈ copy P (m j) (v j))
    (hswapEq : ∀ i j, (m i).swap = (m j).swap)
    (hbound : ∀ a ∈ P, ∀ b ∈ P,
      a.1 - b.1 < (p : ℤ) - 1 ∧ a.2 - b.2 < (p : ℤ) - 1) :
    False := by
  classical
  have hp_pos : 0 < p := hp.pos
  let i0 : Fin p := ⟨0, hp_pos⟩
  let s : Bool := (m i0).swap
  have hswap_all : ∀ i, (m i).swap = s := fun i => hswapEq i i0
  let coord : Cell → ℤ := fun c => if s then c.2 else c.1
  let other : Cell → ℤ := fun c => if s then c.1 else c.2
  have hPne : P.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hp_pos)
  obtain ⟨cmin, hcmin, hmin_le⟩ := Finset.exists_min_image P coord hPne
  obtain ⟨cmax, hcmax, hmax_le⟩ := Finset.exists_max_image P coord hPne
  set xmin : ℤ := coord cmin
  set xmax : ℤ := coord cmax
  have hxmax_le : ∀ c ∈ P, coord c ≤ xmax := fun c hc => hmax_le c hc
  have hxle : xmin ≤ xmax := hxmax_le cmin hcmin
  let d : ℕ := (xmax - xmin).toNat
  have hd_cast : (d : ℤ) = xmax - xmin := Int.toNat_of_nonneg (by omega)
  have hcoord_bounds : ∀ c ∈ P, 0 ≤ coord c ∧ coord c < (p : ℤ) := by
    intro c hc
    have hb := (OMA.TranslationA363381.mem_board_iff.mp (hsub hc))
    dsimp [coord]
    split_ifs <;> omega
  have hother_bounds : ∀ c ∈ P, 0 ≤ other c ∧ other c < (p : ℤ) := by
    intro c hc
    have hb := (OMA.TranslationA363381.mem_board_iff.mp (hsub hc))
    dsimp [other]
    split_ifs <;> omega
  have hd_lt_int : xmax - xmin < (p : ℤ) - 1 := by
    have hb := hbound cmax hcmax cmin hcmin
    dsimp [xmin, xmax, coord] at hb ⊢
    by_cases hs : s
    · simp [hs] at hb ⊢
      exact hb.2
    · simp [hs] at hb ⊢
      exact hb.1
  have hd_lt : d < p - 1 := by
    have hdpZ : (d : ℤ) < ((p - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, hd_cast]
      exact hd_lt_int
    exact_mod_cast hdpZ
  have hd_pos : 1 ≤ d := by
    by_contra hlt
    have hd0 : d = 0 := by omega
    have hdx_eq : xmax = xmin := by
      have h0 : (d : ℤ) = 0 := by rw [hd0]; simp
      rw [hd_cast] at h0
      omega
    have hcoord_eq : ∀ c ∈ P, coord c = xmin := by
      intro c hc
      have h1 := hmin_le c hc
      have h2 := hmax_le c hc
      omega
    have hinj_other : Set.InjOn other (P : Set Cell) := by
      intro a ha b hb hab
      have hca := hcoord_eq a ha
      have hcb := hcoord_eq b hb
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      dsimp [coord, other] at hca hcb hab
      by_cases hs : s
      · simp [hs] at hca hcb hab
        exact Prod.ext (by omega) (by omega)
      · simp [hs] at hca hcb hab
        exact Prod.ext (by omega) (by omega)
    let Y : Finset ℕ := P.image (fun c => (other c).toNat)
    have hinjNat : Set.InjOn (fun c => (other c).toNat) (P : Set Cell) := by
      intro a ha b hb hEq
      apply hinj_other ha hb
      have h0a := (hother_bounds a ha).1
      have h0b := (hother_bounds b hb).1
      have hcast : ((other a).toNat : ℤ) = ((other b).toNat : ℤ) := by
        exact_mod_cast hEq
      rw [Int.toNat_of_nonneg h0a, Int.toNat_of_nonneg h0b] at hcast
      exact hcast
    have hYcard : Y.card = p := by
      dsimp [Y]
      rw [Finset.card_image_of_injOn hinjNat]
      exact hcard
    have hYsub : Y ⊆ Finset.range p := by
      intro n hn
      rw [Finset.mem_image] at hn
      obtain ⟨c, hc, rfl⟩ := hn
      rw [Finset.mem_range]
      have hb := hother_bounds c hc
      have hnat : ((other c).toNat : ℤ) = other c := Int.toNat_of_nonneg hb.1
      have : ((other c).toNat : ℤ) < (p : ℤ) := by omega
      exact_mod_cast this
    have hYeq : Y = Finset.range p := by
      apply Finset.eq_of_subset_of_card_le hYsub
      simp [hYcard]
    have h0mem : 0 ∈ Y := by
      rw [hYeq]
      exact Finset.mem_range.mpr hp_pos
    have hpmem : p - 1 ∈ Y := by
      rw [hYeq]
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.mem_image] at h0mem hpmem
    obtain ⟨c0, hc0, hc0eq⟩ := h0mem
    obtain ⟨c1, hc1, hc1eq⟩ := hpmem
    have hc0val : other c0 = 0 := by
      have hb := (hother_bounds c0 hc0).1
      have hcast : ((other c0).toNat : ℤ) = 0 := by rw [hc0eq]; simp
      rw [Int.toNat_of_nonneg hb] at hcast
      exact hcast
    have hc1val : other c1 = (p : ℤ) - 1 := by
      have hb := (hother_bounds c1 hc1).1
      have hcast : ((other c1).toNat : ℤ) = ((p - 1 : ℕ) : ℤ) := by rw [hc1eq]
      rw [Int.toNat_of_nonneg hb, Nat.cast_sub (by omega : 1 ≤ p),
        Nat.cast_one] at hcast
      exact hcast
    have hb := hbound c1 hc1 c0 hc0
    have hsval : other c1 - other c0 = (p : ℤ) - 1 := by rw [hc1val, hc0val]; ring
    dsimp [coord, other] at hsval
    by_cases hs : s
    · simp [hs] at hsval hb
      omega
    · simp [hs] at hsval hb
      omega
  let t : Cell → ℕ := fun c => (coord c - xmin).toNat
  have ht_cast : ∀ c ∈ P, (t c : ℤ) = coord c - xmin := by
    intro c hc
    dsimp [t]
    exact Int.toNat_of_nonneg (by have := hmin_le c hc; omega)
  have ht_le : ∀ c ∈ P, t c ≤ d := by
    intro c hc
    have hc_le : coord c - xmin ≤ xmax - xmin := by
      have := hmax_le c hc
      omega
    have hcast : (t c : ℤ) ≤ (d : ℤ) := by
      rw [ht_cast c hc, hd_cast]
      exact hc_le
    exact_mod_cast hcast
  have ht_cmin : t cmin = 0 := by
    dsimp [t]
    have h : coord cmin - xmin = 0 := by dsimp [xmin]; ring
    rw [h]
    simp
  have ht_cmax : t cmax = d := by
    have h := ht_cast cmax hcmax
    apply Nat.cast_injective (R := ℤ)
    rw [h]
  let f : ℤ[X] := ∑ c ∈ P, (X : ℤ[X]) ^ t c
  let g : ℤ[X] := ∑ c ∈ P, (X : ℤ[X]) ^ (d - t c)
  have hf_eval : f.eval 1 = (p : ℤ) := by
    dsimp [f]
    rw [OMA.TranslationA363381.eval_sum_X_pow_one]
    exact_mod_cast hcard
  have hf_coeff0_formula : f.coeff 0 =
      ∑ c ∈ P, (if t c = 0 then (1 : ℤ) else 0) := by
    dsimp [f]
    exact OMA.TranslationA363381.coeff_sum_X_pow P t 0
  have hf_coeff0_ge : (1 : ℤ) ≤ f.coeff 0 := by
    rw [hf_coeff0_formula]
    have hnn : ∀ c ∈ P, 0 ≤ (if t c = 0 then (1 : ℤ) else 0) := by
      intro c hc; split_ifs <;> norm_num
    have hterm : (if t cmin = 0 then (1 : ℤ) else 0) = 1 := by
      rw [ht_cmin]; norm_num
    have := Finset.single_le_sum (s := P)
      (f := fun c => if t c = 0 then (1 : ℤ) else 0) hnn hcmin
    rw [hterm] at this
    exact this
  have hf_coeff0_le : f.coeff 0 ≤ (p : ℤ) - 1 := by
    rw [hf_coeff0_formula]
    have hterm : (if t cmax = 0 then (1 : ℤ) else 0) = 0 := by
      have hne : t cmax ≠ 0 := by rw [ht_cmax]; omega
      simp [hne]
    rw [← Finset.add_sum_erase P
      (fun c => if t c = 0 then (1 : ℤ) else 0) hcmax]
    rw [hterm, zero_add]
    calc ∑ c ∈ P.erase cmax, (if t c = 0 then (1 : ℤ) else 0)
        ≤ ∑ _c ∈ P.erase cmax, (1 : ℤ) := by
          apply Finset.sum_le_sum
          intro c hc
          split_ifs <;> norm_num
      _ = ((P.erase cmax).card : ℤ) := by simp
      _ = ((p - 1 : ℕ) : ℤ) := by
          rw [Finset.card_erase_of_mem hcmax, hcard]
      _ = (p : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hfcoeff0 : (f.coeff 0 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : (p : ℤ) ∣ f.coeff 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (f.coeff 0) p).mp h
    have hpZpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
    rcases hdvd with ⟨k, hk⟩
    have hkpos : 0 < k := by
      by_contra hk0
      push_neg at hk0
      have : (p : ℤ) * k ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpZpos) hk0
      omega
    have hk1 : (1 : ℤ) ≤ k := by omega
    have hge : (p : ℤ) ≤ (p : ℤ) * k := by
      have := mul_le_mul_of_nonneg_left hk1 (le_of_lt hpZpos)
      simpa using this
    omega
  have hfdeg : f.natDegree = d := by
    apply le_antisymm
    · dsimp [f]
      exact OMA.TranslationA363381.natDegree_sum_X_pow_le P t d ht_le
    · apply le_natDegree_of_ne_zero
      have hpos : 0 < f.coeff d := by
        have hformula : f.coeff d =
            ∑ c ∈ P, (if t c = d then (1 : ℤ) else 0) := by
          dsimp [f]
          exact OMA.TranslationA363381.coeff_sum_X_pow P t d
        rw [hformula]
        have hnn : ∀ c ∈ P, 0 ≤ (if t c = d then (1 : ℤ) else 0) := by
          intro c hc; split_ifs <;> norm_num
        have hterm : (if t cmax = d then (1 : ℤ) else 0) = 1 := by
          rw [ht_cmax]; norm_num
        have := Finset.single_le_sum (s := P)
          (f := fun c => if t c = d then (1 : ℤ) else 0) hnn hcmax
        rw [hterm] at this
        linarith
      linarith
  have hg_reflect : g = Polynomial.reflect d f := by
    apply Polynomial.ext
    intro k
    dsimp [g]
    rw [OMA.TranslationA363381.coeff_sum_X_pow, Polynomial.coeff_reflect]
    by_cases hk : k ≤ d
    · rw [Polynomial.revAt_le hk]
      have hfcoeff : f.coeff (d - k) =
          ∑ c ∈ P, (if t c = d - k then (1 : ℤ) else 0) := by
        dsimp [f]
        exact OMA.TranslationA363381.coeff_sum_X_pow P t (d - k)
      rw [hfcoeff]
      apply Finset.sum_congr rfl
      intro c hc
      have htc := ht_le c hc
      by_cases h1 : d - t c = k
      · have h2 : t c = d - k := by omega
        rw [if_pos h1, if_pos h2]
      · have h2 : t c ≠ d - k := by omega
        rw [if_neg h1, if_neg h2]
    · have hkgt : d < k := by omega
      rw [Polynomial.revAt_eq_self_of_lt hkgt]
      have hfzero : f.coeff k = 0 := by
        have hformula : f.coeff k =
            ∑ c ∈ P, (if t c = k then (1 : ℤ) else 0) := by
          dsimp [f]
          exact OMA.TranslationA363381.coeff_sum_X_pow P t k
        rw [hformula]
        apply Finset.sum_eq_zero
        intro c hc
        have htc := ht_le c hc
        have : t c ≠ k := by omega
        simp [this]
      rw [hfzero]
      apply Finset.sum_eq_zero
      intro c hc
      have htc := ht_le c hc
      have hne : d - t c ≠ k := by omega
      simp [hne]
  let off : Fin p → ℤ := fun i =>
    if (m i).negx then (v i).1 - xmax else (v i).1 + xmin
  have hmove_fst : ∀ (i : Fin p) (c : Cell),
      ((m i).move c).1 = if (m i).negx then - coord c else coord c := by
    intro i c
    have hsw := hswap_all i
    cases hmi : m i with
    | mk sw nx ny =>
      have hsw' : sw = s := by
        have h := hsw
        rw [hmi] at h
        simpa using h
      rw [hsw']
      cases hsr : s <;> cases hnxr : nx <;> simp [Motion.move, coord, hsr, hnxr]
  have himg_fst : ∀ (i : Fin p) (c : Cell), c ∈ P →
      ((m i).move c + v i).1 =
        off i + (if (m i).negx then ((d - t c : ℕ) : ℤ) else (t c : ℤ)) := by
    intro i c hc
    have h1 := hmove_fst i c
    have htc := ht_cast c hc
    have hdle := ht_le c hc
    have hsubcast : ((d - t c : ℕ) : ℤ) = (d : ℤ) - (t c : ℤ) := Nat.cast_sub hdle
    have hcoordc : coord c = xmin + (t c : ℤ) := by omega
    rw [Prod.fst_add, h1]
    dsimp [off]
    by_cases hneg : (m i).negx
    · simp [hneg]
      rw [hsubcast]
      omega
    · simp [hneg]
      omega
  have hcol_bounds : ∀ (i : Fin p) (c : Cell), c ∈ P →
      0 ≤ ((m i).move c + v i).1 ∧ ((m i).move c + v i).1 < (p : ℤ) := by
    intro i c hc
    have hcell : (m i).move c + v i ∈ copy P (m i) (v i) := by
      rw [copy]
      exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
    have hb := OMA.TranslationA363381.mem_board_iff.mp (hfits i hcell)
    exact ⟨hb.1, hb.2.1⟩
  have hoff_bounds : ∀ i : Fin p,
      0 ≤ off i ∧ off i + (d : ℤ) ≤ (p : ℤ) - 1 := by
    intro i
    have hbmin := hcol_bounds i cmin hcmin
    have hbmax := hcol_bounds i cmax hcmax
    by_cases hneg : (m i).negx
    · have hoff_min : ((m i).move cmin + v i).1 = off i + (d : ℤ) := by
        have h := himg_fst i cmin hcmin
        rw [ht_cmin] at h
        simp [hneg] at h
        exact h
      have hoff_max : ((m i).move cmax + v i).1 = off i := by
        have h := himg_fst i cmax hcmax
        rw [ht_cmax] at h
        simp [hneg] at h
        exact h
      constructor <;> omega
    · have hoff_min : ((m i).move cmin + v i).1 = off i := by
        have h := himg_fst i cmin hcmin
        rw [ht_cmin] at h
        simp [hneg] at h
        exact h
      have hoff_max : ((m i).move cmax + v i).1 = off i + (d : ℤ) := by
        have h := himg_fst i cmax hcmax
        rw [ht_cmax] at h
        simp [hneg] at h
        exact h
      constructor <;> omega
  have hdn_cast : ((p - 1 - d : ℕ) : ℤ) = (p : ℤ) - 1 - (d : ℤ) := by
    rw [Nat.cast_sub (show d ≤ p - 1 by omega),
      Nat.cast_sub (show 1 ≤ p by omega)]
    push_cast
    ring
  let A : ℤ[X] := ∑ i : Fin p,
    if (m i).negx then 0 else (X : ℤ[X]) ^ (off i).toNat
  let B : ℤ[X] := ∑ i : Fin p,
    if (m i).negx then (X : ℤ[X]) ^ (off i).toNat else 0
  have hAdeg : A.natDegree ≤ p - 1 - d := by
    dsimp [A]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    by_cases hneg : (m i).negx
    · rw [if_pos hneg]; simp
    · rw [if_neg hneg]
      rw [Polynomial.natDegree_X_pow]
      have hb := hoff_bounds i
      have hleZ : ((off i).toNat : ℤ) ≤ ((p - 1 - d : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hb.1, hdn_cast]
        omega
      exact_mod_cast hleZ
  have hBdeg : B.natDegree ≤ p - 1 - d := by
    dsimp [B]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    by_cases hneg : (m i).negx
    · rw [if_pos hneg]
      rw [Polynomial.natDegree_X_pow]
      have hb := hoff_bounds i
      have hleZ : ((off i).toNat : ℤ) ≤ ((p - 1 - d : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hb.1, hdn_cast]
        omega
      exact_mod_cast hleZ
    · rw [if_neg hneg]; simp
  have hAcoeff : ∀ n, 0 ≤ A.coeff n := by
    intro n
    dsimp [A]
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_nonneg
    intro i hi
    by_cases hneg : (m i).negx
    · rw [if_pos hneg]; simp
    · rw [if_neg hneg]
      rw [Polynomial.coeff_X_pow]
      split_ifs <;> norm_num
  have hBcoeff : ∀ n, 0 ≤ B.coeff n := by
    intro n
    dsimp [B]
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_nonneg
    intro i hi
    by_cases hneg : (m i).negx
    · rw [if_pos hneg]
      rw [Polynomial.coeff_X_pow]
      split_ifs <;> norm_num
    · rw [if_neg hneg]; simp
  have hAeval : A.eval 1 = ∑ i : Fin p,
      (if (m i).negx then (0 : ℤ) else 1) := by
    dsimp [A]
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hneg : (m i).negx <;> simp [hneg]
  have hBeval : B.eval 1 = ∑ i : Fin p,
      (if (m i).negx then (1 : ℤ) else 0) := by
    dsimp [B]
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hneg : (m i).negx <;> simp [hneg]
  have hABeval : A.eval 1 + B.eval 1 = (p : ℤ) := by
    rw [hAeval, hBeval, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin p, (if (m i).negx then (0 : ℤ) else 1) +
        (if (m i).negx then (1 : ℤ) else 0) = 1 := by
      intro i; by_cases h : (m i).negx <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    simp
  have hexp_false : ∀ (i : Fin p) (c : Cell), c ∈ P → ¬ (m i).negx →
      (((m i).move c + v i).1).toNat = (off i).toNat + t c := by
    intro i c hc hneg
    have h := himg_fst i c hc
    rw [if_neg hneg] at h
    have hcol := (hcol_bounds i c hc).1
    have hoff := (hoff_bounds i).1
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [Int.toNat_of_nonneg hcol, h, Int.toNat_of_nonneg hoff]
  have hexp_true : ∀ (i : Fin p) (c : Cell), c ∈ P → (m i).negx →
      (((m i).move c + v i).1).toNat = (off i).toNat + (d - t c) := by
    intro i c hc hneg
    have h := himg_fst i c hc
    rw [if_pos hneg] at h
    have hcol := (hcol_bounds i c hc).1
    have hoff := (hoff_bounds i).1
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [Int.toNat_of_nonneg hcol, h, Int.toNat_of_nonneg hoff,
      Nat.cast_sub (ht_le c hc)]
  have hinner : ∀ i : Fin p,
      (∑ c ∈ P, (X : ℤ[X]) ^ (((m i).move c + v i).1).toNat)
        = if (m i).negx then (X : ℤ[X]) ^ (off i).toNat * g
          else (X : ℤ[X]) ^ (off i).toNat * f := by
    intro i
    by_cases hneg : (m i).negx
    · rw [if_pos hneg]
      dsimp [g]
      calc ∑ c ∈ P, (X : ℤ[X]) ^ (((m i).move c + v i).1).toNat
          = ∑ c ∈ P, (X : ℤ[X]) ^ ((off i).toNat + (d - t c)) := by
              apply Finset.sum_congr rfl
              intro c hc
              rw [hexp_true i c hc hneg]
        _ = ∑ c ∈ P, (X : ℤ[X]) ^ (off i).toNat * (X : ℤ[X]) ^ (d - t c) := by
              apply Finset.sum_congr rfl
              intro c hc
              rw [pow_add]
        _ = (X : ℤ[X]) ^ (off i).toNat *
              ∑ c ∈ P, (X : ℤ[X]) ^ (d - t c) := by
              rw [Finset.mul_sum]
    · rw [if_neg hneg]
      dsimp [f]
      calc ∑ c ∈ P, (X : ℤ[X]) ^ (((m i).move c + v i).1).toNat
          = ∑ c ∈ P, (X : ℤ[X]) ^ ((off i).toNat + t c) := by
              apply Finset.sum_congr rfl
              intro c hc
              rw [hexp_false i c hc hneg]
        _ = ∑ c ∈ P, (X : ℤ[X]) ^ (off i).toNat * (X : ℤ[X]) ^ t c := by
              apply Finset.sum_congr rfl
              intro c hc
              rw [pow_add]
        _ = (X : ℤ[X]) ^ (off i).toNat *
              ∑ c ∈ P, (X : ℤ[X]) ^ t c := by
              rw [Finset.mul_sum]
  have hcol_sum :
      (∑ i : Fin p, ∑ c ∈ P, (X : ℤ[X]) ^ (((m i).move c + v i).1).toNat)
        = ∑ x ∈ board p, (X : ℤ[X]) ^ x.1.toNat := by
    have hper : ∀ i : Fin p,
        (∑ c ∈ P, (X : ℤ[X]) ^ (((m i).move c + v i).1).toNat)
          = ∑ x ∈ copy P (m i) (v i), (X : ℤ[X]) ^ x.1.toNat := by
      intro i
      dsimp [copy]
      rw [Finset.sum_image (fun a _ha b _hb hEq => by
        apply OMA.TranslationA363381.move_injective (m i)
        exact add_right_cancel hEq)]
      simp only [Prod.fst_add]
    simp_rw [hper]
    have hdisjSet : Set.PairwiseDisjoint
        (↑(Finset.univ : Finset (Fin p))) (fun i => copy P (m i) (v i)) := by
      intro i _ j _ hij
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      have hmem : x ∈ copy P (m i) (v i) ∩ copy P (m j) (v j) :=
        Finset.mem_inter.mpr ⟨hxi, hxj⟩
      rw [hdisj i j hij] at hmem
      exact Finset.notMem_empty x hmem
    have hcover_union : (Finset.univ : Finset (Fin p)).biUnion
        (fun i => copy P (m i) (v i)) = board p := by
      ext x
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨i, _, hx⟩; exact hfits i hx
      · intro hx
        obtain ⟨i, hi⟩ := hcover x hx
        exact ⟨i, Finset.mem_univ i, hi⟩
    rw [← hcover_union, Finset.sum_biUnion hdisjSet]
  have hAB_split :
      (∑ i : Fin p, (if (m i).negx then
          (X : ℤ[X]) ^ (off i).toNat * g
        else (X : ℤ[X]) ^ (off i).toNat * f)) = A * f + B * g := by
    have hA' : A * f = ∑ i : Fin p,
        (if (m i).negx then (0 : ℤ[X]) else (X : ℤ[X]) ^ (off i).toNat) * f := by
      dsimp [A]
      rw [Finset.sum_mul]
    have hB' : B * g = ∑ i : Fin p,
        (if (m i).negx then (X : ℤ[X]) ^ (off i).toNat else 0) * g := by
      dsimp [B]
      rw [Finset.sum_mul]
    rw [hA', hB', ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hneg : (m i).negx <;> simp [hneg]
  have hmain : A * f + B * Polynomial.reflect d f =
      Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ := by
    have hsum_eq :
        (∑ i : Fin p, ∑ c ∈ P, (X : ℤ[X]) ^ (((m i).move c + v i).1).toNat)
          = A * f + B * g := by
      simp_rw [hinner]
      exact hAB_split
    have hg : A * f + B * g =
        Polynomial.C (p : ℤ) * Polynomial.cyclotomic p ℤ := by
      rw [← hsum_eq, hcol_sum]
      exact OMA.TranslationA363381.board_x_poly hp
    rw [← hg_reflect]
    exact hg
  exact one_dim_obstruction hp hodd hfdeg hd_pos hd_lt hf_eval hfcoeff0
    hAdeg hBdeg hAcoeff hBcoeff hABeval hmain

end OMA.ProofA363381

set_option maxHeartbeats 1000000 in
theorem OMA.solution :
    OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro p hp150 hpPrime hpOdd P hPatt hbound
  rcases hPatt with ⟨hcard, hsub, m, v, hfits, hdisj, hcover, hswap, _hnotsame⟩
  have hswap' : ∀ i j, (m i).swap = (m j).swap := hswap
  exact False.elim (OMA.ProofA363381.tiling_impossible_same_swap hpPrime hpOdd
    hcard hsub m v hfits hdisj hcover hswap' hbound)
