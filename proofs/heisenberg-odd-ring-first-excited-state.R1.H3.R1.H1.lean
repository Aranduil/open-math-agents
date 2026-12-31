import OMAReductions.R_heisenberg_odd_ring_first_excited_state_R1_H3_R1
import Mathlib

/-!
A bound for the total spin of the ground level of odd Heisenberg rings of half-integer spins

Let N ≥ 7 be odd, let d = 2s + 1 ≥ 2 be even, and let H = 2 ∑ S_i · S_{i+1} on the ring. Then H has a
least level g. If a nonzero vector v satisfies Hv = gv and (∑ S_i)² v = cv with c real, then
4c < N(N − 1)(d − 1). In terms of the total spin S this is S(S + 1) < N(N − 1)s/2.

Scope
This proves H1 of the split. It does not settle H2 or H3, and it does not settle the dimension of the
ground level. The largest total spin is Ns, so for fixed N and large s the bound leaves only total
spins of order √s. For d = 2 it excludes only the total spin N/2.

Credit
The result follows from two published bounds. H.-J. Schmidt, J. Schnack and M. Luban, Bounding and approximating
parabolas for the spectrum of Heisenberg spin systems (2001, arXiv cond-mat/0101228), Theorem 1, bound the energies
at total spin S from below. K. Bärwinkel, H.-J. Schmidt and J. Schnack, Improved upper and lower energy bounds for
antiferromagnetic Heisenberg spin systems (2003, arXiv cond-mat/0210458), inequality (21), bound the least energy at
each magnetization from above, with a trial state of the same kind as the one used here. Comparing the two at
magnetization 1/2 gives the inequality below. The proofs here are written out again for Lean.
The passage to polynomial hopping amplitudes goes back to F. J. Dyson (1956) and S. V. Maleev
(1958). The matrix lemmas that come with the split are adapted from the proof of step R1.H2 in this
library. The trial state estimate is adapted from the submitter's proof on the k-rule for odd
rings. No priority is claimed.

Outline
Let κ = cos(π/N). On an odd ring the least eigenvalue of the neighbour coupling is −2κ, attained at
the two wave numbers nearest to π, while the constant mode has eigenvalue 2. A discrete Fourier
transform of the vectors S_i v therefore gives, at total spin square c,
  g ≥ −2κN s(s + 1) + 2(1 + κ)c/N.
In the sector of magnetization 1/2 take the spiral state with binomial weights and phases
exp(2πi h ∑ k σ_k/N), h = (N + 1)/2. Its energy is found exactly with Vandermonde sums and gives
  g ≤ −2κN s² − (1 + κ)s.
Comparing the two, and using κ < 1, gives the bound.
-/

section
open Matrix BigOperators
open OMA.S_heisenberg_odd_ring_first_excited_state
namespace RingSpin

/-- Half of the ring Hamiltonian. -/
noncomputable def ham (N d : ℕ) : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ :=
  ∑ i : Fin N, exchange d i (finRotate N i)

theorem site_apply {N d : ℕ} (i : Fin N) (M : Matrix (Fin d) (Fin d) ℂ)
    (σ τ : Fin N → Fin d) :
  atSite i M σ τ = if ∀ k, k ≠ i → σ k = τ k then M (σ i) (τ i) else 0 := rfl

theorem site_prod {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (M L : Matrix (Fin d) (Fin d) ℂ) (σ τ : Fin N → Fin d) :
    (atSite i M * atSite j L) σ τ =
    if ∀ k, k ≠ i → k ≠ j → σ k = τ k then M (σ i) (τ i) * L (σ j) (τ j) else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · rw [if_pos h]
    let ρ := Function.update σ i (τ i)
    rw [Finset.sum_eq_single ρ]
    · rw [site_apply, site_apply, if_pos, if_pos]
      · simp [ρ, Function.update_of_ne hij.symm]
      · intro k hkj
        by_cases hki : k = i
        · subst k; simp [ρ]
        · simp [ρ, Function.update_of_ne hki, h k hki hkj]
      · intro k hki
        simp [ρ, Function.update_of_ne hki]
    · intro w _ hw
      rw [site_apply, site_apply]
      split_ifs with h1 h2 <;> try simp
      · exfalso; apply hw
        funext k
        by_cases hk : k = i
        · subst k
          simp [ρ, h2 i hij]
        · simp [ρ, Function.update_of_ne hk, ← h1 k hk]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro w _
    rw [site_apply, site_apply]
    split_ifs with h1 h2 <;> try simp
    · exfalso; exact h (fun k hki hkj => (h1 k hki).trans (h2 k hkj))

theorem exchange_apply {N d : ℕ} (i j : Fin N) (hij : i ≠ j) (σ τ : Fin N → Fin d) :
    exchange d i j σ τ =
    (if σ = τ then (((d : ℂ)-1)/2 - (σ i : ℕ)) * (((d : ℂ)-1)/2 - (σ j : ℕ)) else 0) +
    (if ∀ k, k ≠ i → k ≠ j → σ k = τ k then
      (2 : ℂ)⁻¹ * (sp d (σ i) (τ i) * sm d (σ j) (τ j) +
                     sm d (σ i) (τ i) * sp d (σ j) (τ j)) else 0) := by
  classical
  simp only [exchange, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, site_prod i j hij]
  by_cases h : ∀ k, k ≠ i → k ≠ j → σ k = τ k
  · simp only [if_pos h]
    congr 1
    unfold sz
    simp only [Matrix.diagonal_apply]
    by_cases hσ : σ = τ
    · subst τ; simp
    · rw [if_neg hσ]
      by_cases hi : σ i = τ i
      · have hj : σ j ≠ τ j := by
          intro he; apply hσ; funext k
          by_cases hik : k = i
          · subst k; exact hi
          by_cases hjk : k = j
          · subst k; exact he
          exact h k hik hjk
        simp [hi, hj]
      · simp [hi]
  · have hσ : σ ≠ τ := fun he => h (by subst τ; simp)
    simp [h, hσ]

theorem ring_nofix {N : ℕ} (hN : 2 ≤ N) (i : Fin N) : i ≠ finRotate N i := by
  have : NeZero N := ⟨by omega⟩
  rw [finRotate_apply]
  intro he
  have hh := congrArg Fin.val he
  simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < N by omega)] at hh
  have hi := i.isLt
  by_cases h : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt h] at hh; omega
  · have hs : i.val + 1 = N := by omega
    rw [hs, Nat.mod_self] at hh; omega

theorem sm_transpose {d : ℕ} (a b : Fin d) : sm d a b = sp d b a := by
  simp only [sm,Matrix.conjTranspose_apply,sp,Matrix.of_apply]
  split_ifs <;> simp

theorem sp_conj {d : ℕ} (a b : Fin d) : star (sp d a b) = sp d a b := by
  simp only [sp, Matrix.of_apply]
  split_ifs <;> simp

theorem exchange_symm {N d : ℕ} (i j : Fin N) (hij : i ≠ j)
    (σ τ : Fin N → Fin d) : exchange d i j σ τ = star (exchange d i j τ σ) := by
  classical
  have heq : (∀ k, k ≠ i → k ≠ j → σ k = τ k) ↔ (∀ k, k ≠ i → k ≠ j → τ k = σ k) :=
    ⟨fun h k hki hkj => (h k hki hkj).symm,fun h k hki hkj => (h k hki hkj).symm⟩
  rw [exchange_apply i j hij,exchange_apply i j hij]
  by_cases h : σ = τ
  · subst τ
    simp [sm_transpose,sp_conj,star_add,star_mul]
    ring
  · have h' := Ne.symm h
    by_cases hh : ∀ k, k ≠ i → k ≠ j → σ k = τ k
    · simp only [if_neg h, if_neg h', if_pos hh, if_pos (heq.mp hh),zero_add,sm_transpose,
        star_mul, star_add,sp_conj]
      norm_num
      ring
    · simp [h,h',hh,heq.not.mp hh]

theorem ham_hermitian {N d : ℕ} (hN : 2 ≤ N) : (ham N d).IsHermitian := by
  change (ham N d)ᴴ = ham N d
  ext σ τ
  simp only [Matrix.conjTranspose_apply,ham,Matrix.sum_apply]
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (exchange_symm i _ (ring_nofix hN i) σ τ).symm

variable {N : ℕ} [NeZero N]

noncomputable def ch (j : ZMod N) : ℂ := ZMod.stdAddChar j

theorem ch_add (i j : ZMod N) : ch (i + j) = ch i * ch j := AddChar.map_add_eq_mul _ _ _

theorem ch_zero : ch (0 : ZMod N) = 1 := AddChar.map_zero_eq_one _

theorem ch_norm (j : ZMod N) : ‖ch j‖ = 1 := by
  unfold ch; exact Circle.norm_coe _

theorem ch_star (j : ZMod N) : star (ch j) = ch (-j) := by
  have h : ch j * ch (-j) = 1 := by rw [← ch_add, add_neg_cancel, ch_zero]
  have h2 : star (ch j) * ch j = 1 := by
    change (starRingEnd ℂ) (ch j) * ch j = 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ch_norm]; norm_num
  calc star (ch j) = star (ch j) * (ch j * ch (-j)) := by rw [h, mul_one]
    _ = ch (-j) := by rw [← mul_assoc, h2, one_mul]

theorem ch_inj {i j : ZMod N} (h : ch i = ch j) : i = j :=
  ZMod.injective_stdAddChar h

theorem sum_ch (j : ZMod N) : ∑ x : ZMod N, ch (x * j) = if j = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp [ch_zero, ZMod.card]
  · have h1 : ch j ≠ 1 := fun hh => h (ch_inj (hh.trans ch_zero.symm))
    have h2 : ∑ x : ZMod N, ch (x * j) = ch j * ∑ x : ZMod N, ch (x * j) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Equiv.coe_addRight, add_mul, one_mul, ch_add, mul_comm]
    have h3 : (ch j - 1) * ∑ x : ZMod N, ch (x * j) = 0 := by rw [sub_mul, ← h2]; ring
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h1)

noncomputable def cs (j : ZMod N) : ℝ := (ch j).re

theorem ch_add_neg (j : ZMod N) : ch j + ch (-j) = ((2 * cs j : ℝ) : ℂ) := by
  rw [← ch_star]
  have := Complex.add_conj (ch j)
  change ch j + (starRingEnd ℂ) (ch j) = _
  rw [this]; rfl

theorem cs_neg (j : ZMod N) : cs (-j) = cs j := by
  unfold cs; rw [← ch_star]; exact Complex.conj_re _

theorem ch_int (z : ℤ) : ch (z : ZMod N) = Complex.exp (2 * Real.pi * Complex.I * z / N) := by
  unfold ch; exact ZMod.stdAddChar_coe z

theorem cs_int (z : ℤ) : cs (z : ZMod N) = Real.cos (2 * Real.pi * z / N) := by
  unfold cs; rw [ch_int]
  have : (2 * Real.pi * Complex.I * z / N : ℂ) = ((2 * Real.pi * z / N : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- One half in the residues modulo an odd number. -/
def hf (N : ℕ) : ZMod N := (((N + 1) / 2 : ℕ) : ZMod N)

theorem cs_shifted (t : ℝ) (hN : (N : ℝ) ≠ 0) :
    Real.cos (2 * Real.pi * ((N + t) / 2) / N) = -Real.cos (Real.pi * t / N) := by
  rw [← Real.cos_add_pi]; congr 1; field_simp; ring

theorem cs_hf (ho : Odd N) : cs (hf N) = -Real.cos (Real.pi / N) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  obtain ⟨b, hb⟩ := ho
  have h1 : hf N = (((b : ℤ) + 1 : ℤ) : ZMod N) := by
    unfold hf; rw [show (N + 1) / 2 = b + 1 by omega]; push_cast; rfl
  have h2 := cs_shifted (N := N) 1 hN
  rw [h1, cs_int, ← mul_one Real.pi, ← h2]
  congr 3
  · ring
  · rw [show (N : ℝ) = 2 * b + 1 by exact_mod_cast hb]; push_cast; ring

theorem cs_gap (hN5 : 5 ≤ N) (ho : Odd N) {j : ZMod N} (h1 : j ≠ hf N) (h2 : j ≠ -hf N) :
    cs (hf N) + 16 / (N : ℝ) ^ 2 ≤ cs j := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hNp : (5 : ℝ) ≤ N := by exact_mod_cast hN5
  have hj : ((j.val : ℕ) : ZMod N) = j := ZMod.natCast_zmod_val j
  have hlt : j.val < N := ZMod.val_lt j
  obtain ⟨b, hb⟩ := ho
  have hn1 : j.val ≠ b + 1 := by
    intro h; apply h1; rw [← hj, h]; unfold hf; congr 1; omega
  have hn2 : j.val ≠ b := by
    intro h; apply h2
    have : j + hf N = 0 := by
      rw [← hj, h]; unfold hf
      rw [← Nat.cast_add, show b + (N + 1) / 2 = N by omega, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left this
  let t : ℝ := 2 * (j.val : ℝ) - N
  have hc : cs j = -Real.cos (Real.pi * |t| / N) := by
    have h3 := cs_int (N := N) (j.val : ℤ)
    rw [Int.cast_natCast, hj] at h3
    have h4 := cs_shifted (N := N) t hN
    have h5 : Real.cos (Real.pi * |t| / N) = Real.cos (Real.pi * t / N) := by
      rcases abs_cases t with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      rw [show Real.pi * -t / N = -(Real.pi * t / N) by ring, Real.cos_neg]
    rw [h3, h5, ← h4]
    congr 3
    simp only [t]; push_cast; ring
  have hbr : (N : ℝ) = 2 * b + 1 := by exact_mod_cast hb
  have ht3 : 3 ≤ |t| := by
    rcases (by omega : j.val + 1 ≤ b ∨ b + 2 ≤ j.val) with h | h
    · have : (j.val : ℝ) + 1 ≤ b := by exact_mod_cast h
      refine le_trans ?_ (neg_le_abs t)
      simp only [t]; linarith
    · have : (b : ℝ) + 2 ≤ j.val := by exact_mod_cast h
      refine le_trans ?_ (le_abs_self t)
      simp only [t]; linarith
  have htN : |t| ≤ N := by
    have h0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    have h3 : (j.val : ℝ) ≤ N := by exact_mod_cast hlt.le
    rw [abs_le]; constructor <;> simp only [t] <;> linarith
  have hpos : (0 : ℝ) < N := by linarith
  have hle : Real.cos (Real.pi * |t| / N) ≤ Real.cos (Real.pi * 3 / N) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · rw [div_le_iff₀ hpos]; exact mul_le_mul_of_nonneg_left htN Real.pi_pos.le
    · gcongr
  have hdiff : Real.cos (Real.pi / N) - Real.cos (Real.pi * 3 / N) =
      2 * Real.sin (2 * Real.pi / N) * Real.sin (Real.pi / N) := by
    rw [Real.cos_sub_cos]
    have e1 : (Real.pi / N + Real.pi * 3 / N) / 2 = 2 * Real.pi / N := by ring
    have e2 : (Real.pi / N - Real.pi * 3 / N) / 2 = -(Real.pi / N) := by ring
    rw [e1, e2, Real.sin_neg]; ring
  have hs1 : 2 / (N : ℝ) ≤ Real.sin (Real.pi / N) := by
    have := Real.mul_le_sin (x := Real.pi / N) (by positivity)
      (by rw [div_le_div_iff₀ hpos (by norm_num)]; nlinarith [Real.pi_pos])
    calc 2 / (N : ℝ) = 2 / Real.pi * (Real.pi / N) := by field_simp
      _ ≤ _ := this
  have hs2 : 4 / (N : ℝ) ≤ Real.sin (2 * Real.pi / N) := by
    have := Real.mul_le_sin (x := 2 * Real.pi / N) (by positivity)
      (by rw [div_le_div_iff₀ hpos (by norm_num)]; nlinarith [Real.pi_pos])
    calc 4 / (N : ℝ) = 2 / Real.pi * (2 * Real.pi / N) := by field_simp; norm_num
      _ ≤ _ := this
  have hprod : 16 / (N : ℝ) ^ 2 ≤ 2 * Real.sin (2 * Real.pi / N) * Real.sin (Real.pi / N) := by
    have := mul_le_mul hs2 hs1 (by positivity) (le_trans (by positivity) hs2)
    calc 16 / (N : ℝ) ^ 2 = 2 * (4 / N * (2 / N)) := by field_simp; norm_num
      _ ≤ _ := by linarith
  rw [hc, cs_hf ⟨b, hb⟩]; linarith

theorem cs_hf_bounds : -1 ≤ cs (hf N) ∧ cs (hf N) ≤ 1 := by
  have h := Complex.abs_re_le_norm (ch (hf N))
  rw [ch_norm] at h; exact abs_le.mp h
end RingSpin
end

section
open Matrix BigOperators
open OMA.S_heisenberg_odd_ring_first_excited_state
namespace RingSpin
variable {N d : ℕ}

/-- For i ≠ j, move one unit from site `i` to site `j`. An index 0 at `i` or d − 1 at `j` stays as it is. -/
def mv (σ : Fin N → Fin d) (i j : Fin N) : Fin N → Fin d := fun k =>
  if k = i then ⟨(σ i : ℕ) - 1, by have := (σ i).isLt; omega⟩
  else if k = j then ⟨min ((σ j : ℕ) + 1) (d - 1), by have := (σ i).isLt; omega⟩ else σ k

noncomputable def hop (σ : Fin N → Fin d) (i j : Fin N) : ℝ :=
  Real.sqrt ((σ i : ℕ) * ((d : ℝ) - (σ i : ℕ))) *
    Real.sqrt (((σ j : ℕ) + 1) * ((d : ℝ) - ((σ j : ℕ) + 1)))

theorem hop_term {i j : Fin N} (hij : i ≠ j) (σ τ : Fin N → Fin d)
    (hh : ∀ k, k ≠ i → k ≠ j → σ k = τ k) :
    sm d (σ i) (τ i) * sp d (σ j) (τ j) = if τ = mv σ i j then (hop σ i j : ℂ) else 0 := by
  have hj := (σ j).isLt
  have hi := (σ i).isLt
  have hτj := (τ j).isLt
  rw [sm_transpose]
  by_cases h1 : (σ i : ℕ) = (τ i : ℕ) + 1
  · by_cases h2 : (τ j : ℕ) = (σ j : ℕ) + 1
    · have he : τ = mv σ i j := by
        funext k
        unfold mv
        by_cases hk : k = i
        · subst hk; rw [if_pos rfl]; apply Fin.ext; simp only; omega
        · rw [if_neg hk]
          by_cases hk' : k = j
          · subst hk'; rw [if_pos rfl]; apply Fin.ext; simp only; omega
          · rw [if_neg hk', hh k hk hk']
      rw [if_pos he]
      simp only [sp, Matrix.of_apply, if_pos h1, if_pos h2, hop]
      rw [h2]; push_cast; ring
    · have h0 : sp d (σ j) (τ j) = 0 := by simp [sp, h2]
      rw [h0, mul_zero]
      split_ifs with he
      · have h3 : (τ j : ℕ) = min ((σ j : ℕ) + 1) (d - 1) := by
          rw [he]; unfold mv; rw [if_neg hij.symm, if_pos rfl]
        have h4 : (σ j : ℕ) + 1 = d := by omega
        have h5 : ((σ j : ℕ) : ℝ) + 1 = d := by exact_mod_cast h4
        simp [hop, h5]
      · rfl
  · have h0 : sp d (τ i) (σ i) = 0 := by simp [sp, h1]
    rw [h0, zero_mul]
    split_ifs with he
    · have h3 : (τ i : ℕ) = (σ i : ℕ) - 1 := by rw [he]; unfold mv; rw [if_pos rfl]
      have h4 : (σ i : ℕ) = 0 := by omega
      simp [hop, h4]
    · rfl

theorem mv_agree (σ : Fin N → Fin d) (i j k : Fin N) (hi : k ≠ i) (hj : k ≠ j) :
    σ k = mv σ i j k := by unfold mv; rw [if_neg hi, if_neg hj]

theorem exchange_act {i j : Fin N} (hij : i ≠ j) (v : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    ∑ τ, exchange d i j σ τ * v τ =
      (((d : ℂ) - 1) / 2 - (σ i : ℕ)) * (((d : ℂ) - 1) / 2 - (σ j : ℕ)) * v σ +
      (2 : ℂ)⁻¹ * ((hop σ i j : ℂ) * v (mv σ i j) + (hop σ j i : ℂ) * v (mv σ j i)) := by
  classical
  have h (τ : Fin N → Fin d) : exchange d i j σ τ * v τ =
      (if σ = τ then (((d : ℂ) - 1) / 2 - (σ i : ℕ)) * (((d : ℂ) - 1) / 2 - (σ j : ℕ)) * v τ else 0) +
      ((if τ = mv σ i j then (2 : ℂ)⁻¹ * ((hop σ i j : ℂ) * v τ) else 0) +
       (if τ = mv σ j i then (2 : ℂ)⁻¹ * ((hop σ j i : ℂ) * v τ) else 0)) := by
    rw [exchange_apply i j hij]
    by_cases hh : ∀ k, k ≠ i → k ≠ j → σ k = τ k
    · rw [if_pos hh, hop_term hij σ τ hh, mul_comm (sp d (σ i) (τ i)),
        hop_term hij.symm σ τ (fun k h1 h2 => hh k h2 h1)]
      split_ifs <;> ring
    · have h1 : τ ≠ mv σ i j := fun he => hh fun k hi hj => by rw [he]; exact mv_agree σ i j k hi hj
      have h2 : τ ≠ mv σ j i := fun he => hh fun k hi hj => by rw [he]; exact mv_agree σ j i k hj hi
      rw [if_neg hh, if_neg h1, if_neg h2]
      split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- The product of binomial coefficients. Dividing a vector by its square root `w` turns the
square-root hopping amplitudes into polynomial ones. -/
def wt (σ : Fin N → Fin d) : ℕ := ∏ i, (d - 1).choose (σ i)

noncomputable def w (σ : Fin N → Fin d) : ℝ := Real.sqrt (wt σ)

theorem wt_pos (σ : Fin N → Fin d) : 0 < wt σ :=
  Finset.prod_pos fun i _ => Nat.choose_pos (by have := (σ i).isLt; omega)

theorem w_pos (σ : Fin N → Fin d) : 0 < w σ := Real.sqrt_pos.mpr (by exact_mod_cast wt_pos σ)

theorem w_sq (σ : Fin N → Fin d) : w σ ^ 2 = wt σ := Real.sq_sqrt (Nat.cast_nonneg _)

theorem wt_split {i j : Fin N} (hij : i ≠ j) (σ : Fin N → Fin d) :
    wt σ = (d - 1).choose (σ i) * ((d - 1).choose (σ j) *
      ∏ k ∈ (Finset.univ.erase i).erase j, (d - 1).choose (σ k)) := by
  unfold wt
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (show j ∈ Finset.univ.erase i by simp [hij.symm])]

theorem hop_w {i j : Fin N} (hij : i ≠ j) (σ : Fin N → Fin d) :
    hop σ i j * w (mv σ i j) = (σ i : ℕ) * ((d : ℝ) - 1 - (σ j : ℕ)) * w σ := by
  have hj := (σ j).isLt
  have hi := (σ i).isLt
  have hiR : ((σ i : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast hi
  have hjR : ((σ j : ℕ) : ℝ) + 1 ≤ d := by exact_mod_cast hj
  by_cases h1 : (σ i : ℕ) = 0
  · simp [hop, h1]
  by_cases h2 : (σ j : ℕ) + 1 = d
  · have h5 : ((σ j : ℕ) : ℝ) + 1 = d := by exact_mod_cast h2
    have h6 : (d : ℝ) - 1 - (σ j : ℕ) = 0 := by linarith
    rw [h6]; simp [hop, h5]
  have hmi : ((mv σ i j i : Fin d) : ℕ) = (σ i : ℕ) - 1 := by unfold mv; rw [if_pos rfl]
  have hmj : ((mv σ i j j : Fin d) : ℕ) = (σ j : ℕ) + 1 := by
    unfold mv; rw [if_neg hij.symm, if_pos rfl]; simp only; omega
  have hR : ∏ k ∈ (Finset.univ.erase i).erase j, (d - 1).choose (mv σ i j k) =
      ∏ k ∈ (Finset.univ.erase i).erase j, (d - 1).choose (σ k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    rw [← mv_agree σ i j k hk.2 hk.1]
  have hc1 := Nat.choose_succ_right_eq (d - 1) ((σ i : ℕ) - 1)
  have hc2 := Nat.choose_succ_right_eq (d - 1) (σ j : ℕ)
  rw [show (σ i : ℕ) - 1 + 1 = (σ i : ℕ) by omega,
    show d - 1 - ((σ i : ℕ) - 1) = d - (σ i : ℕ) by omega] at hc1
  have hc1R : ((d - 1).choose (σ i) : ℝ) * (σ i : ℕ) =
      (d - 1).choose ((σ i : ℕ) - 1) * ((d : ℝ) - (σ i : ℕ)) := by
    rw [← Nat.cast_sub hi.le]; exact_mod_cast hc1
  have hc2R : ((d - 1).choose ((σ j : ℕ) + 1) : ℝ) * ((σ j : ℕ) + 1) =
      (d - 1).choose (σ j) * ((d : ℝ) - 1 - (σ j : ℕ)) := by
    have : ((d - 1 - (σ j : ℕ) : ℕ) : ℝ) = (d : ℝ) - 1 - (σ j : ℕ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
    rw [← this]; exact_mod_cast hc2
  have hsq : ((σ i : ℕ) * ((d : ℝ) - (σ i : ℕ))) * (((σ j : ℕ) + 1) * ((d : ℝ) - ((σ j : ℕ) + 1))) *
      (wt (mv σ i j) : ℝ) = ((σ i : ℕ) * ((d : ℝ) - 1 - (σ j : ℕ))) ^ 2 * (wt σ : ℝ) := by
    rw [wt_split hij, wt_split hij σ, hmi, hmj, hR]
    push_cast
    set R : ℝ := ∏ k ∈ (Finset.univ.erase i).erase j, ((d - 1).choose (σ k) : ℝ)
    linear_combination (-(σ i : ℕ) * ((d : ℝ) - ((σ j : ℕ) + 1)) *
        ((d - 1).choose ((σ j : ℕ) + 1) * ((σ j : ℕ) + 1)) * R) * hc1R +
      ((σ i : ℕ) * ((d : ℝ) - ((σ j : ℕ) + 1)) * ((d - 1).choose (σ i) * (σ i : ℕ)) * R) * hc2R
  have hA : 0 ≤ (σ i : ℕ) * ((d : ℝ) - (σ i : ℕ)) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hB : 0 ≤ (((σ j : ℕ) : ℝ) + 1) * ((d : ℝ) - ((σ j : ℕ) + 1)) :=
    mul_nonneg (by positivity) (by linarith)
  have hC : 0 ≤ ((σ i : ℕ) : ℝ) * ((d : ℝ) - 1 - (σ j : ℕ)) :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith)
  unfold hop w
  rw [← Real.sqrt_mul hA, ← Real.sqrt_mul (mul_nonneg hA hB), hsq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]

/-- For N ≥ 2, the action of half the Hamiltonian in the rational gauge. -/
theorem ham_act (hN : 2 ≤ N) (U : (Fin N → Fin d) → ℂ) (σ : Fin N → Fin d) :
    (ham N d).mulVec (fun τ => (w τ : ℂ) * U τ) σ = (w σ : ℂ) * ∑ i,
      ((((d : ℂ) - 1) / 2 - (σ i : ℕ)) * (((d : ℂ) - 1) / 2 - (σ (finRotate N i) : ℕ)) * U σ +
      (2 : ℂ)⁻¹ * ((σ i : ℕ) * ((d : ℂ) - 1 - (σ (finRotate N i) : ℕ)) * U (mv σ i (finRotate N i)) +
        (σ (finRotate N i) : ℕ) * ((d : ℂ) - 1 - (σ i : ℕ)) * U (mv σ (finRotate N i) i))) := by
  have h1 : (ham N d).mulVec (fun τ => (w τ : ℂ) * U τ) σ =
      ∑ i, ∑ τ, exchange d i (finRotate N i) σ τ * ((w τ : ℂ) * U τ) := by
    simp only [ham, Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hij := ring_nofix hN i
  rw [exchange_act hij]
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) (hop_w hij σ)
  have h3 := congrArg (fun r : ℝ => (r : ℂ)) (hop_w hij.symm σ)
  push_cast at h2 h3
  linear_combination ((2 : ℂ)⁻¹ * U (mv σ i (finRotate N i))) * h2 +
    ((2 : ℂ)⁻¹ * U (mv σ (finRotate N i) i)) * h3
end RingSpin
end

section
open Matrix BigOperators Polynomial
namespace RingSpin
variable {N d : ℕ}

theorem gen (c : Fin N → ℕ → ℕ) (a : ℕ) :
    ∑ σ : Fin N → Fin d, (if ∑ i, (σ i : ℕ) = a then ∏ i, c i (σ i) else 0) =
      (∏ i, ∑ m : Fin d, C (c i m) * X ^ (m : ℕ) : ℕ[X]).coeff a := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_prod, coeff_C_mul_X_pow]
  simp only [eq_comm]

theorem binom_poly (hd : 1 ≤ d) :
    (∑ m : Fin d, C ((d - 1).choose m) * X ^ (m : ℕ) : ℕ[X]) = (X + 1) ^ (d - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => (C ((d - 1).choose m) * X ^ m : ℕ[X])) d, add_pow]
  rw [show d - 1 + 1 = d by omega]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [one_pow, mul_one, mul_comm]; simp

theorem binom_poly' (hd : 2 ≤ d) :
    (∑ m : Fin d, C ((d - 1).choose m * m) * X ^ (m : ℕ) : ℕ[X]) =
      C (d - 1) * X * (X + 1) ^ (d - 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => (C ((d - 1).choose m * m) * X ^ m : ℕ[X])) d]
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  rw [Finset.sum_range_succ', show e + 2 - 1 = e + 1 by omega, show e + 2 - 2 = e by omega, add_pow,
    Finset.mul_sum]
  simp only [mul_zero, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h := Nat.add_one_mul_choose_eq e m
  rw [← h, one_pow, mul_one, pow_succ, map_mul]
  have : ((e.choose m : ℕ) : ℕ[X]) = C (e.choose m) := by simp
  rw [this]; ring

theorem wt_total (hd : 1 ≤ d) (a : ℕ) :
    ∑ σ : Fin N → Fin d, (if ∑ i, (σ i : ℕ) = a then wt σ else 0) = (N * (d - 1)).choose a := by
  unfold wt
  rw [gen (fun _ m => (d - 1).choose m)]
  rw [binom_poly hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    coeff_X_add_one_pow, mul_comm]; simp

theorem wt_pair (hd : 2 ≤ d) {i j : Fin N} (hij : i ≠ j) (a : ℕ) (ha : 2 ≤ a) :
    ∑ σ : Fin N → Fin d, (if ∑ i, (σ i : ℕ) = a then wt σ * ((σ i : ℕ) * (σ j : ℕ)) else 0) =
      (d - 1) ^ 2 * (N * (d - 1) - 2).choose (a - 2) := by
  classical
  let c : Fin N → ℕ → ℕ := fun k m => (d - 1).choose m * if k = i ∨ k = j then m else 1
  have h1 (σ : Fin N → Fin d) : wt σ * ((σ i : ℕ) * (σ j : ℕ)) = ∏ k, c k (σ k) := by
    simp only [c, Finset.prod_mul_distrib]
    unfold wt
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (show j ∈ Finset.univ.erase i by simp [hij.symm])]
    rw [Finset.prod_eq_one]
    · simp
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      rw [if_neg (by rintro (h | h); exacts [hk.2 h, hk.1 h])]
  simp_rw [h1]
  rw [gen]
  have hi : (∑ m : Fin d, C (c i m) * X ^ (m : ℕ) : ℕ[X]) = C (d - 1) * X * (X + 1) ^ (d - 2) := by
    rw [← binom_poly' hd]; simp [c]
  have hj : (∑ m : Fin d, C (c j m) * X ^ (m : ℕ) : ℕ[X]) = C (d - 1) * X * (X + 1) ^ (d - 2) := by
    rw [← binom_poly' hd]; simp [c]
  have hk : ∏ k ∈ (Finset.univ.erase i).erase j, (∑ m : Fin d, C (c k m) * X ^ (m : ℕ) : ℕ[X]) =
      (X + 1) ^ ((d - 1) * (N - 2)) := by
    rw [Finset.prod_congr rfl (g := fun _ => (X + 1) ^ (d - 1))]
    · rw [Finset.prod_const, Finset.card_erase_of_mem (by simp [hij.symm]),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, ← pow_mul]
      rfl
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      rw [← binom_poly (by omega)]
      have : ¬ (k = i ∨ k = j) := by rintro (h | h); exacts [hk.2 h, hk.1 h]
      simp [c, this]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (show j ∈ Finset.univ.erase i by simp [hij.symm]), hi, hj, hk]
  have hN : 2 ≤ N := by
    have := i.isLt; have := j.isLt
    by_contra h
    exact hij (Fin.ext (by omega))
  have hexp : (d - 2) + (d - 2) + (d - 1) * (N - 2) = N * (d - 1) - 2 := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show e + 2 - 1 = e + 1 by omega]
    have : (M + 2) * (e + 1) = e + e + (e + 1) * M + 2 := by ring
    omega
  have hp : (C (d - 1) * X * (X + 1) ^ (d - 2) * (C (d - 1) * X * (X + 1) ^ (d - 2) *
      (X + 1) ^ ((d - 1) * (N - 2))) : ℕ[X]) =
      C ((d - 1) ^ 2) * ((X + 1) ^ (N * (d - 1) - 2) * X ^ 2) := by
    rw [← hexp, pow_add, pow_add, map_pow]; ring
  rw [hp, coeff_C_mul]
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  rw [coeff_mul_X_pow, coeff_X_add_one_pow]; simp

/-- Exact second moment of the binomial weights at two sites. -/
theorem wt_moment (hd : 2 ≤ d) {i j : Fin N} (hij : i ≠ j) (a : ℕ) :
    (N * (d - 1)) * (N * (d - 1) - 1) *
      ∑ σ : Fin N → Fin d, (if ∑ i, (σ i : ℕ) = a then wt σ * ((σ i : ℕ) * (σ j : ℕ)) else 0) =
    (d - 1) ^ 2 * (a * (a - 1)) *
      ∑ σ : Fin N → Fin d, (if ∑ i, (σ i : ℕ) = a then wt σ else 0) := by
  rw [wt_total (by omega)]
  rcases (by omega : a ≤ 1 ∨ 2 ≤ a) with ha | ha
  · have h0 : a * (a - 1) = 0 := by
      rw [show a - 1 = 0 by omega, mul_zero]
    rw [h0, mul_zero, zero_mul, Finset.sum_eq_zero, mul_zero]
    intro σ _
    split_ifs with h
    · have h1 : (σ i : ℕ) + (σ j : ℕ) ≤ ∑ k, (σ k : ℕ) := by
        rw [← Finset.sum_pair (f := fun k => (σ k : ℕ)) hij]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h2 : (σ i : ℕ) = 0 ∨ (σ j : ℕ) = 0 := by omega
      rcases h2 with h2 | h2 <;> simp [h2]
    · rfl
  · rw [wt_pair hd hij a ha]
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
    have hN : 2 ≤ N := by
      have := i.isLt; have := j.isLt
      by_contra h
      exact hij (Fin.ext (by omega))
    have hM : 2 ≤ N * (d - 1) := le_trans hN (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨M, hM'⟩ : ∃ M, N * (d - 1) = M + 2 := ⟨N * (d - 1) - 2, by omega⟩
    rw [hM']
    simp only [Nat.add_sub_cancel, show M + 2 - 1 = M + 1 by omega, show b + 2 - 1 = b + 1 by omega]
    have h1 := Nat.add_one_mul_choose_eq (M + 1) (b + 1)
    have h2 := Nat.add_one_mul_choose_eq M b
    calc (M + 2) * (M + 1) * ((d - 1) ^ 2 * M.choose b) =
        (d - 1) ^ 2 * ((M + 1 + 1) * ((M + 1) * M.choose b)) := by ring
      _ = (d - 1) ^ 2 * (((M + 1 + 1) * (M + 1).choose (b + 1)) * (b + 1)) := by rw [h2]; ring
      _ = _ := by rw [h1]; ring
end RingSpin
end

section
open Matrix BigOperators
open OMA.S_heisenberg_odd_ring_first_excited_state
namespace RingSpin
theorem exists_min {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (T : V →ₗ[ℂ] V) (hT : T.IsSymmetric) :
    ∃ E : ℝ, (∃ v : V, v ≠ 0 ∧ T v = (E : ℂ) • v) ∧
      ∀ v : V, E * ‖v‖ ^ 2 ≤ RCLike.re (inner ℂ (T v) v) := by
  have h := hT.hasEigenvalue_iInf_of_finiteDimensional
  refine ⟨⨅ x : { x : V // x ≠ 0 }, RCLike.re (inner ℂ (T x) (x : V)) / ‖(x : V)‖ ^ 2, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, hv.apply_eq_smul⟩
  · intro v
    by_cases hv : v = 0
    · subst hv; simp
    have hpos : 0 < ‖v‖ ^ 2 := by positivity
    have hb : BddBelow (Set.range fun x : { x : V // x ≠ 0 } =>
        RCLike.re (inner ℂ (T x) x) / ‖(x : V)‖ ^ 2) := by
      refine ⟨-‖LinearMap.toContinuousLinearMap T‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hx : 0 < ‖(x : V)‖ ^ 2 := by have := x.2; positivity
      simp only
      rw [le_div_iff₀ hx]
      have h1 : |RCLike.re (inner ℂ (T x) (x : V))| ≤ ‖T x‖ * ‖(x : V)‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      have h2 : ‖T x‖ ≤ ‖LinearMap.toContinuousLinearMap T‖ * ‖(x : V)‖ :=
        (LinearMap.toContinuousLinearMap T).le_opNorm x
      have h3 := (abs_le.mp h1).1
      nlinarith [norm_nonneg (x : V)]
    have := ciInf_le hb ⟨v, hv⟩
    rwa [le_div_iff₀ hpos] at this

variable {N d : ℕ}

theorem mv_sum {R : Type*} [CommRing R] {σ : Fin N → Fin d} {i j : Fin N} (hij : i ≠ j)
    (h1 : (σ i : ℕ) ≠ 0) (h2 : (σ j : ℕ) + 1 < d) (g : Fin N → R) :
    ∑ k, g k * ((mv σ i j k : ℕ) : R) = ∑ k, g k * ((σ k : ℕ) : R) + g j - g i := by
  classical
  have hp (k : Fin N) : g k * ((mv σ i j k : ℕ) : R) =
      g k * ((σ k : ℕ) : R) + (if k = j then g k else 0) - (if k = i then g k else 0) := by
    unfold mv
    by_cases hi : k = i
    · subst hi
      rw [if_pos rfl, if_neg hij, if_pos rfl]
      simp only
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    · rw [if_neg hi, if_neg hi]
      by_cases hj : k = j
      · subst hj
        rw [if_pos rfl, if_pos rfl]
        simp only
        rw [min_eq_left (by omega)]; push_cast; ring
      · rw [if_neg hj, if_neg hj]; ring
  simp_rw [hp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

variable [NeZero N]

theorem rot_cast (i : Fin N) : (((finRotate N i : Fin N) : ℕ) : ZMod N) = (i : ℕ) + 1 := by
  rw [finRotate_apply, Fin.val_add, ZMod.natCast_mod, Nat.cast_add, Fin.val_one', ZMod.natCast_mod]
  simp

noncomputable def ph (σ : Fin N → Fin d) : ZMod N := ∑ k : Fin N, ((k : ℕ) : ZMod N) * ((σ k : ℕ) : ZMod N)

/-- The spiral trial function in the rational gauge. -/
noncomputable def U0 (a : ℕ) (σ : Fin N → Fin d) : ℂ :=
  if ∑ i, (σ i : ℕ) = a then ch (hf N * ph σ) else 0

theorem U0_mv {a : ℕ} {σ : Fin N → Fin d} {i j : Fin N} (hij : i ≠ j) (r : ZMod N)
    (hr : ((j : ℕ) : ZMod N) = (i : ℕ) + r) :
    ((σ i : ℕ) : ℂ) * ((d : ℂ) - 1 - (σ j : ℕ)) * U0 a (mv σ i j) =
      ((σ i : ℕ) : ℂ) * ((d : ℂ) - 1 - (σ j : ℕ)) * (ch (hf N * r) * U0 a σ) := by
  by_cases h1 : (σ i : ℕ) = 0
  · simp [h1]
  by_cases h2 : (σ j : ℕ) + 1 < d
  · have hs : ∑ k, (mv σ i j k : ℕ) = ∑ k, (σ k : ℕ) := by
      have := mv_sum (R := ℤ) hij h1 h2 fun _ => 1
      simp only [one_mul, add_sub_cancel_right] at this
      exact_mod_cast this
    have hp : ph (mv σ i j) = ph σ + r := by
      unfold ph
      rw [mv_sum hij h1 h2 fun k => ((k : ℕ) : ZMod N), hr]; ring
    unfold U0
    rw [hs, hp]
    split_ifs
    · rw [mul_add, ch_add]; ring
    · ring
  · have h3 : (σ j : ℕ) + 1 = d := by have := (σ j).isLt; omega
    have h4 : (d : ℂ) - 1 - (σ j : ℕ) = 0 := by
      have h5 : (d : ℂ) = (σ j : ℕ) + 1 := by exact_mod_cast h3.symm
      linear_combination h5
    rw [h4]; ring

/-- The sum of the products of neighbouring basis indices. -/
noncomputable def XX (σ : Fin N → Fin d) : ℝ := ∑ i, ((σ i : ℕ) : ℝ) * (σ (finRotate N i) : ℕ)

theorem trial_act (hN : 2 ≤ N) (a : ℕ) (σ : Fin N → Fin d) :
    star ((w σ : ℂ) * U0 a σ) * (ham N d).mulVec (fun τ => (w τ : ℂ) * U0 a τ) σ =
    ((if ∑ i, (σ i : ℕ) = a then (wt σ : ℝ) * (N * (((d : ℝ) - 1) / 2) ^ 2 +
      ((d : ℝ) - 1) * a * (cs (hf N) - 1) + (1 - cs (hf N)) * XX σ) else 0 : ℝ) : ℂ) := by
  rw [ham_act hN]
  by_cases hσ : ∑ i, (σ i : ℕ) = a
  swap
  · unfold U0; rw [if_neg hσ, if_neg hσ]; simp
  rw [if_pos hσ]
  have h1 (i : Fin N) :
      (((d : ℂ) - 1) / 2 - (σ i : ℕ)) * (((d : ℂ) - 1) / 2 - (σ (finRotate N i) : ℕ)) * U0 a σ +
      (2 : ℂ)⁻¹ * ((σ i : ℕ) * ((d : ℂ) - 1 - (σ (finRotate N i) : ℕ)) * U0 a (mv σ i (finRotate N i)) +
        (σ (finRotate N i) : ℕ) * ((d : ℂ) - 1 - (σ i : ℕ)) * U0 a (mv σ (finRotate N i) i)) =
      ((((d : ℂ) - 1) / 2) ^ 2 + (((d : ℂ) - 1) * cs (hf N) / 2 - ((d : ℂ) - 1) / 2) * (σ i : ℕ) +
        (((d : ℂ) - 1) * ch (hf N) / 2 * (σ i : ℕ) - ((d : ℂ) - 1) * cs (hf N) / 2 * (σ i : ℕ)) +
        (((d : ℂ) - 1) * ch (-hf N) / 2 - ((d : ℂ) - 1) / 2) * (σ (finRotate N i) : ℕ) +
        (1 - cs (hf N)) * ((σ i : ℕ) * (σ (finRotate N i) : ℕ))) * U0 a σ := by
    have hij := ring_nofix hN i
    rw [U0_mv hij 1 (rot_cast i), U0_mv hij.symm (-1) (by rw [rot_cast]; ring), mul_one, mul_neg, mul_one]
    have hc := ch_add_neg (hf N)
    push_cast at hc
    linear_combination (-(2 : ℂ)⁻¹ * (σ i : ℕ) * (σ (finRotate N i) : ℕ) * U0 a σ) * hc
  simp_rw [h1, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hs1 : ∑ i, ((σ i : ℕ) : ℂ) = a := by exact_mod_cast hσ
  have hs2 : ∑ i, ((σ (finRotate N i) : ℕ) : ℂ) = a := by
    rw [← hs1]; exact Equiv.sum_comp (finRotate N) fun i => ((σ i : ℕ) : ℂ)
  rw [hs1, hs2]
  have hw : star ((w σ : ℂ) * U0 a σ) * ((w σ : ℂ) * U0 a σ) = (wt σ : ℂ) := by
    have h2 : star ((w σ : ℂ) * U0 a σ) * ((w σ : ℂ) * U0 a σ) = (‖(w σ : ℂ) * U0 a σ‖ : ℂ) ^ 2 :=
      Complex.conj_mul' _
    rw [h2, norm_mul, U0, if_pos hσ, ch_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      ← Complex.ofReal_pow, sq_abs, w_sq]; simp
  have hc := ch_add_neg (hf N)
  unfold XX
  push_cast at hc ⊢
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hw]
  linear_combination (star ((w σ : ℂ) * U0 a σ) * ((w σ : ℂ) * U0 a σ) * (((d : ℂ) - 1) * a / 2)) * hc

theorem trial_norm (a : ℕ) (σ : Fin N → Fin d) :
    ‖(w σ : ℂ) * U0 a σ‖ ^ 2 = if ∑ i, (σ i : ℕ) = a then (wt σ : ℝ) else 0 := by
  unfold U0
  split_ifs
  · rw [norm_mul, ch_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, w_sq]
  · simp

/-- The bound that the spiral trial state with index sum `a` gives for any lower bound `E` of half the
Hamiltonian, when 1 ≤ a and 2a + 1 ≤ N(d − 1). -/
theorem trial_bound (hN : 2 ≤ N) (hd : 2 ≤ d) {a : ℕ} (ha : 1 ≤ a) (had : 2 * a + 1 ≤ N * (d - 1))
    {E : ℝ} (hE : ∀ v : (Fin N → Fin d) → ℂ,
      E * ∑ σ, ‖v σ‖ ^ 2 ≤ (∑ σ, star (v σ) * (ham N d).mulVec v σ).re) :
    E ≤ N * (((d : ℝ) - 1) / 2) ^ 2 + ((d : ℝ) - 1) * a * (cs (hf N) - 1) +
      (1 - cs (hf N)) * (((d : ℝ) - 1) * (a * (a - 1))) / (N * ((d : ℝ) - 1) - 1) := by
  classical
  have h := hE (fun τ => (w τ : ℂ) * U0 a τ)
  simp_rw [trial_norm, trial_act hN] at h
  rw [← Complex.ofReal_sum, Complex.ofReal_re] at h
  set S : ℝ := ∑ σ : Fin N → Fin d, if ∑ i, (σ i : ℕ) = a then (wt σ : ℝ) else 0 with hS
  set Y : ℝ := ∑ σ : Fin N → Fin d, if ∑ i, (σ i : ℕ) = a then (wt σ : ℝ) * XX σ else 0 with hY
  have hsplit : ∑ σ : Fin N → Fin d, (if ∑ i, (σ i : ℕ) = a then (wt σ : ℝ) * (N * (((d : ℝ) - 1) / 2) ^ 2 +
      ((d : ℝ) - 1) * a * (cs (hf N) - 1) + (1 - cs (hf N)) * XX σ) else 0) =
      (N * (((d : ℝ) - 1) / 2) ^ 2 + ((d : ℝ) - 1) * a * (cs (hf N) - 1)) * S +
        (1 - cs (hf N)) * Y := by
    rw [hS, hY, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> ring
  rw [hsplit] at h
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hD : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hSpos : 0 < S := by
    have h1 := wt_total (N := N) (d := d) (by omega) a
    have h2 : S = ((N * (d - 1)).choose a : ℕ) := by rw [← h1, hS]; push_cast; rfl
    rw [h2]; exact_mod_cast Nat.choose_pos (by omega)
  have hadR : 2 * (a : ℝ) + 1 ≤ N * ((d : ℝ) - 1) := by rw [← hD]; exact_mod_cast had
  have hmom : (N * ((d : ℝ) - 1) - 1) * Y = ((d : ℝ) - 1) * (a * (a - 1)) * S := by
    have h1 (i : Fin N) : ((N * ((d : ℝ) - 1)) * (N * ((d : ℝ) - 1) - 1)) *
        (∑ σ : Fin N → Fin d, if ∑ i, (σ i : ℕ) = a then
          (wt σ : ℝ) * (((σ i : ℕ) : ℝ) * (σ (finRotate N i) : ℕ)) else 0) =
        ((d : ℝ) - 1) ^ 2 * (a * (a - 1)) * S := by
      have h2 := congrArg (fun n : ℕ => (n : ℝ)) (wt_moment hd (ring_nofix hN i) a)
      have e1 : ((N * (d - 1) - 1 : ℕ) : ℝ) = N * ((d : ℝ) - 1) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, hD]; norm_num
      have e2 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub ha]; norm_num
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, e1, e2, hD] at h2
      exact h2
    have h3 : Y = ∑ i : Fin N, ∑ σ : Fin N → Fin d, if ∑ i, (σ i : ℕ) = a then
          (wt σ : ℝ) * (((σ i : ℕ) : ℝ) * (σ (finRotate N i) : ℕ)) else 0 := by
      rw [Finset.sum_comm, hY]
      refine Finset.sum_congr rfl fun σ _ => ?_
      unfold XX
      split_ifs
      · rw [Finset.mul_sum]
      · simp
    have h4 : ((N * ((d : ℝ) - 1)) * (N * ((d : ℝ) - 1) - 1)) * Y =
        N * (((d : ℝ) - 1) ^ 2 * (a * (a - 1)) * S) := by
      rw [h3, Finset.mul_sum, Finset.sum_congr rfl fun i _ => h1 i]; simp
    have h5 : (N : ℝ) * ((d : ℝ) - 1) ≠ 0 := by
      have : 0 < (N : ℝ) * ((d : ℝ) - 1) := mul_pos (by linarith) (by linarith)
      exact this.ne'
    apply mul_left_cancel₀ h5
    linear_combination h4
  have hM : 0 < N * ((d : ℝ) - 1) - 1 := by linarith
  have hYb : (1 - cs (hf N)) * Y =
      (1 - cs (hf N)) * (((d : ℝ) - 1) * (a * (a - 1))) / (N * ((d : ℝ) - 1) - 1) * S := by
    rw [div_mul_eq_mul_div, eq_div_iff hM.ne']
    linear_combination (1 - cs (hf N)) * hmom
  refine le_of_mul_le_mul_right ?_ hSpos
  linarith
end RingSpin
end

section
open Matrix BigOperators
open OMA.S_heisenberg_odd_ring_first_excited_state
open OMA.R_heisenberg_odd_ring_first_excited_state_R1_H3_R1
namespace RingSpin

section cyc
variable {N : ℕ} [NeZero N]

theorem corr (u : ZMod N → ℂ) (r : ZMod N) :
    ∑ k, ch (k * -r) * (star (∑ x, ch (x * k) * u x) * ∑ x, ch (x * k) * u x) =
      N * ∑ x, star (u x) * u (x + r) := by
  classical
  have h (k : ZMod N) : ch (k * -r) * (star (∑ x, ch (x * k) * u x) * ∑ x, ch (x * k) * u x) =
      ∑ x, ∑ y, star (u x) * u y * ch (k * (y - (x + r))) := by
    rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [star_mul', ch_star, show k * (y - (x + r)) = k * -r + -(x * k) + y * k by ring, ch_add, ch_add]
    ring
  simp_rw [h]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_ch, sub_eq_zero]
  rw [Finset.sum_eq_single (x + r)]
  · rw [if_pos rfl]; ring
  · intro y _ hy; rw [if_neg hy, mul_zero]
  · simp

theorem cs_zero : cs (0 : ZMod N) = 1 := by unfold cs; rw [ch_zero]; rfl

theorem cs_min (hN : 5 ≤ N) (ho : Odd N) (j : ZMod N) : cs (hf N) ≤ cs j := by
  by_cases h1 : j = hf N
  · rw [h1]
  by_cases h2 : j = -hf N
  · rw [h2, cs_neg]
  · exact (le_add_of_nonneg_right (by positivity)).trans (cs_gap hN ho h1 h2)

theorem star_mul_re (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow]; exact Complex.conj_mul' z

/-- The Fourier bound for neighbouring products on an odd ring with N ≥ 5. -/
theorem ring_ineq (hN : 5 ≤ N) (ho : Odd N) (u : ZMod N → ℂ) :
    cs (hf N) * (N * ∑ x, ‖u x‖ ^ 2) + (1 - cs (hf N)) * ‖∑ x, u x‖ ^ 2 ≤
      N * ∑ x, (star (u x) * u (x + 1)).re := by
  classical
  set U : ZMod N → ℂ := fun k => ∑ x, ch (x * k) * u x with hU
  have h0 := congrArg Complex.re (corr u 0)
  have h1 := congrArg Complex.re (corr u 1)
  simp only [star_mul_re, neg_zero, mul_zero, ch_zero, one_mul, add_zero, mul_neg, mul_one] at h0 h1
  rw [Complex.re_sum, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum] at h0 h1
  simp only [Complex.ofReal_re, Complex.re_mul_ofReal] at h0 h1
  rw [← h0, ← h1]
  have hz : ‖∑ x, u x‖ ^ 2 = ‖U 0‖ ^ 2 := by simp [hU, ch_zero]
  rw [hz, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod N)),
    ← Finset.add_sum_erase Finset.univ (fun x => (ch (-x)).re * _) (Finset.mem_univ (0 : ZMod N)),
    mul_add, Finset.mul_sum]
  have h2 : (ch (-(0 : ZMod N))).re = 1 := by rw [neg_zero]; exact cs_zero
  rw [h2]
  have h3 : ∑ k ∈ Finset.univ.erase (0 : ZMod N), cs (hf N) * ‖U k‖ ^ 2 ≤
      ∑ k ∈ Finset.univ.erase (0 : ZMod N), (ch (-k)).re * ‖U k‖ ^ 2 :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (cs_min hN ho (-k)) (sq_nonneg _)
  simp only [hU] at h3 ⊢
  linarith

theorem ring_ineq' (hN : 5 ≤ N) (ho : Odd N) (u : Fin N → ℂ) :
    cs (hf N) * (N * ∑ x, ‖u x‖ ^ 2) + (1 - cs (hf N)) * ‖∑ x, u x‖ ^ 2 ≤
      N * ∑ x, (star (u x) * u (finRotate N x)).re := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h := ring_ineq hN ho (fun x : ZMod (n + 1) => u x)
  have h1 : ∑ x : Fin (n + 1), (star (u x) * u (finRotate (n + 1) x)).re =
      ∑ x : Fin (n + 1), (star (u x) * u (x + 1)).re :=
    Finset.sum_congr rfl fun x _ => by rw [finRotate_apply]
  rw [h1]
  exact h
end cyc

variable {N d : ℕ}

theorem site_dot (i j : Fin N) (A B : Matrix (Fin d) (Fin d) ℂ) (v : (Fin N → Fin d) → ℂ) :
    star v ⬝ᵥ ((atSite i Aᴴ * atSite j B) *ᵥ v) = star (atSite i A *ᵥ v) ⬝ᵥ (atSite j B *ᵥ v) := by
  rw [star_mulVec, atSite_star, ← mulVec_mulVec, dotProduct_mulVec]

theorem exchange_dot (i j : Fin N) (v : (Fin N → Fin d) → ℂ) :
    star v ⬝ᵥ (exchange d i j *ᵥ v) =
      star (atSite i (sz d) *ᵥ v) ⬝ᵥ (atSite j (sz d) *ᵥ v) +
      (2 : ℂ)⁻¹ * (star (atSite i (sm d) *ᵥ v) ⬝ᵥ (atSite j (sm d) *ᵥ v) +
        star (atSite i (sp d) *ᵥ v) ⬝ᵥ (atSite j (sp d) *ᵥ v)) := by
  rw [← site_dot, ← site_dot, ← site_dot, sz_star, show (sm d)ᴴ = sp d by simp [sm],
    show (sp d)ᴴ = sm d from rfl, exchange, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    add_mulVec, dotProduct_add, smul_eq_mul]

/-- The square of one spin. -/
theorem exchange_self (i : Fin N) :
    exchange d i i = ((((d : ℝ) - 1) / 2 * (((d : ℝ) - 1) / 2 + 1) : ℝ) : ℂ) •
      (1 : Matrix (Fin N → Fin d) (Fin N → Fin d) ℂ) := by
  rw [exchange, atSite_mul, atSite_mul, atSite_mul, sp_sq, sm_sq, sz, diagonal_mul_diagonal]
  ext σ τ
  by_cases h : σ = τ
  · subst h
    simp [atSite]
    ring
  · rw [Matrix.smul_apply, one_apply_ne h, smul_zero]
    simp only [Matrix.add_apply, Matrix.smul_apply, atSite, of_apply]
    split_ifs with hk
    · have hi : σ i ≠ τ i := fun hi => h (funext fun k => by
        by_cases hki : k = i
        · rw [hki, hi]
        · exact hk k hki)
      simp [diagonal_apply_ne _ hi]
    · simp

theorem dot_re (v : (Fin N → Fin d) → ℂ) : (star v ⬝ᵥ v).re = ∑ σ, ‖v σ‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Pi.star_apply, star_mul_re, Complex.ofReal_re]

/-- The bound `ring_ineq'` summed over the components of a family of vectors, for odd N ≥ 5. -/
theorem family [NeZero N] (hN : 5 ≤ N) (ho : Odd N) (a : Fin N → (Fin N → Fin d) → ℂ) :
    cs (hf N) * (N * ∑ i, (star (a i) ⬝ᵥ a i).re) +
        (1 - cs (hf N)) * (∑ i, ∑ j, (star (a i) ⬝ᵥ a j).re) ≤
      N * ∑ i, (star (a i) ⬝ᵥ a (finRotate N i)).re := by
  have h := Finset.sum_le_sum fun σ (_ : σ ∈ (Finset.univ : Finset (Fin N → Fin d))) =>
    ring_ineq' hN ho fun i => a i σ
  have e1 : ∑ i, (star (a i) ⬝ᵥ a i).re = ∑ σ, ∑ i, ‖a i σ‖ ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => dot_re _
  have e2 : ∑ i, ∑ j, (star (a i) ⬝ᵥ a j).re = ∑ σ, ‖∑ i, a i σ‖ ^ 2 := by
    have h1 (σ : Fin N → Fin d) : ‖∑ i, a i σ‖ ^ 2 = ∑ i, ∑ j, (star (a i σ) * a j σ).re := by
      rw [← Complex.ofReal_re (‖∑ i, a i σ‖ ^ 2), ← star_mul_re, star_sum, Finset.sum_mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => Complex.re_sum _ _
    simp_rw [h1, dotProduct, Complex.re_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N → Fin d)))]
    rw [Finset.sum_comm]
    rfl
  have e3 : ∑ i, (star (a i) ⬝ᵥ a (finRotate N i)).re =
      ∑ σ, ∑ i, (star (a i σ) * a (finRotate N i) σ).re := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct, Complex.re_sum]; rfl
  rw [e1, e2, e3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact h

/-- For odd N ≥ 5, a lower bound for the expectation of half the Hamiltonian in terms of the norm and
the expectation of the squared total spin. -/
theorem lower [NeZero N] (hN : 5 ≤ N) (ho : Odd N) (v : (Fin N → Fin d) → ℂ) :
    cs (hf N) * (N * (N * (((d : ℝ) - 1) / 2 * (((d : ℝ) - 1) / 2 + 1) * ∑ σ, ‖v σ‖ ^ 2))) +
        (1 - cs (hf N)) * (star v ⬝ᵥ (totalSpinSq N d *ᵥ v)).re ≤
      N * (star v ⬝ᵥ (ham N d *ᵥ v)).re := by
  have hre (i j : Fin N) : (star v ⬝ᵥ (exchange d i j *ᵥ v)).re =
      (star (atSite i (sz d) *ᵥ v) ⬝ᵥ (atSite j (sz d) *ᵥ v)).re +
      2⁻¹ * ((star (atSite i (sm d) *ᵥ v) ⬝ᵥ (atSite j (sm d) *ᵥ v)).re +
        (star (atSite i (sp d) *ᵥ v) ⬝ᵥ (atSite j (sp d) *ᵥ v)).re) := by
    rw [exchange_dot, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.add_re,
      Complex.re_ofReal_mul, Complex.add_re]
  have e1 : N * (((d : ℝ) - 1) / 2 * (((d : ℝ) - 1) / 2 + 1) * ∑ σ, ‖v σ‖ ^ 2) =
      ∑ i : Fin N, (star v ⬝ᵥ (exchange d i i *ᵥ v)).re := by
    have h (i : Fin N) : (star v ⬝ᵥ (exchange d i i *ᵥ v)).re =
        ((d : ℝ) - 1) / 2 * (((d : ℝ) - 1) / 2 + 1) * ∑ σ, ‖v σ‖ ^ 2 := by
      rw [exchange_self, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, dot_re]
    simp_rw [h]; simp
  have e2 : (star v ⬝ᵥ (totalSpinSq N d *ᵥ v)).re =
      ∑ i : Fin N, ∑ j : Fin N, (star v ⬝ᵥ (exchange d i j *ᵥ v)).re := by
    simp only [totalSpinSq, sum_mulVec, dotProduct_sum, Complex.re_sum]
  have e3 : (star v ⬝ᵥ (ham N d *ᵥ v)).re =
      ∑ i : Fin N, (star v ⬝ᵥ (exchange d i (finRotate N i) *ᵥ v)).re := by
    simp only [ham, sum_mulVec, dotProduct_sum, Complex.re_sum]
  rw [e1, e2, e3]
  simp_rw [hre]
  have hz := family hN ho fun i => atSite i (sz d) *ᵥ v
  have hm := family hN ho fun i => atSite i (sm d) *ᵥ v
  have hp := family hN ho fun i => atSite i (sp d) *ᵥ v
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hz hm hp ⊢
  linarith

theorem ham_two (N d : ℕ) : hamiltonian N d = (2 : ℂ) • ham N d := rfl

/-- For N ≥ 2 and d ≥ 1 a least level g exists, and half of it times the squared norm of any vector is at most
the expectation of half the Hamiltonian. -/
theorem ground (hN : 2 ≤ N) (hd : 1 ≤ d) :
    ∃ g : ℝ, IsLeast (levels N d) g ∧ ∀ v : (Fin N → Fin d) → ℂ,
      g / 2 * ∑ σ, ‖v σ‖ ^ 2 ≤ (∑ σ, star (v σ) * (ham N d).mulVec v σ).re := by
  classical
  let L := WithLp.linearEquiv 2 ℂ ((Fin N → Fin d) → ℂ)
  let T := Matrix.toEuclideanLin (ham N d)
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (ham_hermitian hN)
  have hTL (v) : L (T v) = (ham N d).mulVec (L v) := rfl
  have : Nonempty (Fin N → Fin d) := ⟨fun _ => ⟨0, by omega⟩⟩
  obtain ⟨E, ⟨v, hv, hEv⟩, hmin⟩ := exists_min T hT
  have hbound : ∀ u : (Fin N → Fin d) → ℂ,
      E * ∑ σ, ‖u σ‖ ^ 2 ≤ (∑ σ, star (u σ) * (ham N d).mulVec u σ).re := by
    intro u
    have h := hmin (L.symm u)
    have h1 : ‖L.symm u‖ ^ 2 = ∑ σ, ‖u σ‖ ^ 2 := EuclideanSpace.norm_sq_eq _
    rw [h1] at h
    refine h.trans (le_of_eq ?_)
    rw [← inner_conj_symm, RCLike.conj_re, PiLp.inner_apply]
    change Complex.re _ = Complex.re _
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact mul_comm _ _
  refine ⟨2 * E, ⟨?_, ?_⟩, fun u => by rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]; exact hbound u⟩
  · refine Module.End.hasEigenvalue_of_hasEigenvector (x := L v) ⟨mem_eig.mpr ?_, ?_⟩
    · have h1 : (ham N d).mulVec (L v) = (E : ℂ) • L v := by rw [← hTL, hEv, map_smul]
      rw [ham_two, smul_mulVec, h1, smul_smul]; push_cast; rfl
    · intro h; exact hv (L.injective (h.trans (map_zero L).symm))
  · intro e he
    obtain ⟨u, hu⟩ := he.exists_hasEigenvector
    have h1 := mem_eig.mp hu.1
    have h2 : (ham N d).mulVec u = ((e / 2 : ℝ) : ℂ) • u := by
      rw [ham_two, smul_mulVec] at h1
      have h3 := congrArg (fun x => (2 : ℂ)⁻¹ • x) h1
      simp only [smul_smul] at h3
      rw [inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul] at h3
      rw [h3]; congr 1; push_cast; ring
    have h := hbound u
    have h4 : (∑ σ, star (u σ) * (ham N d).mulVec u σ).re = e / 2 * ∑ σ, ‖u σ‖ ^ 2 := by
      change (star u ⬝ᵥ (ham N d *ᵥ u)).re = _
      rw [h2, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, dot_re]
    rw [h4] at h
    have h5 : 0 < ∑ σ, ‖u σ‖ ^ 2 := by
      obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hu.2
      refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨σ, Finset.mem_univ _, ?_⟩
      have : 0 < ‖u σ‖ := norm_pos_iff.mpr hσ
      positivity
    have := le_of_mul_le_mul_right h h5
    linarith

theorem spin_bound (N d : ℕ) (hN : 7 ≤ N) (ho : Odd N) (hd : 2 ≤ d) (he : Even d) :
    (∃ g : ℝ, IsLeast (levels N d) g) ∧
    ∀ g : ℝ, IsLeast (levels N d) g → ∀ (c : ℝ) (v : (Fin N → Fin d) → ℂ), v ≠ 0 →
      hamiltonian N d *ᵥ v = (g : ℂ) • v → totalSpinSq N d *ᵥ v = (c : ℂ) • v →
      4 * c < N * ((N : ℝ) - 1) * ((d : ℝ) - 1) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨g₀, hg₀, hmin⟩ := ground (N := N) (d := d) (by omega) (by omega)
  refine ⟨⟨g₀, hg₀⟩, fun g hg c v hv hH hS => ?_⟩
  obtain rfl : g = g₀ := hg.unique hg₀
  have hodd : Odd (N * (d - 1)) := ho.mul (Nat.Even.sub_odd (by omega) he odd_one)
  obtain ⟨a, ha⟩ := hodd
  have hNR : (7 : ℝ) ≤ N := by exact_mod_cast hN
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h7 : 7 ≤ N * (d - 1) := le_trans hN (Nat.le_mul_of_pos_right _ (by omega))
  have haR : (N : ℝ) * ((d : ℝ) - 1) = 2 * a + 1 := by
    have h1 : ((N * (d - 1) : ℕ) : ℝ) = ((2 * a + 1 : ℕ) : ℝ) := by rw [ha]
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h1
    push_cast at h1; exact h1
  have hup := trial_bound (N := N) (d := d) (by omega) hd (a := a) (by omega) (by omega) hmin
  have hup' : g / 2 ≤ N * (((d : ℝ) - 1) / 2) ^ 2 + ((d : ℝ) - 1) * a * (cs (hf N) - 1) +
      (1 - cs (hf N)) * ((d : ℝ) - 1) * ((a : ℝ) - 1) / 2 := by
    refine hup.trans (le_of_eq ?_)
    have ha0 : (a : ℝ) ≠ 0 := by
      have : a ≠ 0 := by omega
      exact_mod_cast this
    rw [haR]
    field_simp
    ring
  have hlow := lower (N := N) (d := d) (by omega) ho v
  have hpos : 0 < ∑ σ, ‖v σ‖ ^ 2 := by
    obtain ⟨σ, hσ⟩ := Function.ne_iff.mp hv
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨σ, Finset.mem_univ _, ?_⟩
    have : 0 < ‖v σ‖ := norm_pos_iff.mpr hσ
    positivity
  have h2 : (star v ⬝ᵥ (ham N d *ᵥ v)).re = g / 2 * ∑ σ, ‖v σ‖ ^ 2 := by
    have h1 : (star v ⬝ᵥ (hamiltonian N d *ᵥ v)).re = g * ∑ σ, ‖v σ‖ ^ 2 := by
      rw [hH, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, dot_re]
    rw [ham_two, smul_mulVec, dotProduct_smul, smul_eq_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul] at h1
    linarith
  rw [h2, hS, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, dot_re] at hlow
  have hlow' : cs (hf N) * (N * (N * (((d : ℝ) - 1) / 2 * (((d : ℝ) - 1) / 2 + 1)))) +
      (1 - cs (hf N)) * c ≤ N * (g / 2) := by
    refine le_of_mul_le_mul_right ?_ hpos
    linarith
  have hc1 : -1 < cs (hf N) := by
    rw [cs_hf ho, neg_lt_neg_iff, ← Real.cos_zero]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ (by positivity)
    exact div_le_self Real.pi_pos.le (by linarith)
  have hc2 := (cs_hf_bounds (N := N)).2
  have h3 := mul_le_mul_of_nonneg_left hup' (show (0 : ℝ) ≤ N by linarith)
  have ha' : (a : ℝ) = (N * ((d : ℝ) - 1) - 1) / 2 := by linarith
  rw [ha'] at h3
  have hND : 0 < (N : ℝ) * ((d : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hk : 0 < 1 - cs (hf N) ∨ cs (hf N) = 1 := by
    rcases hc2.lt_or_eq with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr h
  have hneg : cs (hf N) < 1 := by
    refine lt_of_le_of_ne hc2 fun h => ?_
    rw [cs_hf ho] at h
    have : 0 ≤ Real.cos (Real.pi / N) := by
      refine Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by have := Real.pi_pos; have : 0 ≤ Real.pi / N := by positivity
                                                            linarith) ?_
      exact div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith)
    linarith
  have h5 : 0 < 1 - cs (hf N) := by linarith
  have h6 : 4 * ((1 - cs (hf N)) * c) < (1 - cs (hf N)) * (N * ((N : ℝ) - 1) * ((d : ℝ) - 1)) := by
    have h8 : 0 < (1 + cs (hf N)) * ((N : ℝ) * (N * ((d : ℝ) - 1))) :=
      mul_pos (by linarith) (mul_pos (by linarith) hND)
    linarith
  refine lt_of_mul_lt_mul_left ?_ h5.le
  linarith

end RingSpin
end

theorem OMA.solution : OMA.R_heisenberg_odd_ring_first_excited_state_R1_H3_R1.H1 :=
  RingSpin.spin_bound
