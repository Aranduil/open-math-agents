import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076e9a1458124c7240f5e12907f8e88ccb2b1e5c/proofs/FermatCatalanConjecture.fermat_catalan.lean
-- Credit: @jsbls. 本文件按证明依赖抽取并适配于固定指数的情形。
/-!
Fermat-Catalan conjecture. Adapted for Lean 4.33.1.
Adapted from OpenAI, openai/math 2c4c41bc28c6b9ea621a8ca587988cfff55c269c, Apache License 2.0.
The adaptation uses powered triples and proves the bounds with explicit arithmetic lemmas.
See LICENSE for Apache License 2.0. The source includes these upstream notices.

GaussianAbsolute.lean
Port of `OAI/LinearAlgebra/SpectralBooks/GaussianAbsolute.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode and namespace.

Rank.lean
`det_submatrix_ne_zero_iff` adapts and generalizes code from
OAI/Computability/VPVNP/RankMinors.lean (OpenAI; Apache-2.0; see LICENSE).
`finrank_map_add_finrank_inf_ker` adapts code from
OAI/Computability/RationalHitting/LaurentReduction.lean (same license).

ZariskiCurve.lean
Includes a modified port of `OAI/LinearAlgebra/SpectralBooks/ZariskiCurve.lean` from
OpenAI's November release under Apache License 2.0 (see LICENSE). Changes include module mode,
namespace and naming conventions. We also record the definitional equality with Mathlib's
zero locus of the vanishing ideal, and add lemmas to show membership using interpolation.

PowerSpan.lean
Port of `OAI/LinearAlgebra/SpectralBooks/PowerSpan.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode, names and use of `Tensor.tpow`.

Batcher.lean
Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g. section Network is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.

KroneckerRank.lean
Modified port of OAI/LinearAlgebra/SpectralBooks/KroneckerRank.lean
from openai/math, 231fff3d84657fd4e36282e32c099d048bbe6b68.
Apache 2.0; see LICENSE.

Factor the powers with exponents at most 13. Use OpenAI's finite list argument and logarithmic gain.
Adapted from openai/math 2c4c41bc, OAI/NumberTheory/ABC/Rational/{Deduction,ProbesDivisor,ProbesMain}.lean, under Apache 2.0.
The coefficient and matrix arguments adapt Residual/HassePower.lean and Rational/Saving.lean from the same source.
The digit encoding follows the ideas of Rational/ProbesCodes and Rational/ProbesArch.
The dimension estimates adapt Rational/ProbesDimensions using coordinate division.
The choice of a common list at many primes follows Rational/Selection.lean.
Witt vectors, counting, elimination and targets adapt OpenAI's ABC proof at the same revision.
The argument for simultaneous certificates adapts Rational, Residual and Split from that proof.
-/
noncomputable section
namespace FermatCatalanBlocks
def weight (e:ℕ) : ℕ := max 6 (41/e+1)
lemma weight_le {s e:ℕ} (hs:0 < s) (hle:s ≤ e) : weight e ≤ weight s :=
  max_le_max le_rfl (Nat.add_le_add_right (Nat.div_le_div_left hle hs) 1)
lemma sorted_weights {m n k:ℕ} (hm:0 < m) (mn:m ≤ n) (nk:n ≤ k)
    (hyp:(1/m:ℝ)+1/n+1/k < 1) :
    weight m+weight n+weight k ≤ 41 := by
  have hn:0 < n := hm.trans_le mn
  have hk:0 < k := hn.trans_le nk
  have rec_le {x y:ℕ} (hx:0 < x) (hxy:x ≤ y) : (1/y:ℝ) ≤ 1/x :=
    one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast hxy)
  have avoid (a b c:ℕ) (ha:m ≤ a) (hb:n ≤ b) (hc:k ≤ c)
      (wall:(1:ℝ) ≤ 1/a+1/b+1/c) : False :=
    hyp.not_ge (wall.trans (add_le_add (add_le_add (rec_le hm ha) (rec_le hn hb)) (rec_le hk hc)))
  have m2:2 ≤ m := by
    by_contra! h
    have h1:m = 1 := by omega
    rw [h1] at hyp
    norm_num only [Nat.cast_one,div_one] at hyp
    have hn0:(0:ℝ) ≤ 1/n := by positivity
    have hk0:(0:ℝ) ≤ 1/k := by positivity
    linarith
  have n3:3 ≤ n := by
    by_contra! h
    have mlo := rec_le hm (show m ≤ 2 by omega)
    have nlo := rec_le hn (show n ≤ 2 by omega)
    have hk0:(0:ℝ) ≤ 1/k := by positivity
    linarith
  have covers:(2 ≤ m ∧ 3 ≤ n ∧ 7 ≤ k) ∨ (2 ≤ m ∧ 4 ≤ n ∧ 5 ≤ k) ∨
      (3 ≤ m ∧ 3 ≤ n ∧ 4 ≤ k) := by
    by_cases m3:3 ≤ m
    · right; right
      refine ⟨m3,n3, ?_⟩
      by_contra! h
      exact avoid 3 3 3 (by omega) (by omega) (by omega) (by norm_num)
    · by_cases n4:4 ≤ n
      · right; left
        refine ⟨m2,n4, ?_⟩
        by_contra! h
        exact avoid 2 4 4 (by omega) (by omega) (by omega) (by norm_num)
      · left
        refine ⟨m2,n3, ?_⟩
        by_contra! h
        exact avoid 2 3 6 (by omega) (by omega) (by omega) (by norm_num)
  rcases covers with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩ <;>
    exact (Nat.add_le_add (Nat.add_le_add (weight_le (by decide) a) (weight_le (by decide) b))
      (weight_le (by decide) c)).trans (by decide)
lemma weight_sum {m n k:ℕ} (hm:0 < m) (hn:0 < n) (hk:0 < k)
    (hyp:(1/m:ℝ)+1/n+1/k < 1) :
    weight m+weight n+weight k ≤ 41 := by
  have perm (x y z:ℕ) (hx:0 < x) (xy:x ≤ y) (yz:y ≤ z)
      (hs:(1/x:ℝ)+1/y+1/z = 1/m+1/n+1/k)
      (hw:weight x+weight y+weight z = weight m+weight n+weight k) :
      weight m+weight n+weight k ≤ 41 :=
    hw ▸ sorted_weights hx xy yz (hs.trans_lt hyp)
  rcases le_total m n with mn | nm
  · rcases le_total n k with nk | kn
    · exact sorted_weights hm mn nk hyp
    · rcases le_total m k with mk | km
      · exact perm m k n hm mk kn (by ring) (by omega)
      · exact perm k m n hk km mn (by ring) (by omega)
  · rcases le_total m k with mk | km
    · exact perm n m k hn nm mk (by ring) (by omega)
    · rcases le_total n k with nk | kn
      · exact perm n k m hn nk km (by ring) (by omega)
      · exact perm k n m hk kn nm (by ring) (by omega)
structure Block (x:ℕ) where
  u:ℕ
  v:ℕ
  r:ℕ
  hu:0 < u
  hv:0 < v
  hr:0 < r
  limit:r ≤ 13
  value:u^13*v^r = x
def Block.mass {x:ℕ} (B:Block x) : ℕ := B.u*B.v
lemma Block.positive {x:ℕ} (B:Block x) : 0 < B.mass :=
  Nat.mul_pos B.hu B.hv
def block {a e:ℕ} (ha:0 < a) (he:0 < e) : Block (a^e) where
  u := a^((e - 1)/13)
  v := a
  r := (e - 1) % 13+1
  hu := pow_pos ha _
  hv := ha
  hr := Nat.succ_pos _
  limit := by omega
  value := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
lemma mass_bound {a e:ℕ} (ha:0 < a) (he:0 < e) :
    (block ha he).mass^42 ≤ (a^e)^weight e := by
  change (a^((e - 1)/13)*a)^42 ≤ _
  rw [← pow_succ, ← pow_mul, ← pow_mul]
  apply pow_le_pow_right₀ ha
  by_cases h:e ≤ 13
  · refine le_trans ?_ (Nat.mul_le_mul_left e (le_max_right 6 (41/e+1)))
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_add_div 41 e
    have := Nat.mod_lt 41 he
    omega
  · refine le_trans ?_ (Nat.mul_le_mul_left e (le_max_left 6 (41/e+1)))
    omega
lemma joint_mass {a b c m n k:ℕ} (ha:0 < a) (hb:0 < b) (hc:0 < c)
    (hm:0 < m) (hn:0 < n) (hk:0 < k)
    (eqn:a^m+b^n = c^k) (hyp:(1/m:ℝ)+1/n+1/k < 1) :
    ((block ha hm).mass*(block hb hn).mass*(block hc hk).mass)^42 < (c^k)^41 := by
  have A:a^m < c^k := eqn ▸ Nat.lt_add_of_pos_right (pow_pos hb n)
  have B:b^n ≤ c^k := eqn ▸ Nat.le_add_left _ _
  have hp:0 < weight m := lt_of_lt_of_le (by decide:0 < 6) (le_max_left ..)
  have ax := (mass_bound ha hm).trans_lt (Nat.pow_lt_pow_left A hp.ne')
  have bx := (mass_bound hb hn).trans (Nat.pow_le_pow_left B (weight n))
  have ab := (Nat.mul_lt_mul_of_pos_right ax (pow_pos (block hb hn).positive 42)).trans_le
    (Nat.mul_le_mul_left _ bx)
  rw [mul_pow,mul_pow]
  refine ((Nat.mul_lt_mul_of_pos_right ab (pow_pos (block hc hk).positive 42)).trans_le
    (Nat.mul_le_mul_left _ (mass_bound hc hk))).trans_le ?_
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (pow_pos hc _) (weight_sum hm hn hk hyp)
open FermatCatalanConjecture
lemma packed : ∀ t ∈ FermatCatalanSet,0 < t.1 ∧ 0 < t.2.1 ∧ t.1.Coprime t.2.1 ∧
    t.1+t.2.1 = t.2.2 ∧ ∃ A:Block t.1, ∃ B:Block t.2.1, ∃ C:Block t.2.2,
      (A.mass*B.mass*C.mass)^42 < t.2.2^41 := by
  rintro _ ⟨f,⟨pos,coprime,eqn,hyp⟩,rfl⟩
  have window:(Finset.Icc (3:Fin 6) 5) = {3,4,5} := by decide
  have c01:(f 0).Coprime (f 1) := coprime (by simp) (by simp) (by decide)
  refine ⟨pow_pos (pos _) _,pow_pos (pos _) _,(c01.pow_left _).pow_right _,eqn,
    block (pos 0) (pos 3),block (pos 1) (pos 4),block (pos 2) (pos 5), ?_⟩
  apply joint_mass (pos 0) (pos 1) (pos 2) (pos 3) (pos 4) (pos 5) eqn
  simpa [window,add_assoc] using hyp
lemma fixed_gap {R C:ℕ} (hR:0 < R) (h:R^42 < C^41) :
    Real.log R ≤ (1 - (1:ℝ)/42)*Real.log C := by
  have hpow:(R:ℝ)^42 < (C:ℝ)^41 := by exact_mod_cast h
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow,Real.log_pow] at hlog
  norm_num at hlog
  linarith
structure PowerTriple where
  a:ℕ
  b:ℕ
  c:ℕ
  apos:0 < a
  ab:a ≤ b
  add:a+b = c
  cop:a.Coprime b
  power:(a,b,c) ∈ FermatCatalanSet ∨ (b,a,c) ∈ FermatCatalanSet
  A:Block a
  B:Block b
  C:Block c
  budget:(A.mass*B.mass*C.mass)^42 < c^41
lemma PowerTriple.gap (t:PowerTriple) :
    Real.log t.A.mass+Real.log t.B.mass+Real.log t.C.mass ≤
      (1 - (1:ℝ)/42)*Real.log t.c := by
  have a := t.A.positive
  have b := t.B.positive
  have c := t.C.positive
  have h := fixed_gap (Nat.mul_pos (Nat.mul_pos a b) c) t.budget
  rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at h
  exact h
lemma PowerTriple.gain (t:PowerTriple) {s:ℝ} (hs:1/s ≤ 1/4200)
    (hh:8400 ≤ Real.log t.c) :
    (Real.log t.c+Real.log t.a)/2+(5/4200+1/s)*Real.log t.c ≤
      (1/2 - 3/4200)*(Real.log t.a+Real.log t.b+Real.log t.c) -
        (Real.log t.A.mass+Real.log t.B.mass+Real.log t.C.mass)/2 := by
  have hb := t.apos.trans_le t.ab
  have hc:0 < t.c := t.add ▸ Nat.add_pos_left t.apos _
  have hab := Real.log_le_log (Nat.cast_pos.mpr t.apos) (Nat.cast_le.mpr t.ab)
  have hbc:t.b ≤ t.c := t.add ▸ Nat.le_add_left _ _
  have hb' := Real.log_le_log (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr hbc)
  have hcb:t.c ≤ t.b*2 := by rw [← t.add,mul_two]; exact Nat.add_le_add_right t.ab _
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hc) (Nat.cast_le.mpr hcb)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by norm_num)] at hlog
  have hfee := mul_le_mul_of_nonneg_right hs (show 0 ≤ Real.log t.c by linarith only [hh])
  linarith only [t.gap,hab,hb',hlog,Real.log_le_self (by norm_num:(0:ℝ) ≤ 2),hh,hfee]
def copies (T J i:ℕ) : ℕ := (2098*(i*T) - 2100*T)/4200 - 3*J
lemma copies_lb {T J i:ℕ} (hj:4200*(3*J+1) ≤ T) (hi:0 < i) :
    (T:ℝ)*((1/2 - 3/4200)*i - 1/2) ≤ copies T J i := by
  have h:2097*(i*T) ≤ 2100*T+4200*copies T J i := by
    have hiT:T ≤ i*T := Nat.le_mul_of_pos_left T hi
    unfold copies
    omega
  have hr:(2097:ℝ)*(i*(T:ℝ)) ≤ 2100*T+4200*copies T J i := by
    exact_mod_cast h
  linarith only [hr]
def Block.divisor {x:ℕ} (B:Block x) (T J:ℕ) : ℕ :=
  B.u^copies T J 13*B.v^copies T J B.r
lemma Block.divisor_dvd {x:ℕ} (B:Block x) (T J:ℕ) : B.divisor T J ∣ x^T := by
  have upper (i:ℕ) : copies T J i ≤ i*T := by unfold copies; omega
  have eq:x^T = B.u^(13*T)*B.v^(B.r*T) := by
    conv_lhs => rw [← B.value,mul_pow, ← pow_mul, ← pow_mul]
  rw [eq]
  exact mul_dvd_mul (pow_dvd_pow _ (upper 13)) (pow_dvd_pow _ (upper B.r))
lemma Block.log_divisor {x T J:ℕ} (B:Block x) (hj:4200*(3*J+1) ≤ T) :
    (T:ℝ)*((1/2 - 3/4200)*Real.log x - Real.log B.mass/2) ≤
      Real.log (B.divisor T J) := by
  have hu := B.hu
  have hv := B.hv
  have he:Real.log x = Real.log (B.u^13*B.v^B.r:ℕ) :=
    congrArg (fun n:ℕ => Real.log n) B.value.symm
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at he
  rw [he,Block.mass,Block.divisor,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  have left := mul_le_mul_of_nonneg_right (copies_lb hj (by decide:0 < 13))
    (Real.log_nonneg (Nat.one_le_cast.mpr hu))
  have right := mul_le_mul_of_nonneg_right (copies_lb hj B.hr)
    (Real.log_nonneg (Nat.one_le_cast.mpr hv))
  linarith only [left,right]
lemma PowerTriple.saving (t:PowerTriple) {s:ℝ} (hs:1/s ≤ 1/4200)
    (hh:8400 ≤ Real.log t.c) {T J:ℕ} (hj:4200*(3*J+1) ≤ T) :
    (T:ℝ)*((Real.log t.c+Real.log t.a)/2+(5/4200+1/s)*Real.log t.c) ≤
      Real.log (t.A.divisor T J)+Real.log (t.B.divisor T J)+Real.log (t.C.divisor T J) := by
  have h := mul_le_mul_of_nonneg_left (t.gain hs hh) (Nat.cast_nonneg (α := ℝ) T)
  linarith only [h,t.A.log_divisor hj,t.B.log_divisor hj,t.C.log_divisor hj]
open MvPolynomial
variable {σ Row Col:Type*}
lemma coeff_power (P:MvPolynomial σ ℤ) (b:ℕ) (k:σ →₀ ℕ) :
    constantCoeff P^(b - k.degree) ∣ (P^b).coeff k := by
  classical
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [pow_succ,MvPolynomial.coeff_mul]
    apply Finset.dvd_sum
    rintro ⟨i,j⟩ hij
    obtain rfl:i+j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change _ ∣ (P^b).coeff i*P.coeff j
    rw [map_add]
    by_cases hj:j = 0
    · subst j
      rw [map_zero, ← MvPolynomial.constantCoeff_eq]
      have hm := mul_dvd_mul (ih i) (dvd_refl (constantCoeff P))
      rw [← pow_succ] at hm
      exact dvd_trans (pow_dvd_pow _ (by omega)) hm
    · have hn:j.degree ≠ 0 := mt j.degree_eq_zero_iff.mp hj
      exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (ih i) _)
def reserve (T J i:ℕ) : ℕ := (2098*(i*T) - 2100*T)/4200 - 2*J
def shift (z:σ → ℤ) : MvPolynomial σ ℤ →+* MvPolynomial σ ℤ :=
  eval₂Hom C (fun i => X i+C (z i))
lemma shift_constant (z:σ → ℤ) (P:MvPolynomial σ ℤ) :
    constantCoeff (shift z P) = eval z P := by
  have h:constantCoeff.comp (shift z) = eval z := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [shift]
  exact DFunLike.congr_fun h P
abbrev Monomials (σ:Type*) (n:ℕ) := {k:σ →₀ ℕ // k.degree ≤ n}
abbrev Rows (σ:Type*) (L:Fin 3 → ℕ) := Σ i:Fin 3,Monomials σ (L i)
structure Probe {σ:Type*} {x:ℕ} (B:Block x) (z:σ → ℤ) where
  U:MvPolynomial σ ℤ
  V:MvPolynomial σ ℤ
  hu:eval z U = B.u
  hv:eval z V = B.v
variable {x J:ℕ} {B:Block x} {z:σ → ℤ}
def Probe.matrix (P:Probe B z) (T J:ℕ) (L:Fin 3 → ℕ) (ℓ:Fin 3) :
    Matrix (Rows σ L) (Monomials σ J) ℤ :=
  Matrix.of fun i j => if i.1 = ℓ then
    (shift z (P.U^reserve T J 13*P.V^reserve T J B.r*monomial i.2.val 1)).coeff j.val
    else 0
lemma Probe.divides (P:Probe B z) (T J:ℕ) (L:Fin 3 → ℕ) (ℓ:Fin 3)
    (i:Rows σ L) (j:Monomials σ J) :
    (B.divisor T J:ℤ) ∣ P.matrix T J L ℓ i j := by
  classical
  rw [Probe.matrix,Matrix.of_apply]
  by_cases hi:i.1 = ℓ
  case neg => rw [if_neg hi]; exact dvd_zero _
  rw [if_pos hi,map_mul,map_mul,map_pow,map_pow]
  have hm := j.property
  rw [MvPolynomial.coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨s,t⟩ hst
  have heq:s+t = j.val := Finset.HasAntidiagonal.mem_antidiagonal.mp hst
  rw [← heq,map_add] at hm
  change _ ∣ (shift z P.U^reserve T J 13*shift z P.V^reserve T J B.r).coeff s *
    (shift z (monomial i.2.val 1)).coeff t
  apply dvd_mul_of_dvd_left
  rw [MvPolynomial.coeff_mul]
  apply Finset.dvd_sum
  rintro ⟨a,b⟩ hab
  have e:a+b = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [← e,map_add] at hm
  change _ ∣ (shift z P.U^reserve T J 13).coeff a*(shift z P.V^reserve T J B.r).coeff b
  rw [Block.divisor,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow, ← P.hu, ← P.hv,
    ← shift_constant, ← shift_constant]
  exact mul_dvd_mul
    (dvd_trans (pow_dvd_pow _ (by unfold copies reserve; omega))
      (coeff_power (shift z P.U) (reserve T J 13) a))
    (dvd_trans (pow_dvd_pow _ (by unfold copies reserve; omega))
      (coeff_power (shift z P.V) (reserve T J B.r) b))
def Saving (fee:ℝ) (M:Fin 3 → Matrix Row Col ℤ) : Prop :=
  ∃ d:Fin 3 → ℕ,(∀ i,0 < d i) ∧
    (Pairwise fun i j => (d i).Coprime (d j)) ∧
    (∀ i r c,(d i:ℤ) ∣ M i r c) ∧
    ∀ r c, |(M 0 r c:ℝ)| ≤ Real.exp ((∑ i,Real.log (d i)) - fee)
lemma Block.divisor_pos (B:Block x) (T J:ℕ) : 0 < B.divisor T J :=
  Nat.mul_pos (pow_pos B.hu _) (pow_pos B.hv _)
def GoodProbe (fee height:ℝ) (M:Fin 3 → Matrix Row Col ℤ) : Prop :=
  (∀ i r c, |(M i r c:ℝ)| ≤ Real.exp (3*height)) ∧
    Saving fee M ∧ ∀ i ≠ 0, ∀ r c c',M 0 r c*M i r c' = 0
lemma PowerTriple.matrix_saving (t:PowerTriple) {s:ℝ} (hs:4200 ≤ s)
    (hh:8400 ≤ Real.log t.c) {T:ℕ} (hj:4200*(3*J+1) ≤ T)
    (L:Fin 3 → ℕ) (P:Probe t.A z) (Q:Probe t.B z) (R:Probe t.C z)
    (arch : ∀ i j, |(P.matrix T J L 0 i j:ℝ)| ≤ Real.exp
      (T*((Real.log t.c+Real.log t.a)/2+5/4200*Real.log t.c)))
    (bound : ∀ i r c, |(![P.matrix T J L 0,Q.matrix T J L 1,R.matrix T J L 2] i r c:ℝ)| ≤
      Real.exp (3*(T*Real.log t.c))) :
    GoodProbe (1/s*(T*Real.log t.c)) (T*Real.log t.c)
      ![P.matrix T J L 0,Q.matrix T J L 1,R.matrix T J L 2] := by
  refine ⟨bound, ?_, ?_⟩
  case refine_2 =>
    intro i hi r c d
    fin_cases i
    · exact (hi rfl).elim
    · change P.matrix T J L 0 r c*Q.matrix T J L 1 r d = 0
      by_cases h:r.1 = 0 <;> simp [Probe.matrix,h]
    · change P.matrix T J L 0 r c*R.matrix T J L 2 r d = 0
      by_cases h:r.1 = 0 <;> simp [Probe.matrix,h]
  have hac:t.a.Coprime t.c := by rw [← t.add]; exact Nat.coprime_self_add_right.mpr t.cop
  have hbc:t.b.Coprime t.c := by rw [← t.add]; exact Nat.coprime_add_self_right.mpr t.cop.symm
  have ab := Nat.Coprime.of_dvd (t.A.divisor_dvd T J) (t.B.divisor_dvd T J) (t.cop.pow T T)
  have ac := Nat.Coprime.of_dvd (t.A.divisor_dvd T J) (t.C.divisor_dvd T J) (hac.pow T T)
  have bc := Nat.Coprime.of_dvd (t.B.divisor_dvd T J) (t.C.divisor_dvd T J) (hbc.pow T T)
  refine ⟨![t.A.divisor T J,t.B.divisor T J,t.C.divisor T J], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact t.A.divisor_pos T J
    · exact t.B.divisor_pos T J
    · exact t.C.divisor_pos T J
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | exact ab | exact ac | exact bc | exact ab.symm | exact ac.symm | exact bc.symm
  · intro i r c
    fin_cases i
    · exact P.divides T J L 0 r c
    · exact Q.divides T J L 1 r c
    · exact R.divides T J L 2 r c
  · intro i j
    apply (arch i j).trans
    rw [Real.exp_le_exp,Fin.sum_univ_three]
    change _ ≤ Real.log (t.A.divisor T J)+Real.log (t.B.divisor T J) +
      Real.log (t.C.divisor T J) - _
    linarith only [t.saving (one_div_le_one_div_of_le (by norm_num) hs) hh hj]
def Major (p:MvPolynomial σ ℤ) (a:ℝ) : Prop :=
  0 ≤ a ∧ ∀ (q:MvPolynomial σ ℤ) (b:ℝ),0 ≤ b →
    (∀ d, |((q.coeff d:ℤ) : ℝ)| ≤ b) → ∀ d, |(((p*q).coeff d:ℤ) : ℝ)| ≤ a*b
namespace Major
variable {p q:MvPolynomial σ ℤ} {a b:ℝ}
lemma coeff (hp:Major p a) (d:σ →₀ ℕ) : |((p.coeff d:ℤ) : ℝ)| ≤ a := by
  classical
  have h (m:σ →₀ ℕ) : |((MvPolynomial.coeff m (1:MvPolynomial σ ℤ) : ℤ) : ℝ)| ≤ 1 := by
    rw [MvPolynomial.coeff_one]
    split <;> norm_num
  simpa using hp.2 1 1 zero_le_one h d
lemma mono (hp:Major p a) (hab:a ≤ b) : Major p b :=
  ⟨hp.1.trans hab,fun r x hx hr d =>
    (hp.2 r x hx hr d).trans (mul_le_mul_of_nonneg_right hab hx)⟩
lemma add (hp:Major p a) (hq:Major q b) : Major (p+q) (a+b) := by
  refine ⟨add_nonneg hp.1 hq.1, ?_⟩
  intro r x hx hr d
  rw [add_mul,MvPolynomial.coeff_add,Int.cast_add,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hp.2 r x hx hr d) (hq.2 r x hx hr d))
lemma mul (hp:Major p a) (hq:Major q b) : Major (p*q) (a*b) := by
  refine ⟨mul_nonneg hp.1 hq.1, ?_⟩
  intro r x hx hr d
  rw [mul_assoc,mul_assoc]
  exact hp.2 _ _ (mul_nonneg hq.1 hx) (hq.2 r x hx hr) d
lemma one:Major (1:MvPolynomial σ ℤ) 1 := by
  refine ⟨zero_le_one,fun r x _ hr d => ?_⟩
  simpa using hr d
lemma pow (hp:Major p a) (n:ℕ) : Major (p^n) (a^n) := by
  induction n with
  | zero => simpa using (one (σ := σ))
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hp
lemma shifted_X (i:σ) (hz : |(z i:ℝ)| + 1 ≤ a) : Major (shift z (X i)) a := by
  classical
  refine ⟨(by linarith [abs_nonneg (z i:ℝ)]), ?_⟩
  intro r x hx hr d
  have hX : |(((X i*r).coeff d:ℤ) : ℝ)| ≤ x := by
    rw [MvPolynomial.coeff_X_mul']
    split
    · exact hr _
    · simpa using hx
  rw [shift,eval₂Hom_X',add_mul,MvPolynomial.coeff_add,Int.cast_add,
    MvPolynomial.coeff_C_mul,Int.cast_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  have ht := mul_le_mul_of_nonneg_left (hr d) (abs_nonneg (z i:ℝ))
  linarith only [ht,hX,mul_le_mul_of_nonneg_right hz hx]
lemma row (hz : ∀ i, |(z i:ℝ)| + 1 ≤ a) (d:σ →₀ ℕ) :
    Major (shift z (monomial d 1)) (a^d.degree) := by
  induction d using Finsupp.induction with
  | zero =>
    rw [monomial_zero',map_one,map_one,map_zero,pow_zero]
    exact one
  | single_add i n f _ _ ih =>
    rw [map_add,Finsupp.degree_single,monomial_single_add,map_mul,map_pow,pow_add]
    exact ((shifted_X i (hz i)).pow n).mul ih
end Major
def digitPoly (base:σ) (d:ℕ → σ) (n:ℕ) : MvPolynomial σ ℤ :=
  ∑ j ∈ Finset.range n,X (d j)*X base^j
lemma digit_major (base:σ) (d:ℕ → σ) {b:ℝ}
    (hbase : |(z base:ℝ)| + 1 ≤ b) (hd : ∀ j, |(z (d j) : ℝ)| + 1 ≤ b - 1)
    (n:ℕ) : Major (shift z (digitPoly base d n)) (b^n - 1) := by
  induction n with
  | zero =>
    simp only [digitPoly,Finset.range_zero,Finset.sum_empty,map_zero,pow_zero,sub_self]
    exact ⟨le_rfl,by intros; simp⟩
  | succ n ih =>
    rw [digitPoly,Finset.sum_range_succ,map_add,map_mul,map_pow]
    have h := (Major.shifted_X (d n) (hd n)).mul ((Major.shifted_X base hbase).pow n)
    exact (ih.add h).mono (by rw [pow_succ]; linarith)
abbrev Slot := Fin 3 × Bool
abbrev Axes (k:ℕ) := Option (Slot × Fin (k+1))
def digitIndex (k:ℕ) (i:Slot) (j:ℕ) : Axes k :=
  some (i,⟨j % (k+1),Nat.mod_lt _ (by omega)⟩)
def point (k b:ℕ) (f:Slot → ℕ) : Axes k → ℤ
  | none => b
  | some (i,j) => (f i/b^j.val % b:ℕ)
variable {k b:ℕ} {f:Slot → ℕ}
lemma digit_identity (b v n:ℕ) :
    (∑ j ∈ Finset.range n,(v/b^j % b)*b^j)+(v/b^n)*b^n = v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,add_assoc,pow_succ, ← Nat.div_div_eq_div_mul]
    conv_lhs => rhs; rhs; rw [Nat.mul_comm (b^n), ← Nat.mul_assoc,Nat.mul_comm _ b]
    rw [← Nat.add_mul,Nat.mod_add_div]
    exact ih
lemma eval_digits {n:ℕ} (i:Slot) (hn:n ≤ k+1) (hv:f i < b^n) :
    eval (point k b f) (digitPoly none (digitIndex k i) n) = f i := by
  have h := digit_identity b (f i) n
  rw [Nat.div_eq_of_lt hv,zero_mul,add_zero] at h
  rw [digitPoly,map_sum]
  calc
    _ = ∑ j ∈ Finset.range n,(((f i/b^j % b)*b^j:ℕ) : ℤ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_range.mp hj).trans_le hn
      rw [map_mul,map_pow,eval_X,eval_X]
      simp only [digitIndex,point,Nat.mod_eq_of_lt hj',Nat.cast_mul,Nat.cast_pow]
    _ = _ := by exact_mod_cast h
lemma digit_norm (hb:0 < b) (i:Slot) (n:ℕ) :
    Major (shift (point k b f) (digitPoly none (digitIndex k i) n)) (((b:ℝ)+1)^n) := by
  apply Major.mono (a := ((b:ℝ)+1)^n-1) _ (sub_le_self _ zero_le_one)
  apply digit_major
  · simp [point]
  · intro j
    simp only [point,digitIndex,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),add_sub_cancel_right]
    exact_mod_cast Nat.succ_le_of_lt (Nat.mod_lt (f i/b^(j % (k+1))) hb)
lemma axes_bound (hb:0 < b) (i:Axes k) :
    |(point k b f i:ℝ)| + 1 ≤ (b:ℝ)+1 := by
  cases i with
  | none => simp [point]
  | some j =>
    rcases j with ⟨s,r⟩
    simp only [point,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    exact add_le_add (Nat.cast_le.mpr (Nat.mod_lt _ hb).le) le_rfl
open Real
def width (t:PowerTriple) (k:ℕ) : ℝ := log t.c/k
def baseAt (w:ℝ) : ℕ := ⌈exp w⌉₊
def digits (w:ℝ) (a:ℕ) : ℕ := ⌊log a/w⌋₊ + 1
lemma base_pos (w:ℝ) : 0 < baseAt w := Nat.ceil_pos.mpr (exp_pos w)
lemma base_upper {w:ℝ} (hw:0 ≤ w) : (baseAt w:ℝ)+1 ≤ exp (w+2) := by
  have low := one_le_exp hw
  have high := Nat.ceil_lt_add_one (exp_pos w).le
  rw [exp_add]
  unfold baseAt
  nlinarith only [high,low,mul_le_mul_of_nonneg_left (add_one_le_exp 2) (exp_pos w).le]
lemma fits_digits {w:ℝ} (hw:0 < w) {a:ℕ} (ha:0 < a) :
    a < baseAt w^digits w a := by
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [Nat.cast_pow]
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos w).le (Nat.le_ceil _) _)
  rw [← exp_nat_mul, ← log_lt_iff_lt_exp (Nat.cast_pos.mpr ha)]
  unfold digits
  rw [Nat.cast_add,Nat.cast_one, ← div_lt_iff₀ hw]
  exact Nat.lt_floor_add_one _
lemma cost_digits {w:ℝ} (hw:0 < w) {a:ℕ} (ha:0 < a) :
    (digits w a:ℝ)*w ≤ log a+w := by
  rw [digits,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  exact add_le_add ((le_div_iff₀ hw).mp (Nat.floor_le
    (div_nonneg (log_nonneg (Nat.one_le_cast.mpr ha)) hw.le))) le_rfl
namespace PowerTriple
def entry (t:PowerTriple) : Fin 3 → ℕ := ![t.a,t.b,t.c]
def part (t:PowerTriple) (i:Fin 3) : Block (t.entry i) :=
  match i with
  | 0 => t.A
  | 1 => t.B
  | 2 => t.C
def bases (t:PowerTriple) (i:Slot) : ℕ :=
  if i.2 then (t.part i.1).v else (t.part i.1).u
lemma entry_le (t:PowerTriple) (i:Fin 3) : t.entry i ≤ t.c := by
  have h:t.b ≤ t.c := t.add ▸ Nat.le_add_left ..
  fin_cases i
  · exact t.ab.trans h
  · exact h
  · exact le_rfl
lemma base_bounds (t:PowerTriple) (i:Slot) : 0 < t.bases i ∧ t.bases i ≤ t.c := by
  let B := t.part i.1
  have lim:B.u^13*B.v^B.r ≤ t.c := B.value.trans_le (t.entry_le i.1)
  unfold bases
  split
  · exact ⟨B.hv,((Nat.le_self_pow B.hr.ne' _).trans
      (Nat.le_mul_of_pos_left _ (pow_pos B.hu 13))).trans lim⟩
  · exact ⟨B.hu,((Nat.le_self_pow (by decide:13 ≠ 0) _).trans
      (Nat.le_mul_of_pos_right _ (pow_pos B.hv _))).trans lim⟩
end PowerTriple
structure Large (t:PowerTriple) (k:ℕ) : Prop where
  size:109200 ≤ k
  height:(k:ℝ)^2 ≤ log t.c
namespace Large
variable {t:PowerTriple}
lemma kp (h:Large t k) : 0 < (k:ℝ) := by
  have := h.size
  exact Nat.cast_pos.mpr (by omega)
lemma wide (h:Large t k) : (k:ℝ) ≤ width t k := by
  rw [width,le_div_iff₀ h.kp, ← sq]
  exact h.height
lemma wp (h:Large t k) : 0 < width t k := h.kp.trans_le h.wide
lemma scale (h:Large t k) : (k:ℝ)*width t k = log t.c :=
  mul_div_cancel₀ _ h.kp.ne'
lemma digit_le (h:Large t k) (i:Slot) : digits (width t k) (t.bases i) ≤ k+1 := by
  refine Nat.add_le_add_right (Nat.floor_le_of_le ?_) _
  rw [div_le_iff₀ h.wp,h.scale]
  exact log_le_log (Nat.cast_pos.mpr (t.base_bounds i).1) (Nat.cast_le.mpr (t.base_bounds i).2)
end Large
abbrev Code (k:ℕ) := (Fin 3 → Fin 14) × (Slot → Fin (k+2))
namespace Code
variable (c:Code k)
def degree (i:Fin 3) : ℕ := 13*(c.2 (i,false)).val+(c.1 i).val*(c.2 (i,true)).val
def charge (T J:ℕ) (i:Fin 3) : ℕ :=
  reserve T J 13*(c.2 (i,false)).val+reserve T J (c.1 i).val*(c.2 (i,true)).val
def allowance (i:Fin 3) : ℝ :=
  if i = 0 then (k+26:ℝ) - ((k+26:ℝ) - c.degree 0)*(1/2 - 1/4200) else k+26
def rows (T J:ℕ) (i:Fin 3) : ℕ :=
  ⌈c.allowance i*T - c.charge T J i⌉₊ + T
lemma charge_le (T J:ℕ) (i:Fin 3) :
    c.charge T J i ≤ c.degree i*T := by
  have h (r:ℕ) : reserve T J r ≤ r*T := by unfold reserve; omega
  rw [degree,add_mul,charge]
  exact Nat.add_le_add
    ((Nat.mul_le_mul_right _ (h 13)).trans_eq (Nat.mul_right_comm ..))
    ((Nat.mul_le_mul_right _ (h _)).trans_eq (Nat.mul_right_comm ..))
lemma budget {T J:ℕ} (hT:0 < T) (i:Fin 3) (hd:(c.degree i:ℝ) ≤ c.allowance i) :
    (c.charge T J i:ℝ)+c.rows T J i ≤ (c.allowance i+2)*T := by
  have h:(c.charge T J i:ℝ) ≤ c.allowance i*T := by
    refine (Nat.cast_le.mpr (c.charge_le T J i)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hd (by positivity)
  rw [rows,Nat.cast_add]
  linarith only [Nat.ceil_lt_add_one (sub_nonneg.mpr h),(Nat.one_le_cast (α := ℝ)).mpr hT]
def poly (i:Slot) : MvPolynomial (Axes k) ℤ :=
  digitPoly none (digitIndex k i) (c.2 i).val
end Code
namespace Large
variable {t:PowerTriple} (h:Large t k)
def code:Code k :=
  (fun i => ⟨(t.part i).r,Nat.lt_succ_of_le (t.part i).limit⟩,
   fun i => ⟨digits (width t k) (t.bases i),Nat.lt_succ_of_le (h.digit_le i)⟩)
lemma cost (i:Fin 3) :
    (h.code.degree i:ℝ)*width t k ≤ log (t.entry i)+26*width t k := by
  let B := t.part i
  have hu := cost_digits h.wp B.hu
  have hv := cost_digits h.wp B.hv
  have ht:log (t.entry i) = (13:ℝ)*log B.u+B.r*log B.v := by
    have a := B.hu
    have b := B.hv
    have eq:log (t.entry i) = log (B.u^13*B.v^B.r:ℕ) :=
      congrArg (fun n:ℕ => log n) B.value.symm
    rw [eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_pow,log_pow,Nat.cast_ofNat]
  rw [ht,Code.degree,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  change (13*(digits (width t k) B.u:ℝ)+B.r*(digits (width t k) B.v:ℝ))*_ ≤ _
  have lim:(B.r:ℝ) ≤ 13 := by exact_mod_cast B.limit
  linarith only [hu,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) B.r),
    mul_le_mul_of_nonneg_right lim h.wp.le]
lemma log_le (i:Fin 3) : log (t.entry i) ≤ log t.c := by
  have pos:0 < t.entry i :=
    (t.part i).value ▸ Nat.mul_pos (pow_pos (t.part i).hu 13) (pow_pos (t.part i).hv _)
  exact Real.log_le_log (Nat.cast_pos.mpr pos) (Nat.cast_le.mpr (t.entry_le i))
lemma degree_le (i:Fin 3) : (h.code.degree i:ℝ) ≤ k+26 := by
  apply le_of_mul_le_mul_right _ h.wp
  linarith only [h.cost i,h.scale,log_le (t := t) i]
lemma allowance_bounds (i:Fin 3) :
    (h.code.degree i:ℝ) ≤ h.code.allowance i ∧ h.code.allowance i ≤ k+26 := by
  rw [Code.allowance]
  split
  · subst i
    constructor <;> linarith only [h.degree_le 0]
  · exact ⟨h.degree_le i,le_rfl⟩
lemma pad (h:Large t k) : 26*width t k ≤ log t.c/4200 := by
  have big:(109200:ℝ) ≤ k := by exact_mod_cast h.size
  linarith only [mul_le_mul_of_nonneg_right big h.wp.le,h.scale]
lemma overhead (i:Fin 3) :
    (width t k+2)*(h.code.allowance i+2) ≤ width t k*h.code.allowance i+log t.c/4200 := by
  have big:(109200:ℝ) ≤ k := by exact_mod_cast h.size
  linarith only [h.pad,big,h.wide,(h.allowance_bounds i).2]
lemma all_prices (i:Fin 3) :
    (width t k+2)*(h.code.allowance i+2) ≤ 3*log t.c := by
  have h₁ := mul_le_mul_of_nonneg_left (h.allowance_bounds i).2 h.wp.le
  linarith only [h.overhead i,h₁,h.pad,h.scale,h.wp]
lemma first_price :
    (width t k+2)*(h.code.allowance 0+2) ≤
      (log t.c+log t.a)/2+5/4200*log t.c := by
  have a := h.cost 0
  change _ ≤ log t.a+_ at a
  have h₁ := h.overhead 0
  rw [Code.allowance,if_pos rfl] at h₁ ⊢
  linarith only [a,h₁,h.pad,h.scale,h.wp,log_nonneg (Nat.one_le_cast.mpr t.apos)]
end Large
namespace Large
variable {t:PowerTriple} (h:Large t k)
lemma eval_poly (i:Slot) :
    eval (point k (baseAt (width t k)) t.bases) (h.code.poly i) = t.bases i :=
  eval_digits i (h.digit_le i) (fits_digits h.wp (t.base_bounds i).1)
def probe (i:Fin 3) :
    Probe (t.part i) (point k (baseAt (width t k)) t.bases) where
  U := h.code.poly (i,false)
  V := h.code.poly (i,true)
  hu := h.eval_poly (i,false)
  hv := h.eval_poly (i,true)
lemma poly_major (i:Slot) :
    Major (shift (point k (baseAt (width t k)) t.bases) (h.code.poly i))
      ((↑(baseAt (width t k))+1:ℝ)^(h.code.2 i).val) :=
  digit_norm (base_pos _) i _
lemma bound {T J:ℕ} (hT:0 < T) (i:Fin 3) (r:Rows (Axes k) (h.code.rows T J))
    (j:Monomials (Axes k) J) :
    |((h.probe i).matrix T J (h.code.rows T J) i r j:ℝ)| ≤
      exp (T*((width t k+2)*(h.code.allowance i+2))) := by
  rcases r with ⟨ℓ,m⟩
  rw [Probe.matrix,Matrix.of_apply]
  split
  case isFalse => simpa using (exp_pos ((T:ℝ)*((width t k+2)*(h.code.allowance i+2)))).le
  case isTrue he =>
    change ℓ = i at he
    subst ℓ
    rw [map_mul,map_mul,map_pow,map_pow]
    let b:ℝ := baseAt (width t k)+(1:ℝ)
    have hb:1 ≤ b := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hu := (h.poly_major (i,false)).pow (reserve T J 13)
    have hv := (h.poly_major (i,true)).pow (reserve T J (t.part i).r)
    have hm := Major.row (axes_bound (k := k) (f := t.bases) (base_pos (width t k))) m.val
    refine (((hu.mul hv).mul hm).coeff j.val).trans ?_
    change (b^(h.code.2 (i,false)).val)^reserve T J 13 *
      (b^(h.code.2 (i,true)).val)^reserve T J (h.code.1 i).val*b^m.val.degree ≤ _
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add,Nat.mul_comm _ (reserve T J 13),
      Nat.mul_comm _ (reserve T J (h.code.1 i).val)]
    change b^(h.code.charge T J i+m.val.degree) ≤ _
    refine (pow_le_pow_right₀ hb (Nat.add_le_add_left m.property _)).trans ?_
    refine (pow_le_pow_left₀ (zero_le_one.trans hb) (base_upper h.wp.le) _).trans ?_
    rw [← exp_nat_mul,exp_le_exp,Nat.cast_add]
    have hd := h.code.budget (J := J) hT i (h.allowance_bounds i).1
    have hw := h.wp
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ width t k+2 by positivity)]
def matrices (T J:ℕ) :
    Fin 3 → Matrix (Rows (Axes k) (h.code.rows T J)) (Monomials (Axes k) J) ℤ :=
  ![(h.probe 0).matrix T J (h.code.rows T J) 0,
    (h.probe 1).matrix T J (h.code.rows T J) 1,
    (h.probe 2).matrix T J (h.code.rows T J) 2]
lemma good {s:ℝ} (hs:4200 ≤ s) {T J:ℕ} (hj:4200*(3*J+1) ≤ T) :
    GoodProbe (1/s*(T*log t.c)) (T*log t.c) (h.matrices T J) := by
  have hT:0 < T := by omega
  have big:(109200:ℝ) ≤ k := by exact_mod_cast h.size
  have hh:8400 ≤ log t.c := by nlinarith only [big,h.height]
  refine t.matrix_saving hs hh hj (h.code.rows T J) (h.probe 0) (h.probe 1) (h.probe 2) ?_ ?_
  · intro i j
    exact (h.bound hT 0 i j).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left h.first_price (Nat.cast_nonneg T)))
  · intro i r c
    have hbound (ℓ:Fin 3) :
        |((h.probe ℓ).matrix T J (h.code.rows T J) ℓ r c:ℝ)| ≤ exp (3*(T*log t.c)) := by
      refine (h.bound hT ℓ r c).trans (exp_le_exp.mpr ?_)
      linarith only [mul_le_mul_of_nonneg_left (h.all_prices ℓ) (Nat.cast_nonneg (α := ℝ) T)]
    fin_cases i
    · exact hbound 0
    · exact hbound 1
    · exact hbound 2
end Large
lemma ordered {a b c:ℕ} (h:(a,b,c) ∈ FermatCatalanSet) :
    ∃ t:PowerTriple,t.c = c := by
  obtain ⟨ha,hb,hab,eq,X,Y,Z,bound⟩ := packed _ h
  rcases le_total a b with le | le
  · exact ⟨⟨a,b,c,ha,le,eq,hab,Or.inl h,X,Y,Z,bound⟩,rfl⟩
  · change (X.mass*Y.mass*Z.mass)^42 < c^41 at bound
    rw [Nat.mul_comm X.mass Y.mass] at bound
    exact ⟨⟨b,a,c,hb,le,(Nat.add_comm ..).trans eq,hab.symm,Or.inr h,Y,X,Z,bound⟩,rfl⟩
lemma unbounded_power (hinf:FermatCatalanSet.Infinite) (x:ℝ) :
    ∃ t:PowerTriple,x ≤ Real.log t.c := by
  obtain ⟨L,hL⟩ := exists_nat_gt (Real.exp x)
  have hn : ¬ FermatCatalanSet ⊆ Set.Iic (L,L,L) :=
    fun sub => hinf ((Set.finite_Iic (L,L,L)).subset sub)
  obtain ⟨⟨a,b,c⟩,h,hout⟩ := Set.not_subset.mp hn
  obtain ⟨t,ht⟩ := ordered h
  have eq:a+b = c := (packed _ h).2.2.2.1
  have hl:L < c := by
    by_contra! hle
    exact hout ⟨show a ≤ L by omega,show b ≤ L by omega,hle⟩
  have he:Real.exp x < c := hL.trans (by exact_mod_cast hl)
  refine ⟨t, ?_⟩
  rw [ht]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos x).trans he)).mpr he.le
namespace Code
variable (c:Code k)
def entryPoly (i:Fin 3) : MvPolynomial (Axes k) ℤ :=
  c.poly (i,false)^13*c.poly (i,true)^(c.1 i).val
def family (u:Axes k → ℤ) (T J:ℕ) :
    Fin 3 → Matrix (Rows (Axes k) (c.rows T J)) (Monomials (Axes k) J) ℤ :=
  fun i => Matrix.of fun r j => if r.1 = i then
    (shift u (c.poly (i,false)^reserve T J 13 *
      c.poly (i,true)^reserve T J (c.1 i).val*monomial r.2.val 1)).coeff j.val
    else 0
structure Encodes (t:PowerTriple) (u:Axes k → ℤ) : Prop where
  small : ∀ x, |(u x:ℝ)| ≤ exp (2*width t k)
  values : ∀ i,eval u (c.entryPoly i) = t.entry i
  good : ∀ {s:ℝ},4200 ≤ s → ∀ {T J:ℕ},4200*(3*J+1) ≤ T →
    GoodProbe (1/s*(T*log t.c)) (T*log t.c) (c.family u T J)
end Code
lemma Large.encodes {t:PowerTriple} (h:Large t k) :
    h.code.Encodes t (point k (baseAt (width t k)) t.bases) := by
  constructor
  · intro i
    have h₁ := axes_bound (k := k) (f := t.bases) (base_pos (width t k)) i
    have big:(109200:ℝ) ≤ k := by exact_mod_cast h.size
    refine le_trans (le_trans (le_add_of_nonneg_right zero_le_one) h₁) ?_
    exact (base_upper h.wp.le).trans (exp_le_exp.mpr (by linarith only [big,h.wide]))
  · intro i
    rw [Code.entryPoly,map_mul,map_pow,map_pow,h.eval_poly,h.eval_poly]
    exact_mod_cast (show (t.bases (i,false))^13 *
      (t.bases (i,true))^(h.code.1 i).val = t.entry i from (t.part i).value)
  · intro s hs T J hj
    have eq:h.matrices T J = h.code.family (point k (baseAt (width t k)) t.bases) T J := by
      funext i
      fin_cases i <;> rfl
    rw [← eq]
    exact h.good hs hj
lemma Code.poly_degree (c:Code k) (i:Slot) :
    (c.poly i).totalDegree ≤ (c.2 i).val := by
  unfold Code.poly digitPoly
  apply totalDegree_finsetSum_le
  intro j hj
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_X,totalDegree_X_pow,add_comm]
  exact Finset.mem_range.mp hj
lemma reserve_eq (T J e:ℕ) :
    reserve T J e = ⌊(T:ℝ)*(((e:ℝ) - 1)/2 - 2*(1/4200)*e)⌋₊ - 2*J := by
  unfold reserve
  by_cases h:2100*T ≤ 2098*(e*T)
  · have he:(T:ℝ)*(((e:ℝ) - 1)/2 - 2*(1/4200)*e) =
        ((2098*(e*T) - 2100*T:ℕ) : ℝ)/4200 := by
      rw [Nat.cast_sub h]
      push_cast
      ring
    rw [he,Nat.floor_div_ofNat,Nat.floor_natCast]
  · have ht:(2098:ℝ)*(e*(T:ℝ)) ≤ 2100*T := by exact_mod_cast le_of_not_ge h
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),
      Nat.floor_of_nonpos (by linarith only [ht] :
        (T:ℝ)*(((e:ℝ) - 1)/2 - 2*(1/4200)*e) ≤ 0)]
lemma column_order (T s:ℕ) :
    ⌊1/(s:ℝ)^3*T⌋₊ = T/s^3 := by
  rw [div_mul_eq_mul_div,one_mul, ← Nat.cast_pow,Nat.floor_div_eq_div]
instance monomialsFintype (n:ℕ) [Finite σ] : Fintype (Monomials σ n) :=
  (Finsupp.finite_of_degree_le (σ := σ) n).fintype
instance monomialsNonempty (n:ℕ) : Nonempty (Monomials σ n) :=
  ⟨⟨0,by simp⟩⟩
instance rowsNonempty (L:Fin 3 → ℕ) : Nonempty (Rows σ L) :=
  ⟨⟨0,⟨0,by simp⟩⟩⟩
open Fintype (card)
lemma monomial_count (σ:Type*) [Fintype σ] (n:ℕ) :
    card (Monomials σ n) ≤ (n+1)^card σ := by
  classical
  let f (m:Monomials σ n) (i:σ) : Fin (n+1) :=
    ⟨m.val i,Nat.lt_succ_of_le ((Finsupp.le_degree i m.val).trans m.property)⟩
  have inj:Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun eq i)
  simpa using Fintype.card_le_of_injective f inj
lemma monomial_ratio (σ:Type*) [Fintype σ] {r m n:ℕ} (hr:0 < r)
    (hle:m+1 ≤ r*(n+1)) :
    card (Monomials σ m) ≤ r^card σ*card (Monomials σ n) := by
  classical
  let q (f:Monomials σ m) := Finsupp.equivFunOnFinite.symm (fun i => f.val i/r)
  have hq (f:Monomials σ m) : (q f).degree ≤ n := by
    have h:r*(q f).degree ≤ f.val.degree := by
      rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum,Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Nat.mul_div_le (f.val i) r
    exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left hr).mp
      (((h.trans f.property).trans_lt (Nat.lt_succ_self m)).trans_le hle))
  let encode (f:Monomials σ m) : (σ → Fin r) × Monomials σ n :=
    (fun i => ⟨f.val i % r,Nat.mod_lt _ hr⟩,⟨q f,hq f⟩)
  have inj:Function.Injective encode := by
    intro x y eq
    apply Subtype.ext
    ext i
    have h₁:x.val i % r = y.val i % r :=
      congrArg (fun p => (p.1 i).val) eq
    have h₂:x.val i/r = y.val i/r :=
      congrArg (fun p => p.2.val i) eq
    exact (Nat.mod_add_div (x.val i) r).symm.trans
      ((congrArg₂ (· + ·) h₁ (congrArg (r * ·) h₂)).trans (Nat.mod_add_div (y.val i) r))
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective encode inj
structure Fits (c:Code k) (T J:ℕ) : Prop where
  rows:card (Rows (Axes k) (c.rows T J)) ≤ T^(k^5)
  cols:card (Monomials (Axes k) J) ≤ T^(k^5)
  aspect:log (card (Rows (Axes k) (c.rows T J))) ≤
    (k:ℝ)^5+log (card (Monomials (Axes k) J))
lemma axis_size (hk:109200 ≤ k) :
    1+3*card (Axes k)+2*card (Axes k) ≤ k^2 := by
  simp only [Axes,Slot,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  nlinarith
lemma order_bounds {s T:ℕ} (hs:4200 ≤ s) (hk:s^3 ≤ k) (ht:k^2 ≤ T) :
    4200*(3*(T/s^3)+1) ≤ T ∧ T ≤ k*(T/s^3+1) := by
  have big:25200 ≤ s^3 :=
    le_trans (by decide:25200 ≤ 4200^3) (Nat.pow_le_pow_left hs 3)
  have lo:8400 ≤ T := (le_trans (by decide:8400 ≤ 25200^2)
    (Nat.pow_le_pow_left (big.trans hk) 2)).trans ht
  have mid := (Nat.mul_le_mul_right (T/s^3) big).trans (Nat.mul_div_le T (s^3))
  constructor
  · omega
  · refine le_trans ?_ (Nat.mul_le_mul_right _ hk)
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_lt T (by omega:0 < s^3)
    have := Nat.mod_add_div T (s^3)
    omega
namespace Large
variable {t:PowerTriple} (h:Large t k) {T J:ℕ}
lemma rows_bound (ht:0 < T) (i:Fin 3) :
    h.code.rows T J i+1 ≤ k^2*T := by
  have h₁ := h.size
  have large:k+29 ≤ k^2 := by nlinarith
  refine le_trans ?_ (Nat.mul_le_mul_right T large)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hd := h.code.budget (J := J) ht i (h.allowance_bounds i).1
  linarith only [hd,Nat.cast_nonneg (α := ℝ) (h.code.charge T J i),
    (Nat.one_le_cast (α := ℝ)).mpr ht,
    mul_le_mul_of_nonneg_right (h.allowance_bounds i).2 (Nat.cast_nonneg (α := ℝ) T)]
lemma ratio (ht:0 < T) (hj:T ≤ k*(J+1)) :
    card (Rows (Axes k) (h.code.rows T J)) ≤ k^(1+3*card (Axes k))*card (Monomials (Axes k) J) := by
  have hk := h.size
  unfold Rows
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _i:Fin 3,(k^3)^card (Axes k)*card (Monomials (Axes k) J) := by
      refine Finset.sum_le_sum fun i _ => monomial_ratio _ (by positivity) ?_
      rw [pow_succ,mul_assoc]
      exact (h.rows_bound ht i).trans (Nat.mul_le_mul_left _ hj)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
        pow_add,pow_one,pow_mul,mul_assoc k]
      exact Nat.mul_le_mul_right _ (by omega)
lemma fits (ht:k^2 ≤ T) (hj:T ≤ k*(J+1)) (hjt:J ≤ T) :
    Fits h.code T J := by
  have hk := h.size
  have kt:k ≤ T := (Nat.le_self_pow (by decide:2 ≠ 0) _).trans ht
  have hp:0 < T := by omega
  have hc := axis_size hk
  have he:k^2 ≤ k^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have col:card (Monomials (Axes k) J) ≤ T^(2*card (Axes k)) := by
    rw [pow_mul]
    exact (monomial_count _ _).trans (Nat.pow_le_pow_left (by nlinarith) _)
  have rat := h.ratio hp hj
  constructor
  · refine rat.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left kt _) col).trans ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right hp (hc.trans he)
  · exact col.trans (Nat.pow_le_pow_right hp (by omega))
  · have hr:0 < card (Rows (Axes k) (h.code.rows T J)) := Fintype.card_pos
    refine (log_le_log (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr rat)).trans ?_
    rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity)
      ((Nat.cast_pos.mpr Fintype.card_pos).ne'),log_pow]
    refine add_le_add ?_ le_rfl
    refine (mul_le_mul_of_nonneg_left (log_le_self h.kp.le) (by positivity)).trans ?_
    norm_cast
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (le_trans (by omega:1+3*card (Axes k) ≤ k^2)
      (Nat.pow_le_pow_right (by omega) (by decide)))
end Large
lemma common_code (hinf:FermatCatalanSet.Infinite) (hk:109200 ≤ k) :
    ∃ c:Code k, ∀ X:ℝ, ∃ t:PowerTriple,X ≤ log t.c ∧ ∃ h:Large t k,h.code = c := by
  by_contra! hf
  choose b hb using hf
  obtain ⟨M,hM⟩ := (Set.finite_range b).bddAbove
  obtain ⟨t,ht⟩ := unbounded_power hinf (max ((k:ℝ)^2) M)
  have h:Large t k := ⟨hk,(le_max_left ..).trans ht⟩
  exact hb h.code t ((hM (Set.mem_range_self _)).trans ((le_max_right ..).trans ht)) h rfl
lemma common_sequence (hinf:FermatCatalanSet.Infinite) (hk:109200 ≤ k)
    (B D:ℝ) :
    ∃ (c:Code k) (t:ℕ → PowerTriple) (u:ℕ → Axes k → ℤ),
      (∀ i,B ≤ log (t i).c) ∧ (∀ i j,i < j → D*log (t i).c ≤ log (t j).c) ∧
      (∀ i,c.Encodes (t i) (u i)) ∧ (∃ h:Large (t 0) k,h.code = c) := by
  obtain ⟨c,hc⟩ := common_code hinf hk
  let ok (x:PowerTriple) := B ≤ log x.c ∧ ∃ h:Large x k,h.code = c
  have step (s:Finset PowerTriple) (_ : ∀ x ∈ s,ok x) :
      ∃ y,ok y ∧ ∀ x ∈ s,D*log x.c ≤ log y.c := by
    obtain ⟨C,hC⟩ := (s.finite_toSet.image (fun x => D*log x.c)).bddAbove
    obtain ⟨y,hy,good⟩ := hc (max B C)
    exact ⟨y,⟨(le_max_left ..).trans hy,good⟩,fun _ hx =>
      (hC (Set.mem_image_of_mem _ hx)).trans ((le_max_right ..).trans hy)⟩
  obtain ⟨f,hf,hsep⟩ := exists_seq_of_forall_finset_exists ok
    (fun x y => D*log x.c ≤ log y.c) step
  refine ⟨c,f,fun i => point k (baseAt (width (f i) k)) (f i).bases,
    fun i => (hf i).1,hsep,?_,(hf 0).2⟩
  intro i
  obtain ⟨h,eq⟩ := (hf i).2
  exact eq ▸ h.encodes
structure Sample (k s N:ℕ) (B D:ℝ) where
  code:Code k
  realized : ∃ x:PowerTriple, ∃ h:Large x k,h.code = code
  t:Fin N → PowerTriple
  u:Fin N → Axes k → ℤ
  tall : ∀ i,B ≤ log (t i).c
  separated : ∀ i j,i < j → D*log (t i).c ≤ log (t j).c
  encodes : ∀ i,code.Encodes (t i) (u i)
  dimensions : ∀ T,k^2 ≤ T → Fits code T (T/s^3)
  probes : ∀ T,k^2 ≤ T → ∀ i,GoodProbe (1/(s:ℝ)*(T*log (t i).c))
      (T*log (t i).c) (code.family (u i) T (T/s^3))
lemma samples (hinf:FermatCatalanSet.Infinite) {s:ℕ} (hs:4200 ≤ s)
    (hk:s^3 ≤ k) (N:ℕ) (B D:ℝ) : Nonempty (Sample k s N B D) := by
  have big:109200 ≤ k :=
    (le_trans (by decide:109200 ≤ 4200^3) (Nat.pow_le_pow_left hs 3)).trans hk
  obtain ⟨c,t,u,hb,hsep,he,h,eq⟩ := common_sequence hinf big B D
  subst c
  refine ⟨⟨h.code,⟨t 0,h,rfl⟩,fun i => t i.val,fun i => u i.val,fun i => hb _,fun i j => hsep i.val j.val,
    fun i => he _,?_,?_⟩⟩
  · intro T ht
    exact h.fits ht (order_bounds hs hk ht).2 (Nat.div_le_self ..)
  · intro T ht i
    exact (he i.val).good (by exact_mod_cast hs) (order_bounds hs hk ht).1
open Filter
namespace Sample
variable {s N M:ℕ} {B D:ℝ}
lemma distinct (X:Sample k s N B D) (hd:1 < D) :
    Function.Injective fun i => (X.t i).c := by
  have inc:StrictMono fun i => log (X.t i).c := by
    intro i j hij
    have h₁ := (X.t i).apos
    have h₂ := (X.t i).ab
    have h₃ := (X.t i).add
    have hp:0 < log (X.t i).c :=
      log_pos (by exact_mod_cast (show 1 < (X.t i).c by omega))
    exact (lt_mul_of_one_lt_left hp hd).trans_le (X.separated i j hij)
  exact fun _ _ he => inc.injective (congrArg (fun c:ℕ => log c) he)
lemma ratios (X:Sample k s N B D) (hd:1 < D) :
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime],
      (∀ i,((X.t i).b:ZMod p) ≠ 0) ∧
      Function.Injective (fun i => ((X.t i).a:ZMod p)/(X.t i).b) := by
  have h₁ : ∀ᶠ p:ℕ in atTop, ∀ i,(X.t i).b < p :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  have h₂ : ∀ᶠ p:ℕ in atTop, ∀ i j,(X.t i).a*(X.t j).b < p :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [h₁,h₂] with p hp hb
  intro inst
  have hn : ∀ i,((X.t i).b:ZMod p) ≠ 0 := by
    intro i hi
    exact (hp i).not_ge (Nat.le_of_dvd ((X.t i).apos.trans_le (X.t i).ab)
      ((ZMod.natCast_eq_zero_iff ..).mp hi))
  refine ⟨hn,fun i j eq => X.distinct hd ?_⟩
  have h:(X.t i).a*(X.t j).b = (X.t j).a*(X.t i).b := by
    apply Nat.ModEq.eq_of_lt_of_lt _ (hb i j) (hb j i)
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul]
    exact (div_eq_div_iff (hn i) (hn j)).mp eq
  have ha:(X.t i).a = (X.t j).a := by
    apply Nat.dvd_antisymm
    · apply (X.t i).cop.dvd_of_dvd_mul_right
      rw [← h]
      exact dvd_mul_right ..
    · apply (X.t j).cop.dvd_of_dvd_mul_right
      rw [h]
      exact dvd_mul_right ..
  rw [ha] at h
  have hbj := Nat.eq_of_mul_eq_mul_left (X.t j).apos h
  change (X.t i).c = (X.t j).c
  rw [← (X.t i).add, ← (X.t j).add,ha,hbj]
def restrict (X:Sample k s M B D) (e:Fin N ↪o Fin M) : Sample k s N B D where
  code := X.code
  realized := X.realized
  t := X.t ∘ e
  u := X.u ∘ e
  tall i := X.tall (e i)
  separated i j hij := X.separated (e i) (e j) (e.strictMono hij)
  encodes i := X.encodes (e i)
  dimensions := X.dimensions
  probes T hT i := X.probes T hT (e i)
lemma remove {α:Type*} {f:Fin (N+M) → α} (hf:Function.Injective f)
    (bad:Finset α) (hb:bad.card ≤ M) :
    ∃ e:Fin N ↪o Fin (N+M), ∀ i,f (e i) ∉ bad := by
  classical
  let hit (i) := f i ∈ bad
  have h:(Finset.univ.filter hit).card ≤ bad.card :=
    Finset.card_le_card_of_injOn f (fun _ hi => (Finset.mem_filter.mp hi).2) hf.injOn
  have hu:N ≤ (Finset.univ.filter (fun i => ¬ hit i)).card := by
    have ht := Finset.card_filter_add_card_filter_not (s := Finset.univ) hit
    rw [Finset.card_univ,Fintype.card_fin] at ht
    omega
  exact ⟨Finset.orderEmbOfCardLe _ hu,
    fun i => (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ hu i)).2⟩
lemma select (X:Sample k s (N+M) B D) (hd:1 < D)
    (ready : ∀ (p:ℕ) [Fact p.Prime],PowerTriple → Prop)
    (hr : ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime], ∃ bad:Finset (ZMod p),bad.card ≤ M ∧
      ∀ t:PowerTriple,(t.b:ZMod p) ≠ 0 → (t.a:ZMod p)/t.b ∉ bad → ready p t) :
    ∃ Y:Sample k s N B D, ∃ᶠ p:ℕ in atTop, ∃ _:Fact p.Prime, ∀ i,ready p (Y.t i) := by
  have hp : ∃ᶠ p:ℕ in atTop,p.Prime := frequently_atTop.mpr Nat.exists_infinite_primes
  suffices ∃ e:Fin N ↪o Fin (N+M), ∃ᶠ p:ℕ in atTop,
      ∃ _:Fact p.Prime, ∀ i,ready p (X.t (e i)) by
    obtain ⟨e,he⟩ := this
    exact ⟨X.restrict e,he⟩
  apply frequently_exists.mp
  refine (hp.and_eventually (hr.and (X.ratios hd))).mono ?_
  rintro p ⟨hprime,hex,hq⟩
  let:Fact p.Prime := ⟨hprime⟩
  obtain ⟨bad,hb,good⟩ := hex
  obtain ⟨e,he⟩ := remove hq.2 bad hb
  exact ⟨e,inferInstance,fun i => good _ (hq.1 _) (he i)⟩
end Sample
end FermatCatalanBlocks
namespace OAI.LinearAlgebra.Determinant
variable {R S I:Type*} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]
variable [Algebra S R] (D:Derivation S R R)
private lemma derive_prod {J:Type*} [DecidableEq J] (s:Finset J) (x:J → R) :
    D (∏ i ∈ s,x i) = ∑ j ∈ s, ∏ i ∈ s,if i = j then D (x i) else x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,D.leibniz,ih,smul_eq_mul,smul_eq_mul,
      Finset.sum_insert hi,Finset.prod_insert hi,if_pos rfl,add_comm,Finset.mul_sum]
    congr 1
    · rw [mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun j hj => (if_neg (by rintro rfl; contradiction)).symm
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.prod_insert hi,if_neg (by rintro rfl; contradiction)]
lemma jacobi (A:Matrix I I R) :
    D A.det = (A.adjugate*A.map D).trace := by
  change _ = ∑ i,A.adjugate.mulVec (fun j => D (A j i)) i
  simp_rw [← Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_apply,Matrix.det_apply,
    Matrix.updateCol_apply]
  rw [map_sum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def,map_zsmul,derive_prod,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  split <;> simp_all
end OAI.LinearAlgebra.Determinant
namespace OAI.ABC.Count.Tilt
open Finset
open Finsupp (weight single)
variable {σ:Type*}
lemma exists_slice (s:Finset σ) (f v:σ → ℝ) (hv : ∀ x ∈ s,0 ≤ v x)
    (hs:0 < ∑ x ∈ s,v x*f x) :
    ∃ a ∈ s,0 < ∑ x ∈ s with v a ≤ v x,f x := by
  induction s using Finset.strongInductionOn generalizing v with | _ s ih =>
  obtain ⟨b,hb,hmin⟩ := exists_min_image s v <| nonempty_iff_ne_empty.mpr <| by
    rintro rfl; simp at hs
  by_cases h:0 < ∑ x ∈ s,f x
  · exact ⟨b,hb,by rwa [filter_true_of_mem hmin]⟩
  let t := s.filter fun x => v b < v x
  have hts:t ⊂ s :=
    ⟨filter_subset ..,fun h' => lt_irrefl _ <| (mem_filter.mp <| h' hb).2⟩
  have hpos:0 < ∑ x ∈ t,(v x - v b)*f x := by
    rw [sum_subset hts.1]
    · simpa only [sub_mul,sum_sub_distrib, ← mul_sum] using
        sub_pos.mpr <| lt_of_le_of_lt
          (mul_nonpos_of_nonneg_of_nonpos (hv b hb) (not_lt.mp h)) hs
    · intro x hx hxt
      have hxb:v x = v b := le_antisymm
        (le_of_not_gt fun hl => hxt (mem_filter.mpr ⟨hx,hl⟩)) (hmin x hx)
      simp [hxb]
  obtain ⟨a,ha,ha'⟩ := ih t hts (fun x => v x - v b)
    (fun x hx => sub_nonneg.mpr (hmin x (hts.1 hx))) hpos
  simp only [sub_le_sub_iff_right] at ha'
  have hsli:s.filter (fun x => v a ≤ v x) = t.filter (fun x => v a ≤ v x) := by
    have := (mem_filter.mp ha).2
    ext; simp only [mem_filter,t]; grind
  exact ⟨a,hts.1 ha,by rwa [hsli]⟩
def mass (energy:σ → ℝ) (R:ℝ) (x:σ →₀ ℕ) := Real.exp (-(weight energy x/R))
def μ (R e:ℝ) := (Real.exp (e/R) - 1)⁻¹
def center (t:Finset σ) (energy w:σ → ℝ) (R:ℝ) :=
  ∑ i ∈ t,μ R (energy i)*w i
def varianceProxy (t:Finset σ) (energy w:σ → ℝ) (R:ℝ) :=
  ∑ i ∈ t,μ R (energy i)*(μ R (energy i)+1)*w i^2
variable {energy w:σ → ℝ} {R:ℝ}
lemma sublevel {box:Finset (σ →₀ ℕ)} {f:(σ →₀ ℕ) → ℝ} (hR:0 < R)
    (h:0 < ∑ x ∈ box,mass energy R x*f x) :
    ∃ L,0 < ∑ x ∈ box with weight energy x ≤ L,f x := by
  obtain ⟨a, -,ha⟩ := exists_slice box f (mass energy R) (fun _ _ => (Real.exp_pos _).le) h
  exact ⟨weight energy a,by simpa only [mass,Real.exp_le_exp,neg_le_neg_iff,
    div_le_div_iff_of_pos_right hR] using ha⟩
lemma μ_pos {e:ℝ} (hR:0 < R) (he:0 < e) : 0 < μ R e :=
  inv_pos.mpr <| sub_pos.mpr <| Real.one_lt_exp_iff.mpr <| div_pos he hR
lemma one_add {e:ℝ} (hR:0 < R) (he:0 < e) :
    μ R e+1 = μ R e*Real.exp (e/R) := by
  have h:0 < Real.exp (e/R) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos he hR))
  unfold μ
  linear_combination - inv_mul_cancel₀ h.ne'
lemma μ_le {e:ℝ} (hR:0 < R) (he:0 < e) : μ R e ≤ R/e := by
  rw [← inv_div]
  exact inv_anti₀ (div_pos he hR) (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))
lemma le_μ {e:ℝ} (hR:0 < R) (he:0 < e) : R/e ≤ μ R e+1 := by
  have hpos := μ_pos hR he
  rw [← inv_div,inv_le_iff_one_le_mul₀' (div_pos he hR)]
  have hr:(μ R e+1)*Real.exp (-(e/R)) = μ R e := by
    rw [one_add hR he,mul_assoc, ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  linear_combination (μ R e+1)*Real.add_one_le_exp (-(e/R))+hr
lemma μ_var_le {e:ℝ} (hR:0 < R) (he:0 < e) :
    μ R e*(μ R e+1) ≤ 3*(R/e)^2 := by
  have he' := div_pos he hR
  have h:μ R e ≤ ((e/R)^2/2)⁻¹ :=
    inv_anti₀ (by positivity) <| by
      linear_combination Real.quadratic_le_exp_of_nonneg he'.le+he'.le
  rw [inv_div,div_eq_mul_inv, ← inv_pow,inv_div] at h
  linear_combination h+pow_le_pow_left₀ (μ_pos hR he).le (μ_le hR he) 2
lemma mass_step {i:σ} (x:σ →₀ ℕ) (hR:0 < R) (he:0 < energy i) :
    mass energy R (x+single i 1)*(μ R (energy i)+1)
      = mass energy R x*μ R (energy i) := by
  rw [one_add hR he,mul_left_comm,mul_comm _ (μ R (energy i))]
  simp [mass, ← Real.exp_add,Finsupp.weight_single,add_div]
variable [DecidableEq σ] {N:σ →₀ ℕ}
lemma flux (i:σ) (g:(σ →₀ ℕ) → ℝ)
    (h0 : ∀ x,x i = 0 → g x = 0) (h1 : ∀ x,N i < x i → 0 ≤ g x) :
    ∑ x ∈ Iic N,g x ≤ ∑ x ∈ Iic N,g (x+single i 1) := by
  calc ∑ x ∈ Iic N,g x
    _ = ∑ x ∈ Iic N with x i ≠ 0,g x :=
      (sum_subset (filter_subset ..) fun x hx hx' => h0 x
        (not_ne_iff.mp fun h => hx' (mem_filter.mpr ⟨hx,h⟩))).symm
    _ = ∑ x ∈ Iic N with x+single i 1 ≤ N,g (x+single i 1) := by
      refine sum_bij' (fun x _ => x - single i 1) (fun x _ => x+single i 1) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hx,hix⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (tsub_le_self.trans (mem_Iic.mp hx)),
          by simpa [Finsupp.sub_add_single_one_cancel hix] using hx⟩
      · intro x hx
        exact mem_filter.mpr ⟨mem_Iic.mpr (mem_filter.mp hx).2,by simp⟩
      · exact fun x hx => Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2
      · exact fun x _ => add_tsub_cancel_right x _
      · exact fun x hx => congrArg g (Finsupp.sub_add_single_one_cancel (mem_filter.mp hx).2).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun x hx hx' =>
        h1 _ <| lt_of_not_ge fun hi => hx' <| mem_filter.mpr ⟨hx,fun j => ?_⟩
      by_cases h:i = j
      · subst j; exact hi
      · simpa [h] using mem_Iic.mp hx j
lemma stein_at {i:σ} (hR:0 < R) (he:0 < energy i)
    (f:(σ →₀ ℕ) → ℝ) {d:ℝ} (hd:0 ≤ d)
    (hadd : ∀ x,f (x+single i 1) = f x+d)
    (htop : ∀ x:σ →₀ ℕ,N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N,mass energy R x *
      (((x i:ℝ) - μ R (energy i))*f x - d*μ R (energy i)*(μ R (energy i)+1)) ≤ 0 := by
  set m := μ R (energy i)
  have hm:0 < m := μ_pos hR he
  let g (x:σ →₀ ℕ) := (mass energy R x*(m+1))*x i*(f x+d*m)
  have hg : ∑ x ∈ Iic N,(g x - g (x+single i 1)) ≤ 0 := by
    rw [sum_sub_distrib,sub_nonpos]
    refine flux i g (fun x hx => by simp [g,hx]) ?_
    intro x hx
    have := htop x hx
    unfold g mass
    positivity
  refine le_of_eq_of_le (sum_congr rfl fun x _ => ?_) hg
  dsimp only [g,m]
  rw [hadd,mass_step x hR he,Finsupp.add_apply,Finsupp.single_eq_same,
    Nat.cast_add,Nat.cast_one]
  ring
variable {t:Finset σ}
variable (hN:N.support ⊆ t) (hR:0 < R) (he : ∀ i ∈ t,0 < energy i) (hw : ∀ i,0 ≤ w i)
lemma stein (hN:N.support ⊆ t) (hR:0 < R) (he : ∀ i ∈ t,0 < energy i) (hw : ∀ i,0 ≤ w i) (f:(σ →₀ ℕ) → ℝ) {d:ℝ} (hd:0 ≤ d)
    (hadd : ∀ i x,f (x+single i 1) = f x+d*w i)
    (htop : ∀ i ∈ t,0 < w i → ∀ x:σ →₀ ℕ,N i < x i → 0 ≤ f x) :
    ∑ x ∈ Iic N,mass energy R x *
      ((weight w x - center t energy w R)*f x - d*varianceProxy t energy w R) ≤ 0 := by
  let I x i := mass energy R x *
      (((x i:ℝ) - μ R (energy i))*f x - d*w i*μ R (energy i)*(μ R (energy i)+1))
  suffices ∑ x ∈ Iic N, ∑ i ∈ t,w i*I x i ≤ 0 by
    refine le_of_eq_of_le (sum_congr rfl fun x hx => ?_) this
    have hxt := (Finsupp.support_mono (mem_Iic.mp hx)).trans hN
    have hxw:weight w x = ∑ i ∈ t,(x i:ℝ)*w i := by
      simp [Finsupp.weight_apply,Finsupp.sum_of_support_subset _ hxt]
    unfold center varianceProxy I
    rw [hxw, ← sum_sub_distrib,sum_mul,mul_sum, ← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intros; ring
  rw [sum_comm]
  apply sum_nonpos
  intro i hi
  rw [← mul_sum]
  rcases (hw i).eq_or_lt with h | h
  · simp [← h]
  exact mul_nonpos_of_nonneg_of_nonpos h.le (stein_at hR (he i hi) f
    (mul_nonneg hd h.le) (hadd i) (htop i hi h))
lemma mean (hN:N.support ⊆ t) (hR:0 < R) (he : ∀ i ∈ t,0 < energy i) (hw : ∀ i,0 ≤ w i) :
    ∑ x ∈ Iic N,mass energy R x*(weight w x - center t energy w R) ≤ 0 := by
  simpa using stein hN hR he hw (fun _ => 1) (le_refl 0) (by simp) (by simp)
lemma variance (hN:N.support ⊆ t) (hR:0 < R) (he : ∀ i ∈ t,0 < energy i) (hw : ∀ i,0 ≤ w i) (hbox : ∀ i ∈ t,0 < w i → center t energy w R ≤ N i*w i) :
    ∑ x ∈ Iic N,mass energy R x *
      ((weight w x - center t energy w R)^2 - varianceProxy t energy w R) ≤ 0 := by
  have htop (i) (hi:i ∈ t) (hw':0 < w i) (x:σ →₀ ℕ) (hx:N i < x i) :
      0 ≤ weight w x - center t energy w R := by
    rw [Finsupp.weight_apply,sub_nonneg]
    refine (hbox i hi hw').trans ?_
    simp only [Finsupp.sum,nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hx.le) hw'.le) (single_le_sum (f := fun j => (x j:ℝ)*w j) (a := i) ?_ ?_)
    · exact fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw j)
    · exact Finsupp.mem_support_iff.mpr (by omega)
  simpa only [one_mul,pow_two] using stein hN hR he hw
    (fun x => weight w x - center t energy w R) zero_le_one
    (by simp [Finsupp.weight_single]; intros; ring) htop
end OAI.ABC.Count.Tilt
namespace MvPolynomial
variable {σ R:Type*} [CommSemiring R]
lemma coeff_add_apply (m:σ →₀ ℕ) (p q:MvPolynomial σ R) :
    coeff m (p+q) = coeff m p+coeff m q :=
  coeff_add m p q
@[simp] lemma coeff_zero_apply (m:σ →₀ ℕ) : coeff m (0:MvPolynomial σ R) = 0 :=
  coeff_zero m
lemma coeff_X_apply [DecidableEq σ] (m:σ →₀ ℕ) (i:σ) :
    coeff m (X i:MvPolynomial σ R) = if Finsupp.single i 1 = m then 1 else 0 :=
  coeff_X i m
@[simp]
lemma coeff_monomial_apply [DecidableEq σ] (m n:σ →₀ ℕ) (a:R) :
    coeff m (monomial n a) = if n = m then a else 0 :=
  coeff_monomial m n a
lemma coeff_mul_apply [DecidableEq σ] (p q:MvPolynomial σ R) (m:σ →₀ ℕ) :
    coeff m (p*q) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal m,coeff ij.1 p*coeff ij.2 q :=
  coeff_mul p q m
lemma coeff_neg_apply {T:Type*} [CommRing T] (m:σ →₀ ℕ)
    (p:MvPolynomial σ T) : coeff m (-p) = -coeff m p :=
  coeff_neg σ m p
lemma coeff_sub_apply {T:Type*} [CommRing T] (m:σ →₀ ℕ)
    (p q:MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg,coeff_add_apply,coeff_neg_apply, ← sub_eq_add_neg]
lemma coeff_map_apply {T:Type*} [CommSemiring T] (f:R →+* T)
    (p:MvPolynomial σ R) (m:σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m
lemma coeff_sum_apply {I:Type*} (s:Finset I) (f:I → MvPolynomial σ R)
    (m:σ →₀ ℕ) : coeff m (∑ i ∈ s,f i) = ∑ i ∈ s,coeff m (f i) :=
  coeff_sum s f m
lemma coeff_C_apply [DecidableEq σ] (m:σ →₀ ℕ) (a:R) :
  coeff m (C a:MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a
lemma coeff_C_mul_apply (m:σ →₀ ℕ) (a:R) (p:MvPolynomial σ R) :
    coeff m (C a*p) = a*coeff m p :=
  coeff_C_mul m a p
lemma coeff_X_mul_apply [DecidableEq σ] (m:σ →₀ ℕ) (i:σ)
    (p:MvPolynomial σ R) :
    coeff m (X i*p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p
end MvPolynomial
namespace OAI.ABC.Witt
open MvPolynomial
variable {σ τ R:Type*} [CommSemiring R]
def OnSupp (P:(σ →₀ ℕ) → Prop) (f:MvPolynomial σ R) : Prop :=
  ∀ m ∈ f.support,P m
def Deg (w:σ → ℝ) (d:ℝ) (f:MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m ≤ d) f
def Low (w:σ → ℝ) (d:ℝ) (f:MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d ≤ Finsupp.weight w m) f
def High (w:σ → ℝ) (d:ℝ) (f:MvPolynomial σ R) : Prop :=
  OnSupp (fun m => d < Finsupp.weight w m) f
def Homog (w:σ → ℝ) (d:ℝ) (f:MvPolynomial σ R) : Prop :=
  OnSupp (fun m => Finsupp.weight w m = d) f
def coeffL (m:σ →₀ ℕ) : MvPolynomial (σ ⊕ τ) R →ₗ[R] MvPolynomial τ R :=
  ((lcoeff (MvPolynomial τ R) m).restrictScalars R).comp (sumAlgEquiv R σ τ).toLinearMap
open Classical in
def keep (P:(σ →₀ ℕ) → Prop) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv R :
    MvPolynomial σ R ≃ₗ[R] (σ →₀ ℕ) →₀ R)
  let g:((σ →₀ ℕ) →₀ R) →ₗ[R] (σ →₀ ℕ) →₀ R :=
    { Finsupp.filterAddHom P with map_smul' := by intros; exact Finsupp.filter_smul }
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)
end OAI.ABC.Witt
namespace OAI.ABC.Rational
variable {R:Type*} [Ring R]
def fromDir:Fin 3 → Matrix (Fin 2) (Fin 2) R :=
  ![!![1,0; 0,1], !![0,1; 1,0], !![1, -1; 0,1]]
lemma fromDir_rightInverse (ℓ:Fin 3) : ∃ d,fromDir (R := R) ℓ*d = 1 := by
  refine ⟨![!![1,0; 0,1], !![0,1; 1,0], !![1,1; 0,1]] ℓ, ?_⟩
  fin_cases ℓ <;> simp [fromDir,Matrix.one_fin_two]
def complementCoord:Fin 3 → Fin 3 := ![1,0,1]
def discrepancy (a:Fin 3 → R) (ℓ:Fin 3) : R :=
  if ℓ = 2 then (a 0+a 1) - a 2 else 0
variable {S T:Type*} [Ring S] [Ring T]
lemma fromDir_corrected (ℓ:Fin 3) (f:R →+* T) (g:S →+* T) (a:Fin 3 → S) :
    ((fromDir ℓ).map f).mulVec
      ![g (a ℓ)+g (discrepancy a ℓ),g (a (complementCoord ℓ))] =
      ![g (a 0),g (a 1)] := by
  funext i
  fin_cases ℓ <;> fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,fromDir,complementCoord,discrepancy]
end OAI.ABC.Rational
section
open MvPolynomial
namespace OAI.ABC.Split
lemma factor_base {σ τ R:Type*} [Fintype σ] [Fintype τ] [Zero τ]
    [CommSemiring R] {P:ℕ} (hP:0 < P)
    (w e:σ × τ → ℝ)
    (hw : ∀ i,0 ≤ w i) (hbase : ∀ i,w (i,0) = 1)
    (he : ∀ i,e (i,0) = 0) (hed : ∀ i j,j ≠ 0 → w (i,j) ≤ e (i,j))
    (m:σ × τ →₀ ℕ) (a:R) :
    ∃ (d:σ →₀ ℕ) (r:σ × τ →₀ ℕ),
      Finsupp.weight w r ≤ Finsupp.weight e m+Fintype.card σ*(P:ℝ) ∧
      (P:ℝ)*d.degree ≤ Finsupp.weight w m ∧
      monomial m a = monomial r a *
        aeval (fun i => X (i,0)^P) (monomial d (1:R)) := by
  classical
  let d := Finsupp.equivFunOnFinite.symm fun i => m (i,0)/P
  let r := Finsupp.equivFunOnFinite.symm fun x => if x.2 = 0 then m x % P else m x
  have tail (i:σ) (j:τ) (hj:j ∈ Finset.univ.erase 0) : r (i,j) = m (i,j) :=
    if_neg (Finset.mem_erase.mp hj).1
  refine ⟨d,r, ?_, ?_, ?_⟩
  · rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),
      Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type,Fintype.sum_prod_type,
      ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0:τ)),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (0:τ)),he,smul_zero,add_zero,hbase]
    refine add_le_add (Finset.sum_le_sum fun j hj => ?_) ?_
    · rw [tail _ _ hj]
      exact nsmul_le_nsmul_right (hed _ _ (Finset.mem_erase.mp hj).1) _
    · simpa [r] using (Nat.mod_lt (m (i,0)) hP).le
  · rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type,Finsupp.degree_eq_sum,Nat.cast_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => le_trans ?_
      (Finset.single_le_sum (fun j _ => smul_nonneg (Nat.zero_le _) (hw (i,j)))
        (Finset.mem_univ 0))
    rw [hbase,nsmul_eq_mul,mul_one]
    exact_mod_cast Nat.mul_div_le (m (i,0)) P
  · rw [aeval_monomial,map_one,one_mul,monomial_eq,monomial_eq,mul_assoc]
    congr 1
    rw [Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp),
      Finsupp.prod_fintype _ _ (by simp),Fintype.prod_prod_type,Fintype.prod_prod_type,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0:τ)),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ (0:τ)),mul_assoc]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => by rw [tail i j hj]
    · rw [← pow_mul, ← pow_add]
      simp [r,d,Nat.mod_add_div]
end OAI.ABC.Split
end
namespace OAI.ABC.Vanishing
open MvPolynomial
namespace Shear
variable {σ R:Type*} [CommSemiring R] (b:σ) (r:σ → ℕ)
def move (m:σ →₀ ℕ) : σ →₀ ℕ :=
  m+Finsupp.single b (Finsupp.weight r m)
lemma move_injective:Function.Injective (move b r) := by
  intro m n h
  unfold move at h
  have h' := congrArg (Finsupp.weight r) h
  rw [map_add,map_add,Finsupp.weight_single,Finsupp.weight_single,smul_eq_mul,smul_eq_mul,
    ← mul_one_add, ← mul_one_add] at h'
  have hm := mul_right_cancel₀ (Nat.ne_of_gt (Nat.add_pos_left Nat.one_pos _)) h'
  rw [hm] at h
  exact add_right_cancel h
def send:MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X b^r i*X i
@[simp] lemma send_X (i:σ) : send b r (X i:MvPolynomial σ R) = X b^r i*X i :=
  aeval_X _ _
lemma send_monomial (m:σ →₀ ℕ) (x:R) :
    send b r (monomial m x) = monomial (move b r m) x := by
  rw [send,aeval_monomial]
  simp_rw [mul_pow, ← pow_mul']
  rw [Finsupp.prod_mul,mul_comm _ (m.prod (fun i k => X i^k)),
    ← mul_assoc,algebraMap_eq, ← monomial_eq]
  rw [Finsupp.prod,Finset.prod_pow_eq_pow_sum,X_pow_eq_monomial,monomial_mul,mul_one]
  rfl
lemma coeff_move_send (f:MvPolynomial σ R) (m:σ →₀ ℕ) :
    (send b r f).coeff (move b r m) = f.coeff m := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial n x =>
    simp only [send_monomial,coeff_monomial,(move_injective b r).eq_iff]
  | add _ _ hp hq => rw [map_add,MvPolynomial.coeff_add,MvPolynomial.coeff_add,hp,hq]
end Shear
end OAI.ABC.Vanishing
namespace OAI.ABC.Witt
structure W (p s:ℕ) (R:Type*) where
  slot:Fin s → R
namespace W
variable {p s:ℕ} {R S:Type*}
lemma ext {x y:W p s R} (h : ∀ j,x.slot j = y.slot j) : x = y := by
  cases x; cases y; exact congrArg mk (funext h)
def mathEquiv:W p s R ≃ TruncatedWittVector p s R :=
  ⟨fun x => .mk p x.slot,fun x => mk fun j => x.coeff j,fun _ => rfl,fun _ => rfl⟩
variable [Fact p.Prime] [CommRing R] [CommRing S]
def setup : { _c:CommRing (W p s R) //
    letI := _c
    (∀ x y:W p s R,mathEquiv (x+y) = mathEquiv x+mathEquiv y) ∧
    ∀ x y:W p s R,mathEquiv (x*y) = mathEquiv x*mathEquiv y } :=
  Classical.choice ⟨⟨mathEquiv.commRing,fun _ _ => rfl,fun _ _ => rfl⟩⟩
instance:CommRing (W p s R) := setup.val
def mathRingEquiv:W p s R ≃+* TruncatedWittVector p s R where
  toEquiv := mathEquiv
  map_add' := setup.property.1
  map_mul' := setup.property.2
def ofFull:WittVector p R →+* W p s R :=
  mathRingEquiv.symm.toRingHom.comp (WittVector.truncate s)
@[simp] lemma slot_ofFull (x:WittVector p R) (j:Fin s) :
    (ofFull x).slot j = x.coeff j := rfl
lemma ofFull_surjective:Function.Surjective (ofFull (p := p) (R := R) (s := s)) :=
  mathRingEquiv.symm.surjective.comp (WittVector.truncate_surjective _ _ _)
def ofDesc (f:W p s R → S) (g:WittVector p R →+* S)
    (h : ∀ x,f (ofFull x) = g x) : W p s R →+* S where
  toFun := f
  map_one' := by rw [← map_one ofFull,h,map_one]
  map_zero' := by rw [← map_zero ofFull,h,map_zero]
  map_add' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_add,h,map_add,h,h]
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := ofFull_surjective a; obtain ⟨y,rfl⟩ := ofFull_surjective b
    rw [← map_mul,h,map_mul,h,h]
def map {F:Type*} [FunLike F R S] [RingHomClass F R S] (f:F) :
    W p s R →+* W p s S :=
  ofDesc (fun x => mk fun j => f (x.slot j)) (ofFull.comp (WittVector.map (f:R →+* S)))
    (by intro x; apply W.ext; intro j; simp)
def base [NeZero s] : W p s R →+* R :=
  ofDesc (fun x => x.slot 0) WittVector.constantCoeff (fun _ => rfl)
def teich:R →*₀ W p s R := {
  ofFull.toMonoidHom.comp (WittVector.teichmuller p) with
  map_zero' := by simp }
def trunc {t:ℕ} (h:t ≤ s) : W p s R →+* W p t R :=
  ofDesc (fun x => mk fun j => x.slot (Fin.castLE h j)) ofFull (fun _ => rfl)
def Starts (n:ℕ) (x:W p s R) : Prop :=
  ∀ j:Fin s,j.val < n → x.slot j = 0
@[simp] lemma slot_zero (j:Fin s) : (0:W p s R).slot j = 0 := by
  rw [← map_zero ofFull,slot_ofFull,WittVector.zero_coeff]
@[simp] lemma slot_map {F:Type*} [FunLike F R S] [RingHomClass F R S]
    (f:F) (x:W p s R) (j:Fin s) :
    (map f x).slot j = f (x.slot j) := rfl
lemma base_apply [NeZero s] (x:W p s R) : base x = x.slot 0 := rfl
@[simp] lemma slot_teich (r:R) (j:Fin s) :
    (teich (p := p) r).slot j = if j.val = 0 then r else 0 := by
  change (WittVector.teichmuller p r).coeff j.val = _
  cases j.val <;> simp
@[simp] lemma slot_trunc {t:ℕ} (h:t ≤ s) (x:W p s R) (j:Fin t) :
    (trunc h x).slot j = x.slot (Fin.castLE h j) := rfl
end W
end OAI.ABC.Witt
namespace OAI.ABC.Zero
open Polynomial fwdDiff
variable {A M R:Type*} [AddCommMonoid M] [CommRing R]
lemma iterate_diff_p (p:ℕ) [Fact p.Prime] [CharP R p] (h:M)
    (f:M → R) (x:M) :
    (fwdDiff h)^[p] f x = f (x+p • h) - f x := by
  have hp:p.Prime := Fact.out
  rw [shift_eq_sum_fwdDiff_iter h f,Finset.sum_range_succ,Finset.sum_eq_single 0]
  · simp
  · intro k hk hk'
    rw [nsmul_eq_mul,
      (CharP.cast_eq_zero_iff R p _).mpr
        (hp.dvd_choose_self hk' (Finset.mem_range.mp hk)),
      zero_mul]
  · intro bad; exact (bad (Finset.mem_range.mpr hp.pos)).elim
lemma iterate_diff_coeff (F:A → M → R[X]) (h:M) (D:ℕ → A → A)
    (step : ∀ f, ∃ S:Finset ℕ,0 ∉ S ∧ 1 ∈ S ∧
      ∀ x,F f (x+h) - F f x = ∑ j ∈ S,X^j*F (D j f) x)
    (x:M) (n:ℕ) (f:A) (m:ℕ) (hm:m ≤ n) :
    ((fwdDiff h)^[n] (F f) x).coeff m =
      if m = n then (F ((D 1)^[n] f) x).coeff 0 else 0 := by
  induction n generalizing f m with
  | zero =>
    have:m = 0 := Nat.eq_zero_of_le_zero hm
    simp [this]
  | succ n ih =>
    obtain ⟨S,h0,h1,hS⟩ := step f
    have e:Δ_[h] (F f) = ∑ j ∈ S,(X^j:R[X]) • F (D j f) := by
      funext y
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact hS y
    rw [Function.iterate_succ_apply,e,fwdDiff_iter_finsetSum,Finset.sum_apply,
      finsetSum_coeff]
    simp only [fwdDiff_iter_const_smul,Pi.smul_apply,smul_eq_mul,coeff_X_pow_mul']
    rw [Finset.sum_eq_single_of_mem 1 h1]
    · split_ifs with a b
      · subst m
        rw [ih _ _ (by omega),if_pos (by omega),Function.iterate_succ_apply]
      · rw [ih _ _ (by omega),if_neg (by omega)]
      · omega
      · rfl
    · intro j hj jne
      have:j ≠ 0 := by rintro rfl; exact h0 hj
      split
      · rw [ih _ _ (by omega),if_neg (by omega)]
      · rfl
lemma iterate_infinitesimal (p:ℕ) [Fact p.Prime] [CharP R p]
    (F:A → M → R[X]) (h:M) (D E:ℕ → A → A)
    (step : ∀ f, ∃ S:Finset ℕ,0 ∉ S ∧ 1 ∈ S ∧
      ∀ x,F f (x+h) - F f x = ∑ j ∈ S,X^j*F (D j f) x)
    (step' : ∀ f, ∃ S:Finset ℕ,0 ∉ S ∧ 1 ∈ S ∧
      ∀ x,F f (x+p • h) - F f x = ∑ j ∈ S,(X^p)^j*F (E j f) x)
    (x:M) (f:A) :
    (F ((D 1)^[p] f) x).coeff 0 = (F (E 1 f) x).coeff 0 := by
  obtain ⟨S,h0,h1,hS⟩ := step' f
  have aux := iterate_diff_coeff F h D step x p f p le_rfl
  rw [if_pos rfl,iterate_diff_p,hS,finsetSum_coeff] at aux
  rw [← aux,Finset.sum_eq_single_of_mem 1 h1]
  · rw [pow_one,coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self]
  · intro j hj jne
    have:j ≠ 0 := by rintro rfl; exact h0 hj
    have hp := (Fact.out (p := p.Prime)).pos
    have:p < p*j := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < j by omega) hp
    rw [← pow_mul,coeff_X_pow_mul',if_neg this.not_ge]
end OAI.ABC.Zero
namespace OAI.ABC.Zero
open MvPolynomial
variable {σ K:Type*} [Fintype σ] [Field K]
lemma root_of_pderiv (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (f:(MvPolynomial σ K)) (h : ∀ i:σ,pderiv i f = 0) :
    ∃ g:(MvPolynomial σ K),g^p = f := by
  apply RingHom.mem_range (f := frobenius (MvPolynomial σ K) p) |>.mp
  rw [f.as_sum]
  refine sum_mem fun m hm => ?_
  have dvd (i:σ) : p ∣ m i := by
    by_cases rz:m i = 0
    · rw [rz]; exact dvd_zero p
    have t := congrArg (MvPolynomial.coeff (m - Finsupp.single i 1)) (h i)
    rw [coeff_pderiv,Finsupp.sub_add_single_one_cancel rz,
      MvPolynomial.coeff_zero, ← Nat.cast_add_one]
      at t
    have val:(m - Finsupp.single i 1:σ →₀ ℕ) i+1 = m i := by
      rw [Finsupp.tsub_apply,Finsupp.single_eq_same]
      omega
    rw [val] at t
    exact (CharP.cast_eq_zero_iff K p _).mp
      ((mul_eq_zero.mp t).resolve_left (mem_support_iff.mp hm))
  choose u hu using dvd
  let n := Finsupp.equivFunOnFinite.symm u
  have he:p • n = m := by
    ext i
    simpa [n] using (hu i).symm
  obtain ⟨c,hc⟩ := (frobeniusEquiv K p).surjective (f.coeff m)
  change c^p = _ at hc
  exact RingHom.mem_range.mpr ⟨monomial n c,by rw [frobenius_def,monomial_pow,he,hc]⟩
lemma root_of_frame [DecidableEq σ]
    (p:ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (D:σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K))
    (hD : ∀ i j,constantCoeff (D i (X j)) = if i = j then 1 else 0)
    (f:(MvPolynomial σ K)) (h : ∀ i:σ,D i f = 0) :
    ∃ g:(MvPolynomial σ K),g^p = f := by
  apply root_of_pderiv
  let M := Matrix.of (fun i j => D i (X j))
  have hn:M.det ≠ 0 := by
    have e:constantCoeff.mapMatrix M = 1 := by
      ext i j
      rw [Matrix.one_apply]
      exact hD i j
    apply mt (congrArg constantCoeff)
    rw [map_zero,RingHom.map_det,e,Matrix.det_one]
    exact one_ne_zero
  intro i
  let L := ∑ j,M.adjugate i j • D j
  have hap (g:(MvPolynomial σ K)) : L g = ∑ j,M.adjugate i j*D j g := by
    dsimp [L]
    induction Finset.univ (α := σ) using Finset.induction_on with
    | empty => simp
    | @insert j s hjs ih => rw [Finset.sum_insert hjs,Finset.sum_insert hjs,
        Derivation.add_apply,Derivation.smul_apply,ih,smul_eq_mul]
  have he:L = M.det • pderiv i := by
    apply derivation_ext
    intro j
    rw [hap]
    change (M.adjugate*M) i j = _
    rw [M.adjugate_mul,Matrix.smul_apply,Matrix.one_apply,Derivation.smul_apply,
      pderiv_X,Pi.single_apply]
    simp [eq_comm]
  have hz:L f = 0 := by simp [hap,h]
  rw [he,Derivation.smul_apply,smul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left hn
end OAI.ABC.Zero
namespace OAI.ABC.Zero
open Matrix
variable {R S:Type*} [CommRing R] [CommRing S] [Algebra R S]
lemma wronskian_kernel [IsDomain S] (D:Derivation R S S) {n:ℕ}
    (v:ℕ → Fin n → S) (hv : ∀ i j,D (v i j) = v (i+1) j)
    (hzero:(Matrix.of (fun i:Fin n => v i.val)).det = 0) :
    ∃ x:Fin n → S,x ≠ 0 ∧ ∀ i:ℕ,v i ⬝ᵥ x = 0 := by
  classical
  let M := Matrix.of (fun i:Fin n => v i.val)
  obtain ⟨y,hy,hyM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hzero
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => y i ≠ 0))
    Fin.val (by simpa [Function.ne_iff,Finset.Nonempty] using hy)
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk hmax
  let ann (x:Fin n → S) := ∀ i:ℕ,i ≤ k.val → v i ⬝ᵥ x = 0
  have dep (x:Fin n → S) (h : ∀ i:ℕ,i < k.val → v i ⬝ᵥ x = 0) : ann x := by
    have t:y ⬝ᵥ (M *ᵥ x) = 0 := by rw [dotProduct_mulVec,hyM,zero_dotProduct]
    change ∑ i:Fin n,y i*(v i.val ⬝ᵥ x) = 0 at t
    rw [Finset.sum_eq_single k] at t
    · intro i hi
      rcases hi.eq_or_lt with rfl | lt
      · exact (mul_eq_zero.mp t).resolve_left hk
      · exact h i lt
    · intro i _ hi
      by_cases hz:y i = 0
      · rw [hz,zero_mul]
      · rw [h i.val (lt_of_le_of_ne (hmax i hz) (by omega)),mul_zero]
    · simp
  have leib (i:ℕ) (x:Fin n → S) :
      D (v i ⬝ᵥ x) = v i ⬝ᵥ (D ∘ x)+v (i+1) ⬝ᵥ x := by
    simp only [dotProduct,map_sum,D.leibniz,smul_eq_mul,hv,Finset.sum_add_distrib,
      Function.comp_apply]
    simp [mul_comm]
  have stable (x:Fin n → S) (h:ann x) : ann (D ∘ x) := by
    apply dep
    intro i hi
    have e := leib i x
    rwa [h i hi.le,map_zero,h (i+1) hi,add_zero,eq_comm] at e
  have all (i:ℕ) (x:Fin n → S) (h:ann x) : v i ⬝ᵥ x = 0 := by
    induction i generalizing x with
    | zero => exact h 0 (Nat.zero_le _)
    | succ i ih =>
      have e := leib i x
      rwa [ih x h,map_zero,ih _ (stable x h),zero_add,eq_comm] at e
  obtain ⟨x,hx,hxM⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  exact ⟨x,hx,fun i => all i x (fun j hj => congrFun hxM ⟨j,lt_of_le_of_lt hj k.isLt⟩)⟩
lemma killed_det {ι:Type*} [Fintype ι] [DecidableEq ι]
    (D:Derivation R S S) (M:Matrix ι ι S) (h : ∀ i j,D (M i j) = 0) :
    D M.det = 0 := by
  have:M.map D = 0 := by ext i j; exact h i j
  rw [OAI.LinearAlgebra.Determinant.jacobi,this,mul_zero,trace_zero]
lemma wronskian_kill [IsDomain S] (D Q:Derivation R S S) (p:ℕ)
    (hD:D^[p] = (Q:S → S)) (f:S) (d:ℕ)
    (hd:Q^[d] f ≠ 0) (hkill : ∀ j:ℕ,d < j → Q^[j] f = 0) :
    let w := (Matrix.of (fun i j:Fin (d+1) => D^[i.val] (Q^[j.val] f))).det
    w ≠ 0 ∧ Q w = 0 := by
  let v (i:ℕ) (j:Fin (d+1)) := D^[i] (Q^[j.val] f)
  let M := Matrix.of (fun i:Fin (d+1) => v i.val)
  change M.det ≠ 0 ∧ Q M.det = 0
  constructor
  · intro h
    obtain ⟨x,hx,hann⟩ := wronskian_kernel D v
      (fun i j => (Function.iterate_succ_apply' _ i _).symm) h
    apply hx
    ext i
    change x i = 0
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      specialize hann (p*(d - i.val))
      simp only [dotProduct,v,Function.iterate_mul,hD, ← Function.iterate_add_apply] at hann
      rw [Finset.sum_eq_single i] at hann
      · rw [show d - i.val+i.val = d by omega] at hann
        exact (mul_eq_zero.mp hann).resolve_left hd
      · intro j _ ne
        rcases lt_or_gt_of_ne ne with lt | lt
        · rw [ih j lt,mul_zero]
        · rw [hkill _ (by omega),zero_mul]
      · simp
  · rw [OAI.LinearAlgebra.Determinant.jacobi]
    change ∑ j,(M.adjugate *ᵥ fun i => Q (M i j)) j = 0
    have step (i j) : Q (M i j) = D^[i.val] (Q^[j.val+1] f) := by
      rw [Function.iterate_succ_apply']
      have:Function.Commute Q (D^[i.val]) := by
        rw [← hD]
        exact (Function.Commute.refl _).iterate_iterate _ _
      exact this _
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← cramer_eq_adjugate_mulVec,cramer_apply]
    by_cases h:j.val < d
    · let k:Fin (d+1) := ⟨j.val+1,by omega⟩
      have ne:j ≠ k := by simp [k,Fin.ext_iff]
      refine Matrix.det_zero_of_column_eq ne (fun i => ?_)
      rw [updateCol_self,step,updateCol_apply,if_neg ne.symm]
      rfl
    · refine Matrix.det_eq_zero_of_column_eq_zero j (fun i => ?_)
      rw [updateCol_self,step,hkill _ (by omega)]
      exact Function.iterate_fixed (map_zero D) _
end OAI.ABC.Zero
section
variable {σ:Type*}
namespace Finsupp
lemma induction_add_single_one {motive:(σ →₀ ℕ) → Prop}
    (n:σ →₀ ℕ) (zero:motive 0)
    (add_single : ∀ n i,motive n → motive (n+single i 1)) : motive n := by
  induction n using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i m n _ hm ih =>
    clear hm
    induction m with
    | zero => simpa
    | succ m hm =>
      rw [single_add, ← add_assoc]
      exact add_single _ _ hm
def choose (n k:σ →₀ ℕ) : ℕ := k.prod fun i => (n i).choose
variable (n k:σ →₀ ℕ)
lemma choose_of_support_subset {s:Finset σ} (h:k.support ⊆ s) :
    n.choose k = ∏ i ∈ s,(n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _
@[simp] lemma choose_zero_right:n.choose 0 = 1 := by simp [choose]
@[simp] lemma choose_self:n.choose n = 1 := by simp [choose,prod]
variable {n k}
lemma choose_ne_zero_iff:n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose,prod,Finset.prod_ne_zero_iff,mem_support_iff,Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_,fun h i _ => h i⟩
  by_cases hi:k i = 0
  · simp [hi]
  exact h i hi
@[simp] lemma choose_eq_zero_iff:n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)
variable (n k)
lemma choose_add_single (i:σ) :
    (n+single i 1).choose k =
      n.choose k+(if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi:i ∈ s := Finset.mem_insert_self ..
  have hk:k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i,((n+single i 1:σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i,(n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i,(n x).choose ((k - single i 1:σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i,(n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    add_apply,tsub_apply,single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h),add_mul,add_comm]
end Finsupp
namespace MvPolynomial
variable {R S:Type*} [CommSemiring R] [CommSemiring S]
variable (k n:σ →₀ ℕ) (p q:MvPolynomial σ R)
def hasseSeries:MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R) :=
  aeval fun i => C (X i)+X i
@[simp] lemma hasseSeries_C (a:R) :
    hasseSeries (C a:MvPolynomial σ R) = C (C a) := aeval_C ..
@[simp] lemma hasseSeries_X (i:σ) :
    hasseSeries (X i:MvPolynomial σ R) = C (X i)+X i := aeval_X ..
def hasse (k:σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  ((lcoeff (MvPolynomial σ R) k).restrictScalars R).comp hasseSeries.toLinearMap
@[simp] lemma coeff_hasseSeries:coeff k (hasseSeries p) = hasse k p := rfl
@[simp] lemma mem_support_hasseSeries :
    k ∈ (hasseSeries p).support ↔ hasse k p ≠ 0 := mem_support_iff
lemma hasse_C [DecidableEq σ] (a:R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries,hasseSeries_C,coeff_C,eq_comm]
lemma hasse_X_mul (i:σ) :
    hasse k (X i*p) =
      X i*hasse k p+if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries,map_mul,hasseSeries_X,add_mul,coeff_add_apply,coeff_C_mul_apply,coeff_X_mul_apply]
  simp only [coeff_hasseSeries,Finsupp.mem_support_iff,Ne,ite_not]
lemma hasse_mul_X (i:σ) :
    hasse k (p*X i) =
      hasse k p*X i+if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm,hasse_X_mul,mul_comm]
lemma hasse_monomial (a:R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k*a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply,hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa),Nat.cast_zero,zero_mul,map_zero]
  | add_single n i ih =>
    rw [monomial_add_single,pow_one,hasse_mul_X,ih,ih,Finsupp.choose_add_single,
      Nat.cast_add,add_mul,map_add]
    congr 1
    · by_cases h:k ≤ n
      · rw [← tsub_add_eq_add_tsub h,monomial_add_single,pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]
lemma hasse_monomial_eq_zero {k n:σ →₀ ℕ} (h : ¬ k ≤ n) (a:R) :
    hasse k (monomial n a) = 0 := by simp [hasse_monomial,Finsupp.choose_eq_zero_iff.mpr h]
lemma coeff_hasse :
    coeff n (hasse k p) = (n+k).choose k*coeff (n+k) p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [coeff_monomial_apply]
    by_cases h:k ≤ m
    · rw [hasse_monomial,coeff_monomial_apply]
      simp only [tsub_eq_iff_eq_add_of_le h]
      split_ifs with hm
      · rw [hm]
      · rw [mul_zero]
    have hm:m ≠ n+k := by rintro rfl; exact h le_add_self
    rw [if_neg hm,hasse_monomial_eq_zero h,coeff_zero_apply,mul_zero]
  | add p q hp hq =>
    rw [map_add,coeff_add_apply,hp,hq,coeff_add_apply,mul_add]
@[simp] lemma constantCoeff_hasse:constantCoeff (hasse k p) = coeff k p := by
  simp [constantCoeff_eq,coeff_hasse]
@[simp] lemma hasse_zero_apply:hasse 0 p = p := by ext; simp [coeff_hasse]
lemma hasse_zero:hasse 0 = (LinearMap.id:MvPolynomial σ R →ₗ[R] MvPolynomial σ R) :=
  LinearMap.ext hasse_zero_apply
section Support
variable {k n p}
lemma mem_support_of_mem_support_hasse (h:n ∈ (hasse k p).support) :
    n+k ∈ p.support := by
  rw [mem_support_iff] at h
  change coeff n (hasse k p) ≠ 0 at h
  rw [coeff_hasse] at h
  exact mem_support_iff.mpr (right_ne_zero_of_mul h)
lemma degree_le_of_hasse_ne_zero (h:hasse k p ≠ 0) : k.degree ≤ p.totalDegree := by
  obtain ⟨n,hn⟩ := support_nonempty.mpr h
  calc
    k.degree ≤ (n+k).degree := by rw [map_add]; exact le_add_self
    _ ≤ _ := le_totalDegree (mem_support_of_mem_support_hasse hn)
variable (k p)
lemma totalDegree_hasse_le :
    (hasse k p).totalDegree ≤ p.totalDegree - k.degree := by
  refine Finset.sup_le fun n hn => Nat.le_sub_of_add_le ?_
  change n.degree+_ ≤ _
  rw [← map_add]
  exact le_totalDegree (mem_support_of_mem_support_hasse hn)
lemma support_subset_support_hasseSeries:p.support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k p ≠ 0 at hk
  rw [← constantCoeff_hasse] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h,map_zero])
@[simp] lemma totalDegree_hasseSeries:(hasseSeries p).totalDegree = p.totalDegree := by
  refine le_antisymm (Finset.sup_le fun k hk =>
    degree_le_of_hasse_ne_zero ((mem_support_hasseSeries k p).mp hk)) ?_
  exact Finset.sup_mono (support_subset_support_hasseSeries p)
end Support
section Taylor
lemma eval₂Hom_hasseSeries (f:R →+* S) (a b:σ → S) :
    eval₂Hom (eval₂Hom f a) b (hasseSeries p) = eval₂Hom f (a+b) p := by
  have:(eval₂Hom (eval₂Hom f a) b).comp hasseSeries.toRingHom =
      eval₂Hom f (a+b) := by ext:2 <;> simp
  exact RingHom.congr_fun this p
lemma eval₂Hom_add_vars (f:R →+* S) (a b:σ → S) :
    eval₂Hom f (a+b) p =
      ∑ k ∈ (hasseSeries p).support,eval₂Hom f a (hasse k p)*k.prod fun i n => b i^n := by
  rw [← eval₂Hom_hasseSeries]
  conv_lhs => rw [(hasseSeries p).as_sum,map_sum]
  simp only [eval₂Hom_monomial,coeff_hasseSeries]
end Taylor
section Translate
def translate (a:σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  bind₁ fun i => C (a i)+X i
variable (a b:σ → R)
@[simp] lemma translate_X (i:σ) : translate a (X i) = C (a i)+X i :=
  bind₁_X_right ..
@[simp] lemma translate_C (c:R) : translate a (C c) = C c := bind₁_C_right ..
@[simp] lemma translate_zero :
    translate (0:σ → R) = AlgHom.id R _ := by ext; simp
lemma translate_add:translate (a+b) = (translate a).comp (translate b) := by
  ext; simp [add_left_comm,add_assoc]
lemma translate_translate:translate a (translate b p) = translate (a+b) p := by
  rw [translate_add]; rfl
lemma map_translate (f:R →+* S) :
    map f (translate a p) = translate (f ∘ a) (map f p) := by
  simp [translate,map_bind₁,Function.comp]
lemma translate_eq_map_eval:translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp]
lemma coeff_translate:coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval,coeff_map_apply,coeff_hasseSeries]
lemma support_translate_subset:(translate a p).support ⊆ (hasseSeries p).support := by
  intro k hk
  rw [mem_support_iff] at hk
  change coeff k (translate a p) ≠ 0 at hk
  rw [coeff_translate] at hk
  rw [mem_support_hasseSeries]
  exact fun h => hk (by rw [h,map_zero])
lemma totalDegree_translate_le:(translate a p).totalDegree ≤ p.totalDegree :=
  (Finset.sup_mono (support_translate_subset p a)).trans_eq (totalDegree_hasseSeries p)
end Translate
end MvPolynomial
end
namespace OAI.Transcendence.PolyAction
abbrev Mon := FermatCatalanBlocks.Monomials
lemma Mon.val_injective {σ:Type*} {d:ℕ} :
    Function.Injective (fun x:Mon σ d => x.val) := Subtype.val_injective
end OAI.Transcendence.PolyAction
namespace OAI.ABC.Witt
open MvPolynomial
variable {σ R:Type*} [CommSemiring R]
lemma Deg.divMonomial {w:σ → ℝ} {d:ℝ} {f:MvPolynomial σ R} (hf:Deg w d f)
    (m:σ →₀ ℕ) :
    Deg w (d - Finsupp.weight w m) (divMonomial f m) := by
  intro n hn
  rw [support_divMonomial,Finset.mem_preimage] at hn
  rw [le_sub_iff_add_le,add_comm, ← map_add]
  exact hf _ hn
variable {ι:Type*} [Fintype ι]
def divAxes (f:MvPolynomial σ R) (v:ι → σ) (b:ι → ℕ) : MvPolynomial σ R :=
  divMonomial f (∑ i,Finsupp.single (v i) (b i))
lemma Deg.divAxes {w:σ → ℝ} {d:ℝ} {f:MvPolynomial σ R} (hf:Deg w d f)
    (v:ι → σ) (b:ι → ℕ) :
    Deg w (d - ∑ i,b i*w (v i)) (divAxes f v b) := by
  simpa only [Witt.divAxes,map_sum,Finsupp.weight_single,nsmul_eq_mul] using
    hf.divMonomial (∑ i,Finsupp.single (v i) (b i))
lemma prod_mul_divAxes {f:MvPolynomial σ R} {v:ι → σ} {b:ι → ℕ}
    (hv:Function.Injective v) (hb : ∀ m ∈ f.support, ∀ i,b i ≤ m (v i)) :
    (∏ i,X (v i)^b i)*divAxes f v b = f := by
  classical
  let e:σ →₀ ℕ := ∑ i,Finsupp.single (v i) (b i)
  have he (m:σ →₀ ℕ) (hm:m ∈ f.support) : e ≤ m := by
    intro j
    simp only [e,Finsupp.finsetSum_apply,Finsupp.single_apply]
    by_cases h : ∃ i,v i = j
    · obtain ⟨i,rfl⟩ := h
      simpa [hv.eq_iff] using hb _ hm i
    · simp [not_exists.mp h]
  have hz:modMonomial f e = 0 := by
    ext m
    rw [MvPolynomial.coeff_zero]
    by_cases h:e ≤ m
    · exact coeff_modMonomial_of_le f h
    · rw [coeff_modMonomial_of_not_le f h]
      exact not_not.mp (mt mem_support_iff.mpr (mt (he m) h))
  simpa only [hz,add_zero,e,monomial_sum_one,divAxes,X_pow_eq_monomial] using
    divMonomial_add_modMonomial f e
end OAI.ABC.Witt
namespace OAI.ABC.Witt
section
open Finsupp
variable {σ τ M:Type*}
section
variable [AddCommMonoid M]
lemma weight_mapDomain (v:τ → M) (φ:σ → τ) (m:σ →₀ ℕ) :
    weight v (mapDomain φ m) = weight (v ∘ φ) m := by
  rw [weight_apply,sum_mapDomain_index]
  · rfl
  · intro; rw [zero_nsmul]
  · intros; rw [add_nsmul]
lemma weight_zero (m:σ →₀ ℕ) : weight (0:σ → M) m = 0 := by
  simp [weight_apply]
lemma weight_add (w v:σ → M) (m:σ →₀ ℕ) :
    weight (w+v) m = weight w m+weight v m := by
  simp only [weight_apply,Pi.add_apply,smul_add,sum_add]
variable [Preorder M] [IsOrderedAddMonoid M] {w v:σ → M}
lemma weight_nonneg (hw : ∀ i,0 ≤ w i) (m:σ →₀ ℕ) : 0 ≤ weight w m :=
  sum_nonneg fun i _ => nsmul_nonneg (hw i) _
lemma weight_mono (h : ∀ i,w i ≤ v i) (m:σ →₀ ℕ) : weight w m ≤ weight v m :=
  Finset.sum_le_sum fun i _ => nsmul_le_nsmul_right (h i) _
lemma weight_monotone (hw : ∀ i,0 ≤ w i) :
    Monotone (fun m:σ →₀ ℕ => weight w m) := by
  intro m n h
  obtain ⟨k,rfl⟩ := le_iff_exists_add.mp h
  simp only [map_add]
  exact le_add_of_nonneg_right (weight_nonneg hw k)
lemma nsmul_le_weight (hw : ∀ i,0 ≤ w i) (m:σ →₀ ℕ) (i:σ) :
    m i • w i ≤ weight w m := by
  rw [← weight_single]
  exact weight_monotone hw (single_le_iff.mpr le_rfl)
end
lemma weight_neg [AddCommGroup M] (w:σ → M) (m:σ →₀ ℕ) :
    weight (-w) m = - weight w m := by
  simp only [weight_apply,Pi.neg_apply,smul_neg,sum_neg]
lemma weight_sub [AddCommGroup M] (w v:σ → M) (m:σ →₀ ℕ) :
    weight (w - v) m = weight w m - weight v m := by
  rw [sub_eq_add_neg,weight_add,weight_neg,sub_eq_add_neg]
lemma weight_natCast [Semiring M] (w:σ → ℕ) (m:σ →₀ ℕ) :
    weight (fun i => (w i:M)) m = (weight w m:M) := by
  simp [weight_apply,sum,nsmul_eq_mul]
lemma weight_smul [Semiring M] (c:M) (w:σ → M) (m:σ →₀ ℕ) :
    weight (c • w) m = c*weight w m := by
  simp only [weight_apply,sum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_smul_comm]
lemma weight_one [Semiring M] (m:σ →₀ ℕ) :
    weight (1:σ → M) m = (↑(degree m) : M) := by
  simp [weight_apply,sum,degree_apply]
end
open MvPolynomial
variable {σ R S K ι:Type*}
lemma finite_weight_le [Finite σ] {w:σ → ℝ} (hw : ∀ i,0 < w i) (d:ℝ) :
    Finite {m:σ →₀ ℕ // Finsupp.weight w m ≤ d} := by
  let φ (m : {m:σ →₀ ℕ // Finsupp.weight w m ≤ d}) (i:σ) : Fin (⌊d/w i⌋₊ + 1) :=
    ⟨m.val i,Nat.lt_succ_of_le (Nat.le_floor <| (le_div_iff₀ (hw i)).mpr <| by
      rw [← nsmul_eq_mul]
      exact (nsmul_le_weight (fun j => (hw j).le) _ i).trans m.property)⟩
  refine Finite.of_injective φ fun m n h => Subtype.ext ?_
  ext i
  exact congrArg Fin.val (congrFun h i)
variable [CommSemiring R] [CommSemiring S] [CommRing K]
variable {P Q:(σ →₀ ℕ) → Prop} {f g:MvPolynomial σ R}
lemma coeff_keep (P:(σ →₀ ℕ) → Prop) (f:MvPolynomial σ R) (m:σ →₀ ℕ)
    [Decidable (P m)] :
    (keep P f).coeff m = if P m then f.coeff m else 0 := by
  classical
  change Finsupp.filter P (AddMonoidAlgebra.coeff f) m = _
  by_cases hm:P m <;> simp [hm,MvPolynomial.coeff]
@[simp] lemma mem_support_keep {m:σ →₀ ℕ} :
    m ∈ (keep P f).support ↔ m ∈ f.support ∧ P m := by
  classical
  simp [mem_support_iff,coeff_keep,and_comm]
lemma onSupp_keep (P:(σ →₀ ℕ) → Prop) (f:MvPolynomial σ R) :
    OnSupp P (keep P f) :=
  fun _ h => (mem_support_keep.mp h).2
lemma onSupp_sub_keep (P:(σ →₀ ℕ) → Prop) (f:MvPolynomial σ K) :
    OnSupp (fun m => ¬P m) (f - keep P f) := by
  classical
  intro m h hm
  exact mem_support_iff.mp h (by rw [coeff_sub,coeff_keep,if_pos hm,sub_self])
@[simp] lemma OnSupp.zero:OnSupp P (0:MvPolynomial σ R) :=
  (restrictSupport R {m | P m}).zero_mem
lemma OnSupp.add (hf:OnSupp P f) (hg:OnSupp P g) : OnSupp P (f+g) :=
  (restrictSupport R {m | P m}).add_mem hf hg
lemma OnSupp.sum {s:Finset ι} {p:ι → MvPolynomial σ R} (h : ∀ i ∈ s,OnSupp P (p i)) :
    OnSupp P (∑ i ∈ s,p i) :=
  (restrictSupport R {m | P m}).sum_mem h
lemma OnSupp.neg {f:MvPolynomial σ K} (hf:OnSupp P f) : OnSupp P (-f) :=
  (restrictSupport K {m | P m}).neg_mem hf
lemma OnSupp.sub {f g:MvPolynomial σ K} (hf:OnSupp P f) (hg:OnSupp P g) :
    OnSupp P (f - g) :=
  (restrictSupport K {m | P m}).sub_mem hf hg
lemma OnSupp.smul {M:Type*} [SMulZeroClass M R] (hf:OnSupp P f) (r:M) :
    OnSupp P (r • f) :=
  fun _ h => hf _ (support_smul h)
lemma OnSupp.C_mul (hf:OnSupp P f) (r:R) : OnSupp P (C r*f) :=
  by rw [C_mul']; exact hf.smul r
lemma OnSupp.map (hf:OnSupp P f) (φ:R →+* S) : OnSupp P (map φ f) :=
  fun _ h => hf _ (support_map_subset _ _ h)
lemma OnSupp.keep (hf:OnSupp P f) (Q:(σ →₀ ℕ) → Prop) : OnSupp P (keep Q f) :=
  fun _ h => hf _ (mem_support_keep.mp h).1
lemma OnSupp.monomial {m:σ →₀ ℕ} {r:R} (h:P m) : OnSupp P (monomial m r) :=
  fun _ hn => (Finset.mem_singleton.mp (support_monomial_subset hn)).symm ▸ h
lemma OnSupp.mul {U:(σ →₀ ℕ) → Prop} (hf:OnSupp P f) (hg:OnSupp Q g)
    (h : ∀ m n,P m → Q n → U (m+n)) :
    OnSupp U (f*g) := by
  classical
  intro i hi
  obtain ⟨m,hm,n,hn,rfl⟩ := Finset.mem_add.mp (support_mul f g hi)
  exact h _ _ (hf _ hm) (hg _ hn)
lemma OnSupp.coeff_eq_zero {m:σ →₀ ℕ} (hf:OnSupp P f) (h : ¬P m) :
    f.coeff m = 0 :=
  notMem_support_iff.mp (fun hm => h (hf _ hm))
end OAI.ABC.Witt
namespace OAI.ABC.Witt.W
variable {p s:ℕ} {R:Type*} [CommRing R]
def single (i:ℕ) (r:R) : W p s R :=
  mk fun j => if j.val = i then r else 0
@[simp] lemma slot_single (i:ℕ) (r:R) (j:Fin s) :
    (single (p := p) i r).slot j = if j.val = i then r else 0 := rfl
section
variable [Fact p.Prime]
section
open WittVector MvPolynomial
private lemma teich_pow_isPoly (k:ℕ) :
    IsPoly p (fun _ _ x => teichmuller p ((x.coeff 0)^k)) := by
  refine ⟨fun j => if j = 0 then X 0^k else 0, ?_⟩
  intro A _ x
  ext j
  cases j with
  | zero => rw [teichmuller_coeff_zero]; simp
  | succ j => rw [teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ j)]; simp
private lemma frob_teich (r:R) :
    WittVector.frobenius (teichmuller p r) = teichmuller p (r^p) := by
  have hi := IsPoly.comp (hg := frobenius_isPoly p) (hf := teich_pow_isPoly 1)
  have := hi.ext (teich_pow_isPoly p) (by
    intro A _ x n
    simp only [Function.comp_apply,ghostComponent_frobenius,ghostComponent_teichmuller,
      pow_one,pow_succ' p n,pow_mul]) R (teichmuller p r)
  simpa using this
private lemma iterate_frob_teich (r:R) (n:ℕ) :
    WittVector.frobenius^[n] (teichmuller p r) = teichmuller p (r^(p^n)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,frob_teich,pow_succ,pow_mul]
private lemma single_eq_full (i:ℕ) (r:R) :
    single (p := p) (s := s) i r =
    ofFull (verschiebung^[i] (teichmuller p r)) := by
  apply W.ext; intro j
  rw [slot_single,slot_ofFull]
  generalize j.val = n
  by_cases h:n < i
  · rw [if_neg (ne_of_lt h),iterate_verschiebung_coeff_eq_zero _ h]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt h)
  rw [iterate_verschiebung_coeff]
  cases k with
  | zero => simp
  | succ k => rw [if_neg (by omega),teichmuller_coeff_pos _ _ _ (Nat.zero_lt_succ k)]
end
private lemma ofFull_full (x:W p s R) :
    ofFull (s := s) (mathEquiv x).out = x := by
  apply W.ext; intro j; rw [slot_ofFull,TruncatedWittVector.coeff_out]; rfl
lemma slot_add_of_disjoint (x y:W p s R)
    (h : ∀ j,x.slot j = 0 ∨ y.slot j = 0) (i:Fin s) :
    (x+y).slot i = x.slot i+y.slot i := by
  rw [← ofFull_full x, ← ofFull_full y, ← map_add]
  simp only [slot_ofFull]
  apply WittVector.coeff_add_of_disjoint
  intro n
  unfold TruncatedWittVector.out
  dsimp only
  split
  · exact h _
  · exact Or.inl rfl
private lemma slot_sum_single (t:Finset (Fin s)) (f:Fin s → R) (i:Fin s) :
    (∑ j ∈ t,single (p := p) j.val (f j)).slot i = if i ∈ t then f i else 0 := by
  induction t using Finset.induction_on generalizing i with
  | empty => simp
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj,slot_add_of_disjoint]
    · by_cases h:i = j
      · subst i; simp [ih,hj]
      · simp [ih,h,(mt Fin.ext h)]
    intro k
    rw [slot_single,ih]
    split
    next h =>
      obtain rfl := Fin.ext h
      exact Or.inr (if_neg hj)
    · exact Or.inl rfl
lemma sum_single (x:W p s R) :
    (∑ j:Fin s,single j.val (x.slot j)) = x := by
  apply W.ext; intro j; simp [slot_sum_single]
lemma teich_mul_single (r:R) (i:ℕ) (t:R) :
    teich (p := p) (s := s) r*single i t = single i (r^(p^i)*t) := by
  change ofFull (WittVector.teichmuller p r)*_ = _
  rw [mul_comm,single_eq_full,single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul_left,iterate_frob_teich, ← map_mul,
    mul_comm t]
lemma slot_teich_mul (r:R) (x:W p s R) (j:Fin s) :
    (teich r*x).slot j = r^(p^j.val)*x.slot j := by
  conv_lhs => rw [← sum_single x,Finset.mul_sum]
  simp only [teich_mul_single]
  rw [slot_sum_single,if_pos (Finset.mem_univ _)]
lemma single_mul_single [CharP R p] (i j:ℕ) (r t:R) :
    single (p := p) (s := s) i r*single j t =
      single (i+j) (r^(p^j)*t^(p^i)) := by
  rw [single_eq_full,single_eq_full,single_eq_full, ← map_mul,
    WittVector.iterate_verschiebung_mul,iterate_frob_teich,iterate_frob_teich, ← map_mul]
variable {m n:ℕ} {x y:W p s R}
def ideal (n:ℕ) : Ideal (W p s R) :=
  RingHom.ker (trunc (min_le_right n s))
lemma mem_ideal:x ∈ ideal n ↔ Starts n x := by
  rw [ideal,RingHom.mem_ker]
  constructor
  · intro h j hj
    have := congrArg (fun z => z.slot ⟨j.val,lt_min hj j.isLt⟩) h
    rw [slot_trunc,slot_zero] at this
    exact this
  · intro h
    apply W.ext; intro j
    rw [slot_trunc,slot_zero]
    exact h _ (lt_of_lt_of_le j.isLt (min_le_left _ _))
lemma starts_one_iff [NeZero s] : Starts 1 x ↔ base x = 0 := by
  constructor
  · intro h; exact h 0 (by simp)
  · intro h j hj; have:j = 0 := Fin.ext (by simpa using hj)
    rw [this]; exact h
end
section
variable {m n:ℕ} {x y:W p s R}
lemma starts_zero:Starts 0 x := fun _ hj => absurd hj (Nat.not_lt_zero _)
end
section
variable {m n:ℕ} {x y:W p s R}
namespace Starts
lemma mono (hx:Starts n x) (h:m ≤ n) : Starts m x :=
  fun j hj => hx j (lt_of_lt_of_le hj h)
end Starts
end
section
variable [Fact p.Prime]
variable {m n:ℕ} {x y:W p s R}
namespace Starts
lemma eq_zero (hx:Starts n x) (h:s ≤ n) : x = 0 := by
  apply W.ext; intro j
  rw [slot_zero]
  exact hx _ (lt_of_lt_of_le j.isLt h)
lemma add (hx:Starts n x) (hy:Starts n y) : Starts n (x+y) :=
  mem_ideal.mp (add_mem (mem_ideal.mpr hx) (mem_ideal.mpr hy))
open WittVector in
private lemma iff_v:Starts n x ↔
    ∃ z,x = ofFull (verschiebung^[n] z) := by
  constructor
  · intro h
    refine ⟨⟨fun k => (mathEquiv x).out.coeff (k+n)⟩, ?_⟩
    apply W.ext; rintro ⟨j,hj⟩
    rw [slot_ofFull]
    by_cases hj':j < n
    · rw [iterate_verschiebung_coeff_eq_zero _ hj']
      exact h _ hj'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hj')
    rw [Fin.val_mk,iterate_verschiebung_coeff]
    exact ((mathEquiv x).coeff_out ⟨_,hj⟩).symm
  · rintro ⟨z,rfl⟩ i hi
    rw [slot_ofFull,iterate_verschiebung_coeff_eq_zero _ hi]
lemma mul [CharP R p] (hx:Starts m x) (hy:Starts n y) : Starts (m+n) (x*y) := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  rw [← map_mul,WittVector.iterate_verschiebung_mul]
  exact iff_v.mpr ⟨_,rfl⟩
lemma pow [CharP R p] (hx:Starts m x) (k:ℕ) : Starts (k*m) (x^k) := by
  induction k with
  | zero => rw [zero_mul]; exact starts_zero
  | succ _ ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul hx
open WittVector in
private lemma slot_add (i:Fin s) (hx:Starts i.val x) (hy:Starts i.val y) :
    (x+y).slot i = x.slot i+y.slot i := by
  obtain ⟨a,rfl⟩ := iff_v.mp hx
  obtain ⟨b,rfl⟩ := iff_v.mp hy
  have h (z:WittVector p R) : (verschiebung^[i.val] z).coeff i = z.coeff 0 := by
    simpa using iterate_verschiebung_coeff z i.val 0
  rw [← map_add, ← iterate_map_add,slot_ofFull,slot_ofFull,slot_ofFull,h,h,h,
    add_coeff_zero]
end Starts
lemma slot_add_of_starts (x:W p s R) (i:Fin s) (hy:Starts i.val y) :
    (x+y).slot i = x.slot i+y.slot i := by
  let a:W p s R := mk fun j => if j.val < i.val then x.slot j else 0
  let b:W p s R := mk fun j => if j.val < i.val then 0 else x.slot j
  have hb:Starts i.val b := by intro j hj; simp [b,hj]
  have he {c:W p s R} (hc:Starts i.val c) :=
    slot_add_of_disjoint a c (fun j => by
      by_cases h:j.val < i.val
      · exact Or.inr (hc _ h)
      · exact Or.inl (by simp [a,h]))
  have hx:a+b = x := by
    apply W.ext; intro j
    rw [he hb]
    by_cases h:j.val < i.val <;> simp [a,b,h]
  rw [← hx,add_assoc,he (hb.add hy),he hb,hb.slot_add i hy,add_assoc]
section
variable [CharP R p]
lemma pow_s_eq_zero [NeZero s] (h:base x = 0) : x^s = 0 :=
  ((starts_one_iff.mpr h).pow s).eq_zero (by simp)
end
@[simp] lemma base_teich [NeZero s] (r:R) : base (p := p) (s := s) (teich r) = r := by
  simp [base_apply]
section
variable [CharP R p]
lemma isUnit_iff [NeZero s] (x:W p s R) : IsUnit x ↔ IsUnit (base x) := by
  refine ⟨IsUnit.map base,fun h => ?_⟩
  have ht:IsUnit (teich (p := p) (s := s) (base x)) := h.map teich
  have hn:IsNilpotent (x - teich (base x)) :=
    ⟨s,pow_s_eq_zero (by simp)⟩
  simpa [add_comm] using hn.isUnit_add_left_of_commute ht (Commute.all ..)
lemma slot_p_mul (x:W p s R) (i:Fin s) :
    ((p:W p s R)*x).slot i =
      if 0 < i.val then (x.slot ⟨i.val - 1,by omega⟩)^p else 0 := by
  obtain ⟨x,rfl⟩ := ofFull_surjective x
  rw [mul_comm, ← map_natCast ofFull, ← map_mul]
  simp only [slot_ofFull]
  cases i with
  | mk i hi =>
    cases i with
    | zero =>
      rw [WittVector.mul_charP_coeff_zero]
      simp
    | succ i =>
      rw [if_pos (Nat.zero_lt_succ _)]
      exact WittVector.mul_charP_coeff_succ x i
lemma p_dvd_iff [NeZero s] [PerfectRing R p] (x:W p s R) :
    (p:W p s R) ∣ x ↔ base x = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    simp [base_apply,slot_p_mul]
  intro hx
  refine ⟨mk (fun i =>
    if h:i.val+1 < s then (frobeniusEquiv R p).symm (x.slot ⟨_,h⟩) else 0), ?_⟩
  apply W.ext; rintro ⟨i,hi⟩
  rw [slot_p_mul]
  cases i with
  | zero => rw [if_neg (lt_irrefl _)]; exact hx
  | succ i =>
    rw [if_pos (Nat.zero_lt_succ _)]
    simp [hi]
end
end
end OAI.ABC.Witt.W
namespace OAI.ABC.Witt
open MvPolynomial
abbrev WP (σ:Type*) (s:ℕ) (R:Type*) [CommSemiring R] :=
  MvPolynomial (σ × Fin s) R
variable {p s:ℕ} {σ τ R A:Type*} [CommRing R] [CommRing A]
def wt (p:ℕ) (i:σ × Fin s) : ℝ := (p:ℝ)^i.2.val
def scaledWt (p:ℕ) (v:σ → ℝ) (i:σ × Fin s) : ℝ :=
  v i.1*wt p i
def energy (p:ℕ) (i:σ × Fin s) : ℝ :=
  (i.2.val:ℝ)*wt p i
def waeval [Algebra R A] (x:σ → W p s A) : WP σ s R →ₐ[R] A :=
  aeval fun i => (x i.1).slot i.2
def wx (i:σ) : W p s (WP σ s R) :=
  W.mk fun j => X (i,j)
def WDeg (w:τ → ℝ) (d:ℝ) (x:W p s (MvPolynomial τ R)) : Prop :=
  ∀ j:Fin s,Deg w (d*(p:ℝ)^j.val) (x.slot j)
def WLow (w:τ → ℝ) (d:ℝ) (x:W p s (MvPolynomial τ R)) : Prop :=
  ∀ j:Fin s,Low w (d*(p:ℝ)^j.val) (x.slot j)
def WHomog (w:τ → ℝ) (d:ℝ) (x:W p s (MvPolynomial τ R)) : Prop :=
  ∀ j:Fin s,Homog w (d*(p:ℝ)^j.val) (x.slot j)
def WEnergy (w:τ → ℝ) (x:W p s (MvPolynomial τ R)) : Prop :=
  ∀ j:Fin s,Deg w (j.val*(p:ℝ)^j.val) (x.slot j)
variable [Fact p.Prime]
def shift (z:σ → W p s R) : WP σ s R →ₐ[R] WP σ s R :=
  waeval fun i => W.map C (z i)+wx i
def Jet (z:σ → W p s R) (d:ℝ) (f g:WP σ s R) : Prop :=
  High (wt p) d (shift z (f - g))
variable (p) in
def coadd:WP σ s R →ₐ[R] MvPolynomial ((σ × Fin s) ⊕ (σ × Fin s)) R :=
  waeval fun i => W.map (rename Sum.inr) (wx (p := p) i)+W.map (rename Sum.inl) (wx i)
variable (p) in
def invDeriv (m:σ × Fin s →₀ ℕ) : WP σ s R →ₗ[R] WP σ s R :=
  (coeffL m).comp (coadd p).toLinearMap
def expandW:MvPolynomial σ (W p s R) →+* W p s (WP σ s R) :=
  eval₂Hom (W.map C) wx
end OAI.ABC.Witt
namespace OAI.ABC.Residual
open MvPolynomial
variable {R σ ι:Type*} [CommSemiring R]
lemma dvd_coeff_pow (g:MvPolynomial σ R) (b:ℕ) (k:σ →₀ ℕ) :
    constantCoeff g^(b - k.degree) ∣ (g^b).coeff k := by
  classical
  induction b generalizing k with
  | zero => simp
  | succ b ih =>
    rw [pow_succ,coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i,j⟩ hij
    obtain rfl:i+j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change _ ∣ AddMonoidAlgebra.coeff _ i*AddMonoidAlgebra.coeff _ j
    rw [map_add]
    by_cases hj:j = 0
    · subst j
      rw [map_zero]
      change _ ∣ (g^b).coeff i*g.coeff 0
      rw [← MvPolynomial.constantCoeff_eq]
      have hm := mul_dvd_mul (ih i) (dvd_refl (constantCoeff g))
      rw [← pow_succ] at hm
      exact dvd_trans (pow_dvd_pow _ (by omega)) hm
    · have hj':j.degree ≠ 0 := mt j.degree_eq_zero_iff.mp hj
      exact dvd_trans (pow_dvd_pow _ (by omega)) (dvd_mul_of_dvd_left (ih i) _)
lemma dvd_coeff_prod_pow_mul (s:Finset ι) (g:ι → MvPolynomial σ R)
    (b:ι → ℕ) (r:MvPolynomial σ R) (k:σ →₀ ℕ) {n:ℕ} (hk:k.degree ≤ n) :
    (∏ i ∈ s,constantCoeff (g i)^(b i - n)) ∣ ((∏ i ∈ s,g i^b i)*r).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.prod_insert ha,mul_assoc,coeff_mul_apply]
    apply Finset.dvd_sum
    rintro ⟨i,j⟩ hij
    obtain rfl:i+j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [map_add] at hk
    exact mul_dvd_mul
      (dvd_trans (pow_dvd_pow _ (by omega)) (dvd_coeff_pow _ _ i))
      (ih j (by omega))
lemma dvd_hasse_prod_pow_mul (s:Finset ι) (g:ι → MvPolynomial σ R)
    (b:ι → ℕ) (r:MvPolynomial σ R) (k:σ →₀ ℕ) {n:ℕ} (hk:k.degree ≤ n) :
    (∏ i ∈ s,g i^(b i - n)) ∣ hasse k ((∏ i ∈ s,g i^b i)*r) := by
  simp only [← coeff_hasseSeries,map_mul,map_prod,map_pow]
  simpa only [constantCoeff_eq,coeff_hasseSeries,hasse_zero,LinearMap.id_coe,id_eq]
    using dvd_coeff_prod_pow_mul s (fun i => hasseSeries (g i)) b (hasseSeries r) k hk
end OAI.ABC.Residual
section
variable {σ τ:Type*}
namespace MvPolynomial
variable {R S:Type*}
section
variable [CommSemiring R] [CommSemiring S]
  (a:σ →₀ ℕ) (b:τ →₀ ℕ)
  (p:MvPolynomial (σ ⊕ τ) R) (q:MvPolynomial σ (MvPolynomial τ R))
lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a,b)
lemma coeff_coeff_commAlgEquiv :
    coeff a (coeff b (commAlgEquiv R σ τ q)) = coeff b (coeff a q) := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) AddEquiv.prodComm
    ((AddMonoidAlgebra.curryAlgEquiv R).symm q) (b,a)
lemma eval₂Hom_sumAlgEquiv (f:R →+* S) (x:σ → S) (y:τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add,map_add,map_add,h,g]
  | mul_X _ i h =>
    rw [map_mul,map_mul,map_mul,h]
    cases i <;> simp
lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [mem_support_iff,mem_support_iff]
  rw [coeff_coeff_sumAlgEquiv]
lemma sumAlgEquiv_rename_inr (p:MvPolynomial τ R) :
    sumAlgEquiv R σ τ (rename Sum.inr p) = C p :=
  DFunLike.congr_fun (sumAlgEquiv_comp_rename_inr ..) p
lemma commAlgEquiv_sumAlgEquiv :
    commAlgEquiv R σ τ (sumAlgEquiv R σ τ p) =
      sumAlgEquiv R τ σ (rename Sum.swap p) := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => simp only [map_add,h,g]
  | mul_X _ i h => cases i <;> simp [h]
end
end MvPolynomial
end
namespace OAI.Transcendence.PolyAction
variable {σ:Type*} {d:ℕ}
variable {R S:Type*}
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
def coeffVec (d:ℕ) : MvPolynomial σ R →ₗ[R] (Mon σ d → R) where
  toFun p m := coeff m.val p
  map_add' p q := by funext m; simp
  map_smul' a p := by funext m; simp
lemma coeffVec_apply (m:Mon σ d) (p:MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl
lemma coeffVec_ext {p q:MvPolynomial σ R} (hp:p.totalDegree ≤ d) (hq:q.totalDegree ≤ d)
    (h:coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm:m.degree ≤ d
  · exact congrFun h ⟨m,hm⟩
  · have H (r:MvPolynomial σ R) (hr:r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm
variable [Finite σ]
def fromCoeffs:(Mon σ d → R) →ₗ[R] MvPolynomial σ R where
  toFun c := ∑ m,monomial m.val (c m)
  map_add' c b := by simp [Finset.sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]
lemma fromCoeffs_apply (c:Mon σ d → R) :
    fromCoeffs c = ∑ m,monomial m.val (c m) :=
  rfl
lemma totalDegree_fromCoeffs (c:Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.property
@[simp] lemma coeffVec_fromCoeffs (c:Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply,fromCoeffs_apply,coeff_sum_apply,Mon.val_injective.eq_iff]
@[simp] lemma fromCoeffs_coeffVec {p:MvPolynomial σ R} (hp:p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)
end OAI.Transcendence.PolyAction
namespace OAI.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι:Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e:ℝ} {w v:σ → ℝ} {m:σ →₀ ℕ} {f g:MvPolynomial σ R}
@[simp] lemma Deg.zero:Deg w d (0:MvPolynomial σ R) := OnSupp.zero
lemma Deg.add (hf:Deg w d f) (hg:Deg w d g) : Deg w d (f+g) :=
  OnSupp.add hf hg
lemma Deg.neg {f:MvPolynomial σ K} (hf:Deg w d f) : Deg w d (-f) :=
  OnSupp.neg hf
lemma Deg.sub {f g:MvPolynomial σ K} (hf:Deg w d f) (hg:Deg w d g) :
    Deg w d (f - g) := OnSupp.sub hf hg
lemma Deg.sum {s:Finset ι} {p:ι → MvPolynomial σ R} (h : ∀ i ∈ s,Deg w d (p i)) :
    Deg w d (∑ i ∈ s,p i) := OnSupp.sum h
lemma Deg.smul {M:Type*} [SMulZeroClass M R] (hf:Deg w d f) (c:M) :
    Deg w d (c • f) := OnSupp.smul hf c
lemma Deg.C_mul (hf:Deg w d f) (r:R) : Deg w d (C r*f) := OnSupp.C_mul hf r
lemma Deg.map (hf:Deg w d f) (φ:R →+* S) : Deg w d (map φ f) := OnSupp.map hf φ
lemma Deg.keep (hf:Deg w d f) (P:(σ →₀ ℕ) → Prop) : Deg w d (keep P f) :=
  OnSupp.keep hf P
lemma Deg.monomial {r:R} (h:Finsupp.weight w m ≤ d) :
    Deg w d (monomial m r) := OnSupp.monomial h
lemma Deg.C {r:R} (h:0 ≤ d) : Deg w d (C r) :=
  Deg.monomial (by rw [map_zero]; exact h)
lemma Deg.one (h:0 ≤ d) : Deg w d (1:MvPolynomial σ R) := Deg.C h
lemma Deg.X {i:σ} (h:w i ≤ d) : Deg w d (X i:MvPolynomial σ R) :=
  Deg.monomial (by rw [Finsupp.weight_single,one_smul]; exact h)
lemma Deg.coeff_eq_zero (hf:Deg w d f) (h:d < Finsupp.weight w m) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)
lemma Deg.mul (hf:Deg w d f) (hg:Deg w e g) : Deg w (d+e) (f*g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn
lemma Deg.add_weight (hf:Deg w d f) (hg:Deg v e f) : Deg (w+v) (d+e) f := by
  intro m hm
  rw [weight_add]
  exact add_le_add (hf m hm) (hg m hm)
lemma Deg.scaled (hf:Deg w d f) {c:ℝ} (hc:0 ≤ c) :
    Deg (c • w) (c*d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
lemma Deg.pow (hf:Deg w d f) (n:ℕ) : Deg w (n*d) (f^n) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,pow_zero]; exact Deg.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul hf
lemma Deg.prod {s:Finset ι} {p:ι → MvPolynomial σ R} {d:ι → ℝ}
    (h : ∀ i ∈ s,Deg w (d i) (p i)) : Deg w (∑ i ∈ s,d i) (∏ i ∈ s,p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using Deg.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
lemma Deg.mono (hf:Deg w d f) (h:d ≤ e) : Deg w e f :=
  fun m hm => (hf m hm).trans h
lemma Deg.mono_weight (hf:Deg w d f) (h : ∀ i,v i ≤ w i) : Deg v d f :=
  fun m hm => (weight_mono h m).trans (hf m hm)
@[simp] lemma Low.zero:Low w d (0:MvPolynomial σ R) := OnSupp.zero
lemma Low.sub {f g:MvPolynomial σ K} (hf:Low w d f) (hg:Low w d g) :
    Low w d (f - g) := OnSupp.sub hf hg
lemma Low.sum {s:Finset ι} {p:ι → MvPolynomial σ R} (h : ∀ i ∈ s,Low w d (p i)) :
    Low w d (∑ i ∈ s,p i) := OnSupp.sum h
lemma Low.smul {M:Type*} [SMulZeroClass M R] (hf:Low w d f) (c:M) :
    Low w d (c • f) := OnSupp.smul hf c
lemma Low.monomial {r:R} (h:d ≤ Finsupp.weight w m) :
    Low w d (monomial m r) := OnSupp.monomial h
lemma Low.C {r:R} (h:d ≤ 0) : Low w d (C r) :=
  Low.monomial (by rw [map_zero]; exact h)
lemma Low.one (h:d ≤ 0) : Low w d (1:MvPolynomial σ R) := Low.C h
lemma Low.X {i:σ} (h:d ≤ w i) : Low w d (X i:MvPolynomial σ R) :=
  Low.monomial (by rw [Finsupp.weight_single,one_smul]; exact h)
lemma Low.coeff_eq_zero (hf:Low w d f) (h:Finsupp.weight w m < d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_le.mpr h)
lemma Low.constantCoeff_eq_zero (hf:Low w d f) (h:0 < d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
lemma Low.mul (hf:Low w d f) (hg:Low w e g) : Low w (d+e) (f*g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_le_add hm hn
lemma Low.scaled (hf:Low w d f) {c:ℝ} (hc:0 ≤ c) :
    Low (c • w) (c*d) f := by
  intro m hm
  rw [weight_smul]
  gcongr; exact hf m hm
lemma Low.pow (hf:Low w d f) (n:ℕ) : Low w (n*d) (f^n) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,pow_zero]; exact Low.one le_rfl
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul hf
lemma Low.prod {s:Finset ι} {p:ι → MvPolynomial σ R} {d:ι → ℝ}
    (h : ∀ i ∈ s,Low w (d i) (p i)) : Low w (∑ i ∈ s,d i) (∏ i ∈ s,p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using Low.one le_rfl
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
lemma Low.mono (hf:Low w d f) (h:e ≤ d) : Low w e f :=
  fun m hm => h.trans (hf m hm)
@[simp] lemma High.zero:High w d (0:MvPolynomial σ R) := OnSupp.zero
lemma High.add (hf:High w d f) (hg:High w d g) : High w d (f+g) :=
  OnSupp.add hf hg
lemma High.sum {s:Finset ι} {p:ι → MvPolynomial σ R} (h : ∀ i ∈ s,High w d (p i)) :
    High w d (∑ i ∈ s,p i) := OnSupp.sum h
lemma High.monomial {r:R} (h:d < Finsupp.weight w m) :
    High w d (monomial m r) := OnSupp.monomial h
lemma High.coeff_eq_zero (hf:High w d f) (h:Finsupp.weight w m ≤ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf (not_lt.mpr h)
@[simp] lemma Homog.zero:Homog w d (0:MvPolynomial σ R) := OnSupp.zero
lemma Homog.add (hf:Homog w d f) (hg:Homog w d g) : Homog w d (f+g) :=
  OnSupp.add hf hg
lemma Homog.smul {M:Type*} [SMulZeroClass M R] (hf:Homog w d f) (c:M) :
    Homog w d (c • f) := OnSupp.smul hf c
lemma Homog.monomial {r:R} (h:Finsupp.weight w m = d) :
    Homog w d (monomial m r) := OnSupp.monomial h
lemma Homog.C {r:R} (h:0 = d) : Homog w d (C r) :=
  Homog.monomial (by rw [map_zero]; exact h)
lemma Homog.one (h:0 = d) : Homog w d (1:MvPolynomial σ R) := Homog.C h
lemma Homog.X {i:σ} (h:w i = d) : Homog w d (X i:MvPolynomial σ R) :=
  Homog.monomial (by rw [Finsupp.weight_single,one_smul]; exact h)
lemma Homog.coeff_eq_zero (hf:Homog w d f) (h:Finsupp.weight w m ≠ d) :
    f.coeff m = 0 :=
  OnSupp.coeff_eq_zero hf h
lemma Homog.constantCoeff_eq_zero (hf:Homog w d f) (h:0 ≠ d) :
    constantCoeff f = 0 :=
  hf.coeff_eq_zero (m := 0) (by rw [map_zero]; exact h)
lemma Homog.mul (hf:Homog w d f) (hg:Homog w e g) : Homog w (d+e) (f*g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact congrArg₂ (· + ·) hm hn
lemma Homog.scaled (hf:Homog w d f) (c:ℝ) :
    Homog (c • w) (c*d) f := by
  intro m hm
  rw [weight_smul]
  rw [hf m hm]
lemma Homog.pow (hf:Homog w d f) (n:ℕ) : Homog w (n*d) (f^n) := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,pow_zero]; exact Homog.one rfl
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul hf
lemma Homog.deg (hf:Homog w d f) : Deg w d f :=
  fun m hm => (hf m hm).le
lemma Homog.low (hf:Homog w d f) : Low w d f :=
  fun m hm => (hf m hm).ge
lemma Homog.of (hg:Deg w d f) (hl:Low w d f) : Homog w d f :=
  fun m hm => le_antisymm (hg m hm) (hl m hm)
lemma Low.high (hf:Low w d f) (h:e < d) : High w e f :=
  fun m hm => h.trans_le (hf m hm)
lemma High.eq_zero (hf:High w d f) (hd:Deg w d f) : f = 0 := by
  by_contra h
  obtain ⟨m,hm⟩ := support_nonempty.mpr h
  exact (hf m hm).not_ge (hd m hm)
lemma Low.any (hw : ∀ i,0 ≤ w i) : Low w 0 f :=
  fun m _ => weight_nonneg hw m
lemma High.mul_low (hf:High w d f) (hg:Low w e g) : High w (d+e) (f*g) :=
  OnSupp.mul hf hg fun _ _ hm hn => by rw [map_add]; exact add_lt_add_of_lt_of_le hm hn
lemma High.mul_right (hf:High w d f) (hw : ∀ i,0 ≤ w i) : High w d (f*g) := by
  rw [← add_zero d]
  exact hf.mul_low (Low.any hw)
lemma High.mul_left (hg:High w d g) (hw : ∀ i,0 ≤ w i) : High w d (f*g) := by
  rw [mul_comm]
  exact hg.mul_right hw
lemma Low.mul_right (hf:Low w d f) (hw : ∀ i,0 ≤ w i) : Low w d (f*g) := by
  rw [← add_zero d]
  exact hf.mul (Low.any hw)
lemma Deg.sub_weight (hf:Deg w d f) (hg:Low v e f) : Deg (w - v) (d - e) f := by
  intro m hm
  rw [weight_sub]
  exact sub_le_sub (hf m hm) (hg m hm)
lemma deg_one_nat_iff (n:ℕ) : Deg 1 n f ↔ f.totalDegree ≤ n := by
  simp only [Deg,OnSupp,weight_one,Nat.cast_le,totalDegree,Finset.sup_le_iff]
  rfl
lemma Deg.total (f:MvPolynomial σ R) : Deg 1 f.totalDegree f :=
  (deg_one_nat_iff _).mpr le_rfl
end OAI.ABC.Witt
namespace OAI.ABC
open OAI.ABC.Witt MvPolynomial
def HasCert {σ I Alt Row Col K:Type*} [Field K] {p s:ℕ} [Fact p.Prime]
    [Fintype Row] [DecidableEq Col]
    (z:I → σ → W p s K)
    (probe:I → Alt → Matrix Row Col K)
    (first:Alt) (target:I) (degree radius:ℝ) : Prop :=
  ∃ G:Matrix Col Row (WP σ s K),
    (∀ c r,Deg (wt p) degree (G c r)) ∧
    (∀ i ℓ c c',Jet (z i) radius
      ((G*(probe i first).map (C (σ := σ × Fin s))) c c')
      ((G*(probe i ℓ).map (C (σ := σ × Fin s))) c c')) ∧
    (∀ c c',Jet (z target) radius
      ((G*(probe target first).map (C (σ := σ × Fin s))) c c')
      ((1:Matrix Col Col (WP σ s K)) c c'))
end OAI.ABC
namespace OAI.ABC.Count
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} {R:Type*} [CommRing R]
def xWt (p:ℕ) (i:Fin 2 × Fin s) : ℝ :=
  if i.1 = 0 then wt p i else 0
def xBase [NeZero s] (i:Fin 2 × Fin s) : ℝ :=
  if i = (0,0) then 1 else 0
variable [Fact p.Prime]
def pull (c:Matrix (Fin 2) (Fin 2) (W p s R)) :
    WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval <| (c.map (W.map C)).mulVec wx
variable (p)
def powX (e:ℕ) : WP (Fin 2) s R →ₐ[R] WP (Fin 2) s R :=
  waeval (p := p) ![wx 0^e,wx 1]
def Strong [NeZero s] (ε D:ℝ) (f:WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4)*D) f ∧ ∀ e:ℕ,0 < e →
    Low xBase ((((e:ℝ) - 1)/2 - ε*e)*D) (powX p e f)
def AuxBound:Prop :=
  ∀ {p s T:ℕ} [Fact p.Prime] [NeZero s] {K:Type} [Field K] [CharP K p]
    {ι:Type} [Fintype ι] {ε D:ℝ},D = T*(p:ℝ)^(s-1) →
    12+8*(Fintype.card ι:ℝ) ≤ ε*Real.log s → 2 ≤ s → s^6 ≤ T →
    0 < ε → ε ≤ 1/100 →
    ∀ c:ι → Matrix (Fin 2) (Fin 2) (W p s K),
      ∃ f:WP (Fin 2) s K,f ≠ 0 ∧ Homog (wt p) D f ∧ ∀ i,Strong p ε D (pull (c i) f)
end OAI.ABC.Count
namespace OAI.ABC.Residual
open OAI.ABC.Witt MvPolynomial
inductive Var (ι:Type*)
  | factor (i:ι)
  | inc
  | other
variable {s:ℕ} {ι R:Type*}
namespace Var
def assign (g:ι → R) (inc other:R) : Var ι → R
  | .factor i => g i
  | .inc => inc
  | .other => other
def base [NeZero s] (i:ι) : Var ι × Fin s := (.factor i,0)
end Var
def incWt (p:ℕ) : Var ι × Fin s → ℝ :=
  scaledWt p (Var.assign 0 1 0)
variable (p:ℕ) [Fact p.Prime] [Fintype ι] [CommRing R]
def formal (e:ι → ℕ) (f:WP (Fin 2) s R) : WP (Var ι) s R :=
  waeval (p := p)
    ![(∏ i,wx (.factor i)^e i)+wx .inc,wx .other] f
def kept (r:ℝ) (e:ι → ℕ) (f:WP (Fin 2) s R) : WP (Var ι) s R :=
  keep (fun m => Finsupp.weight (incWt p) m ≤ r) (formal p e f)
def residual [NeZero s] (r:ℝ) (e b:ι → ℕ) (f:WP (Fin 2) s R) :
    WP (Var ι) s R :=
  divAxes (kept p r e f) Var.base b
end OAI.ABC.Residual
namespace OAI.ABC.Split
open OAI.ABC.Witt MvPolynomial
abbrev Mixed (σ:Type*) (s:ℕ) (K:Type*) [CommRing K] :=
  MvPolynomial σ (WP σ s K)
variable {p s:ℕ} {σ K:Type*} [CommRing K]
def ordinary:MvPolynomial σ K →+* Mixed σ s K := map C
def ordShift (x:σ → K) : Mixed σ s K →ₐ[WP σ s K] Mixed σ s K :=
  translate (C ∘ x)
def WittDeg (p:ℕ) (D:ℝ) (f:Mixed σ s K) : Prop :=
  ∀ m,Deg (wt p) D (f.coeff m)
def Rect [Fact p.Prime] (z:σ → W p s K) (d:ℝ) (J:ℕ)
    (f g:Mixed σ s K) : Prop :=
  ∀ m:σ →₀ ℕ,m.degree ≤ J → Jet z d (f.coeff m) (g.coeff m)
lemma coeff_ordinary (f:MvPolynomial σ K) (m:σ →₀ ℕ) :
    (ordinary f:Mixed σ s K).coeff m = C (f.coeff m) :=
  coeff_map ..
lemma ordinary_monomial (m:σ →₀ ℕ) (a:K) :
    (ordinary (monomial m a) : Mixed σ s K) = monomial m (C a) :=
  map_monomial ..
lemma ordinary_translate (f:MvPolynomial σ K) (x:σ → K) :
    (ordinary (translate x f) : Mixed σ s K) = ordShift x (ordinary f) :=
  map_translate ..
lemma totalDegree_ordinary (f:MvPolynomial σ K) :
    (ordinary f:Mixed σ s K).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset ..)
lemma ordShift_C (x:σ → K) (f:WP σ s K) :
    ordShift x (C f) = C f :=
  translate_C ..
lemma ordShift_X (x:σ → K) (i:σ) :
    ordShift x (X i:Mixed σ s K) = C (C (x i))+X i :=
  translate_X ..
end OAI.ABC.Split
namespace OAI.ABC.Witt
open MvPolynomial
variable {p s:ℕ} {σ τ R A B:Type*}
variable [CommRing R] [CommRing A] [CommRing B]
@[simp] lemma slot_wx (i:σ) (j:Fin s) :
    (wx (p := p) (R := R) i).slot j = X (i,j) := rfl
@[simp] lemma waeval_wx (f:WP σ s R) :
    waeval (p := p) wx f = f := aeval_X_left_apply f
section
variable [Algebra R A]
@[simp] lemma waeval_X (x:σ → W p s A) (i:σ × Fin s) :
    waeval (R := R) x (X i) = (x i.1).slot i.2 :=
  aeval_X ..
@[simp] lemma waeval_C (x:σ → W p s A) (a:R) :
    waeval x (C a) = algebraMap R A a :=
  aeval_C ..
lemma waeval_monomial (x:σ → W p s A) (m:σ × Fin s →₀ ℕ) (a:R) :
    waeval x (monomial m a) =
      algebraMap R A a*m.prod fun i k => (x i.1).slot i.2^k :=
  aeval_monomial ..
lemma waeval_congr {x y:σ → W p s A} (h : ∀ i,x i = y i) (f:WP σ s R) :
    waeval x f = waeval y f := by rw [funext h]
end
variable [Fact p.Prime]
@[simp] lemma waeval_zero [Algebra R A] (f:WP σ s R) :
    waeval (0:σ → W p s A) f = algebraMap R A (constantCoeff f) := by
  simp [waeval]
namespace W
@[simp] lemma base_map [NeZero s] {F:Type*} [FunLike F R A] [RingHomClass F R A]
    (f:F) (x:W p s R) :
    base (map f x) = f (base x) := rfl
@[simp] lemma map_teich {F:Type*} [FunLike F R A] [RingHomClass F R A]
    (f:F) (x:R) :
    map (p := p) (s := s) f (teich x) = teich (f x) := by
  apply W.ext; intro j; simp only [slot_map,slot_teich]; split
  · rfl
  · exact map_zero _
@[simp] lemma algHom_map_C [Algebra R A] (g:MvPolynomial τ R →ₐ[R] A)
    (x:W p s R) :
    map g (map C x) = map (algebraMap R A) x := by
  apply W.ext; intro j
  simp only [slot_map]
  exact g.commutes _
end W
@[simp] lemma map_waeval_wx [Algebra R A] (x:σ → W p s A) (i:σ) :
    W.map (waeval (R := R) x) (wx i) = x i := by apply W.ext; intro j; simp
lemma algHom_waeval [Algebra R A] [Algebra R B] (g:A →ₐ[R] B)
    (x:σ → W p s A) (f:WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) f :=
  comp_aeval_apply ..
lemma ringHom_waeval [Algebra R A] {S:Type*} [CommRing S] [Algebra S B]
    (g:A →+* B) (g₀:R →+* S)
    (hg : ∀ r,g (algebraMap R A r) = algebraMap S B (g₀ r))
    (x:σ → W p s A) (f:WP σ s R) :
    g (waeval x f) = waeval (fun i => W.map g (x i)) (map g₀ f) := by
  simp only [waeval,aeval_eq_eval₂Hom,map_eval₂Hom,W.slot_map,eval₂Hom_map_hom]
  rw [show g.comp (algebraMap R A) = (algebraMap S B).comp g₀ from RingHom.ext hg]
lemma map_waeval (g:R →+* A) (x:σ → W p s (MvPolynomial τ R)) (f:WP σ s R) :
    map g (waeval x f) = waeval (fun i => W.map (map g) (x i)) (map g f) :=
  ringHom_waeval (map g) g (by simp) x f
variable (p) in
lemma algHom_eq_waeval [Algebra R A] (g:WP σ s R →ₐ[R] A) (f:WP σ s R) :
    g f = waeval (fun i => W.map g (wx (p := p) i)) f := by
  rw [← algHom_waeval,waeval_wx]
@[simp] lemma shift_C (z:σ → W p s R) (a:R) :
    shift z (C a) = C a := waeval_C ..
lemma shift_X (z:σ → W p s R) (i:σ × Fin s) :
    shift z (X i) = (W.map C (z i.1)+wx i.1).slot i.2 := waeval_X ..
@[simp] lemma map_shift_wx (z:σ → W p s R) (i:σ) :
    W.map (shift z) (wx i) = W.map C (z i)+wx i := map_waeval_wx ..
@[simp] lemma shift_zero (f:WP σ s R) : shift (p := p) 0 f = f := by
  simp [shift]
lemma algHom_shift [Algebra R A] (g:WP σ s R →ₐ[R] A)
    (z:σ → W p s R) (f:WP σ s R) :
    g (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i)+W.map g (wx i)) f := by
  simp [shift,algHom_waeval]
lemma waeval_shift [Algebra R A] (x:σ → W p s A)
    (z:σ → W p s R) (f:WP σ s R) :
    waeval x (shift z f) =
      waeval (fun i => W.map (algebraMap R A) (z i)+x i) f := by
  simp [algHom_shift]
lemma waeval_shift_self (x z:σ → W p s R) (f:WP σ s R) :
    waeval x (shift z f) = waeval (z+x) f :=
  waeval_shift x z f
lemma shift_shift (y z:σ → W p s R) (f:WP σ s R) :
    shift y (shift z f) = shift (z+y) f := by
  rw [algHom_shift]
  conv_rhs => rw [shift]
  simp only [map_shift_wx,Pi.add_apply,map_add,add_assoc,algebraMap_eq]
@[simp] lemma shift_neg_shift (z:σ → W p s R) (f:WP σ s R) :
    shift (-z) (shift z f) = f := by rw [shift_shift,add_neg_cancel,shift_zero]
@[simp] lemma shift_shift_neg (z:σ → W p s R) (f:WP σ s R) :
    shift z (shift (-z) f) = f := by rw [shift_shift,neg_add_cancel,shift_zero]
@[simp] lemma constantCoeff_shift (z:σ → W p s R) (f:WP σ s R) :
    constantCoeff (shift z f) = waeval z f := by
  simpa using waeval_shift_self 0 z f
@[simp] lemma expandW_C (a:W p s R) :
    expandW (σ := σ) (C a) = W.map C a := eval₂Hom_C ..
@[simp] lemma expandW_X (i:σ) :
    expandW (p := p) (s := s) (R := R) (X i) = wx i := eval₂Hom_X' ..
lemma map_algHom_expandW [Algebra R A] (g:WP σ s R →ₐ[R] A)
    (f:MvPolynomial σ (W p s R)) :
    W.map g (expandW f) =
      eval₂Hom (W.map (algebraMap R A)) (fun i => W.map g (wx i)) f := by
  rw [expandW,map_eval₂Hom]
  rw [show (W.map g).comp (W.map C) = W.map (algebraMap R A)
        from RingHom.ext (W.algHom_map_C g)]
lemma map_waeval_expandW [Algebra R A] (x:σ → W p s A)
    (f:MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval₂Hom (W.map (algebraMap R A)) x f := by
  simp [map_algHom_expandW]
lemma map_waeval_expandW_self (x:σ → W p s R) (f:MvPolynomial σ (W p s R)) :
    W.map (waeval x) (expandW f) = eval x f := by
  rw [map_waeval_expandW]
  rw [show W.map (algebraMap R R) = RingHom.id (W p s R) from RingHom.ext fun _ => rfl]
  rfl
@[simp] lemma base_wx [NeZero s] (i:σ) :
    W.base (wx (p := p) (s := s) (R := R) i) = X (i,0) := rfl
end OAI.ABC.Witt
namespace OAI.ABC.Zero
open OAI.ABC.Witt Filter
def jump (a:ℕ) := (a+1)*a
def rise (b a:ℕ) := 2*(b+1)*jump^[b] a
def Projection:Prop :=
  ∀ (s:ℕ) [NeZero s] (σ:Type) [Fintype σ] (A:ℕ),
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime] {K:Type}
      [Field K] [CharP K p] [PerfectRing K p] (f:WP σ s K),
      f ≠ 0 → Deg (wt p) (A*(p:ℝ)^(s - 1)) f →
        ∃ g:MvPolynomial σ K,g ≠ 0 ∧
          g.totalDegree ≤ (rise (Fintype.card σ))^[s - 1] A ∧
          ∀ z:σ → W p s K,Low (wt p) ((p:ℝ)^(s - 1)) (shift z f) →
            MvPolynomial.eval (fun i => (z i).slot 0) g = 0
def BadBound:Prop :=
  ∀ (s:ℕ) [NeZero s] (A:ℕ),
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime] {K:Type}
      [Field K] [CharP K p] [PerfectRing K p] (f:WP Unit s K),
      f ≠ 0 → Deg (wt p) (A*(p:ℝ)^(s - 1)) f →
        ∃ S:Finset K,S.card ≤ (8*A)^(2^s) ∧
          ∀ z:Unit → W p s K,Low (wt p) ((p:ℝ)^(s - 1)) (shift z f) →
            (z ()).slot 0 ∈ S
end OAI.ABC.Zero
namespace OAI.ABC.Rational
open OAI.Transcendence.PolyAction MvPolynomial
variable {σ:Type} {E:ℕ}
def powIdx (x:Fin E) : ℕ := x.val+1
lemma powIdx_pos (x:Fin E) : 0 < powIdx x := Nat.succ_pos _
lemma powIdx_le (x:Fin E) : powIdx x ≤ E := x.isLt
structure Form (σ:Type) (E:ℕ) where
  g:Fin 3 → Fin E → MvPolynomial σ ℤ
  n:Fin 3 → Fin E → ℕ
  K:ℕ
  deg : ∀ ℓ x,(g ℓ x).totalDegree ≤ n ℓ x
  bound : ∀ ℓ, ∑ x,powIdx x*n ℓ x ≤ K
def quota (ε:ℝ) (T:ℕ) (x:Fin E) : ℕ :=
  ⌊T*(((powIdx x:ℝ) - 1)/2 - 2*ε*powIdx x)⌋₊
def quota' (ε:ℝ) (T J:ℕ) (x:Fin E) : ℕ :=
  quota ε T x - 2*J
namespace Form
variable (F:Form σ E) (ε:ℝ) (T J:ℕ)
def a (ℓ:Fin 3) : MvPolynomial σ ℤ :=
  ∏ x,F.g ℓ x^powIdx x
def k (ℓ:Fin 3) : ℕ :=
  ∑ x,powIdx x*F.n ℓ x
lemma k_le (ℓ:Fin 3) : F.k ℓ ≤ F.K := F.bound ℓ
def mu (ε:ℝ) (ℓ:Fin 3) : ℝ :=
  if ℓ = 0 then F.K - ((F.K:ℝ) - F.k 0)*(1/2 - ε)
  else F.K
def h (ε:ℝ) (T J:ℕ) (ℓ:Fin 3) : MvPolynomial σ ℤ :=
  ∏ x,F.g ℓ x^quota' ε T J x
def degH (ε:ℝ) (T J:ℕ) (ℓ:Fin 3) : ℕ :=
  ∑ x,quota' ε T J x*F.n ℓ x
def L (ε:ℝ) (T J:ℕ) (ℓ:Fin 3) : ℕ :=
  ⌈F.mu ε ℓ*T - F.degH ε T J ℓ⌉₊ + T
abbrev Row (ε:ℝ) (T J:ℕ) : Type := Σ ℓ:Fin 3,Mon σ (F.L ε T J ℓ)
def S (ε:ℝ) (T J:ℕ) (z:σ → ℤ) (ℓ:Fin 3) :
    Matrix (F.Row ε T J) (Mon σ J) ℤ :=
  .of fun r j =>
    if r.1 = ℓ then
      (MvPolynomial.translate z (F.h ε T J ℓ*monomial r.2.val 1)).coeff j.val
    else 0
lemma S_apply (z:σ → ℤ) (ℓ:Fin 3) (r:F.Row ε T J) (j:Mon σ J) :
    F.S ε T J z ℓ r j =
      if r.1 = ℓ then
        (MvPolynomial.translate z (F.h ε T J ℓ*monomial r.2.val 1)).coeff j.val
      else 0 := rfl
end Form
end OAI.ABC.Rational
section
variable {σ τ υ R S:Type*}
namespace OAI.ABC.Witt
open Finsupp in
lemma weight_sumElim {M:Type*} [AddCommMonoid M]
    (w:σ → M) (v:τ → M) (m:σ →₀ ℕ) (n:τ →₀ ℕ) :
    weight (Sum.elim w v) (m.sumElim n) = weight w m+weight v n := by
  rw [weight_apply,sum_sumElim]
  rfl
open MvPolynomial
variable [CommSemiring R] [CommSemiring S]
variable (m:σ →₀ ℕ) (n:τ →₀ ℕ) (f g:MvPolynomial (σ ⊕ τ) R)
lemma mem_support_coeffL :
    n ∈ (coeffL m f).support ↔ m.sumElim n ∈ f.support :=
  mem_support_coeff_sumAlgEquiv m n f
variable {m n f g}
lemma ext_coeffL (h : ∀ m,coeffL m f = coeffL m g) : f = g :=
  (sumAlgEquiv R σ τ).injective (MvPolynomial.ext _ _ h)
variable {w:σ → ℝ} {v:τ → ℝ} {d:ℝ}
lemma Deg.coeffL (hf:Deg (Sum.elim w v) d f) (m:σ →₀ ℕ) :
    Deg v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [le_sub_iff_add_le', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
lemma Low.coeffL (hf:Low (Sum.elim w v) d f) (m:σ →₀ ℕ) :
    Low v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [sub_le_iff_le_add', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
lemma Homog.coeffL (hf:Homog (Sum.elim w v) d f) (m:σ →₀ ℕ) :
    Homog v (d - Finsupp.weight w m) (coeffL m f) := by
  intro n hn
  rw [eq_sub_iff_add_eq', ← weight_sumElim]
  exact hf _ ((mem_support_coeffL ..).mp hn)
lemma hom_coeffL_coeff {F G:Type*}
    [FunLike F (MvPolynomial τ R) S] [RingHomClass F (MvPolynomial τ R) S]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial σ S)]
    {φ:F} {ψ:G}
    (hc : ∀ r,ψ (C r) = C (φ (C r)))
    (hl : ∀ i,ψ (X (Sum.inl i)) = X i)
    (hr : ∀ i,ψ (X (Sum.inr i)) = C (φ (X i))) :
    φ (coeffL m f) = (ψ f).coeff m := by
  suffices ψ f = map (φ:MvPolynomial τ R →+* S) (sumAlgEquiv R σ τ f) by
    rw [this,coeff_map]; rfl
  induction f using MvPolynomial.induction_on with
  | C r => rw [hc]; simp
  | add _ _ ih jh => rw [map_add,map_add,map_add,ih,jh]
  | mul_X _ i ih =>
    rw [map_mul,map_mul,map_mul,ih]
    cases i with
    | inl => rw [hl,sumAlgEquiv_X_inl,map_X]
    | inr => rw [hr,sumAlgEquiv_X_inr,map_C]; rfl
lemma hom_coeffL {F G:Type*}
    [FunLike F (MvPolynomial τ R) (MvPolynomial υ S)]
    [RingHomClass F (MvPolynomial τ R) (MvPolynomial υ S)]
    [FunLike G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    [RingHomClass G (MvPolynomial (σ ⊕ τ) R) (MvPolynomial (σ ⊕ υ) S)]
    {φ:F} {ψ:G}
    (hc : ∀ r,ψ (C r) = rename Sum.inr (φ (C r)))
    (hl : ∀ i,ψ (X (Sum.inl i)) = X (Sum.inl i))
    (hr : ∀ i,ψ (X (Sum.inr i)) = rename Sum.inr (φ (X i))) :
    φ (coeffL m f) = coeffL m (ψ f) := by
  refine hom_coeffL_coeff
    (ψ := (sumAlgEquiv S σ υ).toRingEquiv.toRingHom.comp
      (ψ:MvPolynomial (σ ⊕ τ) R →+* MvPolynomial (σ ⊕ υ) S)) ?_ ?_ ?_
  · intro r; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hc,sumAlgEquiv_rename_inr]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hl,sumAlgEquiv_X_inl]
  · intro i; change sumAlgEquiv _ _ _ (ψ _) = _; rw [hr,sumAlgEquiv_rename_inr]
variable [Algebra R S]
lemma algHom_coeffL (g:MvPolynomial τ R →ₐ[R] S)
    (m:σ →₀ ℕ) (f:MvPolynomial (σ ⊕ τ) R) :
    g (coeffL m f) = (aeval (Sum.elim X (fun i => C (g (X i)))) f).coeff m := by
  apply hom_coeffL_coeff
  · intro r
    have hc:g (C r) = algebraMap R S r := g.commutes r
    rw [aeval_C,MvPolynomial.algebraMap_apply,hc]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X]; rfl
lemma aeval_coeffL_coeff (x:τ → S)
    (m:σ →₀ ℕ) (f:MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) = (aeval (Sum.elim X (fun i => C (x i))) f).coeff m := by
  rw [algHom_coeffL]
  simp only [aeval_X]
lemma aeval_coeffL (x:τ → MvPolynomial υ S)
    (m:σ →₀ ℕ) (f:MvPolynomial (σ ⊕ τ) R) :
    aeval x (coeffL m f) =
      coeffL m (aeval (Sum.elim (X ∘ Sum.inl) (fun i => rename Sum.inr (x i))) f) := by
  apply hom_coeffL
  · intro r
    rw [aeval_C,aeval_C,MvPolynomial.algebraMap_apply,MvPolynomial.algebraMap_apply,rename_C]
  · intro; rw [aeval_X]; rfl
  · intro; rw [aeval_X,aeval_X]; rfl
end OAI.ABC.Witt
end
namespace OAI.ABC.Witt
open MvPolynomial
variable {σ τ R S K ι:Type*} [CommSemiring R] [CommSemiring S] [CommRing K]
variable {d e:ℝ} {w:σ → ℝ} {m:σ →₀ ℕ} {f g:MvPolynomial σ R}
variable {v:τ → ℝ}
variable {c:R →+* MvPolynomial τ S} {x:σ → MvPolynomial τ S} {j:σ → τ}
section
variable {F:Type*} [FunLike F (MvPolynomial σ R) (MvPolynomial τ S)]
  [RingHomClass F (MvPolynomial σ R) (MvPolynomial τ S)] {φ:F}
private lemma Deg.finsuppPow (m:σ →₀ ℕ)
    (hx : ∀ i,Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i^n)) := by
  rw [Finsupp.prod,map_prod]
  simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,map_pow]
  exact Deg.prod fun i _ => (hx i).pow _
lemma Deg.subst_of_coeff
    (hc : ∀ m ∈ f.support,Deg v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i,Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  rw [as_sum f,map_sum]
  refine Deg.sum fun m hm => ?_
  rw [monomial_eq,map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Deg.finsuppPow m hx)
lemma Deg.subst (hf:Deg w d f)
    (hc : ∀ r,Deg v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i,Deg v (w i) (φ (MvPolynomial.X i))) :
    Deg v d (φ f) := by
  refine Deg.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonneg.mpr (hf m hm))
private lemma Low.finsuppPow (m:σ →₀ ℕ)
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    Low v (Finsupp.weight w m) (φ (m.prod fun i n => MvPolynomial.X i^n)) := by
  rw [Finsupp.prod,map_prod]
  simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,map_pow]
  exact Low.prod fun i _ => (hx i).pow _
lemma Low.subst_of_coeff
    (hc : ∀ m ∈ f.support,Low v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  rw [as_sum f,map_sum]
  refine Low.sum fun m hm => ?_
  rw [monomial_eq,map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul (Low.finsuppPow m hx)
lemma Low.subst (hf:Low w d f)
    (hc : ∀ r,Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    Low v d (φ f) := by
  refine Low.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).mono (sub_nonpos.mpr (hf m hm))
lemma High.subst_of_coeff
    (hc : ∀ m ∈ f.support,High v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  rw [as_sum f,map_sum]
  refine High.sum fun m hm => ?_
  rw [monomial_eq,map_mul, ← sub_add_cancel d (Finsupp.weight w m)]
  exact (hc m hm).mul_low (Low.finsuppPow m hx)
lemma High.subst (hf:High w d f)
    (hc : ∀ r,Low v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i,Low v (w i) (φ (MvPolynomial.X i))) :
    High v d (φ f) := by
  refine High.subst_of_coeff (fun m hm => ?_) hx
  exact (hc _).high (sub_neg.mpr (hf m hm))
lemma Homog.subst_of_coeff
    (hc : ∀ m ∈ f.support,Homog v (d - Finsupp.weight w m) (φ (MvPolynomial.C (f.coeff m))))
    (hx : ∀ i,Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) :=
  Homog.of (Deg.subst_of_coeff (fun m hm => (hc m hm).deg) (fun i => (hx i).deg))
    (Low.subst_of_coeff (fun m hm => (hc m hm).low) (fun i => (hx i).low))
lemma Homog.subst (hf:Homog w d f)
    (hc : ∀ r,Homog v 0 (φ (MvPolynomial.C r)))
    (hx : ∀ i,Homog v (w i) (φ (MvPolynomial.X i))) :
    Homog v d (φ f) := by
  refine Homog.subst_of_coeff (fun m hm => ?_) hx
  rw [hf m hm,sub_self]
  exact hc _
end
lemma Deg.aeval [Algebra R S] (hf:Deg w d f) (hx : ∀ i,Deg v (w i) (x i)) :
    Deg v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C,MvPolynomial.algebraMap_apply]
    exact Deg.C le_rfl
  · simpa only [aeval_X]
lemma Deg.rename (hf:Deg w d f) (hj : ∀ i,v (j i) ≤ w i) :
    Deg v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Deg.C le_rfl
  · intro i; rw [rename_X]; exact Deg.X (hj i)
lemma Low.aeval [Algebra R S] (hf:Low w d f) (hx : ∀ i,Low v (w i) (x i)) :
    Low v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C,MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]
lemma Low.rename (hf:Low w d f) (hj : ∀ i,w i ≤ v (j i)) :
    Low v d (rename j f) := by
  apply hf.subst
  · intro r; rw [rename_C]; exact Low.C le_rfl
  · intro i; rw [rename_X]; exact Low.X (hj i)
lemma High.aeval [Algebra R S] (hf:High w d f) (hx : ∀ i,Low v (w i) (x i)) :
    High v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C,MvPolynomial.algebraMap_apply]
    exact Low.C le_rfl
  · simpa only [aeval_X]
lemma Homog.aeval [Algebra R S] (hf:Homog w d f) (hx : ∀ i,Homog v (w i) (x i)) :
    Homog v d (aeval x f) := by
  apply hf.subst
  · intro r
    rw [aeval_C,MvPolynomial.algebraMap_apply]
    exact Homog.C rfl
  · simpa only [aeval_X]
end OAI.ABC.Witt
namespace OAI.ABC.Count
open OAI.ABC.Witt OAI.ABC.Count.Tilt Finset
open Finsupp (weight)
abbrev Slot (s:ℕ) := Fin 2 × Fin s
abbrev Exps (s:ℕ) := Slot s →₀ ℕ
def box (s D:ℕ) : Exps s :=
  Finsupp.equivFunOnFinite.symm fun i => if i.2.val = 0 then 0 else s*D
def grid (p s D:ℕ) (L:ℝ) : Finset (Exps s) :=
  (Iic (box s D)).filter fun m => weight (energy p) m ≤ L
lemma box_apply {s D:ℕ} (i:Slot s) :
    box s D i = if i.2.val = 0 then 0 else s*D := rfl
structure Budget (p s D:ℕ) (ε K L M:ℝ) : Prop where
  big:100 ≤ ε*D
  cutoff:L ≤ s*(D:ℝ)
  slack:(1/2 - ε/8)*D ≤ M
  half:M ≤ D/2
  gain:0 < ∑ x ∈ grid p s D L,
    (ε*D*(D - weight (wt p) x) - K*(16*(weight (xWt p) x - M)^2))
def slots (s:ℕ) := univ.filter fun i:Fin s => 0 < i.val
def both (s:ℕ) : Finset (Slot s) := univ ×ˢ slots s
variable {s p D:ℕ} {ε R K:ℝ}
lemma slot_pos {j:Fin s} (hj:j ∈ slots s) : 0 < (j.val:ℝ) :=
  Nat.cast_pos.mpr (mem_filter.mp hj).2
lemma mem_both {i:Slot s} : i ∈ both s ↔ 0 < i.2.val := by
  simp [both,slots]
lemma support_box:(box s D).support ⊆ both s := by
  intro i hi
  rw [mem_both,Nat.pos_iff_ne_zero]
  intro he
  exact Finsupp.mem_support_iff.mp hi (by simp [box_apply,he])
lemma wt_one_le (hp:0 < p) (i:Slot s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr hp)
lemma wt_nonneg (i:Slot s) : 0 ≤ wt p i := by
  unfold wt
  positivity
lemma xWt_nonneg (i:Slot s) : 0 ≤ xWt p i :=
  ite_nonneg (wt_nonneg i) le_rfl
lemma energy_pos (hp:0 < p) (i:Slot s) (hi:i ∈ both s) : 0 < energy p i :=
  mul_pos (Nat.cast_pos.mpr (mem_both.mp hi)) (lt_of_lt_of_le zero_lt_one (wt_one_le hp i))
lemma weight_energy_le (x:Exps s) :
    weight (energy p) x ≤ s*weight (wt p) x := by
  simp only [Finsupp.weight_apply,Finsupp.sum,Finset.mul_sum,nsmul_eq_mul,energy]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (s:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.2.isLt.le) (wt_nonneg i)) (Nat.cast_nonneg _)
def H (s:ℕ) := ∑ j ∈ slots s,(j.val:ℝ)⁻¹
lemma sum_slots (s:ℕ) (f:ℕ → ℝ) :
    ∑ j ∈ slots s,f j.val = ∑ j ∈ Ioo 0 s,f j := by
  refine sum_bij' (fun j _ => j.val) (fun j hj => ⟨j,(mem_Ioo.mp hj).2⟩) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_Ioo.mpr ⟨(mem_filter.mp hj).2,j.isLt⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_Ioo.mp hj).1⟩
  all_goals intros; rfl
lemma log_le_H (hs:2 ≤ s) : Real.log s ≤ H s := by
  have h := log_add_one_le_harmonic (s-1)
  have hset:Icc 1 (s-1) = Ioo 0 s := by
    ext
    rw [mem_Icc,mem_Ioo]
    omega
  rw [harmonic_eq_sum_Icc,Nat.sub_add_cancel (by omega),hset] at h
  push_cast at h
  simpa only [H,sum_slots s (fun j => (j:ℝ)⁻¹)] using h
lemma squares_le (s:ℕ) : ∑ j ∈ slots s,((j.val:ℝ)^2)⁻¹ ≤ 2 := by
  rw [sum_slots s (fun j => ((j:ℝ)^2)⁻¹)]
  simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 s)
lemma center_X :
    center (both s) (energy p) (xWt p) R =
      ∑ j ∈ slots s,μ R (j.val*(p:ℝ)^j.val)*(p:ℝ)^j.val := by
  simp [center,both,sum_product,xWt,energy,wt]
lemma center_twice :
    center (both s) (energy p) (wt p) R = 2*center (both s) (energy p) (xWt p) R := by
  rw [center_X]
  simp [center,both,sum_product,energy,wt,two_mul]
lemma center_upper (hp:0 < p) (hR:0 < R) :
    center (both s) (energy p) (xWt p) R ≤ R*H s := by
  rw [center_X,H,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw:0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ R/(j.val*(p:ℝ)^j.val)*(p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (μ_le hR (mul_pos (slot_pos hj) hw)) hw.le
    _ = _ := by rw [← div_div,div_mul_cancel₀ _ hw.ne',div_eq_mul_inv]
lemma center_lower (hp:0 < p) (hR:0 < R) :
    R*H s ≤ center (both s) (energy p) (xWt p) R+s*(p:ℝ)^(s-1) := by
  rw [center_X,H,mul_sum]
  have hcard:((slots s).card:ℝ) ≤ s := by
    exact_mod_cast (card_le_univ (slots s)).trans_eq (Fintype.card_fin _)
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hcard (by positivity)))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hw:0 < (p:ℝ)^j.val := by positivity
  calc
    _ = R/(j.val*(p:ℝ)^j.val)*(p:ℝ)^j.val :=
      by rw [← div_div,div_mul_cancel₀ _ hw.ne',div_eq_mul_inv]
    _ ≤ (μ R (j.val*(p:ℝ)^j.val)+1)*(p:ℝ)^j.val :=
      mul_le_mul_of_nonneg_right (le_μ hR (mul_pos (slot_pos hj) hw)) hw.le
    _ ≤ _ := by
      rw [add_mul,one_mul]
      exact add_le_add le_rfl (pow_le_pow_right₀ (Nat.one_le_cast.mpr hp) (by omega))
lemma variance_upper (hp:0 < p) (hR:0 < R) :
    varianceProxy (both s) (energy p) (xWt p) R ≤ 6*R^2 := by
  rw [varianceProxy,both,sum_product,Fin.sum_univ_two]
  simp only [xWt,energy,wt,ite_true,Fin.isValue,one_ne_zero,ite_false,
    zero_pow (by decide:2 ≠ 0),mul_zero,sum_const_zero,add_zero]
  rw [show 6*R^2 = 3*R^2*2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (squares_le s) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hw:0 < (p:ℝ)^j.val := by positivity
  calc
    _ ≤ 3*(R/(j.val*(p:ℝ)^j.val))^2*((p:ℝ)^j.val)^2 :=
      mul_le_mul_of_nonneg_right (μ_var_le hR (mul_pos (slot_pos hj) hw)) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow, ← div_div,div_mul_cancel₀ _ hw.ne']; ring
lemma of_temperature {M:ℝ} (hp:0 < p) (hs:2 ≤ s) (hR:0 < R) (_hε:0 < ε) (hK:0 ≤ K)
    (hbig:100 ≤ ε*D)
    (hM:M = center (both s) (energy p) (xWt p) R)
    (hlo:(1/2 - ε/8)*D ≤ M)
    (hhi:M ≤ D/2)
    (hmargin:K*(16*varianceProxy (both s) (energy p) (xWt p) R)
      < ε*D*(D - 2*M)) :
    ∃ L,Budget p s D ε K L M := by
  let V := varianceProxy (both s) (energy p) (xWt p) R
  change K*(16*V) < _ at hmargin
  have hb (i:Slot s) (hi:i ∈ both s) (hp':0 < xWt p i) :
      center (both s) (energy p) (xWt p) R ≤ box s D i*xWt p i := by
    have hwi:1 ≤ xWt p i := by
      unfold xWt at *
      split
      · exact wt_one_le hp i
      · rename_i hne; simp [hne] at hp'
    rw [← hM,box_apply,if_neg (mem_both.mp hi).ne',Nat.cast_mul]
    have hs':(1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from by omega)
    calc
      M ≤ D := hhi.trans (half_le_self (by positivity))
      _ ≤ _ := (le_mul_of_one_le_left (by positivity) hs').trans
        (le_mul_of_one_le_right (by positivity) hwi)
  have hm := Tilt.mean (support_box (D:=D)) hR (energy_pos hp)
    (wt_nonneg (p:=p) (s:=s))
  rw [center_twice, ← hM] at hm
  have hv := Tilt.variance support_box hR (energy_pos hp) xWt_nonneg hb
  rw [← hM] at hv
  change ∑ x ∈ _,_*(_ - V) ≤ _ at hv
  let g (x:Exps s) :=
    ε*D*(D - weight (wt p) x) - K*(16*(weight (xWt p) x - M)^2)
  have hg:0 < ∑ x ∈ Iic (box s D),mass (energy p) R x*g x := by
    have herr := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity:0 ≤ ε*D) hm)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity:0 ≤ K*16) hv)
    apply lt_of_le_of_lt (neg_nonneg.mpr herr)
    rw [neg_lt_iff_pos_add]
    rw [mul_sum,mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_pos ?_ ⟨_,mem_Iic.mpr le_rfl⟩
    intro x hx
    have hmx:0 < mass (energy p) R x := Real.exp_pos _
    dsimp only [g]
    linear_combination mass (energy p) R x*hmargin
  obtain ⟨L,hL⟩ := Tilt.sublevel hR hg
  refine ⟨min L (s*(D:ℝ)),⟨hbig,min_le_right ..,hlo,hhi, ?_⟩⟩
  apply hL.trans_le
  change ∑ x ∈ grid p s D L,g x ≤ ∑ x ∈ grid p s D _,g x
  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(le_min_iff.mp (mem_filter.mp hx).2).1⟩
  · intro x hx hnot
    apply neg_nonneg.mpr
    have hdeg:D < weight (wt p) x := lt_of_not_ge fun hw => hnot (mem_filter.mpr
      ⟨(mem_filter.mp hx).1,le_min (mem_filter.mp hx).2 ((weight_energy_le x).trans
        (mul_le_mul_of_nonneg_left hw (by positivity)))⟩)
    exact sub_nonpos.mpr <| le_trans
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hdeg.le))
      (by positivity)
lemma exists_budget (hp:0 < p) (hs:2 ≤ s)
    (hε:0 < ε) (hε':ε ≤ 1/100) (hK:1 ≤ K)
    (hscale:120*K ≤ (ε*Real.log s)^2)
    (hD:s^2*p^(s-1) ≤ D) :
    ∃ L M,Budget p s D ε K L M := by
  have hs':1 < (s:ℝ) := by exact_mod_cast hs
  have hp':1 ≤ (p:ℝ) := Nat.one_le_cast.mpr hp
  have hK':0 < K := zero_lt_one.trans_le hK
  have hD':0 < (D:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hD)
  have hround:1000*(s*(p:ℝ)^(s-1)) ≤ ε*D := by
    have hmin:1000 ≤ ε*s := by
      have hl := Real.log_pos hs'
      have h := Real.quadratic_le_exp_of_nonneg hl.le
      rw [Real.exp_log (by positivity)] at h
      apply le_of_mul_le_mul_left _ hε
      linear_combination
        ε^2*h+ε^2*hl.le+sq_nonneg ε+hscale/2+60*hK+1000*hε'
    have hDr:(s:ℝ)^2*(p:ℝ)^(s-1) ≤ (D:ℝ) := by exact_mod_cast hD
    linear_combination (s*(p:ℝ)^(s-1))*hmin+ε*hDr
  have hbig:100 ≤ ε*D :=
    (le_trans (by norm_num:(100:ℝ) ≤ 1000)
      (le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hs'.le
        (one_le_pow₀ hp')))).trans hround
  have hH:0 < H s := (Real.log_pos hs').trans_le (log_le_H hs)
  let R := (1/2 - ε/10)*D/H s
  have hR:0 < R := div_pos (mul_pos (by linarith only [hε']) hD') hH
  have hRH:R*H s = (1/2 - ε/10)*D := div_mul_cancel₀ _ hH.ne'
  let M := center (both s) (energy p) (xWt p) R
  have hMu:M ≤ (1/2 - ε/10)*D := hRH ▸ center_upper hp hR
  have hεD := mul_pos hε hD'
  have hlo:(1/2 - ε/8)*D ≤ M := by
    have hl:(1/2 - ε/10)*D ≤ M+s*(p:ℝ)^(s-1) := hRH ▸ center_lower hp hR
    linear_combination hl+hround/1000+24*hεD.le/1000
  have hhi:M ≤ D/2 := by linear_combination hMu+hεD.le/10
  have hsmall:(ε*Real.log s)*R < ε*((D:ℝ)/2) := by
    calc
      _ ≤ ε*H s*R := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_le_H hs) hε.le) hR.le
      _ = ε*((1/2 - ε/10)*D) := by rw [mul_assoc,mul_comm _ R,hRH]
      _ < _ := mul_lt_mul_of_pos_left (by linear_combination hεD/10) hε
  have hmargin:K*(16*varianceProxy (both s) (energy p) (xWt p) R)
      < ε*D*(D - 2*M) := by
    calc
      _ ≤ K*(16*(6*R^2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (variance_upper hp hR) (by norm_num)) hK'.le
      _ < _ := by
        have := Real.log_pos hs'
        have hsquare := pow_lt_pow_left₀ hsmall (by positivity) (by decide:2 ≠ 0)
        linear_combination
          4*R^2*hscale/5+4*hsquare/5+2*(ε*D)*hMu
  obtain ⟨L,h⟩ := of_temperature hp hs hR hε hK'.le hbig rfl hlo hhi hmargin
  exact ⟨L,M,h⟩
end OAI.ABC.Count
namespace OAI.ABC.Vanishing
open OAI.ABC.Witt OAI.ABC.Count MvPolynomial Filter
def StabilityLemma:Prop :=
  ∀ {p s:ℕ} [Fact p.Prime] [NeZero s] {R σ:Type} [CommRing R] [CharP R p]
    {w:σ → ℝ},(∀ i,0 ≤ w i) →
    ∀ {e:ℕ},0 < e → e < p →
    ∀ {b:ℝ} {f:WP (Fin 2) s R},Low xBase b (powX p e f) →
    ∀ {G Z Δ Y:W p s (MvPolynomial σ R)},Low w 1 (W.base G) → WLow w (e*s) Δ →
    Low w b (waeval ![G^e*Z+Δ,Y] f)
section
variable {s:ℕ} [NeZero s] {R ι:Type*} [CommRing R]
def DirGood (p:ℕ) [Fact p.Prime] (ε D:ℝ) (f:WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε)*D) f ∧ ∀ e:ℕ,0 < e → e < p →
    Low xBase ((((e:ℝ) - 1)/2 - (3/2)*ε*e)*D) (powX p e f)
def TargetGood {p:ℕ} [Fact p.Prime] (ε D:ℝ)
    (c:ι → Matrix (Fin 2) (Fin 2) (W p s R)) (f:WP (Fin 2) s R) : Prop :=
  Deg (wt p) D f ∧ ∀ i,DirGood p ε D (pull (c i) f)
end
def zBad (s T₀:ℕ) : ℕ := (8*T₀)^(2^s)
def TargetLemma:Prop :=
  ∀ {s T₀:ℕ} [NeZero s] {ε:ℝ} {ι:Type} [Fintype ι],
    12+8*(Fintype.card ι:ℝ) ≤ ε*Real.log s → 2 ≤ s → s^6 ≤ T₀ →
    0 < ε → ε ≤ 1/100 → 2*(s:ℝ) ≤ ε*T₀ →
    ∀ᶠ p:ℕ in atTop,
      ∀ [Fact p.Prime] {K:Type} [Field K] [CharP K p] [PerfectRing K p]
        (c:ι → Matrix (Fin 2) (Fin 2) (W p s K)),
        (∀ i, ∃ d:Matrix (Fin 2) (Fin 2) (W p s K),c i*d = 1) →
        ∃ S:Finset K,S.card ≤ zBad s T₀ ∧
          ∀ x y:W p s K,y.slot 0 ≠ 0 → x.slot 0/y.slot 0 ∉ S →
          ∀ T:ℕ,T₀ ∣ T →
            ∃ f,TargetGood ε (T*(p:ℝ)^(s-1)) c f ∧ waeval ![x,y] f ≠ 0
end OAI.ABC.Vanishing
namespace OAI.ABC.Residual
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} {ι R:Type*} [CommRing R] [Fact p.Prime] [NeZero s] [Fintype ι]
lemma deg_residual {e:ι → ℕ} {f:WP (Fin 2) s R}
    {w:Var ι × Fin s → ℝ} {d:ℝ}
    (hf:Deg w d (formal p e f)) (r:ℝ) (b:ι → ℕ) :
    Deg w (d - ∑ i,b i*w (Var.base i)) (residual p r e b f) :=
  (hf.keep _).divAxes _ _
lemma deg_residual_scaled {e:ι → ℕ} {f:WP (Fin 2) s R}
    {g:ι → ℝ} {c c' y d:ℝ}
    (hf:Deg (scaledWt p (Var.assign g c y)) d (formal p e f))
    (hc:c ≤ c') (r:ℝ) (b:ι → ℕ) :
    Deg (scaledWt p (Var.assign g c' y)) (d+(c' - c)*r - ∑ i,b i*g i)
      (residual p r e b f) := by
  have hd:Deg (incWt p) r (kept p r e f) := onSupp_keep _ _
  have h:Deg (scaledWt p (Var.assign g c' y)) (d+(c' - c)*r) (kept p r e f) := by
    rw [show scaledWt p (s := s) (Var.assign g c' y) =
      scaledWt p (Var.assign g c y)+(c' - c) • incWt p by
        funext ⟨v,j⟩
        cases v <;> simp [incWt,scaledWt,Var.assign]
        ring]
    exact (hf.keep _).add_weight (hd.scaled (sub_nonneg.mpr hc))
  simpa [residual,scaledWt,Var.base,Var.assign,wt] using h.divAxes Var.base b
end OAI.ABC.Residual
namespace OAI.ABC.Split
open OAI.ABC.Witt MvPolynomial
variable {σ K:Type*} {s:ℕ} [CommRing K]
def disp (U:σ → WP σ s K) (k:σ →₀ ℕ) : Mixed σ s K :=
  k.prod fun i n => (C (U i) - X i)^n
lemma taylor (U:σ → WP σ s K) (Q:MvPolynomial σ K) :
    (C (aeval U Q) : Mixed σ s K) =
      ∑ k ∈ (hasseSeries Q).support,ordinary (hasse k Q)*disp U k := by
  let b:σ → Mixed σ s K := fun i => C (U i) - X i
  let f:K →+* Mixed σ s K := C.comp C
  have h:C.comp (aeval U).toRingHom = eval₂Hom f (X+b) := by
    ext:2 <;> simp [f,b]
  have h':eval₂Hom f X = ordinary := by
    ext:2 <;> simp [f,ordinary]
  change (C.comp (aeval U).toRingHom) Q = _
  rw [h,eval₂Hom_add_vars,h']
  rfl
lemma totalDegree_disp [Nontrivial K] (U:σ → WP σ s K) (k:σ →₀ ℕ) :
    (disp U k).totalDegree ≤ k.degree := by
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h:totalDegree (C (U i) - X i) ≤ 1 :=
    (totalDegree_sub ..).trans (by simp)
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ h).trans (Nat.mul_one _).le)
lemma totalDegree_hasse_quot [IsDomain K]
    {h r q:MvPolynomial σ K} {k:σ →₀ ℕ}
    (hk:k ∈ (hasseSeries (h*r)).support)
    (hq:hasse k (h*r) = h*q) :
    q.totalDegree+k.degree ≤ r.totalDegree := by
  have hn:hasse k (h*r) ≠ 0 := (mem_support_hasseSeries ..).mp hk
  have ha := degree_le_of_hasse_ne_zero hn
  have hb := totalDegree_hasse_le k (h*r)
  have hc := totalDegree_mul h r
  rw [hq] at hn hb
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at hb
  omega
lemma disp_induction (U:σ → WP σ s K)
    (r:ℝ) (P:ℝ → Mixed σ s K → Prop)
    (one:P 0 1) (atom : ∀ i,P r (C (U i) - X i))
    (mul : ∀ {x y f g},P x f → P y g → P (x+y) (f*g))
    (k:σ →₀ ℕ) :
    P (r*k.degree) (disp U k) := by
  unfold disp
  induction k using Finsupp.induction_linear with
  | zero => simpa using one
  | add k l hk hl =>
    rw [map_add,Nat.cast_add,mul_add,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)]
    exact mul hk hl
  | single i n =>
    rw [Finsupp.degree_single,Finsupp.prod_single_index (by simp)]
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one,pow_succ]
      exact mul ih (atom i)
end OAI.ABC.Split
namespace OAI.ABC.Count
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} [Fact p.Prime] {R A:Type*} [CommRing R] [CommRing A]
lemma waeval_pull [Algebra R A] (x:Fin 2 → W p s A) (c:Matrix (Fin 2) (Fin 2) (W p s R))
    (f:WP (Fin 2) s R) :
    waeval x (pull c f) = waeval ((c.map (W.map (algebraMap R A))).mulVec x) f := by
  rw [pull,algHom_waeval]
  apply waeval_congr
  intro i
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul,
    W.algHom_map_C,map_waeval_wx]
lemma waeval_powX [Algebra R A] (x:Fin 2 → W p s A) (e:ℕ) (f:WP (Fin 2) s R) :
    waeval x (powX p e f) = waeval ![x 0^e,x 1] f := by
  rw [powX,algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp,by simp⟩
@[simp] lemma powX_one (f:WP (Fin 2) s R) : powX p 1 f = f := by
  rw [powX,pow_one]
  have hx (x:Fin 2 → W p s (WP (Fin 2) s R)) : ![x 0,x 1] = x :=
    funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  rw [hx,waeval_wx]
end OAI.ABC.Count
namespace OAI.ABC.Witt.Jet
open MvPolynomial
variable {p s:ℕ} [Fact p.Prime] {σ R:Type*} [CommRing R]
variable {z:σ → W p s R} {d e:ℝ} {f g u v:WP σ s R}
lemma high (h:Jet z d f g) : High (wt p) d (shift z (f - g)) := h
@[simp] lemma refl (f:WP σ s R) : Jet z d f f := by
  simp [Jet]
lemma coeff (h:Jet z d f g) {m:σ × Fin s →₀ ℕ}
    (hm:Finsupp.weight (wt p) m ≤ d) :
    (shift z f).coeff m = (shift z g).coeff m := by
  simpa only [map_sub,coeff_sub,sub_eq_zero] using h.high.coeff_eq_zero hm
lemma iff_coeff :
    Jet z d f g ↔ ∀ m:σ × Fin s →₀ ℕ,Finsupp.weight (wt p) m ≤ d →
      (shift z f).coeff m = (shift z g).coeff m := by
  refine ⟨fun h _ => h.coeff,fun h m hm => lt_of_not_ge fun hw => ?_⟩
  exact mem_support_iff.mp hm (by rw [map_sub,coeff_sub,h m hw,sub_self])
lemma symm (h:Jet z d f g) : Jet z d g f :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).symm
lemma trans (h:Jet z d f g) (h':Jet z d g u) : Jet z d f u :=
  iff_coeff.mpr fun _ hm => (h.coeff hm).trans (h'.coeff hm)
lemma of_eq (h:f = g) : Jet z d f g := h ▸ refl _
lemma add (h:Jet z d f g) (h':Jet z d u v) :
    Jet z d (f+u) (g+v) := by
  rw [Jet,add_sub_add_comm,map_add]
  exact h.high.add h'.high
lemma neg (h:Jet z d f g) : Jet z d (-f) (-g) := by
  simpa only [Jet,neg_sub_neg] using h.symm
lemma sub (h:Jet z d f g) (h':Jet z d u v) :
    Jet z d (f - u) (g - v) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
lemma mul_left (h:Jet z d f g) (u:WP σ s R) :
    Jet z d (u*f) (u*g) := by
  rw [Jet, ← mul_sub,map_mul]
  exact h.high.mul_left fun i => pow_nonneg (Nat.cast_nonneg _) _
lemma mul_right (h:Jet z d f g) (u:WP σ s R) :
    Jet z d (f*u) (g*u) := by
  rw [mul_comm f,mul_comm g]
  exact h.mul_left u
lemma mul (h:Jet z d f g) (h':Jet z d u v) :
    Jet z d (f*u) (g*v) :=
  (h.mul_right u).trans (h'.mul_left g)
lemma sum {ι:Type*} {t:Finset ι} {a b:ι → WP σ s R}
    (h : ∀ i ∈ t,Jet z d (a i) (b i)) :
    Jet z d (∑ i ∈ t,a i) (∑ i ∈ t,b i) := by
  rw [Jet, ← Finset.sum_sub_distrib,map_sum]
  exact High.sum fun i hi => (h i hi).high
end OAI.ABC.Witt.Jet
namespace OAI.ABC.Witt
open MvPolynomial
variable {σ R A:Type*} [CommRing R] [CommRing A]
variable {p s:ℕ} [Fact p.Prime]
section
variable (p)
def invSupport (f:WP σ s R) : Finset (σ × Fin s →₀ ℕ) :=
  (sumAlgEquiv R _ _ (coadd p f)).support
variable {p} in
@[simp] lemma mem_invSupport_iff {m:σ × Fin s →₀ ℕ} {f:WP σ s R} :
    m ∈ invSupport p f ↔ invDeriv p m f ≠ 0 := mem_support_iff
lemma invDeriv_apply (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    invDeriv p m f = coeff m (sumAlgEquiv R _ _ (coadd p f)) := rfl
lemma invDeriv_mul [DecidableEq σ] (m:σ × Fin s →₀ ℕ) (f g:WP σ s R) :
    invDeriv p m (f*g) =
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal m,invDeriv p i.1 f*invDeriv p i.2 g := by
  rw [invDeriv_apply,map_mul,map_mul,coeff_mul_apply]; rfl
lemma coeff_invDeriv (m n:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    coeff m (invDeriv p n f) = coeff (n.sumElim m) (coadd p f) :=
  coeff_coeff_sumAlgEquiv n m _
lemma swap_coadd (f:WP σ s R) :
    rename Sum.swap (coadd p f) = coadd p f := by
  rw [coadd,algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add,add_comm]
  congr 1 <;> apply W.ext <;> intro j <;> simp
lemma coeff_invDeriv_comm (m n:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    coeff m (invDeriv p n f) = coeff n (invDeriv p m f) := by
  rw [invDeriv_apply,invDeriv_apply, ← coeff_coeff_commAlgEquiv,
    commAlgEquiv_sumAlgEquiv,swap_coadd]
lemma map_coadd (g:R →+* A) (f:WP σ s R) :
    map g (coadd p f) = coadd p (map g f) := by
  rw [coadd,coadd,map_waeval]
  apply waeval_congr
  intro i
  rw [map_add]
  congr 1 <;> apply W.ext <;> intro j <;> simp
lemma map_invDeriv (g:R →+* A) (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    map g (invDeriv p m f) = invDeriv p m (map g f) := by
  ext i
  rw [coeff_map_apply,coeff_invDeriv,coeff_invDeriv, ← map_coadd,coeff_map_apply]
lemma invDeriv_C [DecidableEq σ] (m:σ × Fin s →₀ ℕ) (r:R) :
    invDeriv p m (C r) = if 0 = m then C r else 0 := by
  simp [invDeriv_apply,coadd,coeff_C]
end
section Evaluation
variable [Algebra R A]
lemma aeval_coadd (x y:σ → W p s A) (f:WP σ s R) :
    aeval (Sum.elim (fun i => (y i.1).slot i.2) (fun i => (x i.1).slot i.2)) (coadd p f) =
      waeval (x+y) f := by
  rw [coadd,algHom_waeval]
  apply waeval_congr
  intro i
  rw [map_add,Pi.add_apply]
  congr 1 <;> apply W.ext <;> intro j <;> simp
lemma waeval_add (x y:σ → W p s A) (f:WP σ s R) :
    waeval (x+y) f =
      ∑ m ∈ invSupport p f,waeval x (invDeriv p m f)*waeval y (monomial m (1:R)) := by
  rw [← aeval_coadd,aeval_eq_eval₂Hom, ← eval₂Hom_sumAlgEquiv]
  simp only [waeval_monomial,map_one,one_mul]
  exact eval₂_eq ..
lemma waeval_add_of_subset (x y:σ → W p s A) (f:WP σ s R)
    {t:Finset (σ × Fin s →₀ ℕ)} (h:invSupport p f ⊆ t) :
    waeval (x+y) f =
      ∑ m ∈ t,waeval x (invDeriv p m f)*waeval y (monomial m (1:R)) := by
  rw [waeval_add]
  refine Finset.sum_subset h fun m _ hm => ?_
  simp only [mem_invSupport_iff,not_not] at hm
  rw [hm,map_zero,zero_mul]
lemma waeval_invDeriv_self (x:σ → W p s R) (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    waeval x (invDeriv p m f) = coeff m (shift x f) := by
  classical
  have h (g:WP σ s R) :
      waeval (fun i => W.map (C (σ := σ × Fin s)) (x i)) g = C (waeval x g) :=
    (algHom_waeval (Algebra.ofId ..) x g).symm
  rw [shift,show (fun i => W.map C (x i)+wx i) = (fun i => W.map C (x i))+wx
    from funext fun i => by rw [Pi.add_apply]]
  rw [waeval_add_of_subset _ _ _ (Finset.subset_insert m _),coeff_sum_apply]
  simp [h]
lemma waeval_invDeriv (x:σ → W p s A) (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    waeval x (invDeriv p m f) =
      coeff m (waeval (fun i => W.map C (x i)+wx i) f) := by
  have h := waeval_invDeriv_self x m (map (algebraMap R A) f)
  rwa [← map_invDeriv,waeval,aeval_map_algebraMap,shift,
    waeval,aeval_map_algebraMap] at h
lemma algHom_invDeriv (p:ℕ) [Fact p.Prime] (g:WP σ s R →ₐ[R] A)
    (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    g (invDeriv p m f) =
      coeff m (waeval (p := p) (fun i => W.map C (W.map g (wx i))+wx i) f) := by
  rw [algHom_eq_waeval p,waeval_invDeriv]
end Evaluation
variable (p)
@[simp] lemma constantCoeff_invDeriv (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    constantCoeff (invDeriv p m f) = coeff m f := by
  simpa using waeval_invDeriv_self (p := p) 0 m f
@[simp] lemma invDeriv_zero (f:WP σ s R) : invDeriv p 0 f = f := by
  ext i
  exact (coeff_invDeriv_comm p i 0 f).trans (constantCoeff_invDeriv p i f)
variable {p} in
lemma shift_invDeriv (z:σ → W p s R) (m:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    shift z (invDeriv p m f) = invDeriv p m (shift z f) := by
  rw [← waeval_wx (p := p) (invDeriv _ _ (shift z f)),waeval_invDeriv,waeval_shift,
    algHom_invDeriv]
  simp only [map_shift_wx,map_add,add_assoc]
  rfl
lemma invDeriv_comm (m n:σ × Fin s →₀ ℕ) (f:WP σ s R) :
    invDeriv p m (invDeriv p n f) = invDeriv p n (invDeriv p m f) := by
  let A := WP σ s R
  have h:waeval (wx (R := R) (p := p)) (invDeriv p m (invDeriv p n (map (algebraMap R A) f))) =
      waeval (wx (R := R) (p := p)) (invDeriv p n (invDeriv p m (map (algebraMap R A) f))) := by
    rw [waeval_invDeriv_self,waeval_invDeriv_self,shift_invDeriv,shift_invDeriv,
      coeff_invDeriv_comm]
  simpa only [← map_invDeriv,waeval,aeval_map_algebraMap,slot_wx,Prod.mk.eta,
    aeval_X_left_apply] using h
end OAI.ABC.Witt
namespace OAI.ABC.Rational
open MvPolynomial OAI.ABC.Witt
def evalU (p s:ℕ) [NeZero s] {σ:Type} :
    MvPolynomial σ ℤ →+* WP σ s (ZMod p) :=
  eval₂Hom (Int.castRingHom _) fun j => X (j,0)^(p^(s - 1))
def HasResidual (p s:ℕ) [Fact p.Prime] [NeZero s] {σ ι:Type} {E:ℕ}
    (F:Form σ E) (ε ρ:ℝ) (T:ℕ) (z:ι → σ → ℤ) (iStar:ι) : Prop :=
  let P := (p:ℝ)^(s - 1)
  let zw (i:ι) (j:σ) : W p s (ZMod p) := z i j
  ∃ Φ:WP σ s (ZMod p),waeval (zw iStar) Φ ≠ 0 ∧
    ∀ ℓ:Fin 3, ∃ R:WP σ s (ZMod p),
      Deg (wt p) ((F.mu ε ℓ*T - ∑ e,(quota ε T e:ℝ)*F.n ℓ e)*P) R ∧
      Deg (energy p) (((s:ℝ) - 1)*(T*P)) R ∧
      ∀ i,Jet (zw i) (ρ*(T*P))
        Φ ((∏ e,evalU p s (F.g ℓ e)^quota ε T e)*R)
end OAI.ABC.Rational
namespace OAI.ABC.Residual
open MvPolynomial OAI.ABC.Witt
variable {p s:ℕ} {ι R:Type*} [CommRing R] [Fact p.Prime]
lemma high_formal_sub_kept [Fintype ι] (r:ℝ)
    (e:ι → ℕ) (f:WP (Fin 2) s R) :
    High (incWt p) r (formal p e f - kept p r e f) :=
  fun m hm => lt_of_not_ge (onSupp_sub_keep _ _ m hm)
lemma waeval_formal [Fintype ι] {A:Type*} [CommRing A] [Algebra R A]
    (e:ι → ℕ) (f:WP (Fin 2) s R) (g:ι → W p s A) (Δ y:W p s A) :
    waeval (Var.assign g Δ y) (formal p e f) =
      waeval ![(∏ i,g i^e i)+Δ,y] f := by
  rw [formal,algHom_waeval]
  apply waeval_congr
  exact Fin.forall_fin_two.mpr ⟨by simp [Var.assign],by simp [Var.assign]⟩
variable [Fintype ι] {σ:Type*}
lemma jet_substitute [NeZero s]
    {e b:ι → ℕ} {f:WP (Fin 2) s R} {r:ℝ}
    (hextract:(∏ i,X (Var.base i)^b i)*residual p r e b f = kept p r e f)
    {z:σ → W p s R}
    (g:ι → W p s (WP σ s R)) (Δ y:W p s (WP σ s R))
    (hΔ:WLow (wt p) 1 (W.map (shift z) Δ)) :
    Jet z r (waeval ![(∏ i,g i^e i)+Δ,y] f)
      ((∏ i,W.base (g i)^b i) *
       waeval (Var.assign g Δ y) (residual p r e b f)) := by
  have eq:(∏ i,W.base (g i)^b i) *
      waeval (Var.assign g Δ y) (residual p r e b f) =
      waeval (Var.assign g Δ y) (kept p r e f) := by
    simp [← hextract,Var.base,Var.assign,W.base_apply]
  rw [eq, ← waeval_formal,Jet, ← map_sub,algHom_waeval]
  apply (high_formal_sub_kept r e f).aeval
  have hw (i:σ × Fin s) : 0 ≤ wt p i := by unfold wt; positivity
  rintro ⟨v,j⟩
  cases v
  · simp [incWt,scaledWt,Var.assign]
    exact Low.any hw
  · exact hΔ j
  · simp [incWt,scaledWt,Var.assign]
    exact Low.any hw
end OAI.ABC.Residual
namespace OAI.ABC.Witt
open MvPolynomial
variable {σ ι R:Type*} [CommRing R] {p s:ℕ}
variable {w:σ → ℝ} {f:MvPolynomial σ R} {d:ℝ}
section
variable [Fintype ι] [DecidableEq ι] {M:Matrix ι ι (MvPolynomial σ R)} {c:ι → ℝ}
lemma Deg.det (h : ∀ i j,Deg w (c j) (M i j)) : Deg w (∑ j,c j) M.det := by
  rw [Matrix.det_apply]
  exact Deg.sum fun _ _ => (Deg.prod (fun _ _ => h _ _)).smul _
lemma Low.det (h : ∀ i j,Low w (c j) (M i j)) : Low w (∑ j,c j) M.det := by
  rw [Matrix.det_apply]
  exact Low.sum fun _ _ => (Low.prod (fun _ _ => h _ _)).smul _
lemma Low.det_col (hw : ∀ i,0 ≤ w i) (j:ι) (h : ∀ i,Low w d (M i j)) :
    Low w d M.det := by
  rw [show d = ∑ k:ι,if k = j then d else 0 by simp]
  apply Low.det
  intro i k
  split
  · subst k; exact h i
  · exact Low.any hw
end
section
variable [Fact p.Prime] [CharP R p] [IsDomain R]
lemma smul_mem_support_frobenius {m:σ →₀ ℕ} :
    p • m ∈ (f^p).support ↔ m ∈ f.support := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  rw [← map_frobenius_expand,mem_support_iff,coeff_map,
    coeff_expand_smul _ hp,frobenius_def,pow_ne_zero_iff hp,mem_support_iff]
lemma Deg.of_frobenius (hf:Deg w (p*d) (f^p)) : Deg w d f := by
  intro m hm
  have hp:0 < (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul,nsmul_eq_mul,mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)
lemma Low.of_frobenius (hf:Low w (p*d) (f^p)) : Low w d f := by
  intro m hm
  have hp:0 < (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  simpa only [map_nsmul,nsmul_eq_mul,mul_le_mul_iff_right₀ hp]
    using hf _ (smul_mem_support_frobenius.mpr hm)
end
lemma Deg.le_of_mem_vars (hw : ∀ i,0 ≤ w i) (hf:Deg w d f)
    {i:σ} (hi:i ∈ f.vars) : w i ≤ d := by
  obtain ⟨m,hm,hmi⟩ := (mem_vars_iff_mem_support _).mp hi
  rw [← one_smul ℕ (w i)]
  exact le_trans (nsmul_le_nsmul_left (hw i)
    (show 1 ≤ m i from Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)))
    ((Witt.nsmul_le_weight hw m i).trans (hf m hm))
lemma Deg.exists_base [NeZero s] [Fact p.Prime] {f:WP σ s R}
    (hf:Deg (wt p) d f) (hd:d < p) :
    ∃ g:MvPolynomial σ R,MvPolynomial.rename (fun i => (i,0)) g = f ∧ Deg 1 d g := by
  have hp:1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have he (i:σ × Fin s) : 1 ≤ wt p i := one_le_pow₀ hp
  obtain ⟨g,rfl⟩ := exists_rename_eq_of_vars_subset_range f (fun i => (i,0))
    (fun _ _ h => congr_arg Prod.fst h) (by
      rintro ⟨i,k⟩ hik
      by_cases hk:k = 0
      · exact ⟨i,by rw [hk]⟩
      · have h:1 ≤ k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
        have le := hf.le_of_mem_vars (fun j => zero_le_one.trans (he j)) hik
        exact ((le.trans_lt hd).not_ge
          ((pow_one _).symm.le.trans (pow_le_pow_right₀ hp h))).elim)
  refine ⟨g,rfl, ?_⟩
  have h := hf.rename (v := 1) (j := Prod.fst) he
  rw [rename_rename,show Prod.fst ∘ (fun i => (i,(0:Fin s))) = id from rfl,rename_id] at h
  exact h
end OAI.ABC.Witt
namespace OAI.ABC.Witt
open MvPolynomial
variable {p s:ℕ} {σ τ R ι:Type*} [CommRing R]
variable {w:τ → ℝ} {d e:ℝ}
variable {x y:W p s (MvPolynomial τ R)}
section
open AddMonoidAlgebra
private lemma single_rees (f:MvPolynomial τ R) :
    (∀ a,Deg w a ((single d f).coeff a)) ↔ Deg w d f := by
  simp only [coeff_single]
  constructor
  · intro h; simpa using h d
  · intro h a
    rw [Finsupp.single_apply]
    split
    · subst a; exact h
    · exact Deg.zero
private def rees (w:τ → ℝ) :
    Subring (AddMonoidAlgebra (MvPolynomial τ R) ℝ) where
  carrier := {F | ∀ a,Deg w a (F.coeff a)}
  zero_mem' := fun _ => Deg.zero
  one_mem' := (single_rees (d := 0) 1).mpr (Deg.one le_rfl)
  add_mem' hx hy a := (hx a).add (hy a)
  neg_mem' hx a := (hx a).neg
  mul_mem' hx hy a := by
    rw [coeff_mul_apply_left]
    unfold Finsupp.sum
    refine Deg.sum fun b _ => ?_
    simpa using (hx b).mul (hy (-b+a))
variable [Fact p.Prime]
private lemma mem_witt_subring {A:Type*} [CommRing A] (S:Subring A) (z:W p s A) :
    z ∈ (W.map S.subtype).range ↔ ∀ j,z.slot j ∈ S := by
  constructor
  · rintro ⟨x,rfl⟩ j; exact (x.slot j).property
  · intro h
    exact ⟨.mk fun j => ⟨z.slot j,h j⟩,rfl⟩
private lemma wdeg_iff_rees:WDeg w d x ↔
    W.teich (single d (1:MvPolynomial τ R))*W.map (singleZeroRingHom (M := ℝ)) x ∈
      (W.map (p := p) (s := s) (rees (R := R) w).subtype).range := by
  rw [mem_witt_subring]
  refine forall_congr' fun j => ?_
  rw [W.slot_teich_mul,single_pow,one_pow,W.slot_map]
  change _ ↔ single _ 1*single 0 _ ∈ _
  rw [single_mul_single,add_zero,one_mul,nsmul_eq_mul,Nat.cast_pow,mul_comm _ d]
  exact (single_rees _).symm
lemma WDeg.add (hx:WDeg w d x) (hy:WDeg w d y) :
    WDeg w d (x+y) := by
  simp only [wdeg_iff_rees] at *
  rw [map_add,mul_add]
  exact add_mem hx hy
lemma WDeg.neg (hx:WDeg w d x) : WDeg w d (-x) := by
  simp only [wdeg_iff_rees] at *
  rw [map_neg,mul_neg _ (W.map (singleZeroRingHom (M := ℝ)) x)]
  exact neg_mem hx
lemma WDeg.mul (hx:WDeg w d x) (hy:WDeg w e y) :
    WDeg w (d+e) (x*y) := by
  simp only [wdeg_iff_rees] at *
  have h:single (d+e) (1:MvPolynomial τ R) = single d 1*single e 1 := by
    rw [single_mul_single,one_mul]
  rw [map_mul,h,map_mul,mul_mul_mul_comm]
  exact mul_mem hx hy
end
lemma wlow_iff_wdeg_neg:WLow w d x ↔ WDeg (-w) (-d) x := by
  simp only [WLow,Low,WDeg,Deg,OnSupp,weight_neg,neg_mul,neg_le_neg_iff]
lemma WHomog.deg (hx:WHomog w d x) : WDeg w d x := fun j => (hx j).deg
lemma WHomog.low (hx:WHomog w d x) : WLow w d x := fun j => (hx j).low
lemma WHomog.of (hx:WDeg w d x) (hl:WLow w d x) : WHomog w d x :=
  fun j => .of (hx j) (hl j)
lemma WDeg.mono (hx:WDeg w d x) (h:d ≤ e) : WDeg w e x :=
  fun j => (hx j).mono (mul_le_mul_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg _) _))
lemma WLow.any (hw : ∀ i,0 ≤ w i) : WLow w 0 x := by
  intro j
  rw [zero_mul]
  exact Low.any hw
section
variable [Fact p.Prime]
lemma WLow.add (hx:WLow w d x) (hy:WLow w d y) : WLow w d (x+y) := by
  simp only [wlow_iff_wdeg_neg] at *
  exact hx.add hy
lemma WLow.mul (hx:WLow w d x) (hy:WLow w e y) : WLow w (d+e) (x*y) := by
  simp only [wlow_iff_wdeg_neg] at *
  rw [neg_add]
  exact hx.mul hy
lemma WHomog.add (hx:WHomog w d x) (hy:WHomog w d y) : WHomog w d (x+y) :=
  .of (hx.deg.add hy.deg) (hx.low.add hy.low)
lemma WHomog.mul (hx:WHomog w d x) (hy:WHomog w e y) : WHomog w (d+e) (x*y) :=
  .of (hx.deg.mul hy.deg) (hx.low.mul hy.low)
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}
private lemma prod_aux {M:Type*} [CommMonoid M] {f:ι → M} {c:ι → ℝ}
    {B:ℝ → M → Prop} (hmul : ∀ {x y d e},B d x → B e y → B (d+e) (x*y))
    (hone:B 0 1) (h : ∀ i ∈ t,B (c i) (f i)) :
    B (∑ i ∈ t,c i) (∏ i ∈ t,f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hone
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact hmul (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
@[simp] lemma WDeg.zero:WDeg w d (0:W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Deg.zero
lemma WDeg.sum (h : ∀ i ∈ t,WDeg w d (z i)) : WDeg w d (∑ i ∈ t,z i) :=
  Finset.sum_induction _ _ (fun _ _ => WDeg.add) WDeg.zero h
lemma WDeg.map_C {x:W p s R} : WDeg w 0 (W.map C x) := by
  intro j; rw [zero_mul,W.slot_map]; exact Deg.C le_rfl
lemma WDeg.one:WDeg w 0 (1:W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WDeg.map_C
lemma WDeg.prod {c:ι → ℝ} (h : ∀ i ∈ t,WDeg w (c i) (z i)) :
    WDeg w (∑ i ∈ t,c i) (∏ i ∈ t,z i) :=
  prod_aux WDeg.mul WDeg.one h
lemma WDeg.pow (hx:WDeg w d x) (n:ℕ) : WDeg w (n*d) (x^n) := by
  simpa using WDeg.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
@[simp] lemma WLow.zero:WLow w d (0:W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Low.zero
lemma WLow.sum (h : ∀ i ∈ t,WLow w d (z i)) : WLow w d (∑ i ∈ t,z i) :=
  Finset.sum_induction _ _ (fun _ _ => WLow.add) WLow.zero h
lemma WLow.map_C {x:W p s R} : WLow w 0 (W.map C x) := by
  intro j; rw [zero_mul,W.slot_map]; exact Low.C le_rfl
lemma WLow.one:WLow w 0 (1:W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WLow.map_C
lemma WLow.prod {c:ι → ℝ} (h : ∀ i ∈ t,WLow w (c i) (z i)) :
    WLow w (∑ i ∈ t,c i) (∏ i ∈ t,z i) :=
  prod_aux WLow.mul WLow.one h
lemma WLow.pow (hx:WLow w d x) (n:ℕ) : WLow w (n*d) (x^n) := by
  simpa using WLow.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
@[simp] lemma WHomog.zero:WHomog w d (0:W p s (MvPolynomial τ R)) := by
  intro j; rw [W.slot_zero]; exact Homog.zero
lemma WHomog.sum (h : ∀ i ∈ t,WHomog w d (z i)) : WHomog w d (∑ i ∈ t,z i) :=
  Finset.sum_induction _ _ (fun _ _ => WHomog.add) WHomog.zero h
lemma WHomog.map_C {x:W p s R} : WHomog w 0 (W.map C x) := by
  intro j; rw [zero_mul,W.slot_map]; exact Homog.C rfl
lemma WHomog.one:WHomog w 0 (1:W p s (MvPolynomial τ R)) := by
  rw [← map_one (W.map (C (σ := τ) (R := R)))]
  exact WHomog.map_C
lemma WHomog.prod {c:ι → ℝ} (h : ∀ i ∈ t,WHomog w (c i) (z i)) :
    WHomog w (∑ i ∈ t,c i) (∏ i ∈ t,z i) :=
  prod_aux WHomog.mul WHomog.one h
lemma WHomog.pow (hx:WHomog w d x) (n:ℕ) : WHomog w (n*d) (x^n) := by
  simpa using WHomog.prod (t := Finset.range n) (c := fun _ => d) (z := fun _ => x) (fun _ _ => hx)
lemma WDeg.teich {f:MvPolynomial τ R} (hf:Deg w d f) :
    WDeg w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Deg.zero
end
section
variable [Fact p.Prime]
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}
lemma WLow.teich {f:MvPolynomial τ R} (hf:Low w d f) :
    WLow w d (W.teich (p := p) (s := s) f) := by
  intro j; rw [W.slot_teich]
  split
  next h => simpa [h] using hf
  · exact Low.zero
end
section
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}
lemma WLow.scaled (hx:WLow w d x) {c:ℝ} (hc:0 ≤ c) :
    WLow (c • w) (c*d) x := by
  intro j; rw [mul_assoc]; exact (hx j).scaled hc
end
end OAI.ABC.Witt
namespace OAI.ABC.Count
open OAI.ABC.Witt Finset
open Finsupp (weight single)
variable {s p:ℕ}
def powWt (p e:ℕ) (i:Slot s) : ℝ := if i.1 = 0 then wt p i else e*wt p i
def target (ε D:ℝ) := (1/2 - ε/4)*D
def charge (ε D:ℝ) (e:ℕ) := (((e:ℝ) - 1)/2 - ε*e)*D
def Input (p:ℕ) (D L:ℝ) (m:Exps s) : Prop :=
  weight (wt p) m = D ∧ weight (energy p) m ≤ L
structure Violation [NeZero s] (p:ℕ) (ε D L:ℝ) (e:ℕ) (m:Exps s) : Prop where
  pos:0 < e
  exactWeight:weight (powWt p e) m = e*D
  energy_le:weight (energy p) m ≤ L
  issue :
    if e = 1 then weight (xWt p) m < target ε D
    else e*target ε D ≤ weight (xWt p) m ∧ (m (0,0) : ℝ) < charge ε D e
variable [NeZero s]
def tailPart (m:Exps s) := m.filter fun i => i.2 ≠ 0
def extendTerm (x:Exps s) (i j:ℕ) : Exps s :=
  x+single (0,0) i+single (1,0) j
lemma reconstruct (m:Exps s) : extendTerm (tailPart m) (m (0,0)) (m (1,0)) = m := by
  ext ⟨i,j⟩
  by_cases hj:j = 0
  · subst j
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
      simp [extendTerm,tailPart]
  simp [extendTerm,tailPart,hj]
lemma extend_energy (x:Exps s) (i j:ℕ) :
    weight (energy p) (extendTerm x i j) = weight (energy p) x := by
  simp [extendTerm,Finsupp.weight_single,energy]
lemma weight_x (m:Exps s) :
    weight (xWt p) m = weight (xWt p) (tailPart m)+(m (0,0):ℝ) := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm,Finsupp.weight_single,xWt,wt]
lemma weight_pow (m:Exps s) (e:ℕ) :
    weight (powWt p e) m =
      weight (powWt p e) (tailPart m)+m (0,0)+(m (1,0):ℝ)*e := by
  nth_rw 1 [← reconstruct m]
  simp [extendTerm,Finsupp.weight_single,powWt,wt]
variable {D:ℕ} {L ε M K:ℝ}
lemma no_base {x:Exps s} (hx:x ∈ grid p s D L) (i:Fin 2) : x (i,0) = 0 := by
  have hxbox := mem_Iic.mp (mem_filter.mp hx).1
  simpa [box_apply] using hxbox (i,0)
lemma recover {x:Exps s} (hx:x ∈ grid p s D L) (i j:ℕ) :
    tailPart (extendTerm x i j) = x ∧ extendTerm x i j (0,0) = i := by
  constructor
  · ext ⟨a,b⟩
    by_cases hb:b = 0
    · subst b; simp [tailPart,no_base hx]
    simp [tailPart,extendTerm,hb]
  · simp [extendTerm,no_base hx]
lemma tail_in_grid (hp:0 < p) (hb:Budget p s D ε K L M) {m:Exps s}
    (hm:weight (energy p) m ≤ L) :
    tailPart m ∈ grid p s D L := by
  have he:weight (energy p) (tailPart m) ≤ L := by
    rwa [← extend_energy (tailPart m) (m (0,0)) (m (1,0)),reconstruct]
  refine mem_filter.mpr ⟨mem_Iic.mpr (fun i => ?_),he⟩
  rw [box_apply]
  split
  · rename_i hi
    have hi':i.2 = 0 := by simpa using hi
    simp [tailPart,hi']
  · rename_i hi
    suffices ((tailPart m) i:ℝ) ≤ s*D by exact_mod_cast this
    have hlow:1 ≤ energy p i := one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi))
      (one_le_pow₀ (Nat.one_le_cast.mpr hp))
    have hcoord:((tailPart m) i:ℝ)*energy p i ≤ weight (energy p) (tailPart m) := by
      rw [Finsupp.weight_apply,Finsupp.sum_fintype]
      · simp only [nsmul_eq_mul]
        apply single_le_sum _ (mem_univ i)
        intro j _
        unfold energy wt
        positivity
      · simp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hlow).trans
      (hcoord.trans (he.trans hb.cutoff))
lemma inputs (p s D:ℕ) [NeZero s] (L:ℝ) :
    ∃ U:Finset (Exps s),
      (∀ m ∈ U,Input p D L m) ∧
      (∑ x ∈ grid p s D L,((D:ℝ) - weight (wt p) x)) ≤ U.card := by
  let d (x:Exps s) := weight (fun i:Slot s => p^i.2.val) x
  have hd (x) : (d x:ℝ) = weight (wt p) x := by
    simp [d,Finsupp.weight_apply,Finsupp.sum,wt]
  let pool := (grid p s D L).sigma fun x => range (D - d x)
  let mk (q:(_:Exps s) × ℕ) := extendTerm q.1 q.2 (D - d q.1 - q.2)
  refine ⟨pool.image mk, ?_, ?_⟩
  · intro m hm
    obtain ⟨⟨x,i⟩,hxi,rfl⟩ := mem_image.mp hm
    obtain ⟨hx,hi⟩ := mem_sigma.mp hxi
    have hi':i < D - d x := mem_range.mp hi
    refine ⟨?_, ?_⟩
    · simp only [mk,extendTerm,map_add,Finsupp.weight_single]
      rw [← hd]
      simp only [wt,Fin.val_zero,pow_zero,nsmul_eq_mul,mul_one]
      exact_mod_cast (show d x+i+(D - d x - i) = D from by omega)
    · dsimp only [mk]
      rw [extend_energy]
      exact (mem_filter.mp hx).2
  · have decode (q) (hq:q ∈ pool) : tailPart (mk q) = q.1 ∧ mk q (0,0) = q.2 :=
      recover (mem_sigma.mp hq).1 _ _
    have hinj:Set.InjOn mk pool := by
      intro q hq q' hq' heq
      apply Sigma.ext
      · rw [← (decode q hq).1,heq,(decode q' hq').1]
      · rw [← (decode q hq).2,heq,(decode q' hq').2]
    rw [card_image_of_injOn hinj]
    unfold pool
    rw [card_sigma,Nat.cast_sum]
    refine sum_le_sum fun x _ => ?_
    rw [card_range, ← hd,sub_le_iff_le_add]
    exact_mod_cast le_tsub_add
def deviation (p:ℕ) (M:ℝ) (x:Exps s) := |weight (xWt p) x - M|
def mark (ε:ℝ) (D e:ℕ) (m:Exps s) : ℕ :=
  (if e = 1 then m (0,0) else ⌊charge ε D e⌋₊ - m (0,0))+1
variable {e:ℕ} {m m':Exps s}
lemma mark_sub (h:Violation p ε D L e m) (he:e ≠ 1) :
    m (0,0) ≤ ⌊charge ε D e⌋₊ :=
  Nat.le_floor ((if_neg he ▸ h.issue).2.le)
lemma mark_inj (h:Violation p ε D L e m) (h':Violation p ε D L e m')
    (ht:tailPart m = tailPart m') (heq:mark ε D e m = mark ε D e m') :
    m = m' := by
  have h0:m (0,0) = m' (0,0) := by
    by_cases he:e = 1
    · simpa [mark,he] using heq
    · simp [mark,he] at heq
      have := mark_sub h he
      have := mark_sub h' he
      omega
  have hw := h.exactWeight.trans h'.exactWeight.symm
  rw [weight_pow m,weight_pow m',ht,h0] at hw
  have h1:m (1,0) = m' (1,0) :=
    Nat.cast_injective (mul_right_cancel₀ (Nat.cast_pos.mpr h.pos).ne'
      (add_left_cancel hw))
  nth_rw 1 [← reconstruct m, ← reconstruct m']
  rw [ht,h0,h1]
lemma mark_bound (hb:Budget p s D ε K L M) (h:Violation p ε D L e m) :
    mark ε D e m+ε*D*e/16 ≤ deviation p M (tailPart m) := by
  have hi := h.issue
  rw [weight_x] at hi
  split at hi
  · rename_i he
    subst e
    unfold target at hi
    simp only [mark,ite_true,Nat.cast_add,Nat.cast_one]
    refine le_trans ?_ (neg_le_abs _)
    linear_combination hi.le+hb.slack+hb.big/16
  · rename_i he
    have hbig:100 ≤ ε*D*e :=
      hb.big.trans (le_mul_of_one_le_right (by linarith only [hb.big])
        (Nat.one_le_cast.mpr h.pos))
    have hf := Nat.floor_le ((Nat.cast_nonneg _).trans hi.2.le)
    have hx := hi.1
    unfold target at hx
    rw [mark,if_neg he,Nat.cast_add,Nat.cast_one,Nat.cast_sub (mark_sub h he)]
    refine le_trans ?_ (le_abs_self _)
    unfold charge at hf ⊢
    linear_combination hf+hx+hb.half+11*hbig/16
def rectangle (ε:ℝ) (D:ℕ) (z:ℝ) :=
  (Ioc 0 ⌊16*z/(ε*D)⌋₊) ×ˢ (Ioc 0 ⌊z⌋₊)
lemma mark_mem (hb:Budget p s D ε K L M) (h:Violation p ε D L e m) :
    (e,mark ε D e m) ∈ rectangle ε D (deviation p M (tailPart m)) := by
  have hm := mark_bound hb h
  have hεD:0 < ε*D := lt_of_lt_of_le (by norm_num) hb.big
  refine mem_product.mpr ⟨mem_Ioc.mpr ⟨h.pos,Nat.le_floor ((le_div_iff₀ hεD).mpr ?_)⟩,
    mem_Ioc.mpr ⟨Nat.succ_pos _,Nat.le_floor ?_⟩⟩
  · linarith only [hm,Nat.cast_nonneg (α:=ℝ) (mark ε D e m)]
  · exact (le_add_of_nonneg_right (by positivity)).trans hm
lemma rectangle_card (hεD:0 < ε*D) {z:ℝ} (hz:0 ≤ z) :
    ε*D*(rectangle ε D z).card ≤ 16*z^2 := by
  rw [rectangle,card_product,Nat.card_Ioc,Nat.card_Ioc,Nat.sub_zero,Nat.sub_zero,Nat.cast_mul]
  have ha := (le_div_iff₀ hεD).mp (Nat.floor_le (by positivity:0 ≤ 16*z/(ε*D)))
  rw [← mul_assoc,mul_comm (ε*D),pow_two, ← mul_assoc 16]
  exact mul_le_mul ha (Nat.floor_le hz) (by positivity) (by positivity)
lemma violations (hp:0 < p) (hb:Budget p s D ε K L M) :
    ∃ B:Finset (ℕ × Exps s),
      (∀ e m,Violation p ε D L e m ↔ (e,m) ∈ B) ∧
      ε*D*B.card ≤ ∑ x ∈ grid p s D L,(16*(deviation p M x)^2) := by
  let S := {q:ℕ × Exps s | Violation p ε D L q.1 q.2}
  let codes := (grid p s D L).sigma fun x => rectangle ε D (deviation p M x)
  let enc (q:ℕ × Exps s) : (_:Exps s) × (ℕ × ℕ) :=
    ⟨tailPart q.2,q.1,mark ε D q.1 q.2⟩
  have henc:Set.MapsTo enc S codes := by
    rintro ⟨e,m⟩ (h:Violation p ε D L e m)
    exact mem_sigma.mpr ⟨tail_in_grid hp hb h.energy_le,mark_mem hb h⟩
  have hinj:Set.InjOn enc S := by
    rintro ⟨e,m⟩ (h:Violation p ε D L e m) ⟨e',m'⟩ (h':Violation p ε D L e' m') heq
    simp only [enc,Sigma.mk.injEq,heq_eq_eq,Prod.mk.injEq] at heq
    obtain ⟨ht,rfl,hmark⟩ := heq
    rw [mark_inj h h' ht hmark]
  have hf:S.Finite := codes.finite_toSet.of_injOn henc hinj
  refine ⟨hf.toFinset,fun e m => by simp [S], ?_⟩
  have hc:hf.toFinset.card ≤ codes.card := by
    apply card_le_card_of_injOn enc
    · rwa [hf.coe_toFinset]
    · rwa [hf.coe_toFinset]
  have hεD:0 < ε*D := lt_of_lt_of_le (by norm_num) hb.big
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) hεD.le) ?_
  unfold codes
  rw [card_sigma,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun _ _ => rectangle_card hεD (abs_nonneg _)
lemma packing (hp:0 < p) (hs:2 ≤ s)
    (hε:0 < ε) (hε':ε ≤ 1/100) (hK:1 ≤ K)
    (hscale:120*K ≤ (ε*Real.log s)^2)
    (hD:s^2*p^(s-1) ≤ D) :
    ∃ (L:ℝ) (U:Finset (Exps s)) (B:Finset (ℕ × Exps s)),
      K*B.card < U.card ∧
      (∀ m ∈ U,Input p D L m) ∧
      (∀ e m,Violation p ε D L e m ↔ (e,m) ∈ B) := by
  obtain ⟨L,M,h⟩ := exists_budget hp hs hε hε' hK hscale hD
  obtain ⟨U,hU,huc⟩ := inputs p s D L
  obtain ⟨B,hB,hbc⟩ := violations hp h
  refine ⟨L,U,B, ?_,hU,hB⟩
  have hεD:0 < ε*D := lt_of_lt_of_le (by norm_num) h.big
  have hk:0 < K := zero_lt_one.trans_le hK
  apply lt_of_mul_lt_mul_left _ hεD.le
  simp only [deviation,sq_abs] at hbc
  have hg := h.gain
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hg
  linear_combination K*hbc+(ε*D)*huc+hg
end OAI.ABC.Count
namespace OAI.ABC.Residual
open OAI.ABC.Witt MvPolynomial OAI.ABC.Count Vanishing
variable {p s:ℕ} {R ι:Type} [CommRing R]
section
variable [NeZero s] [DecidableEq (Var ι)]
private def penalized (p:ℕ) (pen:ℝ) (i:ι) : Var ι × Fin s → ℝ :=
  Pi.single (Var.base i) 1+pen • incWt p
private lemma penalized_nonneg (p:ℕ) (i:ι) {pen:ℝ} (hpen:0 ≤ pen)
    (j:Var ι × Fin s) :
    0 ≤ penalized p pen i j := by
  apply add_nonneg
  · rw [Pi.single_apply]
    split <;> simp
  · apply mul_nonneg hpen
    apply mul_nonneg
    · rcases j with ⟨_ | _ | _,_⟩ <;> simp [Var.assign]
    · unfold wt
      positivity
variable [Fact p.Prime] [Fintype ι] [CharP R p]
private lemma low_penalized (stability:StabilityLemma)
    (e:ι → ℕ) {f:WP (Fin 2) s R}
    (i:ι) (he:0 < e i) (hp:e i < p)
    {d:ℝ} (hf:Low xBase d (powX p (e i) f)) :
    Low (penalized p (e i*s) i) d (formal p e f) := by
  classical
  unfold formal
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  apply stability (penalized_nonneg p i (by positivity)) he hp hf
  · exact Low.X (by simp [penalized,Var.base,incWt,scaledWt,Var.assign])
  · intro j
    exact Low.X (by simp [penalized,Var.base,incWt,scaledWt,Var.assign,wt])
end
section
variable [NeZero s]
variable [Fact p.Prime] [Fintype ι] [CharP R p]
lemma extract (stability:StabilityLemma)
    {e:ι → ℕ} (he : ∀ i,0 < e i) (hp : ∀ i,e i < p)
    {f:WP (Fin 2) s R} {ord:ι → ℝ}
    (hf : ∀ i,Low xBase (ord i) (powX p (e i) f))
    {r:ℝ} {b:ι → ℕ}
    (hb : ∀ i,(b i:ℝ) ≤ max 0 (ord i - (e i*(s:ℝ))*r)) :
    (∏ i,X (Var.base i)^b i)*residual p r e b f = kept p r e f := by
  classical
  apply prod_mul_divAxes
  · intro i j h
    exact Var.factor.inj (congrArg Prod.fst h)
  intro m hm i
  obtain ⟨mh,mh'⟩ := mem_support_keep.mp hm
  have hm' := low_penalized stability e i (he i) (hp i) (hf i) m mh
  rw [penalized,Witt.weight_add,Finsupp.weight_single_index,
    nsmul_eq_mul,mul_one,Witt.weight_smul] at hm'
  rw [← Nat.cast_le (α := ℝ)]
  refine (hb i).trans (max_le (by positivity) (sub_le_iff_le_add.mpr ?_))
  exact hm'.trans (by gcongr)
end
end OAI.ABC.Residual
namespace OAI.ABC.Vanishing
open MvPolynomial OAI.ABC.Witt OAI.ABC.Count
variable {p s:ℕ} [Fact p.Prime] {σ ι τ R:Type*} [CommRing R]
variable (u:W p s (MvPolynomial σ R)) (δ:ι → W p s (MvPolynomial σ R))
variable (m:σ →₀ ℕ) (f:WP ι s R)
def extract:WP ι s R :=
  coeffL m (waeval (fun i => W.map (rename Sum.inl) u*W.map (rename Sum.inr) (wx i) +
    W.map (rename Sum.inl) (δ i)) f)
lemma waeval_extract (x:ι → W p s R) :
    waeval x (extract u δ m f) =
      (waeval (fun i => u*W.map C (x i)+δ i) f).coeff m := by
  let g := aeval (R := R) (Sum.elim (X (σ := σ)) (fun i:ι × Fin s => C ((x i.1).slot i.2)))
  conv_lhs => rw [extract,waeval,aeval_coeffL_coeff,algHom_waeval]
  have h (y:W p s (MvPolynomial σ R)) : W.map g (W.map (rename Sum.inl) y) = y := by
    apply W.ext
    intro j
    rw [W.slot_map,W.slot_map,aeval_rename]
    exact aeval_X_left_apply _
  refine congrArg (fun q => AddMonoidAlgebra.coeff q m) (waeval_congr (fun i => ?_) f)
  rw [map_add,map_mul,h,h,show W.map g (W.map (rename Sum.inr) (wx i)) = W.map C (x i) from
    W.ext fun j => by rw [W.slot_map,W.slot_map,slot_wx,rename_X,aeval_X]; rfl]
lemma waeval_extract_poly (x:ι → W p s (MvPolynomial τ R)) :
    waeval x (extract u δ m f) =
      coeffL m (waeval
        (fun i => W.map (rename Sum.inl) u*W.map (rename Sum.inr) (x i) +
          W.map (rename Sum.inl) (δ i)) f) := by
  let g := aeval (R := R) (Sum.elim (X ∘ Sum.inl)
    (fun i:ι × Fin s => rename (Sum.inr (α := σ)) ((x i.1).slot i.2)))
  conv_lhs => rw [extract,waeval,aeval_coeffL,algHom_waeval]
  have h (y:W p s (MvPolynomial σ R)) :
      W.map g (W.map (rename Sum.inl) y) = W.map (rename Sum.inl) y := by
    apply W.ext
    intro j
    rw [W.slot_map,W.slot_map,aeval_rename]
    conv_rhs => rw [W.slot_map,rename_eq_aeval]
    rfl
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  rw [map_add,map_mul,h,h,show
    W.map g (W.map (rename Sum.inr) (wx i)) = W.map (rename Sum.inr) (x i) from
      W.ext fun j => by rw [W.slot_map,W.slot_map,slot_wx,rename_X,aeval_X]; rfl]
lemma pull_extract (c:Matrix (Fin 2) (Fin 2) (W p s R))
    {δ η:Fin 2 → W p s (MvPolynomial σ R)}
    (h:(c.map (W.map C)).mulVec η = δ) (f:WP (Fin 2) s R) :
    pull c (extract u δ m f) = extract u η m (pull c f) := by
  conv_lhs => rw [pull,waeval_extract_poly]
  rw [extract,waeval_pull, ← h]
  refine congrArg (coeffL m) (waeval_congr (fun i => ?_) f)
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,map_sum,map_mul,
    W.algHom_map_C,Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_left_comm, ← mul_add]
variable (p)
def affine:WP (Fin 2) s R →ₐ[R] WP Unit s R :=
  waeval (p := p) ![wx (),1]
def slice (n:Unit × Fin s →₀ ℕ) (f:WP (Fin 2) s R) : WP (Fin 2) s R :=
  extract (wx (p := p) ()) 0 n f
lemma pull_slice (n:Unit × Fin s →₀ ℕ) (f:WP (Fin 2) s R)
    (c:Matrix (Fin 2) (Fin 2) (W p s R)) :
    pull c (slice p n f) = slice p n (pull c f) :=
  pull_extract _ _ _ (Matrix.mulVec_zero _) f
private abbrev Split (s:ℕ) (R:Type*) [CommRing R] :=
  MvPolynomial ((Unit × Fin s) ⊕ (Unit × Fin s)) R
lemma exists_slice [NeZero s] [IsDomain R] [CharP R p]
    {f:WP (Fin 2) s R} (hf:f ≠ 0) :
    ∃ n,affine p (slice p n f) ≠ 0 := by
  let U:W p s (Split s R) := W.map (rename Sum.inl) (wx ())
  let T:W p s (Split s R) := W.map (rename Sum.inr) (wx ())
  let P := waeval ![U*T,U] f
  have hP:P ≠ 0 := by
    let L := FractionRing (WP (Fin 2) s R)
    let g := IsScalarTower.toAlgHom R (WP (Fin 2) s R) L
    have inj:Function.Injective g := IsFractionRing.injective _ _
    let y := W.map g (wx (p := p) 1)
    have hy:IsUnit y := by
      rw [W.isUnit_iff,W.base_map,base_wx]
      exact (inj.ne (X_ne_zero _)).trans_eq (map_zero g) |>.isUnit
    obtain ⟨t,ht⟩ := hy.dvd (a := W.map g (wx 0))
    let φ:Split s R →ₐ[R] L := aeval (Sum.elim (fun i => y.slot i.2) (fun i => t.slot i.2))
    have hu:W.map φ U = y := W.ext fun j => by
      rw [W.slot_map,W.slot_map,slot_wx,rename_X,aeval_X]
      rfl
    have ht':W.map φ T = t := W.ext fun j => by
      rw [W.slot_map,W.slot_map,slot_wx,rename_X,aeval_X]
      rfl
    have he:φ P = g f := by
      unfold P
      rw [algHom_waeval,algHom_eq_waeval p g]
      refine waeval_congr (Fin.forall_fin_two.mpr ⟨?_,hu⟩) f
      rw [Matrix.cons_val_zero,map_mul,hu,ht',ht]
    intro h
    apply inj.ne hf
    rw [← he,h,map_zero,map_zero]
  by_contra! h
  apply hP
  refine ext_coeffL fun n => ?_
  rw [map_zero, ← h n,affine,slice,waeval_extract_poly]
  refine congrArg (coeffL n) (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp [U,T]
  · simp [U]
variable {p}
def scaledDiff (v:W p s R) (n:Unit × Fin s →₀ ℕ) (f:WP (Fin 2) s R) :
    WP (Fin 2) s R :=
  extract (W.map C v) ![wx (),0] n f
lemma waeval_scaledDiff (v x y:W p s R) (hy:v*y = 1)
    (n:Unit × Fin s →₀ ℕ) (f:WP (Fin 2) s R) :
    waeval ![x,y] (scaledDiff v n f) =
      (shift (fun _ => v*x) (affine p f)).coeff n := by
  rw [scaledDiff,waeval_extract,affine,algHom_waeval]
  refine congrArg (fun q => AddMonoidAlgebra.coeff q n)
    (waeval_congr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) f)
  · simp
  · simp [← map_mul,hy]
end OAI.ABC.Vanishing
namespace OAI.ABC.Vanishing
open MvPolynomial OAI.ABC.Witt OAI.ABC.Count
namespace Stability
section
variable {p s e k:ℕ} {R:Type*} [Fact p.Prime] [NeZero s] [CommRing R]
section
variable [CharP R p]
lemma root (he : ¬ p ∣ e) (x:W p s R) (hx:W.base x = 1) :
    ∃ u,u^e = x := by
  let P := Polynomial.X^e - Polynomial.C x
  have hi:IsNilpotent (Polynomial.aeval (1:W p s R) P) :=
    ⟨s,W.pow_s_eq_zero (by simp [P,hx])⟩
  have hd:IsUnit (Polynomial.aeval (1:W p s R) (Polynomial.derivative P)) := by
    rw [W.isUnit_iff]
    simpa [P,Polynomial.derivative_X_pow] using
      (CharP.isUnit_natCast_iff (R := R) Fact.out).mpr he
  obtain ⟨r,⟨_,hr⟩,_⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero hi hd
  exact ⟨r,by simpa [P,sub_eq_zero] using hr⟩
lemma dvd_teich_power (G:W p s R) (hk:s+e ≤ k+1) :
    G^e ∣ W.teich (W.base G)^k := by
  apply (Commute.all _ _).pow_dvd_pow_of_sub_pow_eq_zero hk
  exact W.pow_s_eq_zero (by simp)
end
variable {σ:Type*}
lemma low_of_shear {r:σ → ℕ} {w v:σ → ℝ} {b:σ} {P:MvPolynomial σ R} {d:ℝ}
    (hw : ∀ i,w i = v i+r i*v b) (h:Low v d (Shear.send b r P)) :
    Low w d P := by
  intro m hm
  have hmove:Shear.move b r m ∈ (Shear.send b r P).support := by
    rwa [mem_support_iff,Shear.coeff_move_send, ← mem_support_iff]
  refine (h _ hmove).trans_eq ?_
  rw [Shear.move,map_add,Finsupp.weight_single,nsmul_eq_mul,
    show w = v+(v b) • fun i => (r i:ℝ) from funext fun i => (hw i).trans (by
      rw [mul_comm]; rfl),
    Witt.weight_add,Witt.weight_smul,Witt.weight_natCast,mul_comm]
end
section
variable {p s e k:ℕ} {R:Type*} [Fact p.Prime] [CommRing R]
variable {σ:Type*}
lemma map_wx_same (b:σ × Fin s) {r:σ × Fin s → ℕ}
    (i:σ) (h : ∀ j,r (i,j) = 0) :
    W.map (Shear.send (R := R) b r) (wx (p := p) i) = wx i :=
  W.ext fun j => by rw [W.slot_map,slot_wx,Shear.send_X,h,pow_zero,one_mul]
lemma algHom_binary {A B:Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (g:A →ₐ[R] B) (x y:W p s A) (f:WP (Fin 2) s R) :
    g (waeval ![x,y] f) = waeval ![W.map g x,W.map g y] f := by
  rw [algHom_waeval]
  exact waeval_congr (fun i => by fin_cases i <;> rfl) f
end
section
variable {p s e k:ℕ} {R:Type*} [Fact p.Prime] [NeZero s] [CommRing R]
variable {σ:Type*}
variable {w:σ → ℝ} {b:ℝ} {f:WP (Fin 2) s R}
lemma on_power (hw : ∀ i,0 ≤ w i) (hf:Low xBase b (powX p e f))
    (G Y:W p s (MvPolynomial σ R)) (hG:Low w 1 (W.base G)) :
    Low w b (waeval ![G^e,Y] f) := by
  have h:Low w b (waeval ![G,Y] (powX p e f)) := by
    refine Low.aeval hf ?_
    intro i
    unfold xBase
    split
    · subst i
      exact hG
    · exact Low.any hw
  rwa [waeval_powX] at h
inductive Var | g | z | δ | y
open Var
def cost (p k:ℕ) : Var × Fin s → ℝ
  | (g,j) => if j.val = 0 then 1 else 0
  | (δ,j) => k*(p:ℝ)^j.val
  | _ => 0
end
section
variable {p s e k:ℕ} {R:Type*} [Fact p.Prime] [CommRing R]
variable {σ:Type*}
variable {w:σ → ℝ} {b:ℝ} {f:WP (Fin 2) s R}
open Var
lemma cost_nonneg (p k:ℕ) (i:Var × Fin s) : 0 ≤ cost p k i := by
  unfold cost
  split <;> positivity
end
section
variable {p s e k:ℕ} {R:Type*} [Fact p.Prime] [NeZero s] [CommRing R]
variable {σ:Type*}
variable {w:σ → ℝ} {b:ℝ} {f:WP (Fin 2) s R}
open Var
def pack {A:Type*} (G Z Δ Y:A) : Var → A
  | g => G
  | z => Z
  | δ => Δ
  | y => Y
lemma specialize (hw : ∀ i,0 ≤ w i)
    {P:WP Var s R} (hP:Low (cost p k) b P)
    (G Z Δ Y:W p s (MvPolynomial σ R))
    (hG:Low w 1 (W.base G)) (hΔ:WLow w k Δ) :
    Low w b (waeval (pack G Z Δ Y) P) := by
  refine Low.aeval hP ?_
  rintro ⟨i,j⟩
  cases i with
  | g =>
    change Low w (if j.val = 0 then 1 else 0) (G.slot j)
    split
    · rw [show j = 0 from Fin.ext (by assumption)]
      exact hG
    · exact Low.any hw
  | δ => exact hΔ j
  | _ => exact Low.any hw
lemma low_g:Low (cost p k) 1 (W.base (wx (p := p) (s := s) (R := R) g)) := by
  rw [base_wx]
  exact Low.X (by simp [cost])
def rZ (p e:ℕ) : Var × Fin s → ℕ
  | (z,j) => if j.val = 0 then e - 1 else e*p^j.val
  | _ => 0
variable [CharP R p]
lemma z_root (he : ¬ p ∣ e) :
    ∃ v:W p s (WP Var s R),
      W.map (Shear.send (z,0) (rZ p e)) (wx z) = v^e := by
  let U:W p s (WP Var s R) := W.mk fun j => if j.val = 0 then 1 else X (z,j)
  obtain ⟨u,hu⟩ := root he U (by simp [W.base_apply,U])
  refine ⟨W.teich (X (z,0))*u, ?_⟩
  rw [mul_pow, ← map_pow,hu]
  refine W.ext fun j => ?_
  rw [W.slot_map,slot_wx,Shear.send_X,W.slot_teich_mul, ← pow_mul]
  by_cases hj:j.val = 0
  · have he':0 < e := Nat.pos_of_ne_zero fun hz => he (hz ▸ dvd_zero p)
    rw [show j = 0 from Fin.ext hj]
    simp [rZ,U, ← pow_succ,Nat.sub_add_cancel he']
  · simp [rZ,U,hj]
lemma formal_factor (he : ¬ p ∣ e) (hf:Low xBase b (powX p e f)) :
    Low (cost p 0) b (waeval (p := p) ![wx (R := R) g^e*wx z,wx y] f) := by
  apply low_of_shear (r := rZ p e) (b := (z,0)) (v := cost p 0)
  · intro i
    rw [show cost p 0 (z,(0:Fin s)) = 0 from rfl,mul_zero,add_zero]
  obtain ⟨v,hv⟩ := z_root (s := s) (R := R) he
  rw [algHom_binary,map_mul,map_pow,hv, ← mul_pow,map_wx_same _ g (fun _ => rfl)]
  apply on_power (cost_nonneg _ _) hf
  rw [map_mul]
  exact low_g.mul_right (cost_nonneg _ _)
lemma on_product (he : ¬ p ∣ e) (hf:Low xBase b (powX p e f))
    (hw : ∀ i,0 ≤ w i) (G Z Y:W p s (MvPolynomial σ R)) (hG:Low w 1 (W.base G)) :
    Low w b (waeval ![G^e*Z,Y] f) := by
  have h := specialize hw (formal_factor he hf) G Z 0 Y hG
    (fun j => by rw [W.slot_zero]; exact Low.zero)
  rwa [algHom_binary,map_mul,map_pow,map_waeval_wx,map_waeval_wx,map_waeval_wx] at h
def rΔ (p k:ℕ) : Var × Fin s → ℕ
  | (δ,j) => k*p^j.val
  | _ => 0
lemma shear_dvd (hk:s+e ≤ k+1) :
    wx (p := p) (s := s) (R := R) g^e ∣
      W.map (Shear.send (g,0) (rΔ p k)) (wx δ) := by
  have h:W.map (Shear.send (g,0) (rΔ p k)) (wx (p := p) (s := s) (R := R) δ) =
      W.teich (W.base (wx (p := p) (s := s) (R := R) g))^k*wx δ := by
    rw [← map_pow]
    refine W.ext fun j => ?_
    rw [W.slot_map,slot_wx,Shear.send_X,W.slot_teich_mul, ← pow_mul]
    rfl
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_teich_power _ hk) _
lemma formal_translation (hk:s+e ≤ k+1)
    (he : ¬ p ∣ e) (hf:Low xBase b (powX p e f)) :
    Low (cost p k) b (waeval (p := p) ![wx (R := R) g^e*wx z+wx δ,wx y] f) := by
  apply low_of_shear (r := rΔ p k) (b := (g,0)) (v := cost p 0)
  · rintro ⟨i,j⟩
    cases i <;> simp [cost,rΔ]
  obtain ⟨v,hv⟩ := shear_dvd (p := p) (R := R) hk
  rw [algHom_binary,map_add,map_mul,map_pow,map_wx_same _ g (fun _ => rfl),hv,
    ← mul_add]
  exact on_product he hf (cost_nonneg _ _) _ _ _ low_g
lemma translation (hw : ∀ i,0 ≤ w i)
    (hk:s+e ≤ k+1) (he : ¬ p ∣ e) (hf:Low xBase b (powX p e f))
    {G Z Δ Y:W p s (MvPolynomial σ R)} (hG:Low w 1 (W.base G)) (hΔ:WLow w k Δ) :
    Low w b (waeval ![G^e*Z+Δ,Y] f) := by
  have h := specialize hw (formal_translation hk he hf) G Z Δ Y hG hΔ
  rwa [algHom_binary,map_add,map_mul,map_pow,map_waeval_wx,map_waeval_wx,
    map_waeval_wx,map_waeval_wx] at h
end
end Stability
lemma stability:StabilityLemma := by
  intro p s _ _ R σ _ _ w hw e he hep b f hf G Z Δ Y hG hΔ
  have hk:s+e ≤ e*s+1 := by
    obtain ⟨e',rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    obtain ⟨s',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne s)
    simp only [Nat.succ_eq_add_one,add_mul,mul_add,mul_one,one_mul]
    omega
  exact Stability.translation hw hk (Nat.not_dvd_of_pos_of_lt he hep) hf hG
    (by rwa [Nat.cast_mul])
end OAI.ABC.Vanishing
namespace OAI.ABC.Split
open OAI.ABC.Witt MvPolynomial
variable {σ K ι:Type*} {p s:ℕ} [CommRing K]
variable {f g u v:Mixed σ s K} {d e:ℝ} {a b:WP σ s K}
lemma WittDeg.mono (hf:WittDeg p d f) (h:d ≤ e) : WittDeg p e f :=
  fun m => (hf m).mono h
lemma WittDeg.zero:WittDeg p d (0:Mixed σ s K) := by
  intro m; rw [coeff_zero_apply]; exact Deg.zero
lemma WittDeg.add (hf:WittDeg p d f) (hg:WittDeg p d g) : WittDeg p d (f+g) := by
  intro m; rw [coeff_add_apply]; exact (hf m).add (hg m)
lemma WittDeg.sub (hf:WittDeg p d f) (hg:WittDeg p d g) : WittDeg p d (f - g) := by
  intro m; rw [coeff_sub_apply]; exact (hf m).sub (hg m)
lemma WittDeg.mul (hf:WittDeg p d f) (hg:WittDeg p e g) :
    WittDeg p (d+e) (f*g) := by
  classical
  intro m
  rw [coeff_mul_apply]
  exact Deg.sum fun _ _ => (hf _).mul (hg _)
lemma WittDeg.C (ha:Deg (wt p) d a) : WittDeg p d (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · exact ha
  · exact Deg.zero
lemma WittDeg.one:WittDeg p 0 (1:Mixed σ s K) :=
  WittDeg.C (Deg.one le_rfl)
lemma WittDeg.X (i:σ) : WittDeg p 0 (X i:Mixed σ s K) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · exact Deg.one le_rfl
  · exact Deg.zero
lemma WittDeg.ordinary (q:MvPolynomial σ K) :
    WittDeg p 0 (ordinary q:Mixed σ s K) := by
  intro m; rw [coeff_ordinary]; exact Deg.C le_rfl
variable [Fact p.Prime] {z:σ → W p s K} {J:ℕ}
lemma Rect.refl (f:Mixed σ s K) : Rect z d J f f :=
  fun _ _ => .refl _
lemma Rect.symm (h:Rect z d J f g) : Rect z d J g f :=
  fun m hm => (h m hm).symm
lemma Rect.trans (h:Rect z d J f g) (h':Rect z d J g u) :
    Rect z d J f u :=
  fun m hm => (h m hm).trans (h' m hm)
lemma Rect.C (h:Jet z d a b) : Rect z d J (C a) (C b) := by
  classical
  intro m _
  rw [coeff_C_apply,coeff_C_apply]
  split
  · exact h
  · exact .refl _
lemma Rect.add (h:Rect z d J f g) (h':Rect z d J u v) :
    Rect z d J (f+u) (g+v) := by
  intro m hm
  rw [coeff_add_apply,coeff_add_apply]
  exact (h m hm).add (h' m hm)
lemma Rect.mul (h:Rect z d J f g) (h':Rect z d J u v) :
    Rect z d J (f*u) (g*v) := by
  classical
  intro m hm
  rw [coeff_mul_apply,coeff_mul_apply]
  apply Jet.sum
  rintro ⟨k,l⟩ hkl
  obtain rfl:k+l = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [map_add] at hm
  exact (h k (by omega)).mul (h' l (by omega))
lemma Rect.mul_left (h:Rect z d J f g) (u:Mixed σ s K) :
    Rect z d J (u*f) (u*g) :=
  (Rect.refl u).mul h
lemma Rect.mul_right (h:Rect z d J f g) (u:Mixed σ s K) :
    Rect z d J (f*u) (g*u) :=
  h.mul (.refl u)
end OAI.ABC.Split
namespace OAI.ABC.Zero
open MvPolynomial OAI.ABC.Witt
variable {σ R A:Type*} [CommRing R] [CommRing A]
section
variable {p s:ℕ} [Fact p.Prime]
variable (p) in
def D (i:σ) (k:Fin s) : Derivation R (WP σ s R) (WP σ s R) :=
  Derivation.mk' (invDeriv p (Finsupp.single (i,k) 1)) (by
    classical
    intro f g
    rw [invDeriv_mul,Finsupp.antidiagonal_single]
    rw [show Finset.HasAntidiagonal.antidiagonal (1:ℕ) = {(0,1),(1,0)} by decide]
    simp [mul_comm])
variable (p) in
lemma D_apply (i:σ) (k:Fin s) (f:WP σ s R) :
    D p i k f = invDeriv p (Finsupp.single (i,k) 1) f := rfl
variable (p) in
lemma commute_D (i j:σ) (k l:Fin s) :
    Function.Commute (D (R := R) p i k) (D p j l) :=
  fun f => invDeriv_comm p _ _ f
section
variable [DecidableEq σ]
private def pulse (i:σ × Fin s) (a:A) (j:σ) : W p s A :=
  W.mk fun k => if (j,k) = i then a else 0
end
end
section
variable {p s:ℕ}
section
variable [DecidableEq σ]
private lemma slot_pulse (i j:σ × Fin s) (a:A) :
    (pulse (p := p) i a j.1).slot j.2 = if j = i then a else 0 := rfl
end
end
section
variable {p s:ℕ} [Fact p.Prime]
section
variable [DecidableEq σ]
private lemma pulse_p [CharP A p] (i:σ) (k l:Fin s) (hl:l.val = k.val+1) (a:A) :
    p • pulse (p := p) (i,k) a = pulse (i,l) (a^p) := by
  funext j; apply W.ext; intro m
  rw [Pi.smul_apply,nsmul_eq_mul,W.slot_p_mul]
  simp only [pulse,Prod.mk.injEq,ite_pow,zero_pow (Fact.out (p := p.Prime)).ne_zero]
  by_cases e:j = i
  · subst j
    simp only [Fin.ext_iff,true_and]
    split_ifs <;> first | rfl | omega
  · simp [e]
private lemma pulse_step [Algebra R A] (i:σ × Fin s) (a:A) (f:WP σ s R) :
    ∃ S:Finset ℕ,0 ∉ S ∧ 1 ∈ S ∧ ∀ x:σ → W p s A,
      waeval (x+pulse i a) f - waeval x f =
        ∑ j ∈ S,a^j*waeval x (invDeriv p (Finsupp.single i j) f) := by
  let t := insert 0 (insert (Finsupp.single i 1) (invSupport p f))
  let u := t.preimage (Finsupp.single i) (Finsupp.single_injective i).injOn
  refine ⟨u.erase 0,by simp,by simp [u,t],fun x => ?_⟩
  rw [Finset.sum_erase_eq_sub (h := by simp [u,t]),pow_zero,one_mul,
    Finsupp.single_zero,invDeriv_zero]
  have h:invSupport p f ⊆ t := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  rw [waeval_add_of_subset _ _ _ h]
  congr 1
  symm
  refine Finset.sum_of_injOn _ (Finsupp.single_injective i).injOn
    (fun _ hj => Finset.mem_preimage.mp hj) ?_ ?_
  · intro m hm hn
    have ne:Finsupp.single i (m i) ≠ m := by
      intro e
      exact hn ⟨_,Finset.mem_preimage.mpr (by rwa [e]),e⟩
    simp only [Ne,Finsupp.ext_iff,not_forall] at ne
    obtain ⟨j,hj⟩ := ne
    have ji:j ≠ i := by rintro rfl; simp at hj
    simp [ji.symm] at hj
    simp only [waeval_monomial,map_one,one_mul,slot_pulse]
    rw [Finsupp.prod,Finset.prod_eq_zero (i := j),mul_zero]
    · simpa using Ne.symm hj
    · simp [ji,Ne.symm hj]
  · intro j _
    simp [waeval_monomial,slot_pulse,mul_comm]
end
variable (p) [CharP R p]
lemma iterate_D (i:σ) (k l:Fin s) (hl:l.val = k.val+1) :
    (D (R := R) p i k)^[p] = D p i l := by
  classical
  let A := WP σ s R
  let x (j:σ) : W p s (Polynomial A) := W.map Polynomial.C (wx j)
  have hx (f:A) : waeval x f = Polynomial.C f :=
    (algHom_eq_waeval p (IsScalarTower.toAlgHom R A (Polynomial A)) f).symm
  let op (n:Fin s) (j:ℕ) : A → A := invDeriv p (Finsupp.single (i,n) j)
  funext f
  have h := iterate_infinitesimal p (fun (g:A) (z:σ → W p s (Polynomial A)) => waeval z g)
    (pulse (i,k) Polynomial.X) (op k) (op l)
    (pulse_step _ _) (by rw [pulse_p i k l hl]; exact pulse_step _ _) x f
  rw [hx,hx,Polynomial.coeff_C_zero,Polynomial.coeff_C_zero] at h
  exact h
variable [NeZero s]
lemma iterate_D_base (i:σ) (k:Fin s) :
    (D (R := R) p i 0)^[p^k.val] = D p i k := by
  obtain (_ | s) := s
  · exact Fin.elim0 k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [Fin.val_castSucc] at ih
    rw [Fin.val_succ,pow_succ,Function.iterate_mul,ih]
    exact iterate_D _ _ _ _ rfl
lemma root_of_D [Fintype σ] {K:Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f:WP σ s K) (h : ∀ i,D p i 0 f = 0) :
    ∃ g:WP σ s K,g^p = f := by
  classical
  refine root_of_frame p (fun i => D p i.1 i.2) ?_ f ?_
  · intro i j
    simp [D_apply,coeff_X,eq_comm,Finsupp.single_eq_single_iff]
  · rintro ⟨i,k⟩
    rw [← iterate_D_base p i k]
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (pow_ne_zero k.val (Fact.out (p := p.Prime)).ne_zero)
    rw [hn,Function.iterate_succ_apply,h]
    exact Function.iterate_fixed (map_zero _) _
end
end OAI.ABC.Zero
namespace OAI.ABC.Rational
open MvPolynomial OAI.ABC.Witt Vanishing
def ResidualLemma:Prop :=
  ∀ {p s:ℕ} [Fact p.Prime] [NeZero s] {ε ρ:ℝ},(s:ℝ)*ρ ≤ ε/2 →
    ∀ {σ ι:Type} {E T:ℕ} (F:Form σ E),E < p →
    ∀ {z:ι → σ → ℤ} {iStar:ι},
      (∀ i,eval (z i) (F.a 0)+eval (z i) (F.a 1) = eval (z i) (F.a 2)) →
    ∀ {f:WP (Fin 2) s (ZMod p)},
      TargetGood (p := p) ε (T*(p:ℝ)^(s - 1)) fromDir f →
      waeval (p := p) (A := ZMod p)
        ![eval (z iStar) (F.a 0),eval (z iStar) (F.a 1)] f ≠ 0 →
      HasResidual p s F ε ρ T z iStar
end OAI.ABC.Rational
namespace OAI.ABC.Rational
open OAI.ABC.Witt
def SplitLemma:Prop :=
  ∀ {p s:ℕ} [Fact p.Prime] [NeZero s] {σ ι:Type}
    [Fintype σ] [DecidableEq σ] {E:ℕ}
    {F:Form σ E} {ε ρ:ℝ} {T:ℕ} {z:ι → σ → ℤ} {iStar:ι},
    HasResidual p s F ε ρ T z iStar →
    3 ≤ s → 0 ≤ ρ → ρ ≤ 1 → Fintype.card σ ≤ T →
    let J := ⌊ρ*T⌋₊
    let D := T*(p:ℝ)^(s - 1)
    HasCert
      (fun i j => (z i j:W p s (ZMod p)))
      (fun i ℓ => (F.S ε T J (z i) ℓ).map Int.cast)
      0 iStar ((s:ℝ)^2*D) (ρ*D)
end OAI.ABC.Rational
namespace OAI.ABC.Witt
open MvPolynomial
variable {p s:ℕ} {σ τ R ι:Type*} [CommRing R]
variable {w:τ → ℝ} {d e:ℝ}
variable {x y:W p s (MvPolynomial τ R)}
namespace WEnergy
section
variable [Fact p.Prime]
lemma trunc (hx:WEnergy w x) (j:Fin s) :
    WDeg w j.val (W.trunc (t := j.val+1) j.isLt x) := by
  intro i
  rw [W.slot_trunc]
  refine (hx _).mono ?_
  rw [Fin.val_castLE]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
    (pow_nonneg (Nat.cast_nonneg _) _)
lemma of_trunc (h : ∀ j:Fin s,WDeg w j.val (W.trunc (t := j.val+1) j.isLt x)) :
    WEnergy w x :=
  fun j => h j (Fin.last _)
lemma add (hx:WEnergy w x) (hy:WEnergy w y) : WEnergy w (x+y) := by
  refine of_trunc fun j => ?_
  rw [map_add]; exact (hx.trunc j).add (hy.trunc j)
end
lemma of_deg_zero (h:WDeg w 0 x) : WEnergy w x :=
  fun j => h.mono (Nat.cast_nonneg j.val) j
section
variable [Fact p.Prime]
@[simp] lemma zero:WEnergy w (0:W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.zero
lemma map_C {x:W p s R} : WEnergy w (W.map C x) :=
  of_deg_zero WDeg.map_C
lemma one:WEnergy w (1:W p s (MvPolynomial τ R)) :=
  of_deg_zero WDeg.one
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}
lemma sum (h : ∀ i ∈ t,WEnergy w (z i)) : WEnergy w (∑ i ∈ t,z i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero h
end
section
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}
lemma single {i:ℕ} {f:MvPolynomial τ R} (hf:Deg w (i*(p:ℝ)^i) f) :
    WEnergy w (W.single (p := p) (s := s) i f) := by
  intro j; rw [W.slot_single]
  split
  · subst i; exact hf
  · exact Deg.zero
end
section
variable [Fact p.Prime]
variable {t:Finset ι} {z:ι → W p s (MvPolynomial τ R)}
variable [CharP R p]
lemma mul (hx:WEnergy w x) (hy:WEnergy w y) : WEnergy w (x*y) := by
  rw [← W.sum_single x, ← W.sum_single y,Finset.sum_mul]
  refine sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum fun j _ => ?_
  rw [W.single_mul_single]
  apply single
  rw [Nat.cast_add,pow_add,add_mul]
  refine Deg.mul ?_ ?_
  · convert (hx i).pow (p^j.val) using 1
    rw [Nat.cast_pow]
    ring
  · convert (hy j).pow (p^i.val) using 1
    rw [Nat.cast_pow]
    ring
lemma prod (h : ∀ i ∈ t,WEnergy w (z i)) : WEnergy w (∏ i ∈ t,z i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one h
lemma pow (hx:WEnergy w x) (n:ℕ) : WEnergy w (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hx
end
end WEnergy
end OAI.ABC.Witt
namespace OAI.ABC.Split
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} {K σ:Type*} [CommRing K]
def P (p s:ℕ) : ℝ := (p:ℝ)^(s-1)
lemma P_nonneg:0 ≤ P p s := pow_nonneg (Nat.cast_nonneg _) _
lemma P_pos [Fact p.Prime] : 0 < P p s :=
  pow_pos (Nat.cast_pos.mpr (Fact.out:p.Prime).pos) _
def basePow (p s:ℕ) [NeZero s] (i:σ) : WP σ s K :=
  X (i,0)^(p^(s-1))
def displacement (p s:ℕ) [NeZero s] (k:σ →₀ ℕ) : Mixed σ s K :=
  disp (basePow p s) k
lemma homog_basePow [NeZero s] (i:σ) :
    Homog (wt p) (P p s) (basePow p s i:WP σ s K) := by
  simpa only [Nat.cast_pow,mul_one,P,basePow] using
    (Homog.X (w := wt p) (R := K) (i := (i,(0:Fin s))) (d := 1) (by simp [wt])).pow
      (p^(s-1))
lemma degree_displacement [NeZero s] (k:σ →₀ ℕ) :
    WittDeg p (P p s*k.degree) (displacement p s k:Mixed σ s K) :=
  disp_induction _ _ (WittDeg p) WittDeg.one
    (fun i => (WittDeg.C (homog_basePow i).deg).sub ((WittDeg.X i).mono P_nonneg))
    WittDeg.mul k
variable [Fact p.Prime]
def JointLow (z:σ → W p s K) (r:ℝ) (f:Mixed σ s K) : Prop :=
  ∀ m:σ →₀ ℕ,Low (wt p) (r - P p s*m.degree) (shift z (f.coeff m))
variable {z:σ → W p s K} {r r':ℝ} {f g:Mixed σ s K}
lemma JointLow.sub (hf:JointLow z r f) (hg:JointLow z r g) :
    JointLow z r (f - g) := by
  intro m; rw [coeff_sub_apply,map_sub]; exact (hf m).sub (hg m)
lemma JointLow.mul (hf:JointLow z r f) (hg:JointLow z r' g) :
    JointLow z (r+r') (f*g) := by
  classical
  intro m
  rw [coeff_mul_apply,map_sum]
  apply Low.sum
  rintro ⟨k,l⟩ hkl
  obtain rfl:k+l = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [map_mul,map_add,Nat.cast_add,mul_add,add_sub_add_comm]
  exact (hf k).mul (hg l)
lemma JointLow.C {a:WP σ s K} (ha:Low (wt p) r (shift z a)) :
    JointLow z r (C a) := by
  classical
  intro m
  rw [coeff_C_apply]
  split
  · subst m; simpa using ha
  · rw [map_zero]; exact Low.zero
lemma JointLow.one:JointLow z 0 1 := by
  refine JointLow.C (a := 1) ?_
  rw [map_one]; exact Low.one le_rfl
lemma JointLow.X (i:σ) : JointLow z (P p s) (X i) := by
  classical
  intro m
  rw [coeff_X_apply]
  split
  · subst m
    rw [map_one]
    exact Low.one (by simp)
  · rw [map_zero]; exact Low.zero
lemma JointLow.rect (hf:JointLow z r f) {d:ℝ} {J:ℕ}
    (h:d+P p s*J < r) : Rect z d J f 0 := by
  intro m hm
  rw [coeff_zero_apply,Jet,sub_zero]
  exact (hf m).high (lt_sub_iff_add_lt.mpr <| lt_of_le_of_lt
    (by gcongr; exact P_nonneg) h)
variable [NeZero s]
def center (z:σ → W p s K) (i:σ) : K :=
  W.base (z i)^(p^(s-1))
variable [CharP K p]
lemma shift_basePow (z:σ → W p s K) (i:σ) :
    shift z (basePow p s i) = C (center z i)+basePow p s i := by
  unfold center basePow
  rw [map_pow,shift_X, ← W.base_apply,map_add,W.base_map,base_wx,
    add_pow_char_pow,map_pow]
lemma jointLow_atom (z:σ → W p s K) (i:σ) :
    JointLow z (P p s) (ordShift (center z) (C (basePow p s i) - X i)) := by
  rw [map_sub,ordShift_C,ordShift_X, ← sub_sub, ← map_sub]
  refine (JointLow.C ?_).sub (.X i)
  rw [map_sub,shift_basePow,shift_C,add_sub_cancel_left]
  exact (homog_basePow i).low
lemma jointLow_displacement (z:σ → W p s K) (k:σ →₀ ℕ) :
    JointLow z (P p s*k.degree) (ordShift (center z) (displacement p s k)) := by
  refine disp_induction _ _ (fun r f => JointLow z r (ordShift (center z) f))
    ?_ (jointLow_atom z) ?_ k
  · rw [map_one]
    exact JointLow.one
  · intro _ _ _ _ hf hg
    rw [map_mul]; exact hf.mul hg
lemma rect_displacement (z:σ → W p s K)
    {d:ℝ} {J:ℕ} (hd:d < P p s*(J+1))
    {k:σ →₀ ℕ} (hk:2*J < k.degree) :
    Rect z d J (ordShift (center z) (displacement p s k)) 0 := by
  apply (jointLow_displacement z k).rect
  have kn:J+1+J ≤ k.degree := by omega
  calc
    _ < P p s*(J+1)+P p s*J := by gcongr
    _ ≤ P p s*k.degree := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast kn) P_nonneg
end OAI.ABC.Split
namespace OAI.ABC.Split
open MvPolynomial OAI.ABC.Witt OAI.Transcendence.PolyAction
section
variable {σ τ A:Type*} [Finite σ] [Fintype τ] [CommSemiring A]
lemma pairing_coeff {L:τ → ℕ} (z:σ → A) (R B:τ → MvPolynomial σ A)
    (hB : ∀ t,(B t).totalDegree ≤ L t)
    (J:σ →₀ ℕ)
    (S:(Σ t,Mon σ (L t)) → A)
    (hS : ∀ t I,S ⟨t,I⟩ = (R t*MvPolynomial.translate z (monomial I.val 1)).coeff J) :
    ∑ r:Σ t,Mon σ (L t),(B r.1).coeff r.2.val*S r =
      (∑ t,R t*MvPolynomial.translate z (B t)).coeff J := by
  rw [Fintype.sum_sigma,coeff_sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [← fromCoeffs_coeffVec (hB t),fromCoeffs_apply,map_sum,
    Finset.mul_sum,coeff_sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [hS, ← coeff_C_mul_apply,mul_left_comm, ← translate_C z, ← map_mul,
    C_mul_monomial,mul_one]
  rfl
end
variable {σ K:Type*} [Field K] {p s:ℕ} [Fact p.Prime]
variable {J:ℕ} {d:ℝ}
def Normalizes (z:σ → W p s K) (d:ℝ) (J:ℕ) (x:σ → K) (Ω:Mixed σ s K) : Prop :=
  ∀ m:Mon σ J, ∃ V:Mixed σ s K,
    WittDeg p d V ∧ V.totalDegree ≤ J ∧
    Rect z d J (Ω*ordShift x V) (monomial m.val 1)
lemma normalizes_witt {z:σ → W p s K} {Φ A:WP σ s K}
    (hdeg:Deg (wt p) d A) (hinv:Jet z d (Φ*A) 1) (x:σ → K) :
    Normalizes z d J x (C Φ) := by
  intro m
  refine ⟨C A*ordinary (MvPolynomial.translate (-x) (monomial m.val 1)), ?_, ?_, ?_⟩
  · exact ((WittDeg.C hdeg).mul (.ordinary _)).mono (add_zero d).le
  · refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_C,zero_add]
    exact (totalDegree_ordinary _).trans ((totalDegree_translate_le ..).trans
      ((totalDegree_monomial_le ..).trans m.property))
  · rw [map_mul,ordShift_C, ← mul_assoc, ← map_mul, ← ordinary_translate,
      MvPolynomial.translate_translate,add_neg_cancel,MvPolynomial.translate_zero,AlgHom.id_apply,
      ordinary_monomial,map_one]
    refine ((Rect.C hinv).mul_right _).trans ?_
    rw [map_one,one_mul]; exact Rect.refl _
variable {ι Alt τ:Type*} [Finite σ] [DecidableEq σ] [Fintype τ]
lemma hasCert_pairing
    {L:τ → ℕ} {z:ι → σ → W p s K} {D bound:ℝ}
    {probe:ι → Alt → Matrix (Σ t,Mon σ (L t)) (Mon σ J) K}
    {first:Alt} {target:ι}
    (x:ι → σ → K)
    (R:ι → Alt → τ → Mixed σ s K)
    (B:τ → Mixed σ s K)
    (Ω:ι → Mixed σ s K)
    (hprobe : ∀ i ℓ t I m,C (probe i ℓ ⟨t,I⟩ m) =
      (R i ℓ t*ordShift (x i) (monomial I.val 1)).coeff m.val)
    (hW : ∀ t,WittDeg p D (B t))
    (hL : ∀ t,(B t).totalDegree+J ≤ L t)
    (hΩ : ∀ i ℓ,Rect (z i) d J (∑ t,R i ℓ t*ordShift (x i) (B t)) (Ω i))
    (hn:Normalizes (z target) d J (x target) (Ω target))
    (hbound:D+d ≤ bound) :
    HasCert z probe first target bound d := by
  choose V hw hl hv using hn
  let G:Matrix (Mon σ J) (Σ t,Mon σ (L t)) (WP σ s K) :=
    .of fun m r => (B r.1*V m).coeff r.2.val
  have product (i:ι) (ℓ:Alt) (m k:Mon σ J) :
      Jet (z i) d
        ((G*(probe i ℓ).map (C (σ := σ × Fin s))) m k)
        ((Ω i*ordShift (x i) (V m)).coeff k.val) := by
    have hb (t:τ) : (B t*V m).totalDegree ≤ L t :=
      (totalDegree_mul ..).trans ((Nat.add_le_add_left (hl m) _).trans (hL t))
    have he := pairing_coeff (C ∘ x i) (R i ℓ) (fun t => B t*V m) hb k.val
      (fun r => C (probe i ℓ r k)) (fun t I => hprobe i ℓ t I k)
    simp only [map_mul, ← mul_assoc, ← Finset.sum_mul] at he
    exact (Jet.of_eq he).trans ((hΩ i ℓ).mul_right _ k.val k.property)
  refine ⟨G, ?_, ?_, ?_⟩
  · exact fun m r => (((hW r.1).mul (hw m)) r.2.val).mono hbound
  · exact fun i ℓ m k => (product i first m k).trans (product i ℓ m k).symm
  · intro m k
    refine (product target first m k).trans ?_
    simpa only [Matrix.one_apply,coeff_monomial_apply,Mon.val_injective.eq_iff]
      using hv m k.val k.property
end OAI.ABC.Split
namespace OAI.ABC.Rational.Representatives
open OAI.ABC.Witt OAI.ABC.Count Residual MvPolynomial
variable {σ:Type} {E:ℕ}
def digitW (p s:ℕ) [Fact p.Prime] :
    MvPolynomial σ ℤ →+* W p s (WP σ s (ZMod p)) :=
  expandW.comp (map (Int.castRingHom _))
def powers (p s:ℕ) (ε:ℝ) (T:ℕ) (i:Fin E) : ℕ :=
  p^(s - 1)*quota ε T i
variable (p s:ℕ) [Fact p.Prime]
def inputs (F:Form σ E) (ℓ:Fin 3) : Var (Fin E) → W p s (WP σ s (ZMod p)) :=
  Var.assign (fun i => digitW p s (F.g ℓ i))
    (digitW p s (discrepancy F.a ℓ)) (digitW p s (F.a (complementCoord ℓ)))
variable {p s}
def common (F:Form σ E) (f:WP (Fin 2) s (ZMod p)) : WP σ s (ZMod p) :=
  waeval ![digitW p s (F.a 0),digitW p s (F.a 1)] f
def rep [NeZero s] (F:Form σ E) (ε ρ:ℝ) (T:ℕ) (f:WP (Fin 2) s (ZMod p)) (ℓ:Fin 3) :
    WP σ s (ZMod p) :=
  waeval (inputs p s F ℓ)
    (residual p (ρ*(T*(p:ℝ)^(s - 1))) powIdx (powers p s ε T)
      (pull (p := p) (fromDir ℓ) f))
end OAI.ABC.Rational.Representatives
namespace OAI.ABC.Witt
open MvPolynomial
variable {p s:ℕ} {σ τ R S:Type*} [CommRing R] [CommRing S]
variable {v:σ → ℝ} {w:τ → ℝ} {d:ℝ}
lemma wt_nonneg (p:ℕ) (i:σ × Fin s) : 0 ≤ wt p i :=
  pow_nonneg (Nat.cast_nonneg _) _
lemma one_le_wt (p:ℕ) [Fact p.Prime] (i:σ × Fin s) : 1 ≤ wt p i :=
  one_le_pow₀ (Nat.one_le_cast.mpr (Fact.out (p := p.Prime)).one_lt.le)
section
variable [Algebra R S]
variable {i:σ} {f:WP σ s R} {v':σ × Fin s → ℝ}
variable {x:σ → W p s (MvPolynomial τ S)}
lemma WDeg.wx_scaled :
    WDeg (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl
protected lemma WDeg.wx :
    WDeg (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Deg.X le_rfl
protected lemma Deg.waeval (hf:Deg v' d f)
    (hx : ∀ i j,Deg w (v' (i,j)) ((x i).slot j)) :
    Deg w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
lemma Deg.waeval_scaled (hf:Deg (scaledWt p v) d f)
    (hx : ∀ i,WDeg w (v i) (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx
lemma Deg.waeval_wt (hf:Deg (wt p) d f)
    (hx : ∀ i,WDeg w 1 (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt,one_mul] using hx i j
protected lemma WLow.wx :
    WLow (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Low.X le_rfl
protected lemma Low.waeval (hf:Low v' d f)
    (hx : ∀ i j,Low w (v' (i,j)) ((x i).slot j)) :
    Low w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
lemma Low.waeval_scaled (hf:Low (scaledWt p v) d f)
    (hx : ∀ i,WLow w (v i) (x i)) :
    Low w d (Witt.waeval x f) :=
  hf.waeval hx
lemma WHomog.wx_scaled :
    WHomog (scaledWt p v) (v i) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Homog.X rfl
protected lemma WHomog.wx :
    WHomog (wt p) 1 (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => by rw [one_mul]; exact Homog.X rfl
protected lemma Homog.waeval (hf:Homog v' d f)
    (hx : ∀ i j,Homog w (v' (i,j)) ((x i).slot j)) :
    Homog w d (Witt.waeval x f) :=
  hf.aeval fun i => hx i.1 i.2
lemma Homog.waeval_scaled (hf:Homog (scaledWt p v) d f)
    (hx : ∀ i,WHomog w (v i) (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval hx
lemma Homog.waeval_wt (hf:Homog (wt p) d f)
    (hx : ∀ i,WHomog w 1 (x i)) :
    Homog w d (Witt.waeval x f) :=
  hf.waeval fun i j => by simpa only [wt,one_mul] using hx i j
protected lemma WEnergy.wx :
    WEnergy (energy p) (Witt.wx (p := p) (s := s) (R := R) i) :=
  fun _ => Deg.X le_rfl
lemma Deg.waeval_energy (hf:Deg (energy p) d f)
    (hx : ∀ i,WEnergy w (x i)) :
    Deg w d (Witt.waeval x f) :=
  hf.waeval hx
end
variable [Fact p.Prime] {f:WP σ s R}
protected lemma Deg.shift (hf:Deg (wt p) d f) (z:σ → W p s R) :
    Deg (wt p) d (Witt.shift z f) :=
  hf.waeval_wt fun _ => (WDeg.map_C.mono zero_le_one).add WDeg.wx
lemma Deg.shift_scaled (hf:Deg (scaledWt p v) d f)
    (hv : ∀ i,0 ≤ v i) (z:σ → W p s R) :
    Deg (scaledWt p v) d (Witt.shift z f) :=
  hf.waeval_scaled fun _ => (WDeg.map_C.mono (hv _)).add WDeg.wx_scaled
end OAI.ABC.Witt
namespace OAI.ABC.Split
open OAI.ABC.Witt MvPolynomial
variable {σ K:Type*} [Field K] {s:ℕ} [NeZero s]
def Encoded (p:ℕ) [Fact p.Prime] (d:ℝ) (J:ℕ)
    (h:MvPolynomial σ K) (wd:ℝ) (td:ℕ) (Φ:Mixed σ s K) : Prop :=
  ∃ B:Mixed σ s K,WittDeg p wd B ∧ B.totalDegree ≤ td ∧
    ∀ z:σ → W p s K,Rect z d J
      (ordShift (center z) (ordinary h*B)) (ordShift (center z) Φ)
variable {p:ℕ} [Fact p.Prime] {h:MvPolynomial σ K} {d wd:ℝ} {J td:ℕ}
  {Φ Φ':Mixed σ s K}
lemma Encoded.of_rect_zero
    (hΦ : ∀ z:σ → W p s K,Rect z d J (ordShift (center z) Φ) 0) :
    Encoded p d J h wd td Φ :=
  ⟨0, .zero,by simp,fun z => by rw [mul_zero,map_zero]; exact (hΦ z).symm⟩
lemma Encoded.zero:Encoded p d J h wd td (0:Mixed σ s K) :=
  Encoded.of_rect_zero fun _ => by rw [map_zero]; exact Rect.refl _
lemma Encoded.add (hΦ:Encoded p d J h wd td Φ)
    (hΦ':Encoded p d J h wd td Φ') :
    Encoded p d J h wd td (Φ+Φ') := by
  obtain ⟨B,hw,ht,hz⟩ := hΦ
  obtain ⟨B',hw',ht',hz'⟩ := hΦ'
  refine ⟨B+B',hw.add hw',(totalDegree_add ..).trans (max_le ht ht'),fun z => ?_⟩
  rw [mul_add,map_add,map_add]
  exact (hz z).add (hz' z)
lemma Encoded.sum {ι:Type*} {t:Finset ι} {a:ι → Mixed σ s K}
    (ha : ∀ i ∈ t,Encoded p d J h wd td (a i)) :
    Encoded p d J h wd td (∑ i ∈ t,a i) :=
  Finset.sum_induction _ _ (fun _ _ => Encoded.add) Encoded.zero ha
variable [CharP K p]
lemma encoded_term {m:WP σ s K} {w:ℝ} {r:MvPolynomial σ K}
    (hd:d < P p s*(J+1))
    (hm:Deg (wt p) w m)
    (hw:w+P p s*(2*J) ≤ wd)
    (hr:r.totalDegree ≤ td)
    (hdiv : ∀ k:σ →₀ ℕ,k.degree ≤ 2*J → h ∣ hasse k (h*r)) :
    Encoded p d J h wd td (C (m*aeval (basePow p s) (h*r))) := by
  rw [map_mul,taylor,Finset.mul_sum]
  refine Encoded.sum fun k hk => ?_
  rw [← mul_assoc]
  rcases le_or_gt k.degree (2*J) with hk' | hk'
  · obtain ⟨q,hq⟩ := hdiv k hk'
    rw [hq,map_mul,mul_left_comm,mul_assoc]
    refine ⟨_, ?_, ?_,fun _ => .refl _⟩
    · refine (((WittDeg.C hm).mul (.ordinary q)).mul (degree_displacement k)).mono ?_
      rw [add_zero]
      refine le_trans ?_ hw
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hk') P_nonneg)
    · refine (totalDegree_mul ..).trans ?_
      refine le_trans (add_le_add ?_ (totalDegree_disp _ k))
        ((totalDegree_hasse_quot hk hq).trans hr)
      exact (totalDegree_mul ..).trans (by simpa using totalDegree_ordinary (s := s) q)
  · refine Encoded.of_rect_zero fun z => ?_
    rw [map_mul]
    refine ((rect_displacement z hd hk').mul_left _).trans ?_
    rw [mul_zero]; exact Rect.refl _
lemma encoded_residual [Fintype σ]
    {M E:ℝ} {a:MvPolynomial σ K} {R:WP σ s K}
    (hd:d < P p s*(J+1))
    (hM:Deg (wt p) (M*P p s) R)
    (hE:Deg (energy p) E R)
    (ht:a.totalDegree+M ≤ (td:ℝ))
    (hw:E+Fintype.card σ*P p s+P p s*(2*J) ≤ wd)
    (hdiv : ∀ (q:MvPolynomial σ K) (k:σ →₀ ℕ),k.degree ≤ 2*J →
      h ∣ hasse k (h*a*q)) :
    Encoded p d J h wd td (C (aeval (basePow p s) (h*a)*R)) := by
  rw [R.as_sum,Finset.mul_sum,map_sum]
  refine Encoded.sum fun m hm => ?_
  have wn (i:σ × Fin s) : 0 ≤ wt p i := pow_nonneg (Nat.cast_nonneg _) _
  have we (i:σ) (j:Fin s) (hj:j ≠ 0) :
      wt p (i,j) ≤ energy p (i,j) := by
    have hj':1 ≤ j.val := Nat.pos_of_ne_zero fun h' => hj (Fin.ext h')
    exact le_mul_of_one_le_left (wn _) (by exact_mod_cast hj')
  obtain ⟨k,r,hr,hk,heq⟩ := factor_base (P := p^(s-1))
    (pow_pos (Fact.out:p.Prime).pos _) (wt p) (energy p) wn
    (by simp [wt]) (by simp [energy]) we m (R.coeff m)
  rw [heq]
  change Encoded _ _ _ _ _ _ (C (_*(_*aeval (basePow p s) _)))
  rw [mul_left_comm, ← map_mul,mul_assoc h]
  rw [Nat.cast_pow] at hr hk
  refine encoded_term hd (Deg.monomial ?_) hw ?_ ?_
  · exact hr.trans (add_le_add (hE m hm) le_rfl)
  · have hk':(k.degree:ℝ) ≤ M := by
      refine (mul_le_mul_iff_left₀ (P_pos (p := p) (s := s))).mp ?_
      rw [mul_comm]
      exact hk.trans (hM m hm)
    have ht':(a.totalDegree:ℝ)+k.degree ≤ td := (add_le_add le_rfl hk').trans ht
    exact (totalDegree_mul ..).trans
      ((add_le_add le_rfl (totalDegree_monomial_le ..)).trans (by exact_mod_cast ht'))
  · simpa only [← mul_assoc] using hdiv (monomial k 1)
end OAI.ABC.Split
namespace OAI.ABC.Rational.Representatives
open OAI.ABC.Witt OAI.ABC.Count Vanishing Residual MvPolynomial
variable {p s T:ℕ} {ε ρ:ℝ} {σ:Type} {E:ℕ}
private lemma powers_le (h:s*ρ ≤ ε/2) (i:Fin E) :
    let D := T*(p:ℝ)^(s - 1)
    (powers p s ε T i:ℝ) ≤
      max 0 ((((powIdx i:ℝ) - 1)/2 - (3/2)*ε*powIdx i)*D -
        (powIdx i*(s:ℝ))*(ρ*D)) := by
  intro D
  unfold powers quota
  let rate := ((powIdx i:ℝ) - 1)/2 - 2*ε*powIdx i
  by_cases hrate:0 ≤ T*rate
  · apply le_max_of_le_right
    rw [Nat.cast_mul,Nat.cast_pow]
    calc
      _ ≤ (p:ℝ)^(s - 1)*(T*rate) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le hrate) (by positivity)
      _ = rate*D := by dsimp only [D]; ring
      _ ≤ _ := by
        have e := mul_le_mul_of_nonneg_left h
          (show 0 ≤ powIdx i*D by unfold D; positivity)
        dsimp only [rate]
        linarith only [e]
  · rw [Nat.floor_eq_zero.mpr ((not_le.mp hrate).trans zero_lt_one),mul_zero,Nat.cast_zero]
    exact le_max_left _ _
variable [Fact p.Prime]
lemma common_eval (F:Form σ E) (f:WP (Fin 2) s (ZMod p)) (z:σ → ℤ) :
    waeval (p := p) (A := ZMod p) (fun i => z i) (common F f) =
      waeval (p := p) ![eval z (F.a 0),eval z (F.a 1)] f := by
  have hd (g:MvPolynomial σ ℤ) :
      W.map (waeval (p := p) (A := ZMod p) (fun i => z i)) (digitW p s g) = eval z g := by
    rw [digitW,RingHom.comp_apply,map_waeval_expandW_self]
    exact (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z g).symm
  rw [common,algHom_waeval]
  exact waeval_congr (Fin.forall_fin_two.mpr ⟨hd _,hd _⟩) _
section
variable [NeZero s]
private lemma base_digitW_pow (g:MvPolynomial σ ℤ) :
    W.base (digitW p s g)^(p^(s - 1)) = evalU p s g := by
  let q := (iterateFrobenius (WP σ s (ZMod p)) p (s-1)).comp (W.base.comp (digitW p s))
  have h:q = evalU p s := by
    refine MvPolynomial.ringHom_ext' (Subsingleton.elim ..) ?_
    intro j
    simp [q,iterateFrobenius_def,digitW,evalU]
  rw [← h]
  simp [q,iterateFrobenius_def]
end
private lemma adapted_eq (F:Form σ E) (f:WP (Fin 2) s (ZMod p)) (ℓ:Fin 3) :
    waeval ![
        (∏ i,digitW p s (F.g ℓ i)^powIdx i)+digitW p s (discrepancy F.a ℓ),
        digitW p s (F.a (complementCoord ℓ))]
        (pull (p := p) (fromDir ℓ) f) = common F f := by
  have he:(∏ i,digitW p s (F.g ℓ i)^powIdx i) = digitW p s (F.a ℓ) := by
    simp [Form.a]
  rw [waeval_pull,he,fromDir_corrected]
  rfl
section
variable [NeZero s]
lemma jet_rep (stability:StabilityLemma)
    (F:Form σ E) (hp:E < p) (h:s*ρ ≤ ε/2)
    {f:WP (Fin 2) s (ZMod p)}
    (hf:TargetGood (p := p) ε (T*(p:ℝ)^(s - 1)) fromDir f)
    (ℓ:Fin 3) (z:σ → W p s (ZMod p))
    (hz:WLow (wt p) 1 (W.map (shift z) (digitW p s (discrepancy F.a ℓ)))) :
    Jet z (ρ*(T*(p:ℝ)^(s - 1)))
      (common F f)
      ((∏ i,evalU p s (F.g ℓ i)^quota ε T i)*rep F ε ρ T f ℓ) := by
  have eq (i:Fin E) :
      evalU p s (F.g ℓ i)^quota ε T i =
        (W.base (digitW p s (F.g ℓ i)))^powers p s ε T i := by
    rw [powers,pow_mul,base_digitW_pow]
  rw [Finset.prod_congr rfl (fun i _ => eq i), ← adapted_eq F f ℓ,rep,inputs]
  refine jet_substitute ?_ _ _ _ hz
  have less (i:Fin E) : powIdx i < p := (powIdx_le i).trans_lt hp
  exact extract stability powIdx_pos less
    (fun i => (hf.2 ℓ).2 _ (powIdx_pos i) (less i)) (powers_le h)
end
end OAI.ABC.Rational.Representatives
namespace OAI.ABC.Count
open OAI.ABC.Witt MvPolynomial
variable {p s:ℕ} [Fact p.Prime] {R:Type*} [CommRing R]
  {f:WP (Fin 2) s R} {d:ℝ}
lemma slotwise_pull (c:Matrix (Fin 2) (Fin 2) (W p s R)) (i:Fin 2) :
    WHomog (wt p) 1 ((c.map (W.map C)).mulVec wx i) := by
  rw [← zero_add (1:ℝ)]
  exact WHomog.sum fun _ _ => WHomog.map_C.mul WHomog.wx
lemma deg_pull (c:Matrix (Fin 2) (Fin 2) (W p s R)) (hf:Deg (wt p) d f) :
    Deg (wt p) d (pull c f) :=
  hf.waeval_wt fun i => (slotwise_pull c i).deg
lemma homog_pull (c:Matrix (Fin 2) (Fin 2) (W p s R)) (hf:Homog (wt p) d f) :
    Homog (wt p) d (pull c f) :=
  hf.waeval_wt (slotwise_pull c)
lemma energy_pull [CharP R p] (c:Matrix (Fin 2) (Fin 2) (W p s R))
    (hf:Deg (energy p) d f) :
    Deg (energy p) d (pull c f) :=
  hf.waeval_energy fun _ => WEnergy.sum fun _ _ => WEnergy.map_C.mul WEnergy.wx
end OAI.ABC.Count
namespace OAI.ABC.Residual
open OAI.ABC.Witt OAI.ABC.Count
variable {p s:ℕ} {R ι:Type*} [CommRing R] [Fintype ι]
  {e:ι → ℕ} {f:WP (Fin 2) s R} {D:ℝ}
lemma deg_cheaper {x y d:ℝ}
    (hy:0 ≤ y) (hx:x ≤ y)
    (hf:Deg (wt p) D f) (hf':Low (xWt p) d f) :
    Deg (scaledWt p ![x,y]) (y*D - (y - x)*d) f := by
  rw [show scaledWt p (s := s) ![x,y] =
    y • wt p - (y - x) • xWt p by
      funext ⟨i,j⟩
      fin_cases i <;> simp [scaledWt,xWt]
      ring]
  exact (hf.scaled hy).sub_weight (hf'.scaled (sub_nonneg.mpr hx))
variable [Fact p.Prime]
lemma deg_formal {g:ι → ℝ} {x y:ℝ}
    (hf:Deg (scaledWt p ![x,y]) D f)
    (hg : ∑ i,e i*g i ≤ x) :
    Deg (scaledWt p (Var.assign g x y)) D (formal p e f) := by
  apply hf.waeval_scaled
  refine Fin.forall_fin_two.mpr ⟨?_,WDeg.wx_scaled⟩
  refine WDeg.add (WDeg.mono ?_ hg) WDeg.wx_scaled
  exact WDeg.prod fun i _ => WDeg.wx_scaled.pow _
lemma deg_formal_energy [CharP R p]
    (hf:Deg (energy p) D f) :
    Deg (energy p) D (formal p e f) := by
  apply hf.waeval_energy
  refine Fin.forall_fin_two.mpr ⟨?_,WEnergy.wx⟩
  refine WEnergy.add ?_ WEnergy.wx
  exact WEnergy.prod fun i _ => WEnergy.wx.pow _
variable [NeZero s]
lemma deg_residual_cheaper {g:ι → ℝ} {x y d c:ℝ}
    (hy:0 ≤ y) (hx:x ≤ y) (hc:x ≤ c)
    (hf:Deg (wt p) D f) (hf':Low (xWt p) d f)
    (hg : ∑ i,e i*g i ≤ x) (r:ℝ) (b:ι → ℕ) :
    Deg (scaledWt p (Var.assign g c y))
      (y*D - (y - x)*d+(c - x)*r - ∑ i,b i*g i)
      (residual p r e b f) :=
  deg_residual_scaled (deg_formal (deg_cheaper hy hx hf hf') hg) hc _ _
lemma deg_residual_energy [CharP R p]
    (hf:Deg (energy p) D f) (r:ℝ) (b:ι → ℕ) :
    Deg (energy p) D (residual p r e b f) := by
  simpa [Var.base,energy] using
    deg_residual (deg_formal_energy (e := e) hf) r b
end OAI.ABC.Residual
namespace OAI.ABC.Vanishing
open MvPolynomial OAI.ABC.Witt OAI.ABC.Count
section
variable {p s:ℕ} [Fact p.Prime] {σ R:Type} [CommRing R]
variable {d:ℝ} {f:WP (Fin 2) s R}
private lemma degree_left {τ:Type} (w:τ → ℝ) (x:W p s (MvPolynomial σ R)) :
    WDeg (Sum.elim 0 w) 0 (W.map (rename Sum.inl) x) := by
  intro j
  rw [zero_mul,W.slot_map]
  have h:Deg 0 0 (x.slot j) := fun m _ => (Witt.weight_zero m).le
  exact h.rename fun _ => le_rfl
lemma deg_extract {ι:Type} {f:WP ι s R} (hf:Deg (wt p) d f)
    (u:W p s (MvPolynomial σ R)) (δ:ι → W p s (MvPolynomial σ R)) (m:σ →₀ ℕ) :
    Deg (wt p) d (extract u δ m f) := by
  rw [extract, ← sub_zero d, ← Witt.weight_zero m]
  refine (hf.waeval_wt (fun i => ?_)).coeffL m
  refine WDeg.add ?_ ((degree_left _ _).mono zero_le_one)
  rw [← zero_add (1:ℝ)]
  refine (degree_left _ _).mul ?_
  intro j
  rw [one_mul,W.slot_map,slot_wx,rename_X]
  exact Deg.X le_rfl
lemma deg_affine (hf:Deg (wt p) d f) : Deg (wt p) d (affine p f) :=
  hf.waeval_wt (Fin.forall_fin_two.mpr ⟨WDeg.wx,WDeg.one.mono zero_le_one⟩)
end
section
variable {p s:ℕ} {σ R:Type} [CommRing R]
variable {d:ℝ} {f:WP (Fin 2) s R}
variable {w:σ → ℝ}
lemma low_waeval (hf:Low (xWt p) d f) (hw : ∀ i,0 ≤ w i)
    {x:Fin 2 → W p s (MvPolynomial σ R)} (hx:WLow w 1 (x 0)) :
    Low w d (waeval x f) := by
  refine hf.waeval fun i j => ?_
  by_cases h:i = 0
  · subst i
    simpa [xWt,wt] using hx j
  · rw [xWt,if_neg h]
    exact Low.any hw
end
section
variable {p s:ℕ} [Fact p.Prime] {σ R:Type} [CommRing R]
variable {d:ℝ} {f:WP (Fin 2) s R}
variable {w:σ → ℝ}
private lemma low_left {τ:Type} {x:W p s (MvPolynomial σ R)}
    {v:τ → ℝ} (hx:WLow w d x) :
    WLow (Sum.elim w v) d (W.map (rename Sum.inl) x) := by
  intro j
  rw [W.slot_map]
  exact (hx j).rename fun _ => le_rfl
section
variable {u:W p s (MvPolynomial σ R)} {δ:Fin 2 → W p s (MvPolynomial σ R)}
variable {m:σ →₀ ℕ}
lemma low_extract (hf:Low (xWt p) d f) (hw : ∀ i,0 ≤ w i)
    (hδ:WLow w 1 (δ 0)) :
    Low (xWt p) (d - Finsupp.weight w m) (extract u δ m f) := by
  have h : ∀ i,0 ≤ Sum.elim w (xWt (s := s) p) i := by
    rintro (i | i)
    · exact hw i
    · change 0 ≤ xWt p i
      unfold xWt
      split
      · exact wt_nonneg _ _
      · exact le_rfl
  refine (low_waeval hf h ?_).coeffL m
  refine WLow.add ?_ (low_left hδ)
  rw [← zero_add (1:ℝ)]
  refine (WLow.any h).mul ?_
  intro j
  rw [one_mul,W.slot_map,slot_wx,rename_X]
  exact Low.X (by simp [xWt,wt])
variable [NeZero s] [CharP R p]
private lemma low_product_waeval {e:ℕ} (he:0 < e) (hep:e < p)
    (hf:Low xBase d (powX p e f)) (hw : ∀ i,0 ≤ w i)
    {x:Fin 2 → W p s (MvPolynomial σ R)} {g z Δ:W p s (MvPolynomial σ R)}
    (hx:x 0 = g^e*z+Δ) (hg:Low w 1 (W.base g)) (hΔ:WLow w (e*s) Δ) :
    Low w d (waeval x f) := by
  rw [show x = ![g^e*z+Δ,x 1] from funext (Fin.forall_fin_two.mpr ⟨hx,rfl⟩)]
  exact stability hw he hep hf hg hΔ
lemma low_powX_extract {e:ℕ} (he:0 < e) (hep:e < p)
    (hf:Low xBase d (powX p e f)) (hw : ∀ i,0 ≤ w i) (hδ:WLow w 1 (δ 0)) :
    Low xBase (d - e*s*Finsupp.weight w m) (powX p e (extract u δ m f)) := by
  have hes:0 ≤ (e:ℝ)*s := by positivity
  have h : ∀ i,0 ≤ Sum.elim (((e:ℝ)*s) • w) (xBase (s := s)) i := by
    rintro (i | i)
    · exact mul_nonneg hes (hw i)
    · change 0 ≤ xBase i
      unfold xBase
      split <;> positivity
  rw [powX,waeval_extract_poly, ← Witt.weight_smul]
  refine (low_product_waeval he hep hf h (g := W.map (rename Sum.inr) (wx 0))
    (z := W.map (rename Sum.inl) u) (Δ := W.map (rename Sum.inl) (δ 0)) ?_ ?_ ?_).coeffL m
  · rw [Matrix.cons_val_zero,map_pow,mul_comm]
  · rw [W.base_map,base_wx,rename_X]
    exact Low.X (by simp [xBase])
  · exact low_left (by simpa using hδ.scaled hes)
end
variable [NeZero s] {ε D L:ℝ}
variable (p) in
def WithLoss (ε D L:ℝ) (f:WP (Fin 2) s R) : Prop :=
  Low (xWt p) ((1/2 - ε/4)*D - L) f ∧
    ∀ e:ℕ,0 < e → e < p →
      Low xBase ((((e:ℝ) - 1)/2 - ε*e)*D - e*s*L) (powX p e f)
lemma start_loss (hf:Strong p ε D f) : WithLoss p ε D 0 f :=
  ⟨by rw [sub_zero]; exact hf.1,fun e he _ => by rw [mul_zero,sub_zero]; exact hf.2 e he⟩
lemma end_loss (hf:WithLoss p ε D L f)
    (hL:0 ≤ L) (h:2*(s:ℝ)*L ≤ ε*D) :
    DirGood p ε D f := by
  refine ⟨hf.1.mono ?_,fun e he hep => (hf.2 e he hep).mono ?_⟩
  · have hs:1 ≤ (s:ℝ) := Nat.one_le_cast.mpr NeZero.one_le
    linarith only [h,hL,mul_le_mul_of_nonneg_right hs hL]
  · linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) e)]
variable [CharP R p]
lemma loss_extract (hf:WithLoss p ε D L f) (hw : ∀ i,0 ≤ w i)
    (u:W p s (MvPolynomial σ R)) {δ:Fin 2 → W p s (MvPolynomial σ R)}
    (hδ:WLow w 1 (δ 0)) (m:σ →₀ ℕ) :
    WithLoss p ε D (L+Finsupp.weight w m) (extract u δ m f) := by
  constructor
  · rw [← sub_sub]
    exact low_extract hf.1 hw hδ
  intro e he hep
  rw [mul_add, ← sub_sub]
  exact low_powX_extract he hep (hf.2 e he hep) hw hδ
lemma loss_slice (hf:WithLoss p ε D L f) (n:Unit × Fin s →₀ ℕ) :
    WithLoss p ε D L (slice p n f) := by
  rw [← add_zero L, ← Witt.weight_zero n]
  exact loss_extract hf (fun _ => le_rfl) _ WLow.zero n
lemma loss_pull_extract {c:Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d:Matrix (Fin 2) (Fin 2) (W p s R),c*d = 1)
    (hf:WithLoss p ε D L (pull c f)) (hw : ∀ i,0 ≤ w i)
    (u:W p s (MvPolynomial σ R)) {δ:Fin 2 → W p s (MvPolynomial σ R)}
    (hδ : ∀ i,WLow w 1 (δ i)) (m:σ →₀ ℕ) :
    WithLoss p ε D (L+Finsupp.weight w m) (pull c (extract u δ m f)) := by
  obtain ⟨d,hd⟩ := hc
  let η := (d.map (W.map C)).mulVec δ
  have hη:(c.map (W.map C)).mulVec η = δ := by
    unfold η
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul,hd,
      Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mulVec]
  rw [pull_extract _ _ _ hη]
  refine loss_extract hf hw u ?_ m
  unfold η Matrix.mulVec dotProduct
  refine WLow.sum fun i _ => ?_
  change WLow w 1 (W.map C (d 0 i)*δ i)
  rw [← zero_add (1:ℝ)]
  exact WLow.map_C.mul (hδ i)
lemma loss_pull_scaledDiff {c:Matrix (Fin 2) (Fin 2) (W p s R)}
    (hc : ∃ d:Matrix (Fin 2) (Fin 2) (W p s R),c*d = 1)
    (hf:WithLoss p ε D 0 (pull c f))
    (v:W p s R) (n:Unit × Fin s →₀ ℕ) :
    WithLoss p ε D (Finsupp.weight (wt p) n) (pull c (scaledDiff v n f)) := by
  rw [scaledDiff, ← zero_add (Finsupp.weight ..)]
  refine loss_pull_extract hc hf (wt_nonneg p) _ ?_ n
  exact Fin.forall_fin_two.mpr ⟨WLow.wx,WLow.zero⟩
end
end OAI.ABC.Vanishing
namespace OAI.ABC.Witt
open MvPolynomial
section
variable {p s:ℕ} [Fact p.Prime] {σ τ R:Type*} [CommRing R]
variable {w:σ → ℝ} {d:ℝ}
private lemma expandW_monomial_scaled
    (m:σ →₀ ℕ) (r:W p s R) :
    WHomog (scaledWt p w) (Finsupp.weight w m)
      (expandW (monomial m r)) := by
  rw [monomial_eq,map_mul,expandW_C, ← zero_add (Finsupp.weight w m)]
  apply WHomog.map_C.mul
  simp only [Finsupp.prod,map_prod,map_pow,expandW_X,
    Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul]
  exact WHomog.prod fun i _ => WHomog.wx_scaled.pow _
section
variable {f:MvPolynomial σ (W p s R)}
lemma Deg.expandW_scaled (hf:Deg w d f) :
    WDeg (scaledWt p w) d (expandW f) := by
  rw [as_sum f,map_sum]
  exact WDeg.sum fun m hm => (expandW_monomial_scaled m _).deg.mono (hf _ hm)
end
end
section
variable {p s:ℕ} {σ τ R:Type*} [CommRing R]
variable {w:σ → ℝ} {d:ℝ}
private lemma scaledWt_one:scaledWt p (σ := σ) (s := s) 1 = wt p := by
  funext; simp [scaledWt]
end
section
variable {p s:ℕ} [Fact p.Prime] {σ τ R:Type*} [CommRing R]
variable {w:σ → ℝ} {d:ℝ}
section
variable {f:MvPolynomial σ (W p s R)}
protected lemma Deg.expandW (hf:Deg 1 d f) :
    WDeg (wt p) d (expandW f) := by
  simpa [scaledWt_one] using hf.expandW_scaled
end
protected lemma WEnergy.expandW [CharP R p] (f:MvPolynomial σ (W p s R)) :
    WEnergy (energy p) (expandW f) := by
  induction f using MvPolynomial.induction_on with
  | C => rw [expandW_C]; exact WEnergy.map_C
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | mul_X f i hf => rw [map_mul,expandW_X]; exact hf.mul WEnergy.wx
end
section
variable {p s:ℕ} {σ τ R:Type*} [CommRing R]
variable {w:σ → ℝ} {d:ℝ}
lemma Deg.to_energy [NeZero s] {f:WP σ s R} (hf:Deg (wt p) d f) :
    Deg (energy p) (((s:ℝ) - 1)*d) f := by
  have hs:0 ≤ (s:ℝ) - 1 :=
    sub_nonneg.mpr (Nat.one_le_cast.mpr (NeZero.one_le (n := s)))
  refine (hf.scaled hs).mono_weight fun i =>
    mul_le_mul_of_nonneg_right ?_ (wt_nonneg p i)
  rw [le_sub_iff_add_le]
  exact_mod_cast i.2.isLt
end
section
variable {p s:ℕ} [Fact p.Prime] {σ τ R:Type*} [CommRing R]
variable {w:σ → ℝ} {d:ℝ}
lemma WLow.expandW_shift_sub (f:MvPolynomial σ (W p s R))
    (z:σ → W p s R) :
    WLow (wt p) 1 (W.map (shift z) (expandW f) - W.map C (eval z f)) := by
  induction f using MvPolynomial.induction_on with
  | C =>
    rw [expandW_C,W.algHom_map_C,algebraMap_eq,eval_C,sub_self]
    exact WLow.zero
  | add f g hf hg =>
    rw [map_add,map_add,map_add,map_add,add_sub_add_comm]
    exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul,expandW_X,map_mul,map_shift_wx,map_mul,eval_X,map_mul,
      mul_add,add_sub_right_comm, ← sub_mul]
    apply WLow.add
    · rw [← add_zero (1:ℝ)]
      exact hf.mul WLow.map_C
    · rw [← zero_add (1:ℝ)]
      exact (WLow.any (wt_nonneg p)).mul WLow.wx
lemma WLow.expandW_shift {f:MvPolynomial σ (W p s R)}
    {z:σ → W p s R} (h:eval z f = 0) :
    WLow (wt p) 1 (W.map (shift z) (expandW f)) := by
  simpa [h] using WLow.expandW_shift_sub f z
end
end OAI.ABC.Witt
namespace OAI.ABC.Witt
open MvPolynomial
variable {σ R:Type*} [CommRing R] {p s:ℕ} [Fact p.Prime]
lemma exists_jet_rep (z:σ → W p s R) (d:ℝ) (f:WP σ s R) :
    ∃ g,Deg (wt p) d g ∧ Jet z d g f := by
  let P := fun m:σ × Fin s →₀ ℕ => Finsupp.weight (wt p) m ≤ d
  refine ⟨shift (-z) (keep P (shift z f)),Deg.shift (onSupp_keep P _) _, ?_⟩
  classical
  refine Jet.iff_coeff.mpr fun m hm => ?_
  rw [shift_shift_neg,coeff_keep,if_pos (show P m from hm)]
variable {z:σ → W p s R} {d:ℝ} {f:WP σ s R}
lemma jet_pow_zero (hf:waeval z f = 0) {n:ℕ} (hn:d < n) :
    Jet z d (f^n) 0 := by
  rw [Jet,sub_zero,map_pow]
  have hl:Low (wt p) 1 (shift z f) := by
    intro m hm
    have hm':m.degree ≠ 0 := fun h => mem_support_iff.mp hm
      (by rw [m.degree_eq_zero_iff.mp h, ← constantCoeff_eq,constantCoeff_shift,hf])
    refine le_trans ?_ (weight_mono (w := 1) (one_le_wt p) m)
    rw [weight_one,Nat.one_le_cast]
    exact Nat.pos_of_ne_zero hm'
  exact (hl.pow n).high (by simpa using hn)
lemma exists_jet_inverse (hf:IsUnit (waeval z f)) (d:ℝ) :
    ∃ g,Deg (wt p) d g ∧ Jet z d (f*g) 1 := by
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hf
  obtain ⟨n,hn⟩ := exists_nat_gt d
  let r := 1 - f*C a
  have hr:waeval z r = 0 := by simp [r,ha]
  obtain ⟨g,hdeg,hg⟩ := exists_jet_rep z d
    (C a * ∑ i ∈ Finset.range n,r^i)
  refine ⟨g,hdeg,(hg.mul_left f).trans ?_⟩
  rw [← mul_assoc,show f*C a = 1 - r by rw [sub_sub_cancel],mul_neg_geom_sum]
  simpa only [sub_zero] using (Jet.refl 1).sub (jet_pow_zero hr hn)
end OAI.ABC.Witt
namespace OAI.ABC.Witt
open MvPolynomial
section
variable {σ R:Type*} [CommRing R] {p s:ℕ}
variable {f g:WP σ s R} {d:ℝ}
private lemma scaledWt_one_translate:scaledWt (σ := σ) (s := s) p 1 = wt p := by
  funext i; simp [scaledWt]
end
section
variable {σ R:Type*} [CommRing R] {p s:ℕ} [Fact p.Prime]
variable {f g:WP σ s R} {d:ℝ}
section
variable {v:σ → ℝ}
private lemma coadd_aux (i:σ) :
    WHomog (Sum.elim (scaledWt p v) (scaledWt p v)) (v i)
      (W.map (rename Sum.inr) (wx (p := p) (s := s) (R := R) i) +
        W.map (rename Sum.inl) (wx i)) := by
  apply WHomog.add <;> intro j <;> rw [W.slot_map,slot_wx,rename_X] <;> exact Homog.X rfl
lemma Deg.coadd_scaled (hf:Deg (scaledWt p v) d f) :
    Deg (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).deg
lemma Low.coadd_scaled (hf:Low (scaledWt p v) d f) :
    Low (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => (coadd_aux i).low
lemma Homog.coadd_scaled (hf:Homog (scaledWt p v) d f) :
    Homog (Sum.elim (scaledWt p v) (scaledWt p v)) d (coadd p f) :=
  hf.waeval_scaled fun i => coadd_aux i
lemma Deg.invDeriv_scaled (hf:Deg (scaledWt p v) d f) (m:σ × Fin s →₀ ℕ) :
    Deg (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
lemma Low.invDeriv_scaled (hf:Low (scaledWt p v) d f) (m:σ × Fin s →₀ ℕ) :
    Low (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
lemma Homog.invDeriv_scaled (hf:Homog (scaledWt p v) d f) (m:σ × Fin s →₀ ℕ) :
    Homog (scaledWt p v) (d - Finsupp.weight (scaledWt p v) m) (invDeriv p m f) :=
  hf.coadd_scaled.coeffL m
end
protected lemma Deg.invDeriv (hf:Deg (wt p) d f) (m:σ × Fin s →₀ ℕ) :
    Deg (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_translate] at hf ⊢
  exact hf.invDeriv_scaled m
protected lemma Low.invDeriv (hf:Low (wt p) d f) (m:σ × Fin s →₀ ℕ) :
    Low (wt p) (d - Finsupp.weight (wt p) m) (invDeriv p m f) := by
  rw [← scaledWt_one_translate] at hf ⊢
  exact hf.invDeriv_scaled m
end
end OAI.ABC.Witt
namespace OAI.ABC.Count
open OAI.ABC.Witt MvPolynomial
section
variable {p s:ℕ} [Fact p.Prime]
variable {R:Type*} [CommRing R] {f:WP (Fin 2) s R} {ε D L:ℝ}
lemma homog_pow (hf:Homog (wt p) D f) (e:ℕ) :
    Homog (powWt p e) (e*D) (powX p e f) := by
  have h0:WHomog (powWt p e) 1
      (wx 0:W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul,slot_wx]
    exact Homog.X (by simp [powWt,wt])
  refine (hf.scaled (e:ℝ)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,slot_wx]
    exact Homog.X (by simp [powWt])
lemma low_pow (hf:Low (xWt p) D f) (e:ℕ) :
    Low (xWt p) (e*D) (powX p e f) := by
  have h0:WLow (xWt p) 1
      (wx 0:W p s (WP (Fin 2) s R)) := by
    intro j
    rw [one_mul,slot_wx]
    exact Low.X (by simp [xWt,wt])
  refine (hf.scaled (Nat.cast_nonneg e)).waeval ?_
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · intro j
    simpa [xWt,wt] using h0.pow e j
  · intro j
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero,slot_wx]
    exact Low.X (by simp [xWt])
variable [CharP R p]
lemma energy_pow (hf:Deg (energy p) D f) (e:ℕ) :
    Deg (energy p) D (powX p e f) :=
  hf.waeval_energy (Fin.forall_fin_two.mpr ⟨WEnergy.wx.pow e,WEnergy.wx⟩)
end
section
variable {p s:ℕ}
variable {R:Type*} [CommRing R] {f:WP (Fin 2) s R} {ε D L:ℝ}
variable [CharP R p]
variable [NeZero s]
lemma xBase_eq (m:Exps s) :
    Finsupp.weight xBase m = (m (0,0) : ℝ) := by
  have hw:(xBase:Slot s → ℝ) = Pi.single (0,0) 1 := by
    ext i; simp [xBase,Pi.single_apply]
  rw [hw,Finsupp.weight_single_index,nsmul_eq_mul,mul_one]
end
section
variable {p s:ℕ} [Fact p.Prime]
variable {R:Type*} [CommRing R] {f:WP (Fin 2) s R} {ε D L:ℝ}
variable [CharP R p]
variable [NeZero s]
lemma strong_of_vanish (hε:0 < ε) (hD:0 ≤ D)
    (hd:Homog (wt p) D f) (henergy:Deg (energy p) L f)
    (h : ∀ e m,Violation p ε D L e m → (powX p e f).coeff m = 0) :
    Strong p ε D f := by
  have hok (e) (he:0 < e) (m) (hm:m ∈ (powX p e f).support) :
      ¬ (if e = 1 then Finsupp.weight (xWt p) m < target ε D
        else e*target ε D ≤ Finsupp.weight (xWt p) m ∧ (m (0,0):ℝ) < charge ε D e) :=
    fun hbad => (mem_support_iff.mp hm) (h e m
      ⟨he,homog_pow hd e m hm,energy_pow henergy e m hm,hbad⟩)
  have hx:Low (xWt p) (target ε D) f := by
    intro m hm
    exact le_of_not_gt fun hbad => hok 1 zero_lt_one m (by simpa using hm) (by simpa using hbad)
  refine ⟨hx,fun e he m hm => ?_⟩
  change charge ε D e ≤ Finsupp.weight xBase m
  rw [xBase_eq]
  by_cases he':e = 1
  · subst e
    apply le_trans _ (Nat.cast_nonneg _)
    simpa [charge] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) hD
  · have := hok e he m hm
    rw [if_neg he'] at this
    exact le_of_not_gt fun hbad => this ⟨low_pow hx e m hm,hbad⟩
universe u
lemma recipe {K:ℝ} {T:ℕ}
    (hD:D = T*(p:ℝ)^(s-1)) (hscale:120*K ≤ (ε*Real.log s)^2)
    (hs:2 ≤ s) (hT:s^6 ≤ T) (hε:0 < ε) (hε':ε ≤ 1/100) (hK:1 ≤ K) :
    ∃ (U:Finset (Fin 2 × Fin s →₀ ℕ)) (B:Finset (ℕ × (Fin 2 × Fin s →₀ ℕ))),
      K*B.card < U.card ∧
      (∀ m ∈ U,Finsupp.weight (wt p) m = D) ∧
      ∀ {R:Type u} [CommRing R] [CharP R p] (f:WP (Fin 2) s R),f.support ⊆ U →
        ∀ c:Matrix (Fin 2) (Fin 2) (W p s R),
          (∀ q ∈ B,(powX p q.1 (pull c f)).coeff q.2 = 0) →
          Strong p ε D (pull c f) := by
  let d := T*p^(s-1)
  have hDd:D = (d:ℝ) := by simp [d,hD]
  rw [hDd]
  have hd:s^2*p^(s-1) ≤ d := Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (by omega:0 < s) (by decide:2 ≤ 6)).trans hT)
  obtain ⟨L,U,B,hcount,hU,hB⟩ := packing (Fact.out (p := p.Prime)).pos hs hε hε' hK hscale hd
  refine ⟨U,B,hcount,fun m hm => (hU m hm).1, ?_⟩
  intro R _ _ f hf c h
  apply strong_of_vanish (L:=L) hε (Nat.cast_nonneg _)
  · exact homog_pull c (fun m hm => (hU m (hf hm)).1)
  · exact energy_pull c (fun m hm => (hU m (hf hm)).2)
  · exact fun e m hbad => h (e,m) ((hB e m).mp hbad)
end
end OAI.ABC.Count
namespace OAI.ABC.Vanishing
open OAI.ABC.Witt OAI.ABC.Count MvPolynomial
section Powers
variable {p s:ℕ} [Fact p.Prime] [NeZero s] {R ι:Type*} [CommRing R]
variable {ε D:ℝ} {f:WP (Fin 2) s R}
lemma DirGood.pow (hf:DirGood p ε D f) (n:ℕ) : DirGood p ε (n*D) (f^n) := by
  constructor
  · rw [mul_left_comm]; exact hf.1.pow n
  intro e he hep
  rw [mul_left_comm,map_pow]
  exact (hf.2 e he hep).pow n
lemma TargetGood.pow {c:ι → Matrix (Fin 2) (Fin 2) (W p s R)}
    (hf:TargetGood ε D c f) (n:ℕ) :
    TargetGood ε (n*D) c (f^n) :=
  ⟨hf.1.pow n,fun i => by rw [map_pow]; exact (hf.2 i).pow n⟩
end Powers
lemma target_of_aux_bad (aux:AuxBound) (bad:Zero.BadBound) :
    TargetLemma := by
  intro s T₀ _ ε ι _ hs hs' hT₀ hε hε' hbudget
  filter_upwards [bad s T₀] with p hp
  intro _ K _ _ _ c hc
  let P := (p:ℝ)^(s-1)
  let D:ℝ := T₀*P
  obtain ⟨f₀,hne,hd,hstrong⟩ :=
    aux (show D = _ from rfl) hs hs' hT₀ hε hε' c
  obtain ⟨n,hn⟩ := exists_slice p hne
  let f := slice p n f₀
  have hd':Deg (wt p) D f := deg_extract hd.deg _ _ _
  have hf i:WithLoss p ε D 0 (pull (c i) f) := by
    rw [pull_slice]
    exact loss_slice (start_loss (hstrong i)) n
  obtain ⟨S,hcard,hS⟩ := hp (affine p f) hn (deg_affine hd')
  refine ⟨S,hcard, ?_⟩
  intro x y hy hxy
  obtain ⟨v,hv⟩ := ((W.isUnit_iff y).mpr hy.isUnit).exists_left_inv
  let z:Unit → W p s K := fun _ => v*x
  have hr:x.slot 0/y.slot 0 = (z ()).slot 0 := by
    rw [div_eq_iff hy, ← W.base_apply, ← W.base_apply, ← W.base_apply, ← map_mul]
    dsimp only [z]
    rw [mul_right_comm,hv,one_mul]
  have hnot : ¬ Low (wt p) P (shift z (affine p f)) := by
    intro h
    apply hxy
    rw [hr]
    exact hS z h
  simp only [Low,OnSupp,mem_support_iff,not_forall,not_le] at hnot
  obtain ⟨m,hm,hw⟩ := hnot
  let f₁ := scaledDiff v m f
  have htarget:waeval ![x,y] f₁ ≠ 0 := by
    rw [waeval_scaledDiff _ _ _ hv]
    exact hm
  have hgood:TargetGood ε D c f₁ := by
    refine ⟨deg_extract hd' _ _ _,fun i =>
      end_loss (loss_pull_scaledDiff (hc i) (hf i) v m) (Witt.weight_nonneg (wt_nonneg p) m) ?_⟩
    unfold D
    rw [← mul_assoc ε]
    exact mul_le_mul hbudget hw.le (Witt.weight_nonneg (wt_nonneg p) m) (by positivity)
  rintro T ⟨k,rfl⟩
  refine ⟨f₁^k, ?_, ?_⟩
  · rw [mul_comm T₀,Nat.cast_mul,mul_assoc]
    exact hgood.pow k
  · rw [map_pow]
    exact pow_ne_zero k htarget
end OAI.ABC.Vanishing
namespace OAI.ABC.Rational.Representatives
open OAI.ABC.Witt Residual Vanishing OAI.ABC.Count MvPolynomial
variable {σ:Type} {E:ℕ}
variable (F:Form σ E)
private def rate (ℓ:Fin 3) : ℝ :=
  if ℓ = 0 then F.k ℓ else F.K
private lemma rate_le (ℓ:Fin 3) : rate F ℓ ≤ F.K := by
  unfold rate
  split
  · exact_mod_cast F.k_le ℓ
  · exact le_rfl
private lemma k_le_rate (ℓ:Fin 3) :
    ∑ i,powIdx i*(F.n ℓ i:ℝ) ≤ rate F ℓ := by
  unfold rate
  split
  · simp [Form.k]
  · exact_mod_cast F.bound ℓ
private lemma deg_a (ℓ:Fin 3) : Deg 1 F.K (F.a ℓ) := by
  refine Deg.mono ?_ ((k_le_rate F ℓ).trans (rate_le F ℓ))
  exact Deg.prod fun i _ => ((deg_one_nat_iff _).mpr (F.deg ℓ i)).pow _
private lemma deg_discrepancy (ℓ:Fin 3) :
    Deg 1 (rate F ℓ) (discrepancy F.a ℓ) := by
  unfold discrepancy
  split
  · subst ℓ
    rw [rate,if_neg (by decide)]
    exact ((deg_a F 0).add (deg_a F 1)).sub (deg_a F 2)
  · exact Deg.zero
private lemma mu_eq (ℓ:Fin 3) (ε:ℝ) :
    F.mu ε ℓ = F.K - ((F.K:ℝ) - rate F ℓ)*(1/2 - ε) := by
  unfold Form.mu rate
  split
  · subst ℓ; rfl
  · ring
variable {p s:ℕ} [Fact p.Prime]
private lemma deg_digitW {a:MvPolynomial σ ℤ} {d:ℝ} (ha:Deg 1 d a) :
    WDeg (wt p) d (digitW p s a) :=
  (ha.map _).expandW
private lemma deg_inputs (ℓ:Fin 3) (i:Var (Fin E)) :
    WDeg (wt p) (Var.assign (fun j => (F.n ℓ j:ℝ)) (rate F ℓ) F.K i)
      (inputs p s F ℓ i) := by
  cases i
  · exact deg_digitW ((deg_one_nat_iff _).mpr (F.deg ℓ _))
  · exact deg_digitW (deg_discrepancy F ℓ)
  · exact deg_digitW (deg_a F _)
private lemma energy_digitW (a:MvPolynomial σ ℤ) :
    WEnergy (energy p) (digitW p s a) :=
  WEnergy.expandW _
private lemma energy_inputs (ℓ:Fin 3) (i:Var (Fin E)) :
    WEnergy (energy p) (inputs p s F ℓ i) := by
  cases i <;> exact energy_digitW _
variable [NeZero s] {f:WP (Fin 2) s (ZMod p)} {ε ρ:ℝ} {T:ℕ}
lemma deg_rep (ℓ:Fin 3)
    (hf:Deg (wt p) (T*(p:ℝ)^(s - 1))
      (pull (p := p) (fromDir ℓ) f))
    (hf':Low (xWt p) ((1/2 - ε)*(T*(p:ℝ)^(s - 1)))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (wt p) ((F.mu ε ℓ*T - ∑ i,(quota ε T i:ℝ)*F.n ℓ i) *
      (p:ℝ)^(s - 1)) (rep F ε ρ T f ℓ) := by
  unfold rep
  refine Deg.waeval_scaled ?_ (deg_inputs F ℓ)
  refine Deg.mono (deg_residual_cheaper (by positivity) (rate_le F ℓ) le_rfl hf hf'
    (k_le_rate F ℓ) _ _) ?_
  apply le_of_eq
  conv_rhs => rw [mu_eq,sub_mul,Finset.sum_mul]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro i _
    rw [powers,Nat.cast_mul,Nat.cast_pow]
    ring
lemma energy_rep (ℓ:Fin 3)
    (hf:Deg (wt p) (T*(p:ℝ)^(s - 1))
      (pull (p := p) (fromDir ℓ) f)) :
    Deg (energy p) (((s:ℝ) - 1)*(T*(p:ℝ)^(s - 1)))
      (rep F ε ρ T f ℓ) := by
  unfold rep
  exact (deg_residual_energy hf.to_energy _ _).waeval_energy (energy_inputs F ℓ)
end OAI.ABC.Rational.Representatives
namespace OAI.ABC.Rational
open OAI.ABC.Witt MvPolynomial Split
variable {σ:Type} {p s:ℕ} [Fact p.Prime] [NeZero s]
private lemma encoded_prod [Fintype σ] {K τ:Type} [Field K] [CharP K p] [Fintype τ]
    {g:τ → MvPolynomial σ K} {b n:τ → ℕ} {R:WP σ s K}
    {J:ℕ} {d M E wd:ℝ}
    (hg : ∀ e,(g e).totalDegree ≤ n e)
    (hd:d < P p s*(J+1))
    (hM:Deg (wt p) ((M - ∑ e,(b e:ℝ)*n e)*P p s) R)
    (hE:Deg (energy p) E R)
    (hw:E+Fintype.card σ*P p s+P p s*(2*J) ≤ wd) :
    let b' (e:τ) := b e - 2*J
    let H:ℕ := ∑ e,b' e*n e
    Encoded p d J (∏ e,g e^b' e) wd ⌈M - H⌉₊
      (C ((∏ e,aeval (basePow p s) (g e)^b e)*R)) := by
  intro b' H
  let h := ∏ e,g e^b' e
  let a := ∏ e,g e^(b e - b' e)
  have hb (e:τ) : b' e ≤ b e := Nat.sub_le ..
  have ha:h*a = ∏ e,g e^b e := by
    unfold h a
    simp only [← Finset.prod_mul_distrib, ← pow_add,Nat.add_sub_cancel' (hb _)]
  have ht:H+a.totalDegree ≤ ∑ e,b e*n e := by
    refine le_trans (add_le_add le_rfl (totalDegree_finsetProd ..)) ?_
    unfold H
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    refine le_trans (add_le_add le_rfl
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hg e)))) ?_
    rw [← add_mul,Nat.add_sub_cancel' (hb e)]
  simp only [← map_pow, ← map_prod, ← ha]
  refine encoded_residual hd hM hE ?_ hw ?_
  · have ht':(H:ℝ)+a.totalDegree ≤ ∑ e,(b e:ℝ)*n e := by exact_mod_cast ht
    refine le_trans ?_ (Nat.le_ceil _)
    linarith only [ht']
  · intro q k hk
    rw [ha]
    exact Residual.dvd_hasse_prod_pow_mul _ _ _ _ _ hk
private lemma evalU_eq (q:MvPolynomial σ ℤ) :
    evalU p s q =
      aeval (basePow p s) (map (Int.castRingHom (ZMod p)) q) := by
  rw [aeval_eq_eval₂Hom,eval₂Hom_map_hom,
    show (algebraMap _ _).comp _ = Int.castRingHom _ from Subsingleton.elim ..]
  rfl
variable {ι:Type} {E T:ℕ} {F:Form σ E} {ε ρ:ℝ}
  {z:ι → σ → ℤ} {iStar:ι}
private lemma factors [Fintype σ]
    (res:HasResidual p s F ε ρ T z iStar)
    (hρ:ρ ≤ 1) (hf:Fintype.card σ ≤ T) :
    let J := ⌊ρ*T⌋₊
    let D := T*P p s
    let zw (i:ι) (j:σ) : W p s (ZMod p) := z i j
    ∃ Φ:WP σ s (ZMod p),waeval (zw iStar) Φ ≠ 0 ∧
      ∀ ℓ, ∃ B:Mixed σ s (ZMod p),
        WittDeg p ((s+2)*D) B ∧
        B.totalDegree+J ≤ F.L ε T J ℓ ∧
        ∀ i,Rect (zw i) (ρ*D) J
          (ordShift (center (zw i))
            (ordinary (map (Int.castRingHom _) (F.h ε T J ℓ))*B))
          (C Φ) := by
  intro J D zw
  have hp:0 < P p s := P_pos
  have hd:ρ*D < P p s*(J+1) := by
    unfold D
    rw [← mul_assoc,mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp
  have hJ:J ≤ T := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hρ)
  have hw:((s:ℝ) - 1)*D+Fintype.card σ*P p s+P p s*(2*J) ≤
      (s+2)*D := by
    calc
      _ ≤ ((s:ℝ) - 1)*D+T*P p s+P p s*(2*T) := by gcongr
      _ = _ := by unfold D; ring
  obtain ⟨Φ,hΦ,hall⟩ := res
  refine ⟨Φ,hΦ,fun ℓ => ?_⟩
  obtain ⟨R,hM,hE,hz⟩ := hall ℓ
  simp only [evalU_eq] at hz
  have hg (e:Fin E) :
      (map (Int.castRingHom (ZMod p)) (F.g ℓ e)).totalDegree ≤ F.n ℓ e :=
    le_trans (Finset.sup_mono (support_map_subset ..)) (F.deg ℓ e)
  obtain ⟨B,hW,ht,hrect⟩ := encoded_prod hg hd hM hE hw
  refine ⟨B,hW,Nat.add_le_add ht hJ,fun i => ?_⟩
  conv => enter [4,2,1,2]; simp only [Form.h,map_prod,map_pow]
  refine (hrect (zw i)).trans ?_
  rw [ordShift_C]
  exact Rect.C (hz i).symm
private lemma pair_cast (u:σ → ℤ) (h:MvPolynomial σ ℤ)
    (I m:σ →₀ ℕ) :
    let zw (j:σ) : W p s (ZMod p) := u j
    let x := center zw
    let h' := map (Int.castRingHom (ZMod p)) h
    C (σ := σ × Fin s)
        (Int.castRingHom (ZMod p) ((MvPolynomial.translate u (h*monomial I 1)).coeff m)) =
      (ordShift x (ordinary h')*ordShift x (monomial I 1)).coeff m := by
  intro zw x h'
  have hx:Int.castRingHom (ZMod p) ∘ u = x := by
    funext j
    simp only [Function.comp_apply,Int.coe_castRingHom,x,center,zw,map_intCast,
      ZMod.pow_card_pow]
  rw [← coeff_map, ← coeff_ordinary,map_translate,hx,ordinary_translate]
  rw [map_mul (map (Int.castRingHom (ZMod p))),map_monomial,map_one,
    map_mul ordinary,ordinary_monomial,map_one,map_mul]
private lemma degree_slack {n D ρ:ℝ} (hn:3 ≤ n) (hρ:ρ ≤ 1) (hD:0 ≤ D) :
    (n+2)*D+ρ*D ≤ n^2*D := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hD
lemma splitLemma:SplitLemma := by
  intro p s hp hne σ ι hσ hdec E F ε ρ T z iStar res hs _ hρ hf J D
  obtain ⟨Φ,hΦ,hall⟩ := factors res hρ hf
  choose B hw ht hrect using hall
  obtain ⟨A,ha,hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hΦ) (ρ*D)
  let x (i:ι) := center fun j => (z i j:W p s (ZMod p))
  let H (ℓ:Fin 3) : Mixed σ s (ZMod p) :=
    ordinary (map (Int.castRingHom _) (F.h ε T J ℓ))
  refine hasCert_pairing x
    (fun i ℓ t => if t = ℓ then ordShift (x i) (H ℓ) else 0)
    B (fun _ => C Φ) ?_ hw ht ?_ (normalizes_witt ha hinv _) ?_
  · intro i ℓ t I m
    rw [Matrix.map_apply,Form.S_apply]
    by_cases h:t = ℓ
    · rw [if_pos h,if_pos h]
      exact pair_cast (z i) (F.h ε T J ℓ) I.val m.val
    · rw [if_neg h,if_neg h,zero_mul,coeff_zero_apply,Int.cast_zero,map_zero]
  · intro i ℓ
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ, ↓reduceIte]
    rw [← map_mul]
    exact hrect ℓ i
  · exact degree_slack (by exact_mod_cast hs) hρ
      (mul_nonneg (Nat.cast_nonneg _) P_nonneg)
end OAI.ABC.Rational
namespace OAI.ABC.Zero
open OAI.ABC.Witt
variable {σ K:Type*} [Field K] {p s:ℕ} [Fact p.Prime]
variable {S:Set (σ → W p s K)} {f:WP σ s K} {d r:ℝ}
structure Good (S:Set (σ → W p s K)) (d r:ℝ) (f:WP σ s K) : Prop where
  ne:f ≠ 0
  deg:Deg (wt p) d f
  low : ∀ z ∈ S,Low (wt p) r (shift z f)
lemma Good.mono (hf:Good S d r f) {d' r':ℝ} (hd:d ≤ d') (hr:r' ≤ r) :
    Good S d' r' f :=
  ⟨hf.ne,hf.deg.mono hd,fun z hz => (hf.low z hz).mono hr⟩
lemma Good.pow (hf:Good S d r f) (n:ℕ) : Good S (n*d) (n*r) (f^n) :=
  ⟨pow_ne_zero _ hf.ne,hf.deg.pow n,by
    intro z hz; rw [map_pow]; exact (hf.low z hz).pow n⟩
lemma Good.root [CharP K p] (hf:Good S (p*d) (p*r) (f^p)) :
    Good S d r f := by
  have hp := (Fact.out (p := p.Prime)).ne_zero
  refine ⟨(pow_ne_zero_iff hp).mp hf.ne,hf.deg.of_frobenius,fun z hz => ?_⟩
  have h := hf.low z hz
  rw [map_pow] at h
  exact h.of_frobenius
section
variable (i:σ) (k:Fin s)
private lemma degD (hf:Deg (wt p) d f) (n:ℕ) :
    Deg (wt p) (d - n*((p:ℝ)^Fin.val (k:Fin s))) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul, ← sub_sub,
      D_apply]
    simpa [Finsupp.weight_single,wt] using ih.invDeriv (Finsupp.single (i,k) 1)
private lemma degD' (hf:Deg (wt p) d f) (n:ℕ) :
    Deg (wt p) d ((D p i k)^[n] f) :=
  (degD i k hf n).mono (sub_le_self _ (by positivity))
private lemma lowD {z:σ → W p s K} (hf:Low (wt p) r (shift z f)) (n:ℕ) :
    Low (wt p) (r - n*((p:ℝ)^Fin.val (k:Fin s))) (shift z ((D p i k)^[n] f)) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul, ← sub_sub,
      D_apply,shift_invDeriv]
    simpa [Finsupp.weight_single,wt] using ih.invDeriv (Finsupp.single (i,k) 1)
private lemma preserve {j:σ} {l:Fin s} (hf:D p j l f = 0) (n:ℕ) :
    D p j l ((D p i k)^[n] f) = 0 := by
  rw [(commute_D p j i l k).iterate_right n f,hf]
  exact Function.iterate_fixed (map_zero _) _
private lemma lastD (hf:f ≠ 0) {a:ℕ} (ha:(D p i k)^[a] f = 0) :
    ∃ n < a,(D p i k)^[n] f ≠ 0 ∧ ∀ m > n,(D p i k)^[m] f = 0 := by
  induction a with
  | zero => exact (hf ha).elim
  | succ a ih =>
    by_cases hz:(D p i k)^[a] f = 0
    · obtain ⟨n,hn,h⟩ := ih hz
      exact ⟨n,by omega,h⟩
    refine ⟨a,by omega,hz, ?_⟩
    intro m hm
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Function.iterate_add_apply,ha]
    exact Function.iterate_fixed (map_zero _) _
private lemma vanishD {a:ℕ} (hf:Deg (wt p) (a*((p:ℝ)^Fin.val (k:Fin s))) f) :
    (D p i k)^[a+1] f = 0 := by
  have hp:0 < (p:ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).pos
  refine High.eq_zero ((Low.any (wt_nonneg p)).high ?_) (degD i k hf (a+1))
  rw [sub_neg]
  gcongr
  simp
end
variable [CharP K p] {k l:Fin s} {a:ℕ}
lemma eliminate (hkl:k.val = l.val+1) (i:σ)
    (hf:Good S (a*((p:ℝ)^Fin.val (k:Fin s))) r f) :
    ∃ g,Good S (jump a*((p:ℝ)^Fin.val (k:Fin s))) (r - a*((p:ℝ)^Fin.val (l:Fin s))) g ∧
      D p i k g = 0 ∧ ∀ j,D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n,hn,hne,hkill⟩ := lastD i k hf.ne (vanishD i k hf.deg)
  let M := Matrix.of fun x y:Fin (n+1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne',hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det,⟨hne', ?_, ?_⟩,hz, ?_⟩
  · have hM (x y:Fin (n+1)) : Deg (wt p) (a*((p:ℝ)^Fin.val (k:Fin s))) (M x y) :=
      degD' i l (degD' i k hf.deg _) _
    refine (Deg.det (c := fun _ => _) hM).mono ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      jump,Nat.cast_mul,mul_assoc]
    gcongr
    omega
  · intro z hz
    rw [AlgHom.map_det]
    refine Low.det_col (wt_nonneg p) 0 (fun x => (lowD i l (hf.low z hz) x.val).mono ?_)
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)
lemma double_le_jump (a:ℕ) : a+a ≤ jump a := by
  cases a with
  | zero => simp [jump]
  | succ a =>
    rw [jump, ← two_mul]
    exact Nat.mul_le_mul_right _ (by omega)
private lemma eliminate_set (hkl:k.val = l.val+1)
    (hf:Good S (a*((p:ℝ)^Fin.val (k:Fin s))) r f) (t:Finset σ) :
    ∃ g,Good S (jump^[t.card] a*((p:ℝ)^Fin.val (k:Fin s))) (r - jump^[t.card] a*((p:ℝ)^Fin.val (l:Fin s))) g ∧
      ∀ i ∈ t,D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f,hf.mono le_rfl (sub_le_self _ (by positivity)),by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g,hg,hkill⟩ := ih
    obtain ⟨q,hq,hqi,hpres⟩ := eliminate hkl i hg
    rw [Finset.card_insert_of_notMem hit,Function.iterate_succ_apply']
    refine ⟨q,hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)
lemma double_iterate_le_rise (n a:ℕ) : 2*jump^[n] a ≤ rise n a :=
  Nat.mul_le_mul_right _ (by omega)
lemma eliminate_all [Fintype σ] (hkl:k.val = l.val+1)
    (ha:rise (Fintype.card σ) a ≤ p) (hf:Good S (a*((p:ℝ)^Fin.val (k:Fin s))) ((p:ℝ)^Fin.val (k:Fin s)) f) :
    ∃ g,Good S (rise (Fintype.card σ) a*((p:ℝ)^Fin.val (k:Fin s))) (((Fintype.card σ)+1:ℝ)*((p:ℝ)^Fin.val (k:Fin s))) g ∧
      ∀ i,D p i k g = 0 := by
  obtain ⟨q,hq,hkill⟩ := eliminate_set hkl hf Finset.univ
  rw [Finset.card_univ] at hq
  refine ⟨_,(hq.pow (2*((Fintype.card σ)+1))).mono ?_ ?_, ?_⟩
  · simp [rise,mul_assoc]
  · rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add_one,mul_comm 2,mul_assoc]
    gcongr
    rw [mul_sub,two_mul (((p:ℝ)^Fin.val (k:Fin s))),le_sub_iff_add_le]
    gcongr
    rw [← mul_assoc,hkl,pow_succ']
    gcongr
    exact_mod_cast (double_iterate_le_rise (Fintype.card σ) a).trans ha
  · intro i
    rw [Derivation.leibniz_pow,hkill i (Finset.mem_univ i),smul_zero,smul_zero]
variable [NeZero s]
lemma kill_base (hf:Good S d r f) (h : ∀ i,D p i k f = 0) (t:Finset σ) :
    ∃ g,Good S d (r - t.card*((p:ℝ)^Fin.val (k:Fin s))) g ∧
      (∀ i,D p i k g = 0) ∧ ∀ i ∈ t,D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f,by simpa,h,by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g,hg,htop,hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n,hn,hne,hz⟩ := lastD i 0 hg.ne he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_,⟨hne,degD' i 0 hg.deg _, ?_⟩,
      fun j => preserve i 0 (htop j) n, ?_⟩
    · intro z hz
      refine (lowD i 0 (hg.low z hz) n).mono ?_
      rw [Fin.val_zero,pow_zero,mul_one,Nat.cast_add_one,
        add_mul,one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n+1) (by omega)
      · exact preserve i 0 (hbase j h) n
lemma descend [PerfectRing K p] [Fintype σ] (hkl:k.val = l.val+1)
    (ha:rise (Fintype.card σ) a ≤ p) (hf:Good S (a*((p:ℝ)^Fin.val (k:Fin s))) ((p:ℝ)^Fin.val (k:Fin s)) f) :
    ∃ g,Good S (rise (Fintype.card σ) a*((p:ℝ)^Fin.val (l:Fin s))) ((p:ℝ)^Fin.val (l:Fin s)) g := by
  obtain ⟨q,hq,hkill⟩ := eliminate_all hkl ha hf
  obtain ⟨u,hu,_,hbase⟩ := kill_base hq hkill Finset.univ
  obtain ⟨g,rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ,add_mul,add_sub_cancel_left,one_mul,hkl,
    pow_succ',mul_left_comm] at hu
  exact ⟨g,hu.root⟩
end OAI.ABC.Zero
namespace OAI.ABC.Count
open OAI.ABC.Witt MvPolynomial
lemma solve {σ ι K:Type*} [Field K] [Fintype ι] {U:Finset (σ →₀ ℕ)}
    (h:Fintype.card ι < U.card) (ℓ:ι → MvPolynomial σ K →ₗ[K] K) :
    ∃ f,f ≠ 0 ∧ f.support ⊆ U ∧ ∀ i,ℓ i f = 0 := by
  let b:Module.Basis U K _ := basisRestrictSupport K (U:Set (σ →₀ ℕ))
  have := Module.Finite.of_basis b
  let T := (LinearMap.pi ℓ).domRestrict (restrictSupport K (U:Set (σ →₀ ℕ)))
  have hker:T.ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rwa [Module.finrank_fintype_fun_eq_card,Module.finrank_eq_card_basis b,
      Fintype.card_coe]
  obtain ⟨f,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨f,fun he => hne (Subtype.ext he),f.property,
    fun i => congrFun (LinearMap.mem_ker.mp hf) i⟩
lemma auxBound:AuxBound := by
  intro p s T _ _ K _ _ ι _ ε D hD hscale hs hT hε hε' c
  have hsq:120*(1+(Fintype.card ι:ℝ)) ≤ (ε*Real.log s)^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hscale 2)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  obtain ⟨U,B,hcard,hU,hB⟩ := recipe.{0} hD hsq hs hT hε hε'
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h:Fintype.card (ι × B) < U.card := by
    rw [Fintype.card_prod,Fintype.card_coe]
    rw [add_mul] at hcard
    exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hcard
  let ℓ:ι × B → WP (Fin 2) s K →ₗ[K] K := fun (i,q) =>
    ((lcoeff K q.val.2).comp (powX p q.val.1).toLinearMap).comp (pull (c i)).toLinearMap
  obtain ⟨f,hf,hsupp,hkill⟩ := solve h ℓ
  exact ⟨f,hf,fun m hm => hU m (hsupp hm),
    fun i => hB f hsupp (c i) fun q hq => hkill (i,⟨q,hq⟩)⟩
end OAI.ABC.Count
namespace OAI.ABC.Rational
open MvPolynomial OAI.ABC.Witt OAI.ABC.Count Vanishing Representatives
private lemma low_inc {p s:ℕ} [Fact p.Prime]
    {σ:Type} {E:ℕ} (F:Form σ E) (ℓ:Fin 3)
    (z:σ → ℤ) (h:eval z (F.a 0)+eval z (F.a 1) = eval z (F.a 2)) :
    WLow (wt p) 1 (W.map (shift (p := p) (fun i => z i))
      (digitW p s (discrepancy F.a ℓ))) := by
  have hd:eval z (discrepancy F.a ℓ) = 0 := by
    unfold discrepancy
    split <;> simp [h]
  rw [digitW,RingHom.comp_apply]
  apply WLow.expandW_shift
  simpa [hd,Function.comp_def] using
    (MvPolynomial.map_eval (Int.castRingHom (W p s (ZMod p))) z (discrepancy F.a ℓ)).symm
lemma residual_of_stability (stability:StabilityLemma) :
    ResidualLemma := by
  intro p s _ _ ε ρ h σ ι E T F hp z iStar hz f hf htarget
  refine ⟨common F f, ?_,fun ℓ => ?_⟩
  · rwa [common_eval]
  · have hd := deg_pull (p := p) (fromDir ℓ) hf.1
    exact ⟨rep F ε ρ T f ℓ,
      deg_rep F ℓ hd (hf.2 ℓ).1,
      energy_rep F ℓ hd,
      fun i => jet_rep stability F hp h hf ℓ _ (low_inc F ℓ _ (hz i))⟩
end OAI.ABC.Rational
namespace OAI.ABC.Zero
open OAI.ABC.Witt Filter MvPolynomial
section
variable {σ K:Type*} [Fintype σ] [Field K]
variable {p s:ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]
private lemma le_jump_iter (n a:ℕ) : a ≤ jump^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_left ..).trans (double_le_jump _))
lemma le_rise_iter (b n a:ℕ) : a ≤ (rise b)^[n] a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ih.trans (le_trans (le_jump_iter b _) (le_trans ?_ (double_iterate_le_rise ..)))
    omega
lemma project {S:Set (σ → W p s K)} {f:WP σ s K}
    (k a:ℕ) (hk:k < s) (ha:(rise (Fintype.card σ))^[k] a < p)
    (hf:Good S (a*(p:ℝ)^k) ((p:ℝ)^k) f) :
    ∃ g:MvPolynomial σ K,g ≠ 0 ∧
      g.totalDegree ≤ (rise (Fintype.card σ))^[k] a ∧
      ∀ z ∈ S,eval (fun i => (z i).slot 0) g = 0 := by
  induction k generalizing a f with
  | zero =>
    rw [Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero,mul_one] at hf
    obtain ⟨g,rfl,hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    refine ⟨g,fun h => hf.ne (by rw [h,map_zero]),(deg_one_nat_iff _).mp hd, ?_⟩
    intro z hz
    have he := (hf.low z hz).constantCoeff_eq_zero zero_lt_one
    rw [constantCoeff_shift,waeval,aeval_rename] at he
    exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply] at ha ⊢
    obtain ⟨q,hq⟩ := descend (k := ⟨_,hk⟩) (l := ⟨k,by omega⟩) rfl
      ((le_rise_iter ..).trans ha.le) hf
    exact ih _ (by omega) ha hq
lemma projection:Projection := by
  intro s _ σ _ A
  filter_upwards [eventually_gt_atTop ((rise (Fintype.card σ))^[s - 1] A)] with p hp
  intro _ K _ _ _ f hn hd
  exact project (S := {z | Low (wt p) _ (shift z f)}) (s - 1) A
    (Nat.sub_lt (NeZero.pos s) (by decide)) hp ⟨hn,hd,fun _ h => h⟩
private lemma rise_one (a:ℕ) : 8*rise 1 a ≤ (8*a)^2 := by
  cases a with
  | zero => decide
  | succ n =>
    rw [rise,Function.iterate_one,jump]
    calc 8*(2*(1+1)*(((n+1)+1)*(n+1)))
      _ ≤ 8*(2*(1+1)*(((n+1)+(n+1))*(n+1))) := by
        gcongr
        omega
      _ = _ := by ring
private lemma rise_iter_one (a k:ℕ) :
    8*(rise 1)^[k] a ≤ (8*a)^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ 2,pow_mul]
    exact (rise_one _).trans (Nat.pow_le_pow_left ih _)
end
section
variable {σ K:Type*} [Field K]
variable {p s:ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]
private lemma root_bound [Unique σ] (f:MvPolynomial σ K) (hn:f ≠ 0) :
    ∃ T:Finset K,T.card ≤ f.totalDegree ∧
      ∀ x:σ → K,eval x f = 0 → x default ∈ T := by
  classical
  let g := uniqueAlgEquiv K σ f
  have h:g ≠ 0 := map_ne_zero_iff _ (uniqueAlgEquiv ..).injective |>.mpr hn
  refine ⟨g.roots.toFinset,(Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans ?_), ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_uniqueAlgEquiv]
    exact (Deg.total f).coeff_eq_zero (by simpa [Finsupp.weight_single])
  · intro x hx
    rw [Multiset.mem_toFinset,Polynomial.mem_roots h]
    exact (eval₂_uniqueAlgEquiv (φ := RingHom.id K) (a := x)).trans hx
end
section
variable {σ K:Type*} [Fintype σ] [Field K]
variable {p s:ℕ} [Fact p.Prime] [NeZero s] [CharP K p] [PerfectRing K p]
lemma badBound:BadBound := by
  intro s _ A
  filter_upwards [projection s Unit A] with p hp
  intro _ K _ _ _ f hn hd
  obtain ⟨g,hg,dg,hz⟩ := hp f hn hd
  obtain ⟨T,hT,hroot⟩ := root_bound g hg
  refine ⟨T,hT.trans (dg.trans ?_),fun z h => hroot _ (hz z h)⟩
  simp only [Fintype.card_unit]
  apply le_trans _ (rise_iter_one A s)
  obtain (_ | s) := s
  · exact False.elim (NeZero.ne (0:ℕ) rfl)
  rw [Function.iterate_succ_apply',Nat.add_sub_cancel]
  have h : ∀ a,a ≤ rise 1 a := fun a => le_rise_iter 1 1 a
  exact (h _).trans (by omega)
end
end OAI.ABC.Zero
namespace FermatCatalanBlocks
open OAI.ABC OAI.ABC.Witt Filter
def Ready (s:ℕ) [NeZero s] (p:ℕ) [Fact p.Prime] (t:PowerTriple) : Prop :=
  ∀ T:ℕ,s^6 ∣ T →
    ∃ f:WP (Fin 2) s (ZMod p),
      Vanishing.TargetGood (p := p) (1/4200) (T*(p:ℝ)^(s-1)) Rational.fromDir f ∧
        waeval ![(t.a:W p s (ZMod p)),(t.b:W p s (ZMod p))] f ≠ 0
lemma ready_ratios {s:ℕ} [NeZero s] (hs:151200 ≤ Real.log s) :
    ∀ᶠ p:ℕ in atTop, ∀ [Fact p.Prime], ∃ bad:Finset (ZMod p),
      bad.card ≤ Vanishing.zBad s (s^6) ∧
      ∀ t:PowerTriple,(t.b:ZMod p) ≠ 0 → (t.a:ZMod p)/t.b ∉ bad → Ready s p t := by
  have h:(8400:ℝ) ≤ s := by linarith only [hs,Real.log_le_self (Nat.cast_nonneg (α := ℝ) s)]
  have h₂:2 ≤ s := by exact_mod_cast (show (2:ℝ) ≤ s by linarith only [h])
  have cost:2*(s:ℝ) ≤ (1/4200:ℝ)*((s^6:ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    have h₁:(1:ℝ) ≤ s := by linarith only [h]
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) s),
      pow_le_pow_right₀ h₁ (by decide:2 ≤ (6:ℕ))]
  have ht:Vanishing.TargetLemma := Vanishing.target_of_aux_bad Count.auxBound Zero.badBound
  have hu := ht (s := s) (T₀ := s^6) (ε := (1:ℝ)/4200) (ι := Fin 3)
    (by rw [Fintype.card_fin]; push_cast; linarith only [hs])
    h₂ le_rfl (by norm_num) (by norm_num) cost
  filter_upwards [hu] with p hp
  intro inst
  obtain ⟨S,hS,g⟩ := hp (K := ZMod p) Rational.fromDir Rational.fromDir_rightInverse
  refine ⟨S,hS,?_⟩
  intro t hy hr
  refine g (t.a:W p s (ZMod p)) (t.b:W p s (ZMod p)) ?_ ?_
  · rw [← W.base_apply,map_natCast]
    exact hy
  · rw [← W.base_apply, ← W.base_apply,map_natCast,map_natCast]
    exact hr
lemma ready_samples (hinf:FermatCatalanConjecture.FermatCatalanSet.Infinite)
    {s k:ℕ} [NeZero s] (hs:151200 ≤ Real.log s) (hk:s^3 ≤ k)
    (N:ℕ) (B D:ℝ) (hd:1 < D) :
    ∃ Y:Sample k s N B D, ∃ᶠ p:ℕ in atTop, ∃ _:Fact p.Prime,
      ∀ i,Ready s p (Y.t i) := by
  have h:4200 ≤ s := by
    exact_mod_cast (show (4200:ℝ) ≤ s by
      linarith only [hs,Real.log_le_self (Nat.cast_nonneg (α := ℝ) s)])
  obtain ⟨X⟩ := samples hinf h hk (N+Vanishing.zBad s (s^6)) B D
  exact X.select hd (Ready s) (ready_ratios hs)
end FermatCatalanBlocks
namespace FermatCatalanBlocks.Sample
open OAI.ABC OAI.ABC.Witt OAI.ABC.Rational MvPolynomial Filter
variable {k s N:ℕ} {B D:ℝ} (X:Sample k s N B D)
def lowerSlot (i:Fin 3) : Fin 13 :=
  ⟨(X.code.1 i).val - 1,by have := (X.code.1 i).isLt; omega⟩
lemma exponent (i:Fin 3) : powIdx (X.lowerSlot i) = (X.code.1 i).val := by
  have hp:0 < (X.code.1 i).val := by
    obtain ⟨t,h,he⟩ := X.realized
    rw [← he]
    exact (t.part i).hr
  exact Nat.sub_add_cancel hp
def factors (i:Fin 3) (x:Fin 13) : MvPolynomial (Axes k) ℤ :=
  (if x = 12 then X.code.poly (i,false) else 1) *
  (if x = X.lowerSlot i then X.code.poly (i,true) else 1)
def costs (i:Fin 3) (x:Fin 13) : ℕ :=
  (if x = 12 then (X.code.2 (i,false)).val else 0) +
  (if x = X.lowerSlot i then (X.code.2 (i,true)).val else 0)
lemma weighted (i:Fin 3) (q:Fin 13 → ℕ) :
    ∑ x,q x*X.costs i x =
      q 12*(X.code.2 (i,false)).val+q (X.lowerSlot i)*(X.code.2 (i,true)).val := by
  simp [costs,mul_add,mul_ite,Finset.sum_add_distrib]
lemma powered (i:Fin 3) (q:Fin 13 → ℕ) :
    ∏ x,X.factors i x^q x =
      X.code.poly (i,false)^q 12*X.code.poly (i,true)^q (X.lowerSlot i) := by
  simp only [factors,mul_pow,Finset.prod_mul_distrib]
  simp [ite_pow]
lemma weighted_degree (i:Fin 3) :
    ∑ x,powIdx x*X.costs i x = X.code.degree i := by
  rw [X.weighted i powIdx,X.exponent]
  rfl
def form:Form (Axes k) 13 where
  g := X.factors
  n := X.costs
  K := k+26
  deg i x := by
    unfold factors costs
    refine (totalDegree_mul ..).trans (Nat.add_le_add ?_ ?_)
    · split
      · exact X.code.poly_degree _
      · simp
    · split
      · exact X.code.poly_degree _
      · simp
  bound i := by
    rw [X.weighted_degree]
    obtain ⟨t,h,he⟩ := X.realized
    rw [← he]
    exact_mod_cast h.degree_le i
lemma form_a (i:Fin 3) : X.form.a i = X.code.entryPoly i := by
  change (∏ x,X.factors i x^powIdx x) = _
  rw [X.powered i powIdx,X.exponent]
  rfl
lemma form_h (T J:ℕ) (i:Fin 3) : X.form.h (1/4200) T J i =
    X.code.poly (i,false)^reserve T J 13 *
      X.code.poly (i,true)^reserve T J (X.code.1 i).val := by
  change (∏ x,X.factors i x^quota' (1/4200) T J x) = _
  rw [X.powered i (quota' (1/4200) T J),reserve_eq,reserve_eq]
  unfold quota' quota
  rw [X.exponent]
  rfl
lemma form_L (T J:ℕ) : X.form.L (1/4200) T J = X.code.rows T J := by
  have hcharge (i:Fin 3) : X.form.degH (1/4200) T J i = X.code.charge T J i := by
    change (∑ x,quota' (1/4200) T J x*X.costs i x) = _
    rw [X.weighted i (quota' (1/4200) T J),Code.charge,reserve_eq,reserve_eq]
    unfold quota' quota
    rw [X.exponent]
    rfl
  have hmu (i:Fin 3) : X.form.mu (1/4200) i = X.code.allowance i := by
    have eq:X.form.k 0 = X.code.degree 0 := X.weighted_degree 0
    rw [Form.mu,Code.allowance,eq,show X.form.K = k+26 from rfl,Nat.cast_add,Nat.cast_ofNat]
  funext i
  rw [Form.L,hcharge,hmu,Code.rows]
lemma form_value (i:Fin N) (j:Fin 3) :
    eval (X.u i) (X.form.a j) = (X.t i).entry j := by
  rw [X.form_a]
  exact (X.encodes i).values j
variable [NeZero s] {p T:ℕ} [Fact p.Prime]
lemma residual (hs:4200 ≤ s) (hp:13 < p) (hm:s^6 ∣ T)
    (i:Fin N) (hr:Ready s p (X.t i)) :
    HasResidual p s X.form (1/4200) (1/(s:ℝ)^3) T X.u i := by
  obtain ⟨f,hf,hn⟩ := hr T hm
  have hb:(s:ℝ)*(1/(s:ℝ)^3) ≤ (1/4200:ℝ)/2 := by
    have hs':(4200:ℝ) ≤ s := by exact_mod_cast hs
    have sp:(0:ℝ) < s := by linarith
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    have h₂ := pow_le_pow_left₀ (by norm_num:(0:ℝ) ≤ 4200) hs' 2
    linarith only [mul_le_mul_of_nonneg_right h₂ sp.le,sp]
  refine residual_of_stability Vanishing.stability hb X.form hp ?_ hf ?_
  · intro j
    rw [X.form_value,X.form_value,X.form_value, ← Nat.cast_add]
    exact congrArg Nat.cast (X.t j).add
  · simp only [X.form_value,Int.cast_natCast]
    exact hn
lemma translate_shift {σ:Type} (z:σ → ℤ) (a:MvPolynomial σ ℤ) :
    MvPolynomial.translate z a = FermatCatalanBlocks.shift z a := by
  have hh:(MvPolynomial.translate z).toRingHom = FermatCatalanBlocks.shift z := by
    apply MvPolynomial.ringHom_ext <;> intro j <;> simp [FermatCatalanBlocks.shift,add_comm]
  exact DFunLike.congr_fun hh a
def Presented (p T J:ℕ) [Fact p.Prime] (L:Fin 3 → ℕ) (H:Fin 3 → MvPolynomial (Axes k) ℤ)
    (i:Fin N) : Prop :=
  let M (j:Fin N) (ℓ:Fin 3) : Matrix (Rows (Axes k) L) (Monomials (Axes k) J) ℤ :=
    Matrix.of fun r q => if r.1 = ℓ then
      (MvPolynomial.translate (X.u j) (H ℓ*monomial r.2.val 1)).coeff q.val
      else 0
  HasCert (fun j a => (X.u j a:W p s (ZMod p))) (fun j ℓ => (M j ℓ).map Int.cast)
    0 i ((s:ℝ)^2*(T*(p:ℝ)^(s-1))) (1/(s:ℝ)^3*(T*(p:ℝ)^(s-1)))
def Certified (p T:ℕ) [Fact p.Prime] (i:Fin N) : Prop :=
  HasCert (fun j a => (X.u j a:W p s (ZMod p)))
    (fun j ℓ => (X.code.family (X.u j) T (T/s^3) ℓ).map Int.cast)
    0 i ((s:ℝ)^2*(T*(p:ℝ)^(s-1))) (1/(s:ℝ)^3*(T*(p:ℝ)^(s-1)))
set_option maxHeartbeats 800000 in
lemma certified (hs:4200 ≤ s) (hk:s^3 ≤ k) (hp:13 < p) (ht:k^2 ≤ T)
    (hm:s^6 ∣ T) (i:Fin N) (hr:Ready s p (X.t i)) :
    X.Certified p T i := by
  have hk':109200 ≤ k :=
    (le_trans (by decide:109200 ≤ 4200^3) (Nat.pow_le_pow_left hs 3)).trans hk
  have hc:Fintype.card (Axes k) ≤ T := by have := axis_size hk'; omega
  have hρ:1/(s:ℝ)^3 ≤ 1 := by
    exact one_div_le_one_div_of_le (by norm_num:(0:ℝ) < 1)
      (one_le_pow₀ (by exact_mod_cast (show 1 ≤ s by omega))) |>.trans (by norm_num)
  let J := ⌊1/(s:ℝ)^3*T⌋₊
  have h:X.Presented p T J (X.form.L (1/4200) T J) (X.form.h (1/4200) T J) i :=
    splitLemma (X.residual hs hp hm i hr) (by omega) (by positivity) hρ hc
  unfold J at h
  rw [column_order,X.form_L] at h
  simpa only [Presented,Certified,Code.family,X.form_h,translate_shift] using h
end FermatCatalanBlocks.Sample
namespace FermatCatalanBlocks
open Filter
lemma simultaneous (hinf:FermatCatalanConjecture.FermatCatalanSet.Infinite)
    {s k:ℕ} [NeZero s] (hs:151200 ≤ Real.log s) (hk:s^3 ≤ k)
    (N:ℕ) (B D:ℝ) (hd:1 < D) :
    ∃ X:Sample k s N B D, ∃ᶠ p:ℕ in atTop, ∃ _:Fact p.Prime,
      ∀ T:ℕ,k^2 ≤ T → s^6 ∣ T → ∀ i,X.Certified p T i := by
  have hs':4200 ≤ s := by
    exact_mod_cast (show (4200:ℝ) ≤ s by
      linarith only [hs,Real.log_le_self (Nat.cast_nonneg (α := ℝ) s)])
  obtain ⟨X,h⟩ := ready_samples hinf hs hk N B D hd
  refine ⟨X,(h.and_eventually (eventually_gt_atTop 13)).mono ?_⟩
  rintro p ⟨⟨hp,hr⟩,hbig⟩
  exact ⟨hp,fun T ht hm i => X.certified hs' hk hbig ht hm i (hr i)⟩
end FermatCatalanBlocks
namespace OAI.ABC
structure Scale where
  S:ℝ
  hS:10^10 ≤ S
  n:ℕ
  hn:1 ≤ n
namespace Scale
variable (σ:Scale)
def Cstar:ℝ := σ.S^2
def rho:ℝ := 1/σ.S^3
def zeta:ℝ := 1/σ.S
def B:ℝ := σ.S^200
def mstar:ℕ := ⌈Real.exp (100*σ.n*σ.B)⌉₊
def separation:ℝ := 1+64*σ.mstar/σ.zeta
def N:ℕ := ⌈Real.exp (1000*σ.n*σ.B)⌉₊
def gamma:ℝ := 1/σ.S^3
def a:ℝ := 1/σ.S^7
def beta:ℝ := 1/σ.S^10
def lam:ℝ := 1/σ.S^5
def kappa:ℝ := σ.S^11
def cmask:ℝ := σ.S^20
end Scale
end OAI.ABC
namespace OAI.ABC
structure Seed (σ:Scale) where
  s:ℕ
  s_lo:10^6 ≤ s
  s_hi:s ≤ σ.S
  Axis:Type
  [axisFin:Fintype Axis]
  [axisDec:DecidableEq Axis]
  [axisNe:Nonempty Axis]
  Q:ℕ
  two_le_Q:2 ≤ Q
  power_two : ∃ l:ℕ,Q = 2^l
  card_le_Q:Fintype.card Axis ≤ Q
  n_mult:Q^2 ∣ σ.n
  k:ℝ
  k_lo:Real.exp (σ.S^225) ≤ k
  z:Fin σ.N → Axis → ℤ
  H:Fin σ.N → ℝ
  H_ge_sq : ∀ i,k^2 ≤ H i
  H_ge_log : ∀ i,k*Real.log (Fintype.card Axis) ≤ H i
  H_sep : ∀ i j,i < j → σ.separation*H i ≤ H j
  small : ∀ i x, |(z i x:ℝ)| ≤ Real.exp (2*H i/k)
end OAI.ABC
namespace FermatCatalanBlocks
open OAI.ABC OAI.ABC.Rational Filter Real
structure Parameters where
  s:ℕ
  k:ℕ
  hs:10^10 ≤ s
  spread:168000 ≤ log s
  cube:s^3 ≤ k
  high:exp ((s:ℝ)^225) ≤ k
  binary : ∃ d:ℕ,k = 2^d
lemma parameters_exist:Nonempty Parameters := by
  obtain ⟨s,hs⟩ := exists_nat_gt (max ((10:ℝ)^10) (exp 168000))
  have big := (le_max_left ..).trans hs.le
  have es := (le_max_right ..).trans hs.le
  have spread := log_le_log (exp_pos _) es
  rw [log_exp] at spread
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt
    (max ((s:ℝ)^3) (exp ((s:ℝ)^225))) (by norm_num:(1:ℝ) < 2)
  refine ⟨⟨s,2^l,by exact_mod_cast big,spread,?_,?_,⟨l,rfl⟩⟩⟩
  · exact_mod_cast (le_max_left ..).trans hl.le
  · exact_mod_cast (le_max_right ..).trans hl.le
namespace Parameters
variable (a:Parameters)
lemma lower:109200 ≤ a.k := by
  have s := a.hs
  exact (le_trans (by decide:109200 ≤ 4200^3)
    (Nat.pow_le_pow_left (by omega:4200 ≤ a.s) 3)).trans a.cube
def scale:Scale where
  S := a.s
  hS := by exact_mod_cast a.hs
  n := a.k^6
  hn := Nat.one_le_pow _ _ (by have := a.lower; omega)
lemma separation:1 < a.scale.separation := by
  have s := a.hs
  have hs:0 < a.scale.S := Nat.cast_pos.mpr (by omega)
  have hm:0 < a.scale.mstar := Nat.ceil_pos.mpr (exp_pos _)
  rw [Scale.separation,Scale.zeta]
  exact lt_add_of_pos_right _ (by positivity)
abbrev Data := Sample a.k a.s a.scale.N ((a.k:ℝ)^3) a.scale.separation
lemma dim:Fintype.card (Axes a.k) ≤ a.k^2 := by
  have := axis_size a.lower
  omega
def seed (X:a.Data) : Seed a.scale where
  s := a.s
  s_lo := by have := a.hs; omega
  s_hi := le_rfl
  Axis := Axes a.k
  Q := a.k^3
  two_le_Q := (le_trans (by decide:2 ≤ 109200^3) (Nat.pow_le_pow_left a.lower 3))
  power_two := by
    obtain ⟨d,hd⟩ := a.binary
    exact ⟨d*3,by rw [hd,pow_mul]⟩
  card_le_Q := a.dim.trans (Nat.pow_le_pow_right (by have := a.lower; omega) (by decide))
  n_mult := dvd_of_eq (pow_mul a.k 3 2).symm
  k := a.k
  k_lo := a.high
  z := X.u
  H i := log (X.t i).c
  H_ge_sq i := (pow_le_pow_right₀ (Nat.one_le_cast.mpr (show 1 ≤ a.k by have := a.lower; omega)) (by decide:2 ≤ (3:ℕ))).trans (X.tall i)
  H_ge_log i := by
    refine le_trans ?_ (X.tall i)
    rw [show (a.k:ℝ)^3 = a.k*(a.k:ℝ)^2 by ring]
    exact mul_le_mul_of_nonneg_left ((log_le_self (Nat.cast_nonneg _)).trans
      (by exact_mod_cast a.dim)) (by positivity)
  H_sep := X.separated
  small i x := by
    rw [mul_div_assoc]
    exact (X.encodes i).small x
lemma realized (hinf:FermatCatalanConjecture.FermatCatalanSet.Infinite) :
    ∃ X:a.Data, ∃ᶠ p:ℕ in atTop, ∃ _:Fact p.Prime,
      ∀ T:ℕ,a.k^2 ≤ T → a.s^6 ∣ T → ∀ i,X.Certified p T i := by
  have := a.hs
  let:NeZero a.s := ⟨by omega⟩
  exact simultaneous hinf ((by norm_num:(151200:ℝ) ≤ 168000).trans a.spread)
    a.cube a.scale.N _ _ a.separation
end Parameters
end FermatCatalanBlocks
namespace OAI.ABC.Rational
variable {Row Col:Type*}
def Saving (s:ℝ) (M:Fin 3 → Matrix Row Col ℤ) : Prop :=
  ∃ d:Fin 3 → ℕ,(∀ i,0 < d i) ∧
    (Pairwise fun i j => (d i).Coprime (d j)) ∧
    (∀ i r c,(d i:ℤ) ∣ M i r c) ∧
    (∀ r c, |(M 0 r c:ℝ)| ≤ Real.exp ((∑ i,Real.log (d i:ℝ)) - s))
def GoodProbe (saving height:ℝ) (M:Fin 3 → Matrix Row Col ℤ) : Prop :=
  (∀ i r c, |(M i r c:ℝ)| ≤ Real.exp (3*height)) ∧
  Saving saving M ∧
  (∀ i ≠ 0, ∀ r c c',M 0 r c*M i r c' = 0)
end OAI.ABC.Rational
namespace OAI.ABC.Rational
open Filter OAI.ABC.Witt
def EqualInteger:Prop :=
  ∀ (σ:Scale) (seed:Seed σ),(seed.s:ℝ) = σ.S → ¬ ∃ growth:ℕ,
    ∃ᶠ T:ℕ in atTop,
      ∃ (Row Col:Type) (_:Fintype Row) (_:Fintype Col)
        (_:DecidableEq Col) (_:Nonempty Row) (_:Nonempty Col)
        (M:Fin σ.N → Fin 3 → Matrix Row Col ℤ),
        Fintype.card Row ≤ T^growth ∧
        Fintype.card Col ≤ T^growth ∧
        Real.log (Fintype.card Row) ≤ σ.n+Real.log (Fintype.card Col) ∧
        (∀ i,GoodProbe (σ.zeta*(T*seed.H i)) (T*seed.H i) (M i)) ∧
        ∃ᶠ p:ℕ in atTop, ∃ _:Fact p.Prime, ∀ target,
          HasCert (fun i x => (seed.z i x:W p seed.s (ZMod p)))
            (fun i ℓ => (M i ℓ).map Int.cast)
            0 target
            (σ.Cstar*(T*(p:ℝ)^(seed.s - 1)))
            (σ.rho*(T*(p:ℝ)^(seed.s - 1)))
end OAI.ABC.Rational
end

open OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1
open OAI.ABC OAI.ABC.Witt Filter

open MvPolynomial in
private lemma unwrapJet {I X R C' : Type} [Fintype R] [DecidableEq C'] {p s : ℕ} [Fact p.Prime]
    (z : I → X → ℤ) (M : I → Fin 3 → Matrix R C' (ZMod p)) (D r : ℝ) (t:I) :
    t ∈ (jetSet (s:=s) z M D r).choose ↔
    HasCert (fun i x => (z i x : W p s (ZMod p))) M 0 t D r := by
  rw [(jetSet (s:=s) z M D r).choose_spec]
  have hx (u:ℤ) (x:X) (j:Fin s) :
      ((W.map (MvPolynomial.C (σ:=X × Fin s)) (u:W p s (ZMod p)) + wx x).slot j) =
      ((u:TruncatedWittVector p s (WP X s (ZMod p))) +
        TruncatedWittVector.mk p (fun l => MvPolynomial.X (x,l))).coeff j := by
    change (W.mathRingEquiv (W.map (MvPolynomial.C (σ:=X × Fin s))
      (u:W p s (ZMod p)) + wx x)).coeff j = _
    rw [map_add,map_intCast,map_intCast]
    rfl
  unfold HasCert Jet Witt.shift waeval
  simp only [hx]
  rfl

open FermatCatalanBlocks

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R2_H1_R1.H1 := by
  intro hinf
  obtain ⟨a⟩ := parameters_exist
  obtain ⟨X,hp⟩ := a.realized hinf
  have hs := a.hs
  have hk := a.lower
  have hm : ∃ᶠ T:ℕ in atTop,a.s^6 ∣ T := by
    refine frequently_atTop.mpr fun n => ⟨a.s^6*n, ?_,dvd_mul_right ..⟩
    exact Nat.le_mul_of_pos_left n (pow_pos (by omega) _)
  let d := a.seed X
  refine ⟨a.scale.S,a.scale.n,a.scale.hS,a.scale.hn,d.s,d.Axis,d.axisFin,d.axisDec,
    d.axisNe,d.Q,d.k,d.z,d.H,rfl,d.s_lo,d.two_le_Q,d.power_two,d.card_le_Q,d.n_mult,
    d.k_lo,d.H_ge_sq,d.H_ge_log,d.H_sep,d.small,a.k^5,
    (hm.and_eventually (eventually_ge_atTop (a.k^2))).mono ?_⟩
  rintro T ⟨hdiv,ht⟩
  let J := T/a.s^3
  have hd := X.dimensions T ht
  refine ⟨Rows (Axes a.k) (X.code.rows T J),Monomials (Axes a.k) J,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    fun i => X.code.family (X.u i) T J,hd.rows,hd.cols, ?_,?_, ?_⟩
  · refine hd.aspect.trans (add_le_add ?_ le_rfl)
    change (a.k:ℝ)^5 ≤ ((a.k^6:ℕ) : ℝ)
    exact_mod_cast Nat.pow_le_pow_right (by omega:0 < a.k) (by decide:5 ≤ (6:ℕ))
  · exact fun i => ((probeSet _ _).choose_spec _).mpr (X.probes T ht i)
  · refine hp.mono ?_
    rintro p ⟨hp,h⟩
    refine ⟨hp,fun t => ?_⟩
    exact (unwrapJet (s:=a.s) (p:=p) X.u
      (fun i l => (X.code.family (X.u i) T J l).map Int.cast)
      ((a.s:ℝ)^2*(T*(p:ℝ)^(a.s-1))) (1/(a.s:ℝ)^3*(T*(p:ℝ)^(a.s-1))) t).mpr
      (h T ht hdiv t)
