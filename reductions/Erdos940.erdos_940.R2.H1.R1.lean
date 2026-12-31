import OMAReductions.R_Erdos940_erdos_940_R2
import Mathlib

-- Credit: @Qwert-ly

/-!
# Separated prime correlations for ternary cubics

H1 asks for the two prime estimates together. H2 asks for the finite extraction
bound after imposing a multiplicity cap. The proof first compares common quotients
with ordered sextuples, then removes the cap and normalizes the coefficients.
The core truncation adapts the R1 argument by @kumagi. The scaling and counting
arguments draw on R1.H2.R1 by @speech115 and R1.H1.R1 by @ordinarybob.
-/

namespace OMA.R_Erdos940_erdos_940_R2_H1_R1

open Filter
open scoped BigOperators Topology Classical

/-- Both the split and the irreducible cases of the separated sextuple estimate. -/
def H1 : Prop :=
  ∀ b c : ℕ, (b = 1 ∧ 0 < c ∨ 1 < b ∧ b < c) →
  (∀ ℓ, b.factorization ℓ < 3) → (∀ ℓ, c.factorization ℓ < 3) →
  ∀ d K : ℕ, 0 < d → 0 < K →
  ∀ L : ℕ, ∃ P : Finset ℕ,
    (∀ p ∈ P, Nat.Prime p ∧ L < p ∧ b*c*d < p) ∧
    (L : ℝ) ≤ ∑ p ∈ P, (1 : ℝ) / p ∧
    ∀ p ∈ P, ∀ q ∈ P, p < q →
    let f := fun x y z : ℕ => x^3 + b*y^3 + c*z^3
    let R := fun n : ℕ =>
      {x : Fin 3 → ℕ | (∀ i, 0 < x i) ∧ f (x 0) (x 1) (x 2) = n}.ncard
    Tendsto (fun B : ℕ =>
      ({z : Fin 6 → ℕ |
        (∀ i, 0 < z i ∧ z i ≤ B) ∧
        (∀ i j, i ≠ j → ∀ u v w : ℕ, 0 < u → 0 < v →
          u^14 ≤ B → v^14 ≤ B → w^14 ≤ B → u*z i + w ≠ v*z j) ∧
        ∃ t : ℕ, 0 < t ∧ Squarefree t ∧ Nat.Coprime t (b*c*d*p*q) ∧
          (∀ i, Nat.Coprime (p*q*t) (z i)) ∧ d*q*t ≤ B^3 ∧
          f (z 0) (z 1) (z 2) = d*p*t ∧ f (z 3) (z 4) (z 5) = d*q*t ∧
          R (d*p*t) ≤ K ∧ R (d*q*t) ≤ K}.ncard : ℝ) /
        (B : ℝ)^3) atTop (𝓝 0)

/-- For each possible small-prime part d = j + 1, fix a prime batch before X grows.
A dense cutoff forces many distinct common quotients for at least one batch. -/
def H2 : Prop :=
  ∀ b c : ℕ, (b = 1 ∧ 0 < c ∨ 1 < b ∧ b < c) →
  (∀ ℓ, b.factorization ℓ < 3) → (∀ ℓ, c.factorization ℓ < 3) →
  ∀ K : ℕ, 0 < K →
  let f := fun x y z : ℕ => x^3 + b*y^3 + c*z^3
  let R := fun n : ℕ =>
    {x : Fin 3 → ℕ | (∀ i, 0 < x i) ∧ f (x 0) (x 1) (x 2) = n}.ncard
  let Q := fun d p q B : ℕ =>
    {t : ℕ | ∃ z : Fin 6 → ℕ,
      (∀ i, 0 < z i ∧ z i ≤ B) ∧
      (∀ i j, i ≠ j → ∀ u v w : ℕ, 0 < u → 0 < v →
        u^14 ≤ B → v^14 ≤ B → w^14 ≤ B → u*z i + w ≠ v*z j) ∧
      0 < t ∧ Squarefree t ∧ Nat.Coprime t (b*c*d*p*q) ∧
      (∀ i, Nat.Coprime (p*q*t) (z i)) ∧ d*q*t ≤ B^3 ∧
      f (z 0) (z 1) (z 2) = d*p*t ∧ f (z 3) (z 4) (z 5) = d*q*t ∧
      R (d*p*t) ≤ K ∧ R (d*q*t) ≤ K}.ncard
  ∀ ε : ℝ, 0 < ε → ∃ D L : ℕ, ∀ P : ℕ → Finset ℕ,
    (∀ j ∈ Finset.range D,
      (∀ p ∈ P j, Nat.Prime p ∧ L < p ∧ b*c*(j+1) < p) ∧
      (L : ℝ) ≤ ∑ p ∈ P j, (1 : ℝ) / p) →
    ∀ᶠ X : ℕ in atTop, ε ≤ {n | 0 < R n ∧ R n ≤ K}.partialDensity Set.univ X →
      let B := Nat.nthRoot 3 X
      ∃ j ∈ Finset.range D,
        B^3 ≤ ∑ p ∈ P j, ∑ q ∈ (P j).filter (p < ·), Q (j+1) p q B

section Helpers

private def cubic (b c x y z : ℕ) : ℕ := x^3 + b*y^3 + c*z^3

private noncomputable def reps (b c n : ℕ) : ℕ :=
  {x : Fin 3 → ℕ | (∀ i, 0 < x i) ∧ cubic b c (x 0) (x 1) (x 2) = n}.ncard

private def separated (B : ℕ) (z : Fin 6 → ℕ) : Prop :=
  ∀ i j, i ≠ j → ∀ u v w : ℕ, 0 < u → 0 < v →
    u^14 ≤ B → v^14 ≤ B → w^14 ≤ B → u*z i + w ≠ v*z j

private def eligible (b c K d p q B : ℕ) (z : Fin 6 → ℕ) (t : ℕ) : Prop :=
  0 < t ∧ Squarefree t ∧ Nat.Coprime t (b*c*d*p*q) ∧
  (∀ i, Nat.Coprime (p*q*t) (z i)) ∧ d*q*t ≤ B^3 ∧
  cubic b c (z 0) (z 1) (z 2) = d*p*t ∧ cubic b c (z 3) (z 4) (z 5) = d*q*t ∧
  reps b c (d*p*t) ≤ K ∧ reps b c (d*q*t) ≤ K

private def points (b c K d p q B : ℕ) : Set (Fin 6 → ℕ) :=
  {z | (∀ i, 0 < z i ∧ z i ≤ B) ∧ separated B z ∧ ∃ t, eligible b c K d p q B z t}

private noncomputable def quotients (b c K d p q B : ℕ) : ℕ :=
  {t | ∃ z : Fin 6 → ℕ,
    (∀ i, 0 < z i ∧ z i ≤ B) ∧ separated B z ∧ eligible b c K d p q B z t}.ncard

private lemma quotient_le (b c K d p q B : ℕ) (hd : 0 < d) (hp : 0 < p) :
    quotients b c K d p q B ≤ (points b c K d p q B).ncard := by
  let box := Fintype.piFinset fun _ : Fin 6 => Finset.range (B+1)
  have hf : (points b c K d p q B).Finite := by
    refine box.finite_toSet.subset ?_
    intro z hz
    exact Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hz.1 i).2)
  let recover := fun z : Fin 6 → ℕ => cubic b c (z 0) (z 1) (z 2) / (d*p)
  unfold quotients
  refine le_trans ?_ (Set.ncard_image_le (f := recover) hf)
  refine Set.ncard_le_ncard ?_ (hf.image recover)
  rintro t ⟨z, hbox, hsep, ht⟩
  refine ⟨z, ⟨hbox, hsep, t, ht⟩, ?_⟩
  have he : cubic b c (z 0) (z 1) (z 2) = d*p*t := ht.2.2.2.2.2.1
  unfold recover
  rw [he, Nat.mul_div_cancel_left _ (Nat.mul_pos hd hp)]

private lemma finite_sum_zero {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun B => ∑ i ∈ s, f i B) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum (f := f) (a := fun _ => (0 : ℝ)) s h)

private lemma batch_bound (b c K d : ℕ) (hd : 0 < d) (P : Finset ℕ)
    (hp : ∀ p ∈ P, 0 < p)
    (h : ∀ p ∈ P, ∀ q ∈ P, p < q →
      Tendsto (fun B : ℕ => ((points b c K d p q B).ncard : ℝ) / (B : ℝ)^3)
        atTop (𝓝 0)) :
    ∀ᶠ B : ℕ in atTop, (∑ p ∈ P, ∑ q ∈ P.filter (p < ·), quotients b c K d p q B) < B^3 := by
  let F (p q B : ℕ) : ℝ := (quotients b c K d p q B : ℝ) / (B : ℝ)^3
  have hs : Tendsto (fun B => ∑ p ∈ P, ∑ q ∈ P.filter (p < ·), F p q B) atTop (𝓝 0) := by
    apply finite_sum_zero P (fun p B => ∑ q ∈ P.filter (p < ·), F p q B)
    intro p hP
    apply finite_sum_zero _ (F p)
    intro q hQ
    obtain ⟨hq, hpq⟩ := Finset.mem_filter.mp hQ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h p hP q hq hpq)
    · intro B
      unfold F
      positivity
    · intro B
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Nat.cast_le.mpr (quotient_le b c K d p q B hd (hp p hP))
  filter_upwards [(tendsto_order.mp hs).2 1 zero_lt_one, eventually_gt_atTop 0] with B hB hpos
  simp only [F, ← Finset.sum_div] at hB
  have hlt := (div_lt_iff₀ (show 0 < (B : ℝ)^3 by positivity)).mp hB
  rw [one_mul] at hlt
  exact_mod_cast hlt

private lemma capped_zero (h₁ : H1) (h₂ : H2) (b c : ℕ)
    (shape : b = 1 ∧ 0 < c ∨ 1 < b ∧ b < c)
    (fb : ∀ ℓ, b.factorization ℓ < 3) (fc : ∀ ℓ, c.factorization ℓ < 3)
    (K : ℕ) (hK : 0 < K) :
    {n | 0 < reps b c n ∧ reps b c n ≤ K}.HasDensity 0 := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ =>
      ha.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  intro ε hε
  obtain ⟨D, L, extract⟩ := h₂ b c shape fb fc K hK ε hε
  choose P hP using fun j : ℕ => h₁ b c shape fb fc (j+1) K (Nat.succ_pos j) hK L
  have small : ∀ᶠ B : ℕ in atTop, ∀ j ∈ Finset.range D,
      (∑ p ∈ P j, ∑ q ∈ (P j).filter (p < ·), quotients b c K (j+1) p q B) < B^3 := by
    apply (eventually_all_finset _).mpr
    intro j _
    exact batch_bound b c K (j+1) (Nat.succ_pos j) (P j)
      (fun p hp => ((hP j).1 p hp).1.pos) (hP j).2.2
  have ht : Tendsto (Nat.nthRoot 3) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (m^3)] with X hX
    exact (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hX
  have large := extract P (fun j _ => ⟨(hP j).1, (hP j).2.1⟩)
  filter_upwards [large, ht.eventually small] with X hX hsmall
  apply lt_of_not_ge
  intro hdense
  obtain ⟨j, hj, hmany⟩ := hX hdense
  exact (not_le_of_gt (hsmall j hj)) hmany

section Kernels

open Nat

private def IsKernel (r d : ℕ) : Prop :=
  0 < d ∧ ∀ p, d.factorization p = 0 ∨
    r < d.factorization p ∧ d.factorization p < 2 * r

private def kernelExponent (r e : ℕ) : ℕ :=
  if e % r = 0 then 0 else r + e % r

private def baseExponent (r e : ℕ) : ℕ :=
  e / r - if e % r = 0 then 0 else 1

private lemma kernelExponent_range {r e : ℕ} (hr : 0 < r) :
    kernelExponent r e = 0 ∨ r < kernelExponent r e ∧ kernelExponent r e < 2 * r := by
  unfold kernelExponent
  split
  · exact Or.inl rfl
  · have h := Nat.mod_lt e hr
    omega

private lemma exponent_split {r e : ℕ} (hr : 0 < r) (he : e = 0 ∨ r ≤ e) :
    r * baseExponent r e + kernelExponent r e = e := by
  have hDiv := Nat.div_add_mod e r
  by_cases h : e % r = 0
  · simpa [baseExponent, kernelExponent, h] using hDiv
  · have hrle : r ≤ e := by rcases he with rfl | he <;> simp_all
    have hc : 1 ≤ e / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hrle)
    have hstep : r * (e / r - 1) + r = r * (e / r) := by
      calc
        r * (e / r - 1) + r = r * (e / r - 1) + r * 1 := by rw [Nat.mul_one]
        _ = r * ((e / r - 1) + 1) := (Nat.mul_add ..).symm
        _ = _ := by rw [Nat.sub_add_cancel hc]
    simp only [baseExponent, kernelExponent, h, if_false, ← Nat.add_assoc, hstep]
    exact hDiv

private lemma full_valuation {r n p : ℕ} (h : r.Full n) :
    n.factorization p = 0 ∨ r ≤ n.factorization p := by
  by_cases hp : p ∈ n.primeFactors
  · exact Or.inr ((Nat.Prime.pow_dvd_iff_le_factorization
      (Nat.prime_of_mem_primeFactors hp) ((Nat.mem_primeFactors.mp hp).2.2)).mp (h p hp))
  · exact Or.inl (Finsupp.notMem_support_iff.mp hp)

private lemma positive_product (f : ℕ →₀ ℕ) (hf : ∀ p ∈ f.support, p.Prime) :
    0 < f.prod (· ^ ·) := by
  apply Finset.prod_pos
  exact fun p hp => Nat.pow_pos (hf p hp).pos

/-- Canonical rth-power decomposition of every positive r-full integer.
The kernel contains each prime to an exponent in [r+1, 2r-1]. -/
private lemma exists_kernel {r n : ℕ} (hr : 0 < r) (hn : 0 < n) (hfull : r.Full n) :
    ∃ ad : ℕ × ℕ, 0 < ad.1 ∧ IsKernel r ad.2 ∧ n = ad.1 ^ r * ad.2 := by
  let f := n.factorization.mapRange (baseExponent r) (by simp [baseExponent])
  let g := n.factorization.mapRange (kernelExponent r) (by simp [kernelExponent])
  let a := f.prod (· ^ ·)
  let d := g.prod (· ^ ·)
  have hf : ∀ p ∈ f.support, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  have hg : ∀ p ∈ g.support, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  have hfa : a.factorization = f := Nat.prod_pow_factorization_eq_self hf
  have hgd : d.factorization = g := Nat.prod_pow_factorization_eq_self hg
  have ha : 0 < a := positive_product _ hf
  have hd : 0 < d := positive_product _ hg
  have hdk : IsKernel r d := by
    refine ⟨hd, fun p => ?_⟩
    rw [hgd]
    exact kernelExponent_range hr
  have he : n = a ^ r * d := by
    apply Nat.factorization_inj hn.ne' (Nat.mul_ne_zero (pow_ne_zero _ ha.ne') hd.ne')
    rw [Nat.factorization_mul (pow_ne_zero _ ha.ne') hd.ne', Nat.factorization_pow, hfa, hgd]
    ext p
    exact (exponent_split hr (full_valuation hfull)).symm
  exact ⟨(a,d),ha,hdk,he⟩

end Kernels

open Finset

private def IsCore (r d : ℕ) : Prop :=
  0 < d ∧ ∀ p, d.factorization p = 0 ∨ r < d.factorization p ∧ d.factorization p < 2*r

private abbrev Core (r : ℕ) := {d : ℕ // IsCore r d}

private lemma core_decompose {r n : ℕ} (hr : 0 < r) (hn : 0 < n) (h : r.Full n) :
    ∃ (d : Core r) (x : ℕ), 0 < x ∧ n = d.val*x^r := by
  obtain ⟨a,ha⟩ := exists_kernel hr hn h
  obtain ⟨hx,hd,hEq⟩ := ha
  exact ⟨⟨a.2,hd⟩,a.1,hx,hEq.trans (mul_comm _ _)⟩

private def powerExponent (r : ℕ) (i : Fin (r-1)) : ℕ := r+1+i.val

private noncomputable def exponentBin (r d : ℕ) (i : Fin (r-1)) : ℕ →₀ ℕ :=
  d.factorization.mapRange (fun e => if e=powerExponent r i then 1 else 0)
    (by rw [if_neg]; unfold powerExponent; omega)

private noncomputable def binBase (r d : ℕ) (i : Fin (r-1)) : ℕ :=
  (exponentBin r d i).prod (· ^ ·)

private lemma binBase_pos (r d : ℕ) (i : Fin (r-1)) : 0 < binBase r d i := by
  unfold binBase Finsupp.prod
  exact Finset.prod_pos fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)).pos _

private lemma binBase_factorization (r d : ℕ) (i : Fin (r-1)) :
    (binBase r d i).factorization = exponentBin r d i := by
  exact Nat.prod_pow_factorization_eq_self
    (fun p hp => Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp))

/-- Group the prime factors of a canonical coefficient by their exponent. -/
private lemma core_eq_product_powers {r d : ℕ} (hd : IsCore r d) :
    d = ∏ i : Fin (r-1), binBase r d i ^ powerExponent r i := by
  symm
  apply Nat.factorization_inj
    ((Finset.prod_pos fun i _ => pow_pos (binBase_pos r d i) _).ne') hd.1.ne'
  rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (binBase_pos r d i).ne')]
  simp only [Nat.factorization_pow,binBase_factorization]
  ext p
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, nsmul_eq_mul, exponentBin, Finsupp.mapRange_apply]
  rcases hd.2 p with hZero | ⟨hLower,hUpper⟩
  · simp only [hZero]
    apply Finset.sum_eq_zero
    intro i _
    have hi : 0 ≠ powerExponent r i := by dsimp [powerExponent]; omega
    rw [if_neg hi, mul_zero]
  · let j : Fin (r-1) := ⟨d.factorization p-r-1, by omega⟩
    have hj : powerExponent r j = d.factorization p := by
      dsimp [powerExponent,j]
      omega
    rw [Finset.sum_eq_single j]
    · rw [hj,if_pos rfl,mul_one]
      rfl
    · intro i _ hij
      have hi : d.factorization p ≠ powerExponent r i := by
        intro he
        apply hij
        apply Fin.ext
        dsimp [powerExponent] at hj he
        omega
      simp [hi]
    · simp

private lemma summable_finite_product {n : ℕ} {A : Fin n → Type*}
    (f : (i : Fin n) → A i → ℝ) (hf : ∀ i, Summable (f i)) :
    Summable (fun a : (i : Fin n) → A i => ∏ i, f i (a i)) := by
  induction n with
  | zero =>
    let : Unique ((i : Fin 0) → A i) :=
      ⟨⟨fun i => Fin.elim0 i⟩,fun a => funext fun i => Fin.elim0 i⟩
    exact (hasSum_fintype _).summable
  | succ n ih =>
    let g (i : Fin n) := f i.succ
    have hg := ih g (fun i => hf i.succ)
    have hProd := summable_mul_of_summable_norm (hf 0).norm hg.norm
    let e : ((i : Fin (n+1)) → A i) → A 0 × ((i : Fin n) → A i.succ) :=
      fun a => (a 0,fun i => a i.succ)
    have he : Function.Injective e := by
      intro a b h
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact congrArg Prod.fst h
      · exact congrArg (fun x => x.2 j) h
    simpa only [e,g,Fin.prod_univ_succ,Function.comp_def] using hProd.comp_injective he

private noncomputable def coreWeight (s : ℝ) (d : ℕ) : ℝ := (d : ℝ)^(-s)

private lemma coreWeight_nonneg (s : ℝ) (d : ℕ) : 0 ≤ coreWeight s d :=
  Real.rpow_nonneg (by positivity) _

/-- Canonical coefficient weights are summable as soon as s(r+1)>1.
In particular, the critical weight d^(-1/r) is summable. -/
private lemma summable_coreWeight {r : ℕ} {s : ℝ} (hs : 0 < s) (hThreshold : 1 < (r+1 : ℝ)*s) :
    Summable (fun d : Core r => coreWeight s d.val) := by
  let f (i : Fin (r-1)) (b : ℕ) := (b : ℝ)^(-((powerExponent r i : ℝ)*s))
  have hf (i : Fin (r-1)) : Summable (f i) := by
    apply Real.summable_nat_rpow.mpr
    have hE : (r+1 : ℝ) ≤ (powerExponent r i : ℝ) := by
      exact_mod_cast (show r+1 ≤ powerExponent r i from Nat.le_add_right _ _)
    linarith [mul_le_mul_of_nonneg_right hE hs.le]
  let e (d : Core r) (i : Fin (r-1)) := binBase r d.val i
  have he : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    rw [core_eq_product_powers x.property,core_eq_product_powers y.property]
    exact Finset.prod_congr rfl
      (fun i _ => congrArg (fun b : ℕ => b^powerExponent r i) (congrFun h i))
  have hProd := (summable_finite_product f hf).comp_injective he
  apply hProd.congr
  intro d
  rw [Function.comp_apply]
  unfold coreWeight
  rw [core_eq_product_powers d.property, Nat.cast_prod, ← Real.finsetProd_rpow]
  · apply Finset.prod_congr rfl
    intro i _
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity)]
    simp [e,f]
  · intro i _
    positivity

private lemma summable_critical_coreWeight {r : ℕ} (hr : 0 < r) :
    Summable (fun d : Core r => coreWeight (1/(r : ℝ)) d.val) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  apply summable_coreWeight (by positivity)
  field_simp
  linarith

private def oneCore (r : ℕ) : Core r := ⟨1, by simp [IsCore]⟩

private def Represented (r n : ℕ) : Prop :=
  ∃ S : Multiset ℕ, S.card ≤ r ∧ (∀ x ∈ S, r.Full x) ∧ n = S.sum

private def diagonalValue {r : ℕ} (d : Fin r → Core r) (x : Fin r → ℕ) : ℕ :=
  ∑ i, (d i).val * (x i)^r

private lemma represented_diagonal {r n : ℕ} (hr : 0 < r) :
    Represented r n → ∃ (d : Fin r → Core r) (x : Fin r → ℕ), n=diagonalValue d x := by
  rintro ⟨S,hCard,hFull,hSum⟩
  let l := S.toList ++ List.replicate (r-S.card) 0
  have hl : l.length = r := by
    simp [l,Nat.add_sub_of_le hCard]
  let v (i : Fin r) := l.get (Fin.cast hl.symm i)
  have hvMem (i : Fin r) : v i ∈ l := List.get_mem ..
  have hvFull (i : Fin r) : r.Full (v i) := by
    have h := hvMem i
    simp only [l,List.mem_append,Multiset.mem_toList] at h
    rcases h with h | h
    · exact hFull _ h
    · rw [List.eq_of_mem_replicate h]
      simp [Nat.Full]
  let e : Fin r ≃ Fin l.length :=
    ⟨Fin.cast hl.symm, Fin.cast hl, fun i => Fin.ext rfl, fun i => Fin.ext rfl⟩
  have hvSum : (∑ i, v i) = n := by
    calc
      _ = ∑ i : Fin l.length, l.get i :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = l.sum := by rw [← List.sum_ofFn,List.ofFn_get]
      _ = n := by simp [l,hSum]
  have hPoint (i : Fin r) : ∃ (di : Core r) (xi : ℕ), v i=di.val*xi^r := by
    rcases eq_or_ne (v i) 0 with h | h
    · refine ⟨oneCore r,0,?_⟩
      simp [h,hr.ne']
    · obtain ⟨di,xi,_,hi⟩ := core_decompose hr (Nat.pos_of_ne_zero h) (hvFull i)
      exact ⟨di,xi,hi⟩
  choose d x h using hPoint
  refine ⟨d,x,hvSum.symm.trans ?_⟩
  exact Finset.sum_congr rfl (fun i _ => h i)

private noncomputable def tupleCoreWeight {r : ℕ} (s : ℝ) (d : Fin r → Core r) : ℝ :=
  ∏ i, coreWeight s (d i).val

private lemma summable_critical_tupleCoreWeight {r : ℕ} (hr : 0 < r) :
    Summable (tupleCoreWeight (r := r) (1/(r : ℝ))) := by
  unfold tupleCoreWeight
  exact summable_finite_product (A := fun _ : Fin r => Core r)
    (fun _ d => coreWeight (1/(r : ℝ)) d.val) (fun _ => summable_critical_coreWeight hr)

private def normalizedCoefficients {r : ℕ} (d : Fin r → Core r) (x : Fin r → ℕ) :
    Fin r → Core r :=
  fun i => if x i = 0 then oneCore r else d i

private lemma normalizedValue {r : ℕ} (hr : 0 < r) (d : Fin r → Core r) (x : Fin r → ℕ) :
    diagonalValue (normalizedCoefficients d x) x = diagonalValue d x := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i = 0 <;> simp [normalizedCoefficients,h,hr.ne']

private noncomputable def coreBox (r X : ℕ) : Finset (Core r) := by
  let B := (Finset.range (X+1)).filter (IsCore r)
  let e : (↑B : Type) ↪ Core r :=
    ⟨fun d => ⟨d.val,(Finset.mem_filter.mp d.property).2⟩,
      fun a b h => Subtype.ext (congrArg (fun d : Core r => d.val) h)⟩
  exact B.attach.map e

private lemma mem_coreBox {r X : ℕ} (d : Core r) (hd : d.val ≤ X) :
    d ∈ coreBox r X := by
  unfold coreBox
  exact Finset.mem_map.mpr ⟨⟨d.val,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hd),d.property⟩⟩,Finset.mem_attach _ _,rfl⟩

private noncomputable def rootCap {r : ℕ} (X : ℕ) (d : Core r) : ℝ :=
  ((X : ℝ)/(d.val : ℝ))^(1/(r : ℝ))

private noncomputable def rootBox {r : ℕ} (X : ℕ) (d : Fin r → Core r) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i => Finset.range (⌊rootCap X (d i)⌋₊+1)

private lemma summand_le_diagonal {r : ℕ} (d : Fin r → Core r) (x : Fin r → ℕ) (i : Fin r) :
    (d i).val*(x i)^r ≤ diagonalValue d x := by
  unfold diagonalValue
  exact Finset.single_le_sum (f := fun j => (d j).val*(x j)^r)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma mem_rootBox_of_le {r X : ℕ} (hr : 0 < r) (d : Fin r → Core r)
    (x : Fin r → ℕ) (h : diagonalValue d x ≤ X) : x ∈ rootBox X d := by
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_range.mpr
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  have hdi : (0 : ℝ) < (d i).val := by exact_mod_cast (d i).property.1
  have hri : (0 : ℝ) < r := by exact_mod_cast hr
  have hMul : (d i).val * (x i)^r ≤ X := (summand_le_diagonal d x i).trans h
  have hPow : (x i : ℝ)^r ≤ (X : ℝ)/(d i).val := by
    apply (le_div_iff₀ hdi).mpr
    rw [mul_comm]
    exact_mod_cast hMul
  unfold rootCap
  rw [one_div]
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hri).mpr
  simpa only [Real.rpow_natCast] using hPow

private lemma card_rootBox_le {r X : ℕ} (hr : 0 < r) (d : Fin r → Core r)
    (hd : ∀ i, (d i).val ≤ X) :
    ((rootBox X d).card : ℝ) ≤ 2^r*(X : ℝ)*tupleCoreWeight (1/(r : ℝ)) d := by
  have hri : (0 : ℝ) < r := by exact_mod_cast hr
  have hdi (i : Fin r) : (0 : ℝ) < (d i).val := by exact_mod_cast (d i).property.1
  have hCap (i : Fin r) : 1 ≤ rootCap X (d i) := by
    have hDiv : 1 ≤ (X : ℝ)/(d i).val := (le_div_iff₀ (hdi i)).mpr (by simpa using
      (show ((d i).val : ℝ) ≤ (X : ℝ) by exact_mod_cast hd i))
    unfold rootCap
    exact Real.one_le_rpow hDiv (by positivity)
  unfold rootBox
  rw [Fintype.card_piFinset,Nat.cast_prod]
  simp only [Finset.card_range,Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ ∏ i, 2*rootCap X (d i) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro i _
      have := Nat.floor_le ((by norm_num : (0 : ℝ)≤1).trans (hCap i))
      linarith [hCap i]
    _ = 2^r*(X : ℝ)*tupleCoreWeight (1/(r : ℝ)) d := by
      unfold tupleCoreWeight rootCap coreWeight
      have hTerm (i : Fin r) :
          ((X : ℝ)/(d i).val)^(1/(r : ℝ)) =
            (X : ℝ)^(1/(r : ℝ))*((d i).val : ℝ)^(-(1/(r : ℝ))) := by
        rw [Real.div_rpow (by positivity) (hdi i).le, Real.rpow_neg (hdi i).le, div_eq_mul_inv]
      simp_rw [hTerm, ← mul_assoc]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ hri.ne', Real.rpow_one]

private def finiteValues {r : ℕ} (D : Finset (Fin r → Core r)) : Set ℕ :=
  {n | ∃ d ∈ D, ∃ x : Fin r → ℕ, n=diagonalValue d x}

private noncomputable def tailBox {r : ℕ} (D : Finset (Fin r → Core r)) (X : ℕ) :
    Finset (Fin r → Core r) := by
  exact (Fintype.piFinset fun _ : Fin r => coreBox r X).filter (fun d => d ∉ D)

private lemma tupleCoreWeight_nonneg {r : ℕ} (s : ℝ) (d : Fin r → Core r) :
    0 ≤ tupleCoreWeight s d :=
  Finset.prod_nonneg (fun _ _ => coreWeight_nonneg _ _)

private lemma le_of_mem_coreBox {r X : ℕ} {d : Core r} (h : d ∈ coreBox r X) :
    d.val ≤ X := by
  unfold coreBox at h
  obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp h
  exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp a.property).1)

private lemma ncard_tail_le {r X : ℕ} (hr : 0 < r) (hX : 0 < X)
    (D : Finset (Fin r → Core r)) :
    (({n | Represented r n} \ finiteValues D) ∩ Set.Iio X).ncard ≤
      ∑ d ∈ tailBox D X, (rootBox X d).card := by
  let T := tailBox D X
  let V := T.biUnion fun d => (rootBox X d).image (diagonalValue d)
  have hSub : (({n | Represented r n} \ finiteValues D) ∩ Set.Iio X) ⊆ (V : Set ℕ) := by
    intro n hn
    obtain ⟨⟨hRep,hOut⟩,hLt⟩ := hn
    obtain ⟨d,x,hEq⟩ := represented_diagonal hr hRep
    let e := normalizedCoefficients d x
    have he : n = diagonalValue e x := hEq.trans (normalizedValue hr d x).symm
    have hNear : diagonalValue e x ≤ X := he ▸ (le_of_lt hLt)
    have hBound (i : Fin r) : (e i).val ≤ X := by
      by_cases h0 : x i = 0
      · simpa [e,normalizedCoefficients,h0,oneCore] using (show 1 ≤ X from hX)
      · have hPow : 1 ≤ (x i)^r := pow_pos (Nat.pos_of_ne_zero h0) _
        have h := Nat.mul_le_mul_left (e i).val hPow
        rw [mul_one] at h
        exact h.trans ((summand_le_diagonal e x i).trans hNear)
    have hT : e ∈ T := by
      apply Finset.mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mpr fun i => mem_coreBox _ (hBound i),?_⟩
      exact fun h => hOut ⟨e,h,x,he⟩
    exact Finset.mem_biUnion.mpr ⟨e,hT,
      Finset.mem_image.mpr ⟨x,mem_rootBox_of_le hr _ _ hNear,he.symm⟩⟩
  calc
    _ ≤ V.card := by simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hSub V.finite_toSet
    _ ≤ ∑ d ∈ T, ((rootBox X d).image (diagonalValue d)).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun _ _ => Finset.card_image_le

private lemma densityRatio (S : Set ℕ) (X : ℕ) :
    S.partialDensity Set.univ X = ((S ∩ Set.Iio X).ncard : ℝ)/(X : ℝ) := by
  simp [Set.partialDensity]

private lemma density_tail_le {r X : ℕ} (hr : 0 < r) (hX : 0 < X)
    (D : Finset (Fin r → Core r)) :
    ({n | Represented r n} \ finiteValues D).partialDensity Set.univ X ≤
      2^r*∑ d ∈ tailBox D X, tupleCoreWeight (1/(r : ℝ)) d := by
  have hXR : 0 < (X : ℝ) := by exact_mod_cast hX
  rw [densityRatio]
  apply (div_le_iff₀ hXR).mpr
  calc
    _ ≤ ∑ d ∈ tailBox D X, ((rootBox X d).card : ℝ) := by
      exact_mod_cast ncard_tail_le hr hX D
    _ ≤ ∑ d ∈ tailBox D X, 2^r*(X : ℝ)*tupleCoreWeight (1/(r : ℝ)) d := by
      apply Finset.sum_le_sum
      intro d hd
      apply card_rootBox_le hr
      intro i
      exact le_of_mem_coreBox (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1 i)
    _ = _ := by rw [← Finset.mul_sum]; ring

private lemma exists_small_tail_sum {α : Type*} {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    (hs : Summable w) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Finset α, ∀ T : Finset α, Disjoint D T → (∑ a ∈ T, w a) < ε := by
  have he : ∀ᶠ D : Finset α in atTop, (∑' a, w a)-ε < ∑ a ∈ D, w a :=
    (tendsto_order.1 hs.hasSum).1 _ (by linarith)
  obtain ⟨D,hD⟩ := eventually_atTop.1 he
  refine ⟨D,fun T hDT => ?_⟩
  have h := hs.sum_le_tsum (D ∪ T) (fun a _ => hw a)
  rw [Finset.sum_union hDT] at h
  linarith [hD D le_rfl]

/-- A finite family of fixed diagonal forms uniformly approximates the
powerful sumset in partial density, for any positive exponent. -/
private lemma exists_uniform_finite_approximation {r : ℕ} (hr : 0 < r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : Finset (Fin r → Core r), ∀ X : ℕ,
      ({n | Represented r n} \ finiteValues D).partialDensity Set.univ X < ε := by
  have hPow : 0 < (2 : ℝ)^r := by positivity
  obtain ⟨D,hD⟩ := exists_small_tail_sum (tupleCoreWeight_nonneg _)
    (summable_critical_tupleCoreWeight hr) (ε/2^r) (by positivity)
  refine ⟨D,fun X => ?_⟩
  by_cases hX : X = 0
  · simpa [hX,densityRatio] using hε
  have hBound := density_tail_le hr (Nat.pos_of_ne_zero hX) D
  apply hBound.trans_lt
  have hDisj : Disjoint D (tailBox D X) := Finset.disjoint_left.mpr
    (fun _ hd ht => (Finset.mem_filter.mp ht).2 hd)
  have h := hD _ hDisj
  have h' := mul_lt_mul_of_pos_left h hPow
  simpa [mul_div_cancel₀ _ hPow.ne',mul_comm] using h'

private def diagonalValues {r : ℕ} (d : Fin r → Core r) : Set ℕ :=
  {n | ∃ x : Fin r → ℕ, n = diagonalValue d x}

private lemma partialDensity_nonneg (S : Set ℕ) (X : ℕ) :
    0 ≤ S.partialDensity Set.univ X := by rw [densityRatio]; positivity

private lemma partialDensity_mono {S T : Set ℕ} (h : S ⊆ T) (X : ℕ) :
    S.partialDensity Set.univ X ≤ T.partialDensity Set.univ X := by
  rw [densityRatio,densityRatio]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ h)
    ((Set.finite_Iio _).inter_of_right _)

private lemma partialDensity_union_le (S T : Set ℕ) (X : ℕ) :
    (S ∪ T).partialDensity Set.univ X ≤
      S.partialDensity Set.univ X+T.partialDensity Set.univ X := by
  rw [densityRatio,densityRatio,densityRatio, ← add_div, Set.union_inter_distrib_right]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Set.ncard_union_le (S ∩ Set.Iio X) (T ∩ Set.Iio X)

private lemma hasDensity_zero_union {S T : Set ℕ} (hS : S.HasDensity 0)
    (hT : T.HasDensity 0) : (S ∪ T).HasDensity 0 := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun X => S.partialDensity Set.univ X+T.partialDensity Set.univ X) atTop (𝓝 0)
      from by simpa using hS.add hT)
  · exact partialDensity_nonneg _
  · exact partialDensity_union_le _ _

private lemma finiteValues_hasDensity_zero {r : ℕ} (D : Finset (Fin r → Core r))
    (h : ∀ d : Fin r → Core r, (diagonalValues d).HasDensity 0) :
    (finiteValues D).HasDensity 0 := by
  induction D using Finset.induction_on with
  | empty => simp [finiteValues]
  | @insert d D hd ih =>
    have he : finiteValues (insert d D) = diagonalValues d ∪ finiteValues D := by
      ext n
      simp only [finiteValues,diagonalValues,Set.mem_ofPred_eq,Set.mem_union,Finset.mem_insert]
      constructor
      · rintro ⟨a,rfl | ha,x,hx⟩
        · exact Or.inl ⟨x,hx⟩
        · exact Or.inr ⟨a,ha,x,hx⟩
      · rintro (⟨x,hx⟩ | ⟨a,ha,x,hx⟩)
        · exact ⟨d,Or.inl rfl,x,hx⟩
        · exact ⟨a,Or.inr ha,x,hx⟩
    rw [he]
    exact hasDensity_zero_union (h d) ih

private lemma zero_of_diagonals {r : ℕ} (hr : 0 < r)
    (h : ∀ d : Fin r → Core r, (diagonalValues d).HasDensity 0) :
    {n | Represented r n}.HasDensity 0 := by
  rw [Set.HasDensity]
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun X => ha.trans_le (partialDensity_nonneg _ X))
  · intro b hb
    obtain ⟨D,hD⟩ := exists_uniform_finite_approximation hr (b/2) (by positivity)
    have hf := finiteValues_hasDensity_zero D h
    have hNear := (tendsto_order.1 hf).2 (b/2) (by positivity)
    filter_upwards [hNear] with X hX
    let S : Set ℕ := {n | Represented r n}
    have hSub : S ⊆ finiteValues D ∪ (S \ finiteValues D) := by
      intro n hn
      by_cases he : n ∈ finiteValues D
      · exact Or.inl he
      · exact Or.inr ⟨hn,he⟩
    have hU := (partialDensity_mono hSub X).trans (partialDensity_union_le _ _ X)
    linarith [hD X]

private lemma zero_of_scaled_subset {S T : Set ℕ} {c : ℕ} (hc : 0 < c)
    (h : ∀ n ∈ S, c*n ∈ T) (hT : T.HasDensity 0) : S.HasDensity 0 := by
  have ht : Tendsto (fun X : ℕ => c*X) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X hc) tendsto_id
  have H : Tendsto (fun X : ℕ => (c : ℝ) * T.partialDensity Set.univ (c*X)) atTop (𝓝 0) :=
    by simpa only [Function.comp_def,mul_zero] using (hT.comp ht).const_mul (c : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
  · intro X
    simp [Set.partialDensity]
    positivity
  · intro X
    have sub : (fun n : ℕ => c*n) '' (S ∩ Set.Iio X) ⊆ T ∩ Set.Iio (c*X) := by
      rintro _ ⟨n,⟨hn,hX⟩,rfl⟩
      exact ⟨h n hn, Nat.mul_lt_mul_of_pos_left hX hc⟩
    have hcard := Set.ncard_le_ncard sub ((Set.finite_Iio _).inter_of_right _)
    rw [Set.ncard_image_of_injective _ (fun _ _ hab => Nat.eq_of_mul_eq_mul_left hc hab)] at hcard
    have hreal : ((S ∩ Set.Iio X).ncard : ℝ) ≤ (T ∩ Set.Iio (c*X)).ncard := by
      exact_mod_cast hcard
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    simp only [Set.partialDensity,Set.univ_inter,Set.inter_univ,Set.ncard_Iio_nat,Nat.cast_mul]
    simpa [div_eq_mul_inv,hc',mul_comm,mul_left_comm,mul_assoc] using
      (div_le_div_of_nonneg_right hreal (Nat.cast_nonneg X))

private lemma zero_of_subset {S T : Set ℕ} (h : S ⊆ T) (ht : T.HasDensity 0) : S.HasDensity 0 :=
  zero_of_scaled_subset (c := 1) Nat.zero_lt_one (fun _ hn => by simpa using h hn) ht

private lemma split_coefficient (r : ℕ) {n : ℕ} (hn : 0 < n) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ n = b*c^r ∧
      ∀ p, b.factorization p = n.factorization p % r := by
  let f := n.factorization.mapRange (fun e => e%r) (by simp)
  let g := n.factorization.mapRange (fun e => e/r) (by simp)
  have hf (p) (hp : p ∈ f.support) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  have hg (p) (hp : p ∈ g.support) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hp)
  let b := f.prod (· ^ ·)
  let c := g.prod (· ^ ·)
  have hb : 0 < b := Finset.prod_pos (fun p hp => Nat.pow_pos (hf p hp).pos)
  have hc : 0 < c := Finset.prod_pos (fun p hp => Nat.pow_pos (hg p hp).pos)
  have fb : b.factorization = f := Nat.prod_pow_factorization_eq_self hf
  have fc : c.factorization = g := Nat.prod_pow_factorization_eq_self hg
  refine ⟨b,c,hb,hc,?_,fun p => by rw [fb]; rfl⟩
  apply Nat.factorization_inj hn.ne' (Nat.mul_ne_zero hb.ne' (pow_ne_zero _ hc.ne'))
  rw [Nat.factorization_mul hb.ne' (pow_ne_zero _ hc.ne'),Nat.factorization_pow,fb,fc]
  ext p
  exact (Nat.mod_add_div (n.factorization p) r).symm

private lemma heavy_bound (count : ℕ → ℕ) (constant cutoff threshold : ℕ)
    (cutoffPos : 0 < cutoff) (thresholdPos : 0 < threshold)
    (moment : ∑ value ∈ Finset.range cutoff, count value ≤ constant * cutoff) :
    {value | threshold ≤ count value}.partialDensity Set.univ cutoff ≤
      (constant : ℝ) / threshold := by
  let heavy := (Finset.range cutoff).filter (fun value => threshold ≤ count value)
  have counted : {value | threshold ≤ count value} ∩ Set.Iio cutoff = (heavy : Set ℕ) := by
    ext value
    simp [heavy, and_comm]
  have bound : heavy.card * threshold ≤ constant * cutoff := calc
    _ = ∑ value ∈ heavy, threshold := by simp
    _ ≤ ∑ value ∈ heavy, count value :=
      Finset.sum_le_sum fun _ member => (Finset.mem_filter.mp member).2
    _ ≤ ∑ value ∈ Finset.range cutoff, count value := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := moment
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, counted,
    Set.ncard_coe_finset, Set.ncard_Iio_nat]
  apply (div_le_div_iff₀ (by exact_mod_cast cutoffPos) (by exact_mod_cast thresholdPos)).mpr
  exact_mod_cast bound

private lemma support_density (count : ℕ → ℕ) (constant : ℕ)
    (moments : ∀ cutoff, ∑ value ∈ Finset.range cutoff, count value ≤ constant * cutoff)
    (levels : ∀ K > 0, {value | 0 < count value ∧ count value ≤ K}.HasDensity 0) :
    {value | 0 < count value}.HasDensity 0 := by
  apply tendsto_order.mpr
  constructor
  · intro lower below
    exact Eventually.of_forall fun _ =>
      below.trans_le <| div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · intro epsilon epsPos
    obtain ⟨limit, large⟩ := exists_nat_gt ((constant : ℝ) / (epsilon / 2))
    have halfPos : 0 < epsilon / 2 := by positivity
    have small : (constant : ℝ) / ((limit + 1 : ℕ) : ℝ) < epsilon / 2 := by
      apply (div_lt_iff₀ (by positivity)).mpr
      have before := (div_lt_iff₀ halfPos).mp large
      push_cast
      nlinarith
    have near := (tendsto_order.mp (levels (limit+1) (Nat.succ_pos limit))).2
      (epsilon / 2) halfPos
    filter_upwards [near, eventually_ge_atTop 1] with cutoff low cutoffPos
    have split : {value | 0 < count value} =
        {value | 0 < count value ∧ count value ≤ limit + 1} ∪
        {value | limit + 1 ≤ count value} := by
      ext value
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      omega
    rw [split]
    apply (partialDensity_union_le _ _ cutoff).trans_lt
    have heavy := heavy_bound count constant cutoff (limit + 1) cutoffPos
      (Nat.succ_pos limit) (moments cutoff)
    linarith

private noncomputable def triples (X : ℕ) : Finset (Fin 3 → ℕ) :=
  Fintype.piFinset fun _ => Finset.Ioc 0 (Nat.nthRoot 3 X)

private lemma in_triples {b c X : ℕ} (hb : 0 < b) (hc : 0 < c) (x : Fin 3 → ℕ)
    (hx : ∀ i, 0 < x i) (hle : cubic b c (x 0) (x 1) (x 2) ≤ X) :
    x ∈ triples X := by
  apply Fintype.mem_piFinset.mpr
  intro i
  refine Finset.mem_Ioc.mpr ⟨hx i, (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr ?_⟩
  unfold cubic at hle
  have hy := Nat.le_mul_of_pos_left (x 1 ^ 3) hb
  have hz := Nat.le_mul_of_pos_left (x 2 ^ 3) hc
  fin_cases i
  · change x 0 ^ 3 ≤ X
    omega
  · change x 1 ^ 3 ≤ X
    omega
  · change x 2 ^ 3 ≤ X
    omega

/-- Every positive triple contributes to just one fiber. -/
private lemma first_moment (b c : ℕ) (hb : 0 < b) (hc : 0 < c) (X : ℕ) :
    ∑ n ∈ Finset.range X, reps b c n ≤ 1 * X := by
  let f (x : Fin 3 → ℕ) := cubic b c (x 0) (x 1) (x 2)
  calc
    _ ≤ ∑ n ∈ Finset.range X, ((triples X).filter (fun x => f x = n)).card := by
      apply Finset.sum_le_sum
      intro n hn
      unfold reps
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
      intro x hx
      exact Finset.mem_filter.mpr ⟨in_triples hb hc x hx.1
        (hx.2.le.trans (Finset.mem_range.mp hn).le), hx.2⟩
    _ = ((triples X).filter (fun x => f x ∈ Finset.range X)).card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ f
    _ ≤ (triples X).card := Finset.card_filter_le _ _
    _ = Nat.nthRoot 3 X ^ 3 := by simp [triples]
    _ ≤ 1 * X := by
      rw [one_mul]
      exact Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))

private def positiveValues (b c : ℕ) : Set ℕ :=
  {n | ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ cubic b c x y z = n}

private lemma positive_zero (h₁ : H1) (h₂ : H2) (b c : ℕ)
    (shape : b = 1 ∧ 0 < c ∨ 1 < b ∧ b < c)
    (fb : ∀ ℓ, b.factorization ℓ < 3) (fc : ∀ ℓ, c.factorization ℓ < 3) :
    (positiveValues b c).HasDensity 0 := by
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  refine zero_of_subset ?_ (support_density (reps b c) 1 (first_moment b c hb hc)
    (capped_zero h₁ h₂ b c shape fb fc))
  rintro n ⟨x, y, z, hx, hy, hz, he⟩
  have hf : {v : Fin 3 → ℕ |
      (∀ i, 0 < v i) ∧ cubic b c (v 0) (v 1) (v 2) = n}.Finite := by
    refine (triples n).finite_toSet.subset ?_
    intro v hv
    exact in_triples hb hc v hv.1 hv.2.le
  refine (Set.ncard_pos hf).mpr ⟨![x, y, z], ?_, he⟩
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private lemma shift_one {S : Set ℕ} (h : S.HasDensity 0) :
    {n : ℕ | n+1 ∈ S}.HasDensity 0 := by
  have ht : Tendsto (fun X : ℕ => 2*X) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X (by decide : 0 < 2)) tendsto_id
  have hlim : Tendsto (fun X : ℕ => (2 : ℝ) * S.partialDensity Set.univ (2*X))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (h.comp ht).const_mul (2 : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · exact partialDensity_nonneg _
  intro X
  have hn : ({n : ℕ | n+1 ∈ S} ∩ Set.Iio X).ncard ≤ (S ∩ Set.Iio (2*X)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun n => n+1) ?_ ?_
      ((Set.finite_Iio _).inter_of_right _)
    · intro n hmem
      have hlt : n < X := hmem.2
      exact ⟨hmem.1, show n+1 < 2*X by omega⟩
    · intro a _ b _ he
      exact Nat.add_right_cancel he
  change {n : ℕ | n+1 ∈ S}.partialDensity Set.univ X ≤
    (2 : ℝ) * S.partialDensity Set.univ (2*X)
  rw [densityRatio, densityRatio, Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg X)

private lemma bounded_shift {S : Set ℕ} (h : S.HasDensity 0) (m : ℕ) :
    {n : ℕ | ∃ t ≤ m, n+t ∈ S}.HasDensity 0 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    refine zero_of_subset ?_ (hasDensity_zero_union h (shift_one ih))
    rintro n ⟨t, ht, hn⟩
    cases t with
    | zero => exact Or.inl (by simpa using hn)
    | succ t =>
      refine Or.inr ⟨t, Nat.le_of_succ_le_succ ht, ?_⟩
      rwa [show n+1+t = n+t.succ by omega]

private def values (b c : ℕ) : Set ℕ :=
  {n | ∃ x y z : ℕ, cubic b c x y z = n}

private lemma nonnegative_zero (b c : ℕ) (h : (positiveValues b c).HasDensity 0) :
    (values b c).HasDensity 0 := by
  have pad (x : ℕ) : ∃ u t : ℕ, 0 < u ∧ t ≤ 1 ∧ u^3 = x^3 + t := by
    by_cases hx : x = 0
    · exact ⟨1, 1, by decide, le_rfl, by simp [hx]⟩
    exact ⟨x, 0, Nat.pos_of_ne_zero hx, by decide, by simp⟩
  refine zero_of_subset ?_ (bounded_shift h (1+b+c))
  rintro _ ⟨x, y, z, rfl⟩
  obtain ⟨u, i, hu, hi, ei⟩ := pad x
  obtain ⟨v, j, hv, hj, ej⟩ := pad y
  obtain ⟨w, k, hw, hk, ek⟩ := pad z
  refine ⟨i+b*j+c*k, ?_, u, v, w, hu, hv, hw, ?_⟩
  · simpa only [mul_one] using
      Nat.add_le_add (Nat.add_le_add hi (Nat.mul_le_mul_left b hj)) (Nat.mul_le_mul_left c hk)
  · unfold cubic
    rw [ei, ej, ek]
    ring

private lemma split_cube {n : ℕ} (hn : 0 < n) :
    ∃ b u : ℕ, 0 < b ∧ n = b*u^3 ∧ ∀ p, b.factorization p < 3 := by
  obtain ⟨b, u, hb, _, he, hf⟩ := split_coefficient 3 hn
  refine ⟨b, u, hb, he, fun p => ?_⟩
  rw [hf]
  exact Nat.mod_lt _ (by decide)

private lemma sorted_zero (h₁ : H1) (h₂ : H2) (b c : ℕ)
    (hb : 0 < b) (hbc : b ≤ c)
    (fb : ∀ p, b.factorization p < 3) (fc : ∀ p, c.factorization p < 3) :
    (values b c).HasDensity 0 := by
  rcases lt_or_eq_of_le hbc with hlt | heq
  · apply nonnegative_zero
    exact positive_zero h₁ h₂ b c (by omega) fb fc
  subst c
  -- If the last two coefficients agree, move that pair to the first two slots.
  obtain ⟨a, u, ha, he, fa⟩ := split_cube (show 0 < b^2 by positivity)
  have hz := positive_zero h₁ h₂ 1 a (Or.inl ⟨rfl, ha⟩) (by simp) fa
  refine zero_of_scaled_subset (c := b^2) (by positivity) ?_ (nonnegative_zero 1 a hz)
  rintro _ ⟨x, y, z, rfl⟩
  refine ⟨b*y, b*z, u*x, ?_⟩
  unfold cubic
  calc
    _ = b^3*y^3 + b^3*z^3 + a*u^3*x^3 := by ring
    _ = _ := by rw [← he]; ring

private lemma normalized_zero (h₁ : H1) (h₂ : H2) (b c : ℕ)
    (hb : 0 < b) (hc : 0 < c)
    (fb : ∀ p, b.factorization p < 3) (fc : ∀ p, c.factorization p < 3) :
    (values b c).HasDensity 0 := by
  rcases le_total b c with h | h
  · exact sorted_zero h₁ h₂ b c hb h fb fc
  refine zero_of_subset ?_ (sorted_zero h₁ h₂ c b hc h fc fb)
  rintro _ ⟨x, y, z, rfl⟩
  exact ⟨x, z, y, by unfold cubic; ring⟩

private lemma fixed_zero (h₁ : H1) (h₂ : H2) (d : Fin 3 → Core 3) :
    (diagonalValues d).HasDensity 0 := by
  let a := (d 0).val
  have ha : 0 < a := (d 0).property.1
  obtain ⟨b, u, hb, eb, fb⟩ := split_cube
    (show 0 < a^2 * (d 1).val from Nat.mul_pos (by positivity) (d 1).property.1)
  obtain ⟨c, v, hc, ec, fc⟩ := split_cube
    (show 0 < a^2 * (d 2).val from Nat.mul_pos (by positivity) (d 2).property.1)
  refine zero_of_scaled_subset (c := a^2) (by positivity) ?_
    (normalized_zero h₁ h₂ b c hb hc fb fc)
  rintro _ ⟨x, rfl⟩
  refine ⟨a*x 0, u*x 1, v*x 2, ?_⟩
  rw [diagonalValue, Fin.sum_univ_three]
  unfold cubic
  calc
    _ = a^3*x 0^3 + b*u^3*x 1^3 + c*v^3*x 2^3 := by ring
    _ = _ := by rw [← eb, ← ec]; unfold a; ring

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_R2.H1 := by
  intro h₁ h₂
  exact zero_of_diagonals (by decide : 0 < 3) (fixed_zero h₁ h₂)

end OMA.R_Erdos940_erdos_940_R2_H1_R1
