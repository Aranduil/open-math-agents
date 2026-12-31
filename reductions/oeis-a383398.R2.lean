import OMAStatements.S_oeis_a383398

-- Reduction oeis-a383398.R2 of A383398: a(n) is the smallest number whose sum with any previous term is abundant.
-- Credit: @PythonProgrammer77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a383398_R2


open OMA.S_oeis_a383398
open Finset

-- In the scan of one residue class mod 6, v is present iff it passes
-- every smaller entry. Omit 5, which fails against 1. We only need scans
-- with no earlier bad digit and no earlier entry with abundant double.
-- The bounds on y use the first eight terms (R1 of @masmt555).

/-- A challenger in class 1 or 5 needs to be blocked in its own scan only. -/
def H1 : Prop :=
  ∀ y : ℕ, 2122623 ≤ y → (y%10=3 ∨ y%10=5 ∨ y%10=7) → (y%6=1 ∨ y%6=5) →
    ∀ S : Finset ℕ,
      (∀ x∈S, 0<x ∧ x≠5 ∧ x<y ∧ x%6=y%6 ∧
        (x%10=1 ∨ x%10=9) ∧ ¬(2*x).Abundant) →
      (∀ v : ℕ, 0<v → v≠5 → v<y → v%6=y%6 →
        (v∈S ↔ ∀ x∈S, x<v → (v+x).Abundant)) →
      ∃ x∈S, ¬(y+x).Abundant

/-- A multiple of three can be blocked by either of the two scans. -/
def H2 : Prop :=
  ∀ y : ℕ, 2122623 ≤ y → (y%10=3 ∨ y%10=5 ∨ y%10=7) → y%6=3 →
    ∀ W : ℕ → Finset ℕ,
      (∀ r : ℕ, (r=1 ∨ r=5) →
        (∀ x∈W r, 0<x ∧ x≠5 ∧ x<y ∧ x%6=r ∧
          (x%10=1 ∨ x%10=9) ∧ ¬(2*x).Abundant) ∧
        (∀ v : ℕ, 0<v → v≠5 → v<y → v%6=r →
          (v∈W r ↔ ∀ x∈W r, x<v → (v+x).Abundant))) →
      ∃ r : ℕ, (r=1 ∨ r=5) ∧ ∃ x∈W r, ¬(y+x).Abundant


-- R1 supplies CRT existence, the greedy minimum, Euler product upper
-- bound, even obstruction, and the first seven minimum certificates, and the odd lower bound.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a383398.R1.lean (via LTS Wiki)
-- Credit: @masmt555
namespace AbundantGreedy
open Finset

/-- The tail of the prime reciprocals contains a finite set of sum exceeding two. -/
theorem reciprocal_block (M : ℕ) : ∃ s : Finset ℕ, (∀ p∈s, p.Prime ∧ M<p) ∧
    2 < ∑ p∈s, 1/(p:ℝ) := by
  classical
  let w (p : ℕ) := 1/(p:ℝ)
  let initial := ∑ p∈range (M+1), w p
  have high : ∃ S : Finset ℕ, initial+2 < ∑ p∈S, if p.Prime then w p else 0 := by
    by_contra! bounded
    apply Nat.Primes.not_summable_one_div
    apply (Nat.Primes.summable_iff_summable_ite (fun p => (1:ℝ)/p)).mpr
    exact summable_of_sum_le (c:=initial+2) (fun p => by split <;> positivity) bounded
  obtain ⟨S,large⟩ := high
  rw [← Finset.sum_filter] at large
  let P := S.filter Nat.Prime
  let E := P.filter (fun p => M<p)
  let D := P.filter (fun p => ¬M<p)
  have sub : D ⊆ range (M+1) := fun p hp => mem_range.mpr (by have := (mem_filter.mp hp).2; omega)
  have small : ∑ p∈D,w p ≤ initial :=
    Finset.sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by dsimp [w]; positivity)
  have split := Finset.sum_filter_add_sum_filter_not P (fun p => M<p) w
  change ∑ p∈E,w p + ∑ p∈D,w p = ∑ p∈P,w p at split
  change initial+2 < ∑ p∈P,w p at large
  refine ⟨E,fun p hp => ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩,?_⟩
  change 2<∑ p∈E,w p
  linarith

/-- Erdős's disjoint-prime-block construction, in a version avoiding any prescribed
nonzero modulus. The reciprocal sum already gives a sufficient lower bound for σ(n)/n. -/
theorem abundant_coprime (M : ℕ) (hM : 0<M) : ∃ N : ℕ, N.Abundant ∧ M.Coprime N := by
  classical
  obtain ⟨s,block,big⟩ := reciprocal_block M
  let N := ∏ p∈s,p
  have pos : 0<N := Finset.prod_pos (fun p hp => (block p hp).1.pos)
  have sub : s ⊆ N.divisors := fun p hp => Nat.mem_divisors.mpr
    ⟨Finset.dvd_prod_of_mem (fun p => p) hp,pos.ne'⟩
  have scaled := mul_lt_mul_of_pos_left big (show 0<(N:ℝ) by exact_mod_cast pos)
  have rearrange : (N:ℝ)*(∑ p∈s,1/(p:ℝ)) = ∑ p∈s,((N/p:ℕ):ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Nat.cast_div (Nat.mem_divisors.mp (sub hp)).1 (by exact_mod_cast (block p hp).1.ne_zero)]
    ring
  rw [rearrange] at scaled
  have inc := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p => ((N/p:ℕ):ℝ)) sub (fun _ _ _ => by positivity)
  have full := Nat.sum_div_divisors N (fun j => (j:ℝ))
  have gt : (2:ℝ)*N<∑ i∈N.divisors,(i:ℝ) := by linarith
  have nn : (2*N:ℕ) < ∑ i∈N.divisors,i := by
    apply Nat.cast_lt (α:=ℝ) |>.mp
    push_cast
    exact gt
  refine ⟨N,Nat.abundant_iff_sum_divisors.mpr nn,?_⟩
  dsimp only [N]
  rw [Nat.coprime_prod_right_iff]
  intro p hp
  apply Nat.Coprime.symm
  rw [(block p hp).1.coprime_iff_not_dvd]
  intro dvd
  exact (block p hp).2.not_ge (Nat.le_of_dvd hM dvd)

end AbundantGreedy

namespace AbundantGreedy
/-- A single period works simultaneously for all histories with a given length
bound and all classes modulo M. Only the residue of the progression depends
on the actual translated pattern. -/
theorem uniform_progression (len M : ℕ) (hM : 0<M) :
    ∃ Q : ℕ, 0<Q ∧ M∣Q ∧ ∀ l : List ℕ, l.length≤len → ∀ r : ℕ, ∃ c : ℕ,
      Nat.ModEq M c r ∧ ∀ y, 0<y → Nat.ModEq Q y c → ∀ x∈l,(y+x).Abundant := by
  induction len with
  | zero =>
    refine ⟨M,hM,dvd_rfl,?_⟩
    intro l hl r
    have e : l=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨r,Nat.ModEq.rfl,by simp [e]⟩
  | succ len ih =>
    obtain ⟨q,qp,mq,ih⟩ := ih
    obtain ⟨N,ab,co⟩ := abundant_coprime q qp
    refine ⟨q*N,Nat.mul_pos qp ab.pos,mq.trans (dvd_mul_right q N),?_⟩
    intro l hl r
    cases l with
    | nil => exact ⟨r,Nat.ModEq.rfl,by simp⟩
    | cons x rest =>
      obtain ⟨a,ar,old⟩ := ih rest (by simpa using hl) r
      let b := N*(x+1)-x
      have bound : x≤N*(x+1) := by
        have := Nat.mul_le_mul_right (x+1) ab.pos
        omega
      have div : N ∣ b+x := by
        rw [show b+x=N*(x+1) by dsimp [b]; omega]
        exact dvd_mul_right _ _
      obtain ⟨c,ca,cb⟩ := Nat.chineseRemainder co a b
      refine ⟨c,(ca.of_dvd mq).trans ar,?_⟩
      intro y yp yc u hu
      rcases List.mem_cons.mp hu with rfl|past
      · have eq := ((yc.of_dvd (dvd_mul_left N q)).trans cb).add_right u
        exact ab.of_dvd (Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr div))) (by omega)
      · exact old y yp ((yc.of_dvd (dvd_mul_right q N)).trans ca) u past

/-- No matter how large the translated pattern itself is, the least compatible
element in each requested residue class has a bound depending only on its
length and the requested modulus. -/
theorem bounded_class_candidate (len M : ℕ) (hM : 0<M) :
    ∃ Q : ℕ, 0<Q ∧ ∀ history : List ℕ, history.length≤len → ∀ r : ℕ,
      ∃ y, 0<y ∧ y≤Q ∧ Nat.ModEq M y r ∧ ∀ x∈history,(y+x).Abundant := by
  obtain ⟨Q,qp,mq,all⟩ := uniform_progression len M hM
  refine ⟨Q,qp,?_⟩
  intro l hl r
  obtain ⟨c,cr,eligible⟩ := all l hl r
  by_cases zero : c%Q=0
  · have eq : Nat.ModEq Q Q c := by simp [Nat.ModEq,zero]
    exact ⟨Q,qp,le_rfl,(eq.of_dvd mq).trans cr,eligible Q qp eq⟩
  · have eq := Nat.mod_modEq c Q
    exact ⟨c%Q,Nat.pos_of_ne_zero zero,(Nat.mod_lt _ qp).le,(eq.of_dvd mq).trans cr,
      eligible _ (Nat.pos_of_ne_zero zero) eq⟩
end AbundantGreedy

namespace AbundantGreedy
open OMA.S_oeis_a383398

theorem next_eligible (l : List ℕ) : 0<next l ∧ ∀ x∈l,(next l+x).Abundant := by
  obtain ⟨Q,_,bound⟩ := bounded_class_candidate l.length 1 (by decide)
  obtain ⟨v,vp,_,_,eligible⟩ := bound l le_rfl 0
  have hv : v∈{m : ℕ | 0 < m ∧ ∀ x∈l, IsAbundant (m+x)} :=
    ⟨vp,fun x hx => Nat.abundant_iff_sum_divisors.mp (eligible x hx)⟩
  obtain ⟨pos,good⟩ := Nat.sInf_mem ⟨v,hv⟩
  exact ⟨pos,fun x hx => Nat.abundant_iff_sum_divisors.mpr (good x hx)⟩

theorem next_le (l : List ℕ) (v : ℕ) (pos : 0<v) (good : ∀ x∈l, (v+x).Abundant) :
    next l ≤ v := Nat.sInf_le ⟨pos,fun x hx => Nat.abundant_iff_sum_divisors.mp (good x hx)⟩

theorem terms_mono {m k : ℕ} (hm : m≤k) : terms m ⊆ terms k := by
  induction k with
  | zero => simp [show m=0 by omega]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hm with rfl|lt
    · exact List.Subset.refl _
    · intro x hx
      exact List.mem_cons_of_mem _ (ih (by omega) hx)

theorem length_terms (k : ℕ) : (terms k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms,ih]

theorem a_at_next (k : ℕ) : a (k+2) = next (terms k) := by
  simp [a,terms,List.getD, length_terms]

end AbundantGreedy

namespace AbundantGreedy
open Finset

/-- Each finite prime-power factor of the abundancy index is bounded by its
corresponding infinite geometric sum. -/
theorem sigma_product_upper {n : ℕ} (hn : 0<n) :
    (∑ j∈n.divisors,(j:ℚ)) ≤ n * ∏ p∈n.primeFactors,(p:ℚ)/(p-1) := by
  have geom (p e : ℕ) (hp : p.Prime) :
      (∑ j∈range (e+1),(p:ℚ)^j) ≤ (p:ℚ)^e*((p:ℚ)/(p-1)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by exact sub_pos.mpr (by exact_mod_cast hp.one_lt) : (0:ℚ)<p-1)]
    have g := geom_sum_mul (p:ℚ) (e+1)
    rw [pow_succ] at g
    linarith
  have upper := Finset.prod_le_prod (s:=n.primeFactors)
    (f:=fun p => ∑ j∈range (n.factorization p+1),(p:ℚ)^j)
    (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
    (fun p hp => geom p _ (Nat.prime_of_mem_primeFactors hp))
  rw [Finset.prod_mul_distrib] at upper
  have factor := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k:=1) hn.ne'
  have e : (∑ j∈n.divisors,(j:ℚ)) =
      ∏ p∈n.primeFactors,∑ j∈range (n.factorization p+1),(p:ℚ)^j := by
    have f : (∑ j∈n.divisors,j) = ∏ p∈n.primeFactors,∑ j∈range (n.factorization p+1),p^j := by
      simpa [ArithmeticFunction.sigma_apply] using factor
    have z := congrArg (fun m : ℕ => (m:ℚ)) f
    push_cast at z
    exact z
  have np : (∏ p∈n.primeFactors,(p:ℚ)^(n.factorization p)) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [← e,np] at upper
  exact upper

theorem abundance_product {n : ℕ} (hn : n.Abundant) :
    2 < ∏ p∈n.primeFactors,(p:ℚ)/(p-1) := by
  have upper := sigma_product_upper hn.pos
  have win := Nat.abundant_iff_sum_divisors.mp hn
  have w : (2:ℚ)*n<∑ j∈n.divisors,(j:ℚ) := by
    have z := (Nat.cast_lt (α:=ℚ)).mpr win
    push_cast at z
    exact z
  exact (lt_of_mul_lt_mul_left (by linarith : (n:ℚ)*2 < n*_) (by positivity))

/-- Comparison by removing the common factors and bounding the exchanged
factors by a single constant. -/
private theorem compare_products (s t : Finset ℕ) (f : ℕ → ℚ) (a : ℚ)
    (ha : 1 ≤ a) (nonneg : ∀ x, 0 ≤ f x) (cards : s.card ≤ t.card)
    (below : ∀ x∈s, x∉t → f x ≤ a) (above : ∀ x∈t, x∉s → a ≤ f x) :
    ∏ x∈s,f x ≤ ∏ x∈t,f x := by
  classical
  have c1 := Finset.card_sdiff_add_card_inter s t
  have c2 := Finset.card_sdiff_add_card_inter t s
  rw [inter_comm t s] at c2
  have small := Finset.prod_le_prod (s:=s\t) (fun x _ => nonneg x)
    (fun x hx => below x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
  have large := Finset.prod_le_prod (s:=t\s) (fun _ _ => (by linarith : 0≤a))
    (fun x hx => above x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
  simp only [prod_const] at small large
  have cross := small.trans ((pow_le_pow_right₀ ha (show (s\t).card ≤ (t\s).card by omega)).trans large)
  rw [← prod_inter_mul_prod_sdiff s t f, ← prod_inter_mul_prod_sdiff t s f, inter_comm t s]
  exact mul_le_mul_of_nonneg_left cross (prod_nonneg (fun i _ => nonneg i))

/-- A 30-coprime abundant integer needs at least fifteen different prime factors.
The classical bound is recorded in OEIS A064001. -/
theorem rough_fifteen {n : ℕ} (h : n.Abundant) (rough : ∀ p∈n.primeFactors, 7 ≤ p) :
    15 ≤ n.primeFactors.card := by
  classical
  let s := (Icc 7 59).filter Nat.Prime
  let f (p : ℕ) : ℚ := p/(p-1:ℚ)
  have hp (p : ℕ) (hp : p∈n.primeFactors) (out : p∉s) : 59 < p := by
    by_contra! low
    exact out (mem_filter.mpr ⟨mem_Icc.mpr ⟨rough p hp,low⟩,Nat.prime_of_mem_primeFactors hp⟩)
  have nn (p : ℕ) : 0≤f p := by
    rcases p with _|p
    · norm_num [f]
    dsimp [f]; rw [Nat.cast_succ]
    exact div_nonneg (by positivity) (by have := (Nat.cast_nonneg p : (0:ℚ) ≤ p); linarith)
  by_contra! few
  have count : s.card=14 := by decide +kernel
  have compare := compare_products n.primeFactors s f (59/58) (by norm_num) nn (by omega) (by
    intro p hin out
    have large := hp p hin out
    change (p:ℚ)/(p-1) ≤ 59/58
    rw [div_le_iff₀ (by exact sub_pos.mpr (by exact_mod_cast (show 1 < p by omega)) : (0:ℚ)<p-1)]
    have lx : (59:ℚ)<p := by exact_mod_cast large
    linarith) (by
    intro p hin _
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp hin).1
    change 59/58 ≤ (p:ℚ)/(p-1)
    rw [le_div_iff₀ (by exact sub_pos.mpr (by exact_mod_cast (show 1 < p by omega)) : (0:ℚ)<p-1)]
    have lx : (p:ℚ) ≤ 59 := by exact_mod_cast hi
    linarith)
  have ratio : (∏ p∈s,f p)<2 := by decide +kernel
  exact ratio.not_ge ((abundance_product h).le.trans compare)

end AbundantGreedy

namespace AbundantGreedy
open Finset

/-- Product of the smallest fifteen primes greater than five. This is a
certified lower bound, without using the much sharper published exact minimum. -/
theorem rough_size {n : ℕ} (h : n.Abundant) (cop : n.Coprime 30) :
    15 ≤ n.primeFactors.card ∧ 3909612711980232366109 ≤ n := by
  classical
  have large (p : ℕ) (hp : p∈n.primeFactors) : 7 ≤ p := by
    by_contra! small
    have pr := Nat.prime_of_mem_primeFactors hp
    have cert : ∀ j : Fin 7, j.val.Prime → j.val ∣ 30 := by decide +kernel
    have both := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (cert ⟨p,small⟩ pr)
    rw [cop.gcd_eq_one] at both
    exact pr.not_dvd_one both
  have many := rough_fifteen h large
  let s := (Icc 7 61).filter Nat.Prime
  have count : s.card=15 := by decide +kernel
  have cmp := compare_products s n.primeFactors (fun p => (p:ℚ)) 61 (by norm_num)
    (fun _ => Nat.cast_nonneg _) (by omega) (by
      intro p hp _
      exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2) (by
      intro p hp notin
      have lo := large p hp
      have beyond : 61 < p := by
        by_contra! inside
        exact notin (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,inside⟩,Nat.prime_of_mem_primeFactors hp⟩)
      exact_mod_cast beyond.le)
  have prod : (∏ p∈s,p)=3909612711980232366109 := by decide +kernel
  have integral : ∏ p∈s,p ≤ ∏ p∈n.primeFactors,p := by
    apply (Nat.cast_le (α:=ℚ)).mp
    push_cast
    exact cmp
  rw [prod] at integral
  exact ⟨many,integral.trans (Nat.le_of_dvd h.pos (Nat.prod_primeFactors_dvd n))⟩

/-- The first four shifts contain an obstruction in every even residue class. -/
theorem even_obstruction (y : ℕ) (he : 2 ∣ y)
    (all : ∀ x ∈ ({1,11,19,29} : Finset ℕ), (y+x).Abundant) :
    ∃ x ∈ ({1,11,19,29} : Finset ℕ), (y+x).Coprime 30 ∧
      15 ≤ (y+x).primeFactors.card ∧ 3909612711980232366109 ≤ y+x := by
  have cert : ∀ r : Fin 30, 2 ∣ r.val → ∃ x ∈ ({1,11,19,29} : Finset ℕ),
      (r.val+x).Coprime 30 := by decide +kernel
  have evenrem : 2 ∣ y%30 := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 30)]
    exact Nat.dvd_iff_mod_eq_zero.mp he
  obtain ⟨x,hx,cop⟩ := cert ⟨y%30,Nat.mod_lt _ (by decide)⟩ evenrem
  have same := ((Nat.mod_modEq y 30).add_right x).gcd_eq
  have c : (y+x).Coprime 30 := by
    rw [Nat.coprime_iff_gcd_eq_one,← same]
    exact cop
  exact ⟨x,hx,c,rough_size (all x hx) c⟩

end AbundantGreedy

namespace AbundantGreedy
open Finset

/-- A twice-30-coprime abundant number requires at least three different
odd prime factors. -/
private theorem double_ratio {z : ℕ} (h : (2*z).Abundant) (cop : z.Coprime 30) :
    4/3 < ∏p∈z.primeFactors,(p:ℚ)/(p-1) := by
  classical
  have pos : 0<z := by have := h.pos; omega
  have cc : Nat.Coprime 2 z := (cop.coprime_dvd_right (by decide : 2 ∣ 30)).symm
  have mult := (ArithmeticFunction.isMultiplicative_sigma (k:=1)).map_mul_of_coprime cc
  have two : (∑ d∈(2:ℕ).divisors,d) = 3 := by decide
  simp only [ArithmeticFunction.sigma_apply, pow_one] at mult
  rw [two] at mult
  have win := Nat.abundant_iff_sum_divisors.mp h
  rw [mult] at win
  have scale : (4:ℚ)*z < 3*∑ j∈z.divisors,(j:ℚ) := by
    have cast := (Nat.cast_lt (α:=ℚ)).mpr win
    push_cast at cast
    linarith
  have upper := sigma_product_upper pos
  apply (lt_of_mul_lt_mul_left (a:= (z:ℚ)) _ (by positivity))
  linarith


theorem three_factors {z : ℕ} (h : (2*z).Abundant) (cop : z.Coprime 30) :
    3 ≤ z.primeFactors.card := by
  classical
  have ratio := double_ratio h cop
  have large (p : ℕ) (hp : p∈z.primeFactors) : 7 ≤ p := by
    by_contra! small
    have pr := Nat.prime_of_mem_primeFactors hp
    have cert : ∀ j : Fin 7, j.val.Prime → j.val ∣ 30 := by decide +kernel
    have both := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (cert ⟨p,small⟩ pr)
    rw [cop.gcd_eq_one] at both
    exact pr.not_dvd_one both
  let s := (Icc 7 11).filter Nat.Prime
  let f (p : ℕ) : ℚ := p/(p-1:ℚ)
  have hp (p : ℕ) (hp : p∈z.primeFactors) (out : p∉s) : 11 < p := by
    by_contra! low
    exact out (mem_filter.mpr ⟨mem_Icc.mpr ⟨large p hp,low⟩,Nat.prime_of_mem_primeFactors hp⟩)
  have nn (p : ℕ) : 0≤f p := by
    rcases p with _|p
    · norm_num [f]
    dsimp [f]; rw [Nat.cast_succ]
    exact div_nonneg (by positivity) (by have := (Nat.cast_nonneg p : (0:ℚ) ≤ p); linarith)
  by_contra! few
  have count : s.card=2 := by decide +kernel
  have compare := compare_products z.primeFactors s f (11/10) (by norm_num) nn (by omega) (by
    intro p hin out
    have large := hp p hin out
    change (p:ℚ)/(p-1) ≤ 11/10
    rw [div_le_iff₀ (by exact sub_pos.mpr (by exact_mod_cast (show 1 < p by omega)) : (0:ℚ)<p-1)]
    have lx : (11:ℚ)<p := by exact_mod_cast large
    linarith) (by
    intro p hin _
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp hin).1
    change 11/10 ≤ (p:ℚ)/(p-1)
    rw [le_div_iff₀ (by exact sub_pos.mpr (by exact_mod_cast (show 1 < p by omega)) : (0:ℚ)<p-1)]
    have lx : (p:ℚ) ≤ 11 := by exact_mod_cast hi
    linarith)
  have less : (∏ p∈s,f p)<4/3 := by decide +kernel
  exact less.not_ge (ratio.le.trans compare)

theorem four_factors {z : ℕ} (h : (2*z).Abundant) (cop : z.Coprime 30) (seven : ¬7∣z) :
    4 ≤ z.primeFactors.card := by
  classical
  have ratio := double_ratio h cop
  have large (p : ℕ) (hp : p∈z.primeFactors) : 11 ≤ p := by
    by_contra! small
    have pr := Nat.prime_of_mem_primeFactors hp
    have cert : ∀ j : Fin 11, j.val.Prime → j.val ∣ 30 ∨ j.val=7 := by decide +kernel
    rcases cert ⟨p,small⟩ pr with dvd|eq
    · have both := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) dvd
      rw [cop.gcd_eq_one] at both
      exact pr.not_dvd_one both
    · change p=7 at eq
      exact seven (eq ▸ Nat.dvd_of_mem_primeFactors hp)
  let s := (Icc 11 17).filter Nat.Prime
  let f (p : ℕ) : ℚ := p/(p-1:ℚ)
  have hp (p : ℕ) (hp : p∈z.primeFactors) (out : p∉s) : 17 < p := by
    by_contra! low
    exact out (mem_filter.mpr ⟨mem_Icc.mpr ⟨large p hp,low⟩,Nat.prime_of_mem_primeFactors hp⟩)
  have nn (p : ℕ) : 0≤f p := by
    rcases p with _|p
    · norm_num [f]
    dsimp [f]; rw [Nat.cast_succ]
    exact div_nonneg (by positivity) (by have := (Nat.cast_nonneg p : (0:ℚ) ≤ p); linarith)
  by_contra! few
  have count : s.card=3 := by decide +kernel
  have compare := compare_products z.primeFactors s f (17/16) (by norm_num) nn (by omega) (by
    intro p hin out
    have large := hp p hin out
    change (p:ℚ)/(p-1) ≤ 17/16
    rw [div_le_iff₀ (by exact sub_pos.mpr (by exact_mod_cast (show 1 < p by omega)) : (0:ℚ)<p-1)]
    have lx : (17:ℚ)<p := by exact_mod_cast large
    linarith) (by
    intro p hin _
    obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp hin).1
    change 17/16 ≤ (p:ℚ)/(p-1)
    rw [le_div_iff₀ (by exact sub_pos.mpr (by exact_mod_cast (show 1 < p by omega)) : (0:ℚ)<p-1)]
    have lx : (p:ℚ) ≤ 17 := by exact_mod_cast hi
    linarith)
  have less : (∏ p∈s,f p)<4/3 := by decide +kernel
  exact less.not_ge (ratio.le.trans compare)

end AbundantGreedy

namespace AbundantGreedy
open Finset

private theorem sigma_product_prime_power (a p e : ℕ) (pp : p.Prime) (cp : a.Coprime (p^e)) :
    (ArithmeticFunction.sigma 1) (a*p^e) =
      (ArithmeticFunction.sigma 1) a * ∑ i∈range (e+1),p^i := by
  rw [(ArithmeticFunction.isMultiplicative_sigma (k:=1)).map_mul_of_coprime cp,
    ArithmeticFunction.sigma_one_apply_prime_pow pp]

/-- The least 210-coprime positive integer z with abundant double is
11*13*17*19*23. With at most four prime factors, all four of 11,13,17,19
are compulsory. The remaining quotient below the claimed bound is <23. -/
theorem rough_double_least {z : ℕ} (h : (2*z).Abundant) (cop : z.Coprime 30) (sv : ¬7∣z) :
    1062347 ≤ z := by
  classical
  have pos : 0<z := by have := h.pos; omega
  have hi (p : ℕ) (hp : p∈z.primeFactors) : 11≤p := by
    by_contra! low
    have c : ∀ i : Fin 11,i.val.Prime → i.val∣30 ∨ i.val=7 := by decide +kernel
    rcases c ⟨p,low⟩ (Nat.prime_of_mem_primeFactors hp) with dvd|e
    · have both := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) dvd
      rw [cop.gcd_eq_one] at both
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one both
    · change p=7 at e
      exact sv (e ▸ Nat.dvd_of_mem_primeFactors hp)
  let t := (Icc 11 23).filter Nat.Prime
  let s : Finset ℕ := {11,13,17,19}
  have count : t.card=5 := by decide +kernel
  have high (p : ℕ) (hp : p∈z.primeFactors) (absent:p∉t) : 23<p := by
    by_contra! low
    exact absent (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi p hp, low⟩,Nat.prime_of_mem_primeFactors hp⟩)
  by_cases many : 5≤z.primeFactors.card
  · have cmp := compare_products t z.primeFactors (fun p => (p:ℚ)) 23 (by norm_num)
      (fun _ => Nat.cast_nonneg _) (by omega)
      (fun _ hp _ => by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2)
      (fun p hp miss => by exact_mod_cast (high p hp miss).le)
    have prod : (∏p∈t,p)=1062347 := by decide +kernel
    have ord : ∏p∈t,p ≤ ∏p∈z.primeFactors,p := by
      apply (Nat.cast_le (α:=ℚ)).mp
      push_cast
      exact cmp
    rw [prod] at ord
    exact ord.trans (Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd z))
  have ratio := double_ratio h cop
  let f (p : ℕ) : ℚ := p/(p-1:ℚ)
  have nn (p : ℕ) : 0≤f p := by
    rcases p with _|p
    · norm_num [f]
    dsimp [f]; rw [Nat.cast_succ]
    exact div_nonneg (by positivity) (by have := (Nat.cast_nonneg p : (0:ℚ)≤p); linarith)
  have subset : s ⊆ z.primeFactors := by
    intro i ins
    by_contra miss
    have counts : ∀i∈s, (t.erase i).card=4 := by decide +kernel
    have upper : ∀i∈s, (∏p∈t.erase i,f p)<4/3 := by decide +kernel
    have cmp := compare_products z.primeFactors (t.erase i) f (23/22) (by norm_num) nn
      (by rw [counts i ins]; omega) (by
        intro p pin pout
        have outside : p∉t := fun pt => pout (mem_erase.mpr ⟨fun eq => miss (eq ▸ pin),pt⟩)
        have lb : (23:ℚ)<p := by exact_mod_cast high p pin outside
        change (p:ℚ)/(p-1) ≤ 23/22
        rw [div_le_iff₀ (by linarith : (0:ℚ)<p-1)]
        linarith) (by
        intro p pin _
        have ⟨low,up⟩ := mem_Icc.mp (mem_filter.mp (mem_erase.mp pin).2).1
        have up' : (p:ℚ)≤23 := by exact_mod_cast up
        have low' : (11:ℚ)≤p := by exact_mod_cast low
        change 23/22 ≤ (p:ℚ)/(p-1)
        rw [le_div_iff₀ (by linarith : (0:ℚ)<p-1)]
        linarith)
    exact (upper i ins).not_ge (ratio.le.trans cmp)
  have muls : (∏p∈s,p)=46189 := by decide +kernel
  have div := ((Finset.prod_dvd_prod_of_subset s z.primeFactors id subset).trans (Nat.prod_primeFactors_dvd z))
  change (∏p∈s,p)∣z at div
  rw [muls] at div
  obtain ⟨v,rfl⟩ := div
  by_contra! small
  have vw : v<23 := by omega
  have cp := cop.of_dvd_left (dvd_mul_left v 46189)
  have n7 : ¬7∣v := fun d => sv (d.trans (dvd_mul_left v 46189))
  have cut : ∀ t : Fin 23, 0<t.val → t.val.Coprime 30 → ¬7∣t.val →
      t.val ∈ ({1,11,13,17,19} : Finset ℕ) := by decide +kernel
  have mem := cut ⟨v,vw⟩ (show 0<v by omega) cp n7
  have arithmetic : ∀ t∈({1,11,13,17,19} : Finset ℕ),
      (ArithmeticFunction.sigma 1) (2*(46189*t)) ≤ 2*(2*(46189*t)) := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · change (ArithmeticFunction.sigma 1) 92378 ≤ 184756
      rw [show 92378=(4862*19^1:ℕ) by decide,
        sigma_product_prime_power 4862 19 1 (by decide) (by decide),
        show 4862=(286*17^1:ℕ) by decide,
        sigma_product_prime_power 286 17 1 (by decide) (by decide),
        show 286=(22*13^1:ℕ) by decide,
        sigma_product_prime_power 22 13 1 (by decide) (by decide),
        show 22=(2*11^1:ℕ) by decide,
        sigma_product_prime_power 2 11 1 (by decide) (by decide),
        show 2=(1*2^1:ℕ) by decide,
        sigma_product_prime_power 1 2 1 (by decide) (by decide)]
      decide +kernel
    · change (ArithmeticFunction.sigma 1) 1016158 ≤ 2032316
      rw [show 1016158=(53482*19^1:ℕ) by decide,
        sigma_product_prime_power 53482 19 1 (by decide) (by decide),
        show 53482=(3146*17^1:ℕ) by decide,
        sigma_product_prime_power 3146 17 1 (by decide) (by decide),
        show 3146=(242*13^1:ℕ) by decide,
        sigma_product_prime_power 242 13 1 (by decide) (by decide),
        show 242=(2*11^2:ℕ) by decide,
        sigma_product_prime_power 2 11 2 (by decide) (by decide),
        show 2=(1*2^1:ℕ) by decide,
        sigma_product_prime_power 1 2 1 (by decide) (by decide)]
      decide +kernel
    · change (ArithmeticFunction.sigma 1) 1200914 ≤ 2401828
      rw [show 1200914=(63206*19^1:ℕ) by decide,
        sigma_product_prime_power 63206 19 1 (by decide) (by decide),
        show 63206=(3718*17^1:ℕ) by decide,
        sigma_product_prime_power 3718 17 1 (by decide) (by decide),
        show 3718=(22*13^2:ℕ) by decide,
        sigma_product_prime_power 22 13 2 (by decide) (by decide),
        show 22=(2*11^1:ℕ) by decide,
        sigma_product_prime_power 2 11 1 (by decide) (by decide),
        show 2=(1*2^1:ℕ) by decide,
        sigma_product_prime_power 1 2 1 (by decide) (by decide)]
      decide +kernel
    · change (ArithmeticFunction.sigma 1) 1570426 ≤ 3140852
      rw [show 1570426=(82654*19^1:ℕ) by decide,
        sigma_product_prime_power 82654 19 1 (by decide) (by decide),
        show 82654=(286*17^2:ℕ) by decide,
        sigma_product_prime_power 286 17 2 (by decide) (by decide),
        show 286=(22*13^1:ℕ) by decide,
        sigma_product_prime_power 22 13 1 (by decide) (by decide),
        show 22=(2*11^1:ℕ) by decide,
        sigma_product_prime_power 2 11 1 (by decide) (by decide),
        show 2=(1*2^1:ℕ) by decide,
        sigma_product_prime_power 1 2 1 (by decide) (by decide)]
      decide +kernel
    · change (ArithmeticFunction.sigma 1) 1755182 ≤ 3510364
      rw [show 1755182=(4862*19^2:ℕ) by decide,
        sigma_product_prime_power 4862 19 2 (by decide) (by decide),
        show 4862=(286*17^1:ℕ) by decide,
        sigma_product_prime_power 286 17 1 (by decide) (by decide),
        show 286=(22*13^1:ℕ) by decide,
        sigma_product_prime_power 22 13 1 (by decide) (by decide),
        show 22=(2*11^1:ℕ) by decide,
        sigma_product_prime_power 2 11 1 (by decide) (by decide),
        show 2=(1*2^1:ℕ) by decide,
        sigma_product_prime_power 1 2 1 (by decide) (by decide)]
      decide +kernel
  have win := Nat.abundant_iff_sum_divisors.mp h
  have bound := arithmetic v mem
  simp only [ArithmeticFunction.sigma_apply,pow_one] at bound
  exact bound.not_gt win
/-- The lower bound is attained. -/
theorem double_min_attained : (1062347:ℕ).Coprime 210 ∧ (2*1062347:ℕ).Abundant := by
  refine ⟨by decide, Nat.abundant_iff_sum_divisors.mpr ?_⟩
  have gain : 4249388 < (ArithmeticFunction.sigma 1) 2124694 := by
    rw [show 2124694=(92378*23^1:ℕ) by decide,
      sigma_product_prime_power 92378 23 1 (by decide) (by decide),
      show 92378=(4862*19^1:ℕ) by decide,
      sigma_product_prime_power 4862 19 1 (by decide) (by decide),
      show 4862=(286*17^1:ℕ) by decide,
      sigma_product_prime_power 286 17 1 (by decide) (by decide),
      show 286=(22*13^1:ℕ) by decide,
      sigma_product_prime_power 22 13 1 (by decide) (by decide),
      show 22=(2*11^1:ℕ) by decide,
      sigma_product_prime_power 2 11 1 (by decide) (by decide),
      show 2=(1*2^1:ℕ) by decide,
      sigma_product_prime_power 1 2 1 (by decide) (by decide)]
    decide +kernel
  simpa [ArithmeticFunction.sigma_apply] using gain

end AbundantGreedy

namespace AbundantGreedy
open Finset

/-- Two distinct compatible shifts from the initial eight lie in the twice
30-coprime classes. Their common divisor after halving is uniformly bounded. -/
theorem odd_pair (y : ℕ) (bad : y%10=3 ∨ y%10=5 ∨ y%10=7) :
    ∃ u∈({1,11,19,29,59,349,521,2071} : Finset ℕ),
    ∃ v∈({1,11,19,29,59,349,521,2071} : Finset ℕ), u<v ∧
      y+u = 2*((y+u)/2) ∧ y+v = 2*((y+v)/2) ∧
      ((y+u)/2).Coprime 30 ∧ ((y+v)/2).Coprime 30 ∧
      Nat.gcd ((y+u)/2) ((y+v)/2) ≤ 41 ∧ ¬7∣Nat.gcd ((y+u)/2) ((y+v)/2) := by
  let s : Finset ℕ := {1,11,19,29,59,349,521,2071}
  have cert : ∀ r : Fin 60, r.val%10=3 ∨ r.val%10=5 ∨ r.val%10=7 →
      ∃ u∈s, ∃ v∈s, u<v ∧ (r.val+u)%2=0 ∧ (r.val+v)%2=0 ∧
      ((r.val+u)/2).Coprime 30 ∧ ((r.val+v)/2).Coprime 30 ∧
      ∃ k∈({1,19,29,41} : Finset ℕ), (v-u)∣30^6*k := by decide +kernel
  have rb : (y%60)%10=3 ∨ (y%60)%10=5 ∨ (y%60)%10=7 := by
    rwa [Nat.mod_mod_of_dvd _ (by decide : 10∣60)]
  obtain ⟨u,hu,v,hv,uv,eu,ev,cu,cv,k,hk,dk⟩ := cert ⟨y%60,Nat.mod_lt _ (by decide)⟩ rb
  have lift (w : ℕ) (hw : ((y%60+w)/2).Coprime 30) : ((y+w)/2).Coprime 30 := by
    have same : Nat.ModEq 30 ((y%60+w)/2) ((y+w)/2) := by
      unfold Nat.ModEq
      omega
    rw [Nat.coprime_iff_gcd_eq_one,← same.gcd_eq]
    exact hw
  change (y%60+u)%2=0 at eu
  change (y%60+v)%2=0 at ev
  have hu' : y+u=2*((y+u)/2) := by omega
  have hv' : y+v=2*((y+v)/2) := by omega
  have cu' := lift u cu
  have cv' := lift v cv
  refine ⟨u,hu,v,hv,uv,hu',hv',cu',cv',?_⟩
  let d := Nat.gcd ((y+u)/2) ((y+v)/2)
  have du : d ∣ ((y+u)/2) := Nat.gcd_dvd_left _ _
  have dv : d ∣ ((y+v)/2) := Nat.gcd_dvd_right _ _
  have diff : d ∣ v-u := by
    have h := Nat.dvd_sub (dvd_mul_of_dvd_right dv 2) (dvd_mul_of_dvd_right du 2)
    rwa [←hu',←hv', Nat.add_sub_add_left] at h
  have c : d.Coprime 30 := cu'.of_dvd_left du
  have divides : d∣k := (c.pow_right 6).dvd_of_dvd_mul_left (diff.trans dk)
  have smallK : ∀ i∈({1,19,29,41} : Finset ℕ), 0 < i ∧ i ≤ 41 ∧ ¬7∣i := by decide +kernel
  obtain ⟨kp,kl,kn⟩ := smallK k hk
  exact ⟨(Nat.le_of_dvd kp divides).trans kl,fun bad => kn (bad.trans divides)⟩

end AbundantGreedy

namespace AbundantGreedy
open Finset
/-- A bad odd candidate forces two nearly coprime 30-rough halved shifts.
Both have at least three different prime divisors, and one has at least four. -/
theorem odd_obstruction (y : ℕ) (bad : y%10=3 ∨ y%10=5 ∨ y%10=7)
    (all : ∀ x ∈ ({1,11,19,29,59,349,521,2071} : Finset ℕ), (y+x).Abundant) :
    ∃ u∈({1,11,19,29,59,349,521,2071} : Finset ℕ),
    ∃ v∈({1,11,19,29,59,349,521,2071} : Finset ℕ), u<v ∧
      let z := (y+u)/2
      let w := (y+v)/2
      y+u=2*z ∧ y+v=2*w ∧ z.Coprime 30 ∧ w.Coprime 30 ∧
        z.gcd w ≤ 41 ∧ ¬7∣z.gcd w ∧
        3 ≤ z.primeFactors.card ∧ 3 ≤ w.primeFactors.card ∧
        (4 ≤ z.primeFactors.card ∨ 4 ≤ w.primeFactors.card) := by
  obtain ⟨u,hu,v,hv,lt,eu,ev,cu,cv,cap,sv⟩ := odd_pair y bad
  have au := all u hu
  have av := all v hv
  rw [eu] at au
  rw [ev] at av
  refine ⟨u,hu,v,hv,lt,eu,ev,cu,cv,cap,sv,three_factors au cu,three_factors av cv,?_⟩
  by_cases seven : 7∣(y+u)/2
  · exact Or.inr (four_factors av cv (fun d => sv (Nat.dvd_gcd seven d)))
  · exact Or.inl (four_factors au cu seven)
end AbundantGreedy

namespace AbundantGreedy
open Finset

/-- The largest of the first eight shifts is 2071. The 210-coprime half
forces every compatible wrong odd residue to start beyond an absolute threshold. -/
theorem bad_odd_lower (y : ℕ) (bad : y%10=3 ∨ y%10=5 ∨ y%10=7)
    (all : ∀ x∈({1,11,19,29,59,349,521,2071} : Finset ℕ),(y+x).Abundant) : 2122623≤y := by
  obtain ⟨u,hu,v,hv,_,eu,ev,cu,cv,_,sv⟩ := odd_pair y bad
  have av := all v hv
  have au := all u hu
  rw [ev] at av
  rw [eu] at au
  have low : ∀ x∈({1,11,19,29,59,349,521,2071} : Finset ℕ),x≤2071 := by decide +kernel
  by_cases seven : 7∣(y+u)/2
  · have b := rough_double_least av cv (fun d => sv (Nat.dvd_gcd seven d))
    have l := low v hv
    omega
  · have b := rough_double_least au cu seven
    have l := low u hu
    omega
end AbundantGreedy

namespace AbundantGreedy
open OMA.S_oeis_a383398

private theorem next_cert (l : List ℕ) (v : ℕ) (vpos : 0<v)
    (good : ∀x∈l, 2*(v+x)< ∑ d∈(v+x).divisors,d)
    (small : ∀ j : Fin v, 0<j.val → ∃ x ∈ l, ¬ 2*(j.val+x)< ∑d∈(j.val+x).divisors,d) :
    next l = v := by
  let s := {m : ℕ | 0 < m ∧ ∀ x∈l, IsAbundant (m+x)}
  have mem : v∈s := ⟨vpos, good⟩
  have least : sInf s ∈ s := Nat.sInf_mem ⟨v,mem⟩
  change sInf s = v
  apply Nat.le_antisymm (Nat.sInf_le mem)
  by_contra! lt
  obtain ⟨x,hx,no⟩ := small ⟨_,lt⟩ least.1
  exact no (least.2 x hx)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem next_prefix_1 : next [1] = 11 := by
  apply next_cert _ _ (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem next_prefix_2 : next [11, 1] = 19 := by
  apply next_cert _ _ (by decide)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem next_prefix_3 : next [19, 11, 1] = 29 := by
  apply next_cert _ _ (by decide)
  · decide +kernel
  · decide +kernel

end AbundantGreedy
namespace AbundantGreedy
open Finset

/-- Pair each divisor greater than a square-root bound with its complementary
divisor. This small-divisor sum evaluates entirely in kernel arithmetic. -/
private theorem trial_sigma (n B : ℕ) (hn : 0<n) (cap : n<(B+1)*(B+1)) :
    (∑d∈n.divisors,d) = ∑d∈Icc 1 B,
      if d∣n then d+(if B < n/d then n/d else 0) else 0 := by
  have low (d : ℕ) (hd : d∈n.divisors) (big:B<d) : n/d≤B := by
    by_contra! larger
    have mul := Nat.mul_le_mul big larger
    rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1] at mul
    exact cap.not_ge (by simpa only [Nat.succ_eq_add_one] using mul)
  have chop : ∑d∈n.divisors,(if d≤B then d else 0) +
      ∑d∈n.divisors,(if B<n/d then n/d else 0) = ∑d∈n.divisors,d := by
    have inv := Nat.sum_div_divisors n (fun x => if B<x then x else 0)
    rw [inv,← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    split_ifs <;> omega
  have restricted : n.divisors.filter (·≤B) = (Icc 1 B).filter (·∣n) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,mem_Icc]
    constructor
    · rintro ⟨⟨dvd,_⟩,le⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos dvd hn,le⟩,dvd⟩
    · rintro ⟨⟨_,le⟩,dvd⟩
      exact ⟨⟨dvd,hn.ne'⟩,le⟩
  rw [←chop,←sum_add_distrib,←sum_filter,←restricted,sum_filter]
  apply sum_congr rfl
  intro d hd
  by_cases ds : d≤B
  · simp [ds]
  · have hn' := low d hd (by omega)
    simp [ds,show ¬B<n/d by omega]
end AbundantGreedy

namespace AbundantGreedy
open OMA.S_oeis_a383398 Finset

private theorem local_wheel (n : ℕ) (h : n.Abundant) (limit : n<2124694) :
    n%4≠2 ∨ 3∣n ∨ 5∣n ∨ 7∣n := by
  by_contra! neg
  obtain ⟨r,n3,n5,n7⟩ := neg
  have e : n = 2*(n/2) := by omega
  have gcd : (n/2).Coprime 30 := by
    have cert : ∀ t : Fin 30, ¬2∣t.val → ¬3∣t.val → ¬5∣t.val → t.val.Coprime 30 := by decide +kernel
    have eq := (Nat.mod_modEq (n/2) 30).gcd_eq
    rw [Nat.coprime_iff_gcd_eq_one,←eq]
    apply cert ⟨(n/2)%30,Nat.mod_lt _ (by decide)⟩ <;> change ¬_∣(n/2)%30 <;> omega
  have notseven : ¬7∣n/2 := by omega
  rw [e] at h
  have lower := rough_double_least h gcd notseven
  omega

private theorem next_four_wheel (l : List ℕ) (v B : ℕ) (blocks : List (ℕ×ℕ))
    (vp : 0<v) (sm : v≤2071)
    (small : ∀x∈l, v+x<(B+1)*(B+1) ∧ v+x<2124694)
    (initial : ∀x∈({1,11,19,29} : Finset ℕ),x∈l)
    (good : ∀x∈l, 2*(v+x)< ∑ d∈Icc 1 B,
      if d∣v+x then d+(if B<(v+x)/d then (v+x)/d else 0) else 0)
    (cover : ∀ j ∈ List.range v, 0<j → ¬2∣j →
      (∀x∈l, (j+x)%4≠2 ∨ 3∣j+x ∨ 5∣j+x ∨ 7∣j+x) →
      ∃ b∈blocks,b.1=j)
    (verify : ∀ b∈blocks,b.2∈l ∧
      (∑ d∈Icc 1 B,if d∣b.1+b.2 then d+(if B<(b.1+b.2)/d then (b.1+b.2)/d else 0) else 0)
      ≤ 2*(b.1+b.2)) : next l=v := by
  apply next_cert _ _ vp
  · intro x hx
    rw [trial_sigma _ B (by omega) (small _ hx).1]
    exact good x hx
  · intro j pos
    by_contra! all
    have ab (x : ℕ) (hx : x∈l) : (j.val+x).Abundant := Nat.abundant_iff_sum_divisors.mpr (all x hx)
    have odd : ¬2∣j.val := by
      intro even
      obtain ⟨x,hx,_,_,huge⟩ := even_obstruction j even (fun _ hx => ab _ (initial _ hx))
      have ub : ∀ x∈({1,11,19,29}: Finset ℕ),x≤29 := by decide +kernel
      have := ub x hx; have := j.isLt
      omega
    obtain ⟨b,hb,eq⟩ := cover j.val (List.mem_range.mpr j.isLt) pos odd
      (fun x hx => local_wheel _ (ab x hx) ((Nat.add_lt_add_right j.isLt x).trans (small x hx).2))
    have ⟨hx,disable⟩ := verify b hb
    have yes := all b.2 hx
    rw [eq] at disable
    rw [trial_sigma _ B (by omega) ((Nat.add_lt_add_right j.isLt b.2).trans (small b.2 hx).1)] at yes
    exact disable.not_gt yes

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem next_prefix_4 : next [29, 19, 11, 1] = 59 := by
  let blocks : List (ℕ×ℕ) := [(13, 1), (31, 1), (41, 11), (49, 1)]
  apply next_four_wheel _ _ 9 blocks (by decide) (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem next_prefix_5 : next [59, 29, 19, 11, 1] = 349 := by
  let blocks : List (ℕ×ℕ) := [(13, 1), (31, 1), (41, 11), (49, 1), (69, 29), (79, 19), (91, 1), (97, 1), (101, 29), (109, 1), (125, 11), (151, 1), (153, 1), (161, 11), (163, 1), (169, 1), (171, 1), (179, 11), (181, 1), (209, 29), (211, 1), (221, 11), (229, 1), (237, 1), (247, 1), (265, 1), (271, 19), (281, 11), (289, 1), (293, 29), (311, 11), (321, 1), (331, 1), (341, 29)]
  apply next_four_wheel _ _ 20 blocks (by decide) (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem next_prefix_6 : next [349, 59, 29, 19, 11, 1] = 521 := by
  let blocks : List (ℕ×ℕ) := [(31, 1), (41, 11), (79, 19), (91, 1), (101, 29), (125, 11), (151, 1), (161, 11), (163, 1), (169, 1), (171, 1), (179, 11), (181, 1), (209, 29), (211, 1), (221, 11), (247, 1), (271, 19), (281, 11), (293, 29), (311, 11), (321, 1), (331, 1), (341, 29), (377, 11), (391, 19), (401, 11), (415, 19), (451, 1), (461, 11), (499, 19), (511, 1)]
  apply next_four_wheel _ _ 29 blocks (by decide) (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 12000 in
theorem next_prefix_7 : next [521, 349, 59, 29, 19, 11, 1] = 2071 := by
  let blocks : List (ℕ×ℕ) := [(31, 1), (79, 19), (91, 1), (151, 1), (163, 1), (169, 1), (171, 1), (179, 11), (181, 1), (209, 29), (211, 1), (221, 11), (247, 1), (271, 19), (311, 11), (331, 1), (391, 19), (415, 19), (451, 1), (499, 19), (511, 1), (571, 19), (583, 1), (589, 1), (591, 1), (599, 11), (601, 1), (629, 29), (631, 1), (641, 11), (667, 1), (691, 1), (731, 11), (751, 1), (811, 19), (835, 19), (871, 1), (919, 19), (931, 1), (991, 19), (1003, 1), (1009, 1), (1011, 1), (1019, 11), (1021, 1), (1049, 29), (1051, 1), (1061, 11), (1087, 19), (1111, 1), (1151, 11), (1171, 1), (1231, 19), (1255, 1), (1291, 1), (1339, 19), (1351, 19), (1411, 1), (1423, 1), (1429, 19), (1431, 1), (1439, 11), (1441, 1), (1469, 29), (1471, 19), (1481, 11), (1507, 1), (1531, 1), (1571, 11), (1591, 1), (1651, 19), (1675, 1), (1711, 1), (1759, 19), (1771, 1), (1831, 1), (1843, 1), (1849, 1), (1851, 1), (1859, 59), (1861, 1), (1889, 29), (1891, 1), (1901, 11), (1927, 1), (1951, 19), (1991, 59), (2011, 1)]
  apply next_four_wheel _ _ 50 blocks (by decide) (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel
  · decide +kernel
end AbundantGreedy

open AbundantGreedy
private theorem first_eight : terms 7 = [2071,521,349,59,29,19,11,1] := by
  simp only [terms,next_prefix_1,next_prefix_2,next_prefix_3,next_prefix_4,
    next_prefix_5,next_prefix_6,next_prefix_7]



-- A 210-periodic count, using the largest discrepancy within one period.
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma wheel_count (q : ℕ) :
    35 * ((range q).filter (Nat.Coprime 210)).card ≤ 8*q + 45 := by
  let C := fun n => ((range n).filter (Nat.Coprime 210)).card
  have step (n) : C (n+1) = C n + if Nat.Coprime 210 n then 1 else 0 := by
    dsimp [C]
    rw [range_add_one, filter_insert]
    split <;> simp
  have shift (n) : C (n+210) = C n + 48 := by
    induction n with
    | zero => exact (by decide +kernel : ((range 210).filter (Nat.Coprime 210)).card = 0+48)
    | succ n ih =>
      rw [Nat.succ_add, step, ih, step]
      simp only [Nat.coprime_add_self_right]
      omega
  have small : ∀ k : Fin 210,
      35 * ((range k.val).filter (Nat.Coprime 210)).card ≤ 8*k.val+45 := by decide +kernel
  change 35 * C q ≤ 8*q+45
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hq : q < 210
    · exact small ⟨q,hq⟩
    have h := ih (q-210) (by omega)
    have e := shift (q-210)
    rw [Nat.sub_add_cancel (by omega : 210 ≤ q)] at e
    omega

lemma count_primes {q : ℕ} (hq : 61 ≤ q) :
    35 * q.primesBelow.card ≤ 8*q+159 := by
  let S := (range q).filter (Nat.Coprime 210)
  have h1 : 1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩
  have sub : q.primesBelow ⊆ ({2,3,5,7} : Finset ℕ) ∪ S.erase 1 := by
    intro p hp
    obtain ⟨h,pr⟩ := Nat.mem_primesBelow.mp hp
    by_cases ha : p∈({2,3,5,7} : Finset ℕ)
    · exact mem_union_left _ ha
    apply mem_union_right
    apply mem_erase.mpr
    refine ⟨pr.ne_one, mem_filter.mpr ⟨mem_range.mpr h, ?_⟩⟩
    rw [Nat.coprime_comm, pr.coprime_iff_not_dvd]
    intro hdiv
    have h0 := Nat.le_of_dvd (by decide : 0<210) hdiv
    have cert : ∀ r : Fin 211, r.val.Prime → r.val ∣ 210 →
        r.val∈({2,3,5,7} : Finset ℕ) := by decide +kernel
    exact ha (cert ⟨p,by omega⟩ pr hdiv)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_erase_of_mem h1, show ({2,3,5,7} : Finset ℕ).card = 4 by decide] at h
  have hS : 35*S.card ≤ 8*q+45 := wheel_count q
  have := card_pos.mpr ⟨1,h1⟩
  omega

lemma size_budget {q : ℕ} (hq : 61 ≤ q) :
    q * (∏ p ∈ q.primesBelow, p) < q^(q.primesBelow.card-4) := by
  let T := Nat.primesBelow 61
  have hs : T ⊆ q.primesBelow := Nat.primesBelow_mono hq
  have ht : T.card = 17 := by decide +kernel
  have h0 : (∏ p ∈ T, p) < q^12 :=
    lt_of_lt_of_le (by decide +kernel : (∏ p ∈ Nat.primesBelow 61, p) < 61^12)
      (Nat.pow_le_pow_left hq _)
  have hc := card_le_card hs
  let R := q.primesBelow \ T
  have he : R.card = q.primesBelow.card - T.card := card_sdiff_of_subset hs
  have hr : (∏ p ∈ R, p) ≤ q ^ R.card := by
    have h := prod_le_prod' (s:=R) (f:=fun i => i) (g:=fun _ => q)
      (fun p hp => (Nat.lt_of_mem_primesBelow (mem_sdiff.mp hp).1).le)
    simpa using h
  have hpos : 0 < q := by omega
  rw [← prod_sdiff hs, show q.primesBelow.card-4 = R.card + 12 + 1 by omega,
    pow_succ, pow_add, mul_comm q]
  apply Nat.mul_lt_mul_of_pos_right _ hpos
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hr)
    (Nat.mul_lt_mul_of_pos_left h0 (pow_pos hpos _))

lemma few_large {q n : ℕ} (hq : 61 ≤ q) (hn : 0<n)
    (high : n ≤ q * (∏ p ∈ q.primesBelow, p)) :
    35 * (n.primeFactors.filter (fun p => ¬p < q)).card ≤ 8*(q-2) := by
  let L := n.primeFactors.filter (fun p => ¬p < q)
  have hp : q ^ L.card ≤ n := by
    have a : q ^ L.card ≤ ∏ p ∈ L, p := by
      simpa using (prod_le_prod' (s:=L) (f:=fun _ => q) (g:=fun p => p)
        (fun p hp => le_of_not_gt (mem_filter.mp hp).2))
    have b : (∏ p ∈ L, p) ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun p h _ =>
        (Nat.prime_of_mem_primeFactors h).pos
    exact a.trans (b.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)))
  have hc : L.card < q.primesBelow.card-4 := by
    by_contra! h
    exact (size_budget hq).not_ge (le_trans (Nat.pow_le_pow_right (by omega) h) (hp.trans high))
  change 35*L.card ≤ 8*(q-2)
  have := count_primes hq
  omega

/-- Choose the first prime at which twice the odd primorial reaches 2y. -/
lemma find_cut {y : ℕ} (hy : 3909612711980232366080 ≤ y) :
    ∃ q M : ℕ, 61 ≤ q ∧ 0<M ∧ M<y ∧ Odd M ∧
      2*y ≤ q * (∏ p ∈ q.primesBelow, p) ∧
      ∀ p : ℕ, p.Prime → Odd p → p<q → p ∣ M := by
  have pos (k) : 0 < ∏ p ∈ Nat.primesBelow k, p :=
    prod_pos fun _ h => (Nat.prime_of_mem_primesBelow h).pos
  have ex : ∃ k : ℕ, 2*y ≤ ∏ p ∈ (k+1).primesBelow, p := by
    obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (2*y)
    exact ⟨p,hp.trans (Nat.le_of_dvd (pos _) (dvd_prod_of_mem (fun p => p)
      (Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_self p,hpr⟩)))⟩
  let q := Nat.find ex
  have hq : 2*y ≤ ∏ p ∈ (q+1).primesBelow, p := Nat.find_spec ex
  have lo : 61 ≤ q := by
    by_contra! h
    have hu : (∏ p ∈ (q+1).primesBelow, p) ≤ ∏ p ∈ Nat.primesBelow 61, p :=
      prod_le_prod_of_subset_of_one_le' (Nat.primesBelow_mono h)
        fun _ hm _ => (Nat.prime_of_mem_primesBelow hm).pos
    rw [show (∏ p ∈ Nat.primesBelow 61, p) = 1922760350154212639070 by decide +kernel] at hu
    omega
  have low : (∏ p ∈ q.primesBelow, p) < 2*y := by
    have h := Nat.find_min ex (show q-1 < q by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at h
    omega
  have high : 2*y ≤ q * (∏ p ∈ q.primesBelow, p) := by
    rw [Nat.primesBelow_succ] at hq
    split at hq
    · rwa [prod_insert (show q ∉ q.primesBelow by simp [Nat.mem_primesBelow])] at hq
    · omega
  let M := ∏ p ∈ q.primesBelow.erase 2, p
  have hM : M * 2 = ∏ p ∈ q.primesBelow, p :=
    prod_erase_mul _ _ (Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩)
  have hpos := pos q
  refine ⟨q,M,lo,by omega,by omega,?_,high,?_⟩
  · unfold M
    rw [← Nat.coprime_two_left, Nat.coprime_prod_right_iff]
    intro p hp
    apply Nat.coprime_two_left.mpr
    exact
      (Nat.prime_of_mem_primesBelow (mem_erase.mp hp).2).odd_of_ne_two (mem_erase.mp hp).1
  · rintro p hp ⟨a,ha⟩ hl
    exact dvd_prod_of_mem (fun i => i)
      (mem_erase.mpr ⟨by omega,Nat.mem_primesBelow.mpr ⟨hl,hp⟩⟩)

lemma small_tail (s : Finset ℕ) (q : ℕ) (hq : 61 ≤ q)
    (hs : ∀ p ∈ s, q ≤ p ∧ Odd p) :
    1 - 1/(2*((q:ℚ)-2)) ≤ ∏ p ∈ s, (1 - 1/(p:ℚ)^2) := by
  induction s using Finset.induction_on_min generalizing q with
  | empty =>
    rw [prod_empty]
    have h : (61:ℚ) ≤ q := by exact_mod_cast hq
    have h0 : (0:ℚ)<q-2 := by linarith
    exact sub_le_self _ (by positivity)
  | insert p s hmin ih =>
    obtain ⟨hp,ho⟩ := hs p (mem_insert_self _ _)
    have hn : p ∉ s := fun h => (hmin p h).false
    have ht := ih (q+2) (by omega) (by
      intro j hj
      obtain ⟨_,hj'⟩ := hs j (mem_insert_of_mem hj)
      have h := hmin j hj
      exact ⟨by obtain ⟨a,ha⟩ := ho; obtain ⟨b,hb⟩ := hj'; omega, hj'⟩)
    push_cast at ht
    rw [add_sub_cancel_right] at ht
    have h : (61:ℚ) ≤ q := by exact_mod_cast hq
    have htq : (0:ℚ)<q-2 := by linarith
    have h0 : (0:ℚ)<q := by linarith
    have h1 : (0:ℚ) ≤ 1-1/(q:ℚ)^2 := by
      field_simp
      nlinarith
    have h2 : (0:ℚ) ≤ 1-1/(2*(q:ℚ)) := by field_simp; linarith
    have h3 : 1 - 1/(q:ℚ)^2 ≤ 1 - 1/(p:ℚ)^2 := by gcongr
    rw [prod_insert hn]
    apply le_trans _ (mul_le_mul h3 ht h2 (h1.trans h3))
    field_simp
    nlinarith

lemma small_loss (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ Odd p) :
    (161:ℚ)/200 ≤ ∏ p ∈ s, (1 - 1/(p:ℚ)^2) := by
  let S := s.filter (fun p => p<61)
  let A := (Nat.primesBelow 61).erase 2
  have hi : S ⊆ A := by
    intro p h
    obtain ⟨hm,hl⟩ := mem_filter.mp h
    obtain ⟨hp,⟨j,hj⟩⟩ := hs p hm
    exact mem_erase.mpr ⟨by omega, Nat.mem_primesBelow.mpr ⟨hl,hp⟩⟩
  have ha : (813:ℚ)/1000 ≤ ∏ p ∈ A, (1 - 1/(p:ℚ)^2) := by decide +kernel
  have hS := ha.trans (prod_le_prod_of_subset_of_le_one hi (by
    intro p hp
    have h : (2:ℚ) ≤ p := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow (mem_erase.mp hp).2).two_le
    field_simp
    nlinarith) (by intro p _ _; exact sub_le_self _ (by positivity)))
  have ht := small_tail (s.filter (fun p => ¬ p < 61)) 61 le_rfl (by
    intro p h
    obtain ⟨hm,hl⟩ := mem_filter.mp h
    exact ⟨by omega, (hs p hm).2⟩)
  rw [← prod_filter_mul_prod_filter_not s (fun p => p<61)]
  apply le_trans _ (mul_le_mul hS ht (by norm_num) (le_trans (by norm_num) hS))
  norm_num

lemma large_tail (s : Finset ℕ) (q : ℕ) (hq : 61 ≤ q)
    (hs : ∀ p ∈ s, q ≤ p ∧ Odd p) :
    (q:ℚ)-2 ≤ (∏ p ∈ s, (1 - 1/(p:ℚ)))^2 * ((q:ℚ)+2*s.card-2) := by
  induction s using Finset.induction_on_min generalizing q with
  | empty => simp
  | insert p s hmin ih =>
    obtain ⟨hp,ho⟩ := hs p (mem_insert_self _ _)
    have hn : p ∉ s := fun h => (hmin p h).false
    have ht := ih (q+2) (by omega) (by
      intro j hj
      obtain ⟨_,hj'⟩ := hs j (mem_insert_of_mem hj)
      have h := hmin j hj
      exact ⟨by obtain ⟨a,ha⟩ := ho; obtain ⟨b,hb⟩ := hj'; omega, hj'⟩)
    push_cast at ht
    rw [add_sub_cancel_right] at ht
    have h : (61:ℚ) ≤ q := by exact_mod_cast hq
    have h0 : (0:ℚ)<q := by linarith
    have hc : 1 - 1/(q:ℚ) ≤ 1 - 1/(p:ℚ) := by gcongr
    have h1 : (0:ℚ) ≤ 1-1/(q:ℚ) := by field_simp; linarith
    rw [prod_insert hn, mul_pow, card_insert_of_notMem hn, mul_assoc]
    push_cast
    rw [show (q:ℚ)+2*(s.card+1)-2=q+2+2*s.card-2 by ring]
    apply le_trans _ (mul_le_mul (pow_le_pow_left₀ h1 hc 2) ht h0.le (sq_nonneg _))
    field_simp
    nlinarith

/-- A squarefree divisor supplies a lower bound for the abundancy index. -/
lemma rich_of_product {n : ℕ} (hn : 0<n) (s : Finset ℕ) (hs : s ⊆ n.primeFactors)
    (h : 2 < ∏ p∈s, (1+1/(p:ℚ))) : n.Abundant := by
  have geom (p e : ℕ) (hp : p.Prime) (he : 0<e) :
      (p:ℚ)^e*(1+1/p) ≤ ∑ j∈range (e+1), (p:ℚ)^j := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [sum_range_succ]
    have ha := single_le_sum (f:=fun j => (p:ℚ)^j)
      (fun j _ => by positivity) (mem_range.mpr (Nat.lt_succ_self k))
    have hp0 : (0:ℚ)<p := by exact_mod_cast hp.pos
    rw [show (p:ℚ)^(k+1)*(1+1/p) = p^k + (p:ℚ)^(k+1) by rw [pow_succ]; field_simp; ring]
    exact add_le_add_left ha _
  have lower := Finset.prod_le_prod (s:=n.primeFactors)
    (f:=fun p : ℕ => (p:ℚ)^(n.factorization p)*(1+1/p))
    (fun _ _ => by positivity)
    (fun p hp => geom p _ (Nat.prime_of_mem_primeFactors hp)
      ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
        (Nat.dvd_of_mem_primeFactors hp)))
  rw [prod_mul_distrib] at lower
  have fac := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k:=1) hn.ne'
  have e : (∑ j∈n.divisors,(j:ℚ)) =
      ∏ p∈n.primeFactors,∑ j∈range (n.factorization p+1),(p:ℚ)^j := by
    have f : (∑ j∈n.divisors,j) = ∏ p∈n.primeFactors,∑ j∈range (n.factorization p+1),p^j := by
      simpa [ArithmeticFunction.sigma_apply] using fac
    have z := congrArg (fun m : ℕ => (m:ℚ)) f
    push_cast at z
    exact z
  have np : (∏ p∈n.primeFactors,(p:ℚ)^(n.factorization p)) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  rw [← e,np] at lower
  have hf : 2 < ∏ p ∈ n.primeFactors, (1+1/(p:ℚ)) :=
    h.trans_le (prod_le_prod_of_subset_of_one_le hs (fun _ _ => by positivity)
      (fun _ _ _ => by exact le_add_of_nonneg_right (by positivity)))
  have win : (2:ℚ)*n < ∑ j∈n.divisors,(j:ℚ) := by
    rw [mul_comm]
    exact (mul_lt_mul_of_pos_left hf (by positivity)).trans_le lower
  apply Nat.abundant_iff_sum_divisors.mpr
  have cast : (↑(2*n:ℕ) : ℚ) < ↑(∑ j∈n.divisors,j) := by push_cast; exact win
  exact_mod_cast cast

lemma large_loss (s : Finset ℕ) {q : ℕ} (hq : 61 ≤ q)
    (hs : ∀ p ∈ s, q ≤ p ∧ Odd p) (hc : 35*s.card ≤ 8*(q-2)) :
    (400:ℚ)/483 < ∏ p ∈ s, (1 - 1/(p:ℚ)) := by
  let B := ∏ p ∈ s, (1 - 1/(p:ℚ))
  have bp : 0 < B := by
    apply prod_pos
    intro p hp
    have ht : (1:ℚ)<p := by exact_mod_cast (show 1<p by have := (hs p hp).1; omega)
    exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℚ)<p)).mpr ht)
  have ht := large_tail s q hq hs
  have hq' : (61:ℚ) ≤ q := by exact_mod_cast hq
  have hc' : (35:ℚ)*s.card ≤ 8*((q:ℚ)-2) := by
    have w := (Nat.cast_le (α:=ℚ)).mpr hc
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2≤q)] at w
    norm_num at w
    exact w
  have h1 : ((q:ℚ)+2*s.card-2)*35 ≤ ((q:ℚ)-2)*51 := by linarith
  have h2 : 35 ≤ B^2*51 := by
    apply le_of_mul_le_mul_left _ (show (0:ℚ)<q-2 by linarith)
    change (q:ℚ)-2 ≤ B^2*((q:ℚ)+2*s.card-2) at ht
    linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg B)]
  change (400:ℚ)/483 < B
  nlinarith

lemma gain {q n : ℕ} (hq : 61 ≤ q) (hn : n.Abundant) (ho : Odd n)
    (high : n ≤ q * (∏ p ∈ q.primesBelow, p)) :
    2 < (3:ℚ)/2 * ∏ p ∈ n.primeFactors.filter (fun p => p<q), (1+1/(p:ℚ)) := by
  let S := n.primeFactors.filter (fun p => p<q)
  let L := n.primeFactors.filter (fun p => ¬ p<q)
  have odd_pr (p : ℕ) (h : p∈n.primeFactors) : p.Prime ∧ Odd p := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h
    exact ⟨pr,(Nat.coprime_two_left.mp
      (Nat.Coprime.of_dvd_right dv (Nat.coprime_two_left.mpr ho)))⟩
  let F := fun p : ℕ => (p:ℚ)/(p-1)
  let A := ∏ p ∈ S, (1 - 1/(p:ℚ)^2)
  let B := ∏ p ∈ L, (1 - 1/(p:ℚ))
  have ha : (161:ℚ)/200 ≤ A := small_loss S fun p h => odd_pr p (mem_filter.mp h).1
  have hb : (400:ℚ)/483 < B := large_loss L hq (by
    intro p h
    obtain ⟨hm,hh⟩ := mem_filter.mp h
    exact ⟨by omega,(odd_pr p hm).2⟩) (few_large hq hn.pos high)
  have hwin : 1 < (3:ℚ)/2 * (A*B) := by
    have hh := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos ha hb (by norm_num) (by linarith : 0<A)
    linarith
  have hs : (∏ p ∈ S, F p) * A = ∏ p ∈ S, (1+1/(p:ℚ)) := by
    unfold A
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p h
    have hh : (1:ℚ)<p := by exact_mod_cast (odd_pr p (mem_filter.mp h).1).1.one_lt
    have h0 : (0:ℚ)<p := by linarith
    have h1 : (0:ℚ)<p-1 := by linarith
    dsimp [F]
    field_simp
    ring
  have hl : (∏ p ∈ L, F p)*B = 1 := by
    unfold B
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p h
    have hh : (1:ℚ)<p := by exact_mod_cast (odd_pr p (mem_filter.mp h).1).1.one_lt
    have h0 : (0:ℚ)<p := by linarith
    have h1 : (0:ℚ)<p-1 := by linarith
    dsimp [F]
    field_simp
  have split : (∏ p ∈ S, F p) * (∏ p ∈ L, F p) = ∏ p ∈ n.primeFactors, F p :=
    prod_filter_mul_prod_filter_not _ (fun p => p<q) F
  have hon : 2 < ∏ p ∈ n.primeFactors, F p := abundance_product hn
  calc
    2 < (∏ p ∈ n.primeFactors, F p) * (3/2 * (A*B)) :=
      hon.trans (lt_mul_of_one_lt_right (by linarith) hwin)
    _ = 3/2 * (((∏ p ∈ S, F p)*A) * ((∏ p ∈ L, F p)*B)) := by rw [← split]; ring
    _ = _ := by rw [hs, hl, mul_one]

/-- The same shift M works for every earlier x. -/
lemma shift_all {x y M q : ℕ} (hx : x≤y) (xo : Odd x) (ye : 2 ∣ y)
    (hn : (y+x).Abundant) (hq : 61 ≤ q) (hm : M<y) (ho : Odd M)
    (high : 2*y ≤ q * (∏ p ∈ q.primesBelow, p))
    (keep : ∀ p : ℕ, p.Prime → Odd p → p<q → p ∣ M) :
    (y-M+x).Abundant := by
  have oddn : Odd (y+x) := by
    obtain ⟨i,hi⟩ := xo
    obtain ⟨j,hj⟩ := ye
    exact ⟨i+j,by omega⟩
  have evenm : 2 ∣ y-M+x := by
    obtain ⟨i,hi⟩ := xo
    obtain ⟨j,hj⟩ := ye
    obtain ⟨k,hk⟩ := ho
    omega
  let S := (y+x).primeFactors.filter (fun p => p<q)
  have info (p) (h : p∈S) : p.Prime ∧ Odd p ∧ p ∣ y-M+x := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h1
    have hp := Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_right dv
      (Nat.coprime_two_left.mpr oddn))
    refine ⟨pr,hp,?_⟩
    rw [show y-M+x=y+x-M by omega]
    exact Nat.dvd_sub dv (keep p pr hp h2)
  have ht : 2∉S := by
    intro h
    obtain ⟨a,ha⟩ := (info 2 h).2.1
    omega
  apply rich_of_product (by omega) (insert 2 S)
  · intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,evenm,by omega⟩
    · exact Nat.mem_primeFactors.mpr ⟨(info p h).1,(info p h).2.2,by omega⟩
  rw [prod_insert ht, show 1+1/((2:ℕ):ℚ) = 3/2 by norm_num]
  exact gain hq hn oddn (le_trans (by omega : y+x≤2*y) high)

open OMA.S_oeis_a383398

lemma history_le (k : ℕ) (x : ℕ) (hx : x ∈ terms k) :
    x ≤ next (terms k) := by
  induction k with
  | zero =>
    simp only [terms,List.mem_singleton] at hx
    exact hx ▸ (next_eligible (terms 0)).1
  | succ k ih =>
    have h : next (terms k) ≤ next (terms (k+1)) := by
      obtain ⟨h,g⟩ := next_eligible (terms (k+1))
      exact next_le _ _ h fun j hj => g j (List.mem_cons_of_mem _ hj)
    rcases List.mem_cons.mp hx with rfl|old
    · exact h
    · exact (ih old).trans h

lemma terms_three : terms 3 = [29,19,11,1] := by
  simp [terms,next_prefix_1,next_prefix_2,next_prefix_3]

theorem odd_terms (k : ℕ) : ∀ x ∈ terms k, Odd x := by
  induction k with
  | zero =>
    simp only [terms,List.mem_singleton]
    rintro x rfl
    exact ⟨0,rfl⟩
  | succ k ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · by_cases hk : 3 ≤ k
      · let y := next (terms k)
        obtain ⟨_,good⟩ := next_eligible (terms k)
        by_contra hnot
        have he : 2 ∣ y := by
          change ¬ Odd y at hnot
          rw [Nat.odd_iff] at hnot
          omega
        have four : ∀ j ∈ ({1,11,19,29} : Finset ℕ), (y+j).Abundant := by
          intro j hj
          apply good j
          apply terms_mono hk
          rw [terms_three]
          simp only [mem_insert,mem_singleton] at hj
          simp only [List.mem_cons]
          tauto
        obtain ⟨j,hj,_,_,hbig⟩ := even_obstruction y he four
        simp only [mem_insert,mem_singleton] at hj
        have hy : 3909612711980232366080 ≤ y := by omega
        obtain ⟨q,M,hq,hp,hm,ho,high,keep⟩ := find_cut hy
        have claim : y ≤ y-M := by
          apply next_le _ _ (by omega : 0<y-M)
          intro t ht
          exact shift_all (history_le k t ht) (ih t ht) he (good t ht) hq hm ho high keep
        omega
      · have h : k=0 ∨ k=1 ∨ k=2 := by omega
        rcases h with rfl|rfl|rfl <;>
          simp [terms,next_prefix_1,next_prefix_2,next_prefix_3,Nat.odd_iff]
    · exact ih x old

/-- Parity is unconditional, independent of either last-digit hypothesis. -/
theorem odd_sequence (n : ℕ) (hn : 1≤n) : Odd (a n) := by
  rcases n with _|(_|k)
  · omega
  · exact ⟨0,rfl⟩
  · rw [a_at_next]
    exact odd_terms (k+1) _ (List.mem_cons_self ..)

lemma six_rich {n : ℕ} (hl : 6 < n) (hd : 6 ∣ n) : n.Abundant := by
  obtain ⟨k,rfl⟩ := hd
  have hp : 1 < k := by omega
  let s : Finset ℕ := {1,k,2*k,3*k,6*k}
  have hs : s ⊆ (6*k).divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    simp only [s,mem_insert,mem_singleton] at hx
    refine ⟨?_,by omega⟩
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact one_dvd _
    · exact dvd_mul_left _ _
    · exact ⟨3,by omega⟩
    · exact ⟨2,by omega⟩
    · exact dvd_refl _
  apply Nat.abundant_iff_sum_divisors.mpr
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset hs)
  have h1 : 1 ∉ ({k,2*k,3*k,6*k} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have h2 : k ∉ ({2*k,3*k,6*k} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have h3 : 2*k ∉ ({3*k,6*k} : Finset ℕ) := by simp only [mem_insert,mem_singleton]; omega
  have h4 : 3*k ∉ ({6*k} : Finset ℕ) := by simp only [mem_singleton]; omega
  unfold s
  rw [sum_insert h1,sum_insert h2,sum_insert h3,sum_insert h4,sum_singleton]
  omega

lemma pair_rich (k : ℕ) {x v : ℕ} (hx : x∈terms k) (hv : v∈terms k)
    (hne : x ≠ v) : (v+x).Abundant := by
  induction k with
  | zero =>
    simp only [terms,List.mem_singleton] at hx hv
    exact (hne (hx.trans hv.symm)).elim
  | succ k ih =>
    rcases List.mem_cons.mp hv with rfl|hv'
    · rcases List.mem_cons.mp hx with rfl|hx'
      · exact (hne rfl).elim
      exact (next_eligible _).2 _ hx'
    rcases List.mem_cons.mp hx with rfl|hx'
    · rw [add_comm]
      exact (next_eligible _).2 _ hv'
    exact ih hx' hv'

lemma scan_complete {k v : ℕ} (hp : 0<v) (hv : v < next (terms k))
    (passes : ∀ x∈terms k, x<v → (v+x).Abundant) : v ∈ terms k := by
  induction k with
  | zero =>
    by_cases eq : v=1
    · exact eq.symm ▸ (List.mem_singleton_self 1)
    have he := next_le (terms 0) v hp (fun x hx => passes x hx (by
      simp only [terms,List.mem_singleton] at hx; omega))
    omega
  | succ k ih =>
    rcases lt_trichotomy v (next (terms k)) with h|h|h
    · exact List.mem_cons_of_mem _ (ih h fun x hx => passes x (List.mem_cons_of_mem _ hx))
    · exact List.mem_cons.mpr (Or.inl h)
    have he := next_le (terms (k+1)) v hp (by
      intro x hx
      apply passes x hx
      rcases List.mem_cons.mp hx with rfl|hx'
      · exact h
      exact (history_le k x hx').trans_lt h)
    omega

lemma no_double {k x : ℕ} (hx : x∈terms k) (hlt : x < next (terms k)) :
    ¬(2*x).Abundant := by
  intro h
  apply hlt.not_ge
  apply next_le _ _ (by have ht := odd_terms k x hx; obtain ⟨j,hj⟩ := ht; omega)
  intro j hj
  by_cases he : j = x
  · rwa [he,←two_mul]
  exact pair_rich k hj hx he

lemma exclude_wrong (h₁ : H1) (h₂ : H2) (k : ℕ)
    (ih : ∀ x ∈ terms k, x%10=1 ∨ x%10=9) :
    next (terms k)%10 = 1 ∨ next (terms k)%10 = 9 := by
  let y := next (terms k)
  by_cases early : k < 7
  · have h := terms_mono (show k+1≤7 by omega) (List.mem_cons_self (a:=y) (l:=terms k))
    rw [first_eight] at h
    have g : ∀ x∈[2071,521,349,59,29,19,11,1],x%10=1 ∨ x%10=9 := by decide +kernel
    exact g y h
  change y%10=1 ∨ y%10=9
  by_contra! bad
  have good : ∀ x∈terms k, (y+x).Abundant := (next_eligible _).2
  have hy : Odd y := odd_terms (k+1) y (List.mem_cons_self ..)
  rw [Nat.odd_iff] at hy
  have wrong : y%10=3 ∨ y%10=5 ∨ y%10=7 := by omega
  have large : 2122623 ≤ y := by
    apply bad_odd_lower y wrong
    intro x hx
    apply good
    apply terms_mono (show 7≤k by omega)
    rw [first_eight]
    exact (by decide +kernel : ∀ x ∈ ({1,11,19,29,59,349,521,2071} : Finset ℕ),
      x∈([2071,521,349,59,29,19,11,1] : List ℕ)) x hx
  have shape (x) (hx : x∈terms k) : 0<x ∧ x≠5 ∧ x<y ∧
      (x%6=1 ∨ x%6=5) ∧ ¬(2*x).Abundant := by
    have hh := ih x hx
    have h : x≤y := history_le k x hx
    have hlt : x<y := by omega
    have hd := no_double hx hlt
    have no3 : ¬ 3 ∣ x := by
      intro hx3
      exact hd (six_rich (by omega) (by omega))
    exact ⟨by omega,by omega,hlt,by omega,hd⟩
  let W := fun r : ℕ => (terms k).toFinset.filter (fun x => x%6=r)
  have mem (x r : ℕ) : x ∈ W r ↔ x ∈ terms k ∧ x%6=r := by simp [W]
  have scans (r : ℕ) (hr : r=1 ∨ r=5) :
      (∀ x∈W r, 0<x ∧ x≠5 ∧ x<y ∧ x%6=r ∧
        (x%10=1 ∨ x%10=9) ∧ ¬(2*x).Abundant) ∧
      (∀ v : ℕ, 0<v → v≠5 → v<y → v%6=r →
        (v∈W r ↔ ∀ x∈W r, x<v → (v+x).Abundant)) := by
    constructor
    · intro x hx
      obtain ⟨h,hc⟩ := (mem x r).mp hx
      obtain ⟨hp,h5,hl,_,hd⟩ := shape x h
      exact ⟨hp,h5,hl,hc,ih x h,hd⟩
    · intro v vp v5 vl vc
      constructor
      · intro hv x hx hlt
        exact pair_rich k ((mem x r).mp hx).1 ((mem v r).mp hv).1 hlt.ne
      · intro pass
        refine (mem v r).mpr ⟨scan_complete vp vl ?_,vc⟩
        intro x hx hlt
        by_cases hc : x%6=r
        · exact pass x ((mem x r).mpr ⟨hx,hc⟩) hlt
        obtain ⟨hp,h5,_,ht,_⟩ := shape x hx
        exact six_rich (by omega) (by omega)
  by_cases h : y%6=3
  · obtain ⟨r,_,x,hx,hbad⟩ := h₂ y large wrong h W scans
    exact hbad (good x ((mem x r).mp hx).1)
  · have hc : y%6=1 ∨ y%6=5 := by omega
    obtain ⟨ha,hb⟩ := scans (y%6) hc
    obtain ⟨x,hx,hbad⟩ := h₁ y large wrong hc _ ha hb
    exact hbad (good x ((mem x _).mp hx).1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383398.main := by
  intro h₁ h₂
  have safe (k : ℕ) : ∀ x∈terms k, x%10=1 ∨ x%10=9 := by
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl|h
      · exact exclude_wrong h₁ h₂ k ih
      · exact ih x h
  intro n hn
  rcases n with _|(_|k)
  · omega
  · decide +kernel
  · rw [a_at_next]
    exact safe (k+1) _ (List.mem_cons_self ..)

end OMA.R_oeis_a383398_R2
