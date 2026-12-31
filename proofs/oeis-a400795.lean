import OMAStatements.S_oeis_a400795

/-!
OEIS A400795, strongly nontriangular numbers (Petersen, Validashti and Wayland).
The new step here is an unconditional proof of R1.H2, in TriSieve.selection.
I use a lower sieve inspired by Iwaniec's half-dimensional sieve, with a
finite comparison on the progression 3 mod 4. In decreasing prime order,
keep every subset whose even prefixes have product times last prime at
most D. Pair at the least prime divisor. On this progression up to D the
pairing is exact. The weight 5D-4m then gives a one-sided comparison with
the precise reciprocal-product model. Primes above the sifting limit in
this progression supply the positive main term.

Use independent small factors in the comparison and impose the actual
small-prime exclusions by Brun truncation. Bombieri-Vinogradov controls
the total error over the resulting moduli. Surviving factors 3 mod 4 of
4p+1 must come in large pairs. A second upper sieve bounds their count.
The final large-gcd obstruction is controlled by a harmonic sum.

The reduction and the proofs of R1.H1, R1.H3 and R1.H4 are credited below.
-/

-- Analytic lemmas from our OEIS A363059 proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/390edd58e8a2dfcb9207c7be6c728064eb4f7223/proofs/Erdos6.erdos_6.variants.increasing.lean (via LTS Wiki)
-- Problem: Erdos6.erdos_6.variants.increasing (known)
-- Proves that for every m,there are infinitely many n with strictly increasing
-- consecutive prime gaps d_n < d_{n+1} < ... < d_{n+m},following
-- Banks,Freiberg,and Turnage-Butterbaugh,Consecutive primes in tuples,
-- Acta Arith. 167 (2015),261-266,and Maynard,Small gaps between primes,
-- Ann. of Math. (2) 181 (2015),383-413 / Compos. Math. 152 (2016),Theorem 3.1.
--
-- Attribution:
-- * Bombieri-Vinogradov and Maynard-Tao affine cluster sieve adapted from merged
--   proofs/Erdos968.erdos_968.variants.infinite_decreasingTriples.lean (shortened from
--   Kay0k1),using merged proofs/Erdos5.erdos_5.variants.hildebrand_maier.R2.H1.lean
--   (adapted from OpenAI OAI.NumberTheory.PrimeGaps,commit
--   3344da59991ed94f9ba711217b29c1d760badfa6,Apache 2.0),merged
--   proofs/Erdos6.erdos_6.variants.decreasing.R1.H2.lean (by mucoucah),and merged
--   reductions/Erdos427.erdos_427.variants.shiu.R2.H1.R1.lean.
-- * Exponentially spaced k! * 2^i offsets and CRT covering deduction adapted from
--   merged reductions/Erdos6.erdos_6.variants.increasing.R1.lean (by Need17Bread).
noncomputable section
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF,mem_range → mem_rangeF,mem_erase → mem_eraseF,mem_image → mem_imageF,card_le_card → card_le_cardF,mem_Ico → mem_IcoF,mem_insert → mem_insertF,disjoint_left → disjoint_leftF,Ico → IcoF,mem_union → mem_unionF,mem_insert_self → mem_insert_selfF,nonempty_iff_ne_empty → nonempty_iff_ne_emptyF,mem_product → mem_productF,mem_insert_of_mem → mem_insert_of_memF,mem_singleton → mem_singletonF,Icc → IccF,Ioc → IocF,range → rangeF,univ → univF,mem_Icc → memIccF,mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR,log_nonneg → log_nonnegR,log_pos → log_posR,log_pow → log_powR,log → lnR,sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt,zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN,pos_of_ne_zero → pos_of_ne_zeroN,zero_le → zero_leN,le_of_dvd → le_of_dvdN,add_le_add_right → add_le_add_rightN,div_le_self → div_le_selfN,le_succ → le_succN,mul_pos → mul_posN,cast_sub → cast_subN,mod_lt → mod_ltN,div_mul_cancel → div_mul_cancelN,one_le_iff_ne_zero → one_le_iff_ne_zeroN,sub_le → sub_leN,le_div_iff_mul_le → le_div_iff_mul_leN,add_sub_cancel → add_sub_cancelN,div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT,sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulL_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulR_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le
abbrev zDC (q:ℕ):=DirichletCharacter ℂ q
variable {ι:Type*}
variable {E:Type*}
variable {β:Type*}
variable {α:Type*}
variable {Q X q n N L k r p W d ν:ℕ}
variable {x M A a b m z t P c R D ε B K σ y h C l:ℝ}
variable {T:Finset ℕ}
variable {s:ℂ}
variable [NeZero q]
variable [Fintype ι]
variable [DecidableEq ι]
variable [Fintype E]
variable [DecidableEq E]
variable [Fintype β]
variable [DecidableEq β]
variable [Fintype α]
variable [DecidableEq α]
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def zDM (k n:ℕ):ℕ:= (arithZeta^k) n
lemma zDM1 (k n:ℕ):
   zDM (k+1) n=∑ d∈ n.divisors,zDM k d:=by
 simp only [zDM,pow_succ,ArithmeticFunction.mul_zeta_apply]
-- Both divisor estimates use the same injection (q,d) ↦ (d,q/d).
lemma zDP (Q:ℕ):
    let s:= (IccF 1 Q).sigma fun q => q.divisors
    let e:=fun x:(a:ℕ) × ℕ => (x.2,x.1/x.2)
    (∀ x∈ s,e x∈(IccF 1 Q) ×ˢ (IccF 1 Q))∧Set.InjOn e s:=by
 classical
 let s:= (IccF 1 Q).sigma fun q => q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:=fun x => (x.2,x.1/x.2)
 constructor
 ·
    rintro ⟨q,d⟩ hx
    obtain ⟨hq,hd⟩:=mem_sigma.mp hx
    obtain ⟨hq1,hqQ⟩:=memIccF.mp hq
    obtain ⟨hdq,hq0⟩:=mem_divisors.mp hd
    have hd0:0 < d:=pos_of_dvd_of_pos hdq hq1
    have hdle:d≤ q:=le_of_dvdN hq1 hdq
    have hdivpos:0 < q/d:=Nat.div_pos hdle hd0
    exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0,hdle.trans hqQ⟩,
      memIccF.mpr ⟨hdivpos,(div_le_selfN q d).trans hqQ⟩⟩
 ·
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩:=mem_sigma.mp hx
    obtain ⟨hq',hd'⟩:=mem_sigma.mp hy
    have hed:d=d':=congrArg Prod.fst he
    have heq:q/d=q'/d':=congrArg Prod.snd he
    have hdq:d∣ q:= (mem_divisors.mp hd).1
    have hdq':d'∣ q':= (mem_divisors.mp hd').1
    have hqq:q=q':=by rw [← div_mul_cancelN hdq,← div_mul_cancelN hdq',heq,hed]
    subst d'
    subst q'
    rfl
lemma zRD (f:ℕ → ℝ) (hf:∀ n,0≤ f n) (Q:ℕ):
   (∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,f d)/(q:ℝ)) ≤
     (∑ d∈ IccF 1 Q,f d/(d:ℝ))*(harmonic Q:ℝ):=by
 classical
 let s:= (IccF 1 Q).sigma fun q => q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:=fun x => (x.2,x.1/x.2)
 obtain ⟨he_mem,he_inj⟩:=zDP Q
 have hsum:(∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,f d)/(q:ℝ)) =
     ∑ x∈ s,f (e x).1/(e x).1/(e x).2:=by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_congr rfl
   intro q hq
   rw [sum_div]
   apply sum_congr rfl
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   dsimp only [e]
   rw [div_div,← cast_mul,Nat.mul_div_cancel' hdq]
 rw [hsum]
 calc
   _=∑ x∈ s.image e,f x.1/(x.1:ℝ)/(x.2:ℝ):=by rw [sum_image he_inj]
   _≤∑ x∈ t,f x.1/(x.1:ℝ)/(x.2:ℝ):=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _ => div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _=_:=by
     simp only [t,Finset.sum_product,div_eq_mul_inv,sum_mul,mul_sum,
       harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     rw [sum_comm]
lemma zSD (k Q:ℕ):
   (∑ q∈ IccF 1 Q,(zDM k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:=by
 induction k with
 | zero =>
   by_cases hQ:Q=0
   · subst Q; simp
   · have hQ1:=one_le_iff_ne_zeroN.mpr hQ
     simp [zDM,ArithmeticFunction.one_apply,ite_div,hQ1]
 | succ k ih =>
   have h:=zRD (fun n => (zDM k n:ℝ))
     (fun n => cast_nonneg _) Q
   simp [zDM1] at ⊢
   apply h.trans
   rw [pow_succ]
   exact mulR_le ih (by
     simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     exact sum_nonneg fun _ _ => inv_nonneg.mpr (cast_nonneg _))
def zRS (f:ℕ → ℝ) (L U q c:ℕ):ℝ:=
 ∑ n∈(IocF L U).filter (fun n => n % q=c),f n
def zRP (f:ℕ → ℝ) (Y q c:ℕ):ℝ:=
 zRS f 0 Y q c
def zEE (x:ℝ) (q:ℕ):NNReal:=
 (rangeF q).sup fun c => if Nat.Coprime c q then
   NNReal.mk (|zRP mangoldt ⌊x⌋₊ q c-x/q.totient|)
     (abs_nonneg _) else 0
lemma zEC (X:ℕ) {q c:ℕ} (hc:c < q) (hcop:Nat.Coprime c q):
   |zRP mangoldt X q c-(X:ℝ)/q.totient| ≤
     (zEE X q:ℝ):=by
 have h:=Finset.le_sup (f:=fun c => if Nat.Coprime c q then
   NNReal.mk (|zRP mangoldt ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (mem_rangeF.mpr hc)
 have hr:=NNReal.coe_le_coe.mpr h
 simpa only [if_pos hcop,NNReal.coe_mk,floor_natCast,zEE] using hr
def zBV:Prop:=
 ∀ A:ℝ,0 < A → ∃ b:ℝ,0 < b ∧ ∃ M:ℝ,0 < M ∧ ∃ x₀:ℝ,1 < x₀ ∧
   ∀ x:ℝ,x₀≤ x →
     (∑ q∈ IccF 1 ⌊x^(1/2:ℝ)*(lnR x)^(-b)⌋₊,
       (zEE x q:ℝ))≤ M*x*(lnR x)^(-A)
lemma zHL (hQX:Q≤ X) (hL:1≤ lnR (X:ℝ)):
   (harmonic Q:ℝ)≤2*lnR (X:ℝ):=by
 have hmono:(harmonic Q:ℝ)≤(harmonic X:ℝ):=by
   simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
   exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono hQX) (by intros; positivity)
 have hh:=harmonic_le_one_add_log X
 linarith
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
def zPC (x:ℝ) {q:ℕ} (χ:zDC q):ℂ:=
 ∑ n∈ IocF 0 ⌊x⌋₊,χ (n:ZMod q)*(mangoldt n:ℂ)
def zPC1 (x:ℝ) {q:ℕ} (χ:zDC q):ℂ:=
 zPC x χ-if χ=1 then (x:ℂ) else 0
lemma zCP (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q):
   ∑ χ:zDC q,χ (c:ZMod q)⁻¹*zPC x χ=
     (q.totient:ℂ)*(zRP mangoldt ⌊x⌋₊ q c:ℂ):=by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q)↔ n%q=c:=by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold zPC
 simp_rw [mul_sum,←mul_assoc]
 rw [sum_comm]
 simp_rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
 simp [zRP,zRS,sum_filter,mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> simp
lemma zCE (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q):
   ∑ χ:zDC q,χ (c:ZMod q)⁻¹*zPC1 x χ=
     (q.totient:ℂ)*((zRP mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):=by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have huinv:IsUnit (c:ZMod q)⁻¹:=by
   obtain ⟨u,hu⟩:=hu
   rw [←hu,ZMod.inv_coe_unit]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:=by exact_mod_cast ne_of_gt (totient_pos.mpr hq)
 simp only [zPC1,mul_sub,sum_sub_distrib]
 rw [zCP x hq hc hcop]
 simp [Finset.sum_ite_eq',MulChar.one_apply huinv]
 push_cast
 field_simp
lemma zEC1 (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q):
   |zRP mangoldt ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:zDC q,‖zPC1 x χ‖)/(q.totient:ℝ):=by
 have hphi:(0:ℝ)<q.totient:=by exact_mod_cast totient_pos.mpr hq
 apply (le_div_iff₀ hphi).mpr
 have hh:=zCE x hq hc hcop
 calc
   _ = ‖(q.totient:ℂ)*((zRP mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:=by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_absR,mul_comm]
   _ = ‖∑ χ:zDC q,χ (c:ZMod q)⁻¹*zPC1 x χ‖:=congrArg norm hh.symm
   _≤∑ χ:zDC q,‖χ (c:ZMod q)⁻¹*zPC1 x χ‖:=norm_sum_le _ _
   _≤_:=by
     apply sum_le_sum
     intro χ _
     rw [norm_mul]
     exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
def zCM (x:ℝ) (q:ℕ):ℝ:=
 (∑ χ:zDC q,‖zPC1 x χ‖)/(q.totient:ℝ)
lemma zCM1 (x:ℝ) (q:ℕ):0≤ zCM x q:=by
 unfold zCM
 positivity
lemma zEE1 (x:ℝ) {q:ℕ} (hq:0<q):
   (zEE x q:ℝ)≤ zCM x q:=by
 change (zEE x q:ℝ)≤(⟨zCM x q,zCM1 x q⟩:NNReal)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · exact NNReal.coe_le_coe.mp (zEC1 x hq (mem_rangeF.mp hc) hcop)
 · exact bot_le
lemma zMN (X:ℕ) {q:ℕ} (hq:0<q):
   (∑ n∈(IocF 0 X).filter (fun n => ¬Nat.Coprime n q),
     mangoldt n)≤(Nat.log 2 X:ℝ)*lnR q:=by
 classical
 let S:= (IocF 0 X).filter (fun n => ¬Nat.Coprime n q∧mangoldt n≠0)
 have he:(∑ n∈(IocF 0 X).filter (fun n => ¬Nat.Coprime n q),
     mangoldt n)=∑ n∈ S,mangoldt n:=by
   simp only [S,sum_filter]
   apply sum_congr rfl
   intro n _
   by_cases hcop:Nat.Coprime n q <;> by_cases hn:mangoldt n=0 <;> simp [hcop,hn]
 rw [he]
 have hsub:S⊆(q^(Nat.log 2 X)).divisors:=by
   intro n hn
   obtain ⟨hnI,hnq,hnv⟩:=mem_filter.mp hn
   obtain ⟨p,k,hp,_hk,hpkn⟩:=ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
   have hp':=Nat.prime_iff.mpr hp
   have hdp:p∣ q:=by
     by_contra hd
     have hc:= (hp'.coprime_iff_not_dvd).mpr hd
     exact hnq (hpkn ▸ hc.pow_left k)
   have hkX:k≤ Nat.log 2 X:=by
     apply Nat.le_log_of_pow_le (by norm_num:1<2)
     calc
       2^k≤ p^k:=Nat.pow_le_pow_left hp'.two_le k
       _=n:=hpkn
       _≤ X:= (memIocF.mp hnI).2
   apply mem_divisors.mpr
   refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
   rw [←hpkn]
   exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
 calc
   _≤∑ n∈(q^(Nat.log 2 X)).divisors,mangoldt n:=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
   _=lnR ((q^(Nat.log 2 X):ℕ):ℝ):=ArithmeticFunction.vonMangoldt_sum
   _=_:=by rw [cast_pow,log_powR]
lemma zPC2 {q:ℕ} (hq:0<q) (χ:zDC q):
   χ.primitiveCharacter=1↔χ=1:=by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one
lemma zPC3 (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:zDC q):
   ‖zPC x χ-zPC x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 have hsame (n:ℕ) (hn:Nat.Coprime n q):
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):=by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have hzero (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0:=
   χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
   _ = ‖∑ n∈ IocF 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:=by
     congr 1
     simp only [zPC,sub_mul,sum_sub_distrib]
   _≤∑ n∈ IocF 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:=norm_sum_le _ _
   _≤∑ n∈(IocF 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q),mangoldt n:=by
     rw [sum_filter]
     apply sum_le_sum
     intro n _
     by_cases hn:Nat.Coprime n q
     · simp [hn,hsame n hn]
     · simp [if_pos hn,hzero n hn,norm_mul,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg vonMangoldt_nonneg]
       exact mul_le_of_le_one_left vonMangoldt_nonneg
         (χ.primitiveCharacter.norm_le_one _)
   _≤_:=zMN _ hq
lemma zPC4 (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:zDC q):
   ‖zPC1 x χ-zPC1 x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 have he:zPC1 x χ-zPC1 x χ.primitiveCharacter=
     zPC x χ-zPC x χ.primitiveCharacter:=by
   simp only [zPC1,zPC2 hq χ]
   ring
 rw [he]
 exact zPC3 x hq χ
lemma zPC5 (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:zDC q):
   ‖zPC1 x χ‖≤‖zPC1 x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 have hn:=norm_add_le (zPC1 x χ.primitiveCharacter)
   (zPC1 x χ-zPC1 x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (zPC4 x hq χ) _)
lemma zCM2 (x:ℝ) {q:ℕ} (hq:0<q):
   zCM x q≤
     (∑ χ:zDC q,‖zPC1 x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hphi:(0:ℝ)<q.totient:=by exact_mod_cast totient_pos.mpr hq
 have hcard:Fintype.card (zDC q)=q.totient:=by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold zCM
 calc
   _≤(∑ χ:zDC q,(‖zPC1 x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q))/(q.totient:ℝ):=
     divRight_le (sum_le_sum (fun χ _ => zPC5 x hq χ)) hphi.le
   _=_:=by
     rw [sum_add_distrib,sum_const,card_univ,hcard,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ hphi.ne'
def zPE (x:ℝ) (d:ℕ):ℝ:=
 ∑ χ∈(univF:Finset (zDC d)).filter DirichletCharacter.IsPrimitive,
   ‖zPC1 x χ‖
lemma zPE1 (x:ℝ) (d:ℕ):0≤ zPE x d:=by
 unfold zPE
 positivity
lemma zIP (x:ℝ) {q:ℕ} (hq:0<q):
   (∑ χ:zDC q,‖zPC1 x χ.primitiveCharacter‖)≤
     ∑ d∈ q.divisors,zPE x d:=by
 classical
 let i:zDC q → Sigma (zDC):=
   fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (zDC) → zDC q:=
   fun p => if h:p.1∣ q then DirichletCharacter.changeLevel h p.2 else 1
 have hleft (χ:zDC q):lift (i χ)=χ:=by
   dsimp [lift,i]
   rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:=by
   intro χ ψ h
   simpa only [hleft] using congrArg lift h
 let S:=q.divisors.sigma (fun d =>
   (univF:Finset (zDC d)).filter DirichletCharacter.IsPrimitive)
 have hsub:univF.image i⊆S:=by
   intro p hp
   obtain ⟨χ,_,rfl⟩:=mem_imageF.mp hp
   exact mem_sigma.mpr ⟨mem_divisors.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     mem_filter.mpr ⟨mem_univF _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _=∑ p∈ univF.image i,‖zPC1 x p.2‖:=by rw [sum_image (fun _ _ _ _ h => hi h)]
   _≤∑ p∈ S,‖zPC1 x p.2‖:=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
   _=_:=by rw [Finset.sum_sigma]; rfl
lemma zEE2 (x:ℝ) {q:ℕ} (hq:0<q):
   (zEE x q:ℝ)≤(∑ d∈ q.divisors,zPE x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 apply (zEE1 x hq).trans
 apply (zCM2 x hq).trans
 exact add_le_add_left (divRight_le (zIP x hq) (cast_nonneg _)) _
lemma zNL (q:ℕ):q≤ q.divisors.card*q.totient:=by
 calc
   q=∑ d∈ q.divisors,d.totient:= (Nat.sum_totient q).symm
   _≤∑ _d∈ q.divisors,q.totient:=by
     apply sum_le_sum
     intro d hd
     exact le_of_dvdN (totient_pos.mpr (pos_of_ne_zeroN (mem_divisors.mp hd).2))
       (Nat.totient_dvd_of_dvd (mem_divisors.mp hd).1)
   _=_:=by simp
lemma zDM2 (q:ℕ):zDM 2 q=q.divisors.card:=by
 rw [show 2=1+1 from rfl,zDM1]
 calc
   _=∑ _d∈ q.divisors,1:=by
     apply sum_congr rfl
     intro d hd
     simp [zDM,ArithmeticFunction.zeta_apply_ne
       (pos_of_dvd_of_pos (mem_divisors.mp hd).1 (pos_of_ne_zeroN (mem_divisors.mp hd).2)).ne']
   _=_:=by simp
lemma zSP (Q:ℕ):
   (∑ q∈ IccF 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:=by
 apply le_trans (sum_le_sum (g:=fun q => (zDM 2 q:ℝ)/(q:ℝ)) ?_)
   (zSD 2 Q)
 intro q hq
 have hq0:(0:ℝ)<q:=by exact_mod_cast (memIccF.mp hq).1
 have hp:(0:ℝ)<q.totient:=by exact_mod_cast totient_pos.mpr (memIccF.mp hq).1
 rw [zDM2,div_le_div_iff₀ hp hq0,one_mul]
 exact_mod_cast zNL q
lemma zRP1 (f:ℕ → ℝ) (hf:∀ n,0≤ f n) (Q:ℕ):
   (∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,f d)/(q.totient:ℝ)) ≤
     (∑ d∈ IccF 1 Q,f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:=by
 classical
 let s:= (IccF 1 Q).sigma fun q => q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:=fun x => (x.2,x.1/x.2)
 obtain ⟨he_mem,he_inj⟩:=zDP Q
 have hsum:(∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,f d)/(q.totient:ℝ)) ≤
     ∑ x∈ s,f (e x).1/(e x).1.totient/(e x).2.totient:=by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_le_sum
   intro q hq
   rw [sum_div]
   apply sum_le_sum
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   have hq0:0<q:= (memIccF.mp hq).1
   have hd0:0<d:=pos_of_dvd_of_pos hdq hq0
   have hk0:=Nat.div_pos (le_of_dvdN hq0 hdq) hd0
   have ht:(d.totient:ℝ)*(q/d).totient≤ q.totient:=by
     have hh:=Nat.totient_super_multiplicative d (q/d)
     rw [Nat.mul_div_cancel' hdq] at hh
     exact_mod_cast hh
   dsimp only [e]
   rw [div_div]
   exact divLeft_le (hf d) (mul_pos
     (by exact_mod_cast totient_pos.mpr hd0) (by exact_mod_cast totient_pos.mpr hk0)) ht
 apply hsum.trans
 calc
   _=∑ x∈ s.image e,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):=by rw [sum_image he_inj]
   _≤∑ x∈ t,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _ => div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _=(∑ d∈ IccF 1 Q,f d/(d.totient:ℝ))*(∑ k∈ IccF 1 Q,(1:ℝ)/k.totient):=by
     simp [t,Finset.sum_product,div_eq_mul_inv,sum_mul,mul_sum]
     rw [sum_comm]
   _≤_:=mulL_le (zSP Q)
     (sum_nonneg (fun _ _ => div_nonneg (hf _) (cast_nonneg _)))
lemma zEE3 (x:ℝ) (Q:ℕ):
   (∑ q∈ IccF 1 Q,(zEE x q:ℝ))≤
     (∑ d∈ IccF 1 Q,zPE x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*lnR Q:=by
 calc
   _≤∑ q∈ IccF 1 Q,((∑ d∈ q.divisors,zPE x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q):=
     sum_le_sum (fun q hq => zEE2 x (memIccF.mp hq).1)
   _=(∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,zPE x d)/(q.totient:ℝ))+
       ∑ q∈ IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=sum_add_distrib
   _≤_:=by
     apply add_le_add (zRP1 _ (zPE1 x) Q)
     calc
       _≤∑ _q∈ IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*lnR Q:=by
         apply sum_le_sum
         intro q hq
         exact mulL_le (log_le_log
           (by exact_mod_cast (memIccF.mp hq).1) (by exact_mod_cast (memIccF.mp hq).2))
           (cast_nonneg _)
       _=_:=by simp [mul_assoc]
def zAC (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ:=
 ⟨fun n => if n≤ T then f n else 0,by simp⟩
@[simp] lemma arithCutoff_apply (T n:ℕ) (f:ArithmeticFunction ℝ):
   zAC T f n=if n≤ T then f n else 0:=rfl
lemma zVI (U V:ℕ):
   mangoldt =
     zAC U mangoldt+
     zAC V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     zAC V (moebius:ArithmeticFunction ℝ)*
       zAC U mangoldt*(arithZeta:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-zAC V moebius)*
       (mangoldt-zAC U mangoldt)*
       (arithZeta:ArithmeticFunction ℝ):=by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have hmu:(moebius:ArithmeticFunction ℝ)*arithZeta=1:=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (zAC U mangoldt-mangoldt)*hmu
def zVS (U:ℕ):ArithmeticFunction ℝ:=
 (mangoldt-zAC U mangoldt)*
   (arithZeta:ArithmeticFunction ℝ)
lemma zVS1 (U n:ℕ):
   zVS U n=
     ∑ d∈ n.divisors,if U<d then mangoldt d else 0:=by
 rw [zVS,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_congr rfl
 intro d _
 change mangoldt d-(if d≤ U then mangoldt d else 0)=_
 by_cases hd:d≤ U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]
lemma zVS2 (U n:ℕ):
   0≤ zVS U n:=by
 rw [zVS1]
 exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
lemma zVS3 (U n:ℕ):
   zVS U n≤ lnR n:=by
 rw [zVS1,←ArithmeticFunction.vonMangoldt_sum]
 apply sum_le_sum
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
lemma zVS4 {U n:ℕ} (hn:n≤ U):
   zVS U n=0:=by
 rw [zVS1]
 apply sum_eq_zero
 intro d hd
 have hdle:=le_of_dvdN (pos_of_ne_zeroN (mem_divisors.mp hd).2)
   (mem_divisors.mp hd).1
 exact if_neg (by omega)
open scoped ComplexConjugate
lemma zSK {ι:Type*} (s:Finset ι) (a:ι→ℝ)
   (w:ι→ι→ℝ) (hw:∀ i∈ s,∀ j∈ s,0≤ w i j)
   (hs:∀ i∈ s,∀ j∈ s,w i j=w j i):
   (∑ i∈ s,∑ j∈ s,a i*a j*w i j)≤∑ i∈ s,a i^2*(∑ j∈ s,w i j):=by
 have hh:(∑ i∈ s,∑ j∈ s,a i*a j*w i j)≤
     ∑ i∈ s,∑ j∈ s,(a i^2*w i j+a j^2*w i j)/2:=by
   apply sum_le_sum
   intro i hi
   apply sum_le_sum
   intro j hj
   have h:=mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
   nlinarith
 have hswap:(∑ i∈ s,∑ j∈ s,a j^2*w i j)=(∑ i∈ s,∑ j∈ s,a i^2*w i j):=by
   rw [sum_comm]
   apply sum_congr rfl
   intro i hi
   apply sum_congr rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _≤_:=hh
   _=_:=by
     simp_rw [←sum_div,sum_add_distrib]
     rw [hswap]
     simp only [mul_sum]
     ring
lemma zNS {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) (c:ι→ℂ):
   ‖∑ i∈ s,c i • v i‖^2≤∑ i∈ s,‖c i‖^2*(∑ j∈ s,‖inner ℂ (v i) (v j)‖):=by
 calc
   _=∑ i∈ s,∑ j∈ s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:=by
     rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
     simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum,map_sum]
     rw [sum_comm]
     apply sum_congr rfl
     intro i _
     apply sum_congr rfl
     intro j _
     change (c j*(conj (c i)*inner ℂ (v i) (v j))).re=_
     congr 1
     ring
   _≤∑ i∈ s,∑ j∈ s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:=by
     apply sum_le_sum
     intro i _
     apply sum_le_sum
     intro j _
     simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
       re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _≤_:=zSK s (fun i => ‖c i‖)
     (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
     (fun i _ j _ => by rw [←inner_conj_symm,Complex.norm_conj])
lemma zGL {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤ B)
   (hrows:∀ i∈ s,(∑ j∈ s,‖inner ℂ (v i) (v j)‖)≤ B) (x:E):
   (∑ i∈ s,‖inner ℂ (v i) x‖^2)≤ B*‖x‖^2:=by
 let c:ι→ℂ:=fun i => inner ℂ (v i) x
 let y:E:= ∑ i∈ s,c i • v i
 let A:ℝ:= ∑ i∈ s,‖c i‖^2
 have hA:0≤ A:=sum_nonneg (fun _ _ => sq_nonneg _)
 have hy:‖y‖^2≤ B*A:=by
   apply (zNS s v c).trans
   calc
     _≤∑ i∈ s,‖c i‖^2*B:=sum_le_sum
       (fun i hi => mulL_le (hrows i hi) (sq_nonneg _))
     _=B*A:=by rw [←sum_mul,mul_comm]
 have hxy:inner ℂ x y=(A:ℂ):=by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply sum_congr rfl
   intro i _
   rw [←inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
 have hn:=norm_inner_le_norm (𝕜:=ℂ) x y
 rw [hxy,norm_real,norm_eq_absR,abs_of_nonneg hA] at hn
 have hn2:A^2≤‖x‖^2*‖y‖^2:=by nlinarith [norm_nonneg x,norm_nonneg y]
 have hprod:=mulL_le hy (sq_nonneg ‖x‖)
 change A≤ B*‖x‖^2
 by_cases hA0:A=0
 · rw [hA0]
   exact mul_nonneg hB (sq_nonneg _)
 · apply le_of_mul_le_mul_right (a:=A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
   calc
     A*A=A^2:=by ring
     _≤_:=hn2.trans hprod
     _=_:=by ring
def bvExp (x:ℝ):ℂ:=Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma bvExp_zero:bvExp 0=1:=by simp [bvExp]
@[simp] lemma norm_bvExp (x:ℝ):‖bvExp x‖=1:=by simp [bvExp,Complex.norm_exp]
lemma zBE (x y:ℝ):bvExp (x+y)=bvExp x*bvExp y:=by
 unfold bvExp
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma zCB (x:ℝ):conj (bvExp x)=bvExp (-x):=by
 unfold bvExp
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
 push_cast
 ring
lemma zBE1 (n:ℕ) (x:ℝ):bvExp ((n:ℝ)*x)=bvExp x^n:=by
 unfold bvExp
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma zBE2 (hx:|x|≤1/2):
   4*|x|≤‖bvExp x-1‖:=by
 rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤ Real.pi/2:=by
   rw [abs_mul,abs_of_pos pi_pos]
   nlinarith [pi_pos]
 have h:=Real.mul_abs_le_abs_sin hs
 rw [abs_mul,abs_of_pos pi_pos] at h
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:=by field_simp
 rw [he] at h
 have hid:2*Real.pi*x/2=Real.pi*x:=by ring
 rw [hid,norm_eq_absR,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
 linarith
lemma zES (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (hx0:x≠0):
   ‖∑ n∈ rangeF N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|):=by
 have ha:=abs_pos.mpr hx0
 have hden:=zBE2 hx
 have hn:=lt_of_lt_of_le (by positivity:0<4*|x|) hden
 have he:=geom_sum_mul (bvExp x) N
 have hnorm:=congrArg norm he
 rw [norm_mul] at hnorm
 have hu:‖bvExp x^N-1‖≤2:=by
   calc
     _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖:=norm_sub_le _ _
     _=2:=by simp [norm_pow]; norm_num
 have htimes:‖∑ n∈ rangeF N,bvExp x^n‖*(4*|x|)≤2:=by exact (mulL_le hden (norm_nonneg _)).trans (hnorm.trans_le hu)
 simp_rw [zBE1]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 nlinarith
lemma zRS1 {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
   (ht:∀ i∈ s,1≤ t i∧t i≤ D)
   (hsep:∀ i∈ s,∀ j∈ s,i≠ j→1≤|t i-t j|):
   (∑ i∈ s,1/t i)≤(harmonic D:ℝ):=by
 classical
 let r:ι→ℕ:=fun i => ⌊t i⌋₊
 have hr:∀ i∈ s,r i∈ IccF 1 D:=by
   intro i hi
   exact memIccF.mpr ⟨le_floor (by simpa using (ht i hi).1),
     Nat.floor_le_of_le (ht i hi).2⟩
 have hinj:Set.InjOn r s:=by
   intro i hi j hj he
   by_contra hij
   have h:=hsep i hi j hj hij
   have hil:=floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   have hjl:=floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht j hj).1)
   have hiu:=lt_floor_add_one (t i)
   have hju:=lt_floor_add_one (t j)
   change ⌊t i⌋₊=⌊t j⌋₊ at he
   rw [he] at hil hiu
   rcases le_abs.mp h with h|h <;> linarith
 calc
   _≤∑ i∈ s,1/(r i:ℝ):=by
     apply sum_le_sum
     intro i hi
     apply one_div_le_one_div_of_le
     · exact_mod_cast (memIccF.mp (hr i hi)).1
     · exact floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _=∑ k∈ s.image r,1/(k:ℝ):= (sum_image (f:=fun k:ℕ => (1:ℝ)/k) hinj).symm
   _≤∑ k∈ IccF 1 D,1/(k:ℝ):=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hr)
       (fun _ _ _ => by positivity)
   _=_:=by simp [harmonic_eq_sum_Icc]
lemma zRS2 {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈ s,1/(D:ℝ)≤ t i∧t i≤1)
   (hsep:∀ i∈ s,∀ j∈ s,i≠ j→1/(D:ℝ)≤|t i-t j|):
   (∑ i∈ s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):=by
 have hDr:0<(D:ℝ):=by exact_mod_cast hD
 have hh:=zRS1 s (fun i => (D:ℝ)*t i) D
   (fun i hi => ⟨by have h:=mulL_le (ht i hi).1 hDr.le
                    field_simp at h
                    nlinarith,
     by nlinarith [(ht i hi).2]⟩)
   (fun i hi j hj hij => by
     rw [←mul_sub,abs_mul,abs_of_pos hDr]
     have h:= (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
     nlinarith)
 have hm:=mulL_le hh hDr.le
 rw [mul_sum] at hm
 calc
   _=∑ i∈ s,(D:ℝ)*(1/((D:ℝ)*t i)):=by
     apply sum_congr rfl
     intro i _
     field_simp
   _≤_:=hm
@[simp] lemma bvExp_int (m:ℤ):bvExp m=1:=by
 unfold bvExp
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):=by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma zBE3 (x:ℝ) (m:ℤ):bvExp (x-m)=bvExp x:=by
 rw [sub_eq_add_neg,zBE]
 have h:bvExp (-(m:ℝ))=1:=by simpa using bvExp_int (-m)
 rw [h,mul_one]
def zBC (x:ℝ):ℝ:=x-(⌊x+1/2⌋:ℤ)
lemma zAB (x:ℝ):|zBC x|≤1/2:=by
 have hl:=Int.floor_le (x+1/2)
 have hu:=Int.lt_floor_add_one (x+1/2)
 dsimp [zBC]
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma zBE4 (x:ℝ):bvExp (zBC x)=bvExp x:=zBE3 _ _
lemma zES1 (N:ℕ) (x:ℝ):
   (∑ n∈ rangeF N,bvExp ((n:ℝ)*zBC x))=
     ∑ n∈ rangeF N,bvExp ((n:ℝ)*x):=by
 simp_rw [zBE1,zBE4]
lemma zCD {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (hsep:∀ i∈ s,∀ j∈ s,i≠ j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈ s) (hj:j∈ s) (hij:i≠ j):
   1/(D:ℝ)≤|zBC (θ i-a)-zBC (θ j-a)|:=by
 have h:=hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [zBC]
 convert h using 2
 push_cast
 ring
lemma zEK {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈ s,∀ j∈ s,i≠ j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈ s):
   (∑ j∈ s,‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
 classical
 let t:=s.erase i
 let r:=fun j => zBC (θ j-θ i)
 have hDr:0<(D:ℝ):=by exact_mod_cast hD
 have hr:∀ j∈ t,1/(D:ℝ)≤|r j|:=by
   intro j hj
   rcases mem_eraseF.mp hj with ⟨hji,hjs⟩
   exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
 have hn:∀ j∈ t,r j≠0:=by
   intro j hj hj0
   have h:=hr j hj
   rw [hj0,abs_zero] at h
   exact (not_le_of_gt (one_div_pos.mpr hDr)) h
 have hpair:∀ j∈ t,∀ k∈ t,j≠ k→1/(D:ℝ)≤|r j-r k|:=by
   intro j hj k hk hjk
   exact zCD s θ hsep (θ i)
     (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
 have hhalf:∀ b:Bool,
     (∑ j∈ t.filter (fun j => decide (0≤ r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):=by
   intro b
   apply zRS2 _ _ hD
   · intro j hj
     exact ⟨hr j ((mem_filter.mp hj).1),(zAB _).trans (by norm_num)⟩
   · intro j hj k hk hjk
     have h:=hpair j ((mem_filter.mp hj).1) k ((mem_filter.mp hk).1) hjk
     have hjb:= (mem_filter.mp hj).2
     have hkb:= (mem_filter.mp hk).2
     cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
     · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
     · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
 have hrec:(∑ j∈ t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):=by
   have hp:=hhalf true
   have hm:=hhalf false
   simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
   have he:=Finset.sum_filter_add_sum_filter_not t (fun j => 0≤ r j) (fun j => 1/|r j|)
   linarith
 have hoff:(∑ j∈ t,‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):=by
   calc
     _≤∑ j∈ t,1/(2*|r j|):=by
       apply sum_le_sum
       intro j hj
       rw [←zES1]
       exact zES N (zAB _) (hn j hj)
     _=(∑ j∈ t,1/|r j|)/2:=by
       rw [sum_div]
       apply sum_congr rfl
       intro j _
       ring
     _≤_:=by linarith
 rw [←Finset.sum_erase_add _ _ hi]
 have hd:‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):=by simp
 rw [hd]
 linarith
def zBE5 (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N):=
 WithLp.toLp 2 (fun n => bvExp (-((n:ℕ):ℝ)*θ))
lemma zIB (N:ℕ) (θ η:ℝ):
   inner ℂ (zBE5 N θ) (zBE5 N η)=
     ∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ-η)):=by
 simp only [PiLp.inner_apply,RCLike.inner_apply,zBE5]
 simp_rw [mul_comm (bvExp _)]
 simp_rw [zCB,←zBE]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):=by
   intro n
   ring
 simp_rw [he]
 exact Fin.sum_univ_eq_sum_range (fun n:ℕ => bvExp ((n:ℝ)*(θ-η))) N
lemma zIB1 (N:ℕ) (θ:ℝ) (a:Fin N→ℂ):
   inner ℂ (zBE5 N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ):=by
 simp only [PiLp.inner_apply,RCLike.inner_apply,zBE5]
 apply sum_congr rfl
 intro n _
 rw [zCB]
 congr 2
 ring
lemma zAL {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈ s,∀ j∈ s,i≠ j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ):
   (∑ i∈ s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 have hH:0≤(harmonic D:ℝ):=by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by positivity
 have hr:∀ i∈ s,(∑ j∈ s,‖inner ℂ (zBE5 N (θ i))
     (zBE5 N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
   intro i hi
   simp_rw [zIB]
   have hh:=zEK s (fun i => -θ i) hD
     (fun j hj k hk hjk m => by
       have h:=hsep j hj k hk hjk (-m)
       have he:-θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)):=by
         push_cast
         ring
       rw [he,abs_neg]
       exact h) N hi
   convert hh using 1
   apply sum_congr rfl
   intro j _
   congr 1
   apply sum_congr rfl
   intro n _
   congr 1
   ring
 have h:=zGL s (fun i => zBE5 N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [zIB1,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma zRA (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:=by
 have hn:r.num≠0:=fun h => hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:=by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (cast_nonneg _)
lemma zRF {r t:ℚ} {Q:ℕ} (hr:0≤ r∧r<1) (ht:0≤ t∧t<1) (hrt:r≠ t)
   (hrQ:r.den≤ Q) (htQ:t.den≤ Q) (m:ℤ):
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:=by
 have hu0:r-t-(m:ℚ)≠0:=by
   intro he
   have hm0:m=0:=by
     have hlo:(-1:ℚ)<(m:ℚ):=by linarith [hr.1,ht.2]
     have hup:(m:ℚ)<1:=by linarith [ht.1,hr.2]
     have h1:(-1:ℤ) < m:=by exact_mod_cast hlo
     have h2:m<1:=by exact_mod_cast hup
     omega
   simp only [hm0,Int.cast_zero,sub_zero,sub_eq_zero] at he
   exact hrt he
 have hd:(r-t-(m:ℚ)).den≤ Q^2:=by
   rw [Rat.sub_intCast_den]
   calc
     _≤ r.den*t.den:=le_of_dvdN (mul_posN r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
     _≤ Q*Q:=Nat.mul_le_mul hrQ htQ
     _=_:=by ring
 have hl:=zRA (r-t-(m:ℚ)) hu0
 push_cast at hl
 exact (one_div_le_one_div_of_le
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma zRA1 (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈ s,0≤ r∧r<1∧r.den≤ Q) (N:ℕ) (a:Fin N→ℂ):
   (∑ r∈ s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 have h:=zAL s (fun r => (r:ℝ)) (pow_pos hQ 2)
   (fun r hr t ht hrt m => zRF
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [cast_pow] using h
lemma zCS (a:ZMod q):
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):=by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma zCG (χ:zDC q):
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:zDC q) 1:=by
 simp [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul]
 apply sum_congr rfl
 intro a _
 rw [zCS]
 have h:conj (χ a)=(χ⁻¹) a:=MulChar.star_apply' χ a
 rw [h,mul_comm]
lemma zPG {χ:zDC q} (hχ:χ.IsPrimitive):
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):=by
 have hf:ZMod.dft χ=(fun k => χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):=by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:=congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 simp [smul_eq_mul] at hh
 rw [zCG,mul_comm]
 exact hh
lemma zPG1 {χ:zDC q} (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):=by
 have h:=zPG hχ
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def zCU {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):
   EuclideanSpace ℂ (zDC q):=WithLp.toLp 2 (fun χ => χ u)
lemma zCC (χ:zDC q) (u:(ZMod q)ˣ):
   conj (χ u)=χ (u.val⁻¹):=by
 change star (χ (u:ZMod q))=_
 rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
lemma zIC (u v:(ZMod q)ˣ):
   inner ℂ (zCU u) (zCU v)=if u=v then (q.totient:ℂ) else 0:=by
 classical
 simp only [PiLp.inner_apply,RCLike.inner_apply,zCU]
 simp_rw [zCC]
 have he:(∑ χ:zDC q,χ v*χ (u.val⁻¹))=
     ∑ χ:zDC q,χ (u.val⁻¹)*χ v:=by
   apply sum_congr rfl
   intro χ _
   rw [mul_comm]
 rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
 simp only [Units.val_inj]
lemma zCT {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ):
   (∑ χ:zDC q,‖∑ u:(ZMod q)ˣ,f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):=by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
     ‖inner ℂ (zCU u) (zCU v)‖)=(q.totient:ℝ):=by
   intro u
   simp only [zIC]
   simp_rw [apply_ite norm]
   simp
 have h:=zNS univF (fun u:(ZMod q)ˣ => zCU u) f
 simp_rw [hv] at h
 rw [←sum_mul,mul_comm] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,zCU,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h
def zSC {q N:ℕ} (a:Fin N→ℂ) (χ:zDC q):ℂ:=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
def zMF (a:Fin N→ℂ) (u:ZMod q):ℂ:=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma zPI {q:ℕ} {χ:zDC q} (hχ:χ.IsPrimitive):
   (χ⁻¹).IsPrimitive:=by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ
lemma zMS (χ:zDC q) (f:ZMod q→ℂ):
   (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:=by
 symm
 apply Fintype.sum_of_injective Units.val Units.val_injective
 · intro x hx
   have hu:¬IsUnit x:=by
     rintro ⟨u,rfl⟩
     exact hx ⟨u,rfl⟩
   rw [MulChar.map_nonunit _ hu,zero_mul]
 · intro u
   rfl
lemma zPC6 (a:Fin N→ℂ) {χ:zDC q} (hχ:χ.IsPrimitive):
   gaussSum (χ⁻¹) ZMod.stdAddChar*zSC a χ=
     ∑ u:(ZMod q)ˣ,zMF (q:=q) a (u:ZMod q)*(χ⁻¹) u:=by
 have hg (n:Fin N):=gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
   (zPI hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold zSC
 rw [mul_sum]
 calc
   _=∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):=by
     apply sum_congr rfl
     intro n _
     rw [hg]
     ring
   _=∑ x:ZMod q,(χ⁻¹) x*zMF a x:=by
     simp only [gaussSum,AddChar.mulShift_apply,mul_sum,zMF]
     rw [sum_comm]
     apply sum_congr rfl
     intro x _
     apply sum_congr rfl
     intro n _
     ring
   _=∑ u:(ZMod q)ˣ,(χ⁻¹) u*zMF (q:=q) a (u:ZMod q):=zMS _ _
   _=_:=by
     apply sum_congr rfl
     intro u _
     rw [mul_comm]
lemma zPC7 (a:Fin N→ℂ):
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(univF:Finset (zDC q)).filter (fun χ => χ.IsPrimitive),
         ‖zSC a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖zMF (q:=q) a (u:ZMod q)‖^2:=by
 classical
 have hφ:(0:ℝ)<q.totient:=by exact_mod_cast totient_pos.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑ χ∈(univF:Finset (zDC q)).filter (fun χ => χ.IsPrimitive),
         ‖zSC a χ‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖zMF (q:=q) a (u:ZMod q)‖^2):=by
   rw [mul_sum]
   calc
     _=∑ χ∈(univF:Finset (zDC q)).filter (fun χ => χ.IsPrimitive),
         ‖∑ u:(ZMod q)ˣ,zMF (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=by
       apply sum_congr rfl
       intro χ hχ
       have hp:= (mem_filter.mp hχ).2
       have h:=congrArg (fun z:ℂ => ‖z‖^2) (zPC6 a hp)
       rwa [norm_mul,mul_pow,zPG1 (zPI hp)] at h
     _≤∑ χ:zDC q,‖∑ u:(ZMod q)ˣ,zMF (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
     _=∑ χ:zDC q,‖∑ u:(ZMod q)ˣ,zMF (q:=q) a (u:ZMod q)*χ u‖^2:=by
       exact Fintype.sum_bijective (fun χ:zDC q => χ⁻¹)
         inv_involutive.bijective _ _ (fun _ => rfl)
     _≤_:=zCT _
 rw [div_mul_eq_mul_div]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
def zUF (u:(ZMod q)ˣ):ℚ:= (u.val.val:ℚ)/q
lemma zUF1 (u:(ZMod q)ˣ):(zUF u).den=q:=by
 have hc:Nat.Coprime u.val.val q:= (ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:zUF u=Rat.divInt (u.val.val:ℤ) (q:ℤ):=by
   rw [Rat.divInt_eq_div]
   simp only [zUF,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)),Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma zUF2 (u:(ZMod q)ˣ):
   0≤ zUF u∧zUF u<1:=by
 have hq:(0:ℚ)<q:=by exact_mod_cast NeZero.pos q
 exact ⟨div_nonneg (cast_nonneg _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def zFF (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:=zUF x.2
lemma zFF1 (Q:ℕ):
   Injective (zFF (Q:=Q)):=by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:=congrArg Rat.den he
 simp only [zFF,zUF1] at hd
 have hqr:q=r:=Fin.ext (by omega)
 subst r
 have hv:u=v:=by
   apply Units.val_injective
   apply ZMod.val_injective
   have hq:((q.val+1:ℕ):ℚ)≠0:=by positivity
   have he':= (div_left_inj' hq).mp he
   exact_mod_cast he'
 subst v
 rfl
lemma zMF1 (a:Fin N→ℂ) (u:(ZMod q)ˣ):
   zMF (q:=q) a (u:ZMod q)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(zUF u:ℝ)):=by
 unfold zMF
 apply sum_congr rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):=by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp zUF
 push_cast
 congr 1
 ring
lemma zML (Q N:ℕ) (a:Fin N→ℂ):
   (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
     (∑ χ∈(univF:Finset (zDC (q.val+1))).filter (fun χ => χ.IsPrimitive),
       ‖zSC a χ‖^2))≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp [zero_pow (by decide:2≠0)]
   positivity
 have hQpos:0<Q:=pos_of_ne_zeroN hQ
 let s:Finset ℚ:=univF.image (zFF (Q:=Q))
 have hs:∀ r∈ s,0≤ r∧r<1∧r.den≤ Q:=by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:=mem_imageF.mp hr
   exact ⟨(zUF2 u).1,(zUF2 u).2,by
     rw [zFF,zUF1]
     omega⟩
 calc
   _≤∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖zMF (q:=q.val+1) a (u:ZMod (q.val+1))‖^2:=
     sum_le_sum (fun _ _ => zPC7 a)
   _=∑ r∈ s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2:=by
     dsimp only [s]
     rw [sum_image (zFF1 Q).injOn,Fintype.sum_sigma]
     apply sum_congr rfl
     intro q _
     apply sum_congr rfl
     intro u _
     rw [zMF1]
     rfl
   _≤_:=zRA1 s hQpos hs N a
lemma zWS {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀ i∈ s,0≤ w i):
   (∑ i∈ s,w i*(f i*g i))^2≤(∑ i∈ s,w i*f i^2)*(∑ i∈ s,w i*g i^2):=by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i _
   exact le_of_eq (by ring)
def zPC8 (Q:ℕ)
   (f:(q:Fin Q)→zDC (q.val+1)→ℝ):ℝ:=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(univF:Finset (zDC (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
lemma zPC9 (f:(q:Fin Q)→zDC (q.val+1)→ℝ)
   (hf:∀ q χ,0≤ f q χ):0≤ zPC8 Q f:=by
 apply sum_nonneg
 intro q _
 exact mul_nonneg (by positivity) (sum_nonneg (fun χ _ => hf q χ))
lemma zPC10 (f g:(q:Fin Q)→zDC (q.val+1)→ℝ):
   (zPC8 Q (fun q χ=>f q χ*g q χ))^2≤
     zPC8 Q (fun q χ=>f q χ^2)*
     zPC8 Q (fun q χ=>g q χ^2):=by
 classical
 let w:(Σ q:Fin Q,zDC (q.val+1))→ℝ:=fun x =>
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,zDC (q.val+1)):0≤ w x:=by
   dsimp [w]
   split <;> positivity
 have hsum (a:(q:Fin Q)→zDC (q.val+1)→ℝ):
     (∑ x:Σ q:Fin Q,zDC (q.val+1),w x*a x.1 x.2)=
       zPC8 Q a:=by
   rw [Fintype.sum_sigma]
   unfold zPC8
   apply sum_congr rfl
   intro q _
   rw [mul_sum,sum_filter]
   apply sum_congr rfl
   intro χ _
   dsimp [w]
   split <;> simp_all
 have h:=zWS univF w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
   (fun x _ => hw x)
 rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
   ←hsum (fun q χ=>g q χ^2)]
 exact h
lemma zBM (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ):
   (zPC8 Q (fun _ χ=>‖zSC a χ*zSC b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):=by
 have h:=zPC10 (Q:=Q)
   (fun _ χ=>‖zSC a χ‖) (fun _ χ=>‖zSC b χ‖)
 simp only [norm_mul]
 exact h.trans (mul_le_mul (zML Q M a) (zML Q N b)
   (zPC9 _ (fun _ _ => sq_nonneg _))
   ((zPC9 _ (fun _ _ => sq_nonneg _)).trans (zML Q M a)))
lemma zEK1 {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈ s,∀ j∈ s,i≠ j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈ s):
   (∑ j∈ s.erase i,‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):=by
 have h:=zEK s θ hD hsep N hi
 rw [←Finset.sum_erase_add _ _ hi] at h
 have hd:‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):=by simp
 rw [hd] at h
 linarith
lemma zRF1 {a b:ZMod q} (hab:a≠ b) (m:ℤ):
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:=by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:=by
   intro he
   have h:=congrArg (fun t:ℤ => (t:ZMod q)) he
   simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
     sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
   exact hab (sub_eq_zero.mp h)
 have hnum:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:=by exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
     ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):=by
   push_cast
   field_simp
 rw [he,abs_div,abs_of_pos hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
   divRight_le hnum hq.le
lemma zMF2 (u:ZMod q):
   zMF (q:=q) (fun _:Fin N=>1) u=
     ∑ n∈ rangeF N,bvExp ((n:ℝ)*((u.val:ℝ)/q)):=by
 unfold zMF
 rw [←Fin.sum_univ_eq_sum_range]
 apply sum_congr rfl
 intro n _
 rw [one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:=by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp
 push_cast
 congr 1
 ring
lemma zPP {q:ℕ} (hq:1<q) {χ:zDC q}
   (hχ:χ.IsPrimitive) (N:ℕ):
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤ sqrtR q*(harmonic q:ℝ):=by
 classical
 let:NeZero q:= ⟨by omega⟩
 let:Fact (1<q):= ⟨hq⟩
 let θ:ZMod q→ℝ:=fun x=>(x.val:ℝ)/q
 let f:ZMod q→ℝ:=fun u=>‖∑ n∈ rangeF N,bvExp ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(univF:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):=by
   have h:=zEK1 univF θ (by omega:0<q)
     (fun _ _ _ _ hne m => zRF1 hne m) N (mem_univF (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,sub_zero,f] using h
 have hu:univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(univF:Finset (ZMod q)).erase 0:=by
   intro x hx
   obtain ⟨u,_,rfl⟩:=mem_imageF.mp hx
   exact mem_eraseF.mpr ⟨Units.ne_zero u,mem_univF _⟩
 have hg:=zPC6 (fun _:Fin N=>1) hχ
 have hnorm:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):=by
   calc
     _ = ‖∑ u:(ZMod q)ˣ,zMF (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:=by
       simpa only [norm_mul,zSC,one_mul] using congrArg norm hg
     _≤∑ u:(ZMod q)ˣ,‖zMF (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:=norm_sum_le _ _
     _≤∑ u:(ZMod q)ˣ,f (u:ZMod q):=by
       apply sum_le_sum
       intro u _
       rw [norm_mul,zMF2]
       exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _=∑ x∈ univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:=by rw [sum_image Units.val_injective.injOn]
     _≤∑ x∈(univF:Finset (ZMod q)).erase 0,f x:=
       sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => norm_nonneg _)
     _≤_:=hr
 have hgn:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=sqrtR q:=by
   have hs:=zPG1 (zPI hχ)
   rw [←hs,Real.sqrt_sq (norm_nonneg _)]
 rw [hgn] at hnorm
 have hsq:(sqrtR (q:ℝ))^2=(q:ℝ):=sq_sqrt (cast_nonneg _)
 have hpos:0<sqrtR (q:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=sqrtR q*(sqrtR q*(harmonic q:ℝ)):=by
   calc
     _=(sqrtR (q:ℝ))^2*(harmonic q:ℝ):=by rw [hsq]
     _=_:=by ring
 rw [he] at hnorm
 exact (mul_le_mul_iff_right₀ hpos).mp hnorm
lemma zMW (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (hw0:0≤ w 0) {B:ℝ} (hB:0≤ B) (N:ℕ)
   (hg:∀ n≤ N,‖∑ i∈ rangeF n,g i‖≤ B):
   ‖∑ i∈ rangeF N,(w i:ℂ)*g i‖≤2*w (N-1)*B:=by
 have hwpos (n:ℕ):0≤ w n:=hw0.trans (hw (zero_leN n))
 have hd (n:ℕ):0≤ w (n+1)-w n:=sub_nonneg.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _ ≤ ‖(w (N-1):ℂ)*(∑ i∈ rangeF N,g i)‖+
       ‖∑ i∈ rangeF (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈ rangeF (i+1),g j)‖:=norm_sub_le _ _
   _≤ w (N-1)*B+(∑ i∈ rangeF (N-1),(w (i+1)-w i)*B):=by
     apply add_le_add
     · rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hwpos _)]
       exact mulL_le (hg N le_rfl) (hwpos _)
     · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
       intro i hi
       rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hd _)]
       exact mulL_le (hg (i+1) (by have h:=mem_rangeF.mp hi; omega)) (hd _)
   _=w (N-1)*B+(w (N-1)-w 0)*B:=by rw [←sum_mul,Finset.sum_range_sub]
   _≤_:=by nlinarith
lemma zLN:Monotone (fun n:ℕ=>lnR n):=by
 intro n m hnm
 by_cases hn:n=0
 · subst n
   simp
   by_cases hm:m=0
   · simp [hm]
   · exact log_nonnegR (by exact_mod_cast one_le_iff_ne_zeroN.mpr hm)
 · exact log_le_log (by exact_mod_cast pos_of_ne_zeroN hn) (by exact_mod_cast hnm)
lemma zPL {q:ℕ} (hq:1<q) {χ:zDC q}
   (hχ:χ.IsPrimitive) (N:ℕ):
   ‖∑ n∈ rangeF N,(lnR n:ℂ)*χ (n:ZMod q)‖≤
     2*lnR N*(sqrtR q*(harmonic q:ℝ)):=by
 have hH:0≤(harmonic q:ℝ):=by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hB:0≤ sqrtR q*(harmonic q:ℝ):=mul_nonneg (sqrt_nonneg _) hH
 have h:=zMW (fun n=>χ (n:ZMod q)) (fun n:ℕ=>lnR n)
   zLN (by simp) hB N (fun n _ => by
     rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
     exact zPP hq hχ n)
 exact h.trans (mulR_le
   (mulL_le (zLN (sub_leN N 1)) (by norm_num)) hB)
lemma zPT {q:ℕ} (hq:1<q) {χ:zDC q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ):
   ‖∑ d∈ IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈ rangeF (X/d+1),(lnR n:ℂ)*χ (n:ZMod q))‖≤
     (∑ d∈ IccF 1 D,‖a d‖)*
       (2*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):=by
 calc
   _≤∑ d∈ IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈ rangeF (X/d+1),(lnR n:ℂ)*χ (n:ZMod q))‖:=norm_sum_le _ _
   _≤∑ d∈ IccF 1 D,‖a d‖*(2*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):=by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · exact (zPL hq hχ _).trans
         (mulR_le
           (mulL_le (zLN (add_le_add_rightN (div_le_selfN X d) 1)) (by norm_num))
           (mul_nonneg (sqrt_nonneg _) (by exact_mod_cast (harmonic_pos (by omega:q≠0)).le)))
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:=by rw [sum_mul]
lemma zPT1 {q:ℕ} (hq:1<q) {χ:zDC q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ):
   ‖∑ d∈ IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈ rangeF (X/d+1),χ (n:ZMod q))‖≤
     (∑ d∈ IccF 1 D,‖a d‖)*(sqrtR q*(harmonic q:ℝ)):=by
 calc
   _≤∑ d∈ IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈ rangeF (X/d+1),χ (n:ZMod q))‖:=norm_sum_le _ _
   _≤∑ d∈ IccF 1 D,‖a d‖*(sqrtR q*(harmonic q:ℝ)):=by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
       exact zPP hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:=by rw [sum_mul]
def zSS (a:Fin N→ℂ):ℝ:=
 sqrtR (∑ n:Fin N,‖a n‖^2)
lemma zSS1 (a:Fin N→ℂ):0≤ zSS a:=sqrt_nonneg _
lemma zSS2 (a:Fin N→ℂ):
   zSS a^2=∑ n:Fin N,‖a n‖^2:=sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))
def zSM (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ:=
 fun n=>if p n then a n else 0
lemma zSM1 (p:Fin N→Prop) (a:Fin N→ℂ):
   zSS (zSM p a)≤ zSS a:=by
 apply sqrt_le_sqrt
 apply sum_le_sum
 intro n _
 dsimp [zSM]
 split <;> simp
lemma zSM2 (p:Fin N→Prop) (a:Fin N→ℂ):
   zSS (zSM p a)^2+zSS (zSM (fun n=>¬p n) a)^2=
     zSS a^2:=by
 rw [zSS2,zSS2,zSS2,←sum_add_distrib]
 apply sum_congr rfl
 intro n _
 by_cases h:p n <;> simp [zSM,h]
lemma zSM3 {M N:ℕ} (p:Fin M→Prop) (r:Fin N→Prop)
   (a:Fin M→ℂ) (b:Fin N→ℂ):
   zSS (zSM p a)*zSS (zSM r b)+
     zSS (zSM (fun m=>¬p m) a)*zSS (zSM (fun n=>¬r n) b) ≤
     zSS a*zSS b:=by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (univF:Finset Bool)
   (fun z=>if z then zSS (zSM p a) else zSS (zSM (fun m=>¬p m) a))
   (fun z=>if z then zSS (zSM r b) else zSS (zSM (fun n=>¬r n) b))
 simp at h
 rw [zSM2,zSM2,←mul_pow] at h
 exact (sq_le_sq₀ (add_nonneg (mul_nonneg (zSS1 _) (zSS1 _))
   (mul_nonneg (zSS1 _) (zSS1 _))) (mul_nonneg (zSS1 a) (zSS1 b))).mp h
def zSB (Q M N:ℕ):ℝ:=
 sqrtR ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   sqrtR ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma zSB1 (Q M N:ℕ):0≤ zSB Q M N:=by
 unfold zSB
 positivity
lemma zBP (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ):
   zPC8 Q (fun _ χ=>‖zSC a χ*zSC b χ‖) ≤
     zSB Q M N*zSS a*zSS b:=by
 have h:=zBM Q M N a b
 have hH:0≤(harmonic (Q^2):ℝ):=by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
 have hM:0≤(M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):=by positivity
 have hN:0≤(N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):=by positivity
 have he:(zSB Q M N*zSS a*zSS b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):=by
   rw [mul_pow,mul_pow,zSS2,zSS2]
   unfold zSB
   rw [mul_pow,sq_sqrt hM,sq_sqrt hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (zPC9 _ (fun _ _=>norm_nonneg _))
   (mul_nonneg (mul_nonneg (zSB1 _ _ _) (zSS1 _))
     (zSS1 _))).mp h
lemma zPC11 {f g:(q:Fin Q)→zDC (q.val+1)→ℝ} (h:∀ q χ,f q χ≤ g q χ):zPC8 Q f≤ zPC8 Q g:=by
 apply sum_le_sum
 intro q _
 exact mulL_le (sum_le_sum (fun χ _=>h q χ)) (by positivity)
lemma zPC12 (f g:(q:Fin Q)→zDC (q.val+1)→ℝ):
   zPC8 Q (fun q χ=>f q χ+g q χ)=
     zPC8 Q f+zPC8 Q g:=by
 simp only [zPC8,sum_add_distrib,mul_add]
def zTC {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:zDC q):ℂ:=
 ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
lemma zTC1 {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:zDC q) (H:ℕ):
   zTC a b t χ=
     zTC (zSM (fun m=>t m≤ H) a) (zSM (fun n=>n.val<H) b) t χ+
     zSC (zSM (fun m=>¬t m≤ H) a) χ*
       zSC (zSM (fun n=>n.val<H) b) χ+
     zTC (zSM (fun m=>¬t m≤ H) a) (zSM (fun n=>¬n.val<H) b) t χ:=by
 unfold zTC zSC
 rw [sum_mul]
 simp only [mul_sum,←sum_add_distrib]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hm:t m≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
   simp [zSM,hm,hn,ht] <;> (try omega) ; ring
lemma zTC2 {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:zDC q) (hb:∀ n,b n≠0→n.val=L):
   zTC a b t χ=
     zSC (zSM (fun m=>L<t m) a) χ*zSC b χ:=by
 unfold zTC zSC
 rw [sum_mul]
 simp only [mul_sum]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hn:b n=0
 · simp [hn,zSM]
 · have he:=hb n hn
   by_cases ht:L<t m <;> simp [zSM,he,ht] ; ring
lemma zTP (Q M N k L:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (hb:∀ n,b n≠0→L≤ n.val∧n.val<L+2^k):
   zPC8 Q (fun _ χ=>‖zTC a b t χ‖) ≤
     ((k:ℝ)+1)*zSB Q M N*zSS a*zSS b:=by
 induction k generalizing L a b with
 | zero =>
   have he (q:Fin Q) (χ:zDC (q.val+1)):=
     zTC2 a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega:n.val=L))
   simp only [he,cast_zero,zero_add,one_mul]
   exact (zBP Q M N _ _).trans
     (mulR_le
       (mulL_le (zSM1 _ _) (zSB1 _ _ _))
       (zSS1 _))
 | succ k ih =>
   let H:=L+2^k
   let p:Fin M→Prop:=fun m=>t m≤ H
   let r:Fin N→Prop:=fun n=>n.val<H
   let a₀:=zSM p a
   let a₁:=zSM (fun m=>¬p m) a
   let b₀:=zSM r b
   let b₁:=zSM (fun n=>¬r n) b
   have hb₀:∀ n,b₀ n≠0→L≤ n.val∧n.val<L+2^k:=by
     intro n hn
     have hn':b n≠0∧n.val<H:=by
       dsimp [b₀,zSM,r] at hn
       split at hn <;> simp_all
     exact ⟨(hb n hn'.1).1,hn'.2⟩
   have hb₁:∀ n,b₁ n≠0→H≤ n.val∧n.val<H+2^k:=by
     intro n hn
     have hn':b n≠0 ∧ ¬n.val<H:=by
       dsimp [b₁,zSM,r] at hn
       split at hn <;> simp_all
     have h:=hb n hn'.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have hsplit:=zPC11 (Q:=Q)
     (f:=fun _ χ=>‖zTC a b t χ‖)
     (g:=fun _ χ=>‖zTC a₀ b₀ t χ‖+
       ‖zSC a₁ χ*zSC b₀ χ‖+
       ‖zTC a₁ b₁ t χ‖) (fun _ χ=>by
         rw [zTC1 a b t χ H]
         exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
   rw [zPC12,zPC12] at hsplit
   have h0:=ih L a₀ b₀ hb₀
   have h1:=ih H a₁ b₁ hb₁
   have hR:=zBP Q M N a₁ b₀
   have hpair:=zSM3 p r a b
   have hcross:zSS a₁*zSS b₀≤ zSS a*zSS b:=
     mul_le_mul (zSM1 _ _) (zSM1 _ _)
       (zSS1 _) (zSS1 _)
   have hC:=zSB1 Q M N
   have hk:0≤(k:ℝ)+1:=by positivity
   have hp:=mulL_le hpair (mul_nonneg hk hC)
   have hc:=mulL_le hcross hC
   push_cast
   nlinarith only [hsplit,h0,h1,hR,hp,hc]
lemma zTP1 (Q M N k:ℕ) (hk:N≤2^k)
   (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ):
   zPC8 Q (fun _ χ=>‖zTC a b t χ‖) ≤
     ((k:ℝ)+1)*zSB Q M N*zSS a*zSS b:=by
 apply zTP Q M N k 0 a b t
 intro n _
 exact ⟨zero_leN _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
lemma zSD1 (X:ℕ) (F:ℕ→ℕ→ℂ):
   (∑ n∈ IccF 1 X,∑ p∈ n.divisorsAntidiagonal,F p.1 p.2)=
     ∑ d∈ IccF 1 X,∑ m∈ IccF 1 (X/d),F d m:=by
 rw [Finset.sum_sigma',Finset.sum_sigma']
 apply Finset.sum_bij (fun x _ => (⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 · rintro ⟨n,d,m⟩ hx
   obtain ⟨hn,hdm⟩:=mem_sigma.mp hx
   obtain ⟨hn1,hnX⟩:=memIccF.mp hn
   obtain ⟨hdm,hn0⟩:=mem_divisorsAntidiagonal.mp hdm
   dsimp only at hn1 hnX hdm hn0
   have hd:0 < d:=by
     by_contra hh
     have he:d=0:=by omega
     simp [he] at hdm
     omega
   have hm:0 < m:=by
     by_contra hh
     have he:m=0:=by omega
     simp [he] at hdm
     omega
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨hd,by nlinarith⟩,
     memIccF.mpr ⟨hm,(le_div_iff_mul_leN hd).mpr (by nlinarith)⟩⟩
 · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
   have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
   have hd:d=d':=congrArg Prod.fst hv
   have hm:m=m':=congrArg Prod.snd hv
   have hn: d*m=n:= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
   have hn': d'*m' = n':= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hy).2).1
   subst d'; subst m'
   have hnn:n=n':=hn.symm.trans hn'
   cases hnn; rfl
 · rintro ⟨d,m⟩ hy
   obtain ⟨hd,hm⟩:=mem_sigma.mp hy
   obtain ⟨hd1,hdX⟩:=memIccF.mp hd
   obtain ⟨hm1,hmX⟩:=memIccF.mp hm
   refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨by nlinarith,
     by have h: m*d≤ X:=(le_div_iff_mul_leN hd1).mp hmX; nlinarith⟩,
     mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 · intro x _; rfl
def zAC1 {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:zDC q):ℂ:=
 ∑ n∈ IccF 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma zAC2 {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:zDC q):
   zAC1 X (f*g) χ=
     ∑ d∈ IccF 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑ m∈ IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):=by
 unfold zAC1
 calc
   _=∑ n∈ IccF 1 X,∑ p∈ n.divisorsAntidiagonal,
       (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)):=by
     apply sum_congr rfl
     intro n _
     rw [mul_apply]
     push_cast
     rw [sum_mul]
     apply sum_congr rfl
     intro p hp
     have he:= (mem_divisorsAntidiagonal.mp hp).1
     rw [←he,cast_mul,map_mul]
     ring
   _=_:=by
     rw [zSD1 X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [mul_sum,mul_assoc]
@[simp] lemma arithCharSum_add {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:zDC q):
   zAC1 X (f+g) χ=zAC1 X f χ+zAC1 X g χ:=by
 simp [zAC1,ArithmeticFunction.add_apply,add_mul,sum_add_distrib]
@[simp] lemma arithCharSum_sub {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:zDC q):
   zAC1 X (f-g) χ=zAC1 X f χ-zAC1 X g χ:=by
 unfold zAC1
 rw [←sum_sub_distrib]
 apply sum_congr rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring
lemma zVC {q:ℕ} (X U V:ℕ) (χ:zDC q):
   zAC1 X mangoldt χ=
     zAC1 X (zAC U mangoldt) χ+
     zAC1 X (zAC V moebius*ArithmeticFunction.log) χ-
     zAC1 X (zAC V moebius*
       zAC U mangoldt*arithZeta) χ+
     zAC1 X ((moebius-zAC V moebius)*
       zVS U) χ:=by
 have h:=congrArg (fun f=>zAC1 X f χ) (zVI U V)
 simpa only [arithCharSum_add,arithCharSum_sub,zVS,mul_assoc] using h
lemma zSS3 (a:Fin N→ℂ) {A:ℝ}
   (hA:0≤ A) (ha:∀ n,‖a n‖≤ A):zSS a≤ sqrtR N*A:=by
 have hh:zSS a^2≤(N:ℝ)*A^2:=by
   rw [zSS2]
   calc
     _≤∑ _n:Fin N,A^2:=sum_le_sum (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _=_:=by simp
 have hs:(sqrtR (N:ℝ))^2=(N:ℝ):=sq_sqrt (cast_nonneg _)
 apply (sq_le_sq₀ (zSS1 _) (mul_nonneg (sqrt_nonneg _) hA)).mp
 simpa only [mul_pow,hs] using hh
def zVF (V M:ℕ):Fin M→ℂ:=
 fun m=>if V < m.val then (moebius m.val:ℂ) else 0
def zVS5 (U N:ℕ):Fin N→ℂ:=
 fun n=>(zVS U n.val:ℂ)
lemma zVF1 (V M:ℕ) (m:Fin M):
   ‖zVF V M m‖≤1:=by
 unfold zVF
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
 · simp
lemma zVF2 (V M:ℕ):
   zSS (zVF V M)≤ sqrtR M:=by
 simpa only [mul_one] using zSS3 (zVF V M)
   zero_le_one (zVF1 V M)
lemma zVS6 (U N:ℕ) (n:Fin N):
   ‖zVS5 U N n‖≤ lnR N:=by
 rw [zVS5,norm_real,norm_eq_absR,
   abs_of_nonneg (zVS2 _ _)]
 exact (zVS3 _ _).trans (zLN n.isLt.le)
lemma zVS7 (U N:ℕ):
   zSS (zVS5 U N)≤ sqrtR N*lnR N:=by
 apply zSS3 _ _ (zVS6 U N)
 simpa using zLN (zero_leN N)
lemma zVT (Q X U V M N k:ℕ) (hk:N≤2^k)
   (p:Fin M→Prop) (r:Fin N→Prop):
   zPC8 Q (fun _ χ=>‖zTC
     (zSM p (zVF V M))
     (zSM r (zVS5 U N)) (fun m=>X/m.val+1) χ‖) ≤
     ((k:ℝ)+1)*zSB Q M N*sqrtR M*(sqrtR N*lnR N):=by
 have h:=zTP1 Q M N k hk
   (zSM p (zVF V M))
   (zSM r (zVS5 U N)) (fun m=>X/m.val+1)
 apply h.trans
 have hC:0≤((k:ℝ)+1)*zSB Q M N:=
   mul_nonneg (by positivity) (zSB1 _ _ _)
 apply mul_le_mul
 · exact mulL_le
     ((zSM1 _ _).trans (zVF2 _ _)) hC
 · exact (zSM1 _ _).trans (zVS7 _ _)
 · exact zSS1 _
 · exact mul_nonneg hC (sqrt_nonneg _)
lemma zSI {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) (hF:F 0=0) (N:ℕ):
   (∑ n∈ IccF 1 N,F n)=∑ n∈ rangeF (N+1),F n:=by
 apply sum_subset
 · intro n hn
   have h:=memIccF.mp hn
   exact mem_rangeF.mpr (by omega)
 · intro n hn hn'
   have h:=mem_rangeF.mp hn
   have hh:¬(1≤ n∧n≤ N):=by simpa using hn'
   have he:n=0:=by omega
   simpa [he] using hF
lemma zSR {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) {N K:ℕ} (hK:K≤ N):
   (∑ n∈ rangeF (N+1),if n<K+1 then F n else 0)=
     ∑ n∈ rangeF (K+1),F n:=by
 rw [←sum_filter]
 congr 1
 ext n
 simp
 omega
lemma zAC3 {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:zDC q):
   zAC1 X (f*g) χ=
     zTC (fun m:Fin (X+1)=>(f m.val:ℂ))
       (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ:=by
 rw [zAC2]
 rw [zSI (fun d=>(f d:ℂ)*χ (d:ZMod q)*
   (∑ m∈ IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
 have he:zTC (fun m:Fin (X+1)=>(f m.val:ℂ))
     (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
     ∑ m∈ rangeF (X+1),∑ n∈ rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
   unfold zTC
   trans ∑ m:Fin (X+1),∑ n∈ rangeF (X+1),
     if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
       if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈ rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 apply sum_congr rfl
 intro m _
 rw [zSI (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [←zSR (fun n=>(g n:ℂ)*χ (n:ZMod q)) (div_le_selfN X m)]
 rw [mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> ring
lemma zVT1 {q:ℕ} (X U V:ℕ) (χ:zDC q):
   zAC1 X
     ((moebius-zAC V moebius)*
       zVS U) χ=
     zTC (zVF V (X+1))
       (zVS5 U (X+1)) (fun m=>X/m.val+1) χ:=by
 rw [zAC3]
 congr 1
 funext m
 change (((moebius m.val:ℝ)-
   (if m.val≤ V then (moebius m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val≤ V
 · simp [zVF,hm,not_lt_of_ge hm]
 · simp [zVF,hm,lt_of_not_ge hm]
def zAL1 (X:ℕ) (f:ArithmeticFunction ℝ):ℝ:=
 ∑ n∈ IccF 1 X,|f n|
lemma zAC4 {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:zDC q):
   ‖zAC1 X f χ‖≤ zAL1 X f:=by
 apply (norm_sum_le _ _).trans
 apply sum_le_sum
 intro n _
 rw [norm_mul,norm_real,norm_eq_absR]
 exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
lemma zAL2 (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0≤ A) (hf:∀ n∈ IccF 1 D,|f n|≤ A):
   zAL1 X (zAC D f)≤(D:ℝ)*A:=by
 have he:zAL1 X (zAC D f)=
     ∑ n∈(IccF 1 X).filter (fun n=>n≤ D),|f n|:=by
   simp only [zAL1,arithCutoff_apply,sum_filter]
   apply sum_congr rfl
   intro n _
   split_ifs <;> simp
 rw [he]
 have hs:(IccF 1 X).filter (fun n=>n≤ D) ⊆ IccF 1 D:=by
   intro n hn
   obtain ⟨hn,hnD⟩:=mem_filter.mp hn
   exact memIccF.mpr ⟨(memIccF.mp hn).1,hnD⟩
 calc
   _≤∑ _n∈(IccF 1 X).filter (fun n=>n≤ D),A:=
     sum_le_sum (fun n hn=>hf n (hs hn))
   _=(((IccF 1 X).filter (fun n=>n≤ D)).card:ℝ)*A:=by simp
   _≤(D:ℝ)*A:=by
     apply mulR_le _ hA
     exact_mod_cast (by simpa using card_le_cardF hs)
lemma zAC5 {q:ℕ} (hq:1 < q)
   {χ:zDC q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ):
   ‖zAC1 X (f*ArithmeticFunction.log) χ‖ ≤
     zAL1 X f*(2*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):=by
 rw [zAC2]
 have he (d:ℕ):(∑ n∈ IccF 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑ n∈ rangeF (X/d+1),(lnR n:ℂ)*χ (n:ZMod q):=by
   exact zSI _ (by simp) _
 simp only [he]
 have h:=zPT hq hχ X X (fun d=>(f d:ℂ))
 simpa only [zAL1,norm_real,norm_eq_absR] using h
lemma zAC6 {q:ℕ} (hq:1 < q)
   {χ:zDC q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ):
   ‖zAC1 X (f*(arithZeta:ArithmeticFunction ℝ)) χ‖ ≤
     zAL1 X f*(sqrtR q*(harmonic q:ℝ)):=by
 rw [zAC2]
 have he (d:ℕ):(∑ n∈ IccF 1 (X/d),
     ((arithZeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑ n∈ rangeF (X/d+1),χ (n:ZMod q):=by
   trans ∑ n∈ IccF 1 (X/d),χ (n:ZMod q)
   · apply sum_congr rfl
     intro n hn
     have hn0:n≠0:=by have h:=(memIccF.mp hn).1; omega
     simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
   · exact zSI _ (by simpa using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=zPT1 hq hχ X X (fun d=>(f d:ℂ))
 simpa only [zAL1,norm_real,norm_eq_absR] using h
lemma zAC7 (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V < n):(zAC U f*zAC V g) n=0:=by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he:=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1≤ U
 · by_cases h2:p.2≤ V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [arithCutoff_apply,h2]
 · simp [arithCutoff_apply,h1]
lemma zVS8 (U V n:ℕ):
   |(zAC V (moebius:ArithmeticFunction ℝ)*
     zAC U mangoldt) n|≤ lnR n:=by
 rw [mul_apply]
 calc
   _≤∑ p∈ n.divisorsAntidiagonal,
       |zAC V (moebius:ArithmeticFunction ℝ) p.1*
         zAC U mangoldt p.2|:=abs_sum_le_sum_abs _ _
   _≤∑ p∈ n.divisorsAntidiagonal,mangoldt p.2:=by
     apply sum_le_sum
     intro p _
     rw [abs_mul]
     have hm: |zAC V (moebius:ArithmeticFunction ℝ) p.1|≤1:=by
       rw [arithCutoff_apply]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
       · simp
     have hl: |zAC U mangoldt p.2| ≤
         mangoldt p.2:=by
       rw [arithCutoff_apply]
       split_ifs
       · exact (abs_of_nonneg vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
   _=_:=by
     rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>mangoldt d),
       ArithmeticFunction.vonMangoldt_sum]
lemma zAC8 (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀ n,D<n→f n=0):zAC D f=f:=by
 ext n
 by_cases hn:n≤ D
 · simp [arithCutoff_apply,hn]
 · simp [arithCutoff_apply,hn,hf n (lt_of_not_ge hn)]
lemma zMC (X U:ℕ):
   zAL1 X (zAC U mangoldt)≤(U:ℝ)*lnR U:=by
 apply zAL2
 · simpa using zLN (zero_leN U)
 · intro n hn
   rw [abs_of_nonneg vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (zLN (memIccF.mp hn).2)
lemma zMC1 (X V:ℕ):
   zAL1 X (zAC V (moebius:ArithmeticFunction ℝ))≤ V:=by
 have h:=zAL2 X V (moebius:ArithmeticFunction ℝ)
   zero_le_one (fun n _=>by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
 simpa only [mul_one] using h
lemma zVS9 (X U V:ℕ):
   zAL1 X (zAC V (moebius:ArithmeticFunction ℝ)*
     zAC U mangoldt)≤(V*U:ℕ)*lnR (V*U:ℕ):=by
 let f:=zAC V (moebius:ArithmeticFunction ℝ)*
   zAC U mangoldt
 have he:zAC (V*U) f=f:=
   zAC8 _ _ (fun n hn=>zAC7 V U n _ _ hn)
 change zAL1 X f≤_
 rw [←he]
 apply zAL2
 · simpa using zLN (zero_leN (V*U))
 · intro n hn
   exact (zVS8 U V n).trans (zLN (memIccF.mp hn).2)
lemma zPV {q:ℕ} (hq:1 < q)
   {χ:zDC q} (hχ:χ.IsPrimitive) (X U V:ℕ):
   ‖zAC1 X mangoldt χ‖ ≤
     (U:ℝ)*lnR U+
     (V:ℝ)*(2*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*lnR (V*U:ℕ))*(sqrtR q*(harmonic q:ℝ))+
     ‖zTC (zVF V (X+1))
       (zVS5 U (X+1)) (fun m=>X/m.val+1) χ‖:=by
 have hH:0≤(harmonic q:ℝ):=by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hK:0≤ sqrtR q*(harmonic q:ℝ):=mul_nonneg (sqrt_nonneg _) hH
 have hL:0≤(2:ℝ)*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)):=
   mul_nonneg (mul_nonneg (by norm_num) (log_nonnegR (by exact_mod_cast (show 1≤ X+1 by omega)))) hK
 have h0:= (zAC4 X (zAC U mangoldt) χ).trans
   (zMC X U)
 have h1:= (zAC5 hq hχ X
   (zAC V (moebius:ArithmeticFunction ℝ))).trans
     (mulR_le (zMC1 X V) hL)
 have h2:= (zAC6 hq hχ X
   (zAC V (moebius:ArithmeticFunction ℝ)*
     zAC U mangoldt)).trans
     (mulR_le (zVS9 X U V) hK)
 rw [zVC,zVT1]
 apply le_trans (norm_add_le _ _)
 apply add_le_add _ le_rfl
 apply le_trans (norm_sub_le _ _)
 apply add_le_add _ h2
 exact (norm_add_le _ _).trans (add_le_add h0 h1)
def zHB {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ℂ) (χ:zDC q):ℂ:=
 ∑ m∈ IcoF D E,a m*χ (m:ZMod q)*
   (∑ n∈ rangeF (X/m+1),b n*χ (n:ZMod q))
lemma zHB1 {q:ℕ} (X D E:ℕ) (hD:0 < D)
   (a b:ℕ→ℂ) (χ:zDC q):
   zHB X D E a b χ=
     zTC (zSM (fun m:Fin E=>D≤ m.val) (fun m=>a m.val))
       (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ:=by
 classical
 have hf:(rangeF E).filter (fun m=>D≤ m)=IcoF D E:=by
   ext m
   simp only [mem_filter,mem_rangeF,mem_IcoF]
   omega
 have he:zTC
     (zSM (fun m:Fin E=>D≤ m.val) (fun m=>a m.val))
     (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
     ∑ m∈ rangeF E,∑ n∈ rangeF (X/D+1),
       if n < X/m+1 then (if D≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
   unfold zTC zSM
   trans ∑ m:Fin E,∑ n∈ rangeF (X/D+1),
     if n < X/m.val+1 then (if D≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     by_cases hm:D≤ m.val <;>
       simpa only [hm,ite_true,ite_false] using
         (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
           if n < X/m.val+1 then (if D≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈ rangeF (X/D+1),
       if n < X/m+1 then (if D≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold zHB
 rw [←hf,sum_filter]
 apply sum_congr rfl
 intro m _
 by_cases hm:D≤ m
 · simp only [hm,ite_true]
   rw [←zSR (fun n=>b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
   rw [mul_sum]
   apply sum_congr rfl
   intro n _
   split_ifs <;> ring
 · simp [hm]
lemma zSI1 {A:Type*} [AddCommMonoid A] (F:ℕ→A) (k:ℕ):
   (∑ m∈ IcoF 1 (2^k),F m)=
     ∑ j∈ rangeF k,∑ m∈ IcoF (2^j) (2^(j+1)),F m:=by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [sum_range_succ,←ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (le_succN k)
lemma zVH (Q X U V D E k:ℕ) (hD:0 < D)
   (hk:X/D+1≤2^k):
   zPC8 Q (fun _ χ=>‖zHB X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(zVS U n:ℂ)) χ‖) ≤
     ((k:ℝ)+1)*zSB Q E (X/D+1)*sqrtR E*
       (sqrtR ((X/D+1:ℕ):ℝ)*lnR ((X/D+1:ℕ):ℝ)):=by
 have h:=zVT Q X U V E (X/D+1) k hk
   (fun m=>D≤ m.val) (fun _=>True)
 have hr:zSM (fun _:Fin (X/D+1)=>True)
     (zVS5 U (X/D+1))=zVS5 U (X/D+1):=by
   funext n
   simp [zSM]
 rw [hr] at h
 have he:(fun (_q:Fin Q) (χ:zDC (_q.val+1))=>‖zHB X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(zVS U n:ℂ)) χ‖)=
     (fun (_q:Fin Q) (χ:zDC (_q.val+1))=>‖zTC
       (zSM (fun m:Fin E=>D≤ m.val) (zVF V E))
       (zVS5 U (X/D+1)) (fun m=>X/m.val+1) χ‖):=by
   funext q χ
   rw [zHB1 X D E hD]
   rfl
 rw [he]
 exact h
lemma zHB2 {q:ℕ} (X E:ℕ) (hE:X+1≤ E)
   (a b:ℕ→ℂ) (hb:b 0=0) (χ:zDC q):
   zHB X 1 (X+1) a b χ=zHB X 1 E a b χ:=by
 unfold zHB
 apply sum_subset
 · intro m hm
   exact mem_IcoF.mpr ⟨(mem_IcoF.mp hm).1,
     ((mem_IcoF.mp hm).2).trans_le hE⟩
 · intro m hm hm'
   have hx:X < m:=by
     have h:=mem_IcoF.mp hm
     have hh:¬(1≤ m∧m < X+1):=by simpa only [mem_IcoF] using hm'
     omega
   simp [Nat.div_eq_of_lt hx,hb]
lemma zAC9 {q:ℕ} (X k:ℕ)
   (hk:X+1≤2^k) (f g:ArithmeticFunction ℝ) (χ:zDC q):
   zAC1 X (f*g) χ=
     ∑ j∈ rangeF k,zHB X (2^j) (2^(j+1))
       (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:=by
 rw [zAC2]
 have he:(∑ m∈ IccF 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑ n∈ IccF 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     zHB X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:=by
   unfold zHB
   rw [show IcoF 1 (X+1)=IccF 1 X by ext m; simp]
   apply sum_congr rfl
   intro m _
   rw [zSI (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [he,zHB2 X (2^k) hk _ _ (by simp)]
 exact zSI1 _ k
lemma zVT2 {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:zDC q):
   zAC1 X
     ((moebius-zAC V moebius)*
       zVS U) χ=
     ∑ j∈ rangeF k,zHB X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(zVS U n:ℂ)) χ:=by
 rw [zAC9 X k hk]
 have hf:(fun m=>(((moebius-
       zAC V moebius):ArithmeticFunction ℝ) m:ℂ))=
     (fun m=>if V < m then (moebius m:ℂ) else 0):=by
   funext m
   change (((moebius m:ℝ)-
     (if m≤ V then (moebius m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m≤ V
   · simp [hm,not_lt_of_ge hm]
   · simp [hm,lt_of_not_ge hm]
 rw [hf]
lemma zPC13 {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→(q:Fin Q)→zDC (q.val+1)→ℝ):
   zPC8 Q (fun q χ=>∑ i∈ s,f i q χ)=
     ∑ i∈ s,zPC8 Q (f i):=by
 induction s using Finset.cons_induction with
 | empty => simp [zPC8]
 | cons a s ha ih =>
   simp only [Finset.sum_cons,zPC12,ih]
lemma zVH1 {q:ℕ} (X U V D E:ℕ)
   (hE:E≤ V+1) (χ:zDC q):
   zHB X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(zVS U n:ℂ)) χ=0:=by
 apply sum_eq_zero
 intro m hm
 have h:=mem_IcoF.mp hm
 have hn:¬V < m:=by omega
 simp [hn]
lemma zVH2 {q:ℕ} (X U V D E:ℕ)
   (hD:0 < D) (hU:X/D≤ U) (χ:zDC q):
   zHB X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(zVS U n:ℂ)) χ=0:=by
 apply sum_eq_zero
 intro m hm
 have hmD:=(mem_IcoF.mp hm).1
 have hnU:=(Nat.div_le_div_left hmD hD).trans hU
 have hz:(∑ n∈ rangeF (X/m+1),(zVS U n:ℂ)*χ (n:ZMod q))=0:=by
   apply sum_eq_zero
   intro n hn
   have hnle:n≤ U:=by have h:=mem_rangeF.mp hn; omega
   simp [zVS4 hnle]
 rw [hz,mul_zero]
lemma zVT3 {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:zDC q):
   zAC1 X
     ((moebius-zAC V moebius)*
       zVS U) χ=
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1)∧U < X/2^j),
       zHB X (2^j) (2^(j+1))
         (fun m=>if V < m then (moebius m:ℂ) else 0)
         (fun n=>(zVS U n:ℂ)) χ:=by
 rw [zVT2 X U V k hk]
 symm
 apply sum_subset (filter_subset _ _)
 intro j hj hj'
 have hneg:¬(V+1 < 2^(j+1)∧U < X/2^j):=by simpa only [mem_filter,hj,true_and] using hj'
 by_cases hl:V+1 < 2^(j+1)
 · exact zVH2 X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact zVH1 X U V (2^j) (2^(j+1)) (by omega) χ
lemma zVT4 (Q X U V k:ℕ) (hk:X+1≤2^k):
   zPC8 Q (fun _ χ=>‖zAC1 X
     ((moebius-zAC V moebius)*
       zVS U) χ‖) ≤
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1)∧U < X/2^j),
       ((k:ℝ)+1)*zSB Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*
           (sqrtR ((X/2^j+1:ℕ):ℝ)*lnR ((X/2^j+1:ℕ):ℝ)):=by
 have h:=zPC11 (Q:=Q)
   (f:=fun _ χ=>‖zAC1 X
     ((moebius-zAC V moebius)*
       zVS U) χ‖)
   (g:=fun _ χ=>∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1)∧U < X/2^j),
     ‖zHB X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(zVS U n:ℂ)) χ‖) (fun _ χ=>by
         rw [zVT3 X U V k hk]
         exact norm_sum_le _ _)
 rw [zPC13] at h
 apply h.trans
 apply sum_le_sum
 intro j _
 exact zVH Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((add_le_add_rightN (div_le_selfN _ _) 1).trans hk)
lemma zSA (ha:0≤ a) (hb:0≤ b):
   sqrtR (a+b)≤ sqrtR a+sqrtR b:=by
 apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
 rw [sq_sqrt (add_nonneg ha hb)]
 nlinarith [sq_sqrt ha,sq_sqrt hb,sqrt_nonneg a,sqrt_nonneg b]
lemma zSB2 {m n z:ℝ} (hm:0≤ m) (hn:0≤ n) (hz:0≤ z):
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     m*n+sqrtR z*(m*sqrtR n+n*sqrtR m)+z*sqrtR m*sqrtR n:=by
 have h:=mul_le_mul (zSA hm hz) (zSA hn hz)
   (sqrt_nonneg _) (by positivity:0≤ sqrtR m+sqrtR z)
 calc
   _≤((sqrtR m+sqrtR z)*(sqrtR n+sqrtR z))*sqrtR m*sqrtR n:=
     mulR_le (mulR_le h (sqrt_nonneg _)) (sqrt_nonneg _)
   _=(sqrtR m)^2*(sqrtR n)^2+
       sqrtR z*((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)+
       (sqrtR z)^2*sqrtR m*sqrtR n:=by ring
   _=_:=by rw [sq_sqrt hm,sq_sqrt hn,sq_sqrt hz]
lemma zSP1 (ha:0≤ a) (hb:0≤ b)
   (hx:0≤ x) (hab:a*b≤4*x):
   sqrtR a*sqrtR b≤2*sqrtR x:=by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hx]
 norm_num
 exact hab
lemma zSB3 {m n x t z:ℝ} (hm:0≤ m) (hn:0≤ n) (hx:0≤ x) (ht:0 < t) (hz:0≤ z)
   (hmn:m*n≤4*x) (hmt:m*t≤4*x) (hnt:n*t≤4*x):
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     4*x+sqrtR z*(8*x/sqrtR t)+z*(2*sqrtR x):=by
 have hmn':=zSP1 hm hn hx hmn
 have hmt':=zSP1 hm ht.le hx hmt
 have hnt':=zSP1 hn ht.le hx hnt
 have hcross:(m*sqrtR n+n*sqrtR m)*sqrtR t≤8*x:=by
   calc
     _=(sqrtR m*sqrtR n)*
         (sqrtR m*sqrtR t+sqrtR n*sqrtR t):=by
       calc
         _=((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)*sqrtR t:=by rw [sq_sqrt hm,sq_sqrt hn]
         _=_:=by ring
     _≤(2*sqrtR x)*(4*sqrtR x):=
       mul_le_mul hmn' (by linarith) (by positivity) (by positivity)
     _=_:=by nlinarith [sq_sqrt hx]
 have hc:=
   (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr hcross
 apply (zSB2 hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add hmn (mulL_le hc (sqrt_nonneg _)))
     (mulL_le hmn' hz))
lemma zVA (X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j):
   (2^(j+1))*(X/2^j+1)≤4*X ∧
   (2^(j+1))*(T+1)≤4*X∧(X/2^j+1)*(T+1)≤4*X:=by
 have hD:0 < 2^j:=pow_pos (by omega) _
 have hdiv:=Nat.div_mul_le_self X (2^j)
 have hpow:2^(j+1)=2*2^j:=by rw [pow_succ]; omega
 have harea:(2^(j+1))*(X/2^j+1)≤4*X:=by rw [hpow]; nlinarith
 refine ⟨harea,?_,?_⟩
 · rw [hpow]
   nlinarith
 · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)
def zVB (Q X T:ℕ):ℝ:=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrtR z*(8*(X:ℝ)/sqrtR (T+1:ℕ))+z*(2*sqrtR X)
lemma zHR (n:ℕ):0≤(harmonic n:ℝ):=by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (harmonic_pos hn).le
lemma zVB1 (Q X T:ℕ):0≤ zVB Q X T:=by
 have hh:=zHR (Q^2)
 unfold zVB
 positivity
lemma zVA1 (Q X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j):
   zSB Q (2^(j+1)) (X/2^j+1)*
     sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ) ≤
       zVB Q X T:=by
 obtain ⟨hmn,hmt,hnt⟩:=zVA X T j hleft hright
 apply zSB3 (cast_nonneg _) (cast_nonneg _)
   (cast_nonneg _) (by positivity) (mul_nonneg (sq_nonneg _) (zHR _))
 · exact_mod_cast hmn
 · exact_mod_cast hmt
 · exact_mod_cast hnt
lemma zVT5 (Q X T k:ℕ) (hk:X+1≤2^k):
   zPC8 Q (fun _ χ=>‖zAC1 X
     ((moebius-zAC T moebius)*
       zVS T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*zVB Q X T*lnR (X+1:ℕ):=by
 apply (zVT4 Q X T T k hk).trans
 let K:=((k:ℝ)+1)*zVB Q X T*lnR (X+1:ℕ)
 have hK:0≤ K:=mul_nonneg
   (mul_nonneg (by positivity) (zVB1 _ _ _))
     (log_nonnegR (by exact_mod_cast (show 1≤ X+1 by omega)))
 apply le_trans (b:=∑ _j∈(rangeF k).filter (fun j=>T+1 < 2^(j+1)∧T < X/2^j),K)
 · apply sum_le_sum
   intro j hj
   obtain ⟨hl,hr⟩:= (mem_filter.mp hj).2
   have hb:=zVA1 Q X T j hl hr
   have hlog:lnR ((X/2^j+1:ℕ):ℝ)≤ lnR (X+1:ℕ):=
     zLN (add_le_add_rightN (div_le_selfN _ _) 1)
   have hlog0:0≤ lnR ((X/2^j+1:ℕ):ℝ):=
     log_nonnegR (by exact_mod_cast (show 1≤ X/2^j+1 by omega))
   calc
     _=((k:ℝ)+1)*(zSB Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ))*
           lnR ((X/2^j+1:ℕ):ℝ):=by ring
     _≤ K:=mul_le_mul (mulL_le hb (by positivity)) hlog hlog0
       (mul_nonneg (by positivity) (zVB1 _ _ _))
 · rw [sum_const,nsmul_eq_mul]
   have hc:(((rangeF k).filter (fun j=>T+1 < 2^(j+1)∧T < X/2^j)).card:ℝ)≤ k:=by
     exact_mod_cast (Finset.card_filter_le (rangeF k) _).trans_eq (card_range k)
   exact (mulR_le hc hK).trans_eq (by dsimp [K]; ring)
lemma zPC14 {f g:(q:Fin Q)→zDC (q.val+1)→ℝ} (h:∀ q χ,χ.IsPrimitive→f q χ≤ g q χ):
   zPC8 Q f≤ zPC8 Q g:=by
 apply sum_le_sum
 intro q _
 apply mulL_le _ (by positivity)
 apply sum_le_sum
 intro χ hχ
 exact h q χ (mem_filter.mp hχ).2
lemma zPC15 (Q:ℕ) {A:ℝ} (hA:0≤ A):
   zPC8 Q (fun _ _=>A)≤(Q:ℝ)^2*A:=by
 classical
 calc
   _≤∑ _q:Fin Q,(Q:ℝ)*A:=by
     apply sum_le_sum
     intro q _
     let d:=q.val+1
     have hd:0 < d:=by dsimp [d]; omega
     let:NeZero d:=⟨by omega⟩
     have hcard:Fintype.card (zDC d)=d.totient:=by
       simpa only [Nat.card_eq_fintype_card] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have hnum:(((univF:Finset (zDC d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ)≤ d.totient:=by
       exact_mod_cast (Finset.card_filter_le (univF:Finset (zDC d)) _).trans_eq
         (by rw [card_univ,hcard])
     rw [sum_const,nsmul_eq_mul]
     calc
       _≤(d:ℝ)/d.totient*((d.totient:ℝ)*A):=
         mulL_le (mulR_le hnum hA) (by positivity)
       _=(d:ℝ)*A:=by field_simp
       _≤(Q:ℝ)*A:=mulR_le (by exact_mod_cast (show d≤ Q by dsimp [d]; omega)) hA
   _=_:=by simp; ring
def zVS10 (Q X T:ℕ):ℝ:=
 let K:=sqrtR Q*(1+lnR Q)
 (T:ℝ)*lnR T+(T:ℝ)*(2*lnR (X+1:ℕ)*K)+
   ((T*T:ℕ)*lnR (T*T:ℕ))*K
lemma zLN1 (n:ℕ):0≤ lnR (n:ℝ):=by simpa using zLN (zero_leN n)
lemma zVS11 (Q X T:ℕ):0≤ zVS10 Q X T:=by
 have hQ:=zLN1 Q
 have hT:=zLN1 T
 have hX:=zLN1 (X+1)
 have hTT:=zLN1 (T*T)
 unfold zVS10
 positivity
lemma zPC16 {q Q:ℕ} (hqQ:q≤ Q):
   sqrtR q*(harmonic q:ℝ)≤ sqrtR Q*(1+lnR Q):=by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hqQ))
   ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (zLN hqQ)))
   (zHR _) (sqrt_nonneg _)
lemma zPV1 {q Q:ℕ} (hq:1 < q) (hqQ:q≤ Q)
   {χ:zDC q} (hχ:χ.IsPrimitive) (X T:ℕ):
   ‖zAC1 X mangoldt χ‖ ≤
     zVS10 Q X T+
     ‖zAC1 X
       ((moebius-zAC T moebius)*
         zVS T) χ‖:=by
 rw [zVT1]
 apply (zPV hq hχ X T T).trans
 apply add_le_add_left
 unfold zVS10
 apply add_le_add
 · apply add_le_add_right
   exact mulL_le (mulL_le (zPC16 hqQ)
     (mul_nonneg (by norm_num) (zLN1 _))) (cast_nonneg _)
 · exact mulL_le (zPC16 hqQ)
     (mul_nonneg (cast_nonneg _) (zLN1 _))
lemma zFV (Q X T k:ℕ) (hk:X+1≤2^k):
   zPC8 Q (fun q χ=>if 1 < q.val+1 then
     ‖zAC1 X mangoldt χ‖ else 0) ≤
     (Q:ℝ)^2*zVS10 Q X T+
       (k:ℝ)*((k:ℝ)+1)*zVB Q X T*lnR (X+1:ℕ):=by
 have h:=zPC14 (Q:=Q)
   (f:=fun q χ=>if 1 < q.val+1 then ‖zAC1 X mangoldt χ‖ else 0)
   (g:=fun _ χ=>zVS10 Q X T+
     ‖zAC1 X
       ((moebius-zAC T moebius)*
         zVS T) χ‖) (fun q χ hχ=>by
     by_cases hq:1 < q.val+1
     · rw [if_pos hq]
       exact zPV1 hq (by omega) hχ X T
     · rw [if_neg hq]
       exact add_nonneg (zVS11 _ _ _) (norm_nonneg _))
 rw [zPC12] at h
 exact h.trans (add_le_add (zPC15 _ (zVS11 _ _ _))
   (zVT5 Q X T k hk))
lemma zPN {q:ℕ} (hq:1 < q) {χ:zDC q}
   (hχ:χ.IsPrimitive):χ≠1:=by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
 omega
lemma zPC17 {q:ℕ} (X:ℕ) (χ:zDC q):
   zPC (X:ℝ) χ=zAC1 X mangoldt χ:=by
 have he:IocF 0 X=IccF 1 X:=by ext n; simp; omega
 simp only [zPC,zAC1,floor_natCast,he,mul_comm]
lemma zPE2 (X:ℕ) {q:ℕ} (hq:1 < q):
   zPE (X:ℝ) q=
     ∑ χ∈(univF:Finset (zDC q)).filter DirichletCharacter.IsPrimitive,
       ‖zAC1 X mangoldt χ‖:=by
 apply sum_congr rfl
 intro χ hχ
 rw [zPC1,if_neg (zPN hq (mem_filter.mp hχ).2),
   sub_zero,zPC17]
lemma zSI2 {A:Type*} [AddCommMonoid A] (F:ℕ→A) (Q:ℕ):
   (∑ d∈ IccF 1 Q,F d)=∑ q:Fin Q,F (q.val+1):=by
 classical
 apply Finset.sum_bij (fun d hd=>(⟨d-1,by have h:=memIccF.mp hd; omega⟩:Fin Q))
 · intro d hd
   exact mem_univF _
 · intro a ha b hb he
   have hh:=congrArg Fin.val he
   have h1:=memIccF.mp ha
   have h2:=memIccF.mp hb
   dsimp at hh
   omega
 · intro q _
   refine ⟨q.val+1,memIccF.mpr ⟨by omega,by omega⟩,?_⟩
   apply Fin.ext
   simp
 · intro d hd
   have h:=memIccF.mp hd
   simp only [show d-1+1=d by omega]
lemma zCI (Q X T k R:ℕ) (hR:1≤ R)
   (hk:X+1≤2^k):
   (R:ℝ)*(∑ d∈ IocF R Q,zPE (X:ℝ) d/(d.totient:ℝ)) ≤
     (Q:ℝ)^2*zVS10 Q X T+
       (k:ℝ)*((k:ℝ)+1)*zVB Q X T*lnR (X+1:ℕ):=by
 have hf:(IccF 1 Q).filter (fun d=>R < d)=IocF R Q:=by
   ext d
   simp only [mem_filter,memIccF,memIocF]
   omega
 have he:(∑ d∈ IocF R Q,zPE (X:ℝ) d/(d.totient:ℝ))=
     ∑ q:Fin Q,if R < q.val+1 then zPE (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:=by
   rw [←hf,sum_filter,zSI2]
 rw [he,mul_sum]
 apply le_trans (b:=zPC8 Q (fun q χ=>if 1 < q.val+1 then
   ‖zAC1 X mangoldt χ‖ else 0))
 · apply sum_le_sum
   intro q _
   by_cases hq:R < q.val+1
   · have hq1:1 < q.val+1:=by omega
     simp only [if_pos hq,if_pos hq1]
     rw [←zPE2 X hq1]
     calc
       _≤((q.val+1:ℕ):ℝ)*(zPE (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)):=
         mulR_le (by exact_mod_cast hq.le)
           (div_nonneg (zPE1 _ _) (cast_nonneg _))
       _=_:=by ring
   · simp only [if_neg hq,mul_zero]
     apply mul_nonneg (by positivity)
     apply sum_nonneg
     intro χ _
     split_ifs <;> positivity
 · exact zFV Q X T k hk
lemma zVS12 {Q P:ℕ} (hQP:Q≤ P) (X T:ℕ):
   zVS10 Q X T≤ zVS10 P X T:=by
 have hK:sqrtR Q*(1+lnR Q)≤ sqrtR P*(1+lnR P):=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hQP))
     (add_le_add le_rfl (zLN hQP))
     (by have h:=zLN1 Q; positivity) (sqrt_nonneg _)
 unfold zVS10
 exact add_le_add (add_le_add le_rfl
   (mulL_le (mulL_le hK
     (mul_nonneg (by norm_num) (zLN1 _))) (cast_nonneg _)))
   (mulL_le hK (mul_nonneg (cast_nonneg _) (zLN1 _)))
def zCH (Q:ℕ):ℝ:=1+lnR (Q^2:ℕ)
lemma zCH1 (Q:ℕ):0 < zCH Q:=by
 unfold zCH
 have h:=zLN1 (Q^2)
 linarith
lemma zCH2 {q Q:ℕ} (hqQ:q≤ Q):
   (harmonic (q^2):ℝ)≤ zCH Q:=by
 exact (harmonic_le_one_add_log _).trans
   (add_le_add le_rfl (zLN (Nat.pow_le_pow_left hqQ 2)))
def zHC (Q X T R k:ℕ):ℝ:=
 2*(Q:ℝ)*zVS10 Q X T+
   ((k:ℝ)*((k:ℝ)+1)*lnR (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*sqrtR (zCH Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*zCH Q*sqrtR X)
lemma zHC1 (Q X T R k:ℕ):
   0≤ zHC Q X T R k:=by
 have hs:=zVS11 Q X T
 have hh:=(zCH1 Q).le
 have hl:=zLN1 (X+1)
 unfold zHC
 positivity
lemma zVB2 (Q X T D:ℕ) (hD:1≤ D) (hQ:2*D≤ Q):
   zVB (2*D) X T≤(D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*sqrtR (zCH Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*zCH Q*sqrtR X):=by
 let H:=zCH Q
 have hH:0≤ H:= (zCH1 Q).le
 have hDr:0 < (D:ℝ):=by exact_mod_cast (show 0 < D by omega)
 have hQr:2*(D:ℝ)≤ Q:=by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)≤((2*D:ℕ):ℝ)^2*H:=
   mulL_le (zCH2 hQ) (sq_nonneg _)
 have hs:sqrtR (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
     ((2*D:ℕ):ℝ)*sqrtR H:=by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (cast_nonneg _)]
 have htail:(((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X) ≤
     (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):=by
   calc
     _=(2*(D:ℝ))*(4*(D:ℝ)*H*sqrtR X):=by push_cast; ring
     _≤(Q:ℝ)*(4*(D:ℝ)*H*sqrtR X):=
       mulR_le hQr (by positivity)
     _=_:=by ring
 unfold zVB
 calc
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X)):=
     add_le_add (add_le_add le_rfl (mulR_le hs (by positivity)))
       (mulR_le hz (by positivity))
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):=add_le_add le_rfl htail
   _=_:=by
     push_cast
     field_simp
     ring
lemma zCD1 (Q X T k D:ℕ) (hD:1≤ D)
   (hQ:2*D≤ Q) (hk:X+1≤2^k):
   (∑ d∈ IocF D (2*D),zPE (X:ℝ) d/(d.totient:ℝ)) ≤
     zHC Q X T D k:=by
 have hDr:0 < (D:ℝ):=by exact_mod_cast (show 0 < D by omega)
 have hdq:((2*D:ℕ):ℝ)≤ Q:=by exact_mod_cast hQ
 have hsq:(((2*D:ℕ):ℝ)^2)≤((2*D:ℕ):ℝ)*(Q:ℝ):=by nlinarith [show (0:ℝ)≤((2*D:ℕ):ℝ) from cast_nonneg _]
 have hshort:(((2*D:ℕ):ℝ)^2)*zVS10 (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*zVS10 Q X T):=by
   calc
     _≤(((2*D:ℕ):ℝ)^2)*zVS10 Q X T:=
       mulL_le (zVS12 hQ X T) (sq_nonneg _)
     _≤(((2*D:ℕ):ℝ)*(Q:ℝ))*zVS10 Q X T:=
       mulR_le hsq (zVS11 _ _ _)
     _=_:=by push_cast; ring
 have hbilin:=zVB2 Q X T D hD hQ
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*lnR (X+1:ℕ):=by
   have h:=zLN1 (X+1)
   positivity
 have h:=(zCI (2*D) X T k D hD hk).trans
   (add_le_add hshort (by
     convert mulL_le hbilin hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ hDr).mp
 convert h using 1
 unfold zHC
 ring
lemma zHC2 (Q X T k:ℕ) {R D:ℕ}
   (hR:1≤ R) (hRD:R≤ D):
   zHC Q X T D k≤ zHC Q X T R k:=by
 have hdiv:4*(X:ℝ)/(D:ℝ)≤4*(X:ℝ)/(R:ℝ):=
   divLeft_le (by positivity) (by exact_mod_cast (show 0 < R by omega))
     (by exact_mod_cast hRD)
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*lnR (X+1:ℕ):=by
   have h:=zLN1 (X+1)
   positivity
 unfold zHC
 exact add_le_add le_rfl (mulL_le
   (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
lemma zSI3 {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ):
   (∑ d∈ IocF (2^r) (2^(r+n)),F d)=
     ∑ j∈ rangeF n,∑ d∈ IocF (2^(r+j)) (2^(r+j+1)),F d:=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [sum_range_succ,←ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r≤2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n)≤2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
lemma zHC3 (X T k r n:ℕ) (hk:X+1≤2^k):
   (∑ d∈ IocF (2^r) (2^(r+n)),zPE (X:ℝ) d/(d.totient:ℝ)) ≤
     (n:ℝ)*zHC (2^(r+n)) X T (2^r) k:=by
 rw [zSI3]
 calc
   _≤∑ _j∈ rangeF n,zHC (2^(r+n)) X T (2^r) k:=by
     apply sum_le_sum
     intro j hj
     have hjn:=mem_rangeF.mp hj
     have hD:1≤2^(r+j):=one_le_pow₀ (by omega)
     have hpow:2^(r+j+1)=2*2^(r+j):=by rw [pow_succ]; omega
     rw [hpow]
     apply (zCD1 (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact zHC2 _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←hpow]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _=_:=by simp
lemma zEE4 (X T k r n:ℕ) (hk:X+1≤2^k):
   (∑ q∈ IccF 1 (2^(r+n)),(zEE (X:ℝ) q:ℝ)) ≤
     ((∑ d∈ IccF 1 (2^r),zPE (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*zHC (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*lnR (2^(r+n):ℕ):=by
 have hR:2^r≤2^(r+n):=pow_le_pow_right₀ (by omega) (by omega)
 have hRpos:1≤2^r:=one_le_pow₀ (by omega)
 have he:IccF 1 (2^(r+n))=IccF 1 (2^r)∪IocF (2^r) (2^(r+n)):=by
   ext d
   simp only [memIccF,mem_unionF,memIocF]
   omega
 have hd:Disjoint (IccF 1 (2^r)) (IocF (2^r) (2^(r+n))):=by
   apply disjoint_leftF.mpr
   intro d h1 h2
   have h1':=memIccF.mp h1
   have h2':=memIocF.mp h2
   omega
 have h:=zEE3 (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,sum_union hd]
 exact add_le_add (mulR_le
   (add_le_add le_rfl (zHC3 X T k r n hk)) (sq_nonneg _)) le_rfl
lemma zEE5 (X T k r n Q:ℕ)
   (hk:X+1≤2^k) (hQ:Q≤2^(r+n)):
   (∑ q∈ IccF 1 Q,(zEE (X:ℝ) q:ℝ)) ≤
     ((∑ d∈ IccF 1 (2^r),zPE (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*zHC (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*lnR (2^(r+n):ℕ):=by
 apply le_trans ?_ (zEE4 X T k r n hk)
 apply sum_le_sum_of_subset_of_nonneg
 · intro q hq
   have h:=memIccF.mp hq
   exact memIccF.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact NNReal.coe_nonneg _
lemma zEE6 (x:ℝ) (q:ℕ):
   (zEE x q:ℝ)≤(zEE (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by
 have hb:0≤(zEE (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by positivity
 change (zEE x q:ℝ) ≤
   ((⟨(zEE (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · apply NNReal.coe_le_coe.mp
   calc
     _ ≤ |zRP mangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:=abs_sub_le _ _ _
     _≤_:=by
       apply add_le_add (zEC ⌊x⌋₊ (mem_rangeF.mp hc) hcop)
       rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ)≤ q.totient from cast_nonneg _),abs_sub_comm]
 · exact bot_le
lemma zSE (x:ℝ) (Q:ℕ):
   (∑ q∈ IccF 1 Q,(zEE x q:ℝ)) ≤
     (∑ q∈ IccF 1 Q,(zEE (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:=by
 apply (sum_le_sum (fun q _ => zEE6 x q)).trans
 rw [sum_add_distrib]
 apply add_le_add le_rfl
 calc
   _ = |x-(⌊x⌋₊:ℝ)| *(∑ q∈ IccF 1 Q,(1:ℝ)/(q.totient:ℝ)):=by
     rw [mul_sum]
     apply sum_congr rfl
     intro q _
     ring
   _≤_:=mulL_le (zSP Q) (abs_nonneg _)
lemma zSE1 (hx:0≤ x) (Q:ℕ):
   (∑ q∈ IccF 1 Q,(zEE x q:ℝ)) ≤
     (∑ q∈ IccF 1 Q,(zEE (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:=by
 apply (zSE x Q).trans
 apply add_le_add le_rfl
 have h1:=sub_nonneg.mpr (floor_le hx)
 have h2:|x-(⌊x⌋₊:ℝ)|≤1:=by
   rw [abs_of_nonneg h1]
   have h:=lt_floor_add_one x
   linarith
 simpa only [one_mul] using mulR_le h2 (sq_nonneg (harmonic Q:ℝ))
open Filter Topology
def zSW:Prop:=
 ∀ A B:ℝ,0 < A → 0 < B → ∃ M:ℝ,0 < M ∧ ∃ x₀:ℝ,1 < x₀ ∧
   ∀ x:ℝ,x₀≤ x → ∀ d:ℕ,0 < d → (d:ℝ)≤(lnR x)^B →
     ∀ χ:zDC d,χ.IsPrimitive →
       ‖zPC1 x χ‖≤ M*x*(lnR x)^(-A)
lemma zPE3 (hM:0≤ M) {d:ℕ} (hd:0 < d)
   (h:∀ χ:zDC d,χ.IsPrimitive → ‖zPC1 x χ‖≤ M):
   zPE x d/(d.totient:ℝ)≤ M:=by
 classical
 let:NeZero d:= ⟨by omega⟩
 have hphi:0 < (d.totient:ℝ):=by exact_mod_cast totient_pos.mpr hd
 have hcard:Fintype.card (zDC d)=d.totient:=by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ hphi).mpr
 calc
   _≤∑ _χ∈(univF:Finset (zDC d)).filter
       DirichletCharacter.IsPrimitive,M:=by
     exact sum_le_sum (fun χ hχ => h χ (mem_filter.mp hχ).2)
   _≤∑ _χ:zDC d,M:=
     sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hM)
   _=_:=by simp [hcard,mul_comm]
lemma zSC1 (hM:0≤ M) (R:ℕ)
   (h:∀ d:ℕ,0 < d → d≤ R → ∀ χ:zDC d,
     χ.IsPrimitive → ‖zPC1 x χ‖≤ M):
   (∑ d∈ IccF 1 R,zPE x d/(d.totient:ℝ))≤(R:ℝ)*M:=by
 calc
   _≤∑ _d∈ IccF 1 R,M:=by
     apply sum_le_sum
     intro d hd
     obtain ⟨hd0,hdR⟩:=memIccF.mp hd
     exact zPE3 hM (by omega) (h d (by omega) hdR)
   _=_:=by simp
def zDE (x:ℝ):ℕ:=Nat.log 2 ⌊x⌋₊+1
lemma zDE1:Monotone zDE:=by
 intro x y hxy
 exact add_le_add_rightN (Nat.log_mono_right (floor_mono hxy)) 1
lemma zDU (hx:1≤ x):
   x < ((2^(zDE x):ℕ):ℝ)∧((2^(zDE x):ℕ):ℝ)≤2*x:=by
 have hf:=Nat.floor_pos.mpr hx
 have hlo:=Nat.lt_pow_succ_log_self (by norm_num:1 < 2) ⌊x⌋₊
 have hup:=Nat.pow_log_le_self 2 (by omega:⌊x⌋₊≠0)
 constructor
 · apply (lt_floor_add_one x).trans_le
   exact_mod_cast hlo
 · unfold zDE
   rw [pow_succ]
   push_cast
   have hh:=
     (by exact_mod_cast hup:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
       (floor_le (by linarith))
   push_cast at hh
   nlinarith
lemma zLA (hX:2≤ X):
   lnR (X+1:ℕ)≤2*lnR (X:ℝ):=by
 have hx:(2:ℝ)≤ X:=by exact_mod_cast hX
 calc
   _≤ lnR ((X:ℝ)^2):=log_le_log (by positivity) (by push_cast; nlinarith)
   _=_:=by rw [log_powR]; ring
lemma zVB3 (hX:2≤ X) (hL:1≤ lnR (X:ℝ)):
   X+1≤2^(zDE (X+1:ℕ)) ∧
     (zDE (X+1:ℕ):ℝ)≤6*lnR (X:ℝ):=by
 constructor
 · exact_mod_cast (zDU (show (1:ℝ)≤(X+1:ℕ) by exact_mod_cast (by omega:1≤ X+1))).1.le
 · rw [zDE,floor_natCast]
   push_cast
   have hn:=Real.natLog_le_logb (X+1) 2
   have hl2:(1:ℝ)/2≤ lnR 2:=by linarith [Real.log_two_gt_d9]
   have hd:lnR (X+1:ℕ)/lnR 2≤4*lnR (X:ℝ):=by
     apply (div_le_iff₀ (log_posR (by norm_num:(1:ℝ)<2))).mpr
     have h:=zLA hX
     nlinarith
   norm_num only [Real.logb,Nat.cast_ofNat] at hn
   linarith
lemma zVS13 {Q X T:ℕ} (hX:2≤ X)
   (hL:1≤ lnR (X:ℝ)) (hQX:Q≤ X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ)):
   zVS10 Q X T≤32*(X:ℝ)^(3/8:ℝ)*(lnR (X:ℝ))^2:=by
 let x:ℝ:=X
 let L:ℝ:=lnR x
 have hx1:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤ X)
 have hx:0 < x:=lt_of_lt_of_le zero_lt_one hx1
 have hL0:0≤ L:=by dsimp [L,x]; linarith
 have htX:(T:ℝ)≤ x:=hT.trans (by
   simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx1
     (by norm_num:(1/16:ℝ)≤1))
 have htL:lnR (T:ℝ)≤ L:=zLN (by change (T:ℝ)≤(X:ℝ) at htX; exact_mod_cast htX)
 have hqL:lnR (Q:ℝ)≤ L:=zLN hQX
 have hxxL:lnR (X+1:ℕ)≤2*L:=zLA hX
 have hqroot:sqrtR Q≤2*x^(1/4:ℝ):=by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [Real.sqrt_mul (by norm_num:(0:ℝ)≤4),sqrt_eq_rpow,
     sqrt_eq_rpow,←rpow_mul hx.le]
   norm_num
 have hK:sqrtR Q*(1+lnR Q)≤4*x^(1/4:ℝ)*L:=by
   calc
     _≤(2*x^(1/4:ℝ))*(2*L):=mul_le_mul hqroot (by dsimp [L,x] at *; linarith)
       (by have hh:=zLN1 Q; linarith) (by positivity)
     _=_:=by ring
 have ht2:((T*T:ℕ):ℝ)≤ x^(1/8:ℝ):=by
   calc
     _=(T:ℝ)^2:=by push_cast; ring
     _≤(x^(1/16:ℝ))^2:=pow_le_pow_left₀ (cast_nonneg T) hT 2
     _=_:=by rw [←rpow_natCast,←rpow_mul hx.le]; norm_num
 have httL:lnR (T*T:ℕ)≤2*L:=by
   calc
     _=2*lnR (T:ℝ):=by rw [cast_mul,←pow_two,log_powR]; norm_num
     _≤_:=by linarith
 have he1:x^(1/16:ℝ)≤ x^(3/8:ℝ):=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have he2:x^(5/16:ℝ)≤ x^(3/8:ℝ):=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have h1:(T:ℝ)*lnR T≤ x^(3/8:ℝ)*L^2:=by
   calc
     _≤ x^(3/8:ℝ)*L:=mul_le_mul (hT.trans he1) htL (zLN1 _) (by positivity)
     _≤_:=mulL_le (by dsimp [L,x] at *; nlinarith) (by positivity)
 have h2:(T:ℝ)*(2*lnR (X+1:ℕ)*(sqrtR Q*(1+lnR Q))) ≤
     16*x^(3/8:ℝ)*L^2:=by
   calc
     _≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):=by gcongr
     _=16*x^(5/16:ℝ)*L^2:=by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,rpow_add hx]; ring
     _≤_:=by gcongr
 have h3:(((T*T:ℕ):ℝ)*lnR (T*T:ℕ))*(sqrtR Q*(1+lnR Q)) ≤
     8*x^(3/8:ℝ)*L^2:=by
   calc
     _≤(x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):=by gcongr
     _=_:=by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,rpow_add hx]; ring
 unfold zVS10
 dsimp only
 change _≤32*x^(3/8:ℝ)*L^2
 nlinarith [mul_nonneg (rpow_nonneg hx.le (3/8:ℝ)) (sq_nonneg L)]
lemma zCH3 (hQ:Q≤ X)
   (hL:1≤ lnR (X:ℝ)):
   zCH Q≤3*lnR (X:ℝ):=by
 unfold zCH
 rw [cast_pow,log_powR]
 have h:=zLN hQ
 norm_num only [Nat.cast_ofNat]
 linarith
lemma zSC2 (hQ:Q≤ X)
   (hL:1≤ lnR (X:ℝ)):
   sqrtR (zCH Q)≤2*lnR (X:ℝ):=by
 apply (sqrt_le_sqrt (zCH3 hQ hL)).trans
 apply (Real.sqrt_le_left (by linarith)).mpr
 nlinarith
lemma zRA2 {x L a b c:ℝ} (hx:0 < x) (hL:0 < L)
   (h:L^a≤ x^b):x^(1-b)*L^c≤ x*L^(c-a):=by
 calc
   _=(x^(1-b)*L^(c-a))*L^a:=by rw [mul_assoc,←rpow_add hL,sub_add_cancel]
   _≤(x^(1-b)*L^(c-a))*x^b:=
     mulL_le h (by positivity)
   _=_:=by rw [mul_right_comm,←rpow_add hx,sub_add_cancel,rpow_one]
lemma zRA3 {x L a b a' b' c:ℝ} (hx:1≤ x) (hL:1≤ L) (h:L^a≤ x^b) (ha:a'≤ a) (hb:b≤ b'):
   x^(1-b')*L^c≤ x*L^(c-a'):=
 zRA2 (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((rpow_le_rpow_of_exponent_le hL ha).trans
     (h.trans (rpow_le_rpow_of_exponent_le hx hb)))
lemma zEL (a:ℝ) {s:ℝ} (hs:0 < s):
   ∀ᶠ x:ℝ in atTop,(lnR x)^a≤ x^s:=by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR,abs_of_nonneg (rpow_nonneg (log_nonnegR hx) _),
   abs_of_nonneg (rpow_nonneg (by linarith:0≤ x) _),one_mul] using h
lemma zHC4 {Q X T R k:ℕ} {A:ℝ} (hA:0 < A) (hX:2≤ X) (hL:1≤ lnR (X:ℝ)) (hQX:Q≤ X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10))
   (hR:(lnR (X:ℝ))^(A+10)≤(R:ℝ))
   (hk:(k:ℝ)≤6*lnR (X:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ))
   (hTroot:(X:ℝ)^(1/32:ℝ)≤ sqrtR (T+1:ℕ))
   (hpower:(lnR (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)):
   zHC Q X T R k ≤
     8000*(X:ℝ)*(lnR (X:ℝ))^(-A-3):=by
 let x:ℝ:=X
 let L:ℝ:=lnR x
 have hx1:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤ X)
 have hx:0 < x:=lt_of_lt_of_le zero_lt_one hx1
 have hL1:1≤ L:=hL
 have hL0:0 < L:=lt_of_lt_of_le zero_lt_one hL1
 have hneg:L^(-A-10)≤1:=by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10≤0 by linarith)
 have hQweak:(Q:ℝ)≤4*x^(1/2:ℝ):=by
   apply hQ.trans
   exact (mulL_le hneg (by positivity)).trans_eq (mul_one _)
 have hsnonneg:=zVS11 Q X T
 have hHnonneg:= (zCH1 Q).le
 have hshort:=zVS13 hX hL hQX hQweak hT
 have hshortAbs:x^(7/8:ℝ)*L^2≤ x*L^(-A-3):=by
   convert zRA3 (c:=2) hx1 hL1 hpower
     (show A+5≤ A+10 by linarith) (show (1/32:ℝ)≤1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hshortTotal:2*(Q:ℝ)*zVS10 Q X T≤256*x*L^(-A-3):=by
   calc
     _≤2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):=by gcongr
     _=256*(x^(7/8:ℝ)*L^2):=by rw [show (7/8:ℝ)=1/2+3/8 by norm_num,rpow_add hx]; ring
     _≤_:=by nlinarith [hshortAbs]
 have hcoef:(k:ℝ)*((k:ℝ)+1)*lnR (X+1:ℕ)≤84*L^3:=by
   calc
     _≤(6*L)*(7*L)*(2*L):=by
       gcongr
       · dsimp [L,x] at *; linarith
       · exact zLA hX
     _=_:=by ring
 have hRpos:0 < (R:ℝ):= (rpow_pos_of_pos hL0 _).trans_le hR
 have hb1:4*x/(R:ℝ)≤4*x*L^(-A-6):=by
   calc
     _≤4*x/L^(A+10):=divLeft_le (by positivity)
       (rpow_pos_of_pos hL0 _) hR
     _=4*x*L^(-A-10):=by rw [show -A-10=-(A+10) by ring,rpow_neg hL0.le,div_eq_mul_inv]
     _≤_:=mulL_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have habs2:x^(31/32:ℝ)*L≤ x*L^(-A-6):=by
   convert zRA3 (c:=1) hx1 hL1 hpower
     (show A+7≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hb2:16*sqrtR (zCH Q)*x/sqrtR (T+1:ℕ) ≤
     32*x*L^(-A-6):=by
   calc
     _≤16*(2*L)*x/x^(1/32:ℝ):=by
       apply div_le_div₀ (by positivity) ?_ (rpow_pos_of_pos hx _) hTroot
       gcongr
       exact zSC2 hQX hL
     _=32*(x^(31/32:ℝ)*L):=by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _≤_:=by nlinarith [habs2]
 have hb3:4*(Q:ℝ)*zCH Q*sqrtR X≤48*x*L^(-A-6):=by
   calc
     _≤4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):=by
       rw [sqrt_eq_rpow]
       gcongr
       exact zCH3 hQX hL
     _=48*x*L^(-A-9):=by
       rw [show -A-9=(-A-10)+1 by ring,rpow_add hL0,rpow_one]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:=by rw [←rpow_add hx]; norm_num
       calc
         _=48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):=by ring
         _=_:=by rw [hh]
     _≤_:=mulL_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have hbracket:=add_le_add (add_le_add hb1 hb2) hb3
 have hlarge:((k:ℝ)*((k:ℝ)+1)*lnR (X+1:ℕ))*
     (4*x/(R:ℝ)+16*sqrtR (zCH Q)*x/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*zCH Q*sqrtR X)≤7056*x*L^(-A-3):=by
   calc
     _≤(84*L^3)*(84*x*L^(-A-6)):=by
       apply mul_le_mul hcoef (by linarith [hbracket]) (by positivity) (by positivity)
     _=_:=by
       rw [show -A-3=(-A-6)+3 by ring,rpow_add hL0]
       norm_num
       ring
 unfold zHC
 change _≤8000*x*L^(-A-3)
 nlinarith [mul_pos hx (rpow_pos_of_pos hL0 (-A-3))]
open Filter Topology
lemma zEV (hA:0 < A) {X:ℕ}
   (hX:16≤ X) (hL:2≤ lnR (X:ℝ))
   (hpower:(lnR (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)):
   ∃ T k r n:ℕ,
     X+1≤2^k ∧
     2*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10)≤((2^(r+n):ℕ):ℝ) ∧
     2^(r+n)≤ X ∧
     ((2^(r+n):ℕ):ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10) ∧
     (lnR (X:ℝ))^(A+10)≤((2^r:ℕ):ℝ) ∧
     ((2^r:ℕ):ℝ)≤2*(lnR (X:ℝ))^(A+10) ∧
     (n:ℝ)≤6*lnR (X:ℝ) ∧
     (k:ℝ)≤6*lnR (X:ℝ) ∧
     (T:ℝ)≤(X:ℝ)^(1/16:ℝ) ∧
     (X:ℝ)^(1/32:ℝ)≤ sqrtR (T+1:ℕ):=by
 let x:ℝ:=X
 let L:ℝ:=lnR x
 let B:ℝ:=A+10
 let y:ℝ:=2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:= ⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:=zDE (X+1:ℕ)
 let r:ℕ:=zDE (L^B)
 let m:ℕ:=zDE y
 have hx16:(16:ℝ)≤ x:=by dsimp [x]; exact_mod_cast hX
 have hx1:1≤ x:=by linarith
 have hx:0 < x:=by linarith
 have hL1:1≤ L:=by dsimp [L,x]; linarith
 have hL0:0 < L:=by linarith
 have hB:0 < B:=by dsimp [B]; linarith
 have hLB:1≤ L^B:=one_le_rpow hL1 hB.le
 have hneg:L^(-B)≤1:=by simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1 (neg_nonpos.mpr hB.le)
 have hLL:L^B*L^B≤ x^(1/2:ℝ):=by
   calc
     _≤ x^(1/32:ℝ)*x^(1/32:ℝ):=mul_le_mul hpower hpower (by positivity) (by positivity)
     _=x^(1/16:ℝ):=by rw [←rpow_add hx]; norm_num
     _≤_:=rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have heB:-B = -A-10:=by dsimp [B]; ring
 have hyeq:y=2*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10):=by simp only [y,heB,L,x]
 have hLy:L^B≤ y:=by
   have he:L^B*L^(-B)=1:=by rw [←rpow_add hL0]; simp
   calc
     _=(L^B*L^B)*L^(-B):=by rw [mul_assoc,he,mul_one]
     _≤ x^(1/2:ℝ)*L^(-B):=mulR_le hLL (by positivity)
     _≤ y:=by dsimp [y]; nlinarith [mul_nonneg (rpow_nonneg hx.le (1/2:ℝ)) (rpow_nonneg hL0.le (-B))]
 have hy1:1≤ y:=hLB.trans hLy
 have hry:r≤ m:=zDE1 hLy
 have hrbounds:=zDU hLB
 have hmbounds:=zDU hy1
 have hsqrt:4*x^(1/2:ℝ)≤ x:=by
   rw [←sqrt_eq_rpow]
   have hs:sqrtR x≤ x/4:=by
     apply (Real.sqrt_le_left (by positivity)).mpr
     nlinarith
   linarith
 have hymX:2*y≤ x:=by
   calc
     _=4*x^(1/2:ℝ)*L^(-B):=by dsimp [y]; ring
     _≤4*x^(1/2:ℝ):= (mulL_le hneg (by positivity)).trans_eq (mul_one _)
     _≤_:=hsqrt
 have hmX:2^m≤ X:=by
   have hh:((2^m:ℕ):ℝ)≤(X:ℝ):=hmbounds.2.trans hymX
   exact_mod_cast hh
 have hymk:y≤(X+1:ℕ):=by
   push_cast
   linarith
 have hmk:m≤ k:=zDE1 hymk
 have hkbounds:=zVB3 (show 2≤ X by omega) (show 1≤ lnR (X:ℝ) by linarith)
 have hrnm:r+(m-r)=m:=Nat.add_sub_of_le hry
 refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_,?_,hkbounds.2,?_,?_⟩
 · rw [hrnm,←hyeq]
   exact hmbounds.1.le
 · simpa only [hrnm] using hmX
 · rw [hrnm]
   calc
     _≤2*y:=hmbounds.2
     _=_:=by rw [hyeq]; ring
 · exact hrbounds.1.le
 · exact hrbounds.2
 · exact (by exact_mod_cast (sub_leN m r).trans hmk:((m-r:ℕ):ℝ)≤ k).trans hkbounds.2
 · exact floor_le (rpow_nonneg hx.le _)
 · have ht:= (lt_floor_add_one (x^(1/16:ℝ))).le
   have hh:=sqrt_le_sqrt ht
   rw [sqrt_eq_rpow,←rpow_mul hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,cast_one] using hh
lemma zEE7 (hA:0 < A) (hM:0≤ M)
   {X Q:ℕ} (hX:16≤ X) (hL:2≤ lnR (X:ℝ))
   (hpower:(lnR (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10))
   (hsmall:∀ d:ℕ,0 < d → (d:ℝ)≤(lnR (X:ℝ))^(A+11) →
     ∀ χ:zDC d,χ.IsPrimitive →
       ‖zPC1 (X:ℝ) χ‖≤ M*(X:ℝ)*(lnR (X:ℝ))^(-2*A-14)):
   (∑ q∈ IccF 1 Q,(zEE (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(lnR (X:ℝ))^(-A):=by
 obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩:=
   zEV hA hX hL hpower
 let P:ℕ:=2^(r+n)
 let R:ℕ:=2^r
 let x:ℝ:=X
 let L:ℝ:=lnR x
 have hx1:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤ X)
 have hx:=lt_of_lt_of_le zero_lt_one hx1
 have hL1:1≤ L:=by dsimp [L,x]; linarith
 have hL0:=lt_of_lt_of_le zero_lt_one hL1
 have hQP:Q≤ P:=by
   exact_mod_cast hQ.trans hcover
 have hH:=zHL hPX hL1
 have hH2:(harmonic P:ℝ)^2≤4*L^2:=by nlinarith [zHR P]
 have hsmallR:(∑ d∈ IccF 1 R,zPE x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):=by
   apply zSC1 (by positivity)
   intro d hd hdR χ hχ
   apply hsmall d hd ?_ χ hχ
   calc
     (d:ℝ)≤ R:=by exact_mod_cast hdR
     _≤2*L^(A+10):=hRhi
     _≤ L*L^(A+10):=mulR_le hL (by positivity)
     _=_:=by rw [show A+11=1+(A+10) by ring,rpow_add hL0 1 (A+10),rpow_one]
 have hsmallTotal:(∑ d∈ IccF 1 R,zPE x d/(d.totient:ℝ)) *
     (harmonic P:ℝ)^2≤8*M*x*L^(-A):=by
   calc
     _≤(2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):=by
       apply mul_le_mul (hsmallR.trans (mulR_le hRhi (by positivity))) hH2
         (sq_nonneg _) (by positivity)
     _=8*M*x*L^(-A-2):=by
       conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
         rpow_add hL0,rpow_add hL0,Real.rpow_two]
       ring
     _≤_:=mulL_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have hhi:=zHC4 hA (show 2≤ X by omega) hL1 hPX
   hP hRlo hkL hT hTroot hpower
 have hhighTotal:((n:ℝ)*zHC P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):=by
   calc
     _≤((6*L)*(8000*x*L^(-A-3)))*(4*L^2):=by
       apply mul_le_mul (mul_le_mul hn hhi (zHC1 _ _ _ _ _) (by positivity))
         hH2 (sq_nonneg _) (by positivity)
     _=_:=by
       conv_rhs => rw [show -A=(-A-3)+1+2 by ring,rpow_add hL0,rpow_add hL0,
         rpow_one,Real.rpow_two]
       ring
 have hlog2:(Nat.log 2 X:ℝ)≤6*L:=by
   have hmono:Nat.log 2 X≤ zDE (X+1:ℕ):=by
     unfold zDE
     rw [floor_natCast]
     exact (Nat.log_mono_right (le_succN X)).trans (le_succN _)
   exact (by exact_mod_cast hmono:(Nat.log 2 X:ℝ)≤(zDE (X+1:ℕ):ℝ)).trans
     (zVB3 (show 2≤ X by omega) hL1).2
 have hlogP:=zLN hPX
 have hcost:(P:ℝ)*(Nat.log 2 X:ℝ)*lnR P≤24*x*L^(-A):=by
   calc
     _≤(4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:=by gcongr
     _=24*x^(1/2:ℝ)*L^(-A-8):=by
       rw [show -A-8=(-A-10)+1+1 by ring,rpow_add hL0,rpow_add hL0,rpow_one]
       ring
     _≤_:=by
       have hsx:x^(1/2:ℝ)≤ x:=by
         simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le hx1
           (by norm_num:(1/2:ℝ)≤1))
       apply mul_le_mul (mulL_le hsx (by norm_num:(0:ℝ)≤24))
         (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity) (by positivity)
 have hfinite:=zEE5 X T k r n Q hk hQP
 apply hfinite.trans
 rw [add_mul]
 nlinarith [hsmallTotal,hhighTotal,hcost]
lemma zEE8 (hA:0 < A) (hM:0≤ M)
   (hx:0≤ x) (hX:16 ≤ ⌊x⌋₊) (hL:2≤ lnR (⌊x⌋₊:ℝ))
   (hpower:(lnR (⌊x⌋₊:ℝ))^(A+10)≤(⌊x⌋₊:ℝ)^(1/32:ℝ))
   (hsmall:∀ d:ℕ,0 < d → (d:ℝ)≤(lnR (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:zDC d,χ.IsPrimitive →
       ‖zPC1 (⌊x⌋₊:ℝ) χ‖≤ M*(⌊x⌋₊:ℝ)*(lnR (⌊x⌋₊:ℝ))^(-2*A-14)):
   (∑ q∈ IccF 1 ⌊x^(1/2:ℝ)*(lnR x)^(-(A+10))⌋₊,(zEE x q:ℝ)) ≤
     ((8*M+192028)*(2:ℝ)^A)*x*(lnR x)^(-A):=by
 let X:ℕ:= ⌊x⌋₊
 let Q:ℕ:= ⌊x^(1/2:ℝ)*(lnR x)^(-(A+10))⌋₊
 let L:ℝ:=lnR (X:ℝ)
 have hX16:(16:ℝ)≤ X:=by
   exact_mod_cast hX
 have hX1:(1:ℝ)≤ X:=by linarith
 have hX0:(0:ℝ) < X:=by linarith
 have hfloor:=floor_le hx
 have hceil:=lt_floor_add_one x
 have hL1:1≤ L:=by dsimp [L,X]; linarith
 have hL0:0 < L:=by linarith
 have hloglo:=log_le_log hX0 hfloor
 have hlogx0:=hL0.trans_le hloglo
 have hloghi:lnR x≤2*L:=
   calc
     _≤ lnR (X+1:ℕ):=log_le_log (hX0.trans_le hfloor) (by push_cast; linarith)
     _≤_:=zLA (by omega)
 have hroot:x^(1/2:ℝ)≤2*(X:ℝ)^(1/2:ℝ):=by
   rw [←sqrt_eq_rpow,←sqrt_eq_rpow]
   calc
     _≤ sqrtR (4*(X:ℝ)):=sqrt_le_sqrt (by linarith)
     _=_:=by rw [Real.sqrt_mul (by norm_num:(0:ℝ)≤4)]; norm_num
 have hQ:(Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):=by
   calc
     _≤ x^(1/2:ℝ)*(lnR x)^(-(A+10)):=floor_le (by positivity)
     _≤(2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):=mul_le_mul hroot
       (rpow_le_rpow_of_nonpos hL0 hloglo (by linarith)) (by positivity) (by positivity)
     _=_:=by congr 1; congr 1; ring
 have hneg:L^(-A-10)≤1:=by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10≤0 by linarith)
 have hQX:Q≤ X:=by
   have hrootsmall:2*(X:ℝ)^(1/2:ℝ)≤ X:=by
     rw [←sqrt_eq_rpow]
     have hs:sqrtR (X:ℝ)≤(X:ℝ)/2:=by
       apply (Real.sqrt_le_left (by positivity)).mpr
       nlinarith
     linarith
   have hh₁:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10)≤2*(X:ℝ)^(1/2:ℝ):=by
     simpa only [mul_one] using mulL_le hneg
       (by positivity:0≤2*(X:ℝ)^(1/2:ℝ))
   have hh:=hQ.trans (hh₁.trans hrootsmall)
   exact_mod_cast hh
 have hnat:=zEE7 hA hM hX hL hpower hQ hsmall
 have hH:=zHL hQX hL1
 have habs:L^2≤(X:ℝ)*L^(-A):=by
   convert zRA3 (c:=2) hX1 hL1 hpower
     (show A+2≤ A+10 by linarith) (show (1/32:ℝ)≤1 by norm_num) using 1 <;> norm_num
 have htotal:(∑ q∈ IccF 1 Q,(zEE x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):=by
   have hh:=zSE1 hx Q
   have hH2:(harmonic Q:ℝ)^2≤4*L^2:=by nlinarith [zHR Q]
   nlinarith [hnat,hh,habs,hH2]
 have hlogscale:L^(-A)≤(2:ℝ)^A*(lnR x)^(-A):=by
   calc
     _≤(lnR x/2)^(-A):=rpow_le_rpow_of_nonpos (by linarith)
       (by linarith) (by linarith)
     _=_:=by
       rw [Real.div_rpow (by linarith:0≤ lnR x) (by norm_num:(0:ℝ)≤2),
         rpow_neg (by norm_num:(0:ℝ)≤2),div_inv_eq_mul]
       ring
 apply htotal.trans
 calc
   _≤(8*M+192028)*x*((2:ℝ)^A*(lnR x)^(-A)):=by gcongr
   _=_:=by ring
lemma zBV1 (hs:zSW):zBV:=by
 intro A hA
 obtain ⟨M,hM,x₀,hx₀,hSW⟩:=hs (2*A+14) (A+11) (by linarith) (by linarith)
 refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (fun x:ℝ => (⌊x⌋₊:ℝ)) atTop atTop:=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑ q∈ IccF 1 ⌊x^(1/2:ℝ)*(lnR x)^(-(A+10))⌋₊,(zEE x q:ℝ)) ≤
       ((8*M+192028)*(2:ℝ)^A)*x*(lnR x)^(-A):=by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (zEL (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL hxsw hp
   apply zEE8 hA hM.le hx hX hL hp
   intro d hd hdL χ hχ
   convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:=eventually_atTop.mp he
 refine ⟨max z 2,by linarith [le_max_right z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex Filter Topology
def zPR (χ:zDC q):ℂ → ℂ:=
 if χ=1 then LFunctionTrivChar₁ q else χ.LFunction
def zPL1 (χ:zDC q) (s:ℂ):ℂ:=
 -deriv (zPR χ) s/zPR χ s
lemma zPR1 (χ:zDC q):Differentiable ℂ (zPR χ):=by
 unfold zPR
 split_ifs with hχ
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction hχ
lemma zPR2 (χ:zDC q) {s:ℂ} (hs:1≤ s.re):
   zPR χ s≠0:=by
 unfold zPR
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | hs1
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁,update_of_ne hs1]
     refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma zPL2 (χ:zDC q) {s:ℂ} (hs:zPR χ s≠0):
   AnalyticAt ℂ (zPL1 χ) s:=by
 have h:= (zPR1 χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma zPL3 (χ:zDC q) {s:ℂ} (hs:1 < s.re):
   zPL1 χ s =
     LSeries (fun n:ℕ => χ (n:ZMod q)*(mangoldt n:ℂ)) s -
       (if χ=1 then 1/(s-1) else 0):=by
 have hs1:s≠1:=by intro h; simp [h] at hs
 have hL:=DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (fun n:ℕ => χ (n:ZMod q)*(mangoldt n:ℂ)) s =
   -deriv (LSeries (fun n:ℕ => χ (n:ZMod q))) s /
     LSeries (fun n:ℕ => χ (n:ZMod q)) s at hL
 rw [hL,← DirichletCharacter.LFunction_eq_LSeries χ hs,
   ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases hχ:χ=1
 · subst χ
   have hn:=DirichletCharacter.LFunction_ne_zero_of_one_le_re
     (1:zDC q) (.inr hs1) hs.le
   simp [zPL1,zPR]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
     LFunctionTrivChar₁,update_of_ne hs1]
   field_simp
   ring
 · simp [zPL1,zPR,hχ]
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
def zDT (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ:=
 ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma zDT1 {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0≤ D)
   (hA:Measurable A) (hbound:∀ t,u < t → ‖A t‖≤ D) {s:ℂ} (hs:0 < s.re):
   IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):=by
 have hp:(-(s+1)).re < -1:=by simp [neg_re,add_re]; linarith
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul,norm_eq_absR,abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulR_le (hbound t ht) (norm_nonneg _)
lemma zDT2 {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0≤ D)
   (_hA:Measurable A) (hbound:∀ t,u < t → ‖A t‖≤ D) {s:ℂ} (hs:0 < s.re):
   ‖zDT A u s‖≤ D*u^(-s.re)/s.re:=by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu).const_mul D
 calc
   _ ≤ ∫ t in Ioi u,D*t^(-s.re-1):=by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp [neg_re,add_re,neg_add_rev]
     have he:-1+-s.re = -s.re-1:=by ring
     rw [he]
     exact mulR_le (hbound t ht) (rpow_nonneg (hu.trans ht).le _)
   _=_:=by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu]
     ring_nf
lemma zDT3 {A:ℝ → ℂ} {u:ℝ} (hu:0≤ u) (s:ℂ):
   zDT A u s=mellin ((Ioi u).indicator A) (-s):=by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u ∩ Ioi 0=Ioi u:=Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
 rw [he]
 unfold zDT
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma zDT4 {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0≤ D)
   (hA:Measurable A) (hbound:∀ t,u < t → ‖A t‖≤ D) {s:ℂ} (hs:0 < s.re):
   DifferentiableAt ℂ (zDT A u) s:=by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:=hA.indicator measurableSet_Ioi
 have hb:∀ t,‖B t‖≤ D:=by
   intro t
   by_cases ht:u < t
   · simpa [B,ht] using hbound t ht
   · simpa [B,ht] using hD
 have hloc:LocallyIntegrableOn B (Ioi 0):=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have htop:B =O[atTop] (fun t:ℝ => t^(-(0:ℝ))):=by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have hbot:B =O[𝓝[>] 0] (fun t:ℝ => t^(-(-s.re-1))):=by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:=mellin_differentiableAt_of_isBigO_rpow hloc htop
   (by simpa using hs:(-s).re < 0) hbot (by simp:-s.re-1 < (-s).re)
 have he:zDT A u=fun z => mellin B (-z):=funext (zDT3 hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma zPS {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈ range q,f n=0)
   (hb:∀ n,‖f n‖≤1) (N:ℕ):‖∑ n∈ range N,f n‖≤ q:=by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N < q
   · calc
       _≤∑ n∈ range N,‖f n‖:=norm_sum_le _ _
       _≤∑ _n∈ range N,(1:ℝ):=sum_le_sum (fun n _ => hb n)
       _=N:=by simp
       _≤ q:=by exact_mod_cast hN.le
   · have he:=Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma zCS1 {χ:zDC q} (hχ:χ≠1):∑ n∈ range q,χ (n:ZMod q)=0:=by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero => exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:=he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   calc
     _=∑ i:Fin (q+1),χ (i:Fin (q+1)):=by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _=0:=hz
lemma zCS2 {χ:zDC q} (hχ:χ≠1) (N:ℕ):‖∑ n∈ Icc 1 N,χ (n:ZMod q)‖≤ q+1:=by
 have hr:=zPS (NeZero.pos q)
   (f:=fun n => χ (n:ZMod q)) (by intro n; simp)
   (zCS1 hχ) (fun n => χ.norm_le_one _) (N+1)
 have he:∑ n∈ range (N+1),χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n∈ Icc 1 N,χ (n:ZMod q):=by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp
 rw [he] at hr
 calc
   _ = ‖(χ (0:ZMod q)+∑ n∈ Icc 1 N,χ (n:ZMod q))-χ 0‖:=by congr 1; ring
   _ ≤ ‖χ (0:ZMod q)+∑ n∈ Icc 1 N,χ (n:ZMod q)‖+‖χ 0‖:=norm_sub_le _ _
   _≤ q+1:=add_le_add hr (χ.norm_le_one _)
def zSD2 (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ:=
 (∑ n∈ Icc 1 ⌊t⌋₊,f n)-c*t
lemma zMS1 (f:ℕ → ℂ) (c:ℂ):
   Measurable (zSD2 f c):=by
 exact ((measurable_of_countable (fun N:ℕ => ∑ n∈ Icc 1 N,f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
def zRS3 (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ:=
 c+s*zDT (zSD2 f c) 1 s
lemma zRS4 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤ D)
   (hb:∀ t,1 < t → ‖zSD2 f c t‖≤ D) {s:ℂ} (hs:0 < s.re):
   DifferentiableAt ℂ (zRS3 f c) s:=by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (zDT4 zero_lt_one hD (zMS1 f c) hb hs))
lemma zRS5 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:∀ n,‖f n‖≤1) (hD:0≤ D)
   (hb:∀ t,1 < t → ‖zSD2 f c t‖≤ D) {s:ℂ} (hs:1 < s.re):
   zRS3 f c s=LSeries f s-c/(s-1):=by
 have hO:(fun n => ∑ k∈ Icc 1 n,‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):=by
   refine isBigO_iff.mpr ⟨1,.of_forall (fun n => ?_)⟩
   simp only [rpow_one,one_mul,norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
   calc
     _≤∑ _k∈ Icc 1 n,(1:ℝ):=sum_le_sum (fun n _ => hf n)
     _ ≤ |(n:ℝ)|:=by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:=zDT1 zero_lt_one hD (zMS1 f c) hb
   (zero_lt_one.trans hs)
 have hi:=integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t):
     (∑ k∈ Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)) =
     zSD2 f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):=by
   have ht0:(t:ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [zSD2]
   rw [sub_mul,mul_assoc c,ht1]
   ring
 have hs0:s-1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)=1/(s-1):=by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one,one_cpow]
   have he:-s+1 = -(s-1):=by ring
   rw [he,neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add hiA (hi.const_mul c),integral_const_mul,hv]
 dsimp [zRS3,zDT]
 field_simp [hs0]
 ring
lemma zSI4 {f:ℕ → ℂ} (hf:f 0=0) (N:ℕ):
   ∑ k∈ Icc 0 N,f k=∑ k∈ Icc 1 N,f k:=by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
 simp [hf]
lemma zWS1 {f:ℕ → ℂ} (hf:f 0=0) {N:ℕ} (hN:1≤ N)
   {s:ℂ} (hs:0 < s.re):
   ∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s) =
     (∑ n∈ Icc 1 N,f n)*(N:ℂ)^(-s) +
       s*∫ t in (1:ℝ)..N,(∑ n∈ Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):=by
 have hNR:(1:ℝ)≤ N:=by exact_mod_cast hN
 have hs0:s≠0:=Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t∈ Set.Icc 1 (N:ℝ)):
     HasDerivAt (fun t:ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:=by
   rw [show -(s+1) = -s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
 have hcont:ContinuousOn (fun t:ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):=by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)):=
   hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
 have ha:=sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (IocF 1 N):Finset ℕ)=IccF 1 N:=by
   ext k
   simp only [mem_insertF,memIocF,memIccF]
   omega
 have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (fun t:ℝ => (t:ℂ)^(-s)) t*∑ k∈ Icc 0 ⌊t⌋₊,f k) =
     (-s)*∫ t in (1:ℝ)..N,(∑ k∈ Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):=by
   rw [intervalIntegral.integral_of_le hNR,←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,zSI4 hf]
   ring
 simp at ha
 rw [hint] at ha
 simp [zSI4 hf] at ha
 conv_lhs => rw [←he,sum_insert (by simp)]
 simp
 simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma zCS3 {N:ℝ} (hN:1≤ N) (s:ℂ):
   (N:ℂ)^(1-s)-1=(1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
 by_cases hs:s=1
 · subst s
   simp
 · have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN]; simp
   rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
   simp
   have he:-s+1=1-s:=by ring
   rw [he]
   field_simp
lemma zRS6 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0=0)
   (hD:0≤ D) (hb:∀ t,1 < t → ‖zSD2 f c t‖≤ D)
   {N:ℕ} (hN:1≤ N) {s:ℂ} (hs:0 < s.re):
   zRS3 f c s=(∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s)) -
     zSD2 f c N*(N:ℂ)^(-s) +
     s*zDT (zSD2 f c) N s -
     c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
 have hNR:(1:ℝ)≤ N:=by exact_mod_cast hN
 have hn0:(N:ℂ)≠0:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:=zDT1 zero_lt_one hD (zMS1 f c) hb hs
 have htail:=intervalIntegral.integral_Ioi_sub_Ioi hi hNR
 have hp:∀ t∈ Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
   intro t ht
   have ht0:(t:ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
   nth_rw 1 [←Complex.cpow_one (t:ℂ)]
   rw [←Complex.cpow_add _ _ ht0]
   congr 1
   ring
 have hip:IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N:=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
 have hiA:IntervalIntegrable (fun t:ℝ => zSD2 f c t*(t:ℂ)^(-(s+1))) volume 1 N:=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N,(∑ n∈ Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N,zSD2 f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
   rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hiA (hip.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le hNR] at ht
   dsimp [zSD2]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have hab:=zWS1 hf hN hs
 rw [hint,←htail] at hab
 have hpow:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):=by
   nth_rw 1 [←Complex.cpow_one (N:ℂ)]
   rw [←Complex.cpow_add _ _ hn0]
   congr 1
 have hc:=zCS3 hNR s
 simp at hc
 dsimp [zRS3,zDT]
 rw [hab]
 simp [zSD2,floor_natCast]
 rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
 ring
lemma zSC3 {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) {ε:ℝ} (hε:0 < ε)
   {s:ℂ} (hs:1-ε≤ s.re) {N:ℕ} (_hN:1≤ N):
   ‖∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s)‖ ≤
     (∑' n:ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by
 have hsumm:Summable (fun n:ℕ => (n:ℝ)^(-1-ε)):=
   Real.summable_nat_rpow.mpr (by linarith)
 calc
   _≤∑ n∈ Icc 1 N,‖f n*(n:ℂ)^(-s)‖:=norm_sum_le _ _
   _≤∑ n∈ Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):=by
     apply sum_le_sum
     intro n hn
     have hn1:(1:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
     have hnN:(n:ℝ)≤ N:=by exact_mod_cast (mem_Icc.mp hn).2
     have hn0:=zero_lt_one.trans_le hn1
     rw [norm_mul]
     have hn0C:(n:ℂ)=((n:ℝ):ℂ):=by simp
     rw [hn0C,norm_cpow_eq_rpow_re_of_pos hn0,neg_re]
     calc
       _≤(n:ℝ)^(-s.re):=by simpa using mulR_le (hf n) (rpow_nonneg hn0.le (-s.re))
       _≤(n:ℝ)^(-1+ε):=rpow_le_rpow_of_exponent_le hn1 (by linarith)
       _=(n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):=by rw [←rpow_add hn0]; congr 1; ring
       _≤_:=mulL_le (rpow_le_rpow hn0.le hnN (by positivity))
         (rpow_nonneg hn0.le _)
   _=(∑ n∈ Icc 1 N,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by rw [sum_mul]
   _≤_:=mulR_le (hsumm.sum_le_tsum _ (fun n _ => rpow_nonneg n.cast_nonneg _))
     (rpow_nonneg N.cast_nonneg _)
lemma zNI {ε N:ℝ} (hε:0 < ε) (hN:1≤ N)
   {s:ℂ} (hs:1-ε≤ s.re):
   ‖∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤ N^ε/ε:=by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN]; simp
 calc
   _ ≤ ∫ t in (1:ℝ)..N,t^(-1+ε):=by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),neg_re]
     exact rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
   _=(N^ε-1)/ε:=by
     rw [integral_rpow (.inl (by linarith:-1 < -1+ε))]
     have he:-1+ε+1=ε:=by ring
     simp [he]
   _≤_:=divRight_le (by linarith) hε.le
lemma zRS7 {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ} (hf0:f 0=0) (hf:∀ n,‖f n‖≤1) (hc:‖c‖≤1) (hD:0≤ D)
   (hb:∀ t,1≤ t → ‖zSD2 f c t‖≤ D)
   (hε:0 < ε) (hε1:ε≤1/2) {N:ℕ} (hN:1≤ N) {s:ℂ}
   (hs:1-ε≤ s.re) (hNs:D*(1+‖s‖)≤ N):
   ‖zRS3 f c s‖≤((∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):=by
 have hNR:(1:ℝ)≤ N:=by exact_mod_cast hN
 have hNP:=zero_lt_one.trans_le hNR
 have hs0:0 < s.re:=by linarith
 have hhalf:1/2≤ s.re:=by linarith
 have htail:=zDT2 hNP hD (zMS1 f c)
   (fun t ht => hb t (hNR.trans ht.le)) hs0
 have hboundary:‖zSD2 f c N*(N:ℂ)^(-s)‖≤ D*(N:ℝ)^(-s.re):=by
   rw [norm_mul,←ofReal_natCast N,norm_cpow_eq_rpow_re_of_pos hNP,neg_re]
   exact mulR_le (hb _ hNR) (rpow_nonneg hNP.le _)
 have hsmall:‖zSD2 f c N*(N:ℂ)^(-s)‖ +
     ‖s*zDT (zSD2 f c) N s‖≤2*(N:ℝ)^ε:=by
   have ht:D*(N:ℝ)^(-s.re)/s.re≤2*D*(N:ℝ)^(-s.re):=by
     apply (div_le_iff₀ hs0).mpr
     have hn:=rpow_nonneg hNP.le (-s.re)
     nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re)≤(N:ℝ)^ε:=by
     nth_rw 1 [←rpow_one (N:ℝ)]
     rw [←rpow_add hNP]
     apply rpow_le_rpow_of_exponent_le hNR
     linarith
   calc
     _≤ D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):=by
       nth_rw 2 [norm_mul]
       exact add_le_add hboundary (mulL_le (htail.trans ht) (norm_nonneg s))
     _≤2*(N:ℝ)*(N:ℝ)^(-s.re):=by
       have hcoeff:D+2*‖s‖*D≤2*(N:ℝ):=by nlinarith
       nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (rpow_nonneg hNP.le (-s.re))]
     _≤_:=by nlinarith [he]
 have hi:‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤(N:ℝ)^ε/ε:=by
   rw [norm_mul]
   exact (mulR_le hc (norm_nonneg _)).trans (by simpa using zNI hε hNR hs)
 have hp:(N:ℝ)^ε≤(N:ℝ)^(2*ε):=rpow_le_rpow_of_exponent_le hNR (by linarith)
 rw [zRS6 hf0 hD (fun t ht => hb t ht.le) hN hs0]
 calc
   _ ≤ ‖∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s)‖ +
       (‖zSD2 f c N*(N:ℂ)^(-s)‖ +
       ‖s*zDT (zSD2 f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=by
     calc
       _ ≤ ‖(∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s))-zSD2 f c N*(N:ℂ)^(-s) +
            s*zDT (zSD2 f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=norm_sub_le _ _
       _≤(‖(∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s))-zSD2 f c N*(N:ℂ)^(-s)‖ +
            ‖s*zDT (zSD2 f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=add_le_add (norm_add_le _ _) le_rfl
       _≤_:=by
         have htri:=norm_sub_le (∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s)) (zSD2 f c N*(N:ℂ)^(-s))
         linarith
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:=add_le_add (add_le_add (zSC3 hf hε hs hN) hsmall) hi
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:=by linarith [divRight_le hp hε.le]
   _=_:=by ring
lemma zRS8 (hε:0 < ε) (hε1:ε≤1/2):
   ∃ K:ℝ,0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0=0 → (∀ n,‖f n‖≤1) → ‖c‖≤1 → 0≤ D →
     (∀ t,1≤ t → ‖zSD2 f c t‖≤ D) →
     ∀ s:ℂ,1-ε≤ s.re →
     ‖zRS3 f c s‖≤ K*((D+1)*(‖s‖+2))^(2*ε):=by
 let K₀:= (∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε
 have hK₀:0 < K₀:=by
   positivity
 refine ⟨K₀*2^(2*ε),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 let B:= (D+1)*(‖s‖+2)
 have hB:1≤ B:=by dsimp [B]; nlinarith [norm_nonneg s]
 let N:= ⌈B⌉₊
 have hBN:=le_ceil B
 have hN:1≤ N:=by exact_mod_cast (hB.trans hBN)
 have hN2:(N:ℝ)≤2*B:=by
   have:=Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
   linarith
 have hcut:=zRS7 hf0 hf hc hD hb hε hε1 hN hs
   (show D*(1+‖s‖)≤(N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
 calc
   _≤ K₀*(N:ℝ)^(2*ε):=hcut
   _≤ K₀*(2*B)^(2*ε):=mulL_le
     (rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
   _=_:=by rw [mul_rpow (by norm_num) (by linarith:0≤ B)]; ring
def zPC18 (f:ℕ → ℂ) (n:ℕ):ℂ:=if n=0 then 0 else f n
lemma zPC19 (f:ℕ → ℂ):zPC18 f 0=0:=by simp [zPC18]
lemma zPC20 {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) (n:ℕ):
   ‖zPC18 f n‖≤1:=by
 by_cases hn:n=0 <;> simp [zPC18,hn,hf]
lemma zSP2 (f:ℕ → ℂ) (N:ℕ):
   ∑ n∈ Icc 1 N,zPC18 f n=∑ n∈ Icc 1 N,f n:=by
 apply sum_congr rfl
 intro n hn
 simp [zPC18,show n≠0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma zLE (f:ℕ → ℂ) (s:ℂ):
   LSeries (zPC18 f) s=LSeries f s:=by
 apply LSeries_congr
 intro n hn
 simp [zPC18,hn]
lemma zDC1 {χ:zDC q} (hχ:χ≠1) (t:ℝ):
   ‖zSD2 (zPC18 (fun n => χ (n:ZMod q))) 0 t‖≤ q+1:=by
 simpa [zSD2,zSP2] using zCS2 hχ ⌊t⌋₊
lemma zDC2 (ht:1≤ t):
   ‖zSD2 (zPC18 (fun _ => 1)) 1 t‖≤1:=by
 simp [zSD2,zSP2,sum_const,nsmul_eq_mul,Nat.card_Icc,add_sub_cancelN]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ)≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:=lt_floor_add_one t
 linarith
lemma zRS9 {χ:zDC q} (hχ:χ≠1) {s:ℂ} (hs:0 < s.re):
   zRS3 (zPC18 (fun n => χ (n:ZMod q))) 0 s=χ.LFunction s:=by
 let f:=zPC18 (fun n => χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (zRS3 f 0) {s:ℂ | 0 < s.re}:=by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (zRS4 (by positivity:(0:ℝ)≤ q+1)
     (fun t _ => zDC1 hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re}:=
   fun s _ => (differentiable_LFunction hχ).analyticAt s
 have he:zRS3 f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:=by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [zRS5 (zPC20 (fun n => χ.norm_le_one _))
     (by positivity:(0:ℝ)≤ q+1) (fun t _ => zDC1 hχ t) hz]
   simp
   rw [zLE,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma zLU (hε:0 < ε) (hε1:ε≤1/2):
   ∃ K:ℝ,0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ≠1 →
     ∀ s:ℂ,1-ε≤ s.re →
     ‖χ.LFunction s‖≤ K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=zRS8 hε hε1
 refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
 have he:=h _ 0 (q+1) (zPC19 _) (zPC20 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => zDC1 hχ t) s hs
 rw [zRS9 hχ (by linarith)] at he
 convert he using 1
 congr 3
 ring
lemma zRS10 (hε:0 < ε) (hε1:ε≤1/2):
   ∃ K:ℝ,0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0=0 → (∀ n,‖f n‖≤1) → ‖c‖≤1 → 0≤ D →
     (∀ t,1≤ t → ‖zSD2 f c t‖≤ D) →
     ∀ s:ℂ,1-ε/2≤ s.re →
     ‖deriv (zRS3 f c) s‖≤ K*((D+1)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=zRS8 hε hε1
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 have hε2:0 < ε/2:=by positivity
 have hre (z:ℂ) (hz:dist z s≤ε/2):1-ε≤ z.re:=by
   have hd:=re_le_norm (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith
 have hd:DiffContOnCl ℂ (zRS3 f c) (ball s (ε/2)):=by
   apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hε2.ne']
   intro z hz
   exact (zRS4 hD (fun t ht => hb t ht.le) (by
     have:=hre z (mem_closedBall.mp hz)
     linarith)).differentiableWithinAt
 have hbnd (z:ℂ) (hz:z∈ Metric.sphere s (ε/2)):
     ‖zRS3 f c z‖≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):=by
   have hdist:=Metric.mem_sphere.mp hz
   have hzR:=hre z hdist.le
   have hnorm:‖z‖+2≤2*(‖s‖+2):=by
     have:‖z‖≤ dist z s+‖s‖:=by simpa [dist_eq_norm] using norm_add_le (z-s) s
     rw [hdist] at this
     nlinarith [norm_nonneg s]
   calc
     _≤ K*((D+1)*(‖z‖+2))^(2*ε):=h f c D hf0 hf hc hD hb z hzR
     _≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):=mulL_le
       (rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
     _=_:=by rw [mul_rpow (by positivity) (by positivity)]; ring
 have hder:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
 convert hder using 1
 ring
open Finset
open Complex Filter Topology Finset
lemma zPS1 {a:ℕ → ℝ} {M r z:ℝ} (_hM:0≤ M)
   (hr:0 < r) (hz:0≤ z) (hzr:z < r)
   (hb:∀ n,|a n|≤ M/r^n) (N:ℕ):
   |∑' n:ℕ,a (n+N)*z^(n+N)|≤ M*(z/r)^N/(1-z/r):=by
 have hρ:=div_nonneg hz hr.le
 have hρ1:= (div_lt_one hr).mpr hzr
 have hg:= (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
 have hbound (n:ℕ):‖a (n+N)*z^(n+N)‖≤(M*(z/r)^N)*(z/r)^n:=by
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
   calc
     _≤(M/r^(n+N))*z^(n+N):=mulR_le (hb _) (pow_nonneg hz _)
     _=M*(z/r)^(n+N):=by rw [div_pow]; ring
     _=_:=by rw [pow_add]; ring
 have hn:=hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
 calc
   _ = ‖∑' n:ℕ,a (n+N)*z^(n+N)‖:= (norm_eq_absR _).symm
   _≤∑' n:ℕ,‖a (n+N)*z^(n+N)‖:=norm_tsum_le_tsum_norm hn
   _≤∑' n:ℕ,(M*(z/r)^N)*(z/r)^n:=hn.tsum_le_tsum hbound hg
   _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma zRL {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ} (hM:0≤ M) (hr:0 < r) (hz:1 < z) (hzr:z < r)
   (hb:∀ n,|a n|≤ M/r^n) (ha0:1-R≤ a 0)
   (ha:∀ n,-R≤ a n) (hN:1≤ N)
   (hvalue:(∑' n:ℕ,a n*z^n)≤ R/(z-1))
   (htail:M*(z/r)^N/(1-z/r)≤1/2):
   (z-1)/2≤ R*z^N:=by
 have heach:∀ n,(if n=0 then 1 else (0:ℝ))-R*z^n≤ a n*z^n:=by
   intro n
   by_cases hn:n=0
   · simpa [hn] using ha0
   · simp [hn]
     nlinarith [mulR_le (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
 have hsum:=sum_le_sum (s:=range N) (fun n _ => heach n)
 have hzero:(∑ n∈ range N,if n=0 then 1 else (0:ℝ))=1:=by simp [show 0 < N by omega]
 rw [sum_sub_distrib,hzero,←mul_sum] at hsum
 have htail':=zPS1 hM hr (zero_lt_one.trans hz).le hzr hb N
 have ht:-(1/2:ℝ)≤∑' n:ℕ,a (n+N)*z^(n+N):=by
   have:= (abs_le.mp (htail'.trans htail)).1
   linarith
 have hs:Summable (fun n:ℕ => a n*z^n):=by
   have hρ:0≤ z/r:=by positivity
   have hρ1:= (div_lt_one hr).mpr hzr
   apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
   intro n
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
   calc
     _≤(M/r^n)*z^n:=mulR_le (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
     _=_:=by rw [div_mul_eq_mul_div,div_pow]; ring
 have hdecomp:=hs.sum_add_tsum_nat_add N
 have hm:1/2≤ R/(z-1)+R*(∑ n∈ range N,z^n):=by linarith
 have hgeom:=geom_sum_mul z N
 have hv:= (le_div_iff₀ (sub_pos.mpr hz)).mp
   (show (1/2:ℝ)≤(R+R*(∑ n∈ range N,z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have hid:R+R*(∑ n∈ range N,z^n)*(z-1)=R*z^N:=by
   rw [mul_assoc R,hgeom]
   ring
 rw [hid] at hv
 linarith
def zST (H:ℂ → ℂ) (n:ℕ):ℝ:=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma zST1 {H:ℂ → ℂ} {r z:ℝ} (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z| < r):
   HasSum (fun n => zST H n*z^n) (H ((2-z:ℝ):ℂ)).re:=by
 have hmem:((2-z:ℝ):ℂ)∈ ball (2:ℂ) r:=by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):=by push_cast; ring
   simpa [he,norm_real,norm_eq_absR] using hz
 have hs:= (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
 change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [zST]
 have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):=by push_cast; ring
 rw [he,show (-(z:ℂ))^n=(-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
 have hmul:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:=by ring
 rw [hmul]
 simp [←Complex.ofReal_pow,mul_re]
lemma zST2 {H:ℂ → ℂ} {r M:ℝ} (hr:0 < r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s∈ Metric.sphere 2 r,‖H s‖≤ M) (n:ℕ):
   |zST H n|≤ M/r^n:=by
 have hder:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 calc
   _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:=Complex.abs_re_le_norm _
   _=(n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:=by simp [norm_pow]
   _≤(n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):=by gcongr
   _=_:=by field_simp
lemma zST3 (R:ℝ) (n:ℕ):
   zST (fun s:ℂ => (R:ℂ)/(s-1)) n=R:=by
 unfold zST
 simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (fun s:ℂ => (s-1)⁻¹) 2=(-1:ℂ)^n*n.factorial:=by
   rw [iteratedDeriv_eq_iterate]
   simpa only [one_mul,one_pow,show (2:ℂ)-1=1 by norm_num,one_zpow,mul_one] using
     congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n=1:=by rw [←mul_pow]; simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial))=R:=by
   calc
     _=((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):=by ring
     _=_:=by rw [hp,inv_mul_cancel₀ hf]; ring
 rw [he,ofReal_re]
lemma zST4 {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ):
   zST (fun s => F s-G s) n=zST F n-zST G n:=by
 unfold zST
 have hd:=iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (fun s => F s-G s) 2=_ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in
lemma zST5 {a:ℕ → ℂ} (ha:∀ n,0≤ a n)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) (n:ℕ):
   0≤ zST (LSeries a) n:=by
 have h:=LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ)≤(n.factorial:ℝ)⁻¹:=by positivity
 have hr:= (Complex.nonneg_iff.mp h).1
 unfold zST
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):=by ring
 rw [he]
 simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma zLE1 {a:ℕ → ℂ} (ha:∀ n,0≤ a n)
   (ha1:1≤ a 1) (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)):
   1≤(LSeries a 2).re:=by
 have hs:LSeriesSummable a 2:=LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:=hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
 have hterm:LSeries.term a 2 1=a 1:=by simp
 rw [hterm] at hl
 exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma zST6 {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ} (ha:∀ n,0≤ a n) (ha1:1≤ a 1)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)):
   1-R≤(H 2).re ∧ ∀ n,-R≤ zST H n:=by
 have hL:AnalyticAt ℂ (LSeries a) 2:=LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (fun s:ℂ => (R:ℂ)/(s-1)) 2:=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:=zLE1 ha ha1 hc
   simp [show (2:ℂ)-1=1 by norm_num,sub_re]
   linarith
 · intro n
   unfold zST
   rw [he.iteratedDeriv_eq]
   change -R≤ zST (fun s => LSeries a s-(R:ℂ)/(s-1)) n
   rw [zST4 hL hP,zST3]
   linarith [zST5 ha hc n]
lemma zRP2 {a:ℕ → ℝ} {R A Q z ε:ℝ} (hA:0≤ A) (hQ:2≤ Q) (hQA:12*A≤ Q)
   (hz:1 < z) (hz1:z≤5/4) (hzε:60*(z-1)≤ε)
   (hb:∀ n,|a n|≤(A*Q^4)/(3/2)^n)
   (ha0:1-R≤ a 0) (ha:∀ n,-R≤ a n)
   (hv:(∑' n:ℕ,a n*z^n)≤ R/(z-1)):
   ((z-1)/(2*z))*Q^(-ε)≤ R:=by
 have hQ0:0 < Q:=by linarith
 have hQ1:1≤ Q:=by linarith
 have hlogQ:0 < lnR Q:=log_posR (by linarith)
 have hz0:0 < z:=by linarith
 have hlogz:0 < lnR z:=log_posR hz
 let N:ℕ:= ⌈60*lnR Q⌉₊
 have hNlo:60*lnR Q≤(N:ℝ):=le_ceil _
 have hNhi:(N:ℝ) < 60*lnR Q+1:=Nat.ceil_lt_add_one (by positivity)
 have hN:1≤ N:=by
   have:0 < (N:ℝ):=lt_of_lt_of_le (by positivity) hNlo
   exact_mod_cast (show 1≤ N from one_le_iff_ne_zeroN.mpr (by exact_mod_cast this.ne'))
 have hρ:0≤ z/(3/2):=by positivity
 have hρ1:z/(3/2)≤5/6:=by linarith
 have hlogρ:lnR (5/6:ℝ) ≤ -(1/6:ℝ):=by
   have:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 5/6)
   linarith
 have hdecay:(z/(3/2))^N≤ Q^(-10:ℝ):=by
   calc
     _≤(5/6:ℝ)^N:=pow_le_pow_left₀ hρ hρ1 N
     _=Real.exp (lnR (5/6:ℝ)*(N:ℝ)):=by rw [←rpow_natCast,rpow_def_of_pos (by norm_num:(0:ℝ) < 5/6)]
     _≤ Real.exp (lnR Q*(-10)):=by
       apply exp_le_exp.mpr
       have hN0:(0:ℝ)≤ N:=cast_nonneg N
       nlinarith [mulR_le hlogρ hN0]
     _=_:= (rpow_def_of_pos hQ0 _).symm
 have htail:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))≤1/2:=by
   have hden:0 < 1-z/(3/2):=by linarith
   have hpow:Q^4*Q^(-10:ℝ)≤ Q⁻¹:=by
     calc
       _=Q^(-6:ℝ):=by
         rw [←rpow_natCast,←rpow_add hQ0]
         norm_num
       _≤ Q^(-1:ℝ):=rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
       _=Q⁻¹:=Real.rpow_neg_one Q
   have hp:(A*Q^4)*(z/(3/2))^N≤ A/Q:=by
     calc
       _≤(A*Q^4)*Q^(-10:ℝ):=mulL_le hdecay (by positivity)
       _≤ A*Q⁻¹:=by rw [mul_assoc]; exact mulL_le hpow hA
       _=_:=by rw [div_eq_mul_inv]
   have hAQ:A/Q≤1/12:= (div_le_iff₀ hQ0).mpr (by linarith)
   apply (div_le_iff₀ hden).mpr
   nlinarith
 have hres:=zRL (by positivity:(0:ℝ)≤ A*Q^4)
   (by norm_num:(0:ℝ) < 3/2) hz (by linarith:z < 3/2) hb ha0 ha hN hv htail
 have hzpow:z^N≤ z*Q^ε:=by
   have hlogz':60*lnR z≤ε:=by
     have:=Real.log_le_sub_one_of_pos hz0
     linarith
   calc
     _=Real.exp (lnR z*(N:ℝ)):=by rw [←rpow_natCast,rpow_def_of_pos hz0]
     _≤ Real.exp (lnR z+(lnR Q)*ε):=by
       apply exp_le_exp.mpr
       have h1:=mulL_le hNhi.le hlogz.le
       have h2:=mulL_le hlogz' hlogQ.le
       nlinarith
     _=_:=by rw [Real.exp_add,Real.exp_log hz0,rpow_def_of_pos hQ0]
 have hR:0≤ R:=by
   by_contra! h
   have:=mul_neg_of_neg_of_pos h (pow_pos hz0 N)
   linarith
 rw [rpow_neg hQ0.le,←div_eq_mul_inv]
 apply (div_le_iff₀ (rpow_pos_of_pos hQ0 ε)).mpr
 apply (div_le_iff₀ (by positivity:(0:ℝ) < 2*z)).mpr
 nlinarith
open Complex Filter Topology Finset Set MeasureTheory
def zZR:ℂ → ℂ:=
 zRS3 (zPC18 (fun _ => 1)) 1
lemma zZR1 (hs:0 < s.re):
   DifferentiableAt ℂ zZR s:=
 zRS4 zero_le_one (fun _ ht => zDC2 ht.le) hs
lemma zZR2 (hs:1 < s.re):
   zZR s=riemannZeta s-1/(s-1):=by
 rw [zZR,zRS5 (zPC20 (by simp))
   zero_le_one (fun _ ht => zDC2 ht.le) hs,zLE]
 rw [show (fun _:ℕ => (1:ℂ))=1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma zPR3 (hs:0 < s.re):
   LFunctionTrivChar₁ 1 s=(s-1)*zZR s+1:=by
 have hF:AnalyticOnNhd ℂ (LFunctionTrivChar₁ 1) {s:ℂ | 0 < s.re}:=
   fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (fun s:ℂ => (s-1)*zZR s+1) {s:ℂ | 0 < s.re}:=by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (zZR1 hz)).add_const 1).differentiableWithinAt
 have he:LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
     fun s:ℂ => (s-1)*zZR s+1:=by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   have hz1:z≠1:=by intro h; simp [h] at hz
   rw [LFunctionTrivChar₁,update_of_ne hz1,
     LFunctionTrivChar,LFunction_modOne_eq,
     zZR2 hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0 < s.re} by norm_num) he hs
lemma zZR3 (hs:0 < s.re) (hs1:s≠1):
   zZR s=riemannZeta s-1/(s-1):=by
 have h:=zPR3 hs
 rw [LFunctionTrivChar₁,update_of_ne hs1,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn:=sub_ne_zero.mpr hs1
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma zRS11 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤ D)
   (hb:∀ t,1 < t → ‖zSD2 f c t‖≤ D) {s:ℂ} (hs:0 < s.re):
   ‖zRS3 f c s‖ ≤ ‖c‖+‖s‖*D/s.re:=by
 have h:=zDT2 zero_lt_one hD (zMS1 f c) hb hs
 simp at h
 calc
   _ ≤ ‖c‖+‖s*zDT (zSD2 f c) 1 s‖:=norm_add_le _ _
   _ ≤ ‖c‖+‖s‖*(D/s.re):=by rw [norm_mul]; gcongr
   _=_:=by ring
lemma zCB1 (hs:s∈ closedBall 2 (7/4:ℝ)):
   (1/4:ℝ)≤ s.re ∧ ‖s‖≤4:=by
 have hd:=mem_closedBall.mp hs
 have hr:=re_le_norm ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖≤ dist s 2+‖(2:ℂ)‖:=by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
 norm_num at hr hn
 constructor <;> linarith
lemma zZR4 (hs:s∈ closedBall 2 (7/4:ℝ)):
   ‖zZR s‖≤17:=by
 obtain ⟨hre,hnorm⟩:=zCB1 hs
 have hp:0 < s.re:=by linarith
 have h:=zRS11 zero_le_one (fun _ ht => zDC2 ht.le) hp
 change ‖zZR s‖≤_ at h
 norm_num at h
 have hq:‖s‖/s.re≤16:= (div_le_iff₀ hp).mpr (by linarith)
 linarith
lemma zLU1 {χ:zDC q} (hχ:χ≠1) {s:ℂ} (hs:s∈ closedBall 2 (7/4:ℝ)):
   ‖χ.LFunction s‖≤16*((q:ℝ)+1):=by
 obtain ⟨hre,hnorm⟩:=zCB1 hs
 have hp:0 < s.re:=by linarith
 have hb:=zRS11 (by positivity:(0:ℝ)≤ q+1)
   (fun t _ => zDC1 hχ t) hp
 rw [zRS9 hχ hp] at hb
 simp at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith [cast_nonneg (α:=ℝ) q]
def zRZ (P:ℂ → ℂ) (s:ℂ):ℂ:=
 zZR s*P s+dslope P 1 s
lemma zRZ1 {P:ℂ → ℂ} (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}):
   DifferentiableOn ℂ (zRZ P) {s:ℂ | 0 < s.re}:=by
 have hs:{s:ℂ | 0 < s.re}∈𝓝 (1:ℂ):=
   (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:= (Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ zZR {s:ℂ | 0 < s.re}:=
   fun s hs => (zZR1 hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma zRZ2 {P:ℂ → ℂ} {s:ℂ} (hs:0 < s.re) (hs1:s≠1):
   zRZ P s=riemannZeta s*P s-P 1/(s-1):=by
 rw [zRZ,zZR3 hs hs1,dslope_of_ne P hs1,slope_def_field]
 ring
lemma zRZ3 {P:ℂ → ℂ} {B:ℝ} (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0≤ B)
   (hb:∀ s∈ closedBall (2:ℂ) (7/4:ℝ),‖P s‖≤ B):
   DiffContOnCl ℂ (zRZ P) (ball 2 (3/2:ℝ)) ∧
     ∀ s∈ closedBall (2:ℂ) (3/2:ℝ),‖zRZ P s‖≤21*B:=by
 have hsRe (s:ℂ) (hs:s∈ closedBall 2 (7/4:ℝ)):0 < s.re:=by
   have:= (zCB1 hs).1
   linarith
 have hder (s:ℂ) (hs:s∈ closedBall 2 (3/2:ℝ)):‖deriv P s‖≤4*B:=by
   have hsub:closedBall s (1/4:ℝ) ⊆ closedBall (2:ℂ) (7/4:ℝ):=by
     intro z hz
     have hdist:=dist_triangle z s (2:ℂ)
     have hz':=mem_closedBall.mp hz
     have hs':=mem_closedBall.mp hs
     apply mem_closedBall.mpr
     linarith
   have hdiff:DiffContOnCl ℂ P (ball s (1/4:ℝ)):=by
     apply DifferentiableOn.diffContOnCl
     rw [closure_ball _ (by norm_num:(1/4:ℝ)≠0)]
     exact hP.mono (fun z hz => hsRe z (hsub hz))
   have h:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num:(0:ℝ) < 1/4)
     hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
   convert h using 1; ring
 have hone:(1:ℂ)∈ closedBall (2:ℂ) (3/2:ℝ):=by norm_num [mem_closedBall,dist_eq_norm]
 have hdslope (s:ℂ) (hs:s∈ closedBall 2 (3/2:ℝ)):‖dslope P 1 s‖≤4*B:=by
   by_cases hs1:s=1
   · subst s
     simpa only [dslope_same] using hder 1 hone
   · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
     have hd:= (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
       (fun z hz => (hP z (hsRe z (closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
         ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
           (hsRe z (closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
     exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
 constructor
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ (by norm_num:(3/2:ℝ)≠0)]
   exact (zRZ1 hP).mono
     (fun z hz => hsRe z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have hs':=closedBall_subset_closedBall (by norm_num:(3/2:ℝ)≤7/4) hs
   calc
     _ ≤ ‖zZR s*P s‖+‖dslope P 1 s‖:=norm_add_le _ _
     _≤17*B+4*B:=by rw [norm_mul]; gcongr; exact zZR4 hs'; exact hb s hs'; exact hdslope s hs
     _=_:=by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def zPP3 (p:ℕ) (f g:ArithmeticFunction ℂ):Prop:=
 ∀ k:ℕ,f (p^k)=g (p^k)
lemma zPP3.refl (p:ℕ) (f:ArithmeticFunction ℂ):zPP3 p f f:=fun _ => rfl
lemma zPP3.mul (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:zPP3 p f f') (hg:zPP3 p g g'):zPP3 p (f*g) (f'*g'):=by
 intro k
 simp only [mul_apply]
 apply sum_congr rfl
 intro x hx
 obtain ⟨i,hi,hxi⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,hxj⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [hxi,hxj,hf,hg]
lemma zPP4 (hp:p.Prime) (k:ℕ):
   (arithZeta:ArithmeticFunction ℂ) (p^k)=1:=by
 simp [hp.ne_zero]
lemma zPP5 (hp:p.Prime) (k:ℕ):
   (1:ArithmeticFunction ℂ) (p^k)=(0:ℂ)^k:=by
 cases k with
 | zero => simp
 | succ k =>
   simp [hp.ne_one]
lemma zPP6 {q p:ℕ} (χ:zDC q) (hp:p.Prime) (k:ℕ):
   toArithmeticFunction (χ ·) (p^k)=χ (p:ZMod q)^k:=by
 simp [toArithmeticFunction,hp.ne_zero]
lemma zAC10 {f g:ArithmeticFunction ℂ} (hf:∀ n,0≤ f n) (hg:∀ n,0≤ g n) (n:ℕ):0≤(f*g) n:=by
 rw [mul_apply]
 exact sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))
def zBC1 {q r:ℕ} (χ:zDC q) (ψ:zDC r):ArithmeticFunction ℂ:=
 arithZeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma zBC2 {q r:ℕ} (χ:zDC q) (ψ:zDC r):
   (zBC1 χ ψ).IsMultiplicative:=by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma zBC3 {q r:ℕ}
   (χ:zDC q) (ψ:zDC r):
   zBC1 χ ψ=zBC1 ψ χ:=by
 unfold zBC1
 rw [ArithmeticFunction.pmul_comm]
 ring
lemma zBP1 {q r p:ℕ}
   (χ:zDC q) (ψ:zDC r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=0):
   zPP3 p (zBC1 χ ψ) ψ.zetaMul:=by
 have hf:zPP3 p (toArithmeticFunction (χ ·)) 1:=by
   intro k
   rw [zPP6 χ hp,hχ,zPP5 hp]
 have hh:zPP3 p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:=by
   intro k
   rw [pmul_apply,zPP6 χ hp,zPP6 ψ hp,
     hχ,←mul_pow,zero_mul,zPP5 hp]
 have h:= ((zPP3.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (zPP3.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [mul_one,zBC1,zetaMul] using h
lemma zBP2 {q r p:ℕ}
   (χ:zDC q) (ψ:zDC r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=1):
   zPP3 p (zBC1 χ ψ) (ψ.zetaMul*ψ.zetaMul):=by
 have hf:zPP3 p (toArithmeticFunction (χ ·)) arithZeta:=by
   intro k
   rw [zPP6 χ hp,hχ,one_pow,zPP4 hp]
 have hh:zPP3 p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):=by
   intro k
   rw [pmul_apply,zPP6 χ hp,hχ,one_pow,one_mul]
 have h:= ((zPP3.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (zPP3.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*arithZeta*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·)=ψ.zetaMul*ψ.zetaMul:=by
   unfold zetaMul
   ring
 simpa only [he,zBC1] using h
lemma zBP3 {q r p:ℕ}
   (χ:zDC q) (ψ:zDC r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = -1) (hψ:ψ (p:ZMod r) = -1):
   zPP3 p (zBC1 χ ψ) (χ.zetaMul*χ.zetaMul):=by
 have hg:zPP3 p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):=by
   intro k
   rw [zPP6 ψ hp,zPP6 χ hp,hχ,hψ]
 have hh:zPP3 p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     arithZeta:=by
   intro k
   rw [pmul_apply,zPP6 χ hp,zPP6 ψ hp,
     hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,zPP4 hp]
 have h:= ((zPP3.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp
   (zPP3.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*arithZeta=χ.zetaMul*χ.zetaMul:=by
   unfold zetaMul
   ring
 simpa only [he,zBC1] using h
lemma zBC4 {q r:ℕ} {χ:zDC q}
   {ψ:zDC r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ):
   0≤ zBC1 χ ψ n:=by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0≤ zBC1 χ ψ (p^k):=by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
   · rw [zBP1 χ ψ hp h0 k]
     exact zetaMul_nonneg hψ _
   · rw [zBP2 χ ψ hp h1 k]
     exact zAC10 (zetaMul_nonneg hψ)
       (zetaMul_nonneg hψ) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
     · rw [zBC3 χ ψ,zBP1 ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [zBC3 χ ψ,zBP2 ψ χ hp h1 k]
       exact zAC10 (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [zBP3 χ ψ hp hm hm' k]
       exact zAC10 (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(zBC2 χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod,Nat.support_factorization] using
     prod_nonneg (fun p hp' => hp p (prime_of_mem_primeFactors hp') _)
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma zQC {q:ℕ} {χ:zDC q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im=0:=by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma zRS12 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:∀ n,(f n).im=0) (hc:c.im=0) (hD:0≤ D)
   (hb:∀ t,1<t → ‖zSD2 f c t‖≤ D) {x:ℝ} (hx:0<x):
   (zRS3 f c x).im=0:=by
 have hi:=zDT1 zero_lt_one hD (zMS1 f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(zDT (zSD2 f c) 1 x).im=0:=by
   unfold zDT
   change RCLike.im (∫ t in Ioi (1:ℝ),zSD2 f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [←integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:=by
     rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
       ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤ t)]
     rfl
   change (zSD2 f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,mul_zero,zero_add]
   have hz:(zSD2 f c t).im=0:=by simp [zSD2,mul_im,hc,hf]
   rw [hz,zero_mul]
 simp [zRS3,mul_im,hc,he]
lemma zQL {χ:zDC q} (hχ:χ≠1) (hχ2:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:=by
 rw [←zRS9 hχ hx]
 apply zRS12 _ (by simp) (by positivity:(0:ℝ)≤ q+1)
   (fun t _ => zDC1 hχ t) hx
 intro n
 simp only [zPC18]
 split_ifs <;> simp [zQC hχ2]
lemma zLE2 (χ:zDC q)
   {s:ℂ} (hs:1<s.re):
   LSeriesSummable (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s:=by
 apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma zLE3 (χ:zDC q)
   {s:ℂ} (hs:1<s.re):
   LSeries (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s=χ.LFunction s:=by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma zLE4 (hs:1<s.re):
   LSeries (arithZeta:ArithmeticFunction ℂ) s=riemannZeta s:=by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma zLE5 (χ:zDC q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:=by
 have hz:LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:=by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (zLE2 χ hs),zLE3 χ hs,zLE4 hs]
open scoped ComplexOrder in
lemma zQL1 {χ:zDC q} (hχ2:χ^2=1) {x:ℝ} (hx:1<x):
   0<(χ.LFunction x).re:=by
 have hp:=LSeries.positive (zetaMul_nonneg hχ2)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [zLE5 χ hx] at hp
 have hr:= (Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma zQL2 {χ:zDC q} (hχ:χ≠1) (hχ2:χ^2=1):0<(χ.LFunction 1).re:=by
 have hc:=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:=by
   apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds:
     Tendsto (fun x:ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (zQL1 hχ2 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero hχ
 apply Complex.ext
 · simpa using he.symm
 · simpa using zQL hχ hχ2 (x:=1) zero_lt_one
lemma zQL3 {χ:zDC q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β:ℝ} (hβ:0<β) (hβ1:β≤1)
   (hz:∀ x∈ Set.Icc β 1,χ.LFunction x≠0):0<(χ.LFunction β).re:=by
 by_contra! hn
 have hc:=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,hxe⟩:=intermediate_value_Icc hβ1 hc.continuousOn
   (show (0:ℝ)∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(zQL2 hχ hχ2).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using hxe
 · simpa using zQL hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
def zPC21 {q r:ℕ} (χ:zDC q)
   (ψ:zDC r):zDC (q*r):=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma zCL {q m:ℕ} (χ:zDC q) (hqm:q∣ m)
   {n:ℕ} (hn:n.Coprime m):
   χ.changeLevel hqm (n:ZMod m)=χ (n:ZMod q):=by
 have h:= χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast hqm] at h
 exact h
lemma zPC22 {q r n:ℕ} (χ:zDC q)
   (ψ:zDC r):zPC21 χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):=by
 by_cases hn:n.Coprime (q*r)
 · simp only [zPC21,MulChar.mul_apply,zCL _ _ hn]
 · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:=fun hr => hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma zPC23 {q r:ℕ} {χ:zDC q} {ψ:zDC r} (hχ:χ^2=1) (hψ:ψ^2=1):
   (zPC21 χ ψ)^2=1:=by
 simp [zPC21,mul_pow,←map_pow,hχ,hψ]
lemma zPC24 [NeZero r] {χ:zDC q} {ψ:zDC r} (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (hψ2:ψ^2=1) (hqr:q≠ r):
   zPC21 χ ψ≠1:=by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:=by rw [←map_pow,hψ2,map_one]
 have he:χ.changeLevel (dvd_mul_right q r)=ψ.changeLevel (dvd_mul_left r q):=by
   calc
     _=(χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):=by rw [mul_assoc,←pow_two,h2,mul_one]
     _=_:=by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:=congrArg DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
   hχ,hψ] at hc
 exact hqr hc
lemma zPC25 {q r:ℕ} (χ:zDC q)
   (ψ:zDC r):
   toArithmeticFunction (zPC21 χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):=by
 ext n
 by_cases hn:n=0
 · simp [hn]
 · rw [pmul_apply]
   simp [toArithmeticFunction,hn,zPC22]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zZP {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ} (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hB:0≤ B) (hb:∀ s∈ closedBall (2:ℂ) (7/4:ℝ),‖P s‖≤ B)
   (hA:0≤ A) (hQ:2≤ Q) (hQA:12*A≤ Q) (hBQ:21*B≤ A*Q^4)
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (ha:∀ n,0≤ a n) (ha1:1≤ a 1) (haC:LSeries.abscissaOfAbsConv a≤1)
   (haP:∀ s:ℂ,1<s.re → LSeries a s=riemannZeta s*P s)
   (hvalue:(riemannZeta β*P β).re≤0) (hreal:(P 1).im=0):
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:=by
 let H:=zRZ P
 have hR:P 1=((P 1).re:ℂ):=by apply Complex.ext <;> simp [hreal]
 obtain ⟨hf,hbound⟩:=zRZ3 hP hB hb
 have he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1):=by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have hs1:s≠1:=by intro h; simp [h] at hs
   rw [show H s=zRZ P s from rfl,zRZ2 (by linarith) hs1,
     ←haP s hs,hR]
   simp only [ofReal_re]
 have hac:LSeries.abscissaOfAbsConv a<(2:ℝ):=haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨ha0,han⟩:=zST6 ha ha1 hac he
 have hz:1<2-β:=by linarith
 have hz0:0<2-β:=by linarith
 have hzr:2-β<(3/2:ℝ):=by linarith
 have hv:(∑' n:ℕ,zST H n*(2-β)^n)≤(P 1).re/((2-β)-1):=by
   rw [(zST1 hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
   have hβ0:0<β:=by linarith
   have hβne:(β:ℂ)≠1:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
   rw [show (2-(2-β):ℝ)=β by ring]
   rw [zRZ2 hβ0 hβne,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have hid:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):=by rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [hid,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left hvalue
 have hn (n:ℕ):|zST H n|≤(A*Q^4)/(3/2)^n:=by
   apply (zST2 (by norm_num:(0:ℝ)<3/2) hf
     (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
 have hr:=zRP2 (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
   (by simpa [zST] using ha0) han hv
 convert hr using 1
 congr 2
 ring
lemma zZR5 {β:ℝ} (hβ:99/100≤β) (hβ1:β<1):
   (riemannZeta β).re<0:=by
 have hβ0:0<β:=by linarith
 have hβne:(β:ℂ)≠1:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have hmem:(β:ℂ)∈ closedBall 2 (7/4:ℝ):=by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,norm_eq_absR,abs_of_neg (by linarith:β-2<0)]
   linarith
 have hb:= (re_le_norm (zZR β)).trans (zZR4 hmem)
 rw [zZR3 hβ0 hβne,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:= (div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
 linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma zLE6 (hs:1<s.re):
   LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:=by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma zBC5 [NeZero r] (χ:zDC q) (ψ:zDC r) {s:ℂ} (hs:1<s.re):
   LSeriesSummable (zBC1 χ ψ) s:=by
 rw [zBC1,←zPC25]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (zLE6 hs) (zLE2 χ hs))
     (zLE2 ψ hs)) (zLE2 (zPC21 χ ψ) hs)
lemma zLE7 [NeZero r] (χ:zDC q) (ψ:zDC r) {s:ℂ} (hs:1<s.re):
   LSeries (zBC1 χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(zPC21 χ ψ).LFunction s):=by
 have hz:=zLE6 hs
 have hχ:=zLE2 χ hs
 have hψ:=zLE2 ψ hs
 have hp:=zLE2 (zPC21 χ ψ) hs
 rw [zBC1,←zPC25,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz hχ) hψ) hp,
   LSeries_mul' (LSeriesSummable_mul hz hχ) hψ,
   LSeries_mul' hz hχ,zLE4 hs,
   zLE3 χ hs,zLE3 ψ hs,
   zLE3 (zPC21 χ ψ) hs]
 ring
lemma zQR {χ:zDC q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤ q+1) (hz:∀ x∈ Set.Icc β 1,χ.LFunction x≠0):
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 have hQ:(2:ℝ)≤ q+1:=by linarith
 have hpow:(q:ℝ)+1≤((q:ℝ)+1)^4:=le_self_pow₀ (by linarith) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:=by
   rw [mul_re,zQL hχ hχ2 (by linarith),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (zZR5 hβ hβ1).le
     (zQL3 hχ hχ2 (by linarith) hβ1.le hz).le
 apply le_trans _ (re_le_norm _)
 apply zZP (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction hχ).differentiableOn (by positivity)
   (fun s hs => zLU1 hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
   (zetaMul_nonneg hχ2)
   (by simp [χ.isMultiplicative_zetaMul.map_one])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
   (fun s hs => zLE5 χ hs) hv
   (by simpa using zQL hχ hχ2 (x:=1) zero_lt_one)
lemma zBN [NeZero r] {χ:zDC q} {ψ:zDC r} (hχ:χ≠1) (hψ:ψ≠1) (hp:zPC21 χ ψ≠1)
   {s:ℂ} (hs:s∈ closedBall 2 (7/4:ℝ)):
   ‖χ.LFunction s*ψ.LFunction s*(zPC21 χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:=by
 have hq0:(0:ℝ)≤ q:=cast_nonneg q
 have hr0:(0:ℝ)≤ r:=cast_nonneg r
 have hp':=zLU1 hp hs
 simp at hp'
 calc
   _≤(16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):=by
     simp only [norm_mul]
     gcongr
     · exact zLU1 hχ hs
     · exact zLU1 hψ hs
   _≤_:=by nlinarith [mul_nonneg hq0 hr0]
lemma zBR [NeZero r] {χ:zDC q} {ψ:zDC r} (hχ:χ≠1) (hχ2:χ^2=1) (hψ:ψ≠1) (hψ2:ψ^2=1)
   (hp:zPC21 ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤ q+1) (hq1:(2:ℝ)≤ q+1)
   (hz:ψ.LFunction β=0):
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(zPC21 ψ χ).LFunction 1‖:=by
 let P:=fun s => ψ.LFunction s*χ.LFunction s*(zPC21 ψ χ).LFunction s
 have hd:Differentiable ℂ P:=
   ((differentiable_LFunction hψ).mul
     (differentiable_LFunction hχ)).mul
     (differentiable_LFunction hp)
 have hpow:((q:ℝ)+1)^2≤((q:ℝ)+1)^4:=
   pow_le_pow_right₀ (by linarith) (by norm_num)
 have hb:∀ s∈ closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:=fun s hs => zBN hψ hχ hp hs
 have hiψ:(ψ.LFunction 1).im=0:=by simpa using zQL hψ hψ2 (x:=1) zero_lt_one
 have hiχ:(χ.LFunction 1).im=0:=by simpa using zQL hχ hχ2 (x:=1) zero_lt_one
 have hip:((zPC21 ψ χ).LFunction 1).im=0:=by
   simpa using zQL hp (zPC23 hψ2 hχ2) (x:=1) zero_lt_one
 have hreal:(P 1).im=0:=by simp [P,mul_im,hiψ,hiχ,hip]
 have hR:=zZP (P:=P) (a:=zBC1 ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
   (by nlinarith [mulL_le hpow (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ hβ1 hβε (zBC4 hψ2 hχ2)
   (by simp [(zBC2 ψ χ).map_one])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs => zBC5 ψ χ hs))
   (fun s hs => zLE7 ψ χ hs) (by simp [P,hz]) hreal
 have:=hR.trans (re_le_norm (P 1))
 simpa only [P,norm_mul] using this
lemma zQS (hε:0<ε) (hε1:ε≤1):
   ∃ c Q₀:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 classical
 let β₀:ℝ:=1-ε/240
 have hβ₀:99/100≤β₀:=by dsimp [β₀]; linarith
 have hβ₀1:β₀<1:=by dsimp [β₀]; linarith
 by_cases hex:∃ r:ℕ,∃ ψ:zDC (r+1),
     ψ.IsPrimitive∧ψ≠1∧ψ^2=1 ∧ ∃ β∈ Set.Icc β₀ 1,ψ.LFunction β=0
 · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩:=hex
   have hβ1:β<1:=lt_of_le_of_ne hβI.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using hzero)
   have hβ:99/100≤β:=hβ₀.trans hβI.1
   have hβε:60*(1-β)≤ε/2:=by dsimp [β₀] at hβI; linarith [hβI.1]
   obtain ⟨K,hK,hgrowth⟩:=zLU (by linarith:0<ε/4)
     (by linarith:ε/4≤1/2)
   let D:ℝ:=3*((r:ℝ)+3)
   let U:ℝ:= ‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0<D:=by dsimp [D]; positivity
   have hU:0<U:=by
     exact mul_pos (mul_pos (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hψ)) hK)
       (rpow_pos_of_pos hD _)
   let c:ℝ:= (1-β)/(2*(2-β))/U
   have hc:0<c:=div_pos (div_pos (by linarith) (by linarith)) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ hχprim hχ hχ2 hq
   have hq1:(2:ℝ)≤ q+1:=by have:= (le_max_right _ _).trans hq; have:(0:ℝ)≤ r:=cast_nonneg r; linarith
   have hqr:r+1≠ q:=by
     have hr:= (le_max_right _ _).trans hq
     intro he
     rw [←he] at hr
     push_cast at hr
     linarith
   have hp:zPC21 ψ χ≠1:=
     zPC24 hψprim hχprim hχ2 hqr
   have hl:=zBR hχ hχ2 hψ hψ2 hp
     (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
   have hb:=hgrowth ((r+1)*q) (zPC21 ψ χ) hp 1 (by simp; linarith)
   have hQ0:0<(q:ℝ)+1:=by positivity
   have he:2*(ε/4)=ε/2:=by ring
   rw [he] at hb
   have hbase:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):=by push_cast; nlinarith [cast_nonneg (α:=ℝ) q,cast_nonneg (α:=ℝ) r]
   have hb':‖(zPC21 ψ χ).LFunction 1‖≤ K*D^(ε/2)*((q:ℝ)+1)^(ε/2):=by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2)≤ K*(D*((q:ℝ)+1))^(ε/2):=by
         apply mulL_le _ hK.le
         apply rpow_le_rpow (by positivity) _ (by linarith)
         dsimp [D]
         nlinarith
       _=_:=by rw [mul_rpow hD.le hQ0.le]; ring
   have hupper:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(zPC21 ψ χ).LFunction 1‖≤
       U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:=by
     calc
       _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):=by gcongr
       _=_:=by dsimp [U]; ring
   have hlow:=hl.trans hupper
   have hQp:0<((q:ℝ)+1)^(ε/2):=rpow_pos_of_pos hQ0 _
   have hexp:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):=by rw [←rpow_add hQ0]; congr 1; ring
   have hfinal:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
       U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by
     calc
       U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
           ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):=by
         rw [mul_assoc c,hexp]
         dsimp [c]
         field_simp
       _≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
   exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
   intro q hq χ hχprim hχ hχ2 hqbig
   apply zQR hχ hχ2 hβ₀ hβ₀1
     (by dsimp [β₀]; linarith) hqbig
   intro x hx hz
   apply hex
   cases q with
   | zero => exact (NeZero.ne 0 rfl).elim
   | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma zFP {ι:Type*} (S:Finset ι) (f:ι → ℝ)
   (hf:∀ i∈ S,0<f i):∃ c:ℝ,0<c ∧ ∀ i∈ S,c≤ f i:=by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih =>
   obtain ⟨c,hc,hcb⟩:=ih (fun i hi => hf i (mem_insert_of_memF hi))
   refine ⟨min c (f a),lt_min hc (hf a (mem_insert_selfF _ _)),?_⟩
   intro i hi
   rcases mem_insertF.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (hcb i hi)
lemma zLU2 (N:ℕ):
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     q≤ N → χ≠1 → c≤‖χ.LFunction 1‖:=by
 classical
 induction N with
 | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih =>
   obtain ⟨c,hc,hcb⟩:=ih
   obtain ⟨d,hd,hdb⟩:=zFP
     ((univF:Finset (zDC (N+1))).filter (·≠1))
     (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
       norm_pos_iff.mpr (LFunction_apply_one_ne_zero (mem_filter.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (hcb q χ hq hχ)
lemma zQS1 (hε:0<ε) (hε1:ε≤1):
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 obtain ⟨c,Q₀,hc,hcb⟩:=zQS hε hε1
 obtain ⟨d,hd,hdb⟩:=zLU2 ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ hχp hχ hχ2
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (mulR_le (min_le_left _ _) (rpow_nonneg (by positivity) _)).trans
     (hcb q χ hχp hχ hχ2 hq)
 · have hqn:q≤⌈Q₀⌉₊:=by
     have:=le_ceil Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):=by linarith
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by have:=cast_nonneg (α:=ℝ) q; linarith) (by linarith)
   exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (hdb q χ hqn hχ))
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma zPS2 {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0≤ D)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈ range q,f n=0)
   (hb:∀ n,‖f n‖≤ D) (N:ℕ):‖∑ n∈ range N,f n‖≤ q*D:=by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _≤∑ n∈ range N,‖f n‖:=norm_sum_le _ _
       _≤∑ _n∈ range N,D:=sum_le_sum (fun n _ => hb n)
       _=N*D:=by simp
       _≤ q*D:=mulR_le (by exact_mod_cast hN.le) hD
   · have he:=Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
def zCM3 {q:ℕ} (χ:zDC q):ℂ:=
 (∑ n∈ range q,χ (n:ZMod q))/(q:ℂ)
lemma zCM4 (χ:zDC q):
   ‖zCM3 χ‖≤1:=by
 rw [zCM3,norm_div,Complex.norm_natCast]
 apply (div_le_one (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _≤∑ n∈ range q,‖χ (n:ZMod q)‖:=norm_sum_le _ _
   _≤∑ _n∈ range q,(1:ℝ):=sum_le_sum (fun n _ => χ.norm_le_one _)
   _=q:=by simp
lemma zCM5 {χ:zDC q} (hχ:χ≠1):
   zCM3 χ=0:=by simp [zCM3,zCS1 hχ]
lemma zDC3 (χ:zDC q)
   {t:ℝ} (ht:1≤ t):
   ‖zSD2 (zPC18 (fun n => χ (n:ZMod q))) (zCM3 χ) t‖≤2*q+3:=by
 let c:=zCM3 χ
 have hc:=zCM4 χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:= (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈ range q,(χ (n:ZMod q)-c)=0:=by
   rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   dsimp [c,zCM3]
   have hq:(q:ℂ)≠0:=by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:=zPS2 (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
   (f:=fun n => χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
 have he:∑ n∈ range (⌊t⌋₊+1),(χ (n:ZMod q)-c) =
     χ (0:ZMod q)-c+ ∑ n∈ Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):=by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN ⌊t⌋₊)]
   simp
   ring
 have ht0:0≤ t:=by linarith
 have hfloor:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:=by
   rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR,
     abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
   have:=lt_floor_add_one t
   linarith
 have heq:zSD2 (zPC18 (fun n => χ (n:ZMod q))) c t =
     (∑ n∈ range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):=by
   rw [he]
   simp only [zSD2,zSP2,sum_sub_distrib,sum_const,Nat.card_Icc,
     add_sub_cancelN,nsmul_eq_mul]
   ring
 rw [heq]
 calc
   _ ≤ ‖∑ n∈ range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖:=
     (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
   _≤(q:ℝ)*2+2+1:=by
     gcongr
     · simpa using hb 0
     · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
   _=_:=by ring
lemma zLU3 (χ:zDC q)
   {s:ℂ} (hs:1<s.re):
   χ.LFunction s=zRS3 (zPC18 (fun n => χ (n:ZMod q))) (zCM3 χ) s+
     zCM3 χ/(s-1):=by
 rw [zRS5 (zPC20 (fun n => χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (fun t ht => zDC3 χ ht.le) hs,
   sub_add_cancel,zLE,←χ.LFunction_eq_LSeries hs]
lemma zLU4 (hε:0<ε) (hε1:ε≤1/2):
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ≠1 →
     ∀ s:ℂ,1-ε/2≤ s.re → ‖deriv χ.LFunction s‖≤ K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=zRS10 hε hε1
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:zRS3 (zPC18 (fun n => χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:=by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith:0<s.re))] with z hz
   exact zRS9 hχ hz
 rw [←he.deriv_eq]
 have hb:=h _ 0 (q+1) (zPC19 _) (zPC20 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => zDC1 hχ t) s hs
 convert hb using 1
 congr 3
 ring
def zCR {q:ℕ} (χ:zDC q):ℂ → ℂ:=
 zRS3 (zPC18 (fun n => χ (n:ZMod q))) (zCM3 χ)
lemma zCL1 (hε:0<ε) (hε1:ε≤1/2):
   ∃ K:ℝ,1≤ K ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q) (t:ℝ),
     (∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖zCR χ s‖≤ K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤ K*((q+2)*(|t|+2))^(2*ε)):=by
 obtain ⟨K₀,hK₀,h₀⟩:=zRS8 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:=zLU4 hε hε1
 let K:=1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have hp₀:0≤ K₀*8^(2*ε):=by positivity
 have hp₁:0≤ K₁*4^(2*ε):=by positivity
 have hK:1≤ K:=by dsimp [K]; linarith
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤ q:=cast_nonneg q
 have ht:0≤|t|:=abs_nonneg t
 have hp:0≤((q:ℝ)+2)*(|t|+2):=by positivity
 have he:0≤2*ε:=by positivity
 constructor
 · intro s hs hn
   have hb:=h₀ _ (zCM3 χ) (2*q+3) (zPC19 _)
     (zPC20 (fun n => χ.norm_le_one _)) (zCM4 χ)
     (by positivity) (fun t ht => zDC3 χ ht) s (by linarith)
   change ‖zCR χ s‖≤_ at hb
   have hb':(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):=by
     nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
   calc
     _≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):=hb
     _≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
       mulL_le (rpow_le_rpow (by positivity) hb' he) hK₀.le
     _=(K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [mul_rpow (by norm_num) hp]; ring
     _≤_:=by gcongr; dsimp [K]; linarith
 · intro hχ s hs hn
   have hb:=h₁ q χ hχ s (by linarith)
   have hb':(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):=by
     nlinarith [mul_nonneg (show (0:ℝ)≤ q+2 by positivity) (sub_nonneg.mpr hn)]
   calc
     _≤ K₁*((q+2)*(‖s‖+2))^(2*ε):=hb
     _≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
       mulL_le (rpow_le_rpow (by positivity) hb' he) hK₁.le
     _=(K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [mul_rpow (by norm_num) hp]; ring
     _≤_:=by gcongr; dsimp [K]; linarith
lemma zLG {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤ D)
   {z w:ℂ} (hz:1≤ z.re) (hw:1≤ w.re)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)):
   ‖f z-f w‖≤ D*‖z-w‖:=by
 let S:= {s:ℂ | 1≤ s.re} ∩ closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:= (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
     ⟨hw,by simp [mem_closedBall,dist_zero_right]; linarith⟩
     ⟨hz,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1 (by have:=hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
end
lemma zTF {a D E:ℝ} (ha:0≤ a) (hD:1≤ D) (hE:1≤ E)
   (h:∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E):
   1/(256*D^6*E)≤ a:=by
 have hD0:0<D:=by linarith
 have hE0:0<E:=by linarith
 let δ:=1/(256*D^7*E)
 have hδ:0<δ:=by dsimp [δ]; positivity
 have hδ1:δ≤1:=by
   have hp:(1:ℝ)≤ D^7:=one_le_pow₀ hD
   have hp':(1:ℝ)≤ D^7*E:=one_le_mul_of_one_le_of_one_le hp hE
   dsimp [δ]
   apply (div_le_one (by positivity)).mpr
   linarith
 have he:1/(256*D^6*E)=D*δ:=by dsimp [δ]; field_simp
 rw [he]
 by_contra! han
 have hb:a+D*δ≤2*D*δ:=by linarith
 have hh:=h δ hδ hδ1
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:=by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:=by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith
open Complex Filter Topology Finset
lemma zLS {δ t u:ℝ} (hδ:0≤δ) (hδ1:δ≤1) (hu:|u|≤2*|t|):
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):=by
 have h:=Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
 simp [add_re,mul_re,I_re,I_im,add_im,mul_im]
 at h
 rw [abs_of_nonneg (by linarith:(0:ℝ)≤1+δ)] at h
 linarith [abs_nonneg t]
lemma zLU5 (χ:zDC q)
   {s:ℂ} (hs:1<s.re):
   ‖χ.LFunction s‖≤‖zCR χ s‖+1/‖s-1‖:=by
 rw [zLU3 χ hs]
 apply (norm_add_le _ _).trans
 dsimp [zCR]
 apply add_le_add le_rfl
 rw [norm_div]
 exact divRight_le (zCM4 χ) (norm_nonneg _)
lemma zCR1 {χ:zDC q} (hχ:χ≠1) {s:ℂ} (hs:0<s.re):zCR χ s=χ.LFunction s:=by
 rw [zCR,zCM5 hχ,zRS9 hχ hs]
lemma zNL1 {χ:zDC q} (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c≤1) (hK:1≤ K) (hP:1≤ P)
   (hr:∀ ψ:zDC q,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖zCR ψ s‖≤ K*P)
   (hd:∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤ K*P)
   (hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖):
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:=by
 have hK0:0<K:=by linarith
 have hP0:0<P:=by linarith
 have hhc:0<K+K/c:=by positivity
 have hKP:=one_le_mul_of_one_le_of_one_le hK hP
 have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
   simpa using zLS (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
 have hn1:‖(1:ℂ)‖+2≤4*(|t|+2):=by norm_num; linarith [abs_nonneg t]
 by_cases hsmall:χ^2=1 ∧ |t|≤ c/(2*K*P^2)
 · have hdiff:=zLG (differentiable_LFunction hχ) hd
     (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
   have hnorm:‖(1:ℂ)-(1+I*t)‖=|t|:=by
     simp
   rw [hnorm] at hdiff
   have hdiff':‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤ c/(2*P):=by
     calc
       _≤ K*P*|t|:=hdiff
       _≤ K*P*(c/(2*K*P^2)):=mulL_le hsmall.2 (by positivity)
       _=_:=by field_simp
   have hval:c/(2*P)≤‖χ.LFunction (1+I*t)‖:=by
     have htri:=norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
     rw [sub_add_cancel] at htri
     have he:c/P=2*(c/(2*P)):=by ring
     have hsi':=hsi hsmall.1
     rw [he] at hsi'
     linarith
   have hP8:P≤ P^8:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _≤(c/2)/P^8:=divRight_le (min_le_left _ _) (by positivity)
     _≤(c/2)/P:=divLeft_le (by positivity) hP0 hP8
     _=c/(2*P):=by ring
     _≤_:=hval
 · have hLo:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖:=by
     apply zTF (norm_nonneg _) hKP
       (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
     intro δ hδ hδ1
     have hrδ:((1:ℂ)+δ+I*t).re=1+δ:=by simp
     have hrδ2:((1:ℂ)+δ+2*I*t).re=1+δ:=by simp
     have hnδ:=zLS hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
     have hnδ2:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         zLS hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hL0:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:=by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by simpa using zLS hδ.le hδ1 (t:=t) (u:=0) (by simp)
       have hreg:=hr (1:zDC q) (1+δ) (by simp; linarith) hn
       have hp:=zLU5 (1:zDC q)
         (s:=1+δ) (by simp; linarith)
       have hden:‖(1:ℂ)+δ-1‖=δ:=by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hp
       apply (hp.trans (add_le_add hreg le_rfl)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd:=mul_le_of_le_one_right (by positivity) hδ1
       field_simp
       nlinarith
     have hLχ:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:=by
       have hl:=zLG (differentiable_LFunction hχ) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
       have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hl
       have ht:=norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith
     have hL2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2:=by
       by_cases hχ2:χ^2=1
       · have ht:=lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
         have ht0:= (by positivity:0<c/(2*K*P^2)).trans ht
         have hp:=zLU5 (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:=by
           have h:=abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
           simpa [abs_mul] using h
         have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖≤ K*P^2/c:=by
           apply (divLeft_le zero_le_one (by positivity:0<2*|t|) hn).trans
           apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
           have ht':= (div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [div_mul_eq_mul_div]
           apply (le_div_iff₀ hc).mpr
           nlinarith
         have hreg:=hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
         have hP2:P≤ P^2:=by nlinarith
         have h:=hp.trans (add_le_add hreg hfrac)
         apply h.trans
         calc
           K*P+K*P^2/c≤ K*P^2+K*P^2/c:=add_le_add (mulL_le hP2 hK0.le) le_rfl
           _=_:=by ring
       · have hreg:=hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
         rw [zCR1 hχ2 (by rw [hrδ2]; linarith)] at hreg
         have hP2:P≤ P^2:=by nlinarith
         exact hreg.trans (by nlinarith [mulL_le hP2 hK0.le,div_pos hK0 hc])
     have hprod:= χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at hprod
     exact hprod.trans (by gcongr)
   calc
     _≤(1/(256*K^6*(K+K/c)))/P^8:=divRight_le (min_le_right _ _) (by positivity)
     _=1/(256*(K*P)^6*((K+K/c)*P^2)):=by field_simp
     _≤_:=hLo
lemma zNL2 (hε:0<ε) (hε1:ε≤1):
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:=by
 obtain ⟨K,hK,hgrowth⟩:=zCL1 (by linarith:0<ε/16) (by linarith:ε/16≤1/2)
 obtain ⟨c₀,hc₀,hsiegel⟩:=zQS1 (by linarith:0<ε/8) (by linarith:ε/8≤1)
 let c:=min c₀ 1
 have hc:0<c:=lt_min hc₀ zero_lt_one
 have hc1:c≤1:=min_le_right _ _
 let d:=min (c/2) (1/(256*K^6*(K+K/c)))
 have hK0:0<K:=by linarith
 have hd:0<d:=by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ hχp hχ t
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^(ε/8)
 have hX:1≤ X:=by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:=by linarith
 have hP:1≤ P:=one_le_rpow hX (by positivity)
 have he:2*(ε/16)=ε/8:=by ring
 have hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖:=by
   intro hχ2
   have hq:(q:ℝ)+1≤ X:=by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
   calc
     c/P=c*X^(-(ε/8)):=by rw [rpow_neg hX0.le]; rfl
     _≤ c₀*((q:ℝ)+1)^(-(ε/8)):=by
       apply mul_le_mul (min_le_left _ _) (rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
         (rpow_nonneg hX0.le _) hc₀.le
     _≤_:=hsiegel q χ hχp hχ hχ2
 have hh:=zNL1 hχ hc hc1 hK hP
   (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
 have hP8:P^8=X^ε:=by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le]
   congr 1
   norm_num
 change d/P^8≤_ at hh
 rw [hP8] at hh
 change d*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
lemma zCI1 (χ:zDC q)
   {t K P δ:ℝ} (hK:1≤ K) (hP:1≤ P) (hδ:0<δ) (hδ1:δ≤1)
   (hr:∀ ψ:zDC q,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖zCR ψ s‖≤ K*P):
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
 have hKP:1≤ K*P:=one_le_mul_of_one_le_of_one_le hK hP
 have hKP0:0<K*P:=by linarith
 have hb (ψ:zDC q) (u:ℝ) (hu:|u|≤2*|t|):
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:=by
   have hp:=zLU5 ψ (s:=1+δ+I*u) (by simp; linarith)
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:=by simpa using re_le_norm ((1:ℂ)+δ+I*u-1)
   have hreg:=hr ψ (1+δ+I*u) (by simp; linarith) (zLS hδ.le hδ1 hu)
   have hfrac:=divLeft_le zero_le_one hδ hn
   apply (hp.trans (add_le_add hreg hfrac)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:=mul_le_of_le_one_right hKP0.le hδ1
   have he:(K*P+1/δ)*δ=K*P*δ+1:=by field_simp
   rw [he]
   nlinarith
 have h0:‖LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:=by simpa using hb (1:zDC q) 0 (by simp)
 have h2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:=by
   simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
 have hh:= χ.norm_LFunction_product_ge_one hδ t
 simp only [norm_mul,norm_pow] at hh
 have hu:1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):=hh.trans (by gcongr)
 have hp:(1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:=by convert hu using 1 <;> ring
 have hv:=le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
 apply (div_le_iff₀ (by positivity:0<2*K*P)).mpr
 have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:=by ring
 rw [he] at hv
 simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma zNS1 {χ:zDC q} (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤ K) (hP:1≤ P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:zDC q,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖zCR ψ s‖≤ K*P)
   (hd:∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤ K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖):
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:=by
 have hK0:0<K:=by linarith
 have hP0:0<P:=by linarith
 by_cases hnear:δ≤ c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using zLS (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:=zLS hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hdif:=zLG (differentiable_LFunction hχ) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤ c/(2*P):=by
     apply hdif.trans
     calc
       K*P*δ≤ K*P*(c/(2*K*P^2)):=mulL_le hnear (by positivity)
       _=_:=by field_simp
   have htri:=norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
     have he:c/P=2*(c/(2*P)):=by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤ P^3:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤ K^2:=one_le_pow₀ hK
   nlinarith [mulL_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   apply le_trans ?_ (zCI1 χ hK hP hδ0 hδ1 hr)
   calc
     (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp; norm_num
     _≤δ/(2*K*P):=divRight_le (le_of_not_ge hnear) (by positivity)
lemma zNS2 (hε:0<ε) (hε1:ε≤1):
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ,1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=zCL1 (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:=zNL2 (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have hK0:0<K:=by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^(ε/3)
 have hX:1≤ X:=by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:=by linarith
 have hP:1≤ P:=one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have hl':c/P≤‖χ.LFunction (1+I*t)‖:=by
   have hh:=hl q χ hχp hχ t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:=zNS1 hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
 have hP3:P^3=X^ε:=by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma zZR6 (hε:0 < ε) (hε1:ε≤1/2):
   ∃ K:ℝ,1≤ K ∧ ∀ s:ℂ,1-ε/2≤ s.re →
     ‖zZR s‖≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv zZR s‖≤ K*(‖s‖+2)^(2*ε):=by
 obtain ⟨K₀,hK₀,h₀⟩:=zRS8 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:=zRS10 hε hε1
 let K:=1+(K₀+K₁)*2^(2*ε)
 have hK:1≤ K:=by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have hb₀:=h₀ _ 1 1 (zPC19 _) (zPC20 (by simp))
   (by simp) zero_le_one (fun t ht => zDC2 ht) s (by linarith)
 have hb₁:=h₁ _ 1 1 (zPC19 _) (zPC20 (by simp))
   (by simp) zero_le_one (fun t ht => zDC2 ht) s hs
 norm_num only [one_add_one_eq_two] at hb₀ hb₁
 rw [mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
 constructor
 · apply hb₀.trans
   have hc:K₀*2^(2*ε)≤ K:=by dsimp [K]; nlinarith [rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _=(K₀*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
     _≤_:=mulR_le hc (by positivity)
 · apply hb₁.trans
   have hc:K₁*2^(2*ε)≤ K:=by dsimp [K]; nlinarith [rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _=(K₁*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
     _≤_:=mulR_le hc (by positivity)
lemma zZD (hs:0 < s.re) (hs1:s≠1):
   deriv riemannZeta s=deriv zZR s-1/(s-1)^2:=by
 have he:riemannZeta =ᶠ[𝓝 s] fun z => zZR z+1/(z-1):=by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
     eventually_ne_nhds hs1] with z hz hz1
   rw [zZR3 hz hz1,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:= (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
 have hh:= (zZR1 hs).hasDerivAt.add hd
 simpa only [Pi.add_def,Pi.div_def,id_eq,zero_mul,one_mul,zero_sub,neg_div,sub_eq_add_neg,zero_add] using hh.deriv
lemma zHG {f:ℂ → ℂ} {t D:ℝ} (hf:∀ s:ℂ,1≤ s.re → s.im=t → DifferentiableAt ℂ f s)
   (hb:∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤ D)
   {z w:ℂ} (hz:1≤ z.re) (hw:1≤ w.re) (hzt:z.im=t) (hwt:w.im=t)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)):
   ‖f z-f w‖≤ D*‖z-w‖:=by
 let S:= ({s:ℂ | 1≤ s.re} ∩ {s:ℂ | s.im=t}) ∩ closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:=convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:= ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,hwt⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
   ⟨⟨hz,hzt⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:=hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
lemma zZH (hε:0 < ε) (hε1:ε≤1/2):
   ∃ K:ℝ,1≤ K ∧ ∀ t:ℝ,1 ≤ |t| →
     (∀ ψ:zDC 1,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖zCR ψ s‖≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) →
       ‖deriv riemannZeta s‖≤ K*(|t|+2)^(2*ε)):=by
 obtain ⟨K₀,hK₀,h₀⟩:=zCL1 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:=zZR6 hε hε1
 let K:=K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have hK₀':0 < K₀:=by linarith
 have hK₁':0 < K₁:=by linarith
 have hK:1≤ K:=by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity,show 0 < K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1≤(|t|+2)^(2*ε):=one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:= (h₀ 1 ψ t).1 s hs hn
   norm_num only [cast_one,show (1:ℝ)+2=3 by norm_num] at hb
   rw [mul_rpow (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε)≤ K:=by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
   convert mulR_le hc (by positivity:0≤(|t|+2)^(2*ε)) using 1
   ring
 · intro s hs him hn
   have hs1:s≠1:=by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
   have hd:= (h₁ s (by linarith)).2
   have hden:1 ≤ ‖s-1‖:=by
     have h:=abs_im_le_norm (s-1)
     simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
     exact ht.trans h
   have hfrac:‖(1:ℂ)/(s-1)^2‖≤1:=by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
   rw [zZD (by linarith) hs1]
   apply (norm_sub_le _ _).trans
   have hnorm:=rpow_le_rpow (by positivity:0 ≤ ‖s‖+2) hn (by positivity:0≤2*ε)
   rw [mul_rpow (by norm_num) (by positivity)] at hnorm
   have hc:K₁*4^(2*ε)+1≤ K:=by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _≤ K₁*(‖s‖+2)^(2*ε)+1:=add_le_add hd hfrac
     _≤(K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):=by nlinarith
     _=(K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):=by ring
     _≤_:=mulR_le hc (by positivity)
lemma zZH1 (ht:1 ≤ |t|) (hK:1≤ K) (hP:1≤ P)
   (hr:∀ ψ:zDC 1,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖zCR ψ s‖≤ K*P)
   (hd:∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤ K*P):
   (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖:=by
 have hK0:0 < K:=by linarith
 have hP0:0 < P:=by linarith
 have hKP:=one_le_mul_of_one_le_of_one_le hK hP
 have hh:1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖:=by
   apply zTF (norm_nonneg _) hKP (by linarith)
   intro δ hδ hδ1
   have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using zLS (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:=zLS hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hL0:‖LFunctionTrivChar 1 (1+δ)‖≤2*(K*P)/δ:=by
     have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by simpa using zLS hδ.le hδ1 (t:=t) (u:=0) (by simp)
     have hreg:=hr 1 (1+δ) (by simp; linarith) hn
     have hp:=zLU5 (1:zDC 1)
       (s:=1+δ) (by simp; linarith)
     have hden:‖(1:ℂ)+δ-1‖=δ:=by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hp
     apply (hp.trans (add_le_add hreg le_rfl)).trans
     apply (le_div_iff₀ hδ).mpr
     have hd:=mul_le_of_le_one_right (by positivity:0≤ K*P) hδ1
     field_simp
     nlinarith
   have hL1:‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ:=by
     have hf (s:ℂ) (_hs:1≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:=by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at him
       rw [←him] at ht
       norm_num at ht
     have hl:=zHG hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
     have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hl
     have hh:=norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith
   have hL2:‖riemannZeta (1+δ+2*I*t)‖≤2*K*P:=by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         zLS hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:=zLU5 (1:zDC 1)
       (s:=1+δ+2*I*t) (by simp; linarith)
     rw [LFunction_modOne_eq] at hp
     have hreg:=hr 1 (1+δ+2*I*t) (by simp; linarith) hn
     have hden:1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖:=by
       have hb:=abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith
     have hfrac:=div_le_one_of_le₀ hden (norm_nonneg _)
     linarith
   have hprod:= (1:zDC 1).norm_LFunction_product_ge_one hδ t
   simp [LFunction_modOne_eq,norm_mul,norm_pow] at hprod
   have hL0':‖riemannZeta (1+δ)‖≤2*(K*P)/δ:=by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using hL0
   exact hprod.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma zZH2 (hε:0 < ε) (hε1:ε≤1):
   ∃ c:ℝ,0 < c ∧ ∀ t:ℝ,1 ≤ |t| →
     c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=zZH (by linarith:0 < ε/14) (by linarith:ε/14≤1/2)
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:= (|t|+2)^(ε/7)
 have hP:1≤ P:=one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
 have he:2*(ε/14)=ε/7:=by ring
 have hh:=zZH1 ht hK hP
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
 have hP7:P^7=(|t|+2)^ε:=by
   dsimp [P]
   rw [←rpow_mul_natCast (by positivity:0 ≤ |t|+2)]
   congr 1
   norm_num
 rw [hP7] at hh
 simpa only [rpow_neg (by positivity:0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma zZH3 {t c K P δ:ℝ} (ht:1 ≤ |t|) (hc:0<c) (hK:1≤ K) (hP:1≤ P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:zDC 1,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖zCR ψ s‖≤ K*P)
   (hd:∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤ K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖):
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:=by
 have hK0:0<K:=by linarith
 have hP0:0<P:=by linarith
 by_cases hnear:δ≤ c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using zLS (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:=zLS hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hf (s:ℂ) (_hs:1≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:=by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at him
     rw [←him] at ht
     norm_num at ht
   have hdif:=zHG hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤ c/(2*P):=by
     apply hdif.trans
     calc
       K*P*δ≤ K*P*(c/(2*K*P^2)):=mulL_le hnear (by positivity)
       _=_:=by field_simp
   have htri:=norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:=by
     have he:c/P=2*(c/(2*P)):=by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤ P^3:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤ K^2:=one_le_pow₀ hK
   nlinarith [mulL_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   have hInt:=zCI1 (1:zDC 1) hK hP hδ0 hδ1 hr
   rw [LFunction_modOne_eq] at hInt
   apply le_trans ?_ hInt
   calc
     (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp; norm_num
     _≤δ/(2*K*P):=divRight_le (le_of_not_ge hnear) (by positivity)
lemma zZH4 (hε:0<ε) (hε1:ε≤1):
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ,1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=zZH (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:=zZH2 (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have hK0:0<K:=by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ hσ2 ht
 let X:ℝ:= (|t|+2)
 let P:ℝ:=X^(ε/3)
 have hX:1≤ X:=by dsimp [X]; linarith [abs_nonneg t]
 have hX0:0<X:=by linarith
 have hP:1≤ P:=one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have hl':c/P≤‖riemannZeta (1+I*t)‖:=by
   have hh:=hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:=zZH3 ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
 have hP3:P^3=X^ε:=by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma zPD (hs:0 < s.re):
   deriv (zPR (1:zDC 1)) s=zZR s+(s-1)*deriv zZR s:=by
 have he:zPR (1:zDC 1) =ᶠ[𝓝 s] (fun z => (z-1)*zZR z+1):=by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
   simpa only [zPR,ite_true] using zPR3 hz
 have hh:= (((hasDerivAt_id s).sub_const 1).mul (zZR1 hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma zPD1 (hε:0 < ε) (hε1:ε≤1):
   ∃ K:ℝ,0 < K ∧ ∀ s:ℂ,1-ε/4≤ s.re →
     ‖deriv (zPR (1:zDC 1)) s‖≤ K*(‖s‖+2)*(‖s‖+2)^ε:=by
 obtain ⟨K,hK,hb⟩:=zZR6 (by linarith:0 < ε/2) (by linarith:ε/2≤1/2)
 have hK0:0 < K:=by linarith
 refine ⟨K,hK0,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:=hb s (by linarith)
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [zPD (by linarith)]
 have hn:‖s-1‖ ≤ ‖s‖+1:=by simpa using norm_sub_le s 1
 calc
   _ ≤ ‖zZR s‖+‖s-1‖*‖deriv zZR s‖:=by
     apply (norm_add_le _ _).trans_eq
     rw [norm_mul]
   _≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):=by gcongr
   _=_:=by ring
lemma zPS3 (hε:0 < ε) (hε1:ε≤1):
   ∃ c:ℝ,0 < c ∧ ∀ σ t:ℝ,1≤σ → σ≤2 →
     c*(|t|+2)/((|t|+2)^ε) ≤ ‖zPR (1:zDC 1) (σ+I*t)‖:=by
 obtain ⟨c₀,hc₀,hl⟩:=zZH4 hε hε1
 let F:=zPR (1:zDC 1)
 let S:Set ℂ:= (fun p:ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:= (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have hmem (z:ℂ):z∈ S↔1≤ z.re∧z.re≤2 ∧ |z.im|≤1:=by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa [abs_le,and_assoc] using And.intro hu hv
   · rintro ⟨h₁,h₂,h₃⟩
     refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
     simpa only [mul_comm] using Complex.re_add_im z
 have hc:ContinuousOn (fun z => (F z)⁻¹) S:=by
   intro z hz
   exact (((zPR1 1).continuous.continuousAt).inv₀
     (zPR2 1 ((hmem z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:=hS.exists_bound_of_continuousOn hc
 let D:=max M 1
 have hD:0 < D:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:=min (c₀/3) (1/(3*D))
 have hc:0 < c:=by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ hσ2
 let z:ℂ:= (σ:ℂ)+I*t
 have hz:1≤ z.re:=by simpa [z] using hσ
 have hT:1 ≤ |t|+2:=by linarith [abs_nonneg t]
 have hP:1≤(|t|+2)^ε:=one_le_rpow hT hε.le
 by_cases ht:1 ≤ |t|
 · have hz1:z≠1:=by intro hh; have hi:=congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
   have he:F z=(z-1)*riemannZeta z:=by
     simp [F,zPR,LFunctionTrivChar₁,update_of_ne hz1,LFunctionTrivChar,LFunction_modOne_eq]
   have hnorm:(|t|+2)/3 ≤ ‖z-1‖:=by
     have hi:=abs_im_le_norm (z-1)
     simp [z] at hi
     linarith
   have hlow:=hl σ t hσ hσ2 ht
   rw [rpow_neg (by positivity:0 ≤ |t|+2),←div_eq_mul_inv] at hlow
   change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
   rw [he,norm_mul]
   calc
     _≤(c₀/3)*(|t|+2)/(|t|+2)^ε:=divRight_le
       (mulR_le (min_le_left _ _) (by positivity)) (by positivity)
     _=((|t|+2)/3)*(c₀/(|t|+2)^ε):=by ring
     _≤_:=mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
 · have ht1:|t|≤1:=le_of_not_ge ht
   have hzS:z∈ S:= (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
   have hb:= (hM z hzS).trans (le_max_left M 1)
   have hn:0 < ‖F z‖:=norm_pos_iff.mpr (zPR2 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have hlow:1/D ≤ ‖F z‖:=by
     apply (div_le_iff₀ hD).mpr
     have hh:= (div_le_iff₀ hn).mp hb
     nlinarith
   apply le_trans ?_ hlow
   calc
     _≤ c*(|t|+2):=div_le_self (by positivity) hP
     _≤(1/(3*D))*3:=mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
     _=1/D:=by ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
def zLR (f:ℂ → ℂ) (s:ℂ):ℂ:= (-deriv f s/f s)/(s*(s+1))
lemma zNL3 {z w:ℂ} {r:ℝ} (hz:1 ≤  z.re) (hr:r≤1/4)
   (hw:w∈ closedBall z r):
   w≠0∧w+1≠0∧(|z.im|+2)^2≤16*‖w‖*‖w+1‖:=by
 have hd:‖w-z‖≤ r:=by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:=re_le_norm (z-w)
 rw [sub_re,norm_sub_rev] at hre
 have hwre:3/4≤ w.re:=by linarith
 have hw0:w≠0:=by intro h; simp [h] at hwre; norm_num at hwre
 have hw1:w+1≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have hna:=hwre.trans (re_le_norm w)
 have hnb:3/4 ≤ ‖w+1‖:=by
   have h:=re_le_norm (w+1)
   simp [add_re] at h
   linarith
 have ha:|z.im| ≤ ‖w‖+r:=by
   have ht:=norm_add_le (z-w) w
   rw [sub_add_cancel,norm_sub_rev] at ht
   linarith [abs_im_le_norm z]
 have hb:|z.im| ≤ ‖w+1‖+r:=by
   have ht:=norm_add_le (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
   have hi:=abs_im_le_norm (z+1)
   simp [add_im] at hi
   linarith
 have ha':|z.im|+2≤4*‖w‖:=by linarith
 have hb':|z.im|+2≤4*‖w+1‖:=by linarith
 refine ⟨hw0,hw1,?_⟩
 have hp:=mul_le_mul ha' hb' (by positivity:0 ≤ |z.im|+2) (by positivity:0≤4*‖w‖)
 nlinarith
lemma zLR1 {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ} (hr:0 < r) (hr1:r≤1/4) (hm:0 < m) (hM:0≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈ closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈ closedBall z r,‖deriv f w‖≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r≤ m/2):
   (∀ w∈ closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (zLR f) (ball z r) ∧
     ∀ w∈ closedBall z r,‖zLR f w‖≤(32*M/m)/(|z.im|+2)^2:=by
 have hmem:z∈ closedBall z r:=Metric.mem_closedBall_self hr.le
 have hlo (w:ℂ) (hw:w∈ closedBall z r):m/2 ≤ ‖f w‖:=by
   have hd:=Convex.norm_image_sub_le_of_norm_deriv_le
     (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
   have hdist:‖z-w‖≤ r:=by simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
   have hd':=hd.trans (mulL_le hdist hM)
   have ht:=norm_add_le (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith
 have hne (w:ℂ) (hw:w∈ closedBall z r):f w≠0:=by exact norm_pos_iff.mp ((by positivity:0 < m/2).trans_le (hlo w hw))
 refine ⟨hne,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hr.ne']
   intro w hw
   obtain ⟨hw0,hw1,_⟩:=zNL3 hz hr1 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
 · intro w hw
   obtain ⟨hw0,hw1,hden⟩:=zNL3 hz hr1 hw
   have hnorm:0 < ‖w‖*‖w+1‖:=mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
   have hb₀:‖deriv f w‖/‖f w‖≤2*M/m:=by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (hlo w hw)).trans_eq
     ring
   have hb₁:1/(‖w‖*‖w+1‖)≤16/(|z.im|+2)^2:=by
     apply (div_le_div_iff₀ hnorm (by positivity)).mpr
     nlinarith
   simp only [zLR,norm_div,norm_neg,norm_mul]
   calc
     _=(‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):=by ring
     _  ≤  (2*M/m)*(16/(|z.im|+2)^2):=mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
     _=_:=by ring
lemma zLR2 {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ} (n:ℕ) (hr:0 < r) (hr1:r≤1/4) (hm:0 < m) (hM:0≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈ closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈ closedBall z r,‖deriv f w‖≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r≤ m/2):
   ‖iteratedDeriv n (zLR f) z‖≤(n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:=by
 have hh:=zLR1 hr hr1 hm hM hz hf hb hl hMr
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma zLR3 {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (hd1:d≤1/4) (hKd:K*d≤ c/2) (hz:1≤ z.re)
   (hf:∀ w∈ closedBall z (d/P^2),AnalyticAt ℂ f w)
   (hb:∀ w∈ closedBall z (d/P^2),‖deriv f w‖≤ K*W*P)
   (hl:c*W/P ≤ ‖f z‖):
   ‖iteratedDeriv n (zLR f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:=by
 have hP0:0 < P:=by linarith
 have hr1:d/P^2≤1/4:=by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
 have hMr:(K*W*P)*(d/P^2)≤(c*W/P)/2:=by
   calc
     _=(K*d)*W/P:=by field_simp
     _≤(c/2)*W/P:=divRight_le (mulR_le hKd hW.le) hP0.le
     _=_:=by ring
 have hh:=zLR2 n (by positivity:0 < d/P^2) hr1
   (by positivity:0 < c*W/P) (by positivity:0≤ K*W*P) hz hf hb hl hMr
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma zNS3 {σ t d P η:ℝ} (hσ:1≤σ) (hσ2:σ≤2)
   (hP:1≤ P) (hd:0≤ d) (hd1:d≤1/4) (hdη:d≤η/4)
   {w:ℂ} (hw:w∈ closedBall ((σ:ℂ)+I*t) (d/P^2)):
   1-η/4≤ w.re ∧ ‖w‖+2≤3*(|t|+2):=by
 have hr:d/P^2≤ d:=div_le_self hd (one_le_pow₀ hP)
 have hdist:‖w-((σ:ℂ)+I*t)‖≤ d/P^2:=by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:=re_le_norm (((σ:ℂ)+I*t)-w)
 simp [sub_re,add_re,mul_re,I_re,I_im,norm_sub_rev]
 at hre
 have hnorm:=norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at hnorm
 have hnz:=Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
 simp [add_re,add_im,mul_re,mul_im,I_re,I_im,abs_of_nonneg (by linarith:0≤σ)]
 at hnz
 constructor <;> linarith [abs_nonneg t]
lemma zNL4 (n:ℕ):
   ∃ D:ℝ,0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (zLR χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
 let ε:ℝ:=1/(4*(n+1:ℕ))
 have hε:0 < ε:=by dsimp [ε]; positivity
 have hε1:ε≤1:=by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):=by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:=zNS2 hε hε1
 obtain ⟨K₀,hK₀,hb⟩:=zLU4 (by linarith:0 < ε/2) (by linarith:ε/2≤1/2)
 let K:=K₀*3^ε
 have hK:0 < K:=by dsimp [K]; positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:=by dsimp [d]; positivity
 have hd1:d≤1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d≤ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d≤ c/2:=by
   have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤ c/(2*K) at h
   have hh:=mulL_le h hK.le
   have he:K*(c/(2*K))=c/2:=by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:=by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^ε
 have hX:1≤ X:=by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0 < X:=by linarith
 have hP:1≤ P:=one_le_rpow hX hε.le
 have hlow:c*1/P ≤ ‖χ.LFunction (σ+I*t)‖:=by
   have h:=hl q χ hχp hχ σ t hσ hσ2
   change c*X^(-ε)≤_ at h
   simpa only [mul_one,rpow_neg hX0.le,div_eq_mul_inv] using h
 have hbound:∀ w∈ closedBall ((σ:ℂ)+I*t) (d/P^2),‖deriv χ.LFunction w‖≤ K*1*P:=by
   intro w hw
   obtain ⟨hre,hnorm⟩:=zNS3 hσ hσ2 hP hd.le hd1 hdε hw
   have h:=hb q χ hχ w (by linarith)
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2)≤3*X:=by
     dsimp [X]
     nlinarith [mul_nonneg (show (0:ℝ)≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
   calc
     _≤ K₀*((q+2)*(‖w‖+2))^ε:=h
     _≤ K₀*(3*X)^ε:=mulL_le (rpow_le_rpow (by positivity) hn hε.le) hK₀.le
     _=K*1*P:=by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
 have hh:=zLR3 n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (differentiable_LFunction hχ).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:=by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):=by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp [add_im,mul_im,I_re,I_im]
 at hh
 change ‖iteratedDeriv n (zLR χ.LFunction) (σ+I*t)‖≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [mul_rpow (by positivity) (by positivity),rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
def zRK:ℝ → ℂ:= (Ioc 0 1).indicator (fun t => 1-(t:ℂ))
lemma zHM (hs:0<s.re):
   HasMellin zRK s (1/(s*(s+1))):=by
 have h₀:=hasMellin_one_Ioc hs
 have h₁:=hasMellin_cpow_Ioc 1 (by simp; linarith:0<s.re+(1:ℂ).re)
 have hh:=hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(fun t:ℝ => (Ioc 0 1).indicator (fun _:ℝ => (1:ℂ)) t-
     (Ioc 0 1).indicator (fun t:ℝ => (t:ℂ)^(1:ℂ)) t)=zRK:=by
   ext t
   by_cases ht:t∈ Ioc (0:ℝ) 1 <;> simp [zRK,ht]
 rw [he] at hh
 have hs0:s≠0:=by intro h; simp [h] at hs
 have hs1:s+1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have heval:1/s-1/(s+1)=1/(s*(s+1)):=by field_simp; ring
 rwa [heval] at hh
lemma zRK1 (hx:0<x):zRK x=(max (1-x) 0:ℝ):=by
 by_cases hx1:x≤1
 · simp [zRK,Set.mem_Ioc,hx,hx1]
 · simp [zRK,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith:1-x≤(0:ℝ))]
lemma zRK2 (hx:0<x):ContinuousAt zRK x:=by
 have he:zRK =ᶠ[𝓝 x] (fun x:ℝ => ((max (1-x) 0:ℝ):ℂ)):=by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact zRK1 hy
 exact (show ContinuousAt (fun x:ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma zRD1 (hs:1≤ s.re):
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):=by
 have ha:=hs.trans (re_le_norm s)
 have hb:1≤‖s+1‖:=by have h:=re_le_norm (s+1); simp at h; linarith
 have hai:=abs_im_le_norm s
 have hbi:|s.im|≤‖s+1‖:=by simpa using abs_im_le_norm (s+1)
 have hp:=one_le_mul_of_one_le_of_one_le ha hb
 have hpi:s.im^2≤‖s‖*‖s+1‖:=by simpa only [←sq,sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 nlinarith
lemma zRD2 (hσ:1≤σ):
   VerticalIntegrable (fun s:ℂ => 1/(s*(s+1))) σ:=by
 have hne (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have hne1 (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have hm:Continuous (fun t:ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (hne t) (hne1 t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:=zRD1 (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma zRK3 (hσ:1≤σ) (hx:0<x):
   mellinInv σ (fun s:ℂ => 1/(s*(s+1))) x=zRK x:=by
 have hσ0:(0:ℝ)<σ:=by linarith
 have hm (t:ℝ):mellin zRK (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)):=
   (zHM (by simpa using hσ0)).2
 have hF:VerticalIntegrable (mellin zRK) σ:=by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact zRD2 hσ
 rw [←mellinInv_mellin_eq σ zRK hx (zHM (by simpa using hσ0)).1 hF
   (zRK2 hx)]
 simp only [mellinInv,hm]
open Complex Filter Topology
lemma zPL4 (n:ℕ):
   ∃ D:ℝ,0 < D ∧ ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (zLR (zPR (1:zDC 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):=by
 let ε:ℝ:=1/(4*(n+1:ℕ))
 have hε:0 < ε:=by dsimp [ε]; positivity
 have hε1:ε≤1:=by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):=by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:=zPS3 hε hε1
 obtain ⟨K₀,hK₀,hb⟩:=zPD1 hε hε1
 let K:=3*K₀*3^ε
 have hK:0 < K:=by dsimp [K]; positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:=by dsimp [d]; positivity
 have hd1:d≤1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d≤ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d≤ c/2:=by
   have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤ c/(2*K) at h
   have hh:=mulL_le h hK.le
   have he:K*(c/(2*K))=c/2:=by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:=by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro σ t hσ hσ2
 let X:ℝ:= (|t|+2)
 let P:ℝ:=X^ε
 have hX:1≤ X:=by dsimp [X]; linarith [abs_nonneg t]
 have hX0:0 < X:=by linarith
 have hP:1≤ P:=one_le_rpow hX hε.le
 have hlow:c*(|t|+2)/P ≤ ‖zPR (1:zDC 1) (σ+I*t)‖:=hl σ t hσ hσ2
 have hbound:∀ w∈ closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (zPR (1:zDC 1)) w‖≤ K*(|t|+2)*P:=by
   intro w hw
   obtain ⟨hre,hnorm⟩:=zNS3 hσ hσ2 hP hd.le hd1 hdε hw
   have h:=hb w hre
   calc
     _≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:=h
     _≤ K₀*(3*X)*(3*X)^ε:=by gcongr
     _=K*(|t|+2)*P:=by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
 have hh:=zLR3 n hP (by positivity:0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (zPR1 (1:zDC 1)).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:=by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):=by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp [add_im,mul_im,I_re,I_im]
 at hh
 change ‖iteratedDeriv n (zLR (zPR (1:zDC 1))) (σ+I*t)‖≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
lemma zPL5 (n:ℕ):
   ∃ D:ℝ,0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     χ.IsPrimitive → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (zLR (zPR χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
 obtain ⟨D₀,hD₀,h₀⟩:=zNL4 n
 obtain ⟨D₁,hD₁,h₁⟩:=zPL4 n
 refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
 intro q _ χ hχp σ t hσ hσ2
 have hq:1≤((q:ℝ)+2)^(1/2:ℝ):=one_le_rpow (by linarith [cast_nonneg (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 · subst χ
   have hq1:q=1:=by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
   subst q
   have hq':1≤((1:ℝ)+2)^(1/2:ℝ):=by simpa only [cast_one] using hq
   have hb:=h₁ σ t hσ hσ2
   apply hb.trans
   have hc:D₁≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):=by
     calc
       D₁≤ max D₀ D₁:=le_max_right _ _
       _≤_:=le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
   simpa only [cast_one] using mulR_le hc (by positivity:0≤(|t|+2)^(-(3/2:ℝ)))
 · have hb:=h₀ q χ hχp hχ σ t hσ hσ2
   simp only [zPR,hχ,ite_false]
   apply hb.trans
   exact mulR_le (mulR_le (le_max_left _ _) (by positivity)) (by positivity)
lemma zLR4 (χ:zDC q)
   {s:ℂ} (hs:1≤ s.re):AnalyticAt ℂ (zLR (zPR χ)) s:=by
 have h₀:s≠0:=by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:=by
   intro h
   have hh:=congrArg Complex.re h
   simp at hh
   linarith
 exact (zPL2 χ (zPR2 χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma zAA {f:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ):
   AnalyticAt ℂ (iteratedDeriv n f) z:=by
 induction n with
 | zero => simpa using h
 | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
lemma zVC1 {f:ℂ → ℂ} {z a:ℂ} (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)):
   ContDiff ℝ ⊤ (fun t:ℝ => f (z+a*t)):=by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (fun t:ℝ => (t:ℂ)) t:=Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma zVI1 {f:ℂ → ℂ} {z a:ℂ} (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) (n:ℕ):
   iteratedDeriv n (fun t:ℝ => f (z+a*t)) =
     fun t:ℝ => a^n*iteratedDeriv n f (z+a*t):=by
 induction n with
 | zero => ext t; simp
 | succ n ih =>
   rw [iteratedDeriv_succ,ih]
   funext t
   have ha:HasDerivAt (fun t:ℝ => z+a*t) a t:=by
     convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
   have hd:= ((zAA (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
def zDM3 (t:ℝ):ℝ:= (1+|t|)^(-(3/2:ℝ))
lemma zDM4:Integrable zDM3:=by
 change Integrable (fun t:ℝ => (1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_absR] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma zIO {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤ M*zDM3 t):Integrable g:=by
 exact (zDM4.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma zIN {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤ M*zDM3 t):
   ∫ t,‖g t‖≤ M*(∫ t,zDM3 t):=by
 rw [←integral_const_mul]
 exact integral_mono (zIO hg hb).norm
   (zDM4.const_mul M) hb
lemma zFI {g:ℝ → ℂ} (hg:ContDiff ℝ ⊤ g)
   (hi:∀ n:ℕ,Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
   (hb:(∫ t,‖iteratedDeriv n g t‖)≤ M) (hu:0 < |u|):
   ‖𝓕⁻ g u‖≤ M/|u|^n:=by
 have he:=congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
 have hn:=VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
   (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖≤_ at hn
 have hn':=hn.trans hb
 rw [he,norm_smul,norm_pow] at hn'
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:=by simp [norm_real,norm_eq_absR,abs_of_pos pi_pos]
 simp only [Complex.ofReal_neg] at hn'
 rw [hc] at hn'
 rw [Real.fourierInv_eq_fourier_neg]
 apply (le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:ℝ)≤2*Real.pi:=by linarith [Real.pi_gt_three]
 have hpow:|u|^n≤(2*Real.pi*|u|)^n:=by
   gcongr
   exact le_mul_of_one_le_left hu.le hπ
 nlinarith [mulR_le hpow (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma zMI (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ):
   mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x:=by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma zMI1 (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ):
   mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*zRK ((n:ℝ)*y):=by
 by_cases hn:n=0
 · simp [hn,mellinInv]
 rw [if_neg hn]
 have hi:=zRK3 hσ (mul_pos (cast_posN.mpr (pos_of_ne_zeroN hn)) hy)
 rw [←hi]
 simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,real_smul]
 rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
 congr 1
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with t
 rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (cast_nonneg n) hy.le]
 simp only [ofReal_natCast,Complex.cpow_neg]
 ring
lemma zRI (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ):
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:=by
 simp only [norm_mul,norm_div,norm_one,norm_cpow_eq_rpow_re_of_pos hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma zRI1 (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)):
   (∀ n:ℕ,Integrable (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
   Summable (fun n:ℕ => ∫ t:ℝ,‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
 have hc (n:ℕ):Continuous (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):=by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:=by
     intro hh; have:=congrArg Complex.re hh; simp at this; linarith
   have hz1 (t:ℝ):(σ:ℂ)+t*I+1≠0:=by
     intro hh; have:=congrArg Complex.re hh; simp at this; linarith
   have hd:Continuous (fun t:ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):=by fun_prop
   have he:Continuous (fun t:ℝ => -((σ:ℂ)+t*I)):=by fun_prop
   apply (he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).mul
   apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
   by_cases hn:n=0
   · simpa [hn] using (continuous_const:Continuous (fun _t:ℝ => (0:ℂ)))
   · simp only [LSeries.term_of_ne_zero hn]
     apply continuous_const.div
     · exact (show Continuous (fun t:ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
         (.inl (cast_ne_zero.mpr hn))
     · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (cast_ne_zero.mpr hn))
 have hnorm (n:ℕ):Integrable (fun t:ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
   simp_rw [zRI hy]
   exact (zRD2 hσ).norm.const_mul _
 refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n),?_⟩
 simp_rw [zRI hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma zMI2 (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)):
   mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ,if n=0 then 0 else a n*zRK ((n:ℝ)*y):=by
 obtain ⟨hi,hs⟩:=zRI1 hσ hy a ha
 have he:=integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←tsum_mul_left]
 rw [←he,←tsum_mul_left]
 apply tsum_congr
 intro n
 exact zMI1 hσ hy a n
def zRS13 (a:ℕ → ℂ) (x:ℝ):ℂ:=
 ∑ n∈ IocF 0 ⌊x⌋₊,a n*(1-(n:ℂ)/(x:ℂ))
lemma zRK4 (hx:0<x) (a:ℕ → ℂ):
   (∑' n:ℕ,if n=0 then 0 else a n*zRK ((n:ℝ)*(1/x)))=zRS13 a x:=by
 classical
 rw [tsum_eq_sum (s:=IocF 0 ⌊x⌋₊)]
 · apply sum_congr rfl
   intro n hn
   obtain ⟨hn0,hnx⟩:=memIocF.mp hn
   have hn0':(0:ℝ)<n:=by exact_mod_cast hn0
   have hnx':= (le_floor_iff hx.le).mp hnx
   have hm0:=mul_pos hn0' (one_div_pos.mpr hx)
   have hm1:(n:ℝ)*(1/x)≤1:=by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
   rw [if_neg (by omega:n≠0),zRK,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈ Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
   push_cast
   ring
 · intro n hn
   by_cases hn0:n=0
   · simp [hn0]
   have hnx:x<(n:ℝ):=by
     have hnot:¬n≤⌊x⌋₊:=by intro h; exact hn (memIocF.mpr ⟨pos_of_ne_zeroN hn0,h⟩)
     exact lt_of_not_ge (fun h => hnot ((le_floor_iff hx.le).mpr h))
   have hm1:¬(n:ℝ)*(1/x)≤1:=by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
   rw [if_neg hn0,zRK,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]
lemma zRS14 (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)):
   mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=zRS13 a x:=by
 rw [zMI2 hσ (one_div_pos.mpr hx) a ha,zRK4 hx]
open Complex Real Set MeasureTheory Filter Topology
def zPR4 (y:ℝ):ℂ:=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*zRK y-zRK y)
lemma zHM1 (hs:1<s.re):
   HasMellin zPR4 s (1/((s-1)*s*(s+1))):=by
 have h₀:=zHM (s:=s) (by linarith)
 have h₁:=zHM (s:=s+(-1)) (by simp; linarith)
 have hshift:=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:=mellin_cpow_smul zRK s (-1)
 have hh:=hasMellin_sub hshift h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have hhalf:=hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at hhalf
 have he:(1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):=by
   have hs0:s≠0:=by intro h; simp [h] at hs; norm_num at hs
   have hs1:s-1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
   have hs2:s+1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
   rw [show s+-1+1=s by ring,←sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [hs0,hs1,hs2]
   ring
 rw [he] at hhalf
 change HasMellin (fun t:ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*zRK t-zRK t)) s _
 simpa only [smul_eq_mul] using hhalf
lemma zPR5 (hy:0<y):
   ContinuousAt zPR4 y:=by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (zRK2 hy)
 apply ContinuousAt.mul _ (zRK2 hy)
 simp only [Complex.cpow_neg_one]
 have hr:ContinuousAt (fun t:ℝ => (t:ℂ)) y:=continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma zPR6 (hσ:1<σ):
   VerticalIntegrable (fun s:ℂ => 1/((s-1)*s*(s+1))) σ:=by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:=by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:=congrArg Complex.re h; simp at this; linarith
     · intro h; have:=congrArg Complex.re h; simp at this; linarith
   · intro h; have:=congrArg Complex.re h; simp at this; linarith
 have hc:Continuous (fun t:ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=
   continuous_const.div (by fun_prop) hn
 apply ((zRD2 hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1 ≤ ‖(σ:ℂ)+t*I-1‖:=by simpa using re_le_norm ((σ:ℂ)+t*I-1)
 have hh:1/‖(σ:ℂ)+t*I-1‖≤1/(σ-1):=one_div_le_one_div_of_le (by linarith) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using mulR_le hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma zPR7 (hσ:1<σ) (hy:0<y):
   mellinInv σ (fun s:ℂ => 1/((s-1)*s*(s+1))) y=zPR4 y:=by
 have hm (t:ℝ):mellin zPR4 (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)):=
   (zHM1 (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin zPR4) σ:=by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact zPR6 hσ
 rw [←mellinInv_mellin_eq σ zPR4 hy
   (zHM1 (by simpa using hσ)).1 hf (zPR5 hy)]
 simp only [mellinInv,hm]
lemma zPR8 (hx:1≤ x):
   zPR4 (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):=by
 have hx0:0<x:=by linarith
 have hy:=one_div_pos.mpr hx0
 have hy1:= (div_le_one hx0).mpr hx
 rw [zPR4,zRK1 hy,max_eq_left (by linarith:0≤1-1/x)]
 simp only [Complex.cpow_neg_one,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn:=ofReal_ne_zero.mpr hx0.ne'
 field_simp
 ring
lemma zMI3 (hy:0<y) {f:ℂ → ℂ}
   (hf:VerticalIntegrable f σ):
   Integrable (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):=by
 have he:Continuous (fun t:ℝ => -((σ:ℂ)+t*I)):=by fun_prop
 have hc:=he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp [norm_mul,norm_cpow_eq_rpow_re_of_pos hy,neg_re,add_re,mul_re,I_re,I_im]
lemma zMI4 (hy:0<y) {f g:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ):
   mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y:=by
 simp only [mellinInv,smul_eq_mul,real_smul,mul_add]
 rw [integral_add (zMI3 hy hf) (zMI3 hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
def zLR5 (χ:zDC q)
   (σ t:ℝ):ℂ:=zLR (zPR χ) (σ+2*π*t*I)
lemma zLR6 (χ:zDC q)
   {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (zLR5 χ σ):=by
 have h:∀ t:ℝ,AnalyticAt ℂ (zLR (zPR χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
   intro t
   apply zLR4
   simpa using hσ
 convert zVC1 h using 1
 ext t
 dsimp [zLR5]
 congr 1
 ring
lemma zLR7 (χ:zDC q)
   {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ):
   iteratedDeriv n (zLR5 χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (zLR (zPR χ)) (σ+2*π*t*I):=by
 have h:∀ t:ℝ,AnalyticAt ℂ (zLR (zPR χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
   intro t
   apply zLR4
   simpa using hσ
 have he:zLR5 χ σ=(fun t:ℝ => zLR (zPR χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):=by
   ext t
   dsimp [zLR5]
   congr 1
   ring
 simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (zVI1 h n) t
lemma zLR8 (n:ℕ):
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ.IsPrimitive →
     ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (zLR5 χ σ) t‖ ≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*zDM3 t:=by
 obtain ⟨D,hD,hb⟩:=zPL5 n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ hσ2
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):=by push_cast; ring
 rw [zLR7 χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:=by simp [abs_of_pos pi_pos]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ))≤ zDM3 t:=by
   dsimp [zDM3]
   apply rpow_le_rpow_of_nonpos (by positivity)
   · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
     norm_num
     nlinarith [abs_nonneg t,pi_gt_three]
   · norm_num
 calc
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))):=
     mulL_le (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*zDM3 t):=by gcongr
   _=_:=by ring
lemma zLR9 (χ:zDC q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) (n:ℕ):
   Integrable (iteratedDeriv n (zLR5 χ σ)):=by
 obtain ⟨D,hD,hb⟩:=zLR8 n
 exact zIO
   ((zLR6 χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ hσ2)
lemma zLR10 (n:ℕ):
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ.IsPrimitive →
     ∀ σ x:ℝ,1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (zLR (zPR χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(lnR x)^n:=by
 obtain ⟨D,hD,hb⟩:=zLR8 n
 let J:ℝ:= ∫ t,zDM3 t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have hx0:0<x:=by linarith
 have hlog:=log_posR hx
 have hi:=zLR9 χ hp hσ hσ2
 have hg:=zLR6 χ hσ
 have hb':=
   zIN (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
 have hf:=zFI hg hi n hb' (u:=lnR x) (by rwa [abs_of_pos hlog])
 rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
   norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
 have he:-(lnR (1/x))=lnR x:=by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (zLR5 χ σ) (lnR x)‖≤_
 rw [one_div,Real.inv_rpow hx0.le,←rpow_neg hx0.le,neg_neg]
 have hJ:J ≤ |J|+1:=by linarith [le_abs_self J]
 have hfac:0≤ D*((q:ℝ)+2)^(1/2:ℝ):=by positivity
 calc
   _≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|lnR x|^n):=mulL_le hf (by positivity)
   _≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(lnR x)^n):=by
     rw [abs_of_pos hlog]
     gcongr
   _=_:=by ring
open Complex Real Set MeasureTheory Filter Topology
def zPC26 {q:ℕ} (χ:zDC q) (n:ℕ):ℂ:=
 χ (n:ZMod q)*(mangoldt n:ℂ)
def zCM6 {q:ℕ} (χ:zDC q):ℂ:=by
 classical
 exact if χ=1 then 1 else 0
lemma zCM7 {q:ℕ} (χ:zDC q):‖zCM6 χ‖≤1:=by
 unfold zCM6
 split_ifs <;> norm_num
lemma zPC27 {q:ℕ} (χ:zDC q) {s:ℂ} (hs:1<s.re):
   LSeriesSummable (zPC26 χ) s:=DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma zPC28 (χ:zDC q) (n:ℕ):
   ‖zPC26 χ n‖≤ lnR n:=by
 rw [zPC26,norm_mul,norm_real,norm_eq_absR,
   abs_of_nonneg vonMangoldt_nonneg]
 exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma zPR9 (χ:zDC q) {s:ℂ} (hs:1<s.re):
   LSeries (zPC26 χ) s/(s*(s+1))=
     zLR (zPR χ) s+zCM6 χ*(1/((s-1)*s*(s+1))):=by
 have he:=zPL3 χ hs
 change zPL1 χ s=LSeries (zPC26 χ) s-_ at he
 have hlog:zLR (zPR χ) s=zPL1 χ s/(s*(s+1)):=rfl
 have hs0:s≠0:=by intro h; simp [h] at hs; norm_num at hs
 have hs1:s-1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have hs2:s+1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 rw [hlog,he,zCM6]
 split_ifs <;> field_simp <;> ring
lemma zLR11 (χ:zDC q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2):
   VerticalIntegrable (zLR (zPR χ)) σ:=by
 have hπ:(2*π:ℝ)≠0:=by positivity
 have hi:= (zLR9 χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(fun t:ℝ => zLR5 χ σ ((2*π)⁻¹*t))=
     (fun t:ℝ => zLR (zPR χ) (σ+t*I)):=by
   ext t
   dsimp [zLR5]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma zPR10 (χ:zDC q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (hσ2:σ≤2) (hx:0<x):
   mellinInv σ (zLR (zPR χ)) (1/x)=
     zRS13 (zPC26 χ) x-zCM6 χ*zPR4 (1/x):=by
 have he:zRS13 (zPC26 χ) x=
     mellinInv σ (zLR (zPR χ)) (1/x)+zCM6 χ*zPR4 (1/x):=by
   rw [←zRS14 hσ.le hx _ (zPC27 χ (by simpa using hσ))]
   calc
     _=mellinInv σ (fun s => zLR (zPR χ) s+
         zCM6 χ*(1/((s-1)*s*(s+1)))) (1/x):=by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [zPR9 χ (by simpa using hσ)]
     _=mellinInv σ (zLR (zPR χ)) (1/x)+
         mellinInv σ (fun s => zCM6 χ*(1/((s-1)*s*(s+1)))) (1/x):=
       zMI4 (one_div_pos.mpr hx)
         (zLR11 χ hp hσ.le hσ2) ((zPR6 hσ).const_mul _)
     _=_:=by rw [zMI,zPR7 hσ (one_div_pos.mpr hx)]
 linear_combination -he
lemma zPR11 (n:ℕ):
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ.IsPrimitive →
     ∀ σ x:ℝ,1<σ → σ≤2 → 1<x →
       ‖zRS13 (zPC26 χ) x-zCM6 χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(lnR x)^n+1:=by
 obtain ⟨D,hD,hb⟩:=zLR10 n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have he:=zPR10 χ hp hσ hσ2 (by linarith:0<x)
 rw [zPR8 hx.le] at he
 have he':zRS13 (zPC26 χ) x-zCM6 χ*(x:ℂ)/2=
     mellinInv σ (zLR (zPR χ)) (1/x)+zCM6 χ*((-1+1/(2*x):ℝ):ℂ):=by
   push_cast at he ⊢
   linear_combination -he
 rw [he']
 apply (norm_add_le _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
 rw [norm_mul,norm_real,norm_eq_absR]
 have ht:|-1+1/(2*x)|≤1:=by
   rw [abs_le]
   have hx0:0<x:=by linarith
   have ht0:0≤1/(2*x):=by positivity
   have ht1:1/(2*x)≤1:= (div_le_one (by positivity)).mpr (by linarith)
   constructor <;> linarith
 exact (mul_le_mul (zCM7 χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
def zWP (a:ℕ → ℂ) (x:ℝ):ℂ:=
 ∑ n∈ IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n
lemma zWP1 (hh:0≤ h) (a:ℕ → ℂ):
   zWP a (x+h)-zWP a x=
     (h:ℂ)*(∑ n∈ IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n:=by
 classical
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:=floor_mono (by linarith)
 have he:IocF 0 ⌊x+h⌋₊=IocF 0 ⌊x⌋₊ ∪ IocF ⌊x⌋₊ ⌊x+h⌋₊:=by
   ext n
   simp only [memIocF,mem_unionF]
   omega
 have hd:Disjoint (IocF 0 ⌊x⌋₊) (IocF ⌊x⌋₊ ⌊x+h⌋₊):=by
   rw [disjoint_leftF]
   intro n h₁ h₂
   simp only [memIocF] at h₁ h₂
   omega
 unfold zWP
 rw [he,sum_union hd]
 have hs:(∑ n∈ IocF 0 ⌊x⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n)=
     (h:ℂ)*(∑ n∈ IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈ IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n:=by
   rw [mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro n _
   push_cast
   ring
 rw [hs]
 ring
lemma zWP2 {x h L:ℝ} (hx:0≤ x) (hh:0≤ h) (hL:0≤ L)
   (a:ℕ → ℂ) (ha:∀ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤ L):
   ‖∑ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤(h+1)*(h*L):=by
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:=floor_mono (by linarith)
 have hn (n:ℕ) (hn:n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊):
     0≤ x+h-(n:ℝ)∧x+h-(n:ℝ)≤ h:=by
   obtain ⟨h₁,h₂⟩:=memIocF.mp hn
   have hlo:x<(n:ℝ):=by
     have hn':(⌊x⌋₊:ℝ)+1≤ n:=by exact_mod_cast h₁
     linarith [lt_floor_add_one x]
   have hup:(n:ℝ)≤ x+h:= (le_floor_iff (by linarith)).mp h₂
   constructor <;> linarith
 have hc:((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)≤ h+1:=by
   rw [Nat.card_Ioc,cast_subN hfloor]
   have hlo:=lt_floor_add_one x
   have hup:=floor_le (by linarith:0≤ x+h)
   linarith
 calc
   _≤∑ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:=norm_sum_le _ _
   _≤∑ _n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,h*L:=by
     apply sum_le_sum
     intro n hn'
     rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hn n hn').1]
     exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
   _=((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):=by simp
   _≤_:=mulR_le hc (mul_nonneg hh hL)
lemma zPU {x h L:ℝ} (hx:0≤ x) (hh:0<h) (hL:0≤ L)
   (a:ℕ → ℂ) (δ:ℂ) (ha:∀ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤ L):
   ‖(∑ n∈ IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖zWP a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖zWP a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:=by
 let T:= ∑ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):=zWP a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈ IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:=by
   have hd:=zWP1 (x:=x) hh.le a
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑ n∈ IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
   calc
     _ = ‖(h:ℂ)*((∑ n∈ IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))‖:=by rw [norm_mul,norm_real,norm_eq_absR,abs_of_pos hh]
     _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:=congrArg norm he
     _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖:=
       (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
     _≤_:=by
       have hT:=zWP2 hx hh.le hL a ha
       have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:=by simp [norm_pow,norm_real,norm_eq_absR,abs_of_pos hh]
       rw [hδ]
       exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [mul_comm _ h,mul_comm _ h,hd]
 exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma zWP3 (a:ℕ → ℂ) {x:ℝ} (hx:0<x):
   zWP a x=(x:ℂ)*zRS13 a x:=by
 unfold zWP zRS13
 rw [mul_sum]
 apply sum_congr rfl
 intro n hn
 have hx0:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma zRO (hx:1<x):
   x^(1+1/lnR x)=Real.exp 1*x:=by
 have hx0:0<x:=by linarith
 have hlog:= (log_posR hx).ne'
 rw [rpow_add hx0,rpow_one,rpow_def_of_pos hx0]
 rw [mul_one_div_cancel hlog]
 ring
lemma zPW (a:ℝ):
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ.IsPrimitive →
     ∀ x:ℝ,1<x → 1≤ lnR x →
       ‖zWP (zPC26 χ) x-zCM6 χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(lnR x)^(-a)+x:=by
 obtain ⟨D,hD,hb⟩:=zPR11 ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have hx0:0<x:=by linarith
 have hlog:=log_posR hx
 have hσ:1<1+1/lnR x:=by linarith [one_div_pos.mpr hlog]
 have hσ2:1+1/lnR x≤2:=by
   have:1/lnR x≤1:= (div_le_one hlog).mpr hL
   linarith
 have he:zWP (zPC26 χ) x-zCM6 χ*(x:ℂ)^2/2=
     (x:ℂ)*(zRS13 (zPC26 χ) x-zCM6 χ*(x:ℂ)/2):=by
   rw [zWP3 _ hx0]
   ring
 rw [he,norm_mul,norm_real,norm_eq_absR,abs_of_pos hx0]
 calc
   _≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/lnR x)/(lnR x)^⌈a⌉₊+1):=
     mulL_le (hb q χ hp _ x hσ hσ2 hx) hx0.le
   _=D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(lnR x)^(-(⌈a⌉₊:ℝ))+x:=by
     rw [zRO hx,rpow_neg hlog.le,rpow_natCast]
     ring
   _≤_:=by
     have hn:=le_ceil a
     gcongr
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
lemma zPC29 (A B:ℝ) (hA:0<A) (hB:0<B):
   ∃ M:ℝ,0<M ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ.IsPrimitive →
     ∀ x:ℝ,2≤ x → 1≤ lnR x → (lnR x)^(2*A+2)≤ x →
       (q:ℝ)≤(lnR x)^B →
       ‖zPC1 x χ‖≤ M*x*(lnR x)^(-A):=by
 obtain ⟨D,hD,hb⟩:=zPW (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL hpower hq
 let L:=lnR x
 let K:=A+2
 let a:=B+2*A+2
 let Q:= ((q:ℝ)+2)^(1/2:ℝ)
 let h:=x/L^K
 have hx0:0<x:=by linarith
 have hx1:1<x:=by linarith
 have hL0:0<L:=lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:=by dsimp [K]; linarith
 have ha:0<a:=by dsimp [a]; linarith
 have hpK:0<L^K:=rpow_pos_of_pos hL0 _
 have hh0:0<h:=div_pos hx0 hpK
 have hK1:1≤ L^K:=one_le_rpow hL hK.le
 have hhx:h≤ x:= (div_le_self hx0.le hK1)
 have hKh:L^K≤ x:=by
   apply (rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
   exact hpower
 have hh1:1≤ h:= (le_div_iff₀ hpK).mpr (by simpa using hKh)
 have hyx:x≤ x+h:=by linarith
 have hy:1<x+h:=by linarith
 have hy2:x+h≤2*x:=by linarith
 have hLy:L≤ lnR (x+h):=log_le_log hx0 hyx
 have hLy1:1≤ lnR (x+h):=hL.trans hLy
 have hLy2:lnR (x+h)≤2*L:=by
   calc
     _≤ lnR (x^2):=log_le_log (by linarith) (by nlinarith)
     _=_:=by rw [log_powR]; rfl
 have hQ0:0≤ Q:=by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:=by
   have hq2:1≤(q:ℝ)+2:=by have:=cast_nonneg (α:=ℝ) q; linarith
   have hqpow:Q≤(q:ℝ)+2:=by
     simpa only [rpow_one] using
       rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
   have hLB:1≤ L^B:=one_le_rpow hL hB.le
   linarith
 let E (y:ℝ):= ‖zWP (zPC26 χ) y-zCM6 χ*(y:ℂ)^2/2‖
 have hEx:E x≤ D*Q*x^2*L^(-a)+x:=hb q χ hp x hx1 hL
 have hEy:E (x+h)≤4*D*Q*x^2*L^(-a)+2*x:=by
   calc
     _≤ D*Q*(x+h)^2*(lnR (x+h))^(-a)+(x+h):=hb q χ hp (x+h) hy hLy1
     _≤ D*Q*(2*x)^2*L^(-a)+2*x:=by
       apply add_le_add _ hy2
       apply mul_le_mul _ (rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _=_:=by ring
 have hcoeff (n:ℕ) (hn:n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊):
     ‖zPC26 χ n‖≤2*L:=by
   have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by have:= (memIocF.mp hn).1; omega)
   have hnx:(n:ℝ)≤ x+h:= (le_floor_iff (by linarith:0≤ x+h)).mp (memIocF.mp hn).2
   exact (zPC28 χ n).trans ((log_le_log hn0 hnx).trans hLy2)
 have heq:zPC1 x χ=
     (∑ n∈ IocF 0 ⌊x⌋₊,zPC26 χ n)-zCM6 χ*(x:ℂ):=by
   classical
   simp only [zPC1,zPC,zPC26,zCM6]
   split_ifs <;> simp
 rw [heq]
 have hu:=zPU hx0.le hh0 (show 0≤2*L by positivity)
   (zPC26 χ) (zCM6 χ) hcoeff
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖zCM6 χ‖*h/2 at hu
 have hδ:‖zCM6 χ‖*h/2≤ h:=by
   have:=mulR_le (zCM7 χ) hh0.le
   linarith
 have htail:(h+1)*(2*L)≤4*h*L:=by nlinarith
 have herr:(E (x+h)+E x)/h≤15*D*x*L^(-A)+3*x*L^(-A):=by
   calc
     _≤(5*D*Q*x^2*L^(-a)+3*x)/h:=by
       apply divRight_le _ hh0.le
       linarith
     _≤(5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:=by gcongr
     _=(15*D*L^B*x^2*L^(-a)+3*x)/h:=by ring
     _=15*D*x*L^(-A)+3*L^K:=by
       dsimp [h]
       rw [div_eq_mul_inv,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):=by
         rw [←rpow_add hL0,←rpow_add hL0]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _≤_:=by
       have ht:L^K≤ x*L^(-A):=by
         calc
           _=L^(2*A+2)*L^(-A):=by rw [←rpow_add hL0]; congr 1; dsimp [K]; ring
           _≤_:=mulR_le hpower (by positivity)
       nlinarith [ht]
 have hsmall:h≤ x*L^(-A):=by
   dsimp [h]
   rw [div_eq_mul_inv,←rpow_neg hL0.le]
   exact mulL_le
     (rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
 have htail':4*h*L≤4*x*L^(-A):=by
   calc
     _=4*x*L^(1-K):=by
       dsimp [h]
       rw [div_eq_mul_inv,Real.rpow_sub hL0,rpow_one]
       ring
     _≤_:=mulL_le
       (rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
 calc
   _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖zCM6 χ‖*h/2:=hu
   _≤(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A):=
     add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
   _=_:=by ring
lemma zSW1:zSW:=by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:=zPC29 A B hA hB
 have hevent:∀ᶠ x:ℝ in atTop,2≤ x∧1≤ lnR x∧(lnR x)^(2*A+2)≤ x:=by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     zEL (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx hex hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact log_le_log (Real.exp_pos _) hex
 obtain ⟨x₀,hx₀⟩:=eventually_atTop.mp hevent
 refine ⟨M,hM,max x₀ 2,by have:=le_max_right x₀ (2:ℝ); linarith,?_⟩
 intro x hx d hd hdlog χ hχ
 let:NeZero d:= ⟨ne_of_gt hd⟩
 obtain ⟨hx2,hlog,hpower⟩:=hx₀ x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x hx2 hlog hpower hdlog
lemma zBV2:zBV:=
 zBV1 zSW1
end LargePrimeGaps
end OAI
open Finset Real Filter
open OAI.LargePrimeGaps
open scoped ArithmeticFunction
namespace PrimeCluster
lemma zCE1 (hx:2≤ x) {q c:ℕ} (hc:c < q)
   (hcop:c.Coprime q):
   |(∑ p∈(range (⌊x⌋₊+1)).filter (fun p => p.Prime∧p % q=c),lnR p) -
       x/q.totient|≤(zEE x q:ℝ)+2*√x*lnR x:=by
 classical
 let s:= (Ioc 0 ⌊x⌋₊).filter (fun n => n % q=c)
 let P:= (range (⌊x⌋₊+1)).filter (fun p => p.Prime∧p % q=c)
 have hP:s.filter Nat.Prime=P:=by
   ext n
   simp [s,P]
   constructor
   · rintro ⟨⟨⟨_,hb⟩,hm⟩,hp⟩
     exact ⟨by omega,hp,hm⟩
   · rintro ⟨hb,hp,hm⟩
     exact ⟨⟨⟨hp.pos,by omega⟩,hm⟩,hp⟩
 have hsum:∑ n∈ s.filter Nat.Prime,mangoldt n =
     ∑ p∈ P,lnR p:=by
   apply sum_congr hP
   intro p hp
   exact ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2.1
 let D:= ∑ n∈ s.filter (fun n => ¬ n.Prime),mangoldt n
 have hD:D≤2*√x*lnR x:=by
   refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:=x) (by linarith))
   rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
   exact sum_le_sum_of_subset_of_nonneg
     (fun n hn => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
     (fun n _ _ => vonMangoldt_nonneg)
 have hD0:0≤ D:=sum_nonneg fun n _ => vonMangoldt_nonneg
 have hsplit:(∑ p∈ P,lnR p)+D =
     zRP mangoldt ⌊x⌋₊ q c:=by
   rw [← hsum]
   exact sum_filter_add_sum_filter_not s Nat.Prime _
 have hsup:|zRP mangoldt ⌊x⌋₊ q c-x/q.totient| ≤
     (zEE x q:ℝ):=by
   have h:=Finset.le_sup (f:=fun r => if Nat.Coprime r q then
     NNReal.mk |zRP mangoldt ⌊x⌋₊ q r-x/q.totient|
       (abs_nonneg _) else 0) (mem_range.mpr hc)
   simpa only [if_pos hcop,NNReal.coe_mk,zEE] using NNReal.coe_le_coe.mpr h
 rw [abs_le] at hsup ⊢
 constructor <;> linarith only [hsup.1,hsup.2,hsplit,hD,hD0]
end PrimeCluster
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {D z m r : ℕ} {S B : Finset ℕ}

def den (S : Finset ℕ) := ∏ p ∈ S, p

lemma den_pos (h : ∀ p ∈ S, Nat.Prime p) : 0 < den S :=
  prod_pos fun p hp => (h p hp).pos

lemma den_pr (h : ∀ p ∈ S, Nat.Prime p) : (den S).primeFactors = S :=
  Nat.primeFactors_prod h

lemma den_dvd (h : ∀ p ∈ S, Nat.Prime p) : den S ∣ m ↔ ∀ p ∈ S, p ∣ m :=
  ⟨fun hd _ hp => (dvd_prod_of_mem id hp).trans hd,
    prod_primes_dvd _ (fun p hp => (h p hp).prime)⟩

lemma prime3 {n : ℕ} (h : n % 4 = 3) : ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    rw [hk,Nat.mul_mod] at h
    by_cases h3 : p % 4 = 3
    · exact ⟨p,hp,h3,hk ▸ dvd_mul_right _ _⟩
    have hk3 : k % 4 = 3 := by
      have := Nat.mod_lt p (by decide : 0 < 4)
      interval_cases b : p % 4 <;> omega
    have hlt : k < n := by
      rw [hk]
      exact lt_mul_of_one_lt_left (by omega) hp.one_lt
    obtain ⟨q,hq,hq3,hd⟩ := ih k hlt hk3
    exact ⟨q,hq,hq3,hk ▸ dvd_mul_of_dvd_right hd _⟩

lemma den_mod (h : ∀ p ∈ S, p % 4 = 3) :
    den S % 4 = if Even S.card then 1 else 3 := by
  unfold den
  induction S using Finset.induction_on with
  | empty => norm_num
  | @insert p S hp ih =>
    rw [prod_insert hp,card_insert_of_notMem hp,Nat.mul_mod,
      h p (mem_insert_self _ _),ih (fun q hq => h q (mem_insert_of_mem hq))]
    by_cases he : Even S.card <;> simp [Nat.even_add_one,he]

def legal (D : ℕ) (S : Finset ℕ) : Prop :=
  ∀ r ∈ S, let t := S.filter (r ≤ ·)
           Even t.card → den t * r ≤ D

def coeff (D : ℕ) (S : Finset ℕ) : ℝ :=
  if legal D S then (-1) ^ S.card else 0

def lower (D : ℕ) (B : Finset ℕ) := ∑ S ∈ B.powerset, coeff D S

lemma legal_insert (h : ∀ q ∈ S, r < q) :
    legal D (insert r S) ↔ legal D S ∧ (¬Even S.card → den (insert r S) * r ≤ D) := by
  have hn : r ∉ S := fun hr => lt_irrefl _ (h _ hr)
  have he (q) (hq : q ∈ S) : (insert r S).filter (q ≤ ·) = S.filter (q ≤ ·) := by
    rw [filter_insert,if_neg (not_le.mpr (h _ hq))]
  have hf : (insert r S).filter (r ≤ ·) = insert r S := by
    apply filter_true_of_mem
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact le_rfl
    · exact (h q hq).le
  unfold legal
  simp only
  constructor
  · intro a
    refine ⟨fun q hq => ?_,?_⟩
    · simpa only [he q hq] using a q (mem_insert_of_mem hq)
    · simpa only [hf,card_insert_of_notMem hn,Nat.even_add_one] using a r (mem_insert_self _ _)
  · rintro ⟨a,b⟩ q hq
    rcases mem_insert.mp hq with rfl | hq
    · simpa only [hf,card_insert_of_notMem hn,Nat.even_add_one] using b
    · simpa only [he q hq] using a q hq

lemma den_bound (hd : 1 ≤ D) (hs : ∀ p ∈ S, 0 < p ∧ p ≤ D) (hl : legal D S) :
    den S ≤ D := by
  rcases S.eq_empty_or_nonempty with h | h
  · simpa [h,den] using hd
  let r := S.min' h
  have hr : r ∈ S := S.min'_mem h
  have hm : ∀ q ∈ S, r ≤ q := fun q hq => S.min'_le _ hq
  by_cases he : Even S.card
  · have hb := hl r hr
    rw [filter_true_of_mem hm] at hb
    exact (Nat.le_mul_of_pos_right _ (hs r hr).1).trans (hb he)
  let A := S.erase r
  rcases A.eq_empty_or_nonempty with ha | ha
  · have hh : S = {r} := by rw [←insert_erase hr,show S.erase r = ∅ from ha]; rfl
    simpa [hh,den] using (hs r hr).2
  let q := A.min' ha
  have hq : q ∈ A := A.min'_mem ha
  have hrq : r < q := S.min'_lt_of_mem_erase_min' h hq
  have hA : S.filter (q ≤ ·) = A := by
    ext p
    rw [mem_filter,show A = S.erase r from rfl,mem_erase]
    exact ⟨fun hp => ⟨ne_of_gt (hrq.trans_le hp.2),hp.1⟩,
      fun hp => ⟨hp.2,A.min'_le p (mem_erase.mpr hp)⟩⟩
  have heA : Even A.card := by
    rw [Nat.even_iff,show A = S.erase r from rfl,card_erase_of_mem hr]
    rw [Nat.even_iff] at he
    omega
  have hb := hl q (mem_of_mem_erase hq)
  rw [hA] at hb
  calc
    den S = den A * r := (prod_erase_mul _ id hr).symm
    _ ≤ den A * q := Nat.mul_le_mul_left _ hrq.le
    _ ≤ D := hb heA

lemma pair_value (h : ∀ q ∈ S, r < q) :
    coeff D S + coeff D (insert r S) =
      if legal D S ∧ ¬Even S.card ∧ D < den (insert r S) * r then -1 else 0 := by
  have hn : r ∉ S := fun hr => lt_irrefl _ (h _ hr)
  unfold coeff
  rw [card_insert_of_notMem hn, pow_succ]
  by_cases hl : legal D S
  · by_cases he : Even S.card
    · simp [legal_insert h,hl,he]
    · have ho : (-1:ℝ)^S.card = -1 := (Nat.not_even_iff_odd.mp he).neg_one_pow
      by_cases hk : den (insert r S) * r ≤ D
      · simp [legal_insert h,hl,he,hk,ho,not_lt.mpr hk]
      · simp [legal_insert h,hl,he,hk,ho,lt_of_not_ge hk]
  · simp [legal_insert h,hl]

lemma lower_empty (D : ℕ) : lower D ∅ = 1 := by simp [lower,coeff,legal]

lemma lower_nonpos (D : ℕ) (h : B.Nonempty) : lower D B ≤ 0 := by
  let r := B.min' h
  have hr : r ∈ B := B.min'_mem h
  unfold lower
  conv_lhs => rw [←insert_erase hr,sum_powerset_insert (notMem_erase r B),←sum_add_distrib]
  apply sum_nonpos
  intro S hs
  rw [pair_value (fun q hq => B.min'_lt_of_mem_erase_min' h (mem_powerset.mp hs hq))]
  split <;> norm_num

def bad (z : ℕ) := z.primesLE.filter fun p => p % 4 = 3

lemma mem_bad {p : ℕ} : p ∈ bad z ↔ p ≤ z ∧ p.Prime ∧ p % 4 = 3 := by
  simp only [bad,mem_filter,Nat.mem_primesLE,and_assoc]

def hits (z m : ℕ) := (bad z).filter (· ∣ m)

lemma pair_bound (hm : m % 4 = 3) (hd : m ≤ D)
    (hr : r ∈ hits z m) (hl : ∀ p ∈ hits z m, r ≤ p)
    (hs : S ⊆ (hits z m).erase r) (ho : ¬ Even S.card) :
    den (insert r S) * r ≤ D := by
  have hi : insert r S ⊆ hits z m := insert_subset hr (hs.trans (erase_subset _ _))
  have ha (p) (hp : p ∈ insert r S) := (mem_bad.mp (mem_filter.mp (hi hp)).1).2
  have he : Even (insert r S).card := by
    rw [card_insert_of_notMem (show r ∉ S from fun h => notMem_erase _ _ (hs h))]
    exact Nat.even_add_one.mpr ho
  have hf := den_mod (fun p hp => (ha p hp).2)
  rw [if_pos he] at hf
  obtain ⟨k,hk⟩ := (den_dvd (fun p hp => (ha p hp).1)).mpr
    (fun p hp => (mem_filter.mp (hi hp)).2)
  have hk3 : k % 4 = 3 := by
    rw [hk,Nat.mul_mod,hf,one_mul,Nat.mod_mod] at hm
    exact hm
  obtain ⟨q,hq,hq3,hqk⟩ := prime3 hk3
  have hrk : r ≤ k := by
    by_contra! h
    have hqk' := Nat.le_of_dvd (show 0 < k by omega) hqk
    have hrz := (mem_bad.mp (mem_filter.mp hr).1).1
    have hqr := hl q (mem_filter.mpr ⟨mem_bad.mpr ⟨by omega,hq,hq3⟩,
      hk ▸ dvd_mul_of_dvd_right hqk _⟩)
    omega
  exact (Nat.mul_le_mul_left _ hrk).trans (hk ▸ hd)

lemma lower_exact (hm : m % 4 = 3) (hd : m ≤ D) (z : ℕ) :
    lower D (hits z m) = if hits z m = ∅ then 1 else 0 := by
  rcases (hits z m).eq_empty_or_nonempty with h | h
  · simp [h,lower_empty]
  rw [if_neg h.ne_empty]
  let B := hits z m
  let r := B.min' h
  have hr : r ∈ B := B.min'_mem h
  change (∑ S ∈ B.powerset, coeff D S) = 0
  conv_lhs => rw [←insert_erase hr,sum_powerset_insert (notMem_erase r B),←sum_add_distrib]
  refine sum_eq_zero fun S hs => ?_
  rw [pair_value (fun q hq => B.min'_lt_of_mem_erase_min' h (mem_powerset.mp hs hq))]
  exact if_neg fun a => (not_lt.mpr (pair_bound hm hd hr (fun p hp => B.min'_le p hp)
    (mem_powerset.mp hs) a.2.1)) a.2.2

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {D z d b : ℕ} {S : Finset ℕ}

def testSet (D : ℕ) := (range (D+1)).filter fun m => m % 4 = 3

def wt (D m : ℕ) : ℝ := 5 * D - 4 * m

def msum (D d : ℕ) := ∑ m ∈ (testSet D).filter (d ∣ ·), wt D m

def cnt (D d b : ℕ) := (D / d + 4 - b) / 4

lemma lt_cnt {j : ℕ} (hd : 0 < d) (_hb : b ≤ 4) :
    j < cnt D d b ↔ d * (4*j+b) ≤ D := by
  rw [mul_comm d,←Nat.le_div_iff_mul_le hd]
  unfold cnt
  omega

lemma sum_wt (D d b a : ℕ) :
    ∑ i ∈ range a, wt D (d * (4*i+b)) =
      5 * (D:ℝ) * a - 4 * d * (2*(a:ℝ)^2 + (b:ℝ)*a - 2*a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,ih]
    unfold wt
    push_cast
    ring

lemma msum_eq (D : ℕ) (hd : 0 < d) (hb : b = 1 ∨ b = 3) (hm : d % 4 = 4-b) :
    msum D d =
      let a := (cnt D d b : ℝ)
      5 * D * a - 4 * d * (2*a^2 + b*a - 2*a) := by
  dsimp only [msum]
  rw [←sum_wt]
  symm
  apply sum_bij (fun i _ => d * (4*i+b))
  · intro i hi
    have le := (lt_cnt hd (by omega : b ≤ 4)).mp (mem_range.mp hi)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,dvd_mul_right _ _⟩
    rw [Nat.mul_mod,hm,show (4*i+b)%4 = b by omega]
    rcases hb with rfl | rfl <;> decide
  · intro i _ j _ e
    have := Nat.eq_of_mul_eq_mul_left hd e
    omega
  · intro m hx
    obtain ⟨hx,k,rfl⟩ := mem_filter.mp hx
    obtain ⟨h0,h1⟩ := mem_filter.mp hx
    have h2 := mem_range.mp h0
    rw [Nat.mul_mod,hm] at h1
    have e : 4*(k/4)+b = k := by rcases hb with rfl | rfl <;> omega
    refine ⟨k/4,mem_range.mpr ((lt_cnt hd (by omega : b ≤ 4)).mpr ?_),by rw [e]⟩
    rw [e]
    omega
  · intros; rfl

lemma weight_even (hd : 0 < d) (hm : d % 4 = 1) :
    msum D d ≤ (3*(D:ℝ)^2/4) * (d:ℝ)⁻¹ := by
  let a := cnt D d 3
  have ha : d*(4*a) ≤ D+d := by
    by_cases h : a = 0
    · simp [h]
    have h1 := (lt_cnt (D:=D) hd (by decide : 3 ≤ 4)).mp (show a-1 < a by omega)
    rw [show 4*a = (4*(a-1)+3)+1 by omega,mul_add,mul_one]
    omega
  have hl : (d:ℝ)*(4*a) ≤ D+d := by exact_mod_cast ha
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [msum_eq D hd (Or.inr rfl : 3 = 1 ∨ 3 = 3) (by omega),←div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  change (5 * (D:ℝ) * a - 4 * d * (2*(a:ℝ)^2 + (↑(3:ℕ):ℝ)*a - 2*a))*d ≤ _
  norm_num
  nlinarith only [sq_nonneg ((D:ℝ)-4*d*a),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ (d:ℝ)*a by positivity),
    show (0:ℝ) ≤ d^2 * (a:ℝ) by positivity]

lemma weight_odd (hd : 0 < d) (hl : d ≤ D) (hm : d % 4 = 3) :
    (3*(D:ℝ)^2/4) * (d:ℝ)⁻¹ ≤ msum D d := by
  let a := cnt D d 1
  have ha : 0 < a := (lt_cnt hd (by decide : 1 ≤ 4)).mpr (by simpa using hl)
  have hlo := (lt_cnt (D:=D) hd (by decide : 1 ≤ 4)).mp (show a-1 < a by omega)
  have hhi := not_le.mp (mt (lt_cnt (D:=D) hd (by decide : 1 ≤ 4)).mpr (lt_irrefl a))
  have he : d*(4*a) ≤ D+3*d := by
    rw [show 4*a = (4*(a-1)+1)+3 by omega,mul_add,mul_comm d 3]
    omega
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (d:ℝ)*(4*a) ≤ D+3*d := by exact_mod_cast he
  have h3 : (D:ℝ) < d*(4*(a:ℝ)+1) := by exact_mod_cast hhi
  rw [msum_eq D hd (Or.inl rfl : 1 = 1 ∨ 1 = 3) (by omega),←div_eq_mul_inv]
  apply (div_le_iff₀ hp).mpr
  change _ ≤ (5 * (D:ℝ) * a - 4 * d * (2*(a:ℝ)^2 + (↑(1:ℕ):ℝ)*a - 2*a))*d
  norm_num
  nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h3.le),
    mul_le_mul_of_nonneg_right h2 hp.le,
    mul_le_mul_of_nonneg_right h3.le (mul_nonneg (sub_nonneg.mpr h1) hp.le),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg (d:ℝ)),sq_nonneg (d:ℝ)]

def kept (D z : ℕ) := (bad z).powerset.filter (legal D)

lemma kept_sub (h : S ∈ kept D z) : S ⊆ bad z :=
  mem_powerset.mp (mem_filter.mp h).1

lemma kept_prime (h : S ∈ kept D z) : ∀ p ∈ S, Nat.Prime p :=
  fun _ hp => (mem_bad.mp (kept_sub h hp)).2.1

lemma kept_den (hd : 1 ≤ D) (hz : z ≤ D) (h : S ∈ kept D z) : den S ≤ D :=
  den_bound hd (fun p hp => ⟨(kept_prime h p hp).pos,
    (mem_bad.mp (kept_sub h hp)).1.trans hz⟩) (mem_filter.mp h).2

def sgn (S : Finset ℕ) : ℝ := (-1)^S.card

lemma sign_abs (S : Finset ℕ) : |sgn S| = 1 := by simp [sgn,abs_pow]

def mainTerm (D z : ℕ) := ∑ S ∈ kept D z, sgn S * (den S : ℝ)⁻¹

lemma lower_eval (D z : ℕ) {B : Finset ℕ} (hb : B ⊆ bad z) :
    lower D B = ∑ S ∈ kept D z, if S ⊆ B then sgn S else 0 := by
  have he : B.powerset = (bad z).powerset.filter (· ⊆ B) := by
    ext S
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h.trans hb,h⟩,And.right⟩
  unfold lower kept
  rw [he,sum_filter,sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases h : legal D S <;> simp [h,coeff,sgn]

lemma lower_hits (D z m : ℕ) :
    lower D (hits z m) = ∑ S ∈ kept D z, if den S ∣ m then sgn S else 0 := by
  rw [lower_eval D z (B := hits z m) (filter_subset _ _)]
  refine sum_congr rfl fun S h => ?_
  have hi : S ⊆ hits z m ↔ den S ∣ m := by
    rw [den_dvd (kept_prime h)]
    exact ⟨fun a p hp => (mem_filter.mp (a hp)).2,
      fun a p hp => mem_filter.mpr ⟨kept_sub h hp,a p hp⟩⟩
  simp only [hi]

lemma comparison (hd : 1 ≤ D) (hz : z ≤ D) :
    ∑ m ∈ testSet D, wt D m * lower D (hits z m) ≤
      (3*(D:ℝ)^2/4) * mainTerm D z := by
  simp_rw [lower_hits,mul_sum]
  rw [sum_comm,mainTerm,mul_sum]
  refine sum_le_sum fun S hs => ?_
  have he : ∑ m ∈ testSet D, wt D m * (if den S ∣ m then sgn S else 0) =
      msum D (den S) * sgn S := by
    unfold msum
    simp only [sum_filter,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
  rw [he,mul_comm (sgn S),←mul_assoc]
  have hp := den_pos (kept_prime hs)
  have hm := den_mod (fun p hx => (mem_bad.mp (kept_sub hs hx)).2.2)
  by_cases h : Even S.card
  · rw [if_pos h] at hm
    simpa [sgn,h.neg_one_pow] using weight_even (D:=D) hp hm
  · rw [if_neg h] at hm
    rw [sgn,(Nat.not_even_iff_odd.mp h).neg_one_pow]
    simpa using weight_odd hp (kept_den hd hz hs) hm

def prog (X q c : ℕ) := (range (X+1)).filter fun p => Nat.Prime p ∧ p % q = c

def theta (X q c : ℕ) : ℝ := ∑ p ∈ prog X q c, Real.log p

lemma prog_mem {X p q c : ℕ} : p ∈ prog X q c ↔ p ≤ X ∧ p.Prime ∧ p % q = c := by
  simp only [prog,mem_filter,mem_range,Nat.lt_succ_iff]

lemma lower_prime {p : ℕ} (hp : p.Prime) (hz : z < p) :
    lower D (hits z p) = 1 := by
  have h : hits z p = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hm := mem_bad.mp (mem_filter.mp hq).1
    have eq := (hp.dvd_iff_eq hm.2.1.ne_one).mp (mem_filter.mp hq).2
    omega
  rw [h,lower_empty]

lemma main_lower (hd : 1 ≤ D) (hz : z ≤ D) :
    (theta D 4 3 - theta z 4 3) * D ≤ Real.log D * ((3*(D:ℝ)^2/4) * mainTerm D z) := by
  have hs : prog z 4 3 ⊆ prog D 4 3 := by
    intro p hp
    obtain ⟨h1,h2⟩ := prog_mem.mp hp
    exact prog_mem.mpr ⟨h1.trans hz,h2⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (comparison hd hz) (Real.log_natCast_nonneg D))
  unfold theta
  rw [←sum_sdiff_eq_sub hs,sum_mul,mul_sum]
  refine le_trans (b := ∑ p ∈ prog D 4 3 \ prog z 4 3,
    Real.log D * (wt D p * lower D (hits z p))) ?_ (sum_le_sum_of_subset_of_nonneg ?_ ?_)
  rotate_left
  ·
    intro p hp
    have h := prog_mem.mp (mem_sdiff.mp hp).1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),h.2.2⟩
  · intro m hm _
    have hl := mem_range.mp (mem_filter.mp hm).1
    have hw : 0 ≤ wt D m := by
      unfold wt
      have hc : (m:ℝ) ≤ D := by exact_mod_cast (show m ≤ D by omega)
      linarith
    rw [lower_exact (mem_filter.mp hm).2 (by omega)]
    split <;> exact mul_nonneg (Real.log_natCast_nonneg _) (mul_nonneg hw (by norm_num))
  · apply sum_le_sum
    intro p hp
    obtain ⟨h,h'⟩ := mem_sdiff.mp hp
    obtain ⟨hl,pr,hm⟩ := prog_mem.mp h
    have hg : z < p := lt_of_not_ge fun he => h' (prog_mem.mpr ⟨he,pr,hm⟩)
    have hc : (p:ℝ) ≤ D := by exact_mod_cast hl
    rw [lower_prime pr hg,mul_one]
    exact mul_le_mul (Real.log_le_log (by exact_mod_cast pr.pos) hc)
      (by unfold wt; linarith) (by positivity) (Real.log_natCast_nonneg _)

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {D z m y : ℕ} {S B P : Finset ℕ}

def prob (P : Finset ℕ) (f : ℕ → ℝ) (B : Finset ℕ) : ℝ :=
  (∏ p ∈ B, f p) * ∏ p ∈ P \ B, (1 - f p)

lemma marginal (h : S ⊆ P) (f : ℕ → ℝ) (v : ℝ) :
    ∑ B ∈ P.powerset, prob P f B * (if S ⊆ B then v else 0) = v * ∏ p ∈ S, f p := by
  let g (p : ℕ) := if p ∈ S then 0 else 1 - f p
  have he : ∏ p ∈ S, f p = ∏ p ∈ P, (f p + g p) := by
    calc
      _ = ∏ p ∈ S, (f p + g p) := prod_congr rfl fun p hp => by simp [g,hp]
      _ = _ := prod_subset h fun p _ hp => by simp [g,hp]
  rw [he,prod_add,mul_sum]
  refine sum_congr rfl fun B _ => ?_
  by_cases hs : S ⊆ B
  · have eq : ∏ p ∈ P \ B, g p = ∏ p ∈ P \ B, (1-f p) := by
      apply prod_congr rfl
      intro p hp
      exact if_neg (fun hm => (mem_sdiff.mp hp).2 (hs hm))
    rw [eq,if_pos hs,mul_comm]
    rfl
  · obtain ⟨p,hp,hb⟩ := Finset.not_subset.mp hs
    have eq : ∏ p ∈ P \ B, g p = 0 :=
      prod_eq_zero (mem_sdiff.mpr ⟨h hp,hb⟩) (by simp [g,hp])
    rw [if_neg hs,eq,mul_zero,mul_zero,mul_zero]

lemma mixed_lower (D z : ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ bad z, f p ∈ Set.Icc (0:ℝ) 1) :
    ∑ S ∈ kept D z, sgn S * ∏ p ∈ S, f p ≤ ∏ p ∈ bad z, (1-f p) := by
  have h0 (B : Finset ℕ) (hb : B ∈ (bad z).powerset) : 0 ≤ prob (bad z) f B :=
    mul_nonneg (prod_nonneg fun p hp => (hf p (mem_powerset.mp hb hp)).1)
      (prod_nonneg fun p hp => sub_nonneg.mpr (hf p (mem_sdiff.mp hp).1).2)
  calc
    _ = ∑ B ∈ (bad z).powerset, prob (bad z) f B * lower D B := by
      trans ∑ S ∈ kept D z, ∑ B ∈ (bad z).powerset,
        prob (bad z) f B * (if S ⊆ B then sgn S else 0)
      · exact sum_congr rfl fun S hs => (marginal (kept_sub hs) f _).symm
      rw [sum_comm]
      apply sum_congr rfl
      intro B hb
      rw [lower_eval D z (mem_powerset.mp hb),mul_sum]
    _ ≤ ∑ B ∈ (bad z).powerset, if B = ∅ then prob (bad z) f B else 0 := by
      refine sum_le_sum fun B hb => ?_
      split
      · subst B; simp [lower_empty]
      · next h => exact mul_nonpos_of_nonneg_of_nonpos (h0 B hb) (lower_nonpos D (nonempty_iff_ne_empty.mpr h))
    _ = _ := by simp [prob]

def sm (y : ℕ) (S : Finset ℕ) := S.filter (· ≤ y)
def lg (y : ℕ) (S : Finset ℕ) := S.filter (y < ·)

lemma split_den (y : ℕ) (S : Finset ℕ) : den (sm y S) * den (lg y S) = den S := by
  simpa only [sm,lg,den,not_le,id_eq] using prod_filter_mul_prod_filter_not S (· ≤ y) id

lemma lg_prime (h : ∀ p ∈ S, Nat.Prime p) : ∀ p ∈ lg y S, Nat.Prime p :=
  fun p hp => h p (mem_filter.mp hp).1

lemma sm_prime (h : ∀ p ∈ S, Nat.Prime p) : ∀ p ∈ sm y S, Nat.Prime p :=
  fun p hp => h p (mem_filter.mp hp).1

def avoid (y z m : ℕ) := ∀ p ∈ bad z, y < p → ¬ p ∣ m

def scaled (y : ℕ) (S : Finset ℕ) := sgn S * (den (sm y S) : ℝ)⁻¹

lemma lower_avoid (D z y m : ℕ) :
    ∑ S ∈ kept D z, (if den (lg y S) ∣ m then scaled y S else 0) ≤
      if avoid y z m then 1 else 0 := by
  let f (p : ℕ) : ℝ := if p ≤ y then (p:ℝ)⁻¹ else if p ∣ m then 1 else 0
  have hf (p) (hp : p ∈ bad z) : f p ∈ Set.Icc (0:ℝ) 1 := by
    have ht : (1:ℝ) ≤ p := by exact_mod_cast (mem_bad.mp hp).2.1.pos
    unfold f
    split
    · exact ⟨by positivity,inv_le_one_of_one_le₀ ht⟩
    · split <;> simp
  refine le_trans (le_of_eq ?_) ((mixed_lower D z f hf).trans ?_)
  · refine sum_congr rfl fun S hs => ?_
    have he : (∏ p ∈ S, f p) = (∏ p ∈ sm y S, f p) * ∏ p ∈ lg y S, f p := by
      simpa only [sm,lg,not_le] using (prod_filter_mul_prod_filter_not S (· ≤ y) f).symm
    have ha : (∏ p ∈ sm y S, f p) = (den (sm y S):ℝ)⁻¹ := by
      rw [den,Nat.cast_prod,←prod_inv_distrib]
      exact prod_congr rfl fun p hp => if_pos (mem_filter.mp hp).2
    rw [he,ha,←mul_assoc]
    have hb (p) (hp : p ∈ lg y S) : f p = if p ∣ m then 1 else 0 :=
      if_neg (not_le.mpr (mem_filter.mp hp).2)
    simp only [den_dvd (lg_prime (kept_prime hs))]
    split
    next h =>
      rw [prod_eq_one (fun p hp => (hb p hp).trans (if_pos (h p hp))),mul_one]
      rfl
    next h =>
      push Not at h
      obtain ⟨p,hp,hn⟩ := h
      rw [prod_eq_zero hp ((hb p hp).trans (if_neg hn)),mul_zero]
  · split
    · exact prod_le_one (fun p hp => sub_nonneg.mpr (hf p hp).2)
        (fun p hp => sub_le_self _ (hf p hp).1)
    next h =>
      unfold avoid at h
      push Not at h
      obtain ⟨p,hp,hg,hd⟩ := h
      exact le_of_eq (prod_eq_zero hp (by simp [f,not_le.mpr hg,hd]))

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {P S U B : Finset ℕ} {k : ℕ}

def trunc (P : Finset ℕ) (k : ℕ) := P.powerset.filter fun S => S.card ≤ k

lemma mem_trunc : S ∈ trunc P k ↔ S ⊆ P ∧ S.card ≤ k := by
  simp only [trunc,mem_filter,mem_powerset]

lemma pair_bracket (B : Finset ℕ) (k : ℕ) :
    0 ≤ (-1:ℝ)^k * ((∑ S ∈ trunc B k, sgn S) - if B = ∅ then 1 else 0) := by
  rcases B.eq_empty_or_nonempty with h | h
  · simp [h,trunc,sum_filter,sgn]
  rw [if_neg h.ne_empty,sub_zero]
  let p := B.min' h
  have hp : p ∈ B := B.min'_mem h
  rw [trunc,sum_filter]
  conv_rhs => rw [←insert_erase hp,sum_powerset_insert (notMem_erase p B),←sum_add_distrib,mul_sum]
  apply sum_nonneg
  intro S hs
  have hn : p ∉ S := fun ha => notMem_erase _ _ (mem_powerset.mp hs ha)
  unfold sgn
  rw [card_insert_of_notMem hn,pow_succ]
  rcases lt_trichotomy S.card k with h1 | h1 | h1
  · simp [h1.le,Nat.succ_le_of_lt h1]
  · simp only [h1,le_refl,if_true,Nat.not_succ_le_self,if_false,add_zero]
    exact mul_self_nonneg _
  · simp [not_le.mpr h1,not_le.mpr (show k < S.card+1 by omega)]

def covered (E : ℕ → ℕ → Prop) (S : Finset ℕ) (x : ℕ) := ∀ p ∈ S, E p x
def clean (E : ℕ → ℕ → Prop) (P : Finset ℕ) (x : ℕ) := ∀ p ∈ P, ¬ E p x

def masses (U : Finset ℕ) (w : ℕ → ℝ) (E : ℕ → ℕ → Prop) (S : Finset ℕ) :=
  ∑ x ∈ U.filter (covered E S), w x

def sieved (U : Finset ℕ) (w : ℕ → ℝ) (E : ℕ → ℕ → Prop) (P : Finset ℕ) :=
  ∑ x ∈ U.filter (clean E P), w x

def approx (P : Finset ℕ) (k : ℕ) (a : Finset ℕ → ℝ) :=
  ∑ S ∈ trunc P k, sgn S * a S

lemma brackets (U : Finset ℕ) (w : ℕ → ℝ) (E : ℕ → ℕ → Prop)
    (P : Finset ℕ) (k : ℕ) (hw : ∀ x ∈ U, 0 ≤ w x) :
    0 ≤ (-1:ℝ)^k * (approx P k (masses U w E) - sieved U w E P) := by
  have eq (x : ℕ) :
      ∑ S ∈ trunc P k, sgn S * (if covered E S x then w x else 0) =
        (∑ S ∈ trunc (P.filter (fun p => E p x)) k, sgn S) * w x := by
    have hh : trunc (P.filter (fun p => E p x)) k =
        (trunc P k).filter (fun S => covered E S x) := by
      ext S
      rw [mem_trunc,mem_filter,mem_trunc]
      constructor
      · exact fun h => ⟨⟨fun p hp => (mem_filter.mp (h.1 hp)).1,h.2⟩,
          fun p hp => (mem_filter.mp (h.1 hp)).2⟩
      · exact fun h => ⟨fun p hp => mem_filter.mpr ⟨h.1.1 hp,h.2 p hp⟩,h.1.2⟩
    rw [hh,sum_filter,sum_mul]
    simp only [mul_ite,ite_mul,mul_zero,zero_mul]
  unfold approx masses sieved
  simp_rw [sum_filter,mul_sum]
  rw [sum_comm,←sum_sub_distrib,mul_sum]
  refine sum_nonneg fun x hx => ?_
  have h : clean E P x ↔ P.filter (fun p => E p x) = ∅ := by
    simp [clean,eq_empty_iff_forall_notMem]
  rw [eq]
  simp only [h]
  have hb := mul_nonneg (pair_bracket (P.filter (fun p => E p x)) k) (hw x hx)
  simpa only [mul_assoc,sub_mul,ite_mul,one_mul,zero_mul] using hb

def volume (P : Finset ℕ) (f : ℕ → ℝ) := ∏ p ∈ P, (1 - f p)
def inflation (P : Finset ℕ) (f : ℕ → ℝ) := ∏ p ∈ P, (1 + 2*f p)

lemma approximation_error (P : Finset ℕ) (k : ℕ) (a : Finset ℕ → ℝ)
    (f : ℕ → ℝ) (M : ℝ) (e : Finset ℕ → ℝ)
    (hf : ∀ p ∈ P, 0 ≤ f p) (hm : 0 ≤ M)
    (he : ∀ S ∈ trunc P k, |a S - M * ∏ p ∈ S, f p| ≤ e S) :
    |approx P k a - M * volume P f| ≤
      (∑ S ∈ trunc P k, e S) + M * (inflation P f / 2^k) := by
  let c (S : Finset ℕ) := ∏ p ∈ S, -f p
  let T := trunc P k
  let R := P.powerset \ T
  have ht : T ⊆ P.powerset := filter_subset _ _
  have hv : volume P f = (∑ S ∈ T, c S) + ∑ S ∈ R, c S := by
    unfold R
    rw [add_comm,sum_sdiff ht]
    simp only [volume,c,sub_eq_add_neg,prod_one_add]
  rw [hv,mul_add,←sub_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · unfold approx
    unfold T
    rw [mul_sum,←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hs => ?_)
    have hc : c S = sgn S * ∏ p ∈ S, f p := by simp [c,sgn,prod_neg]
    rw [hc,mul_left_comm M,←mul_sub,abs_mul,sign_abs,one_mul]
    exact he S hs
  · rw [abs_mul,abs_of_nonneg hm]
    apply mul_le_mul_of_nonneg_left _ hm
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr
    refine le_trans (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)) ?_
    rw [sum_mul,inflation,prod_one_add]
    refine le_trans (b := ∑ S ∈ R, ∏ p ∈ S, (2*f p)) (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg sdiff_subset ?_)
    · intro S hs
      obtain ⟨hs,hk⟩ := mem_sdiff.mp hs
      have hh := mem_powerset.mp hs
      have hlt : k < S.card := lt_of_not_ge fun h => hk (mem_trunc.mpr ⟨hh,h⟩)
      have ha : |c S| = ∏ p ∈ S, f p := by
        unfold c
        rw [abs_prod]
        exact prod_congr rfl fun p hp => by rw [abs_neg,abs_of_nonneg (hf p (hh hp))]
      rw [ha,prod_mul_distrib,prod_const,mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hlt.le)
        (prod_nonneg fun p hp => hf p (hh hp))
    · intro S hs _
      exact prod_nonneg fun p hp => mul_nonneg (by norm_num) (hf p (mem_powerset.mp hs hp))

lemma trunc_mono (P : Finset ℕ) {j k : ℕ} (h : j ≤ k) : trunc P j ⊆ trunc P k := by
  intro S hs
  exact mem_trunc.mpr ⟨(mem_trunc.mp hs).1,(mem_trunc.mp hs).2.trans h⟩

lemma sieve_bound (U : Finset ℕ) (w : ℕ → ℝ) (E : ℕ → ℕ → Prop)
    (P : Finset ℕ) (k : ℕ) (f : ℕ → ℝ) (M : ℝ) (e : Finset ℕ → ℝ)
    (hw : ∀ x ∈ U, 0 ≤ w x) (hf : ∀ p ∈ P, 0 ≤ f p) (hm : 0 ≤ M)
    (he : ∀ S ∈ trunc P (2*k+1), |masses U w E S - M * ∏ p ∈ S, f p| ≤ e S) :
    |sieved U w E P - M * volume P f| ≤
      (∑ S ∈ trunc P (2*k+1), e S) + M * (inflation P f / 2^(2*k)) := by
  have ha := brackets U w E P (2*k) hw
  have hb := brackets U w E P (2*k+1) hw
  rw [Even.neg_one_pow (even_two_mul k),one_mul,sub_nonneg] at ha
  rw [pow_succ,Even.neg_one_pow (even_two_mul k),one_mul,neg_one_mul,neg_nonneg,sub_nonpos] at hb
  have hx := trunc_mono P (Nat.le_succ (2*k))
  have hl := (abs_le.mp (approximation_error P (2*k+1) _ f M e hf hm he)).1
  have hu := (abs_le.mp (approximation_error P (2*k) (masses U w E) f M e hf hm
    (fun S hs => he S (hx hs)))).2
  rw [abs_le]
  constructor
  · have hi : 0 ≤ inflation P f := prod_nonneg fun p hp =>
      add_nonneg zero_le_one (mul_nonneg (by norm_num) (hf p hp))
    refine le_trans (neg_le_neg (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hi (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ (2*k)))) hm))) ?_
    exact hl.trans (sub_le_sub hb le_rfl)
  · refine (sub_le_sub ha le_rfl).trans (hu.trans (add_le_add ?_ le_rfl))
    exact sum_le_sum_of_subset_of_nonneg hx (fun S hs _ => (abs_nonneg _).trans (he S hs))

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {m n a b k : ℕ} {u : Prop} {F G : ℕ → Prop} {S : Finset ℕ}

def system (u : Prop) (F : ℕ → Prop) (m k : ℕ) :=
  ∃ R : Finset ℕ, R.card = k ∧ (∀ r ∈ R, r < m ∧ (u → r.Coprime m)) ∧
    ∀ x, F x ↔ x % m ∈ R

lemma sys_one (u : Prop) : system u (fun _ => True) 1 1 := by
  refine ⟨{0},by simp,?_,by simp [Nat.mod_one]⟩
  simp

lemma sys_iff (h : system u F m a) (he : ∀ x, F x ↔ G x) : system u G m a := by
  have : F = G := funext fun x => propext (he x)
  rwa [←this]

lemma sys_mul (hm : 0 < m) (hn : 0 < n) (hc : Nat.Coprime m n)
    (hF : system u F m a) (hG : system u G n b) :
    system u (fun x => F x ∧ G x) (m*n) (a*b) := by
  obtain ⟨R,hr,hrm,he⟩ := hF
  obtain ⟨T,ht,htn,hf⟩ := hG
  let f (z : ℕ × ℕ) : ℕ := Nat.chineseRemainder hc z.1 z.2
  have fp (r t : ℕ) : f (r,t) ≡ r [MOD m] ∧ f (r,t) ≡ t [MOD n] :=
    (Nat.chineseRemainder hc r t).property
  have fh (r t : ℕ) : f (r,t) < m*n :=
    Nat.chineseRemainder_lt_mul hc _ _ hm.ne' hn.ne'
  have fi (r t : ℕ) (hr : r ∈ R) (ht : t ∈ T) :
      f (r,t) % m = r ∧ f (r,t) % n = t := by
    exact ⟨(show f (r,t) % m = r % m from (fp r t).1).trans (Nat.mod_eq_of_lt (hrm r hr).1),
      (show f (r,t) % n = t % n from (fp r t).2).trans (Nat.mod_eq_of_lt (htn t ht).1)⟩
  refine ⟨(R ×ˢ T).image f,?_,?_,?_⟩
  · rw [card_image_of_injOn,card_product,hr,ht]
    rintro ⟨r,t⟩ h1 ⟨s,w⟩ h2 eq
    obtain ⟨ar,at'⟩ := mem_product.mp h1
    obtain ⟨as',aw⟩ := mem_product.mp h2
    have h := fi r t ar at'
    rw [eq] at h
    exact Prod.ext (h.1.symm.trans (fi s w as' aw).1) (h.2.symm.trans (fi s w as' aw).2)
  · intro x hx
    obtain ⟨⟨r,t⟩,h,rfl⟩ := mem_image.mp hx
    obtain ⟨ar,at'⟩ := mem_product.mp h
    refine ⟨fh r t,fun hu => Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩⟩
    · exact (fp r t).1.gcd_eq.trans ((hrm r ar).2 hu)
    · exact (fp r t).2.gcd_eq.trans ((htn t at').2 hu)
  · intro x
    dsimp only
    rw [he,hf]
    constructor
    · rintro ⟨hr,ht⟩
      refine mem_image.mpr ⟨(x%m,x%n),mem_product.mpr ⟨hr,ht⟩,?_⟩
      have hh : x ≡ f (x%m,x%n) [MOD m*n] :=
        Nat.chineseRemainder_modEq_unique hc (Nat.mod_modEq x m).symm (Nat.mod_modEq x n).symm
      exact ((show x % (m*n) = f (x%m,x%n) % (m*n) from hh).trans (Nat.mod_eq_of_lt (fh _ _))).symm
    · intro h
      obtain ⟨⟨r,t⟩,hrt,hh⟩ := mem_image.mp h
      obtain ⟨ar,at'⟩ := mem_product.mp hrt
      have eq : x ≡ f (r,t) [MOD m*n] := by rw [show f (r,t) = x % (m*n) from hh]; exact (Nat.mod_modEq _ _).symm
      obtain ⟨em,en⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr eq
      rw [show x % m = r from (show x % m = f (r,t) % m from em).trans (fi _ _ ar at').1,
        show x % n = t from (show x % n = f (r,t) % n from en).trans (fi _ _ ar at').2]
      exact ⟨ar,at'⟩

lemma prime_den_coprime (hp : Nat.Prime n) (hn : n ∉ S) (hs : ∀ p ∈ S, Nat.Prime p) :
    n.Coprime (den S) :=
  Nat.coprime_prod_right_iff.mpr fun p h => (Nat.coprime_primes hp (hs p h)).mpr
    (by rintro rfl; contradiction)

lemma sys_prod (E : ℕ → ℕ → Prop) (v : ℕ → ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (he : ∀ p ∈ S, system u (E p) p (v p)) : system u (covered E S) (den S) (∏ p ∈ S, v p) := by
  induction S using Finset.induction_on with
  | empty => simpa [den] using sys_iff (G := covered E ∅) (sys_one u) (fun x => by simp [covered])
  | @insert p S hn ih =>
    have h1 := hp p (mem_insert_self _ _)
    have h2 (q) (hq : q ∈ S) := hp q (mem_insert_of_mem hq)
    have h3 := ih h2 (fun q hq => he q (mem_insert_of_mem hq))
    rw [show den (insert p S) = p * den S from prod_insert hn,prod_insert hn]
    refine sys_iff (sys_mul h1.pos (den_pos h2)
      (prime_den_coprime h1 hn h2) (he p (mem_insert_self _ _)) h3) ?_
    intro x
    simp [covered]

lemma sys_mass (U : Finset ℕ) (w : ℕ → ℝ) (M E : ℝ)
    (h : system u F m a)
    (he : ∀ r < m, (u → r.Coprime m) →
      |(∑ x ∈ U.filter (fun x => x % m = r), w x) - M| ≤ E) :
    |(∑ x ∈ U.filter F, w x) - M * a| ≤ a * E := by
  obtain ⟨R,hr,hrm,hh⟩ := h
  have eq (r) (ha : r ∈ R) :
      (U.filter F).filter (fun x => x % m = r) = U.filter (fun x => x % m = r) := by
    ext x
    simp only [mem_filter,hh]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ ha⟩,h.2⟩⟩
  have hm (x) (hx : x ∈ U.filter F) : x % m ∈ R := (hh x).mp (mem_filter.mp hx).2
  rw [←sum_fiberwise_of_maps_to (g := fun x => x % m) hm w,←hr,mul_comm M,←nsmul_eq_mul,
    ←sum_const,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ R, E := by
      refine sum_le_sum fun r ha => ?_
      rw [eq r ha]
      exact he r (hrm r ha).1 (hrm r ha).2
    _ = _ := by simp

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {m q c a b d : ℕ} {S : Finset ℕ}

lemma lin_res (hm : 0 < m) (ha : m.Coprime a) (b c : ℕ) :
    ∃ r < m, ∀ x : ℕ, (a*x+b ≡ c [MOD m]) ↔ x % m = r := by
  let f (z : Fin m) : Fin m := ⟨(a*z.val+b)%m,Nat.mod_lt _ hm⟩
  have hi : Function.Injective f := by
    intro x y he
    have hh : a*x.val + b ≡ a*y.val + b [MOD m] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime ha (hh.add_right_cancel' b)).eq_of_lt_of_lt
      x.isLt y.isLt)
  obtain ⟨r,hr⟩ := Finite.surjective_of_injective hi ⟨c%m,Nat.mod_lt _ hm⟩
  refine ⟨r.val,r.isLt,fun x => ?_⟩
  have h : a*r.val+b ≡ c [MOD m] := congrArg Fin.val hr
  constructor
  · intro hx
    have hxr := Nat.ModEq.cancel_left_of_coprime ha ((hx.trans h.symm).add_right_cancel' b)
    exact (show x % m = r.val % m from hxr).trans (Nat.mod_eq_of_lt r.isLt)
  · intro hx
    have hxr : x ≡ r.val [MOD m] := hx.trans (Nat.mod_eq_of_lt r.isLt).symm
    exact ((hxr.mul_left a).add_right b).trans h

lemma plus_res (hm : 0 < m) (ha : m.Coprime 4) :
    ∃ r < m, r.Coprime m ∧ ∀ x : ℕ, m ∣ 4*x+1 ↔ x % m = r := by
  obtain ⟨r,hr,h⟩ := lin_res hm ha 1 0
  simp only [Nat.modEq_zero_iff_dvd] at h
  have hd := (h r).mpr (Nat.mod_eq_of_lt hr)
  refine ⟨r,hr,Nat.coprime_of_dvd' ?_,h⟩
  exact fun k _ hk hkm => (Nat.dvd_add_right (dvd_mul_of_dvd_right hk 4)).mp (hkm.trans hd)

lemma minus_res (hm : 1 < m) (ha : m.Coprime a) :
    ∃ r < m, r.Coprime m ∧ ∀ x : ℕ, (a*x ≡ 1 [MOD m]) ↔ x % m = r := by
  obtain ⟨r,hr,h⟩ := lin_res (show 0 < m by omega) ha 0 1
  simp only [add_zero] at h
  have hd := (h r).mpr (Nat.mod_eq_of_lt hr)
  have he : (a*r).Coprime m := hd.gcd_eq.trans (Nat.coprime_one_left m)
  exact ⟨r,hr,(Nat.coprime_mul_iff_left.mp he).2,h⟩

def banned (q x : ℕ) := (2*x ≡ 1 [MOD q]) ∨ q ∣ 4*x+1

lemma cop_two (hp : q.Prime) (hg : 2 < q) : q.Coprime 2 :=
  (Nat.coprime_primes hp Nat.prime_two).mpr hg.ne'

lemma banned_sys (hp : q.Prime) (hg : 3 < q) : system True (banned q) q 2 := by
  have hq := cop_two hp (by omega)
  obtain ⟨r,hr,hc,he⟩ := minus_res (by omega : 1 < q) hq
  obtain ⟨s,hs,hd,hf⟩ := plus_res hp.pos (hq.pow_right 2)
  have hn : r ≠ s := by
    rintro rfl
    have a1 := (he r).mpr (Nat.mod_eq_of_lt hr)
    have a2 := (hf r).mpr (Nat.mod_eq_of_lt hr)
    have a3 : 4*r+1 ≡ 3 [MOD q] := by
      convert ((a1.mul_left 2).add_right 1) using 1
      ring
    have a4 := a3.symm.trans (Nat.modEq_zero_iff_dvd.mpr a2)
    exact (by decide : (3:ℕ) ≠ 0) (a4.eq_of_lt_of_lt hg hp.pos)
  refine ⟨{r,s},card_pair hn,?_,fun x => by simp [banned,he,hf]⟩
  simp [hr,hs]; exact ⟨hc,hd⟩

def twin (a q x : ℕ) := q ∣ x ∨ (a*x ≡ 1 [MOD q])
def roots (a q : ℕ) := if q ∣ a then 1 else 2

lemma twin_sys (a : ℕ) (hp : q.Prime) : system False (twin a q) q (roots a q) := by
  unfold roots
  split
  next h =>
    refine ⟨{0},by simp,by simp [hp.pos],?_⟩
    intro x
    have hn : ¬ a*x ≡ 1 [MOD q] := by
      intro hx
      have he := hx.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h x))
      exact one_ne_zero (he.eq_of_lt_of_lt hp.one_lt hp.pos)
    simp [twin,hn,Nat.dvd_iff_mod_eq_zero]
  next h =>
    obtain ⟨r,hr,hc,he⟩ := minus_res hp.one_lt (hp.coprime_iff_not_dvd.mpr h)
    have hn : 0 ≠ r := by
      rintro rfl
      simp [hp.ne_one] at hc
    exact ⟨{0,r},card_pair hn,by simp [hr,hp.pos],
      fun x => by simp [twin,he,Nat.dvd_iff_mod_eq_zero]⟩

def baseEvent (d x : ℕ) := x%3 = 1 ∧ d ∣ 4*x+1

lemma base_sys (hd : 0 < d) (hc : d.Coprime 4) (h3 : Nat.Coprime 3 d) :
    system True (baseEvent d) (3*d) 1 := by
  have ha : system True (fun x => x%3 = 1) 3 1 :=
    ⟨{1},by simp,by simp,by simp⟩
  obtain ⟨r,hr,hg,he⟩ := plus_res hd hc
  have hb : system True (fun x => d ∣ 4*x+1) d 1 :=
    ⟨{r},by simp,by simp [hr]; exact hg,by simp [he]⟩
  exact sys_mul (by decide) hd h3 ha hb

lemma prod_tot (hp : ∀ p ∈ S, Nat.Prime p) :
    (den S).totient = ∏ p ∈ S, (p-1) := by
  induction S using Finset.induction_on with
  | empty => simp [den]
  | @insert p S hn ih =>
    have h1 := hp p (mem_insert_self _ _)
    have h2 (q) (hq : q ∈ S) := hp q (mem_insert_of_mem hq)
    rw [show den (insert p S) = p * den S from prod_insert hn,
      Nat.totient_mul (prime_den_coprime h1 hn h2),Nat.totient_prime h1,ih h2,prod_insert hn]

lemma den_coprime (hp : ∀ p ∈ S, Nat.Prime p) (h : ∀ p ∈ S, 3 < p) :
    (den S).Coprime 4 ∧ Nat.Coprime 3 (den S) := by
  refine ⟨Nat.coprime_prod_left_iff.mpr fun p hx => ?_,
    Nat.coprime_prod_right_iff.mpr fun p hx => ?_⟩
  · exact (cop_two (hp p hx) (lt_trans (by decide) (h p hx))).pow_right 2
  · exact (Nat.coprime_primes Nat.prime_three (hp p hx)).mpr (h p hx).ne

def small (y : ℕ) := y.primesLE.filter (3 < ·)

lemma mem_small {p y : ℕ} : p ∈ small y ↔ p ≤ y ∧ p.Prime ∧ 3 < p := by
  simp only [small,mem_filter,Nat.mem_primesLE,and_assoc]

def ratio (q : ℕ) : ℝ := 2 / ((q:ℝ) - 1)
def cost (d : ℕ) : ℝ := (d.totient:ℝ)

lemma cost_den (hp : ∀ p ∈ S, Nat.Prime p) :
    cost (den S) = ∏ p ∈ S, ((p:ℝ)-1) := by
  rw [cost,prod_tot hp,Nat.cast_prod]
  exact prod_congr rfl fun p hx => by rw [Nat.cast_sub (hp p hx).pos,Nat.cast_one]

lemma cost_mul {d b : ℕ} (h : d.Coprime b) : cost (d*b) = cost d * cost b := by
  rw [cost,Nat.totient_mul h,Nat.cast_mul,cost,cost]

lemma cost_pos (h : 0 < d) : 0 < cost d := Nat.cast_pos.mpr (Nat.totient_pos.mpr h)

lemma cost_three : cost 3 = 2 := by rw [cost,Nat.totient_prime Nat.prime_three]; norm_num

lemma high_low {A : Finset ℕ} {y : ℕ}
    (ha : ∀ p ∈ A, Nat.Prime p ∧ y < p) (hs : S ⊆ small y) :
    (3 * den A).Coprime (den S) := by
  refine Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_prod_right_iff.mpr ?_,
    Nat.coprime_prod_left_iff.mpr ?_⟩
  · intro p hp
    have h := mem_small.mp (hs hp)
    exact (Nat.coprime_primes Nat.prime_three h.2.1).mpr h.2.2.ne
  · intro p hp
    refine Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    have h := mem_small.mp (hs hq)
    exact (Nat.coprime_primes (ha p hp).1 h.2.1).mpr (h.1.trans_lt (ha p hp).2).ne'

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

open OAI.LargePrimeGaps

variable {X q c d y z D k : ℕ} {S A : Finset ℕ}

def err (X q : ℕ) : ℝ := (zEE X q:ℝ) + 2 * Real.sqrt X * Real.log X

lemma err_nonneg (X q : ℕ) : 0 ≤ err X q := by
  unfold err
  have := Real.log_natCast_nonneg X
  positivity

lemma theta_bound (hx : 2 ≤ X) (hc : c < q) (hk : Nat.Coprime c q) :
    |theta X q c - X / cost q| ≤ err X q := by
  simpa only [theta,prog,err,cost,Nat.floor_natCast] using
    PrimeCluster.zCE1 (x := (X:ℝ)) (by exact_mod_cast hx) hc hk

def logp (p : ℕ) := Real.log p

lemma prime_mass (hx : 2 ≤ X) (hc : c < q) (hk : Nat.Coprime c q) :
    |(∑ p ∈ (X.primesLE.filter fun p => p % q = c), logp p) - X / cost q| ≤ err X q := by
  have he : (X.primesLE.filter fun p => p % q = c) = prog X q c := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,prog_mem,and_assoc]
  rw [he]
  exact theta_bound hx hc hk

def baseSet (X d : ℕ) := X.primesLE.filter (baseEvent d)
def unitMass (X d : ℕ) := (X:ℝ) / (2 * cost d)

lemma high_system (hy : 3 ≤ y) (ha : ∀ p ∈ A, Nat.Prime p ∧ y < p)
    (hs : S ⊆ small y) :
    system True (fun x => baseEvent (den A) x ∧ covered banned S x)
      (3 * den A * den S) (2^S.card) := by
  have hp (p) (hx : p ∈ A) := (ha p hx).1
  have hq (q) (hx : q ∈ S) := (mem_small.mp (hs hx)).2.1
  obtain ⟨hc,h3⟩ := den_coprime hp (fun p hx => hy.trans_lt (ha p hx).2)
  have he := sys_prod banned (fun _ => 2) hq
    (fun q hx => banned_sys (hq q hx) (mem_small.mp (hs hx)).2.2)
  simpa only [prod_const,one_mul] using sys_mul (Nat.mul_pos (by decide : 0 < 3) (den_pos hp))
    (den_pos hq) (high_low ha hs) (base_sys (den_pos hp) hc h3) he

lemma high_mass (hx : 2 ≤ X) (hy : 3 ≤ y)
    (ha : ∀ p ∈ A, Nat.Prime p ∧ y < p) (hs : S ⊆ small y) :
    |masses (baseSet X (den A)) logp banned S -
      unitMass X (den A) * ∏ p ∈ S, ratio p| ≤
        2^S.card * err X (3 * den A * den S) := by
  have hp (p) (hx : p ∈ A) := (ha p hx).1
  have hq (q) (hx : q ∈ S) := (mem_small.mp (hs hx)).2.1
  have h3 := (den_coprime hp (fun p hx => hy.trans_lt (ha p hx).2)).2
  have he : unitMass X (den A) * ∏ p ∈ S, ratio p =
      (X:ℝ)/cost (3 * den A * den S) * ((2^S.card:ℕ):ℝ) := by
    unfold unitMass ratio
    rw [prod_div_distrib,prod_const,cost_mul (high_low ha hs),cost_mul h3,cost_three,cost_den hq]
    push_cast
    ring
  rw [he]
  have h := sys_mass X.primesLE logp ((X:ℝ)/cost (3 * den A * den S))
    (err X (3 * den A * den S)) (high_system hy ha hs)
    (fun r hr hc => prime_mass hx hr (hc trivial))
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h ⊢
  unfold masses baseSet
  have eq : ((X.primesLE.filter (baseEvent (den A))).filter (covered banned S)) =
      @Finset.filter ℕ (fun x => baseEvent (den A) x ∧ covered banned S x)
        (Classical.decPred _) X.primesLE := by
    ext x
    simp only [mem_filter,and_assoc]
  rw [eq]
  exact h

def defect (X d y k : ℕ) := ∑ S ∈ trunc (small y) (2*k+1),
  2^S.card * err X (3 * d * den S)

def epsBrun (y k : ℕ) := inflation (small y) ratio / 2^(2*k)

def selectMass (X y d : ℕ) := sieved (baseSet X d) logp banned (small y)

lemma ratio_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ ratio p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  exact div_nonneg (by norm_num) (sub_nonneg.mpr h.le)

lemma high_bracket (hx : 2 ≤ X) (hy : 3 ≤ y) (k : ℕ)
    (ha : ∀ p ∈ A, Nat.Prime p ∧ y < p) :
    |selectMass X y (den A) - unitMass X (den A) * volume (small y) ratio| ≤
      defect X (den A) y k + unitMass X (den A) * epsBrun y k :=
  sieve_bound _ _ _ _ _ _ _ _ (fun x _ => Real.log_natCast_nonneg x)
    (fun p hp => ratio_nonneg (mem_small.mp hp).2.1)
    (by unfold unitMass cost; positivity)
    (fun S hs => high_mass hx hy ha (mem_trunc.mp hs).1)

def pool (X y z : ℕ) := ((baseSet X 1).filter (clean banned (small y))).filter
  (fun p => avoid y z (4*p+1))

lemma pool_mem {p : ℕ} :
    p ∈ pool X y z ↔ p ≤ X ∧ p.Prime ∧ p % 3 = 1 ∧
      clean banned (small y) p ∧ avoid y z (4*p+1) := by
  simp only [pool,baseSet,mem_filter,Nat.mem_primesLE,baseEvent,one_dvd,and_true,and_assoc]

lemma pool_lower (D X y z : ℕ) :
    ∑ S ∈ kept D z, scaled y S * selectMass X y (den (lg y S)) ≤
      ∑ p ∈ pool X y z, logp p := by
  let U := (baseSet X 1).filter (clean banned (small y))
  have he (d : ℕ) : selectMass X y d = ∑ p ∈ U, if d ∣ 4*p+1 then logp p else 0 := by
    unfold selectMass sieved
    rw [←sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [U,baseSet,mem_filter,baseEvent,one_dvd,and_true]
    tauto
  simp_rw [he,mul_sum]
  rw [sum_comm]
  change _ ≤ ∑ p ∈ U.filter (fun p => avoid y z (4*p+1)), logp p
  conv_rhs => rw [sum_filter]
  refine sum_le_sum fun p _ => ?_
  have h := mul_le_mul_of_nonneg_right (lower_avoid D z y (4*p+1)) (Real.log_natCast_nonneg p)
  simpa only [logp,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul,one_mul] using h

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {D z y k : ℕ} {S T A : Finset ℕ}

lemma mapped_sum {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    (i : α → β) (f : α → ℝ) (g : β → ℝ)
    (hi : ∀ a ∈ s, i a ∈ t) (hj : Set.InjOn i s)
    (hl : ∀ a ∈ s, f a ≤ g (i a)) (hg : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc
    _ ≤ ∑ a ∈ s, g (i a) := sum_le_sum hl
    _ = ∑ b ∈ s.image i, g b := (sum_image hj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hi) (fun b hb _ => hg b hb)

lemma eq_den (hs : ∀ p ∈ S, Nat.Prime p) (ht : ∀ p ∈ T, Nat.Prime p)
    (e : den S = den T) : S = T := by rw [←den_pr hs,e,den_pr ht]

lemma den_mono (h : S ⊆ T) (ht : ∀ p ∈ T, Nat.Prime p) : den S ≤ den T :=
  Nat.le_of_dvd (den_pos ht) ((den_dvd (fun p hx => ht p (h hx))).mpr
    fun p hx => (den_dvd ht).mp (dvd_refl _) p (h hx))

lemma harmonic_sum (D : ℕ) :
    ∑ i ∈ Icc 1 D, (i:ℝ)⁻¹ = (harmonic D:ℝ) := by
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]

lemma den_sum {R : Finset (Finset ℕ)}
    (hp : ∀ S ∈ R, ∀ p ∈ S, Nat.Prime p) (hd : ∀ S ∈ R, den S ≤ D) :
    ∑ S ∈ R, (den S:ℝ)⁻¹ ≤ 1 + Real.log D := by
  refine le_trans ?_ (harmonic_le_one_add_log D)
  rw [←harmonic_sum]
  exact mapped_sum den _ _ (fun S hs => mem_Icc.mpr ⟨den_pos (hp S hs),hd S hs⟩)
    (fun a ha b hb he => eq_den (hp _ ha) (hp _ hb) he) (fun _ _ => le_rfl) (by intros; positivity)

lemma size_bound (hp : ∀ p ∈ S, Nat.Prime p) (hd : den S ≤ D) :
    (S.card:ℝ) * Real.log 2 ≤ Real.log D := by
  have he : 2^S.card ≤ den S := by
    simpa only [prod_const,den] using (prod_le_prod' (s := S) (f := fun _ => 2)
      (g := fun p => p) (fun p hx => (hp p hx).two_le))
  have hl : (2:ℝ)^S.card ≤ D := by exact_mod_cast he.trans hd
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hl

lemma den_trunc (hy : 1 ≤ y) {P : Finset ℕ} (h : ∀ p ∈ P, p ≤ y)
    (hs : S ∈ trunc P k) : den S ≤ y^k := by
  obtain ⟨ha,hb⟩ := mem_trunc.mp hs
  calc
    _ ≤ ∏ _ ∈ S, y := prod_le_prod' fun p hx => h p (ha hx)
    _ = y^S.card := prod_const _
    _ ≤ y^k := Nat.pow_le_pow_right hy hb

lemma sm_lg_eq {B : Finset ℕ} (ha : ∀ p ∈ A, y < p) (hb : ∀ p ∈ B, p ≤ y) :
    lg y (A ∪ B) = A ∧ sm y (A ∪ B) = B := by
  constructor
  · ext p
    rw [lg,mem_filter,mem_union]
    exact ⟨fun h => h.1.resolve_right (fun b => (not_lt.mpr (hb _ b)) h.2),
      fun h => ⟨Or.inl h,ha _ h⟩⟩
  · ext p
    rw [sm,mem_filter,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun a => (not_lt.mpr h.2) (ha _ a)),
      fun h => ⟨Or.inr h,hb _ h⟩⟩

lemma den_union {B : Finset ℕ} (ha : ∀ p ∈ A, y < p) (hb : ∀ p ∈ B, p ≤ y) :
    den (A ∪ B) = den A * den B := by
  apply prod_union
  exact disjoint_left.mpr fun p hp hb' => (not_lt.mpr (hb _ hb')) (ha p hp)

def packed (y : ℕ) (u : Finset ℕ × Finset ℕ) :=
  (den (sm y u.1),3 * den (lg y u.1) * den u.2)

lemma separated {B A' B' : Finset ℕ}
    (ha : ∀ p ∈ A, Nat.Prime p ∧ y < p) (hb : B ⊆ small y)
    (hc : ∀ p ∈ A', Nat.Prime p ∧ y < p) (hd : B' ⊆ small y)
    (he : 3 * den A * den B = 3 * den A' * den B') :
    A = A' ∧ B = B' := by
  have la (p) (hp : p ∈ A) := (ha p hp).2
  have lb (p) (hp : p ∈ B) := (mem_small.mp (hb hp)).1
  have lc (p) (hp : p ∈ A') := (hc p hp).2
  have ld (p) (hp : p ∈ B') := (mem_small.mp (hd hp)).1
  rw [mul_assoc,mul_assoc,←den_union la lb,←den_union lc ld] at he
  have ha' (p) (hp : p ∈ A ∪ B) := (mem_union.mp hp).elim
    (fun h => (ha _ h).1) (fun h => (mem_small.mp (hb h)).2.1)
  have hc' (p) (hp : p ∈ A' ∪ B') := (mem_union.mp hp).elim
    (fun h => (hc _ h).1) (fun h => (mem_small.mp (hd h)).2.1)
  have h := eq_den ha' hc' (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) he)
  have e1 := sm_lg_eq la lb
  have e2 := sm_lg_eq lc ld
  rw [h] at e1
  exact ⟨e1.1.symm.trans e2.1,e1.2.symm.trans e2.2⟩

lemma above (y : ℕ) (hs : S ∈ kept D z) : ∀ p ∈ lg y S, Nat.Prime p ∧ y < p :=
  fun p hp => ⟨lg_prime (kept_prime hs) p hp,(mem_filter.mp hp).2⟩

lemma packed_inj (D z y k : ℕ) :
    Set.InjOn (packed y) (↑(kept D z ×ˢ trunc (small y) k) : Set (Finset ℕ × Finset ℕ)) := by
  rintro ⟨S,T⟩ hs ⟨A,B⟩ ha he
  obtain ⟨hs,ht⟩ := mem_product.mp hs
  obtain ⟨ha,hb⟩ := mem_product.mp ha
  have e1 : den (sm y S) = den (sm y A) := congrArg Prod.fst he
  have e2 : 3 * den (lg y S) * den T = 3 * den (lg y A) * den B := congrArg Prod.snd he
  obtain ⟨h1,h2⟩ := separated (above y hs) (mem_trunc.mp ht).1
    (above y ha) (mem_trunc.mp hb).1 e2
  refine Prod.ext (eq_den (kept_prime hs) (kept_prime ha) ?_) h2
  rw [←split_den y S,←split_den y A,e1,h1]

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {D z y k X Q : ℕ} {S A : Finset ℕ}

def totalErr (X Q : ℕ) := ∑ q ∈ Icc 1 Q, err X q

def boundQ (D y k : ℕ) := 3 * D * y^(2*k+1)

lemma packed_range (hd : 1 ≤ D) (hz : z ≤ D) (hy : 1 ≤ y)
    (u : Finset ℕ × Finset ℕ) (hu : u ∈ kept D z ×ˢ trunc (small y) (2*k+1)) :
    packed y u ∈ Icc 1 D ×ˢ Icc 1 (boundQ D y k) := by
  obtain ⟨hs,ht⟩ := mem_product.mp hu
  have hp := kept_prime hs
  have hl := kept_den hd hz hs
  have hm := (mem_trunc.mp ht).1
  have hq := den_pos (S := u.2) (fun p hx => (mem_small.mp (hm hx)).2.1)
  have hg := den_pos (lg_prime (y := y) hp)
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨den_pos (sm_prime hp),
    (den_mono (filter_subset _ _) hp).trans hl⟩,mem_Icc.mpr ⟨?_,?_⟩⟩
  · exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 3) hg) hq
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left 3
      ((den_mono (filter_subset _ _) hp).trans hl))
      (den_trunc hy (fun p hx => (mem_small.mp hx).1) ht)

lemma aggregate (hd : 1 ≤ D) (hz : z ≤ D) (hy : 1 ≤ y) (X k : ℕ) :
    ∑ S ∈ kept D z, (den (sm y S):ℝ)⁻¹ * defect X (den (lg y S)) y k ≤
      (1+Real.log D) * (2^(2*k+1) * totalErr X (boundQ D y k)) := by
  let c := (2:ℝ)^(2*k+1)
  let f (u : Finset ℕ × Finset ℕ) :=
    (den (sm y u.1):ℝ)⁻¹ * ((2:ℝ)^u.2.card * err X (3 * den (lg y u.1) * den u.2))
  let g (v : ℕ × ℕ) := (v.1:ℝ)⁻¹ * (c * err X v.2)
  have hc : 0 ≤ c := by unfold c; positivity
  have h0 : 0 ≤ totalErr X (boundQ D y k) := sum_nonneg fun q _ => err_nonneg _ _
  calc
    _ = ∑ u ∈ kept D z ×ˢ trunc (small y) (2*k+1), f u := by
      simp only [defect,f,sum_product,mul_sum]
    _ ≤ ∑ v ∈ Icc 1 D ×ˢ Icc 1 (boundQ D y k), g v := by
      refine mapped_sum (packed y) f g (packed_range hd hz hy) (packed_inj _ _ _ _) ?_ ?_
      · intro u hu
        have h := (mem_trunc.mp (mem_product.mp hu).2).2
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (err_nonneg _ _)) (by positivity)
      · intro v _
        exact mul_nonneg (by positivity) (mul_nonneg hc (err_nonneg _ _))
    _ = (harmonic D:ℝ) * (c * totalErr X (boundQ D y k)) := by
      simp only [g,sum_product,←mul_sum,←sum_mul,harmonic_sum,totalErr]
    _ ≤ _ := mul_le_mul_of_nonneg_right (harmonic_le_one_add_log D) (mul_nonneg hc h0)

lemma small_volume (y : ℕ) :
    volume (small y) ratio ∈ Set.Icc (0:ℝ) 1 := by
  have h (p) (hp : p ∈ small y) : 0 ≤ 1 - ratio p := by
    have hh : (3:ℝ) < p := by exact_mod_cast (mem_small.mp hp).2.2
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith))
  exact ⟨prod_nonneg h,prod_le_one h (fun p hp => sub_le_self _
    (ratio_nonneg (mem_small.mp hp).2.1))⟩

lemma eps_nonneg (y k : ℕ) : 0 ≤ epsBrun y k :=
  div_nonneg (prod_nonneg fun p hp => add_nonneg zero_le_one
    (mul_nonneg (by norm_num) (ratio_nonneg (mem_small.mp hp).2.1))) (by positivity)

lemma prod_loss (A : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ p ∈ A, f p ∈ Set.Icc (0:ℝ) 1) :
    1 - ∏ p ∈ A, (1-f p) ≤ ∑ p ∈ A, f p := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    have h1 := h p (mem_insert_self _ _)
    have h2 (q) (hq : q ∈ A) := h q (mem_insert_of_mem hq)
    have h3 := prod_le_one (s := A) (f := fun q => 1-f q)
      (fun q hq => sub_nonneg.mpr (h2 q hq).2) (fun q hq => sub_le_self _ (h2 q hq).1)
    rw [prod_insert hp,sum_insert hp]
    nlinarith only [ih h2,mul_le_mul_of_nonneg_left h3 h1.1]

def loss (D y : ℕ) := (Real.log D / Real.log 2) * (y:ℝ)⁻¹

lemma totient_loss (hp : ∀ p ∈ A, Nat.Prime p ∧ y < p)
    (hy : 0 < y) (hD : den A ≤ D) :
    1 - cost (den A) / den A ≤ loss D y := by
  have hq (p) (h : p ∈ A) := (hp p h).1
  have he : cost (den A) / den A = ∏ p ∈ A, (1 - (p:ℝ)⁻¹) := by
    rw [cost_den hq,den,Nat.cast_prod,←prod_div_distrib]
    apply prod_congr rfl
    intro p h
    have hh : (p:ℝ) ≠ 0 := by exact_mod_cast (hq _ h).ne_zero
    rw [sub_div,div_self hh,one_div]
  rw [he]
  refine (prod_loss A (fun p => (p:ℝ)⁻¹) ?_).trans ?_
  · intro p h
    exact ⟨by positivity,inv_le_one_of_one_le₀ (by exact_mod_cast (hq p h).pos)⟩
  calc
    _ ≤ ∑ _ ∈ A, (y:ℝ)⁻¹ := sum_le_sum fun p h =>
      (inv_anti₀ (by exact_mod_cast hy : (0:ℝ) < y) (by exact_mod_cast (hp p h).2.le))
    _ = A.card * (y:ℝ)⁻¹ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
      (size_bound hq hD)) (by positivity)

lemma unit_bounds {d : ℕ} (X : ℕ) (hd : 0 < d) {L : ℝ} (hl : 1 - cost d / d ≤ L)
    (hu : L ≤ 1/2) :
    unitMass X d ≤ X * (d:ℝ)⁻¹ ∧
    |unitMass X d - X / 2 * (d:ℝ)⁻¹| ≤ X * (d:ℝ)⁻¹ * L := by
  have hp := cost_pos hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hc : cost d ≤ (d:ℝ) := by unfold cost; exact_mod_cast Nat.totient_le d
  have hn : 0 ≤ 1 - cost d / d := sub_nonneg.mpr ((div_le_iff₀ hd').mpr (by simpa using hc))
  have hd2 : (d:ℝ) ≤ 2 * cost d := by
    have := (le_div_iff₀ hd').mp (show (1:ℝ)/2 ≤ cost d / d by linarith)
    linarith
  have hb : unitMass X d ≤ X * (d:ℝ)⁻¹ := by
    rw [unitMass,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd' hd2
  have hp' : 0 ≤ unitMass X d := by unfold unitMass; positivity
  have he : unitMass X d - X / 2 * (d:ℝ)⁻¹ = unitMass X d * (1 - cost d / d) := by
    unfold unitMass
    field_simp
  refine ⟨hb,?_⟩
  rw [he,abs_of_nonneg (mul_nonneg hp' hn)]
  exact mul_le_mul hb hl hn (by positivity)

lemma scaled_defect (hx : 2 ≤ X) (hy : 3 ≤ y) (hd : 1 ≤ D) (hz : z ≤ D)
    (hu : loss D y ≤ 1/2) (hs : S ∈ kept D z) (k : ℕ) :
    |scaled y S * selectMass X y (den (lg y S)) -
      (X / 2 * volume (small y) ratio) * (sgn S * (den S:ℝ)⁻¹)| ≤
        (den (sm y S):ℝ)⁻¹ * defect X (den (lg y S)) y k +
        X * (epsBrun y k + loss D y) * (den S:ℝ)⁻¹ := by
  let d := den (lg y S)
  let V := volume (small y) ratio
  have hv : V ∈ Set.Icc (0:ℝ) 1 := small_volume _
  have ha := above y hs
  have hD : d ≤ D := (den_mono (filter_subset _ _) (kept_prime hs)).trans (kept_den hd hz hs)
  have hc := totient_loss ha (by omega) hD
  have hp := den_pos (lg_prime (y := y) (kept_prime hs))
  obtain ⟨h1,h2⟩ := unit_bounds X hp hc hu
  have he : |selectMass X y d - X / 2 * (d:ℝ)⁻¹ * V| ≤
      defect X d y k + X * (d:ℝ)⁻¹ * (epsBrun y k + loss D y) := by
    refine (abs_sub_le _ (unitMass X d * V) _).trans ?_
    have hb := high_bracket hx hy k ha
    rw [←sub_mul,abs_mul,abs_of_nonneg hv.1]
    rw [mul_add ((X:ℝ) * (d:ℝ)⁻¹),←add_assoc]
    exact add_le_add (hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h1
      (eps_nonneg _ _)))) ((mul_le_of_le_one_right (abs_nonneg _) hv.2).trans h2)
  have hf : (den S:ℝ)⁻¹ = (den (sm y S):ℝ)⁻¹ * (d:ℝ)⁻¹ := by
    rw [←mul_inv,←Nat.cast_mul,split_den]
  calc
    _ = |scaled y S * (selectMass X y d - X / 2 * (d:ℝ)⁻¹ * V)| := by
      rw [hf]
      unfold scaled V d
      ring_nf
    _ ≤ (den (sm y S):ℝ)⁻¹ *
        (defect X d y k + X * (d:ℝ)⁻¹ * (epsBrun y k + loss D y)) := by
      rw [abs_mul,scaled,abs_mul,sign_abs,one_mul,abs_of_nonneg (by positivity : 0 ≤ (den (sm y S):ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [hf]; unfold d; ring

def budget (X D y k : ℕ) :=
  (1 + Real.log D) * (2^(2*k+1) * totalErr X (boundQ D y k)) +
  X * (epsBrun y k + loss D y) * (1 + Real.log D)

lemma lower_estimate (hx : 2 ≤ X) (hy : 3 ≤ y) (hd : 1 ≤ D) (hz : z ≤ D)
    (hu : loss D y ≤ 1/2) (k : ℕ) :
    X / 2 * volume (small y) ratio * mainTerm D z - budget X D y k ≤
      ∑ p ∈ pool X y z, logp p := by
  refine le_trans ?_ (pool_lower D X y z)
  have hn : 0 ≤ loss D y := by
    have := Real.log_natCast_nonneg D
    unfold loss
    positivity
  have hp := eps_nonneg y k
  rw [sub_le_comm,mainTerm,mul_sum,←sum_sub_distrib]
  refine le_trans (sum_le_sum (s := kept D z) (fun S hs =>
    (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (scaled_defect hx hy hd hz hu hs k)))) ?_
  rw [sum_add_distrib,←mul_sum]
  exact add_le_add (aggregate hd hz (by omega) X k)
    (mul_le_mul_of_nonneg_left (den_sum (fun _ hs => kept_prime hs)
      (fun _ hs => kept_den hd hz hs)) (by positivity))

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical
-- Factorial estimate reused from our A363059 (A389148) proof.
lemma zLF {X:ℕ} (_hx:0 < X):
    ∑ p∈ X.primesLE,(↑(X/p:ℕ):ℝ)*Real.log p≤ X * Real.log (X:ℝ):=by
  have he:X.primesLE=X.factorial.primeFactors:=by
    ext p
    rw [Nat.mem_primesLE,Nat.mem_primeFactors]
    by_cases h:p.Prime
    · simp [h,h.dvd_factorial,Nat.factorial_ne_zero]
    · simp [h]
  have h1:=Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero X)
  rw [← he] at h1
  have h2:=Real.log_le_log (by exact_mod_cast Nat.factorial_pos X:(0:ℝ) < X.factorial)
    (show (X.factorial:ℝ)≤(X:ℝ)^X by exact_mod_cast Nat.factorial_le_pow X)
  rw [Real.log_pow] at h2
  conv_lhs at h2 => rw [h1,Nat.cast_prod,Real.log_prod (by
    intro p hp
    have:= (Nat.mem_primesLE.mp hp).2.pos
    positivity)]
  apply le_trans _ h2
  apply sum_le_sum
  intro p hp
  rw [Nat.cast_pow,Real.log_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
  apply Nat.cast_le.mpr
  obtain ⟨hl,pr⟩:=Nat.mem_primesLE.mp hp
  rw [Nat.factorization_factorial pr (Nat.lt_succ_self _)]
  simpa using single_le_sum (f:=fun i => X/p^i) (fun _ _ => Nat.zero_le _)
    (show 1∈ Ico 1 (Nat.log p X + 1) from mem_Ico.mpr ⟨le_rfl,by have:=Nat.log_pos pr.one_lt hl; omega⟩)
lemma zWS2 (Z:ℝ) (hz:1≤ Z) (S:Finset ℕ)
    (hs:∀ p∈ S,Nat.Prime p∧(p:ℝ)≤ Z):
    ∑ p∈ S,Real.log p * (p:ℝ)⁻¹≤2*Real.log Z:=by
  let N:= ⌊Z⌋₊
  have hn:0 < N:=Nat.floor_pos.mpr hz
  have hs':S ⊆ N.primesLE:=fun p hp =>
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs p hp).2,(hs p hp).1⟩
  have hn':0 < (N:ℝ):=by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hn'
  calc
    _≤2 * ∑ p∈ S,(↑(N/p:ℕ):ℝ)*Real.log p:=by
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun p hp => ?_
      have he:(N:ℝ) * (p:ℝ)⁻¹≤2 * ↑(N/p:ℕ):=by
        have h1:=Nat.lt_floor_add_one ((N:ℝ)/p)
        rw [Nat.floor_div_natCast,Nat.floor_natCast] at h1
        have h2:(1:ℝ)≤↑(N/p:ℕ):=by
          exact_mod_cast Nat.div_pos (Nat.mem_primesLE.mp (hs' hp)).1 (hs p hp).1.pos
        rw [← div_eq_mul_inv]
        linarith
      nlinarith only [mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg p)]
    _≤2 * (N * Real.log (N:ℝ)):=by
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs'
        (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))).trans
        (zLF hn)) (by norm_num)
    _≤_:=by
      nlinarith only [mul_le_mul_of_nonneg_left
        (Real.log_le_log hn' (Nat.floor_le (by linarith:0≤ Z))) hn'.le]
def auxProd (P : Finset ℕ) := ∏ p ∈ P, (1+(p:ℝ)⁻¹)

lemma aux_pos (P : Finset ℕ) : 0 < auxProd P := prod_pos fun p _ => by positivity

lemma aux_expand (P : Finset ℕ) :
    auxProd P = ∑ S ∈ P.powerset, (den S:ℝ)⁻¹ := by
  simp only [auxProd,prod_one_add,den,Nat.cast_prod,prod_inv_distrib]

lemma aux_moment (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    ∑ S ∈ P.powerset, Real.log (den S) * (den S:ℝ)⁻¹ ≤
      (∑ p ∈ P, Real.log p * (p:ℝ)⁻¹) * auxProd P := by
  induction P using Finset.induction_on with
  | empty => simp [den]
  | @insert p P hn ih =>
    have hp' := hp p (mem_insert_self _ _)
    have hq (q) (hq : q ∈ P) := hp q (mem_insert_of_mem hq)
    have he (S) (hs : S ∈ P.powerset) :
        Real.log (den (insert p S)) * (den (insert p S):ℝ)⁻¹ =
          Real.log p * (p:ℝ)⁻¹ * (den S:ℝ)⁻¹ +
          (p:ℝ)⁻¹ * (Real.log (den S) * (den S:ℝ)⁻¹) := by
      have hh := den_pos (S := S) (fun q hx => hq q (mem_powerset.mp hs hx))
      rw [show den (insert p S) = p * den S from prod_insert
        (show p ∉ S from fun h => hn (mem_powerset.mp hs h)),
        Nat.cast_mul,Real.log_mul (by exact_mod_cast hp'.ne_zero) (by exact_mod_cast hh.ne'),
        mul_inv]
      ring
    rw [sum_powerset_insert hn,sum_congr rfl he,sum_add_distrib,←mul_sum,←mul_sum,
      ←aux_expand,sum_insert hn,show auxProd (insert p P) = (1+(p:ℝ)⁻¹)*auxProd P from prod_insert hn]
    have h0 := mul_nonneg (Real.log_natCast_nonneg p) (inv_nonneg.mpr (Nat.cast_nonneg p))
    have h1 := aux_pos P
    nlinarith only [ih hq,mul_le_mul_of_nonneg_left (ih hq)
      (by positivity : 0 ≤ (p:ℝ)⁻¹),mul_nonneg (mul_nonneg h0
      (by positivity : 0 ≤ (p:ℝ)⁻¹)) h1.le]

def auxCap (Y : ℕ) := 2+8*Real.log Y

lemma aux_upper {P : Finset ℕ} {Y : ℕ} (hy : 1 < Y)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y) : auxProd P ≤ auxCap Y := by
  have hh (S) (hs : S ∈ P.powerset) (p) (hx : p ∈ S) := (hp p (mem_powerset.mp hs hx)).1
  have hl := Real.log_pos (by exact_mod_cast hy : (1:ℝ) < Y)
  let A := P.powerset.filter (fun S => den S ≤ Y^4)
  have hc : ∑ S ∈ A, (den S:ℝ)⁻¹ ≤ 1 + 4*Real.log Y := by
    have := den_sum (R := A) (D := Y^4)
      (fun S hs => hh S (mem_filter.mp hs).1) (fun S hs => (mem_filter.mp hs).2)
    simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using this
  have hb : ∑ S ∈ P.powerset \ A, (den S:ℝ)⁻¹ ≤ auxProd P / 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*Real.log Y by positivity)
    rw [mul_sum]
    calc
      _ ≤ ∑ S ∈ P.powerset \ A, Real.log (den S) * (den S:ℝ)⁻¹ := by
        apply sum_le_sum
        intro S hs
        have h : Y^4 < den S := lt_of_not_ge fun h =>
          (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,h⟩)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have he := Real.log_le_log (by positivity : (0:ℝ) < (Y:ℝ)^4)
          (by exact_mod_cast h.le : (Y:ℝ)^4 ≤ den S)
        simpa only [Real.log_pow,Nat.cast_ofNat] using he
      _ ≤ ∑ S ∈ P.powerset, Real.log (den S) * (den S:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun S _ _ =>
          mul_nonneg (Real.log_natCast_nonneg _) (by positivity)
      _ ≤ _ := by
        refine (aux_moment P (fun p hx => (hp p hx).1)).trans ?_
        have h := zWS2 Y (by exact_mod_cast hy.le) P
          (fun p hx => ⟨(hp p hx).1,by exact_mod_cast (hp p hx).2⟩)
        linarith only [mul_le_mul_of_nonneg_right h (aux_pos P).le]
  have hs : A ⊆ P.powerset := filter_subset _ _
  have hx := sum_sdiff (f := fun S => (den S:ℝ)⁻¹) hs
  rw [←aux_expand] at hx
  unfold auxCap
  linarith only [hx,hb,hc]

lemma euler_lower (Y : ℕ) :
    (harmonic Y:ℝ) ≤ ∏ p ∈ Y.primesLE, (1 - (p:ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n:ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intro a b; simp [mul_comm] }
  have hf {p : ℕ} (h : Nat.Prime p) : ‖f p‖ < 1 := by
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  have he := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hf (Y+1)).2
  let A := Icc 1 Y
  let g (n : ↥A) : ↥(Y+1).smoothNumbers :=
    ⟨n.val,Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.property).1
      (Nat.lt_succ_of_le (mem_Icc.mp n.property).2)⟩
  have hi : Function.Injective g := fun a b h => Subtype.ext (congrArg (fun x : ↥(Y+1).smoothNumbers => x.val) h)
  change _ ≤ ∏ p ∈ (Y+1).primesBelow, (1 - f p)⁻¹
  rw [←he.tsum_eq,←harmonic_sum,←sum_attach A]
  have h := he.summable.sum_le_tsum (A.attach.image g)
    (by intro i _; change 0 ≤ (i.val:ℝ)⁻¹; positivity)
  rw [sum_image hi.injOn] at h
  exact h

lemma auxCap_pos (Y : ℕ) : 0 < auxCap Y := by
  unfold auxCap
  have := Real.log_natCast_nonneg Y
  positivity

lemma ratio_lo {Y : ℕ} (hy : 1 < Y) :
    1 / (auxCap Y)^8 ≤ volume (small Y) ratio := by
  have hu := aux_upper (P := small Y) hy (fun p hx =>
    ⟨(mem_small.mp hx).2.1,(mem_small.mp hx).1⟩)
  have hc := one_div_le_one_div_of_le (pow_pos (aux_pos _) 8)
    (pow_le_pow_left₀ (aux_pos _).le hu 8)
  apply hc.trans
  rw [one_div,auxProd,←prod_pow,←prod_inv_distrib]
  refine prod_le_prod (by intros; positivity) ?_
  intro p hp
  have hh : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p from (mem_small.mp hp).2.2)
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ (p:ℝ)⁻¹ by
    have := inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p)
    linarith) 8
  norm_num at h
  refine (inv_anti₀ (by positivity) h).trans ?_
  unfold ratio
  have h1 : (0:ℝ) < p := by linarith
  have h2 : (0:ℝ) < p-1 := by linarith
  field_simp
  linarith

lemma inflation_upper {P : Finset ℕ} {Y : ℕ} (hy : 1 < Y)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≤ Y)
    (f : ℕ → ℝ) (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 3 * (p:ℝ)⁻¹) :
    inflation P f ≤ (auxCap Y)^6 := by
  refine le_trans ?_ (pow_le_pow_left₀ (aux_pos _).le (aux_upper hy hp) 6)
  rw [auxProd,←prod_pow]
  apply prod_le_prod (fun p h => add_nonneg zero_le_one (mul_nonneg (by norm_num) (hf p h).1))
  intro p h
  have hp0 := inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p)
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ (p:ℝ)⁻¹ by linarith) 6
  norm_num at hb
  linarith only [hb,(hf p h).2]

lemma infl_small {Y : ℕ} (hy : 1 < Y) :
    inflation (small Y) ratio ≤ (auxCap Y)^6 := by
  refine inflation_upper hy (fun p hx => ⟨(mem_small.mp hx).2.1,(mem_small.mp hx).1⟩) _ ?_
  intro p h
  have hp : (3:ℝ) < p := by exact_mod_cast (mem_small.mp h).2.2
  have hd : (0:ℝ) < p-1 := by linarith
  have hp0 : (0:ℝ) < p := by linarith
  unfold ratio
  exact ⟨by positivity,by field_simp; linarith⟩

def oddP (Y : ℕ) := Y.primesLE.erase 2

lemma mem_oddP {p Y : ℕ} : p ∈ oddP Y ↔ p ≤ Y ∧ p.Prime ∧ 2 < p := by
  rw [oddP,mem_erase,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.2.1,h.2.2,lt_of_le_of_ne h.2.2.two_le (Ne.symm h.1)⟩,
    fun h => ⟨h.2.2.ne',h.1,h.2.1⟩⟩

lemma euler_odd {Y : ℕ} (hy : 1 < Y) :
    ∏ p ∈ oddP Y, (1-(p:ℝ)⁻¹) ≤ 2/Real.log Y := by
  let a := ∏ p ∈ oddP Y, (1-(p:ℝ)⁻¹)
  have hp : 0 < a := prod_pos fun p h => sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (mem_oddP.mp h).2.1.one_lt))
  have hl := Real.log_pos (by exact_mod_cast hy : (1:ℝ) < Y)
  have he := euler_lower Y
  have h2 : 2 ∈ Y.primesLE := Nat.mem_primesLE.mpr ⟨hy,Nat.prime_two⟩
  rw [←mul_prod_erase _ _ h2,prod_inv_distrib] at he
  have hh : Real.log Y ≤ (harmonic Y:ℝ) := by
    simpa only [Nat.floor_natCast] using log_le_harmonic_floor Y (Nat.cast_nonneg _)
  have h3 : Real.log Y ≤ 2 * a⁻¹ := by
    apply hh.trans
    norm_num at he
    exact he
  rw [←div_eq_mul_inv] at h3
  exact (le_div_iff₀ hl).mpr (by rw [mul_comm]; exact (le_div_iff₀ hp).mp h3)

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {m q c a N H k r t : ℕ} {S : Finset ℕ}

lemma residue_count (N : ℕ) (hc : c < m) :
    |(∑ _ ∈ (range N).filter (fun x => x % m = c), (1:ℝ)) - (N:ℝ)/m| ≤ 1 := by
  let L := (N+m-1-c)/m
  have hm : 0 < m := by omega
  have hl (j : ℕ) : j < L ↔ m*j+c < N := by
    change j+1 ≤ (N+m-1-c)/m ↔ _
    rw [Nat.le_div_iff_mul_le hm,mul_comm (j+1),mul_add,mul_one]
    omega
  have hcard : (range L).card = ((range N).filter (fun x => x%m = c)).card := by
    apply card_bij (fun i _ => m*i+c)
    · intro i hi
      refine mem_filter.mpr ⟨mem_range.mpr ((hl i).mp (mem_range.mp hi)),?_⟩
      rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel e)
    · intro x hx
      obtain ⟨h0,h1⟩ := mem_filter.mp hx
      have he : m*(x/m)+c = x := by rw [←h1,Nat.div_add_mod]
      exact ⟨x/m,mem_range.mpr ((hl _).mpr (he.trans_lt (mem_range.mp h0))),he⟩
  have hlo : N ≤ m*L+m := by have := mt (hl L).mpr (lt_irrefl L); omega
  have hhi : m*L ≤ N+m := by
    by_cases h : L = 0
    · simp [h]
    have := (hl (L-1)).mp (Nat.sub_lt (Nat.pos_of_ne_zero h) (by decide))
    rw [show m*L = m*(L-1)+m by rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]]
    omega
  rw [sum_const,←hcard,card_range,nsmul_eq_mul,mul_one,abs_le]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hl' : (N:ℝ) ≤ m*L+m := by exact_mod_cast hlo
  have hh' : (m:ℝ)*L ≤ N+m := by exact_mod_cast hhi
  constructor <;> field_simp <;> linarith

def twinRate (a p : ℕ) := (roots a p:ℝ) / p

lemma roots_range (a p : ℕ) : 1 ≤ roots a p ∧ roots a p ≤ 2 := by
  unfold roots; split <;> norm_num

lemma twin_mass (N a : ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    |masses (range N) (fun _ => 1) (twin a) S -
      (N:ℝ) * ∏ p ∈ S, twinRate a p| ≤ 2^S.card := by
  have h := sys_mass (range N) (fun _ => 1) ((N:ℝ)/den S) 1
    (sys_prod (twin a) (roots a) hs (fun q hq => twin_sys a (hs q hq)))
    (fun r hr _ => residue_count N hr)
  have he : (N:ℝ) * ∏ p ∈ S, twinRate a p = N / (den S:ℝ) * ↑(∏ p ∈ S, roots a p) := by
    unfold twinRate den
    rw [prod_div_distrib,Nat.cast_prod,Nat.cast_prod]
    ring
  rw [he]
  refine h.trans ?_
  rw [mul_one]
  have hh : ∏ p ∈ S, roots a p ≤ 2^S.card :=
    (prod_le_prod' (fun p _ => (roots_range a p).2)).trans_eq (prod_const 2)
  exact_mod_cast hh

lemma twin_nonneg (a p : ℕ) : 0 ≤ twinRate a p := by unfold twinRate; positivity

lemma twin_inflation (hh : 1 < H) (a : ℕ) :
    inflation (oddP H) (twinRate a) ≤ (auxCap H)^6 := by
  refine inflation_upper hh (fun p hx => ⟨(mem_oddP.mp hx).2.1,(mem_oddP.mp hx).1⟩) _ ?_
  intro p h
  refine ⟨twin_nonneg _ _,?_⟩
  rw [twinRate,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (roots_range a p).2.trans (by decide : 2 ≤ 3)) (by positivity)

lemma simple_correction (ht : 0 < t) (hp : ∀ p ∈ S, Nat.Prime p ∧ p ∣ t) :
    auxProd S ≤ 1 + Real.log t := by
  have hq (p) (hx : p ∈ S) := (hp p hx).1
  have hd : den S ≤ t := Nat.le_of_dvd ht ((den_dvd hq).mpr (fun p hx => (hp p hx).2))
  rw [aux_expand]
  exact den_sum (fun A ha p hx => hq p (mem_powerset.mp ha hx))
    (fun A ha => (den_mono (mem_powerset.mp ha) hq).trans hd)

lemma twin_factor (hr : r.Prime) (hrh : H < r) (h : q ∈ oddP H) :
    0 ≤ 1 - twinRate (r*t) q ∧
    1 - twinRate (r*t) q ≤ (1-(q:ℝ)⁻¹)^2 * (if q ∣ t then (1+(q:ℝ)⁻¹)^2 else 1) := by
  obtain ⟨h1,h2,h3⟩ := mem_oddP.mp h
  have hq : (2:ℝ) < q := by exact_mod_cast h3
  have hq0 : (0:ℝ) < q := by linarith
  have hqr : ¬ q ∣ r := fun hd => ((h1.trans_lt hrh).ne') ((hr.dvd_iff_eq h2.ne_one).mp hd)
  unfold twinRate roots
  simp only [h2.dvd_mul,hqr,false_or]
  by_cases hd : q ∣ t
  · rw [if_pos hd,if_pos hd,Nat.cast_one,one_div]
    have hlo := inv_nonneg.mpr hq0.le
    have hu := inv_anti₀ (by norm_num : (0:ℝ)<2) hq.le
    norm_num at hu
    constructor
    · linarith
    · nlinarith only [sq_nonneg ((q:ℝ)⁻¹^2),mul_le_mul_of_nonneg_left hu hlo]
  · rw [if_neg hd,if_neg hd,mul_one,Nat.cast_ofNat,div_eq_mul_inv]
    have hu := inv_anti₀ (by norm_num : (0:ℝ)<2) hq.le
    norm_num at hu
    constructor <;> nlinarith [sq_nonneg ((q:ℝ)⁻¹)]

lemma twin_volume (hh : 1 < H) (hr : r.Prime) (hrh : H < r) (ht : 0 < t) :
    volume (oddP H) (twinRate (r*t)) ≤ (2/Real.log H)^2 * (1+Real.log t)^2 := by
  have hc := simple_correction (S := (oddP H).filter (· ∣ t)) ht
    (fun p hx => ⟨(mem_oddP.mp (mem_filter.mp hx).1).2.1,(mem_filter.mp hx).2⟩)
  have ha : 0 ≤ ∏ p ∈ oddP H, (1-(p:ℝ)⁻¹) :=
    prod_nonneg fun p hx => sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (mem_oddP.mp hx).2.1.pos))
  refine le_trans (prod_le_prod (fun p hx => (twin_factor (t := t) hr hrh hx).1)
    (fun p hx => (twin_factor (t := t) hr hrh hx).2)) ?_
  rw [prod_mul_distrib,prod_pow,←prod_filter,prod_pow]
  exact mul_le_mul (pow_le_pow_left₀ ha (euler_odd hh) 2)
    (pow_le_pow_left₀ (aux_pos _).le hc 2) (sq_nonneg _) (sq_nonneg _)

def charge (H k : ℕ) : ℝ := ((H:ℝ)^(2*k+1)) * 2^(2*k+1)

lemma count_charge (hh : 1 < H) (k : ℕ) :
    ∑ S ∈ trunc (oddP H) (2*k+1), (2:ℝ)^S.card ≤ charge H k := by
  have hp (S) (hs : S ∈ trunc (oddP H) (2*k+1)) (p) (hx : p ∈ S) :=
    (mem_oddP.mp ((mem_trunc.mp hs).1 hx)).2.1
  calc
    _ ≤ ∑ _ ∈ Icc 1 (H^(2*k+1)), (2:ℝ)^(2*k+1) := by
      exact mapped_sum den _ _ (fun S hs => mem_Icc.mpr
        ⟨den_pos (hp S hs),den_trunc hh.le (fun p hx => (mem_oddP.mp hx).1) hs⟩)
        (fun a ha b hb he => eq_den (hp _ ha) (hp _ hb) he)
        (fun S hs => pow_le_pow_right₀ (by norm_num) (mem_trunc.mp hs).2) (by intros; positivity)
    _ = _ := by simp [charge]

def survive (N H a : ℕ) := (range N).filter (clean (twin a) (oddP H))

def twinCost (H k T : ℕ) : ℝ :=
  (2/Real.log H)^2 * (1+Real.log T)^2 + (auxCap H)^6 / 2^(2*k)

lemma twinCost_nonneg (H k T : ℕ) : 0 ≤ twinCost H k T := by
  unfold twinCost
  positivity

lemma twin_count (hh : 1 < H) (hr : r.Prime) (hrh : H < r) (ht : 0 < t)
    {T : ℕ} (htT : t ≤ T) (k N : ℕ) :
    ((survive N H (r*t)).card:ℝ) ≤ (N:ℝ) * twinCost H k T + charge H k := by
  have he := sieve_bound (range N) (fun _ => 1) (twin (r*t)) (oddP H) k
    (twinRate (r*t)) (N:ℝ) (fun S => 2^S.card) (fun _ _ => zero_le_one)
    (fun p _ => twin_nonneg _ _) (by positivity)
    (fun S hs => twin_mass N _ (fun p hx => (mem_oddP.mp ((mem_trunc.mp hs).1 hx)).2.1))
  have hs : sieved (range N) (fun _ => 1) (twin (r*t)) (oddP H) =
      ((survive N H (r*t)).card:ℝ) := by simp [sieved,survive]
  rw [hs] at he
  have hv := twin_volume hh hr hrh ht
  have ht1 := Real.log_le_log (by exact_mod_cast ht : (0:ℝ) < t) (Nat.cast_le.mpr htT)
  have ht2 := Real.log_natCast_nonneg t
  have hv' := mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1:ℝ)) ht1) 2) (sq_nonneg _)))
    (Nat.cast_nonneg (α:=ℝ) N)
  have hx := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (twin_inflation hh (r*t)) (by positivity : 0 ≤ (2:ℝ)^(2*k))) (Nat.cast_nonneg (α:=ℝ) N)
  unfold twinCost
  linarith only [(abs_le.mp he).2,hv',hx,count_charge hh k]

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {X J z H y k r s t p : ℕ}

lemma theta_upper (N : ℕ) :
    ∑ p ∈ N.primesLE, Real.log p ≤ 2*N := by
  rw [←Chebyshev.theta_eq_sum_primesLE_log]
  refine (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)).trans
    (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N))
  rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9]

lemma theta_subset {S : Finset ℕ} (h : S ⊆ X.primesLE) :
    ∑ p ∈ S, Real.log p ≤ 2*X :=
  (sum_le_sum_of_subset_of_nonneg h (fun p _ _ => Real.log_natCast_nonneg p)).trans (theta_upper X)

def band (z J : ℕ) := (z*2^J).primesLE.filter (z < ·)

lemma band_mem : r ∈ band z J ↔ r ≤ z*2^J ∧ r.Prime ∧ z < r := by
  simp only [band,mem_filter,Nat.mem_primesLE,and_assoc]

lemma band_card (z J : ℕ) : (band z J).card ≤ z*2^J := by
  have h : band z J ⊆ Icc 1 (z*2^J) := by
    intro p hp
    have := band_mem.mp hp
    exact mem_Icc.mpr ⟨this.2.1.pos,this.1⟩
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card h

lemma band_estimate (hz : 1 < z) (J : ℕ) :
    ∑ r ∈ band z J, (r:ℝ)⁻¹ ≤ 4*J / Real.log z := by
  have hl := Real.log_pos (by exact_mod_cast hz : (1:ℝ) < z)
  induction J with
  | zero =>
    have hh : band z 0 = ∅ := by
      ext r
      simp only [band_mem,pow_zero,mul_one,notMem_empty,iff_false]
      omega
    simp [hh]
  | succ J ih =>
    let N := z*2^J
    have hn : 0 < N := by unfold N; positivity
    have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
    have he : z*2^(J+1) = 2*N := by unfold N; ring
    let B := band z (J+1) \ band z J
    have hu : band z J ⊆ band z (J+1) := by
      intro r hr
      have h := band_mem.mp hr
      exact band_mem.mpr ⟨h.1.trans (by rw [he]; change N ≤ 2*N; omega),h.2⟩
    have hs : B ⊆ (2*N).primesLE := by
      intro r hr
      have h := band_mem.mp (mem_sdiff.mp hr).1
      exact Nat.mem_primesLE.mpr ⟨he ▸ h.1,h.2.1⟩
    have hb : ∑ r ∈ B, (r:ℝ)⁻¹ ≤ 4/Real.log z := by
      apply (le_div_iff₀ hl).mpr
      apply le_of_mul_le_mul_right _ hn'
      rw [sum_mul,sum_mul]
      refine le_trans (b := ∑ r ∈ B, Real.log r) (sum_le_sum ?_) ((theta_subset hs).trans ?_)
      · intro r hr
        have h := band_mem.mp (mem_sdiff.mp hr).1
        have hnr : N < r := lt_of_not_ge fun a => (mem_sdiff.mp hr).2 (band_mem.mpr ⟨a,h.2⟩)
        have hnr' : (N:ℝ) ≤ r := by exact_mod_cast hnr.le
        have hr' : (0:ℝ) < r := hn'.trans_le hnr'
        have hz' : (0:ℝ) < z := by exact_mod_cast (show 0 < z by omega)
        have hlr := Real.log_le_log hz' (Nat.cast_le.mpr h.2.2.le)
        calc
          _ ≤ (r:ℝ)⁻¹ * Real.log r * r := by gcongr
          _ = Real.log r := by field_simp
      · push_cast; linarith
    rw [←sum_sdiff hu]
    push_cast
    calc
      _ ≤ 4/Real.log z + 4*J/Real.log z := add_le_add hb ih
      _ = _ := by ring

def capS (X r t : ℕ) := 10*X/(r*t)

def pairs (X H J r : ℕ) := ∑ t ∈ Icc 1 (2^J), ((survive (capS X r t) H (r*t)).card:ℝ)

def pairCost (X H J k : ℕ) :=
  (10*(X:ℝ)) * twinCost H k (2^J) * (1+Real.log (↑(2^J:ℕ)))

lemma pair_bound_r (hh : 1 < H) (hr : r.Prime) (hrh : H < r) (X J k : ℕ) :
    pairs X H J r ≤ pairCost X H J k * (r:ℝ)⁻¹ + ((2^J:ℕ):ℝ) * charge H k := by
  let c := twinCost H k (2^J)
  have hc : 0 ≤ c := twinCost_nonneg _ _ _
  let M := (10*(X:ℝ))*c*(r:ℝ)⁻¹
  have hm : 0 ≤ M := by unfold M; positivity
  calc
    _ ≤ ∑ t ∈ Icc 1 (2^J:ℕ), (M * (t:ℝ)⁻¹ + charge H k) := by
      apply sum_le_sum
      intro t ht
      obtain ⟨h1,h2⟩ := mem_Icc.mp ht
      refine (twin_count hh hr hrh h1 h2 k _).trans (add_le_add ?_ le_rfl)
      have hd : ((capS X r t):ℝ) ≤ 10*(X:ℝ)/((r:ℝ)*t) := by
        have hr0 := hr.pos
        apply (le_div_iff₀ (by positivity)).mpr
        exact_mod_cast Nat.div_mul_le_self (10*X) (r*t)
      refine le_trans (mul_le_mul_of_nonneg_right hd hc) (le_of_eq ?_)
      unfold M
      ring
    _ = M * (harmonic (2^J):ℝ) + ((2^J:ℕ):ℝ) * charge H k := by
      rw [sum_add_distrib,←mul_sum,harmonic_sum]
      simp
    _ ≤ _ := by
      apply add_le_add _ le_rfl
      refine (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _) hm).trans (le_of_eq ?_)
      unfold M c pairCost
      ring

def pairBudget (X H J z k : ℕ) :=
  pairCost X H J k * (4*J/Real.log z) + (z:ℝ) * ((2:ℝ)^J)^2 * charge H k

lemma pair_all (hh : 1 < H) (hz : H ≤ z) (X J k : ℕ) :
    ∑ r ∈ band z J, pairs X H J r ≤ pairBudget X H J z k := by
  have hc : 0 ≤ pairCost X H J k := by
    have := Real.log_natCast_nonneg (2^J)
    have := twinCost_nonneg H k (2^J)
    unfold pairCost
    positivity
  calc
    _ ≤ ∑ r ∈ band z J,
        (pairCost X H J k * (r:ℝ)⁻¹ + ((2^J:ℕ):ℝ)*charge H k) := by
      exact sum_le_sum fun r hr => pair_bound_r hh (band_mem.mp hr).2.1
        (hz.trans_lt (band_mem.mp hr).2.2) X J k
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,pairBudget]
      apply add_le_add (mul_le_mul_of_nonneg_left (band_estimate (hh.trans_le hz) J) hc)
      have hd : ((band z J).card:ℝ) ≤ ((z*2^J:ℕ):ℝ) := by exact_mod_cast band_card z J
      refine le_trans (mul_le_mul_of_nonneg_right hd (by unfold charge; positivity)) (le_of_eq ?_)
      push_cast
      ring

lemma clean_twin (_hh : 1 < H) (_hr : H < r) (hs : H < s) (hsp : s.Prime)
    (hpp : p.Prime) (hp : H < p) (e : 4*p+1 = r*t*s) : clean (twin (r*t)) (oddP H) s := by
  intro q hq h
  obtain ⟨hl,pr,hg⟩ := mem_oddP.mp hq
  rcases h with h | h
  · have := Nat.le_of_dvd pr.pos (show s ∣ q by
      have := (hsp.dvd_iff_eq pr.ne_one).mp h
      rw [this])
    omega
  · rw [←e] at h
    have hd : q ∣ 4*p := by
      apply Nat.modEq_zero_iff_dvd.mp
      exact Nat.ModEq.add_right_cancel' 1 (by simpa using h)
    have hc : q.Coprime 4 := (cop_two pr hg).pow_right 2
    have he := (hpp.dvd_iff_eq pr.ne_one).mp (hc.dvd_of_dvd_mul_left hd)
    omega

lemma no_small_bad (hp : p ∈ pool X y z) (hq : r.Prime) (hm : r%4 = 3)
    (hd : r ∣ 4*p+1) : z < r := by
  obtain ⟨_,_,h3,hc,ha⟩ := pool_mem.mp hp
  have hg : 3 < r := by
    by_contra! h
    have he : r = 3 := by omega
    rw [he,Nat.dvd_iff_mod_eq_zero] at hd
    omega
  by_contra! hl
  by_cases hb : r ≤ y
  · exact hc r (mem_small.mpr ⟨hb,hq,hg⟩) (Or.inr hd)
  · exact ha r (mem_bad.mpr ⟨hl,hq,hm⟩) (lt_of_not_ge hb) hd

def splitGood (p : ℕ) := ∀ d : ℕ, d ∣ 4*p+1 → d % 4 ≠ 3

lemma split_pair (hp : p ∈ pool X y z) (hb : ¬splitGood p) :
    ∃ r s t : ℕ, r.Prime ∧ s.Prime ∧ z < r ∧ z < s ∧ 0 < t ∧ 4*p+1 = r*t*s := by
  unfold splitGood at hb
  push Not at hb
  obtain ⟨d,hd,hm⟩ := hb
  obtain ⟨r,hr,h3,hdr⟩ := prime3 hm
  obtain ⟨u,hu⟩ := hdr.trans hd
  have hm' : u % 4 = 3 := by
    have he : (4*p+1) % 4 = 1 := by omega
    rw [hu,Nat.mul_mod,h3] at he
    omega
  obtain ⟨s,hs,h4,t,ht⟩ := prime3 hm'
  have he : 4*p+1 = r*t*s := by rw [hu,ht]; ring
  refine ⟨r,s,t,hr,hs,no_small_bad hp hr h3 (hdr.trans hd),
    no_small_bad hp hs h4 (by rw [he]; exact dvd_mul_left _ _),?_,he⟩
  by_contra! h
  rw [show t = 0 by omega,mul_zero,zero_mul] at he
  omega

lemma bad_mem (hh : 1 < H) (hz : H ≤ z) (hj : 5*X ≤ z*z*2^J)
    (hp : p ∈ pool X y z) (hg : H < p) (hb : ¬splitGood p) :
    ∃ r ∈ band z J, ∃ t ∈ Icc 1 (2^J), ∃ s ∈ survive (capS X r t) H (r*t),
      (r*t*s)/4 = p := by
  obtain ⟨r,s,t,hr,hs,hrz,hsz,ht,e⟩ := split_pair hp hb
  obtain ⟨hxp,hpp,_⟩ := pool_mem.mp hp
  have h1 : r*t*s ≤ 5*X := by omega
  have h2 := h1.trans hj
  have h3 : 0 < z := by omega
  have hr' : r ≤ z*2^J := by
    apply Nat.le_of_mul_le_mul_right _ h3
    calc
      _ ≤ r*t*s := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ ht) hsz.le
      _ ≤ z*z*2^J := h2
      _ = _ := by ring
  have ht' : t ≤ 2^J := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos h3 h3)
    exact (Nat.mul_le_mul (Nat.mul_le_mul hrz.le hsz.le) (le_refl t)).trans
      (by rw [show r*s*t = r*t*s by ring]; exact h2)
  have hc : s < capS X r t := by
    change s+1 ≤ 10*X/(r*t)
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hr.pos ht),mul_comm,mul_add,mul_one]
    have := Nat.le_mul_of_pos_right (r*t) hs.pos
    omega
  exact ⟨r,band_mem.mpr ⟨hr',hr,hrz⟩,t,mem_Icc.mpr ⟨ht,ht'⟩,s,
    mem_filter.mpr ⟨mem_range.mpr hc,clean_twin hh (hz.trans_lt hrz)
      (hz.trans_lt hsz) hs hpp hg e⟩,by omega⟩

lemma cover_count (A B : Finset ℕ) (C : ℕ → Finset ℕ) (D : ℕ → ℕ → Finset ℕ)
    (F : ℕ → ℕ → ℕ → ℕ)
    (h : ∀ a ∈ A, ∃ b ∈ B, ∃ c ∈ C b, ∃ d ∈ D b c, F b c d = a) :
    (A.card:ℝ) ≤ ∑ b ∈ B, ∑ c ∈ C b, ((D b c).card:ℝ) := by
  let V (b c : ℕ) := (D b c).image (F b c)
  have he : A ⊆ B.biUnion (fun b => (C b).biUnion (V b)) := by
    intro a ha
    obtain ⟨b,hb,c,hc,d,hd,e⟩ := h a ha
    exact mem_biUnion.mpr ⟨b,hb,mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨d,hd,e⟩⟩⟩
  have hm : A.card ≤ ∑ b ∈ B, ∑ c ∈ C b, (D b c).card :=
    (card_le_card he).trans (card_biUnion_le.trans (sum_le_sum fun b _ =>
      card_biUnion_le.trans (sum_le_sum fun c _ => card_image_le)))
  exact_mod_cast hm

def splitLoss (X y z H : ℕ) := (pool X y z).filter fun p => H < p ∧ ¬splitGood p

lemma split_bound (hh : 1 < H) (hz : H ≤ z) (hj : 5*X ≤ z*z*2^J) (y k : ℕ) :
    ((splitLoss X y z H).card:ℝ) ≤ pairBudget X H J z k := by
  apply le_trans _ (pair_all hh hz X J k)
  exact cover_count _ (band z J) (fun _ => Icc 1 (2^J))
    (fun r t => survive (capS X r t) H (r*t)) (fun r t s => (r*t*s)/4)
    (fun _ hx => bad_mem hh hz hj (mem_filter.mp hx).1
      (mem_filter.mp hx).2.1 (mem_filter.mp hx).2.2)

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {X J z H y k p : ℕ}

def triples (p y : ℕ) := ∃ g u v : ℕ, y < g ∧ 0 < u ∧ 0 < v ∧
  2*(2*p-1) = g^2*(u*v)+g*(u+v-1)

def trigLoss (X y z : ℕ) := (pool X y z).filter (fun p => triples p y)

def lastRange (X i u : ℕ) := Icc 1 (4*X / ((i+1)^2*u))

def tripleIndex (i u v : ℕ) := ((i+1)^2*(u*v) + (i+1)*(u+v-1) + 2)/4

lemma triple_cover (h : p ∈ trigLoss X y z) :
    ∃ i ∈ Ico y (4*X), ∃ u ∈ Icc 1 (4*X), ∃ v ∈ lastRange X i u, tripleIndex i u v = p := by
  obtain ⟨hp,g,u,v,hg,hu,hv,he⟩ := mem_filter.mp h
  obtain ⟨hxp,hpr,_⟩ := pool_mem.mp hp
  have hp0 := hpr.pos
  have h1 : g^2*(u*v) ≤ 4*X := by omega
  have h2 : g ≤ 4*X :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) g).trans ((Nat.le_mul_of_pos_right _ (Nat.mul_pos hu hv)).trans h1)
  have h3 : u ≤ 4*X := (Nat.le_mul_of_pos_right _ hv).trans
    ((Nat.le_mul_of_pos_left _ (pow_pos (show 0 < g by omega) 2)).trans h1)
  refine ⟨g-1,mem_Ico.mpr ⟨by omega,by omega⟩,u,mem_Icc.mpr ⟨hu,h3⟩,v,?_,?_⟩
  · rw [lastRange,Nat.sub_add_cancel (by omega : 1 ≤ g)]
    exact mem_Icc.mpr ⟨hv,(Nat.le_div_iff_mul_le (Nat.mul_pos (pow_pos (by omega : 0 < g) 2) hu)).mpr
      (by rw [show v*(g^2*u) = g^2*(u*v) by ring]; exact h1)⟩
  · rw [tripleIndex,Nat.sub_add_cancel (by omega : 1 ≤ g)]
    omega

lemma sum_inverse_square {N y : ℕ} (hy : 0 < y) :
    ∑ i ∈ Ico y N, (((i:ℝ)+1)^2)⁻¹ ≤ (y:ℝ)⁻¹ := by
  by_cases hn : y ≤ N
  · let f (i : ℕ) := (i:ℝ)⁻¹
    calc
      _ ≤ ∑ i ∈ Ico y N, (f i - f (i+1)) := by
        apply sum_le_sum
        intro i hi
        have h0 := hy.trans_le (mem_Ico.mp hi).1
        have hp : (0:ℝ) < i := by exact_mod_cast h0
        unfold f
        rw [Nat.cast_add,Nat.cast_one]
        field_simp
        linarith
      _ = f y - f N := by
        rw [sum_Ico_eq_sub _ hn]
        rw [sum_range_sub' f,sum_range_sub' f]
        ring
      _ ≤ _ := sub_le_self _ (by unfold f; positivity)
  · rw [Ico_eq_empty_of_le (le_of_not_ge hn),sum_empty]
    positivity

def tripleCost (X y : ℕ) := (4*(X:ℝ))*(1+Real.log (↑(4*X:ℕ))) * (y:ℝ)⁻¹

lemma last_sum (X i : ℕ) :
    ∑ u ∈ Icc 1 (4*X), ((lastRange X i u).card:ℝ) ≤
      (4*(X:ℝ)) * (1+Real.log (↑(4*X:ℕ))) * (((i:ℝ)+1)^2)⁻¹ := by
  let c := (4*(X:ℝ)) * (((i:ℝ)+1)^2)⁻¹
  calc
    _ ≤ ∑ u ∈ Icc 1 (4*X:ℕ), c * (u:ℝ)⁻¹ := by
      apply sum_le_sum
      intro u hu
      have hp := (mem_Icc.mp hu).1
      rw [lastRange,Nat.card_Icc,Nat.add_sub_cancel]
      have h : ((4*X / ((i+1)^2*u):ℕ):ℝ) ≤ 4*(X:ℝ)/(((i:ℝ)+1)^2*u) := by
        apply (le_div_iff₀ (by positivity)).mpr
        exact_mod_cast Nat.div_mul_le_self (4*X) ((i+1)^2*u)
      exact h.trans_eq (by unfold c; rw [div_eq_mul_inv,mul_inv]; ring)
    _ = c * (harmonic (4*X):ℝ) := by rw [←mul_sum,harmonic_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log _)
      (by unfold c; positivity)).trans_eq (by unfold c; ring)

lemma triple_bound (X z : ℕ) (hy : 0 < y) :
    ((trigLoss X y z).card:ℝ) ≤ tripleCost X y := by
  refine le_trans (cover_count _ (Ico y (4*X)) (fun _ => Icc 1 (4*X)) (lastRange X)
    tripleIndex (fun _ h => triple_cover h)) ?_
  refine le_trans (sum_le_sum (fun i _ => last_sum X i)) ?_
  rw [←mul_sum]
  have := Real.log_natCast_nonneg (4*X)
  exact mul_le_mul_of_nonneg_left (sum_inverse_square hy) (by positivity)

lemma rough_of_clean (hp : p ∈ pool X y z) :
    ∀ d : ℕ, 1 < d → d ≤ y → ¬ d ∣ 2*p-1 := by
  obtain ⟨_,hpr,h3,hc,_⟩ := pool_mem.mp hp
  intro d hd hl h
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hd.ne'
  have hg := Nat.le_of_dvd (show 0 < d by omega) hqd
  have hh := hqd.trans h
  have hp0 := hpr.pos
  have hh3 : 3 < q := by
    have := hq.two_le
    by_contra! hle
    interval_cases q <;> omega
  refine hc q (mem_small.mpr ⟨hg.trans hl,hq,hh3⟩) (Or.inl ?_)
  exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 2*p)).mpr hh).symm

lemma use_pool (hh : 3 < H) (hz : H ≤ z) (hj : 5*X ≤ z*z*2^J) (hy : 0 < y)
    (h : (H:ℝ) + pairBudget X H J z k + tripleCost X y < (pool X y z).card) :
    ∃ p : ℕ, H < p ∧ p.Prime ∧ 3 < p ∧ p % 3 = 1 ∧
      (∀ d : ℕ, d ∣ 4*p+1 → d % 4 ≠ 3) ∧
      (∀ d : ℕ, 1 < d → d ≤ y → ¬ d ∣ 2*p-1) ∧
      ∀ g u v : ℕ, y < g → 0 < u → 0 < v →
        2*(2*p-1) ≠ g^2*(u*v) + g*(u+v-1) := by
  by_contra hn
  have he : pool X y z ⊆ Icc 1 H ∪ splitLoss X y z H ∪ trigLoss X y z := by
    intro p hp
    obtain ⟨_,hpr,h3,_⟩ := pool_mem.mp hp
    by_cases h0 : p ≤ H
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hpr.pos,h0⟩))
    by_cases h1 : splitGood p
    · apply mem_union_right
      refine mem_filter.mpr ⟨hp,?_⟩
      by_contra h2
      exact hn ⟨p,by omega,hpr,by omega,h3,h1,rough_of_clean hp,
        fun g u v hg hu hv eq => h2 ⟨g,u,v,hg,hu,hv,eq⟩⟩
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,by omega,h1⟩))
  have hb := (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hb
  apply (not_lt.mpr _ h)
  exact (show ((pool X y z).card:ℝ) ≤ H + ((splitLoss X y z H).card:ℝ) +
    ((trigLoss X y z).card:ℝ) by exact_mod_cast hb).trans (add_le_add
      (add_le_add le_rfl (split_bound (by omega) hz hj y k)) (triple_bound X z hy))

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

open OAI.LargePrimeGaps

lemma uniform_error :
    ∃ b : ℕ, ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ,
      Q * (Real.log X)^b ≤ Real.sqrt X → totalErr X Q ≤ X/(Real.log X)^40 := by
  obtain ⟨B,hB,M,hM,X₀,_,h⟩ := zBV2 41 (by norm_num)
  let b := ⌈B⌉₊ + 42
  refine ⟨b,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (M+2)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop X₀)] with X hx h0
  change M+2 ≤ Real.log X at hx
  intro Q hQ
  let L := Real.log X
  have hl : 1 ≤ L := by unfold L; linarith
  have hl0 := zero_lt_one.trans_le hl
  have hb : B ≤ (b:ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hq : Q ≤ ⌊(X:ℝ)^(1/2:ℝ) * (Real.log X)^(-B)⌋₊ := by
    apply Nat.le_floor
    rw [←Real.sqrt_eq_rpow,Real.rpow_neg hl0.le,←div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hl0 _)).mpr
    have hlb := Real.rpow_le_rpow_of_exponent_le hl hb
    rw [Real.rpow_natCast] at hlb
    exact (mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg _)).trans hQ
  have hmain : ∑ q ∈ Icc 1 Q, (zEE X q:ℝ) ≤ M * X / L^41 := by
    have hh := h X h0
    conv_rhs at hh => rw [Real.rpow_neg hl0.le,←div_eq_mul_inv,
      show (41:ℝ) = ↑(41:ℕ) by norm_num,Real.rpow_natCast]
    exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hq)
      (fun q _ _ => NNReal.coe_nonneg _)).trans hh
  have hq' : Q * (L^41*L) ≤ Real.sqrt X := by
    rw [←pow_succ]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl
      (show 41+1 ≤ b by unfold b; omega)) (Nat.cast_nonneg _)).trans hQ
  have h2 : Q*(2*Real.sqrt X*L) ≤ 2*X/L^41 := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hq' (Real.sqrt_nonneg X),
      Real.sq_sqrt (Nat.cast_nonneg X)]
  unfold totalErr err
  rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  refine (add_le_add hmain h2).trans ?_
  change M * X / L^41 + 2 * X / L^41 ≤ (X:ℝ) / L^40
  rw [←add_div,←add_mul,show L^41 = L*L^40 by ring,←div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hl0).mpr
    (by rw [mul_comm (X:ℝ)]; exact mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))) (by positivity)

lemma main_eventually :
    ∀ᶠ D : ℕ in atTop, ∀ z : ℕ, 16*z ≤ D →
      1 / (4*Real.log D) ≤ mainTerm D z := by
  obtain ⟨b,hb⟩ := uniform_error
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hb,ht.eventually (eventually_ge_atTop (8:ℝ)),eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (zEL (↑(b+1:ℕ)) (by norm_num : (0:ℝ) < 1/2))] with D h hL hd hq
  change 8 ≤ Real.log D at hL
  change (Real.log D)^(↑(b+1:ℕ):ℝ) ≤ (D:ℝ)^(1/2:ℝ) at hq
  rw [Real.rpow_natCast,←Real.sqrt_eq_rpow,pow_succ'] at hq
  have hd0 : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hl : 0 < Real.log D := by linarith
  have hh := h 4 ((mul_le_mul_of_nonneg_right
    (show (↑(4:ℕ):ℝ) ≤ Real.log D by norm_num; linarith) (pow_nonneg hl.le b)).trans hq)
  have he : err D 4 ≤ (D:ℝ)/8 := by
    refine (single_le_sum (f := err D) (fun q _ => err_nonneg _ _)
      (show 4 ∈ Icc 1 4 from mem_Icc.mpr ⟨by decide,le_rfl⟩)).trans (hh.trans ?_)
    exact div_le_div_of_nonneg_left hd0.le (by norm_num)
      (hL.trans (le_self_pow₀ (by linarith) (by decide)))
  have hp := (theta_bound hd (by decide : 3 < 4) (by decide)).trans he
  have h4 : cost 4 = 2 := by rw [cost,show Nat.totient 4 = 2 by decide]; norm_num
  rw [h4] at hp
  intro z hz
  have hz' : 16*(z:ℝ) ≤ D := by exact_mod_cast hz
  have hut : theta z 4 3 ≤ 2*z := theta_subset (fun p hx =>
    Nat.mem_primesLE.mpr ⟨(prog_mem.mp hx).1,(prog_mem.mp hx).2.1⟩)
  have hlow : (D:ℝ)/4 ≤ theta D 4 3 - theta z 4 3 := by linarith only [(abs_le.mp hp).1,hut,hz']
  have hm := (mul_le_mul_of_nonneg_right hlow hd0.le).trans
    (main_lower (by omega : 1 ≤ D) (by omega : z ≤ D))
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 3*(D:ℝ)^2 by positivity)
  linarith only [hm,sq_nonneg (D:ℝ)]

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

def Z (n : ℕ) := 2^(10*n^20)
def W (n : ℕ) := 2^(n^2)
def D (n : ℕ) := 16*Z n
def H (n : ℕ) := 2^(n^19)
def J (n : ℕ) := 2*n^2+3
def X (n : ℕ) := (Z n * W n)^2
def Y (n : ℕ) := n^100

variable {n k b : ℕ}

lemma choose_scale (b L : ℕ) : ∃ n k : ℕ, L ≤ n ∧ 1000 ≤ n ∧ 100*b ≤ n ∧
    100*k ≤ n ∧ 2^k = Y n ∧ (auxCap (Y n))^8 ≤ n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1:ℝ) < 2)
  have he : ∀ᶠ j : ℕ in atTop, (10000*(j:ℝ))^8 ≤ (2:ℝ)^j := by
    filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 10000^8 by positivity))] with j hj
    change (j:ℝ)^8/2^j < 1/10000^8 at hj
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at hj
    exact (mul_pow (10000:ℝ) j 8).trans_le hj.le
  obtain ⟨j,hj,h1,h2,h3,h4⟩ := (he.and ((eventually_ge_atTop L).and
    ((eventually_ge_atTop 1000).and ((eventually_ge_atTop (100*b)).and
      (eventually_ge_atTop 1))))).exists
  have h5 : j ≤ 2^j := Nat.lt_two_pow_self.le
  have h6 : 100*(j*100) ≤ 2^j := by
    have hu : 10000*(j:ℝ) ≤ (2:ℝ)^j :=
      (le_self_pow₀ (by have hc : (1:ℝ) ≤ j := by exact_mod_cast h4
                        linarith) (by decide : 8 ≠ 0)).trans hj
    rw [show 100*(j*100) = 10000*j by ring]
    exact_mod_cast hu
  have hy : 2^(j*100) = Y (2^j) := by rw [pow_mul,Y]
  refine ⟨2^j,j*100,h1.trans h5,h2.trans h5,h3.trans h5,h6,hy,?_⟩
  rw [←hy]
  have hu : auxCap (2^(j*100)) ≤ 10000*(j:ℝ) := by
    unfold auxCap
    push_cast
    rw [Real.log_pow]
    push_cast
    have hc : (1:ℝ) ≤ j := by exact_mod_cast h4
    nlinarith only [hc,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg j)]
  push_cast
  exact (pow_le_pow_left₀ (auxCap_pos _).le hu 8).trans hj

lemma z_pos (n : ℕ) : 0 < Z n := by unfold Z; positivity
lemma w_pos (n : ℕ) : 0 < W n := by unfold W; positivity
lemma x_pos (n : ℕ) : 0 < X n := pow_pos (Nat.mul_pos (z_pos n) (w_pos n)) _

lemma n_lt_z (_hn : 1 ≤ n) : n < Z n := by
  have h : n ≤ n^20 := Nat.le_self_pow (by decide) _
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

lemma n_lt_h (n : ℕ) : n < H n :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) n))

lemma h_le_z (hn : 1 ≤ n) : H n ≤ Z n := by
  have h : n^19 ≤ n^20 := Nat.pow_le_pow_right hn (by decide)
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma z_le_x (n : ℕ) : Z n ≤ X n :=
  (Nat.le_mul_of_pos_right _ (w_pos n)).trans (Nat.le_self_pow (by decide) _)

lemma y_big (hn : 1000 ≤ n) : 3 ≤ Y n :=
  (show 3 ≤ n by omega).trans (Nat.le_self_pow (by decide) n)

lemma dyadic (n : ℕ) : 2^(J n) = (W n)^2 * 8 := by
  rw [J,pow_add,mul_comm 2 (n^2),pow_mul,W,show (2:ℕ)^3 = 8 by decide]

lemma band_size (n : ℕ) : 5*X n ≤ Z n*Z n*2^(J n) := by
  rw [dyadic,X,mul_pow,←sq]
  nlinarith only [Nat.zero_le ((Z n)^2 * (W n)^2)]

lemma w_le_z (hn : 1 ≤ n) : W n ≤ Z n := by
  have h : n^2 ≤ n^20 := Nat.pow_le_pow_right hn (by decide)
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma log_z_lo (n : ℕ) : 5*(n:ℝ)^20 ≤ Real.log (Z n) := by
  rw [Z,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right
    (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 20)]

lemma log_z_hi (n : ℕ) : Real.log (Z n) ≤ 10*(n:ℝ)^20 := by
  rw [Z,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  push_cast
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

lemma log_h_lo (n : ℕ) : (n:ℝ)^19 / 2 ≤ Real.log (H n) := by
  rw [H,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right
    (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 19)]

lemma log_h_hi (n : ℕ) : Real.log (H n) ≤ (n:ℝ)^19 := by
  rw [H,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  push_cast
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

lemma log_x (hn : 1 ≤ n) :
    (n:ℝ)^20 ≤ Real.log (X n) ∧ Real.log (X n) ≤ 40*(n:ℝ)^20 := by
  have hz := z_pos n
  have hw := w_pos n
  have he := Real.log_le_log (by exact_mod_cast hw : (0:ℝ) < W n) (Nat.cast_le.mpr (w_le_z hn))
  rw [X,Nat.cast_pow,Nat.cast_mul,Real.log_pow,Real.log_mul (by positivity) (by positivity)]
  norm_num
  constructor <;> linarith only [log_z_lo n,log_z_hi n,Real.log_natCast_nonneg (W n),he,
    pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) 20]

lemma log_d (hn : 1 ≤ n) : 1 + Real.log (D n) ≤ 20*(n:ℝ)^20 := by
  have hz := z_pos n
  have h16 : Real.log 16 ≤ 4 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  rw [D,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
  have he : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [log_z_hi n,h16,show (1:ℝ) ≤ (n:ℝ)^20 from one_le_pow₀ he]

lemma log_j (hn : 1 ≤ n) : 1 + Real.log (↑(2^(J n):ℕ)) ≤ 6*(n:ℝ)^2 := by
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hj : (J n:ℝ) ≤ 5*(n:ℝ)^2 := by unfold J; push_cast; linarith [show (1:ℝ) ≤ (n:ℝ)^2 from one_le_pow₀ hh]
  have hu := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (J n))
    (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
  linarith [show (1:ℝ) ≤ (n:ℝ)^2 from one_le_pow₀ hh]

lemma limit_nat (hn : 1000 ≤ n) (hb : 100*b ≤ n) (hk : 100*k ≤ n) (he : 2^k = Y n) :
    48 * (Y n)^(2*k+1) * (n^21)^b ≤ W n := by
  have hd : n ≤ 2^n := Nat.lt_two_pow_self.le
  calc
    _ ≤ 2^6 * (2^k)^(2*k+1) * ((2^n)^21)^b := by
      rw [he]
      gcongr
      norm_num
    _ = 2^(6 + k*(2*k+1) + n*(21*b)) := by
      conv_rhs => rw [pow_add,pow_add,pow_mul 2 k,pow_mul 2 n,pow_mul (2^n)]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      have h1 := Nat.mul_le_mul_right n hk
      have h2 := Nat.mul_le_mul_left n hb
      have h3 := Nat.mul_le_mul_left k (by omega : 2*k+1 ≤ n)
      nlinarith only [h1,h2,h3,hn]

lemma limit_real (hn : 1000 ≤ n) (hb : 100*b ≤ n) (hk : 100*k ≤ n) (he : 2^k = Y n) :
    boundQ (D n) (Y n) k * (Real.log (X n))^b ≤ Real.sqrt (X n) := by
  have hn' : 1000 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl : Real.log (X n) ≤ ((n^21:ℕ):ℝ) := by
    refine (log_x (by omega : 1 ≤ n)).2.trans ?_
    rw [Nat.cast_pow,pow_succ' (n:ℝ) 20]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hh := Real.log_natCast_nonneg (X n)
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hl b)
    (Nat.cast_nonneg _)) ?_
  conv_rhs => rw [X,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]
  have he' : boundQ (D n) (Y n) k * (n^21)^b ≤ Z n * W n := by
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (Z n) (limit_nat hn hb hk he))
    unfold boundQ D
    ring
  exact_mod_cast he'

lemma charge_limit (hn : 1000 ≤ n) (hk : 100*k ≤ n) :
    n^100 * (2^(J n))^2 * ((H n)^(2*k+1) * 2^(2*k+1)) ≤ Z n := by
  have h1 : 1 ≤ n := by omega
  have h2 : n ≤ n^19 := Nat.le_self_pow (by decide) _
  have h3 : n^2 ≤ n^19 := Nat.pow_le_pow_right h1 (by decide)
  have h4 : n^20 = n*n^19 := pow_succ' _ 19
  calc
    _ ≤ (2^n)^100 * (2^(J n))^2 * ((H n)^(2*k+1) * 2^(2*k+1)) := by
      have := Nat.lt_two_pow_self (n := n)
      gcongr
    _ = 2^(n*100 + J n*2 + (n^19*(2*k+1)+(2*k+1))) := by
      rw [H]
      conv_rhs => rw [pow_add,pow_add,pow_add 2 (n^19*(2*k+1)),pow_mul 2 n,pow_mul 2 (J n),pow_mul 2 (n^19)]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      have ha := Nat.mul_le_mul_left (n^19) (show 2*k+1 ≤ n by omega)
      have hb := Nat.mul_le_mul_right (n^19) hn
      unfold J
      nlinarith only [h2,h3,h4,ha,hb,hk,hn]

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {t x : ℝ} {a b : ℕ}

lemma absorb (hx : 0 ≤ x) (ht : 1 ≤ t) {c : ℝ} (hc : c ≤ t) (hab : b+1 ≤ a) :
    c*x / t^a ≤ x / t^b := by
  have hp := zero_lt_one.trans_le ht
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm c, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hc (by positivity)).trans
    (by rw [←pow_succ']; exact pow_le_pow_right₀ ht hab)) hx

lemma neglect (ht : 1 ≤ t) {c : ℝ} (hc : c ≤ t) (hab : b+1 ≤ a) :
    c / t^a ≤ 1 / t^b := by simpa using absorb zero_le_one ht hc hab

lemma num_budget (ht : 1000 ≤ t) (hx : 0 ≤ x) :
    20*t^20 * (2*t^200*(x/t^800)) +
      x * (1/t^79+1/t^79) * (20*t^20) ≤ x / t^50 := by
  have h : 1 ≤ t := by linarith
  calc
    _ = 40*x/t^580 + 40*x/t^59 := by
      have hp : 0 < t := by linarith
      field_simp; ring
    _ ≤ x/t^51 + x/t^51 :=
      add_le_add (absorb hx h (by linarith) (by decide)) (absorb hx h (by linarith) (by decide))
    _ = 2*x/t^51 := by ring
    _ ≤ _ := absorb hx h (by linarith) (by decide)

lemma num_surplus (ht : 1000 ≤ t) (hx : 0 ≤ x) :
    x / t^43 * (40*t^20) ≤ x / 2 * (1/t) * (1/(4*(20*t^20))) - x/t^50 := by
  have hp : 0 < t := by linarith
  have h : 1 ≤ t := by linarith
  apply le_sub_iff_add_le.mpr
  calc
    _ = 40*x/t^23 + x/t^50 := by field_simp
    _ ≤ x/t^22 + x/t^22 := add_le_add
      (absorb hx h (by linarith) (by decide))
      (div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_right₀ h (by decide : 22 ≤ 50)))
    _ = 2*x/t^22 := by ring
    _ ≤ _ := by
      have hh := absorb (x := x) (a := 22) (b := 21) hx h (show 320 ≤ t by linarith) (by decide)
      rw [show x / 2 * (1/t) * (1/(4*(20*t^20))) = (x/t^21)/160 by ring]
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 160)).mpr
      exact le_trans (le_of_eq (by ring)) hh

lemma num_twin (ht : 10000000 ≤ t) :
    (2/(t^19/2))^2 * (6*t^2)^2 + (10*t^19)^6 / t^200 ≤ 577/t^34 := by
  calc
    _ = 576/t^34 + 1000000/t^86 := by
      have hp : 0 < t := by linarith
      field_simp; ring
    _ ≤ 576/t^34 + 1/t^34 := add_le_add le_rfl (neglect (by linarith) (by linarith) (by decide))
    _ = _ := by ring

lemma num_pairs (ht : 10000000 ≤ t) (hx : 0 ≤ x) :
    (10*x)*(577/t^34)*(6*t^2) * (4*(5*t^2)/(5*t^20)) ≤ x/t^49 := by
  calc
    _ = 138480*x / t^50 := by
      have hp : 0 < t := by linarith
      field_simp; ring
    _ ≤ _ := absorb hx (by linarith) (by linarith) (by decide)

lemma num_clear (ht : 1000 ≤ t) (hx : 0 < x) :
    x/t^100 + (x/t^49+x/t^100) + x/t^79 < x/t^43 := by
  have h : 1 ≤ t := by linarith
  have hp : 0 < t := by linarith
  have h1 := div_le_div_of_nonneg_left hx.le (pow_pos hp 49)
    (pow_le_pow_right₀ h (by decide : 49 ≤ 100))
  have h2 := div_le_div_of_nonneg_left hx.le (pow_pos hp 49)
    (pow_le_pow_right₀ h (by decide : 49 ≤ 79))
  calc
    _ ≤ 4*x/t^49 := by rw [show 4*x/t^49 = 4*(x/t^49) by ring]; linarith only [h1,h2]
    _ ≤ x/t^44 := absorb hx.le h (by linarith) (by decide)
    _ < _ := div_lt_div_of_pos_left hx (by positivity)
      (pow_lt_pow_right₀ (by linarith : 1 < t) (by decide : 43 < 44))

end TriSieve
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {n k b : ℕ}

lemma log_low (hn : 1000 ≤ n) : 0 < Real.log (D n) := by
  apply Real.log_pos
  have := n_lt_z (by omega : 1 ≤ n)
  exact_mod_cast (show 1 < D n by unfold D; omega)

lemma depth_eq (he : 2^k = Y n) : (2:ℝ)^(2*k) = (n:ℝ)^200 := by
  rw [mul_comm 2 k,pow_mul,show (2:ℝ)^k = (n:ℝ)^100 by exact_mod_cast he,←pow_mul]

lemma loss_small (hn : 1000 ≤ n) :
    loss (D n) (Y n) ≤ 1/(n:ℝ)^79 ∧ loss (D n) (Y n) ≤ 1/2 := by
  have ht : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hl := log_d (by omega : 1 ≤ n)
  have hc : Real.log (D n) / Real.log 2 ≤ 40 * (n:ℝ)^20 := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    linarith only [hl,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le
      (pow_nonneg hp.le 20),pow_nonneg hp.le 20]
  have h : loss (D n) (Y n) ≤ 1/(n:ℝ)^79 := by
    rw [loss,Y,Nat.cast_pow,←div_eq_mul_inv]
    calc
      _ ≤ 40*(n:ℝ)^20/n^100 := div_le_div_of_nonneg_right hc (by positivity)
      _ = 40/(n:ℝ)^80 := by field_simp
      _ ≤ _ := neglect (by linarith) (by linarith) (by decide)
  exact ⟨h,h.trans (one_div_le_one_div_of_le (by norm_num)
    ((show (2:ℝ) ≤ n by linarith).trans (le_self_pow₀ (by linarith) (by decide))))⟩

lemma eps_small (hn : 1000 ≤ n) (he : 2^k = Y n) (hc : (auxCap (Y n))^8 ≤ n) :
    epsBrun (Y n) k ≤ 1/(n:ℝ)^79 := by
  have ht : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hy : 1 < Y n := lt_of_lt_of_le (by decide) (y_big hn)
  have hh : 1 ≤ auxCap (Y n) := by unfold auxCap; linarith [Real.log_natCast_nonneg (Y n)]
  have hi := (infl_small hy).trans ((pow_le_pow_right₀ hh (by decide : 6 ≤ 8)).trans hc)
  rw [epsBrun,depth_eq he]
  calc
    _ ≤ (n:ℝ)/n^200 := div_le_div_of_nonneg_right hi (by positivity)
    _ = 1/(n:ℝ)^199 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by decide : 79 ≤ 199))

lemma budget_small (hn : 1000 ≤ n) (he : 2^k = Y n) (hc : (auxCap (Y n))^8 ≤ n)
    (hu : totalErr (X n) (boundQ (D n) (Y n) k) ≤ (X n:ℝ)/(Real.log (X n))^40) :
    budget (X n) (D n) (Y n) k ≤ (X n:ℝ)/n^50 := by
  have ht : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hl := log_d (by omega : 1 ≤ n)
  have hd := log_low hn
  have he' : (2:ℝ)^(2*k+1) = 2*(n:ℝ)^200 := by rw [pow_succ',depth_eq he]
  have hx : (X n:ℝ)/(Real.log (X n))^40 ≤ X n / (n:ℝ)^800 := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    simpa only [←pow_mul,show (20:ℕ)*40 = 800 by decide] using
      pow_le_pow_left₀ (by positivity) (log_x (by omega : 1 ≤ n)).1 40
  rw [budget,he']
  refine le_trans ?_ (num_budget ht (Nat.cast_nonneg (X n)))
  exact add_le_add
    (mul_le_mul hl (mul_le_mul_of_nonneg_left (hu.trans hx) (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun q _ => err_nonneg _ _)) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left
      (add_le_add (eps_small hn he hc) (loss_small hn).1) (by positivity)) hl
      (by positivity) (by positivity))

lemma many_primes (hn : 1000 ≤ n) (he : 2^k = Y n) (hc : (auxCap (Y n))^8 ≤ n)
    (hu : totalErr (X n) (boundQ (D n) (Y n) k) ≤ (X n:ℝ)/(Real.log (X n))^40)
    (hm : 1 / (4*Real.log (D n)) ≤ mainTerm (D n) (Z n)) :
    (X n:ℝ)/(n:ℝ)^43 ≤ (pool (X n) (Y n) (Z n)).card := by
  have ht : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h1 : 1 ≤ n := by omega
  have hz := n_lt_z h1
  have hx := z_le_x n
  have hy := y_big hn
  have hd := log_low hn
  have hv := (one_div_le_one_div_of_le (pow_pos (auxCap_pos _) _) hc).trans
    (ratio_lo (lt_of_lt_of_le (by decide) hy))
  have hl := log_d h1
  have hm' := (one_div_le_one_div_of_le (by positivity : 0 < 4*Real.log (D n))
    (show 4*Real.log (D n) ≤ 4*(20*(n:ℝ)^20) by linarith only [hl])).trans hm
  have hb := lower_estimate (by omega : 2 ≤ X n) hy (by unfold D; omega : 1 ≤ D n)
    (by unfold D; omega : Z n ≤ D n) (loss_small hn).2 k
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 40*(n:ℝ)^20 by positivity)
  refine (num_surplus ht (Nat.cast_nonneg (X n))).trans ?_
  refine le_trans (sub_le_sub (mul_le_mul
    (mul_le_mul_of_nonneg_left hv (by positivity)) hm' (by positivity)
    (mul_nonneg (by positivity) (small_volume _).1)) (budget_small hn he hc hu)) (hb.trans ?_)
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun p h => ?_
  obtain ⟨hl,hpr,_⟩ := pool_mem.mp h
  exact (Real.log_le_log (by exact_mod_cast hpr.pos : (0:ℝ) < p)
    (Nat.cast_le.mpr hl)).trans (log_x h1).2

end TriSieve
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99017b273ee85343c614ac4e9cabc57bb5879c33/reductions/oeis-a400795.R1.lean (via LTS Wiki)
-- Credit: @dwilfand-sys
section
/-!
Source: https://oeis.org/A400795
Petersen, Validashti and Wayland defined the exceptional set. This reduction
follows the prime and large-gcd arguments in the A400795 research manuscripts
at dwilfand-sys/open-math-agents, commit 5d37e98de434449bfaf25b6919061e3d5d4cd9f4.
Credit: @dwilfand-sys

For infinitude, candidate primes impose local conditions which force every
representation to have a large gcd. A separate sieve estimate supplies
candidates avoiding all triples in the resulting factor equation.
For density, a suitable prime divisor of n+1 constructs an explicit pair.
-/

namespace OMA.R_oeis_a400795_R1

open OMA.S_oeis_a400795

def H1 : Prop :=
  ∀ p a b y : ℕ, p.Prime → 3 < p → p % 3 = 1 →
    (∀ d : ℕ, d ∣ 4*p+1 → d % 4 ≠ 3) →
    (∀ d : ℕ, 1 < d → d ≤ y → ¬ d ∣ 2*p-1) →
    1 < a → 1 < b → triangleCount a b = 2*p-1 →
    y < a.gcd b ∧ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧
      2*(2*p-1) = (a.gcd b)^2*(u*v) + (a.gcd b)*(u+v-1)

/-- Select candidates outside the count of positive large-gcd triples. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ p y : ℕ, B < p ∧ p.Prime ∧ 3 < p ∧ p % 3 = 1 ∧
    (∀ d : ℕ, d ∣ 4*p+1 → d % 4 ≠ 3) ∧
    (∀ d : ℕ, 1 < d → d ≤ y → ¬ d ∣ 2*p-1) ∧
    ∀ g u v : ℕ, y < g → 0 < u → 0 < v →
      2*(2*p-1) ≠ g^2*(u*v) + g*(u+v-1)

def H3 : Prop :=
  ∀ n q : ℕ, q.Prime → 2 < q → q < n+1 → q ∣ n+1 →
    Nat.Coprime (q-1) (2*n+1) →
    1 < q-1 ∧ 1 < 2*((n+1)/q)-1 ∧
      triangleCount (q-1) (2*((n+1)/q)-1) = n

def H4 : Prop :=
  let witnesses := fun n : ℕ => (Finset.range (n+1)).filter fun q =>
    q.Prime ∧ 2 < q ∧ q ∣ n+1 ∧ Nat.Coprime (q-1) (2*n+1)
  let miss := fun N : ℕ => ((Finset.Icc 1 N).filter fun n => witnesses n = ∅).card
  Filter.Tendsto (fun N : ℕ => (miss N : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)

theorem assemble : H1 → H2 → H3 → H4 → 
    stronglyNontriangular.Infinite ∧
    Filter.Tendsto (fun N : ℕ => (initialCount N : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  intro obstruction primeSieve witness residueSieve
  constructor
  · intro finite
    obtain ⟨B,hB⟩ := finite.bddAbove
    obtain ⟨p,y,hBp,hp,hp3,hmod,hsplit,hrough,hnone⟩ := primeSieve B
    have hm : 2*p-1 ∈ stronglyNontriangular := by
      refine ⟨by omega, by omega, ?_⟩
      rintro ⟨a,b,ha,hb,ht⟩
      obtain ⟨hg,u,v,hu,hv,he⟩ := obstruction p a b y hp hp3 hmod hsplit hrough ha hb ht
      exact hnone (a.gcd b) u v hg hu hv he
    have hle : 2*p-1 ≤ B := hB hm
    omega
  · let W := fun n : ℕ => (Finset.range (n+1)).filter fun q =>
      q.Prime ∧ 2 < q ∧ q ∣ n+1 ∧ Nat.Coprime (q-1) (2*n+1)
    let miss := fun N : ℕ => ((Finset.Icc 1 N).filter fun n => W n = ∅).card
    have hlim : Filter.Tendsto (fun N : ℕ => (miss N : ℝ) / (N : ℝ))
        Filter.atTop (nhds 0) := residueSieve
    have hcard (N : ℕ) : initialCount N ≤ miss N := by
      classical
      change ((Finset.Icc 1 N).filter fun n => n ∈ stronglyNontriangular).card ≤
        ((Finset.Icc 1 N).filter fun n => W n = ∅).card
      apply Finset.card_le_card
      intro n hn
      obtain ⟨hr,hexc⟩ := Finset.mem_filter.mp hn
      apply Finset.mem_filter.mpr
      refine ⟨hr,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
      intro q hq
      obtain ⟨hqr,hp,hgt,hd,hcop⟩ := Finset.mem_filter.mp hq
      obtain ⟨ha,hb,ht⟩ := witness n q hp hgt (Finset.mem_range.mp hqr) hd hcop
      exact hexc.2.2 ⟨q-1, 2*((n+1)/q)-1, ha, hb, ht⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun _ : ℕ => (0 : ℝ)) tendsto_const_nhds hlim
    · intro N
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro N
      have hc : (initialCount N : ℝ) ≤ (miss N : ℝ) := Nat.cast_le.mpr (hcard N)
      exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg N)

end OMA.R_oeis_a400795_R1
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99017b273ee85343c614ac4e9cabc57bb5879c33/proofs/oeis-a400795.R1.H1.lean (via LTS Wiki)
-- Credit: @xor2k
section
open Nat

theorem OMA.done1 : OMA.R_oeis_a400795_R1.H1 := by
  intro p a b y P _ M S R A B h
  obtain ⟨g, u, v, G, C, rfl, rfl⟩ := exists_coprime' (gcd_pos_of_pos_left b (pos_of_gt A))
  have H (k) := @eq_one_of_dvd_coprimes u v k C
  have := H 2
  change (_-_)/2=_ at h
  rw [gcd_mul_right, C, one_mul] at *
  rw [show u*g*(v*g) + u*g + v*g - g = g*(g*(u*v)+(u+v-1)) by apply Nat.sub_eq_of_eq_add; cases u <;> grind] at h
  have e : 2*(2*p-1) = _ := h ▸ two_mul_div_two_of_even (by grind)
  refine ⟨?_, u, v, by grind, by grind, by grind⟩
  by_contra
  have := le_of_dvd two_pos ((coprime_of_dvd fun k K x => R k K.one_lt (by have := le_of_dvd G x; omega)).dvd_of_dvd_mul_right ⟨_, e⟩)
  interval_cases g
  · have := H 3
    have h : (u+1)*(v+1) = p*4 := by grind
    rcases P.dvd_mul.1 ⟨4, h⟩ with h|h <;> have := le_of_dvd (by omega) h
    · have : v ≤ 3 := by nlinarith
      interval_cases v <;> omega
    · have : u ≤ 3 := by nlinarith
      interval_cases u <;> omega
  · have h : (2*u+1)*(2*v+1) = 4*p+1 := by grind
    grind [S _ ⟨_, h.symm⟩, S _ (Dvd.intro_left _ h)]
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99017b273ee85343c614ac4e9cabc57bb5879c33/proofs/oeis-a400795.R1.H3.lean (via LTS Wiki)
-- Credit: @dreadloop
section
open OMA.S_oeis_a400795

theorem OMA.done3 : OMA.R_oeis_a400795_R1.H3 := by
  intro n q hq hq2 hqn hdvd hcop
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by nlinarith
  have hdiv : (n + 1) / q = k := by
    rw [hk, Nat.mul_div_cancel_left k hq.pos]
  rw [hdiv]
  refine ⟨by omega, by omega, ?_⟩
  unfold triangleCount
  have hq1 : 1 ≤ q := by omega
  have hk1 : 1 ≤ 2 * k := by omega
  have hgcd : Nat.gcd (q - 1) (2 * k - 1) = 1 := by
    have h2n : 2 * n + 1 = (q - 1) * (2 * k) + (2 * k - 1) := by
      zify [hq1, hk1] at hk ⊢
      linarith
    have h1 : Nat.gcd (q - 1) (2 * n + 1) = Nat.gcd (q - 1) (2 * k - 1) := by
      rw [h2n, Nat.gcd_mul_left_add_right]
    rw [← h1]
    exact hcop
  rw [hgcd]
  have h1 : 1 ≤ (q - 1) * (2 * k - 1) + (q - 1) + (2 * k - 1) := by omega
  have hprod : (q - 1) * (2 * k - 1) + (q - 1) + (2 * k - 1) - 1 = 2 * n := by
    zify [hq1, hk1, h1] at hk ⊢
    linarith
  rw [hprod]
  omega
end
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99017b273ee85343c614ac4e9cabc57bb5879c33/proofs/oeis-a400795.R1.H4.lean (via LTS Wiki)
-- Credit: @Ciphore
section
open ArithmeticFunction renaming IsMultiplicative → 𝒾,vonMangoldt_apply_prime → 𝓎,natCoe_apply → 𝓘,zeta_apply → 𝓜,sum_eq_iff_sum_smul_moebius_eq_on → 𝔧,pmul → 𝔨,pdiv_apply → 𝔩,pdiv → 𝔪,id_apply → 𝔫,id → 𝔬
open ArithmeticFunction.vonMangoldt renaming residueClass → 𝒢,residueClass_nonneg → 𝒦,abscissaOfAbsConv_residueClass_le_one → 𝒶,summable_residueClass_non_primes_div → 𝓽,LSeries_residueClass_lower_bound → 𝓾
open Finset renaming mem_filter → 𝒪,Icc → 𝒯,mem_Icc → 𝓈,sum_filter → 𝓔,mem_pi → 𝓨,range → 𝓮,pi → 𝓰,sum_boole → 𝓱,univ → 𝓴,Ioc → 𝔎,sum_const → 𝔗,prod_pos → 𝔜,card_bij → 𝔞,sum_bij → 𝔦,union_sdiff_self_eq_union → 𝕗,sum_union → 𝕘,sum_product' → 𝕙,sum_nonneg → 𝕚,sum_mul → 𝕛,sum_le_sum_of_subset_of_nonneg → 𝕜,sum_le_sum → 𝕝,sum_erase_add → 𝕞,sum_eq_zero → 𝕟,sum_eq_single → 𝕠,sum_biUnion → 𝕡,sum_apply' → 𝕢,sum_Ico_add' → 𝕣,sdiff_subset → 𝕤,prod_sum → 𝕥,prod_range_succ' → 𝕦,prod_primes_dvd → 𝕧,prod_ne_zero_iff → 𝕨,prod_mul_distrib → 𝕩,notMem_empty → 𝕪,mul_prod_erase → 𝕫,mem_erase → 𝕬,mem_coe → 𝕭,mem_biUnion → 𝕮,mem_attach → 𝕯,mem_Ioc → 𝕰,induction_on → 𝕱,filter → 𝕲,dvd_prod_of_mem → 𝕳,disjoint_left → 𝕴,card_univ → 𝕵,card_fin → 𝕶,card → 𝕷,bot_eq_empty → 𝕸,Ico_add_one_right_eq_Icc → 𝕹,Ico_add_one_add_one_eq_Ioc → 𝕺
open Fintype renaming piFinset → 𝓗,mem_piFinset → 𝕖
open Int renaming natAbs_natCast → 𝓯,isCoprime_iff_nat_coprime → 𝓼,cast_natCast → 𝔰,cast_one → 𝕂
open List renaming mem_toFinset → 𝒲,getElem_mem → 𝓙,prod_toFinset → 𝖚,prod_cons → 𝖛,pairwise_iff_getElem → 𝖜,length_map → 𝖝
open MeasureTheory renaming setIntegral_mono_on → 𝕃,integral_neg → 𝕄,integral_const_mul → 𝕆
open Nat renaming pos_of_ne_zero → 𝒰,prime_of_mem_primeFactorsList → 𝒱,cast_nonneg → 𝒴,modEq_zero_iff_dvd → 𝒵,factorization → 𝒷,pos_of_mem_divisors → 𝒹,prime_of_mem_primeFactors → 𝒽,coprime_primes → 𝒿,factorization_le_iff_dvd → 𝓀,factorization_pow → 𝓁,cast_le → 𝓂,mem_divisors → 𝓃,factorization_eq_zero_of_not_dvd → 𝓅,cast_sub → 𝓊,pos_of_mem_primeFactorsList → 𝓋,le_of_dvd → 𝓍,mul_pos → 𝓏,succ_le_iff → 𝓐,div_add_mod → 𝓑,le_floor → 𝓓,prime_dvd_prime_iff_eq → 𝓖,cast_one → 𝓣,mem_primeFactors → 𝓩,factorization_eq_zero_of_not_prime → 𝓪,floor → 𝓬,cast_div → 𝓳,mem_primeFactors_of_ne_zero → 𝓷,gcd_dvd_left → 𝓸,dvd_of_mem_primeFactors → 𝔀,prod_primeFactors_dvd → 𝔃,coprime_pow_right_iff → 𝔄,floor_le → 𝔍,zero_le → 𝔑,chineseRemainder → 𝔒,mul_div_cancel' → 𝔔,add_le_add_left → 𝔖,modEq_iff_dvd' → 𝔙,eq_zero_or_pos → 𝔚,div_mul_cancel → 𝔛,totient_prime → 𝔡,lt_succ_of_le → 𝔢,gcd_dvd_right → 𝔣,floor_natCast → 𝔤,dvd_mul_right → 𝔥,mod_eq_of_lt → 𝔭,lt_of_not_le → 𝔮,gcd_mul_left → 𝔯,totient_pos → 𝔲,totient_mul → 𝔳,mul_add_mod → 𝔴,floor_mono → 𝔹,cast_two → 𝕁,le_ceil → 𝕊,mod_lt → 𝕌
open Nat.Coprime renaming prod_right → 𝓹,prod_left → 𝓻,pow_left → 𝕍,mul_dvd_of_dvd_of_dvd → 𝕎
open Nat.Prime renaming coprime_iff_not_dvd → 𝒳,dvd_iff_one_le_factorization → 𝓛,pow_dvd_iff_le_factorization → 𝕐,ne_zero → 𝕒,factorization_self → 𝕓,dvd_of_dvd_pow → 𝕔,dvd_iff_eq → 𝕕
open Real renaming log → 𝒜,sqrt → 𝒞,log_natCast_nonneg → 𝒥,rpow_nonneg → 𝒩,exp → 𝒬,log_pos → 𝒻,log_nonneg → 𝓇,rpow_natCast → 𝓉,rpow_neg → 𝓌,exp_pos → 𝓒,sqrt_sq → 𝓠,log_exp → 𝓢,log_le_log → 𝓥,exp_le_exp → 𝓦,continuousOn_exp → 𝓧,hasDerivAt_log → 𝓭,rpow_le_rpow_of_exponent_le → 𝓲,one_le_sqrt → 𝓵,one_le_rpow → 𝓶,log_lt_log → 𝓺,rpow_le_rpow_of_nonpos → 𝓿,rpow_mul → 𝔂,sq_sqrt → 𝔅,exp_neg → 𝔇,exp_log → 𝔈,rpow_def_of_pos → 𝔏,log_le_rpow_div → 𝔐,exp_one_lt_d9 → 𝔓,sqrt_eq_rpow → 𝔘,sqrt_nonneg → 𝔟,rpow_one → 𝔶,rpow_add → 𝔷,log_sqrt → 𝔸,log_pow → 𝕀,sqrt_pos → 𝖁,sqrt_mul → 𝖂,sqrt_lt_sqrt → 𝖃,sqrt_le_sqrt_iff → 𝖄,sqrt_le_sqrt → 𝖅,sqrt_le_iff → 𝖆,rpow_sub → 𝖇,one_lt_rpow → 𝖈,mul_self_sqrt → 𝖉,mul_rpow → 𝖊,log_two_lt_d9 → 𝖋,log_two_gt_d9 → 𝖌,log_rpow → 𝖍,log_mul → 𝖎,log_le_sub_one_of_pos → 𝖏,log_inv → 𝖐,inv_rpow → 𝖑,hasDerivAt_rpow_const → 𝖒,hasDerivAt_exp → 𝖓,exp_one_lt_three → 𝖔,exp_one_gt_d9 → 𝖕,exp_mul → 𝖖,exp_add → 𝖗,dist_eq → 𝖘,add_one_le_exp → 𝖙
open Set renaming uIcc_of_le → 𝒸,uIcc → 𝔁,Ioc_subset_Icc_self → 𝔉,mem_univ → 𝔊
open ZMod renaming natCast_eq_zero_iff → 𝓆,isUnit_iff_coprime → 𝓚,val_natCast → 𝕻,natCast_zmod_val → 𝕼,natCast_mod → 𝕽,intCast_eq_intCast_iff → 𝕾,chineseRemainder → 𝕿,card → 𝖀


/-!
# Proof of oeis-a400795.R1.H4

Zero density of positive integers n having no odd prime witness q <= n dividing n + 1
with gcd(q - 1, 2n + 1) = 1, via Dirichlet's theorem in AP (LSeries lower bound),
Brun-Titchmarsh (Selberg sieve), and Chebyshev's second-moment inequality.
-/

/- Selberg sieve and Brun–Titchmarsh adapted under Apache-2.0 from @senamakel, Artin parts.i.R1.H2, PrimeNumberTheoremAnd and artin-grh. -/
section
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
namespace ArithmeticFunction.IsMultiplicative
variable {R:Type*}
end ArithmeticFunction.IsMultiplicative
namespace Aux
theorem sum_over_dvd_ite {α:Type _} [Ring α] {P:ℕ} (hP:P ≠ 0) {n:ℕ} (hn:n ∣ P)
   {f:ℕ → α}:∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
 by
 rw [←𝓔                , Nat.divisors_filter_dvd_of_dvd hP hn]
theorem moebius_inv_dvd_lower_bound (l m:ℕ) (hm:Squarefree m) :
   (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
 have hm_pos:0 < m := 𝒰                  hm.ne_zero
 revert hm
 revert m
 apply (𝔧                                                   
   {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
 intro m hm_pos hm
 rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]
 by_cases hl:l ∣ m
 · rw [if_pos hl, sum_eq_single l]
   · have hmul:m / l * l = m := 𝔛                  hl
     rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
       hmul]
     apply coprime_of_squarefree_mul; rw [hmul]; exact hm
   · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
   · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
 · rw [if_neg hl, sum_eq_zero]; intro d hd
   rw [if_neg, smul_zero]
   by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)
theorem moebius_inv_dvd_lower_bound' {P:ℕ} (hP:Squarefree P) (l m:ℕ) (hm:m ∣ P) :
   (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
 rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
   sum_over_dvd_ite hP.ne_zero hm]
 simp_rw[ite_and, ←sum_filter, filter_comm]
theorem moebius_inv_dvd_lower_bound_real {P:ℕ} (hP:Squarefree P) (l m:ℕ) (hm:m ∣ P) :
   (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d:ℝ) else 0) =
     if l = m then (μ l:ℝ) else 0 := by
 norm_cast
 apply moebius_inv_dvd_lower_bound' hP l m hm
theorem inv_sub_antitoneOn_gt
   {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c:R) :
   AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
 refine antitoneOn_iff_forall_lt.mpr ?_
 intro a ha b hb hab
 rw [Set.mem_Ioi] at ha hb
 gcongr
theorem inv_sub_antitoneOn_Icc
   {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
   (a b c:R) (ha:c < a) :
   AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
 by_cases hab:a ≤ b
 · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
 · simp [hab, Set.Subsingleton.antitoneOn]
theorem inv_antitoneOn_Icc {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
   (a b:R) (ha:0 < a) :
   AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
 convert inv_sub_antitoneOn_Icc a b 0 ha; ring
theorem log_add_one_le_sum_inv (n:ℕ) :
   𝒜        ↑(n+1) ≤ ∑ d ∈ 𝒯          1 n, (d:ℝ)⁻¹ := by
 calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
      _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
      _ ≤ _ := ?_
 · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
 · norm_num
 · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
   apply inv_antitoneOn_Icc
   norm_num
theorem log_le_sum_inv (y:ℝ) (hy:1 ≤ y) :
   𝒜        y ≤ ∑ d ∈ 𝒯          1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
 calc _ ≤ 𝒜        ↑(𝓬         y + 1) := ?_
      _ ≤ _ := ?_
 · gcongr
   apply (le_ceil y).trans
   norm_cast
   exact ceil_le_floor_add_one y
 · apply log_add_one_le_sum_inv
theorem sum_inv_le_log (n:ℕ) (hn:1 ≤ n) :
   ∑ d ∈ 𝒯          1 n, (d:ℝ)⁻¹ ≤ 1 + 𝒜        ↑n :=
 by
 rw [← 𝕞                    (Icc 1 n) _ (by simp [hn]:1 ∈ Icc 1 n), add_comm]
 gcongr
 · norm_num
 simp only [Icc_erase_left]
 calc
   ∑ d ∈ Ico 2 (n + 1), (d:ℝ)⁻¹ = ∑ d ∈ Ico 2 (n + 1), (↑(d + 1) - 1)⁻¹ := ?_
   _ ≤ ∫ x in (2).. ↑(n + 1), (x - 1)⁻¹  := ?_
   _ = 𝒜        ↑n := ?_
 · congr; norm_num;
 · apply @AntitoneOn.sum_le_integral_Ico 2 (n + 1) fun x:ℝ => (x - 1)⁻¹
   · linarith [hn]
   apply inv_sub_antitoneOn_Icc; norm_num
 rw [intervalIntegral.integral_comp_sub_right _ 1, integral_inv]
 · norm_num
 norm_num; simp[hn, show (0:ℝ) < 1 by norm_num]
theorem sum_inv_le_log_real (y:ℝ) (hy:1 ≤ y) :
   ∑ d ∈ 𝒯          1 (⌊y⌋₊), (d:ℝ)⁻¹ ≤ 1 + 𝒜        y := by
 trans (1 + 𝒜        (⌊y⌋₊))
 · apply sum_inv_le_log (⌊y⌋₊)
   apply le_floor; norm_cast
 gcongr
 · norm_cast; apply Nat.lt_of_succ_le; apply le_floor; norm_cast
 · apply floor_le; linarith
theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k:ℕ} (x:ℝ) (hx:1 ≤ x)
   (hP:Squarefree P) :
   (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d:ℝ) else (0:ℝ))
   ≤ (1 + 𝒜        x) ^ k := by
 have hx_pos:0 < x := by
   linarith
 calc
   _ = ∑ d ∈ P.divisors,
         ∑ a ∈ 𝓗                fun _i:Fin k => P.divisors,
           if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d:ℝ)⁻¹ else 0 else 0 := ?_
   _ = ∑ a ∈ 𝓗                fun _i:Fin k => P.divisors,
         if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i:ℝ)⁻¹ else 0 else 0 := ?_
   _ ≤ ∑ a ∈ 𝓗                fun _i:Fin k => P.divisors,
         if ↑(∏ i, a i) ≤ x then ∏ i, (a i:ℝ)⁻¹ else 0 := ?_
   _ ≤ ∑ a ∈ 𝓗                fun _i:Fin k => P.divisors,
         ∏ i, if ↑(a i) ≤ x then (a i:ℝ)⁻¹ else 0 := ?_
   _ = ∏ _i:Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d:ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
   _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d:ℝ)⁻¹ else 0) ^ k := by
     rw [prod_const, 𝕶              ]
   _ ≤ (1 + 𝒜        x) ^ k := ?_
 · apply sum_congr rfl; intro d hd
   rw [mem_divisors] at hd
   simp_rw [ite_and];
   rw [← sum_filter, 𝔗               , ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
     card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, if_pos hd.1]
   simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
 · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
   · apply if_ctx_congr _ _ (fun _ => rfl)
     · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
     · intro; rw [cast_prod, ← prod_inv_distrib]
   · exact fun d _ hd_ne ↦ if_neg fun h => hd_ne.symm h.1
   · exact fun h ↦ if_neg fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
 · apply sum_le_sum; intro a _
   by_cases h:(∏ i, a i ∣ P)
   · rw [if_pos h]
   rw [if_neg h]
   split_ifs with h'
   · apply prod_nonneg; intro i _; norm_num
   · rfl
 · apply sum_le_sum; intro a ha
   split_ifs with h
   · gcongr with i hi
     rw [if_pos]
     apply le_trans _ h
     norm_cast
     rw [←prod_erase_mul (a:=i) (h:= hi)]
     apply Nat.le_mul_of_pos_left
     rw [𝕖                   ] at ha
     apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
   · apply prod_nonneg; intro j _
     split_ifs
     · norm_num
     · rfl
 · rw [←sum_filter]
   gcongr
   trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
   · apply sum_le_sum_of_subset_of_nonneg
     · intro d; rw[mem_filter, mem_Icc]
       intro hd
       constructor
       · rw [𝓐              ]; exact pos_of_mem_divisors hd.1
       · rw [le_floor_iff hx_pos.le]
         exact hd.2
     · norm_num
   apply sum_inv_le_log_real
   linarith
theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h:ℕ} (x:ℝ) (hx:1 ≤ x)
   (hP:Squarefree P) :
   (∑ d ∈ P.divisors, if ↑d ≤ x then (h:ℝ) ^ ω d else (0:ℝ)) ≤
     x * (1 + 𝒜        x) ^ h := by
 trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h:ℝ) ^ ω d / d else (0:ℝ))
 · simp_rw [mul_ite, mul_zero, ←sum_filter]
   gcongr with i hi
   rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
   trans (1*(h:ℝ)^ω i)
   · rw [one_mul]
   gcongr
   rw [mem_filter] at hi
   rw [←div_eq_mul_inv]
   apply one_le_div (by norm_cast; apply 𝒹                       hi.1) |>.mpr hi.2
 rw [←mul_sum];
 gcongr
 apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP
end Aux
end
end

section
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Finset Real Nat Aux BoundingSieve
namespace SelbergSieve
variable (s:BoundingSieve)
section UpperBoundSieve
structure UpperBoundSieve where mk ::
 μPlus:ℕ → ℝ
 hμPlus:IsUpperMoebius μPlus
instance ubToμPlus:CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus
end UpperBoundSieve
section SieveLemmas
theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus:UpperBoundSieve) :
   siftedSum (s := s) ≤ s.totalMass * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
 apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus
end SieveLemmas
section LambdaSquared
private theorem lambdaSquared_eq_zero_of_support_wlog {w:ℕ → ℝ} {y:ℝ}
   (hw:∀ (d:ℕ), ¬d ^ 2 ≤ y → w d = 0)
   {d:ℕ} (hd:¬↑d ≤ y) (d1:ℕ) (d2:ℕ) (h:d = Nat.lcm d1 d2) (hle:d1 ≤ d2) :
   w d1 * w d2 = 0 := by
 rw [hw d2, mul_zero]
 by_contra hyp; apply hd
 apply le_trans _ hyp
 norm_cast
 calc _ ≤ (d1.lcm d2) := by rw [h]
     _ ≤ (d1*d2) := Nat.div_le_self _ _
     _ ≤ _       := ?_
 · rw [sq]; gcongr
theorem lambdaSquared_eq_zero_of_support (w:ℕ → ℝ) (y:ℝ)
   (hw:∀ d:ℕ, ¬d ^ 2 ≤ y → w d = 0) (d:ℕ) (hd:¬d ≤ y) :
   lambdaSquared w d = 0 := by
 dsimp only [lambdaSquared]
 by_cases hy:0 ≤ y
 swap
 · push Not at hd hy
   have:∀ d':ℕ, w d' = 0 := by
     intro d'; apply hw
     have:(0:ℝ) ≤ (d') ^ 2 := by norm_num
     linarith
   apply sum_eq_zero; intro d1 _
   apply sum_eq_zero; intro d2 _
   rw [this d1, this d2]
   simp only [mul_zero, ite_self]
 apply sum_eq_zero; intro d1 _
 apply sum_eq_zero; intro d2 _
 split_ifs with h
 swap
 · rfl
 rcases Nat.le_or_le d1 d2 with hle | hle
 · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
 · rw [mul_comm]
   apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
     (Nat.lcm_comm d1 d2 ▸ h) hle
end LambdaSquared
end SelbergSieve
end
end

section
noncomputable section
open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega
open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
namespace SelbergSieve
variable (s:SelbergSieve)
@[simp]
def selbergBoundingSum:ℝ :=
 ∑ l ∈ divisors s.prodPrimes, if l ^ 2 ≤ s.level then s.selbergTerms l else 0
theorem selbergBoundingSum_pos :
   0 < s.selbergBoundingSum := by
 dsimp only [selbergBoundingSum]
 rw [← sum_filter]
 apply sum_pos;
 · intro l hl
   rw [mem_filter, mem_divisors] at hl
   · apply BoundingSieve.selbergTerms_pos (hl.1.1)
 · simp_rw [Finset.Nonempty, mem_filter]; use 1
   constructor
   · apply one_mem_divisors.mpr prodPrimes_ne_zero
   rw [cast_one, one_pow]
   exact s.one_le_level
theorem selbergBoundingSum_ne_zero:s.selbergBoundingSum ≠ 0 := by
 apply _root_.ne_of_gt
 exact s.selbergBoundingSum_pos
theorem selbergBoundingSum_nonneg:0 ≤ s.selbergBoundingSum := _root_.le_of_lt s.selbergBoundingSum_pos
def selbergWeights:ℕ → ℝ := fun d =>
 if d ∣ s.prodPrimes then
   (s.nu d)⁻¹ * s.selbergTerms d * μ d * s.selbergBoundingSum⁻¹ *
     ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
 else 0
theorem selbergWeights_eq_zero_of_not_dvd {d:ℕ} (hd:¬ d ∣ s.prodPrimes) :
   s.selbergWeights d = 0 := by
 rw [selbergWeights, if_neg hd]
theorem selbergWeights_eq_zero (d:ℕ) (hd:¬d ^ 2 ≤ s.level) :
   s.selbergWeights d = 0 := by
 dsimp only [selbergWeights]
 split_ifs with h
 · rw [mul_eq_zero_of_right _]
   apply 𝕟                 
   refine fun m hm => if_neg ?_
   intro hyp
   have:(d^2:ℝ) ≤ (d*m)^2 := by
     norm_cast;
     refine Nat.pow_le_pow_left ?h 2
     exact Nat.le_mul_of_pos_right _ (𝒹                       hm)
   linarith [hyp.1]
 · rfl
theorem selbergWeights_mul_mu_nonneg (d:ℕ) (hdP:d ∣ s.prodPrimes) :
   0 ≤ s.selbergWeights d * μ d := by
 dsimp only [selbergWeights]
 rw [if_pos hdP, mul_assoc]
 trans ((μ d :ℝ)^2 * (s.nu d)⁻¹ * s.selbergTerms d * s.selbergBoundingSum⁻¹ * ∑ m ∈ divisors s.prodPrimes,
         if (d * m) ^ 2 ≤ s.level ∧ Coprime m d then s.selbergTerms m else 0)
 swap
 · apply le_of_eq; ring
 refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
 · apply sq_nonneg
 · exact inv_nonneg.mpr (le_of_lt <| nu_pos_of_dvd_prodPrimes hdP)
 · exact le_of_lt <| BoundingSieve.selbergTerms_pos hdP
 · exact inv_nonneg.mpr s.selbergBoundingSum_nonneg
 apply sum_nonneg; intro m hm
 split_ifs with h
 · exact le_of_lt <| BoundingSieve.selbergTerms_pos (dvd_of_mem_divisors hm)
 · rfl
lemma sum_mul_subst (k n:ℕ) {f:ℕ → ℝ} (h:∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
     ∑ l ∈ n.divisors, f l
   = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
 by_cases hn: n = 0
 · simp [hn]
 by_cases hkn:k ∣ n
 swap
 · rw [sum_eq_zero, sum_eq_zero]
   · rintro m _
     rw [if_neg]
     rintro h
     apply hkn
     exact (𝔥                 k m).trans h
   · intro l hl; apply h l (dvd_of_mem_divisors hl)
     apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
 trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
 · rw [sum_congr rfl]; intro l hl
   by_cases hkl:k ∣ l
   swap
   · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
     intro m _; rw [ite_id]
   rw [sum_eq_single (l/k)]
   · rw[if_pos]; rw [𝔔                   hkl]
   · intro m _ hmlk
     apply if_neg; revert hmlk; contrapose!; intro hlkm
     rw [hlkm, mul_comm, Nat.mul_div_cancel];
     apply Nat.pos_of_dvd_of_pos hkn (𝒰                  hn)
   · contrapose!; intro _
     rw [mem_divisors]
     exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
 · rw [sum_comm, sum_congr rfl]; intro m _
   split_ifs with hdvd
   · rw [sum_ite_eq_of_mem']
     simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
   · apply sum_eq_zero; intro l hl
     apply if_neg;
     rintro rfl
     simp only [mem_divisors, ne_eq] at hl
     exact hdvd hl.1
theorem selbergWeights_eq_dvds_sum (d:ℕ) :
   s.nu d * s.selbergWeights d =
     s.selbergBoundingSum⁻¹ * μ d *
       ∑ l ∈ divisors s.prodPrimes, if d ∣ l ∧ l ^ 2 ≤ s.level then s.selbergTerms l else 0 := by
 by_cases h_dvd:d ∣ s.prodPrimes
 swap
 · dsimp only [selbergWeights]; rw [if_neg h_dvd]
   rw [sum_eq_zero]
   · ring
   intro l hl; rw [mem_divisors] at hl
   rw [if_neg]; push Not; intro h
   exfalso; exact h_dvd (dvd_trans h hl.left)
 dsimp only [selbergWeights]
 rw [if_pos h_dvd]
 repeat rw [mul_sum]
 apply symm
 rw [sum_mul_subst d s.prodPrimes]
 · apply sum_congr rfl
   intro m hm
   rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
   apply if_ctx_congr _ _ fun _ => rfl
   · rw [coprime_comm]
     constructor
     · intro h
       push_cast at h
       exact ⟨h.2.2, coprime_of_squarefree_mul
         <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
     · intro h
       push_cast
       exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
         𝔥                 d m, h.1⟩
   · intro h
     trans ((s.nu d)⁻¹ * (s.nu d) * s.selbergTerms d * μ d / s.selbergBoundingSum * s.selbergTerms m)
     · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
         (BoundingSieve.selbergTerms_isMultiplicative (s := s.toBoundingSieve)).map_mul_of_coprime <| coprime_comm.mp h.2]
       ring
     ring
 · intro l _ hdl
   rw [if_neg, mul_zero]
   push Not; intro h; contradiction
theorem selbergWeights_diagonalisation (l:ℕ) (hl:l ∈ divisors s.prodPrimes) :
   (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * s.selbergWeights d else 0) =
     if l ^ 2 ≤ s.level then s.selbergTerms l * μ l * s.selbergBoundingSum⁻¹ else 0 := by
 calc
   (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * s.selbergWeights d else 0) =
       ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
         if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ s.level then s.selbergTerms k * s.selbergBoundingSum⁻¹ * (μ d:ℝ) else 0 := by
     apply sum_congr rfl; intro d _
     rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
     apply sum_congr rfl; intro k _
     rw [mul_ite_zero, ite_zero_mul_ite_zero]
     apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
     intro _; ring
   _ = ∑ k ∈ divisors s.prodPrimes, if k ^ 2 ≤ s.level then
           (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * s.selbergTerms k * s.selbergBoundingSum⁻¹
         else 0 := by
     rw [sum_comm]; apply sum_congr rfl; intro k _
     apply symm
     rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
     intro d _
     rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
     apply if_ctx_congr _ _ (fun _ => rfl)
     · tauto
     intro _; ring
   _ = if l ^ 2 ≤ s.level then s.selbergTerms l * μ l * s.selbergBoundingSum⁻¹ else 0 := by
     rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l (fun _ => if l^2 ≤ s.level then s.selbergTerms l * μ l * s.selbergBoundingSum⁻¹ else 0) hl]
     apply sum_congr rfl; intro k hk
     rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
       ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
     apply if_ctx_congr _ _ fun _ => rfl
     · rw [and_comm, eq_comm]; apply and_congr_right
       intro heq; rw [heq]
     · intro h; rw [h.1]; ring
def selbergMuPlus:ℕ → ℝ :=
 lambdaSquared s.selbergWeights
theorem weight_one_of_selberg:s.selbergWeights 1 = 1 := by
 dsimp only [selbergWeights]
 rw [if_pos (one_dvd s.prodPrimes), s.nu_mult.left, (BoundingSieve.selbergTerms_isMultiplicative (s := s.toBoundingSieve)).map_one]
 simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
   cardFactors_one, _root_.pow_zero, 𝕂           , selbergBoundingSum, one_mul,
   coprime_one_right_eq_true, and_true, cast_one]
 rw [inv_mul_cancel₀]
 convert! s.selbergBoundingSum_ne_zero
theorem selbergμPlus_eq_zero (d:ℕ) (hd:¬d ≤ s.level):s.selbergMuPlus d = 0 := by
 apply lambdaSquared_eq_zero_of_support _ s.level _ d hd
 apply s.selbergWeights_eq_zero
def selbergUbSieve:UpperBoundSieve :=
 ⟨s.selbergMuPlus, BoundingSieve.upperMoebius_lambdaSquared s.selbergWeights (s.weight_one_of_selberg)⟩
theorem mainSum_eq_diag_quad_form :
   mainSum (s := s.toBoundingSieve) s.selbergMuPlus =
     ∑ l ∈ divisors s.prodPrimes,
       1 / s.selbergTerms l *
         (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * s.selbergWeights d else 0) ^ 2 :=
 by simpa only [one_div,selbergMuPlus] using s.toBoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq s.selbergWeights
theorem selberg_bound_simple_mainSum :
   mainSum (s := s.toBoundingSieve) s.selbergMuPlus = s.selbergBoundingSum⁻¹ := by
 rw [mainSum_eq_diag_quad_form]
 trans (∑ l ∈ divisors s.prodPrimes, (if l ^ 2 ≤ s.level then s.selbergTerms l * (s.selbergBoundingSum⁻¹) ^ 2 else 0))
 · apply sum_congr rfl; intro l hl
   rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
   apply if_congr Iff.rfl _ rfl
   trans (1/s.selbergTerms l * s.selbergTerms l * s.selbergTerms l * (μ l:ℝ)^2  * (s.selbergBoundingSum⁻¹) ^ 2)
   · ring
   norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
   rw [one_div_mul_cancel <| _root_.ne_of_gt <| BoundingSieve.selbergTerms_pos <| dvd_of_mem_divisors hl]
   ring
 conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
 dsimp only [selbergBoundingSum]
 rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
 · ring
 · apply _root_.ne_of_gt; apply selbergBoundingSum_pos
lemma eq_gcd_mul_of_dvd_of_coprime {k d m:ℕ} (hkd:k ∣ d) (hmd:Coprime m d) (hk:k ≠ 0) :
   k = d.gcd (k*m) := by
 obtain ⟨r, hr⟩ := hkd
 have hrdvd:r ∣ d := by use k; rw [mul_comm]; exact hr
 apply symm; rw [hr, 𝔯               , mul_eq_left₀ hk, Nat.gcd_comm]
 apply Coprime.coprime_dvd_right hrdvd hmd
private lemma _helper {k m d:ℕ} (hkd:k ∣ d) (hk:k ∈ divisors s.prodPrimes) (hm:m ∈ divisors s.prodPrimes) :
   k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ s.level ↔
   (k * m) ^ 2 ≤ s.level ∧ Coprime m d := by
 constructor
 · intro h
   constructor
   · exact h.2.2
   · obtain ⟨r, hr⟩ := hkd
     rw [hr, 𝔯               , eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
     rw [hr, coprime_comm]; apply Coprime.mul_left
     · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
     · exact h.2.1
 · intro h
   constructor
   · apply 𝕎                                
     · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
     · exact dvd_of_mem_divisors hk
     · exact dvd_of_mem_divisors hm
   constructor
   · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
   · exact h.1
theorem selbergBoundingSum_ge {d:ℕ} (hdP:d ∣ s.prodPrimes) :
   s.selbergBoundingSum ≥ s.selbergWeights d * ↑(μ d) * s.selbergBoundingSum := by
 calc
 _ = (∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes, if k = d.gcd l ∧ l ^ 2 ≤ s.level then s.selbergTerms l else 0) := by
   dsimp only [selbergBoundingSum]
   rw [sum_comm, sum_congr rfl]; intro l _
   simp_rw [ite_and]
   rw [sum_ite_eq_of_mem']
   · rw [mem_divisors]
     exact ⟨(𝓸                d l).trans (hdP), prodPrimes_ne_zero⟩
 _ = (∑ k ∈ divisors s.prodPrimes,
         if k ∣ d then
           s.selbergTerms k * ∑ m ∈ divisors s.prodPrimes, if (k * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
         else 0) := by
   apply sum_congr rfl; intro k hk
   rw [mul_sum]
   split_ifs with hkd
   swap
   · rw [sum_eq_zero]; intro l _
     rw [if_neg]
     push Not; intro h; exfalso
     rw [h] at hkd
     exact hkd <| 𝓸                d l
   rw [sum_mul_subst k s.prodPrimes, sum_congr rfl]
   · intro m hm
     rw [mul_ite_zero, ← ite_and]
     apply if_ctx_congr _ _ fun _ => rfl
     · exact_mod_cast s._helper hkd hk hm
     · intro h
       apply (BoundingSieve.selbergTerms_isMultiplicative (s := s.toBoundingSieve)).map_mul_of_coprime
       rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
   · intro l _ hkl; apply if_neg
     push Not; intro h; exfalso
     rw [h] at hkl; exact hkl (𝔣                 d l)
 _ ≥ (∑ k ∈ divisors s.prodPrimes, if k ∣ d
         then s.selbergTerms k * ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
         else 0 ) := by
   apply sum_le_sum; intro k _
   split_ifs with hkd
   swap
   · rfl
   apply mul_le_mul le_rfl _ _ (le_of_lt <| BoundingSieve.selbergTerms_pos <| hkd.trans hdP)
   · apply sum_le_sum; intro m hm
     split_ifs with h h' h'
     · rfl
     · exfalso; apply h'
       refine ⟨?_, h.2⟩
       · trans ((d*m)^2:ℝ)
         · norm_cast; gcongr
           refine 𝓍             ?_ hkd
           apply 𝒰                 ; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
         exact h.1
     · refine le_of_lt <| BoundingSieve.selbergTerms_pos <| dvd_of_mem_divisors hm
     · rfl
   apply sum_nonneg; intro m hm
   split_ifs
   · apply le_of_lt <| BoundingSieve.selbergTerms_pos <| dvd_of_mem_divisors hm
   · rfl
 _ = _ := by
   conv => enter [1, 2, k]; rw [← ite_zero_mul]
   rw [←sum_mul, BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
   trans (s.selbergBoundingSum * s.selbergBoundingSum⁻¹ * (μ d:ℝ)^2 * (s.nu d)⁻¹ * s.selbergTerms d * (∑ m ∈ divisors s.prodPrimes, if (d*m) ^ 2 ≤ s.level ∧
     Coprime m d then s.selbergTerms m else 0))
   · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
     · ring
     · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
     · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
   dsimp only [selbergWeights]; rw [if_pos hdP]
   ring
theorem selberg_bound_weights (d:ℕ):|s.selbergWeights d| ≤ 1 := by
 by_cases hdP:d ∣ s.prodPrimes
 swap
 · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
 have:1*s.selbergBoundingSum ≥ s.selbergWeights d * ↑(μ d) * s.selbergBoundingSum := by
   rw[one_mul]
   exact s.selbergBoundingSum_ge hdP
 replace this:s.selbergWeights d * μ d ≤ 1 := by
   apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
 convert this using 1
 rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
   abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
   (s.prodPrimes_squarefree.squarefree_of_dvd hdP), 𝕂           , mul_one]
theorem selberg_bound_muPlus (n:ℕ) (hn:n ∈ divisors s.prodPrimes) :
   |s.selbergMuPlus n| ≤ (3:ℝ) ^ ω n := by
 let f:ℕ → ℕ → ℝ := fun x z:ℕ => if n = x.lcm z then 1 else 0
 dsimp only [selbergMuPlus, lambdaSquared]
 calc
   |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then s.selbergWeights d1 * s.selbergWeights d2 else 0| ≤
       ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then s.selbergWeights d1 * s.selbergWeights d2 else 0| := ?_
   _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then s.selbergWeights d1 * s.selbergWeights d2 else 0| := ?_
   _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
   _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
   _ = 𝕷           ((n.divisors ×ˢ n.divisors).filter fun p:ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
   _ = (3:ℕ) ^ ω n := ?_
   _ = (3:ℝ) ^ ω n := ?_
 · apply abs_sum_le_sum_abs
 · gcongr; apply abs_sum_le_sum_abs
 · gcongr with d1 _ d2
   rw [apply_ite abs, abs_zero, abs_mul]
   simp only [f]
   by_cases h:n = d1.lcm d2
   · rw [if_pos h, if_pos h]
     exact (mul_le_of_le_one_left (abs_nonneg <| s.selbergWeights d2) (s.selberg_bound_weights d1)).trans
       (s.selberg_bound_weights d2)
   rw [if_neg h, if_neg h]
 · rw [← 𝕙                  ]
 · rw [← sum_filter, 𝔗               , smul_one_eq_cast]
 · norm_cast
   simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
 norm_num
theorem selberg_bound_simple_errSum :
   errSum (s := s.toBoundingSieve) s.selbergMuPlus ≤
     ∑ d ∈ divisors s.prodPrimes, if (d:ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
 dsimp only [errSum]
 gcongr with d hd
 split_ifs with h
 · apply mul_le_mul _ le_rfl (abs_nonneg <| (BoundingSieve.rem (s := s.toBoundingSieve)) d) (pow_nonneg _ <| ω d)
   · apply s.selberg_bound_muPlus d hd
   · norm_num
 · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]
theorem selberg_bound_simple :
   siftedSum (s := s.toBoundingSieve) ≤
     s.totalMass / s.selbergBoundingSum +
       ∑ d ∈ divisors s.prodPrimes, if (d:ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
 let μPlus := s.selbergUbSieve
 calc
   siftedSum ≤ s.totalMass * mainSum μPlus + errSum μPlus :=
     siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
   _ ≤ _ := ?_
 gcongr
 · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
 · apply s.selberg_bound_simple_errSum
end SelbergSieve
end
end

section
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
 ArithmeticFunction.omega
open BoundingSieve SelbergSieve
noncomputable section
namespace Sieve
lemma prodDistinctPrimes_squarefree (s:Finset ℕ) (h:∀ p ∈ s, p.Prime) :
   Squarefree (∏ p ∈ s, p) := by
 refine Iff.mpr Nat.squarefree_iff_prime_squarefree ?_
 intro p hp; by_contra h_dvd
 by_cases hps:p ∈ s
 · rw [←𝕫                     (a:=p) (h := hps), mul_dvd_mul_iff_left (𝕒                 hp)]
     at h_dvd
   obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
   rw [𝕬               ] at hq
   exact hq.1.1 <| symm <| (𝓖                          hp (h q hq.1.2)).mp hq.2
 · have:p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
   obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
   have heq:p = q := by
     rw [←𝓖                          hp (h q hq.1)]
     exact hq.2
   rw [heq] at hps; exact hps hq.1
def CompletelyMultiplicative (f:ArithmeticFunction ℝ):Prop :=
 f 1 = 1 ∧ ∀ a b, f (a*b) = f a * f b
namespace CompletelyMultiplicative
open ArithmeticFunction
theorem zeta:CompletelyMultiplicative ζ := by
 unfold CompletelyMultiplicative
 simp_rw [𝓘                              , 𝓜                            , one_ne_zero, ite_false,
   mul_eq_zero, Nat.cast_ite, 𝓣           , CharP.cast_eq_zero, mul_ite, mul_zero, mul_one,
   true_and, ← ite_or, or_comm, implies_true]
theorem id:CompletelyMultiplicative 𝔬                     := by
   constructor <;> simp
theorem pmul (f g:ArithmeticFunction ℝ) (hf:CompletelyMultiplicative f)
   (hg:CompletelyMultiplicative g) :
   CompletelyMultiplicative (𝔨                       f g) := by
 constructor
 · rw [pmul_apply, hf.1, hg.1, mul_one]
 intro a b
 simp_rw [pmul_apply, hf.2, hg.2]; ring
theorem pdiv {f g:ArithmeticFunction ℝ} (hf:CompletelyMultiplicative f)
   (hg:CompletelyMultiplicative g) :
   CompletelyMultiplicative (𝔪                       f g) := by
 constructor
 · rw [pdiv_apply, hf.1, hg.1, div_one]
 intro a b
 simp_rw [pdiv_apply, hf.2, hg.2]; ring
theorem isMultiplicative {f:ArithmeticFunction ℝ} (hf:CompletelyMultiplicative f) :
   𝒾                                   f :=
 ⟨hf.1, fun _ => hf.2 _ _⟩
theorem apply_pow (f:ArithmeticFunction ℝ) (hf:CompletelyMultiplicative f) (a n:ℕ) :
   f (a^n) = f a ^ n := by
 induction n with
 | zero => simp_rw [pow_zero, hf.1]
 | succ n' ih => simp_rw [pow_succ, hf.2, ih]
end CompletelyMultiplicative
theorem prod_factors_one_div_compMult_ge (M:ℕ) (f:ArithmeticFunction ℝ)
   (hf:CompletelyMultiplicative f) (hf_nonneg:∀ n, 0 ≤ f n) (d:ℕ) (hd:Squarefree d)
   (hf_size:∀ n, n.Prime → n ∣ d → f n < 1) :
   f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
   ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ 𝒯          1 M, f (p^n) := by
 calc f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
   = ∏ p ∈ d.primeFactors, f p / (1 - f p)                 := by
       conv => { lhs; congr; rw [←Nat.prod_primeFactors_of_squarefree hd] }
       rw [hf.isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
         ←𝕩                      ]
       simp_rw[one_div, div_eq_mul_inv]
 _ ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ 𝒯          1 M, (f p)^n  := by
   gcongr with p hp
   · exact fun p _ => 𝕚                 fun n _ => pow_nonneg (hf_nonneg p) n
   rw [𝓷                               hd.ne_zero] at hp
   rw [← 𝕹                              , geom_sum_Ico,
     ← mul_div_mul_left (c := (-1:ℝ)) (f p ^ (M + 1) - f p ^ 1)]
   · gcongr
     · apply hf_nonneg
     · linarith [hf_size p hp.1 hp.2]
     · rw [pow_one]
       have:0 ≤ f p ^ (M + 1) := by
         apply pow_nonneg
         apply hf_nonneg
       linarith only [this]
     · linarith only
   · norm_num
   · apply ne_of_lt <| hf_size p hp.1 hp.2
   · apply 𝓐.mpr               (Nat.succ_pos _)
 _ = ∏ p ∈ d.primeFactors, ∑ n ∈ 𝒯          1 M, f (p^n)  := by
    simp_rw [hf.apply_pow]
theorem prod_factors_sum_pow_compMult (M:ℕ) (hM:M ≠ 0) (f:ArithmeticFunction ℝ)
   (hf:CompletelyMultiplicative f) (d:ℕ) (hd:Squarefree d) :
   ∏ p ∈ d.primeFactors, ∑ n ∈ 𝒯          1 M, f (p^n)
   = ∑ m ∈ (d^M).divisors.filter (d ∣ ·), f m := by
 rw [𝕥              ]
 let i:(a:_) → (ha:a ∈ 𝓰         d.primeFactors fun p => 𝒯          1 M) → ℕ :=
   fun a _ => ∏ p ∈ d.primeFactors.attach, p.1 ^ (a p p.2)
 have hfact_i:∀ a ha,
     ∀ p , 𝒷                 (i a ha) p = if hp:p ∈ d.primeFactors then a p hp else 0 := by
   intro a ha p
   by_cases hp:p ∈ d.primeFactors
   · rw [dif_pos hp, Nat.factorization_prod, 𝕢                ,
       𝕠                    ⟨p, hp⟩, 𝓁                    , Finsupp.smul_apply,
       𝕓                            (𝒱                                 <| 𝒲.mp                 hp)]
     · ring
     · intro q _ hq
       rw [𝓁                    , Finsupp.smul_apply, smul_eq_zero]; right
       apply 𝓅                                   
       rw [𝕕                   , ← exists_eq_subtype_mk_iff]
       · push Not
         exact fun _ => hq
       · exact 𝒱                                 <| 𝒲.mp                 q.2
       · exact (𝒱                                 <| 𝒲.mp                 hp).ne_one
     · intro h
       exfalso
       exact h (𝕯                 _ _)
     · exact fun q _ => pow_ne_zero _ (ne_of_gt (𝓋                              
         (𝒲.mp                 q.2)))
   · rw [dif_neg hp]
     by_cases hpp:p.Prime
     swap
     · apply 𝓪                                      _ hpp
     apply 𝓅                                   
     intro hp_dvd
     obtain ⟨⟨q, hq⟩, _, hp_dvd_pow⟩ := Prime.exists_mem_finset_dvd hpp.prime hp_dvd
     apply hp
     rw [𝓩                   ]
     constructor
     · exact hpp
     refine ⟨?_, hd.ne_zero⟩
     trans q
     · apply 𝕔                        hpp hp_dvd_pow
     · apply Nat.dvd_of_mem_primeFactorsList <| 𝒲.mp                 hq
 have hi_ne_zero:∀ (a:_) (ha:a ∈ 𝓰         d.primeFactors fun _p => 𝒯          1 M),
     i a ha ≠ 0 := by
   intro a ha
   erw [𝕨                      ]
   exact fun p _ => pow_ne_zero _ (ne_of_gt (𝓋                              
     (𝒲.mp                 p.property)))
 have hi:∀ (a:_) (ha:a ∈ 𝓰         d.primeFactors fun _p => 𝒯          1 M),
     i a ha ∈ (d^M).divisors.filter (d ∣ ·) := by
   intro a ha
   rw [𝒪                , 𝓃               , ←𝓀                            hd.ne_zero
     (hi_ne_zero a ha),← 𝓀                            (hi_ne_zero a ha) (pow_ne_zero _ hd.ne_zero)]
   constructor; constructor
   · rw [Finsupp.le_iff]; intro p _
     rw [hfact_i a ha]
     by_cases hp:p ∈ d.primeFactors
     · rw [dif_pos hp]
       rw [𝓁                    , Finsupp.smul_apply]
       simp_rw [𝓨            , 𝓈             ] at ha
       trans (M • 1)
       · norm_num
         exact (ha p hp).2
       · gcongr
         rw [𝓷                               hd.ne_zero] at hp
         rw [←𝓛                                      hp.1 hd.ne_zero]
         exact hp.2
     · rw [dif_neg hp]; norm_num
   · apply pow_ne_zero _ hd.ne_zero
   · rw [Finsupp.le_iff]; intro p hp
     rw [Nat.support_factorization] at hp
     rw [hfact_i a ha]
     rw [dif_pos hp]
     trans 1
     · exact hd.natFactorization_le_one p
     simp_rw [𝓨            , 𝓈             ] at ha
     exact (ha p hp).1
 have h:∀ (a:_) (ha:a ∈ 𝓰         d.primeFactors fun _p => 𝒯          1 M),
     ∏ p ∈ d.primeFactors.attach, f (p.1 ^ (a p p.2)) = f (i a ha) := by
   intro a ha
   apply symm
   apply hf.isMultiplicative.map_prod
   intro x _ y _ hxy
   simp_rw [𝓨            , 𝓈             , 𝓐              ] at ha
   apply (Nat.coprime_pow_left_iff (ha x x.2).1 ..).mpr
   apply (𝔄                         (ha y y.2).1 ..).mpr
   have hxp := 𝒱                                 (𝒲.mp                 x.2)
   rw [𝒳                             hxp]
   rw [𝓖                          hxp <| 𝒱                                
     (𝒲.mp                 y.2)]
   exact fun hc => hxy (Subtype.ext hc)
 have i_inj:∀ a ha b hb, i a ha = i b hb → a = b := by
   intro a ha b hb hiab
   apply_fun 𝒷                 at hiab
   ext p hp
   obtain hiabp := DFunLike.ext_iff.mp hiab p
   rw [hfact_i a ha, hfact_i b hb, dif_pos hp, dif_pos hp] at hiabp
   exact hiabp
 have i_surj:∀ (b:ℕ), b ∈ (d^M).divisors.filter (d ∣ ·) → ∃ a ha, i a ha = b := by
   intro b hb
   have h:(fun p _ => b.factorization p) ∈ 𝓰         d.primeFactors fun p => 𝒯          1 M := by
     rw [𝓨            ]; intro p hp
     rw [𝓈             ]
     rw [𝒪                ] at hb
     have hb_ne_zero:b ≠ 0 := ne_of_gt <| 𝒹                       hb.1
     have hpp:p.Prime := 𝒽                             hp
     constructor
     · rw [←𝓛                                      hpp hb_ne_zero]
       · exact Trans.trans (𝔀                           hp) hb.2
     · rw [𝓃               ] at hb
       trans 𝒷                 (d^M) p
       · exact (𝓀                            hb_ne_zero hb.left.right).mpr hb.left.left p
       rw [𝓁                    , Finsupp.smul_apply, smul_eq_mul]
       have:d.factorization p ≤ 1 := by
         apply hd.natFactorization_le_one
       exact (mul_le_iff_le_one_right (𝒰                  hM)).mpr this
   use (fun p _ => 𝒷                 b p)
   use h
   apply Nat.eq_of_factorization_eq
   · apply hi_ne_zero _ h
   · exact ne_of_gt <| 𝒹                       (𝒪.mp                 hb).1
   intro p
   rw [hfact_i (fun p _ => (𝒷                 b) p) h p]
   rw [𝒪                , 𝓃               ] at hb
   by_cases hp:p ∈ d.primeFactors
   · rw [dif_pos hp]
   · rw [dif_neg hp, eq_comm, Nat.factorization_eq_zero_iff, ←or_assoc]
     rw [𝓩                   ] at hp
     left
     push Not at hp
     by_cases hpp:p.Prime
     · right; intro h
       apply absurd (hp hpp)
       push Not
       exact ⟨hpp.dvd_of_dvd_pow (h.trans hb.1.1), hd.ne_zero⟩
     · left; exact hpp
 exact 𝔦              i hi i_inj i_surj h
theorem prod_primes_dvd_of_dvd (P:ℕ) {s:Finset ℕ} (h:∀ p ∈ s, p ∣ P) (h':∀ p ∈ s, p.Prime) :
   ∏ p ∈ s, p ∣ P := by
 simp_rw [Nat.prime_iff] at h'
 apply 𝕧                      _ h' h
lemma sqrt_le_self (x:ℝ) (hx:1 ≤ x):𝒞         x ≤ x := by
 refine Iff.mpr 𝖆                ?_
 constructor
 · linarith
 refine le_self_pow₀ hx ?right.h
 norm_num
lemma Nat.squarefree_dvd_pow (a b N:ℕ) (ha:Squarefree a) (hab:a ∣ b ^ N):a ∣ b := by
 by_cases hN:N=0
 · rw [hN, pow_zero, Nat.dvd_one] at hab
   rw [hab]; simp
 rw [Squarefree.dvd_pow_iff_dvd ha hN] at hab
 exact hab
open ArithmeticFunction
theorem selbergBoundingSum_ge_sum_div_coprime (s:SelbergSieve) (q:ℕ)
   (hP:∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → ¬ p ∣ q → p ∣ s.prodPrimes)
   (hnu:CompletelyMultiplicative s.nu) (hnu_nonneg:∀ n, 0 ≤ s.nu n)
   (hnu_lt:∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1) :
   s.selbergBoundingSum ≥ ∑ m ∈ (𝒯          1 (𝓬         <| 𝒞         s.level)).filter
     (fun m => m.Coprime q), s.nu m := by
 unfold selbergBoundingSum
 calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then s.toBoundingSieve.selbergTerms l else 0)
    ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
       ∑ m ∈ (l^(𝓬         s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
  _ ≥ ∑ m ∈ (𝒯          1 (𝓬         <| 𝒞         s.level)).filter
         (fun m => m.Coprime q), s.nu m := ?_
 · rw [←𝓔                ]; apply 𝕝                ; intro l hl
   rw [𝒪                , 𝓃               ] at hl
   have hlsq:Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
   trans (∏ p ∈ l.primeFactors, ∑ n ∈ 𝒯          1 (𝓬         s.level), s.nu (p^n))
   · rw [prod_factors_sum_pow_compMult (𝓬         s.level) _ s.nu]
     · exact hnu
     · exact hlsq
     · rw [ne_eq, Nat.floor_eq_zero, not_lt]
       exact s.one_le_level
   rw [BoundingSieve.selbergTerms_apply l]
   simp_rw [← one_div]
   apply prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
   · intro p hpp hpl
     apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
   · exact hnu_nonneg
 rw [←𝕡                 ]
 · apply 𝕜                                     ?_ (fun _ _ _ => hnu_nonneg _)
   intro m hm'
   rw [𝒪                ] at hm'
   obtain ⟨hm, hmq⟩ := hm'
   have hprod_pos:0 < (∏ p ∈ m.primeFactors, p) := by
     apply 𝔜              ;
     intro p hp; exact 𝓋                               <| 𝒲.mp                 hp
   have hprod_ne_zero: (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
     apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
   rw [𝕮                 ]; simp_rw [𝒪                , 𝓃               ]
   rw [𝓈             , Nat.le_floor_iff] at hm
   · have hm_ne_zero:m ≠ 0 := by
       exact ne_of_gt <| 𝓐.mp               hm.1
     use ∏ p ∈ m.primeFactors, p
     constructor; constructor; constructor
     · apply prod_primes_dvd_of_dvd <;> intro p hp
       · refine hP p (𝒽                             hp) ?_ ?_
         · trans (m:ℝ)
           · exact_mod_cast Nat.le_of_mem_primeFactors hp
           trans (𝒞         s.level)
           · exact hm.2
           apply sqrt_le_self s.level s.one_le_level
         · intro hpq
           have hcop:p.Coprime q := hmq.coprime_dvd_left (𝔀                           hp)
           exact (𝒽                             hp).one_lt.ne' (hcop.eq_one_of_dvd hpq)
       exact 𝒽                             hp
     · exact prodPrimes_ne_zero
     · rw [←𝖄                     (by linarith only [s.one_le_level]), 𝓠           ]
       · trans (m:ℝ)
         · norm_cast; apply 𝓍             (𝓐.mp               hm.1)
           exact 𝔃                         m
         exact hm.2
       apply le_of_lt; norm_cast
     constructor; constructor
     · rw [←𝓀                            _ hprod_ne_zero, 𝓁                    ]
       · intro p
         have hy_mul_prod_nonneg :
             0 ≤ ⌊s.level⌋₊ * (𝒷                 (∏ p ∈ m.primeFactors, p)) p := by
           apply mul_nonneg
           · apply 𝓓           ; norm_cast; linarith only [s.one_le_level]
           · norm_num
         trans (𝒷                 m) p * 1
         · rw [mul_one]
         rw [Finsupp.smul_apply, smul_eq_mul]
         by_cases hpp:p.Prime
         swap
         · rw [𝓪                                      _ hpp, zero_mul]; exact hy_mul_prod_nonneg
         by_cases hpdvd:p ∣ m
         swap
         · rw [𝓅                                    hpdvd, zero_mul]; exact hy_mul_prod_nonneg
         apply mul_le_mul
         · trans m
           · apply le_of_lt <| Nat.factorization_lt _ _
             apply hm_ne_zero
           apply 𝓓           
           refine le_trans hm.2 ?_
           apply sqrt_le_self _ s.one_le_level
         · rw [←𝕐                                      hpp <| ne_of_gt hprod_pos, pow_one]
           apply 𝕳                     
           rw [𝓩                   ]
           exact ⟨hpp, hpdvd, hm_ne_zero⟩
         · norm_num
         · norm_num
       exact hm_ne_zero
     · exact hprod_ne_zero
     · exact 𝔃                         m
   · apply 𝔟               
 · intro i hi j hj hij t hti htj x hx
   simp only [𝕸                  , 𝕪                  ]
   specialize hti hx
   specialize htj hx
   simp_rw [𝕭             , 𝒪                , 𝓃               ] at *
   have h:∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
     intro i j n hiP hix hij
     apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
     exact Trans.trans hix hij
   have hidvdj:i ∣ j := by
     apply h i j hi.1.1 hti.2 htj.1.1
   have hjdvdi:j ∣ i := by
     apply h j i hj.1.1 htj.2 hti.1.1
   exact hij <| Nat.dvd_antisymm hidvdj hjdvdi
theorem rem_sum_le_of_const_of_dvd (s:SelbergSieve) (C:ℝ)
   (hrem:∀ d ∈ s.prodPrimes.divisors, |rem (s := s.toBoundingSieve) d| ≤ C) :
   ∑ d ∈ s.prodPrimes.divisors,
       (if (d:ℝ) ≤ s.level then (3:ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| else 0)
     ≤ C * s.level * (1+𝒜        s.level)^3 := by
 rw [←𝓔                ]
 trans (∑ d ∈  𝕲             (fun d:ℕ => ↑d ≤ s.level) (s.prodPrimes.divisors),  3 ^ ω d * C )
 · gcongr with d hd
   rw [𝒪                ] at hd
   exact hrem d hd.1
 rw [←𝕛             , mul_comm, mul_assoc]
 gcongr
 · have h1:1 ∈ s.prodPrimes.divisors := Nat.one_mem_divisors.mpr prodPrimes_ne_zero
   linarith [abs_nonneg <| rem (s := s.toBoundingSieve) 1, hrem 1 h1]
 rw [𝓔                ]
 apply Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (hx := s.one_le_level)
 apply prodPrimes_squarefree
end Sieve
end
end

section
open Finset Sieve SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.omega
noncomputable section
namespace Artin.BrunTitchmarsh
theorem sum_inv_coprime_ge (q N:ℕ) :
   ((q.totient:ℝ) / q) * ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹ ≤
     ∑ m ∈ (Icc 1 N).filter (fun m => m.Coprime q), (m:ℝ)⁻¹ := by
 induction q using Nat.recOnPrimePow generalizing N with
 | zero =>
   simp only [Nat.totient_zero, CharP.cast_eq_zero, zero_div, zero_mul]
   exact sum_nonneg fun _ _ => by positivity
 | one => simp
 | prime_pow_mul a p n hp hpa hn ih =>
   have ha:a ≠ 0 := by rintro rfl; exact hpa (dvd_zero p)
   have hp0:(0:ℝ) < p := by exact_mod_cast hp.pos
   set T := (Icc 1 N).filter (fun m => m.Coprime a) with hT
   have hsplit:∑ m ∈ T, (m:ℝ)⁻¹ =
       ∑ m ∈ (Icc 1 N).filter (fun m => m.Coprime (p ^ n * a)), (m:ℝ)⁻¹ +
         ∑ m ∈ T.filter (fun m => p ∣ m), (m:ℝ)⁻¹ := by
     rw [← sum_filter_not_add_sum_filter T (fun m => p ∣ m), hT, filter_filter]
     congr 2
     ext m
     simp only [mem_filter, Nat.coprime_mul_iff_right, 𝔄                         hn,
       Nat.coprime_comm (m := p), 𝒳                             hp]
     tauto
   have hmult:∑ m ∈ T.filter (fun m => p ∣ m), (m:ℝ)⁻¹ ≤ (p:ℝ)⁻¹ * ∑ m ∈ T, (m:ℝ)⁻¹ := by
     have hsub:T.filter (fun m => p ∣ m) ⊆ T.image (fun m => p * m) := by
       intro m hm
       simp only [hT, mem_filter, mem_Icc] at hm
       obtain ⟨⟨⟨h1, hN⟩, hcop⟩, k, rfl⟩ := hm
       refine mem_image.mpr ⟨k, ?_, rfl⟩
       simp only [hT, mem_filter, mem_Icc]
       have hk:1 ≤ k := by
         rcases 𝔚                  k with h | h
         · rw [h, mul_zero] at h1; omega
         · exact h
       refine ⟨⟨hk, ?_⟩, hcop.coprime_dvd_left (dvd_mul_left k p)⟩
       nlinarith [hp.two_le]
     calc ∑ m ∈ T.filter (fun m => p ∣ m), (m:ℝ)⁻¹
         ≤ ∑ m ∈ T.image (fun m => p * m), (m:ℝ)⁻¹ :=
           sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
       _ = ∑ m ∈ T, ((p * m:ℕ):ℝ)⁻¹ := by
           rw [sum_image]
           intro i _ j _ hij
           exact Nat.eq_of_mul_eq_mul_left hp.pos hij
       _ = (p:ℝ)⁻¹ * ∑ m ∈ T, (m:ℝ)⁻¹ := by
           rw [mul_sum]
           refine sum_congr rfl fun m _ => ?_
           push_cast
           rw [mul_inv]
   have htot:((p ^ n * a).totient:ℝ) / ((p ^ n * a:ℕ):ℝ) =
       (1 - (p:ℝ)⁻¹) * ((a.totient:ℝ) / a) := by
     have hcop:(p ^ n).Coprime a :=
       𝕍                    n ((𝒳                             hp).mpr hpa)
     rw [𝔳               hcop, Nat.totient_prime_pow hp hn]
     have hp1:(((p - 1:ℕ)):ℝ) = p - 1 := by
       rw [𝓊            hp.one_lt.le]; simp
     have ha0:(a:ℝ) ≠ 0 := by exact_mod_cast ha
     obtain ⟨k, rfl⟩:∃ k, n = k + 1 := ⟨n - 1, by omega⟩
     push_cast
     rw [hp1]
     field_simp
     ring
   have hB := ih N
   have hH:0 ≤ ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
   have hpinv:(p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
   rw [htot]
   calc (1 - (p:ℝ)⁻¹) * ((a.totient:ℝ) / a) * ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹
       = (1 - (p:ℝ)⁻¹) * (((a.totient:ℝ) / a) * ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹) := by ring
     _ ≤ (1 - (p:ℝ)⁻¹) * ∑ m ∈ T, (m:ℝ)⁻¹ :=
         mul_le_mul_of_nonneg_left hB (by linarith)
     _ ≤ _ := by linarith
def sievePrimes (q:ℕ) (z:ℝ):Finset ℕ :=
 (range (⌊z⌋₊ + 1)).filter fun p => p.Prime ∧ ¬ p ∣ q
def sieveProd (q:ℕ) (z:ℝ):ℕ := ∏ p ∈ sievePrimes q z, p
lemma sieveProd_squarefree (q:ℕ) (z:ℝ):Squarefree (sieveProd q z) :=
 prodDistinctPrimes_squarefree _ fun _ hp => (mem_filter.mp hp).2.1
lemma coprime_sieveProd (q:ℕ) (z:ℝ):(sieveProd q z).Coprime q :=
 𝓻                     fun _ hp =>
   (𝒳                             (mem_filter.mp hp).2.1).mpr (mem_filter.mp hp).2.2
lemma dvd_sieveProd {q p:ℕ} {z:ℝ} (hp:p.Prime) (hpz:(p:ℝ) ≤ z) (hpq:¬ p ∣ q) :
   p ∣ sieveProd q z := by
 apply dvd_prod_of_mem
 simp only [sievePrimes, mem_filter, mem_range]
 refine ⟨𝔢                 (𝓓            hpz), hp, hpq⟩
lemma coprime_sieveProd_of_lt {q p:ℕ} {z:ℝ} (hp:p.Prime) (hpz:⌊z⌋₊ < p) :
   (sieveProd q z).Coprime p :=
 𝓻                     fun r hr => by
   simp only [sievePrimes, mem_filter, mem_range] at hr
   exact (𝒿                  hr.2.1 hp).mpr (by omega)
def apSieve (q:ℕ) (x z:ℝ) (hz:1 ≤ z):SelbergSieve where
 support := (range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])
 prodPrimes := sieveProd q z
 prodPrimes_squarefree := sieveProd_squarefree q z
 weights := fun _ => 1
 weights_nonneg := fun _ => zero_le_one
 totalMass := x / q
 nu := (ζ:ArithmeticFunction ℝ).pdiv .id
 nu_mult := by arith_mult
 nu_pos_of_prime := fun p hp _ => by
   simp [if_neg hp.ne_zero, 𝒰                  hp.ne_zero]
 nu_lt_one_of_prime := fun p hp _ => by
   simp only [𝔩                            , 𝓘                              ,
     𝓜                            , hp.ne_zero, ↓reduceIte, 𝓣           ,
     𝔫                          , one_div]
   apply inv_lt_one_of_one_lt₀
   exact_mod_cast hp.one_lt
 level := z
 one_le_level := hz
lemma apSieve_nu_apply {d:ℕ} (hd:d ≠ 0) :
   ((ζ:ArithmeticFunction ℝ).pdiv .id) d = (d:ℝ)⁻¹ := by
 simp [hd]
lemma card_filter_modEq_one_dvd (q d M:ℕ) (hq:0 < q) (hd:0 < d) (hcop:q.Coprime d) :
   ∃ e:ℕ, e ≤ 1 ∧
     ((range M).filter (fun n => n ≡ 1 [MOD q] ∧ d ∣ n)).card = M / (q * d) + e := by
 have hcrt := (𝔒                    hcop 1 0).prop
 set c := (𝔒                    hcop 1 0:ℕ)
 have hset:(range M).filter (fun n => n ≡ 1 [MOD q] ∧ d ∣ n) =
     (range M).filter (· ≡ c [MOD q * d]) := by
   ext n
   simp only [mem_filter]
   constructor
   · rintro ⟨h1, h2, h3⟩
     exact ⟨h1, Nat.chineseRemainder_modEq_unique hcop h2 (𝒵.mpr                      h3)⟩
   · rintro ⟨h1, h2⟩
     exact ⟨h1, (h2.of_mul_right d).trans hcrt.1,
       𝒵.mp                      ((h2.of_mul_left q).trans hcrt.2)⟩
 rw [hset, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (𝓏           hq hd)]
 exact ⟨_, by split_ifs <;> simp, rfl⟩
lemma abs_rem_apSieve_le (q:ℕ) (hq:0 < q) (x z:ℝ) (hx:0 ≤ x) (hz:1 ≤ z) {d:ℕ}
   (hd:d ∈ (sieveProd q z).divisors) :
   |rem (s := (apSieve q x z hz).toBoundingSieve) d| ≤ 2 := by
 have hd0:d ≠ 0 := Nat.ne_of_gt (𝒹                       hd)
 have hcop:q.Coprime d :=
   ((coprime_sieveProd q z).coprime_dvd_left (Nat.dvd_of_mem_divisors hd)).symm
 obtain ⟨e, he, hcard⟩ := card_filter_modEq_one_dvd q d (⌊x⌋₊ + 1) hq (𝒰                  hd0) hcop
 have hmult:multSum (s := (apSieve q x z hz).toBoundingSieve) d =
     (((⌊x⌋₊ + 1) / (q * d) + e:ℕ):ℝ) := by
   rw [← hcard]
   simp only [multSum, apSieve, sum_filter, ← sum_boole]
   refine sum_congr rfl fun n _ => ?_
   by_cases h1:n ≡ 1 [MOD q] <;> by_cases h2:d ∣ n <;> simp [h1, h2]
 rw [rem, hmult]
 simp only [apSieve, apSieve_nu_apply hd0]
 set M := ⌊x⌋₊ + 1
 set r := M / (q * d)
 set D:ℝ := (q:ℝ) * d
 have hD1:(1:ℝ) ≤ D := by
   have:1 ≤ q * d := 𝓏           hq (𝒰                  hd0)
   simp only [D]; exact_mod_cast this
 have hD:(0:ℝ) < D := by linarith
 have hdiv := 𝓑               M (q * d)
 have hmod := 𝕌          M (𝓏           hq (𝒰                  hd0))
 have hMR:(M:ℝ) = D * r + ((M % (q * d):ℕ):ℝ) := by
   simp only [D, r]; exact_mod_cast hdiv.symm
 have hmodR:((M % (q * d):ℕ):ℝ) < D := by simp only [D]; exact_mod_cast hmod
 have hmod0:(0:ℝ) ≤ ((M % (q * d):ℕ):ℝ) := 𝒴               _
 have hxM:x < M := by simp only [M]; push_cast; exact Nat.lt_floor_add_one x
 have hMx:(M:ℝ) ≤ x + 1 := by simp only [M]; push_cast; linarith [𝔍            hx]
 have heq:(d:ℝ)⁻¹ * (x / q) = x / D := by
   simp only [D]; field_simp
 rw [heq]
 have hlo:(r:ℝ) - 1 ≤ x / D := by
   rw [le_div_iff₀ hD]; nlinarith
 have hhi:x / D ≤ r + 1 := by
   rw [div_le_iff₀ hD]; nlinarith
 have he':(e:ℝ) ≤ 1 := by exact_mod_cast he
 have he0:(0:ℝ) ≤ e := 𝒴               e
 push_cast
 rw [abs_le]
 constructor <;> linarith
def primeCountAP (q:ℕ) (x:ℝ):ℕ :=
 ((range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ p ≡ 1 [MOD q]).card
lemma one_add_log_pow_four_le {t:ℝ} (ht:1 ≤ t) :
   (1 + 𝒜        t) ^ 4 ≤ 6561 * 𝒞         t := by
 have ht0:0 ≤ t := by linarith
 have h8:𝒜        t ≤ t ^ (1 / 8:ℝ) / (1 / 8) := 𝔐                    ht0 (by norm_num)
 have h1:1 ≤ t ^ (1 / 8:ℝ) := 𝓶                ht (by norm_num)
 have hlog:0 ≤ 𝒜        t := 𝓇               ht
 have h9:1 + 𝒜        t ≤ 9 * t ^ (1 / 8:ℝ) := by linarith
 have hpow:(t ^ (1 / 8:ℝ)) ^ 4 = 𝒞         t := by
   rw [𝔘                , ← 𝓉                , ← 𝔂             ht0]
   norm_num
 calc (1 + 𝒜        t) ^ 4 ≤ (9 * t ^ (1 / 8:ℝ)) ^ 4 := by
       gcongr
   _ = 6561 * 𝒞         t := by rw [mul_pow, hpow]; norm_num
theorem primeCountAP_le (q:ℕ) (hq:1 ≤ q) (x:ℝ) (hqx:(q:ℝ) < x) :
   (primeCountAP q x:ℝ) ≤ 20000 * x / (q.totient * 𝒜        (x / q)) := by
 classical
 have hq0:(0:ℝ) < q := by exact_mod_cast hq
 have hx0:0 < x := by linarith
 set t := x / q with ht_def
 have ht1:1 < t := by rw [ht_def, lt_div_iff₀ hq0]; linarith
 have hlogt:0 < 𝒜        t := 𝒻            ht1
 set z := 𝒞         t with hz_def
 have hz1:1 ≤ z := by rw [hz_def, 𝓵               ]; linarith
 have hlogz:𝒜        z = 𝒜        t / 2 := by
   rw [hz_def, 𝔸             (by linarith)]
 have hphi:(0:ℝ) < q.totient := by exact_mod_cast 𝔲.mpr               hq
 have hphiq:(q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
 set s := apSieve q x z hz1 with hs
 have h1:(primeCountAP q x:ℝ) ≤ siftedSum (s := s.toBoundingSieve) + z := by
   have hsift:siftedSum (s := s.toBoundingSieve) =
       (((range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])).filter
         (fun n => (sieveProd q z).Coprime n)).card := by
     simp only [siftedSum, hs, apSieve]
     rw [← sum_boole, sum_filter]
   have hsub:(range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]) ⊆
       (((range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])).filter
         (fun n => (sieveProd q z).Coprime n)) ∪ Icc 1 ⌊z⌋₊ := by
     intro p hp
     simp only [mem_filter] at hp
     obtain ⟨hpx, hp, hp1⟩ := hp
     rw [mem_union]
     by_cases hpz:p ≤ ⌊z⌋₊
     · right; exact mem_Icc.mpr ⟨hp.one_lt.le, hpz⟩
     · left
       simp only [mem_filter]
       exact ⟨⟨hpx, hp1⟩, coprime_sieveProd_of_lt hp (by omega)⟩
   rw [hsift, primeCountAP]
   calc (((range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card:ℝ)
       ≤ ((((range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])).filter
         (fun n => (sieveProd q z).Coprime n)) ∪ Icc 1 ⌊z⌋₊).card := by
         exact_mod_cast card_le_card hsub
     _ ≤ ((((range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])).filter
         (fun n => (sieveProd q z).Coprime n)).card:ℝ) + (Icc 1 ⌊z⌋₊).card := by
         exact_mod_cast card_union_le _ _
     _ ≤ _ := by
         gcongr
         rw [Nat.card_Icc, Nat.add_sub_cancel]
         exact 𝔍            (by linarith)
 have h2 := SelbergSieve.selberg_bound_simple s
 have h3:∑ d ∈ Nat.divisors (s.prodPrimes), (if (d:ℝ) ≤ s.level then
     (3:ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| else 0) ≤ 2 * z * (1 + 𝒜        z) ^ 3 :=
   rem_sum_le_of_const_of_dvd s 2 fun d hd => abs_rem_apSieve_le q hq x z hx0.le hz1 hd
 have hnu_eq:s.nu = (ζ:ArithmeticFunction ℝ).pdiv .id := rfl
 have h4:((q.totient:ℝ) / q) * (𝒜        t / 4) ≤ s.selbergBoundingSum := by
   have hS := selbergBoundingSum_ge_sum_div_coprime s q
     (fun p hp hpz hpq => dvd_sieveProd hp hpz hpq)
     (by rw [hnu_eq]; exact CompletelyMultiplicative.zeta.pdiv CompletelyMultiplicative.id)
     (fun n => by
       rw [hnu_eq]
       by_cases h:n = 0 <;> simp [h])
     (fun p hp _ => s.nu_lt_one_of_prime p hp (by assumption))
   have hlev:s.level = z := rfl
   rw [hlev] at hS
   have hsqz:1 ≤ 𝒞         z := by rw [𝓵               ]; exact hz1
   have hsum:∑ m ∈ (Icc 1 ⌊𝒞         z⌋₊).filter (fun m => m.Coprime q), s.nu m =
       ∑ m ∈ (Icc 1 ⌊𝒞         z⌋₊).filter (fun m => m.Coprime q), (m:ℝ)⁻¹ := by
     refine sum_congr rfl fun m hm => ?_
     have:m ≠ 0 := by
       simp only [mem_filter, mem_Icc] at hm; omega
     rw [hnu_eq, apSieve_nu_apply this]
   have hlog := Aux.log_le_sum_inv (𝒞         z) hsqz
   have hlogsq:𝒜        (𝒞         z) = 𝒜        t / 4 := by
     rw [𝔸             (by linarith), hlogz]; ring
   have hcop := sum_inv_coprime_ge q ⌊𝒞         z⌋₊
   have hfrac:0 ≤ (q.totient:ℝ) / q := by positivity
   calc ((q.totient:ℝ) / q) * (𝒜        t / 4)
       = ((q.totient:ℝ) / q) * 𝒜        (𝒞         z) := by rw [hlogsq]
     _ ≤ ((q.totient:ℝ) / q) * ∑ d ∈ Icc 1 ⌊𝒞         z⌋₊, (d:ℝ)⁻¹ :=
         mul_le_mul_of_nonneg_left hlog hfrac
     _ ≤ _ := hcop
     _ = _ := hsum.symm
     _ ≤ _ := hS
 have hX:s.totalMass = x / q := rfl
 have h5:s.totalMass / s.selbergBoundingSum ≤ 4 * x / (q.totient * 𝒜        t) := by
   rw [hX]
   have hpos:0 < ((q.totient:ℝ) / q) * (𝒜        t / 4) := by positivity
   calc x / q / s.selbergBoundingSum ≤ x / q / (((q.totient:ℝ) / q) * (𝒜        t / 4)) :=
         div_le_div_of_nonneg_left (by positivity) hpos h4
     _ = 4 * x / (q.totient * 𝒜        t) := by
         field_simp
 have h6:2 * z * (1 + 𝒜        z) ^ 3 + z ≤ 19683 * x / (q.totient * 𝒜        t) := by
   have hlz:𝒜        z ≤ 𝒜        t := by rw [hlogz]; linarith
   have hlz0:0 ≤ 𝒜        z := 𝓇               hz1
   have hA:1 ≤ (1 + 𝒜        z) ^ 3 := one_le_pow₀ (by linarith)
   have hz0:0 ≤ z := by linarith
   have hstep:2 * z * (1 + 𝒜        z) ^ 3 + z ≤ 3 * z * (1 + 𝒜        t) ^ 3 := by
     have:(1 + 𝒜        z) ^ 3 ≤ (1 + 𝒜        t) ^ 3 := by gcongr
     nlinarith
   have hzz:z * z = t := 𝖉                  (by linarith)
   have hkey:3 * z * (1 + 𝒜        t) ^ 3 * 𝒜        t ≤ 19683 * t := by
     have h4' := one_add_log_pow_four_le ht1.le
     have hB:(1 + 𝒜        t) ^ 3 * 𝒜        t ≤ (1 + 𝒜        t) ^ 4 := by
       rw [pow_succ]
       have:0 ≤ (1 + 𝒜        t) ^ 3 := by positivity
       nlinarith
     calc 3 * z * (1 + 𝒜        t) ^ 3 * 𝒜        t
         = 3 * z * ((1 + 𝒜        t) ^ 3 * 𝒜        t) := by ring
       _ ≤ 3 * z * (6561 * z) :=
           mul_le_mul_of_nonneg_left (hB.trans h4') (by positivity)
       _ = 19683 * t := by rw [← hzz]; ring
   have htx:19683 * t / 𝒜        t ≤ 19683 * x / (q.totient * 𝒜        t) := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have hxq:x / q * q.totient ≤ x := by
       rw [div_mul_eq_mul_div, div_le_iff₀ hq0]; nlinarith
     have h19:0 ≤ 19683 * 𝒜        t := by positivity
     rw [ht_def] at h19 ⊢
     nlinarith [mul_le_mul_of_nonneg_right hxq h19]
   calc 2 * z * (1 + 𝒜        z) ^ 3 + z ≤ 3 * z * (1 + 𝒜        t) ^ 3 := hstep
     _ ≤ 19683 * t / 𝒜        t := by rw [le_div_iff₀ hlogt]; exact hkey
     _ ≤ _ := htx
 calc (primeCountAP q x:ℝ) ≤ siftedSum (s := s.toBoundingSieve) + z := h1
   _ ≤ s.totalMass / s.selbergBoundingSum + 2 * z * (1 + 𝒜        z) ^ 3 + z := by
       have:s.level = z := rfl
       simp only [this] at h2 h3
       linarith
   _ ≤ 4 * x / (q.totient * 𝒜        t) + 19683 * x / (q.totient * 𝒜        t) := by
       linarith
   _ ≤ 20000 * x / (q.totient * 𝒜        t) := by
       rw [← add_div]
       gcongr
       linarith
end Artin.BrunTitchmarsh
end
end

noncomputable section
namespace OMA.A400795.H4

open Finset Filter Real Nat MeasureTheory intervalIntegral
open scoped Classical Topology

/-! ### Module 1: Prime reciprocal sums in AP 1 mod r via Brun-Titchmarsh + Abel summation -/

lemma sum_Ioc_antitone_le_integral {g : ℝ → ℝ} (Y N : ℕ) (hYN : Y ≤ N)
    (hg : AntitoneOn g (Set.Icc (Y : ℝ) N)) :
    ∑ k ∈ Ioc Y N, g k ≤ ∫ x in (Y : ℝ)..N, g x := by
  rw [← 𝕺                                , ← 𝕣                   (fun x : ℕ => g (x : ℝ)) Y N 1]
  exact hg.sum_le_integral_Ico hYN

lemma sum_Ioc_inv_sq_le (Y N : ℕ) (hY : 1 ≤ Y) (hYN : Y ≤ N) :
    ∑ k ∈ Ioc Y N, ((k : ℝ) ^ 2)⁻¹ ≤ (Y : ℝ)⁻¹ := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hant : AntitoneOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Icc (Y : ℝ) N) := by
    refine antitoneOn_iff_forall_lt.mpr fun a ha b hb hab => ?_
    have ha0 : 0 < a := lt_of_lt_of_le hY0 ha.1
    gcongr
  have hI := sum_Ioc_antitone_le_integral Y N hYN hant
  have hderiv : ∀ x ∈ 𝔁        (Y : ℝ) N,
      HasDerivAt (fun t : ℝ => -t⁻¹) ((x ^ 2)⁻¹) x := by
    intro x hx
    rw [𝒸              (𝓂.mpr           hYN)] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hY0 hx.1).ne'
    exact (hasDerivAt_inv hx0).neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume (Y : ℝ) N := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [𝒸              (𝓂.mpr           hYN)]
    refine ContinuousOn.inv₀ (continuousOn_pow 2) fun x hx => ?_
    exact pow_ne_zero 2 (lt_of_lt_of_le hY0 hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint] at hI
  have hN0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  linarith

lemma sum_Ioc_rpow_neg_three_halves_le (Y N : ℕ) (hY : 1 ≤ Y) (hYN : Y ≤ N) :
    ∑ k ∈ Ioc Y N, (k : ℝ) ^ (-3 / 2 : ℝ) ≤ 2 / 𝒞         Y := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hant : AntitoneOn (fun x : ℝ => x ^ (-3 / 2 : ℝ)) (Set.Icc (Y : ℝ) N) := by
    refine antitoneOn_iff_forall_lt.mpr fun a ha b hb hab => ?_
    have ha0 : 0 < a := lt_of_lt_of_le hY0 ha.1
    exact 𝓿                           ha0 hab.le (by norm_num)
  have hI := sum_Ioc_antitone_le_integral Y N hYN hant
  have hderiv : ∀ x ∈ 𝔁        (Y : ℝ) N,
      HasDerivAt (fun t : ℝ => -2 * t ^ (-1 / 2 : ℝ)) (x ^ (-3 / 2 : ℝ)) x := by
    intro x hx
    rw [𝒸              (𝓂.mpr           hYN)] at hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le hY0 hx.1).ne'
    refine ((𝖒                          (p := (-1 / 2 : ℝ)) (Or.inl hx0)).const_mul (-2)).congr_deriv ?_
    have hexp : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
    rw [hexp]
    ring
  have hint : IntervalIntegrable (fun x : ℝ => x ^ (-3 / 2 : ℝ)) volume (Y : ℝ) N := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [𝒸              (𝓂.mpr           hYN)]
    refine ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl ?_
    exact (lt_of_lt_of_le hY0 hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint] at hI
  have hN0 : 0 ≤ (N : ℝ) ^ (-1 / 2 : ℝ) := 𝒩                (𝒴               N) _
  have hYsqrt : (Y : ℝ) ^ (-1 / 2 : ℝ) = (𝒞         Y)⁻¹ := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, 𝓌             (𝒴               Y),
      ← 𝔘                ]
  have hsub : ∑ k ∈ Ioc Y N, (k : ℝ) ^ (-3 / 2 : ℝ) ≤ 2 * (Y : ℝ) ^ (-1 / 2 : ℝ) := by
    linarith
  calc ∑ k ∈ Ioc Y N, (k : ℝ) ^ (-3 / 2 : ℝ)
      ≤ 2 * (Y : ℝ) ^ (-1 / 2 : ℝ) := hsub
    _ = 2 / 𝒞         Y := by rw [hYsqrt, div_eq_mul_inv]

lemma sum_inv_primes_one_mod_le_sq (r N : ℕ) (hr : r.Prime) :
    ∑ q ∈ (Ioc r (min (r ^ 2) N)).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]), (q : ℝ)⁻¹ ≤
      (1 + 𝒜        r) / r := by
  set S := (Ioc r (min (r ^ 2) N)).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r])
  have hsub : S ⊆ (Icc 1 r).image (fun m => m * r + 1) := by
    intro q hq
    simp only [S, mem_filter, mem_Ioc] at hq
    obtain ⟨⟨hrq, hqmin⟩, _, hmod⟩ := hq
    have hdvd : r ∣ q - 1 := (𝔙                  (le_of_lt (hr.one_lt.trans hrq))).mp hmod.symm
    obtain ⟨m, hm⟩ := hdvd
    have hq1 : 1 ≤ q := le_of_lt (hr.one_lt.trans hrq)
    have hqeq : q = m * r + 1 := by
      have : q - 1 = m * r := by rw [hm, mul_comm]
      omega
    have hm1 : 1 ≤ m := by
      rcases 𝔚                  m with rfl | hmpos
      · simp at hqeq; have := hr.one_lt; omega
      · exact hmpos
    have hmr : m ≤ r := by
      have hqle : m * r + 1 ≤ r ^ 2 := hqeq ▸ hqmin.trans (min_le_left _ _)
      have hlt : m * r < r * r := by rw [← sq]; omega
      exact le_of_lt (Nat.lt_of_mul_lt_mul_right hlt)
    exact mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm1, hmr⟩, hqeq.symm⟩
  calc ∑ q ∈ S, (q : ℝ)⁻¹
      ≤ ∑ q ∈ (Icc 1 r).image (fun m => m * r + 1), (q : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ m ∈ Icc 1 r, ((m * r + 1 : ℕ) : ℝ)⁻¹ := by
        rw [sum_image]
        intro a _ b _ hab
        dsimp only at hab
        exact Nat.eq_of_mul_eq_mul_right hr.pos (Nat.add_right_cancel hab)
    _ ≤ ∑ m ∈ Icc 1 r, ((m : ℝ) * r)⁻¹ := by
        refine sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
        have hpos : (0 : ℝ) < (m : ℝ) * r := by positivity [hr.pos]
        exact inv_anti₀ hpos (by push_cast; linarith)
    _ = (r : ℝ)⁻¹ * ∑ m ∈ Icc 1 r, (m : ℝ)⁻¹ := by
        rw [mul_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [mul_inv, mul_comm]
    _ ≤ (r : ℝ)⁻¹ * (1 + 𝒜        r) := by
        gcongr
        exact Aux.sum_inv_le_log r hr.one_lt.le
    _ = (1 + 𝒜        r) / r := by ring

lemma sum_inv_primes_one_mod_gt_sq (r N : ℕ) (hr : r.Prime) (hr3 : 3 ≤ r) (hN : r ^ 2 ≤ N) :
    ∑ q ∈ (Ioc (r ^ 2) N).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]), (q : ℝ)⁻¹ ≤
      (40000 / ((r : ℝ) - 1)) * (1 + 𝒜        (𝒜        N)) := by
  have hr_real : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hr9 : (9 : ℝ) ≤ ((r ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast (show 9 ≤ r ^ 2 by nlinarith)
  have hlogr2_gt1 : 1 < 𝒜        ((r ^ 2 : ℕ) : ℝ) := by
    rw [← 𝓢            1]
    exact 𝓺               (𝓒            1)
      (lt_of_lt_of_le (lt_trans 𝔓                  (by norm_num)) hr9)
  by_cases hNeq : N = r ^ 2
  · subst hNeq
    simp only [Ioc_self, filter_empty, sum_empty]
    have hlog2 : 0 ≤ 𝒜        (𝒜        ((r ^ 2 : ℕ) : ℝ)) := 𝓇               hlogr2_gt1.le
    positivity
  have hr2ltN : r ^ 2 < N := lt_of_le_of_ne hN (Ne.symm hNeq)
  let c : ℕ → ℝ := fun k => if k.Prime ∧ k ≡ 1 [MOD r] then 1 else 0
  have hc_nonneg : ∀ k, 0 ≤ c k := fun k => by dsimp [c]; split_ifs <;> norm_num
  have hsum_eq :
      ∑ q ∈ (Ioc (r ^ 2) N).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]), (q : ℝ)⁻¹ =
        ∑ k ∈ Ioc (r ^ 2) N, (k : ℝ)⁻¹ * c k := by
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    dsimp [c]; split_ifs <;> ring
  have hS_eq : ∀ t : ℝ, 0 ≤ t →
      ∑ k ∈ Icc 0 ⌊t⌋₊, c k = (Artin.BrunTitchmarsh.primeCountAP r t : ℝ) := by
    intro t _
    rw [Artin.BrunTitchmarsh.primeCountAP]
    have hIcc : Icc 0 ⌊t⌋₊ = range (⌊t⌋₊ + 1) := by
      ext k; simp only [mem_Icc, mem_range]; omega
    rw [hIcc]
    dsimp [c]
    rw [𝓱               ]
  have hS_bound : ∀ t : ℝ, ((r ^ 2 : ℕ) : ℝ) ≤ t →
      ∑ k ∈ Icc 0 ⌊t⌋₊, c k ≤ 40000 * t / (((r : ℝ) - 1) * 𝒜        t) := by
    intro t ht
    have ht9 : (9 : ℝ) ≤ t := le_trans hr9 ht
    have hrt : (r : ℝ) < t := by
      have : (r : ℝ) < ((r ^ 2 : ℕ) : ℝ) := by push_cast; nlinarith
      linarith
    rw [hS_eq t (by linarith)]
    have hbt := Artin.BrunTitchmarsh.primeCountAP_le r hr.one_lt.le t hrt
    have htot : (r.totient : ℝ) = (r : ℝ) - 1 := by
      rw [𝔡                 hr, 𝓊            hr.one_lt.le, 𝓣           ]
    have hlogt : 0 < 𝒜        t := 𝒻            (by linarith)
    have htr1 : 1 < t / r := by
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hlogtr : 𝒜        t / 2 ≤ 𝒜        (t / r) := by
      have hsq : t ≤ (t / r) ^ 2 := by
        have hr2le : (r : ℝ) ^ 2 ≤ t := by exact_mod_cast ht
        rw [div_pow, le_div_iff₀ (by positivity)]
        nlinarith
      have h1 := 𝓥               (by linarith) hsq
      rw [𝕀           , 𝕁           ] at h1
      linarith
    have hlogtr_pos : 0 < 𝒜        (t / r) := 𝒻            htr1
    rw [htot] at hbt
    refine hbt.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 20000 * t * (((r : ℝ) - 1) * 𝒜        t)
        = (40000 * t) * ((r : ℝ) - 1) * (𝒜        t / 2) := by ring
      _ ≤ (40000 * t) * ((r : ℝ) - 1) * 𝒜        (t / r) := by
          have h40 : 0 ≤ 40000 * t * ((r : ℝ) - 1) := by positivity
          exact mul_le_mul_of_nonneg_left hlogtr h40
      _ = 40000 * t * (((r : ℝ) - 1) * 𝒜        (t / r)) := by ring
  have hdiff : ∀ t ∈ Set.Icc ((r ^ 2 : ℕ) : ℝ) N, DifferentiableAt ℝ (fun x : ℝ => x⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [hr9, ht.1]
    exact differentiableAt_inv ht0
  have hint_deriv : IntegrableOn (deriv (fun x : ℝ => x⁻¹)) (Set.Icc ((r ^ 2 : ℕ) : ℝ) N) := by
    refine ContinuousOn.integrableOn_Icc ?_
    have heq : Set.EqOn (deriv (fun x : ℝ => x⁻¹)) (fun x : ℝ => -(x ^ 2)⁻¹)
        (Set.Icc ((r ^ 2 : ℕ) : ℝ) N) := by
      intro x hx
      have hx0 : x ≠ 0 := by linarith [hr9, hx.1]
      exact (hasDerivAt_inv hx0).deriv
    refine ContinuousOn.congr ?_ heq
    refine (ContinuousOn.inv₀ (continuousOn_pow 2) fun x hx => ?_).neg
    exact pow_ne_zero 2 (by linarith [hr9, hx.1])
  have habel := sum_mul_eq_sub_sub_integral_mul' c hN hdiff hint_deriv
  have hN10 : (10 : ℝ) ≤ N := by
    have : 10 ≤ N := by
      have h9 : 9 ≤ r ^ 2 := by nlinarith
      omega
    exact_mod_cast this
  have hlogN_gt1 : 1 < 𝒜        N := by
    rw [← 𝓢            1]
    exact 𝓺               (𝓒            1)
      (lt_of_lt_of_le (lt_trans 𝔓                  (by norm_num)) hN10)
  have hbd_N : (N : ℝ)⁻¹ * ∑ k ∈ Icc 0 N, c k ≤ 40000 / ((r : ℝ) - 1) := by
    have hSN := hS_bound N (𝓂.mpr           hN)
    rw [𝔤                ] at hSN
    calc (N : ℝ)⁻¹ * ∑ k ∈ Icc 0 N, c k
        ≤ (N : ℝ)⁻¹ * (40000 * N / (((r : ℝ) - 1) * 𝒜        N)) := by
          gcongr
      _ = 40000 / (((r : ℝ) - 1) * 𝒜        N) := by
          have hN0 : (N : ℝ) ≠ 0 := by linarith
          field_simp
      _ ≤ 40000 / ((r : ℝ) - 1) := by
          have : (r : ℝ) - 1 ≤ ((r : ℝ) - 1) * 𝒜        N := by nlinarith
          exact div_le_div_of_nonneg_left (by norm_num) hr1 this
  have hbd_r2 : 0 ≤ ((r ^ 2 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Icc 0 (r ^ 2), c k :=
    mul_nonneg (by positivity) (sum_nonneg fun k _ => hc_nonneg k)
  have hint_mono :
      -∫ t in Set.Ioc ((r ^ 2 : ℕ) : ℝ) N, deriv (fun x : ℝ => x⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k ≤
        (40000 / ((r : ℝ) - 1)) * 𝒜        (𝒜        N) := by
    have hintegrable_lhs :
        IntegrableOn (fun t : ℝ => deriv (fun x : ℝ => x⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
          (Set.Ioc ((r ^ 2 : ℕ) : ℝ) N) :=
      (integrableOn_mul_sum_Icc c (𝒴               _) hint_deriv).mono_set 𝔉                      
    have hrhs_cont : ContinuousOn
        (fun t : ℝ => -((40000 / ((r : ℝ) - 1)) * (t * 𝒜        t)⁻¹))
        (Set.Icc ((r ^ 2 : ℕ) : ℝ) N) := by
      refine (continuousOn_const.mul ?_).neg
      refine ContinuousOn.inv₀ (continuousOn_id.mul (continuousOn_id.log ?_)) ?_
      · intro x hx; exact (by linarith [hr9, hx.1] : x ≠ 0)
      · intro x hx
        have hx9 : 9 ≤ x := le_trans hr9 hx.1
        have hlogx : 0 < 𝒜        x := 𝒻            (by linarith)
        exact (mul_pos (by linarith) hlogx).ne'
    have hintegrable_rhs :
        IntegrableOn (fun t : ℝ => -((40000 / ((r : ℝ) - 1)) * (t * 𝒜        t)⁻¹))
          (Set.Ioc ((r ^ 2 : ℕ) : ℝ) N) :=
      hrhs_cont.integrableOn_Icc.mono_set 𝔉                      
    have hpt : ∀ t ∈ Set.Ioc ((r ^ 2 : ℕ) : ℝ) N,
        -((40000 / ((r : ℝ) - 1)) * (t * 𝒜        t)⁻¹) ≤
          deriv (fun x : ℝ => x⁻¹) t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k := by
      intro t ht
      have ht9 : 9 ≤ t := le_trans hr9 ht.1.le
      have ht0 : t ≠ 0 := by linarith
      have hderiv_t : deriv (fun x : ℝ => x⁻¹) t = -(t ^ 2)⁻¹ := (hasDerivAt_inv ht0).deriv
      rw [hderiv_t, neg_mul, neg_le_neg_iff]
      have hSt := hS_bound t ht.1.le
      have hlogt : 0 < 𝒜        t := 𝒻            (by linarith)
      have hr1ne : (r : ℝ) - 1 ≠ 0 := hr1.ne'
      have hlogtne : 𝒜        t ≠ 0 := hlogt.ne'
      calc (t ^ 2)⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, c k
          ≤ (t ^ 2)⁻¹ * (40000 * t / (((r : ℝ) - 1) * 𝒜        t)) := by gcongr
        _ = (40000 / ((r : ℝ) - 1)) * (t * 𝒜        t)⁻¹ := by
            field_simp
    have hset := 𝕃                                 hintegrable_rhs hintegrable_lhs
      measurableSet_Ioc hpt
    have hint_loglog :
        ∫ t in Set.Ioc ((r ^ 2 : ℕ) : ℝ) N, (t * 𝒜        t)⁻¹ =
          𝒜        (𝒜        N) - 𝒜        (𝒜        ((r ^ 2 : ℕ) : ℝ)) := by
      rw [← intervalIntegral.integral_of_le (𝓂.mpr           hN)]
      have hd : ∀ x ∈ 𝔁        ((r ^ 2 : ℕ) : ℝ) N,
          HasDerivAt (fun t : ℝ => 𝒜        (𝒜        t)) ((x * 𝒜        x)⁻¹) x := by
        intro x hx
        rw [𝒸              (𝓂.mpr           hN)] at hx
        have hx9 : 9 ≤ x := le_trans hr9 hx.1
        have hx0 : x ≠ 0 := by linarith
        have hlogx : 0 < 𝒜        x := 𝒻            (by linarith)
        have hlogx0 : 𝒜        x ≠ 0 := hlogx.ne'
        have h1 := 𝓭                   hx0
        have h2 := (𝓭                   hlogx0).comp x h1
        refine h2.congr_deriv ?_
        field_simp
      have hi : IntervalIntegrable (fun x : ℝ => (x * 𝒜        x)⁻¹) volume ((r ^ 2 : ℕ) : ℝ) N := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [𝒸              (𝓂.mpr           hN)]
        refine ContinuousOn.inv₀ (continuousOn_id.mul (continuousOn_id.log ?_)) ?_
        · intro x hx; exact (by linarith [hr9, hx.1] : x ≠ 0)
        · intro x hx
          have hx9 : 9 ≤ x := le_trans hr9 hx.1
          exact (mul_pos (by linarith) (𝒻            (by linarith))).ne'
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    rw [𝕄                         , 𝕆                               , hint_loglog] at hset
    have hloglogr2 : 0 ≤ 𝒜        (𝒜        ((r ^ 2 : ℕ) : ℝ)) := 𝓇               hlogr2_gt1.le
    have hcoeff : 0 ≤ 40000 / ((r : ℝ) - 1) := by positivity
    nlinarith
  rw [hsum_eq, habel]
  linarith

lemma loss_sum_le (Y N : ℕ) (hY : 3 ≤ Y) (hYN : Y ≤ N)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ Y < q ∧ q ≤ N) :
    ∑ r ∈ (Ioc Y N).filter Nat.Prime, (r : ℝ)⁻¹ *
        ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹ ≤
      6 / 𝒞         Y + (80000 / Y) * (1 + 𝒜        (𝒜        N)) := by
  let T := (Ioc Y N).filter Nat.Prime
  have hsingle : ∀ r ∈ T,
      ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹ ≤
        (1 + 𝒜        r) / r +
          (if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + 𝒜        (𝒜        N)) else 0) := by
    intro r hrT
    have hr_mem := mem_filter.mp hrT
    have hr : r.Prime := hr_mem.2
    have hrY : Y < r := (mem_Ioc.mp hr_mem.1).1
    have hr3 : 3 ≤ r := by omega
    have hsub : Q.filter (fun q => r ∣ q - 1) ⊆
        (Ioc r (min (r ^ 2) N)).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]) ∪
        (Ioc (r ^ 2) N).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]) := by
      intro q hq
      simp only [mem_filter] at hq
      obtain ⟨hqQ, hdvd⟩ := hq
      obtain ⟨hqP, hqY, hqN⟩ := hQ q hqQ
      have hqgt1 : 1 ≤ q := hqP.one_lt.le
      have hrltq : r < q := by
        have hpos : 0 < q - 1 := by omega
        have : r ≤ q - 1 := 𝓍             hpos hdvd
        omega
      have hmod : q ≡ 1 [MOD r] := (𝔙                  hqgt1).mpr hdvd |>.symm
      rw [mem_union]
      by_cases hqsq : q ≤ r ^ 2
      · left; simp [mem_Ioc, hrltq, hqsq, hqN, hqP, hmod]
      · right; simp [mem_Ioc, 𝔮                hqsq, hqN, hqP, hmod]
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹) hsub fun _ _ _ => by
      positivity
    have h2 : ∑ q ∈
        ((Ioc r (min (r ^ 2) N)).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]) ∪
         (Ioc (r ^ 2) N).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r])), (q : ℝ)⁻¹ ≤
        ∑ q ∈ (Ioc r (min (r ^ 2) N)).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]), (q : ℝ)⁻¹ +
        ∑ q ∈ (Ioc (r ^ 2) N).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]), (q : ℝ)⁻¹ := by
      rw [← 𝕗                               , 𝕘                disjoint_sdiff_self_right]
      exact add_le_add le_rfl
        (sum_le_sum_of_subset_of_nonneg 𝕤                   fun _ _ _ => by positivity)
    have hlo := sum_inv_primes_one_mod_le_sq r N hr
    have hhi : ∑ q ∈ (Ioc (r ^ 2) N).filter (fun q => q.Prime ∧ q ≡ 1 [MOD r]), (q : ℝ)⁻¹ ≤
        if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + 𝒜        (𝒜        N)) else 0 := by
      split_ifs with hr2N
      · exact sum_inv_primes_one_mod_gt_sq r N hr hr3 hr2N
      · have hemp : Ioc (r ^ 2) N = ∅ := Ioc_eq_empty (by omega)
        simp [hemp]
    linarith [h1.trans h2]
  have hsum1 : ∑ r ∈ T, (r : ℝ)⁻¹ * ((1 + 𝒜        r) / r) ≤ 6 / 𝒞         Y := by
    have hpt : ∀ r ∈ T, (r : ℝ)⁻¹ * ((1 + 𝒜        r) / r) ≤ 3 * (r : ℝ) ^ (-3 / 2 : ℝ) := by
      intro r hrT
      have hrY : Y < r := (mem_Ioc.mp (mem_filter.mp hrT).1).1
      have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (by omega : 3 ≤ r)
      have hr0 : (0 : ℝ) < r := by linarith
      have hlogr : 𝒜        r ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) := by
        have h := 𝔐                    hr0.le one_half_pos
        linarith
      have hr_sqrt1 : (1 : ℝ) ≤ (r : ℝ) ^ (1 / 2 : ℝ) := 𝓶                (by linarith) (by norm_num)
      have hnum : 1 + 𝒜        r ≤ 3 * (r : ℝ) ^ (1 / 2 : ℝ) := by linarith
      have hrpow_eq : (r : ℝ) ^ (1 / 2 : ℝ) / ((r : ℝ) ^ 2) = (r : ℝ) ^ (-3 / 2 : ℝ) := by
        rw [← 𝓉                 (r : ℝ) 2, ← 𝖇             hr0]
        norm_num
      calc (r : ℝ)⁻¹ * ((1 + 𝒜        r) / r)
          = (1 + 𝒜        r) / (r : ℝ) ^ 2 := by ring
        _ ≤ (3 * (r : ℝ) ^ (1 / 2 : ℝ)) / (r : ℝ) ^ 2 := by gcongr
        _ = 3 * ((r : ℝ) ^ (1 / 2 : ℝ) / (r : ℝ) ^ 2) := by ring
        _ = 3 * (r : ℝ) ^ (-3 / 2 : ℝ) := by rw [hrpow_eq]
    calc ∑ r ∈ T, (r : ℝ)⁻¹ * ((1 + 𝒜        r) / r)
        ≤ ∑ r ∈ T, 3 * (r : ℝ) ^ (-3 / 2 : ℝ) := sum_le_sum hpt
      _ ≤ ∑ k ∈ Ioc Y N, 3 * (k : ℝ) ^ (-3 / 2 : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 3 * ∑ k ∈ Ioc Y N, (k : ℝ) ^ (-3 / 2 : ℝ) := (mul_sum _ _ _).symm
      _ ≤ 3 * (2 / 𝒞         Y) := by
          gcongr
          exact sum_Ioc_rpow_neg_three_halves_le Y N (by omega) hYN
      _ = 6 / 𝒞         Y := by ring
  have hsum2 :
      ∑ r ∈ T, (r : ℝ)⁻¹ *
          (if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + 𝒜        (𝒜        N)) else 0) ≤
        (80000 / Y) * (1 + 𝒜        (𝒜        N)) := by
    have hlog : 0 ≤ 1 + 𝒜        (𝒜        N) := by
      have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast le_trans hY hYN
      have hlog1 : 1 < 𝒜        N := by
        rw [← 𝓢            1]
        exact 𝓺               (𝓒            1) (lt_of_lt_of_le 𝖔                     hN3)
      linarith [𝓇               hlog1.le]
    have hpt : ∀ r ∈ T,
        (r : ℝ)⁻¹ *
          (if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + 𝒜        (𝒜        N)) else 0) ≤
          (80000 * (1 + 𝒜        (𝒜        N))) * ((r : ℝ) ^ 2)⁻¹ := by
      intro r hrT
      have hrY : Y < r := (mem_Ioc.mp (mem_filter.mp hrT).1).1
      have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (by omega : 3 ≤ r)
      have hr0 : (r : ℝ) ≠ 0 := by linarith
      have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
      have hr1ne : (r : ℝ) - 1 ≠ 0 := hr1.ne'
      have hr_half : (r : ℝ) / 2 ≤ (r : ℝ) - 1 := by linarith
      split_ifs with h
      · calc (r : ℝ)⁻¹ * ((40000 / ((r : ℝ) - 1)) * (1 + 𝒜        (𝒜        N)))
            = (40000 * (1 + 𝒜        (𝒜        N))) / ((r : ℝ) * ((r : ℝ) - 1)) := by
                field_simp
          _ ≤ (40000 * (1 + 𝒜        (𝒜        N))) / ((r : ℝ) * ((r : ℝ) / 2)) := by
              gcongr
          _ = (80000 * (1 + 𝒜        (𝒜        N))) * ((r : ℝ) ^ 2)⁻¹ := by
              field_simp; ring
      · rw [mul_zero]; positivity
    calc ∑ r ∈ T, (r : ℝ)⁻¹ *
            (if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + 𝒜        (𝒜        N)) else 0)
        ≤ ∑ r ∈ T, (80000 * (1 + 𝒜        (𝒜        N))) * ((r : ℝ) ^ 2)⁻¹ := sum_le_sum hpt
      _ ≤ ∑ k ∈ Ioc Y N, (80000 * (1 + 𝒜        (𝒜        N))) * ((k : ℝ) ^ 2)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = (80000 * (1 + 𝒜        (𝒜        N))) * ∑ k ∈ Ioc Y N, ((k : ℝ) ^ 2)⁻¹ :=
          (mul_sum _ _ _).symm
      _ ≤ (80000 * (1 + 𝒜        (𝒜        N))) * (Y : ℝ)⁻¹ := by
          gcongr
          exact sum_Ioc_inv_sq_le Y N (by omega) hYN
      _ = (80000 / Y) * (1 + 𝒜        (𝒜        N)) := by ring
  calc ∑ r ∈ T, (r : ℝ)⁻¹ * ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹
      ≤ ∑ r ∈ T, (r : ℝ)⁻¹ * ((1 + 𝒜        r) / r +
          (if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + 𝒜        (𝒜        N)) else 0)) := by
        refine sum_le_sum fun r hr => ?_
        exact mul_le_mul_of_nonneg_left (hsingle r hr) (by positivity)
    _ = ∑ r ∈ T, (r : ℝ)⁻¹ * ((1 + 𝒜        r) / r) +
        ∑ r ∈ T, (r : ℝ)⁻¹ *
          (if r ^ 2 ≤ N then (40000 / ((r : ℝ) - 1)) * (1 + 𝒜        (𝒜        N)) else 0) := by
        simp_rw [mul_add, sum_add_distrib]
    _ ≤ 6 / 𝒞         Y + (80000 / Y) * (1 + 𝒜        (𝒜        N)) := add_le_add hsum1 hsum2

/-! ### Module 2: Quantitative Dirichlet lower bound via LSeries_residueClass_lower_bound -/

def goodRes (R : ℕ) : Finset (ZMod R) :=
  if h : R = 0 then ∅ else
    let : NeZero R := ⟨h⟩
    𝓴.filter           fun a => IsUnit a ∧ IsUnit (a - 1)

lemma mem_goodRes_iff {R : ℕ} [NeZero R] (a : ZMod R) :
    a ∈ goodRes R ↔ IsUnit a ∧ IsUnit (a - 1) := by
  rw [goodRes, dif_neg (NeZero.ne R), mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

lemma isUnit_of_mem_goodRes {R : ℕ} [NeZero R] {a : ZMod R} (ha : a ∈ goodRes R) :
    IsUnit a :=
  ((mem_goodRes_iff a).mp ha).1

lemma card_goodRes_prime {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (goodRes p).card = p - 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hset : goodRes p = (𝓴.erase           (0 : ZMod p)).erase 1 := by
    ext a
    rw [mem_goodRes_iff, mem_erase, mem_erase]
    rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero, sub_ne_zero]
    simp only [mem_univ, ne_eq, and_true]
    tauto
  have h1mem : (1 : ZMod p) ∈ (𝓴.erase           (0 : ZMod p)) :=
    mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩
  rw [hset, card_erase_of_mem h1mem, card_erase_of_mem (mem_univ _), 𝕵               , 𝖀        ]
  omega

lemma card_goodRes_mul {m n : ℕ} [NeZero m] [NeZero n] (hcop : m.Coprime n) :
    (goodRes (m * n)).card = (goodRes m).card * (goodRes n).card := by
  let e : ZMod (m * n) ≃+* ZMod m × ZMod n := 𝕿                     hcop
  have hisu : ∀ (x : ZMod (m * n)), IsUnit x ↔ IsUnit (e x) := fun x =>
    ⟨fun h => h.map e, fun h => by simpa using h.map e.symm⟩
  have hisu' : ∀ (y : ZMod m × ZMod n), IsUnit y ↔ IsUnit (e.symm y) := fun y =>
    ⟨fun h => h.map e.symm, fun h => by simpa using h.map e⟩
  rw [← card_product]
  refine 𝔞               (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    rw [mem_goodRes_iff] at ha
    rw [mem_product, mem_goodRes_iff, mem_goodRes_iff]
    have h1 : IsUnit (e a) := (hisu a).mp ha.1
    have h2 : IsUnit (e a - 1) := by
      have heq : e (a - 1) = e a - 1 := by rw [map_sub, map_one]
      rw [← heq]
      exact (hisu (a - 1)).mp ha.2
    rw [Prod.isUnit_iff] at h1 h2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  · intro a _ b _ hab
    exact e.injective hab
  · intro uv huv
    rw [mem_product, mem_goodRes_iff, mem_goodRes_iff] at huv
    refine ⟨e.symm uv, ?_, e.apply_symm_apply uv⟩
    rw [mem_goodRes_iff]
    have h1 : IsUnit uv := Prod.isUnit_iff.mpr ⟨huv.1.1, huv.2.1⟩
    have h2 : IsUnit (uv - 1) := Prod.isUnit_iff.mpr ⟨huv.1.2, huv.2.2⟩
    refine ⟨(hisu' uv).mp h1, ?_⟩
    have heq : e.symm (uv - 1) = e.symm uv - 1 := by rw [map_sub, map_one]
    rw [← heq]
    exact (hisu' (uv - 1)).mp h2

lemma ratio_goodRes_prodPrimes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    ((goodRes (∏ p ∈ S, p)).card : ℝ) / ((∏ p ∈ S, p).totient : ℝ) =
      ∏ p ∈ S, ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
  induction S using 𝕱                   with
  | empty =>
    have h1 : goodRes 1 = 𝓴           := by
      ext a
      rw [mem_goodRes_iff]
      exact ⟨fun _ => mem_univ _, fun _ =>
        ⟨by rw [Subsingleton.elim a 1]; exact isUnit_one,
          by rw [Subsingleton.elim (a - 1) 1]; exact isUnit_one⟩⟩
    simp [h1]
  | insert p s hps ih =>
    have hp := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime ∧ 3 ≤ q := fun q hq => hS q (mem_insert_of_mem hq)
    have ihs := ih hs
    set m := ∏ q ∈ s, q
    have hm_pos : 0 < m := prod_pos fun q hq => (hs q hq).1.pos
    let : NeZero p := ⟨hp.1.pos.ne'⟩
    let : NeZero m := ⟨hm_pos.ne'⟩
    have hphi_ne : (m.totient : ℝ) ≠ 0 := by exact_mod_cast (𝔲.mpr               hm_pos).ne'
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
      linarith
    have hcop : p.Coprime m := by
      refine 𝓹                      fun q hq => ?_
      have hqp := (hs q hq).1
      exact (𝒿                  hp.1 hqp).mpr (fun heq => hps (heq ▸ hq))
    rw [prod_insert hps, card_goodRes_mul hcop, card_goodRes_prime hp.1 hp.2,
      𝔳               hcop, 𝔡                 hp.1, prod_insert hps]
    push_cast
    rw [𝓊            (by omega : 2 ≤ p), 𝓊            (by omega : 1 ≤ p)]
    push_cast
    rw [← ihs]
    field_simp

lemma prod_odd_integers_ratio_sq_ge (M : ℕ) :
    ((4 * (max M 1 : ℕ) : ℝ))⁻¹ ≤
      (∏ i ∈ range M, ((2 * (i + 1) - 1 : ℝ) / (2 * (i + 1)))) ^ 2 := by
  induction M with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      set k := m + 1
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk1_pos : (0 : ℝ) < k + 1 := by positivity
      have hmax_k : max k 1 = k := max_eq_left (by omega)
      have hmax_sk : max (k + 1) 1 = k + 1 := max_eq_left (by omega)
      rw [hmax_k] at ih
      rw [hmax_sk, prod_range_succ, mul_pow]
      have hstep : (k : ℝ) / ((k : ℝ) + 1) ≤
          ((2 * ((k : ℝ) + 1) - 1) / (2 * ((k : ℝ) + 1))) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ hk1_pos (by positivity)]
        nlinarith
      calc ((4 * ((k + 1 : ℕ) : ℝ))⁻¹)
          = (4 * (k : ℝ))⁻¹ * ((k : ℝ) / ((k : ℝ) + 1)) := by
              push_cast; field_simp
        _ ≤ (∏ i ∈ range k, ((2 * (i + 1) - 1 : ℝ) / (2 * (i + 1)))) ^ 2 *
              ((2 * ((k : ℝ) + 1) - 1) / (2 * ((k : ℝ) + 1))) ^ 2 := by
              refine mul_le_mul ih hstep (by positivity) (by positivity)
        _ = (∏ i ∈ range k, ((2 * (i + 1) - 1 : ℝ) / (2 * (i + 1)))) ^ 2 *
              ((2 * ((k : ℕ) + 1 : ℝ) - 1) / (2 * ((k : ℕ) + 1 : ℝ))) ^ 2 := rfl

lemma prod_odd_primes_ratio_ge (Y : ℕ) (hY : 3 ≤ Y) :
    (1 : ℝ) / 𝒞         (4 * Y) ≤
      ∏ p ∈ (Icc 3 Y).filter Nat.Prime, ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
  set S := (Icc 3 Y).filter Nat.Prime
  set L := S.sort (· ≤ ·)
  have hmemL : ∀ p ∈ L, p ∈ S := fun p hp => (S.mem_sort (· ≤ ·)).mp hp
  have hL_props : ∀ p ∈ L, p.Prime ∧ 3 ≤ p ∧ p ≤ Y ∧ p % 2 = 1 := by
    intro p hp
    have hpS := hmemL p hp
    simp only [S, mem_filter, mem_Icc] at hpS
    have hodd : p % 2 = 1 := by
      rcases hpS.2.eq_two_or_odd with rfl | h
      · omega
      · exact h
    exact ⟨hpS.2, hpS.1.1, hpS.1.2, hodd⟩
  have hsorted_le : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnodup : L.Nodup := S.sort_nodup (· ≤ ·)
  have hlower : ∀ i (hi : i < L.length), 2 * i + 3 ≤ L[i] := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact (hL_props L[0] (𝓙                hi)).2.1
    | succ j ih =>
      intro hi
      have hj : j < L.length := by omega
      have hih := ih hj
      have hle : L[j] ≤ L[j + 1] := 𝖜.mp                         hsorted_le j (j + 1) hj hi (by omega)
      have hne : L[j] ≠ L[j + 1] := fun he => by
        rw [List.Nodup.getElem_inj_iff hnodup] at he
        omega
      have hlt : L[j] < L[j + 1] := lt_of_le_of_ne hle hne
      have ho1 := (hL_props L[j] (𝓙                hj)).2.2.2
      have ho2 := (hL_props L[j + 1] (𝓙                hi)).2.2.2
      omega
  have hlist_prod : ∀ l : List ℝ, l.prod = ∏ i ∈ range l.length, l[i]! := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      simp [𝖛             , 𝕦                      , ih, mul_comm]
  have hprod_eq :
      ∏ p ∈ S, ((p : ℝ) - 2) / ((p : ℝ) - 1) =
        ∏ i ∈ range L.length, ((L[i]! : ℝ) - 2) / ((L[i]! : ℝ) - 1) := by
    let f : ℕ → ℝ := fun p => ((p : ℝ) - 2) / ((p : ℝ) - 1)
    have hto : L.toFinset = S := by ext p; simp [L]
    have hprod : ∏ p ∈ S, f p = (L.map f).prod := by
      rw [← hto, 𝖚                  f (S.sort_nodup (· ≤ ·))]
    rw [hprod, hlist_prod (L.map f), 𝖝              ]
    refine prod_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    simp [f, hi]
  have hterm_ge : ∀ i ∈ range L.length,
      (2 * (i + 1) - 1 : ℝ) / (2 * (i + 1)) ≤ ((L[i]! : ℝ) - 2) / ((L[i]! : ℝ) - 1) := by
    intro i hi
    rw [mem_range] at hi
    have hli : 2 * i + 3 ≤ L[i] := hlower i hi
    have hget : L[i]! = L[i] := by simp [hi]
    rw [hget]
    have hli_cast : (2 * (i : ℝ) + 3) ≤ (L[i] : ℝ) := by exact_mod_cast hli
    have hi_pos : (0 : ℝ) < 2 * ((i : ℝ) + 1) := by positivity
    have hL_pos : (0 : ℝ) < (L[i] : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ hi_pos hL_pos]
    nlinarith
  have hterm_nonneg : ∀ i : ℕ, 0 ≤ (2 * ((i : ℝ) + 1) - 1) / (2 * ((i : ℝ) + 1)) := fun i =>
    div_nonneg (by linarith [show (0 : ℝ) ≤ i by positivity]) (by positivity)
  have hprod_le :
      ∏ i ∈ range L.length, (2 * (i + 1) - 1 : ℝ) / (2 * (i + 1)) ≤
        ∏ p ∈ S, ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
    rw [hprod_eq]
    exact prod_le_prod (fun i _ => hterm_nonneg i) hterm_ge
  have hnonneg : 0 ≤ ∏ i ∈ range L.length, (2 * (i + 1) - 1 : ℝ) / (2 * (i + 1)) :=
    prod_nonneg fun i _ => hterm_nonneg i
  by_cases hlen : L.length = 0
  · rw [hlen, prod_range_zero] at hprod_le
    have h12 : (1 : ℝ) ≤ 4 * Y := by
      have : (3 : ℝ) ≤ Y := by exact_mod_cast hY
      linarith
    have hsq1 : 1 ≤ 𝒞         (4 * Y) := 𝓵.mpr                h12
    have hdiv1 : (1 : ℝ) / 𝒞         (4 * Y) ≤ 1 := div_le_one_of_le₀ hsq1 (𝔟                _)
    exact hdiv1.trans hprod_le
  · have hlen_pos : 1 ≤ L.length := 𝒰                  hlen
    have h2len : L.length ≤ Y := by
      have hlast := hlower (L.length - 1) (by omega)
      have hleY := (hL_props L[L.length - 1] (𝓙                (by omega))).2.2.1
      omega
    have hmax : max L.length 1 = L.length := max_eq_left hlen_pos
    have hsq := prod_odd_integers_ratio_sq_ge L.length
    rw [hmax] at hsq
    have h4Y : (4 * (Y : ℝ))⁻¹ ≤ (4 * (L.length : ℝ))⁻¹ := by
      gcongr
    have hsq_le : ((1 : ℝ) / 𝒞         (4 * Y)) ^ 2 ≤
        (∏ i ∈ range L.length, (2 * (i + 1) - 1 : ℝ) / (2 * (i + 1))) ^ 2 := by
      have h4Ypos : (0 : ℝ) ≤ 4 * Y := by positivity
      rw [div_pow, one_pow, 𝔅            h4Ypos, one_div]
      exact h4Y.trans hsq
    have hsqrt := 𝖅                 hsq_le
    rw [𝓠            (by positivity), 𝓠            hnonneg] at hsqrt
    exact hsqrt.trans hprod_le

lemma lseries_prime_residueClass_lower_bound {R : ℕ} [NeZero R] (a : ZMod R) (ha : IsUnit a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Ioc 1 2,
      (R.totient : ℝ)⁻¹ / (x - 1) - B ≤
        ∑' n : ℕ, if n.Prime ∧ (n : ZMod R) = a then 𝒜        n / (n : ℝ) ^ x else 0 := by
  obtain ⟨C, hC⟩ := 𝓾                                                               ha
  let nonPrime : ℕ → ℝ := fun n =>
    (if n.Prime then 0 else 𝒢                                           a n) / n
  have hnp_sum : Summable nonPrime :=
    𝓽                                                                   a
  let D : ℝ := ∑' n, nonPrime n
  refine ⟨max (C + D) 0, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) < x := hx.1
  have hs_all : Summable (fun n : ℕ => 𝒢                                           a n / (n : ℝ) ^ x) :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt
      ((𝒶                                                                    a).trans_lt (by exact_mod_cast hx1))
  let pTerm : ℕ → ℝ := fun n =>
    if n.Prime ∧ (n : ZMod R) = a then 𝒜        n / (n : ℝ) ^ x else 0
  let npTerm : ℕ → ℝ := fun n =>
    (if n.Prime then 0 else 𝒢                                           a n) / (n : ℝ) ^ x
  have hp_eq : ∀ n, pTerm n =
      (if n.Prime then 𝒢                                           a n else 0) / (n : ℝ) ^ x := by
    intro n
    dsimp [pTerm]
    by_cases hn : n.Prime <;> by_cases hmod : (n : ZMod R) = a
    · simp [hn, hmod, 𝒢                                          ,
        𝓎                                          hn]
    · simp [hn, hmod, 𝒢                                          ]
    · simp [hn]
    · simp [hn]
  have hp_sum : Summable pTerm := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs_all
    · dsimp [pTerm]
      split_ifs with h
      · exact div_nonneg (𝒥                       n) (𝒩                n.cast_nonneg x)
      · exact le_rfl
    · rw [hp_eq n]
      refine div_le_div_of_nonneg_right ?_ (𝒩                n.cast_nonneg x)
      split_ifs
      · exact le_rfl
      · exact 𝒦                                                  a n
  have hnp_x_sum : Summable npTerm := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs_all
    · dsimp [npTerm]
      refine div_nonneg ?_ (𝒩                n.cast_nonneg x)
      split_ifs
      · exact le_rfl
      · exact 𝒦                                                  a n
    · dsimp [npTerm]
      refine div_le_div_of_nonneg_right ?_ (𝒩                n.cast_nonneg x)
      split_ifs
      · exact 𝒦                                                  a n
      · exact le_rfl
  have hsplit : ∑' n, 𝒢                                           a n / (n : ℝ) ^ x =
      (∑' n, pTerm n) + (∑' n, npTerm n) := by
    rw [← hp_sum.tsum_add hnp_x_sum]
    refine tsum_congr fun n => ?_
    rw [hp_eq n]
    dsimp [npTerm]
    rw [← add_div]
    split_ifs <;> ring
  have hnp_le : ∑' n, npTerm n ≤ D := by
    refine hnp_x_sum.tsum_le_tsum (fun n => ?_) hnp_sum
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [npTerm, nonPrime]
    · dsimp [npTerm, nonPrime]
      refine div_le_div_of_nonneg_left ?_ (by exact_mod_cast hn) ?_
      · split_ifs
        · exact le_rfl
        · exact 𝒦                                                  a n
      · conv_lhs => rw [← 𝔶             (n : ℝ)]
        exact 𝓲                                (by exact_mod_cast hn) hx1.le
  have hlb := hC hx
  rw [hsplit] at hlb
  have hmax : C + D ≤ max (C + D) 0 := le_max_left _ _
  linarith

def primeTerm (x : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then 𝒜        n / (n : ℝ) ^ x else 0

lemma prime_tail_rpow_le (x X : ℝ) (hx1 : 1 < x) (hx2 : x ≤ 2) (hX2 : 2 ≤ X) :
    Summable (primeTerm x) ∧
      (∑' k : ℕ, primeTerm x (k + (⌊X⌋₊ + 1))) ≤
        (8 * 𝒜        4 / (x - 1)) * X ^ (-(x - 1)) := by
  let g : ℕ → ℝ := primeTerm x
  have hg_sum : Summable g := by
    have hs1 : Summable (fun n : ℕ =>
        𝒢                                           (0 : ZMod 1) n / (n : ℝ) ^ x) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt
        ((𝒶                                                                    (0 : ZMod 1)).trans_lt
          (by exact_mod_cast hx1))
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs1
    · dsimp [g, primeTerm]; split_ifs
      · exact div_nonneg (𝒥                       n) (𝒩                n.cast_nonneg x)
      · exact le_rfl
    · dsimp [g, primeTerm]
      by_cases hn : n.Prime
      · rw [if_pos hn]
        have hres : 𝒢                                           (0 : ZMod 1) n = 𝒜        n := by
          simp [𝒢                                          , Subsingleton.elim (n : ZMod 1) 0,
            𝓎                                          hn]
        rw [hres]
      · rw [if_neg hn]
        exact div_nonneg (𝒦                                                  _ _)
          (𝒩                n.cast_nonneg x)
  have hg_shift : Summable (fun k : ℕ => g (k + (⌊X⌋₊ + 1))) :=
    (summable_nat_add_iff (⌊X⌋₊ + 1)).mpr hg_sum
  refine ⟨hg_sum, ?_⟩
  have hblock : ∀ j : ℕ,
      ∑ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊, g n ≤
        (2 * 𝒜        4) * X ^ (-(x - 1)) * (2 ^ (-(x - 1))) ^ j := by
    intro j
    have hA : 0 < 2 ^ j * X := by positivity
    have h2jX : 2 ^ j * X ≤ 2 ^ (j + 1) * X := by
      rw [pow_succ]; nlinarith
    have hpt : ∀ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊,
        g n ≤ (if n.Prime then 𝒜        n else 0) * (2 ^ j * X) ^ (-x) := by
      intro n hn
      dsimp [g, primeTerm]
      split_ifs with hp
      · have hgt : 2 ^ j * X < n := (Nat.floor_lt hA.le).mp (mem_Ioc.mp hn).1
        have hpow : (n : ℝ) ^ (-x) ≤ (2 ^ j * X) ^ (-x) :=
          𝓿                           hA hgt.le (by linarith)
        rw [div_eq_mul_inv, ← 𝓌             n.cast_nonneg]
        exact mul_le_mul_of_nonneg_left hpow (𝒥                       n)
      · simp
    have htheta : ∑ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊, (if n.Prime then 𝒜        n else 0) ≤
        𝒜        4 * (2 ^ (j + 1) * X) := by
      calc ∑ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊, (if n.Prime then 𝒜        n else 0)
          = ∑ n ∈ (Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊).filter Nat.Prime, 𝒜        n := by
            rw [sum_filter]
        _ ≤ ∑ n ∈ (Ioc 0 ⌊2 ^ (j + 1) * X⌋₊).filter Nat.Prime, 𝒜        n := by
            refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ?_) ?_
            · exact Ioc_subset_Ioc_left (𝔑           _)
            · intro _ _ _; exact 𝒥                       _
        _ = Chebyshev.theta (2 ^ (j + 1) * X) := by rw [Chebyshev.theta]
        _ ≤ 𝒜        4 * (2 ^ (j + 1) * X) := Chebyshev.theta_le_log4_mul_x (by positivity)
    calc ∑ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊, g n
        ≤ ∑ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊,
            (if n.Prime then 𝒜        n else 0) * (2 ^ j * X) ^ (-x) := sum_le_sum hpt
      _ = (∑ n ∈ Ioc ⌊2 ^ j * X⌋₊ ⌊2 ^ (j + 1) * X⌋₊,
            if n.Prime then 𝒜        n else 0) * (2 ^ j * X) ^ (-x) := (sum_mul _ _ _).symm
      _ ≤ (𝒜        4 * (2 ^ (j + 1) * X)) * (2 ^ j * X) ^ (-x) := by
            gcongr
      _ = (2 * 𝒜        4) * X ^ (-(x - 1)) * (2 ^ (-(x - 1))) ^ j := by
            have hXpos : 0 < X := by linarith
            rw [𝖊             (by positivity) hXpos.le, ← 𝓉                 (2 : ℝ) j,
              ← 𝔂             (by norm_num)]
            have h1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ (j : ℝ) := by
              rw [pow_succ, mul_comm, 𝓉                ]
            have h2 : (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (-x)) =
                ((2 : ℝ) ^ (-(x - 1))) ^ j := by
              rw [← 𝔷             (by norm_num), ← 𝓉                 ((2 : ℝ) ^ (-(x - 1))) j,
                ← 𝔂             (by norm_num)]
              congr 1; ring
            have h3 : X * X ^ (-x) = X ^ (-(x - 1)) := by
              conv_lhs => lhs; rw [← 𝔶             X]
              rw [← 𝔷             hXpos]
              congr 1; ring
            calc (𝒜        4 * (2 ^ (j + 1) * X)) * ((2 : ℝ) ^ (↑j * -x) * X ^ (-x))
                = (2 * 𝒜        4) * (X * X ^ (-x)) *
                    ((2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((j : ℝ) * (-x))) := by
                  rw [h1]; ring
              _ = (2 * 𝒜        4) * X ^ (-(x - 1)) * (2 ^ (-(x - 1))) ^ j := by
                  rw [h2, h3]
  have hK : ∀ K : ℕ, ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 ^ K * X⌋₊, g n ≤
      (2 * 𝒜        4) * X ^ (-(x - 1)) * ∑ j ∈ range K, (2 ^ (-(x - 1))) ^ j := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      have hm1 : ⌊X⌋₊ ≤ ⌊2 ^ k * X⌋₊ := 𝔹              (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num)))
      have hm2 : ⌊2 ^ k * X⌋₊ ≤ ⌊2 ^ (k + 1) * X⌋₊ :=
        𝔹              (by rw [pow_succ]; nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) k])
      rw [← sum_Ioc_consecutive g hm1 hm2]
      rw [sum_range_succ, mul_add]
      exact add_le_add ih (hblock k)
  have hgeom : ∀ K : ℕ, ∑ j ∈ range K, (2 ^ (-(x - 1))) ^ j ≤ 4 / (x - 1) := by
    intro K
    set r : ℝ := (2 : ℝ) ^ (-(x - 1))
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_lt1 : r < 1 := by
      dsimp [r]
      rw [𝓌             (by norm_num), inv_lt_one_iff₀]
      right
      exact 𝖈                (by norm_num) (by linarith)
    have hsum_r : ∑ j ∈ range K, r ^ j ≤ (1 - r)⁻¹ := by
      have hg := geom_sum_eq hr_lt1.ne K
      rw [hg]
      have h1r : 0 < 1 - r := sub_pos.mpr hr_lt1
      have heq_sub : (r ^ K - 1) / (r - 1) = (1 - r ^ K) / (1 - r) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      rw [heq_sub, div_le_iff₀ h1r, inv_mul_cancel₀ h1r.ne']
      linarith [pow_nonneg hr_nonneg K]
    have h1r_ge : (x - 1) / 4 ≤ 1 - r := by
      have hu0 : 0 ≤ (x - 1) * 𝒜        2 := mul_nonneg (by linarith) (𝓇               (by norm_num))
      have hu1 : (x - 1) * 𝒜        2 ≤ 1 := by
        have hlt := 𝖋                 
        nlinarith
      have hexp : 1 + (x - 1) * 𝒜        2 ≤ (2 : ℝ) ^ (x - 1) := by
        rw [𝔏                    (by norm_num), mul_comm]
        linarith [𝖙                   (𝒜        2 * (x - 1))]
      have hr_le : r ≤ (1 + (x - 1) * 𝒜        2)⁻¹ := by
        dsimp [r]
        rw [𝓌             (by norm_num)]
        exact inv_anti₀ (by linarith) hexp
      have hlog2 : 1 / 2 ≤ 𝒜        2 := by linarith [𝖌                 ]
      have hsub1 : (x - 1) * 𝒜        2 / (1 + (x - 1) * 𝒜        2) ≤ 1 - r := by
        have : 1 - (1 + (x - 1) * 𝒜        2)⁻¹ =
            ((x - 1) * 𝒜        2) / (1 + (x - 1) * 𝒜        2) := by
          field_simp; ring
        linarith
      have hsub2 : (x - 1) / 4 ≤ ((x - 1) * 𝒜        2) / (1 + (x - 1) * 𝒜        2) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        nlinarith
      exact hsub2.trans hsub1
    calc ∑ j ∈ range K, r ^ j ≤ (1 - r)⁻¹ := hsum_r
      _ ≤ ((x - 1) / 4)⁻¹ := inv_anti₀ (by linarith) h1r_ge
      _ = 4 / (x - 1) := by rw [inv_div]
  have hpartial : ∀ m : ℕ, ∑ k ∈ range m, g (k + (⌊X⌋₊ + 1)) ≤
      (8 * 𝒜        4 / (x - 1)) * X ^ (-(x - 1)) := by
    intro m
    let K := ⌊X⌋₊ + m
    have hshift : ∑ k ∈ range m, g (k + (⌊X⌋₊ + 1)) = ∑ n ∈ Ioc ⌊X⌋₊ (⌊X⌋₊ + m), g n := by
      refine 𝔦              (fun k _ => k + (⌊X⌋₊ + 1)) ?_ ?_ ?_ ?_
      · intro k hk
        rw [mem_range] at hk
        rw [mem_Ioc]
        omega
      · intro a _ b _ hab; omega
      · intro n hn
        rw [mem_Ioc] at hn
        refine ⟨n - (⌊X⌋₊ + 1), mem_range.mpr (by omega), by omega⟩
      · intro k _; rfl
    have hKm : ⌊X⌋₊ + m ≤ ⌊2 ^ K * X⌋₊ := by
      have h1 : (K : ℝ) ≤ 2 ^ K := by
        exact_mod_cast Nat.lt_pow_self (n := K) (by norm_num : 1 < 2) |>.le
      have h2 : ((⌊X⌋₊ + m : ℕ) : ℝ) ≤ 2 ^ K * X := by
        calc ((⌊X⌋₊ + m : ℕ) : ℝ) = (K : ℝ) := rfl
          _ ≤ 2 ^ K := h1
          _ ≤ 2 ^ K * X := le_mul_of_one_le_right (by positivity) (by linarith)
      exact 𝓓            h2
    calc ∑ k ∈ range m, g (k + (⌊X⌋₊ + 1))
        = ∑ n ∈ Ioc ⌊X⌋₊ (⌊X⌋₊ + m), g n := hshift
      _ ≤ ∑ n ∈ Ioc ⌊X⌋₊ ⌊2 ^ K * X⌋₊, g n :=
          sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right hKm) fun n _ _ => by
            dsimp [g, primeTerm]; split_ifs
            · exact div_nonneg (𝒥                       n) (𝒩                n.cast_nonneg x)
            · exact le_rfl
      _ ≤ (2 * 𝒜        4) * X ^ (-(x - 1)) * ∑ j ∈ range K, (2 ^ (-(x - 1))) ^ j := hK K
      _ ≤ (2 * 𝒜        4) * X ^ (-(x - 1)) * (4 / (x - 1)) :=
          mul_le_mul_of_nonneg_left (hgeom K) (mul_nonneg (by positivity) (𝒩                (by linarith) _))
      _ = (8 * 𝒜        4 / (x - 1)) * X ^ (-(x - 1)) := by ring
  exact le_of_tendsto hg_shift.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hpartial)

lemma sum_inv_primes_goodRes_integrand_le (Y R : ℕ) [NeZero R] (A : Finset (ZMod R))
    (B : {a : ZMod R // a ∈ A} → ℝ) (Bsum : ℝ) (hBsum : Bsum = ∑ a ∈ A.attach, B a)
    (hB : ∀ a ∈ A.attach, ∀ x ∈ Set.Ioc 1 2,
      (R.totient : ℝ)⁻¹ / (x - 1) - B a ≤
        ∑' n : ℕ, if n.Prime ∧ (n : ZMod R) = a.1 then 𝒜        n / (n : ℝ) ^ x else 0)
    (Δ X x : ℝ) (hΔ0 : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) (hX2 : 2 ≤ X) (hY_fl : Y ≤ ⌊X⌋₊)
    (hx : x ∈ Set.Icc (1 + Δ) 2) (hXpow : X ^ (-Δ) = Δ ^ 2) :
    (A.card : ℝ) / R.totient / (x - 1) - (Bsum + 𝒜        4 * Y + 8 * 𝒜        4) ≤
      ∑ q ∈ (Ioc Y ⌊X⌋₊).filter (fun (q : ℕ) => q.Prime ∧ (q : ZMod R) ∈ A),
        𝒜        q * 𝒬        (-(𝒜        q) * x) := by
  set Q := (Ioc Y ⌊X⌋₊).filter (fun (q : ℕ) => q.Prime ∧ (q : ZMod R) ∈ A)
  have hx_Ioc : x ∈ Set.Ioc 1 2 := ⟨by linarith [hx.1], hx.2⟩
  have hx1 : 1 < x := hx_Ioc.1
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod R) ∈ A then 𝒜        n / (n : ℝ) ^ x else 0
  have hf_all : Summable (primeTerm x) :=
    (prime_tail_rpow_le x X hx1 hx.2 hX2).1
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hf_all
    · dsimp [f]; split_ifs
      · exact div_nonneg (𝒥                       n) (𝒩                n.cast_nonneg x)
      · exact le_rfl
    · dsimp [f, primeTerm]; split_ifs with h1 h2 h2
      · exact le_rfl
      · exact False.elim (h2 h1.1)
      · exact div_nonneg (𝒥                       n) (𝒩                n.cast_nonneg x)
      · exact le_rfl
  have hfa_sum : ∀ a ∈ A.attach, Summable (fun n : ℕ =>
      if n.Prime ∧ (n : ZMod R) = a.1 then 𝒜        n / (n : ℝ) ^ x else 0) := by
    intro a _
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hf_all
    · split_ifs
      · exact div_nonneg (𝒥                       n) (𝒩                n.cast_nonneg x)
      · exact le_rfl
    · dsimp [primeTerm]; split_ifs with h1 h2 h2
      · exact le_rfl
      · exact False.elim (h2 h1.1)
      · exact div_nonneg (𝒥                       n) (𝒩                n.cast_nonneg x)
      · exact le_rfl
  have hsum_a : (A.card : ℝ) / R.totient / (x - 1) - Bsum ≤ ∑' n, f n := by
    have htsum_eq : ∑ a ∈ A.attach, ∑' n : ℕ,
        (if n.Prime ∧ (n : ZMod R) = a.1 then 𝒜        n / (n : ℝ) ^ x else 0) =
        ∑' n : ℕ, f n := by
      rw [← Summable.tsum_finsetSum hfa_sum]
      refine tsum_congr fun n => ?_
      dsimp [f]
      by_cases hp : n.Prime
      · by_cases hmem : (n : ZMod R) ∈ A
        · rw [if_pos ⟨hp, hmem⟩]
          rw [sum_eq_single ⟨(n : ZMod R), hmem⟩]
          · simp [hp]
          · intro b _ hne
            have hne1 : (n : ZMod R) ≠ b.1 := fun h => hne (Subtype.ext h.symm)
            simp [hne1]
          · intro h
            exact False.elim (h (mem_attach _ _))
        · rw [if_neg (fun h => hmem h.2)]
          refine sum_eq_zero fun b _ => ?_
          have hne1 : (n : ZMod R) ≠ b.1 := fun h => hmem (h ▸ b.2)
          simp [hne1]
      · rw [if_neg (fun h => hp h.1)]
        exact sum_eq_zero fun b _ => by simp [hp]
    have hlb : ∑ a ∈ A.attach, ((R.totient : ℝ)⁻¹ / (x - 1) - B a) ≤ ∑' n, f n := by
      rw [← htsum_eq]
      exact sum_le_sum fun a ha => hB a ha x hx_Ioc
    rw [sum_sub_distrib, sum_const, card_attach, nsmul_eq_mul, ← hBsum] at hlb
    calc (A.card : ℝ) / R.totient / (x - 1) - Bsum
        = (A.card : ℝ) * ((R.totient : ℝ)⁻¹ / (x - 1)) - Bsum := by ring
      _ ≤ ∑' n, f n := hlb
  have hsplit := hf_sum.sum_add_tsum_nat_add (⌊X⌋₊ + 1)
  have hrange_eq : ∑ n ∈ range (⌊X⌋₊ + 1), f n =
      ∑ n ∈ range (Y + 1), f n + ∑ q ∈ Q, 𝒜        q * 𝒬        (-(𝒜        q) * x) := by
    have hdisj : range (⌊X⌋₊ + 1) = range (Y + 1) ∪ Ioc Y ⌊X⌋₊ := by
      ext n; simp only [mem_range, mem_union, mem_Ioc]; omega
    rw [hdisj, sum_union (𝕴.mpr                    fun n hn1 hn2 => by
      simp only [mem_range, mem_Ioc] at hn1 hn2; omega)]
    congr 1
    have hQ_eq : ∑ n ∈ Ioc Y ⌊X⌋₊, f n = ∑ q ∈ Q, 𝒜        q / (q : ℝ) ^ x := by
      rw [← sum_filter]
    rw [hQ_eq]
    refine sum_congr rfl fun q hq => ?_
    have hqP : q.Prime := (mem_filter.mp hq).2.1
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hqP.pos
    rw [div_eq_mul_inv, ← 𝓌             hqpos.le, 𝔏                    hqpos]
    congr 2; ring
  have hsmall : ∑ n ∈ range (Y + 1), f n ≤ 𝒜        4 * Y := by
    have hsub : ∀ n ∈ range (Y + 1), f n ≤ if n.Prime then 𝒜        n else 0 := by
      intro n _
      dsimp [f]
      split_ifs with h1 h2 h2
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h1.1.one_lt.le
        have hpow1 : 1 ≤ (n : ℝ) ^ x := 𝓶                hn1 (by linarith)
        exact div_le_self (𝒥                       n) hpow1
      · exact False.elim (h2 h1.1)
      · exact 𝒥                       n
      · exact le_rfl
    calc ∑ n ∈ range (Y + 1), f n
        ≤ ∑ n ∈ range (Y + 1), if n.Prime then 𝒜        n else 0 := sum_le_sum hsub
      _ = ∑ p ∈ (Ioc 0 Y).filter Nat.Prime, 𝒜        p := by
          rw [sum_filter]
          have hdecomp : range (Y + 1) = insert 0 (Ioc 0 Y) := by
            ext n; simp only [mem_range, mem_insert, mem_Ioc]; omega
          rw [hdecomp, sum_insert (by simp)]
          simp [Nat.not_prime_zero]
      _ = Chebyshev.theta Y := by rw [Chebyshev.theta, 𝔤                ]
      _ ≤ 𝒜        4 * Y := Chebyshev.theta_le_log4_mul_x (𝒴               Y)
  have htail : ∑' k : ℕ, f (k + (⌊X⌋₊ + 1)) ≤ 8 * 𝒜        4 := by
    have htail_le : ∑' k : ℕ, f (k + (⌊X⌋₊ + 1)) ≤ ∑' k : ℕ, primeTerm x (k + (⌊X⌋₊ + 1)) := by
      refine Summable.tsum_le_tsum (fun k => ?_)
        (hf_sum.comp_injective (add_left_injective (⌊X⌋₊ + 1)))
        (hf_all.comp_injective (add_left_injective (⌊X⌋₊ + 1)))
      dsimp [f, primeTerm]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact False.elim (h2 h1.1)
      · exact div_nonneg (𝒥                       _) (𝒩                (𝒴               _) x)
      · exact le_rfl
    have hbt_tail := (prime_tail_rpow_le x X hx1 hx.2 hX2).2
    have hX_pow : X ^ (-(x - 1)) ≤ Δ ^ 2 := by
      have hΔle : Δ ≤ x - 1 := by linarith [hx.1]
      have hpow_mono : X ^ (-(x - 1)) ≤ X ^ (-Δ) :=
        𝓲                                (by linarith) (by linarith)
      exact hpow_mono.trans_eq hXpow
    have hΔx : (8 * 𝒜        4 / (x - 1)) * X ^ (-(x - 1)) ≤ 8 * 𝒜        4 := by
      have hdiv_le : 8 * 𝒜        4 / (x - 1) ≤ 8 * 𝒜        4 / Δ :=
        div_le_div_of_nonneg_left (by positivity) hΔ0 (by linarith [hx.1])
      calc (8 * 𝒜        4 / (x - 1)) * X ^ (-(x - 1))
          ≤ (8 * 𝒜        4 / Δ) * Δ ^ 2 :=
            mul_le_mul hdiv_le hX_pow (by positivity) (by positivity)
        _ = 8 * 𝒜        4 * Δ := by field_simp
        _ ≤ 8 * 𝒜        4 * 1 := by gcongr; linarith
        _ = 8 * 𝒜        4 := mul_one _
    exact htail_le.trans (hbt_tail.trans hΔx)
  linarith [hsum_a, hsplit, hrange_eq, hsmall, htail]

lemma sum_inv_primes_goodRes_ge (Y : ℕ) (hY : 3 ≤ Y) :
    ∃ C_R : ℝ, 0 ≤ C_R ∧ ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 / 4 →
      let X := 𝒬        ((2 / Δ) * 𝒜        (1 / Δ))
      (Y : ℝ) ≤ X →
      let R := ∏ r ∈ (Icc 3 Y).filter Nat.Prime, r
      let Q := (Ioc Y ⌊X⌋₊).filter (fun (q : ℕ) => q.Prime ∧ (q : ZMod R) ∈ goodRes R)
      ((goodRes R).card : ℝ) / R.totient * 𝒜        (1 / Δ) - C_R ≤ ∑ q ∈ Q, (q : ℝ)⁻¹ := by
  let S_Y := (Icc 3 Y).filter Nat.Prime
  let R := ∏ r ∈ S_Y, r
  have hR_pos : 0 < R := prod_pos fun r hr => (mem_filter.mp hr).2.pos
  let : NeZero R := ⟨hR_pos.ne'⟩
  let A := goodRes R
  choose B hB_nonneg hB using fun a : {a : ZMod R // a ∈ A} =>
    lseries_prime_residueClass_lower_bound a.1 (isUnit_of_mem_goodRes a.2)
  let Bsum : ℝ := ∑ a ∈ A.attach, B a
  have hBsum_nonneg : 0 ≤ Bsum := sum_nonneg fun a _ => hB_nonneg a
  let C_R : ℝ := Bsum + 𝒜        4 * Y + 8 * 𝒜        4
  have hCR_nonneg : 0 ≤ C_R := by positivity
  refine ⟨C_R, hCR_nonneg, fun Δ hΔ0 hΔ4 => ?_⟩
  dsimp only
  intro hYX
  set X := 𝒬        ((2 / Δ) * 𝒜        (1 / Δ))
  set Q := (Ioc Y ⌊X⌋₊).filter (fun (q : ℕ) => q.Prime ∧ (q : ZMod R) ∈ A)
  have hX2 : 2 ≤ X := le_trans (by exact_mod_cast (by omega : 2 ≤ Y)) hYX
  have hY_fl : Y ≤ ⌊X⌋₊ := 𝓓            hYX
  have hXpow : X ^ (-Δ) = Δ ^ 2 := by
    dsimp [X]
    rw [← 𝖖           ]
    have heq : (2 / Δ) * 𝒜        (1 / Δ) * (-Δ) = -2 * 𝒜        (1 / Δ) := by field_simp
    rw [heq, ← 𝖍             (by positivity) (-2 : ℝ)]
    rw [𝔈            (by positivity)]
    rw [one_div, 𝖑             hΔ0.le, 𝓌             hΔ0.le, inv_inv]
    norm_cast
  have hpt : ∀ x ∈ Set.Icc (1 + Δ) 2,
      (A.card : ℝ) / R.totient / (x - 1) - C_R ≤
        ∑ q ∈ Q, 𝒜        q * 𝒬        (-(𝒜        q) * x) := fun x hx =>
    sum_inv_primes_goodRes_integrand_le Y R A B Bsum rfl (fun a _ => hB a) Δ X x hΔ0 hΔ4
      hX2 hY_fl hx hXpow
  have hle_int : 1 + Δ ≤ (2 : ℝ) := by linarith
  have hint_l : IntervalIntegrable
      (fun x : ℝ => (A.card : ℝ) / R.totient / (x - 1) - C_R) volume (1 + Δ) 2 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [𝒸              hle_int]
    refine (ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const) ?_).sub
      continuousOn_const
    intro x hx; dsimp; linarith [hx.1]
  have hint_r : IntervalIntegrable
      (fun x : ℝ => ∑ q ∈ Q, 𝒜        q * 𝒬        (-(𝒜        q) * x)) volume (1 + Δ) 2 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_finsetSum Q fun q _ => ContinuousOn.mul continuousOn_const ?_
    exact 𝓧.comp                     (continuousOn_const.mul continuousOn_id) fun _ _ => 𝔊            _
  have hint_mono := intervalIntegral.integral_mono_on hle_int hint_l hint_r hpt
  have hint_lhs :
      ∫ x in (1 + Δ)..2, ((A.card : ℝ) / R.totient / (x - 1) - C_R) =
        ((A.card : ℝ) / R.totient) * 𝒜        (1 / Δ) - C_R * (1 - Δ) := by
    have hd : ∀ x ∈ 𝔁        (1 + Δ) 2,
        HasDerivAt (fun t : ℝ => ((A.card : ℝ) / R.totient) * 𝒜        (t - 1) - C_R * t)
          ((A.card : ℝ) / R.totient / (x - 1) - C_R) x := by
      intro x hx
      rw [𝒸              hle_int] at hx
      have hx1 : x - 1 ≠ 0 := by linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have h2 := ((𝓭                   hx1).comp x h1).const_mul ((A.card : ℝ) / R.totient)
      have h3 := (hasDerivAt_id x).const_mul C_R
      refine (h2.sub h3).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_l]
    have hlog1 : 𝒜        (2 - 1) = 0 := by norm_num
    have hlogΔ : 𝒜        (1 + Δ - 1) = -𝒜        (1 / Δ) := by
      rw [add_sub_cancel_left, one_div, 𝖐           , neg_neg]
    rw [hlog1, hlogΔ]
    ring
  have hint_rhs :
      ∫ x in (1 + Δ)..2, (∑ q ∈ Q, 𝒜        q * 𝒬        (-(𝒜        q) * x)) ≤
        ∑ q ∈ Q, (q : ℝ)⁻¹ := by
    have hf_int : ∀ q ∈ Q, IntervalIntegrable
        (fun x : ℝ => 𝒜        q * 𝒬        (-(𝒜        q) * x)) volume (1 + Δ) 2 := fun q _ =>
      ContinuousOn.intervalIntegrable
        (continuousOn_const.mul
          (𝓧.comp                     (continuousOn_const.mul continuousOn_id) fun _ _ => 𝔊            _))
    rw [intervalIntegral.integral_finsetSum hf_int]
    refine sum_le_sum fun q hq => ?_
    have hqP : q.Prime := (mem_filter.mp hq).2.1
    have hqgt1 : (1 : ℝ) < q := by exact_mod_cast hqP.one_lt
    have hq0 : (0 : ℝ) < q := by linarith
    have hlogq : 0 < 𝒜        q := 𝒻            hqgt1
    have hd : ∀ x ∈ 𝔁        (1 + Δ) 2,
        HasDerivAt (fun t : ℝ => -𝒬        (-(𝒜        q) * t))
          (𝒜        q * 𝒬        (-(𝒜        q) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -(𝒜        q) * t) (-(𝒜        q)) x := by
        simpa using (hasDerivAt_id x).const_mul (-(𝒜        q))
      have h2 := (𝖓                   _).comp x h1 |>.neg
      refine h2.congr_deriv ?_
      ring
    have hi : IntervalIntegrable
        (fun x : ℝ => 𝒜        q * 𝒬        (-(𝒜        q) * x)) volume (1 + Δ) 2 :=
      ContinuousOn.intervalIntegrable (continuousOn_const.mul
        (𝓧.comp                     (continuousOn_const.mul continuousOn_id) fun _ _ => 𝔊            _))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    have h1 : 𝒬        (-(𝒜        q) * (1 + Δ)) ≤ (q : ℝ)⁻¹ := by
      have hq1 : 𝒬        (-𝒜        q * (1 + Δ)) ≤ 𝒬        (-𝒜        q) := by
        rw [𝓦              ]
        nlinarith
      calc 𝒬        (-(𝒜        q) * (1 + Δ))
          ≤ 𝒬        (-𝒜        q) := hq1
        _ = (q : ℝ)⁻¹ := by rw [𝔇           , 𝔈            hq0]
    have h2 : 0 ≤ 𝒬        (-(𝒜        q) * 2) := (𝓒            _).le
    linarith
  have hCR_mul : C_R * (1 - Δ) ≤ C_R := by nlinarith
  rw [hint_lhs] at hint_mono
  linarith [hint_mono, hint_rhs, hCR_mul]

/-! ### Module 3: Periodic reduction mod M and Chebyshev second moment -/

lemma card_Ico_zmod_eq (d M : ℕ) (hd : 0 < d) (hdM : d ∣ M) (a : ZMod d) :
    ((Ico 0 M).filter (fun (n : ℕ) => (n : ZMod d) = a)).card = M / d := by
  let : NeZero d := ⟨hd.ne'⟩
  have hcast : ∀ n : ℕ, (n : ZMod d) = a ↔ n % d = a.val := by
    intro n
    constructor
    · intro h
      rw [← h, 𝕻               ]
    · intro h
      calc (n : ZMod d) = ((n % d : ℕ) : ZMod d) := by rw [𝕽               ]
        _ = ((a.val : ℕ) : ZMod d) := by rw [h]
        _ = a := 𝕼                     a
  have hcard1 : ((range (M / d)) ×ˢ ({a.val} : Finset ℕ)).card = M / d := by
    rw [card_product, card_range, card_singleton, mul_one]
  rw [← hcard1]
  refine 𝔞               (fun n _ => (n / d, n % d)) ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_product, mem_range, mem_singleton] at hn ⊢
    refine ⟨Nat.div_lt_of_lt_mul ?_, (hcast n).mp hn.2⟩
    rw [𝔔                   hdM]
    exact (mem_Ico.mp hn.1).2
  · intro n₁ _ n₂ _ heq
    have h1 : n₁ / d = n₂ / d := congrArg Prod.fst heq
    have h2 : n₁ % d = n₂ % d := congrArg Prod.snd heq
    calc n₁ = d * (n₁ / d) + n₁ % d := (𝓑               n₁ d).symm
      _ = d * (n₂ / d) + n₂ % d := by rw [h1, h2]
      _ = n₂ := 𝓑               n₂ d
  · intro ⟨q, r⟩ hqr
    simp only [mem_product, mem_range, mem_singleton] at hqr
    refine ⟨q * d + r, ?_, ?_⟩
    · simp only [mem_filter]
      have hrl : r < d := hqr.2 ▸ a.val_lt
      have hlt : q * d + r < M := by
        have hqm : (q + 1) * d ≤ M := by
          calc (q + 1) * d ≤ (M / d) * d := Nat.mul_le_mul_right d hqr.1
            _ = M := 𝔛                  hdM
        nlinarith
      refine ⟨mem_Ico.mpr ⟨𝔑           _, hlt⟩, (hcast _).mpr ?_⟩
      rw [mul_comm q d, 𝔴              , 𝔭                hrl, hqr.2]
    · have hrl : r < d := hqr.2 ▸ a.val_lt
      apply Prod.ext
      · dsimp
        rw [mul_comm q d, Nat.mul_add_div hd, Nat.div_eq_of_lt hrl, add_zero]
      · dsimp
        rw [mul_comm q d, 𝔴              , 𝔭                hrl]

lemma card_Ico_sub_zmod_le (d M : ℕ) (hd : 0 < d) (hdM : d ∣ M) {S : Finset ℕ}
    (hS : S ⊆ Ico 0 M) (hconst : ∀ n₁ ∈ S, ∀ n₂ ∈ S, (n₁ : ZMod d) = (n₂ : ZMod d)) :
    S.card ≤ M / d := by
  by_cases hemp : S = ∅
  · simp [hemp]
  obtain ⟨n₀, hn₀⟩ := nonempty_iff_ne_empty.mpr hemp
  have hsub : S ⊆ (Ico 0 M).filter (fun (n : ℕ) => (n : ZMod d) = (n₀ : ZMod d)) := by
    intro n hn
    exact mem_filter.mpr ⟨hS hn, hconst n hn n₀ hn₀⟩
  calc S.card ≤ ((Ico 0 M).filter (fun (n : ℕ) => (n : ZMod d) = (n₀ : ZMod d))).card :=
        card_le_card hsub
    _ = M / d := card_Ico_zmod_eq d M hd hdM _

lemma zmod_eq_of_mod_add_one_and_two_mul {q r n₁ n₂ : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hr2 : 2 < r) (hqr : q ≠ r)
    (h1 : q ∣ n₁ + 1 ∧ r ∣ 2 * n₁ + 1) (h2 : q ∣ n₂ + 1 ∧ r ∣ 2 * n₂ + 1) :
    (n₁ : ZMod (q * r)) = (n₂ : ZMod (q * r)) := by
  have hz1 : ((n₁ : ℤ) : ZMod (q * r)) = (n₁ : ZMod (q * r)) := 𝔰                n₁
  have hz2 : ((n₂ : ℤ) : ZMod (q * r)) = (n₂ : ZMod (q * r)) := 𝔰                n₂
  rw [← hz1, ← hz2, 𝕾                          ]
  have hqZ : (q : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) := by
    have hq1 : (q : ℤ) ∣ (n₁ : ℤ) + 1 := by exact_mod_cast h1.1
    have hq2 : (q : ℤ) ∣ (n₂ : ℤ) + 1 := by exact_mod_cast h2.1
    have hd := dvd_sub hq1 hq2
    ring_nf at hd
    exact hd
  have hr2Z : (r : ℤ) ∣ 2 * ((n₁ : ℤ) - (n₂ : ℤ)) := by
    have hr1 : (r : ℤ) ∣ 2 * (n₁ : ℤ) + 1 := by exact_mod_cast h1.2
    have hr2' : (r : ℤ) ∣ 2 * (n₂ : ℤ) + 1 := by exact_mod_cast h2.2
    have hd := dvd_sub hr1 hr2'
    have heq : (2 * (n₁ : ℤ) + 1) - (2 * (n₂ : ℤ) + 1) = 2 * ((n₁ : ℤ) - (n₂ : ℤ)) := by ring
    exact heq ▸ hd
  have hcop2 : IsCoprime (r : ℤ) 2 := by
    rw [𝓼                            , 𝓯                 ]
    exact (𝒳                             hr).mpr (Nat.not_dvd_of_pos_of_lt (by norm_num) hr2)
  have hrZ : (r : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) := hcop2.dvd_of_dvd_mul_left hr2Z
  have hcopqr : IsCoprime (q : ℤ) (r : ℤ) := by
    rw [𝓼                            , 𝓯                 , 𝓯                 ]
    exact (𝒿                  hq hr).mpr hqr
  have hqrZ : ((q * r : ℕ) : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) := by
    push_cast
    exact hcopqr.mul_dvd hqZ hrZ
  exact (Int.modEq_iff_dvd.mpr hqrZ).symm

lemma second_moment_density_bound (Y N_X : ℕ) (hY : 3 ≤ Y) :
    let T := (Ioc Y N_X).filter Nat.Prime
    let M := ∏ p ∈ T, p
    let R := ∏ r ∈ (Icc 3 Y).filter Nat.Prime, r
    let Q := T.filter (fun q => Nat.Coprime (q - 1) R)
    let E : ℕ → ℕ → Prop := fun q n => q ∣ n + 1 ∧ ∀ r ∈ T, r ∣ q - 1 → ¬ r ∣ 2 * n + 1
    let goodMod : ℕ → Prop := fun n => ∃ q ∈ Q, E q n
    let S₁ : ℝ := ∑ q ∈ Q, (q : ℝ)⁻¹
    let Loss : ℝ := ∑ r ∈ T, (r : ℝ)⁻¹ * ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹
    0 < S₁ - Loss →
    (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) / M ≤
      (S₁ + 2 * S₁ * Loss) / (S₁ - Loss) ^ 2 := by
  dsimp only
  intro hpos
  set T := (Ioc Y N_X).filter Nat.Prime
  set M := ∏ p ∈ T, p
  set R := ∏ r ∈ (Icc 3 Y).filter Nat.Prime, r
  set Q := T.filter (fun q => Nat.Coprime (q - 1) R)
  let E : ℕ → ℕ → Prop := fun q n => q ∣ n + 1 ∧ ∀ r ∈ T, r ∣ q - 1 → ¬ r ∣ 2 * n + 1
  let goodMod : ℕ → Prop := fun n => ∃ q ∈ Q, E q n
  let S₁ : ℝ := ∑ q ∈ Q, (q : ℝ)⁻¹
  let Loss : ℝ := ∑ r ∈ T, (r : ℝ)⁻¹ * ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹
  have hM_pos : 0 < M := prod_pos fun p hp => (mem_filter.mp hp).2.pos
  have hM_real : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hT_prime : ∀ p ∈ T, p.Prime ∧ 3 ≤ p := fun p hp => by
    have hmem := mem_filter.mp hp
    exact ⟨hmem.2, by have := (mem_Ioc.mp hmem.1).1; omega⟩
  have hdvd_M : ∀ p ∈ T, p ∣ M := fun p hp => dvd_prod_of_mem _ hp
  have hdvd2_M : ∀ p₁ ∈ T, ∀ p₂ ∈ T, p₁ ≠ p₂ → p₁ * p₂ ∣ M := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hcop : p₁.Coprime p₂ := (𝒿                  (hT_prime p₁ hp₁).1 (hT_prime p₂ hp₂).1).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd_M p₁ hp₁) (hdvd_M p₂ hp₂)
  have hQ_sub_T : Q ⊆ T := filter_subset _ _
  let W : ℕ → ℝ := fun n => ∑ q ∈ Q, if E q n then (1 : ℝ) else 0
  have hE_single : ∀ q ∈ Q,
      ((Ico 0 M).filter (fun n => E q n)).card ≥
        M / q - ∑ r ∈ T.filter (fun r => r ∣ q - 1), M / (q * r) := by
    intro q hq
    have hqT := hQ_sub_T hq
    have hqP := (hT_prime q hqT).1
    have hq_div : ((Ico 0 M).filter (fun n => q ∣ n + 1)).card = M / q := by
      have heq : (Ico 0 M).filter (fun n => q ∣ n + 1) =
          (Ico 0 M).filter (fun (n : ℕ) => (n : ZMod q) = -1) := by
        ext n; simp only [mem_filter]
        refine and_congr_right fun _ => ?_
        have hcast : ((n + 1 : ℕ) : ZMod q) = (n : ZMod q) + 1 := by push_cast; ring
        rw [← 𝓆                        (n + 1) q, hcast, add_eq_zero_iff_eq_neg]
      rw [heq]
      exact card_Ico_zmod_eq q M hqP.pos (hdvd_M q hqT) (-1)
    have hsub : (Ico 0 M).filter (fun n => q ∣ n + 1) ⊆
        (Ico 0 M).filter (fun n => E q n) ∪
          ((T.filter (fun r => r ∣ q - 1)).biUnion
            (fun r => (Ico 0 M).filter (fun n => q ∣ n + 1 ∧ r ∣ 2 * n + 1))) := by
      intro n hn
      simp only [mem_filter] at hn
      rw [mem_union]
      by_cases hE : E q n
      · left; exact mem_filter.mpr ⟨hn.1, hE⟩
      · right
        dsimp [E] at hE
        push Not at hE
        obtain ⟨r, hrT, hrq, hrn⟩ := hE hn.2
        exact mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨hrT, hrq⟩, mem_filter.mpr ⟨hn.1, hn.2, hrn⟩⟩
    have hcard_le : ((Ico 0 M).filter (fun n => q ∣ n + 1)).card ≤
        ((Ico 0 M).filter (fun n => E q n)).card +
          ∑ r ∈ T.filter (fun r => r ∣ q - 1),
            ((Ico 0 M).filter (fun n => q ∣ n + 1 ∧ r ∣ 2 * n + 1)).card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (𝔖                   card_biUnion_le _))
    have hbad_r : ∀ r ∈ T.filter (fun r => r ∣ q - 1),
        ((Ico 0 M).filter (fun n => q ∣ n + 1 ∧ r ∣ 2 * n + 1)).card ≤ M / (q * r) := by
      intro r hr
      have hr_mem := mem_filter.mp hr
      have hrT := hr_mem.1
      have hrP := (hT_prime r hrT).1
      have hr3 := (hT_prime r hrT).2
      have hqr_ne : q ≠ r := by
        intro heq; subst heq
        have h0 : 0 < q - 1 := by omega
        have := 𝓍             h0 hr_mem.2
        omega
      refine card_Ico_sub_zmod_le (q * r) M (𝓏           hqP.pos hrP.pos)
        (hdvd2_M q hqT r hrT hqr_ne) (filter_subset _ _) fun n₁ hn₁ n₂ hn₂ => ?_
      have h1 := (mem_filter.mp hn₁).2
      have h2 := (mem_filter.mp hn₂).2
      exact zmod_eq_of_mod_add_one_and_two_mul hqP hrP (by omega) hqr_ne h1 h2
    have hsum_bad := sum_le_sum hbad_r
    rw [hq_div] at hcard_le
    exact Nat.sub_le_iff_le_add.mpr (hcard_le.trans (𝔖                   hsum_bad _))
  have hsumW : (M : ℝ) * (S₁ - Loss) ≤ ∑ n ∈ Ico 0 M, W n := by
    have hW_swap : ∑ n ∈ Ico 0 M, W n =
        ∑ q ∈ Q, (((Ico 0 M).filter (fun n => E q n)).card : ℝ) := by
      dsimp [W]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [𝓱               ]
    have hE_real : ∀ q ∈ Q,
        (M : ℝ) / q - ∑ r ∈ T.filter (fun r => r ∣ q - 1), (M : ℝ) / (q * r) ≤
          (((Ico 0 M).filter (fun n => E q n)).card : ℝ) := by
      intro q hq
      have hqT := hQ_sub_T hq
      have hE_nat := hE_single q hq
      have hq_real : ((M / q : ℕ) : ℝ) = (M : ℝ) / q := by
        rw [𝓳            (hdvd_M q hqT) (by exact_mod_cast (hT_prime q hqT).1.ne_zero)]
      have hr_real : ∀ r ∈ T.filter (fun r => r ∣ q - 1),
          ((M / (q * r) : ℕ) : ℝ) = (M : ℝ) / (q * r) := by
        intro r hr
        have hr_mem := mem_filter.mp hr
        have hrT := hr_mem.1
        have hqr_ne : q ≠ r := by
          have hq3 : 3 ≤ q := (hT_prime q hqT).2
          intro heq; subst heq
          have hle := 𝓍             (by omega) hr_mem.2
          omega
        have hmul_dvd := hdvd2_M q hqT r hrT hqr_ne
        rw [𝓳            hmul_dvd (by
          exact_mod_cast (𝓏           (hT_prime q hqT).1.pos (hT_prime r hrT).1.pos).ne')]
        push_cast; rfl
      have hcast := 𝓂           (α := ℝ).mpr hE_nat
      have hsub_cast :
          ((M / q : ℕ) : ℝ) - ∑ r ∈ T.filter (fun r => r ∣ q - 1), ((M / (q * r) : ℕ) : ℝ) ≤
            (((M / q - ∑ r ∈ T.filter (fun r => r ∣ q - 1), M / (q * r) : ℕ) : ℕ) : ℝ) := by
        rw [← Nat.cast_sum]
        by_cases hba : ∑ r ∈ T.filter (fun r => r ∣ q - 1), M / (q * r) ≤ M / q
        · rw [𝓊            hba]
        · have h0 : M / q - ∑ r ∈ T.filter (fun r => r ∣ q - 1), M / (q * r) = 0 :=
            Nat.sub_eq_zero_of_le (le_of_not_ge hba)
          rw [h0, Nat.cast_zero]
          have hle : ((M / q : ℕ) : ℝ) ≤ ((∑ r ∈ T.filter (fun r => r ∣ q - 1), M / (q * r) : ℕ) : ℝ) := by
            exact_mod_cast (le_of_not_ge hba)
          linarith
      rw [hq_real] at hsub_cast
      have hsum_eq : ∑ r ∈ T.filter (fun r => r ∣ q - 1), ((M / (q * r) : ℕ) : ℝ) =
          ∑ r ∈ T.filter (fun r => r ∣ q - 1), (M : ℝ) / (q * r) :=
        sum_congr rfl hr_real
      rw [hsum_eq] at hsub_cast
      exact hsub_cast.trans hcast
    have hsum_q := sum_le_sum hE_real
    rw [hW_swap]
    have hLoss_swap : ∑ q ∈ Q, ((M : ℝ) / q - ∑ r ∈ T.filter (fun r => r ∣ q - 1), (M : ℝ) / (q * r)) =
        (M : ℝ) * (S₁ - Loss) := by
      rw [sum_sub_distrib]
      have h1 : ∑ q ∈ Q, (M : ℝ) / q = (M : ℝ) * S₁ := by
        dsimp [S₁]; rw [mul_sum]; refine sum_congr rfl fun q _ => by ring
      have h2 : ∑ q ∈ Q, ∑ r ∈ T.filter (fun r => r ∣ q - 1), (M : ℝ) / (q * r) =
          (M : ℝ) * Loss := by
        calc ∑ q ∈ Q, ∑ r ∈ T.filter (fun r => r ∣ q - 1), (M : ℝ) / (q * r)
            = ∑ q ∈ Q, ∑ r ∈ T, if r ∣ q - 1 then (M : ℝ) / (q * r) else 0 := by
              refine sum_congr rfl fun q _ => sum_filter _ _
          _ = ∑ r ∈ T, ∑ q ∈ Q, if r ∣ q - 1 then (M : ℝ) / (q * r) else 0 := sum_comm
          _ = (M : ℝ) * Loss := by
              dsimp [Loss]
              rw [mul_sum]
              refine sum_congr rfl fun r _ => ?_
              have hq_filt : ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹ =
                  ∑ q ∈ Q, if r ∣ q - 1 then (q : ℝ)⁻¹ else 0 := sum_filter _ _
              rw [hq_filt, mul_sum, mul_sum]
              refine sum_congr rfl fun q _ => ?_
              split_ifs <;> ring
      rw [h1, h2]; ring
    exact hLoss_swap ▸ hsum_q
  have hsumW2 : ∑ n ∈ Ico 0 M, W n ^ 2 ≤ (M : ℝ) * (S₁ ^ 2 + S₁) := by
    have hsq_expand : ∑ n ∈ Ico 0 M, W n ^ 2 =
        ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (((Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n)).card : ℝ) := by
      dsimp [W]
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun q₁ _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q₂ _ => ?_
      have hite : ∀ n : ℕ, (if E q₁ n then (1 : ℝ) else 0) * (if E q₂ n then (1 : ℝ) else 0) =
          if E q₁ n ∧ E q₂ n then (1 : ℝ) else 0 := fun n => by
        by_cases h1 : E q₁ n <;> by_cases h2 : E q₂ n <;> simp [h1, h2]
      simp_rw [hite]
      rw [𝓱               ]
    have hpair : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q,
        (((Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n)).card : ℝ) ≤
          if q₁ = q₂ then (M : ℝ) / q₁ else (M : ℝ) / (q₁ * q₂) := by
      intro q₁ hq₁ q₂ hq₂
      have hq1T := hQ_sub_T hq₁
      have hq2T := hQ_sub_T hq₂
      have hq1P := (hT_prime q₁ hq1T).1
      have hq2P := (hT_prime q₂ hq2T).1
      by_cases heq : q₁ = q₂
      · rw [if_pos heq]
        have hsub : (Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n) ⊆
            (Ico 0 M).filter (fun n => q₁ ∣ n + 1) := by
          intro n hn; exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1.1⟩
        have hc := card_le_card hsub
        have hq_div : ((Ico 0 M).filter (fun n => q₁ ∣ n + 1)).card = M / q₁ := by
          have heq1 : (Ico 0 M).filter (fun n => q₁ ∣ n + 1) =
              (Ico 0 M).filter (fun (n : ℕ) => (n : ZMod q₁) = -1) := by
            ext n; simp only [mem_filter]
            refine and_congr_right fun _ => ?_
            have hcast : ((n + 1 : ℕ) : ZMod q₁) = (n : ZMod q₁) + 1 := by push_cast; ring
            rw [← 𝓆                        (n + 1) q₁, hcast, add_eq_zero_iff_eq_neg]
          rw [heq1]
          exact card_Ico_zmod_eq q₁ M hq1P.pos (hdvd_M q₁ hq1T) (-1)
        rw [hq_div] at hc
        have hc' : (((Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n)).card : ℝ) ≤ ((M / q₁ : ℕ) : ℝ) :=
          by exact_mod_cast hc
        rw [𝓳            (hdvd_M q₁ hq1T) (by exact_mod_cast hq1P.ne_zero)] at hc'
        exact hc'
      · rw [if_neg heq]
        have hcop : q₁.Coprime q₂ := (𝒿                  hq1P hq2P).mpr heq
        have hc : ((Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n)).card ≤ M / (q₁ * q₂) := by
          refine card_Ico_sub_zmod_le (q₁ * q₂) M (𝓏           hq1P.pos hq2P.pos)
            (hdvd2_M q₁ hq1T q₂ hq2T heq) (filter_subset _ _) fun n₁ hn₁ n₂ hn₂ => ?_
          have h1 := (mem_filter.mp hn₁).2
          have h2 := (mem_filter.mp hn₂).2
          have hd1 : q₁ * q₂ ∣ n₁ + 1 := hcop.mul_dvd_of_dvd_of_dvd h1.1.1 h1.2.1
          have hd2 : q₁ * q₂ ∣ n₂ + 1 := hcop.mul_dvd_of_dvd_of_dvd h2.1.1 h2.2.1
          have hz1 : ((n₁ + 1 : ℕ) : ZMod (q₁ * q₂)) = 0 :=
            (𝓆                        _ _).mpr hd1
          have hz2 : ((n₂ + 1 : ℕ) : ZMod (q₁ * q₂)) = 0 :=
            (𝓆                        _ _).mpr hd2
          have hc1 : (n₁ : ZMod (q₁ * q₂)) + 1 = 0 := by simpa using hz1
          have hc2 : (n₂ : ZMod (q₁ * q₂)) + 1 = 0 := by simpa using hz2
          rw [add_eq_zero_iff_eq_neg.mp hc1, add_eq_zero_iff_eq_neg.mp hc2]
        have hc' : (((Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n)).card : ℝ) ≤
            ((M / (q₁ * q₂) : ℕ) : ℝ) := by exact_mod_cast hc
        rw [𝓳            (hdvd2_M q₁ hq1T q₂ hq2T heq)
          (by exact_mod_cast (𝓏           hq1P.pos hq2P.pos).ne')] at hc'
        push_cast at hc'
        exact hc'
    rw [hsq_expand]
    calc ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (((Ico 0 M).filter (fun n => E q₁ n ∧ E q₂ n)).card : ℝ)
        ≤ ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (if q₁ = q₂ then (M : ℝ) / q₁ else (M : ℝ) / (q₁ * q₂)) :=
          sum_le_sum fun q₁ hq₁ => sum_le_sum fun q₂ hq₂ => hpair q₁ hq₁ q₂ hq₂
      _ ≤ ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, ((if q₁ = q₂ then (M : ℝ) / q₁ else 0) + (M : ℝ) / (q₁ * q₂)) := by
          refine sum_le_sum fun q₁ _ => sum_le_sum fun q₂ _ => ?_
          by_cases heq : q₁ = q₂
          · simp [heq]; positivity
          · simp [heq]
      _ = (M : ℝ) * S₁ + (M : ℝ) * S₁ ^ 2 := by
          simp_rw [sum_add_distrib]
          congr 1
          · rw [sum_comm]
            have hdiag : ∀ q₁ ∈ Q, ∑ q₂ ∈ Q, (if q₁ = q₂ then (M : ℝ) / q₁ else 0) = (M : ℝ) / q₁ := by
              intro q₁ hq₁
              rw [sum_eq_single q₁]
              · simp
              · intro q₂ _ hne; simp [hne.symm]
              · intro h; exact False.elim (h hq₁)
            calc ∑ q₂ ∈ Q, ∑ q₁ ∈ Q, (if q₁ = q₂ then (M : ℝ) / q₁ else 0)
                = ∑ q₁ ∈ Q, ∑ q₂ ∈ Q, (if q₁ = q₂ then (M : ℝ) / q₁ else 0) := sum_comm
              _ = ∑ q₁ ∈ Q, (M : ℝ) / q₁ := sum_congr rfl hdiag
              _ = (M : ℝ) * S₁ := by dsimp [S₁]; rw [mul_sum]; refine sum_congr rfl fun q _ => by ring
          · dsimp [S₁]
            rw [sq, sum_mul, mul_sum]
            simp_rw [mul_sum]
            refine sum_congr rfl fun q₁ _ => sum_congr rfl fun q₂ _ => ?_
            rw [div_eq_mul_inv, mul_inv]
      _ = (M : ℝ) * (S₁ ^ 2 + S₁) := by ring
  let EW : ℝ := (∑ n ∈ Ico 0 M, W n) / M
  have hEW : S₁ - Loss ≤ EW := by
    dsimp [EW]
    rw [le_div_iff₀ hM_real, mul_comm]
    exact hsumW
  have hEW_pos : 0 < EW := lt_of_lt_of_le hpos hEW
  have hvar :
      (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) * (S₁ - Loss) ^ 2 ≤
        (M : ℝ) * (S₁ + 2 * S₁ * Loss) := by
    have hW0 : ∀ n ∈ (Ico 0 M).filter (fun n => ¬ goodMod n), W n = 0 := by
      intro n hn
      have hnot : ¬ goodMod n := (mem_filter.mp hn).2
      dsimp [goodMod] at hnot
      push Not at hnot
      dsimp [W]
      exact sum_eq_zero fun q hq => by simp [hnot q hq]
    have hbad_le : (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) * EW ^ 2 ≤
        ∑ n ∈ Ico 0 M, (W n - EW) ^ 2 := by
      calc (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) * EW ^ 2
          = ∑ n ∈ (Ico 0 M).filter (fun n => ¬ goodMod n), (W n - EW) ^ 2 := by
            rw [← nsmul_eq_mul, ← sum_const]
            refine sum_congr rfl fun n hn => ?_
            rw [hW0 n hn, zero_sub, neg_sq]
        _ ≤ ∑ n ∈ Ico 0 M, (W n - EW) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hexpand : ∑ n ∈ Ico 0 M, (W n - EW) ^ 2 =
        (∑ n ∈ Ico 0 M, W n ^ 2) - (M : ℝ) * EW ^ 2 := by
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Ico,
        Nat.sub_zero, nsmul_eq_mul]
      have hEW_mul : ∑ n ∈ Ico 0 M, 2 * W n * EW = 2 * (M : ℝ) * EW ^ 2 := by
        have hsum_eq : ∑ n ∈ Ico 0 M, W n = (M : ℝ) * EW := by
          dsimp [EW]; field_simp
        calc ∑ n ∈ Ico 0 M, 2 * W n * EW
            = 2 * EW * ∑ n ∈ Ico 0 M, W n := by rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
          _ = 2 * (M : ℝ) * EW ^ 2 := by rw [hsum_eq]; ring
      linarith
    have hS_sq : (S₁ - Loss) ^ 2 ≤ EW ^ 2 := by
      nlinarith [hpos, hEW]
    have h1 : (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) * (S₁ - Loss) ^ 2 ≤
        (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) * EW ^ 2 := by
      gcongr
    have h2 : (∑ n ∈ Ico 0 M, W n ^ 2) - (M : ℝ) * EW ^ 2 ≤
        (M : ℝ) * (S₁ ^ 2 + S₁) - (M : ℝ) * (S₁ - Loss) ^ 2 := by
      nlinarith [hsumW2, hS_sq]
    have h3 : (M : ℝ) * (S₁ ^ 2 + S₁) - (M : ℝ) * (S₁ - Loss) ^ 2 =
        (M : ℝ) * (S₁ + 2 * S₁ * Loss - Loss ^ 2) := by ring
    have h4 : (M : ℝ) * (S₁ + 2 * S₁ * Loss - Loss ^ 2) ≤ (M : ℝ) * (S₁ + 2 * S₁ * Loss) := by
      nlinarith [sq_nonneg Loss]
    exact h1.trans ((hbad_le.trans hexpand.le).trans (h2.trans (h3 ▸ h4)))
  rw [div_le_div_iff₀ hM_real (sq_pos_of_pos hpos)]
  linarith

lemma Q_eq_goodRes (K0 N_X : ℕ) :
    ((Ioc K0 N_X).filter Nat.Prime).filter
        (fun q => Nat.Coprime (q - 1) (∏ r ∈ (Icc 3 K0).filter Nat.Prime, r)) =
      (Ioc K0 N_X).filter
        (fun (q : ℕ) => q.Prime ∧
          (q : ZMod (∏ r ∈ (Icc 3 K0).filter Nat.Prime, r)) ∈
            goodRes (∏ r ∈ (Icc 3 K0).filter Nat.Prime, r)) := by
  set R := ∏ r ∈ (Icc 3 K0).filter Nat.Prime, r
  have hR_pos : 0 < R := prod_pos fun r hr => (mem_filter.mp hr).2.pos
  let : NeZero R := ⟨hR_pos.ne'⟩
  ext q
  simp only [mem_filter, mem_Ioc, mem_goodRes_iff]
  constructor
  · rintro ⟨⟨⟨hqK, hqN⟩, hqP⟩, hcop⟩
    have hqR : Nat.Coprime q R := by
      refine 𝓹                      fun r hr => ?_
      have hrm := mem_filter.mp hr
      have hrle : r ≤ K0 := (mem_Icc.mp hrm.1).2
      exact (𝒿                  hqP hrm.2).mpr (by omega)
    have hq1 : 1 ≤ q := hqP.one_lt.le
    have hsub : (q : ZMod R) - 1 = ((q - 1 : ℕ) : ZMod R) := by
      rw [𝓊            hq1, 𝓣           ]
    refine ⟨⟨hqK, hqN⟩, hqP, (𝓚                       q R).mpr hqR, ?_⟩
    rw [hsub]
    exact (𝓚                       (q - 1) R).mpr hcop
  · rintro ⟨⟨hqK, hqN⟩, hqP, _, hunit⟩
    have hq1 : 1 ≤ q := hqP.one_lt.le
    have hsub : (q : ZMod R) - 1 = ((q - 1 : ℕ) : ZMod R) := by
      rw [𝓊            hq1, 𝓣           ]
    rw [hsub, 𝓚                      ] at hunit
    exact ⟨⟨⟨hqK, hqN⟩, hqP⟩, hunit⟩

lemma sqrt_four_mul_lt (Y : ℕ) (hY : 1 ≤ Y) : 0 < 𝒞         (4 * Y) :=
  𝖁.mpr             (by exact_mod_cast (by omega : 0 < 4 * Y))

lemma bad_density_le_quarter_eps (ε' : ℝ) (hε' : 0 < ε') (hε'1 : ε' ≤ 1)
    (K0 N_X : ℕ) (hK0 : 3 ≤ K0) :
    let T := (Ioc K0 N_X).filter Nat.Prime
    let M := ∏ p ∈ T, p
    let R := ∏ r ∈ (Icc 3 K0).filter Nat.Prime, r
    let Q := T.filter (fun q => Nat.Coprime (q - 1) R)
    let E : ℕ → ℕ → Prop := fun q n => q ∣ n + 1 ∧ ∀ r ∈ T, r ∣ q - 1 → ¬ r ∣ 2 * n + 1
    let goodMod : ℕ → Prop := fun n => ∃ q ∈ Q, E q n
    let S₁ : ℝ := ∑ q ∈ Q, (q : ℝ)⁻¹
    let Loss : ℝ := ∑ r ∈ T, (r : ℝ)⁻¹ * ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹
    16 / ε' ≤ S₁ →
    Loss ≤ (ε' / 32) * S₁ →
    (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) / M ≤ ε' / 4 := by
  dsimp only
  intro hS1_16 hLoss_ratio
  set T := (Ioc K0 N_X).filter Nat.Prime
  set M := ∏ p ∈ T, p
  set R := ∏ r ∈ (Icc 3 K0).filter Nat.Prime, r
  set Q := T.filter (fun q => Nat.Coprime (q - 1) R)
  let E : ℕ → ℕ → Prop := fun q n => q ∣ n + 1 ∧ ∀ r ∈ T, r ∣ q - 1 → ¬ r ∣ 2 * n + 1
  let goodMod : ℕ → Prop := fun n => ∃ q ∈ Q, E q n
  let S₁ : ℝ := ∑ q ∈ Q, (q : ℝ)⁻¹
  let Loss : ℝ := ∑ r ∈ T, (r : ℝ)⁻¹ * ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹
  have hS_pos : 0 < S₁ := lt_of_lt_of_le (by positivity) hS1_16
  have hLoss_quarter : Loss ≤ (1 / 4) * S₁ := by
    have : ε' / 32 ≤ 1 / 4 := by linarith
    calc Loss ≤ (ε' / 32) * S₁ := hLoss_ratio
      _ ≤ (1 / 4) * S₁ := by gcongr
  have hS1_sub_pos : 0 < S₁ - Loss := by linarith
  have hcheb := second_moment_density_bound K0 N_X hK0 hS1_sub_pos
  have hnum : S₁ + 2 * S₁ * Loss ≤ S₁ + (ε' / 16) * S₁ ^ 2 := by
    calc S₁ + 2 * S₁ * Loss
        ≤ S₁ + 2 * S₁ * ((ε' / 32) * S₁) := by gcongr
      _ = S₁ + (ε' / 16) * S₁ ^ 2 := by ring
  have hden : (1 / 2) * S₁ ^ 2 ≤ (S₁ - Loss) ^ 2 := by
    have h34 : (3 / 4) * S₁ ≤ S₁ - Loss := by linarith
    have : ((3 / 4 : ℝ) * S₁) ^ 2 ≤ (S₁ - Loss) ^ 2 := by nlinarith
    nlinarith [sq_nonneg S₁]
  have hbound : (S₁ + (ε' / 16) * S₁ ^ 2) / ((1 / 2) * S₁ ^ 2) ≤ ε' / 4 := by
    have hS0 : S₁ ≠ 0 := hS_pos.ne'
    have heq : (S₁ + (ε' / 16) * S₁ ^ 2) / ((1 / 2) * S₁ ^ 2) = 2 / S₁ + ε' / 8 := by
      field_simp; ring
    rw [heq]
    have h2S : 2 / S₁ ≤ ε' / 8 := by
      rw [div_le_iff₀ hS_pos]
      calc 2 = (ε' / 8) * (16 / ε') := by field_simp; norm_num
        _ ≤ (ε' / 8) * S₁ := by gcongr
    linarith
  have hcomb : (S₁ + 2 * S₁ * Loss) / (S₁ - Loss) ^ 2 ≤
      (S₁ + (ε' / 16) * S₁ ^ 2) / ((1 / 2) * S₁ ^ 2) :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  exact hcheb.trans (hcomb.trans hbound)

lemma miss_eventually_lt_of_bad_density (ε' : ℝ) (hε' : 0 < ε') (K0 N_X : ℕ) (hK0 : 3 ≤ K0) :
    let T := (Ioc K0 N_X).filter Nat.Prime
    let M := ∏ p ∈ T, p
    let R := ∏ r ∈ (Icc 3 K0).filter Nat.Prime, r
    let Q := T.filter (fun q => Nat.Coprime (q - 1) R)
    let E : ℕ → ℕ → Prop := fun q n => q ∣ n + 1 ∧ ∀ r ∈ T, r ∣ q - 1 → ¬ r ∣ 2 * n + 1
    let goodMod : ℕ → Prop := fun n => ∃ q ∈ Q, E q n
    (((Ico 0 M).filter (fun n => ¬ goodMod n)).card : ℝ) / M ≤ ε' / 4 →
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (((Icc 1 N).filter fun n =>
        ((𝓮            (n + 1)).filter fun q =>
          q.Prime ∧ 2 < q ∧ q ∣ n + 1 ∧ Nat.Coprime (q - 1) (2 * n + 1)) = ∅).card : ℝ) / N < ε' := by
  dsimp only
  intro hbad_div
  set S_Y := (Icc 3 K0).filter Nat.Prime
  set R := ∏ r ∈ S_Y, r
  set T := (Ioc K0 N_X).filter Nat.Prime
  set M := ∏ p ∈ T, p
  set Q := T.filter (fun q => Nat.Coprime (q - 1) R)
  let E : ℕ → ℕ → Prop := fun q n => q ∣ n + 1 ∧ ∀ r ∈ T, r ∣ q - 1 → ¬ r ∣ 2 * n + 1
  let goodMod : ℕ → Prop := fun n => ∃ q ∈ Q, E q n
  let badSet := (Ico 0 M).filter (fun n => ¬ goodMod n)
  let badCount : ℕ := badSet.card
  have hM_pos : 0 < M := by dsimp only [M]; exact prod_pos fun p hp => (mem_filter.mp hp).2.pos
  have hM_real : (0 : ℝ) < M := by exact_mod_cast hM_pos
  have hgood_periodic : ∀ n m : ℕ, n % M = m % M → (goodMod n ↔ goodMod m) := by
    have hmod_iff : ∀ d ∈ T, ∀ n m : ℕ, n % M = m % M →
        ((d ∣ n + 1 ↔ d ∣ m + 1) ∧ (d ∣ 2 * n + 1 ↔ d ∣ 2 * m + 1)) := by
      intro d hdT n m hnm
      have hdM : d ∣ M := dvd_prod_of_mem _ hdT
      have hmodM : n ≡ m [MOD M] := hnm
      have hmodd : n ≡ m [MOD d] := hmodM.of_dvd hdM
      constructor
      · have h1 : n + 1 ≡ m + 1 [MOD d] := hmodd.add_right 1
        rw [← 𝒵                     , ← 𝒵                     ]
        exact ⟨fun hn => h1.symm.trans hn, fun hm => h1.trans hm⟩
      · have h2 : 2 * n + 1 ≡ 2 * m + 1 [MOD d] := (hmodd.mul_left 2).add_right 1
        rw [← 𝒵                     , ← 𝒵                     ]
        exact ⟨fun hn => h2.symm.trans hn, fun hm => h2.trans hm⟩
    intro n m hnm
    refine exists_congr fun q => and_congr_right fun hqQ => ?_
    have hqT : q ∈ T := (mem_filter.mp hqQ).1
    constructor
    · rintro ⟨hq1, hq2⟩
      refine ⟨(hmod_iff q hqT n m hnm).1.mp hq1, fun r hrT hrq hr2 => ?_⟩
      exact hq2 r hrT hrq ((hmod_iff r hrT n m hnm).2.mpr hr2)
    · rintro ⟨hq1, hq2⟩
      refine ⟨(hmod_iff q hqT n m hnm).1.mpr hq1, fun r hrT hrq hr2 => ?_⟩
      exact hq2 r hrT hrq ((hmod_iff r hrT n m hnm).2.mp hr2)
  have hgood_witness : ∀ n : ℕ, N_X < n → goodMod n →
      ((𝓮            (n + 1)).filter fun q =>
        q.Prime ∧ 2 < q ∧ q ∣ n + 1 ∧ Nat.Coprime (q - 1) (2 * n + 1)) ≠ ∅ := by
    intro n hn ⟨q, hqQ, hqdvd, hqcop⟩
    have hqT := (mem_filter.mp hqQ).1
    have hqR := (mem_filter.mp hqQ).2
    have hqIoc := (mem_filter.mp hqT).1
    have hqP := (mem_filter.mp hqT).2
    have hqK := (mem_Ioc.mp hqIoc).1
    have hqN := (mem_Ioc.mp hqIoc).2
    refine Finset.Nonempty.ne_empty ⟨q, mem_filter.mpr ?_⟩
    refine ⟨mem_range.mpr (by omega), hqP, by omega, hqdvd, ?_⟩
    by_contra hnotcop
    let g := Nat.gcd (q - 1) (2 * n + 1)
    have hg1 : g ≠ 1 := hnotcop
    let r := Nat.minFac g
    have hrP : r.Prime := Nat.minFac_prime hg1
    have hrg : r ∣ g := Nat.minFac_dvd g
    have hrq : r ∣ q - 1 := hrg.trans (𝓸                _ _)
    have hrn : r ∣ 2 * n + 1 := hrg.trans (𝔣                 _ _)
    have hr2 : r ≠ 2 := by
      intro hr2
      rw [hr2] at hrn
      omega
    have hr3 : 3 ≤ r := by
      rcases hrP.eq_two_or_odd with h | _
      · exact False.elim (hr2 h)
      · have := hrP.two_le; omega
    have hrK : K0 < r := by
      by_contra hrle
      push Not at hrle
      have hrS : r ∈ S_Y := mem_filter.mpr ⟨mem_Icc.mpr ⟨hr3, hrle⟩, hrP⟩
      have hrR : r ∣ R := dvd_prod_of_mem _ hrS
      have h1 : r ∣ Nat.gcd (q - 1) R := Nat.dvd_gcd hrq hrR
      rw [hqR] at h1
      exact hrP.not_dvd_one h1
    have hrN : r ≤ N_X := by
      have hqsub : 0 < q - 1 := by omega
      have := 𝓍             hqsub hrq
      omega
    have hrT : r ∈ T := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hrK, hrN⟩, hrP⟩
    exact hqcop r hrT hrq hrn
  let N0 : ℕ := max 1 ⌈4 * (N_X + badCount : ℝ) / ε'⌉₊
  refine ⟨N0, fun N hN => ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (le_max_left 1 _) hN
  have hN_real : (0 : ℝ) < N := by exact_mod_cast hN_pos
  let missN := ((Icc 1 N).filter fun n =>
    ((𝓮            (n + 1)).filter fun q =>
      q.Prime ∧ 2 < q ∧ q ∣ n + 1 ∧ Nat.Coprime (q - 1) (2 * n + 1)) = ∅).card
  have hmiss_le : missN ≤ N_X + (N / M + 1) * badCount := by
    have hsplit : (Icc 1 N).filter (fun n =>
        ((𝓮            (n + 1)).filter fun q =>
          q.Prime ∧ 2 < q ∧ q ∣ n + 1 ∧ Nat.Coprime (q - 1) (2 * n + 1)) = ∅) ⊆
        Icc 1 N_X ∪
          (Icc 1 N).filter (fun n => N_X < n ∧ ¬ goodMod n) := by
      intro n hn
      rw [mem_filter] at hn
      rw [mem_union]
      by_cases hnX : n ≤ N_X
      · left; exact mem_Icc.mpr ⟨(mem_Icc.mp hn.1).1, hnX⟩
      · right
        have hnX' : N_X < n := 𝔮                hnX
        refine mem_filter.mpr ⟨hn.1, hnX', ?_⟩
        intro hgood
        exact hgood_witness n hnX' hgood hn.2
    have hc1 := card_le_card hsplit
    have hc2 := card_union_le (Icc 1 N_X)
      ((Icc 1 N).filter (fun n => N_X < n ∧ ¬ goodMod n))
    have hc_small : (Icc 1 N_X).card = N_X := by simp
    have hc_large : ((Icc 1 N).filter (fun n => N_X < n ∧ ¬ goodMod n)).card ≤
        (N / M + 1) * badCount := by
      have hcard_prod : (range (N / M + 1) ×ˢ badSet).card = (N / M + 1) * badCount := by
        rw [card_product, card_range]
      rw [← hcard_prod]
      refine card_le_card_of_injOn (fun n => (n / M, n % M)) ?_ ?_
      · intro n hn
        simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc, coe_product,
          Set.mem_prod, mem_coe, mem_range, badSet, mem_Ico] at hn ⊢
        refine ⟨𝔢                 (Nat.div_le_div_right hn.1.2),
          ⟨⟨𝔑           _, 𝕌          n hM_pos⟩, ?_⟩⟩
        rw [← hgood_periodic n (n % M) (Nat.mod_mod n M).symm]
        exact hn.2.2
      · intro n₁ _ n₂ _ heq
        have h1 : n₁ / M = n₂ / M := congrArg Prod.fst heq
        have h2 : n₁ % M = n₂ % M := congrArg Prod.snd heq
        calc n₁ = M * (n₁ / M) + n₁ % M := (𝓑               n₁ M).symm
          _ = M * (n₂ / M) + n₂ % M := by rw [h1, h2]
          _ = n₂ := 𝓑               n₂ M
    change missN ≤ _
    omega
  have hceil : 4 * (N_X + badCount : ℝ) / ε' ≤ N := by
    have : (⌈4 * (N_X + badCount : ℝ) / ε'⌉₊ : ℝ) ≤ N := by
      exact_mod_cast le_trans (le_max_right 1 _) hN
    exact (𝕊           _).trans this
  have hdiv1 : (N_X + badCount : ℝ) / N ≤ ε' / 4 := by
    rw [div_le_iff₀ hN_real]
    have hmul := mul_le_mul_of_nonneg_right hceil hε'.le
    rw [div_mul_cancel₀ _ hε'.ne'] at hmul
    linarith
  have hdiv2 : ((N / M : ℕ) : ℝ) * badCount / N ≤ badCount / M := by
    have hNM : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / M := by
      rw [le_div_iff₀ hM_real]
      exact_mod_cast Nat.div_mul_le_self N M
    calc ((N / M : ℕ) : ℝ) * badCount / N
        ≤ ((N : ℝ) / M) * badCount / N := by gcongr
      _ = (badCount : ℝ) / M := by field_simp
  have hmiss_cast : (missN : ℝ) ≤ (N_X + badCount : ℝ) + ((N / M : ℕ) : ℝ) * badCount := by
    have h1 : (missN : ℝ) ≤ (N_X + (N / M + 1) * badCount : ℕ) := by exact_mod_cast hmiss_le
    push_cast at h1
    linarith
  change (missN : ℝ) / N < ε'
  calc (missN : ℝ) / N
      ≤ ((N_X + badCount : ℝ) + ((N / M : ℕ) : ℝ) * badCount) / N := by gcongr
    _ = (N_X + badCount : ℝ) / N + ((N / M : ℕ) : ℝ) * badCount / N := by ring
    _ ≤ ε' / 4 + badCount / M := add_le_add hdiv1 hdiv2
    _ ≤ ε' / 4 + ε' / 4 := by gcongr
    _ < ε' := by linarith

end OMA.A400795.H4
end

theorem OMA.done4 : OMA.R_oeis_a400795_R1.H4 := by
  classical
  dsimp only [OMA.R_oeis_a400795_R1.H4]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_le : ε' ≤ ε := min_le_left ε 1
  let K0 : ℕ := ⌈(10 ^ 8 / ε') ^ 2⌉₊ + 3
  have hK0 : 3 ≤ K0 := by omega
  have hsqrtK0 : 10 ^ 8 / ε' < 𝒞         (K0 : ℝ) := by
    have h1 : (10 ^ 8 / ε') ^ 2 ≤ (⌈(10 ^ 8 / ε') ^ 2⌉₊ : ℝ) := 𝕊           _
    have h2 : (⌈(10 ^ 8 / ε') ^ 2⌉₊ : ℝ) < K0 := by
      exact_mod_cast (by omega : ⌈(10 ^ 8 / ε') ^ 2⌉₊ < K0)
    rw [← 𝓠            (by positivity : 0 ≤ 10 ^ 8 / ε')]
    exact 𝖃                 (by positivity) (h1.trans_lt h2)
  let R : ℕ := ∏ r ∈ (𝒯          3 K0).filter Nat.Prime, r
  have hR_pos : 0 < R := by dsimp only [R]; exact 𝔜               fun r hr => (𝒪.mp                 hr).2.pos
  let : NeZero R := ⟨hR_pos.ne'⟩
  have hratio : (1 : ℝ) / 𝒞         (4 * K0) ≤
      ((OMA.A400795.H4.goodRes R).card : ℝ) / R.totient := by
    dsimp only [R]
    rw [OMA.A400795.H4.ratio_goodRes_prodPrimes ((𝒯          3 K0).filter Nat.Prime) (fun p hp => by
      have hm := 𝒪.mp                 hp
      exact ⟨hm.2, (𝓈.mp              hm.1).1⟩)]
    exact OMA.A400795.H4.prod_odd_primes_ratio_ge K0 hK0
  obtain ⟨C_R, hCR0, hCR⟩ := OMA.A400795.H4.sum_inv_primes_goodRes_ge K0 hK0
  have hsqrt4K_pos : 0 < 𝒞         (4 * K0) := OMA.A400795.H4.sqrt_four_mul_lt K0 (by omega)
  let L0 : ℝ := max (𝒜        (K0 : ℝ) + 4)
      (max (4 * 𝒞         (4 * K0) * (C_R + 16 / ε' + 1000)) 10)
  let Δ : ℝ := 𝒬        (-L0)
  have hL0_10 : 10 ≤ L0 := le_trans (le_max_right _ _) (le_max_right _ _)
  have hΔ_pos : 0 < Δ := 𝓒            (-L0)
  have hΔ_inv : 1 / Δ = 𝒬        L0 := by simp [Δ, 𝔇           ]
  have hlog_inv_Δ : 𝒜        (1 / Δ) = L0 := by rw [hΔ_inv, 𝓢           ]
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]
    have h4exp : 4 ≤ 𝒬        L0 := by
      have h2exp : 𝒬        1 > 2 :=
        lt_of_lt_of_le (by norm_num) (𝖕.le                 )
      have h4e2 : 4 ≤ 𝒬        2 := by
        have : 𝒬        2 = 𝒬        1 * 𝒬        1 := by rw [← 𝖗           ]; norm_num
        nlinarith
      exact h4e2.trans (𝓦.mpr               (by linarith))
    rw [𝔇           ]
    exact (inv_anti₀ (by norm_num) h4exp).trans_eq (by norm_num)
  let X : ℝ := 𝒬        ((2 / Δ) * 𝒜        (1 / Δ))
  have hKX : (K0 : ℝ) ≤ X := by
    have h2 : (K0 : ℝ) ≤ 𝒬        (𝒜        (K0 : ℝ) + 4) := by
      have hKpos : (0 : ℝ) < K0 := by positivity
      calc (K0 : ℝ) = 𝒬        (𝒜        (K0 : ℝ)) := (𝔈            hKpos).symm
        _ ≤ 𝒬        (𝒜        (K0 : ℝ) + 4) := 𝓦.mpr               (by linarith)
    have h3 : 𝒜        (K0 : ℝ) + 4 ≤ L0 := le_max_left _ _
    have h4 : L0 ≤ (2 / Δ) * 𝒜        (1 / Δ) := by
      rw [hlog_inv_Δ]
      have h2Δ : 1 ≤ 2 / Δ := by rw [le_div_iff₀ hΔ_pos]; linarith
      nlinarith
    exact h2.trans (𝓦.mpr               (h3.trans h4))
  let N_X : ℕ := ⌊X⌋₊
  have hK_NX : K0 ≤ N_X := 𝓓            hKX
  have hX_pos : 0 < X := 𝓒            _
  let T := (𝔎          K0 N_X).filter Nat.Prime
  let Q := T.filter (fun q => Nat.Coprime (q - 1) R)
  have hQ_eq : Q = (𝔎          K0 N_X).filter
      (fun (q : ℕ) => q.Prime ∧ (q : ZMod R) ∈ OMA.A400795.H4.goodRes R) :=
    OMA.A400795.H4.Q_eq_goodRes K0 N_X
  let S₁ : ℝ := ∑ q ∈ Q, (q : ℝ)⁻¹
  let Loss : ℝ := ∑ r ∈ T, (r : ℝ)⁻¹ * ∑ q ∈ Q.filter (fun q => r ∣ q - 1), (q : ℝ)⁻¹
  have hL_ge : 4 * 𝒞         (4 * K0) * (C_R + 16 / ε' + 1000) ≤ L0 :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hS1_ge : L0 / (2 * 𝒞         (4 * K0)) ≤ S₁ := by
    have hraw := hCR Δ hΔ_pos hΔ_le hKX
    dsimp only at hraw
    change _ ≤ ∑ q ∈ (𝔎          K0 N_X).filter
      (fun (q : ℕ) => q.Prime ∧ (q : ZMod R) ∈ OMA.A400795.H4.goodRes R), (q : ℝ)⁻¹ at hraw
    rw [← hQ_eq] at hraw
    change _ ≤ S₁ at hraw
    have hraw' : (1 / 𝒞         (4 * K0)) * L0 - C_R ≤ S₁ := by
      have h1 : (1 / 𝒞         (4 * K0)) * L0 ≤
          ((OMA.A400795.H4.goodRes R).card : ℝ) / R.totient * 𝒜        (1 / Δ) := by
        rw [hlog_inv_Δ]
        exact mul_le_mul_of_nonneg_right hratio (by linarith)
      linarith
    have hC_half : C_R ≤ L0 / (2 * 𝒞         (4 * K0)) := by
      rw [le_div_iff₀ (by positivity)]
      have h2C : C_R * (2 * 𝒞         (4 * K0)) ≤ 4 * 𝒞         (4 * K0) * (C_R + 16 / ε' + 1000) := by
        nlinarith [hCR0, hsqrt4K_pos, show (0 : ℝ) < 16 / ε' by positivity]
      exact h2C.trans hL_ge
    have hsplit_L : L0 / (2 * 𝒞         (4 * K0)) =
        (1 / 𝒞         (4 * K0)) * L0 - L0 / (2 * 𝒞         (4 * K0)) := by ring
    linarith
  have hS1_16 : 16 / ε' ≤ S₁ := by
    have h1 : 16 / ε' ≤ L0 / (2 * 𝒞         (4 * K0)) := by
      rw [le_div_iff₀ (by positivity)]
      have h2E : (16 / ε') * (2 * 𝒞         (4 * K0)) ≤
          4 * 𝒞         (4 * K0) * (C_R + 16 / ε' + 1000) := by
        nlinarith [hCR0, hsqrt4K_pos, show (0 : ℝ) < 16 / ε' by positivity]
      exact h2E.trans hL_ge
    exact h1.trans hS1_ge
  have hLoss_le : Loss ≤ 6 / 𝒞         K0 + (80000 / K0) * (1 + 3 * L0) := by
    have hQ_sub : ∀ q ∈ Q, q.Prime ∧ K0 < q ∧ q ≤ N_X := by
      intro q hq
      have hq' := 𝒪.mp                 hq
      have hq'' := 𝒪.mp                 hq'.1
      have hq''' := 𝕰.mp              hq''.1
      exact ⟨hq''.2, hq'''.1, hq'''.2⟩
    have hl := OMA.A400795.H4.loss_sum_le K0 N_X hK0 hK_NX Q hQ_sub
    have hlogNX : 𝒜        (𝒜        N_X) ≤ 3 * L0 := by
      have hNX_le_X : (N_X : ℝ) ≤ X := 𝔍            hX_pos.le
      have hNX_pos : (0 : ℝ) < N_X := by
        have : 3 ≤ N_X := le_trans hK0 hK_NX
        exact_mod_cast (by omega : 0 < N_X)
      have hlogNX_le : 𝒜        N_X ≤ (2 / Δ) * L0 := by
        calc 𝒜        N_X ≤ 𝒜        X := 𝓥               hNX_pos hNX_le_X
          _ = (2 / Δ) * L0 := by dsimp [X]; rw [𝓢           , hlog_inv_Δ]
      have hlog_inv_le : L0 ≤ 1 / Δ := by
        rw [← hlog_inv_Δ]
        exact (𝖏                          (by positivity : 0 < 1 / Δ)).trans (by linarith)
      have hlog_log_1 : 𝒜        (𝒜        N_X) ≤ 𝒜        (2 * (1 / Δ) ^ 2) := by
        refine 𝓥               ?_ ?_
        · have : 3 ≤ N_X := le_trans hK0 hK_NX
          exact 𝒻            (by exact_mod_cast (by omega : 1 < N_X))
        · calc 𝒜        N_X ≤ (2 / Δ) * L0 := hlogNX_le
            _ ≤ (2 / Δ) * (1 / Δ) := by gcongr
            _ = 2 * (1 / Δ) ^ 2 := by ring
      have hlog2_le : 𝒜        2 ≤ L0 := by
        have : (2 : ℝ) ≤ 1 / Δ := by
          rw [le_div_iff₀ hΔ_pos]; linarith
        rw [← hlog_inv_Δ]
        exact 𝓥               (by norm_num) this
      calc 𝒜        (𝒜        N_X)
          ≤ 𝒜        (2 * (1 / Δ) ^ 2) := hlog_log_1
        _ = 𝒜        2 + 2 * 𝒜        (1 / Δ) := by
            rw [𝖎            (by norm_num) (by positivity), 𝕀           , 𝕁           ]
        _ = 𝒜        2 + 2 * L0 := by rw [hlog_inv_Δ]
        _ ≤ L0 + 2 * L0 := by gcongr
        _ = 3 * L0 := by ring
    have h80 : 0 ≤ (80000 / (K0 : ℝ)) := by positivity
    calc Loss ≤ 6 / 𝒞         K0 + (80000 / K0) * (1 + 𝒜        (𝒜        N_X)) := hl
      _ ≤ 6 / 𝒞         K0 + (80000 / K0) * (1 + 3 * L0) := by gcongr
  have hLoss_ratio : Loss ≤ (ε' / 32) * S₁ := by
    have hK_ge_10 : (10 ^ 16 : ℝ) ≤ K0 := by
      have h1 : (10 ^ 8 : ℝ) ≤ 10 ^ 8 / ε' := by
        exact le_div_self (by norm_num) hε'_pos hε'_le1
      have h2 := h1.trans_lt hsqrtK0
      have h3 : ((10 ^ 8 : ℝ)) ^ 2 ≤ (𝒞         K0) ^ 2 := by nlinarith
      rw [𝔅            (𝒴               K0)] at h3
      linarith
    have hsqrtK_ge : (10 ^ 8 : ℝ) ≤ 𝒞         K0 := by
      have h1 : (10 ^ 8 : ℝ) ≤ 10 ^ 8 / ε' := le_div_self (by norm_num) hε'_pos hε'_le1
      exact h1.trans hsqrtK0.le
    have hp1 : 6 / 𝒞         K0 + 80000 / (K0 : ℝ) ≤ 1 / 4 := by
      have ha : 6 / 𝒞         K0 ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hb : 80000 / (K0 : ℝ) ≤ 1 / 8 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hp1' : 6 / 𝒞         K0 + 80000 / (K0 : ℝ) ≤ (1 / 2) * ((ε' / 32) * S₁) := by
      have hmin : 1 / 2 ≤ (ε' / 32) * S₁ := by
        calc 1 / 2 = (ε' / 32) * (16 / ε') := by field_simp; norm_num
          _ ≤ (ε' / 32) * S₁ := by gcongr
      linarith
    have hsqrt4_eq : 𝒞         (4 * K0) = 2 * 𝒞         K0 := by
      rw [show (4 * (K0 : ℝ)) = 2 ^ 2 * K0 by ring, 𝖂             (by positivity),
        𝓠            (by norm_num)]
    have hp2 : (80000 / K0) * (3 * L0) ≤ (1 / 2) * ((ε' / 32) * S₁) := by
      have hnum : (10 ^ 8 : ℝ) ≤ ε' * 𝒞         K0 := by
        rw [← div_le_iff₀' hε'_pos]
        exact hsqrtK0.le
      have hK_sq : (𝒞         K0) ^ 2 = K0 := 𝔅            (𝒴               K0)
      have hkey : (240000 : ℝ) / K0 ≤ (ε' / 64) * (1 / (2 * 𝒞         (4 * K0))) := by
        have hlhs : (240000 : ℝ) / K0 = (240000 : ℝ) / (𝒞         K0 * 𝒞         K0) := by
          rw [← sq, hK_sq]
        have hrhs : (ε' / 64) * (1 / (2 * 𝒞         (4 * K0))) = ε' / (256 * 𝒞         K0) := by
          rw [hsqrt4_eq]; ring
        rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hnum]
      calc (80000 / (K0 : ℝ)) * (3 * L0)
          = ((240000 : ℝ) / K0) * L0 := by ring
        _ ≤ ((ε' / 64) * (1 / (2 * 𝒞         (4 * K0)))) * L0 := by
            gcongr
        _ = (1 / 2) * ((ε' / 32) * (L0 / (2 * 𝒞         (4 * K0)))) := by ring
        _ ≤ (1 / 2) * ((ε' / 32) * S₁) := by gcongr
    linarith [hLoss_le, hp1', hp2]
  have hbad_div := OMA.A400795.H4.bad_density_le_quarter_eps ε' hε'_pos hε'_le1 K0 N_X hK0 hS1_16 hLoss_ratio
  obtain ⟨N₀, hN₀⟩ := OMA.A400795.H4.miss_eventually_lt_of_bad_density ε' hε'_pos K0 N_X hK0 hbad_div
  refine ⟨N₀, fun N hN => ?_⟩
  rw [𝖘           , sub_zero, abs_of_nonneg (by positivity)]
  exact (hN₀ N hN).trans_le hε'_le
end

noncomputable section
namespace TriSieve
open Finset Filter
open scoped Classical

variable {n k : ℕ}

lemma small_charge (hn : 1000 ≤ n) (hk : 100*k ≤ n) :
    (H n:ℝ) ≤ (X n:ℝ)/n^100 ∧
    (Z n:ℝ) * ((2:ℝ)^(J n))^2 * charge (H n) k ≤ (X n:ℝ)/n^100 := by
  have hn0 : 0 < n := by omega
  have hx : Z n * Z n ≤ X n := by
    rw [←sq,X]
    exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (w_pos n)) _
  have hw : n^100 ≤ Z n := by
    have := Nat.le_self_pow (by decide : 20 ≠ 0) n
    have ha := Nat.mul_le_mul_right n hn
    have hb : n^2 ≤ n^20 := Nat.pow_le_pow_right hn0 (by decide)
    exact (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le 100).trans
      (by rw [←pow_mul]; apply Nat.pow_le_pow_right (by decide : 0 < 2); nlinarith)
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (Nat.mul_le_mul (h_le_z hn0) hw).trans hx
  · apply (le_div_iff₀ (by positivity)).mpr
    have h := (Nat.mul_le_mul_left (Z n) (charge_limit hn hk)).trans hx
    have he : Z n * (2^J n)^2 * ((H n)^(2*k+1) * 2^(2*k+1)) * n^100 ≤ X n := by
      exact le_trans (le_of_eq (by ring)) h
    unfold charge
    exact_mod_cast he

lemma twin_small (hn : 10000000 ≤ n) (he : 2^k = Y n) :
    twinCost (H n) k (2^(J n)) ≤ 577/(n:ℝ)^34 := by
  have ht : (10000000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have h1 : 1 ≤ n := by omega
  have hh := log_h_lo n
  have hc : auxCap (H n) ≤ 10*(n:ℝ)^19 := by
    have hl := log_h_hi n
    have hw : 1 ≤ (n:ℝ)^19 := one_le_pow₀ (by linarith)
    unfold auxCap
    linarith only [hl,hw]
  rw [twinCost,depth_eq he]
  refine le_trans ?_ (num_twin ht)
  have he' := Real.log_natCast_nonneg (2^J n)
  have h2 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by positivity) hh
  have hl : 0 < Real.log (H n) := lt_of_lt_of_le (by positivity) hh
  exact add_le_add (mul_le_mul (pow_le_pow_left₀ (by positivity) h2 2)
    (pow_le_pow_left₀ (by positivity) (log_j h1) 2) (sq_nonneg _) (sq_nonneg _))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (auxCap_pos _).le hc 6) (by positivity))

lemma pair_main_small (hn : 10000000 ≤ n) (he : 2^k = Y n) :
    pairCost (X n) (H n) (J n) k * (4*J n/Real.log (Z n)) ≤ (X n:ℝ)/n^49 := by
  have ht : (10000000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hj : (J n:ℝ) ≤ 5*(n:ℝ)^2 := by
    unfold J
    push_cast
    nlinarith
  have hz := log_z_lo n
  have hh : 0 < Real.log (Z n) := lt_of_lt_of_le (by positivity) hz
  have he' := Real.log_natCast_nonneg (2^J n)
  have ht' := twin_small hn he
  refine le_trans ?_ (num_pairs ht (Nat.cast_nonneg (X n)))
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ht' (by positivity))
      (log_j (by omega)) (by positivity) (by positivity))
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj
      (by norm_num : (0:ℝ) ≤ 4)) hh.le).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hz)) (by positivity) (by positivity)

lemma triple_small (hn : 1000 ≤ n) :
    tripleCost (X n) (Y n) ≤ (X n:ℝ)/n^79 := by
  have ht : (1000:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hx := x_pos n
  have hl : 1 + Real.log (↑(4*X n:ℕ)) ≤ 50*(n:ℝ)^20 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity),
      show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    have hc : 1 ≤ (n:ℝ)^20 := one_le_pow₀ (by linarith)
    linarith only [Real.log_two_lt_d9,hc,(log_x (by omega : 1 ≤ n)).2]
  rw [tripleCost,Y,Nat.cast_pow,←div_eq_mul_inv]
  calc
    _ ≤ (4*(X n:ℝ)) * (50*(n:ℝ)^20) / n^100 := by gcongr
    _ = 200*(X n:ℝ) / n^80 := by field_simp; ring
    _ ≤ _ := absorb (by positivity) (by linarith) (by linarith) (by decide)

lemma selection : OMA.R_oeis_a400795_R1.H2 := by
  intro B
  obtain ⟨b,hb⟩ := uniform_error
  obtain ⟨A,hA⟩ := eventually_atTop.mp hb
  obtain ⟨C,hC⟩ := eventually_atTop.mp main_eventually
  obtain ⟨n,k,h0,hn,hbn,hk,he,hc⟩ := choose_scale b (A+B+C+10000000)
  have h1 : 1 ≤ n := by omega
  have ht : 10000000 ≤ n := by omega
  have hz := n_lt_z h1
  have hx := z_le_x n
  have hd : C ≤ D n := by unfold D; omega
  have hh := n_lt_h n
  have hu := hA (X n) (by omega) _ (limit_real hn hbn hk he)
  have hm := hC (D n) hd (Z n) le_rfl
  have hpool := many_primes hn he hc hu hm
  obtain ⟨hs,hq⟩ := small_charge hn hk
  have hsum : (H n:ℝ) + pairBudget (X n) (H n) (J n) (Z n) k + tripleCost (X n) (Y n) <
      (pool (X n) (Y n) (Z n)).card := by
    refine lt_of_le_of_lt (add_le_add (add_le_add hs (add_le_add (pair_main_small ht he) hq))
      (triple_small hn)) ?_
    exact (num_clear (by exact_mod_cast hn : (1000:ℝ) ≤ n) (Nat.cast_pos.mpr (x_pos n))).trans_le hpool
  obtain ⟨p,hp,hpr,h3,hmod,hgood,hrough,hnot⟩ := use_pool (show 3 < H n by omega)
    (h_le_z h1) (band_size n) (by have := y_big hn; omega : 0 < Y n) hsum
  exact ⟨p,Y n,by omega,hpr,h3,hmod,hgood,hrough,hnot⟩

end TriSieve
end

theorem OMA.solution : type_of% @OMA.S_oeis_a400795.main := by
  exact OMA.R_oeis_a400795_R1.assemble OMA.done1 TriSieve.selection OMA.done3 OMA.done4
