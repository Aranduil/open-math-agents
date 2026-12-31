import FormalConjectures.ErdosProblems.«1081»
import Mathlib
-- Adapted from lefttosolve2/open-math-agents, Erdos1081 variant R1
-- @B221393 @FransDevelopment @retiredrats @ordinarybob
/-!
上游来源为 lefttosolve2/open-math-agents 的 PR 18985、52126、175147、278667。
Cauchy–Schwarz 的有限集版本亦参考 Erdos604.erdos_604.variants.average.R2。
沿用上游 R1 的上界、不同二次型的重叠估计和表示对的二阶矩归约。
下界在同一模四奇剩余类内取素数。用有限差分控制指定分裂素数的出现次数，
再按较小因子的大小分组估计两个二次型的乘积。

取 t = log log x、a = 2^(-1/3) 和 w = a log 2，素数 p 的大小约为 exp (2 w t / 3)。
对 u² + p³v² 筛选约 a t 个分裂素因子。对非对角表示对，分解平方差后得到
两个同型的值，其乘积为原值的四倍。先固定较小因子，筛第二因子时去除
第一因子的素因子，用 (a/2)^k 对不同素因子的个数 k 加权。
两个估计的主指数相同，故二阶矩法只损失 t 的幂次。
-/
section
open Real renaming log → b0, exp → b1, sqrt → b2, log_le_log → b3, rpow_pos_of_pos → b4, exp_pos → b5, rpow_nonneg → b6, rpow_le_rpow_of_exponent_le → b7, log_pos → b8, rpow_mul → b9, exp_le_exp → b10, norm_eq_abs → b11, log_le_sub_one_of_pos → b12, add_one_le_exp → b13, exp_add → b14, sqrt_le_sqrt → b15, log_nonneg → b16, rpow_natCast → b17, sqrt_nonneg → b18, exp_log → b19, rpow_add → b20, log_exp → b21, exp_nat_mul → b22, rpow_one → b23, log_pow → b24, rpow_def_of_pos → b25, exp_nonneg → b26, tendsto_log_atTop → b27, log_div → b28, sqrt_eq_rpow → b29, sqrt_sq → b30, log_mul → b31, rpow_le_rpow → b32, one_le_exp → b33, rpow_neg → b34, log_two_lt_d9 → b35, sq_sqrt → b36, sqrt_pos → b37, log_rpow → b38, exp_neg → b39, rpow_neg_one → b40, sqrt_sq_eq_abs → b41, mul_self_sqrt → b42, exp_one_lt_d9 → b43, rpow_le_rpow_of_nonpos → b44, log_inv → b45, exp_one_gt_d9 → b46, sqrt_div → b47, mul_rpow → b48, rpow_two → b49
open Finset renaming Icc → b50, mem_Icc → b51, mem_filter → b52, mul_sum → b53, sum_le_sum → b54, sum_congr → b55, filter_subset → b56, sum_le_sum_of_subset_of_nonneg → b57, mem_product → b58, sum_const → b59, Ico → b60, prod_pos → b61, mem_image → b62, sum_range_succ → b63, sum_filter → b64, prod_congr → b65, sum_bij → b66, card_le_card → b67, prod_insert → b68, mem_range → b69, induction_on → b70, card_image_le → b71, sum_add_distrib → b72, disjoint_left → b73, sum_insert → b74, mem_sdiff → b75, sum_nonneg → b76, prod_const → b77, mem_powerset → b78, sum_comm → b79, univ → b80, card_biUnion_le → b81, dvd_prod_of_mem → b82, mem_insert_of_mem → b83, prod_le_prod → b84, sum_image → b85, prod_mul_distrib → b86, sum_mul → b87, prod_nonneg → b88, prod_div_distrib → b89, mem_univ → b90, sum_eq_zero → b91, sum_sdiff → b92, mem_Ico → b93, card_union_le → b94, mem_insert_self → b95, sum_filter_add_sum_filter_not → b96, prod_one_add → b97, union_subset → b98
open Nat renaming cast_nonneg → b99, floor_le → b100, cast_mul → b101, le_floor → b102, prime_of_mem_primeFactors → b103, mul_pos → b104, mod_lt → b105, mem_primesBelow → b106, pos_of_ne_zero → b107, mod_eq_of_lt → b108, le_of_dvd → b109, primesBelow → b110, mem_divisors → b111, card_Icc → b112, coprime_primes → b113, cast_pos → b114, mem_primeFactors → b115, dvd_of_mem_primeFactors → b116, support_factorization → b117, le_floor_iff → b118, mul_div_cancel' → b119, cast_le → b120, cast_one → b121, sub_one_lt_floor → b122, cast_prod → b123, cast_add → b124, cast_sub → b125, lt_succ_of_le → b126, pos_of_dvd_of_pos → b127, isCoprime_iff_coprime → b128, div_add_mod → b129, cast_pow → b130, cast_ne_zero → b131, ordProj_dvd → b132, lt_succ_iff → b133, mod_mul_right_mod → b134, log → b135, prod_factorization_pow_eq_self → b136, div_mul_le_self → b137, mod_mul_left_mod → b138, primeFactors_mono → b139, prod_primeFactors_of_squarefree → b140, mul_mod_right → b141, mul_add_mod → b142, div_mul_cancel → b143, minFac_prime → b144, add_sub_cancel → b145, mul_le_mul → b146, prime_dvd_prime_iff_eq → b147, squarefree_mul → b148, primeFactors_mul → b149, succ_pos → b150
open Complex renaming abs_re_le_norm → b151, ofReal_re → b152, continuous_re → b153, real_smul → b154, ofReal_div → b155, ofReal_cpow → b156, ext → b157
open ArithmeticFunction renaming vonMangoldt → b158, vonMangoldt_nonneg → b159
open DirichletCharacter renaming LFunction → b160
open ZMod renaming val_natCast_of_lt → b161, χ₄ → b162, χ₄_nat_mod_four → b163, natCast_mod → b164, natCast_eq_zero_iff → b165, χ₈ → b166, natCast_zmod_val → b167, χ₈_nat_mod_eight → b168
open Set renaming mem_ofPred_eq → b169, ncard_le_ncard → b170, uIcc → b171, uIcc_of_le → b172
open Int renaming natCast_emod → b173, natCast_dvd_natCast → b174, gcd → b175, natAbs_natCast → b176, le_ceil → b177, cast_natCast → b178, natCast_natAbs → b179, cast_abs → b180
namespace BG4
open Filter
def H1:Prop:=∃ C:ℝ,0<C∧∀ᶠ x:ℝ in atTop,
  x/b0 x^Erdos1081.alpha/b0 (b0 x)^C≤(Erdos1081.A x:ℝ)
def H2:Prop:=∃ C:ℝ,0<C∧∀ᶠ x:ℝ in atTop,
  (Erdos1081.A x:ℝ)≤x/b0 x^Erdos1081.alpha*b0 (b0 x)^C
theorem main:H1→H2→type_of% @Erdos1081.erdos_1081.variants.blomer_granville:=by
  rintro ⟨C₁,f,a⟩ ⟨C₂,h,b⟩
  refine ⟨max C₁ C₂,lt_max_of_lt_left f,?_⟩
  have c:∀ᶠ x:ℝ in atTop,1≤b0 (b0 x):=
    (b27.comp b27).eventually
      (eventually_ge_atTop (1:ℝ))
  have d:∀ᶠ x:ℝ in atTop,0<x:=eventually_gt_atTop (0:ℝ)
  have e:∀ᶠ x:ℝ in atTop,0<b0 x:=
    b27.eventually (eventually_gt_atTop (0:ℝ))
  filter_upwards [a,b,c,d,e] with x a b c d e
  have hL:0<b0 x^Erdos1081.alpha:=b4 e _
  have g:0≤x/b0 x^Erdos1081.alpha:=(div_pos d hL).le
  constructor
  · refine le_trans ?_ a
    gcongr
    exact le_max_left C₁ C₂
  · refine le_trans b ?_
    exact mul_le_mul_of_nonneg_left
      (b7 c (le_max_right C₁ C₂)) g
end BG4
namespace BG3
open Filter
private lemma powerful_prime_dvd_div_pow {m p q e:ℕ} (c:0< m) (d:m.Powerful)
    (hp:p.Prime) (hq:q.Prime) (f:q≠p) (g:p^e∣m) (h:q∣m/p^e):
    q^2∣m/p^e:=by
  have a:m/p^e*p^e=m:=b143 g
  have i:q∣m:=a ▸ dvd_mul_of_dvd_left h (p^e)
  have b:q^2∣m:=d q (b115.mpr ⟨hq,i,c.ne'⟩)
  have j:Nat.Coprime (q^2) (p^e):=((b113 hq hp).mpr f).pow 2 e
  rw [←a] at b
  exact j.dvd_of_dvd_mul_right b
private lemma powerful_exists_sq_mul_cube:
    ∀ m:ℕ,0< m→m.Powerful→∃ u v:ℕ,0<u∧0<v∧m=u^2*v^3:=by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih=>
    intro j hpow
    by_cases n:m=1
    · exact ⟨1,1,one_pos,one_pos,by omega⟩
    · set p:=m.minFac
      have hp:p.Prime:=b144 n
      have o:p∣m:=Nat.minFac_dvd m
      have k:p^2∣m:=hpow p (b115.mpr ⟨hp,o,j.ne'⟩)
      have x:2≤p:=hp.two_le
      have l:1<p^2:=by nlinarith
      by_cases h3:p^3∣m
      · by_cases h4:p^4∣m
        · set m':=m/p^2
          have a:m'*p^2=m:=b143 k
          have b:0< m':=b107 fun h=>by rw [h,zero_mul] at a; omega
          have g:m'< m:=by
            rw [←a]
            exact lt_mul_of_one_lt_right b l
          have i:m'.Powerful:=by
            intro q c
            rw [b115] at c
            rcases c with ⟨hq,e,_⟩
            by_cases d:q=p
            · subst d
              rcases h4 with ⟨r,hr⟩
              have f:m'=p^2*r:=by
                have t:0<p^2:=by positivity
                apply Nat.eq_of_mul_eq_mul_right t
                rw [a,hr]
                ring
              exact ⟨r,f⟩
            · exact powerful_prime_dvd_div_pow j hpow hp hq d k e
          rcases ih m' g b i with ⟨u,v,hu,hv,f⟩
          refine ⟨p*u,v,b104 hp.pos hu,hv,?_⟩
          rw [←a,f]
          ring
        · set m':=m/p^3
          have a:m'*p^3=m:=b143 h3
          have w:1<p^3:=by
            rw [pow_succ]
            nlinarith
          have b:0< m':=b107 fun h=>by rw [h,zero_mul] at a; omega
          have g:m'< m:=by
            rw [←a]
            exact lt_mul_of_one_lt_right b w
          have i:m'.Powerful:=by
            intro q c
            rw [b115] at c
            rcases c with ⟨hq,e,_⟩
            by_cases d:q=p
            · subst d
              exfalso
              apply h4
              rcases e with ⟨r,hr⟩
              refine ⟨r,?_⟩
              rw [←a,hr]
              ring
            · exact powerful_prime_dvd_div_pow j hpow hp hq d h3 e
          rcases ih m' g b i with ⟨u,v,hu,hv,f⟩
          refine ⟨u,p*v,hu,b104 hp.pos hv,?_⟩
          rw [←a,f]
          ring
      · set m':=m/p^2
        have a:m'*p^2=m:=b143 k
        have b:0< m':=b107 fun h=>by rw [h,zero_mul] at a; omega
        have g:m'< m:=by
          rw [←a]
          exact lt_mul_of_one_lt_right b l
        have i:m'.Powerful:=by
          intro q c
          rw [b115] at c
          rcases c with ⟨hq,e,_⟩
          by_cases d:q=p
          · subst d
            exfalso
            apply h3
            rcases e with ⟨r,hr⟩
            refine ⟨r,?_⟩
            rw [←a,hr]
            ring
          · exact powerful_prime_dvd_div_pow j hpow hp hq d k e
        rcases ih m' g b i with ⟨u,v,hu,hv,f⟩
        refine ⟨p*u,v,b104 hp.pos hu,hv,?_⟩
        rw [←a,f]
        ring
private lemma inv_mul_sqrt_le_two_sub {k:ℕ} (hk:1≤k):
    1/(((k+1:ℕ):ℝ)*b2 ((k+1:ℕ):ℝ))≤
      2/b2 (k:ℝ) - 2/b2 ((k+1:ℕ):ℝ):=by
  have c:(0:ℝ)<(k:ℝ):=b114.mpr (by omega)
  have d:(0:ℝ)<((k+1:ℕ):ℝ):=b114.mpr (by omega)
  have j:((k+1:ℕ):ℝ)=(k:ℝ)+1:=by push_cast; ring
  set a:=b2 (k:ℝ)
  set b:=b2 ((k+1:ℕ):ℝ)
  have ha:0<a:=b37.mpr c
  have hb:0<b:=b37.mpr d
  have l:a^2=(k:ℝ):=b36 c.le
  have m:b^2=((k+1:ℕ):ℝ):=b36 d.le
  have e:a≤b:=b15 (by linarith)
  have f:(b - a)*(b+a)=1:=by nlinarith
  have g:a*(b+a)≤2*((k+1:ℕ):ℝ):=by nlinarith
  have n:a≤2*((k+1:ℕ):ℝ)*(b - a):=by
    have h:0≤b - a:=sub_nonneg.mpr e
    calc a=(a*(b+a))*(b - a):=by linear_combination -a*f
      _≤2*((k+1:ℕ):ℝ)*(b - a):=mul_le_mul_of_nonneg_right g h
  rw [←sub_nonneg]
  have i:
      2/a - 2/b - 1/(((k+1:ℕ):ℝ)*b)=
        (2*((k+1:ℕ):ℝ)*(b - a) - a)/(((k+1:ℕ):ℝ)*b*a):=by
    field_simp
  rw [i]
  exact div_nonneg (by linarith) (by positivity)
private lemma sum_Ico_sub_succ (f:ℕ→ℝ):
    ∀ a b:ℕ,a≤b→∑k∈b60 a b,(f k - f (k+1))=f a - f b:=by
  intro a b hab
  induction b,hab using Nat.le_induction with
  | base=>simp
  | succ n hle ih=>
    rw [Finset.sum_Ico_succ_top hle,ih]
    ring
private lemma u_le_sqrt_div {x:ℝ} (hx:0≤x) {u v:ℕ} (hv:0<v)
    (d:((u^2*v^3:ℕ):ℝ)≤x):
    (u:ℝ)≤b2 x/((v:ℝ)*b2 (v:ℝ)):=by
  have a:(0:ℝ)<(v:ℝ):=b114.mpr hv
  have b:0<(v:ℝ)*b2 (v:ℝ):=by positivity
  rw [le_div_iff₀ b]
  have e:((u:ℝ)*((v:ℝ)*b2 (v:ℝ)))^2≤(b2 x)^2:=by
    rw [b36 hx]
    have c:(b2 (v:ℝ))^2=(v:ℝ):=b36 a.le
    have f:((u^2*v^3:ℕ):ℝ)=(u:ℝ)^2*(v:ℝ)^3:=by push_cast; ring
    have g:((u:ℝ)*((v:ℝ)*b2 (v:ℝ)))^2=(u:ℝ)^2*(v:ℝ)^3:=by
      calc ((u:ℝ)*((v:ℝ)*b2 (v:ℝ)))^2
          = (u:ℝ)^2*(v:ℝ)^2*(b2 (v:ℝ))^2:=by ring
        _=(u:ℝ)^2*(v:ℝ)^2*(v:ℝ):=by rw [c]
        _=(u:ℝ)^2*(v:ℝ)^3:=by ring
    linarith
  have i:0≤(u:ℝ)*((v:ℝ)*b2 (v:ℝ)):=by positivity
  have j:0≤b2 x:=b18 x
  by_contra h
  have k:b2 x<(u:ℝ)*((v:ℝ)*b2 (v:ℝ)):=lt_of_not_ge h
  nlinarith
private lemma exists_finset_cube_gt (x:ℝ) (hx:0≤x) (a b:ℕ) (ha:1≤a) (d:a≤b):
    ∃ F:Finset ℕ,
      (∀ u v:ℕ,0<u→a<v→v≤b→((u^2*v^3:ℕ):ℝ)≤x→u^2*v^3∈F)∧
      (F.card:ℝ)≤2*b2 x/b2 (a:ℝ):=by
  let F:Finset ℕ:=
    (b60 a b).biUnion fun k=>
      (b50 1 (Nat.floor (b2 x/(((k+1:ℕ):ℝ)*b2 ((k+1:ℕ):ℝ))))).image
        fun u=>u^2*(k+1)^3
  refine ⟨F,?_,?_⟩
  · intro u v hu hav hvb huv
    rw [Finset.mem_biUnion]
    refine ⟨v - 1,b93.mpr ⟨by omega,by omega⟩,?_⟩
    rw [b62]
    have c:v - 1+1=v:=by omega
    refine ⟨u,b51.mpr ⟨hu,?_⟩,by rw [c]⟩
    rw [c]
    exact b102 (u_le_sqrt_div hx (by omega) huv)
  · have h1:F.card≤∑k∈b60 a b,
        Nat.floor (b2 x/(((k+1:ℕ):ℝ)*b2 ((k+1:ℕ):ℝ))):=by
      calc F.card
          ≤ ∑k∈b60 a b,
              ((b50 1 (Nat.floor (b2 x/
                (((k+1:ℕ):ℝ)*b2 ((k+1:ℕ):ℝ))))).image
                fun u=>u^2*(k+1)^3).card:=b81
        _≤∑k∈b60 a b,
              (b50 1 (Nat.floor (b2 x/
                (((k+1:ℕ):ℝ)*b2 ((k+1:ℕ):ℝ))))).card:=
            b54 fun k _=>b71
        _=∑k∈b60 a b,
              Nat.floor (b2 x/(((k+1:ℕ):ℝ)*b2 ((k+1:ℕ):ℝ))):=by
            refine b55 rfl fun k _=>?_
            rw [b112,b145]
    have h2:(F.card:ℝ)≤∑k∈b60 a b,
        b2 x/(((k+1:ℕ):ℝ)*b2 ((k+1:ℕ):ℝ)):=by
      calc (F.card:ℝ)
          ≤ ((∑k∈b60 a b,
              Nat.floor (b2 x/(((k+1:ℕ):ℝ)*b2 ((k+1:ℕ):ℝ))):ℕ):ℝ):=by
            exact_mod_cast h1
        _=∑k∈b60 a b,
              (Nat.floor (b2 x/(((k+1:ℕ):ℝ)*b2 ((k+1:ℕ):ℝ))):ℝ):=by
            push_cast; rfl
        _≤∑k∈b60 a b,
              b2 x/(((k+1:ℕ):ℝ)*b2 ((k+1:ℕ):ℝ)):=by
            refine b54 fun k _=>?_
            exact b100 (by positivity)
    have h3:∑k∈b60 a b,
        b2 x/(((k+1:ℕ):ℝ)*b2 ((k+1:ℕ):ℝ))≤
        b2 x*∑k∈b60 a b,
          (2/b2 (k:ℝ) - 2/b2 ((k+1:ℕ):ℝ)):=by
      rw [b53]
      refine b54 fun k hk=>?_
      have e:1≤k:=le_trans ha (b93.mp hk).1
      calc b2 x/(((k+1:ℕ):ℝ)*b2 ((k+1:ℕ):ℝ))
          = b2 x*(1/(((k+1:ℕ):ℝ)*b2 ((k+1:ℕ):ℝ))):=by ring
        _≤b2 x*(2/b2 (k:ℝ) - 2/b2 ((k+1:ℕ):ℝ)):=
            mul_le_mul_of_nonneg_left (inv_mul_sqrt_le_two_sub e) (b18 x)
    have h4:∑k∈b60 a b,
        (2/b2 (k:ℝ) - 2/b2 ((k+1:ℕ):ℝ))=
        2/b2 (a:ℝ) - 2/b2 (b:ℝ):=
      sum_Ico_sub_succ (fun k=>2/b2 (k:ℝ)) a b d
    rw [h4] at h3
    have f:0≤2/b2 (b:ℝ):=by positivity
    calc (F.card:ℝ)
        ≤ b2 x*(2/b2 (a:ℝ) - 2/b2 (b:ℝ)):=by linarith
      _≤b2 x*(2/b2 (a:ℝ)):=
          mul_le_mul_of_nonneg_left (by linarith) (b18 x)
      _=2*b2 x/b2 (a:ℝ):=by ring
private lemma tail_ncard_le (x:ℝ) (hx:0≤x) (T:ℕ) (hT:1≤T):
    ({n:ℕ | 0<n∧(n:ℝ)≤x∧
      ∃ u₁ v₁ u₂ v₂:ℕ,0<u₁∧0<v₁∧0<u₂∧0<v₂∧
        (T<v₁∨T<v₂)∧n=u₁^2*v₁^3+u₂^2*v₂^3}.ncard:ℝ)≤
      6*x/b2 (T:ℝ):=by
  let B:ℕ:=max T (Nat.floor x)
  have f:T≤B:=le_max_left T _
  have m:1≤B:=le_trans hT f
  rcases exists_finset_cube_gt x hx 1 B le_rfl m with ⟨F_gt1,o,q⟩
  rcases exists_finset_cube_gt x hx T B hT f with ⟨F_big,g,t⟩
  let F_sq:Finset ℕ:=(b50 1 (Nat.floor (b2 x))).image fun u=>u^2
  let F_all:Finset ℕ:=F_sq∪F_gt1
  let F_sum:Finset ℕ:=(F_big×ˢ F_all).image fun p=>p.1+p.2
  have a:∀ u v:ℕ,0<u→0<v→((u^2*v^3:ℕ):ℝ)≤x→v≤B:=by
    intro u v hu hv huv
    have w:1≤u^2:=by nlinarith
    have y:1≤v^2:=by nlinarith
    have z:v≤v^3:=by
      calc v=v*1:=(mul_one v).symm
        _≤v*v^2:=Nat.mul_le_mul_left v y
        _=v^3:=by ring
    have A:v≤u^2*v^3:=by
      calc v=1*v:=(one_mul v).symm
        _≤u^2*v^3:=b146 w z
    have E:(v:ℝ)≤x:=le_trans (by exact_mod_cast A) huv
    exact le_trans (b102 E) (le_max_right T _)
  have i:∀ u v:ℕ,0<u→0<v→((u^2*v^3:ℕ):ℝ)≤x→
      u^2*v^3∈F_all:=by
    intro u v hu hv huv
    by_cases F:v=1
    · subst F
      apply Finset.mem_union_left
      rw [b62]
      refine ⟨u,b51.mpr ⟨hu,?_⟩,by ring⟩
      have G:(u:ℝ)≤b2 x:=by
        have h:=u_le_sqrt_div hx one_pos huv
        simpa using h
      exact b102 G
    · apply Finset.mem_union_right
      exact o u v hu (by omega) (a u v hu hv huv) huv
  have H:{n:ℕ | 0<n∧(n:ℝ)≤x∧
      ∃ u₁ v₁ u₂ v₂:ℕ,0<u₁∧0<v₁∧0<u₂∧0<v₂∧
        (T<v₁∨T<v₂)∧n=u₁^2*v₁^3+u₂^2*v₂^3}⊆(F_sum:Set ℕ):=by
    rintro n ⟨_,j,u₁,v₁,u₂,v₂,b,k,c,l,J,rfl⟩
    have d:((u₁^2*v₁^3:ℕ):ℝ)≤x:=by
      have:u₁^2*v₁^3≤u₁^2*v₁^3+u₂^2*v₂^3:=Nat.le_add_right _ _
      exact le_trans (by exact_mod_cast this) j
    have e:((u₂^2*v₂^3:ℕ):ℝ)≤x:=by
      have:u₂^2*v₂^3≤u₁^2*v₁^3+u₂^2*v₂^3:=Nat.le_add_left _ _
      exact le_trans (by exact_mod_cast this) j
    rw [Finset.mem_coe,b62]
    rcases J with M | hv₂big
    · refine ⟨(u₁^2*v₁^3,u₂^2*v₂^3),b58.mpr ⟨?_,?_⟩,rfl⟩
      · exact g u₁ v₁ b M (a u₁ v₁ b k d) d
      · exact i u₂ v₂ c l e
    · refine ⟨(u₂^2*v₂^3,u₁^2*v₁^3),b58.mpr ⟨?_,?_⟩,add_comm _ _⟩
      · exact g u₂ v₂ c hv₂big (a u₂ v₂ c l e) e
      · exact i u₁ v₁ b k d
  have Y:(F_sq.card:ℝ)≤b2 x:=by
    have P:F_sq.card≤Nat.floor (b2 x):=by
      calc F_sq.card
          ≤ (b50 1 (Nat.floor (b2 x))).card:=b71
        _=Nat.floor (b2 x):=by rw [b112,b145]
    exact le_trans (by exact_mod_cast P) (b100 (b18 x))
  have S:(F_all.card:ℝ)≤3*b2 x:=by
    have hu:F_all.card≤F_sq.card+F_gt1.card:=b94 F_sq F_gt1
    have za:(F_gt1.card:ℝ)≤2*b2 x:=by simpa using q
    have zb:(F_all.card:ℝ)≤(F_sq.card:ℝ)+(F_gt1.card:ℝ):=by exact_mod_cast hu
    linarith
  have U:({n:ℕ | 0<n∧(n:ℝ)≤x∧
      ∃ u₁ v₁ u₂ v₂:ℕ,0<u₁∧0<v₁∧0<u₂∧0<v₂∧
        (T<v₁∨T<v₂)∧n=u₁^2*v₁^3+u₂^2*v₂^3}.ncard:ℝ)≤
      (F_big.card:ℝ)*(F_all.card:ℝ):=by
    have V:{n:ℕ | 0<n∧(n:ℝ)≤x∧
        ∃ u₁ v₁ u₂ v₂:ℕ,0<u₁∧0<v₁∧0<u₂∧0<v₂∧
          (T<v₁∨T<v₂)∧n=u₁^2*v₁^3+u₂^2*v₂^3}.ncard≤F_sum.card:=by
      calc _≤(F_sum:Set ℕ).ncard:=b170 H F_sum.finite_toSet
        _=F_sum.card:=Set.ncard_coe_finset F_sum
    have W:F_sum.card≤F_big.card*F_all.card:=by
      calc F_sum.card
          ≤ (F_big×ˢ F_all).card:=b71
        _=F_big.card*F_all.card:=Finset.card_product F_big F_all
    exact_mod_cast le_trans V W
  calc ({n:ℕ | 0<n∧(n:ℝ)≤x∧
        ∃ u₁ v₁ u₂ v₂:ℕ,0<u₁∧0<v₁∧0<u₂∧0<v₂∧
          (T<v₁∨T<v₂)∧n=u₁^2*v₁^3+u₂^2*v₂^3}.ncard:ℝ)
      ≤ (F_big.card:ℝ)*(F_all.card:ℝ):=U
    _≤(2*b2 x/b2 (T:ℝ))*(3*b2 x):=
        mul_le_mul t S (b99 _) (by positivity)
    _=6*(b2 x*b2 x)/b2 (T:ℝ):=by ring
    _=6*x/b2 (T:ℝ):=by rw [b42 hx]
def H1:Prop:=
  ∃ C:ℝ,0<C∧∀ᶠ x:ℝ in Filter.atTop,
    ({n:ℕ | 0<n∧(n:ℝ)≤x∧
      ∃ u₁ v₁ u₂ v₂:ℕ,0<u₁∧0<v₁∧0<u₂∧0<v₂∧
        v₁≤Nat.floor (b0 x^2)∧v₂≤Nat.floor (b0 x^2)∧
        IsSquare (v₁*v₂)∧n=u₁^2*v₁^3+u₂^2*v₂^3}.ncard:ℝ)≤
      x/b0 x^Erdos1081.alpha*b0 (b0 x)^C
def H2:Prop:=
  ∃ C:ℝ,0<C∧∀ᶠ x:ℝ in Filter.atTop,
    ({n:ℕ | 0<n∧(n:ℝ)≤x∧
      ∃ u₁ v₁ u₂ v₂:ℕ,0<u₁∧0<v₁∧0<u₂∧0<v₂∧
        v₁≤Nat.floor (b0 x^2)∧v₂≤Nat.floor (b0 x^2)∧
        True∧n=u₁^2*v₁^3+u₂^2*v₂^3}.ncard:ℝ)≤
      x/b0 x^Erdos1081.alpha*b0 (b0 x)^C
theorem main:H2→BG4.H2:=by
  intro both
  have hs:H1:=by
    obtain ⟨C,hc,h⟩:=both
    refine ⟨C,hc,?_⟩
    filter_upwards [h] with x hx
    refine le_trans (b120.mpr (b170 ?_ ?_)) hx
    · rintro n ⟨a,b,i,j,k,l,c,d,e,f,g,h,_,r⟩
      exact ⟨a,b,i,j,k,l,c,d,e,f,g,h,trivial,r⟩
    · exact (Set.finite_Iic (Nat.floor x)).subset (fun n hn=>b102 hn.2.1)
  obtain ⟨C₁,V,q⟩:=hs
  obtain ⟨C₂,zv,t⟩:=both
  refine ⟨max C₁ C₂+1,by positivity,?_⟩
  have W:(0:ℝ)<2^(-(1:ℝ)/3):=b4 (by norm_num) _
  have S:∀ᶠ x:ℝ in atTop,(2:ℝ)≤b0 x:=
    b27.eventually (eventually_ge_atTop (2:ℝ))
  have u:∀ᶠ x:ℝ in atTop,(3:ℝ)≤b0 (b0 x):=
    (b27.comp b27).eventually (eventually_ge_atTop (3:ℝ))
  have v:∀ᶠ x:ℝ in atTop,(12:ℝ)≤b0 x^(2^(-(1:ℝ)/3):ℝ):=
    ((tendsto_rpow_atTop W).comp b27).eventually
      (eventually_ge_atTop (12:ℝ))
  have m:∀ᶠ x:ℝ in atTop,(0:ℝ)<x:=eventually_gt_atTop (0:ℝ)
  filter_upwards [q,t,S,u,v,m] with
    x q t S u v m
  set T:ℕ:=Nat.floor (b0 x^2)
  set S_A:Set ℕ:={n:ℕ | 0<n∧(n:ℝ)≤x∧Erdos1081.IsSumOfTwoSquarefull n}
  set S_sq:Set ℕ:={n:ℕ | 0<n∧(n:ℝ)≤x∧
    ∃ u₁ v₁ u₂ v₂:ℕ,0<u₁∧0<v₁∧0<u₂∧0<v₂∧
      v₁≤T∧v₂≤T∧IsSquare (v₁*v₂)∧n=u₁^2*v₁^3+u₂^2*v₂^3}
  set S_nsq:Set ℕ:={n:ℕ | 0<n∧(n:ℝ)≤x∧
    ∃ u₁ v₁ u₂ v₂:ℕ,0<u₁∧0<v₁∧0<u₂∧0<v₂∧
      v₁≤T∧v₂≤T∧True∧n=u₁^2*v₁^3+u₂^2*v₂^3}
  set S_tail:Set ℕ:={n:ℕ | 0<n∧(n:ℝ)≤x∧
    ∃ u₁ v₁ u₂ v₂:ℕ,0<u₁∧0<v₁∧0<u₂∧0<v₂∧
      (T<v₁∨T<v₂)∧n=u₁^2*v₁^3+u₂^2*v₂^3}
  have Y:S_A⊆(S_sq∪S_nsq)∪S_tail:=by
    rintro n ⟨w,y,a,b,za,zb,zc,zd,rfl⟩
    rcases powerful_exists_sq_mul_cube a za zc with ⟨u₁,v₁,z,B,rfl⟩
    rcases powerful_exists_sq_mul_cube b zb zd with ⟨u₂,v₂,E,F,rfl⟩
    by_cases o:v₁≤T∧v₂≤T
    · apply Set.mem_union_left
      by_cases ze:IsSquare (v₁*v₂)
      · exact Set.mem_union_left _ ⟨w,y,u₁,v₁,u₂,v₂,z,B,E,F,
          o.1,o.2,ze,rfl⟩
      · exact Set.mem_union_right _ ⟨w,y,u₁,v₁,u₂,v₂,z,B,E,F,
          o.1,o.2,trivial,rfl⟩
    · apply Set.mem_union_right
      have zf:T<v₁∨T<v₂:=by omega
      exact ⟨w,y,u₁,v₁,u₂,v₂,z,B,E,F,zf,rfl⟩
  have G:(Set.Iic (Nat.floor x)).Finite:=Set.finite_Iic (Nat.floor x)
  have zg:S_sq.Finite:=G.subset fun n hn=>b102 hn.2.1
  have zh:S_nsq.Finite:=G.subset fun n hn=>b102 hn.2.1
  have zi:S_tail.Finite:=G.subset fun n hn=>b102 hn.2.1
  have zj:S_A.ncard≤S_sq.ncard+S_nsq.ncard+S_tail.ncard:=by
    calc S_A.ncard
        ≤ ((S_sq∪S_nsq)∪S_tail).ncard:=
          b170 Y ((zg.union zh).union zi)
      _≤(S_sq∪S_nsq).ncard+S_tail.ncard:=Set.ncard_union_le _ _
      _≤S_sq.ncard+S_nsq.ncard+S_tail.ncard:=
          Nat.add_le_add_right (Set.ncard_union_le _ _) _
  have zk:1≤T:=by
    apply b102
    norm_cast
    nlinarith
  have zl:b0 x/2≤b2 (T:ℝ):=by
    have zm:(b0 x/2)^2≤(T:ℝ):=by
      have zw:=b122 (b0 x^2)
      nlinarith
    calc b0 x/2
        = b2 ((b0 x/2)^2):=(b30 (by linarith)).symm
      _≤b2 (T:ℝ):=b15 zm
  have H:0<b0 x:=by linarith
  have J:0<b0 x^Erdos1081.alpha:=b4 H _
  have zn:(S_tail.ncard:ℝ)≤x/b0 x^Erdos1081.alpha:=by
    have zo:(S_tail.ncard:ℝ)≤6*x/b2 (T:ℝ):=
      tail_ncard_le x m.le T zk
    have zp:6*x/b2 (T:ℝ)≤12*x/b0 x:=by
      have zx:6*x/b2 (T:ℝ)≤6*x/(b0 x/2):=
        div_le_div_of_nonneg_left (by positivity) (by linarith) zl
      have zy:6*x/(b0 x/2)=12*x/b0 x:=by
        field_simp
        ring
      linarith
    have zq:12*x/b0 x≤x/b0 x^Erdos1081.alpha:=by
      have zz:12*b0 x^Erdos1081.alpha≤b0 x:=by
        calc 12*b0 x^Erdos1081.alpha
            ≤ b0 x^(2^(-(1:ℝ)/3):ℝ)*b0 x^Erdos1081.alpha:=
              mul_le_mul_of_nonneg_right v J.le
          _=b0 x^((2^(-(1:ℝ)/3):ℝ)+Erdos1081.alpha):=
              (b20 H _ _).symm
          _=b0 x^(1:ℝ):=by
              congr 1
              unfold Erdos1081.alpha
              ring
          _=b0 x:=b23 _
      rw [div_le_div_iff₀ H J]
      nlinarith
    exact le_trans zo (le_trans zp zq)
  set M:ℝ:=max C₁ C₂
  have zr:0<M:=lt_max_of_lt_left V
  have P:1≤b0 (b0 x):=by linarith
  have U:0<b0 (b0 x):=by linarith
  have p:0≤x/b0 x^Erdos1081.alpha:=(div_pos m J).le
  have h1:(S_sq.ncard:ℝ)≤x/b0 x^Erdos1081.alpha*b0 (b0 x)^M:=
    le_trans q (mul_le_mul_of_nonneg_left
      (b7 P (le_max_left C₁ C₂)) p)
  have h2:(S_nsq.ncard:ℝ)≤x/b0 x^Erdos1081.alpha*b0 (b0 x)^M:=
    le_trans t (mul_le_mul_of_nonneg_left
      (b7 P (le_max_right C₁ C₂)) p)
  have h3:(S_tail.ncard:ℝ)≤x/b0 x^Erdos1081.alpha*b0 (b0 x)^M:=by
    have zs:(1:ℝ)≤b0 (b0 x)^M:=by
      simpa using b7 P zr.le
    calc (S_tail.ncard:ℝ)
        ≤ x/b0 x^Erdos1081.alpha:=zn
      _=x/b0 x^Erdos1081.alpha*1:=(mul_one _).symm
      _≤x/b0 x^Erdos1081.alpha*b0 (b0 x)^M:=
          mul_le_mul_of_nonneg_left zs p
  have zt:(Erdos1081.A x:ℝ)≤
      3*(x/b0 x^Erdos1081.alpha*b0 (b0 x)^M):=by
    have zA:(Erdos1081.A x:ℝ)≤
        (S_sq.ncard:ℝ)+(S_nsq.ncard:ℝ)+(S_tail.ncard:ℝ):=by
      change (S_A.ncard:ℝ)≤_
      exact_mod_cast zj
    linarith
  have zu:0≤x/b0 x^Erdos1081.alpha*b0 (b0 x)^M:=
    mul_nonneg p (b6 U.le M)
  calc (Erdos1081.A x:ℝ)
      ≤ 3*(x/b0 x^Erdos1081.alpha*b0 (b0 x)^M):=zt
    _≤b0 (b0 x)*(x/b0 x^Erdos1081.alpha*b0 (b0 x)^M):=
        mul_le_mul_of_nonneg_right u zu
    _=x/b0 x^Erdos1081.alpha*
          (b0 (b0 x)^M*b0 (b0 x)^(1:ℝ)):=by
        rw [b23]
        ring
    _=x/b0 x^Erdos1081.alpha*b0 (b0 x)^(M+1):=by
        rw [b20 U]
end BG3
namespace BG2
open Real Finset
open scoped Classical
def H1:Prop:=
  (∀ X:ℕ,b1 20≤(X:ℝ)→
    ∑q∈(b50 1 X).filter Nat.Prime,(1:ℝ)/(q:ℝ)≤
      b0 (b0 (X:ℝ))+90)∧
  (∃ (sqfreePart:ℕ→ℕ) (chiNegDInt:ℕ→ℕ→ℤ),
    (∀ n,0< sqfreePart n)∧
    (∀ n,Squarefree (sqfreePart n))∧
    (∀ n,0<n→sqfreePart n∣n)∧
    (∀ D p:ℕ,0<D→p.Prime→¬ p∣D→
      jacobiSym (-(D:ℤ)) p=jacobiSym (-(sqfreePart D:ℤ)) p)∧
    (∀ d n,chiNegDInt d n=0∨chiNegDInt d n=1∨chiNegDInt d n= -1)∧
    (∀ d p:ℕ,Squarefree d→Odd p→chiNegDInt d p=jacobiSym (-(d:ℤ)) p)∧
    (∀ Y:ℝ,b1 (10^9:ℝ)≤Y→
      ∀ Z:ℕ,5000*b0 Y≤b0 (Z:ℝ)→
      (1/b0 (Z:ℝ))*(2*(b0 (4*Y))^2+40)≤1/((4*Y)*b2 (4*Y))→
      ∀ d:ℕ,Squarefree d→1≤d→(d:ℝ)≤Y→
          ∑q∈(b50 1 Z).filter Nat.Prime,(chiNegDInt d q:ℝ)/(q:ℝ)≤
            b0 (b0 (4*Y)+3)+9))
def H2:Prop:=
  (∀ X:ℕ,2≤X→
    b0 (b0 (X:ℝ)) - 2≤
      ∑p∈(b50 1 X).filter Nat.Prime,(1:ℝ)/(p:ℝ))∧
  (∀ (c₁ c₂ m₀:ℕ),1≤ c₁→1≤ c₂→1≤ m₀→Squarefree m₀→
    (∀ q∈m₀.primeFactors,¬ q∣c₁)→
    (∀ q∈m₀.primeFactors,jacobiSym (-(c₁*c₂:ℤ)) q=1)→
    ∀ (L:Finset ℕ) (z₀ M D:ℕ) (T:ℝ),
      (∀ ℓ∈L,ℓ.Prime∧3≤ℓ∧¬ ℓ∣c₁∧¬ ℓ∣c₂∧¬ ℓ∣m₀∧jacobiSym (-(c₁*c₂:ℤ)) ℓ=1∧ℓ≤z₀)→
      1≤z₀→1≤D→z₀^M≤D→0≤T→
      0<(∏ℓ∈L,(1+(2*(ℓ:ℝ) - 1)/(((ℓ:ℝ) - 1)^2))) -
        ((1:ℝ)/2)^M*(∏ℓ∈L,(1+2*((2*(ℓ:ℝ) - 1)/(((ℓ:ℝ) - 1)^2))))→
      let B:=⌊b2 T⌋₊
      let S:=(b50 1 B×ˢ b50 1 B).filter fun ab=>
        m₀∣ab.1^2*c₁^3+ab.2^2*c₂^3∧
        (ab.1:ℝ)^2*(c₁:ℝ)^3+(ab.2:ℝ)^2*(c₂:ℝ)^3≤T∧
        ∀ ℓ∈L,¬ ℓ∣ab.1^2*c₁^3+ab.2^2*c₂^3
      (S.card:ℝ)≤(2:ℝ)^m₀.primeFactors.card*
        ((Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)))/
          ((∏ℓ∈L,(1+(2*(ℓ:ℝ) - 1)/(((ℓ:ℝ) - 1)^2))) -
            ((1:ℝ)/2)^M*(∏ℓ∈L,(1+2*((2*(ℓ:ℝ) - 1)/(((ℓ:ℝ) - 1)^2)))))+
          50*(D:ℝ)^4*(b2 (T/(m₀:ℝ))+1)))
section Helpers
private lemma inv_sq_sum_le_one (N:ℕ):
    ∑n∈Icc 2 N,(1:ℝ)/((n:ℝ)^2)≤1:=by
  have a:∀ n∈Icc 2 N,(1:ℝ)/((n:ℝ)^2)≤1/((n:ℝ) - 1) - 1/(n:ℝ):=by
    intro n hn
    have c:(2:ℝ)≤n:=by exact_mod_cast (mem_Icc.mp hn).1
    have h1:(0:ℝ)<(n:ℝ) - 1:=by linarith
    have h2:(0:ℝ)<(n:ℝ):=by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne',div_le_div_iff₀ (by positivity) (mul_pos h1 h2)]
    nlinarith
  calc ∑n∈Icc 2 N,(1:ℝ)/((n:ℝ)^2)
      ≤ ∑n∈Icc 2 N,(1/((n:ℝ) - 1) - 1/(n:ℝ)):=sum_le_sum a
    _≤1:=by
      cases N with
      | zero=>simp
      | succ M=>
        cases M with
        | zero=>simp
        | succ K=>
          have b:∑n∈Icc 2 (K+2),(1/((n:ℝ) - 1) - 1/(n:ℝ))=
              1 - 1/((K+2:ℕ):ℝ):=by
            clear a
            induction K with
            | zero=>norm_num
            | succ k ih=>
              rw [show k+1+2=(k+2)+1 by omega,sum_Icc_succ_top (by omega),ih]
              push_cast
              ring
          rw [b]
          have:(0:ℝ)≤1/((K+2:ℕ):ℝ):=by positivity
          linarith
private lemma harmonic_le_one_add_log (N:ℕ) (hN:1≤N):
    ∑n∈Icc 1 N,(1:ℝ)/(n:ℝ)≤1+b0 (N:ℝ):=by
  induction N with
  | zero=>omega
  | succ k ih=>
    rcases k with _ | k
    · norm_num
    · rw [sum_Icc_succ_top (by omega)]
      have ih':=ih (by omega)
      have c:1/((k+2:ℕ):ℝ)≤
          b0 ((k+2:ℕ):ℝ) - b0 ((k+1:ℕ):ℝ):=by
        have b:(0:ℝ)<(k+1:ℕ):=by positivity
        have a:(0:ℝ)<(k+2:ℕ):=by positivity
        have h:=b12 (div_pos b a)
        rw [b28 b.ne' a.ne'] at h
        have d:((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ) - 1= -(1/((k+2:ℕ):ℝ)):=by
          field_simp [a.ne']
          push_cast; ring
        linarith
      linarith
private lemma prime_dvd_prod_primes_iff {s:Finset ℕ} (hs:∀ q∈s,q.Prime) {p:ℕ} (hp:p.Prime):
    p∣∏q∈s,q ↔ p∈s:=by
  constructor
  · intro h
    obtain ⟨q,hq,a⟩:=(hp.prime.dvd_finsetProd_iff _).mp h
    rwa [(b147 hp (hs q hq)).mp a]
  · intro h
    exact b82 _ h
private lemma squarefree_prod_primes (s:Finset ℕ) (hs:∀ q∈s,q.Prime):
    Squarefree (∏q∈s,q):=by
  induction s using b70 with
  | empty=>simp
  | insert p t hpt ih=>
    have hp:p.Prime:=hs p (mem_insert_self p t)
    have ht:∀ q∈t,q.Prime:=fun q hq=>hs q (mem_insert_of_mem hq)
    rw [b68 hpt]
    have a:Nat.Coprime p (∏q∈t,q):=
      Nat.Coprime.prod_right fun q hq=>
        (b113 hp (ht q hq)).mpr fun b=>hpt (b ▸ hq)
    exact (b148 a).mpr ⟨hp.squarefree,ih ht⟩
private lemma primeFactors_prod_primes (s:Finset ℕ) (hs:∀ q∈s,q.Prime):
    (∏q∈s,q).primeFactors=s:=by
  have a:=squarefree_prod_primes s hs
  ext q
  rw [b115]
  constructor
  · rintro ⟨hq,b,_⟩; exact (prime_dvd_prod_primes_iff hs hq).mp b
  · intro hq; exact ⟨hs q hq,(prime_dvd_prod_primes_iff hs (hs q hq)).mpr hq,a.ne_zero⟩
open Real Finset Set
private structure PartDInputs where
  sqfreePart:ℕ→ℕ
  sqfreePart_pos:∀ n,0< sqfreePart n
  sqfreePart_squarefree:∀ n,Squarefree (sqfreePart n)
  sqfreePart_dvd:∀ {n},0<n→sqfreePart n∣n
  jacobiSym_neg_eq_sqfreePart:∀ {D p:ℕ},0<D→p.Prime→¬ p∣D→
    jacobiSym (-(D:ℤ)) p=jacobiSym (-(sqfreePart D:ℤ)) p
  chiNegDInt:ℕ→ℕ→ℤ
  chiNegDInt_values:∀ d n,chiNegDInt d n=0∨chiNegDInt d n=1∨chiNegDInt d n= -1
  chiNegDInt_eq_jacobiSym_neg:∀ {d p:ℕ},Squarefree d→Odd p→
    chiNegDInt d p=jacobiSym (-(d:ℤ)) p
  mertens_upper_exact:∀ {X:ℕ},b1 20≤(X:ℝ)→
    ∑q∈(b50 1 X).filter Nat.Prime,(1:ℝ)/(q:ℝ)≤b0 (b0 (X:ℝ))+90
  all_d_char_prime_sum_bounds:∀ {Y:ℝ},b1 (10^9:ℝ)≤Y→
    ∀ {Z:ℕ},5000*b0 Y≤b0 (Z:ℝ)→
    (1/b0 (Z:ℝ))*(2*(b0 (4*Y))^2+40)≤1/((4*Y)*b2 (4*Y))→
    ∀ d:ℕ,Squarefree d→1≤d→(d:ℝ)≤Y→
        ∑q∈(b50 1 Z).filter Nat.Prime,(chiNegDInt d q:ℝ)/(q:ℝ)≤
          b0 (b0 (4*Y)+3)+9
  mertens_lower_Icc:∀ (X:ℕ),2≤X→
    b0 (b0 (X:ℝ)) - 2≤∑p∈(b50 1 X).filter Nat.Prime,(1:ℝ)/(p:ℝ)
  harmonic_le_one_add_log:∀ (N:ℕ),1≤N→
    ∑k∈b50 1 N,(1:ℝ)/(k:ℝ)≤1+b0 (N:ℝ)
  inv_sq_sum_le_one:∀ (N:ℕ),∑k∈b50 2 N,(1:ℝ)/((k:ℝ)^2)≤1
  squarefree_prod_primes:∀ (s:Finset ℕ),(∀ q∈s,q.Prime)→Squarefree (∏q∈s,q)
  primeFactors_prod_primes:∀ (s:Finset ℕ),(∀ q∈s,q.Prime)→(∏q∈s,q).primeFactors=s
  selberg_quad_upper_chernoff_gen:∀ {c₁ c₂ m₀:ℕ},1≤ c₁→1≤ c₂→
    1≤ m₀→Squarefree m₀→
    (∀ q∈m₀.primeFactors,¬ q∣c₁)→
    (∀ q∈m₀.primeFactors,jacobiSym (-(c₁*c₂:ℤ)) q=1)→
    ∀ {L:Finset ℕ} {z₀ M D:ℕ} {T:ℝ},
    (∀ ℓ∈L,ℓ.Prime∧3≤ℓ∧¬ ℓ∣c₁∧¬ ℓ∣c₂∧¬ ℓ∣m₀∧jacobiSym (-(c₁*c₂:ℤ)) ℓ=1∧ℓ≤z₀)→
    1≤z₀→1≤D→z₀^M≤D→0≤T→
    0<(∏ℓ∈L,(1+(2*(ℓ:ℝ) - 1)/(((ℓ:ℝ) - 1)^2))) -
      ((1:ℝ)/2)^M*(∏ℓ∈L,(1+2*((2*(ℓ:ℝ) - 1)/(((ℓ:ℝ) - 1)^2))))→
    let B:=⌊b2 T⌋₊
    let S:=(b50 1 B×ˢ b50 1 B).filter fun ab=>
      m₀∣ab.1^2*c₁^3+ab.2^2*c₂^3∧
      (ab.1:ℝ)^2*(c₁:ℝ)^3+(ab.2:ℝ)^2*(c₂:ℝ)^3≤T∧
      ∀ ℓ∈L,¬ ℓ∣ab.1^2*c₁^3+ab.2^2*c₂^3
    (S.card:ℝ)≤(2:ℝ)^m₀.primeFactors.card*
      ((Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)))/
        ((∏ℓ∈L,(1+(2*(ℓ:ℝ) - 1)/(((ℓ:ℝ) - 1)^2))) -
          ((1:ℝ)/2)^M*(∏ℓ∈L,(1+2*((2*(ℓ:ℝ) - 1)/(((ℓ:ℝ) - 1)^2)))))+
        50*(D:ℝ)^4*(b2 (T/(m₀:ℝ))+1))
private lemma even_padicValNat_of_jacobiSym_neg_one {p v₁ v₂:ℕ}
    (hp:p.Prime) (v:3≤p) (e:¬ p∣v₁) (w:¬ p∣v₂)
    (hJ:jacobiSym (-(v₁*v₂:ℤ)) p= -1):
    ∀ n:ℕ,0<n→∀ u₁ u₂:ℕ,n=u₁^2*v₁^3+u₂^2*v₂^3→
      Even (padicValNat p n):=by
  have:Fact p.Prime:=⟨hp⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro hn u₁ u₂ hneq
    by_cases b:p∣n
    · have c:p∣u₂:=by
        by_contra x
        have y:(v₁:ZMod p)≠0:=by rwa [Ne,b165]
        have f:(v₂:ZMod p)≠0:=by rwa [Ne,b165]
        have g:(u₂:ZMod p)≠0:=by rwa [Ne,b165]
        have i:((u₁:ZMod p)^2*(v₁:ZMod p)^3+(u₂:ZMod p)^2*(v₂:ZMod p)^3)=0:=by
          have h0:(n:ZMod p)=0:=(b165 n p).mpr b
          rw [hneq] at h0; push_cast at h0; exact h0
        set rZ:ZMod p:=((u₁:ZMod p)*(v₁:ZMod p)^2)/((u₂:ZMod p)*(v₂:ZMod p))
        have j:rZ^2= -((v₁:ZMod p)*(v₂:ZMod p)):=by
          dsimp only [rZ]
          have k:(u₂:ZMod p)*(v₂:ZMod p)≠0:=mul_ne_zero g f
          rw [div_pow,div_eq_iff (pow_ne_zero 2 k)]
          have a:(v₁:ZMod p)*((u₁:ZMod p)^2*(v₁:ZMod p)^3+
              (u₂:ZMod p)^2*(v₂:ZMod p)^3)=0:=by rw [i,mul_zero]
          linear_combination a
        have l:(p:ℤ)∣((rZ.val:ℤ)^2) - (-(v₁*v₂:ℤ)):=by
          rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; rw [b167,j]; ring
        have m:jacobiSym (-(v₁*v₂:ℤ)) p=jacobiSym ((rZ.val:ℤ)^2) p:=by
          have o:(-(v₁*v₂:ℤ)) % (p:ℤ)=((rZ.val:ℤ)^2) % (p:ℤ):=by
            symm; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd l)
          rw [jacobiSym.mod_left (-(v₁*v₂:ℤ)) p,o,←jacobiSym.mod_left]
        rw [m,jacobiSym.pow_left] at hJ
        have z:(0:ℤ)≤jacobiSym (rZ.val:ℤ) p^2:=sq_nonneg _
        omega
      have q:p∣u₁:=by
        obtain ⟨k₂,rfl⟩:=c
        have h1:p∣u₁^2*v₁^3:=by
          have h2:p∣(p*k₂)^2*v₂^3:=
            dvd_mul_of_dvd_left (dvd_pow (dvd_mul_right p k₂) (by norm_num)) _
          have h3:p∣u₁^2*v₁^3+(p*k₂)^2*v₂^3:=hneq ▸ b
          exact (Nat.dvd_add_left h2).mp h3
        rcases hp.dvd_mul.mp h1 with h | h
        · exact hp.dvd_of_dvd_pow h
        · exact absurd (hp.dvd_of_dvd_pow h) e
      obtain ⟨k₁,rfl⟩:=q
      obtain ⟨k₂,rfl⟩:=c
      set n':ℕ:=k₁^2*v₁^3+k₂^2*v₂^3
      have a:n=p^2*n':=by rw [hneq]; dsimp only [n']; ring
      have d:0<n':=by
        by_contra h0; push Not at h0
        have:n'=0:=by omega
        rw [this,mul_zero] at a; omega
      have t:n'<n:=by
        have A:4≤p^2:=by nlinarith
        nlinarith
      have u:=ih n' t d k₁ k₂ rfl
      rw [a,padicValNat.mul (pow_ne_zero 2 hp.ne_zero) d.ne',
          padicValNat.prime_pow 2]
      exact even_two.add u
    · rw [padicValNat.eq_zero_of_not_dvd b]; exact ⟨0,rfl⟩
private lemma log_le_four_rpow_quarter {Y:ℝ} (hY:1≤Y):
    b0 Y≤4*Y^(1/4:ℝ):=by
  have a:0<Y:=by linarith
  have hq:0<Y^(1/4:ℝ):=b4 a _
  have h1:=b12 hq
  rw [b38 a] at h1
  linarith
private lemma primePow_log_sum_le {Y:ℝ} (hY:1≤Y):
    ∑p∈(b50 1 ⌊Y⌋₊).filter Nat.Prime,
      ∑e∈(b50 1 (b135 2 ⌊Y⌋₊)).filter (fun e=>p^e≤⌊Y⌋₊),
        (e:ℝ)*b0 (p:ℝ)≤36*Y:=by
  set N:ℕ:=⌊Y⌋₊
  have j:(N:ℝ)≤Y:=b100 (by linarith)
  have f:0<Y:=by linarith
  set P:=(b50 1 N).filter Nat.Prime
  set E:=b135 2 N
  have l:∀ p∈P,
      ∑e∈(b50 1 E).filter (fun e=>p^e≤N),(e:ℝ)*b0 (p:ℝ)≤
        b0 (p:ℝ)+
          ∑e∈(b50 2 E).filter (fun e=>p^e≤N),(e:ℝ)*b0 (p:ℝ):=by
    intro p hp
    have g:p.Prime:=(b52.mp hp).2
    have m:0≤b0 (p:ℝ):=b16 (by exact_mod_cast g.one_le)
    have i:(b50 1 E).filter (fun e=>p^e≤N)⊆
        insert 1 ((b50 2 E).filter (fun e=>p^e≤N)):=by
      intro e he
      have hm:=b52.mp he
      have hi:=b51.mp hm.1
      by_cases a:e=1
      · subst a; exact b95 _ _
      · exact b83 (b52.mpr ⟨b51.mpr ⟨by omega,hi.2⟩,hm.2⟩)
    have n:1∉(b50 2 E).filter (fun e=>p^e≤N):=by
      intro h; have:=(b51.mp (b52.mp h).1).1; omega
    calc ∑e∈(b50 1 E).filter (fun e=>p^e≤N),(e:ℝ)*b0 (p:ℝ)
        ≤ ∑e∈insert 1 ((b50 2 E).filter (fun e=>p^e≤N)),(e:ℝ)*b0 (p:ℝ):=
          b57 i fun e _ _=>mul_nonneg (b99 e) m
      _=b0 (p:ℝ)+∑e∈(b50 2 E).filter (fun e=>p^e≤N),(e:ℝ)*b0 (p:ℝ):=by
          rw [b74 n,b121,one_mul]
  have o:∑p∈P,b0 (p:ℝ)≤2*Y:=by
    have q:P⊆Nat.primesLE N:=by
      intro p hp
      have hm:=b52.mp hp
      exact Nat.mem_primesLE.mpr ⟨(b51.mp hm.1).2,hm.2⟩
    have k:b0 4≤2:=by
      have h4:(4:ℝ)≤b1 2:=by
        have a:(2.5:ℝ)≤b1 1:=by linarith [b46]
        have b:(2.5:ℝ)^2≤b1 1^2:=pow_le_pow_left₀ (by norm_num) a 2
        rw [←b22] at b; norm_num at b⊢; linarith
      calc b0 4≤b0 (b1 2):=b3 (by norm_num) h4
        _=2:=b21 2
    calc ∑p∈P,b0 (p:ℝ)
        ≤ ∑p∈Nat.primesLE N,b0 (p:ℝ):=
          b57 q fun p hp _=>
            b16 (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
      _=Chebyshev.theta (N:ℝ):=(Chebyshev.theta_eq_sum_primesLE_log N).symm
      _≤b0 4*(N:ℝ):=Chebyshev.theta_le_log4_mul_x (b99 N)
      _≤2*Y:=by nlinarith [b99 (α:=ℝ) N,b16 (by norm_num:(1:ℝ)≤4)]
  have t:∑p∈P,∑e∈(b50 2 E).filter (fun e=>p^e≤N),(e:ℝ)*b0 (p:ℝ)≤34*Y:=by
    set S2:=P.filter (fun p=>p≤⌊b2 Y⌋₊)
    have u:∀ p∈P,p∉S2→
        ∑e∈(b50 2 E).filter (fun e=>p^e≤N),(e:ℝ)*b0 (p:ℝ)=0:=by
      intro p hp hnot
      have W:⌊b2 Y⌋₊<p:=by
        by_contra c; exact hnot (b52.mpr ⟨hp,by omega⟩)
      have v:(b50 2 E).filter (fun e=>p^e≤N)=∅:=by
        rw [Finset.filter_eq_empty_iff]
        intro e he c
        have w:2≤e:=(b51.mp he).1
        have x:p^2≤N:=(Nat.pow_le_pow_right (b52.mp hp).2.pos w).trans c
        have y:(p:ℝ)^2≤Y:=by
          have:((p^2:ℕ):ℝ)≤(N:ℝ):=b120.mpr x
          push_cast at this; linarith
        have z:(p:ℝ)≤b2 Y:=by
          rw [←b30 (b99 p)]; exact b15 y
        have:p≤⌊b2 Y⌋₊:=b102 z
        omega
      rw [v,Finset.sum_empty]
    have A:(E:ℝ)≤2*b0 Y:=by
      by_cases d:E=0
      · rw [d,Nat.cast_zero]; exact mul_nonneg (by norm_num) (b16 hY)
      · have za:1≤N:=by
          by_contra h0; have:N=0:=by omega
          dsimp only [E] at d; rw [this,Nat.log_zero_right] at d; exact d rfl
        have B:(2:ℕ)^E≤N:=Nat.pow_log_le_self 2 (by omega)
        have F:(2:ℝ)^E≤Y:=(by exact_mod_cast B:(2:ℝ)^E≤(N:ℝ)).trans j
        have zb:(E:ℝ)*b0 2≤b0 Y:=by
          calc (E:ℝ)*b0 2=b0 ((2:ℝ)^E):=(b24 2 E).symm
            _≤b0 Y:=b3 (by positivity) F
        have zc:(1/2:ℝ)≤b0 2:=by
          have G:b1 (1/2:ℝ)≤2:=by
            have b:b1 (1/2:ℝ)^2=b1 1:=by rw [←b22]; norm_num
            have a:b1 1<4:=by linarith [b43]
            nlinarith [b,a,b5 (1/2:ℝ)]
          exact (Real.le_log_iff_exp_le (by norm_num)).mpr G
        nlinarith [b99 (α:=ℝ) E]
    have H:∀ p∈S2,
        ∑e∈(b50 2 E).filter (fun e=>p^e≤N),(e:ℝ)*b0 (p:ℝ)≤
          2*(b0 Y)^2:=by
      intro p hp
      have g:p.Prime:=(b52.mp (b52.mp hp).1).2
      have J:∀ e∈(b50 2 E).filter (fun e=>p^e≤N),
          (e:ℝ)*b0 (p:ℝ)≤b0 Y:=by
        intro e he
        have c:p^e≤N:=(b52.mp he).2
        have M:(p:ℝ)^e≤Y:=(by exact_mod_cast c:(p:ℝ)^e≤(N:ℝ)).trans j
        calc (e:ℝ)*b0 (p:ℝ)=b0 ((p:ℝ)^e):=(b24 (p:ℝ) e).symm
          _≤b0 Y:=b3 (pow_pos (by exact_mod_cast g.pos) e) M
      have S:(((b50 2 E).filter (fun e=>p^e≤N)).card:ℝ)≤(E:ℝ):=by
        have h1:((b50 2 E).filter (fun e=>p^e≤N)).card≤(b50 1 E).card:=
          b67 ((b56 _ _).trans (Finset.Icc_subset_Icc (by omega) le_rfl))
        rw [b112] at h1; exact_mod_cast (by omega:((b50 2 E).filter (fun e=>p^e≤N)).card≤E)
      calc ∑e∈(b50 2 E).filter (fun e=>p^e≤N),(e:ℝ)*b0 (p:ℝ)
          ≤ ∑_e∈(b50 2 E).filter (fun e=>p^e≤N),b0 Y:=b54 J
        _=(((b50 2 E).filter (fun e=>p^e≤N)).card:ℝ)*b0 Y:=by
            rw [b59,nsmul_eq_mul]
        _≤(2*b0 Y)*b0 Y:=
            mul_le_mul_of_nonneg_right (S.trans A) (b16 hY)
        _=2*(b0 Y)^2:=by ring
    have T:(S2.card:ℝ)≤b2 Y:=by
      have i:S2⊆b50 1 ⌊b2 Y⌋₊:=fun p hp=>
        b51.mpr ⟨(b51.mp (b52.mp (b52.mp hp).1).1).1,
          (b52.mp hp).2⟩
      have h1:S2.card≤(b50 1 ⌊b2 Y⌋₊).card:=b67 i
      rw [b112] at h1
      exact (by exact_mod_cast (by omega:S2.card≤⌊b2 Y⌋₊):(S2.card:ℝ)≤(⌊b2 Y⌋₊:ℝ)).trans
        (b100 (b18 Y))
    have zd:b2 Y*(b0 Y)^2≤16*Y:=by
      have k:=log_le_four_rpow_quarter hY
      have ze:0≤b0 Y:=b16 hY
      have U:(b0 Y)^2≤16*b2 Y:=by
        have h1:(b0 Y)^2≤(4*Y^(1/4:ℝ))^2:=sq_le_sq' (by linarith [b6 f.le (1/4:ℝ)]) k
        have h2:(Y^(1/4:ℝ))^2=b2 Y:=by
          rw [←b17 (Y^(1/4:ℝ)) 2,←b9 f.le,b29]
          congr 1; norm_num
        nlinarith [h1,h2]
      have V:b2 Y*b2 Y=Y:=b42 f.le
      nlinarith [U,V,b18 Y]
    calc ∑p∈P,∑e∈(b50 2 E).filter (fun e=>p^e≤N),(e:ℝ)*b0 (p:ℝ)
        = ∑p∈S2,∑e∈(b50 2 E).filter (fun e=>p^e≤N),(e:ℝ)*b0 (p:ℝ):=
          (Finset.sum_subset (b56 _ P) u).symm
      _≤∑_p∈S2,(2*(b0 Y)^2):=b54 H
      _=(S2.card:ℝ)*(2*(b0 Y)^2):=by rw [b59,nsmul_eq_mul]
      _≤b2 Y*(2*(b0 Y)^2):=mul_le_mul_of_nonneg_right T (by positivity)
      _=2*(b2 Y*(b0 Y)^2):=by ring
      _≤2*(16*Y):=by linarith
      _≤34*Y:=by linarith
  calc ∑p∈P,∑e∈(b50 1 E).filter (fun e=>p^e≤N),(e:ℝ)*b0 (p:ℝ)
      ≤ ∑p∈P,(b0 (p:ℝ)+∑e∈(b50 2 E).filter (fun e=>p^e≤N),(e:ℝ)*b0 (p:ℝ)):=
        b54 l
    _=(∑p∈P,b0 (p:ℝ))+
          ∑p∈P,∑e∈(b50 2 E).filter (fun e=>p^e≤N),(e:ℝ)*b0 (p:ℝ):=
        b72
    _≤2*Y+34*Y:=add_le_add o t
    _=36*Y:=by ring
private noncomputable def gpFn (Lplus Lminus:Finset ℕ) (a:ℝ) (p e:ℕ):ℝ:=
  if e=0 then 1
  else if p∈Lplus then a
  else if p∈Lminus∧Odd e then 0
  else 1
private noncomputable def gFn (Lplus Lminus:Finset ℕ) (a:ℝ) (n:ℕ):ℝ:=
  if n=0 then 0 else ∏p∈n.primeFactors,gpFn Lplus Lminus a p (n.factorization p)
private lemma gpFn_nonneg {Lplus Lminus:Finset ℕ} {a:ℝ} (ha:0≤a) (p e:ℕ):
    0≤gpFn Lplus Lminus a p e:=by
  unfold gpFn; split_ifs<;>linarith
private lemma gpFn_le_two {Lplus Lminus:Finset ℕ} {a:ℝ} (ha:a≤2) (p e:ℕ):
    gpFn Lplus Lminus a p e≤2:=by
  unfold gpFn; split_ifs<;>linarith
private lemma gFn_nonneg {Lplus Lminus:Finset ℕ} {a:ℝ} (ha:0≤a) (n:ℕ):
    0≤gFn Lplus Lminus a n:=by
  unfold gFn; split_ifs
  · exact le_rfl
  · exact b88 fun p _=>gpFn_nonneg ha p _
private lemma gFn_one (Lplus Lminus:Finset ℕ) (a:ℝ):gFn Lplus Lminus a 1=1:=by
  simp [gFn]
private lemma gFn_mul_coprime {Lplus Lminus:Finset ℕ} {a:ℝ} {m k:ℕ}
    (hm:m≠0) (hk:k≠0) (b:m.Coprime k):
    gFn Lplus Lminus a (m*k)=gFn Lplus Lminus a m*gFn Lplus Lminus a k:=by
  unfold gFn
  rw [if_neg (mul_ne_zero hm hk),if_neg hm,if_neg hk]
  rw [b149 hm hk,Finset.prod_union b.disjoint_primeFactors]
  congr 1
  · refine b65 rfl fun p hp=>?_
    rw [Nat.factorization_mul hm hk,Finsupp.add_apply]
    have h0:k.factorization p=0:=
      Finsupp.notMem_support_iff.mp (fun h=>b73.mp b.disjoint_primeFactors hp (b117 k ▸ h))
    rw [h0,add_zero]
  · refine b65 rfl fun p hp=>?_
    rw [Nat.factorization_mul hm hk,Finsupp.add_apply]
    have h0:m.factorization p=0:=
      Finsupp.notMem_support_iff.mp (fun h=>Finset.disjoint_right.mp b.disjoint_primeFactors hp (b117 m ▸ h))
    rw [h0,zero_add]
private lemma gFn_prime_pow {Lplus Lminus:Finset ℕ} {a:ℝ} {p e:ℕ} (hp:p.Prime) (he:1≤e):
    gFn Lplus Lminus a (p^e)=gpFn Lplus Lminus a p e:=by
  unfold gFn
  rw [if_neg (pow_ne_zero e hp.ne_zero),Nat.primeFactors_pow p (by omega),hp.primeFactors,
      Finset.prod_singleton,hp.factorization_pow,Finsupp.single_eq_same]
private lemma gFn_le_self {Lplus Lminus:Finset ℕ} {a:ℝ} (b:0≤a) (c:a≤2)
    {n:ℕ} (hn:1≤n):gFn Lplus Lminus a n≤(n:ℝ):=by
  unfold gFn; rw [if_neg (by omega)]
  have h1:∏p∈n.primeFactors,gpFn Lplus Lminus a p (n.factorization p)≤
      ∏p∈n.primeFactors,(p:ℝ):=by
    refine b84 (fun p _=>gpFn_nonneg b p _) fun p hp=>?_
    have h2:(2:ℝ)≤(p:ℝ):=by exact_mod_cast (b103 hp).two_le
    exact (gpFn_le_two c p _).trans h2
  have h2:(∏p∈n.primeFactors,p)≤n:=by
    have d:(∏p∈n.primeFactors,p)∣n:=Nat.prod_primeFactors_dvd n
    exact b109 (by omega) d
  exact h1.trans (by rw [←b123]; exact_mod_cast h2)
private lemma mult_sum_upper {Lplus Lminus:Finset ℕ} (_hdisj:Disjoint Lplus Lminus)
    {a:ℝ} (ha1:1≤a) (y:a≤2) {x:ℝ} (hx:4≤x):
    let N:=⌊x⌋₊
    let P:=(b50 1 N).filter Nat.Prime
    ∑n∈b50 1 N,gFn Lplus Lminus a n≤
      (220*x/b0 x)*
        b1 (2+a*(∑p∈P∩Lplus,(1:ℝ)/(p:ℝ))+
          ∑p∈P \ (Lplus∪Lminus),(1:ℝ)/(p:ℝ)):=by
  intro N P
  have i:0≤a:=by linarith
  have zj:1≤N:=b102 (by norm_num; linarith)
  have W:(N:ℝ)≤x:=b100 (by linarith)
  have Y:0<b0 x:=b8 (by linarith)
  have zk:∑n∈b50 1 N,gFn Lplus Lminus a n*b0 (n:ℝ)≤
      72*x*∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ):=by
    have zl:∀ n∈b50 1 N,
        gFn Lplus Lminus a n*b0 (n:ℝ)=
          ∑p∈n.primeFactors,gFn Lplus Lminus a n*((n.factorization p:ℝ)*b0 (p:ℝ)):=by
      intro n hn
      have zm:n≠0:=by have:=(b51.mp hn).1; omega
      have zn:=b136 zm
      have zo:b0 (n:ℝ)=∑p∈n.primeFactors,(n.factorization p:ℝ)*b0 (p:ℝ):=by
        conv_lhs=>rw [←zn]
        rw [Finsupp.prod,b117 n,b123,Real.log_prod]
        · refine b55 rfl fun p _=>by rw [b130,b24]
        · intro p hp; exact b131 (R:=ℝ).mpr (pow_ne_zero _ (b103 hp).ne_zero)
      rw [zo,b53]
    have zp:∑n∈b50 1 N,∑p∈n.primeFactors,
          gFn Lplus Lminus a n*((n.factorization p:ℝ)*b0 (p:ℝ))=
        ∑np∈(b50 1 N).sigma (fun n=>n.primeFactors),
          gFn Lplus Lminus a np.1*((np.1.factorization np.2:ℝ)*b0 (np.2:ℝ)):=
      Finset.sum_sigma' (b50 1 N) (fun n=>n.primeFactors)
        (fun n p=>gFn Lplus Lminus a n*((n.factorization p:ℝ)*b0 (p:ℝ)))
    rw [b55 rfl zl,zp]
    let dom:=(b50 1 N).sigma (fun n=>n.primeFactors)
    let cod:=(b50 1 N).sigma fun m=>
      ((b50 1 (N/m)).filter Nat.Prime).sigma fun p=>
        (b50 1 (b135 2 (N/m))).filter fun e=>p^e≤N/m
    let φ:(Σ _:ℕ,ℕ)→(Σ _:ℕ,Σ _:ℕ,ℕ):=fun np=>
      ⟨np.1/np.2^(np.1.factorization np.2),⟨np.2,np.1.factorization np.2⟩⟩
    have zq:∀ np∈dom,φ np∈cod:=by
      intro ⟨n,p⟩ c
      rw [Finset.mem_sigma] at c
      have za:0<n:=(b51.mp c.1).1
      have zb:n≤N:=(b51.mp c.1).2
      have b:p.Prime:=b103 c.2
      set e:=n.factorization p
      have z:1≤e:=b107 (Finsupp.mem_support_iff.mp (b117 n ▸ c.2))
      have zr:p^e∣n:=b132 n p
      set m:=n/p^e
      have o:p^e*m=n:=b119 zr
      have d:0< m:=b107 fun h0=>by rw [h0,mul_zero] at o; omega
      have q:m≤N:=(Nat.div_le_self n _).trans zb
      have A:p^e≤N/m:=(Nat.le_div_iff_mul_le d).mpr (o.le.trans zb)
      have zs:p≤N/m:=(le_self_pow₀ b.pos (by omega:e≠0)).trans A
      have zt:e≤b135 2 (N/m):=by
        have zu:2^e≤N/m:=(Nat.pow_le_pow_left b.two_le e).trans A
        exact Nat.le_log_of_pow_le (by norm_num) zu
      simp only [cod,φ,Finset.mem_sigma,b52,b51]
      exact ⟨⟨d,q⟩,⟨⟨b.pos,zs⟩,b⟩,⟨z,zt⟩,A⟩
    have zv:∀ x₁∈dom,∀ x₂∈dom,φ x₁=φ x₂→x₁=x₂:=by
      intro ⟨n₁,p₁⟩ h1 ⟨n₂,p₂⟩ h2 hEq
      simp only [φ,Sigma.mk.inj_iff] at hEq
      have zw:p₁=p₂:=by
        have:=eq_of_heq hEq.2
        exact (Sigma.mk.inj_iff.mp this).1
      subst zw
      have zx:n₁.factorization p₁=n₂.factorization p₁:=by
        have:=eq_of_heq hEq.2
        exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
      have zy:n₁/p₁^(n₁.factorization p₁)=n₂/p₁^(n₂.factorization p₁):=hEq.1
      have zz:p₁^(n₁.factorization p₁)*(n₁/p₁^(n₁.factorization p₁))=n₁:=
        b119 (b132 n₁ p₁)
      have zA:p₁^(n₂.factorization p₁)*(n₂/p₁^(n₂.factorization p₁))=n₂:=
        b119 (b132 n₂ p₁)
      have zB:n₁=n₂:=by rw [←zz,←zA,zy,zx]
      subst zB; rfl
    let F:(Σ _:ℕ,Σ _:ℕ,ℕ)→ℝ:=fun mpe=>
      2*gFn Lplus Lminus a mpe.1*((mpe.2.2:ℝ)*b0 (mpe.2.1:ℝ))
    have zC:∀ t∈cod,0≤F t:=by
      intro ⟨m,p,e⟩ ht
      simp only [cod,Finset.mem_sigma,b52] at ht
      have b:p.Prime:=ht.2.1.2
      exact mul_nonneg (mul_nonneg (by norm_num) (gFn_nonneg i m))
        (mul_nonneg (b99 e) (b16 (by exact_mod_cast b.one_le)))
    have zD:∀ np∈dom,
        gFn Lplus Lminus a np.1*((np.1.factorization np.2:ℝ)*b0 (np.2:ℝ))≤F (φ np):=by
      intro ⟨n,p⟩ c
      rw [Finset.mem_sigma] at c
      have za:0<n:=(b51.mp c.1).1
      have b:p.Prime:=b103 c.2
      set e:=n.factorization p
      have z:1≤e:=b107 (Finsupp.mem_support_iff.mp (b117 n ▸ c.2))
      set m:=n/p^e
      have o:p^e*m=n:=b119 (b132 n p)
      have d:0< m:=b107 fun h0=>by rw [h0,mul_zero] at o; omega
      have zE:¬ p∣m:=Nat.not_dvd_ordCompl b za.ne'
      have zF:(p^e).Coprime m:=(b.coprime_iff_not_dvd.mpr zE).pow_left e
      have zG:gFn Lplus Lminus a n=gpFn Lplus Lminus a p e*gFn Lplus Lminus a m:=by
        rw [←o,gFn_mul_coprime (pow_ne_zero e b.ne_zero) d.ne' zF,gFn_prime_pow b z]
      dsimp only [F,φ]
      rw [zG]
      have zH:0≤(e:ℝ)*b0 (p:ℝ):=
        mul_nonneg (b99 e) (b16 (by exact_mod_cast b.one_le))
      have zI:gpFn Lplus Lminus a p e≤2:=gpFn_le_two y p e
      have zJ:0≤gFn Lplus Lminus a m:=gFn_nonneg i m
      change gpFn Lplus Lminus a p e*gFn Lplus Lminus a m*((e:ℝ)*b0 (p:ℝ))≤
        2*gFn Lplus Lminus a m*((e:ℝ)*b0 (p:ℝ))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right zI zJ) zH
    calc ∑np∈dom,gFn Lplus Lminus a np.1*((np.1.factorization np.2:ℝ)*b0 (np.2:ℝ))
        ≤ ∑np∈dom,F (φ np):=b54 zD
      _=∑t∈dom.image φ,F t:=(b85 zv).symm
      _≤∑t∈cod,F t:=b57
            (Finset.image_subset_iff.mpr zq) fun t ht _=>zC t ht
      _=∑m∈b50 1 N,(2*gFn Lplus Lminus a m)*
            (∑p∈(b50 1 (N/m)).filter Nat.Prime,
              ∑e∈(b50 1 (b135 2 (N/m))).filter (fun e=>p^e≤N/m),
                (e:ℝ)*b0 (p:ℝ)):=by
            simp only [cod,F,Finset.sum_sigma,b53]
      _≤∑m∈b50 1 N,(2*gFn Lplus Lminus a m)*(36*(x/(m:ℝ))):=by
            refine b54 fun m hm=>?_
            have d:0< m:=(b51.mp hm).1
            have q:m≤N:=(b51.mp hm).2
            have zK:1≤x/(m:ℝ):=(one_le_div (by positivity)).mpr ((b120.mpr q).trans W)
            have zL:⌊x/(m:ℝ)⌋₊=N/m:=by
              refine (Nat.floor_eq_iff (by positivity)).mpr ⟨?_,?_⟩
              · have zc:((N/m:ℕ):ℝ)*(m:ℝ)≤(N:ℝ):=by
                  exact_mod_cast b137 N m
                rw [le_div_iff₀ (by positivity)]; exact zc.trans W
              · rw [div_lt_iff₀ (by positivity)]
                have zM:x<(N:ℝ)+1:=Nat.lt_floor_add_one x
                have o:N+1≤(N/m+1)*m:=by
                  have h1:=Nat.lt_div_mul_add d (a:=N)
                  rw [add_mul,one_mul]; omega
                have zN:(N:ℝ)+1≤(((N/m:ℕ):ℝ)+1)*(m:ℝ):=by exact_mod_cast o
                linarith only [zM,zN]
            have zd:=primePow_log_sum_le zK
            rw [zL] at zd
            exact mul_le_mul_of_nonneg_left zd (mul_nonneg (by norm_num) (gFn_nonneg i m))
      _=72*x*∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ):=by
            rw [b53]; refine b55 rfl fun m _=>by ring
  have zO:∑n∈b50 1 N,gFn Lplus Lminus a n≤
      (220*x/b0 x)*∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ):=by
    set M:=⌊x^(1/3:ℝ)⌋₊
    set S_lo:=(b50 1 N).filter (fun n=>n≤M)
    set S_hi:=(b50 1 N).filter (fun n=>¬ n≤M)
    have zP:∑n∈b50 1 N,gFn Lplus Lminus a n=
        (∑n∈S_lo,gFn Lplus Lminus a n)+∑n∈S_hi,gFn Lplus Lminus a n:=
      (b96 _ _ _).symm
    have hlo:∑n∈S_lo,gFn Lplus Lminus a n≤3*x/b0 x:=by
      have zQ:(S_lo.card:ℝ)≤x^(1/3:ℝ):=by
        have B:S_lo⊆b50 1 M:=fun n hn=>
          b51.mpr ⟨(b51.mp (b52.mp hn).1).1,(b52.mp hn).2⟩
        have h1:=b67 B
        rw [b112] at h1
        exact (by exact_mod_cast (by omega:S_lo.card≤M):(S_lo.card:ℝ)≤(M:ℝ)).trans
          (b100 (b6 (by linarith) _))
      have G:∀ n∈S_lo,gFn Lplus Lminus a n≤x^(1/3:ℝ):=fun n hn=>
        (gFn_le_self i y (b51.mp (b52.mp hn).1).1).trans
          ((b120.mpr (b52.mp hn).2).trans (b100 (b6 (by linarith) _)))
      have zR:b0 x≤3*x^(1/3:ℝ):=by
        have h1:=b12 (b4 (by linarith:0<x) (1/3:ℝ))
        rw [b38 (by linarith)] at h1; linarith
      have zS:(x^(1/3:ℝ))^2*x^(1/3:ℝ)=x:=by
        rw [←pow_succ,←b17 (x^(1/3:ℝ)) 3,←b9 (by linarith)]
        norm_num
      calc ∑n∈S_lo,gFn Lplus Lminus a n
          ≤ ∑_n∈S_lo,x^(1/3:ℝ):=b54 G
        _=(S_lo.card:ℝ)*x^(1/3:ℝ):=by rw [b59,nsmul_eq_mul]
        _≤x^(1/3:ℝ)*x^(1/3:ℝ):=
            mul_le_mul_of_nonneg_right zQ (b6 (by linarith) _)
        _≤3*x/b0 x:=by
            rw [le_div_iff₀ Y]
            have h1:(x^(1/3:ℝ)*x^(1/3:ℝ))*b0 x≤
                (x^(1/3:ℝ)*x^(1/3:ℝ))*(3*x^(1/3:ℝ)):=
              mul_le_mul_of_nonneg_left zR (by positivity)
            nlinarith [h1,zS]
    have hhi:∑n∈S_hi,gFn Lplus Lminus a n≤
        (216*x/b0 x)*∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ):=by
      have G:∀ n∈S_hi,(b0 x/3)*gFn Lplus Lminus a n≤
          gFn Lplus Lminus a n*b0 (n:ℝ):=by
        intro n hn
        have zT:M<n:=Nat.lt_of_not_ge (b52.mp hn).2
        have zU:x^(1/3:ℝ)<(n:ℝ):=(Nat.lt_floor_add_one _).trans_le (by exact_mod_cast zT)
        have u32:b0 x/3≤b0 (n:ℝ):=by
          have h1:=b3 (b4 (by linarith) _) zU.le
          rw [b38 (by linarith)] at h1; linarith
        nlinarith [gFn_nonneg (Lplus:=Lplus) (Lminus:=Lminus) i n]
      have h1:(b0 x/3)*∑n∈S_hi,gFn Lplus Lminus a n≤
          ∑n∈b50 1 N,gFn Lplus Lminus a n*b0 (n:ℝ):=by
        calc (b0 x/3)*∑n∈S_hi,gFn Lplus Lminus a n
            = ∑n∈S_hi,(b0 x/3)*gFn Lplus Lminus a n:=b53 _ _ _
          _≤∑n∈S_hi,gFn Lplus Lminus a n*b0 (n:ℝ):=b54 G
          _≤∑n∈b50 1 N,gFn Lplus Lminus a n*b0 (n:ℝ):=
              b57 (b56 _ _) fun n hn _=>
                mul_nonneg (gFn_nonneg i n) (b16 (by exact_mod_cast (b51.mp hn).1))
      have h2:=h1.trans zk
      have h3:(∑n∈S_hi,gFn Lplus Lminus a n)*b0 x≤
          216*x*∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ):=by linarith
      calc ∑n∈S_hi,gFn Lplus Lminus a n
          ≤ (216*x*∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ))/b0 x:=
            (le_div_iff₀ Y).mpr h3
        _=(216*x/b0 x)*∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ):=by ring
    have u33:(1:ℝ)≤∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ):=by
      have zV:1∈b50 1 N:=b51.mpr ⟨le_rfl,zj⟩
      have zW:=Finset.single_le_sum (f:=fun m=>gFn Lplus Lminus a m/(m:ℝ))
        (fun m _=>div_nonneg (gFn_nonneg (Lplus:=Lplus) (Lminus:=Lminus) i m) (b99 m)) zV
      simpa [gFn_one] using zW
    rw [zP]
    have u34:3*x/b0 x≤(4*x/b0 x)*∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ):=by
      have u35:0≤x/b0 x:=by positivity
      rw [show 3*x/b0 x=3*(x/b0 x) by ring,
          show 4*x/b0 x=4*(x/b0 x) by ring]
      nlinarith
    have u36:(4*x/b0 x)*∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ)+
        (216*x/b0 x)*∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ)=
        (220*x/b0 x)*∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ):=by ring
    linarith
  have zX:∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ)≤
      b1 (2+a*(∑p∈P∩Lplus,(1:ℝ)/(p:ℝ))+
        ∑p∈P \ (Lplus∪Lminus),(1:ℝ)/(p:ℝ)):=by
    set E:=b135 2 N
    let fMap:ℕ→(P→Fin (E+1)):=fun m p=>
      if h:m.factorization p.1<E+1 then ⟨m.factorization p.1,h⟩ else ⟨0,Nat.zero_lt_succ E⟩
    have H:∀ m∈b50 1 N,∀ p:P,(fMap m p).val=m.factorization p.1:=by
      intro m hm ⟨p,hp⟩
      have d:0< m:=(b51.mp hm).1
      have q:m≤N:=(b51.mp hm).2
      have b:p.Prime:=(b52.mp hp).2
      have zc:m.factorization p≤E:=by
        have h1:2^(m.factorization p)≤ m:=
          (Nat.pow_le_pow_left b.two_le _).trans (b109 d (b132 m p))
        exact Nat.le_log_of_pow_le (by norm_num) (h1.trans q)
      dsimp only [fMap]; rw [dif_pos (by omega)]
    have zY:∀ m₁∈b50 1 N,∀ m₂∈b50 1 N,fMap m₁=fMap m₂→m₁=m₂:=by
      intro m₁ hm1 m₂ hm2 hEq
      have ze:0< m₁:=(b51.mp hm1).1
      have zf:0< m₂:=(b51.mp hm2).1
      have zZ:m₁≤N:=(b51.mp hm1).2
      have u0:m₂≤N:=(b51.mp hm2).2
      rw [←b136 ze.ne',←b136 zf.ne']
      have u1:m₁.factorization=m₂.factorization:=by
        ext p
        by_cases hp:p.Prime∧p≤N
        · have J:p∈P:=b52.mpr ⟨b51.mpr ⟨hp.1.pos,hp.2⟩,hp.1⟩
          have h1:=congrArg (fun g=>(g ⟨p,J⟩).val) hEq
          rwa [H m₁ hm1 ⟨p,J⟩,H m₂ hm2 ⟨p,J⟩] at h1
        · have u2:m₁.factorization p=0:=by
            by_contra S
            have u:p∈m₁.primeFactors:=b117 m₁ ▸ Finsupp.mem_support_iff.mpr S
            exact hp ⟨b103 u,(b109 ze (b116 u)).trans zZ⟩
          have u3:m₂.factorization p=0:=by
            by_contra S
            have u:p∈m₂.primeFactors:=b117 m₂ ▸ Finsupp.mem_support_iff.mpr S
            exact hp ⟨b103 u,(b109 zf (b116 u)).trans u0⟩
          rw [u2,u3]
      rw [u1]
    have u4:∀ m∈b50 1 N,
        gFn Lplus Lminus a m/(m:ℝ)=
          ∏p:P,gpFn Lplus Lminus a p.1 (fMap m p).val/((p.1:ℝ)^(fMap m p).val):=by
      intro m hm
      have d:0< m:=(b51.mp hm).1
      have q:m≤N:=(b51.mp hm).2
      have B:m.primeFactors⊆P:=fun p hp=>
        b52.mpr ⟨b51.mpr ⟨(b103 hp).pos,
          (b109 d (b116 hp)).trans q⟩,b103 hp⟩
      have h1:∏p:P,gpFn Lplus Lminus a p.1 (fMap m p).val/((p.1:ℝ)^(fMap m p).val)=
          ∏p∈P,gpFn Lplus Lminus a p (m.factorization p)/((p:ℝ)^(m.factorization p)):=by
        rw [←Finset.prod_coe_sort P]
        refine b65 rfl fun p _=>by rw [H m hm p]
      rw [h1]
      have h2:∏p∈P,gpFn Lplus Lminus a p (m.factorization p)/((p:ℝ)^(m.factorization p))=
          ∏p∈m.primeFactors,gpFn Lplus Lminus a p (m.factorization p)/((p:ℝ)^(m.factorization p)):=by
        symm
        refine Finset.prod_subset B fun p _ hpnot=>?_
        have h0:m.factorization p=0:=Finsupp.notMem_support_iff.mp (b117 m ▸ hpnot)
        simp [h0,gpFn]
      rw [h2,b89]
      congr 1
      · unfold gFn; rw [if_neg d.ne']
      · conv_lhs=>rw [←b136 d.ne']
        rw [Finsupp.prod,b117 m,b123]
        refine b65 rfl fun p _=>by rw [b130]
    have u5:∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ)≤
        ∏p∈P,(1+∑e∈b50 1 E,gpFn Lplus Lminus a p e/(p:ℝ)^e):=by
      have h1:∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ)≤
          ∑f:P→Fin (E+1),∏p:P,gpFn Lplus Lminus a p.1 (f p).val/((p.1:ℝ)^(f p).val):=by
        rw [b55 rfl u4,
            ←b85 (f:=fun f:P→Fin (E+1)=>∏p:P,gpFn Lplus Lminus a p.1 (f p).val/((p.1:ℝ)^(f p).val)) zY]
        exact b57 (Finset.subset_univ _) fun f _ _=>
          b88 fun p _=>div_nonneg (gpFn_nonneg i _ _) (pow_nonneg (b99 _) _)
      have u6:(∏p:P,∑e:Fin (E+1),gpFn Lplus Lminus a p.1 e.val/((p.1:ℝ)^e.val))=
          ∑f:P→Fin (E+1),∏p:P,gpFn Lplus Lminus a p.1 (f p).val/((p.1:ℝ)^(f p).val):=
        Fintype.prod_sum (fun (p:P) (e:Fin (E+1))=>gpFn Lplus Lminus a p.1 e.val/((p.1:ℝ)^e.val))
      rw [←u6] at h1
      have u7:(∏p:P,∑e:Fin (E+1),gpFn Lplus Lminus a p.1 e.val/((p.1:ℝ)^e.val))=
          ∏p∈P,∑e:Fin (E+1),gpFn Lplus Lminus a p e.val/((p:ℝ)^e.val):=
        Finset.prod_coe_sort P (fun p=>∑e:Fin (E+1),gpFn Lplus Lminus a p e.val/((p:ℝ)^e.val))
      rw [u7] at h1
      refine h1.trans (le_of_eq (b65 rfl fun p _=>?_))
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero,pow_zero,div_one,gpFn,↓reduceIte]
      congr 1
      refine b66 (fun (e:Fin E) _=>e.val+1)
        (fun e _=>b51.mpr ⟨by omega,by omega⟩)
        (fun e₁ _ e₂ _ h=>Fin.ext (by omega))
        (fun k hk=>⟨⟨k - 1,by have:=b51.mp hk; omega⟩,b90 _,by dsimp only; have:=b51.mp hk; omega⟩)
        (fun e _=>by simp)
    have T:∀ (p:ℕ),2≤p→
        ∑e∈b50 1 E,(1:ℝ)/((p:ℝ)^e)≤1/((p:ℝ) - 1):=by
      intro p l
      have zg:(2:ℝ)≤(p:ℝ):=by exact_mod_cast l
      have u8:∑e∈b50 1 E,(1:ℝ)/((p:ℝ)^e)=
          (p:ℝ)⁻¹*∑k∈Finset.range E,((p:ℝ)⁻¹)^k:=by
        rw [b53]
        refine b66 (fun e _=>e - 1)
          (fun e he=>b69.mpr (by have:=b51.mp he; omega))
          (fun e₁ h1 e₂ h2 h=>by have:=b51.mp h1; have:=b51.mp h2; omega)
          (fun k hk=>⟨k+1,b51.mpr ⟨by omega,by have:=b69.mp hk; omega⟩,by omega⟩)
          (fun e he=>by
            have he1:1≤e:=(b51.mp he).1
            rw [←pow_succ',show e - 1+1=e by omega,one_div,inv_pow])
      rw [u8,geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith)))]
      have u9:(1:ℝ) - (p:ℝ)⁻¹^E≤1:=by
        have:0≤(p:ℝ)⁻¹^E:=pow_nonneg (by positivity) E
        linarith
      have h1:(p:ℝ)⁻¹*(((p:ℝ)⁻¹^E - 1)/((p:ℝ)⁻¹ - 1))=
          (1 - (p:ℝ)⁻¹^E)/((p:ℝ) - 1):=by
        have zh:(p:ℝ)≠0:=by linarith
        have u10:(p:ℝ) - 1≠0:=by linarith
        have u11:(1:ℝ) - (p:ℝ)≠0:=by linarith
        have u12:(p:ℝ)⁻¹ - 1=(1 - (p:ℝ))/(p:ℝ):=by field_simp [zh]
        rw [u12]
        field_simp [zh,u10,u11]; ring
      rw [h1]
      exact div_le_div_of_nonneg_right u9 (by linarith)
    have u13:∀ (p:ℕ),2≤p→
        ∑e∈b50 2 E,(1:ℝ)/((p:ℝ)^e)≤1/((p:ℝ)*((p:ℝ) - 1)):=by
      intro p l
      have zg:(2:ℝ)≤(p:ℝ):=by exact_mod_cast l
      have h1:∑e∈b50 2 E,(1:ℝ)/((p:ℝ)^e)≤
          (1/(p:ℝ))*∑e∈b50 1 E,(1:ℝ)/((p:ℝ)^e):=by
        rw [b53]
        have u14:∑e∈b50 2 E,(1:ℝ)/((p:ℝ)^e)=
            ∑k∈b50 1 (E - 1),(1/(p:ℝ))*(1/((p:ℝ)^k)):=by
          refine b66 (fun e _=>e - 1)
            (fun e he=>b51.mpr (by have:=b51.mp he; omega))
            (fun e₁ h1 e₂ h2 h=>by have:=b51.mp h1; have:=b51.mp h2; omega)
            (fun k hk=>⟨k+1,b51.mpr (by have:=b51.mp hk; omega),by omega⟩)
            (fun e he=>by
              have he2:2≤e:=(b51.mp he).1
              rw [one_div_mul_one_div,←pow_succ',show e - 1+1=e by omega])
        rw [u14]
        exact b57 (Finset.Icc_subset_Icc le_rfl (Nat.sub_le E 1))
          fun k _ _=>by positivity
      calc ∑e∈b50 2 E,(1:ℝ)/((p:ℝ)^e)
          ≤ (1/(p:ℝ))*(1/((p:ℝ) - 1)):=h1.trans (mul_le_mul_of_nonneg_left (T p l) (by positivity))
        _=1/((p:ℝ)*((p:ℝ) - 1)):= one_div_mul_one_div _ _
    let expTerm:ℕ→ℝ:=fun p=>
      (if p∈Lplus then a/(p:ℝ) else if p∈Lminus then 0 else 1/(p:ℝ))+
        2/((p:ℝ)*((p:ℝ) - 1))
    have u15:∀ p∈P,
        1+∑e∈b50 1 E,gpFn Lplus Lminus a p e/(p:ℝ)^e≤b1 (expTerm p):=by
      intro p hp
      have b:p.Prime:=(b52.mp hp).2
      have l:2≤p:=b.two_le
      have zg:(2:ℝ)≤(p:ℝ):=by exact_mod_cast l
      have zi:(1:ℝ)/((p:ℝ) - 1)=1/(p:ℝ)+1/((p:ℝ)*((p:ℝ) - 1)):=by
        field_simp [(by linarith:(p:ℝ)≠0),(by linarith:(p:ℝ) - 1≠0)]; ring
      have u39:∑e∈b50 1 E,gpFn Lplus Lminus a p e/(p:ℝ)^e≤expTerm p:=by
        dsimp only [expTerm]
        by_cases v:p∈Lplus
        · rw [if_pos v]
          have h1:∑e∈b50 1 E,gpFn Lplus Lminus a p e/(p:ℝ)^e=
              a*∑e∈b50 1 E,(1:ℝ)/(p:ℝ)^e:=by
            rw [b53]; refine b55 rfl fun e he=>?_
            have U:e≠0:=by have:=(b51.mp he).1; omega
            simp only [gpFn,U,↓reduceIte,v]; ring
          rw [h1]
          have hg:=mul_le_mul_of_nonneg_left (T p l) i
          rw [zi,mul_add,mul_one_div] at hg
          have h2:a*(1/((p:ℝ)*((p:ℝ) - 1)))≤2/((p:ℝ)*((p:ℝ) - 1)):=by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right y (by nlinarith)
          linarith
        · rw [if_neg v]
          by_cases w:p∈Lminus
          · rw [if_pos w,zero_add]
            have h1:∑e∈b50 1 E,gpFn Lplus Lminus a p e/(p:ℝ)^e≤
                ∑e∈b50 2 E,(1:ℝ)/(p:ℝ)^e:=by
              by_cases hE0:E=0
              · simp [hE0]
              · have h1m:1∈b50 1 E:=b51.mpr ⟨le_rfl,by omega⟩
                have u18:gpFn Lplus Lminus a p 1/(p:ℝ)^1=0:=by
                  simp [gpFn,v,w,odd_one]
                have V:(b50 1 E).erase 1=b50 2 E:=by
                  ext k; simp only [Finset.mem_erase,b51]; omega
                rw [←Finset.add_sum_erase _ _ h1m,u18,zero_add,V]
                refine b54 fun e _=>?_
                have u19:gpFn Lplus Lminus a p e≤1:=by
                  unfold gpFn; split_ifs<;>linarith
                exact div_le_div_of_nonneg_right u19 (pow_nonneg (by positivity) e)
            have hg2:=u13 p l
            have hnn:0≤1/((p:ℝ)*((p:ℝ) - 1)):=div_nonneg (by norm_num) (by nlinarith)
            have u20:1/((p:ℝ)*((p:ℝ) - 1))≤2/((p:ℝ)*((p:ℝ) - 1)):=
              div_le_div_of_nonneg_right (by norm_num) (by nlinarith)
            linarith
          · rw [if_neg w]
            have h1:∑e∈b50 1 E,gpFn Lplus Lminus a p e/(p:ℝ)^e=
                ∑e∈b50 1 E,(1:ℝ)/(p:ℝ)^e:=by
              refine b55 rfl fun e he=>?_
              have U:e≠0:=by have:=(b51.mp he).1; omega
              simp [gpFn,U,v,w]
            rw [h1]
            have hg:=T p l
            rw [zi] at hg
            have u20:1/((p:ℝ)*((p:ℝ) - 1))≤2/((p:ℝ)*((p:ℝ) - 1)):=
              div_le_div_of_nonneg_right (by norm_num) (by nlinarith)
            linarith
      calc 1+∑e∈b50 1 E,gpFn Lplus Lminus a p e/(p:ℝ)^e
          ≤ expTerm p+1:=by linarith
        _≤b1 (expTerm p):=b13 _
    have u21:∑p∈P,expTerm p≤
        2+a*(∑p∈P∩Lplus,(1:ℝ)/(p:ℝ))+
          ∑p∈P \ (Lplus∪Lminus),(1:ℝ)/(p:ℝ):=by
      simp only [expTerm,b72]
      have u42:∑p∈P,(2:ℝ)/((p:ℝ)*((p:ℝ) - 1))≤2:=by
        have u22:P⊆b50 2 N:=fun p hp=>
          b51.mpr ⟨(b52.mp hp).2.two_le,(b51.mp (b52.mp hp).1).2⟩
        have u23:∀ M:ℕ,∑k∈b50 2 M,(1:ℝ)/((k:ℝ)*((k:ℝ) - 1))≤1:=by
          intro M
          induction M with
          | zero=>simp
          | succ m ih=>
            by_cases hm:m<1
            · have:m=0:=by omega
              subst this; simp
            · have u43:b50 2 (m+1)=insert (m+1) (b50 2 m):=by
                ext k; simp only [Finset.mem_insert,b51]; omega
              have u44:m+1∉b50 2 m:=by simp
              have u24:∀ K:ℕ,1≤K→
                  ∑k∈b50 2 K,(1:ℝ)/((k:ℝ)*((k:ℝ) - 1))=1 - 1/(K:ℝ):=by
                intro K hK
                induction K with
                | zero=>omega
                | succ j ihj=>
                  by_cases hj:j=0
                  · subst hj; simp
                  · have hI:b50 2 (j+1)=insert (j+1) (b50 2 j):=by
                      ext k; simp only [Finset.mem_insert,b51]; omega
                    have hn:j+1∉b50 2 j:=by simp
                    rw [hI,b74 hn,ihj (by omega)]
                    have u25:(0:ℝ)<(j:ℝ):=by exact_mod_cast (by omega:0<j)
                    push_cast; field_simp [u25.ne',(by linarith:(j:ℝ)+1≠0)]; ring
              rw [u24 (m+1) (by omega)]
              have:0≤(1:ℝ)/((m+1:ℕ):ℝ):=by positivity
              linarith
        calc ∑p∈P,(2:ℝ)/((p:ℝ)*((p:ℝ) - 1))
            = 2*∑p∈P,(1:ℝ)/((p:ℝ)*((p:ℝ) - 1)):=by
              rw [b53]; refine b55 rfl fun p _=>by ring
          _≤2*∑k∈b50 2 N,(1:ℝ)/((k:ℝ)*((k:ℝ) - 1)):=
              mul_le_mul_of_nonneg_left
                (b57 u22 fun k hk _=>by
                  have hk2:(2:ℝ)≤(k:ℝ):=by exact_mod_cast (b51.mp hk).1
                  exact div_nonneg (by norm_num) (by nlinarith)) (by norm_num)
          _≤2*1:=mul_le_mul_of_nonneg_left (u23 N) (by norm_num)
          _=2:=by ring
      have u46:∑p∈P,(if p∈Lplus then a/(p:ℝ) else if p∈Lminus then 0 else 1/(p:ℝ))=
          a*(∑p∈P∩Lplus,(1:ℝ)/(p:ℝ))+
            ∑p∈P \ (Lplus∪Lminus),(1:ℝ)/(p:ℝ):=by
        rw [←b96 P (fun p=>p∈Lplus)]
        have h1:∑p∈P.filter (fun p=>p∈Lplus),(if p∈Lplus then a/(p:ℝ) else if p∈Lminus then 0 else 1/(p:ℝ))=
            a*∑p∈P∩Lplus,(1:ℝ)/(p:ℝ):=by
          have V:P.filter (fun p=>p∈Lplus)=P∩Lplus:=by ext p; simp
          rw [V,b53]
          refine b55 rfl fun p hp=>by
            rw [if_pos (Finset.mem_inter.mp hp).2]; ring
        have h2:∑p∈P.filter (fun p=>¬ p∈Lplus),(if p∈Lplus then a/(p:ℝ) else if p∈Lminus then 0 else 1/(p:ℝ))=
            ∑p∈P \ (Lplus∪Lminus),(1:ℝ)/(p:ℝ):=by
          rw [←b96 _ (fun p=>p∈Lminus)]
          have h2a:∑p∈(P.filter (fun p=>¬ p∈Lplus)).filter (fun p=>p∈Lminus),
              (if p∈Lplus then a/(p:ℝ) else if p∈Lminus then 0 else 1/(p:ℝ))=0:=
            b91 fun p hp=>by
              have h:=b52.mp hp
              rw [if_neg (b52.mp h.1).2,if_pos h.2]
          have u27:(P.filter (fun p=>¬ p∈Lplus)).filter (fun p=>¬ p∈Lminus)=P \ (Lplus∪Lminus):=by
            ext p; simp only [b52,b75,Finset.mem_union]; tauto
          rw [h2a,zero_add,u27]
          refine b55 rfl fun p hp=>by
            have h:=b75.mp hp
            have c:p∉Lplus:=fun h1=>h.2 (Finset.mem_union_left _ h1)
            have hnm:p∉Lminus:=fun h1=>h.2 (Finset.mem_union_right _ h1)
            rw [if_neg c,if_neg hnm]
        rw [h1,h2]
      linarith
    calc ∑m∈b50 1 N,gFn Lplus Lminus a m/(m:ℝ)
        ≤ ∏p∈P,(1+∑e∈b50 1 E,gpFn Lplus Lminus a p e/(p:ℝ)^e):=u5
      _≤∏p∈P,b1 (expTerm p):=
          b84 (fun p _=>by
            have:0≤∑e∈b50 1 E,gpFn Lplus Lminus a p e/(p:ℝ)^e:=
              b76 fun e _=>div_nonneg (gpFn_nonneg i _ _) (pow_nonneg (b99 _) _)
            linarith) u15
      _=b1 (∑p∈P,expTerm p):=(Real.exp_sum P expTerm).symm
      _≤b1 (2+a*(∑p∈P∩Lplus,(1:ℝ)/(p:ℝ))+
            ∑p∈P \ (Lplus∪Lminus),(1:ℝ)/(p:ℝ)):=b10.mpr u21
  exact zO.trans (mul_le_mul_of_nonneg_left zX (by positivity))
private lemma sum_inv_primeFactors_le (I:PartDInputs) {D:ℕ} (hD:1≤D):
    ∑p∈D.primeFactors,(1:ℝ)/(p:ℝ)≤b0 (b0 (D:ℝ)+2)+5:=by
  set K:ℕ:=⌊b0 (D:ℝ)⌋₊+2
  have j:2≤K:=by omega
  have l:(0:ℝ)<(D:ℝ):=by positivity
  have a:0≤b0 (D:ℝ):=b16 (by exact_mod_cast (by omega:1≤D))
  rw [←b96 D.primeFactors (fun p=>p≤K)]
  have h1:∑p∈D.primeFactors.filter (fun p=>p≤K),(1:ℝ)/(p:ℝ)≤
      1+b0 (b0 (D:ℝ)+2):=by
    have b:D.primeFactors.filter (fun p=>p≤K)⊆b50 1 K:=fun p hp=>
      b51.mpr ⟨(b103 (b52.mp hp).1).pos,
        (b52.mp hp).2⟩
    have c:(K:ℝ)≤b0 (D:ℝ)+2:=by
      dsimp only [K]; push_cast; linarith [b100 a]
    calc ∑p∈D.primeFactors.filter (fun p=>p≤K),(1:ℝ)/(p:ℝ)
        ≤ ∑k∈b50 1 K,(1:ℝ)/(k:ℝ):=
          b57 b fun k _ _=>by positivity
      _≤1+b0 (K:ℝ):=I.harmonic_le_one_add_log K (by omega)
      _≤1+b0 (b0 (D:ℝ)+2):=by
          linarith [b3 (by exact_mod_cast (by omega:0<K)) c]
  have h2:∑p∈D.primeFactors.filter (fun p=>¬ p≤K),(1:ℝ)/(p:ℝ)≤2:=by
    have d:(D.primeFactors.card:ℝ)≤2*b0 (D:ℝ):=by
      have e:2^D.primeFactors.card≤D:=by
        calc 2^D.primeFactors.card=∏_p∈D.primeFactors,2:=(b77 _).symm
          _≤∏p∈D.primeFactors,p:=
              b84 (fun _ _=>by omega) fun p hp=>(b103 hp).two_le
          _≤D:=b109 (by omega) (Nat.prod_primeFactors_dvd D)
      have f:(2:ℝ)^D.primeFactors.card≤(D:ℝ):=by exact_mod_cast e
      have m:(D.primeFactors.card:ℝ)*b0 2≤b0 (D:ℝ):=by
        calc (D.primeFactors.card:ℝ)*b0 2=b0 ((2:ℝ)^D.primeFactors.card):=
              (b24 2 _).symm
          _≤b0 (D:ℝ):=b3 (by positivity) f
      have n:(1/2:ℝ)≤b0 2:=by
        have g:b1 (1/2:ℝ)≤2:=by
          have h:b1 (1/2:ℝ)^2=b1 1:=by rw [←b22]; norm_num
          have i:b1 1<4:=by linarith [b43]
          nlinarith [h,i,b5 (1/2:ℝ)]
        exact (Real.le_log_iff_exp_le (by norm_num)).mpr g
      nlinarith [b99 (α:=ℝ) D.primeFactors.card]
    have o:b0 (D:ℝ)<(K:ℝ):=by
      dsimp only [K]; push_cast; linarith [Nat.lt_floor_add_one (b0 (D:ℝ))]
    calc ∑p∈D.primeFactors.filter (fun p=>¬ p≤K),(1:ℝ)/(p:ℝ)
        ≤ ∑_p∈D.primeFactors.filter (fun p=>¬ p≤K),(1:ℝ)/(K:ℝ):=
          b54 fun p hp=>
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by have:=(b52.mp hp).2; omega:K≤p))
      _=((D.primeFactors.filter (fun p=>¬ p≤K)).card:ℝ)*(1/(K:ℝ)):=by
          rw [b59,nsmul_eq_mul]
      _≤(D.primeFactors.card:ℝ)*(1/(K:ℝ)):=
          mul_le_mul_of_nonneg_right (b120.mpr (b67 (b56 _ _))) (by positivity)
      _≤(2*b0 (D:ℝ))/(K:ℝ):=by rw [mul_one_div]; exact div_le_div_of_nonneg_right d (by positivity)
      _≤2:=by rw [div_le_iff₀ (by positivity)]; linarith
  linarith
private lemma fixed_pair_trivial_card_le {v₁ v₂:ℕ} (m:1≤v₁) (o:1≤v₂)
    {x:ℝ} (hx:0≤x):
    let S:=(b50 1 ⌊x⌋₊).filter fun n=>
      ∃ u₁ u₂:ℕ,0<u₁∧0<u₂∧n=u₁^2*v₁^3+u₂^2*v₂^3
    (S.card:ℝ)≤x/((v₁*v₂:ℕ):ℝ)^(3/2:ℝ):=by
  intro S
  set B₁:=⌊b2 (x/(v₁:ℝ)^3)⌋₊
  set B₂:=⌊b2 (x/(v₂:ℝ)^3)⌋₊
  have c:S⊆(b50 1 B₁×ˢ b50 1 B₂).image (fun u=>u.1^2*v₁^3+u.2^2*v₂^3):=by
    intro n hn
    have hm:=b52.mp hn
    obtain ⟨u₁,u₂,d,e,rfl⟩:=hm.2
    have f:((u₁^2*v₁^3+u₂^2*v₂^3:ℕ):ℝ)≤x:=
      (b120.mpr (b51.mp hm.1).2).trans (b100 hx)
    push_cast at f
    have a:(0:ℝ)<(v₁:ℝ)^3:=pow_pos (by positivity) 3
    have b:(0:ℝ)<(v₂:ℝ)^3:=pow_pos (by positivity) 3
    have g:u₁≤B₁:=b102 (by
      rw [←b30 (b99 u₁)]
      exact b15 ((le_div_iff₀ a).mpr (by nlinarith [sq_nonneg (u₂:ℝ)])))
    have h:u₂≤B₂:=b102 (by
      rw [←b30 (b99 u₂)]
      exact b15 ((le_div_iff₀ b).mpr (by nlinarith [sq_nonneg (u₁:ℝ)])))
    exact b62.mpr ⟨(u₁,u₂),b58.mpr ⟨b51.mpr ⟨d,g⟩,
      b51.mpr ⟨e,h⟩⟩,rfl⟩
  have i:S.card≤B₁*B₂:=by
    calc S.card≤((b50 1 B₁×ˢ b50 1 B₂).image _).card:=b67 c
      _≤(b50 1 B₁×ˢ b50 1 B₂).card:=b71
      _=B₁*B₂:=by rw [Finset.card_product,b112,b112]; simp
  have a:(0:ℝ)<(v₁:ℝ):=by positivity
  have b:(0:ℝ)<(v₂:ℝ):=by positivity
  have j:(B₁:ℝ)≤b2 (x/(v₁:ℝ)^3):=b100 (b18 _)
  have k:(B₂:ℝ)≤b2 (x/(v₂:ℝ)^3):=b100 (b18 _)
  have l:b2 (x/(v₁:ℝ)^3)*b2 (x/(v₂:ℝ)^3)=
      x/((v₁*v₂:ℕ):ℝ)^(3/2:ℝ):=by
    rw [b47 hx,b47 hx,div_mul_div_comm,b42 hx]
    congr 1
    rw [b29,b29,b101,
        ←b17 (v₁:ℝ) 3,←b17 (v₂:ℝ) 3,
        ←b9 a.le,←b9 b.le,b48 a.le b.le]
    norm_num
  calc (S.card:ℝ)≤((B₁*B₂:ℕ):ℝ):=b120.mpr i
    _=(B₁:ℝ)*(B₂:ℝ):=b101 _ _
    _≤b2 (x/(v₁:ℝ)^3)*b2 (x/(v₂:ℝ)^3):=
        mul_le_mul j k (b99 B₂) (b18 _)
    _=x/((v₁*v₂:ℕ):ℝ)^(3/2:ℝ):=l
private lemma small_D_case1_le (r:ℝ) {v₁ v₂ z₀:ℕ} (k:1≤v₁) (l:1≤v₂)
    {x:ℝ} (hx:4≤x):
    let D:=v₁*v₂
    let N:=⌊x⌋₊
    let Lplus:=(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣D∧jacobiSym (-(D:ℤ)) p=1)
    let Lminus:=(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣D∧jacobiSym (-(D:ℤ)) p= -1)
    let a:ℝ:=(2:ℝ)^((2:ℝ)/3)
    let S1:=(b50 1 N).filter fun n=>
      (∃ u₁ u₂:ℕ,0<u₁∧0<u₂∧n=u₁^2*v₁^3+u₂^2*v₂^3)∧
      ((D:ℝ)^(3/2:ℝ)*b1 (-3*r)≤(2:ℝ)^((Lplus.filter (·∣n)).card))
    (S1.card:ℝ)≤(220*x/((D:ℝ)*b0 x))*
      b1 (2*r+(2+a*(∑p∈Lplus,(1:ℝ)/(p:ℝ))+
        ∑p∈((b50 1 N).filter Nat.Prime) \ (Lplus∪Lminus),(1:ℝ)/(p:ℝ))):=by
  intro D N Lplus Lminus a S1
  have g:(0:ℝ)<(D:ℝ):=by exact_mod_cast b104 k l
  have m:1≤a:=Real.one_le_rpow (by norm_num) (by norm_num)
  have o:a≤2:=by
    calc a=(2:ℝ)^((2:ℝ)/3):=rfl
      _≤(2:ℝ)^(1:ℝ):=b7 (by norm_num) (by norm_num)
      _=2:=b23 2
  have q:Disjoint Lplus Lminus:=by
    rw [b73]
    intro p h1 h2
    have e1:=(b52.mp h1).2.2.2
    have e2:=(b52.mp h2).2.2.2
    omega
  have t:∀ n∈S1,(D:ℝ)*b1 (-2*r)≤gFn Lplus Lminus a n:=by
    intro n hn
    have hm:=b52.mp hn
    have c:0<n:=(b51.mp hm.1).1
    obtain ⟨u₁,u₂,_,_,u⟩:=hm.2.1
    have v:=hm.2.2
    have w:gFn Lplus Lminus a n=a^((Lplus.filter (·∣n)).card):=by
      unfold gFn; rw [if_neg c.ne']
      have i:Lplus.filter (·∣n)⊆n.primeFactors:=fun p hp=>
        b115.mpr ⟨(b52.mp (b52.mp hp).1).2.1,
          (b52.mp hp).2,c.ne'⟩
      have y:∀ p∈n.primeFactors,p∉Lplus.filter (·∣n)→
          gpFn Lplus Lminus a p (n.factorization p)=1:=by
        intro p hp hnot
        have j:p.Prime:=b103 hp
        have z:p∣n:=b116 hp
        have A:p∉Lplus:=fun h=>hnot (b52.mpr ⟨h,z⟩)
        have d:n.factorization p≠0:=Finsupp.mem_support_iff.mp (b117 n ▸ hp)
        unfold gpFn; rw [if_neg d,if_neg A]
        split_ifs with e
        · exfalso
          have b:=b52.mp e.1
          have B:3≤p:=(b51.mp b.1).1
          have E:¬ p∣v₁:=fun h=>b.2.2.1 (dvd_mul_of_dvd_left h v₂)
          have F:¬ p∣v₂:=fun h=>b.2.2.1 (dvd_mul_of_dvd_right h v₁)
          have hJ:jacobiSym (-(v₁*v₂:ℤ)) p= -1:=by simpa [D] using b.2.2.2
          have G:=even_padicValNat_of_jacobiSym_neg_one j B E F hJ n c u₁ u₂ u
          rw [Nat.factorization_def n j] at e
          exact (Nat.not_odd_iff_even.mpr G) e.2
        · rfl
      rw [←Finset.prod_subset i y]
      calc ∏p∈Lplus.filter (·∣n),gpFn Lplus Lminus a p (n.factorization p)
          = ∏_p∈Lplus.filter (·∣n),a:=by
            refine b65 rfl fun p hp=>?_
            have d:n.factorization p≠0:=Finsupp.mem_support_iff.mp (b117 n ▸ i hp)
            simp [gpFn,d,(b52.mp hp).1]
        _=a^((Lplus.filter (·∣n)).card):=b77 a
    rw [w]
    have H:a^((Lplus.filter (·∣n)).card)=((2:ℝ)^((Lplus.filter (·∣n)).card))^((2:ℝ)/3):=by
      dsimp only [a]
      rw [←b17,←b17 (2:ℝ),←b9 (by norm_num),
          ←b9 (by norm_num),mul_comm]
    rw [H]
    have hw:=b32 (by positivity) v (by norm_num:(0:ℝ)≤2/3)
    rw [b48 (by positivity) (by positivity),←b9 g.le,
      b25 (b5 _),b21] at hw
    rw [show (3/2:ℝ)*(2/3)=1 by norm_num,b23,show (-3:ℝ)*r*(2/3)= -2*r by ring] at hw
    exact hw
  have J:(S1.card:ℝ)*((D:ℝ)*b1 (-2*r))≤∑n∈b50 1 N,gFn Lplus Lminus a n:=by
    calc (S1.card:ℝ)*((D:ℝ)*b1 (-2*r))=∑_n∈S1,(D:ℝ)*b1 (-2*r):=by rw [b59,nsmul_eq_mul]
      _≤∑n∈S1,gFn Lplus Lminus a n:=b54 t
      _≤∑n∈b50 1 N,gFn Lplus Lminus a n:=
          b57 (b56 _ _) fun n _ _=>gFn_nonneg (by linarith) n
  have M:=mult_sum_upper q m o hx
  have T:0<b0 x:=b8 (by linarith)
  have P:((b50 1 N).filter Nat.Prime)∩Lplus⊆Lplus:=Finset.inter_subset_right
  have U:∑p∈((b50 1 N).filter Nat.Prime)∩Lplus,(1:ℝ)/(p:ℝ)≤
      ∑p∈Lplus,(1:ℝ)/(p:ℝ):=
    b57 P fun p _ _=>by positivity
  have S:b1 (2+a*(∑p∈((b50 1 N).filter Nat.Prime)∩Lplus,(1:ℝ)/(p:ℝ))+
        ∑p∈((b50 1 N).filter Nat.Prime) \ (Lplus∪Lminus),(1:ℝ)/(p:ℝ))≤
      b1 (2+a*(∑p∈Lplus,(1:ℝ)/(p:ℝ))+
        ∑p∈((b50 1 N).filter Nat.Prime) \ (Lplus∪Lminus),(1:ℝ)/(p:ℝ)):=
    b10.mpr (by nlinarith)
  have f:=(J.trans M).trans (mul_le_mul_of_nonneg_left S (by positivity))
  rw [b14 (2*r)]
  rw [show -2*r= -(2*r) by ring,b39] at f
  rw [←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (b5 _)] at f
  exact ((le_div_iff₀ g).mpr f).trans_eq (by ring)
private lemma small_D_case2_le (r:ℝ) (hr:0≤ r) (I:PartDInputs) {v₁ v₂ z₀ K Msel:ℕ}
    (j:1≤v₁) (l:1≤v₂) (m:1≤z₀) {x:ℝ} (hx:4≤x)
    (hK:∀ k:ℕ,(2:ℝ)^k<((v₁*v₂:ℕ):ℝ)^(3/2:ℝ)→k≤K)
    (H:∑p∈(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣v₁*v₂∧jacobiSym (-(v₁*v₂:ℤ)) p=1),
      (2*(p:ℝ) - 1)/(((p:ℝ) - 1)^2)≤((Msel:ℝ) - 2)*b0 2):
    let D:=v₁*v₂
    let N:=⌊x⌋₊
    let Lplus:=(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣D∧jacobiSym (-(D:ℤ)) p=1)
    let alpha:ℝ:=1 - (2:ℝ)^(-(1:ℝ)/3)
    let S2:=(b50 1 N).filter fun n=>
      (∃ u₁ u₂:ℕ,0<u₁∧0<u₂∧n=u₁^2*v₁^3+u₂^2*v₂^3)∧
      ((2:ℝ)^((Lplus.filter (·∣n)).card)<(D:ℝ)^(3/2:ℝ)*b1 (-3*r))
    (S2.card:ℝ)*b1 r≤
      (2*Real.pi*b1 1)*(x/(D:ℝ))*b1 (-2*alpha*∑p∈Lplus,(1:ℝ)/(p:ℝ))+
      50*(D:ℝ)^(1/2:ℝ)*(2:ℝ)^K*((z₀:ℝ)^K)*((z₀:ℝ)^(4*Msel))*(b2 x+1):=by
  intro D N Lplus alpha S2
  set c:ℝ:=(2:ℝ)^(-(1:ℝ)/3)
  have J:0< c:=b4 (by norm_num) _
  have P:c≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have e:(0:ℝ)<(D:ℝ):=by exact_mod_cast b104 j l
  set B:=⌊b2 x⌋₊
  set Dsel:=z₀^Msel
  have S:1≤Dsel:= one_le_pow₀ m
  let subs:=Lplus.powerset.filter (fun A=>A.card≤K)
  have V:∀ n∈S2,b1 r≤(D:ℝ)^(1/2:ℝ)*c^((Lplus.filter (·∣n)).card):=by
    intro n hn
    have W:=(b52.mp hn).2.2
    have Y:c^((Lplus.filter (·∣n)).card)=((2:ℝ)^((Lplus.filter (·∣n)).card))^(-(1:ℝ)/3):=by
      dsimp only [c]
      rw [←b17,←b17 (2:ℝ),←b9 (by norm_num),
          ←b9 (by norm_num),mul_comm]
    rw [Y]
    have za:=b44 (by positivity) W.le (by norm_num:(-(1:ℝ)/3)≤0)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left za (by positivity))
    rw [b48 (by positivity) (b5 _).le,←b9 e.le,
      b25 (b5 _),b21,←mul_assoc,←b20 e]
    norm_num
    exact le_of_eq (by congr 1; ring)
  let siftedOf:Finset ℕ→Finset (ℕ×ℕ):=fun A=>
    let m₀:=∏q∈A,q
    let L':=Lplus \ A
    (b50 1 B×ˢ b50 1 B).filter fun ab=>
      m₀∣ab.1^2*v₁^3+ab.2^2*v₂^3∧
      (ab.1:ℝ)^2*(v₁:ℝ)^3+(ab.2:ℝ)^2*(v₂:ℝ)^3≤x∧
      ∀ ℓ∈L',¬ ℓ∣ab.1^2*v₁^3+ab.2^2*v₂^3
  have zb:∀ A∈subs,
      ((S2.filter (fun n=>Lplus.filter (·∣n)=A)).card:ℝ)≤((siftedOf A).card:ℝ):=by
    intro A hA
    have b:A⊆Lplus:=b78.mp (b52.mp hA).1
    have zc:(S2.filter (fun n=>Lplus.filter (·∣n)=A)).card≤(siftedOf A).card:=by
      have o:S2.filter (fun n=>Lplus.filter (·∣n)=A)⊆
          (siftedOf A).image (fun ab=>ab.1^2*v₁^3+ab.2^2*v₂^3):=by
        intro n hn
        have hm:=b52.mp hn
        have w:=b52.mp hm.1
        obtain ⟨u₁,u₂,zd,ze,f⟩:=w.2.1
        have y:Lplus.filter (·∣n)=A:=hm.2
        have u4:(n:ℝ)≤x:=(b120.mpr (b51.mp w.1).2).trans (b100 (by linarith))
        have zf:(u₁:ℝ)^2*(v₁:ℝ)^3+(u₂:ℝ)^2*(v₂:ℝ)^3≤x:=by
          have:((u₁^2*v₁^3+u₂^2*v₂^3:ℕ):ℝ)=(n:ℝ):=by exact_mod_cast f.symm
          push_cast at this; linarith
        have zg:u₁≤B:=b102 (by
          rw [←b30 (b99 u₁)]
          have u5:(1:ℝ)≤(v₁:ℝ)^3:= one_le_pow₀ (by exact_mod_cast j)
          exact b15 (by nlinarith [sq_nonneg (u₁:ℝ),sq_nonneg (u₂:ℝ),pow_nonneg (b99 (α:=ℝ) v₂) 3]))
        have zh:u₂≤B:=b102 (by
          rw [←b30 (b99 u₂)]
          have u6:(1:ℝ)≤(v₂:ℝ)^3:= one_le_pow₀ (by exact_mod_cast l)
          exact b15 (by nlinarith [sq_nonneg (u₁:ℝ),sq_nonneg (u₂:ℝ),pow_nonneg (b99 (α:=ℝ) v₁) 3]))
        have zi:(∏q∈A,q)∣u₁^2*v₁^3+u₂^2*v₂^3:=by
          rw [←f]
          have zj:∀ q∈A,q∣n:=fun q hq=>by
            rw [←y] at hq; exact (b52.mp hq).2
          have zk:∀ q∈A,q.Prime:=fun q hq=>(b52.mp (b hq)).2.1
          have zl:∀ (U:Finset ℕ),(∀ q∈U,q∣n)→(∀ q∈U,q.Prime)→(∏q∈U,q)∣n:=by
            intro U
            induction U using b70 with
            | empty=>intro _ _; simp
            | @insert q T hqT ih=>
              intro z hpr'
              rw [b68 hqT]
              have zm:q.Coprime (∏ℓ∈T,ℓ):=Nat.Coprime.prod_right fun ℓ hℓ=>
                (b113 (hpr' q (b95 q T)) (hpr' ℓ (b83 hℓ))).mpr
                  fun E=>hqT (E ▸ hℓ)
              exact zm.mul_dvd_of_dvd_of_dvd (z q (b95 q T))
                (ih (fun ℓ hℓ=>z ℓ (b83 hℓ)) (fun ℓ hℓ=>hpr' ℓ (b83 hℓ)))
          exact zl A zj zk
        have zn:∀ ℓ∈Lplus \ A,¬ ℓ∣u₁^2*v₁^3+u₂^2*v₂^3:=by
          intro ℓ hℓ hdvd
          have F:=b75.mp hℓ
          have h1:ℓ∈Lplus.filter (·∣n):=b52.mpr ⟨F.1,f ▸ hdvd⟩
          rw [y] at h1; exact F.2 h1
        exact b62.mpr ⟨(u₁,u₂),b52.mpr ⟨b58.mpr
          ⟨b51.mpr ⟨zd,zg⟩,b51.mpr ⟨ze,zh⟩⟩,zi,zf,zn⟩,f.symm⟩
      exact (b67 o).trans b71
    exact_mod_cast zc
  have zo:((S2.card:ℝ)*b1 r)≤
      ∑A∈subs,((D:ℝ)^(1/2:ℝ)*c^A.card)*((siftedOf A).card:ℝ):=by
    have h1:((S2.card:ℝ)*b1 r)≤∑n∈S2,(D:ℝ)^(1/2:ℝ)*c^((Lplus.filter (·∣n)).card):=by
      calc ((S2.card:ℝ)*b1 r)=∑_n∈S2,b1 r:=by rw [b59,nsmul_eq_mul]
        _≤∑n∈S2,(D:ℝ)^(1/2:ℝ)*c^((Lplus.filter (·∣n)).card):=b54 V
    have h2:∑n∈S2,(D:ℝ)^(1/2:ℝ)*c^((Lplus.filter (·∣n)).card)=
        ∑A∈subs,∑_n∈S2.filter (fun n=>Lplus.filter (·∣n)=A),((D:ℝ)^(1/2:ℝ)*c^A.card):=by
      rw [←Finset.sum_fiberwise_of_maps_to (g:=fun n=>Lplus.filter (·∣n)) (t:=subs)]
      · refine b55 rfl fun A _=>b55 rfl fun n hn=>by
          rw [(b52.mp hn).2]
      · intro n hn
        exact b52.mpr ⟨b78.mpr (b56 _ _),
          hK _ (lt_of_lt_of_le (b52.mp hn).2.2 (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))))⟩
    rw [h2] at h1
    refine h1.trans (b54 fun A hA=>?_)
    rw [b59,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (zb A hA) (by positivity)
  let a:ℕ→ℝ:=fun ℓ=>(2*(ℓ:ℝ) - 1)/(((ℓ:ℝ) - 1)^2)
  have d:∀ ℓ∈Lplus,0<a ℓ:=fun ℓ hℓ=>by
    have h3:(3:ℝ)≤(ℓ:ℝ):=by exact_mod_cast (b51.mp (b52.mp hℓ).1).1
    dsimp only [a]; exact div_pos (by linarith) (sq_pos_of_pos (by linarith))
  have zp:∀ A∈subs,
      ((siftedOf A).card:ℝ)≤
        (2:ℝ)^A.card*
          ((Real.pi*x/((∏q∈A,(q:ℝ))*(D:ℝ)^(3/2:ℝ)))/
            ((1/2:ℝ)*∏ℓ∈Lplus \ A,(1+a ℓ))+
            50*((z₀:ℝ)^(4*Msel))*(b2 x+1)):=by
    intro A hA
    have b:A⊆Lplus:=b78.mp (b52.mp hA).1
    set m₀:=∏q∈A,q
    have u:∀ q∈A,q.Prime:=fun q hq=>(b52.mp (b hq)).2.1
    have G:1≤ m₀:=b61 fun q hq=>(u q hq).pos
    have zq:Squarefree m₀:=I.squarefree_prod_primes A u
    have i:m₀.primeFactors=A:=I.primeFactors_prod_primes A u
    have zr:∀ q∈m₀.primeFactors,¬ q∣v₁:=fun q hq=>by
      rw [i] at hq
      exact fun h=>(b52.mp (b hq)).2.2.1 (dvd_mul_of_dvd_left h v₂)
    have zs:∀ q∈m₀.primeFactors,jacobiSym (-(v₁*v₂:ℤ)) q=1:=fun q hq=>by
      rw [i] at hq; simpa [D] using (b52.mp (b hq)).2.2.2
    have zt:∀ ℓ∈Lplus \ A,ℓ.Prime∧3≤ℓ∧¬ ℓ∣v₁∧¬ ℓ∣v₂∧¬ ℓ∣m₀∧
        jacobiSym (-(v₁*v₂:ℤ)) ℓ=1∧ℓ≤z₀:=by
      intro ℓ hℓ
      have hm:=b75.mp hℓ
      have hf:=b52.mp hm.1
      have hi:=b51.mp hf.1
      have zu:¬ ℓ∣m₀:=fun hd=>by
        have:ℓ∈m₀.primeFactors:=b115.mpr ⟨hf.2.1,hd,by omega⟩
        rw [i] at this; exact hm.2 this
      exact ⟨hf.2.1,hi.1,fun h=>hf.2.2.1 (dvd_mul_of_dvd_left h v₂),
        fun h=>hf.2.2.1 (dvd_mul_of_dvd_right h v₁),zu,by simpa [D] using hf.2.2.2,hi.2⟩
    have zv:0<∏ℓ∈Lplus \ A,(1+a ℓ):=
      b61 fun ℓ hℓ=>by linarith [d ℓ (b75.mp hℓ).1]
    have zw:(1/2:ℝ)*(∏ℓ∈Lplus \ A,(1+a ℓ))≤
        (∏ℓ∈Lplus \ A,(1+a ℓ)) - ((1:ℝ)/2)^Msel*(∏ℓ∈Lplus \ A,(1+2*a ℓ)):=by
      have zx:(∏ℓ∈Lplus \ A,(1+2*a ℓ))/(∏ℓ∈Lplus \ A,(1+a ℓ))≤
          b1 (∑ℓ∈Lplus,a ℓ):=by
        rw [←b89]
        calc ∏ℓ∈Lplus \ A,((1+2*a ℓ)/(1+a ℓ))
            ≤ ∏ℓ∈Lplus \ A,b1 (a ℓ):=by
              refine b84 (fun ℓ hℓ=>by
                have hp:=d ℓ (b75.mp hℓ).1; positivity) fun ℓ hℓ=>?_
              have hp:=d ℓ (b75.mp hℓ).1
              have h1:(1+2*a ℓ)/(1+a ℓ)≤a ℓ+1:=by
                rw [div_le_iff₀ (by linarith)]; nlinarith
              exact h1.trans (b13 _)
          _=b1 (∑ℓ∈Lplus \ A,a ℓ):=(Real.exp_sum _ _).symm
          _≤b1 (∑ℓ∈Lplus,a ℓ):=b10.mpr
                (b57 Finset.sdiff_subset fun ℓ hℓ _=>(d ℓ hℓ).le)
      have u7:((1:ℝ)/2)^Msel*b1 (∑ℓ∈Lplus,a ℓ)≤1/2:=by
        have h1:((1:ℝ)/2)^Msel=b1 (-(Msel:ℝ)*b0 2):=by
          rw [show (1:ℝ)/2=(2:ℝ)⁻¹ by norm_num,inv_pow,←b19 (by positivity:(0:ℝ)<(2:ℝ)^Msel),
              b24,←b39]; congr 1; ring
        have h2:(1:ℝ)/2=b1 (-b0 2):=by rw [b39,b19 (by norm_num),one_div]
        rw [h1,←b14,h2]
        apply b10.mpr
        have u8:0<b0 2:=b8 (by norm_num)
        have u9:∑ℓ∈Lplus,a ℓ≤((Msel:ℝ) - 2)*b0 2:=H
        linarith
      have v:=(div_le_iff₀ zv).mp zx
      have u10:=mul_le_mul_of_nonneg_left v (pow_nonneg (by norm_num:(0:ℝ)≤1/2) Msel)
      nlinarith
    have zy:0<(∏ℓ∈Lplus \ A,(1+a ℓ)) -
        ((1:ℝ)/2)^Msel*(∏ℓ∈Lplus \ A,(1+2*a ℓ)):=by linarith
    have zz:=I.selberg_quad_upper_chernoff_gen j l G zq zr zs zt m S
      (M:=Msel) (D:=Dsel) le_rfl (by linarith:(0:ℝ)≤x) zy
    dsimp only [siftedOf]
    refine zz.trans ?_
    rw [i]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    apply add_le_add
    · have zA:(m₀:ℝ)=∏q∈A,(q:ℝ):=by dsimp only [m₀]; rw [b123]
      rw [zA]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) zw
    · have zB:((Dsel:ℝ)^4)=(z₀:ℝ)^(4*Msel):=by
        dsimp only [Dsel]; push_cast; rw [←pow_mul,mul_comm]
      have zC:b2 (x/(m₀:ℝ))≤b2 x:=
        b15 (div_le_self (by linarith) (by exact_mod_cast G))
      rw [zB]
      exact mul_le_mul_of_nonneg_left (by linarith only [zC]) (by positivity)
  have zD:∑A∈subs,((D:ℝ)^(1/2:ℝ)*c^A.card)*
      ((2:ℝ)^A.card*((Real.pi*x/((∏q∈A,(q:ℝ))*(D:ℝ)^(3/2:ℝ)))/
        ((1/2:ℝ)*∏ℓ∈Lplus \ A,(1+a ℓ))))≤
      (2*Real.pi*b1 1)*(x/(D:ℝ))*b1 (-2*alpha*∑p∈Lplus,(1:ℝ)/(p:ℝ)):=by
    have zE:0<∏ℓ∈Lplus,(1+a ℓ):=
      b61 fun ℓ hℓ=>by linarith [d ℓ hℓ]
    have zF:∀ A∈subs,
        ((D:ℝ)^(1/2:ℝ)*c^A.card)*
          ((2:ℝ)^A.card*((Real.pi*x/((∏q∈A,(q:ℝ))*(D:ℝ)^(3/2:ℝ)))/
            ((1/2:ℝ)*∏ℓ∈Lplus \ A,(1+a ℓ))))=
        (2*Real.pi*(x/(D:ℝ))/(∏ℓ∈Lplus,(1+a ℓ)))*
          ∏q∈A,((2*c/(q:ℝ))*(1+a q)):=by
      intro A hA
      have b:A⊆Lplus:=b78.mp (b52.mp hA).1
      have zG:(∏ℓ∈Lplus \ A,(1+a ℓ))*(∏q∈A,(1+a q))=∏ℓ∈Lplus,(1+a ℓ):=
        Finset.prod_sdiff b
      have zH:∏q∈A,((2*c/(q:ℝ))*(1+a q))=
          (2:ℝ)^A.card*c^A.card*(∏q∈A,(1+a q))/(∏q∈A,(q:ℝ)):=by
        rw [b86,b89,b77,mul_pow]; ring
      have zI:∏q∈A,(1+a q)≠0:=
        (b61 fun q hq=>by linarith [d q (b hq)]).ne'
      have zJ:∏q∈A,(q:ℝ)≠0:=
        (b61 fun q hq=>by exact_mod_cast (b52.mp (b hq)).2.1.pos).ne'
      have zK:∏ℓ∈Lplus \ A,(1+a ℓ)≠0:=
        (b61 fun ℓ hℓ=>by linarith [d ℓ (b75.mp hℓ).1]).ne'
      rw [zH,←zG]
      have u11:(D:ℝ)^(3/2:ℝ)≠0:=(b4 e _).ne'
      have zL:(D:ℝ)^(3/2:ℝ)=(D:ℝ)*(D:ℝ)^(1/2:ℝ):=by
        rw [←Real.rpow_one_add' e.le (by norm_num)]; congr 1; norm_num
      rw [zL]
      field_simp [e.ne',(b4 e (1/2:ℝ)).ne',zI,zJ,zK]
    rw [b55 rfl zF,←b53]
    have zM:∑A∈subs,∏q∈A,((2*c/(q:ℝ))*(1+a q))≤
        ∏q∈Lplus,(1+(2*c/(q:ℝ))*(1+a q)):=by
      calc ∑A∈subs,∏q∈A,((2*c/(q:ℝ))*(1+a q))
          ≤ ∑A∈Lplus.powerset,∏q∈A,((2*c/(q:ℝ))*(1+a q)):=
            b57 (b56 _ _) fun A hA _=>
              b88 fun q hq=>mul_nonneg (by positivity)
                (by linarith [d q (b78.mp hA hq)])
        _=∏q∈Lplus,(1+(2*c/(q:ℝ))*(1+a q)):=(b97 _).symm
    have zN:(∏q∈Lplus,(1+(2*c/(q:ℝ))*(1+a q)))/(∏q∈Lplus,(1+a q))≤
        b1 1*b1 (-2*alpha*∑q∈Lplus,(1:ℝ)/(q:ℝ)):=by
      rw [←b89,←b14]
      have zO:∀ q∈Lplus,
          (1+(2*c/(q:ℝ))*(1+a q))/(1+a q)≤
            b1 (-2*alpha/(q:ℝ)+1/((q:ℝ)^2)):=by
        intro q hq
        have hq3:(3:ℝ)≤(q:ℝ):=by exact_mod_cast (b51.mp (b52.mp hq).1).1
        have zP:1+a q=(q:ℝ)^2/(((q:ℝ) - 1)^2):=by
          dsimp only [a]; field_simp [(by linarith:(q:ℝ) - 1≠0)]; ring
        have zQ:(1+(2*c/(q:ℝ))*(1+a q))/(1+a q)=
            1+(-2*alpha/(q:ℝ)+1/((q:ℝ)^2)):=by
          have zR:alpha=1 - c:=rfl
          rw [zP,zR]
          field_simp [(by linarith:(q:ℝ)≠0),(by linarith:(q:ℝ) - 1≠0)]; ring
        rw [zQ,add_comm]
        exact b13 _
      have u13:∑q∈Lplus,(1:ℝ)/((q:ℝ)^2)≤1:=by
        have o:Lplus⊆b50 2 z₀:=fun q hq=>
          b51.mpr ⟨by have:=(b51.mp (b52.mp hq).1).1; omega,
            (b51.mp (b52.mp hq).1).2⟩
        exact (b57 o fun k _ _=>by positivity).trans
          (I.inv_sq_sum_le_one z₀)
      calc ∏q∈Lplus,((1+(2*c/(q:ℝ))*(1+a q))/(1+a q))
          ≤ ∏q∈Lplus,b1 (-2*alpha/(q:ℝ)+1/((q:ℝ)^2)):=
            b84 (fun q hq=>by
              have:=d q hq; positivity) zO
        _=b1 (∑q∈Lplus,(-2*alpha/(q:ℝ)+1/((q:ℝ)^2))):=(Real.exp_sum _ _).symm
        _≤b1 (1+ -2*alpha*∑q∈Lplus,(1:ℝ)/(q:ℝ)):=by
            apply b10.mpr
            rw [b72,b53]
            have E:∑q∈Lplus,-2*alpha/(q:ℝ)=∑q∈Lplus,(-2*alpha)*((1:ℝ)/(q:ℝ)):=
              b55 rfl fun q _=>by ring
            linarith
    calc (2*Real.pi*(x/(D:ℝ))/(∏ℓ∈Lplus,(1+a ℓ)))*
            ∑A∈subs,∏q∈A,((2*c/(q:ℝ))*(1+a q))
        ≤ (2*Real.pi*(x/(D:ℝ)))*
            ((∏q∈Lplus,(1+(2*c/(q:ℝ))*(1+a q)))/(∏ℓ∈Lplus,(1+a ℓ))):=by
          rw [div_mul_eq_mul_div,mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right zM zE.le) (by positivity)
      _≤(2*Real.pi*(x/(D:ℝ)))*
            (b1 1*b1 (-2*alpha*∑q∈Lplus,(1:ℝ)/(q:ℝ))):=
          mul_le_mul_of_nonneg_left zN (by positivity)
      _=(2*Real.pi*b1 1)*(x/(D:ℝ))*b1 (-2*alpha*∑p∈Lplus,(1:ℝ)/(p:ℝ)):=by ring
  have zS:∑A∈subs,((D:ℝ)^(1/2:ℝ)*c^A.card)*
      ((2:ℝ)^A.card*(50*((z₀:ℝ)^(4*Msel))*(b2 x+1)))≤
      50*(D:ℝ)^(1/2:ℝ)*(2:ℝ)^K*((z₀:ℝ)^K)*((z₀:ℝ)^(4*Msel))*(b2 x+1):=by
    have zT:(subs.card:ℝ)≤(z₀:ℝ)^K:=by
      have zU:subs.card≤(b50 1 (z₀^K)).card:=by
        refine Finset.card_le_card_of_injOn (fun A=>∏q∈A,q) ?_ ?_
        · intro A hA
          have b:A⊆Lplus:=b78.mp (b52.mp hA).1
          have zV:A.card≤K:=(b52.mp hA).2
          have zW:1≤∏q∈A,q:=b61 fun q hq=>(b52.mp (b hq)).2.1.pos
          have zX:∏q∈A,q≤z₀^K:=calc
            ∏q∈A,q≤∏_q∈A,z₀:=Finset.prod_le_prod' fun q hq=>(b51.mp (b52.mp (b hq)).1).2
            _=z₀^A.card:=b77 z₀
            _≤z₀^K:=Nat.pow_le_pow_right m zV
          exact Finset.mem_coe.mpr (b51.mpr ⟨zW,zX⟩)
        · intro A₁ h1 A₂ h2 hEq
          dsimp only at hEq
          have zY:∀ q∈A₁,q.Prime:=fun q hq=>(b52.mp (b78.mp (b52.mp h1).1 hq)).2.1
          have zZ:∀ q∈A₂,q.Prime:=fun q hq=>(b52.mp (b78.mp (b52.mp h2).1 hq)).2.1
          rw [←I.primeFactors_prod_primes A₁ zY,←I.primeFactors_prod_primes A₂ zZ,hEq]
      rw [b112] at zU
      exact_mod_cast (by omega:subs.card≤z₀^K)
    calc ∑A∈subs,((D:ℝ)^(1/2:ℝ)*c^A.card)*
            ((2:ℝ)^A.card*(50*((z₀:ℝ)^(4*Msel))*(b2 x+1)))
        ≤ ∑_A∈subs,((D:ℝ)^(1/2:ℝ)*(2:ℝ)^K*(50*((z₀:ℝ)^(4*Msel))*(b2 x+1))):=by
          refine b54 fun A hA=>?_
          have u0:A.card≤K:=(b52.mp hA).2
          have u1:c^A.card≤1:=pow_le_one₀ J.le P
          have u2:(2:ℝ)^A.card≤(2:ℝ)^K:=pow_le_pow_right₀ (by norm_num) u0
          have h1:c^A.card*(2:ℝ)^A.card≤(2:ℝ)^K:=
            (mul_le_of_le_one_left (pow_nonneg (by norm_num) A.card) u1).trans u2
          have u3:0≤(D:ℝ)^(1/2:ℝ)*(50*((z₀:ℝ)^(4*Msel))*(b2 x+1)):=by positivity
          have v:=mul_le_mul_of_nonneg_left h1 u3
          linarith only [v]
      _=(subs.card:ℝ)*((D:ℝ)^(1/2:ℝ)*(2:ℝ)^K*(50*((z₀:ℝ)^(4*Msel))*(b2 x+1))):=by
          rw [b59,nsmul_eq_mul]
      _≤((z₀:ℝ)^K)*((D:ℝ)^(1/2:ℝ)*(2:ℝ)^K*(50*((z₀:ℝ)^(4*Msel))*(b2 x+1))):=
          mul_le_mul_of_nonneg_right zT (by positivity)
      _=50*(D:ℝ)^(1/2:ℝ)*(2:ℝ)^K*((z₀:ℝ)^K)*((z₀:ℝ)^(4*Msel))*(b2 x+1):=by ring
  calc ((S2.card:ℝ)*b1 r)
      ≤ ∑A∈subs,((D:ℝ)^(1/2:ℝ)*c^A.card)*((siftedOf A).card:ℝ):=zo
    _≤∑A∈subs,((D:ℝ)^(1/2:ℝ)*c^A.card)*
          ((2:ℝ)^A.card*((Real.pi*x/((∏q∈A,(q:ℝ))*(D:ℝ)^(3/2:ℝ)))/
            ((1/2:ℝ)*∏ℓ∈Lplus \ A,(1+a ℓ))+
            50*((z₀:ℝ)^(4*Msel))*(b2 x+1))):=
        b54 fun A hA=>mul_le_mul_of_nonneg_left (zp A hA) (by positivity)
    _=(∑A∈subs,((D:ℝ)^(1/2:ℝ)*c^A.card)*
          ((2:ℝ)^A.card*((Real.pi*x/((∏q∈A,(q:ℝ))*(D:ℝ)^(3/2:ℝ)))/
            ((1/2:ℝ)*∏ℓ∈Lplus \ A,(1+a ℓ)))))+
        (∑A∈subs,((D:ℝ)^(1/2:ℝ)*c^A.card)*
          ((2:ℝ)^A.card*(50*((z₀:ℝ)^(4*Msel))*(b2 x+1)))):=by
        rw [←b72]; refine b55 rfl fun A _=>by ring
    _≤_:=add_le_add zD zS
private lemma alpha_bounds:
    (1/5:ℝ)<1 - (2:ℝ)^(-(1:ℝ)/3)∧
    1 - (2:ℝ)^(-(1:ℝ)/3)<(21/100:ℝ)∧
    (3/2:ℝ)*(1 - (2:ℝ)^(-(1:ℝ)/3))<(1/3:ℝ):=by
  have d:0<(2:ℝ)^(-(1:ℝ)/3):=b4 (by norm_num) _
  have a:((2:ℝ)^(-(1:ℝ)/3))^3=1/2:=by
    rw [←b17 ((2:ℝ)^(-(1:ℝ)/3)) 3,←b9 (by norm_num)]
    norm_num
  have e:(79/100:ℝ)<(2:ℝ)^(-(1:ℝ)/3):=by
    by_contra b; push Not at b
    have h3:((2:ℝ)^(-(1:ℝ)/3))^3≤(79/100:ℝ)^3:=pow_le_pow_left₀ d.le b 3
    rw [a] at h3; norm_num at h3
  have f:(2:ℝ)^(-(1:ℝ)/3)<(4/5:ℝ):=by
    by_contra c; push Not at c
    have h3:(4/5:ℝ)^3≤((2:ℝ)^(-(1:ℝ)/3))^3:=pow_le_pow_left₀ (by norm_num) c 3
    rw [a] at h3; norm_num at h3
  refine ⟨by linarith,by linarith,by linarith⟩
private lemma exp_dom_pow4 {t:ℝ} (ht:0≤t):t^4/24≤b1 t:=by
  have h4:=Real.sum_le_exp_of_nonneg ht 5
  simp [b63,Nat.factorial] at h4
  nlinarith only [h4,ht,pow_nonneg ht 2,pow_nonneg ht 3]
private lemma sum_prod_inv_eq_sq (V:ℕ):
    ∑vp∈b50 1 V×ˢ b50 1 V,(1:ℝ)/(vp.1:ℝ)*(1/(vp.2:ℝ))=
      (∑v∈b50 1 V,(1:ℝ)/(v:ℝ))^2:=by
  rw [Finset.sum_product,sq,b87]
  refine b55 rfl fun v₁ _=>?_
  rw [b53]
private lemma main_H2_params (I:PartDInputs) {x:ℝ}
    (hx:b1 (b1 (b1 (100:ℝ)))≤x):
    let u:=b0 (b0 x)
    let N:=⌊x⌋₊
    let V:=⌊b0 x^2⌋₊
    let Y:ℝ:=b0 x^(44/100:ℝ)
    let z₀:ℕ:=⌊x^(1/(400*u))⌋₊
    b1 100≤u∧(10^12:ℝ)≤u∧4≤x∧1000≤b0 x∧
    b0 u≤u/100∧0<b0 u∧
    b1 (10^9:ℝ)≤Y∧b0 Y=(44/100:ℝ)*u∧
    b1 20≤(z₀:ℝ)∧2≤z₀∧(z₀:ℝ)≤x^(1/(400*u))∧
    5000*b0 Y≤b0 (z₀:ℝ)∧
    (1/b0 (z₀:ℝ))*(2*(b0 (4*Y))^2+40)≤1/((4*Y)*b2 (4*Y))∧
    b1 20≤(N:ℝ)∧
    b0 (b0 (N:ℝ))≤u∧
    b0 (b0 (z₀:ℝ))≤u∧
    u - b0 u - 7≤b0 (b0 (z₀:ℝ))∧
    1≤V∧∑v∈b50 1 V,(1:ℝ)/(v:ℝ)≤3*u:=by
  intro u N V Y z₀
  have k:b1 (b1 (100:ℝ))≤b0 x:=by
    have:=b3 (b5 _) hx; rwa [b21] at this
  have B:b1 (100:ℝ)≤u:=by
    have:=b3 (b5 _) k; rwa [b21] at this
  have T:b1 (30:ℝ)≤u:=
    (b10.mpr (by norm_num:(30:ℝ)≤100)).trans B
  have E:(10^12:ℝ)≤b1 (30:ℝ):=by
    have c:(2.7:ℝ)≤b1 1:=by linarith only [b46]
    have l:(2.7:ℝ)^30≤b1 1^30:=pow_le_pow_left₀ (by norm_num) c 30
    rw [←b22] at l; norm_num at l⊢; linarith only [l]
  have a:(10^12:ℝ)≤u:=E.trans T
  have b:0<u:=by linarith only [a]
  have d:0<b0 x:=lt_of_lt_of_le (b5 _) k
  have F:b0 x=b1 u:=(b19 d).symm
  have m:1000≤b0 x:=by
    have h1:(1000:ℝ)≤b1 (100:ℝ):=by linarith only [E,b10.mpr (by norm_num:(30:ℝ)≤100)]
    have h2:(1000:ℝ)≤b1 (b1 (100:ℝ)):=by linarith only [h1,b13 (b1 (100:ℝ))]
    linarith only [h2,k]
  have G:4≤x:=by
    have h1:b0 x≤x:=by linarith only [b12 (by linarith only [b5 (b1 (b1 (100:ℝ))),hx]:0<x)]
    linarith only [h1,m]
  have e:0<x:=by linarith only [G]
  have U:b0 u≤u/100:=by
    have h1:=b12 (show 0<u/1000 by positivity)
    have W:b0 1000≤7:=by
      have za:(1000:ℝ)≤b1 7:=by
        have c:(2.7:ℝ)≤b1 1:=by linarith only [b46]
        have h7:=pow_le_pow_left₀ (by norm_num) c 7
        rw [←b22] at h7; norm_num at h7⊢; linarith only [h7]
      calc b0 1000≤b0 (b1 7):=b3 (by norm_num) za
        _=7:=b21 7
    rw [b28 b.ne' (by norm_num)] at h1
    linarith only [h1,W,a]
  have zb:0<b0 u:=b8 (by linarith only [a])
  have n:0<Y:=b4 d _
  have j:b0 Y=(44/100:ℝ)*u:=by
    dsimp only [Y,u]; rw [b38 d]
  have H:b1 (10^9:ℝ)≤Y:=by
    rw [←b19 n,j]; apply b10.mpr; linarith only [a]
  have o:b0 (x^(1/(400*u)))=b0 x/(400*u):=by
    rw [b38 e]; ring
  have p:b1 (u/2)≤b0 x/(400*u):=by
    rw [F,le_div_iff₀ (by positivity)]
    have h1:400*u≤b1 (u/2):=by
      have f:=exp_dom_pow4 (t:=u/2) (by linarith only [b])
      have g:(10^12:ℝ)^3≤u^3:=pow_le_pow_left₀ (by positivity) a 3
      have h:(u/2)^4/24=(1/384:ℝ)*u*u^3:=by ring
      have q:400*u≤(u/2)^4/24:=by
        rw [h]; nlinarith only [g,b]
      linarith only [f,q]
    have h2:b1 (u/2)*b1 (u/2)=b1 u:=by rw [←b14]; congr 1; ring
    nlinarith only [h1,h2,b5 (u/2)]
  have J:2*b1 (20:ℝ)≤x^(1/(400*u)):=by
    rw [←b19 (b4 e _),o]
    have h1:(22:ℝ)≤b1 (u/2):=by
      linarith only [b13 (u/2),a]
    have h2:2*b1 20≤b1 22:=by
      have zc:(2:ℝ)≤b1 2:=by linarith only [b13 (2:ℝ)]
      calc 2*b1 20≤b1 2*b1 20:=mul_le_mul_of_nonneg_right zc (b5 _).le
        _=b1 22:=by rw [←b14]; norm_num
    exact h2.trans (b10.mpr (h1.trans p))
  have M:(1/2:ℝ)*x^(1/(400*u))≤(z₀:ℝ):=by
    have h1:x^(1/(400*u)) - 1<(z₀:ℝ):=b122 _
    have h2:(2:ℝ)≤x^(1/(400*u)):=by linarith only [J,b33 (by norm_num:(0:ℝ)≤20)]
    linarith only [h1,h2]
  have P:(z₀:ℝ)≤x^(1/(400*u)):=b100 (b6 e.le _)
  have S:b1 20≤(z₀:ℝ):=by linarith only [M,J]
  have zd:2≤z₀:=by
    have:(2:ℝ)≤(z₀:ℝ):=by linarith only [S,b13 (20:ℝ)]
    exact_mod_cast this
  have ze:(0:ℝ)<(z₀:ℝ):=by positivity
  have zf:b0 x/(400*u) - 1≤b0 (z₀:ℝ):=by
    have h1:=b3 (by positivity) M
    rw [b31 (by norm_num) (b4 e _).ne',o] at h1
    have zg:(-1:ℝ)≤b0 (1/2):=by
      rw [one_div,b45]
      linarith only [b12 (by norm_num:(0:ℝ)<2)]
    linarith only [h1,zg]
  have zh:b0 (z₀:ℝ)≤b0 x/(400*u):=by
    have h1:=b3 ze P; rwa [o] at h1
  have i:b0 x/(800*u)≤b0 (z₀:ℝ):=by
    have h1:(2:ℝ)≤b0 x/(400*u):=by linarith only [p,b13 (u/2),a]
    have h2:b0 x/(800*u)=(1/2:ℝ)*(b0 x/(400*u)):=by ring
    linarith only [h1,h2,zf]
  have zi:5000*b0 Y≤b0 (z₀:ℝ):=by
    rw [j]
    have h1:5000*(44/100:ℝ)*u≤b1 (u/2)/2:=by
      have f:=exp_dom_pow4 (t:=u/2) (by linarith only [b])
      have g:(10^12:ℝ)^3≤u^3:=pow_le_pow_left₀ (by positivity) a 3
      have h:(u/2)^4/48=(1/768:ℝ)*u*u^3:=by ring
      have q:5000*(44/100:ℝ)*u≤(u/2)^4/48:=by
        rw [h]; nlinarith only [g,b]
      linarith only [f,q]
    have h2:b0 x/(800*u)=(1/2:ℝ)*(b0 x/(400*u)):=by ring
    linarith only [h1,h2,p,i]
  have zj:(1/b0 (z₀:ℝ))*(2*(b0 (4*Y))^2+40)≤
      1/((4*Y)*b2 (4*Y)):=by
    have zH:0<4*Y:=by positivity
    have zk:b0 (4*Y)≤u:=by
      rw [b31 (by norm_num) n.ne',j]
      have zl:b0 4≤4:=by linarith only [b12 (by norm_num:(0:ℝ)<4)]
      linarith only [zl,a]
    have zm:2*(b0 (4*Y))^2+40≤3*u^2:=by
      have zn:0≤b0 (4*Y):=b16 (by linarith only [H,b33 (by norm_num:(0:ℝ)≤10^9)])
      have w:=sq_le_sq' (by linarith only [zn,b]) zk
      have zo:40≤u^2:=by nlinarith only [a]
      linarith only [w,zo]
    have zp:(4*Y)*b2 (4*Y)≤8*b1 ((66/100:ℝ)*u):=by
      have w:b2 (4*Y)=2*b2 Y:=by
        rw [Real.sqrt_mul (by norm_num),show b2 4=2 by norm_num]
      rw [w]
      have zq:Y*b2 Y=b1 ((66/100:ℝ)*u):=by
        rw [b29,←Real.rpow_one_add' n.le (by norm_num)]
        dsimp only [Y]; rw [←b9 d.le,b25 d]
        congr 1; dsimp only [u]; ring
      linarith only [zq]
    have zr:(2*(b0 (4*Y))^2+40)*((4*Y)*b2 (4*Y))≤b0 (z₀:ℝ):=by
      have h1:(3*u^2)*(8*b1 ((66/100:ℝ)*u))≤b1 u/(800*u):=by
        rw [le_div_iff₀ (by positivity)]
        have f:=exp_dom_pow4 (t:=(34/100:ℝ)*u) (by linarith only [b])
        have zs:19200*u^3≤((34/100:ℝ)*u)^4/24:=by
          have h:((34/100:ℝ)*u)^4/24=((34/100:ℝ)^4/24)*u*u^3:=by ring
          have g:0≤u^3:=pow_nonneg b.le 3
          have zt:(19200:ℝ)≤((34/100:ℝ)^4/24)*u:=by linarith only [a]
          rw [h]; nlinarith only [zt,g]
        have zu:b1 ((66/100:ℝ)*u)*b1 ((34/100:ℝ)*u)=b1 u:=by
          rw [←b14]; congr 1; ring
        have zv:=mul_le_mul_of_nonneg_left (zs.trans f) (b5 ((66/100:ℝ)*u)).le
        linarith only [zv,zu,show (3*u^2)*(8*b1 ((66/100:ℝ)*u))*(800*u)=
            b1 ((66/100:ℝ)*u)*(19200*u^3) by ring]
      have h2:(2*(b0 (4*Y))^2+40)*((4*Y)*b2 (4*Y))≤
          (3*u^2)*(8*b1 ((66/100:ℝ)*u)):=
        mul_le_mul zm zp (by positivity) (by positivity)
      rw [←F] at h1
      linarith only [h1,h2,i]
    have y:0<b0 (z₀:ℝ):=by
      have:(0:ℝ)<b0 x/(800*u):=by positivity
      linarith only [this,i]
    rw [one_div_mul_eq_div,div_le_div_iff₀ y (by positivity)]
    linarith only [zr]
  have z:b1 20≤(N:ℝ):=by
    have h1:x - 1<(N:ℝ):=b122 x
    have h2:b1 20+1≤x:=by
      have zw:(21:ℝ)≤b1 (b1 100):=by
        have zx:(30:ℝ)≤b1 100:=by linarith only [b13 (100:ℝ)]
        linarith only [zx,b13 (b1 100)]
      have zy:b1 21≤x:=(b10.mpr zw).trans hx
      have zz:b1 20+1≤b1 21:=by
        have c:(2:ℝ)≤b1 1:=by linarith only [b13 (1:ℝ)]
        have zA:b1 20*2≤b1 21:=by
          calc b1 20*2≤b1 20*b1 1:=mul_le_mul_of_nonneg_left c (b5 _).le
            _=b1 21:=by rw [←b14]; norm_num
        linarith only [zA,b33 (by norm_num:(0:ℝ)≤20)]
      linarith only [zy,zz]
    linarith only [h1,h2]
  have zB:b0 (b0 (N:ℝ))≤u:=
    b3 (b8 (by linarith only [z,b13 (20:ℝ)]))
      (b3 (by linarith only [z,b5 (20:ℝ)]) (b100 e.le))
  have zC:b0 (b0 (z₀:ℝ))≤u:=by
    have h1:b0 (z₀:ℝ)≤b0 x:=zh.trans (div_le_self d.le (by linarith only [a]))
    have y:0<b0 (z₀:ℝ):=by
      have:(0:ℝ)<b0 x/(800*u):=by positivity
      linarith only [this,i]
    exact b3 y h1
  have zD:u - b0 u - 7≤b0 (b0 (z₀:ℝ)):=by
    have h1:=b3 (by positivity) i
    rw [b28 d.ne' (by positivity),b31 (by norm_num) b.ne'] at h1
    have zE:b0 800≤7:=by
      have zF:(800:ℝ)≤b1 7:=by
        have c:(2.7:ℝ)≤b1 1:=by linarith only [b46]
        have h7:=pow_le_pow_left₀ (by norm_num) c 7
        rw [←b22] at h7; norm_num at h7⊢; linarith only [h7]
      calc b0 800≤b0 (b1 7):=b3 (by norm_num) zF
        _=7:=b21 7
    dsimp only [u] at h1⊢; linarith only [h1,zE]
  have A:1≤V:=b102 (by
    have h1:(1:ℝ)≤b0 x^2:=by nlinarith only [m]
    exact_mod_cast h1)
  have zG:∑v∈b50 1 V,(1:ℝ)/(v:ℝ)≤3*u:=by
    have h1:=I.harmonic_le_one_add_log V A
    have h2:b0 (V:ℝ)≤2*u:=by
      calc b0 (V:ℝ)≤b0 (b0 x^2):=
            b3 (by exact_mod_cast A) (b100 (sq_nonneg _))
        _=2*u:=by rw [b24]; push_cast; rfl
    linarith only [h1,h2,a]
  exact ⟨B,a,G,m,U,zb,H,j,
    S,zd,P,zi,zj,z,zB,zC,
    zD,A,zG⟩
private lemma main_H2_splus_rel (I:PartDInputs) {x Y:ℝ} {z₀ v₁ v₂:ℕ}
    (hx:4≤x) (_hlogx_pos:0<b0 x)
    (c:(10^12:ℝ)≤b0 (b0 x))
    (l:b1 (10^9:ℝ)≤Y)
    (m:b0 Y=(44/100:ℝ)*b0 (b0 x))
    (F:b1 20≤(z₀:ℝ)) (G:2≤z₀)
    (H:(z₀:ℝ)≤x^(1/(400*b0 (b0 x))))
    (J:b1 20≤((⌊x⌋₊:ℕ):ℝ))
    (M:b0 (b0 ((⌊x⌋₊:ℕ):ℝ))≤b0 (b0 x))
    (P:b0 (b0 (z₀:ℝ))≤b0 (b0 x))
    (S:b0 (b0 x) - b0 (b0 (b0 x)) - 7≤b0 (b0 (z₀:ℝ)))
    (T:∀ d:ℕ,Squarefree d→1≤d→(d:ℝ)≤Y→
      ∑q∈(b50 1 z₀).filter Nat.Prime,(I.chiNegDInt d q:ℝ)/(q:ℝ)≤b0 (b0 (4*Y)+3)+9)
    (U:1≤v₁) (V:1≤v₂) (zB:True)
    (n:((v₁*v₂:ℕ):ℝ)≤Y):
    let u:=b0 (b0 x)
    let N:=⌊x⌋₊
    let D:=v₁*v₂
    let d:=I.sqfreePart D
    let Lplus:=(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣D∧jacobiSym (-(D:ℤ)) p=1)
    let Lminus:=(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣D∧jacobiSym (-(D:ℤ)) p= -1)
    let Splus:=∑p∈Lplus,(1:ℝ)/(p:ℝ)
    Squarefree d∧1≤d∧(d:ℝ)≤Y∧
    Splus≤(1/2:ℝ)*u+b0 u+70∧
    ∑p∈((b50 1 N).filter Nat.Prime) \ (Lplus∪Lminus),(1:ℝ)/(p:ℝ)≤2*b0 u+120:=by
  intro u N D d Lplus Lminus Splus
  have zC:0<u:=by linarith only [c]
  have W:0<Y:=lt_of_lt_of_le (b5 _) l
  have b:0<D:=b104 U V
  have e:Squarefree d:=I.sqfreePart_squarefree D
  have f:1≤d:=I.sqfreePart_pos D
  have o:d≤D:=b109 b (I.sqfreePart_dvd b)
  have t:(d:ℝ)≤Y:=(b120.mpr o).trans n
  have za:1≤D:=f.trans o
  have zb:=I.mertens_upper_exact J
  have zc:=I.mertens_upper_exact F
  have zd:=I.mertens_lower_Icc z₀ G
  set Pz_all:=(b50 1 z₀).filter Nat.Prime
  set Pz:=(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣D)
  have v:∀ p∈Pz,jacobiSym (-(D:ℤ)) p=I.chiNegDInt d p∧
      (jacobiSym (-(D:ℤ)) p=1∨jacobiSym (-(D:ℤ)) p= -1):=by
    intro p hp
    have hm:=b52.mp hp
    have w:3≤p:=(b51.mp hm.1).1
    have a:p.Prime:=hm.2.1
    have y:¬ p∣D:=hm.2.2
    have ze:Odd p:=a.odd_of_ne_two (by omega)
    have z:jacobiSym (-(D:ℤ)) p=jacobiSym (-(d:ℤ)) p:=I.jacobiSym_neg_eq_sqfreePart b a y
    have zf:jacobiSym (-(D:ℤ)) p=I.chiNegDInt d p:=by
      rw [z,I.chiNegDInt_eq_jacobiSym_neg e ze]
    have zg:b175 (-(d:ℤ)) p=1:=by
      have g:¬ p∣d:=fun i=>y (i.trans (I.sqfreePart_dvd b))
      have zh:Nat.Coprime d p:=(a.coprime_iff_not_dvd.mpr g).symm
      simpa [b175,Int.natAbs_neg,b176] using zh.gcd_eq_one
    exact ⟨zf,z ▸ jacobiSym.eq_one_or_neg_one zg⟩
  have zi:Splus=
      (1/2:ℝ)*(∑p∈Pz,(1:ℝ)/(p:ℝ))+
      (1/2:ℝ)*(∑p∈Pz,(I.chiNegDInt d p:ℝ)/(p:ℝ)):=by
    have zj:Lplus=Pz.filter (fun p=>jacobiSym (-(D:ℤ)) p=1):=by
      ext p; simp only [Lplus,Pz,b52]; tauto
    dsimp only [Splus]
    rw [zj,b64,←mul_add,←b72,b53]
    refine b55 rfl fun p hp=>?_
    obtain ⟨A,zk⟩:=v p hp
    rcases zk with h1 | j
    · rw [if_pos h1,←A,h1]; push_cast; ring
    · rw [if_neg (by omega),←A,j]; push_cast; ring
  have zl:∑p∈D.primeFactors,(1:ℝ)/(p:ℝ)≤b0 u+6:=by
    have h1:=sum_inv_primeFactors_le I za
    have h2:b0 (D:ℝ)+2≤u:=by
      have zm:b0 (D:ℝ)≤(44/100:ℝ)*u:=by
        rw [←m]; exact b3 (by positivity) n
      linarith only [zm,c]
    have h3:b0 (b0 (D:ℝ)+2)≤b0 u:=
      b3 (by linarith only [b16 (by exact_mod_cast (by omega:1≤D):(1:ℝ)≤(D:ℝ))]) h2
    linarith only [h1,h3]
  have B:∑p∈Pz_all \ Pz,(1:ℝ)/(p:ℝ)≤b0 u+7:=by
    have zn:Pz_all \ Pz⊆insert 2 D.primeFactors:=by
      intro p hp
      have hm:=b75.mp hp
      have hf:=b52.mp hm.1
      have a:p.Prime:=hf.2
      by_cases zo:p=2
      · subst zo; exact b95 _ _
      · have w:3≤p:=by have:=a.two_le; omega
        have i:p∣D:=by
          by_contra g
          exact hm.2 (b52.mpr ⟨b51.mpr ⟨w,(b51.mp hf.1).2⟩,a,g⟩)
        exact b83 (b115.mpr ⟨a,i,b.ne'⟩)
    have zp:∑p∈insert 2 D.primeFactors,(1:ℝ)/(p:ℝ)≤(1:ℝ)/2+∑p∈D.primeFactors,(1:ℝ)/(p:ℝ):=by
      by_cases h2:2∈D.primeFactors
      · rw [Finset.insert_eq_of_mem h2]; linarith
      · rw [b74 h2]; norm_num
    calc ∑p∈Pz_all \ Pz,(1:ℝ)/(p:ℝ)
        ≤ ∑p∈insert 2 D.primeFactors,(1:ℝ)/(p:ℝ):=
          b57 zn fun p _ _=>by positivity
      _≤(1:ℝ)/2+∑p∈D.primeFactors,(1:ℝ)/(p:ℝ):=zp
      _≤b0 u+7:=by linarith only [zl]
  have k:Pz⊆Pz_all:=fun p hp=>
    b52.mpr ⟨b51.mpr ⟨by have:=(b51.mp (b52.mp hp).1).1; omega,
      (b51.mp (b52.mp hp).1).2⟩,(b52.mp hp).2.1⟩
  have zq:|∑p∈Pz_all,(I.chiNegDInt d p:ℝ)/(p:ℝ) -
      ∑p∈Pz,(I.chiNegDInt d p:ℝ)/(p:ℝ)|≤b0 u+7:=by
    rw [←b92 k,add_sub_cancel_right]
    calc |∑p∈Pz_all \ Pz,(I.chiNegDInt d p:ℝ)/(p:ℝ)|
        ≤ ∑p∈Pz_all \ Pz,|(I.chiNegDInt d p:ℝ)/(p:ℝ)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑p∈Pz_all \ Pz,(1:ℝ)/(p:ℝ):=by
          refine b54 fun p _=>?_
          rw [abs_div,abs_of_nonneg (b99 (α:=ℝ) p)]
          have h1:|(I.chiNegDInt d p:ℝ)|≤1:=by
            rcases I.chiNegDInt_values d p with h | h | h<;>simp [h]
          exact div_le_div_of_nonneg_right h1 (b99 (α:=ℝ) p)
      _≤b0 u+7:=B
  have zr:u - 2*b0 u - 16≤∑p∈Pz,(1:ℝ)/(p:ℝ):=by
    have h1:∑p∈Pz_all,(1:ℝ)/(p:ℝ)=
        (∑p∈Pz_all \ Pz,(1:ℝ)/(p:ℝ))+∑p∈Pz,(1:ℝ)/(p:ℝ):=
      (b92 k).symm
    linarith only [h1,zd,S,B]
  have zs:∑p∈Pz,(1:ℝ)/(p:ℝ)≤u+90:=by
    have h1:∑p∈Pz,(1:ℝ)/(p:ℝ)≤∑p∈Pz_all,(1:ℝ)/(p:ℝ):=
      b57 k fun p _ _=>by positivity
    linarith only [h1,zc,P]
  have zt:∑p∈Pz_all,(I.chiNegDInt d p:ℝ)/(p:ℝ)≤b0 u+12:=by
    have h1:=T d e f t
    have h2:b0 (4*Y)+3≤u:=by
      rw [b31 (by norm_num) W.ne',m]
      have zu:b0 4≤4:=by linarith only [b12 (by norm_num:(0:ℝ)<4)]
      linarith only [zu,c]
    have h3:b0 (b0 (4*Y)+3)≤b0 u:=
      b3 (by linarith only [b16 (by linarith only [l,b33 (by norm_num:(0:ℝ)≤10^9)]:(1:ℝ)≤4*Y)]) h2
    linarith only [h1,h3]
  have zv:Splus≤(1/2:ℝ)*u+b0 u+70:=by
    have E:=abs_le.mp zq
    linarith only [zi,zs,zt,E.1,E.2]
  have zw:∑p∈((b50 1 N).filter Nat.Prime) \ (Lplus∪Lminus),(1:ℝ)/(p:ℝ)≤
      2*b0 u+120:=by
    have zx:Lplus∪Lminus=Pz:=by
      ext p; simp only [Finset.mem_union,Lplus,Lminus,Pz,b52]
      constructor
      · rintro (⟨h1,h2,h3,_⟩ | ⟨h1,h2,h3,_⟩)<;>exact ⟨h1,h2,h3⟩
      · intro hp
        rcases (v p (b52.mpr hp)).2 with h1 | j
        · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2,h1⟩
        · exact Or.inr ⟨hp.1,hp.2.1,hp.2.2,j⟩
    rw [zx]
    have zy:z₀≤N:=b102 (H.trans (by
      calc x^(1/(400*u))≤x^(1:ℝ):=
            b7 (by linarith only [hx]) (by
              rw [div_le_one (by positivity)]; linarith only [c])
        _=x:=b23 x))
    have zz:Pz⊆(b50 1 N).filter Nat.Prime:=fun p hp=>
      b52.mpr ⟨b51.mpr ⟨by have:=(b51.mp (b52.mp hp).1).1; omega,
        (b51.mp (b52.mp hp).1).2.trans zy⟩,(b52.mp hp).2.1⟩
    have zA:(∑p∈((b50 1 N).filter Nat.Prime) \ Pz,(1:ℝ)/(p:ℝ))+
        ∑p∈Pz,(1:ℝ)/(p:ℝ)=∑p∈(b50 1 N).filter Nat.Prime,(1:ℝ)/(p:ℝ):=
      b92 zz
    linarith only [zA,zb,M,zr]
  exact ⟨e,f,t,zv,zw⟩
private lemma main_H2_case2_err {x:ℝ} {z₀ K Msel V:ℕ} {pairSmall:Finset (ℕ×ℕ)}
    (hx:4≤x) (b:1000≤b0 x)
    (i:(10^12:ℝ)≤b0 (b0 x))
    (B:2≤z₀) (e:(z₀:ℝ)≤x^(1/(400*b0 (b0 x))))
    (j:K=⌊2*b0 (b0 x)⌋₊)
    (k:Msel=⌊10*b0 (b0 x)⌋₊)
    (l:V=⌊b0 x^2⌋₊)
    (m:pairSmall⊆b50 1 V×ˢ b50 1 V):
    let Y:ℝ:=b0 x^(44/100:ℝ)
    let alpha:ℝ:=1 - (2:ℝ)^(-(1:ℝ)/3)
    (pairSmall.card:ℝ)*
      (50*Y^(1/2:ℝ)*(2:ℝ)^K*((z₀:ℝ)^K)*((z₀:ℝ)^(4*Msel))*(b2 x+1))≤
      x/b0 x^alpha:=by
  intro Y alpha
  set u:=b0 (b0 x)
  have a:0<x:=by linarith only [hx]
  have c:0<b0 x:=by linarith only [b]
  have E:0<u:=by linarith only [i]
  have f:(0:ℝ)<(z₀:ℝ):=by positivity
  have n:b0 x=b1 u:=(b19 c).symm
  have o:b0 2≤1:=by linarith only [b12 (by norm_num:(0:ℝ)<2)]
  have p:=alpha_bounds
  have F:(pairSmall.card:ℝ)≤b0 x^4:=by
    have h1:pairSmall.card≤V*V:=by
      have:=b67 m; rw [Finset.card_product,b112] at this; simpa using this
    have g:(V:ℝ)≤b0 x^2:=l ▸ b100 (sq_nonneg _)
    calc (pairSmall.card:ℝ)≤(V:ℝ)*(V:ℝ):=by exact_mod_cast h1
      _≤b0 x^2*b0 x^2:=mul_le_mul g g (b99 V) (sq_nonneg _)
      _=b0 x^4:=by ring
  have G:Y^(1/2:ℝ)≤b0 x:=by
    dsimp only [Y]; rw [←b9 c.le]
    calc b0 x^((44/100:ℝ)*(1/2:ℝ))≤b0 x^(1:ℝ):=
          b7 (by linarith only [b]) (by norm_num)
      _=b0 x:=b23 _
  have h:(K:ℝ)≤2*u:=j ▸ b100 (by positivity)
  have q:(Msel:ℝ)≤10*u:=k ▸ b100 (by positivity)
  have H:(2:ℝ)^K≤b0 x^2:=by
    calc (2:ℝ)^K=b1 ((K:ℝ)*b0 2):=by
          rw [←b19 (by positivity:(0:ℝ)<(2:ℝ)^K),b24]
      _≤b1 (2*u):=b10.mpr (by nlinarith only [h,o,b99 (α:=ℝ) K])
      _=b0 x^2:=by rw [n,show (2:ℝ)*u=((2:ℕ):ℝ)*u by norm_num,b22]
  have J:(z₀:ℝ)^K≤x^(1/200:ℝ):=by
    calc (z₀:ℝ)^K≤(x^(1/(400*u)))^K:=pow_le_pow_left₀ f.le e K
      _=x^((K:ℝ)/(400*u)):=by
          rw [←b17 (x^_),←b9 a.le]; congr 1; ring
      _≤x^(1/200:ℝ):=b7 (by linarith only [hx]) (by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h])
  have M:(z₀:ℝ)^(4*Msel)≤x^(1/10:ℝ):=by
    calc (z₀:ℝ)^(4*Msel)≤(x^(1/(400*u)))^(4*Msel):=pow_le_pow_left₀ f.le e _
      _=x^(((4*Msel:ℕ):ℝ)/(400*u)):=by
          rw [←b17 (x^_),←b9 a.le]; congr 1; ring
      _≤x^(1/10:ℝ):=b7 (by linarith only [hx]) (by
          push_cast; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [q])
  have P:b2 x+1≤2*x^(1/2:ℝ):=by
    rw [b29]
    have:(1:ℝ)≤x^(1/2:ℝ):=Real.one_le_rpow (by linarith only [hx]) (by norm_num)
    linarith only [this]
  have t:100*b0 x^8≤x^(79/200:ℝ):=by
    have h1:b0 x≤40*x^(1/40:ℝ):=by
      have:=b12 (b4 a (1/40:ℝ))
      rw [b38 a] at this; linarith only [this]
    have h2:b0 x^8≤40^8*x^(1/5:ℝ):=by
      calc b0 x^8≤(40*x^(1/40:ℝ))^8:=pow_le_pow_left₀ c.le h1 8
        _=40^8*(x^(1/40:ℝ))^8:=mul_pow _ _ _
        _=40^8*x^(1/5:ℝ):=by
            rw [←b17 (x^_),←b9 a.le]; congr 2; norm_num
    have h3:100*(40:ℝ)^8≤x^(39/200:ℝ):=by
      have v:b0 (100*(40:ℝ)^8)≤40:=by
        have hc:100*(40:ℝ)^8≤b1 40:=by
          have w:(2.7:ℝ)≤b1 1:=by linarith only [b46]
          have d:=pow_le_pow_left₀ (by norm_num) w 40
          rw [←b22] at d; norm_num at d⊢; linarith only [d]
        calc b0 (100*(40:ℝ)^8)≤b0 (b1 40):=b3 (by positivity) hc
          _=40:=b21 40
      rw [b25 a,←b19 (by positivity:(0:ℝ)<100*(40:ℝ)^8)]
      exact b10.mpr (calc b0 (100*(40:ℝ)^8)≤40:=v
        _≤b0 x*(39/200:ℝ):=by linarith only [b])
    have y:100*(40^8*x^(1/5:ℝ))≤x^(39/200:ℝ)*x^(1/5:ℝ):=by
      have z:=mul_le_mul_of_nonneg_right h3 (b6 a.le (1/5:ℝ))
      linarith only [z]
    have hadd:x^(39/200:ℝ)*x^(1/5:ℝ)=x^(79/200:ℝ):=by
      rw [←b20 a]; congr 1; norm_num
    linarith only [h2,y,hadd]
  have S:b0 x^alpha≤b0 x:=by
    calc b0 x^alpha≤b0 x^(1:ℝ):=
          b7 (by linarith only [b]) (by dsimp only [alpha]; linarith only [p.2.1])
      _=b0 x:=b23 _
  have A:x^(1/200:ℝ)*x^(1/10:ℝ)*x^(1/2:ℝ)*x^(79/200:ℝ)=x:=by
    rw [←b20 a,←b20 a,←b20 a]; norm_num
  rw [le_div_iff₀ (b4 c alpha)]
  calc (pairSmall.card:ℝ)*
          (50*Y^(1/2:ℝ)*(2:ℝ)^K*((z₀:ℝ)^K)*((z₀:ℝ)^(4*Msel))*(b2 x+1))*
          b0 x^alpha
      ≤ b0 x^4*
          (50*b0 x*b0 x^2*x^(1/200:ℝ)*x^(1/10:ℝ)*(2*x^(1/2:ℝ)))*
          b0 x:=by
        gcongr
    _=(100*b0 x^8)*(x^(1/200:ℝ)*x^(1/10:ℝ)*x^(1/2:ℝ)):=by ring
    _≤x^(79/200:ℝ)*(x^(1/200:ℝ)*x^(1/10:ℝ)*x^(1/2:ℝ)):=
        mul_le_mul_of_nonneg_right t (by positivity)
    _=x:=by linarith only [A]
set_option maxHeartbeats 1200000 in
private theorem main_H2 (I:PartDInputs):
    ∃ C:ℝ,0<C∧∀ᶠ x:ℝ in Filter.atTop,
      ({n:ℕ | 0<n∧(n:ℝ)≤x∧
        ∃ u₁ v₁ u₂ v₂:ℕ,0<u₁∧0<v₁∧0<u₂∧0<v₂∧
          v₁≤Nat.floor (b0 x^2)∧v₂≤Nat.floor (b0 x^2)∧
          True∧n=u₁^2*v₁^3+u₂^2*v₂^3}.ncard:ℝ)≤
        x/b0 x^(1 - (2:ℝ)^(-(1:ℝ)/3))*b0 (b0 x)^C:=by
  refine ⟨10,by norm_num,?_⟩
  set alpha:ℝ:=1 - (2:ℝ)^(-(1:ℝ)/3)
  set a:ℝ:=(2:ℝ)^((2:ℝ)/3)
  have w:=alpha_bounds
  have zh:0<alpha:=by dsimp only [alpha]; linarith only [w.1]
  have zi:a/2=1 - alpha:=by
    dsimp only [a,alpha]
    have h1:(2:ℝ)^((2:ℝ)/3)/(2:ℝ)=(2:ℝ)^(-(1:ℝ)/3):=by
      conv_lhs=>arg 2; rw [show (2:ℝ)=(2:ℝ)^(1:ℝ) from (b23 2).symm]
      rw [←Real.rpow_sub (by norm_num)]; congr 1; norm_num
    linarith only [h1]
  have T:0<a:=b4 (by norm_num) _
  have zj:a≤2:=by
    calc a=(2:ℝ)^((2:ℝ)/3):=rfl
      _≤(2:ℝ)^(1:ℝ):=b7 (by norm_num) (by norm_num)
      _=2:=b23 2
  filter_upwards [Filter.eventually_ge_atTop (b1 (b1 (b1 (100:ℝ))))] with x hx
  set u:ℝ:=b0 (b0 x)
  set N:=⌊x⌋₊
  set V:=⌊b0 x^2⌋₊
  set Y:ℝ:=b0 x^(44/100:ℝ)
  set z₀:ℕ:=⌊x^(1/(400*u))⌋₊
  set K:ℕ:=⌊2*u⌋₊
  set Msel:ℕ:=⌊10*u⌋₊
  obtain ⟨zk,f,l,y,zl,q,U,W,
    hz0_ge_exp20,z,za,zm,zn,zo,zp,zq,
    hloglog_z0_lo,u27,A⟩:=main_H2_params I hx
  have d:0<u:=by linarith only [f]
  have B:0<x:=by linarith only [l]
  have e:0<b0 x:=by linarith only [y]
  have u28:0<Y:=b4 e _
  have zr:b0 x=b1 u:=(b19 e).symm
  have zs:=I.all_d_char_prime_sum_bounds U zm zn
  let targetSet:Set ℕ:={n:ℕ | 0<n∧(n:ℝ)≤x∧
    ∃ u₁ v₁ u₂ v₂:ℕ,0<u₁∧0<v₁∧0<u₂∧0<v₂∧
      v₁≤V∧v₂≤V∧True∧n=u₁^2*v₁^3+u₂^2*v₂^3}
  let pairSet:=(b50 1 V×ˢ b50 1 V).filter (fun vp=>True)
  let pairBig:=pairSet.filter (fun vp=>Y<((vp.1*vp.2:ℕ):ℝ))
  let pairSmall:=pairSet.filter (fun vp=>¬ Y<((vp.1*vp.2:ℕ):ℝ))
  let setOfPair:ℕ×ℕ→Finset ℕ:=fun vp=>
    (b50 1 N).filter fun n=>
      ∃ u₁ u₂:ℕ,0<u₁∧0<u₂∧n=u₁^2*vp.1^3+u₂^2*vp.2^3
  have zt:(targetSet.ncard:ℝ)≤∑vp∈pairSet,((setOfPair vp).card:ℝ):=by
    have E:targetSet⊆((pairSet.biUnion setOfPair:Finset ℕ):Set ℕ):=by
      intro n ⟨zu,zv,u₁,v₁,u₂,v₂,j,g,zw,i,zx,zy,zz,zA⟩
      rw [Finset.mem_coe,Finset.mem_biUnion]
      refine ⟨(v₁,v₂),b52.mpr ⟨b58.mpr
        ⟨b51.mpr ⟨g,zx⟩,b51.mpr ⟨i,zy⟩⟩,zz⟩,
        b52.mpr ⟨b51.mpr ⟨zu,b102 zv⟩,u₁,u₂,j,zw,zA⟩⟩
    have h1:targetSet.ncard≤(pairSet.biUnion setOfPair).card:=by
      calc targetSet.ncard≤((pairSet.biUnion setOfPair:Finset ℕ):Set ℕ).ncard:=
            b170 E (Finset.finite_toSet _)
        _=(pairSet.biUnion setOfPair).card:=Set.ncard_coe_finset _
    exact_mod_cast h1.trans b81
  have zB:∑vp∈pairBig,((setOfPair vp).card:ℝ)≤
      x/b0 x^alpha*u^3:=by
    have m:∀ vp∈pairBig,((setOfPair vp).card:ℝ)≤
        (x/b2 Y)*((1:ℝ)/(vp.1:ℝ))*((1:ℝ)/(vp.2:ℝ)):=by
      intro ⟨v₁,v₂⟩ c
      have hm:=b52.mp c
      have b:=b52.mp hm.1
      have g:1≤v₁:=(b51.mp (b58.mp b.1).1).1
      have i:1≤v₂:=(b51.mp (b58.mp b.1).2).1
      have zC:Y<((v₁*v₂:ℕ):ℝ):=hm.2
      have zD:=fixed_pair_trivial_card_le g i B.le
      have zE:(0:ℝ)<((v₁*v₂:ℕ):ℝ):=by positivity
      have zF:((v₁*v₂:ℕ):ℝ)^(3/2:ℝ)=((v₁*v₂:ℕ):ℝ)*b2 ((v₁*v₂:ℕ):ℝ):=by
        rw [b29,←Real.rpow_one_add' zE.le (by norm_num)]; congr 1; norm_num
      have zG:b2 Y≤b2 ((v₁:ℝ)*(v₂:ℝ)):=by
        rw [←b101]; exact b15 zC.le
      refine zD.trans ?_
      rw [zF,b101]
      have zH:(v₁:ℝ)*(v₂:ℝ)*b2 Y≤(v₁:ℝ)*(v₂:ℝ)*b2 ((v₁:ℝ)*(v₂:ℝ)):=
        mul_le_mul_of_nonneg_left zG (by positivity)
      calc x/((v₁:ℝ)*(v₂:ℝ)*b2 ((v₁:ℝ)*(v₂:ℝ)))
          ≤ x/((v₁:ℝ)*(v₂:ℝ)*b2 Y):=
            div_le_div_of_nonneg_left B.le (by positivity) zH
        _=(x/b2 Y)*(1/(v₁:ℝ))*(1/(v₂:ℝ)):=by ring
    have zI:b0 x^alpha≤b2 Y:=by
      rw [b29]; dsimp only [Y]; rw [←b9 e.le]
      exact b7 (by linarith only [y]) (by dsimp only [alpha]; linarith only [w.2.1])
    calc ∑vp∈pairBig,((setOfPair vp).card:ℝ)
        ≤ ∑vp∈pairBig,(x/b2 Y)*(1/(vp.1:ℝ))*(1/(vp.2:ℝ)):=b54 m
      _≤∑vp∈b50 1 V×ˢ b50 1 V,(x/b2 Y)*(1/(vp.1:ℝ))*(1/(vp.2:ℝ)):=
          b57
            ((b56 _ _).trans (b56 _ _)) fun _ _ _=>by positivity
      _=(x/b2 Y)*(∑v∈b50 1 V,(1:ℝ)/(v:ℝ))^2:=by
          rw [←sum_prod_inv_eq_sq V,b53]; refine b55 rfl fun vp _=>by ring
      _≤(x/b0 x^alpha)*(3*u)^2:=
          mul_le_mul (div_le_div_of_nonneg_left B.le (b4 e _) zI)
            (pow_le_pow_left₀ (b76 fun _ _=>by positivity) A 2)
            (sq_nonneg _) (by positivity)
      _≤x/b0 x^alpha*u^3:=by
          have:(3*u)^2≤u^3:=by nlinarith only [f]
          exact mul_le_mul_of_nonneg_left this (by positivity)
  have zb:=fun vp (c:vp∈pairSmall)=>
    let hm:=b52.mp c
    let b:=b52.mp hm.1
    main_H2_splus_rel I l e f U W hz0_ge_exp20 z za
      zo zp zq hloglog_z0_lo zs
      (b51.mp (b58.mp b.1).1).1
      (b51.mp (b58.mp b.1).2).1
      b.2 (not_lt.mp hm.2)
  let bias (vp:ℕ×ℕ):=max 0 ((u/2 - ∑p∈(b50 3 z₀).filter
    (fun p=>p.Prime∧¬ p∣vp.1*vp.2∧jacobiSym (-(vp.1*vp.2:ℤ)) p=1),(1:ℝ)/(p:ℝ))/2)
  have bh (v:ℕ×ℕ):0≤bias v:=le_max_left _ _
  have firstWeight (s:ℝ) (hs:s≤1/2*u+b0 u+70):
      2*max 0 ((u/2-s)/2)+a*s≤a*(1/2*u+b0 u+70):=by
    have zJ:1≤a:=Real.one_le_rpow (by norm_num) (by norm_num)
    rcases le_total (u/2) s with h|h
    · rw [max_eq_left (by linarith only [h]:(u/2-s)/2≤0),mul_zero,zero_add]
      exact mul_le_mul_of_nonneg_left hs T.le
    · rw [max_eq_right (by linarith only [h]:0≤(u/2-s)/2)]
      nlinarith only [zJ,h,q,mul_nonneg T.le q.le]
  have secondWeight (s:ℝ):
      -2*alpha*s - max 0 ((u/2-s)/2)≤ -alpha*u:=by
    have ha:alpha<21/100:=w.2.1
    rcases le_total (u/2) s with h|h
    · nlinarith only [zh,h,le_max_left (0:ℝ) ((u/2-s)/2)]
    · nlinarith only [ha,h,le_max_right (0:ℝ) ((u/2-s)/2)]
  let case1Of:ℕ×ℕ→Finset ℕ:=fun vp=>
    let D:=vp.1*vp.2
    let Lplus:=(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣D∧jacobiSym (-(D:ℤ)) p=1)
    (b50 1 N).filter fun n=>
      (∃ u₁ u₂:ℕ,0<u₁∧0<u₂∧n=u₁^2*vp.1^3+u₂^2*vp.2^3)∧
      ((D:ℝ)^(3/2:ℝ)*b1 (-3*bias vp)≤(2:ℝ)^((Lplus.filter (·∣n)).card))
  let case2Of:ℕ×ℕ→Finset ℕ:=fun vp=>
    let D:=vp.1*vp.2
    let Lplus:=(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣D∧jacobiSym (-(D:ℤ)) p=1)
    (b50 1 N).filter fun n=>
      (∃ u₁ u₂:ℕ,0<u₁∧0<u₂∧n=u₁^2*vp.1^3+u₂^2*vp.2^3)∧
      ((2:ℝ)^((Lplus.filter (·∣n)).card)<(D:ℝ)^(3/2:ℝ)*b1 (-3*bias vp))
  have zK:∀ vp∈pairSmall,
      ((setOfPair vp).card:ℝ)≤((case1Of vp).card:ℝ)+((case2Of vp).card:ℝ):=by
    intro vp _
    have E:setOfPair vp⊆case1Of vp∪case2Of vp:=fun n hn=>by
      by_cases h:((vp.1*vp.2:ℕ):ℝ)^(3/2:ℝ)*b1 (-3*bias vp)≤
          (2:ℝ)^((((b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣vp.1*vp.2∧jacobiSym (-(vp.1*vp.2:ℤ)) p=1)).filter (·∣n)).card)
      · exact Finset.mem_union_left _ (b52.mpr ⟨(b52.mp hn).1,(b52.mp hn).2,h⟩)
      · exact Finset.mem_union_right _ (b52.mpr ⟨(b52.mp hn).1,(b52.mp hn).2,lt_of_not_ge h⟩)
    exact_mod_cast (b67 E).trans (b94 _ _)
  have zL:∑vp∈pairSmall,((case1Of vp).card:ℝ)≤
      (2000*b1 265)*(x/b0 x^alpha)*u^6:=by
    have m:∀ vp∈pairSmall,((case1Of vp).card:ℝ)≤
        ((220*b1 265)*(x/b0 x^alpha)*u^4)*((1:ℝ)/(vp.1:ℝ)*(1/(vp.2:ℝ))):=by
      intro ⟨v₁,v₂⟩ c
      have b:=b52.mp (b52.mp c).1
      have g:1≤v₁:=(b51.mp (b58.mp b.1).1).1
      have i:1≤v₂:=(b51.mp (b58.mp b.1).2).1
      obtain ⟨_,_,_,F,zM⟩:=zb (v₁,v₂) c
      have zN:=small_D_case1_le (bias (v₁,v₂)) g i l (z₀:=z₀)
      have G:2*bias (v₁,v₂)+(2+a*(∑p∈(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣v₁*v₂∧jacobiSym (-(v₁*v₂:ℤ)) p=1),
            (1:ℝ)/(p:ℝ))+
          ∑p∈((b50 1 N).filter Nat.Prime) \
            (((b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣v₁*v₂∧jacobiSym (-(v₁*v₂:ℤ)) p=1))∪
              ((b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣v₁*v₂∧jacobiSym (-(v₁*v₂:ℤ)) p= -1))),
            (1:ℝ)/(p:ℝ))≤(1 - alpha)*u+4*b0 u+265:=by
        have H:2*bias (v₁,v₂)+a*(∑p∈(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣v₁*v₂∧jacobiSym (-(v₁*v₂:ℤ)) p=1),
            (1:ℝ)/(p:ℝ))≤a*((1/2:ℝ)*u+b0 u+70):=
          firstWeight _ F
        have zO:∑p∈((b50 1 N).filter Nat.Prime) \
            (((b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣v₁*v₂∧jacobiSym (-(v₁*v₂:ℤ)) p=1))∪
              ((b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣v₁*v₂∧jacobiSym (-(v₁*v₂:ℤ)) p= -1))),
            (1:ℝ)/(p:ℝ)≤2*b0 u+120:=zM
        have h1:a*((1/2:ℝ)*u)=(1 - alpha)*u:=by
          rw [show a*((1/2:ℝ)*u)=(a/2)*u by ring,zi]
        have h2:a*(b0 u+70)≤2*(b0 u+70):=by nlinarith only [zj,q]
        have h3:a*((1/2:ℝ)*u+b0 u+70)=a*((1/2:ℝ)*u)+a*(b0 u+70):=by ring
        linarith only [H,h1,h2,h3,zO]
      have J:b1 ((1 - alpha)*u+4*b0 u+265)=
          b1 265*b0 x/b0 x^alpha*u^4:=by
        rw [b14,b14]
        have zP:b1 (4*b0 u)=u^4:=by
          rw [show (4:ℝ)*b0 u=((4:ℕ):ℝ)*b0 u by norm_num,b22,b19 d]
        have h1:b1 ((1 - alpha)*u)=b0 x/b0 x^alpha:=by
          rw [b25 e,show b0 (b0 x)=u from rfl,
              sub_mul,one_mul,Real.exp_sub,zr,mul_comm alpha u]
        rw [zP,h1]; ring
      have M:b1 _≤b1 265*b0 x/b0 x^alpha*u^4:=
        (b10.mpr G).trans_eq J
      have zQ:=zN.trans (mul_le_mul_of_nonneg_left M (by positivity))
      refine zQ.trans_eq ?_
      rw [b101]
      field_simp [e.ne',(b4 e alpha).ne',
        (by exact_mod_cast (by omega:0<v₁):(0:ℝ)<(v₁:ℝ)).ne',
        (by exact_mod_cast (by omega:0<v₂):(0:ℝ)<(v₂:ℝ)).ne']
    calc ∑vp∈pairSmall,((case1Of vp).card:ℝ)
        ≤ ∑vp∈pairSmall,((220*b1 265)*(x/b0 x^alpha)*u^4)*
            ((1:ℝ)/(vp.1:ℝ)*(1/(vp.2:ℝ))):=b54 m
      _≤∑vp∈b50 1 V×ˢ b50 1 V,((220*b1 265)*(x/b0 x^alpha)*u^4)*
            ((1:ℝ)/(vp.1:ℝ)*(1/(vp.2:ℝ))):=
          b57
            ((b56 _ _).trans (b56 _ _)) fun _ _ _=>by positivity
      _=((220*b1 265)*(x/b0 x^alpha)*u^4)*
            (∑v∈b50 1 V,(1:ℝ)/(v:ℝ))^2:=by rw [←b53,sum_prod_inv_eq_sq V]
      _≤((220*b1 265)*(x/b0 x^alpha)*u^4)*(3*u)^2:=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b76 fun _ _=>by positivity) A 2) (by positivity)
      _≤(2000*b1 265)*(x/b0 x^alpha)*u^6:=by
          have zR:0≤b1 265*(x/b0 x^alpha)*u^6:=by positivity
          have zS:((220*b1 265)*(x/b0 x^alpha)*u^4)*(3*u)^2=
              1980*(b1 265*(x/b0 x^alpha)*u^6):=by ring
          have zT:(2000*b1 265)*(x/b0 x^alpha)*u^6=
              2000*(b1 265*(x/b0 x^alpha)*u^6):=by ring
          linarith only [zR,zS,zT]
  have zc:(1/2:ℝ)≤b0 2:=by
    have zU:b1 (1/2:ℝ)≤2:=by
      have zV:b1 (1/2:ℝ)^2=b1 1:=by rw [←b22]; norm_num
      have zW:b1 1<4:=by linarith only [b43]
      nlinarith only [zV,zW,b5 (1/2:ℝ)]
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr zU
  have zX:∀ vp∈pairSmall,
      let D:=vp.1*vp.2
      let Lplus:=(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣D∧jacobiSym (-(D:ℤ)) p=1)
      ((case2Of vp).card:ℝ)≤
        (2*Real.pi*b1 1)*(x/(D:ℝ))*b1 (-alpha*u)+
        50*Y^(1/2:ℝ)*(2:ℝ)^K*((z₀:ℝ)^K)*((z₀:ℝ)^(4*Msel))*(b2 x+1):=by
    intro ⟨v₁,v₂⟩ c
    have hm:=b52.mp c
    have b:=b52.mp hm.1
    have g:1≤v₁:=(b51.mp (b58.mp b.1).1).1
    have i:1≤v₂:=(b51.mp (b58.mp b.1).2).1
    have zd:((v₁*v₂:ℕ):ℝ)≤Y:=not_lt.mp hm.2
    obtain ⟨_,_,_,F,_⟩:=zb (v₁,v₂) c
    have zY:∀ k:ℕ,(2:ℝ)^k<((v₁*v₂:ℕ):ℝ)^(3/2:ℝ)→k≤K:=by
      intro k hk
      have ze:(k:ℝ)*b0 2≤(3/2:ℝ)*b0 Y:=by
        calc (k:ℝ)*b0 2=b0 ((2:ℝ)^k):=(b24 2 k).symm
          _≤b0 (((v₁*v₂:ℕ):ℝ)^(3/2:ℝ)):=b3 (by positivity) hk.le
          _=(3/2:ℝ)*b0 ((v₁*v₂:ℕ):ℝ):=b38 (by positivity) _
          _≤(3/2:ℝ)*b0 Y:=mul_le_mul_of_nonneg_left (b3 (by positivity) zd) (by norm_num)
      rw [W] at ze
      exact b102 (by nlinarith only [ze,zc,b99 (α:=ℝ) k,d])
    have zZ:∑p∈(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣v₁*v₂∧jacobiSym (-(v₁*v₂:ℤ)) p=1),
        (2*(p:ℝ) - 1)/(((p:ℝ) - 1)^2)≤((Msel:ℝ) - 2)*b0 2:=by
      have u0:∀ p∈(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣v₁*v₂∧jacobiSym (-(v₁*v₂:ℤ)) p=1),
          (2*(p:ℝ) - 1)/(((p:ℝ) - 1)^2)≤5*((1:ℝ)/(p:ℝ)):=by
        intro p hp
        have P:(3:ℝ)≤(p:ℝ):=by exact_mod_cast (b51.mp (b52.mp hp).1).1
        rw [mul_one_div,div_le_div_iff₀ (by nlinarith only [P]) (by linarith only [P])]
        nlinarith only [P]
      have u1:10*u - 1<(Msel:ℝ):=b122 (10*u)
      calc ∑p∈(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣v₁*v₂∧jacobiSym (-(v₁*v₂:ℤ)) p=1),
              (2*(p:ℝ) - 1)/(((p:ℝ) - 1)^2)
          ≤ ∑p∈(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣v₁*v₂∧jacobiSym (-(v₁*v₂:ℤ)) p=1),
              5*((1:ℝ)/(p:ℝ)):=b54 u0
        _=5*∑p∈(b50 3 z₀).filter (fun p=>p.Prime∧¬ p∣v₁*v₂∧jacobiSym (-(v₁*v₂:ℤ)) p=1),
              (1:ℝ)/(p:ℝ):=(b53 _ _ _).symm
        _≤5*((1/2:ℝ)*u+b0 u+70):=mul_le_mul_of_nonneg_left F (by norm_num)
        _≤((Msel:ℝ) - 2)*b0 2:=by nlinarith only [u1,zc,zl,f]
    have u2:=small_D_case2_le (bias (v₁,v₂)) (bh _) I g i (le_trans (by norm_num:1≤2) z) l zY zZ
    refine ((le_div_iff₀ (b5 _)).mpr u2).trans ?_
    rw [add_div]
    apply add_le_add
    · rw [mul_div_assoc,←Real.exp_sub]
      exact mul_le_mul_of_nonneg_left (b10.mpr (secondWeight _)) (by positivity)
    refine le_trans (div_le_self (by positivity) (Real.one_le_exp_iff.mpr (bh (v₁,v₂)))) ?_
    have u3:((v₁*v₂:ℕ):ℝ)^(1/2:ℝ)≤Y^(1/2:ℝ):=
      b32 (by positivity) zd (by norm_num)
    have u4:0≤50*((2:ℝ)^K*((z₀:ℝ)^K)*((z₀:ℝ)^(4*Msel))*(b2 x+1)):=by positivity
    have H:=mul_le_mul_of_nonneg_right u3 u4
    linarith only [H]
  have u5:=main_H2_case2_err (pairSmall:=pairSmall) l y f z za rfl rfl rfl
    ((b56 _ _).trans (b56 _ _))
  have u6:∑vp∈pairSmall,
      (2*Real.pi*b1 1)*(x/((vp.1*vp.2:ℕ):ℝ))*
        b1 (-alpha*u)≤
      (18*Real.pi*b1 61)*(x/b0 x^alpha)*u^4:=by
    have m:∀ vp∈pairSmall,
        (2*Real.pi*b1 1)*(x/((vp.1*vp.2:ℕ):ℝ))*
          b1 (-alpha*u)≤
        ((2*Real.pi*b1 61)*(x/b0 x^alpha)*u^2)*((1:ℝ)/(vp.1:ℝ)*(1/(vp.2:ℝ))):=by
      intro ⟨v₁,v₂⟩ c
      have G:-alpha*u≤ -alpha*u+2*b0 u+60:=by linarith only [q]
      have J:b1 (-alpha*u+2*b0 u+60)=b1 60/b0 x^alpha*u^2:=by
        rw [b14,b14]
        have u7:b1 (2*b0 u)=u^2:=by
          rw [show (2:ℝ)*b0 u=((2:ℕ):ℝ)*b0 u by norm_num,b22,b19 d]
        have u8:b1 (-alpha*u)=(b0 x^alpha)⁻¹:=by
          rw [b25 e,show b0 (b0 x)=u from rfl,←b39]; congr 1; ring
        rw [u7,u8]; ring
      have M:b1 _≤b1 60/b0 x^alpha*u^2:=
        (b10.mpr G).trans_eq J
      have h1:=mul_le_mul_of_nonneg_left M (show 0≤(2*Real.pi*b1 1)*(x/((v₁*v₂:ℕ):ℝ)) by positivity)
      refine h1.trans_eq ?_
      rw [b101,show b1 61=b1 1*b1 60 by rw [←b14]; norm_num]; ring
    calc ∑vp∈pairSmall,_≤∑vp∈pairSmall,((2*Real.pi*b1 61)*(x/b0 x^alpha)*u^2)*
            ((1:ℝ)/(vp.1:ℝ)*(1/(vp.2:ℝ))):=b54 m
      _≤∑vp∈b50 1 V×ˢ b50 1 V,((2*Real.pi*b1 61)*(x/b0 x^alpha)*u^2)*
            ((1:ℝ)/(vp.1:ℝ)*(1/(vp.2:ℝ))):=
          b57
            ((b56 _ _).trans (b56 _ _))
            fun _ _ _=>by positivity
      _=((2*Real.pi*b1 61)*(x/b0 x^alpha)*u^2)*
            (∑v∈b50 1 V,(1:ℝ)/(v:ℝ))^2:=by rw [←b53,sum_prod_inv_eq_sq V]
      _≤((2*Real.pi*b1 61)*(x/b0 x^alpha)*u^2)*(3*u)^2:=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b76 fun _ _=>by positivity) A 2) (by positivity)
      _=(18*Real.pi*b1 61)*(x/b0 x^alpha)*u^4:=by ring
  have u9:∑vp∈pairSmall,((case2Of vp).card:ℝ)≤
      ((18*Real.pi*b1 61)*u^4+(72*Real.pi*b1 21)*u^3+1)*
        (x/b0 x^alpha):=by
    calc ∑vp∈pairSmall,((case2Of vp).card:ℝ)
        ≤ ∑vp∈pairSmall,
            ((2*Real.pi*b1 1)*(x/((vp.1*vp.2:ℕ):ℝ))*
              b1 (-alpha*u)+
              50*Y^(1/2:ℝ)*(2:ℝ)^K*((z₀:ℝ)^K)*((z₀:ℝ)^(4*Msel))*(b2 x+1)):=
          b54 zX
      _=(∑vp∈pairSmall,(2*Real.pi*b1 1)*(x/((vp.1*vp.2:ℕ):ℝ))*
            b1 (-alpha*u))+
          (pairSmall.card:ℝ)*
            (50*Y^(1/2:ℝ)*(2:ℝ)^K*((z₀:ℝ)^K)*((z₀:ℝ)^(4*Msel))*(b2 x+1)):=by
          rw [b72,b59,nsmul_eq_mul]
      _≤(18*Real.pi*b1 61)*(x/b0 x^alpha)*u^4+
          x/b0 x^alpha:=add_le_add u6 u5
      _≤((18*Real.pi*b1 61)*u^4+(72*Real.pi*b1 21)*u^3+1)*
            (x/b0 x^alpha):=by
          have h0:0≤72*Real.pi*b1 21*u^3*(x/b0 x^alpha):=by positivity
          linarith only [h0]
  have u10:pairSet=pairBig∪pairSmall:=by
    ext vp; simp only [Finset.mem_union,pairBig,pairSmall,b52]; tauto
  have u11:Disjoint pairBig pairSmall:=by
    rw [b73]; intro vp h1 h2
    exact (b52.mp h2).2 (b52.mp h1).2
  have u12:(targetSet.ncard:ℝ)≤
      (u^3+(2000*b1 265)*u^6+
        (18*Real.pi*b1 61)*u^4+(72*Real.pi*b1 21)*u^3+1)*
        (x/b0 x^alpha):=by
    have u13:∑vp∈pairSmall,((setOfPair vp).card:ℝ)≤
        ∑vp∈pairSmall,((case1Of vp).card:ℝ)+∑vp∈pairSmall,((case2Of vp).card:ℝ):=by
      rw [←b72]; exact b54 zK
    calc (targetSet.ncard:ℝ)
        ≤ ∑vp∈pairSet,((setOfPair vp).card:ℝ):=zt
      _=(∑vp∈pairBig,((setOfPair vp).card:ℝ))+∑vp∈pairSmall,((setOfPair vp).card:ℝ):=by
          rw [u10,Finset.sum_union u11]
      _≤(x/b0 x^alpha*u^3)+
            ((2000*b1 265)*(x/b0 x^alpha)*u^6+
              ((18*Real.pi*b1 61)*u^4+(72*Real.pi*b1 21)*u^3+1)*
                (x/b0 x^alpha)):=
          add_le_add zB (u13.trans (add_le_add zL u9))
      _=(u^3+(2000*b1 265)*u^6+
            (18*Real.pi*b1 61)*u^4+(72*Real.pi*b1 21)*u^3+1)*
            (x/b0 x^alpha):=by ring
  have u14:u^3+(2000*b1 265)*u^6+
      (18*Real.pi*b1 61)*u^4+(72*Real.pi*b1 21)*u^3+1≤u^(10:ℝ):=by
    have S:b1 300≤u^3:=by
      calc b1 300=b1 (100:ℝ)^3:=by rw [←b22]; norm_num
        _≤u^3:=pow_le_pow_left₀ (b5 _).le zk 3
    have u15:(2000:ℝ)*b1 265≤b1 300:=by
      have h1:(2000:ℝ)≤b1 35:=by
        have o:=exp_dom_pow4 (t:=35) (by norm_num); norm_num at o; linarith only [o]
      calc (2000:ℝ)*b1 265≤b1 35*b1 265:=
            mul_le_mul_of_nonneg_right h1 (b5 _).le
        _=b1 300:=by rw [←b14]; norm_num
    have zf:Real.pi<4:=Real.pi_lt_four
    have u16:18*Real.pi*b1 61≤b1 300:=by
      have h1:18*Real.pi≤100:=by linarith only [zf]
      have h2:(100:ℝ)≤b1 239:=by linarith only [b13 (239:ℝ)]
      calc 18*Real.pi*b1 61≤b1 239*b1 61:=
            mul_le_mul_of_nonneg_right (h1.trans h2) (b5 _).le
        _=b1 300:=by rw [←b14]; norm_num
    have u17:72*Real.pi*b1 21≤b1 300:=by
      have h1:72*Real.pi≤300:=by linarith only [zf]
      have h2:(300:ℝ)≤b1 279:=by
        have o:=exp_dom_pow4 (t:=279) (by norm_num); norm_num at o; linarith only [o]
      calc 72*Real.pi*b1 21≤b1 279*b1 21:=
            mul_le_mul_of_nonneg_right (h1.trans h2) (b5 _).le
        _=b1 300:=by rw [←b14]; norm_num
    have u18:u^(10:ℝ)=u^(10:ℕ):=b17 u 10
    rw [u18]
    have j:(1:ℝ)≤u:=by linarith only [f]
    have u19:u^3≤u^9:=pow_le_pow_right₀ j (by omega)
    have u20:u^4≤u^6:=pow_le_pow_right₀ j (by omega)
    have u21:u^3≤u^6:=pow_le_pow_right₀ j (by omega)
    have u22:(1:ℝ)≤u^9:= one_le_pow₀ j
    have u23:(2000*b1 265)*u^6≤u^9:=by
      have h1:=mul_le_mul_of_nonneg_right (u15.trans S) (pow_nonneg d.le 6)
      linarith only [h1,show u^3*u^6=u^9 by ring]
    have u24:(18*Real.pi*b1 61)*u^4≤u^9:=by
      have h1:=mul_le_mul (u16.trans S) u20 (pow_nonneg d.le 4) (pow_nonneg d.le 3)
      linarith only [h1,show u^3*u^6=u^9 by ring]
    have u25:(72*Real.pi*b1 21)*u^3≤u^9:=by
      have h1:=mul_le_mul (u17.trans S) u21 (pow_nonneg d.le 3) (pow_nonneg d.le 3)
      linarith only [h1,show u^3*u^6=u^9 by ring]
    have u26:5*u^9≤u^10:=by
      rw [show u^10=u*u^9 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [f]) (pow_nonneg d.le 9)
    linarith only [u19,u22,u23,u24,u25,u26]
  have zg:=u12.trans (mul_le_mul_of_nonneg_right u14 (by positivity))
  dsimp only [targetSet,V,u,alpha] at zg
  exact zg.trans_eq (mul_comm _ _)
end Helpers
theorem main:H1→H2→BG3.H2:=by
  rintro ⟨a,sqfreePart,chiNegDInt,b,c,d,e,
    hchi_val,f,g⟩ ⟨h,i⟩
  let I:PartDInputs:={
    sqfreePart:=sqfreePart,
    sqfreePart_pos:=b,
    sqfreePart_squarefree:=c,
    sqfreePart_dvd:=fun hn=>d _ hn,
    jacobiSym_neg_eq_sqfreePart:=fun hD hp hpD=>e _ _ hD hp hpD,
    chiNegDInt:=chiNegDInt,
    chiNegDInt_values:=hchi_val,
    chiNegDInt_eq_jacobiSym_neg:=fun hd hp=>f _ _ hd hp,
    mertens_upper_exact:=fun hX=>a _ hX,
    all_d_char_prime_sum_bounds:=fun {Y} hY {Z} hYZ hlip=>g Y hY Z hYZ hlip,
    mertens_lower_Icc:=h,
    harmonic_le_one_add_log:=harmonic_le_one_add_log,
    inv_sq_sum_le_one:=inv_sq_sum_le_one,
    squarefree_prod_primes:=squarefree_prod_primes,
    primeFactors_prod_primes:=primeFactors_prod_primes,
    selberg_quad_upper_chernoff_gen:=fun {c₁ c₂ m₀} hc1 hc2 hm0 hm0_sf hm0_c1 hm0_J {L z₀ M D T} hL hz0 hD hzMD hT hSD=>
      i c₁ c₂ m₀ hc1 hc2 hm0 hm0_sf hm0_c1 hm0_J L z₀ M D T hL hz0 hD hzMD hT hSD
  }
  have hα:Erdos1081.alpha=1 - (2:ℝ)^(-(1:ℝ)/3):=by
    unfold Erdos1081.alpha
    congr 2
  simpa only [BG3.H2,hα] using main_H2 I
end BG2
namespace BG12
open Complex Real Filter Finset Topology MeasureTheory Metric Set
open scoped BigOperators ArithmeticFunction
noncomputable section
def charPartialSum {N:ℕ} (χ:DirichletCharacter ℂ N) (n:ℕ):ℂ:=
  ∑k∈Finset.range n,χ ((k+1:ℕ):ZMod N)
lemma norm_ofReal_cpow_eq_rpow {u:ℝ} (hu:0<u) (z:ℂ):
    ‖(u:ℂ)^z‖=u^z.re:=by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
lemma norm_cpow_sub_le {a b:ℝ} (ha:0<a) (d:a≤b) {s:ℂ} (hs:0< s.re):
    ‖(a:ℂ)^(-s) - (b:ℂ)^(-s)‖≤‖s‖*(b - a)*a^(-s.re - 1):=by
  have e:∀ u∈b171 a b,
      HasDerivAt (fun x:ℝ=>(x:ℂ)^(-s)) ((-s)*(u:ℂ)^(-s - 1)) u:=by
    intro u hu
    rw [b172 d] at hu
    have c:0<u:=lt_of_lt_of_le ha hu.1
    have h1:HasDerivAt (fun z:ℂ=>z^(-s)) ((-s)*(u:ℂ)^(-s - 1)) (u:ℂ):=
      (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp [c]))).hasDerivAt
    simpa [Function.comp_def] using h1.comp_ofReal
  have f:ContinuousOn (fun u:ℝ=>(-s)*(u:ℂ)^(-s - 1)) (b171 a b):=by
    intro u hu
    rw [b172 d] at hu
    have c:0<u:=lt_of_lt_of_le ha hu.1
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.mul
      ((Complex.continuousAt_ofReal_cpow_const u (-s - 1) (Or.inr (by linarith [c]))))
  have g:IntervalIntegrable (fun u:ℝ=>(-s)*(u:ℂ)^(-s - 1)) volume a b:=
    f.intervalIntegrable
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt e g
  have i:(a:ℂ)^(-s) - (b:ℂ)^(-s)= -(∫ u in a..b,(-s)*(u:ℂ)^(-s - 1)):=by
    rw [h]; ring
  rw [i,norm_neg]
  have j:∀ u∈Set.uIoc a b,‖(-s)*(u:ℂ)^(-s - 1)‖≤‖s‖*a^(-s.re - 1):=by
    intro u hu
    rw [Set.uIoc_of_le d] at hu
    have c:0<u:=lt_trans ha hu.1
    rw [norm_mul,norm_neg,norm_ofReal_cpow_eq_rpow c]
    simp only [sub_re,neg_re,one_re]
    have k:u^(-s.re - 1)≤a^(-s.re - 1):=
      b44 ha hu.1.le (by linarith [hs])
    exact mul_le_mul_of_nonneg_left k (norm_nonneg s)
  calc ‖∫ u in a..b,(-s)*(u:ℂ)^(-s - 1)‖
      ≤ (‖s‖*a^(-s.re - 1))* |b - a|:=
        intervalIntegral.norm_integral_le_of_norm_le_const j
    _=‖s‖*(b - a)*a^(-s.re - 1):=by rw [abs_of_nonneg (sub_nonneg.mpr d)]; ring
lemma summable_nat_add_one_rpow {σ:ℝ} (hσ:1<σ):
    Summable (fun n:ℕ=>((n+1:ℕ):ℝ)^(-σ)):=by
  have h:=Real.summable_nat_rpow.mpr (show -σ< -1 by linarith)
  exact h.comp_injective Nat.succ_injective
lemma tsum_rpow_neg_three_halves_le:
    ∑' n:ℕ,((n+1:ℕ):ℝ)^(-(3/2:ℝ))≤3:=by
  have e:Summable (fun n:ℕ=>((n+1:ℕ):ℝ)^(-(3/2:ℝ))):=
    summable_nat_add_one_rpow (by norm_num)
  have f:∀ k:ℕ,1≤k→
      ((k+1:ℕ):ℝ)^(-(3/2:ℝ))≤2*(1/b2 k - 1/b2 (k+1)):=by
    intro k hk
    have b:(0:ℝ)<k:=b114.mpr (by omega)
    have a:(0:ℝ)<k+1:=by linarith
    have c:0<b2 k:=b37.mpr b
    have d:0<b2 (k+1):=b37.mpr a
    have g:b2 k<b2 (k+1):=Real.sqrt_lt_sqrt b.le (by linarith)
    have h:((k+1:ℕ):ℝ)^(-(3/2:ℝ))=1/((k+1:ℝ)*b2 (k+1)):=by
      push_cast
      rw [b34 a.le,one_div]
      congr 1
      rw [show (3/2:ℝ)=1+1/2 by norm_num,b20 a,
          b23,b29]
    rw [h]
    have i:1/b2 k - 1/b2 (k+1)=
        1/(b2 k*b2 (k+1)*(b2 (k+1)+b2 k)):=by
      have j:b2 (k+1)^2 - b2 k^2=1:=by
        rw [b36 a.le,b36 b.le]; ring
      have l:0<b2 (k+1)+b2 k:=by positivity
      field_simp [c.ne',d.ne',l.ne']
      nlinarith only [j]
    rw [i]
    rw [show 2*(1/(b2 k*b2 (k+1)*(b2 (k+1)+b2 k)))=
        2/(b2 k*b2 (k+1)*(b2 (k+1)+b2 k)) by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have m:b2 k*b2 (k+1)≤(k+1:ℝ):=by
      have:b2 k*b2 (k+1)≤b2 (k+1)*b2 (k+1):=by gcongr
      rwa [b42 a.le] at this
    nlinarith only [m,g,c,d,a]
  have o:∀ N:ℕ,∑n∈Finset.range (N+1),((n+1:ℕ):ℝ)^(-(3/2:ℝ))≤3:=by
    intro N
    induction N with
    | zero=>simp
    | succ N _=>
      have p:∑n∈Finset.range (N+2),((n+1:ℕ):ℝ)^(-(3/2:ℝ))=
          1+∑k∈b60 1 (N+2),((k+1:ℕ):ℝ)^(-(3/2:ℝ)):=by
        rw [Finset.sum_range_eq_add_Ico _ (by omega:1≤N+2)]
        simp
      rw [p]
      have q:∑k∈b60 1 (N+2),2*(1/b2 k - 1/b2 (k+1))=
          2*(1/b2 1 - 1/b2 (N+2)):=by
        rw [←b53]
        congr 1
        have t:∀ M:ℕ,1≤M→
            ∑k∈b60 1 M,(1/b2 k - 1/b2 (k+1))=
              1/b2 1 - 1/b2 M:=by
          intro M hM
          induction M with
          | zero=>omega
          | succ M ih=>
            rcases eq_or_lt_of_le (b133.mp (by omega:0<M+1)) with rfl | hM1
            · simp
            · rw [Finset.sum_Ico_succ_top hM1,ih hM1]; push_cast; ring
        simpa using t (N+2) (by omega)
      have u:∑k∈b60 1 (N+2),((k+1:ℕ):ℝ)^(-(3/2:ℝ))≤
          2*(1/b2 1 - 1/b2 (N+2)):=by
        rw [←q]
        refine b54 fun k hk=>f k (b93.mp hk).1
      have v:0≤1/b2 (N+2):=by positivity
      simp only [Real.sqrt_one,div_one] at u
      linarith
  exact le_of_tendsto (e.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)) (Eventually.of_forall o)
def LAbel {N:ℕ} (χ:DirichletCharacter ℂ N) (s:ℂ):ℂ:=
  ∑' n:ℕ,charPartialSum χ (n+1)*(((n+1:ℕ):ℂ)^(-s) - ((n+2:ℕ):ℂ)^(-s))
lemma norm_LAbel_term_le {N:ℕ} (χ:DirichletCharacter ℂ N) {B:ℝ}
    (hB:∀ n,‖charPartialSum χ n‖≤B) (f:0≤B) {s:ℂ} (hs:0< s.re) (n:ℕ):
    ‖charPartialSum χ (n+1)*(((n+1:ℕ):ℂ)^(-s) - ((n+2:ℕ):ℂ)^(-s))‖≤
      B*‖s‖*((n+1:ℕ):ℝ)^(-s.re - 1):=by
  rw [norm_mul]
  have h1:=hB (n+1)
  have a:(0:ℝ)<((n+1:ℕ):ℝ):=b114.mpr (b150 n)
  have b:((n+1:ℕ):ℝ)≤((n+2:ℕ):ℝ):=by exact_mod_cast (by omega:n+1≤n+2)
  have h2:=norm_cpow_sub_le a b hs
  have c:((n+2:ℕ):ℝ) - ((n+1:ℕ):ℝ)=1:=by push_cast; ring
  rw [c,mul_one] at h2
  have d:((((n+1:ℕ):ℝ):ℂ))=((n+1:ℕ):ℂ):=by simp
  have e:((((n+2:ℕ):ℝ):ℂ))=((n+2:ℕ):ℂ):=by simp
  rw [d,e] at h2
  calc ‖charPartialSum χ (n+1)‖*‖((n+1:ℕ):ℂ)^(-s) - ((n+2:ℕ):ℂ)^(-s)‖
      ≤ B*(‖s‖*((n+1:ℕ):ℝ)^(-s.re - 1)):=by gcongr
    _=B*‖s‖*((n+1:ℕ):ℝ)^(-s.re - 1):=by ring
lemma LAbel_summable {N:ℕ} (χ:DirichletCharacter ℂ N) {B:ℝ}
    (hB:∀ n,‖charPartialSum χ n‖≤B) (a:0≤B) {s:ℂ} (hs:0< s.re):
    Summable (fun n:ℕ=>charPartialSum χ (n+1)*(((n+1:ℕ):ℂ)^(-s) - ((n+2:ℕ):ℂ)^(-s))):=by
  refine Summable.of_norm_bounded (g:=fun n:ℕ=>(B*‖s‖)*((n+1:ℕ):ℝ)^(-(s.re+1))) ?_ ?_
  · exact (summable_nat_add_one_rpow (by linarith)).mul_left _
  · intro n
    have h:=norm_LAbel_term_le χ hB a hs n
    rwa [show -s.re - 1= -(s.re+1) by ring] at h
lemma LAbel_differentiableOn {N:ℕ} (χ:DirichletCharacter ℂ N) {B:ℝ}
    (hB:∀ n,‖charPartialSum χ n‖≤B) (b:0≤B):
    DifferentiableOn ℂ (LAbel χ) {s:ℂ | 0< s.re}:=by
  intro s0 hs0
  set r:=s0.re/2 with h
  have a:0< r:=by simp only [b169] at hs0; linarith
  have i:ball s0 r⊆{s:ℂ | 0< s.re}:=by
    intro s hs
    rw [mem_ball_iff_norm] at hs
    have c:|s.re - s0.re|≤‖s - s0‖:=by simpa using b151 (s - s0)
    have h1:s0.re - s.re≤|s.re - s0.re|:=by linarith [neg_le_abs (s.re - s0.re)]
    simp only [b169]; linarith
  have d:DifferentiableOn ℂ (LAbel χ) (ball s0 r):=by
    have hM:Summable (fun n:ℕ=>(B*(‖s0‖+r))*((n+1:ℕ):ℝ)^(-(r+1))):=
      (summable_nat_add_one_rpow (by linarith)).mul_left _
    refine differentiableOn_tsum_of_summable_norm hM (fun n=>?_) isOpen_ball (fun n s hs=>?_)
    · refine (differentiableOn_const _).mul (DifferentiableOn.sub ?_ ?_)
      · exact (Differentiable.const_cpow differentiable_neg (Or.inl (b131.mpr (Nat.succ_ne_zero n)))).differentiableOn
      · exact (Differentiable.const_cpow differentiable_neg (Or.inl (b131.mpr (by omega)))).differentiableOn
    · have e:r< s.re:=by
        rw [mem_ball_iff_norm] at hs
        have c:|s.re - s0.re|≤‖s - s0‖:=by simpa using b151 (s - s0)
        linarith [neg_le_abs (s.re - s0.re)]
      have j:‖s‖≤‖s0‖+r:=by
        rw [mem_ball_iff_norm] at hs
        calc ‖s‖=‖(s - s0)+s0‖:=by ring_nf
          _≤‖s - s0‖+‖s0‖:=norm_add_le _ _
          _≤ r+‖s0‖:=by linarith
          _=‖s0‖+r:=by ring
      have f:=norm_LAbel_term_le χ hB b (lt_trans a e) n
      have g:(1:ℝ)≤((n+1:ℕ):ℝ):=by exact_mod_cast (by omega:1≤n+1)
      have k:((n+1:ℕ):ℝ)^(-s.re - 1)≤((n+1:ℕ):ℝ)^(-(r+1)):=
        b7 g (by linarith)
      calc ‖charPartialSum χ (n+1)*(((n+1:ℕ):ℂ)^(-s) - ((n+2:ℕ):ℂ)^(-s))‖
          ≤ B*‖s‖*((n+1:ℕ):ℝ)^(-s.re - 1):=f
        _≤B*(‖s0‖+r)*((n+1:ℕ):ℝ)^(-(r+1)):=by gcongr
  exact (d.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self a))).differentiableWithinAt
lemma LAbel_eq_LFunction_of_one_lt_re {N:ℕ} [NeZero N] (χ:DirichletCharacter ℂ N) {B:ℝ}
    (hB:∀ n,‖charPartialSum χ n‖≤B) (b:0≤B) {s:ℂ} (hs:1< s.re):
    LAbel χ s=b160 χ s:=by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have c:Summable (fun n:ℕ=>LSeries.term (fun n:ℕ=>χ (n:ZMod N)) s n):=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have d:=LAbel_summable χ hB b (by linarith)
  have e:∀ M:ℕ,
      ∑n∈Finset.range M,charPartialSum χ (n+1)*(((n+1:ℕ):ℂ)^(-s) - ((n+2:ℕ):ℂ)^(-s))=
        (∑k∈Finset.range (M+1),LSeries.term (fun n:ℕ=>χ (n:ZMod N)) s k) -
          charPartialSum χ M*((M+1:ℕ):ℂ)^(-s):=by
    intro M
    induction M with
    | zero=>simp [charPartialSum,LSeries.term]
    | succ M ih=>
      rw [b63,b63,ih]
      have f:LSeries.term (fun n:ℕ=>χ (n:ZMod N)) s (M+1)=
          χ ((M+1:ℕ):ZMod N)*((M+1:ℕ):ℂ)^(-s):=by
        simp [LSeries.term,div_eq_mul_inv,Complex.cpow_neg]
      have g:charPartialSum χ (M+1)=charPartialSum χ M+χ ((M+1:ℕ):ZMod N):=by
        simp [charPartialSum,b63]
      rw [f,g]
      ring
  have h:Tendsto (fun M:ℕ=>charPartialSum χ M*((M+1:ℕ):ℂ)^(-s)) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have i:Tendsto (fun M:ℕ=>B*((M+1:ℕ):ℝ)^(-s.re)) atTop (𝓝 0):=by
      have h0:Tendsto (fun M:ℕ=>((M+1:ℕ):ℝ)^(-s.re)) atTop (𝓝 0):=
        (tendsto_rpow_neg_atTop (by linarith:0< s.re)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using h0.const_mul B
    refine squeeze_zero (fun M=>norm_nonneg _) (fun M=>?_) i
    rw [norm_mul,show ((M+1:ℕ):ℂ)=(((M+1:ℕ):ℝ):ℂ) by simp,
        norm_ofReal_cpow_eq_rpow (b114.mpr (b150 M))]
    simp only [neg_re]
    gcongr
    exact hB M
  have j:=d.hasSum.tendsto_sum_nat
  have a:Tendsto (fun M:ℕ=>
      (∑k∈Finset.range (M+1),LSeries.term (fun n:ℕ=>χ (n:ZMod N)) s k) -
        charPartialSum χ M*((M+1:ℕ):ℂ)^(-s)) atTop
      (𝓝 (LSeries (fun n:ℕ=>χ (n:ZMod N)) s - 0)):=
    (c.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_zero] at a
  exact tendsto_nhds_unique j (by simpa only [e] using a)
lemma LAbel_eq_LFunction {N:ℕ} [NeZero N] (χ:DirichletCharacter ℂ N) (hχ:χ≠1) {B:ℝ}
    (hB:∀ n,‖charPartialSum χ n‖≤B) (c:0≤B) {s:ℂ} (hs:0< s.re):
    LAbel χ s=b160 χ s:=by
  have d:IsOpen {z:ℂ | 0<z.re}:=isOpen_lt continuous_const b153
  have e:Convex ℝ {z:ℂ | 0<z.re}:=by
    intro x hx y hy a b ha hb hab
    simp only [b169,add_re,b154,mul_re,ofReal_re,ofReal_im,
      zero_mul,sub_zero] at hx hy⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have f:b=1:=by linarith
      rw [f]; linarith
    · nlinarith
  have g:AnalyticOnNhd ℂ (LAbel χ) {z:ℂ | 0<z.re}:=
    (LAbel_differentiableOn χ hB c).analyticOnNhd d
  have h:AnalyticOnNhd ℂ (b160 χ) {z:ℂ | 0<z.re}:=
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd d
  have i:LAbel χ=ᶠ[𝓝 (2:ℂ)] b160 χ:=by
    have j:{z:ℂ | 1<z.re}∈𝓝 (2:ℂ):=
      (isOpen_lt continuous_const b153).mem_nhds (by simp)
    filter_upwards [j] with z hz
    exact LAbel_eq_LFunction_of_one_lt_re χ hB c hz
  exact g.eqOn_of_preconnected_of_eventuallyEq h e.isPreconnected
    (by simp:(2:ℂ)∈{z:ℂ | 0<z.re}) i hs
def ZTerm (n:ℕ) (s:ℂ):ℂ:=
  (s - 1)*((n+2:ℕ):ℂ)^(-s)+((n+2:ℕ):ℂ)^(1 - s) - ((n+1:ℕ):ℂ)^(1 - s)
def ZFn (s:ℂ):ℂ:=s+∑' n:ℕ,ZTerm n s
lemma norm_ZTerm_le (n:ℕ) {s:ℂ} (hs:0< s.re):
    ‖ZTerm n s‖≤‖s - 1‖*‖s‖*((n+1:ℕ):ℝ)^(-s.re - 1):=by
  by_cases d:s=1
  · subst d
    simp [ZTerm]
  · have ha:(0:ℝ)<((n+1:ℕ):ℝ):=b114.mpr (b150 n)
    have b:((n+1:ℕ):ℝ)≤((n+2:ℕ):ℝ):=by exact_mod_cast (by omega:n+1≤n+2)
    have e:(1:ℂ) - s≠0:=sub_ne_zero.mpr (Ne.symm d)
    have g:∫ u in ((n+1:ℕ):ℝ)..((n+2:ℕ):ℝ),(u:ℂ)^(-s)=
        (((n+2:ℕ):ℂ)^(1 - s) - ((n+1:ℕ):ℂ)^(1 - s))/(1 - s):=by
      have h:∀ u∈b171 ((n+1:ℕ):ℝ) ((n+2:ℕ):ℝ),
          HasDerivAt (fun x:ℝ=>(x:ℂ)^(1 - s)/(1 - s)) ((u:ℂ)^(-s)) u:=by
        intro u hu
        rw [b172 b] at hu
        have a:0<u:=lt_of_lt_of_le ha hu.1
        have i:HasDerivAt (fun z:ℂ=>z^(1 - s)) ((1 - s)*(u:ℂ)^(1 - s - 1)) (u:ℂ):=
          (Complex.hasStrictDerivAt_cpow_const (Or.inl (by simp [a]))).hasDerivAt
        have j:=(i.comp_ofReal).div_const (1 - s)
        simpa [mul_div_cancel_left₀ _ e,show (1:ℂ) - s - 1= -s by ring] using j
      have c:ContinuousOn (fun u:ℝ=>(u:ℂ)^(-s))
          (b171 ((n+1:ℕ):ℝ) ((n+2:ℕ):ℝ)):=by
        intro u hu
        rw [b172 b] at hu
        have a:0<u:=lt_of_lt_of_le ha hu.1
        exact (Complex.continuousAt_ofReal_cpow_const u (-s) (Or.inr (by linarith [a]))).continuousWithinAt
      have k:=intervalIntegral.integral_eq_sub_of_hasDerivAt h c.intervalIntegrable
      rw [k,←sub_div]
      simp
    have l:ZTerm n s=(s - 1)*
        ∫ u in ((n+1:ℕ):ℝ)..((n+2:ℕ):ℝ),(((n+2:ℕ):ℂ)^(-s) - (u:ℂ)^(-s)):=by
      have m:∫ _u in ((n+1:ℕ):ℝ)..((n+2:ℕ):ℝ),((n+2:ℕ):ℂ)^(-s)=
          ((n+2:ℕ):ℂ)^(-s):=by
        rw [intervalIntegral.integral_const]
        have:((n+2:ℕ):ℝ) - ((n+1:ℕ):ℝ)=1:=by push_cast; ring
        rw [this,one_smul]
      have c:ContinuousOn (fun u:ℝ=>(u:ℂ)^(-s))
          (b171 ((n+1:ℕ):ℝ) ((n+2:ℕ):ℝ)):=by
        intro u hu
        rw [b172 b] at hu
        have a:0<u:=lt_of_lt_of_le ha hu.1
        exact (Complex.continuousAt_ofReal_cpow_const u (-s) (Or.inr (by linarith [a]))).continuousWithinAt
      rw [intervalIntegral.integral_sub intervalIntegrable_const c.intervalIntegrable,
          m,g,mul_sub]
      unfold ZTerm
      have o:s - 1= -(1 - s):=by ring
      rw [o]
      field_simp [e]
      ring
    rw [l,norm_mul]
    have p:∀ u∈Set.uIoc ((n+1:ℕ):ℝ) ((n+2:ℕ):ℝ),
        ‖((n+2:ℕ):ℂ)^(-s) - (u:ℂ)^(-s)‖≤‖s‖*((n+1:ℕ):ℝ)^(-s.re - 1):=by
      intro u hu
      rw [Set.uIoc_of_le b] at hu
      have a:0<u:=lt_trans ha hu.1
      rw [norm_sub_rev]
      have f:=norm_cpow_sub_le a hu.2 hs
      have w:((n+2:ℕ):ℝ) - u≤1:=by push_cast at hu⊢; linarith [hu.1]
      have y:u^(-s.re - 1)≤((n+1:ℕ):ℝ)^(-s.re - 1):=
        b44 ha hu.1.le (by linarith)
      have q:((((n+2:ℕ):ℝ):ℂ))=((n+2:ℕ):ℂ):=by simp
      rw [q] at f
      calc ‖(u:ℂ)^(-s) - ((n+2:ℕ):ℂ)^(-s)‖
          ≤ ‖s‖*(((n+2:ℕ):ℝ) - u)*u^(-s.re - 1):=f
        _≤‖s‖*1*((n+1:ℕ):ℝ)^(-s.re - 1):=by gcongr
        _=‖s‖*((n+1:ℕ):ℝ)^(-s.re - 1):=by ring
    have t:=intervalIntegral.norm_integral_le_of_norm_le_const p
    have v:|((n+2:ℕ):ℝ) - ((n+1:ℕ):ℝ)|=1:=by push_cast; norm_num
    rw [v,mul_one] at t
    calc ‖s - 1‖*‖∫ u in ((n+1:ℕ):ℝ)..((n+2:ℕ):ℝ),
            (((n+2:ℕ):ℂ)^(-s) - (u:ℂ)^(-s))‖
        ≤ ‖s - 1‖*(‖s‖*((n+1:ℕ):ℝ)^(-s.re - 1)):=by gcongr
      _=‖s - 1‖*‖s‖*((n+1:ℕ):ℝ)^(-s.re - 1):=by ring
lemma ZTerm_summable {s:ℂ} (hs:0< s.re):Summable (fun n:ℕ=>ZTerm n s):=by
  refine Summable.of_norm_bounded (g:=fun n:ℕ=>(‖s - 1‖*‖s‖)*((n+1:ℕ):ℝ)^(-(s.re+1))) ?_ ?_
  · exact (summable_nat_add_one_rpow (by linarith)).mul_left _
  · intro n
    have h:=norm_ZTerm_le n hs
    rwa [show -s.re - 1= -(s.re+1) by ring] at h
lemma ZFn_differentiableOn:DifferentiableOn ℂ ZFn {s:ℂ | 0< s.re}:=by
  intro s0 hs0
  set r:=s0.re/2 with f
  have a:0< r:=by simp only [b169] at hs0; dsimp only [r]; linarith
  have b:DifferentiableOn ℂ (fun s=>∑' n:ℕ,ZTerm n s) (ball s0 r):=by
    have hM:Summable (fun n:ℕ=>
        ((‖s0 - 1‖+r)*(‖s0‖+r))*((n+1:ℕ):ℝ)^(-(r+1))):=
      (summable_nat_add_one_rpow (by linarith)).mul_left _
    refine differentiableOn_tsum_of_summable_norm hM (fun n=>?_) isOpen_ball (fun n s hs=>?_)
    · unfold ZTerm
      have h1:Differentiable ℂ (fun s:ℂ=>((n+2:ℕ):ℂ)^(-s)):=
        Differentiable.const_cpow differentiable_neg (Or.inl (b131.mpr (by omega)))
      have h2:Differentiable ℂ (fun s:ℂ=>((n+2:ℕ):ℂ)^(1 - s)):=
        Differentiable.const_cpow (differentiable_const 1 |>.sub differentiable_id)
          (Or.inl (b131.mpr (by omega)))
      have h3:Differentiable ℂ (fun s:ℂ=>((n+1:ℕ):ℂ)^(1 - s)):=
        Differentiable.const_cpow (differentiable_const 1 |>.sub differentiable_id)
          (Or.inl (b131.mpr (Nat.succ_ne_zero n)))
      exact ((((differentiable_id.sub (differentiable_const 1)).mul h1).add h2).sub h3).differentiableOn
    · rw [mem_ball_iff_norm] at hs
      have c:r< s.re:=by
        have g:|s.re - s0.re|≤‖s - s0‖:=by simpa [sub_re] using b151 (s - s0)
        dsimp only [r] at hs⊢
        linarith [neg_le_abs (s.re - s0.re),hs]
      have h:‖s‖≤‖s0‖+r:=by
        calc ‖s‖=‖(s - s0)+s0‖:=by ring_nf
          _≤‖s - s0‖+‖s0‖:=norm_add_le _ _
          _≤ r+‖s0‖:=by linarith
          _=‖s0‖+r:=by ring
      have i:‖s - 1‖≤‖s0 - 1‖+r:=by
        calc ‖s - 1‖=‖(s - s0)+(s0 - 1)‖:=by ring_nf
          _≤‖s - s0‖+‖s0 - 1‖:=norm_add_le _ _
          _≤ r+‖s0 - 1‖:=by linarith
          _=‖s0 - 1‖+r:=by ring
      have d:=norm_ZTerm_le n (lt_trans a c)
      have e:(1:ℝ)≤((n+1:ℕ):ℝ):=by exact_mod_cast (by omega:1≤n+1)
      have j:((n+1:ℕ):ℝ)^(-s.re - 1)≤((n+1:ℕ):ℝ)^(-(r+1)):=
        b7 e (by linarith)
      calc ‖ZTerm n s‖≤‖s - 1‖*‖s‖*((n+1:ℕ):ℝ)^(-s.re - 1):=d
        _≤(‖s0 - 1‖+r)*(‖s0‖+r)*((n+1:ℕ):ℝ)^(-(r+1)):=by gcongr
  have h1:DifferentiableAt ℂ (fun s=>∑' n:ℕ,ZTerm n s) s0:=
    b.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self a))
  exact (differentiableAt_id.add h1).differentiableWithinAt
lemma ZFn_eq_mul_riemannZeta {s:ℂ} (hs:0< s.re) (l:s≠1):
    ZFn s=(s - 1)*riemannZeta s:=by
  have m:∀ z:ℂ,1<z.re→ZFn z=(z - 1)*riemannZeta z:=by
    intro z hz
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hz]
    have o:Summable (fun n:ℕ=>1/((n+1:ℕ):ℂ)^z):=by
      have h:=(LSeriesSummable_one_iff (s:=z)).mpr hz
      have h1:=h.comp_injective Nat.succ_injective
      refine h1.congr fun n=>?_
      simp [LSeries.term]
    have p:∀ M:ℕ,
        z+∑n∈Finset.range M,ZTerm n z=
          (z - 1)*(∑n∈Finset.range (M+1),1/((n+1:ℕ):ℂ)^z)+
            ((M+1:ℕ):ℂ)^(1 - z):=by
      intro M
      induction M with
      | zero=>simp
      | succ M ih=>
        rw [b63,←add_assoc,ih]
        rw [b63 (n:=M+1),mul_add]
        simp only [ZTerm,one_div,Complex.cpow_neg]
        ring
    have q:Tendsto (fun M:ℕ=>((M+1:ℕ):ℂ)^(1 - z)) atTop (𝓝 0):=by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h0:Tendsto (fun M:ℕ=>((M+1:ℕ):ℝ)^(-(z.re - 1))) atTop (𝓝 0):=
        (tendsto_rpow_neg_atTop (by linarith:0<z.re - 1)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      refine h0.congr fun M=>?_
      rw [show ((M+1:ℕ):ℂ)=(((M+1:ℕ):ℝ):ℂ) by simp,
          norm_ofReal_cpow_eq_rpow (b114.mpr (b150 M))]
      simp only [sub_re,one_re,neg_sub]
    have u:Tendsto (fun M:ℕ=>z+∑n∈Finset.range M,ZTerm n z) atTop (𝓝 (ZFn z)):=
      ((ZTerm_summable (by linarith)).hasSum.tendsto_sum_nat).const_add z
    have e:Tendsto (fun M:ℕ=>
        (z - 1)*(∑n∈Finset.range (M+1),1/((n+1:ℕ):ℂ)^z)+
          ((M+1:ℕ):ℂ)^(1 - z)) atTop
        (𝓝 ((z - 1)*(∑' n:ℕ,1/((n+1:ℕ):ℂ)^z)+0)):=
      ((o.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul (z - 1)).add q
    rw [add_zero] at e
    simp only [←p] at e
    simp only [b124,b121] at e
    exact tendsto_nhds_unique u e
  let U:Set ℂ:={z:ℂ | 0<z.re} \ {1}
  have k:IsOpen U:=(isOpen_lt continuous_const b153).sdiff isClosed_singleton
  have v:IsPreconnected U:=by
    have c:∀ (x y:ℂ) (f:ℝ→ℂ),Continuous f→f 0=x→f 1=y→
        (∀ t∈Set.Icc (0:ℝ) 1,f t∈U)→JoinedIn U x y:=by
      intro x y f hf h0 h1 hmem
      exact ⟨⟨⟨fun t:unitInterval=>f t,hf.comp continuous_subtype_val⟩,h0,h1⟩,
        fun t=>hmem t t.2⟩
    have w:∀ z∈U,JoinedIn U z 2:=by
      intro z hz
      by_cases g:z.im=0
      · have h1:JoinedIn U z (z+I):=by
          refine c z (z+I) (fun t:ℝ=>z+(t:ℂ)*I) (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_,?_⟩
          · simp only [b169,add_re,mul_re,ofReal_re,I_re,mul_zero,
              ofReal_im,I_im,mul_one,sub_zero,add_zero]
            exact hz.1
          · intro a
            have d:=congrArg Complex.im a
            simp only [add_im,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,mul_zero,
              add_zero,one_im,g] at d
            have b:t=0:=by linarith
            rw [b,ofReal_zero,zero_mul,add_zero] at a
            exact hz.2 a
        have h2:JoinedIn U (z+I) (2+I):=by
          refine c (z+I) (2+I) (fun t:ℝ=>(1 - t:ℝ) • (z+I)+t • (2+I))
            (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_,?_⟩
          · simp only [b169,add_re,b154,mul_re,ofReal_re,ofReal_im,
              zero_mul,sub_zero,I_re,add_zero,re_ofNat]
            have i:0<z.re:=hz.1
            have A:0≤(1 - t)*z.re:=mul_nonneg (by linarith [ht.2]) i.le
            by_cases b:t=0
            · subst b; linarith
            · have B:0<t:=lt_of_le_of_ne ht.1 (Ne.symm b); linarith
          · intro a
            have d:=congrArg Complex.im a
            simp only [add_im,b154,mul_im,ofReal_re,ofReal_im,zero_mul,
              add_zero,I_im,im_ofNat,one_im,g] at d
            linarith
        have h3:JoinedIn U (2+I) 2:=by
          refine c (2+I) 2 (fun t:ℝ=>(2:ℂ)+((1 - t:ℝ):ℂ)*I)
            (by fun_prop) (by simp) (by simp) ?_
          intro t _
          refine ⟨?_,?_⟩
          · simp
          · intro a
            have j:=congrArg Complex.re a
            simp at j
        exact (h1.trans h2).trans h3
      · have h1:JoinedIn U z (2+(z.im:ℂ)*I):=by
          refine c z (2+(z.im:ℂ)*I)
            (fun t:ℝ=>(1 - t:ℝ) • z+t • (2+(z.im:ℂ)*I))
            (by fun_prop) (by simp) (by simp) ?_
          intro t ht
          refine ⟨?_,?_⟩
          · simp only [b169,add_re,b154,mul_re,ofReal_re,ofReal_im,
              zero_mul,sub_zero,I_re,mul_zero,I_im,mul_one,add_zero,re_ofNat]
            have i:0<z.re:=hz.1
            have A:0≤(1 - t)*z.re:=mul_nonneg (by linarith [ht.2]) i.le
            by_cases b:t=0
            · subst b; linarith
            · have B:0<t:=lt_of_le_of_ne ht.1 (Ne.symm b); linarith
          · intro a
            have d:=congrArg Complex.im a
            simp only [add_im,b154,mul_im,ofReal_re,ofReal_im,zero_mul,
              add_zero,I_re,I_im,mul_one,mul_zero,im_ofNat,zero_add,one_im] at d
            have:z.im=0:=by linarith
            exact g this
        have h2:JoinedIn U (2+(z.im:ℂ)*I) 2:=by
          refine c (2+(z.im:ℂ)*I) 2
            (fun t:ℝ=>(2:ℂ)+(((1 - t)*z.im:ℝ):ℂ)*I)
            (by fun_prop) (by simp) (by simp) ?_
          intro t _
          refine ⟨?_,?_⟩
          · simp
          · intro a
            have j:=congrArg Complex.re a
            simp at j
        exact h1.trans h2
    have E:IsPathConnected U:=⟨2,⟨by simp,by norm_num⟩,fun z hz=>(w z hz).symm⟩
    exact E.isConnected.isPreconnected
  have F:AnalyticOnNhd ℂ ZFn U:=
    (ZFn_differentiableOn.mono Set.sdiff_subset).analyticOnNhd k
  have G:AnalyticOnNhd ℂ (fun z=>(z - 1)*riemannZeta z) U:=by
    refine DifferentiableOn.analyticOnNhd ?_ k
    intro z hz
    exact ((differentiableAt_id.sub (differentiableAt_const 1)).mul
      (differentiableAt_riemannZeta hz.2)).differentiableWithinAt
  have H:ZFn=ᶠ[𝓝 (2:ℂ)] (fun z=>(z - 1)*riemannZeta z):=by
    have J:{z:ℂ | 1<z.re}∈𝓝 (2:ℂ):=
      (isOpen_lt continuous_const b153).mem_nhds (by simp)
    filter_upwards [J] with z hz
    exact m z hz
  exact F.eqOn_of_preconnected_of_eventuallyEq G v ⟨by simp,by norm_num⟩ H ⟨hs,l⟩
lemma norm_ZFn_sub_one_le {s:ℂ} (hs:1/2≤ s.re):
    ‖ZFn s - 1‖≤‖s - 1‖*(1+3*‖s‖):=by
  have b:ZFn s - 1=(s - 1)+∑' n:ℕ,ZTerm n s:=by unfold ZFn; ring
  rw [b]
  have a:=ZTerm_summable (by linarith:0< s.re)
  have c:Summable (fun n:ℕ=>(‖s - 1‖*‖s‖)*((n+1:ℕ):ℝ)^(-(3/2:ℝ))):=
    (summable_nat_add_one_rpow (by norm_num)).mul_left _
  have f:‖∑' n:ℕ,ZTerm n s‖≤3*‖s - 1‖*‖s‖:=by
    calc ‖∑' n:ℕ,ZTerm n s‖≤∑' n:ℕ,‖ZTerm n s‖:=norm_tsum_le_tsum_norm a.norm
      _≤∑' n:ℕ,(‖s - 1‖*‖s‖)*((n+1:ℕ):ℝ)^(-(3/2:ℝ)):=by
          refine a.norm.tsum_le_tsum (fun n=>?_) c
          have d:(1:ℝ)≤((n+1:ℕ):ℝ):=by exact_mod_cast (by omega:1≤n+1)
          have e:((n+1:ℕ):ℝ)^(-s.re - 1)≤((n+1:ℕ):ℝ)^(-(3/2:ℝ)):=
            b7 d (by linarith)
          calc ‖ZTerm n s‖≤‖s - 1‖*‖s‖*((n+1:ℕ):ℝ)^(-s.re - 1):=
                norm_ZTerm_le n (by linarith)
            _≤‖s - 1‖*‖s‖*((n+1:ℕ):ℝ)^(-(3/2:ℝ)):=
                mul_le_mul_of_nonneg_left e (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _=(‖s - 1‖*‖s‖)*∑' n:ℕ,((n+1:ℕ):ℝ)^(-(3/2:ℝ)):=tsum_mul_left
      _≤(‖s - 1‖*‖s‖)*3:=by gcongr; exact tsum_rpow_neg_three_halves_le
      _=3*‖s - 1‖*‖s‖:=by ring
  calc ‖(s - 1)+∑' n:ℕ,ZTerm n s‖≤‖s - 1‖+‖∑' n:ℕ,ZTerm n s‖:=norm_add_le _ _
    _≤‖s - 1‖+3*‖s - 1‖*‖s‖:=by linarith
    _=‖s - 1‖*(1+3*‖s‖):=by ring
lemma norm_ZFn_near_one_ge {s:ℂ} (hs:‖s - 1‖≤1/10):
    (1/2:ℝ)≤‖ZFn s‖:=by
  have a:1/2≤ s.re:=by
    have h1:|(s - 1).re|≤‖s - 1‖:=b151 _
    simp only [sub_re,one_re] at h1
    linarith [neg_le_abs (s.re - 1)]
  have c:‖s‖≤11/10:=by
    calc ‖s‖=‖(s - 1)+1‖:=by ring_nf
      _≤‖s - 1‖+‖(1:ℂ)‖:=norm_add_le _ _
      _≤1/10+1:=by simp; linarith
      _=11/10:=by norm_num
  have d:=norm_ZFn_sub_one_le a
  have e:‖ZFn s - 1‖≤1/2:=by nlinarith [norm_nonneg (s - 1),norm_nonneg s]
  have b:=norm_sub_norm_le (1:ℂ) (ZFn s)
  rw [norm_one,norm_sub_rev] at b
  linarith
lemma neg_logDeriv_zeta_real_le {η:ℝ} (hη:0<η) (E:η≤1/20):
    (-(deriv riemannZeta ((1+η:ℝ):ℂ)/riemannZeta ((1+η:ℝ):ℂ))).re≤1/η+20:=by
  set s:ℂ:=((1+η:ℝ):ℂ) with a
  have e:1< s.re:=by simp [a]; linarith
  have b:s≠1:=fun h=>by
    have:=congrArg Complex.re h; simp [a] at this; linarith
  have d:DifferentiableOn ℂ ZFn {z:ℂ | 0<z.re}:=ZFn_differentiableOn
  have f:‖deriv ZFn s‖≤10:=by
    have g:closedBall s (1/20)⊆{z:ℂ | 0<z.re}:=by
      intro z hz
      rw [mem_closedBall_iff_norm] at hz
      have c:|(z - s).re|≤‖z - s‖:=b151 _
      rw [a] at hz
      simp only [sub_re,a,ofReal_re,b169] at c⊢
      linarith [neg_le_abs (z.re - (1+η))]
    have i:DiffContOnCl ℂ (fun z=>ZFn z - 1) (ball s (1/20)):=by
      have j:closure (ball s (1/20))⊆{z:ℂ | 0<z.re}:=
        closure_ball_subset_closedBall.trans g
      exact ((d.mono j).sub (differentiableOn_const 1)).diffContOnCl
    have k:∀ w∈sphere s (1/20),‖ZFn w - 1‖≤1/2:=by
      intro w hw
      rw [mem_sphere_iff_norm] at hw
      have F:‖w - 1‖≤1/10:=by
        have G:‖s - 1‖=η:=by
          rw [a,show ((1+η:ℝ):ℂ) - 1=(η:ℂ) by push_cast; ring,
              Complex.norm_real,b11,abs_of_pos hη]
        calc ‖w - 1‖=‖(w - s)+(s - 1)‖:=by ring_nf
          _≤‖w - s‖+‖s - 1‖:=norm_add_le _ _
          _≤1/20+η:=by linarith
          _≤1/10:=by linarith
      have l:1/2≤w.re:=by
        have c:|(w - 1).re|≤‖w - 1‖:=b151 _
        simp only [sub_re,one_re] at c
        linarith [neg_le_abs (w.re - 1)]
      have H:‖w‖≤11/10:=by
        calc ‖w‖=‖(w - 1)+1‖:=by ring_nf
          _≤‖w - 1‖+‖(1:ℂ)‖:=norm_add_le _ _
          _≤1/10+1:=by simp; linarith
          _=11/10:=by norm_num
      have J:=norm_ZFn_sub_one_le l
      nlinarith [norm_nonneg (w - 1),norm_nonneg w]
    have hc:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num:(0:ℝ)<1/20) i k
    have m:deriv (fun z=>ZFn z - 1) s=deriv ZFn s:=by
      have h1:HasDerivAt ZFn (deriv ZFn s) s:=
        (d.differentiableAt ((isOpen_lt continuous_const b153).mem_nhds
          (show (0:ℝ)< s.re by linarith))).hasDerivAt
      exact (h1.sub_const 1).deriv
    rw [m] at hc
    linarith
  have n:(1/2:ℝ)≤‖ZFn s‖:=by
    apply norm_ZFn_near_one_ge
    rw [a,show ((1+η:ℝ):ℂ) - 1=(η:ℂ) by push_cast; ring,
        Complex.norm_real,b11,abs_of_pos hη]
    linarith
  have o:deriv ZFn s/ZFn s=1/(s - 1)+deriv riemannZeta s/riemannZeta s:=by
    have p:ZFn=ᶠ[𝓝 s] (fun z=>(z - 1)*riemannZeta z):=by
      have q:IsOpen ({z:ℂ | 0<z.re} \ {1}):=
        (isOpen_lt continuous_const b153).sdiff isClosed_singleton
      filter_upwards [q.mem_nhds ⟨show (0:ℝ)< s.re by linarith,b⟩] with z hz
      exact ZFn_eq_mul_riemannZeta hz.1 hz.2
    have t:HasDerivAt (fun z=>(z - 1)*riemannZeta z)
        (1*riemannZeta s+(s - 1)*deriv riemannZeta s) s:=
      ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta b).hasDerivAt
    have u:deriv ZFn s=riemannZeta s+(s - 1)*deriv riemannZeta s:=by
      rw [p.deriv_eq,t.deriv,one_mul]
    have v:ZFn s=(s - 1)*riemannZeta s:=ZFn_eq_mul_riemannZeta (by linarith) b
    have x:riemannZeta s≠0:=riemannZeta_ne_zero_of_one_lt_re e
    have y:s - 1≠0:=sub_ne_zero.mpr b
    rw [u,v]
    field_simp [y,x]
  have A:-(deriv riemannZeta s/riemannZeta s)=1/(s - 1) - deriv ZFn s/ZFn s:=by
    linear_combination o
  have B:(1/(s - 1)).re=1/η:=by
    rw [a,show ((1+η:ℝ):ℂ) - 1=(η:ℂ) by push_cast; ring,
        ←Complex.ofReal_one,←b155,b152]
  have M:-(deriv ZFn s/ZFn s).re≤20:=by
    have h1:-(deriv ZFn s/ZFn s).re≤‖deriv ZFn s/ZFn s‖:=
      (neg_le_abs _).trans (b151 _)
    rw [norm_div] at h1
    have h2:‖deriv ZFn s‖/‖ZFn s‖≤10/(1/2):=
      div_le_div₀ (by norm_num) f (by norm_num) n
    linarith
  rw [A,sub_re,B]
  linarith
end
end BG12
namespace BG10
open Complex Real Filter Finset Topology Metric Set
open scoped BigOperators Classical
def sqfreePart (n:ℕ):ℕ:=
  ∏p∈n.primeFactors.filter (fun p=>Odd (padicValNat p n)),p
lemma sqfreePart_pos (n:ℕ):0< sqfreePart n:=by
  unfold sqfreePart
  exact b61 fun p hp=>(b103 (b52.mp hp).1).pos
private lemma squarefree_prod_of_prime {S:Finset ℕ} (a:∀ p∈S,p.Prime):
    Squarefree (∏p∈S,p):=by
  induction S using b70 with
  | empty=>simp
  | insert p S hpS ih=>
    rw [b68 hpS]
    have hp:p.Prime:=a p (b95 p S)
    have hS:Squarefree (∏q∈S,q):=ih (fun q hq=>a q (b83 hq))
    have b:Nat.Coprime p (∏q∈S,q):=
      Nat.Coprime.prod_right fun q hq=>
        (b113 hp (a q (b83 hq))).mpr (fun h=>hpS (h ▸ hq))
    exact (b148 b).mpr ⟨hp.squarefree,hS⟩
lemma sqfreePart_squarefree (n:ℕ):Squarefree (sqfreePart n):=
  squarefree_prod_of_prime fun _ hp=>b103 (b52.mp hp).1
lemma exists_sq_mul_sqfreePart {n:ℕ} (hn:0<n):
    ∃ s:ℕ,0< s∧n=sqfreePart n*s^2:=by
  let S_odd:=n.primeFactors.filter (fun p=>Odd (padicValNat p n))
  let s:ℕ:=∏p∈n.primeFactors,p^(padicValNat p n/2)
  refine ⟨s,b61 fun p hp=>pow_pos (b103 hp).pos _,?_⟩
  have b:s^2=∏p∈n.primeFactors,p^(2*(padicValNat p n/2)):=by
    dsimp only [s]
    rw [←Finset.prod_pow]
    refine b65 rfl fun p _=>?_
    rw [←pow_mul,mul_comm]
  have c:sqfreePart n=∏p∈n.primeFactors,p^(padicValNat p n % 2):=by
    unfold sqfreePart
    rw [Finset.prod_filter]
    refine b65 rfl fun p _=>?_
    by_cases h:Odd (padicValNat p n)
    · rw [if_pos h,Nat.odd_iff.mp h,pow_one]
    · rw [if_neg h,show padicValNat p n % 2=0 by rw [Nat.odd_iff] at h; omega,pow_zero]
  rw [c,b,←b86]
  have d:∏p∈n.primeFactors,p^(padicValNat p n % 2)*p^(2*(padicValNat p n/2))=
      ∏p∈n.primeFactors,p^(padicValNat p n):=by
    refine b65 rfl fun p _=>?_
    rw [←pow_add]
    congr 1
    omega
  rw [d]
  have a:=b136 hn.ne'
  rw [Finsupp.prod,b117] at a
  calc n=∏p∈n.primeFactors,p^n.factorization p:=a.symm
    _=∏p∈n.primeFactors,p^padicValNat p n:=
        b65 rfl fun p hp=>by rw [Nat.factorization_def n (b103 hp)]
lemma sqfreePart_dvd {n:ℕ} (hn:0<n):sqfreePart n∣n:=by
  obtain ⟨s,_,hs⟩:=exists_sq_mul_sqfreePart hn
  exact ⟨s^2,hs⟩
lemma jacobiSym_neg_eq_sqfreePart {D p:ℕ} (hD:0<D) (hp:p.Prime) (b:¬ p∣D):
    jacobiSym (-(D:ℤ)) p=jacobiSym (-(sqfreePart D:ℤ)) p:=by
  obtain ⟨s,_,a⟩:=exists_sq_mul_sqfreePart hD
  have c:¬ p∣s:=fun h=>b (a ▸ dvd_mul_of_dvd_right (dvd_pow h (by norm_num)) _)
  have d:Nat.Coprime s p:=(hp.coprime_iff_not_dvd.mpr c).symm
  have e:-(D:ℤ)= -(sqfreePart D:ℤ)*(s:ℤ)^2:=by
    have:(D:ℤ)=(sqfreePart D:ℤ)*(s:ℤ)^2:=by exact_mod_cast a
    linarith
  rw [e,jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.sq_one]
  · ring
  · rw [b175,b176]; exact d
def condD (d:ℕ):ℕ:=if d % 4=3 then d else 4*d
lemma condD_pos {d:ℕ} (hd:1≤d):0< condD d:=by
  unfold condD; split_ifs<;>omega
lemma three_le_condD {d:ℕ} (hd:1≤d):3≤ condD d:=by
  unfold condD; split_ifs<;>omega
lemma condD_le (d:ℕ):condD d≤4*d:=by
  unfold condD; split_ifs<;>omega
lemma odd_half_of_squarefree_even {d:ℕ} (hd:Squarefree d) (b:d % 2=0):
    Odd (d/2)∧d=2*(d/2):=by
  have a:d=2*(d/2):=by omega
  refine ⟨?_,a⟩
  rw [Nat.odd_iff]
  by_contra h
  have h4:2*2∣d:=⟨d/4,by omega⟩
  have hu:IsUnit (2:ℕ):=hd 2 h4
  rw [Nat.isUnit_iff] at hu; omega
def chiNegDInt (d:ℕ) (n:ℕ):ℤ:=
  if d % 4=3 then jacobiSym (n:ℤ) d
  else if d % 4=1 then b162 (n:ZMod 4)*jacobiSym (n:ℤ) d
  else if (d/2) % 4=1 then b162 (n:ZMod 4)*b166 (n:ZMod 8)*jacobiSym (n:ℤ) (d/2)
  else b166 (n:ZMod 8)*jacobiSym (n:ℤ) (d/2)
lemma chiNegDInt_one (d:ℕ):chiNegDInt d 1=1:=by
  unfold chiNegDInt
  split_ifs<;>simp [jacobiSym.one_left]
lemma chiNegDInt_mul (d a b:ℕ):
    chiNegDInt d (a*b)=chiNegDInt d a*chiNegDInt d b:=by
  unfold chiNegDInt
  split_ifs
  · simp [b101,jacobiSym.mul_left]
  · simp only [b101,map_mul,jacobiSym.mul_left]; ring
  · simp only [b101,map_mul,jacobiSym.mul_left]; ring
  · simp only [b101,map_mul,jacobiSym.mul_left]; ring
lemma chiNegDInt_mod {d:ℕ} (_hd:Squarefree d) (n:ℕ):
    chiNegDInt d (n % condD d)=chiNegDInt d n:=by
  unfold chiNegDInt condD
  split_ifs with h3 h1 h2
  · rw [jacobiSym.mod_left (n:ℤ) d,←b173]
  · have e:(n % (4*d)) % 4=n % 4:=b134 n 4 d
    have a:(n % (4*d)) % d=n % d:=b138 n 4 d
    rw [b163 (n % (4*d)),b163 n,e,
        jacobiSym.mod_left ((n % (4*d):ℕ):ℤ) d,jacobiSym.mod_left (n:ℤ) d,
        ←b173,←b173,a]
  · have f:d % 2=0:=by omega
    have b:4*d=8*(d/2):=by omega
    have g:(n % (4*d)) % 4=n % 4:=b134 n 4 d
    have c:(n % (4*d)) % 8=n % 8:=by rw [b]; exact b134 n 8 (d/2)
    have a:(n % (4*d)) % (d/2)=n % (d/2):=by rw [b]; exact b138 n 8 (d/2)
    rw [b163 (n % (4*d)),b163 n,g,
        b168 (n % (4*d)),b168 n,c,
        jacobiSym.mod_left ((n % (4*d):ℕ):ℤ) (d/2),jacobiSym.mod_left (n:ℤ) (d/2),
        ←b173,←b173,a]
  · have f:d % 2=0:=by omega
    have b:4*d=8*(d/2):=by omega
    have c:(n % (4*d)) % 8=n % 8:=by rw [b]; exact b134 n 8 (d/2)
    have a:(n % (4*d)) % (d/2)=n % (d/2):=by rw [b]; exact b138 n 8 (d/2)
    rw [b168 (n % (4*d)),b168 n,c,
        jacobiSym.mod_left ((n % (4*d):ℕ):ℤ) (d/2),jacobiSym.mod_left (n:ℤ) (d/2),
        ←b173,←b173,a]
private lemma zmod_chi4_eq_zero_of_not_coprime {n:ℕ} (h:¬ Nat.Coprime n 4):
    b162 (n:ZMod 4)=0:=by
  have a:n % 4=0∨n % 4=2:=by
    have:n % 4<4:=b105 n (by norm_num)
    by_contra hc
    have b:n % 4=1∨n % 4=3:=by omega
    apply h
    rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec]
    rcases b with h1 | h1<;>rw [h1]<;>decide
  rw [b163]
  rcases a with h0 | h0<;>rw [h0]<;>decide
private lemma zmod_chi8_eq_zero_of_not_coprime {n:ℕ} (h:¬ Nat.Coprime n 8):
    b166 (n:ZMod 8)=0:=by
  have a:n % 8=0∨n % 8=2∨n % 8=4∨n % 8=6:=by
    have c:n % 8<8:=b105 n (by norm_num)
    by_contra hc
    have b:n % 8=1∨n % 8=3∨n % 8=5∨n % 8=7:=by omega
    apply h
    rw [Nat.Coprime,Nat.gcd_comm,Nat.gcd_rec]
    rcases b with h1 | h1 | h1 | h1<;>rw [h1]<;>decide
  rw [b168]
  rcases a with h0 | h0 | h0 | h0<;>rw [h0]<;>decide
lemma chiNegDInt_eq_zero_of_not_coprime {d n:ℕ} (hd:Squarefree d)
    (h:¬ Nat.Coprime n (condD d)):chiNegDInt d n=0:=by
  have g:d≠0:=hd.ne_zero
  have:NeZero d:=⟨g⟩
  unfold chiNegDInt
  split_ifs with h3 h1 h2
  · have hq:condD d=d:=if_pos h3
    rw [hq] at h
    exact jacobiSym.eq_zero_iff_not_coprime.mpr (by simpa [b175,b176] using h)
  · have hq:condD d=4*d:=if_neg h3
    rw [hq] at h
    by_cases f:Nat.Coprime n 4
    · have a:¬ Nat.Coprime n d:=fun a=>h (f.mul_right a)
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr (by simpa [b175,b176] using a),mul_zero]
    · rw [zmod_chi4_eq_zero_of_not_coprime f,zero_mul]
  · have hq:condD d=8*(d/2):=by unfold condD; rw [if_neg h3]; omega
    rw [hq] at h
    have c:d/2≠0:=by omega
    have:NeZero (d/2):=⟨c⟩
    by_cases b:Nat.Coprime n 8
    · have a:¬ Nat.Coprime n (d/2):=fun a=>h (b.mul_right a)
      have e:((n:ℤ).gcd (d/2))≠1:=by
        rw [b175,b176]; exact a
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr e,mul_zero]
    · rw [zmod_chi8_eq_zero_of_not_coprime b,mul_zero,zero_mul]
  · have hq:condD d=8*(d/2):=by unfold condD; rw [if_neg h3]; omega
    rw [hq] at h
    have c:d/2≠0:=by omega
    have:NeZero (d/2):=⟨c⟩
    by_cases b:Nat.Coprime n 8
    · have a:¬ Nat.Coprime n (d/2):=fun a=>h (b.mul_right a)
      have e:((n:ℤ).gcd (d/2))≠1:=by
        rw [b175,b176]; exact a
      rw [jacobiSym.eq_zero_iff_not_coprime.mpr e,mul_zero]
    · rw [zmod_chi8_eq_zero_of_not_coprime b,zero_mul]
lemma chiNegDInt_values (d n:ℕ):
    chiNegDInt d n=0∨chiNegDInt d n=1∨chiNegDInt d n= -1:=by
  have a:∀ k:ℕ,b162 (k:ZMod 4)=0∨b162 (k:ZMod 4)=1∨b162 (k:ZMod 4)= -1:=by
    intro k; rw [b163]; have:k % 4<4:=b105 k (by norm_num)
    interval_cases (k % 4)<;>decide
  have b:∀ k:ℕ,b166 (k:ZMod 8)=0∨b166 (k:ZMod 8)=1∨b166 (k:ZMod 8)= -1:=by
    intro k; rw [b168]; have:k % 8<8:=b105 k (by norm_num)
    interval_cases (k % 8)<;>decide
  have hJ:∀ m:ℕ,jacobiSym (n:ℤ) m=0∨jacobiSym (n:ℤ) m=1∨jacobiSym (n:ℤ) m= -1:=by
    intro m
    by_cases hm:m=0
    · subst hm; simp
    have:NeZero m:=⟨hm⟩
    by_cases h0:jacobiSym (n:ℤ) m=0
    · exact Or.inl h0
    · have c:((n:ℤ).gcd m)=1:=by
        by_contra hc; exact h0 (jacobiSym.eq_zero_iff_not_coprime.mpr hc)
      exact Or.inr (jacobiSym.eq_one_or_neg_one c)
  unfold chiNegDInt
  split_ifs
  · exact hJ d
  · rcases a n with h1 | h1 | h1<;>rcases hJ d with h2 | h2 | h2<;>simp [h1,h2]
  · rcases a n with h1 | h1 | h1<;>rcases b n with h2 | h2 | h2<;>
      rcases hJ (d/2) with h3 | h3 | h3<;>simp [h1,h2,h3]
  · rcases b n with h2 | h2 | h2<;>rcases hJ (d/2) with h3 | h3 | h3<;>simp [h2,h3]
def chiNegD (d:ℕ) (hd:Squarefree d) (c:1≤d):DirichletCharacter ℂ (condD d) where
  toFun a:=(chiNegDInt d a.val:ℂ)
  map_one':=by
    have:NeZero (condD d):=⟨(condD_pos c).ne'⟩
    have h1:(1:ZMod (condD d)).val=1:=ZMod.val_one_eq_one_mod (condD d) ▸ b108 (by have:=three_le_condD c; omega)
    rw [h1,chiNegDInt_one]; simp
  map_mul' a b:=by
    have:NeZero (condD d):=⟨(condD_pos c).ne'⟩
    rw [ZMod.val_mul,chiNegDInt_mod hd,chiNegDInt_mul,Int.cast_mul]
  map_nonunit' a ha:=by
    have:NeZero (condD d):=⟨(condD_pos c).ne'⟩
    have e:¬ Nat.Coprime a.val (condD d):=by
      intro f
      have hu:IsUnit (a.val:ZMod (condD d)):=(ZMod.isUnit_iff_coprime a.val (condD d)).mpr f
      rw [b167] at hu
      exact ha hu
    rw [chiNegDInt_eq_zero_of_not_coprime hd e]; simp
lemma chiNegD_natCast {d:ℕ} (hd:Squarefree d) (a:1≤d) (n:ℕ):
    chiNegD d hd a (n:ZMod (condD d))=(chiNegDInt d n:ℂ):=by
  have:NeZero (condD d):=⟨(condD_pos a).ne'⟩
  change (chiNegDInt d (n:ZMod (condD d)).val:ℂ)=_
  rw [ZMod.val_natCast,chiNegDInt_mod hd]
lemma chiNegD_real {d:ℕ} (hd:Squarefree d) (a:1≤d) (n:ℕ):
    (chiNegD d hd a (n:ZMod (condD d))).im=0∧
    ((chiNegD d hd a (n:ZMod (condD d))).re=0∨
     (chiNegD d hd a (n:ZMod (condD d))).re=1∨
     (chiNegD d hd a (n:ZMod (condD d))).re= -1):=by
  rw [chiNegD_natCast]
  refine ⟨by simp,?_⟩
  rcases chiNegDInt_values d n with h | h | h<;>simp [h]
lemma chiNegD_neg_one {d:ℕ} (hd:Squarefree d) (c:1≤d):
    chiNegD d hd c (-1:ZMod (condD d))= -1:=by
  have:NeZero (condD d):=⟨(condD_pos c).ne'⟩
  have i:=three_le_condD c
  have e:(-1:ZMod (condD d))=((condD d - 1:ℕ):ZMod (condD d)):=by
    rw [b125 (by omega),ZMod.natCast_self,zero_sub,b121]
  rw [e,chiNegD_natCast]
  suffices h:chiNegDInt d (condD d - 1)= -1 by rw [h]; simp
  unfold chiNegDInt condD
  split_ifs with h3 h1 h2
  · have a:((d - 1:ℕ):ℤ) ≡ -1 [ZMOD d]:=by
      rw [Int.modEq_iff_dvd]; refine ⟨-1,?_⟩; omega
    rw [jacobiSym.mod_left' a,jacobiSym.at_neg_one ⟨d/2,by omega⟩,b163 d,h3]; decide
  · have h4:(4*d - 1) % 4=3:=by omega
    have a:((4*d - 1:ℕ):ℤ) ≡ -1 [ZMOD d]:=by
      rw [Int.modEq_iff_dvd]; refine ⟨-4,?_⟩; omega
    rw [b163 (4*d - 1),h4,jacobiSym.mod_left' a,
        jacobiSym.at_neg_one ⟨d/2,by omega⟩,b163 d,h1]; decide
  · obtain ⟨b,f⟩:= odd_half_of_squarefree_even hd (by omega)
    have h4:(4*d - 1) % 4=3:=by omega
    have h8:(4*d - 1) % 8=7:=by omega
    have a:((4*d - 1:ℕ):ℤ) ≡ -1 [ZMOD (d/2)]:=by
      rw [Int.modEq_iff_dvd]; refine ⟨-8,?_⟩; omega
    rw [b163 (4*d - 1),h4,b168 (4*d - 1),h8,
        jacobiSym.mod_left' a,jacobiSym.at_neg_one b,b163 (d/2),h2]; decide
  · obtain ⟨b,f⟩:= odd_half_of_squarefree_even hd (by omega)
    have h8:(4*d - 1) % 8=7:=by omega
    have a:((4*d - 1:ℕ):ℤ) ≡ -1 [ZMOD (d/2)]:=by
      rw [Int.modEq_iff_dvd]; refine ⟨-8,?_⟩; omega
    have g:(d/2) % 4=3:=by obtain ⟨k,hk⟩:=b; omega
    rw [b168 (4*d - 1),h8,jacobiSym.mod_left' a,
        jacobiSym.at_neg_one b,b163 (d/2),g]; decide
lemma chiNegD_ne_one {d:ℕ} (hd:Squarefree d) (a:1≤d):
    chiNegD d hd a≠1:=by
  intro h
  have h1:=congrArg (fun f:DirichletCharacter ℂ (condD d)=>f (-1:ZMod (condD d))) h
  rw [chiNegD_neg_one hd a,MulChar.one_apply isUnit_one.neg] at h1
  norm_num at h1
lemma chiNegDInt_eq_jacobiSym_neg {d p:ℕ} (hd:Squarefree d) (hp:Odd p):
    chiNegDInt d p=jacobiSym (-(d:ℤ)) p:=by
  have l:jacobiSym (-(d:ℤ)) p=b162 (p:ZMod 4)*jacobiSym (d:ℤ) p:=by
    rw [neg_eq_neg_one_mul,jacobiSym.mul_left,jacobiSym.at_neg_one hp]
  have j:b162 (p:ZMod 4)*b162 (p:ZMod 4)=1:=by
    rw [b163]
    obtain ⟨m,rfl⟩:=hp
    have:(2*m+1) % 4=1∨(2*m+1) % 4=3:=by omega
    rcases this with h | h<;>rw [h]<;>decide
  have e:∀ a:ℕ,Odd a→(-1:ℤ)^(a/2*(p/2))=
      if a % 4=3 then b162 (p:ZMod 4) else 1:=by
    intro a ha
    obtain ⟨m,rfl⟩:=hp
    have n:(2*m+1)/2=m:=by omega
    rw [n]
    split_ifs with u
    · have o:Odd (a/2):=⟨a/4,by omega⟩
      rw [pow_mul,o.neg_one_pow,b163]
      by_cases hm:m % 2=0
      · have f:(2*m+1) % 4=1:=by omega
        rw [f,(Nat.even_iff.mpr hm).neg_one_pow]; decide
      · have f:(2*m+1) % 4=3:=by omega
        rw [f,(Nat.odd_iff.mpr (by omega)).neg_one_pow]; decide
    · have q:Even (a/2):=by obtain ⟨k,hk⟩:=ha; exact ⟨k/2,by omega⟩
      rw [pow_mul,q.neg_one_pow,one_pow]
  rw [l]
  unfold chiNegDInt
  split_ifs with h3 h1 h2
  · have c:Odd d:=⟨d/2,by omega⟩
    rw [jacobiSym.quadratic_reciprocity c hp,e d c,if_pos h3,←mul_assoc,j,one_mul]
  · have c:Odd d:=⟨d/2,by omega⟩
    rw [jacobiSym.quadratic_reciprocity c hp,e d c,if_neg (by omega),one_mul]
  · obtain ⟨b,g⟩:= odd_half_of_squarefree_even hd (by omega)
    have i:(d:ℤ)=2*((d/2:ℕ):ℤ):=by exact_mod_cast g
    rw [i,jacobiSym.mul_left,jacobiSym.at_two hp,
        jacobiSym.quadratic_reciprocity b hp,e (d/2) b,if_neg (by omega),one_mul]
    ring
  · obtain ⟨b,g⟩:= odd_half_of_squarefree_even hd (by omega)
    have t:(d/2) % 4=3:=by obtain ⟨k,hk⟩:=b; omega
    have i:(d:ℤ)=2*((d/2:ℕ):ℤ):=by exact_mod_cast g
    rw [i,jacobiSym.mul_left,jacobiSym.at_two hp,
        jacobiSym.quadratic_reciprocity b hp,e (d/2) b,if_pos t]
    calc b166 (p:ZMod 8)*jacobiSym (p:ℤ) (d/2)
        = (b162 (p:ZMod 4)*b162 (p:ZMod 4))*(b166 (p:ZMod 8)*jacobiSym (p:ℤ) (d/2)):=by
          rw [j,one_mul]
      _=b162 (p:ZMod 4)*(b166 (p:ZMod 8)*(b162 (p:ZMod 4)*jacobiSym (p:ℤ) (d/2))):=by ring
lemma norm_charPartialSum_le_mod {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ≠1) (n:ℕ):
    ‖BG12.charPartialSum χ n‖≤(q:ℝ):=by
  have d:0<q:=NeZero.pos q
  have f:∑r∈Finset.range q,χ (r:ZMod q)=0:=by
    have g:∑r∈Finset.range q,χ (r:ZMod q)=∑a:ZMod q,χ a:=by
      refine b66 (fun r _=>(r:ZMod q)) (fun _ _=>b90 _) ?_ ?_ (fun _ _=>rfl)
      · intro r₁ hr₁ r₂ hr₂ c
        have h:=congrArg ZMod.val c
        rwa [b161 (b69.mp hr₁),
             b161 (b69.mp hr₂)] at h
      · intro a _
        exact ⟨a.val,b69.mpr (ZMod.val_lt a),b167 a⟩
    rw [g]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  have j:∀ A:ℕ,∑i∈Finset.range q,χ (((A+i:ℕ):ZMod q))=0:=by
    intro A
    rw [←f]
    refine b66 (fun i _=>(A+i) % q) ?_ ?_ ?_ ?_
    · intro i _; exact b69.mpr (b105 _ d)
    · intro i₁ hi₁ i₂ hi₂ c
      have h1:((A+i₁:ℕ):ZMod q)=((A+i₂:ℕ):ZMod q):=by
        simpa [b164] using congrArg (fun m:ℕ=>(m:ZMod q)) c
      have h2:(i₁:ZMod q)=(i₂:ZMod q):=by
        have:(A:ZMod q)+(i₁:ZMod q)=(A:ZMod q)+(i₂:ZMod q):=by simpa [b124] using h1
        exact add_left_cancel this
      have h3:=congrArg ZMod.val h2
      rwa [b161 (b69.mp hi₁),
           b161 (b69.mp hi₂)] at h3
    · intro b hb
      let i:=(b+q - A % q) % q
      refine ⟨i,b69.mpr (b105 _ d),?_⟩
      have h1:((A+i:ℕ):ZMod q)=(b:ZMod q):=by
        have p:A % q<q:=b105 A d
        simp only [b124,i,b164]
        have k:((b+q - A % q:ℕ):ZMod q)=(b:ZMod q)+(q:ZMod q) - ((A % q:ℕ):ZMod q):=by
          rw [b125 (by omega:A % q≤b+q),b124]
        rw [k,ZMod.natCast_self,add_zero,b164]; ring
      have h2:=congrArg ZMod.val h1
      rw [←b164 (A+i) q] at h2
      rwa [b161 (b105 _ d),
           b161 (b69.mp hb)] at h2
    · intro i _; rw [b164]
  have l:∀ L A:ℕ,‖∑i∈Finset.range L,χ (((A+i:ℕ):ZMod q))‖≤(q:ℝ):=by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih=>
      intro A
      by_cases e:L<q
      · calc ‖∑i∈Finset.range L,χ (((A+i:ℕ):ZMod q))‖
            ≤ ∑i∈Finset.range L,‖χ (((A+i:ℕ):ZMod q))‖:=norm_sum_le _ _
          _≤∑_i∈Finset.range L,(1:ℝ):=b54 fun i _=>χ.norm_le_one _
          _=(L:ℝ):=by simp
          _≤(q:ℝ):=by exact_mod_cast e.le
      · push Not at e
        have o:∑i∈Finset.range L,χ (((A+i:ℕ):ZMod q))=
            (∑i∈Finset.range q,χ (((A+i:ℕ):ZMod q)))+
            (∑i∈Finset.range (L - q),χ ((((A+q)+i:ℕ):ZMod q))):=by
          conv_lhs=>rw [show L=q+(L - q) by omega,Finset.sum_range_add]
          congr 1; refine b55 rfl fun i _=>by rw [show A+(q+i)=A+q+i by omega]
        rw [o,j A,zero_add]
        exact ih (L - q) (by omega) (A+q)
  have c:BG12.charPartialSum χ n=∑i∈Finset.range n,χ (((1+i:ℕ):ZMod q)):=by
    unfold BG12.charPartialSum
    refine b55 rfl fun i _=>by rw [add_comm 1 i]
  rw [c]
  exact l n 1
lemma LFunction_real_re_upper {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (G:2≤q)
    (hχ:χ≠1) {σ:ℝ} (H:1≤σ):
    ‖b160 χ (σ:ℂ)‖≤b0 (q:ℝ)+3:=by
  have hB:∀ n,‖BG12.charPartialSum χ n‖≤(q:ℝ):=norm_charPartialSum_le_mod χ hχ
  have g:(0:ℝ)<(q:ℝ):=by positivity
  have hEq:b160 χ (σ:ℂ)=BG12.LAbel χ (σ:ℂ):=
    (BG12.LAbel_eq_LFunction χ hχ hB (b99 q) (by simp; linarith)).symm
  rw [hEq]; unfold BG12.LAbel
  have h:=BG12.LAbel_summable χ hB (b99 q) (s:=(σ:ℂ)) (by simp; linarith)
  rw [←h.sum_add_tsum_nat_add q]
  have i:BG12.charPartialSum χ q=0:=by
    unfold BG12.charPartialSum
    have l:∑k∈Finset.range q,χ (((k+1:ℕ):ZMod q))=∑a:ZMod q,χ a:=by
      refine b66 (fun k _=>((k+1:ℕ):ZMod q)) (fun _ _=>b90 _) ?_ ?_ (fun _ _=>rfl)
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1:(k₁:ZMod q)=(k₂:ZMod q):=add_right_cancel (b:=(1:ZMod q)) (by simpa [b124] using heq)
        have h2:=congrArg ZMod.val h1
        rwa [b161 (b69.mp hk₁),
             b161 (b69.mp hk₂)] at h2
      · intro a _
        let k:=(a - 1).val
        refine ⟨k,b69.mpr (ZMod.val_lt _),?_⟩
        dsimp only [k]; simp
    rw [l]; exact MulChar.sum_eq_zero_of_ne_one hχ
  have o:∀ N:ℕ,
      ∑n∈Finset.range N,BG12.charPartialSum χ (n+1)*
        (((n+1:ℕ):ℂ)^(-(σ:ℂ)) - ((n+2:ℕ):ℂ)^(-(σ:ℂ)))=
      (∑k∈Finset.range N,χ (((k+1:ℕ):ZMod q))*((k+1:ℕ):ℂ)^(-(σ:ℂ))) -
      BG12.charPartialSum χ N*((N+1:ℕ):ℂ)^(-(σ:ℂ)):=by
    intro N
    induction N with
    | zero=>simp [BG12.charPartialSum]
    | succ k ih=>
      rw [b63,ih,b63]
      have hS:BG12.charPartialSum χ (k+1)=
          BG12.charPartialSum χ k+χ (((k+1:ℕ):ZMod q)):=by
        unfold BG12.charPartialSum; rw [b63]
      rw [hS]; ring
  have p:‖∑n∈Finset.range q,BG12.charPartialSum χ (n+1)*
      (((n+1:ℕ):ℂ)^(-(σ:ℂ)) - ((n+2:ℕ):ℂ)^(-(σ:ℂ)))‖≤b0 (q:ℝ)+1:=by
    rw [o q,i,zero_mul,sub_zero]
    calc ‖∑k∈Finset.range q,χ (((k+1:ℕ):ZMod q))*((k+1:ℕ):ℂ)^(-(σ:ℂ))‖
        ≤ ∑k∈Finset.range q,‖χ (((k+1:ℕ):ZMod q))*((k+1:ℕ):ℂ)^(-(σ:ℂ))‖:=norm_sum_le _ _
      _≤∑k∈Finset.range q,(1:ℝ)/((k+1:ℕ):ℝ):=by
          refine b54 fun k _=>?_
          rw [norm_mul,show ((k+1:ℕ):ℂ)=(((k+1:ℕ):ℝ):ℂ) by simp,
              Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),Complex.neg_re,b152]
          have J:‖χ (((k+1:ℕ):ZMod q))‖≤1:=χ.norm_le_one _
          have t:((k+1:ℕ):ℝ)^(-σ)≤((k+1:ℕ):ℝ)^(-(1:ℝ)):=
            b7 (by exact_mod_cast (b150 k)) (by linarith)
          rw [b40,←one_div] at t
          nlinarith [b6 (b99 (k+1)) (-σ)]
      _≤b0 (q:ℝ)+1:=by
          have u:∀ k:ℕ,1≤k→(1:ℝ)/((k+1:ℕ):ℝ)≤b0 ((k+1:ℕ):ℝ) - b0 (k:ℝ):=by
            intro k hk
            have e:(0:ℝ)<(k:ℝ):=b114.mpr (by omega)
            have h1:=b12 (div_pos e (by positivity:(0:ℝ)<((k+1:ℕ):ℝ)))
            rw [b28 e.ne' (by positivity)] at h1
            have M:(k:ℝ)/((k+1:ℕ):ℝ) - 1= -(1/((k+1:ℕ):ℝ)):=by
              field_simp [(by positivity:((k+1:ℕ):ℝ)≠0)]; push_cast; ring
            linarith
          have v:1≤q:=by omega
          have w:∑k∈Finset.range q,(1:ℝ)/((k+1:ℕ):ℝ)=
              1+∑k∈b60 1 q,(1:ℝ)/((k+1:ℕ):ℝ):=by
            have:Finset.range q=insert 0 (b60 1 q):=by
              ext k; simp only [b69,Finset.mem_insert,b93]; omega
            rw [this,b74 (by simp)]; norm_num
          rw [w]
          have P:∑k∈b60 1 q,(b0 ((k+1:ℕ):ℝ) - b0 (k:ℝ))=b0 (q:ℝ):=by
            have x:∀ m:ℕ,1≤ m→∑k∈b60 1 m,(b0 ((k+1:ℕ):ℝ) - b0 (k:ℝ))=b0 (m:ℝ):=by
              intro m hm; induction m,hm using Nat.le_induction with
              | base=>simp
              | succ j hj ih=>rw [Finset.sum_Ico_succ_top hj,ih]; ring
            exact x q v
          have S:=b54 (s:=b60 1 q) fun k hk=>u k (b93.mp hk).1
          linarith
  have y:‖∑' n:ℕ,BG12.charPartialSum χ (n+q+1)*
      (((n+q+1:ℕ):ℂ)^(-(σ:ℂ)) - ((n+q+2:ℕ):ℂ)^(-(σ:ℂ)))‖≤1:=by
    have f:HasSum (fun n:ℕ=>((n+q+1:ℕ):ℝ)^(-σ) - ((n+q+2:ℕ):ℝ)^(-σ))
        (((q+1:ℕ):ℝ)^(-σ)):=by
      have z:∀ N:ℕ,
          ∑n∈Finset.range N,(((n+q+1:ℕ):ℝ)^(-σ) - ((n+q+2:ℕ):ℝ)^(-σ))=
          ((q+1:ℕ):ℝ)^(-σ) - ((N+q+1:ℕ):ℝ)^(-σ):=by
        intro N; induction N with
        | zero=>simp
        | succ k ih=>rw [b63,ih]; ring
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · simp_rw [z]
        have A:Tendsto (fun N:ℕ=>((N+q+1:ℕ):ℝ)^(-σ)) atTop (𝓝 0):=by
          have h1:Tendsto (fun N:ℕ=>((N+q+1:ℕ):ℝ)) atTop atTop:=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (q+1))
          exact (tendsto_rpow_neg_atTop (by linarith:0<σ)).comp h1
        simpa using tendsto_const_nhds.sub A
      · intro n; rw [sub_nonneg]
        exact b44 (by positivity) (by push_cast; linarith) (by linarith)
    have c:Summable (fun n:ℕ=>(q:ℝ)*(((n+q+1:ℕ):ℝ)^(-σ) - ((n+q+2:ℕ):ℝ)^(-σ))):=
      f.summable.mul_left _
    have d:∀ n:ℕ,‖BG12.charPartialSum χ (n+q+1)*
        (((n+q+1:ℕ):ℂ)^(-(σ:ℂ)) - ((n+q+2:ℕ):ℂ)^(-(σ:ℂ)))‖≤
        (q:ℝ)*(((n+q+1:ℕ):ℝ)^(-σ) - ((n+q+2:ℕ):ℝ)^(-σ)):=by
      intro n
      rw [norm_mul]
      have B:((n+q+1:ℕ):ℂ)^(-(σ:ℂ))=((((n+q+1:ℕ):ℝ)^(-σ):ℝ):ℂ):=by
        rw [show ((n+q+1:ℕ):ℂ)=(((n+q+1:ℕ):ℝ):ℂ) by simp,
            ←Complex.ofReal_neg,b156 (by positivity)]
      have E:((n+q+2:ℕ):ℂ)^(-(σ:ℂ))=((((n+q+2:ℕ):ℝ)^(-σ):ℝ):ℂ):=by
        rw [show ((n+q+2:ℕ):ℂ)=(((n+q+2:ℕ):ℝ):ℂ) by simp,
            ←Complex.ofReal_neg,b156 (by positivity)]
      rw [B,E,←Complex.ofReal_sub,Complex.norm_real,b11,
          abs_of_nonneg (sub_nonneg.mpr (b44 (by positivity) (by push_cast; linarith) (by linarith)))]
      exact mul_le_mul_of_nonneg_right (hB _) (sub_nonneg.mpr (b44 (by positivity) (by push_cast; linarith) (by linarith)))
    calc ‖∑' n:ℕ,BG12.charPartialSum χ (n+q+1)*
            (((n+q+1:ℕ):ℂ)^(-(σ:ℂ)) - ((n+q+2:ℕ):ℂ)^(-(σ:ℂ)))‖
        ≤ ∑' n:ℕ,‖BG12.charPartialSum χ (n+q+1)*
            (((n+q+1:ℕ):ℂ)^(-(σ:ℂ)) - ((n+q+2:ℕ):ℂ)^(-(σ:ℂ)))‖:=
          norm_tsum_le_tsum_norm (c.of_norm_bounded fun n=>by simpa [norm_norm] using d n)
      _≤∑' n:ℕ,(q:ℝ)*(((n+q+1:ℕ):ℝ)^(-σ) - ((n+q+2:ℕ):ℝ)^(-σ)):=
          Summable.tsum_le_tsum d (c.of_norm_bounded fun n=>by simpa [norm_norm] using d n) c
      _=(q:ℝ)*((q+1:ℕ):ℝ)^(-σ):=by rw [tsum_mul_left,f.tsum_eq]
      _≤(q:ℝ)*((q+1:ℕ):ℝ)^(-(1:ℝ)):=by
          have F:(1:ℝ)≤((q+1:ℕ):ℝ):=by exact_mod_cast (by omega:1≤q+1)
          exact mul_le_mul_of_nonneg_left (b7 F (by linarith)) g.le
      _≤1:=by
          rw [b40,←div_eq_mul_inv,div_le_one (by positivity)]; push_cast; linarith
  have T:(∑' n:ℕ,BG12.charPartialSum χ (n+q+1)*
      (((n+q+1:ℕ):ℂ)^(-(σ:ℂ)) - ((n+q+2:ℕ):ℂ)^(-(σ:ℂ))))=
      (∑' n:ℕ,BG12.charPartialSum χ ((n+q)+1)*
      ((((n+q)+1:ℕ):ℂ)^(-(σ:ℂ)) - (((n+q)+2:ℕ):ℂ)^(-(σ:ℂ)))):=rfl
  calc ‖(∑n∈Finset.range q,_)+(∑' n:ℕ,_)‖
      ≤ ‖∑n∈Finset.range q,_‖+‖∑' n:ℕ,_‖:=norm_add_le _ _
    _≤(b0 (q:ℝ)+1)+1:=by linarith [p,y]
    _≤b0 (q:ℝ)+3:=by linarith
end BG10
open scoped Classical ComplexConjugate
namespace BG11
open Complex Real Filter Finset Topology Metric Set MeromorphicOn
private lemma neg_logDeriv_LFunction_eq_LSeries' {N:ℕ} [NeZero N] (χ:DirichletCharacter ℂ N)
    {s:ℂ} (hs:1< s.re):
    -(deriv (b160 χ) s/b160 χ s)=
      LSeries ((fun n:ℕ=>(χ (n:ZMod N):ℂ))*(fun n:ℕ=>((b158 n:ℝ):ℂ))) s:=by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      ←neg_div,←DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs]
private lemma neg_logDeriv_zeta_eq_LSeries' {s:ℂ} (hs:1< s.re):
    -(deriv riemannZeta s/riemannZeta s)=LSeries (fun n:ℕ=>((b158 n:ℝ):ℂ)) s:=by
  rw [←neg_div,←ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
private lemma summable_vonMangoldt_rpow {σ:ℝ} (hσ:1<σ):
    Summable (fun n:ℕ=>b158 n/(n:ℝ)^σ):=by
  have hL:LSeriesSummable (fun n:ℕ=>((b158 n:ℝ):ℂ)) (σ:ℂ):=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hσ])
  have a:Summable (fun n:ℕ=>‖LSeries.term (fun k:ℕ=>((b158 k:ℝ):ℂ)) (σ:ℂ) n‖):=
    hL.norm
  refine a.congr fun n=>?_
  by_cases hn:n=0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term,hn,↓reduceIte,norm_div,Complex.norm_real,b11,
      abs_of_nonneg b159]
    have b:(0:ℝ)<(n:ℝ):=b114.mpr (b107 hn)
    have c:‖(n:ℂ)^(σ:ℂ)‖=(n:ℝ)^σ:=by
      rw [show (n:ℂ)=((n:ℝ):ℂ) by simp,Complex.norm_cpow_eq_rpow_re_of_pos b,
          b152]
    rw [c]
private lemma neg_logDeriv_zeta_real_eq_tsum {σ:ℝ} (hσ:1<σ):
    (-(deriv riemannZeta (σ:ℂ)/riemannZeta (σ:ℂ))).re=
      ∑' n:ℕ,b158 n/(n:ℝ)^σ:=by
  rw [neg_logDeriv_zeta_eq_LSeries' (by simp [hσ])]
  unfold LSeries
  have a:LSeriesSummable (fun n:ℕ=>((b158 n:ℝ):ℂ)) (σ:ℂ):=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp [hσ])
  rw [Complex.re_tsum a]
  refine tsum_congr fun n=>?_
  by_cases hn:n=0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term,hn,↓reduceIte]
    have b:(0:ℝ)<(n:ℝ):=b114.mpr (b107 hn)
    have c:(n:ℂ)^(σ:ℂ)=(((n:ℝ)^σ:ℝ):ℂ):=by
      rw [show (n:ℂ)=((n:ℝ):ℂ) by simp,b156 b.le]
    rw [c,←b155,b152]
private noncomputable def Gterm (f:ℕ→ℝ) (n:ℕ) (σ:ℝ):ℝ:=
  if n≤1 then 0 else f n*b158 n/(b0 (n:ℝ)*(n:ℝ)^σ)
noncomputable def Gfn (f:ℕ→ℝ) (σ:ℝ):ℝ:=
  ∑' n:ℕ,Gterm f n σ
private lemma vonMangoldt_le_log (n:ℕ):b158 n≤b0 (n:ℝ):=by
  by_cases hn:n=0
  · subst hn; simp
  · rw [ArithmeticFunction.vonMangoldt_apply]
    split_ifs with a
    · exact b3 (b114.mpr (Nat.minFac_pos n))
        (b120.mpr (Nat.minFac_le (b107 hn)))
    · exact b16 (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
private lemma summable_Gterm {f:ℕ→ℝ} (hf:∀ n,|f n|≤1) {σ:ℝ} (hσ:1<σ):
    Summable (fun n:ℕ=>Gterm f n σ):=by
  refine Summable.of_norm_bounded ((summable_vonMangoldt_rpow hσ).mul_left 2) fun n=>?_
  unfold Gterm
  split_ifs with hn
  · simp [mul_nonneg (by norm_num:(0:ℝ)≤2)
      (div_nonneg b159 (b6 (b99 n) σ))]
  · push Not at hn
    have c:(1/2:ℝ)≤b0 (n:ℝ):=by
      have d:(2:ℝ)≤(n:ℝ):=by exact_mod_cast hn
      have e:b1 (1/2:ℝ)≤2:=by
        have g:b1 (1/2:ℝ)^2=b1 1:=by rw [←b22]; norm_num
        nlinarith [b43,b5 (1/2:ℝ)]
      exact ((Real.le_log_iff_exp_le (by norm_num)).mpr e).trans (b3 (by norm_num) d)
    have b:0<b0 (n:ℝ):=by linarith
    have a:0<(n:ℝ)^σ:=b4 (by exact_mod_cast (by omega:0<n)) σ
    rw [b11,abs_div,abs_mul,abs_mul,
        abs_of_nonneg b159,
        abs_of_pos b,abs_of_pos a]
    rw [div_le_iff₀ (mul_pos b a)]
    have h1:|f n| *b158 n≤b158 n:=by nlinarith [hf n,b159 (n:=n)]
    have h3:2*(b158 n/(n:ℝ)^σ)*(b0 (n:ℝ)*(n:ℝ)^σ)=
        2*b0 (n:ℝ)*b158 n:=by field_simp [a.ne']
    rw [h3]; nlinarith only [h1,c,b159 (n:=n)]
private lemma hasDerivAt_Gfn {f:ℕ→ℝ} (hf:∀ n,|f n|≤1) {σ:ℝ} (hσ:1<σ):
    HasDerivAt (Gfn f) (-(∑' n:ℕ,f n*b158 n/(n:ℝ)^σ)) σ:=by
  set a:ℝ:=(1+σ)/2 with c
  have d:1<a:=by linarith only [hσ,c]
  have h:a<σ:=by linarith only [hσ,c]
  have i:-(∑' n:ℕ,f n*b158 n/(n:ℝ)^σ)=
      ∑' n:ℕ,if n≤1 then (0:ℝ) else -(f n*b158 n/(n:ℝ)^σ):=by
    rw [←tsum_neg]
    refine tsum_congr fun n=>?_
    by_cases hn:n≤1
    · interval_cases n<;>simp
    · simp [hn]
  rw [i]
  refine hasDerivAt_tsum_of_isPreconnected
    (g:=Gterm f)
    (g':=fun n y=>if n≤1 then (0:ℝ) else -(f n*b158 n/(n:ℝ)^y))
    (u:=fun n:ℕ=>b158 n/(n:ℝ)^a)
    (t:=Ioi a) (y₀:=a+1)
    (summable_vonMangoldt_rpow d) isOpen_Ioi isPreconnected_Ioi
    ?_ ?_ (by simp) (summable_Gterm hf (by linarith only [d])) h
  · intro n y _
    unfold Gterm
    split_ifs with hn
    · exact hasDerivAt_const y 0
    · push Not at hn
      have b:(0:ℝ)<(n:ℝ):=by exact_mod_cast (by omega:0<n)
      have j:b0 (n:ℝ)≠0:=(b8 (by exact_mod_cast hn)).ne'
      have k:HasDerivAt (fun z:ℝ=>(n:ℝ)^(-z))
          ((n:ℝ)^(-y)*b0 (n:ℝ)*(-1)) y:=by
        have h1:=((hasDerivAt_id y).neg).const_rpow b
        simpa [mul_comm,mul_left_comm,mul_assoc] using h1
      have e:=k.const_mul (f n*b158 n/b0 (n:ℝ))
      have l:(f n*b158 n/b0 (n:ℝ))*((n:ℝ)^(-y)*b0 (n:ℝ)* -1)=
          -(f n*b158 n/(n:ℝ)^y):=by
        rw [b34 b.le]; field_simp [j]
      rw [l] at e
      exact e.congr_of_eventuallyEq (Eventually.of_forall fun z=>by
        dsimp only; rw [b34 b.le]; ring)
  · intro n y hy
    have m:a<y:=hy
    split_ifs with hn
    · simp [div_nonneg b159 (b6 (b99 n) a)]
    · push Not at hn
      have o:(1:ℝ)≤(n:ℝ):=by exact_mod_cast (by omega:1≤n)
      have p:(n:ℝ)^a≤(n:ℝ)^y:=b7 o m.le
      have q:0<(n:ℝ)^a:=b4 (by linarith) a
      rw [b11,abs_neg,abs_div,abs_mul,
          abs_of_nonneg b159,
          abs_of_pos (b4 (by linarith) y)]
      calc |f n| *b158 n/(n:ℝ)^y
          ≤ b158 n/(n:ℝ)^y:=
            div_le_div_of_nonneg_right (by nlinarith [hf n,b159 (n:=n)])
              (b4 (by linarith) y).le
        _≤b158 n/(n:ℝ)^a:=
            div_le_div_of_nonneg_left b159 q p
private lemma Gfn_one_at_two_le:Gfn (fun _=>1) 2≤1:=by
  unfold Gfn
  have g:HasSum (fun k:ℕ=>(1:ℝ)/((k+1:ℕ):ℝ) - 1/((k+2:ℕ):ℝ)) 1:=by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have h:∀ N:ℕ,∑k∈range N,((1:ℝ)/((k+1:ℕ):ℝ) - 1/((k+2:ℕ):ℝ))=
          1 - 1/((N+1:ℕ):ℝ):=by
        intro N; induction N with
        | zero=>simp
        | succ m ih=>
          rw [b63,ih]; push_cast; ring
      simp_rw [h]
      have h0:Tendsto (fun N:ℕ=>(1:ℝ)/((N+1:ℕ):ℝ)) atTop (𝓝 0):=by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
      simpa using tendsto_const_nhds.sub h0
    · intro k
      have i:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
      have j:((k+1:ℕ):ℝ)≤((k+2:ℕ):ℝ):=by exact_mod_cast (by omega:k+1≤k+2)
      linarith [one_div_le_one_div_of_le i j]
  have c:Summable (fun n:ℕ=>if n≤1 then (0:ℝ) else 1/((n - 1:ℕ):ℝ) - 1/(n:ℝ)):=by
    have l:Summable (fun k:ℕ=>(1:ℝ)/((k+1:ℕ):ℝ) - 1/((k+2:ℕ):ℝ)):=g.summable
    refine (summable_nat_add_iff 2).mp (l.congr fun k=>?_)
    have d:¬ (k+2≤1):=by omega
    simp [d]
  have o:∑' n:ℕ,(if n≤1 then (0:ℝ) else (1:ℝ)/((n - 1:ℕ):ℝ) - 1/(n:ℝ))=1:=by
    rw [c.tsum_eq_zero_add,((summable_nat_add_iff 1).mpr c).tsum_eq_zero_add]
    simp only [Nat.reduceLeDiff,↓reduceIte,zero_add]
    have hcongr:(fun k:ℕ=>(1:ℝ)/((k+1+1 - 1:ℕ):ℝ) - 1/((k+1+1:ℕ):ℝ))=
        (fun k:ℕ=>(1:ℝ)/((k+1:ℕ):ℝ) - 1/((k+2:ℕ):ℝ)):=by
      funext k
      have h1:k+1+1 - 1=k+1:=by omega
      have h2:k+1+1=k+2:=by omega
      rw [h1,h2]
    have u:(fun b:ℕ=>if b+1+1≤1 then (0:ℝ) else
        (1:ℝ)/((b+1+1 - 1:ℕ):ℝ) - 1/((b+1+1:ℕ):ℝ))=
        (fun k:ℕ=>(1:ℝ)/((k+1:ℕ):ℝ) - 1/((k+2:ℕ):ℝ)):=by
      funext k
      have d:¬ (k+1+1≤1):=by omega
      rw [if_neg d]; exact congrFun hcongr k
    rw [show (∑' b:ℕ,((1:ℝ)/((b+1+1 - 1:ℕ):ℝ) - 1/((b+1+1:ℕ):ℝ)))=
        ∑' k:ℕ,((1:ℝ)/((k+1:ℕ):ℝ) - 1/((k+2:ℕ):ℝ)) by rw [hcongr],
        g.tsum_eq]
  calc ∑' n:ℕ,Gterm (fun _=>1) n 2
      ≤ ∑' n:ℕ,(if n≤1 then (0:ℝ) else (1:ℝ)/((n - 1:ℕ):ℝ) - 1/(n:ℝ)):=by
        refine (summable_Gterm (f:=fun _=>1) (σ:=2) (fun _=>by norm_num) (by norm_num)).tsum_le_tsum (fun n=>?_) c
        unfold Gterm
        split_ifs with hn
        · exact le_rfl
        · push Not at hn
          have p:0<b0 (n:ℝ):=b8 (by exact_mod_cast hn)
          have a:(0:ℝ)<(n:ℝ):=by exact_mod_cast (by omega:0<n)
          have h1:(1:ℝ)*b158 n/(b0 (n:ℝ)*(n:ℝ)^(2:ℝ))≤1/(n:ℝ)^2:=by
            rw [one_mul,b49,div_le_div_iff₀ (mul_pos p (sq_pos_of_pos a)) (sq_pos_of_pos a)]
            nlinarith [vonMangoldt_le_log n,sq_pos_of_pos a]
          have h2:(1:ℝ)/(n:ℝ)^2≤1/((n - 1:ℕ):ℝ) - 1/(n:ℝ):=by
            have q:((n - 1:ℕ):ℝ)=(n:ℝ) - 1:=by
              rw [b125 (by omega:1≤n),b121]
            rw [q]
            have e:(2:ℝ)≤(n:ℝ):=by exact_mod_cast hn
            have t:(1:ℝ)/((n:ℝ) - 1) - 1/(n:ℝ)=1/(((n:ℝ) - 1)*(n:ℝ)):=by
              field_simp [a.ne',(by linarith only [e]:(n:ℝ) - 1≠0)]; ring
            rw [t]
            exact one_div_le_one_div_of_le (by nlinarith only [e]) (by nlinarith only [e])
          exact h1.trans h2
    _=1:= o
private lemma Gfn_zeta_le {σ:ℝ} (b:1<σ) (c:σ≤2):
    Gfn (fun _=>1) σ≤b0 (1/(σ - 1))+81:=by
  let F:ℝ→ℝ:=fun t=>Gfn (fun _=>1) t+b0 (t - 1)+40*t
  have d:∀ t∈Set.Ioo (1:ℝ) 3,HasDerivAt F
      (-(∑' n:ℕ,b158 n/(n:ℝ)^t)+1/(t - 1)+40) t:=by
    intro t ht
    have a:1<t:=ht.1
    have hG:=hasDerivAt_Gfn (f:=fun _=>1) (fun _=>by norm_num) a
    simp only [one_mul] at hG
    have h:HasDerivAt (fun s:ℝ=>b0 (s - 1)) (1/(t - 1)) t:=by
      simpa [one_div] using ((hasDerivAt_id t).sub_const 1).log (sub_ne_zero.mpr a.ne')
    have i:HasDerivAt (fun s:ℝ=>40*s) 40 t:=by
      simpa using (hasDerivAt_id t).const_mul (40:ℝ)
    exact (hG.add h).add i
  have j:∀ t∈Set.Icc σ 2,0≤deriv F t:=by
    intro t ht
    have a:1<t:=lt_of_lt_of_le b ht.1
    have k:t∈Set.Ioo (1:ℝ) 3:=⟨a,by linarith [ht.2]⟩
    rw [(d t k).deriv]
    have u:∑' n:ℕ,b158 n/(n:ℝ)^t≤1/(t - 1)+40:=by
      by_cases e:t - 1≤1/20
      · have hz:=BG12.neg_logDeriv_zeta_real_le (η:=t - 1) (by linarith) e
        have l:(1+(t - 1):ℝ)=t:=by ring
        rw [l,neg_logDeriv_zeta_real_eq_tsum a] at hz
        linarith
      · push Not at e
        have g:∑' n:ℕ,b158 n/(n:ℝ)^t≤∑' n:ℕ,b158 n/(n:ℝ)^(1+1/20:ℝ):=by
          refine (summable_vonMangoldt_rpow a).tsum_le_tsum (fun n=>?_)
            (summable_vonMangoldt_rpow (by norm_num))
          by_cases hn:n=0
          · subst hn; simp
          · have m:(1:ℝ)≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
            exact div_le_div_of_nonneg_left b159
              (b4 (by linarith) _)
              (b7 m (by linarith))
        have hz:=BG12.neg_logDeriv_zeta_real_le (η:=1/20) (by norm_num) le_rfl
        rw [neg_logDeriv_zeta_real_eq_tsum (by norm_num)] at hz
        have v:0<1/(t - 1):=by positivity
        linarith
    linarith
  have o:ContinuousOn F (Set.Icc σ 2):=fun t ht=>
    (d t ⟨lt_of_lt_of_le b ht.1,by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have p:DifferentiableOn ℝ F (interior (Set.Icc σ 2)):=fun t ht=>by
    rw [interior_Icc] at ht
    exact (d t ⟨lt_of_lt_of_le b ht.1.le,by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
  have g:=monotoneOn_of_deriv_nonneg (convex_Icc σ 2) o p fun t ht=>by
    rw [interior_Icc] at ht
    exact j t ⟨ht.1.le,ht.2.le⟩
  have q:F σ≤F 2:=g ⟨le_rfl,c⟩ ⟨c,le_rfl⟩ c
  dsimp only [F] at q
  have w:b0 ((2:ℝ) - 1)=0:=by norm_num
  have x:b0 (1/(σ - 1))= -b0 (σ - 1):=by
    rw [one_div,b45]
  linarith [Gfn_one_at_two_le]
private lemma prime_power_nonprime_sum_le:
    Summable (fun n:ℕ=>if n≤1∨n.Prime then (0:ℝ) else b158 n/(b0 (n:ℝ)*(n:ℝ)))∧
    ∑' n:ℕ,(if n≤1∨n.Prime then (0:ℝ) else b158 n/(b0 (n:ℝ)*(n:ℝ)))≤1:=by
  have q:∀ p:ℕ,2≤p→
      HasSum (fun k:ℕ=>(1:ℝ)/((p:ℝ)^(k+2))) (1/((p:ℝ)*((p:ℝ) - 1))):=by
    intro p hp
    have e:(0:ℝ)<(p:ℝ):=by exact_mod_cast (by omega:0<p)
    have E:|(1/(p:ℝ))|<1:=by
      rw [abs_of_pos (by positivity),div_lt_one e]; exact_mod_cast (by omega:1<p)
    have F:=hasSum_geometric_of_abs_lt_one E
    have t:=F.mul_left ((1:ℝ)/(p:ℝ)^2)
    have G:(1:ℝ)/(p:ℝ)^2*(1 - 1/(p:ℝ))⁻¹=1/((p:ℝ)*((p:ℝ) - 1)):=by
      have H:(p:ℝ) - 1≠0:=by
        have J:(2:ℝ)≤(p:ℝ):=by exact_mod_cast hp
        linarith
      field_simp [e.ne',H]
    rw [G] at t
    refine t.congr_fun fun k=>?_
    rw [one_div_pow,pow_add]; ring
  have u:∀ s:Finset ℕ,
      ∑n∈s,(if n≤1∨n.Prime then (0:ℝ) else b158 n/(b0 (n:ℝ)*(n:ℝ)))≤1:=by
    intro s
    set N:=s.sup (fun x=>x)+2 with zm
    have P:
        ∑n∈s,(if n≤1∨n.Prime then (0:ℝ) else b158 n/(b0 (n:ℝ)*(n:ℝ)))≤
        ∑p∈(b50 2 N),∑k∈Finset.range N,(1:ℝ)/(p:ℝ)^(k+2):=by
      let g:ℕ→ℕ×ℕ:=fun n=>(n.minFac,n.factorization n.minFac - 2)
      set s':=s.filter (fun n=>¬ (n≤1∨n.Prime)∧IsPrimePow n)
      have S:∑n∈s,(if n≤1∨n.Prime then (0:ℝ) else b158 n/(b0 (n:ℝ)*(n:ℝ)))=
          ∑n∈s',b158 n/(b0 (n:ℝ)*(n:ℝ)):=by
        rw [b64]
        refine b55 rfl fun n _=>?_
        by_cases h1:n≤1∨n.Prime
        · simp [h1]
        · by_cases v:IsPrimePow n
          · simp [h1,v]
          · simp [h1,v,ArithmeticFunction.vonMangoldt_apply]
      rw [S,←Finset.sum_product']
      have h:∀ {p k:ℕ},p.Prime→0<k→(p^k).minFac=p:=by
        intro p k hp hk
        have zn:1<p^k:= one_lt_pow₀ hp.one_lt (by omega)
        have w:(p^k).minFac.Prime:=b144 (by omega)
        exact (b147 w hp).mp (w.dvd_of_dvd_pow (Nat.minFac_dvd _))
      have T:Set.InjOn g (s':Set ℕ):=by
        intro a ha b hb hab
        have y:=(b52.mp ha).2
        have z:=(b52.mp hb).2
        have U:a.minFac.Prime:=b144 (by omega)
        have V:b.minFac.Prime:=b144 (by omega)
        have i:a=a.minFac^a.factorization a.minFac:=by
          obtain ⟨p,k,hp,hk,c⟩:=(isPrimePow_nat_iff a).mp y.2
          have hm:a.minFac=p:=by rw [←c]; exact h hp hk
          rw [hm,←c,hp.factorization_pow]; simp
        have j:b=b.minFac^b.factorization b.minFac:=by
          obtain ⟨p,k,hp,hk,c⟩:=(isPrimePow_nat_iff b).mp z.2
          have hm:b.minFac=p:=by rw [←c]; exact h hp hk
          rw [hm,←c,hp.factorization_pow]; simp
        have zo:2≤a.factorization a.minFac:=by
          by_contra d; push Not at d
          have W:a.factorization a.minFac≠0:=by
            intro h0; rw [h0,pow_zero] at i; omega
          have h1:a.factorization a.minFac=1:=by omega
          rw [h1,pow_one] at i
          exact y.1 (Or.inr (i ▸ U))
        have zp:2≤b.factorization b.minFac:=by
          by_contra d; push Not at d
          have W:b.factorization b.minFac≠0:=by
            intro h0; rw [h0,pow_zero] at j; omega
          have h1:b.factorization b.minFac=1:=by omega
          rw [h1,pow_one] at j
          exact z.1 (Or.inr (j ▸ V))
        have h1:a.minFac=b.minFac:=congrArg Prod.fst hab
        have h2:a.factorization a.minFac - 2=b.factorization b.minFac - 2:=congrArg Prod.snd hab
        have Y:a.factorization a.minFac=b.factorization b.minFac:=by omega
        rw [i,j,Y,h1]
      have za:∀ n∈s',g n∈(b50 2 N)×ˢ (Finset.range N):=by
        intro n hn
        have zb:n∈s:=(b52.mp hn).1
        have l:=(b52.mp hn).2
        have zq:n≤ s.sup (fun x:ℕ=>x):=Finset.le_sup (f:=fun x:ℕ=>x) zb
        have zc:n.minFac.Prime:=b144 (by omega)
        have zr:n.minFac≤n:=Nat.minFac_le (by omega)
        have zs:n.factorization n.minFac<N:=by
          obtain ⟨p,k,hp,hk,c⟩:=(isPrimePow_nat_iff n).mp l.2
          have hm:n.minFac=p:=by rw [←c]; exact h hp hk
          rw [hm,←c,hp.factorization_pow]; simp only [Finsupp.single_eq_same]
          have zt:k<2^k:=Nat.lt_two_pow_self
          have zu:2^k≤p^k:=Nat.pow_le_pow_left hp.two_le k
          omega
        dsimp only [g]
        exact b58.mpr ⟨b51.mpr ⟨zc.two_le,by omega⟩,b69.mpr (by omega)⟩
      calc ∑n∈s',b158 n/(b0 (n:ℝ)*(n:ℝ))
          ≤ ∑n∈s',(1:ℝ)/((g n).1:ℝ)^((g n).2+2):=by
            refine b54 fun n hn=>?_
            have l:=(b52.mp hn).2
            obtain ⟨p,k,hp,hk,c⟩:=(isPrimePow_nat_iff n).mp l.2
            have hm:n.minFac=p:=by rw [←c]; exact h hp hk
            have zd:n.factorization n.minFac=k:=by
              rw [hm,←c,hp.factorization_pow]; simp
            have zv:2≤k:=by
              by_contra d; push Not at d
              have ze:k=1:=by omega
              rw [ze,pow_one] at c; exact l.1 (Or.inr (c ▸ hp))
            have zf:((g n).1:ℝ)^((g n).2+2)=(n:ℝ):=by
              dsimp only [g]; rw [zd,hm,show k - 2+2=k by omega,←b130,c]
            rw [zf]
            have zg:0<b0 (n:ℝ):=b8 (by exact_mod_cast (by omega:1<n))
            have A:(0:ℝ)<(n:ℝ):=by exact_mod_cast (by omega:0<n)
            rw [div_le_div_iff₀ (mul_pos zg A) A]
            nlinarith [vonMangoldt_le_log n]
        _=∑x∈s'.image g,(1:ℝ)/(x.1:ℝ)^(x.2+2):=
            (b85 (f:=fun x:ℕ×ℕ=>(1:ℝ)/(x.1:ℝ)^(x.2+2)) T).symm
        _≤∑x∈(b50 2 N)×ˢ (Finset.range N),(1:ℝ)/(x.1:ℝ)^(x.2+2):=by
            refine b57 (Finset.image_subset_iff.mpr za) fun _ _ _=>by positivity
    calc ∑n∈s,(if n≤1∨n.Prime then (0:ℝ) else b158 n/(b0 (n:ℝ)*(n:ℝ)))
        ≤ ∑p∈b50 2 N,∑k∈Finset.range N,(1:ℝ)/(p:ℝ)^(k+2):=P
      _≤∑p∈b50 2 N,(1:ℝ)/((p:ℝ)*((p:ℝ) - 1)):=by
          refine b54 fun p hp=>?_
          have o:2≤p:=(b51.mp hp).1
          exact (q p o).summable.sum_le_tsum (Finset.range N) (fun _ _=>by positivity) |>.trans_eq
            (q p o).tsum_eq
      _=∑p∈b50 2 N,((1:ℝ)/((p - 1:ℕ):ℝ) - 1/(p:ℝ)):=by
          refine b55 rfl fun p hp=>?_
          have o:2≤p:=(b51.mp hp).1
          have zh:((p - 1:ℕ):ℝ)=(p:ℝ) - 1:=by rw [b125 (by omega),b121]
          have e:(0:ℝ)<(p:ℝ):=by exact_mod_cast (by omega:0<p)
          have zi:(0:ℝ)<(p:ℝ) - 1:=by
            have J:(2:ℝ)≤(p:ℝ):=by exact_mod_cast o
            linarith
          rw [zh]; field_simp [e.ne',zi.ne']; ring
      _≤1:=by
          have zj:∀ M:ℕ,1≤M→
              ∑p∈b50 2 M,((1:ℝ)/((p - 1:ℕ):ℝ) - 1/(p:ℝ))=1 - 1/(M:ℝ):=by
            intro M hM
            induction M with
            | zero=>omega
            | succ m ih=>
              by_cases hm:m=0
              · subst hm; simp
              · have zk:b50 2 (m+1)=insert (m+1) (b50 2 m):=by
                  ext k; simp only [b51,Finset.mem_insert]; omega
                rw [zk,b74 (by simp),ih (by omega)]
                simp only [b145]; ring
          rw [zj N (by omega)]
          have:(0:ℝ)≤1/(N:ℝ):=by positivity
          linarith
  have zl:∀ n:ℕ,0≤(if n≤1∨n.Prime then (0:ℝ) else b158 n/(b0 (n:ℝ)*(n:ℝ))):=by
    intro n
    split_ifs with hn
    · exact le_rfl
    · push Not at hn
      exact div_nonneg b159
        (mul_nonneg (b16 (by exact_mod_cast (by omega:1≤n))) (b99 n))
  have B:Summable (fun n:ℕ=>if n≤1∨n.Prime then (0:ℝ) else b158 n/(b0 (n:ℝ)*(n:ℝ))):=
    summable_of_sum_le zl u
  exact ⟨B,B.tsum_le_of_sum_le u⟩
lemma Gfn_approx_prime_sum {f:ℕ→ℝ} (hf:∀ n,|f n|≤1)
    {z:ℕ} (hz:b1 20≤(z:ℝ)):
    let ε:ℝ:=1/b0 (z:ℝ)
    |Gfn f (1+ε) - ∑q∈(b50 1 z).filter Nat.Prime,f q/(q:ℝ)|≤9:=by
  intro ε
  have H:(20:ℝ)≤b0 (z:ℝ):=by
    have:=b3 (b5 _) hz; rwa [b21] at this
  have i:0<ε:=by positivity
  have J:ε≤1/20:= one_div_le_one_div_of_le (by norm_num) H
  have v:(0:ℝ)<(z:ℝ):=lt_of_lt_of_le (b5 _) hz
  set Sfin:Finset ℕ:=(b50 1 z).filter Nat.Prime
  have w:=summable_Gterm hf (by linarith:1<1+ε)
  have x:Summable (fun n:ℕ=>if n∈Sfin then f n/(n:ℝ) else 0):=
    summable_of_ne_finset_zero (s:=Sfin) fun n hn=>by simp [hn]
  have M:
      Gfn f (1+ε) - ∑q∈Sfin,f q/(q:ℝ)=
      ∑' n:ℕ,(Gterm f n (1+ε) - if n∈Sfin then f n/(n:ℝ) else 0):=by
    have P:∑' n:ℕ,(if n∈Sfin then f n/(n:ℝ) else 0)=∑q∈Sfin,f q/(q:ℝ):=by
      rw [tsum_eq_sum (s:=Sfin) fun n hn=>if_neg hn]
      exact b55 rfl fun n hn=>if_pos hn
    rw [Gfn,w.tsum_sub x,P]
  rw [M]
  have y:=w.sub x
  let p1:ℕ→ℝ:=fun n=>if n≤1∨n.Prime then 0 else b158 n/(b0 (n:ℝ)*(n:ℝ))
  let p2:ℕ→ℝ:=fun n=>if n∈Sfin then (3/b0 (z:ℝ))*(b158 n/(n:ℝ)^(1+ε)) else 0
  let p3:ℕ→ℝ:=fun n=>if n.Prime∧z<n then (1/b0 (z:ℝ))*(b158 n/(n:ℝ)^(1+ε)) else 0
  obtain ⟨j,zi⟩:=prime_power_nonprime_sum_le
  have g:Summable p2:=summable_of_ne_finset_zero (s:=Sfin) fun n hn=>by simp [p2,hn]
  have k:Summable (fun n:ℕ=>b158 n/(n:ℝ)^(1+ε)):=
    summable_vonMangoldt_rpow (by linarith)
  have l:Summable p3:=by
    refine Summable.of_nonneg_of_le (fun n=>by
      dsimp only [p3]; split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg b159
          (b6 (b99 n) _))
      · exact le_rfl) (fun n=>?_) (k.mul_left (1/b0 (z:ℝ)))
    dsimp only [p3]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (div_nonneg b159
        (b6 (b99 n) _))
  have A:∑' n:ℕ,b158 n/(n:ℝ)^(1+ε)≤b0 (z:ℝ)+20:=by
    rw [←neg_logDeriv_zeta_real_eq_tsum (by linarith)]
    have h1:=BG12.neg_logDeriv_zeta_real_le i J
    have zj:1/ε=b0 (z:ℝ):=by dsimp only [ε]; field_simp [(by linarith:b0 (z:ℝ)≠0)]
    linarith
  have zk:∑' n:ℕ,p2 n≤6:=by
    have c:∑' n:ℕ,p2 n≤∑' n:ℕ,(3/b0 (z:ℝ))*(b158 n/(n:ℝ)^(1+ε)):=by
      refine g.tsum_le_tsum (fun n=>?_) (k.mul_left _)
      dsimp only [p2]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (div_nonneg b159
          (b6 (b99 n) _))
    rw [tsum_mul_left] at c
    have h2:(3/b0 (z:ℝ))*(b0 (z:ℝ)+20)≤6:=by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]; linarith
    exact c.trans ((mul_le_mul_of_nonneg_left A (by positivity)).trans h2)
  have zl:∑' n:ℕ,p3 n≤2:=by
    have c:∑' n:ℕ,p3 n≤∑' n:ℕ,(1/b0 (z:ℝ))*(b158 n/(n:ℝ)^(1+ε)):=by
      refine l.tsum_le_tsum (fun n=>?_) (k.mul_left _)
      dsimp only [p3]; split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (div_nonneg b159
          (b6 (b99 n) _))
    rw [tsum_mul_left] at c
    have h2:(1/b0 (z:ℝ))*(b0 (z:ℝ)+20)≤2:=by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]; linarith
    exact c.trans ((mul_le_mul_of_nonneg_left A (by positivity)).trans h2)
  have S:∀ n:ℕ,
      |Gterm f n (1+ε) - if n∈Sfin then f n/(n:ℝ) else 0|≤p1 n+p2 n+p3 n:=by
    intro n
    have zm:0≤p1 n:=by
      dsimp only [p1]; split_ifs with hn
      · exact le_rfl
      · push Not at hn
        exact div_nonneg b159
          (mul_nonneg (b16 (by exact_mod_cast (by omega:1≤n))) (b99 n))
    have zn:0≤p2 n:=by
      dsimp only [p2]; split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg b159
          (b6 (b99 n) _))
      · exact le_rfl
    have zo:0≤p3 n:=by
      dsimp only [p3]; split_ifs
      · exact mul_nonneg (by positivity) (div_nonneg b159
          (b6 (b99 n) _))
      · exact le_rfl
    by_cases m:n≤1
    · have d:n∉Sfin:=by
        simp only [Sfin,b52,b51]
        intro h; have:=h.2.two_le; omega
      simp [Gterm,m,d]; linarith
    · push Not at m
      have a:(0:ℝ)<(n:ℝ):=by exact_mod_cast (by omega:0<n)
      have B:(1:ℝ)≤(n:ℝ):=by exact_mod_cast (by omega:1≤n)
      have b:0<b0 (n:ℝ):=b8 (by exact_mod_cast m)
      by_cases hp:n.Prime
      · have o:b158 n=b0 (n:ℝ):=ArithmeticFunction.vonMangoldt_apply_prime hp
        have E:Gterm f n (1+ε)=f n/(n:ℝ)^(1+ε):=by
          unfold Gterm
          rw [if_neg (by omega),o]
          field_simp [b.ne']
        by_cases e:n≤z
        · have F:n∈Sfin:=b52.mpr ⟨b51.mpr ⟨by omega,e⟩,hp⟩
          rw [E,if_pos F]
          have G:(n:ℝ)^(1+ε)=(n:ℝ)*(n:ℝ)^ε:=by
            rw [b20 a,b23]
          have zp:1≤(n:ℝ)^ε:=Real.one_le_rpow B i.le
          have T:(n:ℝ)^ε≤3:=by
            have h1:(n:ℝ)^ε≤(z:ℝ)^ε:=
              b32 a.le (by exact_mod_cast e) i.le
            have zq:(z:ℝ)^ε=b1 1:=by
              rw [b25 v]; congr 1
              dsimp only [ε]; field_simp [(by linarith:b0 (z:ℝ)≠0)]
            linarith [b43]
          have U:f n/(n:ℝ)^(1+ε) - f n/(n:ℝ)=
              -f n*((1 - (n:ℝ)^(-ε))/(n:ℝ)):=by
            rw [G,b34 a.le]; field_simp [a.ne',(by linarith:(n:ℝ)^ε≠0)]; ring
          rw [U,abs_mul,abs_neg]
          have p:0≤1 - (n:ℝ)^(-ε)∧1 - (n:ℝ)^(-ε)≤ε*b0 (n:ℝ):=by
            rw [b25 a]
            constructor
            · have:b1 (b0 (n:ℝ)* -ε)≤b1 0:=
                b10.mpr (by nlinarith)
              rw [Real.exp_zero] at this; linarith
            · have:=b13 (b0 (n:ℝ)* -ε)
              linarith
          rw [abs_div,abs_of_nonneg p.1,abs_of_pos a]
          have V:p2 n=(3/b0 (z:ℝ))*(b0 (n:ℝ)/((n:ℝ)*(n:ℝ)^ε)):=by
            simp only [p2,F,↓reduceIte,o,G]
          have zr:|f n| *((1 - (n:ℝ)^(-ε))/(n:ℝ))≤p2 n:=by
            rw [V]
            have W:|f n| *((1 - (n:ℝ)^(-ε))/(n:ℝ))≤(ε*b0 (n:ℝ))/(n:ℝ):=by
              have Y:0≤(1 - (n:ℝ)^(-ε))/(n:ℝ):=div_nonneg p.1 a.le
              calc |f n| *((1 - (n:ℝ)^(-ε))/(n:ℝ))
                  ≤ 1*((1 - (n:ℝ)^(-ε))/(n:ℝ)):=mul_le_mul_of_nonneg_right (hf n) Y
                _=(1 - (n:ℝ)^(-ε))/(n:ℝ):= one_mul _
                _≤(ε*b0 (n:ℝ))/(n:ℝ):=div_le_div_of_nonneg_right p.2 a.le
            have za:(ε*b0 (n:ℝ))/(n:ℝ)≤
                (3/b0 (z:ℝ))*(b0 (n:ℝ)/((n:ℝ)*(n:ℝ)^ε)):=by
              dsimp only [ε]
              have t:(1/b0 (z:ℝ)*b0 (n:ℝ))/(n:ℝ)=
                  (b0 (n:ℝ)/(b0 (z:ℝ)*(n:ℝ))):=by ring
              have zb:(3/b0 (z:ℝ))*(b0 (n:ℝ)/((n:ℝ)*(n:ℝ)^ε))=
                  (b0 (n:ℝ)/(b0 (z:ℝ)*(n:ℝ)))*(3/(n:ℝ)^ε):=by ring
              rw [t,zb]
              have zs:1≤3/(n:ℝ)^ε:=(one_le_div (by linarith)).mpr T
              nlinarith [div_nonneg b.le (mul_nonneg (by linarith:(0:ℝ)≤b0 (z:ℝ)) a.le)]
            exact W.trans za
          linarith
        · push Not at e
          have d:n∉Sfin:=by
            simp only [Sfin,b52,b51]; omega
          rw [E,if_neg d,sub_zero]
          have zc:p3 n=(1/b0 (z:ℝ))*(b0 (n:ℝ)/(n:ℝ)^(1+ε)):=by
            simp only [p3,hp,e,and_self,↓reduceIte,o]
          have zd:b0 (z:ℝ)≤b0 (n:ℝ):=b3 v (by exact_mod_cast e.le)
          have u:0<(n:ℝ)^(1+ε):=b4 a _
          rw [abs_div,abs_of_pos u]
          have zt:|f n|/(n:ℝ)^(1+ε)≤p3 n:=by
            rw [zc]
            have h1:|f n|/(n:ℝ)^(1+ε)≤1/(n:ℝ)^(1+ε):=
              div_le_div_of_nonneg_right (hf n) u.le
            have h2:1≤(1/b0 (z:ℝ))*b0 (n:ℝ):=by
              rw [one_div_mul_eq_div,one_le_div (by linarith)]; exact zd
            have t:(1/b0 (z:ℝ))*(b0 (n:ℝ)/(n:ℝ)^(1+ε))=
                ((1/b0 (z:ℝ))*b0 (n:ℝ))*(1/(n:ℝ)^(1+ε)):=by ring
            rw [t]
            nlinarith [one_div_nonneg.mpr u.le]
          linarith
      · have d:n∉Sfin:=by
          simp only [Sfin,b52]; intro h; exact hp h.2
        rw [if_neg d,sub_zero]
        unfold Gterm
        rw [if_neg (by omega)]
        have ze:p1 n=b158 n/(b0 (n:ℝ)*(n:ℝ)):=by
          have zf:¬ (n≤1∨n.Prime):=not_or.mpr ⟨by omega,hp⟩
          simp [p1,zf]
        have zg:(n:ℝ)≤(n:ℝ)^(1+ε):=by
          calc (n:ℝ)=(n:ℝ)^(1:ℝ):=(b23 _).symm
            _≤(n:ℝ)^(1+ε):=b7 B (by linarith)
        rw [abs_div,abs_mul,abs_mul,abs_of_nonneg b159,
            abs_of_pos b,abs_of_pos (b4 a _)]
        have zu:|f n| *b158 n/(b0 (n:ℝ)*(n:ℝ)^(1+ε))≤p1 n:=by
          rw [ze]
          calc |f n| *b158 n/(b0 (n:ℝ)*(n:ℝ)^(1+ε))
              ≤ b158 n/(b0 (n:ℝ)*(n:ℝ)^(1+ε)):=
                div_le_div_of_nonneg_right
                  (by nlinarith [hf n,b159 (n:=n)])
                  (mul_pos b (b4 a _)).le
            _≤b158 n/(b0 (n:ℝ)*(n:ℝ)):=
                div_le_div_of_nonneg_left b159
                  (mul_pos b a) (mul_le_mul_of_nonneg_left zg b.le)
        linarith
  have zh:Summable (fun n:ℕ=>|Gterm f n (1+ε) - if n∈Sfin then f n/(n:ℝ) else 0|):=by
    simpa only [b11] using y.norm
  calc |∑' n:ℕ,(Gterm f n (1+ε) - if n∈Sfin then f n/(n:ℝ) else 0)|
      ≤ ∑' n:ℕ,|Gterm f n (1+ε) - if n∈Sfin then f n/(n:ℝ) else 0|:=by
        simpa only [b11] using norm_tsum_le_tsum_norm y.norm
    _≤∑' n:ℕ,(p1 n+p2 n+p3 n):=
        zh.tsum_le_tsum S ((j.add g).add l)
    _=(∑' n:ℕ,p1 n)+(∑' n:ℕ,p2 n)+(∑' n:ℕ,p3 n):=by
        rw [(j.add g).tsum_add l,j.tsum_add g]
    _≤1+6+2:=by linarith
    _=9:=by norm_num
theorem mertens_upper_exact {X:ℕ} (hX:b1 20≤(X:ℝ)):
    ∑q∈(b50 1 X).filter Nat.Prime,(1:ℝ)/(q:ℝ)≤
      b0 (b0 (X:ℝ))+90:=by
  have a:(20:ℝ)≤b0 (X:ℝ):=by
    have:=b3 (b5 _) hX; rwa [b21] at this
  set ε:ℝ:=1/b0 (X:ℝ)
  have e:0<ε:=by positivity
  have g:ε≤1/20:= one_div_le_one_div_of_le (by norm_num) a
  have b:=Gfn_approx_prime_sum (f:=fun _=>1) (fun _=>by norm_num) hX
  have c:=Gfn_zeta_le (σ:=1+ε) (by linarith) (by linarith)
  have d:1/((1+ε) - 1)=b0 (X:ℝ):=by
    rw [add_sub_cancel_left]; dsimp only [ε]; rw [one_div_one_div]
  rw [d] at c
  have h:=abs_le.mp b
  linarith
open BG10
private lemma neg_logDeriv_real_char_eq_tsum {Q:ℕ} [NeZero Q] (χ:DirichletCharacter ℂ Q)
    (a:∀ n:ℕ,(χ (n:ZMod Q)).im=0) {σ:ℝ} (hσ:1<σ):
    (-(deriv (b160 χ) (σ:ℂ)/b160 χ (σ:ℂ))).re=
      ∑' n:ℕ,(χ (n:ZMod Q)).re*b158 n/(n:ℝ)^σ:=by
  rw [neg_logDeriv_LFunction_eq_LSeries' χ (by simp [hσ])]
  unfold LSeries
  have b:LSeriesSummable
      ((fun n:ℕ=>(χ (n:ZMod Q):ℂ))*(fun n:ℕ=>((b158 n:ℝ):ℂ))) (σ:ℂ):=by
    refine Summable.of_norm_bounded (ArithmeticFunction.LSeriesSummable_vonMangoldt (s:=(σ:ℂ)) (by simpa using hσ)).norm fun n=>?_
    by_cases hn:n=0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term,hn,↓reduceIte,Pi.mul_apply,norm_div,norm_mul]
      have h1:‖χ (n:ZMod Q)‖≤1:=χ.norm_le_one _
      exact div_le_div_of_nonneg_right
        (by nlinarith [norm_nonneg ((b158 n:ℝ):ℂ)]) (norm_nonneg _)
  rw [Complex.re_tsum b]
  refine tsum_congr fun n=>?_
  by_cases hn:n=0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term,hn,↓reduceIte,Pi.mul_apply]
    have c:(0:ℝ)<(n:ℝ):=b114.mpr (b107 hn)
    have d:(n:ℂ)^(σ:ℂ)=(((n:ℝ)^σ:ℝ):ℂ):=by
      rw [show (n:ℂ)=((n:ℝ):ℂ) by simp,b156 c.le]
    have e:χ (n:ZMod Q)=(((χ (n:ZMod Q)).re:ℝ):ℂ):=
      b157 (by simp) (by simpa using a n)
    conv_lhs=>rw [d,e,←Complex.ofReal_mul,←b155,b152]
lemma LFunction_real_eq_exp_Gfn {Q:ℕ} [NeZero Q] (χ:DirichletCharacter ℂ Q) (hχ:χ≠1)
    (y:∀ n:ℕ,(χ (n:ZMod Q)).im=0) {σ:ℝ} (hσ:1<σ):
    (b160 χ (σ:ℂ)).re=
      b1 (Gfn (fun n=>(χ (n:ZMod Q)).re) σ):=by
  let f:ℕ→ℝ:=fun n=>(χ (n:ZMod Q)).re
  have i:∀ n:ℕ,|f n|≤1:=fun n=>(b151 _).trans (χ.norm_le_one _)
  have j:∀ t:ℝ,1<t→(b160 χ (t:ℂ)).im=0:=by
    intro t ht
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by simp [ht])]
    unfold LSeries
    have hs:=DirichletCharacter.LSeriesSummable_of_one_lt_re χ (s:=(t:ℂ)) (by simp [ht])
    rw [Complex.im_tsum hs]
    have h0:∀ n:ℕ,(LSeries.term (fun k:ℕ=>χ (k:ZMod Q)) (t:ℂ) n).im=0:=by
      intro n
      by_cases hn:n=0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term,hn,↓reduceIte]
        have H:(0:ℝ)<(n:ℝ):=b114.mpr (b107 hn)
        have J:(n:ℂ)^(t:ℂ)=(((n:ℝ)^t:ℝ):ℂ):=by
          rw [show (n:ℂ)=((n:ℝ):ℂ) by simp,b156 H.le]
        have M:χ (n:ZMod Q)=((f n:ℝ):ℂ):=b157 (by simp [f]) (by simpa using y n)
        rw [J,M,←b155,Complex.ofReal_im]
    rw [tsum_congr h0,tsum_zero]
  have P:∀ t:ℝ,1<t→(deriv (b160 χ) (t:ℂ)).im=0:=by
    intro t ht
    have l:HasDerivAt (b160 χ) (deriv (b160 χ) (t:ℂ)) (t:ℂ):=
      (DirichletCharacter.differentiable_LFunction hχ (t:ℂ)).hasDerivAt
    have S:HasDerivAt (fun x:ℝ=>(b160 χ (x:ℂ)).im)
        (deriv (b160 χ) (t:ℂ)).im t:=by
      have hc:HasDerivAt (fun x:ℝ=>b160 χ (x:ℂ))
          (deriv (b160 χ) (t:ℂ)) t:=by
        simpa using l.comp_ofReal
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
    have T:HasDerivAt (fun x:ℝ=>(b160 χ (x:ℂ)).im) 0 t:=by
      have U:(fun x:ℝ=>(b160 χ (x:ℂ)).im)=ᶠ[𝓝 t] (fun _=>(0:ℝ)):=by
        filter_upwards [Ioi_mem_nhds ht] with x hx; exact j x hx
      exact (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq U
    exact S.unique T
  let h:ℝ→ℝ:=fun t=>(b160 χ (t:ℂ)).re*b1 (-Gfn f t)
  have d:∀ t∈Set.Ioi (1:ℝ),HasDerivAt h 0 t:=by
    intro t ht
    have a:1<t:=ht
    have V:HasDerivAt (fun x:ℝ=>(b160 χ (x:ℂ)).re)
        (deriv (b160 χ) (t:ℂ)).re t:=by
      have hc:HasDerivAt (fun x:ℝ=>b160 χ (x:ℂ))
          (deriv (b160 χ) (t:ℂ)) t:=by
        simpa using (DirichletCharacter.differentiable_LFunction hχ (t:ℂ)).hasDerivAt.comp_ofReal
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
    have W:HasDerivAt (fun x:ℝ=>b1 (-Gfn f x))
        (b1 (-Gfn f t)*(∑' n:ℕ,f n*b158 n/(n:ℝ)^t)) t:=by
      have h1:=(hasDerivAt_Gfn i a).neg
      simpa [neg_neg] using h1.exp
    have Y:=V.mul W
    have z:=neg_logDeriv_real_char_eq_tsum χ y a
    have za:b160 χ (t:ℂ)≠0:=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp; linarith)
    have zb:(b160 χ (t:ℂ)).re≠0:=fun h0=>
      za (b157 h0 (j t a))
    have zc:(-(deriv (b160 χ) (t:ℂ)/b160 χ (t:ℂ))).re=
        -((deriv (b160 χ) (t:ℂ)).re/(b160 χ (t:ℂ)).re):=by
      have h1:b160 χ (t:ℂ)=(((b160 χ (t:ℂ)).re:ℝ):ℂ):=
        b157 (by simp) (by simpa using j t a)
      have h2:deriv (b160 χ) (t:ℂ)=(((deriv (b160 χ) (t:ℂ)).re:ℝ):ℂ):=
        b157 (by simp) (by simpa using P t a)
      conv_lhs=>rw [h1,h2,←b155,←Complex.ofReal_neg,b152]
    rw [zc] at z
    have zd:(deriv (b160 χ) (t:ℂ)).re*b1 (-Gfn f t)+
        (b160 χ (t:ℂ)).re*(b1 (-Gfn f t)*
          (∑' n:ℕ,f n*b158 n/(n:ℝ)^t))=0:=by
      rw [←z]; field_simp [zb]; ring
    rwa [zd] at Y
  have ze:∀ t∈Set.Ioi (1:ℝ),h t=h σ:=by
    have A:MonotoneOn h (Set.Ioi (1:ℝ)):=
      monotoneOn_of_deriv_nonneg (convex_Ioi (1:ℝ))
        (fun x hx=>(d x hx).continuousAt.continuousWithinAt)
        (fun x hx=>(d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx=>by rw [(d x (interior_subset hx)).deriv])
    have B:AntitoneOn h (Set.Ioi (1:ℝ)):=
      antitoneOn_of_deriv_nonpos (convex_Ioi (1:ℝ))
        (fun x hx=>(d x hx).continuousAt.continuousWithinAt)
        (fun x hx=>(d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx=>by rw [(d x (interior_subset hx)).deriv])
    intro t ht
    rcases le_total t σ with e | e
    · exact le_antisymm (A ht hσ e) (B ht hσ e)
    · exact le_antisymm (B hσ ht e) (A hσ ht e)
  have g:HasSum (fun k:ℕ=>(1:ℝ)/((k+1:ℕ):ℝ) - 1/((k+2:ℕ):ℝ)) 1:=by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have zf:∀ N:ℕ,∑k∈Finset.range N,((1:ℝ)/((k+1:ℕ):ℝ) - 1/((k+2:ℕ):ℝ))=1 - 1/((N+1:ℕ):ℝ):=by
        intro N; induction N with
        | zero=>simp
        | succ k ih=>rw [b63,ih]; ring
      simp_rw [zf]
      have zg:Tendsto (fun N:ℕ=>(1:ℝ)/((N+1:ℕ):ℝ)) atTop (𝓝 0):=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub zg
    · intro k; rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have E:Tendsto (fun t:ℝ=>(2:ℝ)*(2:ℝ)^(-(t - 2))) atTop (𝓝 0):=by
    have ht:Tendsto (fun t:ℝ=> -(t - 2)) atTop atBot:=
      tendsto_neg_atTop_atBot.comp (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-2:ℝ) tendsto_id)
    have h1:Tendsto (fun t:ℝ=>(2:ℝ)^(-(t - 2))) atTop (𝓝 0):=
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (b8 (by norm_num)) ht)).congr
        fun t=>(b25 (by norm_num) _).symm
    simpa using tendsto_const_nhds.mul h1
  have zh:Tendsto (fun t:ℝ=>Gfn f t) atTop (𝓝 0):=by
    refine squeeze_zero_norm' ?_ E
    filter_upwards [eventually_ge_atTop (3:ℝ)] with t ht
    have a:1<t:=by linarith
    have hs:=summable_Gterm i a
    have h0:Summable (fun n:ℕ=>if n≤1 then (0:ℝ) else (1:ℝ)/((n - 1:ℕ):ℝ) - 1/(n:ℝ)):=by
      rw [←summable_nat_add_iff 2]
      refine g.summable.congr fun k=>?_
      have zi:¬ (k+2≤1):=by omega
      rw [if_neg zi,show k+2 - 1=k+1 by omega]
    have m:Summable (fun n:ℕ=>(2:ℝ)^(-(t - 2))*(if n≤1 then 0 else (1:ℝ)/((n - 1:ℕ):ℝ) - 1/(n:ℝ))):=
      h0.mul_left _
    have zj:∑' n:ℕ,(if n≤1 then (0:ℝ) else (1:ℝ)/((n - 1:ℕ):ℝ) - 1/(n:ℝ))=1:=by
      rw [h0.tsum_eq_zero_add,((summable_nat_add_iff 1).mpr h0).tsum_eq_zero_add]
      simp only [Nat.reduceLeDiff,↓reduceIte,zero_add]
      have hcongr:(fun b:ℕ=>(1:ℝ)/((b+1+1 - 1:ℕ):ℝ) - 1/((b+1+1:ℕ):ℝ))=
          (fun k:ℕ=>(1:ℝ)/((k+1:ℕ):ℝ) - 1/((k+2:ℕ):ℝ)):=by
        funext k; rw [show k+1+1 - 1=k+1 by omega,show k+1+1=k+2 by omega]
      rw [hcongr,g.tsum_eq]
    have o:∀ n:ℕ,|Gterm f n t|≤(2:ℝ)^(-(t - 2))*(if n≤1 then 0 else (1:ℝ)/((n - 1:ℕ):ℝ) - 1/(n:ℝ)):=by
      intro n; unfold Gterm; split_ifs with hn
      · simp
      · push Not at hn
        have c:(0:ℝ)<(n:ℝ):=b114.mpr (by omega)
        have p:(2:ℝ)≤(n:ℝ):=by exact_mod_cast hn
        have F:0<b0 (n:ℝ):=b8 (by linarith)
        have q:(n:ℝ)^t=(n:ℝ)^(t - 2)*(n:ℝ)^(2:ℝ):=by
          rw [←b20 c]; congr 1; ring
        have u:(2:ℝ)^(t - 2)≤(n:ℝ)^(t - 2):=b32 (by norm_num) p (by linarith)
        rw [abs_div,abs_mul,abs_mul,abs_of_nonneg b159,
            abs_of_pos F,abs_of_pos (b4 c t),q,b49]
        have h1:|f n| *b158 n/(b0 (n:ℝ)*((n:ℝ)^(t - 2)*(n:ℝ)^2))≤
            (2:ℝ)^(-(t - 2))*(1/(n:ℝ)^2):=by
          rw [b34 (by norm_num),one_div,←mul_inv,←one_div]
          have zk:|f n| *b158 n≤b0 (n:ℝ):=
            (mul_le_of_le_one_left b159 (i n)).trans (vonMangoldt_le_log n)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc |f n| *b158 n*((2:ℝ)^(t - 2)*(n:ℝ)^2)
              ≤ b0 (n:ℝ)*((2:ℝ)^(t - 2)*(n:ℝ)^2):=
                mul_le_mul_of_nonneg_right zk (by positivity)
            _≤b0 (n:ℝ)*((n:ℝ)^(t - 2)*(n:ℝ)^2):=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u (sq_nonneg _)) F.le
            _=1*(b0 (n:ℝ)*((n:ℝ)^(t - 2)*(n:ℝ)^2)):=(one_mul _).symm
        have h2:(1:ℝ)/(n:ℝ)^2≤(1:ℝ)/((n - 1:ℕ):ℝ) - 1/(n:ℝ):=by
          rw [b125 (by omega:1≤n),b121]
          have l:(1:ℝ)/((n:ℝ) - 1) - 1/(n:ℝ)=1/(((n:ℝ) - 1)*(n:ℝ)):=by
            field_simp [c.ne',(by linarith:(n:ℝ) - 1≠0)]; ring
          rw [l]; exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (b6 (by norm_num) _))
    have zl:Summable (fun n:ℕ=>|Gterm f n t|):=by simpa only [b11] using hs.norm
    calc ‖Gfn f t‖= |∑' n:ℕ,Gterm f n t|:=b11 _
      _≤∑' n:ℕ,|Gterm f n t|:=by simpa only [b11] using norm_tsum_le_tsum_norm hs.norm
      _≤∑' n:ℕ,(2:ℝ)^(-(t - 2))*(if n≤1 then 0 else (1:ℝ)/((n - 1:ℕ):ℝ) - 1/(n:ℝ)):=
          zl.tsum_le_tsum o m
      _=(2:ℝ)^(-(t - 2))*1:=by rw [tsum_mul_left,zj]
      _≤2*(2:ℝ)^(-(t - 2)):=by linarith [b6 (by norm_num:(0:ℝ)≤2) (-(t - 2))]
  have zm:Tendsto (fun t:ℝ=>(b160 χ (t:ℂ)).re) atTop (𝓝 1):=by
    have zn:Tendsto (fun t:ℝ=>(b160 χ (t:ℂ)).re - 1) atTop (𝓝 0):=by
      refine squeeze_zero_norm' ?_ E
      filter_upwards [eventually_ge_atTop (3:ℝ)] with t ht
      rw [DirichletCharacter.LFunction_eq_LSeries χ (by simp; linarith)]
      unfold LSeries
      have hs:=DirichletCharacter.LSeriesSummable_of_one_lt_re χ (s:=(t:ℂ)) (by simp; linarith)
      have v:Summable (fun n:ℕ=>(LSeries.term (fun k:ℕ=>χ (k:ZMod Q)) (t:ℂ) n).re):=
        (Complex.reCLM.hasSum hs.hasSum).summable
      rw [Complex.re_tsum hs,v.tsum_eq_zero_add,((summable_nat_add_iff 1).mpr v).tsum_eq_zero_add]
      have zo:(LSeries.term (fun k:ℕ=>χ (k:ZMod Q)) (t:ℂ) 0).re=0:=by simp [LSeries.term]
      have a:(LSeries.term (fun k:ℕ=>χ (k:ZMod Q)) (t:ℂ) 1).re=1:=by simp [LSeries.term]
      rw [zo,a,zero_add,add_sub_cancel_left]
      have G:Summable (fun b:ℕ=>(LSeries.term (fun k:ℕ=>χ (k:ZMod Q)) (t:ℂ) (b+1+1)).re):=
        (summable_nat_add_iff 2).mpr v
      have m:=g.summable.mul_left ((2:ℝ)^(-(t - 2)))
      have o:∀ b:ℕ,|(LSeries.term (fun k:ℕ=>χ (k:ZMod Q)) (t:ℂ) (b+1+1)).re|≤
          (2:ℝ)^(-(t - 2))*((1:ℝ)/((b+1:ℕ):ℝ) - 1/((b+2:ℕ):ℝ)):=by
        intro b
        have zp:b+1+1≠0:=by omega
        simp only [LSeries.term,zp,↓reduceIte]
        have p:(2:ℝ)≤((b+1+1:ℕ):ℝ):=by exact_mod_cast (by omega:2≤b+1+1)
        have c:(0:ℝ)<((b+1+1:ℕ):ℝ):=by linarith
        have h1:|(χ (((b+1+1:ℕ):ZMod Q))/((b+1+1:ℕ):ℂ)^(t:ℂ)).re|≤
            1/((b+1+1:ℕ):ℝ)^t:=by
          refine (b151 _).trans ?_
          rw [norm_div,show ((b+1+1:ℕ):ℂ)=(((b+1+1:ℕ):ℝ):ℂ) by simp,
              Complex.norm_cpow_eq_rpow_re_of_pos c,b152]
          exact div_le_div_of_nonneg_right (χ.norm_le_one _) (b6 c.le t)
        have q:((b+1+1:ℕ):ℝ)^t=((b+1+1:ℕ):ℝ)^(t - 2)*((b+1+1:ℕ):ℝ)^2:=by
          rw [←b49,←b20 c]; congr 1; ring
        have u:(2:ℝ)^(t - 2)≤((b+1+1:ℕ):ℝ)^(t - 2):=
          b32 (by norm_num) p (by linarith)
        have h2:1/((b+1+1:ℕ):ℝ)^t≤(2:ℝ)^(-(t - 2))*(1/((b+1+1:ℕ):ℝ)^2):=by
          rw [q,b34 (by norm_num),←one_div,one_div_mul_one_div]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right u (sq_nonneg _))
        have h3:(1:ℝ)/((b+1+1:ℕ):ℝ)^2≤(1:ℝ)/((b+1:ℕ):ℝ) - 1/((b+2:ℕ):ℝ):=by
          have zq:(0:ℝ)<((b+1:ℕ):ℝ):=by positivity
          have zr:(0:ℝ)<((b+2:ℕ):ℝ):=by positivity
          rw [div_sub_div _ _ zq.ne' zr.ne',one_mul,mul_one,
              show ((b+2:ℕ):ℝ) - ((b+1:ℕ):ℝ)=1 by push_cast; ring]
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (b6 (by norm_num) _)))
      have zs:Summable (fun b:ℕ=>|(LSeries.term (fun k:ℕ=>χ (k:ZMod Q)) (t:ℂ) (b+1+1)).re|):=by
        simpa only [b11] using G.norm
      calc ‖∑' b:ℕ,(LSeries.term (fun k:ℕ=>χ (k:ZMod Q)) (t:ℂ) (b+1+1)).re‖
          = |∑' b:ℕ,(LSeries.term (fun k:ℕ=>χ (k:ZMod Q)) (t:ℂ) (b+1+1)).re|:=b11 _
        _≤∑' b:ℕ,|(LSeries.term (fun k:ℕ=>χ (k:ZMod Q)) (t:ℂ) (b+1+1)).re|:=by
            simpa only [b11] using norm_tsum_le_tsum_norm G.norm
        _≤∑' b:ℕ,(2:ℝ)^(-(t - 2))*((1:ℝ)/((b+1:ℕ):ℝ) - 1/((b+2:ℕ):ℝ)):=
            zs.tsum_le_tsum o m
        _=(2:ℝ)^(-(t - 2))*1:=by rw [tsum_mul_left,g.tsum_eq]
        _≤2*(2:ℝ)^(-(t - 2)):=by linarith [b6 (by norm_num:(0:ℝ)≤2) (-(t - 2))]
    simpa using zn.add_const (1:ℝ)
  have zt:Tendsto h atTop (𝓝 1):=by
    have h1:=zm.mul ((Real.continuous_exp.tendsto 0).comp (by simpa using zh.neg))
    simpa [h] using h1
  have zu:Tendsto h atTop (𝓝 (h σ)):=
    tendsto_const_nhds.congr' (eventually_gt_atTop (1:ℝ) |>.mono fun t ht=>(ze t ht).symm)
  have w:h σ=1:=tendsto_nhds_unique zu zt
  dsimp only [h] at w
  have zv:0<b1 (Gfn f σ):=b5 _
  rw [b39] at w
  calc (b160 χ (σ:ℂ)).re
      = ((b160 χ (σ:ℂ)).re*(b1 (Gfn f σ))⁻¹)*b1 (Gfn f σ):=by
        field_simp [zv.ne']
    _=1*b1 (Gfn f σ):=by rw [w]
    _=b1 (Gfn f σ):= one_mul _
theorem all_d_char_prime_sum_bounds {Y:ℝ} (hY:b1 (10^9:ℝ)≤Y)
    {Z:ℕ} (g:5000*b0 Y≤b0 (Z:ℝ))
    (w:(1/b0 (Z:ℝ))*(2*(b0 (4*Y))^2+40)≤
      1/((4*Y)*b2 (4*Y))):
    ∀ d:ℕ,Squarefree d→1≤d→(d:ℝ)≤Y→
      ∑q∈(b50 1 Z).filter Nat.Prime,(chiNegDInt d q:ℝ)/(q:ℝ)≤
        b0 (b0 (4*Y)+3)+9:=by
  have x:(10^9:ℝ)≤b0 Y:=by
    have:=b3 (b5 _) hY; rwa [b21] at this
  have y:0<Y:=lt_of_lt_of_le (b5 _) hY
  have a:(20:ℝ)≤b0 (Z:ℝ):=by linarith
  have h:b1 20≤(Z:ℝ):=by
    have i:(0:ℝ)<(Z:ℝ):=by
      by_contra b; push Not at b
      have j:Z=0:=by exact_mod_cast le_antisymm b (b99 Z)
      rw [j,Nat.cast_zero,Real.log_zero] at a; linarith
    calc b1 20≤b1 (b0 (Z:ℝ)):=b10.mpr a
      _=(Z:ℝ):=b19 i
  set η:ℝ:=1/(5000*b0 Y)
  have z:0<η:=by positivity
  have A:η≤1/20:= one_div_le_one_div_of_le (by norm_num) (by linarith)
  set ε:ℝ:=1/b0 (Z:ℝ)
  have B:0<ε:=by positivity
  have E:ε≤η:= one_div_le_one_div_of_le (by positivity) g
  ·
    intro d hd hd2 hd_hi
    have:NeZero (condD d):=⟨(condD_pos hd2).ne'⟩
    set χ:=chiNegD d hd hd2
    have k:2≤ condD d:=by have:=three_le_condD hd2; omega
    have l:(condD d:ℝ)≤4*Y:=by
      have:(condD d:ℝ)≤4*(d:ℝ):=by exact_mod_cast condD_le d
      linarith
    have c:χ≠1:=chiNegD_ne_one hd hd2
    have m:∀ n:ℕ,(χ (n:ZMod (condD d))).im=0:=fun n=>(chiNegD_real hd hd2 n).1
    let f:ℕ→ℝ:=fun n=>(χ (n:ZMod (condD d))).re
    have o:∀ n:ℕ,f n=(chiNegDInt d n:ℝ):=fun n=>by
      dsimp only [f,χ]; rw [chiNegD_natCast]; simp
    have p:∀ n:ℕ,|f n|≤1:=fun n=>(b151 _).trans (χ.norm_le_one _)
    have t:=LFunction_real_eq_exp_Gfn χ c m (σ:=1+ε) (by linarith)
    have u:(b160 χ ((1+ε:ℝ):ℂ)).re≤b0 (4*Y)+3:=by
      have h1:=(le_abs_self _).trans ((b151 _).trans (LFunction_real_re_upper χ k c (σ:=1+ε) (by linarith)))
      have h2:b0 (condD d:ℝ)≤b0 (4*Y):=
        b3 (by exact_mod_cast condD_pos hd2) l
      linarith
    have F:Gfn f (1+ε)≤b0 (b0 (4*Y)+3):=by
      have G:0<b1 (Gfn f (1+ε)):=b5 _
      calc Gfn f (1+ε)=b0 (b1 (Gfn f (1+ε))):=(b21 _).symm
        _=b0 ((b160 χ ((1+ε:ℝ):ℂ)).re):=by rw [t]
        _≤b0 (b0 (4*Y)+3):=b3 (by linarith) u
    have e:=Gfn_approx_prime_sum p h
    have v:∑q∈(b50 1 Z).filter Nat.Prime,f q/(q:ℝ)=
        ∑q∈(b50 1 Z).filter Nat.Prime,(chiNegDInt d q:ℝ)/(q:ℝ):=
      b55 rfl fun q _=>by rw [o q]
    rw [v] at e
    linarith [(abs_le.mp e).1]
end BG11
theorem charUpper:BG2.H1:=by
  refine ⟨fun X hX=>BG11.mertens_upper_exact hX,
    BG10.sqfreePart,BG10.chiNegDInt,
    BG10.sqfreePart_pos,
    BG10.sqfreePart_squarefree,
    fun _ hn=>BG10.sqfreePart_dvd hn,
    fun _ _ hD hp hpD=>BG10.jacobiSym_neg_eq_sqfreePart hD hp hpD,
    BG10.chiNegDInt_values,
    fun _ _ hd hp=>BG10.chiNegDInt_eq_jacobiSym_neg hd hp,
    fun _ hY _ hYZ hlip=>BG11.all_d_char_prime_sum_bounds hY hYZ hlip⟩
open scoped Classical
namespace BG5
open Finset BigOperators Real
lemma inv_sq_sum_le_one (N:ℕ):
    ∑n∈Icc 2 N,(1:ℝ)/((n:ℝ)^2)≤1:=by
  have a:∀ n∈Icc 2 N,(1:ℝ)/((n:ℝ)^2)≤1/((n:ℝ) - 1) - 1/(n:ℝ):=by
    intro n hn
    have c:(2:ℝ)≤n:=by exact_mod_cast (mem_Icc.mp hn).1
    have h1:(0:ℝ)<(n:ℝ) - 1:=by linarith
    have h2:(0:ℝ)<(n:ℝ):=by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne',div_le_div_iff₀ (by positivity) (mul_pos h1 h2)]
    nlinarith
  calc ∑n∈Icc 2 N,(1:ℝ)/((n:ℝ)^2)
      ≤ ∑n∈Icc 2 N,(1/((n:ℝ) - 1) - 1/(n:ℝ)):=sum_le_sum a
    _≤1:=by
      cases N with
      | zero=>simp
      | succ M=>
        cases M with
        | zero=>simp
        | succ K=>
          have b:∑n∈Icc 2 (K+2),(1/((n:ℝ) - 1) - 1/(n:ℝ))=
              1 - 1/((K+2:ℕ):ℝ):=by
            clear a
            induction K with
            | zero=>norm_num
            | succ k ih=>
              rw [show k+1+2=(k+2)+1 by omega,sum_Icc_succ_top (by omega),ih]
              push_cast
              ring
          rw [b]
          have:(0:ℝ)≤1/((K+2:ℕ):ℝ):=by positivity
          linarith
lemma log_le_harmonic (N:ℕ) (hN:1≤N):
    b0 (N:ℝ)≤∑n∈Icc 1 N,(1:ℝ)/(n:ℝ):=by
  have h1:b0 ((N+1:ℕ):ℝ)≤∑n∈Icc 1 N,(1:ℝ)/(n:ℝ):=by
    induction N with
    | zero=>omega
    | succ k ih=>
      rcases k with _ | k
      · norm_num
        have h:=b12 (by norm_num:(0:ℝ)<2)
        linarith
      · rw [sum_Icc_succ_top (by omega)]
        have ih':=ih (by omega)
        have e:b0 (((k+2:ℕ):ℝ)+1) - b0 ((k+2:ℕ):ℝ)≤
            1/((k+2:ℕ):ℝ):=by
          have a:(0:ℝ)<(k+2:ℕ):=by positivity
          have b:(0:ℝ)<((k+2:ℕ):ℝ)+1:=by positivity
          rw [←b28 b.ne' a.ne']
          have h:=b12 (div_pos b a)
          have f:(((k+2:ℕ):ℝ)+1)/((k+2:ℕ):ℝ) - 1=1/((k+2:ℕ):ℝ):=by
            field_simp [a.ne']; ring
          linarith
        have c:(((k+1+1:ℕ):ℝ))=((k+2:ℕ):ℝ):=by push_cast; ring
        have d:(((k+1+1+1:ℕ):ℝ))=((k+2:ℕ):ℝ)+1:=by push_cast; ring
        rw [d,c]
        linarith
  have g:b0 (N:ℝ)≤b0 ((N+1:ℕ):ℝ):=by
    apply b3 (by positivity)
    exact_mod_cast Nat.le_succ N
  linarith
lemma harmonic_le_one_add_log (N:ℕ) (hN:1≤N):
    ∑n∈Icc 1 N,(1:ℝ)/(n:ℝ)≤1+b0 (N:ℝ):=by
  induction N with
  | zero=>omega
  | succ k ih=>
    rcases k with _ | k
    · norm_num
    · rw [sum_Icc_succ_top (by omega)]
      have ih':=ih (by omega)
      have c:1/((k+2:ℕ):ℝ)≤
          b0 ((k+2:ℕ):ℝ) - b0 ((k+1:ℕ):ℝ):=by
        have b:(0:ℝ)<(k+1:ℕ):=by positivity
        have a:(0:ℝ)<(k+2:ℕ):=by positivity
        have h:=b12 (div_pos b a)
        rw [b28 b.ne' a.ne'] at h
        have d:((k+1:ℕ):ℝ)/((k+2:ℕ):ℝ) - 1= -(1/((k+2:ℕ):ℝ)):=by
          field_simp [a.ne']
          push_cast; ring
        linarith
      linarith
lemma neg_log_one_sub_le {t:ℝ} (_ht0:0≤t) (ht:t≤1/2):
    -b0 (1 - t)≤t+2*t^2:=by
  have a:0<1 - t:=by linarith
  have h:=b12 (inv_pos.mpr a)
  rw [b45] at h
  have h2:(1 - t)⁻¹ - 1≤t+2*t^2:=by
    rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ a]
    nlinarith
  linarith
lemma sub_sq_le_log_one_add {u:ℝ} (hu:0≤u):
    u - u^2≤b0 (1+u):=by
  have a:0<1+u:=by linarith
  have h:=b12 (inv_pos.mpr a)
  rw [b45] at h
  have h2:u - u^2≤1 - (1+u)⁻¹:=by
    rw [le_sub_iff_add_le,inv_eq_one_div]
    have:1/(1+u)≤1 - (u - u^2):=by
      rw [div_le_iff₀ a]
      nlinarith
    linarith
  linarith
lemma harmonic_le_euler_prod (X:ℕ):
    ∑n∈Icc 1 X,(1:ℝ)/(n:ℝ)≤
      ∏p∈b110 (X+1),(1 - (1:ℝ)/(p:ℝ))⁻¹:=by
  set P:=b110 (X+1)
  have g:∀ p∈P,∑k∈range (X+1),((1:ℝ)/(p:ℝ))^k≤
      (1 - (1:ℝ)/(p:ℝ))⁻¹:=by
    intro p hp
    have a:p.Prime:=(b106.mp hp).2
    have w:(2:ℝ)≤p:=by exact_mod_cast a.two_le
    have h:(1:ℝ)/p<1:=by rw [div_lt_one (by linarith)]; linarith
    have i:0<1 - (1:ℝ)/p:=by linarith
    rw [geom_sum_eq h.ne,inv_eq_one_div]
    have j:(((1:ℝ)/p)^(X+1) - 1)/((1:ℝ)/p - 1)=
        (1 - ((1:ℝ)/p)^(X+1))/(1 - (1:ℝ)/p):=by
      rw [←neg_div_neg_eq]
      congr 1<;>ring
    rw [j]
    refine div_le_div_of_nonneg_right ?_ i.le
    have:(0:ℝ)≤((1:ℝ)/p)^(X+1):=by positivity
    linarith
  have l:∏p∈P,(∑k∈range (X+1),((1:ℝ)/(p:ℝ))^k)≤
      ∏p∈P,(1 - (1:ℝ)/(p:ℝ))⁻¹:=
    prod_le_prod (fun _ _=>sum_nonneg fun _ _=>by positivity) g
  refine le_trans ?_ l
  rw [Finset.prod_sum]
  set F:=Fintype.piFinset (fun _:P=>range (X+1))
  have x:(P.pi fun _=>range (X+1))=
      (P.pi fun _=>range (X+1)):=rfl
  let φ:ℕ→∀ p∈P,ℕ:=fun n p _=>n.factorization p
  have m:∀ n∈Icc 1 X,φ n∈P.pi fun _=>range (X+1):=by
    intro n hn
    rw [Finset.mem_pi]
    intro p hp
    rw [mem_range]
    have y:n≤X:=(mem_Icc.mp hn).2
    have a:p.Prime:=(b106.mp hp).2
    have z:p^(n.factorization p)≤n:=
      b109 (mem_Icc.mp hn).1 (b132 n p)
    have A:n.factorization p<p^(n.factorization p):=
      Nat.lt_pow_self a.one_lt
    dsimp only [φ]
    omega
  have o:∀ n₁∈Icc 1 X,∀ n₂∈Icc 1 X,φ n₁=φ n₂→n₁=n₂:=by
    intro n₁ hn₁ n₂ hn₂ hEq
    have h1:n₁≠0:=by have:=(mem_Icc.mp hn₁).1; omega
    have h2:n₂≠0:=by have:=(mem_Icc.mp hn₂).1; omega
    have hf:n₁.factorization=n₂.factorization:=by
      ext p
      by_cases hp:p∈P
      · exact congrFun (congrFun hEq p) hp
      · have e:∀ n∈Icc 1 X,n.factorization p=0:=by
          intro n hn
          by_contra b
          have a:p.Prime:=b103 (Finsupp.mem_support_iff.mpr b)
          have c:p∣n:=b116 (Finsupp.mem_support_iff.mpr b)
          have d:p≤X:=(b109 (mem_Icc.mp hn).1 c).trans (mem_Icc.mp hn).2
          exact hp (b106.mpr ⟨b126 d,a⟩)
        rw [e n₁ hn₁,e n₂ hn₂]
    exact Nat.eq_of_factorization_eq h1 h2 (fun p=>congrArg (fun f=>f p) hf)
  have q:∀ n∈Icc 1 X,
      ∏p∈P.attach,((1:ℝ)/(p.1:ℝ))^(φ n p.1 p.2)=(1:ℝ)/(n:ℝ):=by
    intro n hn
    have t:n≠0:=by have:=(mem_Icc.mp hn).1; omega
    have u:∏p∈P,p^(n.factorization p)=n:=by
      have v:n.primeFactors⊆P:=by
        intro p hp
        have a:=b103 hp
        have c:=b116 hp
        have d:p≤X:=(b109 (mem_Icc.mp hn).1 c).trans (mem_Icc.mp hn).2
        exact b106.mpr ⟨b126 d,a⟩
      rw [←Finset.prod_subset v]
      · exact b136 t
      · intro p _ hpnot
        have:n.factorization p=0:=by
          by_contra b
          exact hpnot (Finsupp.mem_support_iff.mpr b)
        simp [this]
    have h1:∏p∈P.attach,((1:ℝ)/(p.1:ℝ))^(φ n p.1 p.2)=
        ∏p∈P,((1:ℝ)/(p:ℝ))^(n.factorization p):=by
      dsimp only [φ]
      exact Finset.prod_attach P (fun p=>((1:ℝ)/(p:ℝ))^(n.factorization p))
    rw [h1]
    simp_rw [one_div,inv_pow]
    rw [Finset.prod_inv_distrib]
    congr 1
    exact_mod_cast u
  calc ∑n∈Icc 1 X,(1:ℝ)/(n:ℝ)
      = ∑n∈Icc 1 X,∏p∈P.attach,((1:ℝ)/(p.1:ℝ))^(φ n p.1 p.2):=
          sum_congr rfl (fun n hn=>(q n hn).symm)
    _=∑f∈(Icc 1 X).image φ,∏p∈P.attach,((1:ℝ)/(p.1:ℝ))^(f p.1 p.2):=by
          rw [b85 o]
    _≤∑f∈P.pi fun _=>range (X+1),
          ∏p∈P.attach,((1:ℝ)/(p.1:ℝ))^(f p.1 p.2):=by
          refine b57 ?_ (fun _ _ _=>b88 fun _ _=>by positivity)
          intro f hf
          obtain ⟨n,hn,rfl⟩:=mem_image.mp hf
          exact m n hn
lemma mertens_lower (X:ℕ) (hX:2≤X):
    b0 (b0 (X:ℝ)) - 2≤∑p∈b110 (X+1),(1:ℝ)/(p:ℝ):=by
  have b:0<b0 (X:ℝ):=b8 (by exact_mod_cast (by omega:1<X))
  have e:0<∏p∈b110 (X+1),(1 - (1:ℝ)/(p:ℝ))⁻¹:=by
    refine b61 fun p hp=>?_
    have a:(2:ℝ)≤p:=by exact_mod_cast (b106.mp hp).2.two_le
    rw [inv_pos,sub_pos,div_lt_one (by linarith)]
    linarith
  have h1:b0 (b0 (X:ℝ))≤
      b0 (∏p∈b110 (X+1),(1 - (1:ℝ)/(p:ℝ))⁻¹):=
    b3 b ((log_le_harmonic X (by omega)).trans (harmonic_le_euler_prod X))
  rw [Real.log_prod (fun p hp=>by
    have a:(2:ℝ)≤p:=by exact_mod_cast (b106.mp hp).2.two_le
    have:0<1 - (1:ℝ)/p:=by
      rw [sub_pos,div_lt_one (by linarith)]; linarith
    exact (inv_pos.mpr this).ne')] at h1
  have h2:∑p∈b110 (X+1),b0 ((1 - (1:ℝ)/(p:ℝ))⁻¹)≤
      ∑p∈b110 (X+1),((1:ℝ)/(p:ℝ)+2*((1:ℝ)/(p:ℝ))^2):=by
    refine sum_le_sum fun p hp=>?_
    rw [b45]
    have a:(2:ℝ)≤p:=by exact_mod_cast (b106.mp hp).2.two_le
    refine neg_log_one_sub_le (by positivity) ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [sum_add_distrib,←mul_sum] at h2
  have f:∑p∈b110 (X+1),((1:ℝ)/(p:ℝ))^2≤1:=by
    calc ∑p∈b110 (X+1),((1:ℝ)/(p:ℝ))^2
        = ∑p∈b110 (X+1),(1:ℝ)/((p:ℝ)^2):=by
            refine sum_congr rfl fun p _=>by ring
      _≤∑n∈Icc 2 X,(1:ℝ)/((n:ℝ)^2):=by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>by positivity)
            intro p hp
            have ⟨c,d⟩:=b106.mp hp
            exact mem_Icc.mpr ⟨d.two_le,b133.mp c⟩
      _≤1:=inv_sq_sum_le_one X
  linarith
lemma prime_dvd_prod_primes_iff {s:Finset ℕ} (hs:∀ q∈s,q.Prime) {p:ℕ} (hp:p.Prime):
    p∣∏q∈s,q ↔ p∈s:=by
  constructor
  · intro h
    obtain ⟨q,hq,a⟩:=(hp.prime.dvd_finsetProd_iff _).mp h
    rwa [(b147 hp (hs q hq)).mp a]
  · intro h
    exact b82 _ h
lemma squarefree_prod_primes (s:Finset ℕ) (hs:∀ q∈s,q.Prime):
    Squarefree (∏q∈s,q):=by
  induction s using b70 with
  | empty=>simp
  | insert p t hpt ih=>
    have hp:p.Prime:=hs p (mem_insert_self p t)
    have ht:∀ q∈t,q.Prime:=fun q hq=>hs q (mem_insert_of_mem hq)
    rw [b68 hpt]
    have a:Nat.Coprime p (∏q∈t,q):=
      Nat.Coprime.prod_right fun q hq=>
        (b113 hp (ht q hq)).mpr fun b=>hpt (b ▸ hq)
    exact (b148 a).mpr ⟨hp.squarefree,ih ht⟩
lemma primeFactors_prod_primes (s:Finset ℕ) (hs:∀ q∈s,q.Prime):
    (∏q∈s,q).primeFactors=s:=by
  have a:=squarefree_prod_primes s hs
  ext q
  rw [b115]
  constructor
  · rintro ⟨hq,b,_⟩; exact (prime_dvd_prod_primes_iff hs hq).mp b
  · intro hq; exact ⟨hs q hq,(prime_dvd_prod_primes_iff hs (hs q hq)).mpr hq,a.ne_zero⟩
lemma sum_divisors_prod_primeFactors {n:ℕ} (hn:Squarefree n) (φ:ℕ→ℝ):
    ∑d∈n.divisors,∏q∈d.primeFactors,φ q=∏q∈n.primeFactors,(1+φ q):=by
  rw [b97]
  symm
  refine b66 (fun s _=>∏q∈s,q) ?_ ?_ ?_ ?_
  · intro s hs
    have e:=mem_powerset.mp hs
    have a:(∏q∈s,q)∣n:=by
      have h1:(∏q∈s,q)∣∏q∈n.primeFactors,q:=by
        rw [←Finset.prod_sdiff e]; exact dvd_mul_left _ _
      exact h1.trans (Nat.prod_primeFactors_dvd n)
    exact b111.mpr ⟨a,hn.ne_zero⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have b:∀ q∈s₁,q.Prime:=fun q hq=>b103 (mem_powerset.mp hs₁ hq)
    have c:∀ q∈s₂,q.Prime:=fun q hq=>b103 (mem_powerset.mp hs₂ hq)
    ext q
    by_cases hq:q.Prime
    · rw [←prime_dvd_prod_primes_iff b hq,←prime_dvd_prod_primes_iff c hq,heq]
    · constructor<;>intro hm
      · exact absurd (b q hm) hq
      · exact absurd (c q hm) hq
  · intro d hd
    obtain ⟨a,_⟩:=b111.mp hd
    have f:Squarefree d:=hn.squarefree_of_dvd a
    exact ⟨d.primeFactors,mem_powerset.mpr (b139 a hn.ne_zero),
      b140 f⟩
  · intro s hs
    have hp:∀ q∈s,q.Prime:=fun q hq=>b103 (mem_powerset.mp hs hq)
    rw [primeFactors_prod_primes s hp]
lemma sum_divisors_mobius {n:ℕ} (hn:Squarefree n):
    ∑d∈n.divisors,(-1:ℝ)^d.primeFactors.card=if n=1 then 1 else 0:=by
  have h1:∀ d:ℕ,(-1:ℝ)^d.primeFactors.card=∏_q∈d.primeFactors,(-1:ℝ):=fun d=>by
    rw [b77]
  simp_rw [h1]
  rw [sum_divisors_prod_primeFactors hn]
  by_cases a:n=1
  · subst a; simp
  · rw [if_neg a]
    have b:n.primeFactors.Nonempty:=by
      rw [Finset.nonempty_iff_ne_empty]
      intro c
      have:=b140 hn
      rw [c,Finset.prod_empty] at this
      exact a this.symm
    obtain ⟨q,hq⟩:=b
    exact Finset.prod_eq_zero hq (by norm_num)
lemma prod_primeFactors_mul_coprime {a b:ℕ} (ha:a≠0) (hb:b≠0)
    (d:a.Coprime b) (φ:ℕ→ℝ):
    ∏q∈(a*b).primeFactors,φ q=(∏q∈a.primeFactors,φ q)*(∏q∈b.primeFactors,φ q):=by
  rw [b149 ha hb]
  refine Finset.prod_union ?_
  rw [b73]
  intro q hqa hqb
  have e:=b103 hqa
  have c:q∣a.gcd b:=Nat.dvd_gcd (b116 hqa) (b116 hqb)
  rw [d.gcd_eq_one] at c
  exact e.ne_one (Nat.dvd_one.mp c)
lemma primeFactors_lcm {a b:ℕ} (ha:a≠0) (hb:b≠0):
    (a.lcm b).primeFactors=a.primeFactors∪b.primeFactors:=by
  ext p
  simp only [b115,mem_union,Nat.lcm_ne_zero ha hb,ha,hb,ne_eq,not_false_eq_true,
    and_true]
  constructor
  · rintro ⟨hp,c⟩
    have d:p∣a*b:=c.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
    rcases hp.dvd_mul.mp d with h | h
    · exact Or.inl ⟨hp,h⟩
    · exact Or.inr ⟨hp,h⟩
  · rintro (⟨hp,h⟩ | ⟨hp,h⟩)
    · exact ⟨hp,h.trans (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp,h.trans (Nat.dvd_lcm_right a b)⟩
lemma primeFactors_gcd {a b:ℕ} (ha:a≠0) (hb:b≠0):
    (a.gcd b).primeFactors=a.primeFactors∩b.primeFactors:=by
  ext p
  simp only [b115,mem_inter,Nat.gcd_ne_zero_left ha,ha,hb,ne_eq,not_false_eq_true,
    and_true,Nat.dvd_gcd_iff]
  tauto
noncomputable def fS (d:ℕ):ℝ:=∏l∈d.primeFactors,((2*(l:ℝ) - 1)/((l:ℝ)^2))
noncomputable def gS (d:ℕ):ℝ:=∏l∈d.primeFactors,((2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2))
noncomputable def hS (d:ℕ):ℝ:=∏l∈d.primeFactors,((((l:ℝ) - 1)^2)/(2*(l:ℝ) - 1))
noncomputable def muS (d:ℕ):ℝ:=(-1:ℝ)^d.primeFactors.card
lemma fS_pos {L:Finset ℕ} (a:∀ l∈L,3≤l) {d:ℕ} (b:d.primeFactors⊆L):
    0<fS d:=by
  unfold fS
  refine b61 fun l hl=>?_
  have c:(3:ℝ)≤l:=by exact_mod_cast a l (b hl)
  have:(0:ℝ)<2*(l:ℝ) - 1:=by linarith
  positivity
lemma gS_pos {L:Finset ℕ} (a:∀ l∈L,3≤l) {d:ℕ} (b:d.primeFactors⊆L):
    0<gS d:=by
  unfold gS
  refine b61 fun l hl=>?_
  have c:(3:ℝ)≤l:=by exact_mod_cast a l (b hl)
  have h1:(0:ℝ)<2*(l:ℝ) - 1:=by linarith
  have h2:(0:ℝ)<(l:ℝ) - 1:=by linarith
  positivity
lemma hS_mul_gS {L:Finset ℕ} (a:∀ l∈L,3≤l) {d:ℕ} (b:d.primeFactors⊆L):
    hS d*gS d=1:=by
  unfold hS gS
  rw [←b86]
  refine Finset.prod_eq_one fun l hl=>?_
  have c:(3:ℝ)≤l:=by exact_mod_cast a l (b hl)
  have h1:(2*(l:ℝ) - 1)≠0:=by linarith
  have h2:((l:ℝ) - 1)≠0:=by linarith
  rw [div_mul_div_comm,mul_comm (((l:ℝ) - 1)^2),div_self (mul_ne_zero h1 (pow_ne_zero 2 h2))]
lemma sum_divisors_hS {L:Finset ℕ} (a:∀ l∈L,3≤l) {d:ℕ}
    (b:Squarefree d) (c:d.primeFactors⊆L):
    ∑e∈d.divisors,hS e=(fS d)⁻¹:=by
  unfold hS fS
  rw [sum_divisors_prod_primeFactors b,←Finset.prod_inv_distrib]
  refine b65 rfl fun l hl=>?_
  have f:(3:ℝ)≤l:=by exact_mod_cast a l (c hl)
  have h1:(2*(l:ℝ) - 1)≠0:=by linarith
  rw [inv_div,one_add_div h1]
  congr 1; ring
lemma sum_divisors_gS {L:Finset ℕ} (b:∀ l∈L,3≤l) {d:ℕ}
    (c:Squarefree d) (e:d.primeFactors⊆L):
    ∑a∈d.divisors,gS a=(fS d)⁻¹*gS d:=by
  unfold gS fS
  rw [sum_divisors_prod_primeFactors c,←Finset.prod_inv_distrib,←b86]
  refine b65 rfl fun l hl=>?_
  have f:(3:ℝ)≤l:=by exact_mod_cast b l (e hl)
  have h1:(2*(l:ℝ) - 1)≠0:=by linarith
  have h2:((l:ℝ) - 1)≠0:=by linarith
  have h3:(l:ℝ)≠0:=by linarith
  field_simp
  ring
lemma fS_lcm {L:Finset ℕ} (c:∀ l∈L,3≤l) {a b:ℕ}
    (ha:a≠0) (hb:b≠0) (d:a.primeFactors⊆L) (_hbL:b.primeFactors⊆L):
    fS (a.lcm b)=fS a*fS b*(fS (a.gcd b))⁻¹:=by
  have e:(a.gcd b).primeFactors⊆L:=by
    rw [primeFactors_gcd ha hb]; exact Finset.inter_subset_left.trans d
  have f:0<fS (a.gcd b):=fS_pos c e
  have g:fS (a.lcm b)*fS (a.gcd b)=fS a*fS b:=by
    unfold fS
    rw [primeFactors_lcm ha hb,primeFactors_gcd ha hb]
    exact Finset.prod_union_inter
  field_simp [f.ne']
  linarith
lemma selberg_diag_and_lam {L:Finset ℕ} (g:∀ l∈L,3≤l) {D:ℕ} (hD:1≤D):
    let U:=(Icc 1 D).filter (fun d=>Squarefree d∧d.primeFactors⊆L)
    let SD:ℝ:=∑e∈U,gS e
    let lam:ℕ→ℝ:=fun d=>(muS d/(fS d*SD))*∑e∈U.filter (fun e=>d∣e),gS e
    0<SD∧lam 1=1∧
    (∀ d∈U,|lam d|≤1)∧
    (∑d₁∈U,∑d₂∈U,lam d₁*lam d₂*fS (d₁.lcm d₂)=SD⁻¹):=by
  intro U SD lam
  have zt:1∈U:=by
    simp only [U,mem_filter,mem_Icc]
    exact ⟨⟨le_rfl,hD⟩,squarefree_one,by simp⟩
  have S:∀ e∈U,0<gS e:=fun e he=>gS_pos g (mem_filter.mp he).2.2
  have j:0<SD:=by
    have h1:gS 1≤SD:=Finset.single_le_sum (fun e he=>(S e he).le) zt
    have zh:gS 1=1:=by simp [gS]
    linarith
  have zu:lam 1=1:=by
    dsimp only [lam]
    have zv:U.filter (fun e=>1∣e)=U:=by ext e; simp
    rw [zv]
    have zw:muS 1=1:=by simp [muS]
    have zx:fS 1=1:=by simp [fS]
    rw [zw,zx,one_mul]
    change (1/SD)*SD=1
    field_simp [j.ne']
  have zy:∀ d∈U,|lam d|≤1:=by
    intro d hd
    obtain ⟨zi,T,n⟩:=mem_filter.mp hd
    have c:0<d:=(mem_Icc.mp zi).1
    have u21:d≤D:=(mem_Icc.mp zi).2
    have F:0<fS d:=fS_pos g n
    have zz:0≤∑e∈U.filter (fun e=>d∣e),gS e:=
      b76 fun e he=>(S e (mem_filter.mp he).1).le
    have zA:|muS d|=1:=by
      unfold muS; rw [abs_pow,abs_neg,abs_one,one_pow]
    have zB:|lam d|=(∑e∈U.filter (fun e=>d∣e),gS e)/(fS d*SD):=by
      dsimp only [lam]
      rw [abs_mul,abs_div,zA,abs_of_pos (mul_pos F j),abs_of_nonneg zz]
      ring
    rw [zB,div_le_one (mul_pos F j)]
    set Ud:=U.filter (fun m=>m≤D/d∧m.Coprime d)
    have zC:∑e∈U.filter (fun e=>d∣e),gS e=gS d*∑m∈Ud,gS m:=by
      rw [b53]
      symm
      refine b66 (fun m _=>d*m) ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨u,V,W⟩:=mem_filter.mp hm
        obtain ⟨Y,o,v⟩:=mem_filter.mp u
        have b:0< m:=(mem_Icc.mp Y).1
        rw [mem_filter,mem_filter,mem_Icc]
        refine ⟨⟨⟨b104 c b,?_⟩,
          (b148 W.symm).mpr ⟨T,o⟩,?_⟩,dvd_mul_right d m⟩
        · calc d*m≤d*(D/d):=Nat.mul_le_mul_left d V
            _≤D:=Nat.mul_div_le D d
        · rw [b149 c.ne' b.ne']
          exact b98 n v
      · intro m₁ _ m₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left c hEq
      · intro e he
        obtain ⟨zD,zE⟩:=mem_filter.mp he
        obtain ⟨za,w,zj⟩:=mem_filter.mp zD
        have zk:e≤D:=(mem_Icc.mp za).2
        set m:=e/d
        have G:d*m=e:=b119 zE
        have o:Squarefree m:=w.squarefree_of_dvd (by rw [←G]; exact dvd_mul_left m d)
        have b:0< m:=b107 o.ne_zero
        have zF:m≤D:=(Nat.div_le_self e d).trans zk
        have zG:m≤D/d:=Nat.div_le_div_right zk
        have v:m.primeFactors⊆L:=
          (b139 (by rw [←G]; exact dvd_mul_left m d) w.ne_zero).trans zj
        have zb:m.Coprime d:=by
          rw [←G] at w; exact ((Nat.squarefree_mul_iff.mp w).1).symm
        exact ⟨m,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨b,zF⟩,
          o,v⟩,zG,zb⟩,G⟩
      · intro m hm
        obtain ⟨u,_,W⟩:=mem_filter.mp hm
        have b:0< m:=(mem_Icc.mp (mem_filter.mp u).1).1
        exact (prod_primeFactors_mul_coprime c.ne' b.ne' W.symm _).symm
    have zl:(∑a∈d.divisors,gS a)*(∑m∈Ud,gS m)≤SD:=by
      rw [Finset.sum_mul_sum,←Finset.sum_product']
      have zH:Set.InjOn (fun am:ℕ×ℕ=>am.1*am.2) ↑(d.divisors×ˢ Ud):=by
        intro ⟨a₁,m₁⟩ h₁ ⟨a₂,m₂⟩ h₂ hEq
        dsimp only at hEq
        rw [mem_coe,mem_product,b111] at h₁ h₂
        have zI:m₁.Coprime d:=(mem_filter.mp h₁.2).2.2
        have zJ:m₂.Coprime d:=(mem_filter.mp h₂.2).2.2
        have zK:0<a₁:=b127 h₁.1.1 c
        have zL:a₁=a₂:=by
          have zh:(a₁*m₁).gcd d=a₁:=by
            rw [zI.gcd_mul_right_cancel a₁,Nat.gcd_eq_left h₁.1.1]
          have zM:(a₂*m₂).gcd d=a₂:=by
            rw [zJ.gcd_mul_right_cancel a₂,Nat.gcd_eq_left h₂.1.1]
          rw [←zh,hEq,zM]
        subst zL
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left zK hEq)
      have zN:(d.divisors×ˢ Ud).image (fun am:ℕ×ℕ=>am.1*am.2)⊆U:=by
        intro x hx
        obtain ⟨⟨a,m⟩,f,rfl⟩:=mem_image.mp hx
        rw [mem_product,b111] at f
        obtain ⟨⟨y,_⟩,zO⟩:=f
        obtain ⟨u,V,zb⟩:=mem_filter.mp zO
        obtain ⟨Y,o,v⟩:=mem_filter.mp u
        have zP:Squarefree a:=T.squarefree_of_dvd y
        have H:0<a:=b127 y c
        have zQ:a≤d:=b109 c y
        have zR:a.primeFactors⊆L:=(b139 y c.ne').trans n
        have zc:a.Coprime m:=zb.symm.coprime_dvd_left y
        have b:0< m:=(mem_Icc.mp Y).1
        rw [mem_filter,mem_Icc]
        refine ⟨⟨b104 H b,?_⟩,
          (b148 zc).mpr ⟨zP,o⟩,?_⟩
        · calc a*m≤d*(D/d):=b146 zQ V
            _≤D:=Nat.mul_div_le D d
        · rw [b149 H.ne' b.ne']
          exact b98 zR v
      have zS:∑am∈d.divisors×ˢ Ud,gS am.1*gS am.2=
          ∑x∈(d.divisors×ˢ Ud).image (fun am:ℕ×ℕ=>am.1*am.2),gS x:=by
        rw [b85 zH]
        refine sum_congr rfl fun ⟨a,m⟩ f=>?_
        rw [mem_product,b111] at f
        have H:0<a:=b127 f.1.1 c
        have b:0< m:=(mem_Icc.mp (mem_filter.mp (mem_filter.mp f.2).1).1).1
        have zc:a.Coprime m:=(mem_filter.mp f.2).2.2.symm.coprime_dvd_left f.1.1
        exact (prod_primeFactors_mul_coprime H.ne' b.ne' zc _).symm
      rw [zS]
      exact b57 zN fun x hx _=>(S x hx).le
    rw [sum_divisors_gS g T n] at zl
    rw [zC]
    have zm:=mul_le_mul_of_nonneg_left zl F.le
    have u22:fS d*((fS d)⁻¹*gS d*∑m∈Ud,gS m)=gS d*∑m∈Ud,gS m:=by
      field_simp [F.ne']
    linarith
  have zT:∑d₁∈U,∑d₂∈U,lam d₁*lam d₂*fS (d₁.lcm d₂)=SD⁻¹:=by
    have zU:∀ e∈U,∑d∈U.filter (fun d=>e∣d),lam d*fS d=muS e*gS e/SD:=by
      intro e he
      obtain ⟨za,w,zj⟩:=mem_filter.mp he
      have z:0<e:=(mem_Icc.mp za).1
      have zV:∀ d∈U.filter (fun d=>e∣d),
          lam d*fS d=(muS d/SD)*∑k∈U.filter (fun k=>d∣k),gS k:=by
        intro d hd
        have n:=(mem_filter.mp (mem_filter.mp hd).1).2.2
        have zW:fS d≠0:=(fS_pos g n).ne'
        dsimp only [lam]
        field_simp [zW,j.ne']
      rw [sum_congr rfl zV]
      calc ∑d∈U.filter (fun d=>e∣d),(muS d/SD)*∑k∈U.filter (fun k=>d∣k),gS k
          = ∑d∈U.filter (fun d=>e∣d),∑k∈U,if d∣k then (muS d/SD)*gS k else 0:=by
              refine sum_congr rfl fun d _=>?_
              rw [b53,←b64]
        _=∑k∈U,∑d∈U.filter (fun d=>e∣d),if d∣k then (muS d/SD)*gS k else 0:=
              b79
        _=∑k∈U,(if k=e then muS e*gS e/SD else 0):=by
              refine sum_congr rfl fun k hk=>?_
              obtain ⟨zn,A,zX⟩:=mem_filter.mp hk
              have zY:0<k:=(mem_Icc.mp zn).1
              have zZ:k≤D:=(mem_Icc.mp zn).2
              by_cases zd:e∣k
              · set q:=k/e
                have t:e*q=k:=b119 zd
                have zo:Squarefree q:=A.squarefree_of_dvd (by rw [←t]; exact dvd_mul_left q e)
                have ze:0<q:=b107 zo.ne_zero
                have u0:e.Coprime q:=by
                  rw [←t] at A; exact (Nat.squarefree_mul_iff.mp A).1
                have u1:(∑d∈U.filter (fun d=>e∣d),
                    if d∣k then (muS d/SD)*gS k else 0)=
                    (muS e*gS k/SD)*∑r∈q.divisors,muS r:=by
                  rw [←b64,b53]
                  symm
                  refine b66 (fun r _=>e*r) ?_ ?_ ?_ ?_
                  · intro r hr
                    obtain ⟨B,_⟩:=b111.mp hr
                    have zf:0< r:=b127 B ze
                    have J:e*r∣k:=by rw [←t]; exact mul_dvd_mul_left e B
                    have u2:Squarefree (e*r):=A.squarefree_of_dvd J
                    have u3:(e*r).primeFactors⊆L:=
                      (b139 J A.ne_zero).trans zX
                    have u4:e*r≤D:=(b109 zY J).trans zZ
                    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
                      ⟨mem_Icc.mpr ⟨b104 z zf,u4⟩,u2,u3⟩,
                      dvd_mul_right e r⟩,J⟩
                  · intro r₁ _ r₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left z hEq
                  · intro d hd
                    obtain ⟨u5,zp⟩:=mem_filter.mp hd
                    obtain ⟨_,M⟩:=mem_filter.mp u5
                    refine ⟨d/e,b111.mpr ⟨?_,ze.ne'⟩,b119 M⟩
                    have zm:e*(d/e)∣e*q:=by rwa [b119 M,t]
                    exact (Nat.mul_dvd_mul_iff_left z).mp zm
                  · intro r hr
                    obtain ⟨B,_⟩:=b111.mp hr
                    have zf:0< r:=b127 B ze
                    have u6:e.Coprime r:=u0.coprime_dvd_right B
                    have u7:muS (e*r)=muS e*muS r:=by
                      unfold muS
                      have h1:(e*r).primeFactors=e.primeFactors∪r.primeFactors:=
                        b149 z.ne' zf.ne'
                      have u8:Disjoint e.primeFactors r.primeFactors:=by
                        rw [b73]
                        intro p hpe hpr
                        have u9:=b103 hpe
                        have:p∣e.gcd r:=Nat.dvd_gcd (b116 hpe) (b116 hpr)
                        rw [u6.gcd_eq_one] at this
                        exact u9.ne_one (Nat.dvd_one.mp this)
                      rw [h1,Finset.card_union_of_disjoint u8,pow_add]
                    rw [u7]; ring
                rw [u1]
                have zq:=sum_divisors_mobius zo
                change ∑r∈q.divisors,muS r=if q=1 then 1 else 0 at zq
                rw [zq]
                by_cases E:k=e
                · subst E
                  have zg:q=1:=Nat.div_self z
                  rw [if_pos rfl,if_pos zg,mul_one]
                · have u10:q≠1:=by
                    intro zg; rw [zg,mul_one] at t; exact E t.symm
                  rw [if_neg E,if_neg u10,mul_zero]
              · have E:k≠e:=fun h=>zd (h ▸ dvd_rfl)
                rw [if_neg E]
                refine b91 fun d hd=>?_
                have M:e∣d:=(mem_filter.mp hd).2
                rw [if_neg fun zp=>zd (M.trans zp)]
        _=muS e*gS e/SD:=by simp [he]
    calc ∑d₁∈U,∑d₂∈U,lam d₁*lam d₂*fS (d₁.lcm d₂)
        = ∑d₁∈U,∑d₂∈U,lam d₁*lam d₂*(fS d₁*fS d₂*∑e∈(d₁.gcd d₂).divisors,hS e):=by
            refine sum_congr rfl fun d₁ hd₁=>sum_congr rfl fun d₂ hd₂=>?_
            have i:=(mem_filter.mp hd₁).2.1
            have P:=(mem_filter.mp hd₁).2.2
            have u11:=(mem_filter.mp hd₂).2.1
            have u12:=(mem_filter.mp hd₂).2.2
            have u13:Squarefree (d₁.gcd d₂):=i.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
            have u14:(d₁.gcd d₂).primeFactors⊆L:=
              (b139 (Nat.gcd_dvd_left d₁ d₂) i.ne_zero).trans P
            rw [fS_lcm g i.ne_zero u11.ne_zero P u12,sum_divisors_hS g u13 u14]
      _=∑d₁∈U,∑d₂∈U,∑e∈U,
            if e∣d₁∧e∣d₂ then hS e*(lam d₁*fS d₁)*(lam d₂*fS d₂) else 0:=by
            refine sum_congr rfl fun d₁ hd₁=>sum_congr rfl fun d₂ hd₂=>?_
            obtain ⟨zr,i,P⟩:=mem_filter.mp hd₁
            have zs:0<d₁:=(mem_Icc.mp zr).1
            have u15:d₁≤D:=(mem_Icc.mp zr).2
            rw [b53,b53,←b64]
            have u16:U.filter (fun e=>e∣d₁∧e∣d₂)=(d₁.gcd d₂).divisors:=by
              ext e
              rw [mem_filter,b111,Nat.dvd_gcd_iff]
              constructor
              · rintro ⟨_,h1,h2⟩; exact ⟨⟨h1,h2⟩,Nat.gcd_ne_zero_left i.ne_zero⟩
              · rintro ⟨⟨h1,h2⟩,_⟩
                refine ⟨mem_filter.mpr ⟨mem_Icc.mpr
                  ⟨b127 h1 zs,(b109 zs h1).trans u15⟩,
                  i.squarefree_of_dvd h1,
                  (b139 h1 i.ne_zero).trans P⟩,h1,h2⟩
            rw [u16]
            refine sum_congr rfl fun e _=>by ring
      _=∑e∈U,hS e*(∑d∈U.filter (fun d=>e∣d),lam d*fS d)^2:=by
            trans ∑d₁∈U,∑e∈U,∑d₂∈U,
                if e∣d₁∧e∣d₂ then hS e*(lam d₁*fS d₁)*(lam d₂*fS d₂) else 0
            · refine sum_congr rfl fun d₁ _=>b79
            · rw [b79]
              refine sum_congr rfl fun e _=>?_
              have hsq:hS e*(∑d∈U.filter (fun d=>e∣d),lam d*fS d)^2=
                  ∑d₁∈U.filter (fun d=>e∣d),∑d₂∈U.filter (fun d=>e∣d),
                    hS e*(lam d₁*fS d₁)*(lam d₂*fS d₂):=by
                rw [sq,b87,b53]
                refine sum_congr rfl fun d₁ _=>?_
                rw [b53,b53]
                refine sum_congr rfl fun d₂ _=>by ring
              rw [hsq]
              conv_rhs=>rw [b64]
              refine sum_congr rfl fun d₁ _=>?_
              by_cases h1:e∣d₁
              · rw [if_pos h1]
                conv_rhs=>rw [b64]
                refine sum_congr rfl fun d₂ _=>?_
                by_cases h2:e∣d₂<;>simp [h1,h2]
              · rw [if_neg h1]
                exact b91 fun d₂ _=>by simp [h1]
      _=∑e∈U,gS e/SD^2:=by
            refine sum_congr rfl fun e he=>?_
            rw [zU e he]
            have u18:muS e^2=1:=by
              unfold muS; rw [←pow_mul,mul_comm,pow_mul,neg_one_sq,one_pow]
            have hhg:=hS_mul_gS g (mem_filter.mp he).2.2
            have u20:hS e*(muS e*gS e/SD)^2=
                (hS e*gS e)*(muS e^2)*gS e/SD^2:=by ring
            rw [u20,hhg,u18,one_mul,one_mul]
      _=SD⁻¹:=by
            rw [←Finset.sum_div]
            change SD/SD^2=SD⁻¹
            field_simp [j.ne']
  exact ⟨j,zu,zy,zT⟩
lemma selberg_SD_chernoff_lower {L:Finset ℕ}
    (hL:∀ l∈L,l.Prime∧3≤l) {z0 M D:ℕ} (g:1≤z0)
    (i:∀ l∈L,l≤z0) (j:z0^M≤D):
    let U:=(Icc 1 D).filter (fun d=>Squarefree d∧d.primeFactors⊆L)
    (∏l∈L,(1+(2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2))) -
      ((1:ℝ)/2)^M*(∏l∈L,(1+2*((2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2))))≤
      ∑e∈U,gS e:=by
  intro U
  let φ:ℕ→ℝ:=fun l=>(2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2)
  have f:∀ l∈L,0≤φ l:=by
    intro l hl
    have v:(3:ℝ)≤l:=by exact_mod_cast (hL l hl).2
    dsimp only [φ]
    have:(0:ℝ)<2*(l:ℝ) - 1:=by linarith
    positivity
  have h1:∏l∈L,(1+φ l)=
      (∑T∈L.powerset.filter (fun T=>T.card≤M),∏l∈T,φ l)+
      (∑T∈L.powerset.filter (fun T=>M<T.card),∏l∈T,φ l):=by
    rw [b97]
    have h:=b96 L.powerset (fun T=>T.card≤M) (fun T=>∏l∈T,φ l)
    have k:L.powerset.filter (fun T=>¬ T.card≤M)=L.powerset.filter (fun T=>M<T.card):=by
      ext T; simp only [mem_filter,not_le]
    rw [k] at h
    exact h.symm
  have w:∑T∈L.powerset.filter (fun T=>M<T.card),∏l∈T,φ l≤
      ((1:ℝ)/2)^M*∏l∈L,(1+2*φ l):=by
    rw [b97,b53]
    calc ∑T∈L.powerset.filter (fun T=>M<T.card),∏l∈T,φ l
        ≤ ∑T∈L.powerset.filter (fun T=>M<T.card),
            ((1:ℝ)/2)^M*∏l∈T,(2*φ l):=by
          refine sum_le_sum fun T hT=>?_
          rw [b86,b77]
          have b:M<T.card:=(mem_filter.mp hT).2
          have m:(1:ℝ)≤((1:ℝ)/2)^M*(2:ℝ)^T.card:=by
            have h1:((1:ℝ)/2)^M*(2:ℝ)^M=1:=by
              rw [←mul_pow]; norm_num
            have h2:(2:ℝ)^M≤(2:ℝ)^T.card:=
              pow_le_pow_right₀ (by norm_num) b.le
            have h3:((1:ℝ)/2)^M*(2:ℝ)^M≤((1:ℝ)/2)^M*(2:ℝ)^T.card:=
              mul_le_mul_of_nonneg_left h2 (by positivity)
            linarith
          have n:0≤∏l∈T,φ l:=
            b88 fun l hl=>f l (mem_powerset.mp (mem_filter.mp hT).1 hl)
          have:=mul_le_mul_of_nonneg_right m n
          linarith [one_mul (∏l∈T,φ l)]
      _≤∑T∈L.powerset,((1:ℝ)/2)^M*∏l∈T,(2*φ l):=by
          refine b57 (b56 _ _) ?_
          intro T hT _
          exact mul_nonneg (by positivity)
            (b88 fun l hl=>mul_nonneg (by norm_num) (f l (mem_powerset.mp hT hl)))
  have x:∑T∈L.powerset.filter (fun T=>T.card≤M),∏l∈T,φ l≤∑e∈U,gS e:=by
    have o:Set.InjOn (fun T:Finset ℕ=>∏l∈T,l) ↑(L.powerset.filter (fun T=>T.card≤M)):=by
      intro T₁ h₁ T₂ h₂ hEq
      dsimp only at hEq
      have h1:∀ l∈T₁,l.Prime:=fun l hl=>(hL l (mem_powerset.mp (mem_filter.mp h₁).1 hl)).1
      have h2:∀ l∈T₂,l.Prime:=fun l hl=>(hL l (mem_powerset.mp (mem_filter.mp h₂).1 hl)).1
      ext l
      by_cases hl:l.Prime
      · rw [←prime_dvd_prod_primes_iff h1 hl,←prime_dvd_prod_primes_iff h2 hl,hEq]
      · constructor<;>intro hm
        · exact absurd (h1 l hm) hl
        · exact absurd (h2 l hm) hl
    have p:(L.powerset.filter (fun T=>T.card≤M)).image (fun T=>∏l∈T,l)⊆U:=by
      intro e he
      obtain ⟨T,hT,rfl⟩:=mem_image.mp he
      have c:T⊆L:=mem_powerset.mp (mem_filter.mp hT).1
      have b:T.card≤M:=(mem_filter.mp hT).2
      have a:∀ l∈T,l.Prime:=fun l hl=>(hL l (c hl)).1
      have q:1≤∏l∈T,l:=Finset.one_le_prod' fun l hl=>(a l hl).pos
      have t:∏l∈T,l≤D:=by
        have h1:∏l∈T,l≤∏_l∈T,z0:=Finset.prod_le_prod' fun l hl=>i l (c hl)
        rw [b77] at h1
        exact h1.trans ((Nat.pow_le_pow_right g b).trans j)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨q,t⟩,squarefree_prod_primes T a,
        by rw [primeFactors_prod_primes T a]; exact c⟩
    have u:∑T∈L.powerset.filter (fun T=>T.card≤M),∏l∈T,φ l=
        ∑e∈(L.powerset.filter (fun T=>T.card≤M)).image (fun T=>∏l∈T,l),gS e:=by
      rw [b85 o]
      refine sum_congr rfl fun T hT=>?_
      have a:∀ l∈T,l.Prime:=fun l hl=>(hL l (mem_powerset.mp (mem_filter.mp hT).1 hl)).1
      unfold gS
      rw [primeFactors_prod_primes T a]
    rw [u]
    exact b57 p fun e he _=>
      (gS_pos (fun l hl=>(hL l hl).2) (mem_filter.mp he).2.2).le
  linarith
end BG5
open scoped Classical
namespace BG7
open Real Finset Set MeasureTheory
private abbrev E2:=EuclideanSpace ℝ (Fin 2)
private def det2 (u v:E2):ℝ:=u 0*v 1 - u 1*v 0
private lemma det2_sq_add_inner_sq (u v:E2):
    det2 u v^2+(u 0*v 0+u 1*v 1)^2=‖u‖^2*‖v‖^2:=by
  have hu:‖u‖^2=u 0^2+u 1^2:=by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hv:‖v‖^2=v 0^2+v 1^2:=by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  rw [hu,hv,det2]; ring
private lemma abs_det2_le (u v:E2):|det2 u v|≤‖u‖*‖v‖:=by
  have h:=det2_sq_add_inner_sq u v
  have a:det2 u v^2≤(‖u‖*‖v‖)^2:=by nlinarith [sq_nonneg (u 0*v 0+u 1*v 1)]
  rw [←b41]
  calc b2 (det2 u v^2)≤b2 ((‖u‖*‖v‖)^2):=b15 a
    _=‖u‖*‖v‖:=b30 (mul_nonneg (norm_nonneg u) (norm_nonneg v))
private lemma det2_linear_comb (v₁ v₂:E2) (a₁ b₁ a₂ b₂:ℝ):
    det2 (a₁ • v₁+b₁ • v₂) (a₂ • v₁+b₂ • v₂)=(a₁*b₂ - b₁*a₂)*det2 v₁ v₂:=by
  simp only [det2,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
private def basisLin (v₁ v₂:E2):E2→ₗ[ℝ] E2:=
  let e:=(WithLp.linearEquiv 2 ℝ (Fin 2→ℝ)).symm
  e.toLinearMap.comp ((Matrix.toLin' (Matrix.of ![![v₁ 0,v₂ 0],![v₁ 1,v₂ 1]])).comp e.symm.toLinearMap)
private lemma basisLin_apply (v₁ v₂ x:E2):
    basisLin v₁ v₂ x=x 0 • v₁+x 1 • v₂:=by
  ext i
  fin_cases i
  · change Matrix.mulVec (Matrix.of ![![v₁ 0,v₂ 0],![v₁ 1,v₂ 1]]) (WithLp.ofLp x) 0=
        x 0*v₁ 0+x 1*v₂ 0
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]; ring
  · change Matrix.mulVec (Matrix.of ![![v₁ 0,v₂ 0],![v₁ 1,v₂ 1]]) (WithLp.ofLp x) 1=
        x 0*v₁ 1+x 1*v₂ 1
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]; ring
private lemma det_basisLin (v₁ v₂:E2):LinearMap.det (basisLin v₁ v₂)=det2 v₁ v₂:=by
  unfold basisLin
  dsimp only
  rw [LinearMap.det_conj,LinearMap.det_toLin',Matrix.det_fin_two]
  simp [det2]; ring
private def unitBox:Set E2:={x:E2 | x 0∈Ico (0:ℝ) 1∧x 1∈Ico (0:ℝ) 1}
private lemma measurableSet_unitBox:MeasurableSet unitBox:=by
  let e:=(WithLp.linearEquiv 2 ℝ (Fin 2→ℝ)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have a:unitBox=e ⁻¹' (Set.univ.pi fun _:Fin 2=>Ico (0:ℝ) 1):=by
    ext x
    simp only [unitBox,Set.mem_preimage,Set.mem_univ_pi,Fin.forall_fin_two]
    rfl
  rw [a]
  exact e.measurable (MeasurableSet.univ_pi fun _=>measurableSet_Ico)
private lemma volume_unitBox:volume unitBox=1:=by
  have b:=PiLp.volume_preserving_toLp (ι:=Fin 2)
  have c:WithLp.toLp 2 ⁻¹' unitBox=Set.univ.pi fun _:Fin 2=>Ico (0:ℝ) 1:=by
    ext x
    simp only [unitBox,Set.mem_preimage,Set.mem_univ_pi,Fin.forall_fin_two]
    rfl
  have a:=b.measure_preimage measurableSet_unitBox.nullMeasurableSet
  rw [c,MeasureTheory.volume_pi,Measure.pi_pi] at a
  simpa [Real.volume_Ico] using a.symm
private lemma volume_basisLin_unitBox (v₁ v₂:E2):
    volume (basisLin v₁ v₂ '' unitBox)=ENNReal.ofReal |det2 v₁ v₂|:=by
  rw [Measure.addHaar_image_linearMap,det_basisLin,volume_unitBox,mul_one]
private lemma basisLin_injective {v₁ v₂:E2} (b:det2 v₁ v₂≠0):
    Function.Injective (basisLin v₁ v₂):=by
  intro x y c
  have a:basisLin v₁ v₂ (x - y)=0:=by rw [map_sub,c,sub_self]
  rw [basisLin_apply] at a
  have h0:(x - y) 0*v₁ 0+(x - y) 1*v₂ 0=0:=by
    have:=congrArg (fun z:E2=>z 0) a
    simpa [PiLp.add_apply,PiLp.smul_apply] using this
  have h1:(x - y) 0*v₁ 1+(x - y) 1*v₂ 1=0:=by
    have:=congrArg (fun z:E2=>z 1) a
    simpa [PiLp.add_apply,PiLp.smul_apply] using this
  have d:(x - y) 0=0:=by
    have:det2 v₁ v₂*(x - y) 0=0:=by unfold det2; linear_combination v₂ 1*h0 - v₂ 0*h1
    exact (mul_eq_zero.mp this).resolve_left b
  have e:(x - y) 1=0:=by
    have:det2 v₁ v₂*(x - y) 1=0:=by unfold det2; linear_combination -v₁ 1*h0+v₁ 0*h1
    exact (mul_eq_zero.mp this).resolve_left b
  ext i
  fin_cases i
  · exact sub_eq_zero.mp d
  · exact sub_eq_zero.mp e
private lemma basisLin_surjective {v₁ v₂:E2} (c:det2 v₁ v₂≠0):
    Function.Surjective (basisLin v₁ v₂):=by
  intro z
  let x:E2:=WithLp.toLp 2 ![(z 0*v₂ 1 - z 1*v₂ 0)/det2 v₁ v₂,
                                 (v₁ 0*z 1 - v₁ 1*z 0)/det2 v₁ v₂]
  refine ⟨x,?_⟩
  rw [basisLin_apply]
  ext i
  fin_cases i
  · change x 0*v₁ 0+x 1*v₂ 0=z 0
    have a:x 0=(z 0*v₂ 1 - z 1*v₂ 0)/det2 v₁ v₂:=rfl
    have b:x 1=(v₁ 0*z 1 - v₁ 1*z 0)/det2 v₁ v₂:=rfl
    rw [a,b]
    have h:det2 v₁ v₂≠0:=c
    unfold det2 at h⊢
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff h]; ring
  · change x 0*v₁ 1+x 1*v₂ 1=z 1
    have a:x 0=(z 0*v₂ 1 - z 1*v₂ 0)/det2 v₁ v₂:=rfl
    have b:x 1=(v₁ 0*z 1 - v₁ 1*z 0)/det2 v₁ v₂:=rfl
    rw [a,b]
    have h:det2 v₁ v₂≠0:=c
    unfold det2 at h⊢
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,div_eq_iff h]; ring
private lemma exists_lagrange_reduced_basis {W₁ W₂:E2} (c:0<det2 W₁ W₂)
    {lam0:ℝ} (x:∀ a b:ℤ,(a,b)≠(0,0)→lam0≤‖(a:ℝ) • W₁+(b:ℝ) • W₂‖^2):
    ∃ (a₁ b₁ a₂ b₂:ℤ),
      a₁*b₂ - b₁*a₂=1∧
      let v₁:E2:=(a₁:ℝ) • W₁+(b₁:ℝ) • W₂
      let v₂:E2:=(a₂:ℝ) • W₁+(b₂:ℝ) • W₂
      det2 v₁ v₂=det2 W₁ W₂∧
      lam0≤‖v₁‖^2∧
      ‖v₁‖≤‖v₂‖∧
      |v₁ 0*v₂ 0+v₁ 1*v₂ 1|≤(1/2:ℝ)*‖v₁‖^2:=by
  have zk:0<‖W₁‖:=by
    by_contra h0
    have y:W₁=0:=norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
    rw [y] at c; simp [det2] at c
  have zl:0<‖W₂‖:=by
    by_contra h0
    have A:W₂=0:=norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
    rw [A] at c; simp [det2] at c
  set B:ℤ:=⌈‖W₁‖*(‖W₁‖+‖W₂‖)/det2 W₁ W₂⌉+1
  have zm:1≤B:=by
    have:(0:ℝ)≤‖W₁‖*(‖W₁‖+‖W₂‖)/det2 W₁ W₂:=by positivity
    have h1:(0:ℤ)≤⌈‖W₁‖*(‖W₁‖+‖W₂‖)/det2 W₁ W₂⌉:=Int.ceil_nonneg this
    omega
  set cand:Finset (ℤ×ℤ):=
    (b50 (-B) B×ˢ b50 (-B) B).filter fun ab=>
      ab≠(0,0)∧‖(ab.1:ℝ) • W₁+(ab.2:ℝ) • W₂‖≤‖W₁‖
  have E:(1,0)∈cand:=by
    simp only [cand,mem_filter,b58,b51]
    refine ⟨⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩,by decide,?_⟩
    simp
  have F:cand.Nonempty:=⟨(1,0),E⟩
  obtain ⟨⟨a₁,b₁⟩,t,G⟩:=
    cand.exists_min_image (fun ab=>‖(ab.1:ℝ) • W₁+(ab.2:ℝ) • W₂‖) F
  have d:(a₁,b₁)≠(0,0):=(mem_filter.mp t).2.1
  have zn:‖(a₁:ℝ) • W₁+(b₁:ℝ) • W₂‖≤‖W₁‖:=(mem_filter.mp t).2.2
  have u:∀ a b:ℤ,(a,b)≠(0,0)→
      ‖(a₁:ℝ) • W₁+(b₁:ℝ) • W₂‖≤‖(a:ℝ) • W₁+(b:ℝ) • W₂‖:=by
    intro a b H
    by_cases J:‖(a:ℝ) • W₁+(b:ℝ) • W₂‖≤‖W₁‖
    · have M:(a,b)∈cand:=by
        simp only [cand,mem_filter,b58,b51]
        refine ⟨⟨?_,?_⟩,H,J⟩
        · have zo:|(a:ℝ)| *det2 W₁ W₂≤‖(a:ℝ) • W₁+(b:ℝ) • W₂‖*‖W₂‖:=by
            have j:det2 ((a:ℝ) • W₁+(b:ℝ) • W₂) W₂=(a:ℝ)*det2 W₁ W₂:=by
              have:=det2_linear_comb W₁ W₂ a b 0 1; simp at this; exact this
            have h1:=abs_det2_le ((a:ℝ) • W₁+(b:ℝ) • W₂) W₂
            rw [j,abs_mul,abs_of_pos c] at h1; exact h1
          have zp:|(a:ℝ)|≤‖W₁‖*(‖W₁‖+‖W₂‖)/det2 W₁ W₂:=by
            rw [le_div_iff₀ c]; nlinarith [norm_nonneg W₁,norm_nonneg W₂]
          have k:|(a:ℝ)|≤(B:ℝ):=by
            have h1:=b177 (‖W₁‖*(‖W₁‖+‖W₂‖)/det2 W₁ W₂)
            have h2:(⌈‖W₁‖*(‖W₁‖+‖W₂‖)/det2 W₁ W₂⌉:ℝ)+1=(B:ℝ):=by simp [B]
            linarith
          have l:-B≤a∧a≤B:=by
            have h1:=abs_le.mp k
            exact ⟨by exact_mod_cast h1.1,by exact_mod_cast h1.2⟩
          exact l
        · have zq:|(b:ℝ)| *det2 W₁ W₂≤‖W₁‖*‖(a:ℝ) • W₁+(b:ℝ) • W₂‖:=by
            have j:det2 W₁ ((a:ℝ) • W₁+(b:ℝ) • W₂)=(b:ℝ)*det2 W₁ W₂:=by
              have:=det2_linear_comb W₁ W₂ 1 0 a b; simp at this; exact this
            have h1:=abs_det2_le W₁ ((a:ℝ) • W₁+(b:ℝ) • W₂)
            rw [j,abs_mul,abs_of_pos c] at h1; exact h1
          have zr:|(b:ℝ)|≤‖W₁‖*(‖W₁‖+‖W₂‖)/det2 W₁ W₂:=by
            rw [le_div_iff₀ c]; nlinarith [norm_nonneg W₁,norm_nonneg W₂]
          have k:|(b:ℝ)|≤(B:ℝ):=by
            have h1:=b177 (‖W₁‖*(‖W₁‖+‖W₂‖)/det2 W₁ W₂)
            have h2:(⌈‖W₁‖*(‖W₁‖+‖W₂‖)/det2 W₁ W₂⌉:ℝ)+1=(B:ℝ):=by simp [B]
            linarith
          have l:-B≤b∧b≤B:=by
            have h1:=abs_le.mp k
            exact ⟨by exact_mod_cast h1.1,by exact_mod_cast h1.2⟩
          exact l
      exact G (a,b) M
    · linarith
  have P:b175 a₁ b₁=1:=by
    set g:ℕ:=b175 a₁ b₁
    have S:0<g:=by
      by_contra h0
      have v:g=0:=by omega
      have m:a₁=0:=Int.gcd_eq_zero_iff.mp v |>.1
      have n:b₁=0:=Int.gcd_eq_zero_iff.mp v |>.2
      exact d (Prod.ext m n)
    by_contra zs
    have T:2≤g:=by omega
    have U:(g:ℤ)∣a₁:=Int.gcd_dvd_left a₁ b₁
    have V:(g:ℤ)∣b₁:=Int.gcd_dvd_right a₁ b₁
    obtain ⟨a',o⟩:=U
    obtain ⟨b',p⟩:=V
    have W:(a',b')≠(0,0):=by
      rintro h; obtain ⟨rfl,rfl⟩:=Prod.mk.inj h
      simp at o p; exact d (Prod.ext o p)
    have e:0<‖(a₁:ℝ) • W₁+(b₁:ℝ) • W₂‖:=by
      by_contra h0
      have hz:(a₁:ℝ) • W₁+(b₁:ℝ) • W₂=0:=norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
      have Y:=basisLin_injective c.ne'
      have za:basisLin W₁ W₂ (WithLp.toLp 2 ![(a₁:ℝ),(b₁:ℝ)])=basisLin W₁ W₂ 0:=by
        rw [basisLin_apply,map_zero]; simpa using hz
      have w:=Y za
      have m:(a₁:ℝ)=0:=by
        have:=congrArg (fun z:E2=>z 0) w; simpa using this
      have n:(b₁:ℝ)=0:=by
        have:=congrArg (fun z:E2=>z 1) w; simpa using this
      exact d (Prod.ext (by exact_mod_cast m) (by exact_mod_cast n))
    have zb:(a₁:ℝ) • W₁+(b₁:ℝ) • W₂=(g:ℝ) • ((a':ℝ) • W₁+(b':ℝ) • W₂):=by
      rw [o,p]; push_cast; rw [smul_add,smul_smul,smul_smul]
    have zt:‖(a₁:ℝ) • W₁+(b₁:ℝ) • W₂‖=(g:ℝ)*‖(a':ℝ) • W₁+(b':ℝ) • W₂‖:=by
      rw [zb,norm_smul,b11,abs_of_pos (by exact_mod_cast S)]
    have zu:=u a' b' W
    have zv:(2:ℝ)≤(g:ℝ):=by exact_mod_cast T
    nlinarith
  set a₂':ℤ:= -Int.gcdB a₁ b₁
  set b₂':ℤ:=Int.gcdA a₁ b₁
  have zc:a₁*b₂' - b₁*a₂'=1:=by
    have h:=Int.gcd_eq_gcd_ab a₁ b₁
    rw [P,b121] at h
    dsimp only [a₂',b₂']; linarith
  set v₁:E2:=(a₁:ℝ) • W₁+(b₁:ℝ) • W₂
  set u₂:E2:=(a₂':ℝ) • W₁+(b₂':ℝ) • W₂
  have e:0<‖v₁‖:=by
    have f:det2 v₁ u₂=det2 W₁ W₂:=by
      dsimp only [v₁,u₂]; rw [det2_linear_comb]
      have h1:(a₁:ℝ)*(b₂':ℝ) - (b₁:ℝ)*(a₂':ℝ)=1:=by exact_mod_cast zc
      rw [h1,one_mul]
    by_contra h0
    have hz:v₁=0:=norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
    rw [hz] at f; unfold det2 at f c; simp at f; linarith only [f,c]
  set q:ℤ:=round ((v₁ 0*u₂ 0+v₁ 1*u₂ 1)/‖v₁‖^2)
  set a₂:ℤ:=a₂' - q*a₁
  set b₂:ℤ:=b₂' - q*b₁
  refine ⟨a₁,b₁,a₂,b₂,?_,?_,?_,?_,?_⟩
  · dsimp only [a₂,b₂]; linarith
  · rw [det2_linear_comb]
    have h1:(a₁:ℝ)*(b₂:ℝ) - (b₁:ℝ)*(a₂:ℝ)=1:=by
      have:a₁*b₂ - b₁*a₂=1:=by dsimp only [a₂,b₂]; linarith
      exact_mod_cast this
    rw [h1,one_mul]
  · exact x a₁ b₁ d
  · have zd:(a₂,b₂)≠(0,0):=by
      rintro h; obtain ⟨ze,zf⟩:=Prod.mk.inj h
      have:a₁*b₂ - b₁*a₂=1:=by dsimp only [a₂,b₂]; linarith
      rw [ze,zf] at this; norm_num at this
    exact u a₂ b₂ zd
  · have zg:(a₂:ℝ) • W₁+(b₂:ℝ) • W₂=u₂ - (q:ℝ) • v₁:=by
      dsimp only [a₂,b₂,u₂,v₁]; push_cast
      ext i; simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]; ring
    rw [zg]
    have zh:v₁ 0^2+v₁ 1^2=‖v₁‖^2:=by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have zi:v₁ 0*(u₂ - (q:ℝ) • v₁) 0+v₁ 1*(u₂ - (q:ℝ) • v₁) 1=
        ‖v₁‖^2*((v₁ 0*u₂ 0+v₁ 1*u₂ 1)/‖v₁‖^2 - (q:ℝ)):=by
      simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
      have zj:‖v₁‖^2≠0:=(sq_pos_of_pos e).ne'
      field_simp [zj]
      rw [←zh]; ring
    rw [zi,abs_mul,abs_of_pos (sq_pos_of_pos e)]
    have zw:|(v₁ 0*u₂ 0+v₁ 1*u₂ 1)/‖v₁‖^2 - (q:ℝ)|≤1/2:=
      abs_sub_round _
    nlinarith [sq_pos_of_pos e]
private lemma lattice_Kset_count_approx {v₁ v₂:E2} {M:ℕ} {s T:ℝ}
    (c:(0:ℝ)<(M:ℝ)) (d:0< s) (hT:0≤T)
    (k:det2 v₁ v₂=(M:ℝ)*s)
    (zj:(M:ℝ)≤‖v₁‖^2) (G:‖v₁‖≤‖v₂‖)
    (zk:(3/4:ℝ)*(‖v₁‖*‖v₂‖)≤(M:ℝ)*s)
    (zA:‖v₁‖*‖v₂‖≤(4/3:ℝ)*((M:ℝ)*s)):
    let R0:ℝ:=b2 T
    let Kmax:ℤ:=⌈R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s)⌉+1
    let Kset:Finset (ℤ×ℤ):=
      (b50 (-Kmax) Kmax×ˢ b50 (-Kmax) Kmax).filter fun kk=>
        ‖(kk.1:ℝ) • v₁+(kk.2:ℝ) • v₂‖≤R0
    |(Kset.card:ℝ) - Real.pi*T/((M:ℝ)*s)|≤
      50*(b2 (T/(M:ℝ))+1):=by
  intro R0 Kmax Kset
  have l:0<‖v₁‖:=by nlinarith only [zj,c,norm_nonneg v₁]
  have u32:0<‖v₂‖:=by linarith only [l,G]
  have e:0≤R0:=b18 T
  have H:R0^2=T:=b36 hT
  have J:b2 (M:ℝ)≤‖v₁‖:=by
    rw [←b30 (norm_nonneg v₁)]; exact b15 zj
  have P:R0/b2 (M:ℝ)=b2 (T/(M:ℝ)):=by
    rw [b47 hT]
  by_cases p:‖v₂‖≤R0/4
  ·
    set d0:ℝ:=‖v₁‖+‖v₂‖
    have zl:d0≤R0/2:=by linarith only [G,p]
    have q:0<d0:=by positivity
    let P0:Set E2:=basisLin v₁ v₂ '' unitBox
    have zB:volume P0=ENNReal.ofReal ((M:ℝ)*s):=by
      rw [volume_basisLin_unitBox,k,abs_of_pos (mul_pos c d)]
    have zm:∀ y∈P0,‖y‖≤d0:=by
      rintro y ⟨x,hx,rfl⟩
      rw [basisLin_apply]
      calc ‖x 0 • v₁+x 1 • v₂‖≤‖x 0 • v₁‖+‖x 1 • v₂‖:=norm_add_le _ _
        _= |x 0| *‖v₁‖+|x 1| *‖v₂‖:=by simp [norm_smul]
        _≤1*‖v₁‖+1*‖v₂‖:=by
            have h0:|x 0|≤1:=by rw [abs_of_nonneg hx.1.1]; exact hx.1.2.le
            have h1:|x 1|≤1:=by rw [abs_of_nonneg hx.2.1]; exact hx.2.2.le
            nlinarith only [h0,h1,norm_nonneg v₁,norm_nonneg v₂]
        _=d0:=by ring
    let tile:ℤ×ℤ→Set E2:=fun kk=>
      (fun y=>((kk.1:ℝ) • v₁+(kk.2:ℝ) • v₂)+y) '' P0
    have t:det2 v₁ v₂≠0:=by rw [k]; positivity
    let eLin:E2 ≃ₗ[ℝ] E2:=
      LinearEquiv.ofBijective (basisLin v₁ v₂) ⟨basisLin_injective t,basisLin_surjective t⟩
    have zC:P0=eLin '' unitBox:=rfl
    have zD:MeasurableSet P0:=by
      rw [zC]
      exact eLin.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr
        measurableSet_unitBox
    have zE:∀ kk:ℤ×ℤ,MeasurableSet (tile kk):=fun kk=>
      (MeasurableEquiv.addLeft ((kk.1:ℝ) • v₁+(kk.2:ℝ) • v₂)).measurableSet_image.mpr zD
    have zF:∀ kk:ℤ×ℤ,volume (tile kk)=ENNReal.ofReal ((M:ℝ)*s):=by
      intro kk
      dsimp only [tile]
      have zG:(fun y=>((kk.1:ℝ) • v₁+(kk.2:ℝ) • v₂)+y) '' P0=
          (fun y=>(-(((kk.1:ℝ) • v₁+(kk.2:ℝ) • v₂)))+y) ⁻¹' P0:=by
        ext y; simp only [Set.mem_image,Set.mem_preimage]
        exact ⟨fun ⟨x,hx,S⟩=>by rw [←S,neg_add_cancel_left]; exact hx,
               fun hy=>⟨-(((kk.1:ℝ) • v₁+(kk.2:ℝ) • v₂))+y,hy,by abel⟩⟩
      rw [zG,measure_preimage_add,zB]
    have zH:Pairwise (Function.onFun Disjoint tile):=by
      intro kk₁ kk₂ v
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro z ⟨y₁,⟨x₁,w,rfl⟩,zI⟩ ⟨y₂,⟨x₂,A,rfl⟩,zJ⟩
      have zK:eLin (WithLp.toLp 2 ![(kk₁.1:ℝ)+x₁ 0,(kk₁.2:ℝ)+x₁ 1])=z:=by
        rw [←zI]; change basisLin v₁ v₂ _=_
        rw [basisLin_apply,basisLin_apply]
        ext i; fin_cases i<;>simp [PiLp.add_apply,PiLp.smul_apply]<;>ring
      have zL:eLin (WithLp.toLp 2 ![(kk₂.1:ℝ)+x₂ 0,(kk₂.2:ℝ)+x₂ 1])=z:=by
        rw [←zJ]; change basisLin v₁ v₂ _=_
        rw [basisLin_apply,basisLin_apply]
        ext i; fin_cases i<;>simp [PiLp.add_apply,PiLp.smul_apply]<;>ring
      have zn:=eLin.injective (zK.trans zL.symm)
      have h0:(kk₁.1:ℝ)+x₁ 0=(kk₂.1:ℝ)+x₂ 0:=by
        have:=congrArg (fun u:E2=>u 0) zn; simpa using this
      have h1:(kk₁.2:ℝ)+x₁ 1=(kk₂.2:ℝ)+x₂ 1:=by
        have:=congrArg (fun u:E2=>u 1) zn; simpa using this
      have B:kk₁.1=kk₂.1:=by
        have U:(kk₁.1:ℝ)<(kk₂.1:ℝ)+1:=by linarith only [h0,w.1.1,A.1.2]
        have V:(kk₂.1:ℝ)<(kk₁.1:ℝ)+1:=by linarith only [h0,A.1.1,w.1.2]
        have zo:kk₁.1<kk₂.1+1:=by exact_mod_cast U
        have zp:kk₂.1<kk₁.1+1:=by exact_mod_cast V
        omega
      have zM:kk₁.2=kk₂.2:=by
        have U:(kk₁.2:ℝ)<(kk₂.2:ℝ)+1:=by linarith only [h1,w.2.1,A.2.2]
        have V:(kk₂.2:ℝ)<(kk₁.2:ℝ)+1:=by linarith only [h1,A.2.1,w.2.2]
        have zo:kk₁.2<kk₂.2+1:=by exact_mod_cast U
        have zp:kk₂.2<kk₁.2+1:=by exact_mod_cast V
        omega
      exact v (Prod.ext B zM)
    have zq:volume (⋃ kk∈Kset,tile kk)=
        ENNReal.ofReal ((Kset.card:ℝ)*((M:ℝ)*s)):=by
      rw [MeasureTheory.measure_biUnion_finset (fun a _ b _ f=>zH f)
        (fun kk _=>zE kk)]
      simp only [zF,b59,nsmul_eq_mul]
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (b99 _)]
    have zN:∀ ε:ℝ,0<ε→
        (Kset.card:ℝ)*((M:ℝ)*s)≤Real.pi*(R0+d0+ε)^2:=by
      intro ε hε
      have m:(⋃ kk∈Kset,tile kk)⊆Metric.ball (0:E2) (R0+d0+ε):=by
        rintro z hz
        simp only [Set.mem_iUnion] at hz
        obtain ⟨kk,W,y,hy,rfl⟩:=hz
        rw [Metric.mem_ball,dist_zero_right]
        have zO:‖(kk.1:ℝ) • v₁+(kk.2:ℝ) • v₂‖≤R0:=(mem_filter.mp W).2
        have zP:‖y‖≤d0:=zm y hy
        calc ‖((kk.1:ℝ) • v₁+(kk.2:ℝ) • v₂)+y‖
            ≤ ‖(kk.1:ℝ) • v₁+(kk.2:ℝ) • v₂‖+‖y‖:=norm_add_le _ _
          _≤R0+d0:=by linarith only [zO,zP]
          _<R0+d0+ε:=by linarith only [hε]
      have g:volume (⋃ kk∈Kset,tile kk)≤volume (Metric.ball (0:E2) (R0+d0+ε)):=
        measure_mono m
      rw [zq,EuclideanSpace.volume_ball_fin_two] at g
      have Y:ENNReal.ofReal (R0+d0+ε)^2*ENNReal.ofReal Real.pi=
          ENNReal.ofReal (Real.pi*(R0+d0+ε)^2):=by
        rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity),mul_comm]
      rw [Y] at g
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp g
    have zQ:(Kset.card:ℝ)*((M:ℝ)*s)≤Real.pi*(R0+d0)^2:=by
      by_contra zr; push Not at zr
      set diff:ℝ:=(Kset.card:ℝ)*((M:ℝ)*s) - Real.pi*(R0+d0)^2
      have zs:0<diff:=by linarith only [zr]
      set ε:ℝ:=min 1 (diff/(4*Real.pi*(R0+d0+1)))
      have zt:0<ε:=lt_min zero_lt_one (div_pos zs (by positivity))
      have zR:ε≤1:=min_le_left _ _
      have zu:ε*(4*Real.pi*(R0+d0+1))≤diff:=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have zS:=zN ε zt
      have zT:Real.pi*(R0+d0+ε)^2<Real.pi*(R0+d0)^2+ε*(4*Real.pi*(R0+d0+1)):=by
        have h1:(R0+d0+ε)^2 - (R0+d0)^2=ε*(2*(R0+d0)+ε):=by ring
        have h2:ε*(2*(R0+d0)+ε)<ε*(4*(R0+d0+1)):=by
          nlinarith only [zR,zt,e,q]
        have h3:=mul_lt_mul_of_pos_left h2 Real.pi_pos
        linarith only [h1,h3]
      dsimp only [diff] at zs zu
      linarith only [zS,zT,zu]
    have zU:Real.pi*(R0 - d0)^2≤(Kset.card:ℝ)*((M:ℝ)*s):=by
      have m:Metric.ball (0:E2) (R0 - d0)⊆⋃ kk∈Kset,tile kk:=by
        intro z hz
        rw [Metric.mem_ball,dist_zero_right] at hz
        set u:E2:=eLin.symm z
        set k1:ℤ:=⌊u 0⌋
        set k2:ℤ:=⌊u 1⌋
        let x:E2:=WithLp.toLp 2 ![u 0 - (k1:ℝ),u 1 - (k2:ℝ)]
        have zv:x∈unitBox:=by
          refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
          · change 0≤u 0 - (⌊u 0⌋:ℝ); linarith only [Int.floor_le (u 0)]
          · change u 0 - (⌊u 0⌋:ℝ)<1; linarith only [Int.lt_floor_add_one (u 0)]
          · change 0≤u 1 - (⌊u 1⌋:ℝ); linarith only [Int.floor_le (u 1)]
          · change u 1 - (⌊u 1⌋:ℝ)<1; linarith only [Int.lt_floor_add_one (u 1)]
        have zw:((k1:ℝ) • v₁+(k2:ℝ) • v₂)+eLin x=z:=by
          have zV:WithLp.toLp 2 ![(k1:ℝ),(k2:ℝ)]+x=u:=by
            ext i; fin_cases i<;>simp [x]
          have h1:eLin (WithLp.toLp 2 ![(k1:ℝ),(k2:ℝ)])+eLin x=z:=by
            rw [←map_add,zV,LinearEquiv.apply_symm_apply]
          have h2:eLin (WithLp.toLp 2 ![(k1:ℝ),(k2:ℝ)])=(k1:ℝ) • v₁+(k2:ℝ) • v₂:=by
            change basisLin v₁ v₂ _=_; rw [basisLin_apply]; simp
          rwa [h2] at h1
        have za:‖(k1:ℝ) • v₁+(k2:ℝ) • v₂‖≤R0:=by
          have j:(k1:ℝ) • v₁+(k2:ℝ) • v₂=z - eLin x:=eq_sub_of_add_eq zw
          rw [j]
          have zW:‖eLin x‖≤d0:=zm (eLin x) ⟨x,zv,rfl⟩
          calc ‖z - eLin x‖≤‖z‖+‖eLin x‖:=norm_sub_le _ _
            _≤R0:=by linarith only [hz,zW]
        have zX:(k1,k2)∈Kset:=by
          simp only [Kset,mem_filter,b58,b51]
          refine ⟨⟨?_,?_⟩,za⟩
          · have zY:|(k1:ℝ)| *((M:ℝ)*s)≤R0*‖v₂‖:=by
              have j:det2 ((k1:ℝ) • v₁+(k2:ℝ) • v₂) v₂=(k1:ℝ)*((M:ℝ)*s):=by
                have:=det2_linear_comb v₁ v₂ k1 k2 0 1; simp [k] at this; exact this
              have h1:=abs_det2_le ((k1:ℝ) • v₁+(k2:ℝ) • v₂) v₂
              rw [j,abs_mul,abs_of_pos (mul_pos c d)] at h1
              exact h1.trans (mul_le_mul_of_nonneg_right za (norm_nonneg v₂))
            have zb:|(k1:ℝ)|≤(Kmax:ℝ):=by
              have h1:|(k1:ℝ)|≤R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s):=by
                rw [le_div_iff₀ (mul_pos c d)]; nlinarith only [zY,e,norm_nonneg v₁]
              have h2:=b177 (R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s))
              have h3:(⌈R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s)⌉:ℝ)+1=(Kmax:ℝ):=by simp [Kmax]
              linarith only [h1,h2,h3]
            have h4:=abs_le.mp zb
            exact ⟨by exact_mod_cast h4.1,by exact_mod_cast h4.2⟩
          · have zc:|(k2:ℝ)| *((M:ℝ)*s)≤‖v₁‖*R0:=by
              have j:det2 v₁ ((k1:ℝ) • v₁+(k2:ℝ) • v₂)=(k2:ℝ)*((M:ℝ)*s):=by
                have:=det2_linear_comb v₁ v₂ 1 0 k1 k2; simp [k] at this; exact this
              have h1:=abs_det2_le v₁ ((k1:ℝ) • v₁+(k2:ℝ) • v₂)
              rw [j,abs_mul,abs_of_pos (mul_pos c d)] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left za (norm_nonneg v₁))
            have zb:|(k2:ℝ)|≤(Kmax:ℝ):=by
              have h1:|(k2:ℝ)|≤R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s):=by
                rw [le_div_iff₀ (mul_pos c d)]; nlinarith only [zc,e,norm_nonneg v₂]
              have h2:=b177 (R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s))
              have h3:(⌈R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s)⌉:ℝ)+1=(Kmax:ℝ):=by simp [Kmax]
              linarith only [h1,h2,h3]
            have h4:=abs_le.mp zb
            exact ⟨by exact_mod_cast h4.1,by exact_mod_cast h4.2⟩
        simp only [Set.mem_iUnion]
        exact ⟨(k1,k2),zX,eLin x,⟨x,zv,rfl⟩,zw⟩
      have g:volume (Metric.ball (0:E2) (R0 - d0))≤volume (⋃ kk∈Kset,tile kk):=
        measure_mono m
      rw [zq,EuclideanSpace.volume_ball_fin_two] at g
      have Y:ENNReal.ofReal (R0 - d0)^2*ENNReal.ofReal Real.pi=
          ENNReal.ofReal (Real.pi*(R0 - d0)^2):=by
        rw [←ENNReal.ofReal_pow (by linarith only [zl,e]),←ENNReal.ofReal_mul (by positivity),mul_comm]
      rw [Y] at g
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp g
    have zZ:|(Kset.card:ℝ)*((M:ℝ)*s) - Real.pi*T|≤3*Real.pi*R0*d0:=by
      rw [←H,abs_le]
      constructor
      · have h1:R0^2 - 3*R0*d0≤(R0 - d0)^2:=by
          nlinarith only [sq_nonneg d0,e,q]
        have h2:=mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
        linarith only [zU,h2]
      · have h1:(R0+d0)^2≤R0^2+3*R0*d0:=by
          nlinarith only [zl,q]
        have h2:=mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
        linarith only [zQ,h2]
    have u0:(Kset.card:ℝ) - Real.pi*T/((M:ℝ)*s)=
        ((Kset.card:ℝ)*((M:ℝ)*s) - Real.pi*T)/((M:ℝ)*s):=by
      field_simp [(mul_pos c d).ne']
    rw [u0,abs_div,abs_of_pos (mul_pos c d),div_le_iff₀ (mul_pos c d)]
    have u1:d0≤2*‖v₂‖:=by linarith only [G]
    have zx:3*Real.pi*R0*d0≤32*(R0/b2 (M:ℝ))*((M:ℝ)*s):=by
      have h1:3*Real.pi*R0*d0≤24*R0*‖v₂‖:=by
        have zd:3*Real.pi*d0≤24*‖v₂‖:=by
          nlinarith only [u1,Real.pi_lt_four,Real.pi_pos,q]
        have u2:=mul_le_mul_of_nonneg_right zd e
        linarith only [u2]
      have h2:24*R0*‖v₂‖*‖v₁‖≤32*R0*((M:ℝ)*s):=by
        nlinarith only [zA,e]
      have h3:24*R0*‖v₂‖≤32*(R0/‖v₁‖)*((M:ℝ)*s):=by
        have ze:32*(R0/‖v₁‖)*((M:ℝ)*s)=(32*R0*((M:ℝ)*s))/‖v₁‖:=by ring
        rw [ze,le_div_iff₀ l]; exact h2
      have h4:R0/‖v₁‖≤R0/b2 (M:ℝ):=
        div_le_div_of_nonneg_left e (b37.mpr c) J
      nlinarith only [h1,h3,h4,mul_pos c d]
    rw [P] at zx
    have u3:0≤b2 (T/(M:ℝ)):=b18 _
    nlinarith only [zZ,zx,u3,mul_pos c d]
  ·
    push Not at p
    have u4:(Kset.card:ℝ)≤22*b2 (T/(M:ℝ))+11:=by
      have u5:∀ kk∈Kset,kk.2∈b50 (-5:ℤ) 5:=by
        intro ⟨k1,k2⟩ W
        have zf:‖(k1:ℝ) • v₁+(k2:ℝ) • v₂‖≤R0:=(mem_filter.mp W).2
        by_cases n:R0=0
        · rw [n] at zf
          have hz:(k1:ℝ) • v₁+(k2:ℝ) • v₂=0:=
            norm_eq_zero.mp (le_antisymm zf (norm_nonneg _))
          have t:det2 v₁ v₂≠0:=by rw [k]; positivity
          have u6:basisLin v₁ v₂ (WithLp.toLp 2 ![(k1:ℝ),(k2:ℝ)])=basisLin v₁ v₂ 0:=by
            rw [basisLin_apply,map_zero]; simpa using hz
          have S:=basisLin_injective t u6
          have u7:(k2:ℝ)=0:=by
            have:=congrArg (fun z:E2=>z 1) S; simpa using this
          have u8:k2=0:=by exact_mod_cast u7
          rw [u8]; exact b51.mpr (by omega)
        · have zg:0<R0:=lt_of_le_of_ne e (Ne.symm n)
          have zc:|(k2:ℝ)| *((M:ℝ)*s)≤‖v₁‖*R0:=by
            have j:det2 v₁ ((k1:ℝ) • v₁+(k2:ℝ) • v₂)=(k2:ℝ)*((M:ℝ)*s):=by
              have:=det2_linear_comb v₁ v₂ 1 0 k1 k2; simp [k] at this; exact this
            have h1:=abs_det2_le v₁ ((k1:ℝ) • v₁+(k2:ℝ) • v₂)
            rw [j,abs_mul,abs_of_pos (mul_pos c d)] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left zf (norm_nonneg v₁))
          have u9:(3/16:ℝ)*(‖v₁‖*R0)<(M:ℝ)*s:=by
            nlinarith only [zk,p,l]
          have u10:|(k2:ℝ)|<6:=by
            by_contra E; push Not at E
            nlinarith only [zc,u9,E,mul_pos l zg]
          have zy:=abs_lt.mp u10
          have zo:-6<k2:=by exact_mod_cast zy.1
          have zp:k2<6:=by exact_mod_cast zy.2
          exact b51.mpr ⟨by omega,by omega⟩
      have u11:∀ k2∈b50 (-5:ℤ) 5,
          ((Kset.filter fun kk=>kk.2=k2).card:ℝ)≤2*b2 (T/(M:ℝ))+1:=by
        intro k2 _
        set F:=Kset.filter fun kk=>kk.2=k2
        by_cases v:F.Nonempty
        · set S1:Finset ℤ:=F.image Prod.fst
          have zz:S1.Nonempty:=v.image Prod.fst
          have u12:F.card=S1.card:=by
            symm
            refine Finset.card_image_of_injOn fun a ha b hb h=>?_
            have ha2:a.2=k2:=(mem_filter.mp ha).2
            have hb2:b.2=k2:=(mem_filter.mp hb).2
            exact Prod.ext h (ha2.trans hb2.symm)
          set m0:ℤ:=S1.min' zz
          have u15:(m0,k2)∈F:=by
            obtain ⟨⟨a,b⟩,f,o⟩:=b62.mp (S1.min'_mem zz)
            have zh:b=k2:=(mem_filter.mp f).2
            dsimp only at o
            dsimp only [m0]
            rwa [←o,←zh]
          set L:ℕ:=⌊2*R0/‖v₁‖⌋₊
          have m:S1⊆b50 m0 (m0+(L:ℤ)):=by
            intro k1 B
            have E:m0≤k1:=S1.min'_le k1 B
            obtain ⟨⟨a,b⟩,f,o⟩:=b62.mp B
            have zh:b=k2:=(mem_filter.mp f).2
            have u16:(k1,k2)∈Kset:=by
              dsimp only at o
              have:=(mem_filter.mp f).1; rwa [o,zh] at this
            have u17:(m0,k2)∈Kset:=(mem_filter.mp u15).1
            have hn1:‖(k1:ℝ) • v₁+(k2:ℝ) • v₂‖≤R0:=(mem_filter.mp u16).2
            have hn0:‖(m0:ℝ) • v₁+(k2:ℝ) • v₂‖≤R0:=(mem_filter.mp u17).2
            have u33:((k1 - m0:ℤ):ℝ)*‖v₁‖≤2*R0:=by
              have u20:((k1 - m0:ℤ):ℝ) • v₁=
                  ((k1:ℝ) • v₁+(k2:ℝ) • v₂) - ((m0:ℝ) • v₁+(k2:ℝ) • v₂):=by
                push_cast; module
              have h1:‖((k1 - m0:ℤ):ℝ) • v₁‖≤2*R0:=by
                rw [u20]; exact (norm_sub_le _ _).trans (by linarith only [hn1,hn0])
              rw [norm_smul,b11,abs_of_nonneg (by exact_mod_cast (by omega:0≤k1 - m0))] at h1
              exact h1
            have u34:(k1 - m0).toNat≤L:=by
              refine b102 ?_
              rw [le_div_iff₀ l]
              have zi:((k1 - m0).toNat:ℝ)=((k1 - m0:ℤ):ℝ):=by
                exact_mod_cast Int.toNat_of_nonneg (by omega:0≤k1 - m0)
              rwa [zi]
            exact b51.mpr ⟨E,by omega⟩
          have u21:S1.card≤L+1:=by
            calc S1.card≤(b50 m0 (m0+(L:ℤ))).card:=b67 m
              _=L+1:=by rw [Int.card_Icc]; omega
          rw [u12]
          have u22:(L:ℝ)≤2*R0/‖v₁‖:=b100 (by positivity)
          have u23:2*R0/‖v₁‖≤2*b2 (T/(M:ℝ)):=by
            rw [←P]
            have ze:2*R0/‖v₁‖=2*(R0/‖v₁‖):=by ring
            rw [ze]
            have h1:=div_le_div_of_nonneg_left e (b37.mpr c) J
            linarith only [h1]
          have zi:(S1.card:ℝ)≤(L:ℝ)+1:=by exact_mod_cast u21
          linarith only [zi,u22,u23]
        · rw [Finset.not_nonempty_iff_eq_empty.mp v,Finset.card_empty,Nat.cast_zero]
          positivity
      have u24:Kset.card=∑k2∈b50 (-5:ℤ) 5,(Kset.filter fun kk=>kk.2=k2).card:=by
        rw [←Finset.card_biUnion]
        · congr 1; ext kk; simp only [Finset.mem_biUnion,mem_filter]
          exact ⟨fun h=>⟨kk.2,u5 kk h,h,rfl⟩,fun ⟨_,_,h,_⟩=>h⟩
        · intro a _ b _ f
          dsimp only [Function.onFun]
          rw [b73]
          intro kk h1 h2; exact f ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [u24,Nat.cast_sum]
      calc ∑k2∈b50 (-5:ℤ) 5,((Kset.filter fun kk=>kk.2=k2).card:ℝ)
          ≤ ∑_k2∈b50 (-5:ℤ) 5,(2*b2 (T/(M:ℝ))+1):=
            b54 u11
        _=11*(2*b2 (T/(M:ℝ))+1):=by
            rw [b59,nsmul_eq_mul]
            have:(b50 (-5:ℤ) 5).card=11:=by decide
            rw [this]; norm_num
        _=22*b2 (T/(M:ℝ))+11:=by ring
    have u25:Real.pi*T/((M:ℝ)*s)≤22*b2 (T/(M:ℝ)):=by
      by_cases n:R0=0
      · have hT0:T=0:=by rw [←H,n]; norm_num
        rw [hT0]; simp
      · have zg:0<R0:=lt_of_le_of_ne e (Ne.symm n)
        rw [div_le_iff₀ (mul_pos c d),←P,←H]
        have h1:(3/16:ℝ)*(b2 (M:ℝ)*R0)≤(M:ℝ)*s:=by
          have zd:(3/16:ℝ)*(‖v₁‖*R0)≤(M:ℝ)*s:=by nlinarith only [zk,p,l]
          nlinarith only [zd,J,zg]
        have h2:(R0/b2 (M:ℝ))*(b2 (M:ℝ)*R0)=R0^2:=by
          field_simp [(b37.mpr c).ne']
        have h3:Real.pi*R0^2≤(64/3:ℝ)*(R0/b2 (M:ℝ))*((M:ℝ)*s):=by
          have hpi:Real.pi≤4:=Real.pi_lt_four.le
          have u28:0≤R0/b2 (M:ℝ):=by positivity
          nlinarith only [h1,h2,hpi,u28,sq_nonneg R0]
        have u29:0≤(R0/b2 (M:ℝ))*((M:ℝ)*s):=by positivity
        nlinarith only [h3,u29]
    have u30:(0:ℝ)≤(Kset.card:ℝ):=b99 _
    have u31:0≤Real.pi*T/((M:ℝ)*s):=by positivity
    rw [abs_le]
    constructor<;>linarith only [u4,u25,u30,u31,b18 (T/(M:ℝ))]
theorem lattice_ellipse_count_approx_gen (c₁ c₂ M:ℕ) (r:ℤ) (T:ℝ)
    (zd:1≤ c₁) (ze:1≤ c₂) (hM:1≤M) (hT:0≤T)
    (hr:(M:ℤ)∣(c₁:ℤ)^3*r^2+(c₂:ℤ)^3):
    let B:=⌊b2 T⌋₊
    let N:=((b50 (-(B:ℤ)) (B:ℤ)×ˢ b50 (-(B:ℤ)) (B:ℤ)).filter
      fun ab=>(M:ℤ)∣ab.1 - r*ab.2∧
        (c₁:ℝ)^3*(ab.1:ℝ)^2+(c₂:ℝ)^3*(ab.2:ℝ)^2≤T).card
    |(N:ℝ) - Real.pi*T/((M:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ))|≤
      50*(b2 (T/(M:ℝ))+1):=by
  intro B N
  have n:(0:ℝ)<(c₁:ℝ):=by exact_mod_cast (by omega:0< c₁)
  have o:(0:ℝ)<(c₂:ℝ):=by exact_mod_cast (by omega:0< c₂)
  have c:(0:ℝ)<(M:ℝ):=by exact_mod_cast (by omega:0<M)
  set s₁:ℝ:=(c₁:ℝ)^(3/2:ℝ)
  set s₂:ℝ:=(c₂:ℝ)^(3/2:ℝ)
  set s:ℝ:=((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)
  have zf:0< s₁:=b4 n _
  have zg:0< s₂:=b4 o _
  have S:s₁*s₂=s:=by
    dsimp only [s₁,s₂,s]; rw [b101,b48 n.le o.le]
  have d:0< s:=by rw [←S]; exact mul_pos zf zg
  have p:s₁^2=(c₁:ℝ)^3:=by
    rw [←b17 s₁ 2,←b9 n.le]; norm_num
  have q:s₂^2=(c₂:ℝ)^3:=by
    rw [←b17 s₂ 2,←b9 o.le]; norm_num
  let W₁:E2:=WithLp.toLp 2 ![(M:ℝ)*s₁,0]
  let W₂:E2:=WithLp.toLp 2 ![(r:ℝ)*s₁,s₂]
  have U:det2 W₁ W₂=(M:ℝ)*s:=by
    simp only [det2,W₁,W₂,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    rw [←S]; ring
  have zh:0<det2 W₁ W₂:=by rw [U]; positivity
  have zi:∀ k₁ k₂:ℤ,(k₁,k₂)≠(0,0)→
      (M:ℝ)≤‖(k₁:ℝ) • W₁+(k₂:ℝ) • W₂‖^2:=by
    intro k₁ k₂ hk
    set a:ℤ:=k₁*(M:ℤ)+k₂*r with zj
    set b:ℤ:=k₂ with zk
    have zl:‖(k₁:ℝ) • W₁+(k₂:ℝ) • W₂‖^2=
        (c₁:ℝ)^3*(a:ℝ)^2+(c₂:ℝ)^3*(b:ℝ)^2:=by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      have h0:((k₁:ℝ) • W₁+(k₂:ℝ) • W₂) 0=(a:ℝ)*s₁:=by
        change (k₁:ℝ)*((M:ℝ)*s₁)+(k₂:ℝ)*((r:ℝ)*s₁)=(a:ℝ)*s₁
        rw [zj]; push_cast; ring
      have h1:((k₁:ℝ) • W₁+(k₂:ℝ) • W₂) 1=s₂*(b:ℝ):=by
        change (k₁:ℝ)*0+(k₂:ℝ)*s₂=s₂*(b:ℝ); rw [zk]; ring
      rw [h0,h1,b11,b11,sq_abs,sq_abs,mul_pow,mul_pow,p,q]
      ring
    rw [zl]
    have zm:(a,b)≠(0,0):=by
      rintro h; obtain ⟨u,zn⟩:=Prod.mk.inj h
      have V:k₂=0:=zn
      dsimp only [a] at u
      rw [V,zero_mul,add_zero] at u
      have zo:k₁=0:=(mul_eq_zero.mp u).resolve_right (by exact_mod_cast (by omega:M≠0))
      exact hk (Prod.ext zo V)
    have zp:(0:ℤ)<(c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2:=by
      have v:(0:ℤ)<(c₁:ℤ)^3:=pow_pos (by exact_mod_cast (by omega:0< c₁)) 3
      have w:(0:ℤ)<(c₂:ℤ)^3:=pow_pos (by exact_mod_cast (by omega:0< c₂)) 3
      by_cases hb:b=0
      · have ha:a≠0:=fun h=>zm (Prod.ext h hb)
        rw [hb]; nlinarith [sq_pos_of_ne_zero ha]
      · nlinarith [sq_nonneg a,sq_pos_of_ne_zero hb]
    have zq:(M:ℤ)∣(c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2:=by
      obtain ⟨t,ht⟩:=hr
      exact ⟨(c₁:ℤ)^3*k₁^2*(M:ℤ)+2*(c₁:ℤ)^3*k₁*k₂*r+t*k₂^2,
        by dsimp only [a,b]; linear_combination k₂^2*ht⟩
    exact_mod_cast Int.le_of_dvd zp zq
  obtain ⟨a₁,b₁,a₂,b₂,f,zr,W,x,zs⟩:=
    exists_lagrange_reduced_basis zh zi
  set v₁:E2:=(a₁:ℝ) • W₁+(b₁:ℝ) • W₂
  set v₂:E2:=(a₂:ℝ) • W₁+(b₂:ℝ) • W₂
  have y:0<‖v₁‖:=by nlinarith only [W,c,norm_nonneg v₁]
  have Y:0<‖v₂‖:=by linarith only [y,x]
  have l:det2 v₁ v₂=(M:ℝ)*s:=zr.trans U
  have za:(3/4:ℝ)*(‖v₁‖^2*‖v₂‖^2)≤((M:ℝ)*s)^2:=by
    have zb:=det2_sq_add_inner_sq v₁ v₂
    rw [l] at zb
    have zt:(v₁ 0*v₂ 0+v₁ 1*v₂ 1)^2≤(1/4:ℝ)*(‖v₁‖^2*‖v₂‖^2):=by
      have h1:|v₁ 0*v₂ 0+v₁ 1*v₂ 1|≤(1/2:ℝ)*(‖v₁‖*‖v₂‖):=by
        nlinarith only [zs,x,norm_nonneg v₁]
      have h2:(v₁ 0*v₂ 0+v₁ 1*v₂ 1)^2= |v₁ 0*v₂ 0+v₁ 1*v₂ 1|^2:=(sq_abs _).symm
      rw [h2]; nlinarith only [h1,abs_nonneg (v₁ 0*v₂ 0+v₁ 1*v₂ 1)]
    linarith only [zb,zt]
  have zu:(3/4:ℝ)*(‖v₁‖*‖v₂‖)≤(M:ℝ)*s:=by
    nlinarith only [za,mul_pos y Y,mul_pos c d]
  have zv:‖v₁‖*‖v₂‖≤(4/3:ℝ)*((M:ℝ)*s):=by
    nlinarith only [za,mul_pos y Y,mul_pos c d]
  set R0:ℝ:=b2 T
  have g:0≤R0:=b18 T
  have m:R0^2=T:=b36 hT
  set Kmax:ℤ:=⌈R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s)⌉+1
  set Kset:Finset (ℤ×ℤ):=
    (b50 (-Kmax) Kmax×ˢ b50 (-Kmax) Kmax).filter fun kk=>
      ‖(kk.1:ℝ) • v₁+(kk.2:ℝ) • v₂‖≤R0
  have zw:N=Kset.card:=by
    let fwd:ℤ×ℤ→ℤ×ℤ:=fun ab=>
      let q1:=(ab.1 - r*ab.2)/(M:ℤ)
      let q2:=ab.2
      (b₂*q1 - a₂*q2,-b₁*q1+a₁*q2)
    refine Finset.card_bij (fun ab _=>fwd ab) ?_ ?_ ?_
    · intro ⟨a,b⟩ hab
      have hm:=mem_filter.mp hab
      have j:=hm.2.1
      have k:=hm.2.2
      set q1:ℤ:=(a - r*b)/(M:ℤ)
      have z:a=q1*(M:ℤ)+b*r:=by
        have h1:(M:ℤ)*q1=a - r*b:=Int.mul_ediv_cancel' j
        linarith only [h1]
      set k1:ℤ:=b₂*q1 - a₂*b
      set k2:ℤ:= -b₁*q1+a₁*b
      have A:(k1:ℝ) • v₁+(k2:ℝ) • v₂=(q1:ℝ) • W₁+(b:ℝ) • W₂:=by
        have h1:k1*a₁+k2*a₂=q1:=by dsimp only [k1,k2]; linear_combination q1*f
        have h2:k1*b₁+k2*b₂=b:=by dsimp only [k1,k2]; linear_combination b*f
        have E:(k1:ℝ)*(a₁:ℝ)+(k2:ℝ)*(a₂:ℝ)=(q1:ℝ):=by exact_mod_cast h1
        have F:(k1:ℝ)*(b₁:ℝ)+(k2:ℝ)*(b₂:ℝ)=(b:ℝ):=by exact_mod_cast h2
        dsimp only [v₁,v₂]
        ext i; fin_cases i<;>simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]<;>
          linear_combination W₁ _*E+W₂ _*F
      have G:‖(k1:ℝ) • v₁+(k2:ℝ) • v₂‖≤R0:=by
        rw [A]
        have e:‖(q1:ℝ) • W₁+(b:ℝ) • W₂‖^2=
            (c₁:ℝ)^3*(a:ℝ)^2+(c₂:ℝ)^3*(b:ℝ)^2:=by
          rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
          have h0:((q1:ℝ) • W₁+(b:ℝ) • W₂) 0=(a:ℝ)*s₁:=by
            change (q1:ℝ)*((M:ℝ)*s₁)+(b:ℝ)*((r:ℝ)*s₁)=(a:ℝ)*s₁
            have H:(a:ℝ)=(q1:ℝ)*(M:ℝ)+(b:ℝ)*(r:ℝ):=by exact_mod_cast z
            rw [H]; ring
          have h1:((q1:ℝ) • W₁+(b:ℝ) • W₂) 1=s₂*(b:ℝ):=by
            change (q1:ℝ)*0+(b:ℝ)*s₂=s₂*(b:ℝ); ring
          rw [h0,h1,b11,b11,sq_abs,sq_abs,mul_pow,mul_pow,p,q]
          ring
        have zx:‖(q1:ℝ) • W₁+(b:ℝ) • W₂‖^2≤R0^2:=by linarith only [e,k,m]
        nlinarith only [zx,g,norm_nonneg ((q1:ℝ) • W₁+(b:ℝ) • W₂)]
      simp only [Kset,fwd,mem_filter,b58,b51]
      refine ⟨⟨?_,?_⟩,G⟩
      · have zy:|(k1:ℝ)| *((M:ℝ)*s)≤R0*‖v₂‖:=by
          have J:det2 ((k1:ℝ) • v₁+(k2:ℝ) • v₂) v₂=(k1:ℝ)*((M:ℝ)*s):=by
            have:=det2_linear_comb v₁ v₂ k1 k2 0 1; simp [l] at this; exact this
          have h1:=abs_det2_le ((k1:ℝ) • v₁+(k2:ℝ) • v₂) v₂
          rw [J,abs_mul,abs_of_pos (mul_pos c d)] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right G (norm_nonneg v₂))
        have P:|(k1:ℝ)|≤(Kmax:ℝ):=by
          have h1:|(k1:ℝ)|≤R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s):=by
            rw [le_div_iff₀ (mul_pos c d)]; nlinarith only [zy,g,norm_nonneg v₁]
          have h2:=b177 (R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s))
          have h3:(⌈R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s)⌉:ℝ)+1=(Kmax:ℝ):=by simp [Kmax]
          linarith only [h1,h2,h3]
        have h4:=abs_le.mp P
        exact ⟨by exact_mod_cast h4.1,by exact_mod_cast h4.2⟩
      · have zz:|(k2:ℝ)| *((M:ℝ)*s)≤‖v₁‖*R0:=by
          have J:det2 v₁ ((k1:ℝ) • v₁+(k2:ℝ) • v₂)=(k2:ℝ)*((M:ℝ)*s):=by
            have:=det2_linear_comb v₁ v₂ 1 0 k1 k2; simp [l] at this; exact this
          have h1:=abs_det2_le v₁ ((k1:ℝ) • v₁+(k2:ℝ) • v₂)
          rw [J,abs_mul,abs_of_pos (mul_pos c d)] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left G (norm_nonneg v₁))
        have P:|(k2:ℝ)|≤(Kmax:ℝ):=by
          have h1:|(k2:ℝ)|≤R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s):=by
            rw [le_div_iff₀ (mul_pos c d)]; nlinarith only [zz,g,norm_nonneg v₂]
          have h2:=b177 (R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s))
          have h3:(⌈R0*(‖v₁‖+‖v₂‖)/((M:ℝ)*s)⌉:ℝ)+1=(Kmax:ℝ):=by simp [Kmax]
          linarith only [h1,h2,h3]
        have h4:=abs_le.mp P
        exact ⟨by exact_mod_cast h4.1,by exact_mod_cast h4.2⟩
    · intro ⟨a,b⟩ hab ⟨a',b'⟩ hab' hEq
      have j:=(mem_filter.mp hab).2.1
      have zA:=(mem_filter.mp hab').2.1
      obtain ⟨h1,h2⟩:=Prod.mk.inj hEq
      dsimp only [fwd] at h1 h2
      set q1:=(a - r*b)/(M:ℤ)
      set q1':=(a' - r*b')/(M:ℤ)
      have z:q1=q1':=by linear_combination a₁*h1+a₂*h2 - (q1 - q1')*f
      have hb:b=b':=by linear_combination b₁*h1+b₂*h2 - (b - b')*f
      have ha:a=a':=by
        have zc:(M:ℤ)*q1=a - r*b:=Int.mul_ediv_cancel' j
        have zB:(M:ℤ)*q1'=a' - r*b':=Int.mul_ediv_cancel' zA
        rw [z,hb] at zc; linarith only [zc,zB]
      exact Prod.ext ha hb
    · intro ⟨k1,k2⟩ hk
      have zC:‖(k1:ℝ) • v₁+(k2:ℝ) • v₂‖≤R0:=(mem_filter.mp hk).2
      set q1:ℤ:=k1*a₁+k2*a₂
      set b:ℤ:=k1*b₁+k2*b₂
      set a:ℤ:=q1*(M:ℤ)+r*b
      have A:(k1:ℝ) • v₁+(k2:ℝ) • v₂=(q1:ℝ) • W₁+(b:ℝ) • W₂:=by
        have E:(k1:ℝ)*(a₁:ℝ)+(k2:ℝ)*(a₂:ℝ)=(q1:ℝ):=by exact_mod_cast (rfl:q1=_)
        have F:(k1:ℝ)*(b₁:ℝ)+(k2:ℝ)*(b₂:ℝ)=(b:ℝ):=by exact_mod_cast (rfl:b=_)
        dsimp only [v₁,v₂]
        ext i; fin_cases i<;>simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]<;>
          linear_combination W₁ _*E+W₂ _*F
      have k:(c₁:ℝ)^3*(a:ℝ)^2+(c₂:ℝ)^3*(b:ℝ)^2≤T:=by
        have e:‖(q1:ℝ) • W₁+(b:ℝ) • W₂‖^2=
            (c₁:ℝ)^3*(a:ℝ)^2+(c₂:ℝ)^3*(b:ℝ)^2:=by
          rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
          have h0:((q1:ℝ) • W₁+(b:ℝ) • W₂) 0=(a:ℝ)*s₁:=by
            change (q1:ℝ)*((M:ℝ)*s₁)+(b:ℝ)*((r:ℝ)*s₁)=(a:ℝ)*s₁
            have H:(a:ℝ)=(q1:ℝ)*(M:ℝ)+(r:ℝ)*(b:ℝ):=by exact_mod_cast (rfl:a=_)
            rw [H]; ring
          have h1:((q1:ℝ) • W₁+(b:ℝ) • W₂) 1=s₂*(b:ℝ):=by
            change (q1:ℝ)*0+(b:ℝ)*s₂=s₂*(b:ℝ); ring
          rw [h0,h1,b11,b11,sq_abs,sq_abs,mul_pow,mul_pow,p,q]
          ring
        rw [←e,←A,←m]
        exact pow_le_pow_left₀ (norm_nonneg _) zC 2
      have v:(1:ℝ)≤(c₁:ℝ)^3:= one_le_pow₀ (by exact_mod_cast zd)
      have w:(1:ℝ)≤(c₂:ℝ)^3:= one_le_pow₀ (by exact_mod_cast ze)
      have zD:-(B:ℤ)≤a∧a≤(B:ℤ):=by
        have h1:|(a:ℝ)|≤R0:=by
          have e:(a:ℝ)^2≤R0^2:=by
            nlinarith only [k,m,v,w,sq_nonneg (a:ℝ),sq_nonneg (b:ℝ)]
          rw [←b41]; exact (b15 e).trans_eq (b30 g)
        have zE:a.natAbs≤B:=b102 (by rw [←b178,b179,b180]; exact h1)
        constructor<;>omega
      have zF:-(B:ℤ)≤b∧b≤(B:ℤ):=by
        have h1:|(b:ℝ)|≤R0:=by
          have e:(b:ℝ)^2≤R0^2:=by
            nlinarith only [k,m,v,w,sq_nonneg (a:ℝ),sq_nonneg (b:ℝ)]
          rw [←b41]; exact (b15 e).trans_eq (b30 g)
        have zE:b.natAbs≤B:=b102 (by rw [←b178,b179,b180]; exact h1)
        constructor<;>omega
      have j:(M:ℤ)∣a - r*b:=⟨q1,by dsimp only [a]; ring⟩
      refine ⟨(a,b),mem_filter.mpr ⟨b58.mpr ⟨b51.mpr zD,
        b51.mpr zF⟩,j,k⟩,?_⟩
      dsimp only [fwd]
      have zG:(a - r*b)/(M:ℤ)=q1:=by
        rw [show a - r*b=(M:ℤ)*q1 by dsimp only [a]; ring,
            Int.mul_ediv_cancel_left q1 (by exact_mod_cast (by omega:M≠0))]
      rw [zG]
      ext
      · dsimp only [q1,b]; linear_combination k1*f
      · dsimp only [q1,b]; linear_combination k2*f
  rw [zw]
  exact lattice_Kset_count_approx c d hT l W x zu zv
end BG7
open scoped Classical NumberTheorySymbols
namespace BG7
open Real Finset Set BG5
private lemma exists_sqrt_neg_cube_gen {c₁ c₂ ℓ:ℕ} (hℓ:ℓ.Prime) (d:¬ ℓ∣c₁)
    (hJ:J((-(c₁*c₂:ℤ)) | ℓ)=1):
    ∃ s:ℤ,(ℓ:ℤ)∣(c₁:ℤ)^3*s^2+(c₂:ℤ)^3:=by
  have:Fact ℓ.Prime:=⟨hℓ⟩
  obtain ⟨r,hr⟩:=ZMod.isSquare_of_jacobiSym_eq_one hJ
  have b:r^2= -((c₁:ZMod ℓ)*(c₂:ZMod ℓ)):=by rw [sq]; simpa using hr.symm
  have a:(c₁:ZMod ℓ)≠0:=by rwa [Ne,b165]
  set sZ:ZMod ℓ:=r*(c₂:ZMod ℓ)*((c₁:ZMod ℓ)^2)⁻¹
  refine ⟨(sZ.val:ℤ),?_⟩
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [b167]
  dsimp only [sZ]
  have e:(c₁:ZMod ℓ)^4≠0:=pow_ne_zero 4 a
  have c:(c₁:ZMod ℓ)^3*(r*(c₂:ZMod ℓ)*((c₁:ZMod ℓ)^2)⁻¹)^2+(c₂:ZMod ℓ)^3=
      ((c₁:ZMod ℓ)^3*(c₂:ZMod ℓ)^2*(r^2+(c₁:ZMod ℓ)*(c₂:ZMod ℓ)))/(c₁:ZMod ℓ)^4:=by
    field_simp [a]
  rw [c,b,neg_add_cancel,mul_zero,zero_div]
private lemma crt_int_pair {m₁ m₂:ℕ} (b:0< m₁) (c:0< m₂) (d:m₁.Coprime m₂)
    (r₁ r₂:ℤ):
    ∃ R:ℤ,(m₁:ℤ)∣R - r₁∧(m₂:ℤ)∣R - r₂:=by
  let a₁:ℕ:=(r₁ % (m₁:ℤ)).toNat
  let a₂:ℕ:=(r₂ % (m₂:ℤ)).toNat
  have e:(a₁:ℤ)=r₁ % (m₁:ℤ):=Int.toNat_of_nonneg (Int.emod_nonneg r₁ (by omega))
  have f:(a₂:ℤ)=r₂ % (m₂:ℤ):=Int.toNat_of_nonneg (Int.emod_nonneg r₂ (by omega))
  obtain ⟨cval,g,h⟩:=Nat.chineseRemainder d a₁ a₂
  refine ⟨(cval:ℤ),?_,?_⟩
  · have h1:(cval:ℤ) % (m₁:ℤ)=r₁ % (m₁:ℤ):=by
      have hm:cval % m₁=a₁ % m₁:=g
      have a:a₁< m₁:=by
        have:=Int.emod_lt_of_pos r₁ (by exact_mod_cast b:(0:ℤ)< m₁); omega
      rw [b108 a] at hm
      rw [←b173,hm,e]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1)
  · have h2:(cval:ℤ) % (m₂:ℤ)=r₂ % (m₂:ℤ):=by
      have hm:cval % m₂=a₂ % m₂:=h
      have a:a₂< m₂:=by
        have:=Int.emod_lt_of_pos r₂ (by exact_mod_cast c:(0:ℤ)< m₂); omega
      rw [b108 a] at hm
      rw [←b173,hm,f]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2)
private lemma crt_system_primes_gen {c₁ c₂ m₀:ℕ} (g:0< m₀) {r:ℤ}
    (hr:(m₀:ℤ)∣(c₁:ℤ)^3*r^2+(c₂:ℤ)^3)
    (H:Finset ℕ) (hH:∀ ℓ∈H,ℓ.Prime∧¬ ℓ∣m₀)
    (s:ℕ→ℤ) (hs:∀ ℓ∈H,(ℓ:ℤ)∣(c₁:ℤ)^3*(s ℓ)^2+(c₂:ℤ)^3):
    ∃ R:ℤ,(m₀:ℤ)∣R - r∧(∀ ℓ∈H,(ℓ:ℤ)∣R - s ℓ)∧
      ((m₀*∏ℓ∈H,ℓ:ℕ):ℤ)∣(c₁:ℤ)^3*R^2+(c₂:ℤ)^3:=by
  induction H using b70 with
  | empty=>
    exact ⟨r,by simp,by simp,by simpa using hr⟩
  | @insert q H' hqH ih=>
    have a:=hH q (mem_insert_self q H')
    have b:∀ ℓ∈H',ℓ.Prime∧¬ ℓ∣m₀:=fun ℓ hℓ=>hH ℓ (mem_insert_of_mem hℓ)
    have h:∀ ℓ∈H',(ℓ:ℤ)∣(c₁:ℤ)^3*(s ℓ)^2+(c₂:ℤ)^3:=
      fun ℓ hℓ=>hs ℓ (mem_insert_of_mem hℓ)
    obtain ⟨R',i,j,k⟩:=ih b h
    set M':ℕ:=m₀*∏ℓ∈H',ℓ
    have l:0<M':=b104 g (b61 fun ℓ hℓ=>(b ℓ hℓ).1.pos)
    have e:M'.Coprime q:=by
      refine Nat.Coprime.mul_left ?_ ?_
      · exact (a.1.coprime_iff_not_dvd.mpr a.2).symm
      · exact Nat.Coprime.prod_left fun ℓ hℓ=>
          (b113 (b ℓ hℓ).1 a.1).mpr fun m=>hqH (m ▸ hℓ)
    obtain ⟨R,c,f⟩:=crt_int_pair l a.1.pos e R' (s q)
    refine ⟨R,?_,?_,?_⟩
    · have n:(m₀:ℤ)∣(M':ℤ):=by exact_mod_cast dvd_mul_right m₀ _
      have h1:(m₀:ℤ)∣R - R':=n.trans c
      have h2:R - r=(R - R')+(R' - r):=by ring
      rw [h2]; exact dvd_add h1 i
    · intro ℓ hℓ
      rcases mem_insert.mp hℓ with rfl | hℓ'
      · exact f
      · have o:(ℓ:ℤ)∣(M':ℤ):=by
          exact_mod_cast (b82 _ hℓ').trans (dvd_mul_left _ m₀)
        have h1:(ℓ:ℤ)∣R - R':= o.trans c
        have h2:R - s ℓ=(R - R')+(R' - s ℓ):=by ring
        rw [h2]; exact dvd_add h1 (j ℓ hℓ')
    · rw [b68 hqH,show m₀*(q*∏ℓ∈H',ℓ)=M'*q by dsimp only [M']; ring,
          b101]
      have h1:(M':ℤ)∣(c₁:ℤ)^3*R^2+(c₂:ℤ)^3:=by
        have d:(c₁:ℤ)^3*R^2+(c₂:ℤ)^3=
            (R - R')*((c₁:ℤ)^3*(R+R'))+((c₁:ℤ)^3*R'^2+(c₂:ℤ)^3):=by ring
        rw [d]; exact dvd_add (dvd_mul_of_dvd_left c _) k
      have h2:(q:ℤ)∣(c₁:ℤ)^3*R^2+(c₂:ℤ)^3:=by
        have p:=hs q (mem_insert_self q H')
        have d:(c₁:ℤ)^3*R^2+(c₂:ℤ)^3=
            (R - s q)*((c₁:ℤ)^3*(R+s q))+((c₁:ℤ)^3*(s q)^2+(c₂:ℤ)^3):=by ring
        rw [d]; exact dvd_add (dvd_mul_of_dvd_left f _) p
      have t:IsCoprime (M':ℤ) (q:ℤ):=b128.mpr e
      exact t.mul_dvd h1 h2
private lemma exists_root_set_gen {c₁ c₂ m₀:ℕ} (v:Squarefree m₀)
    (w:∀ q∈m₀.primeFactors,¬ q∣c₁)
    (x:∀ q∈m₀.primeFactors,J((-(c₁*c₂:ℤ)) | q)=1):
    ∃ Rset:Finset ℤ,
      Rset.card≤2^m₀.primeFactors.card∧
      (∀ r∈Rset,(m₀:ℤ)∣(c₁:ℤ)^3*r^2+(c₂:ℤ)^3)∧
      (∀ a b:ℤ,(m₀:ℤ)∣(c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2→
        ∃ r∈Rset,(m₀:ℤ)∣a - r*b):=by
  have y:=b140 v
  suffices h:∀ (S:Finset ℕ),(∀ q∈S,q.Prime∧¬ q∣c₁∧J((-(c₁*c₂:ℤ)) | q)=1)→
      ∃ Rset:Finset ℤ,
        Rset.card≤2^S.card∧
        (∀ r∈Rset,((∏q∈S,q:ℕ):ℤ)∣(c₁:ℤ)^3*r^2+(c₂:ℤ)^3)∧
        (∀ a b:ℤ,((∏q∈S,q:ℕ):ℤ)∣(c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2→
          ∃ r∈Rset,((∏q∈S,q:ℕ):ℤ)∣a - r*b) by
    obtain ⟨Rset,z,m,n⟩:=h m₀.primeFactors fun q hq=>
      ⟨b103 hq,w q hq,x q hq⟩
    rw [y] at m n
    exact ⟨Rset,z,m,n⟩
  intro S
  induction S using b70 with
  | empty=>
    intro _
    exact ⟨{0},by simp,by simp,fun a b _=>⟨0,by simp,by simp⟩⟩
  | @insert q T hqT ih=>
    intro hS
    have d:=(hS q (mem_insert_self q T)).1
    have o:=(hS q (mem_insert_self q T)).2.1
    have A:=(hS q (mem_insert_self q T)).2.2
    have hT:∀ ℓ∈T,ℓ.Prime∧¬ ℓ∣c₁∧J((-(c₁*c₂:ℤ)) | ℓ)=1:=
      fun ℓ hℓ=>hS ℓ (mem_insert_of_mem hℓ)
    obtain ⟨Rset',p,t,B⟩:=ih hT
    obtain ⟨s,hs⟩:=exists_sqrt_neg_cube_gen d o A
    set M':ℕ:=∏ℓ∈T,ℓ
    have f:0<M':=b61 fun ℓ hℓ=>(hT ℓ hℓ).1.pos
    have e:M'.Coprime q:=Nat.Coprime.prod_left fun ℓ hℓ=>
      (b113 (hT ℓ hℓ).1 d).mpr fun E=>hqT (E ▸ hℓ)
    have i:IsCoprime (M':ℤ) (q:ℤ):=b128.mpr e
    let liftPlus:ℤ→ℤ:=fun r'=>(crt_int_pair f d.pos e r' s).choose
    let liftMinus:ℤ→ℤ:=fun r'=>(crt_int_pair f d.pos e r' (-s)).choose
    refine ⟨Rset'.image liftPlus∪Rset'.image liftMinus,?_,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hqT,pow_succ]
      calc (Rset'.image liftPlus∪Rset'.image liftMinus).card
          ≤ (Rset'.image liftPlus).card+(Rset'.image liftMinus).card:=b94 _ _
        _≤Rset'.card+Rset'.card:=add_le_add b71 b71
        _≤2^T.card+2^T.card:=add_le_add p p
        _=2^T.card*2:=by ring
    · intro R hR
      rw [b68 hqT,mul_comm,b101]
      rcases Finset.mem_union.mp hR with hP | hM
      · obtain ⟨r',g,rfl⟩:=b62.mp hP
        have c:=(crt_int_pair f d.pos e r' s).choose_spec
        have h1:(M':ℤ)∣(c₁:ℤ)^3*liftPlus r'^2+(c₂:ℤ)^3:=by
          have hd:(c₁:ℤ)^3*liftPlus r'^2+(c₂:ℤ)^3=
              (liftPlus r' - r')*((c₁:ℤ)^3*(liftPlus r'+r'))+((c₁:ℤ)^3*r'^2+(c₂:ℤ)^3):=by ring
          rw [hd]; exact dvd_add (dvd_mul_of_dvd_left c.1 _) (t r' g)
        have h2:(q:ℤ)∣(c₁:ℤ)^3*liftPlus r'^2+(c₂:ℤ)^3:=by
          have hd:(c₁:ℤ)^3*liftPlus r'^2+(c₂:ℤ)^3=
              (liftPlus r' - s)*((c₁:ℤ)^3*(liftPlus r'+s))+((c₁:ℤ)^3*s^2+(c₂:ℤ)^3):=by ring
          rw [hd]; exact dvd_add (dvd_mul_of_dvd_left c.2 _) hs
        exact i.mul_dvd h1 h2
      · obtain ⟨r',g,rfl⟩:=b62.mp hM
        have c:=(crt_int_pair f d.pos e r' (-s)).choose_spec
        have h1:(M':ℤ)∣(c₁:ℤ)^3*liftMinus r'^2+(c₂:ℤ)^3:=by
          have hd:(c₁:ℤ)^3*liftMinus r'^2+(c₂:ℤ)^3=
              (liftMinus r' - r')*((c₁:ℤ)^3*(liftMinus r'+r'))+((c₁:ℤ)^3*r'^2+(c₂:ℤ)^3):=by ring
          rw [hd]; exact dvd_add (dvd_mul_of_dvd_left c.1 _) (t r' g)
        have h2:(q:ℤ)∣(c₁:ℤ)^3*liftMinus r'^2+(c₂:ℤ)^3:=by
          have hd:(c₁:ℤ)^3*liftMinus r'^2+(c₂:ℤ)^3=
              (liftMinus r' - (-s))*((c₁:ℤ)^3*(liftMinus r'+(-s)))+((c₁:ℤ)^3*s^2+(c₂:ℤ)^3):=by ring
          rw [hd]; exact dvd_add (dvd_mul_of_dvd_left c.2 _) hs
        exact i.mul_dvd h1 h2
    · intro a b hab
      rw [b68 hqT,mul_comm,b101] at hab⊢
      have F:(M':ℤ)∣(c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2:=(dvd_mul_right _ _).trans hab
      have G:(q:ℤ)∣(c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2:=(dvd_mul_left _ _).trans hab
      obtain ⟨r',g,u⟩:=B a b F
      have j:Prime (q:ℤ):=Nat.prime_iff_prime_int.mp d
      have H:¬ (q:ℤ)∣(c₁:ℤ)^3:=fun h=>
        o (by exact_mod_cast j.dvd_of_dvd_pow h)
      have P:(q:ℤ)∣(c₁:ℤ)^3*((a - s*b)*(a+s*b)):=by
        have hd:(c₁:ℤ)^3*((a - s*b)*(a+s*b))=
            ((c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2) - b^2*((c₁:ℤ)^3*s^2+(c₂:ℤ)^3):=by ring
        rw [hd]; exact dvd_sub G (dvd_mul_of_dvd_right hs _)
      have U:(q:ℤ)∣(a - s*b)*(a+s*b):=
        (j.dvd_or_dvd P).resolve_left H
      rcases j.dvd_or_dvd U with h1 | h2
      · refine ⟨liftPlus r',Finset.mem_union_left _ (Finset.mem_image_of_mem _ g),?_⟩
        have c:=(crt_int_pair f d.pos e r' s).choose_spec
        have k:(M':ℤ)∣a - liftPlus r'*b:=by
          have hd:a - liftPlus r'*b=(a - r'*b) - (liftPlus r' - r')*b:=by ring
          rw [hd]; exact dvd_sub u (dvd_mul_of_dvd_left c.1 _)
        have l:(q:ℤ)∣a - liftPlus r'*b:=by
          have hd:a - liftPlus r'*b=(a - s*b) - (liftPlus r' - s)*b:=by ring
          rw [hd]; exact dvd_sub h1 (dvd_mul_of_dvd_left c.2 _)
        exact i.mul_dvd k l
      · refine ⟨liftMinus r',Finset.mem_union_right _ (Finset.mem_image_of_mem _ g),?_⟩
        have c:=(crt_int_pair f d.pos e r' (-s)).choose_spec
        have k:(M':ℤ)∣a - liftMinus r'*b:=by
          have hd:a - liftMinus r'*b=(a - r'*b) - (liftMinus r' - r')*b:=by ring
          rw [hd]; exact dvd_sub u (dvd_mul_of_dvd_left c.1 _)
        have l:(q:ℤ)∣a - liftMinus r'*b:=by
          have hd:a - liftMinus r'*b=(a+s*b) - (liftMinus r' - (-s))*b:=by ring
          rw [hd]; exact dvd_sub h2 (dvd_mul_of_dvd_left c.2 _)
        exact i.mul_dvd k l
private lemma indicator_prime_quad_gen {c₁ c₂ ℓ:ℕ} (hℓ:ℓ.Prime) (q:3≤ℓ)
    (f:¬ ℓ∣c₁) (g:¬ ℓ∣c₂)
    {s:ℤ} (hs:(ℓ:ℤ)∣(c₁:ℤ)^3*s^2+(c₂:ℤ)^3) (a b:ℤ):
    (if (ℓ:ℤ)∣(c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2 then (1:ℝ) else 0)=
      (if (ℓ:ℤ)∣a - s*b then (1:ℝ) else 0)+
      (if (ℓ:ℤ)∣a+s*b then (1:ℝ) else 0) -
      (if (ℓ:ℤ)∣a∧(ℓ:ℤ)∣b then (1:ℝ) else 0):=by
  have c:Prime (ℓ:ℤ):=Nat.prime_iff_prime_int.mp hℓ
  have i:¬ (ℓ:ℤ)∣(c₁:ℤ)^3:=fun h=>
    f (by exact_mod_cast c.dvd_of_dvd_pow h)
  have j:¬ (ℓ:ℤ)∣2*s:=by
    intro h
    rcases c.dvd_or_dvd h with h2 | hs0
    · have:ℓ∣2:=by exact_mod_cast h2
      have:=b109 (by norm_num) this; omega
    · have k:(ℓ:ℤ)∣(c₂:ℤ)^3:=by
        have hd:(c₂:ℤ)^3=((c₁:ℤ)^3*s^2+(c₂:ℤ)^3) - s*((c₁:ℤ)^3*s):=by ring
        rw [hd]; exact dvd_sub hs (dvd_mul_of_dvd_left hs0 _)
      exact g (by exact_mod_cast c.dvd_of_dvd_pow k)
  have d:(ℓ:ℤ)∣(c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2 ↔
      (ℓ:ℤ)∣a - s*b∨(ℓ:ℤ)∣a+s*b:=by
    have hd:(c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2=
        (c₁:ℤ)^3*((a - s*b)*(a+s*b))+b^2*((c₁:ℤ)^3*s^2+(c₂:ℤ)^3):=by ring
    constructor
    · intro h
      have l:(ℓ:ℤ)∣(c₁:ℤ)^3*((a - s*b)*(a+s*b)):=by
        have m:(c₁:ℤ)^3*((a - s*b)*(a+s*b))=
            ((c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2) - b^2*((c₁:ℤ)^3*s^2+(c₂:ℤ)^3):=by ring
        rw [m]; exact dvd_sub h (dvd_mul_of_dvd_right hs _)
      exact c.dvd_or_dvd ((c.dvd_or_dvd l).resolve_left i)
    · intro h
      rw [hd]
      refine dvd_add ?_ (dvd_mul_of_dvd_right hs _)
      refine dvd_mul_of_dvd_right ?_ _
      rcases h with h1 | h2
      · exact dvd_mul_of_dvd_left h1 _
      · exact dvd_mul_of_dvd_right h2 _
  have e:((ℓ:ℤ)∣a - s*b∧(ℓ:ℤ)∣a+s*b) ↔ ((ℓ:ℤ)∣a∧(ℓ:ℤ)∣b):=by
    constructor
    · rintro ⟨h1,h2⟩
      have n:(ℓ:ℤ)∣2*a:=by
        have:2*a=(a - s*b)+(a+s*b):=by ring
        rw [this]; exact dvd_add h1 h2
      have o:(ℓ:ℤ)∣(2*s)*b:=by
        have:(2*s)*b=(a+s*b) - (a - s*b):=by ring
        rw [this]; exact dvd_sub h2 h1
      have ha:(ℓ:ℤ)∣a:=by
        rcases c.dvd_or_dvd n with p | ha
        · have:ℓ∣2:=by exact_mod_cast p
          have:=b109 (by norm_num) this; omega
        · exact ha
      have hb:(ℓ:ℤ)∣b:=(c.dvd_or_dvd o).resolve_left j
      exact ⟨ha,hb⟩
    · rintro ⟨ha,hb⟩
      exact ⟨dvd_sub ha (dvd_mul_of_dvd_right hb _),dvd_add ha (dvd_mul_of_dvd_right hb _)⟩
  by_cases h1:(ℓ:ℤ)∣a - s*b<;>by_cases h2:(ℓ:ℤ)∣a+s*b
  · have hb:(ℓ:ℤ)∣a∧(ℓ:ℤ)∣b:=e.mp ⟨h1,h2⟩
    have hq:(ℓ:ℤ)∣(c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2:=d.mpr (Or.inl h1)
    simp [hq,h1,h2,hb]
  · have hb:¬ ((ℓ:ℤ)∣a∧(ℓ:ℤ)∣b):=fun h=>h2 (e.mpr h).2
    have hq:(ℓ:ℤ)∣(c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2:=d.mpr (Or.inl h1)
    simp [hq,h1,h2,hb]
  · have hb:¬ ((ℓ:ℤ)∣a∧(ℓ:ℤ)∣b):=fun h=>h1 (e.mpr h).1
    have hq:(ℓ:ℤ)∣(c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2:=d.mpr (Or.inr h2)
    simp [hq,h1,h2,hb]
  · have hb:¬ ((ℓ:ℤ)∣a∧(ℓ:ℤ)∣b):=fun h=>h1 (e.mpr h).1
    have hq:¬ (ℓ:ℤ)∣(c₁:ℤ)^3*a^2+(c₂:ℤ)^3*b^2:=fun h=>by
      rcases d.mp h with ha | hb'
      · exact h1 ha
      · exact h2 hb'
    simp [hq,h1,h2,hb]
lemma lattice_congruence_count_approx_gen {c₁ c₂ m₀:ℕ} (ze:1≤ c₁) (o:1≤ c₂)
    (M:1≤ m₀) {r:ℤ}
    (hr:(m₀:ℤ)∣(c₁:ℤ)^3*r^2+(c₂:ℤ)^3)
    {L:Finset ℕ}
    (hL:∀ ℓ∈L,ℓ.Prime∧3≤ℓ∧¬ ℓ∣c₁∧¬ ℓ∣c₂∧¬ ℓ∣m₀∧J((-(c₁*c₂:ℤ)) | ℓ)=1)
    {d:ℕ} (zq:Squarefree d) (zr:d.primeFactors⊆L)
    {T:ℝ} (hT:0≤T):
    let B:=⌊b2 T⌋₊
    let cnt:=((b50 (-(B:ℤ)) (B:ℤ)×ˢ b50 (-(B:ℤ)) (B:ℤ)).filter
      fun ab=>(m₀:ℤ)∣ab.1 - r*ab.2∧
        (d:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2∧
        (c₁:ℝ)^3*(ab.1:ℝ)^2+(c₂:ℝ)^3*(ab.2:ℝ)^2≤T).card
    |(cnt:ℝ) - (Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)))*fS d|≤
      50*(d:ℝ)*(b2 (T/(m₀:ℝ))+1):=by
  intro B cnt
  set S:Finset ℕ:=d.primeFactors
  have hS_info:∀ ℓ∈S,ℓ.Prime∧3≤ℓ∧¬ ℓ∣c₁∧¬ ℓ∣c₂∧¬ ℓ∣m₀∧J((-(c₁*c₂:ℤ)) | ℓ)=1:=
    fun ℓ hℓ=>hL ℓ (zr hℓ)
  let s:ℕ→ℤ:=fun ℓ=>
    if h:ℓ∈S then (exists_sqrt_neg_cube_gen (hS_info ℓ h).1 (hS_info ℓ h).2.2.1 (hS_info ℓ h).2.2.2.2.2).choose else 0
  have hs:∀ ℓ∈S,(ℓ:ℤ)∣(c₁:ℤ)^3*(s ℓ)^2+(c₂:ℤ)^3:=fun ℓ hℓ=>by
    dsimp only [s]; rw [dif_pos hℓ]
    exact (exists_sqrt_neg_cube_gen (hS_info ℓ hℓ).1 (hS_info ℓ hℓ).2.2.1 (hS_info ℓ hℓ).2.2.2.2.2).choose_spec
  let box:Finset (ℤ×ℤ):=b50 (-(B:ℤ)) (B:ℤ)×ˢ b50 (-(B:ℤ)) (B:ℤ)
  let baseSet:Finset (ℤ×ℤ):=box.filter fun ab=>
    (m₀:ℤ)∣ab.1 - r*ab.2∧(c₁:ℝ)^3*(ab.1:ℝ)^2+(c₂:ℝ)^3*(ab.2:ℝ)^2≤T
  let w3:Fin 3→ℝ:=fun c=>if c=2 then -1 else 1
  let E:ℕ→Fin 3→ℤ×ℤ→Prop:=fun ℓ c ab=>
    if c=0 then (ℓ:ℤ)∣ab.1 - s ℓ*ab.2
    else if c=1 then (ℓ:ℤ)∣ab.1+s ℓ*ab.2
    else (ℓ:ℤ)∣ab.1∧(ℓ:ℤ)∣ab.2
  have zf:∏ℓ∈S,ℓ=d:=b140 zq
  have zs:∀ ab:ℤ×ℤ,
      (if (d:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2 then (1:ℝ) else 0)=
      ∑σ:S→Fin 3,
        (∏ℓ:S,w3 (σ ℓ))*
        (if ∀ ℓ:S,E ℓ.1 (σ ℓ) ab then (1:ℝ) else 0):=by
    intro ab
    have zg:(d:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2 ↔
        ∀ ℓ∈S,(ℓ:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2:=by
      constructor
      · intro h ℓ hℓ
        exact (b174.mpr (b116 hℓ)).trans h
      · intro i
        rw [←zf]
        have p:∀ U:Finset ℕ,(∀ ℓ∈U,ℓ.Prime)→
            (∀ ℓ∈U,(ℓ:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2)→
            ((∏ℓ∈U,ℓ:ℕ):ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2:=by
          intro U
          induction U using b70 with
          | empty=>intro _ _; simp
          | @insert q U' hqU ih=>
            intro j hUd
            rw [b68 hqU,b101]
            have v:q.Coprime (∏ℓ∈U',ℓ):=Nat.Coprime.prod_right fun ℓ hℓ=>
              (b113 (j q (mem_insert_self q U')) (j ℓ (mem_insert_of_mem hℓ))).mpr
                fun e=>hqU (e ▸ hℓ)
            exact (b128.mpr v).mul_dvd
              (hUd q (mem_insert_self q U'))
              (ih (fun ℓ hℓ=>j ℓ (mem_insert_of_mem hℓ)) (fun ℓ hℓ=>hUd ℓ (mem_insert_of_mem hℓ)))
        exact p S (fun ℓ hℓ=>(hS_info ℓ hℓ).1) i
    have zt:(if (d:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2 then (1:ℝ) else 0)=
        ∏ℓ∈S,(if (ℓ:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2 then (1:ℝ) else 0):=by
      by_cases z:(d:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2
      · rw [if_pos z]; symm
        exact Finset.prod_eq_one fun ℓ hℓ=>if_pos (zg.mp z ℓ hℓ)
      · rw [if_neg z]
        have zu:∃ ℓ∈S,¬ (ℓ:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2:=by
          by_contra i; push Not at i; exact z (zg.mpr i)
        obtain ⟨ℓ,f,zv⟩:=zu
        symm
        exact Finset.prod_eq_zero f (if_neg zv)
    rw [zt]
    have zw:∀ ℓ∈S,
        (if (ℓ:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2 then (1:ℝ) else 0)=
        ∑c:Fin 3,w3 c*(if E ℓ c ab then (1:ℝ) else 0):=by
      intro ℓ hℓ
      have hi:=hS_info ℓ hℓ
      rw [indicator_prime_quad_gen hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 (hs ℓ hℓ) ab.1 ab.2]
      rw [Fin.sum_univ_three]
      simp only [w3,E,Fin.isValue,Fin.reduceEq,↓reduceIte,one_mul,neg_one_mul]
      ring
    calc ∏ℓ∈S,(if (ℓ:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2 then (1:ℝ) else 0)
        = ∏ℓ∈S,∑c:Fin 3,w3 c*(if E ℓ c ab then (1:ℝ) else 0):=
          b65 rfl zw
      _=∏ℓ:S,∑c:Fin 3,w3 c*(if E ℓ.1 c ab then (1:ℝ) else 0):=
          (Finset.prod_coe_sort S _).symm
      _=∑σ:S→Fin 3,∏ℓ:S,(w3 (σ ℓ)*(if E ℓ.1 (σ ℓ) ab then (1:ℝ) else 0)):=
          Fintype.prod_sum _
      _=∑σ:S→Fin 3,(∏ℓ:S,w3 (σ ℓ))*(if ∀ ℓ:S,E ℓ.1 (σ ℓ) ab then (1:ℝ) else 0):=by
          refine b55 rfl fun σ _=>?_
          rw [b86]
          congr 1
          by_cases i:∀ ℓ:S,E ℓ.1 (σ ℓ) ab
          · rw [if_pos i]; exact Finset.prod_eq_one fun ℓ _=>if_pos (i ℓ)
          · rw [if_neg i]
            push Not at i; obtain ⟨ℓ,hℓ⟩:=i
            exact Finset.prod_eq_zero (b90 ℓ) (if_neg hℓ)
  have zx:(cnt:ℝ)=
      ∑σ:S→Fin 3,
        (∏ℓ:S,w3 (σ ℓ))*
        ((baseSet.filter fun ab=>∀ ℓ:S,E ℓ.1 (σ ℓ) ab).card:ℝ):=by
    have h1:(cnt:ℝ)=∑ab∈baseSet,
        if (d:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2 then (1:ℝ) else 0:=by
      rw [←b64]
      have zy:baseSet.filter (fun ab=>(d:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2)=
          box.filter (fun ab=>(m₀:ℤ)∣ab.1 - r*ab.2∧
            (d:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2∧
            (c₁:ℝ)^3*(ab.1:ℝ)^2+(c₂:ℝ)^3*(ab.2:ℝ)^2≤T):=by
        ext ab; simp only [baseSet,mem_filter]; tauto
      rw [zy,b59,nsmul_eq_mul,mul_one]
    rw [h1,b55 rfl fun ab _=>zs ab,b79]
    refine b55 rfl fun σ _=>?_
    rw [←b53,←b64]; simp
  let mainTerm:(S→Fin 3)→ℝ:=fun σ=>
    (Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)))*
      ∏ℓ:S,(if σ ℓ=2 then (-1:ℝ)/((ℓ.1:ℝ)^2) else 1/(ℓ.1:ℝ))
  have zz:∑σ:S→Fin 3,mainTerm σ=
      (Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)))*fS d:=by
    simp only [mainTerm,←b53]
    congr 1
    rw [←Fintype.prod_sum (fun (ℓ:S) (c:Fin 3)=>
      if c=2 then (-1:ℝ)/((ℓ.1:ℝ)^2) else 1/(ℓ.1:ℝ))]
    unfold fS
    rw [←Finset.prod_coe_sort S]
    refine b65 rfl fun ℓ _=>?_
    rw [Fin.sum_univ_three]
    have zA:(ℓ.1:ℝ)≠0:=b131.mpr (hS_info ℓ.1 ℓ.2).1.ne_zero
    simp only [Fin.isValue,Fin.reduceEq,↓reduceIte]
    field_simp [zA]; ring
  have zB:∀ σ:S→Fin 3,
      |(∏ℓ:S,w3 (σ ℓ))*
        ((baseSet.filter fun ab=>∀ ℓ:S,E ℓ.1 (σ ℓ) ab).card:ℝ) - mainTerm σ|≤
      50*(b2 (T/(m₀:ℝ))+1):=by
    intro σ
    set G:Finset ℕ:=(b80.filter fun ℓ:S=>σ ℓ=2).image Subtype.val
    set H:Finset ℕ:=(b80.filter fun ℓ:S=>σ ℓ≠2).image Subtype.val
    set g:ℕ:=∏ℓ∈G,ℓ
    set h:ℕ:=∏ℓ∈H,ℓ
    have A:G⊆S:=by
      intro x hx; obtain ⟨⟨ℓ,hℓ⟩,_,rfl⟩:=b62.mp hx; exact hℓ
    have k:H⊆S:=by
      intro x hx; obtain ⟨⟨ℓ,hℓ⟩,_,rfl⟩:=b62.mp hx; exact hℓ
    have F:0<g:=b61 fun ℓ hℓ=>(hS_info ℓ (A hℓ)).1.pos
    have zh:0<h:=b61 fun ℓ hℓ=>(hS_info ℓ (k hℓ)).1.pos
    have zC:Disjoint G H:=by
      rw [b73]
      intro x hxG hxH
      obtain ⟨⟨ℓ₁,u10⟩,zD,rfl⟩:=b62.mp hxG
      obtain ⟨⟨ℓ₂,u11⟩,zE,e⟩:=b62.mp hxH
      dsimp only at e; subst e
      exact (mem_filter.mp zE).2 (mem_filter.mp zD).2
    let sH:ℕ→ℤ:=fun ℓ=>if hℓ:ℓ∈S then (if σ ⟨ℓ,hℓ⟩=0 then s ℓ else -s ℓ) else 0
    have zF:∀ ℓ∈H,(ℓ:ℤ)∣(c₁:ℤ)^3*(sH ℓ)^2+(c₂:ℤ)^3:=fun ℓ hℓ=>by
      have f:=k hℓ
      dsimp only [sH]; rw [dif_pos f]
      split_ifs<;>simpa using hs ℓ f
    obtain ⟨R,zi,zj,zG⟩:=crt_system_primes_gen M hr H
      (fun ℓ hℓ=>⟨(hS_info ℓ (k hℓ)).1,(hS_info ℓ (k hℓ)).2.2.2.2.1⟩) sH zF
    set T':ℝ:=T/((g:ℝ)^2)
    have zH:0≤T':=by positivity
    set B':=⌊b2 T'⌋₊
    let N':=((b50 (-(B':ℤ)) (B':ℤ)×ˢ b50 (-(B':ℤ)) (B':ℤ)).filter
      fun ab=>((m₀*h:ℕ):ℤ)∣ab.1 - R*ab.2∧
        (c₁:ℝ)^3*(ab.1:ℝ)^2+(c₂:ℝ)^3*(ab.2:ℝ)^2≤T').card
    have zI:g.Coprime (m₀*h):=by
      refine Nat.Coprime.prod_left fun ℓ hℓ=>?_
      have hi:=hS_info ℓ (A hℓ)
      refine Nat.Coprime.mul_right (hi.1.coprime_iff_not_dvd.mpr hi.2.2.2.2.1) ?_
      exact Nat.Coprime.prod_right fun q hq=>
        (b113 hi.1 (hS_info q (k hq)).1).mpr fun e=>
          b73.mp zC hℓ (e ▸ hq)
    have u12:(1:ℝ)≤(c₁:ℝ)^3:= one_le_pow₀ (by exact_mod_cast ze)
    have u13:(1:ℝ)≤(c₂:ℝ)^3:= one_le_pow₀ (by exact_mod_cast o)
    have zJ:(baseSet.filter fun ab=>∀ ℓ:S,E ℓ.1 (σ ℓ) ab).card=N':=by
      symm
      refine Finset.card_bij (fun ab _=>((g:ℤ)*ab.1,(g:ℤ)*ab.2)) ?_ ?_ ?_
      · intro ⟨a',b'⟩ hab'
        have zk:=mem_filter.mp hab'
        have zl:=zk.2.1
        have P:=zk.2.2
        have V:(0:ℝ)<(g:ℝ):=by exact_mod_cast F
        have zK:(c₁:ℝ)^3*(((g:ℤ)*a':ℤ):ℝ)^2+(c₂:ℝ)^3*(((g:ℤ)*b':ℤ):ℝ)^2≤T:=by
          push_cast
          have h1:(c₁:ℝ)^3*((g:ℝ)*(a':ℝ))^2+(c₂:ℝ)^3*((g:ℝ)*(b':ℝ))^2=
              (g:ℝ)^2*((c₁:ℝ)^3*(a':ℝ)^2+(c₂:ℝ)^3*(b':ℝ)^2):=by ring
          rw [h1]
          have:=(le_div_iff₀ (sq_pos_of_pos V)).mp P
          linarith
        have zL:((g:ℤ)*a',(g:ℤ)*b')∈box:=by
          simp only [box,b58,b51]
          constructor
          · have W:|(((g:ℤ)*a':ℤ):ℝ)|≤b2 T:=by
              have t:(((g:ℤ)*a':ℤ):ℝ)^2≤T:=by
                nlinarith [sq_nonneg (((g:ℤ)*a':ℤ):ℝ),sq_nonneg (((g:ℤ)*b':ℤ):ℝ)]
              rw [←b41]; exact b15 t
            have Y:((g:ℤ)*a').natAbs≤B:=b102 (by rw [←b178,b179,b180]; exact W)
            constructor<;>omega
          · have za:|(((g:ℤ)*b':ℤ):ℝ)|≤b2 T:=by
              have t:(((g:ℤ)*b':ℤ):ℝ)^2≤T:=by
                nlinarith [sq_nonneg (((g:ℤ)*a':ℤ):ℝ),sq_nonneg (((g:ℤ)*b':ℤ):ℝ)]
              rw [←b41]; exact b15 t
            have Y:((g:ℤ)*b').natAbs≤B:=b102 (by rw [←b178,b179,b180]; exact za)
            constructor<;>omega
        have zM:(m₀:ℤ)∣(g:ℤ)*a' - r*((g:ℤ)*b'):=by
          have h1:(m₀:ℤ)∣a' - R*b':=(by exact_mod_cast dvd_mul_right m₀ h:(m₀:ℤ)∣((m₀*h:ℕ):ℤ)).trans zl
          have h2:(m₀:ℤ)∣a' - r*b':=by
            have hd:a' - r*b'=(a' - R*b')+(R - r)*b':=by ring
            rw [hd]; exact dvd_add h1 (dvd_mul_of_dvd_left zi _)
          have h3:(g:ℤ)*a' - r*((g:ℤ)*b')=(g:ℤ)*(a' - r*b'):=by ring
          rw [h3]; exact dvd_mul_of_dvd_right h2 _
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨zL,zM,zK⟩,fun ⟨ℓ,f⟩=>?_⟩
        dsimp only [E]
        by_cases o:σ ⟨ℓ,f⟩=2
        · have zN:ℓ∈G:=b62.mpr ⟨⟨ℓ,f⟩,mem_filter.mpr ⟨b90 _,o⟩,rfl⟩
          have zm:(ℓ:ℤ)∣(g:ℤ):=b174.mpr (b82 _ zN)
          simp only [o,Fin.isValue,Fin.reduceEq,↓reduceIte]
          exact ⟨dvd_mul_of_dvd_left zm _,dvd_mul_of_dvd_left zm _⟩
        · have zn:ℓ∈H:=b62.mpr ⟨⟨ℓ,f⟩,mem_filter.mpr ⟨b90 _,o⟩,rfl⟩
          have zO:(ℓ:ℤ)∣((m₀*h:ℕ):ℤ):=
            b174.mpr ((b82 _ zn).trans (dvd_mul_left _ m₀))
          have h1:(ℓ:ℤ)∣a' - R*b':=zO.trans zl
          have h2:(ℓ:ℤ)∣a' - sH ℓ*b':=by
            have hd:a' - sH ℓ*b'=(a' - R*b')+(R - sH ℓ)*b':=by ring
            rw [hd]; exact dvd_add h1 (dvd_mul_of_dvd_left (zj ℓ zn) _)
          have h3:(ℓ:ℤ)∣(g:ℤ)*a' - sH ℓ*((g:ℤ)*b'):=by
            have:(g:ℤ)*a' - sH ℓ*((g:ℤ)*b')=(g:ℤ)*(a' - sH ℓ*b'):=by ring
            rw [this]; exact dvd_mul_of_dvd_right h2 _
          by_cases l:σ ⟨ℓ,f⟩=0
          · simp only [l,↓reduceIte]
            have u:sH ℓ=s ℓ:=by dsimp only [sH]; rw [dif_pos f,if_pos l]
            rwa [u] at h3
          · have zb:σ ⟨ℓ,f⟩=1:=by
              apply Fin.ext
              have zP:=(σ ⟨ℓ,f⟩).isLt
              have zQ:(σ ⟨ℓ,f⟩).val≠0:=fun h0=>l (Fin.ext h0)
              have zR:(σ ⟨ℓ,f⟩).val≠2:=fun h2=>o (Fin.ext h2)
              omega
            simp only [zb,Fin.isValue,Fin.reduceEq,↓reduceIte]
            have u:sH ℓ= -s ℓ:=by dsimp only [sH]; rw [dif_pos f,if_neg l]
            rw [u] at h3
            simpa [sub_neg_eq_add] using h3
      · intro ⟨a₁,b₁⟩ _ ⟨a₂,b₂⟩ _ hEq
        obtain ⟨h1,h2⟩:=Prod.mk.inj hEq
        have zo:(g:ℤ)≠0:=by exact_mod_cast F.ne'
        exact Prod.ext (mul_left_cancel₀ zo h1) (mul_left_cancel₀ zo h2)
      · intro ⟨a,b⟩ hab
        have h1:=mem_filter.mp hab
        have zp:=mem_filter.mp h1.1
        have hE:=h1.2
        have zS:(g:ℤ)∣a:=by
          have i:∀ ℓ∈G,(ℓ:ℤ)∣a:=fun ℓ hℓ=>by
            obtain ⟨⟨ℓ',w⟩,hf,rfl⟩:=b62.mp hℓ
            have m:=hE ⟨ℓ',w⟩
            have y:σ ⟨ℓ',w⟩=2:=(mem_filter.mp hf).2
            simp only [E,y,Fin.isValue,Fin.reduceEq,↓reduceIte] at m
            exact m.1
          have p:∀ U:Finset ℕ,(∀ ℓ∈U,ℓ.Prime)→(∀ ℓ∈U,(ℓ:ℤ)∣a)→((∏ℓ∈U,ℓ:ℕ):ℤ)∣a:=by
            intro U; induction U using b70 with
            | empty=>intro _ _; simp
            | @insert q U' hqU ih=>
              intro j hUd; rw [b68 hqU,b101]
              have v:q.Coprime (∏ℓ∈U',ℓ):=Nat.Coprime.prod_right fun ℓ hℓ=>
                (b113 (j q (mem_insert_self q U')) (j ℓ (mem_insert_of_mem hℓ))).mpr
                  fun e=>hqU (e ▸ hℓ)
              exact (b128.mpr v).mul_dvd (hUd q (mem_insert_self q U'))
                (ih (fun ℓ hℓ=>j ℓ (mem_insert_of_mem hℓ)) (fun ℓ hℓ=>hUd ℓ (mem_insert_of_mem hℓ)))
          exact p G (fun ℓ hℓ=>(hS_info ℓ (A hℓ)).1) i
        have zT:(g:ℤ)∣b:=by
          have i:∀ ℓ∈G,(ℓ:ℤ)∣b:=fun ℓ hℓ=>by
            obtain ⟨⟨ℓ',w⟩,hf,rfl⟩:=b62.mp hℓ
            have m:=hE ⟨ℓ',w⟩
            have y:σ ⟨ℓ',w⟩=2:=(mem_filter.mp hf).2
            simp only [E,y,Fin.isValue,Fin.reduceEq,↓reduceIte] at m
            exact m.2
          have p:∀ U:Finset ℕ,(∀ ℓ∈U,ℓ.Prime)→(∀ ℓ∈U,(ℓ:ℤ)∣b)→((∏ℓ∈U,ℓ:ℕ):ℤ)∣b:=by
            intro U; induction U using b70 with
            | empty=>intro _ _; simp
            | @insert q U' hqU ih=>
              intro j hUd; rw [b68 hqU,b101]
              have v:q.Coprime (∏ℓ∈U',ℓ):=Nat.Coprime.prod_right fun ℓ hℓ=>
                (b113 (j q (mem_insert_self q U')) (j ℓ (mem_insert_of_mem hℓ))).mpr
                  fun e=>hqU (e ▸ hℓ)
              exact (b128.mpr v).mul_dvd (hUd q (mem_insert_self q U'))
                (ih (fun ℓ hℓ=>j ℓ (mem_insert_of_mem hℓ)) (fun ℓ hℓ=>hUd ℓ (mem_insert_of_mem hℓ)))
          exact p G (fun ℓ hℓ=>(hS_info ℓ (A hℓ)).1) i
        obtain ⟨a',rfl⟩:=zS
        obtain ⟨b',rfl⟩:=zT
        have V:(0:ℝ)<(g:ℝ):=by exact_mod_cast F
        have P:(c₁:ℝ)^3*(a':ℝ)^2+(c₂:ℝ)^3*(b':ℝ)^2≤T':=by
          rw [le_div_iff₀ (sq_pos_of_pos V)]
          have h2:=zp.2.2
          push_cast at h2
          linarith
        have zU:(a',b')∈b50 (-(B':ℤ)) (B':ℤ)×ˢ b50 (-(B':ℤ)) (B':ℤ):=by
          simp only [b58,b51]
          constructor
          · have W:|(a':ℝ)|≤b2 T':=by
              have t:(a':ℝ)^2≤T':=by nlinarith [sq_nonneg (a':ℝ),sq_nonneg (b':ℝ)]
              rw [←b41]; exact b15 t
            have Y:a'.natAbs≤B':=b102 (by rw [←b178,b179,b180]; exact W)
            constructor<;>omega
          · have za:|(b':ℝ)|≤b2 T':=by
              have t:(b':ℝ)^2≤T':=by nlinarith [sq_nonneg (a':ℝ),sq_nonneg (b':ℝ)]
              rw [←b41]; exact b15 t
            have Y:b'.natAbs≤B':=b102 (by rw [←b178,b179,b180]; exact za)
            constructor<;>omega
        have zV:((m₀*h:ℕ):ℤ)∣a' - R*b':=by
          have zW:((m₀*h:ℕ):ℤ)∣(g:ℤ)*(a' - R*b'):=by
            rw [b101]
            have zX:m₀.Coprime h:=Nat.Coprime.prod_right fun ℓ hℓ=>
              ((hS_info ℓ (k hℓ)).1.coprime_iff_not_dvd.mpr (hS_info ℓ (k hℓ)).2.2.2.2.1).symm
            refine (b128.mpr zX).mul_dvd ?_ ?_
            · have zY:(m₀:ℤ)∣(g:ℤ)*a' - r*((g:ℤ)*b'):=zp.2.1
              have hd:(g:ℤ)*(a' - R*b')=((g:ℤ)*a' - r*((g:ℤ)*b')) - (g:ℤ)*(R - r)*b':=by ring
              rw [hd]; exact dvd_sub zY (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right zi _) _)
            · have p:∀ U:Finset ℕ,U⊆H→
                  ((∏ℓ∈U,ℓ:ℕ):ℤ)∣(g:ℤ)*(a' - R*b'):=by
                intro U; induction U using b70 with
                | empty=>intro _; simp
                | @insert q U' hqU ih=>
                  intro zc; rw [b68 hqU,b101]
                  have zd:=zc (mem_insert_self q U')
                  have zZ:q.Coprime (∏ℓ∈U',ℓ):=Nat.Coprime.prod_right fun ℓ hℓ=>
                    (b113 (hS_info q (k zd)).1
                      (hS_info ℓ (k (zc (mem_insert_of_mem hℓ)))).1).mpr fun e=>hqU (e ▸ hℓ)
                  refine (b128.mpr zZ).mul_dvd ?_ (ih fun ℓ hℓ=>zc (mem_insert_of_mem hℓ))
                  obtain ⟨⟨q',n⟩,hf,e⟩:=b62.mp zd
                  dsimp only at e; subst e
                  have y:σ ⟨q',n⟩≠2:=(mem_filter.mp hf).2
                  have m:=hE ⟨q',n⟩
                  have u0:(q':ℤ)∣(g:ℤ)*a' - sH q'*((g:ℤ)*b'):=by
                    by_cases l:σ ⟨q',n⟩=0
                    · simp only [E,l,↓reduceIte] at m
                      have u:sH q'=s q':=by dsimp only [sH]; rw [dif_pos n,if_pos l]
                      rwa [u]
                    · have zb:σ ⟨q',n⟩=1:=by
                        apply Fin.ext
                        have zP:=(σ ⟨q',n⟩).isLt
                        have zQ:(σ ⟨q',n⟩).val≠0:=fun h0=>l (Fin.ext h0)
                        have zR:(σ ⟨q',n⟩).val≠2:=fun h2=>y (Fin.ext h2)
                        omega
                      simp only [E,zb,Fin.isValue,Fin.reduceEq,↓reduceIte] at m
                      have u:sH q'= -s q':=by dsimp only [sH]; rw [dif_pos n,if_neg l]
                      rw [u]; simpa [sub_neg_eq_add] using m
                  have hd:(q':ℤ)∣(g:ℤ)*(a' - R*b'):=by
                    have u1:(g:ℤ)*(a' - R*b')=
                        ((g:ℤ)*a' - sH q'*((g:ℤ)*b')) - (g:ℤ)*(R - sH q')*b':=by ring
                    rw [u1]; exact dvd_sub u0 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (zj q' zd) _) _)
                  exact hd
              exact p H (Subset.refl H)
          exact (b128.mpr zI.symm).dvd_of_dvd_mul_left zW
        exact ⟨(a',b'),mem_filter.mpr ⟨zU,zV,P⟩,rfl⟩
    rw [zJ]
    have u14:=lattice_ellipse_count_approx_gen c₁ c₂ (m₀*h) R T' ze o (b104 M zh) zH zG
    have u2:mainTerm σ=
        (∏ℓ:S,w3 (σ ℓ))*
        (Real.pi*T'/(((m₀*h:ℕ):ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ))):=by
      dsimp only [mainTerm,T']
      have u3:(∏ℓ:S,(if σ ℓ=2 then (-1:ℝ)/((ℓ.1:ℝ)^2) else 1/(ℓ.1:ℝ)))=
          (∏ℓ:S,w3 (σ ℓ))/((g:ℝ)^2*(h:ℝ)):=by
        have u4:(g:ℝ)=∏ℓ∈b80.filter (fun ℓ:S=>σ ℓ=2),(ℓ.1:ℝ):=by
          dsimp only [g]; rw [b123,Finset.prod_image (fun a _ b _ h=>Subtype.ext h)]
        have u5:(h:ℝ)=∏ℓ∈b80.filter (fun ℓ:S=>σ ℓ≠2),(ℓ.1:ℝ):=by
          dsimp only [h]; rw [b123,Finset.prod_image (fun a _ b _ h=>Subtype.ext h)]
        have h1:(∏ℓ:S,(if σ ℓ=2 then (-1:ℝ)/((ℓ.1:ℝ)^2) else 1/(ℓ.1:ℝ)))=
            (∏ℓ:S,w3 (σ ℓ))/
            (∏ℓ:S,(if σ ℓ=2 then ((ℓ.1:ℝ)^2) else (ℓ.1:ℝ))):=by
          rw [←b89]
          refine b65 rfl fun ℓ _=>by dsimp only [w3]; split_ifs<;>rfl
        rw [h1]; congr 1
        rw [←Finset.prod_filter_mul_prod_filter_not b80 (fun ℓ:S=>σ ℓ=2)]
        rw [u4,u5,←Finset.prod_pow]
        congr 1
        · refine b65 rfl fun ℓ hℓ=>by rw [if_pos (mem_filter.mp hℓ).2]
        · refine b65 rfl fun ℓ hℓ=>by rw [if_neg (mem_filter.mp hℓ).2]
      rw [u3,b101 m₀ h]; ring
    rw [u2,←mul_sub,abs_mul]
    have u6:|∏ℓ:S,w3 (σ ℓ)|=1:=by
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one fun ℓ _=>by dsimp only [w3]; split_ifs<;>norm_num
    rw [u6,one_mul]
    have u15:b2 (T'/((m₀*h:ℕ):ℝ))≤b2 (T/(m₀:ℝ)):=by
      refine b15 ?_
      dsimp only [T']
      rw [div_div,b101]
      have u7:(0:ℝ)<(m₀:ℝ):=by exact_mod_cast M
      have u16:(1:ℝ)≤(g:ℝ)^2*(h:ℝ):=by
        have hg1:(1:ℝ)≤(g:ℝ):=by exact_mod_cast F
        have hh1:(1:ℝ)≤(h:ℝ):=by exact_mod_cast zh
        nlinarith
      exact div_le_div_of_nonneg_left hT u7 (by nlinarith)
    linarith
  rw [zx,←zz,←Finset.sum_sub_distrib]
  have u8:(3:ℝ)^S.card≤(d:ℝ):=by
    rw [←zf,b123]
    calc (3:ℝ)^S.card=∏_ℓ∈S,(3:ℝ):=(b77 _).symm
      _≤∏ℓ∈S,(ℓ:ℝ):=b84 (fun _ _=>by norm_num) fun ℓ hℓ=>
          by exact_mod_cast (hS_info ℓ hℓ).2.1
  have u9:(Fintype.card (S→Fin 3):ℝ)=(3:ℝ)^S.card:=by
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]; push_cast; rfl
  calc |∑σ:S→Fin 3,
          ((∏ℓ:S,w3 (σ ℓ))*
            ((baseSet.filter fun ab=>∀ ℓ:S,E ℓ.1 (σ ℓ) ab).card:ℝ) - mainTerm σ)|
      ≤ ∑σ:S→Fin 3,
          |(∏ℓ:S,w3 (σ ℓ))*
            ((baseSet.filter fun ab=>∀ ℓ:S,E ℓ.1 (σ ℓ) ab).card:ℝ) - mainTerm σ|:=
        Finset.abs_sum_le_sum_abs _ _
    _≤∑_σ:S→Fin 3,(50*(b2 (T/(m₀:ℝ))+1)):=
        b54 fun σ _=>zB σ
    _=(3:ℝ)^S.card*(50*(b2 (T/(m₀:ℝ))+1)):=by
        rw [b59,Finset.card_univ,nsmul_eq_mul,u9]
    _≤(d:ℝ)*(50*(b2 (T/(m₀:ℝ))+1)):=
        mul_le_mul_of_nonneg_right u8 (by positivity)
    _=50*(d:ℝ)*(b2 (T/(m₀:ℝ))+1):=by ring
lemma selberg_lattice_upper_gen {c₁ c₂ m₀:ℕ} (l:1≤ c₁) (m:1≤ c₂)
    (n:1≤ m₀) {r:ℤ}
    (hr:(m₀:ℤ)∣(c₁:ℤ)^3*r^2+(c₂:ℤ)^3)
    {L:Finset ℕ}
    (hL:∀ ℓ∈L,ℓ.Prime∧3≤ℓ∧¬ ℓ∣c₁∧¬ ℓ∣c₂∧¬ ℓ∣m₀∧J((-(c₁*c₂:ℤ)) | ℓ)=1)
    {T:ℝ} (hT:0≤T) {D:ℕ} (hD:1≤D):
    let U:=(b50 1 D).filter (fun d=>Squarefree d∧d.primeFactors⊆L)
    let SD:ℝ:=∑e∈U,gS e
    let B:=⌊b2 T⌋₊
    let sifted:=((b50 (-(B:ℤ)) (B:ℤ)×ˢ b50 (-(B:ℤ)) (B:ℤ)).filter
      fun ab=>(m₀:ℤ)∣ab.1 - r*ab.2∧
        (c₁:ℝ)^3*(ab.1:ℝ)^2+(c₂:ℝ)^3*(ab.2:ℝ)^2≤T∧
        ∀ ℓ∈L,¬ (ℓ:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2)
    (sifted.card:ℝ)≤
      (Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)))/SD+
      50*(D:ℝ)^4*(b2 (T/(m₀:ℝ))+1):=by
  intro U SD B sifted
  have o:∀ ℓ∈L,3≤ℓ:=fun ℓ hℓ=>(hL ℓ hℓ).2.1
  obtain ⟨zl,p,f,t⟩:=selberg_diag_and_lam o hD
  let lam:ℕ→ℝ:=fun d=>(muS d/(fS d*SD))*∑e∈U.filter (fun e=>d∣e),gS e
  have u:1∈U:=mem_filter.mpr ⟨b51.mpr ⟨le_rfl,hD⟩,squarefree_one,by simp⟩
  let baseSet:=(b50 (-(B:ℤ)) (B:ℤ)×ˢ b50 (-(B:ℤ)) (B:ℤ)).filter fun ab=>
    (m₀:ℤ)∣ab.1 - r*ab.2∧(c₁:ℝ)^3*(ab.1:ℝ)^2+(c₂:ℝ)^3*(ab.2:ℝ)^2≤T
  have zm:(sifted.card:ℝ)≤
      ∑ab∈baseSet,(∑d∈U.filter (fun d:ℕ=>(d:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2),lam d)^2:=by
    have h1:(sifted.card:ℝ)=∑ab∈baseSet,if ab∈sifted then (1:ℝ) else 0:=by
      rw [←b64]
      have:baseSet.filter (fun ab=>ab∈sifted)=sifted:=by
        ext ab; simp only [mem_filter,baseSet,sifted]; tauto
      rw [this]; simp
    rw [h1]
    refine b54 fun ab _=>?_
    by_cases hs:ab∈sifted
    · rw [if_pos hs]
      have v:U.filter (fun d:ℕ=>(d:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2)={1}:=by
        ext d; simp only [mem_filter,Finset.mem_singleton]
        constructor
        · rintro ⟨g,w⟩
          by_contra x
          have y:0<d:=by have:=(b51.mp (mem_filter.mp g).1).1; omega
          obtain ⟨ℓ,z,i⟩:=Nat.exists_prime_and_dvd x
          have A:ℓ∈L:=(mem_filter.mp g).2.2 (b115.mpr ⟨z,i,y.ne'⟩)
          exact (mem_filter.mp hs).2.2.2 ℓ A ((b174.mpr i).trans w)
        · rintro rfl; exact ⟨u,by simp⟩
      rw [v,Finset.sum_singleton]
      have E:lam 1=1:=p
      rw [E]; norm_num
    · rw [if_neg hs]; positivity
  have zn:∑ab∈baseSet,
        (∑d∈U.filter (fun d:ℕ=>(d:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2),lam d)^2=
      ∑d₁∈U,∑d₂∈U,lam d₁*lam d₂*
        ((baseSet.filter fun ab=>((d₁.lcm d₂:ℕ):ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2).card:ℝ):=by
    have F:∀ ab∈baseSet,
        (∑d∈U.filter (fun d:ℕ=>(d:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2),lam d)^2=
        ∑d₁∈U,∑d₂∈U,
          if ((d₁.lcm d₂:ℕ):ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2 then lam d₁*lam d₂ else 0:=by
      intro ab _
      rw [sq,b87]
      conv_lhs=>rw [b64]
      refine b55 rfl fun d₁ _=>?_
      by_cases h1:(d₁:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2
      · rw [if_pos h1,b53,b64]
        refine b55 rfl fun d₂ _=>?_
        by_cases h2:(d₂:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2
        · rw [if_pos h2,if_pos (Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2)))]
        · rw [if_neg h2,if_neg fun c=>h2 ((b174.mpr (Nat.dvd_lcm_right d₁ d₂)).trans c)]
      · rw [if_neg h1]; symm
        refine b91 fun d₂ _=>?_
        rw [if_neg fun c=>h1 ((b174.mpr (Nat.dvd_lcm_left d₁ d₂)).trans c)]
    rw [b55 rfl F,b79]
    refine b55 rfl fun d₁ _=>?_
    rw [b79]
    refine b55 rfl fun d₂ _=>?_
    rw [←b64]; simp [mul_comm]
  set X:ℝ:=Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ))
  have zo:∑d₁∈U,∑d₂∈U,lam d₁*lam d₂*
        ((baseSet.filter fun ab=>((d₁.lcm d₂:ℕ):ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2).card:ℝ)≤
      X/SD+50*(D:ℝ)^4*(b2 (T/(m₀:ℝ))+1):=by
    have G:∀ d₁∈U,∀ d₂∈U,
        lam d₁*lam d₂*
          ((baseSet.filter fun ab=>((d₁.lcm d₂:ℕ):ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2).card:ℝ)≤
        lam d₁*lam d₂*(X*fS (d₁.lcm d₂))+
          50*(D:ℝ)^2*(b2 (T/(m₀:ℝ))+1):=by
      intro d₁ hd₁ d₂ hd₂
      obtain ⟨j,H,M⟩:=mem_filter.mp hd₁
      obtain ⟨k,P,S⟩:=mem_filter.mp hd₂
      have a:0<d₁:=(b51.mp j).1
      have b:0<d₂:=(b51.mp k).1
      have V:d₁≤D:=(b51.mp j).2
      have W:d₂≤D:=(b51.mp k).2
      have Y:Squarefree (d₁.lcm d₂):=by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro q hqp hq2
        have za:q^2∣d₁.lcm d₂:=by simpa [sq] using hq2
        have zb:q^2∣d₁∨q^2∣d₂:=by
          have:=(Nat.Prime.pow_dvd_iff_le_factorization hqp (Nat.lcm_ne_zero a.ne' b.ne')).mp za
          rw [Nat.factorization_lcm a.ne' b.ne',Finsupp.sup_apply] at this
          rcases le_max_iff.mp this with h | h
          · exact Or.inl ((Nat.Prime.pow_dvd_iff_le_factorization hqp a.ne').mpr h)
          · exact Or.inr ((Nat.Prime.pow_dvd_iff_le_factorization hqp b.ne').mpr h)
        rcases zb with h | h
        · exact absurd (Nat.squarefree_iff_prime_squarefree.mp H q hqp (by simpa [sq] using h)) id
        · exact absurd (Nat.squarefree_iff_prime_squarefree.mp P q hqp (by simpa [sq] using h)) id
      have zc:(d₁.lcm d₂).primeFactors⊆L:=by
        rw [primeFactors_lcm a.ne' b.ne']; exact b98 M S
      have zd:=lattice_congruence_count_approx_gen l m n hr hL Y zc hT
      have ze:baseSet.filter (fun ab=>((d₁.lcm d₂:ℕ):ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2)=
          (b50 (-(B:ℤ)) (B:ℤ)×ˢ b50 (-(B:ℤ)) (B:ℤ)).filter
            (fun ab=>(m₀:ℤ)∣ab.1 - r*ab.2∧
              ((d₁.lcm d₂:ℕ):ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2∧
              (c₁:ℝ)^3*(ab.1:ℝ)^2+(c₂:ℝ)^3*(ab.2:ℝ)^2≤T):=by
        ext ab; simp only [baseSet,mem_filter]; tauto
      rw [ze]
      have zp:((d₁.lcm d₂:ℕ):ℝ)≤(D:ℝ)^2:=by
        have h1:d₁.lcm d₂≤d₁*d₂:=b109 (b104 a b) (Nat.lcm_dvd_mul d₁ d₂)
        have h2:d₁*d₂≤D*D:=b146 V W
        have h3:(d₁.lcm d₂:ℝ)≤((D*D:ℕ):ℝ):=by exact_mod_cast h1.trans h2
        push_cast at h3; linarith
      have zf:|lam d₁*lam d₂|≤1:=by
        rw [abs_mul]
        calc |lam d₁| * |lam d₂|≤1*1:=mul_le_mul (f d₁ hd₁) (f d₂ hd₂) (abs_nonneg _) zero_le_one
          _=1:= one_mul 1
      set cnt:=((b50 (-(B:ℤ)) (B:ℤ)×ˢ b50 (-(B:ℤ)) (B:ℤ)).filter
        fun ab=>(m₀:ℤ)∣ab.1 - r*ab.2∧
          ((d₁.lcm d₂:ℕ):ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2∧
          (c₁:ℝ)^3*(ab.1:ℝ)^2+(c₂:ℝ)^3*(ab.2:ℝ)^2≤T).card
      have zg:|lam d₁*lam d₂*((cnt:ℝ) - X*fS (d₁.lcm d₂))|≤
          50*(D:ℝ)^2*(b2 (T/(m₀:ℝ))+1):=by
        rw [abs_mul]
        calc |lam d₁*lam d₂| * |(cnt:ℝ) - X*fS (d₁.lcm d₂)|
            ≤ 1*(50*((d₁.lcm d₂:ℕ):ℝ)*(b2 (T/(m₀:ℝ))+1)):=
              mul_le_mul zf zd (abs_nonneg _) zero_le_one
          _≤50*(D:ℝ)^2*(b2 (T/(m₀:ℝ))+1):=by
              rw [one_mul]; nlinarith [b18 (T/(m₀:ℝ))]
      have:=le_of_abs_le zg
      linarith
    have zq:(U.card:ℝ)≤(D:ℝ):=by
      have zh:U⊆b50 1 D:=b56 _ _
      have:=b67 zh
      rw [b112] at this
      exact_mod_cast (by omega:U.card≤D)
    calc ∑d₁∈U,∑d₂∈U,lam d₁*lam d₂*
            ((baseSet.filter fun ab=>((d₁.lcm d₂:ℕ):ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2).card:ℝ)
        ≤ ∑d₁∈U,∑d₂∈U,(lam d₁*lam d₂*(X*fS (d₁.lcm d₂))+
            50*(D:ℝ)^2*(b2 (T/(m₀:ℝ))+1)):=
          b54 fun d₁ hd₁=>b54 fun d₂ hd₂=>G d₁ hd₁ d₂ hd₂
      _=X*(∑d₁∈U,∑d₂∈U,lam d₁*lam d₂*fS (d₁.lcm d₂))+
          (U.card:ℝ)*(U.card:ℝ)*(50*(D:ℝ)^2*(b2 (T/(m₀:ℝ))+1)):=by
          simp only [b72,b59,nsmul_eq_mul,b53]
          congr 1
          · refine b55 rfl fun d₁ _=>b55 rfl fun d₂ _=>by ring
          · ring
      _=X/SD+(U.card:ℝ)*(U.card:ℝ)*(50*(D:ℝ)^2*(b2 (T/(m₀:ℝ))+1)):=by
          have zi:∑d₁∈U,∑d₂∈U,lam d₁*lam d₂*fS (d₁.lcm d₂)=SD⁻¹:=t
          rw [zi,←div_eq_mul_inv]
      _≤X/SD+50*(D:ℝ)^4*(b2 (T/(m₀:ℝ))+1):=by
          have zj:(U.card:ℝ)*(U.card:ℝ)≤(D:ℝ)^2:=by nlinarith [b99 (α:=ℝ) U.card]
          have zk:0≤50*(D:ℝ)^2*(b2 (T/(m₀:ℝ))+1):=by positivity
          have zr:=mul_le_mul_of_nonneg_right zj zk
          linarith
  linarith
theorem selberg_quad_upper_gen {c₁ c₂ m₀:ℕ} (f:1≤ c₁) (g:1≤ c₂)
    (i:1≤ m₀) (j:Squarefree m₀)
    (k:∀ q∈m₀.primeFactors,¬ q∣c₁)
    (l:∀ q∈m₀.primeFactors,J((-(c₁*c₂:ℤ)) | q)=1)
    {L:Finset ℕ}
    (hL:∀ ℓ∈L,ℓ.Prime∧3≤ℓ∧¬ ℓ∣c₁∧¬ ℓ∣c₂∧¬ ℓ∣m₀∧J((-(c₁*c₂:ℤ)) | ℓ)=1)
    {T:ℝ} (hT:0≤T) {D:ℕ} (hD:1≤D):
    let U:=(b50 1 D).filter (fun d=>Squarefree d∧d.primeFactors⊆L)
    let SD:ℝ:=∑e∈U,gS e
    let B:=⌊b2 T⌋₊
    let S:=(b50 1 B×ˢ b50 1 B).filter fun ab=>
      m₀∣ab.1^2*c₁^3+ab.2^2*c₂^3∧
      (ab.1:ℝ)^2*(c₁:ℝ)^3+(ab.2:ℝ)^2*(c₂:ℝ)^3≤T∧
      ∀ ℓ∈L,¬ ℓ∣ab.1^2*c₁^3+ab.2^2*c₂^3
    (S.card:ℝ)≤(2:ℝ)^m₀.primeFactors.card*
      ((Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)))/SD+
        50*(D:ℝ)^4*(b2 (T/(m₀:ℝ))+1)):=by
  intro U SD B S
  obtain ⟨Rset,m,n,o⟩:=exists_root_set_gen j k l
  let siftedZ:ℤ→Finset (ℤ×ℤ):=fun r=>
    (b50 (-(B:ℤ)) (B:ℤ)×ˢ b50 (-(B:ℤ)) (B:ℤ)).filter fun ab=>
      (m₀:ℤ)∣ab.1 - r*ab.2∧
      (c₁:ℝ)^3*(ab.1:ℝ)^2+(c₂:ℝ)^3*(ab.2:ℝ)^2≤T∧
      ∀ ℓ∈L,¬ (ℓ:ℤ)∣(c₁:ℤ)^3*ab.1^2+(c₂:ℤ)^3*ab.2^2
  have p:S.image (fun ab:ℕ×ℕ=>((ab.1:ℤ),(ab.2:ℤ)))⊆Rset.biUnion siftedZ:=by
    intro xy hxy
    obtain ⟨⟨a,b⟩,t,rfl⟩:=b62.mp hxy
    have hm:=mem_filter.mp t
    have c:=b58.mp hm.1
    have u:(m₀:ℤ)∣(c₁:ℤ)^3*(a:ℤ)^2+(c₂:ℤ)^3*(b:ℤ)^2:=by
      have h1:(m₀:ℤ)∣(a:ℤ)^2*(c₁:ℤ)^3+(b:ℤ)^2*(c₂:ℤ)^3:=by exact_mod_cast hm.2.1
      simpa [mul_comm] using h1
    obtain ⟨r,v,w⟩:= o (a:ℤ) (b:ℤ) u
    refine Finset.mem_biUnion.mpr ⟨r,v,?_⟩
    have x:(a:ℤ)≤(B:ℤ):=Int.ofNat_le.mpr (b51.mp c.1).2
    have y:(b:ℤ)≤(B:ℤ):=Int.ofNat_le.mpr (b51.mp c.2).2
    refine mem_filter.mpr ⟨b58.mpr ⟨b51.mpr ⟨by omega,x⟩,
      b51.mpr ⟨by omega,y⟩⟩,w,
      by push_cast; linarith [hm.2.2.1],fun ℓ hℓ hd=>hm.2.2.2 ℓ hℓ (b174.mp (by
        push_cast; simpa [mul_comm] using hd))⟩
  have z:S.card=(S.image fun ab:ℕ×ℕ=>((ab.1:ℤ),(ab.2:ℤ))).card:=
    (Finset.card_image_of_injective S fun ⟨a₁,b₁⟩ ⟨a₂,b₂⟩ h=>by
      obtain ⟨h1,h2⟩:=Prod.mk.inj h; exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)).symm
  have A:(S.card:ℝ)≤∑r∈Rset,((siftedZ r).card:ℝ):=by
    have E:S.card≤∑r∈Rset,(siftedZ r).card:=by
      rw [z]; exact (b67 p).trans b81
    exact_mod_cast E
  have F:∀ r∈Rset,((siftedZ r).card:ℝ)≤
      (Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)))/SD+
        50*(D:ℝ)^4*(b2 (T/(m₀:ℝ))+1):=
    fun r hr=>selberg_lattice_upper_gen f g i (n r hr) hL hT hD
  have H:0<SD:=(selberg_diag_and_lam (fun ℓ hℓ=>(hL ℓ hℓ).2.1) hD).1
  have G:0≤(Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)))/SD+
      50*(D:ℝ)^4*(b2 (T/(m₀:ℝ))+1):=by positivity
  calc (S.card:ℝ)≤∑r∈Rset,((siftedZ r).card:ℝ):=A
    _≤∑_r∈Rset,((Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)))/SD+
          50*(D:ℝ)^4*(b2 (T/(m₀:ℝ))+1)):=b54 F
    _=(Rset.card:ℝ)*((Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)))/SD+
          50*(D:ℝ)^4*(b2 (T/(m₀:ℝ))+1)):=by rw [b59,nsmul_eq_mul]
    _≤(2:ℝ)^m₀.primeFactors.card*((Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)))/SD+
          50*(D:ℝ)^4*(b2 (T/(m₀:ℝ))+1)):=
        mul_le_mul_of_nonneg_right (by exact_mod_cast m) G
theorem mertens_lower_Icc (X:ℕ) (hX:2≤X):
    b0 (b0 (X:ℝ)) - 2≤
      ∑p∈(b50 1 X).filter Nat.Prime,(1:ℝ)/(p:ℝ):=by
  have a:b110 (X+1)=(b50 1 X).filter Nat.Prime:=by
    ext p; simp only [b106,mem_filter,b51]
    exact ⟨fun ⟨b,hp⟩=>⟨⟨hp.pos,b133.mp b⟩,hp⟩,
      fun ⟨⟨_,c⟩,hp⟩=>⟨b126 c,hp⟩⟩
  rw [←a]
  exact mertens_lower X hX
theorem selberg_quad_upper_chernoff_gen {c₁ c₂ m₀:ℕ} (a:1≤ c₁) (b:1≤ c₂)
    (c:1≤ m₀) (d:Squarefree m₀)
    (e:∀ q∈m₀.primeFactors,¬ q∣c₁)
    (f:∀ q∈m₀.primeFactors,jacobiSym (-(c₁*c₂:ℤ)) q=1)
    {L:Finset ℕ} {z₀ M D:ℕ} {T:ℝ}
    (hL:∀ ℓ∈L,ℓ.Prime∧3≤ℓ∧¬ ℓ∣c₁∧¬ ℓ∣c₂∧¬ ℓ∣m₀∧jacobiSym (-(c₁*c₂:ℤ)) ℓ=1∧ℓ≤z₀)
    (g:1≤z₀) (hD:1≤D) (h:z₀^M≤D) (hT:0≤T)
    (j:0<(∏ℓ∈L,(1+(2*(ℓ:ℝ) - 1)/(((ℓ:ℝ) - 1)^2))) -
      ((1:ℝ)/2)^M*(∏ℓ∈L,(1+2*((2*(ℓ:ℝ) - 1)/(((ℓ:ℝ) - 1)^2))))):
    let B:=⌊b2 T⌋₊
    let S:=(b50 1 B×ˢ b50 1 B).filter fun ab=>
      m₀∣ab.1^2*c₁^3+ab.2^2*c₂^3∧
      (ab.1:ℝ)^2*(c₁:ℝ)^3+(ab.2:ℝ)^2*(c₂:ℝ)^3≤T∧
      ∀ ℓ∈L,¬ ℓ∣ab.1^2*c₁^3+ab.2^2*c₂^3
    (S.card:ℝ)≤(2:ℝ)^m₀.primeFactors.card*
      ((Real.pi*T/((m₀:ℝ)*((c₁*c₂:ℕ):ℝ)^(3/2:ℝ)))/
        ((∏ℓ∈L,(1+(2*(ℓ:ℝ) - 1)/(((ℓ:ℝ) - 1)^2))) -
          ((1:ℝ)/2)^M*(∏ℓ∈L,(1+2*((2*(ℓ:ℝ) - 1)/(((ℓ:ℝ) - 1)^2)))))+
        50*(D:ℝ)^4*(b2 (T/(m₀:ℝ))+1)):=by
  have i:∀ ℓ∈L,ℓ.Prime∧3≤ℓ∧¬ ℓ∣c₁∧¬ ℓ∣c₂∧¬ ℓ∣m₀∧J((-(c₁*c₂:ℤ)) | ℓ)=1:=
    fun ℓ hℓ=>⟨(hL ℓ hℓ).1,(hL ℓ hℓ).2.1,(hL ℓ hℓ).2.2.1,(hL ℓ hℓ).2.2.2.1,
      (hL ℓ hℓ).2.2.2.2.1,(hL ℓ hℓ).2.2.2.2.2.1⟩
  have h1:=selberg_quad_upper_gen a b c d e f i hT hD
  have h2:=selberg_SD_chernoff_lower (fun ℓ hℓ=>⟨(hL ℓ hℓ).1,(hL ℓ hℓ).2.1⟩) g
    (fun ℓ hℓ=>(hL ℓ hℓ).2.2.2.2.2.2) h
  dsimp only at h1 h2⊢
  refine h1.trans ?_
  gcongr
end BG7
theorem sieveUpper:BG2.H2:=by
  refine ⟨BG7.mertens_lower_Icc,?_⟩
  intro c₁ c₂ m₀ hc1 hc2 hm0_pos hm0_sf hm0_c1 hm0_J L z₀ M D T hL hz0 hD hzMD hT hSD
  exact BG7.selberg_quad_upper_chernoff_gen hc1 hc2 hm0_pos hm0_sf hm0_c1 hm0_J hL hz0 hD hzMD hT hSD
theorem upperBG:BG4.H2:=BG3.main (BG2.main charUpper sieveUpper)
namespace BG1
open Filter Finset
open scoped Classical
private lemma single_le_union_add_overlaps {ι α:Type*} [DecidableEq ι] [DecidableEq α]
    (P:Finset ι) (S:ι→Finset α):
    (∑p∈P,(S p).card)≤
      (P.biUnion S).card+∑p∈P,∑q∈P.erase p,(S p∩S q).card:=by
  induction P using b70 with
  | empty=>simp
  | insert p P hp ih=>
    rw [sum_insert hp,biUnion_insert,sum_insert hp,erase_insert hp]
    have a:(S p∩P.biUnion S).card≤∑q∈P,(S p∩S q).card:=by
      rw [inter_biUnion]
      exact card_biUnion_le
    have b:
        (∑q∈P,∑r∈P.erase q,(S q∩S r).card)≤
          ∑q∈P,∑r∈(insert p P).erase q,(S q∩S r).card:=by
      apply sum_le_sum
      intro q _
      exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase q (subset_insert p P))
        (fun _ _ _=>Nat.zero_le _)
    have c:=card_union_add_card_inter (S p) (P.biUnion S)
    omega
private lemma powerful_sq (u:ℕ):(u^2).Powerful:=by
  intro p hp
  have hd:=(b103 hp).dvd_of_dvd_pow (b116 hp)
  exact pow_dvd_pow_of_dvd hd 2
private lemma powerful_cube_mul_sq (p v:ℕ):(p^3*v^2).Powerful:=by
  intro q hq
  have a:=b103 hq
  rcases a.dvd_mul.mp (b116 hq) with hp | hv
  · have b:q^3∣p^3:=pow_dvd_pow_of_dvd (a.dvd_of_dvd_pow hp) 3
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_of_le_of_pow_dvd (by decide:2≤3) b) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (a.dvd_of_dvd_pow hv) 2) _
private lemma union_card_le (x:ℝ) (P:Finset ℕ) (S:ℕ→Finset ℕ)
    (hP:∀ p∈P,0<p)
    (hS:∀ p n:ℕ,n∈S p→0<n∧(n:ℝ)≤x∧
      ∃ u v:ℕ,0<u∧0<v∧n=u^2+p^3*v^2):
    (P.biUnion S).card≤Erdos1081.A x:=by
  unfold Erdos1081.A
  rw [←Set.ncard_coe_finset]
  apply b170
  · intro n hn
    obtain ⟨p,hp,hn⟩:=mem_biUnion.mp (mem_coe.mp hn)
    obtain ⟨a,b,u,v,hu,hv,c⟩:=hS p n hn
    exact ⟨a,b,u^2,p^3*v^2,pow_pos hu _,
      mul_pos (pow_pos (hP p hp) _) (pow_pos hv _),powerful_sq u,
      powerful_cube_mul_sq p v,c⟩
  · apply (Set.finite_Iic (Nat.floor x)).subset
    intro n hn
    exact b102 hn.2.1
def H1:Prop:=
  ∃ C:ℝ,0<C∧∀ᶠ x:ℝ in atTop,
    let y:=b0 x^((2:ℝ)^((2:ℝ)/3)*b0 2/3)
    let S (p:ℕ):=(Icc 1 (Nat.floor x)).filter fun n=>
      ∃ u v:ℕ,0<u∧0<v∧n=u^2+p^3*v^2
    ∃ (r:ℕ) (P:Finset ℕ),
      (∀ p∈P,p.Prime∧p % 4=r∧p≠2∧y≤p∧(p:ℝ)≤8*y)∧
      x/b0 x^Erdos1081.alpha/b0 (b0 x)^C≤
        ∑p∈P,((S p).card:ℝ)
def H2:Prop:=
  ∀ᶠ x:ℝ in atTop,
    let y:=b0 x^((2:ℝ)^((2:ℝ)/3)*b0 2/3)
    let S (p:ℕ):=(Icc 1 (Nat.floor x)).filter fun n=>
      ∃ u v:ℕ,0<u∧0<v∧n=u^2+p^3*v^2
    ∀ (r:ℕ) (P:Finset ℕ),(∀ p∈P,p.Prime∧p % 4=r∧p≠2∧y≤p∧(p:ℝ)≤8*y)→
      (∑p∈P,∑q∈P.erase p,(((S p)∩(S q)).card:ℝ))≤
        x/b0 x^(Erdos1081.alpha+1/100)
theorem main:H1→H2→BG4.H1:=by
  rintro ⟨C,hC,f⟩ c
  refine ⟨C+1,by linarith,?_⟩
  unfold H2 at c
  have h:∀ᶠ x:ℝ in atTop,2≤b0 (b0 x):=
    (b27.comp b27).eventually (eventually_ge_atTop 2)
  have e:=((isLittleO_log_rpow_rpow_atTop C (by norm_num:(0:ℝ)<1/100)).comp_tendsto
    b27).bound (show 0<(1/2:ℝ) by norm_num)
  filter_upwards [f,c,h,e,eventually_gt_atTop (1:ℝ)] with x f c h e hx
  obtain ⟨r,P,hP,i⟩:=f
  have g:0<x:=by linarith
  have hl:=b8 hx
  have j:0<b0 (b0 x):=by linarith
  let a:=b0 x^Erdos1081.alpha
  let b:=b0 (b0 x)^C
  let d:=b0 x^(1/100:ℝ)
  have ha:0<a:=b4 hl _
  have hb:0<b:=b4 j _
  have hd:0<d:=b4 hl _
  change ‖b‖≤(1/2:ℝ)*‖d‖ at e
  rw [Real.norm_of_nonneg hb.le,Real.norm_of_nonneg hd.le] at e
  let S (p:ℕ):=(Icc 1 (Nat.floor x)).filter fun n=>
    ∃ u v:ℕ,0<u∧0<v∧n=u^2+p^3*v^2
  have hn:(P.biUnion S).card≤Erdos1081.A x:=by
    refine union_card_le x P S (fun p hp=>(hP p hp).1.pos) ?_
    intro p n hn
    obtain ⟨k,l⟩:=mem_filter.mp hn
    obtain ⟨y,m⟩:=mem_Icc.mp k
    exact ⟨by omega,(b118 g.le).1 m,l⟩
  have o:(∑p∈P,((S p).card:ℝ))≤
      (Erdos1081.A x:ℝ)+∑p∈P,∑q∈P.erase p,(((S p)∩(S q)).card:ℝ):=by
    exact_mod_cast (single_le_union_add_overlaps P S).trans (Nat.add_le_add_right hn _)
  specialize c r P hP
  rw [b20 hl] at c
  change (∑p∈P,∑q∈P.erase p,(((S p)∩(S q)).card:ℝ))≤x/(a*d) at c
  have t:x/(a*d)≤x/a/b/2:=by
    rw [div_div,div_div]
    exact (div_le_div_iff_of_pos_left g (mul_pos ha hd) (by positivity)).2 (by gcongr; linarith)
  have w:x/a/(b*b0 (b0 x))≤x/a/b/2:=by
    rw [div_div,div_div,div_div]
    exact (div_le_div_iff_of_pos_left g (by positivity) (by positivity)).2 (by gcongr)
  change x/a/b0 (b0 x)^(C+1)≤(Erdos1081.A x:ℝ)
  rw [b20 j,b23]
  change x/a/b≤∑p∈P,((S p).card:ℝ) at i
  linarith only [w,i,o,c,t]
end BG1
namespace BG0
open Filter Finset
open scoped Classical
variable {X Y:Type*} [DecidableEq Y]
private theorem card_filter_eq_sum_ones (s:Finset X) (p:X→Prop)
    [DecidablePred p]:(s.filter p).card=∑x∈s,if p x then (1:ℕ) else 0:=by
  simpa only [Nat.cast_id] using Finset.natCast_card_filter (R:=ℕ) p s
theorem square_card_le_card_image_mul_equal_pairs (B:Finset X) (f:X→Y):
    B.card^2≤(B.image f).card*
      ((B×ˢ B).filter fun p=>f p.1=f p.2).card:=by
  classical
  let fiberSize:=fun r:Y=>(B.filter fun x=>f x=r).card
  have a:B.card=∑r∈B.image f,fiberSize r:=
    Finset.card_eq_sum_card_image f B
  have b:(B:Set X).MapsTo f (B.image f):=
    fun _ hx=>Finset.mem_image_of_mem f (Finset.mem_coe.mp hx)
  have c:(∑r∈B.image f,fiberSize r^2)=
      ((B×ˢ B).filter fun p=>f p.1=f p.2).card:=by
    calc
      (∑r∈B.image f,fiberSize r^2)=
          ∑r∈B.image f,∑u∈B.filter (fun u=>f u=r),fiberSize (f u):=by
        refine b55 rfl fun r _=>?_
        rw [pow_two]
        exact (Finset.sum_const_nat fun u hu=>
          congrArg (fiberSize) (b52.mp hu).2).symm
      _=∑u∈B,fiberSize (f u):=Finset.sum_fiberwise_of_maps_to b _
      _=((B×ˢ B).filter fun p=>f p.1=f p.2).card:=by
        simp only [fiberSize,card_filter_eq_sum_ones]
        simpa only [eq_comm] using
          (Finset.sum_product B B (fun p=>if f p.1=f p.2 then (1:ℕ) else 0)).symm
  calc
    B.card^2=(∑r∈B.image f,fiberSize r)^2:=congrArg (·^2) a
    _≤(B.image f).card*(∑r∈B.image f,fiberSize r^2):=
      sq_sum_le_card_mul_sum_sq
    _=_:=by rw [c]
end BG0
section
open BG5
namespace BG6
open Finset BigOperators Real Chebyshev
open scoped NumberTheorySymbols
lemma inv_mul_log_le_log_log_diff {m:ℕ} (hm:3≤ m):
    (1:ℝ)/((m:ℝ)*b0 (m:ℝ))≤
      b0 (b0 (m:ℝ)) - b0 (b0 ((m - 1:ℕ):ℝ)):=by
  have f:(3:ℝ)≤ m:=by exact_mod_cast hm
  have g:(2:ℝ)≤(m - 1:ℕ):=by
    have:2≤ m - 1:=by omega
    exact_mod_cast this
  have a:0<b0 (m:ℝ):=b8 (by linarith)
  have b:0<b0 ((m - 1:ℕ):ℝ):=b8 (by linarith)
  have c:(1:ℝ)/(m:ℝ)≤b0 (m:ℝ) - b0 ((m - 1:ℕ):ℝ):=by
    have h:=b12 (div_pos (by linarith:(0:ℝ)<(m - 1:ℕ)) (by linarith:(0:ℝ)< m))
    rw [b28 (by linarith) (by linarith)] at h
    have d:((m - 1:ℕ):ℝ)=(m:ℝ) - 1:=by
      rw [b125 (by omega:1≤ m)]; norm_num
    have e:((m - 1:ℕ):ℝ)/(m:ℝ) - 1= -((1:ℝ)/(m:ℝ)):=by
      rw [d]; field_simp [(by linarith:(m:ℝ)≠0)]; ring
    linarith
  have h2:=b12 (div_pos b a)
  rw [b28 b.ne' a.ne'] at h2
  have h3:(b0 (m:ℝ) - b0 ((m - 1:ℕ):ℝ))/b0 (m:ℝ)≤
      b0 (b0 (m:ℝ)) - b0 (b0 ((m - 1:ℕ):ℝ)):=by
    have e:b0 ((m - 1:ℕ):ℝ)/b0 (m:ℝ) - 1=
        -((b0 (m:ℝ) - b0 ((m - 1:ℕ):ℝ))/b0 (m:ℝ)):=by
      field_simp [a.ne']; ring
    linarith
  have h4:(1:ℝ)/((m:ℝ)*b0 (m:ℝ))≤
      (b0 (m:ℝ) - b0 ((m - 1:ℕ):ℝ))/b0 (m:ℝ):=by
    rw [show (1:ℝ)/((m:ℝ)*b0 (m:ℝ))=((1:ℝ)/(m:ℝ))/b0 (m:ℝ) by ring]
    exact div_le_div_of_nonneg_right c a.le
  linarith
lemma sum_inv_mul_log_le (X:ℕ) (hX:3≤X):
    ∑m∈Icc 3 X,(1:ℝ)/((m:ℝ)*b0 (m:ℝ))≤b0 (b0 (X:ℝ))+1:=by
  have h1:∑m∈Icc 3 X,(1:ℝ)/((m:ℝ)*b0 (m:ℝ))≤
      ∑m∈Icc 3 X,(b0 (b0 (m:ℝ)) - b0 (b0 ((m - 1:ℕ):ℝ))):=
    sum_le_sum fun m hm=>inv_mul_log_le_log_log_diff (mem_Icc.mp hm).1
  have a:∑m∈Icc 3 X,(b0 (b0 (m:ℝ)) - b0 (b0 ((m - 1:ℕ):ℝ)))=
      b0 (b0 (X:ℝ)) - b0 (b0 (2:ℝ)):=by
    obtain ⟨k,rfl⟩:∃ k,X=k+3:=⟨X - 3,by omega⟩
    clear h1 hX
    induction k with
    | zero=>norm_num
    | succ k ih=>
      rw [show k+1+3=(k+3)+1 by omega,sum_Icc_succ_top (by omega),ih]
      simp only [b145]
      ring
  rw [a] at h1
  have b:(1:ℝ)/2<b0 2:=by
    have:=Real.log_two_gt_d9
    linarith
  have c:-b0 (b0 2)≤1:=by
    have h:=b12 (inv_pos.mpr (by linarith:(0:ℝ)<b0 2))
    rw [b45] at h
    have:(b0 2)⁻¹≤2:=by
      rw [inv_eq_one_div,div_le_iff₀ (by linarith:(0:ℝ)<b0 2)]
      linarith
    linarith
  linarith
lemma theta_diff_eq (n:ℕ) (hn:2≤n):
    θ (n:ℝ) - θ ((n - 1:ℕ):ℝ)=if n.Prime then b0 (n:ℝ) else 0:=by
  rw [Chebyshev.theta_eq_sum_Icc,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,Nat.floor_natCast]
  have b:(Icc 0 (n - 1)).filter Nat.Prime⊆(Icc 0 n).filter Nat.Prime:=by
    intro p hp
    simp only [mem_filter,mem_Icc] at hp⊢
    exact ⟨⟨hp.1.1,hp.1.2.trans (Nat.sub_le n 1)⟩,hp.2⟩
  have c:(Icc 0 n).filter Nat.Prime \ (Icc 0 (n - 1)).filter Nat.Prime=
      if n.Prime then {n} else ∅:=by
    ext p
    split_ifs with a
    · simp only [mem_sdiff,mem_filter,mem_Icc,mem_singleton]
      constructor
      · rintro ⟨⟨⟨_,h1⟩,hp⟩,h2⟩
        by_contra d
        exact h2 ⟨⟨Nat.zero_le _,by omega⟩,hp⟩
      · rintro rfl
        exact ⟨⟨⟨Nat.zero_le _,le_rfl⟩,a⟩,fun h=>by omega⟩
    · simp only [mem_sdiff,mem_filter,mem_Icc,notMem_empty,iff_false,not_and]
      rintro ⟨⟨_,h1⟩,hp⟩ h2
      have d:p≠n:=fun e=>a (e ▸ hp)
      exact h2 ⟨Nat.zero_le _,by omega⟩ hp
  rw [←b92 b,add_sub_cancel_right,c]
  split_ifs<;>simp
lemma mertens_upper (X:ℕ) (hX:3≤X):
    ∑p∈b110 (X+1),(1:ℝ)/(p:ℝ)≤2*b0 (b0 (X:ℝ))+8:=by
  have e:b110 (X+1)=(Icc 2 X).filter Nat.Prime:=by
    ext p
    simp only [b106,mem_filter,mem_Icc]
    exact ⟨fun ⟨i,hp⟩=>⟨⟨hp.two_le,b133.mp i⟩,hp⟩,
      fun ⟨⟨_,j⟩,hp⟩=>⟨b126 j,hp⟩⟩
  rw [e]
  let w:ℕ→ℝ:=fun n=>1/((n:ℝ)*b0 (n:ℝ))
  have f:∑p∈(Icc 2 X).filter Nat.Prime,(1:ℝ)/(p:ℝ)=
      ∑n∈Icc 2 X,(θ (n:ℝ) - θ ((n - 1:ℕ):ℝ))*w n:=by
    rw [b64]
    refine sum_congr rfl fun n hn=>?_
    rw [theta_diff_eq n (mem_Icc.mp hn).1]
    split_ifs with l
    · have o:b0 (n:ℝ)≠0:=
        (b8 (by exact_mod_cast l.one_lt)).ne'
      dsimp only [w]
      field_simp [o]
    · simp
  rw [f]
  have q:∑n∈Icc 2 X,(θ (n:ℝ) - θ ((n - 1:ℕ):ℝ))*w n=
      θ (X:ℝ)*w X+∑n∈Icc 2 (X - 1),θ (n:ℝ)*(w n - w (n+1)):=by
    obtain ⟨k,rfl⟩:∃ k,X=k+2:=⟨X - 2,by omega⟩
    clear f e hX
    induction k with
    | zero=>
      have t:θ (1:ℝ)=0:=Chebyshev.theta_eq_zero_of_le_one (by norm_num)
      simp only [Nat.zero_add,Icc_self,sum_singleton,Nat.reduceSub,b121]
      have u:Icc 2 1=∅:=Icc_eq_empty (by omega)
      rw [u,sum_empty,add_zero,t,sub_zero]
    | succ k ih=>
      rw [show k+1+2=(k+2)+1 by omega,sum_Icc_succ_top (by omega),ih]
      rw [show k+2+1 - 1=k+2 by omega,show k+2 - 1=k+1 by omega]
      rw [show Icc 2 (k+2)=insert (k+2) (Icc 2 (k+1)) by
        ext m; simp only [mem_Icc,mem_insert]; omega]
      rw [b74 (by simp)]
      ring
  rw [q]
  have v:b0 4≤3/2:=by
    have h4:b0 4=2*b0 2:=by
      rw [show (4:ℝ)=2^2 by norm_num,b24]; norm_num
    have:=b35
    linarith
  have S:θ (X:ℝ)*w X≤3:=by
    have x:(2:ℝ)≤X:=by exact_mod_cast (by omega:2≤X)
    have y:θ (X:ℝ)≤b0 4*(X:ℝ):=Chebyshev.theta_le_log4_mul_x (by linarith)
    have z:0≤w X:=by
      dsimp only [w]
      have:0<b0 (X:ℝ):=b8 (by linarith)
      positivity
    have h1:θ (X:ℝ)*w X≤(b0 4*(X:ℝ))*w X:=
      mul_le_mul_of_nonneg_right y z
    have A:(1:ℝ)/2<b0 (X:ℝ):=by
      have:=Real.log_two_gt_d9
      have:b0 2≤b0 (X:ℝ):=b3 (by norm_num) x
      linarith
    have d:(b0 4*(X:ℝ))*w X=b0 4/b0 (X:ℝ):=by
      dsimp only [w]
      field_simp [(by linarith:(X:ℝ)≠0),(by linarith:b0 (X:ℝ)≠0)]
    rw [d] at h1
    have:b0 4/b0 (X:ℝ)≤3:=by
      rw [div_le_iff₀ (by linarith:0<b0 (X:ℝ))]
      linarith
    linarith
  have T:∑n∈Icc 2 (X - 1),θ (n:ℝ)*(w n - w (n+1))≤
      (3/2)*(2+b0 (b0 (X:ℝ))+1):=by
    have B:∀ n∈Icc 2 (X - 1),0≤w n - w (n+1):=by
      intro n hn
      have E:(2:ℝ)≤n:=by exact_mod_cast (mem_Icc.mp hn).1
      dsimp only [w]
      rw [sub_nonneg]
      have U:0<b0 (n:ℝ):=b8 (by linarith)
      have V:b0 (n:ℝ)≤b0 ((n+1:ℕ):ℝ):=
        b3 (by linarith) (by push_cast; linarith)
      refine one_div_le_one_div_of_le (by positivity) ?_
      have W:((n+1:ℕ):ℝ)=(n:ℝ)+1:=by push_cast; ring
      nlinarith
    have g:∑n∈Icc 2 (X - 1),θ (n:ℝ)*(w n - w (n+1))≤
        ∑n∈Icc 2 (X - 1),((3/2:ℝ)*(n:ℝ))*(w n - w (n+1)):=by
      refine sum_le_sum fun n hn=>?_
      have c:(0:ℝ)≤n:=b99 n
      have F:θ (n:ℝ)≤(3/2:ℝ)*(n:ℝ):=
        (Chebyshev.theta_le_log4_mul_x c).trans (mul_le_mul_of_nonneg_right v c)
      exact mul_le_mul_of_nonneg_right F (B n hn)
    have G:∑n∈Icc 2 (X - 1),((3/2:ℝ)*(n:ℝ))*(w n - w (n+1))=
        (3/2:ℝ)*∑n∈Icc 2 (X - 1),
          ((1/b0 (n:ℝ) - 1/b0 ((n+1:ℕ):ℝ))+
            1/(((n+1:ℕ):ℝ)*b0 ((n+1:ℕ):ℝ))):=by
      rw [b53]
      refine sum_congr rfl fun n hn=>?_
      have E:(2:ℝ)≤n:=by exact_mod_cast (mem_Icc.mp hn).1
      have H:b0 (n:ℝ)≠0:=(b8 (by linarith)).ne'
      have J:b0 ((n+1:ℕ):ℝ)≠0:=
        (b8 (by push_cast; linarith)).ne'
      have c:(n:ℝ)≠0:=by linarith
      have M:((n+1:ℕ):ℝ)≠0:=by positivity
      dsimp only [w]
      field_simp [H,J,c,M]
      push_cast
      ring
    rw [G,sum_add_distrib] at g
    have Y:∑n∈Icc 2 (X - 1),(1/b0 (n:ℝ) - 1/b0 ((n+1:ℕ):ℝ))≤2:=by
      obtain ⟨k,hk⟩:∃ k,X - 1=k+2:=⟨X - 3,by omega⟩
      rw [hk]
      have d:∑n∈Icc 2 (k+2),(1/b0 (n:ℝ) - 1/b0 ((n+1:ℕ):ℝ))=
          1/b0 2 - 1/b0 ((k+3:ℕ):ℝ):=by
        clear hk
        induction k with
        | zero=>norm_num
        | succ k ih=>
          rw [show k+1+2=(k+2)+1 by omega,sum_Icc_succ_top (by omega),ih]
          rw [show k+2+1+1=k+1+3 by omega,show k+2+1=k+3 by omega]
          ring
      rw [d]
      have A:(1:ℝ)/2<b0 2:=by have:=Real.log_two_gt_d9; linarith
      have h1:1/b0 2≤2:=by rw [div_le_iff₀ (by linarith)]; linarith
      have h2:0≤1/b0 ((k+3:ℕ):ℝ):=by
        have:0<b0 ((k+3:ℕ):ℝ):=b8 (by exact_mod_cast (by omega:1<k+3))
        positivity
      linarith
    have P:∑n∈Icc 2 (X - 1),1/(((n+1:ℕ):ℝ)*b0 ((n+1:ℕ):ℝ))=
        ∑m∈Icc 3 X,(1:ℝ)/((m:ℝ)*b0 (m:ℝ)):=by
      refine b66 (fun n _=>n+1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [mem_Icc] at hn⊢; omega
      · intro a _ b _ h; omega
      · intro m hm; refine ⟨m - 1,?_,by simp only [mem_Icc] at hm; omega⟩
        simp only [mem_Icc] at hm⊢; omega
      · intro n _; rfl
    have za:=sum_inv_mul_log_le X hX
    rw [P] at g
    nlinarith
  have zb:0≤b0 (b0 (X:ℝ)):=by
    have h3:(b1 1:ℝ)≤(X:ℝ):=by
      have:b1 1<3:=b43.trans (by norm_num)
      have:(3:ℝ)≤X:=by exact_mod_cast hX
      linarith
    have h1:(1:ℝ)≤b0 (X:ℝ):=by
      rw [←b21 1]
      exact b3 (b5 1) h3
    exact b16 h1
  linarith
lemma jacobiSym_sum_range_prime {p:ℕ} (hp:p.Prime) (e:p≠2):
    ∑a∈range p,J((a:ℤ) | p)=0:=by
  have:Fact p.Prime:=⟨hp⟩
  obtain ⟨c,hc⟩:=FiniteField.exists_nonsquare (F:=ZMod p) (by
    intro h2
    rw [ZMod.ringChar_zmod_n] at h2
    exact e h2)
  have d:c≠0:=by rintro rfl; exact hc ⟨0,by simp⟩
  set cNat:ℕ:=c.val
  have f:J((cNat:ℤ) | p)= -1:=by
    rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    have:((cNat:ℤ):ZMod p)=c:=by simp [cNat]
    rwa [this]
  have j:Nat.Coprime cNat p:=by
    have g:cNat<p:=c.val_lt
    have i:0< cNat:=b107 fun h=>d (by rw [←b167 c]; simp [cNat,h])
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt i g)).symm
  set S:ℤ:=∑a∈range p,J((a:ℤ) | p)
  have k:-S=S:=by
    calc -S=J((cNat:ℤ) | p)*S:=by rw [f]; ring
      _=∑a∈range p,J(((cNat*a:ℕ):ℤ) | p):=by
            rw [b53]
            refine sum_congr rfl fun a _=>?_
            rw [b101,jacobiSym.mul_left]
      _=∑a∈range p,J((((cNat*a) % p:ℕ):ℤ) | p):=by
            refine sum_congr rfl fun a _=>?_
            rw [jacobiSym.mod_left ((cNat*a:ℕ):ℤ) p]
            rw [←b173]
      _=S:=by
            refine b66 (fun a _=>(cNat*a) % p) ?_ ?_ ?_ ?_
            · intro a _; exact mem_range.mpr (b105 _ hp.pos)
            · intro a₁ ha₁ a₂ ha₂ hEq
              have h1:(c:ZMod p)*(a₁:ZMod p)=(c:ZMod p)*(a₂:ZMod p):=by
                have hz:(((cNat*a₁) % p:ℕ):ZMod p)=(((cNat*a₂) % p:ℕ):ZMod p):=by
                  rw [hEq]
                simp only [b164,b101,cNat,b167] at hz
                exact hz
              have h2:(a₁:ZMod p)=(a₂:ZMod p):=mul_left_cancel₀ d h1
              have h3:=congrArg ZMod.val h2
              rwa [b161 (mem_range.mp ha₁),b161 (mem_range.mp ha₂)] at h3
            · intro b hb
              set a:ZMod p:=c⁻¹*(b:ZMod p)
              refine ⟨a.val,mem_range.mpr a.val_lt,?_⟩
              have h1:(((cNat*a.val) % p:ℕ):ZMod p)=(b:ZMod p):=by
                simp only [b164,b101,cNat,b167,a]
                rw [mul_inv_cancel_left₀ d]
              have h2:=congrArg ZMod.val h1
              rwa [b161 (b105 _ hp.pos),
                b161 (mem_range.mp hb)] at h2
            · intro _ _; rfl
  omega
lemma jacobiSym_sum_range_mul_primes {p q:ℕ} (hp:p.Prime) (hq:q.Prime)
    (d:p≠2) (_hq2:q≠2) (e:p≠q):
    ∑a∈range (p*q),J((a:ℤ) | (p*q))=0:=by
  have b:Nat.Coprime p q:=(b113 hp hq).mpr e
  have f:∑a∈range (p*q),J((a:ℤ) | (p*q))=
      (∑x∈range p,J((x:ℤ) | p))*(∑y∈range q,J((y:ℤ) | q)):=by
    rw [Finset.sum_mul_sum,←Finset.sum_product']
    refine b66 (fun a _=>(a % p,a % q)) ?_ ?_ ?_ ?_
    · intro a _
      exact mem_product.mpr ⟨mem_range.mpr (b105 a hp.pos),mem_range.mpr (b105 a hq.pos)⟩
    · intro a₁ ha₁ a₂ ha₂ hEq
      obtain ⟨h1,h2⟩:=Prod.mk.inj hEq
      have g:a₁ ≡ a₂ [MOD p]:=h1
      have h:a₁ ≡ a₂ [MOD q]:=h2
      have hm:a₁ ≡ a₂ [MOD p*q]:=(Nat.modEq_and_modEq_iff_modEq_mul b).mp ⟨g,h⟩
      rwa [Nat.ModEq,b108 (mem_range.mp ha₁),b108 (mem_range.mp ha₂)] at hm
    · intro ⟨x,y⟩ hxy
      rw [mem_product,mem_range,mem_range] at hxy
      let c:=Nat.chineseRemainder b x y
      refine ⟨c.1 % (p*q),mem_range.mpr (b105 _ (b104 hp.pos hq.pos)),?_⟩
      ext
      · dsimp only
        rw [b134,show c.1 % p=x % p from c.2.1,b108 hxy.1]
      · dsimp only
        rw [b138,show c.1 % q=y % q from c.2.2,b108 hxy.2]
    · intro a _
      rw [jacobiSym.mul_right' (a:ℤ) hp.ne_zero hq.ne_zero]
      congr 1
      · rw [jacobiSym.mod_left (a:ℤ) p,←b173]
      · rw [jacobiSym.mod_left (a:ℤ) q,←b173]
  rw [f,jacobiSym_sum_range_prime hp d,zero_mul]
lemma jacobiSym_partial_sum_bound {p q:ℕ} (hp:p.Prime) (hq:q.Prime)
    (e:p≠2) (f:q≠2) (g:p≠q) (A B:ℕ):
    |(∑n∈Icc A B,(J((n:ℤ) | (p*q)):ℝ))|≤((p*q:ℕ):ℝ):=by
  set Q:=p*q
  have c:0<Q:=b104 hp.pos hq.pos
  have j:∑r∈range Q,(J((r:ℤ) | Q):ℝ)=0:=by
    exact_mod_cast jacobiSym_sum_range_mul_primes hp hq e f g
  have l:∀ k:ℕ,∑r∈range Q,(J(((k+r:ℕ):ℤ) | Q):ℝ)=0:=by
    intro k
    rw [←j]
    refine b66 (fun r _=>(k+r) % Q) ?_ ?_ ?_ ?_
    · intro r _; exact mem_range.mpr (b105 _ c)
    · intro r₁ hr₁ r₂ hr₂ hEq
      have h1:(k+r₁:ZMod Q)=(k+r₂:ZMod Q):=by
        have:=congrArg (fun n:ℕ=>(n:ZMod Q)) hEq
        simpa [b164] using this
      have h2:(r₁:ZMod Q)=(r₂:ZMod Q):=add_left_cancel h1
      have h3:=congrArg ZMod.val h2
      have:NeZero Q:=⟨c.ne'⟩
      rwa [b161 (mem_range.mp hr₁),b161 (mem_range.mp hr₂)] at h3
    · intro b hb
      let r:=(b+Q - k % Q) % Q
      refine ⟨r,mem_range.mpr (b105 _ c),?_⟩
      have h1:((k+r:ℕ):ZMod Q)=(b:ZMod Q):=by
        have x:k % Q<Q:=b105 k c
        have:NeZero Q:=⟨c.ne'⟩
        simp only [b124,r,b164]
        have m:((b+Q - k % Q:ℕ):ZMod Q)=(b:ZMod Q)+(Q:ZMod Q) - ((k % Q:ℕ):ZMod Q):=by
          rw [b125 (by omega:k % Q≤b+Q),b124]
        rw [m,ZMod.natCast_self,add_zero,b164]
        ring
      have:NeZero Q:=⟨c.ne'⟩
      have h2:=congrArg ZMod.val h1
      rw [←b164 (k+r) Q] at h2
      rwa [b161 (b105 _ c),b161 (mem_range.mp hb)] at h2
    · intro r _
      congr 1
      rw [jacobiSym.mod_left ((k+r:ℕ):ℤ) Q,←b173]
  have o:∀ L A:ℕ,|∑i∈range L,(J(((A+i:ℕ):ℤ) | Q):ℝ)|≤(Q:ℝ):=by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih=>
      intro A
      by_cases d:L<Q
      · calc |∑i∈range L,(J(((A+i:ℕ):ℤ) | Q):ℝ)|
            ≤ ∑i∈range L,|(J(((A+i:ℕ):ℤ) | Q):ℝ)|:=abs_sum_le_sum_abs _ _
          _≤∑_i∈range L,(1:ℝ):=by
              refine sum_le_sum fun i _=>?_
              have t:|J(((A+i:ℕ):ℤ) | Q)|≤1:=by
                rcases eq_or_ne (J(((A+i:ℕ):ℤ) | Q)) 0 with h0 | hne
                · rw [h0]; norm_num
                · have u:(((A+i:ℕ):ℤ).gcd Q)=1:=by
                    by_contra hc
                    exact hne ((@jacobiSym.eq_zero_iff_not_coprime _ _ ⟨c.ne'⟩).mpr hc)
                  rcases jacobiSym.eq_one_or_neg_one u with h1 | h1<;>rw [h1]<;>norm_num
              exact_mod_cast t
          _=(L:ℝ):=by simp
          _≤(Q:ℝ):=by exact_mod_cast d.le
      · push Not at d
        have v:∑i∈range L,(J(((A+i:ℕ):ℤ) | Q):ℝ)=
            (∑i∈range Q,(J(((A+i:ℕ):ℤ) | Q):ℝ))+
            (∑i∈range (L - Q),(J((((A+Q)+i:ℕ):ℤ) | Q):ℝ)):=by
          conv_lhs=>rw [show L=Q+(L - Q) by omega,Finset.sum_range_add]
          congr 1
          refine sum_congr rfl fun i _=>?_
          rw [show A+(Q+i)=A+Q+i by omega]
        rw [v,l A,zero_add]
        exact ih (L - Q) (by omega) (A+Q)
  by_cases y:A≤B
  · have w:∑n∈Icc A B,(J((n:ℤ) | Q):ℝ)=
        ∑i∈range (B+1 - A),(J(((A+i:ℕ):ℤ) | Q):ℝ):=by
      refine b66 (fun n _=>n - A) ?_ ?_ ?_ ?_
      · intro n hn; simp only [mem_Icc] at hn; simp only [mem_range]; omega
      · intro a ha b hb h; simp only [mem_Icc] at ha hb; omega
      · intro i hi; refine ⟨A+i,?_,by omega⟩
        simp only [mem_range] at hi; simp only [mem_Icc]; omega
      · intro n hn; simp only [mem_Icc] at hn; congr 2; omega
    rw [w]
    exact o (B+1 - A) A
  · rw [Finset.Icc_eq_empty (by omega),sum_empty,abs_zero]
    positivity
lemma abel_jacobi_sum_le {p q:ℕ} (hp:p.Prime) (hq:q.Prime)
    (t:p≠2) (u:q≠2) (v:p≠q) {σ:ℝ} (hσ:1≤σ) (M:ℕ):
    ∑b∈Icc 1 M,(J((b:ℤ) | (p*q)):ℝ)*(b:ℝ)^(-σ)≤
      2+b0 ((p*q:ℕ):ℝ):=by
  set Q:=p*q
  have i:1≤Q:=b104 hp.pos hq.pos
  have H:0≤b0 (Q:ℝ):=b16 (by exact_mod_cast i)
  have d:∀ b∈Icc 1 M,(J((b:ℤ) | Q):ℝ)*(b:ℝ)^(-σ)≤(1:ℝ)/(b:ℝ):=by
    intro b hb
    have x:(1:ℝ)≤b:=by exact_mod_cast (mem_Icc.mp hb).1
    have hJ:(J((b:ℤ) | Q):ℝ)≤1:=by
      have:NeZero Q:=⟨(b104 hp.pos hq.pos).ne'⟩
      rcases eq_or_ne (J((b:ℤ) | Q)) 0 with h0 | hne
      · simp [h0]
      · have y:((b:ℤ).gcd Q)=1:=by
          by_contra hc; exact hne (jacobiSym.eq_zero_iff_not_coprime.mpr hc)
        rcases jacobiSym.eq_one_or_neg_one y with h1 | h1<;>norm_num [h1]
    have a:(b:ℝ)^(-σ)≤(b:ℝ)^(-1:ℝ):=
      b7 x (by linarith)
    rw [b40,←one_div] at a
    have z:0≤(b:ℝ)^(-σ):=b6 (by linarith) _
    calc (J((b:ℤ) | Q):ℝ)*(b:ℝ)^(-σ)
        ≤ 1*(b:ℝ)^(-σ):=mul_le_mul_of_nonneg_right hJ z
      _=(b:ℝ)^(-σ):= one_mul _
      _≤(1:ℝ)/(b:ℝ):=a
  by_cases c:M≤Q
  · rcases eq_or_ne M 0 with rfl | hM0
    · simp; linarith
    · calc ∑b∈Icc 1 M,(J((b:ℤ) | Q):ℝ)*(b:ℝ)^(-σ)
          ≤ ∑b∈Icc 1 M,(1:ℝ)/(b:ℝ):=sum_le_sum d
        _≤1+b0 (M:ℝ):=harmonic_le_one_add_log M (b107 hM0)
        _≤1+b0 (Q:ℝ):=by
            linarith [b3 (by positivity:(0:ℝ)<M) (by exact_mod_cast c:(M:ℝ)≤Q)]
        _≤2+b0 (Q:ℝ):=by linarith
  · push Not at c
    have e:∑b∈Icc 1 M,(J((b:ℤ) | Q):ℝ)*(b:ℝ)^(-σ)=
        (∑b∈Icc 1 Q,(J((b:ℤ) | Q):ℝ)*(b:ℝ)^(-σ))+
        (∑b∈Icc (Q+1) M,(J((b:ℤ) | Q):ℝ)*(b:ℝ)^(-σ)):=by
      have A:Disjoint (Icc 1 Q) (Icc (Q+1) M):=by
        rw [b73]; intro b h1 h2; simp only [mem_Icc] at h1 h2; omega
      have B:Icc 1 Q∪Icc (Q+1) M=Icc 1 M:=by
        ext b; simp only [mem_union,mem_Icc]; omega
      rw [←Finset.sum_union A,B]
    rw [e]
    have l:∑b∈Icc 1 Q,(J((b:ℤ) | Q):ℝ)*(b:ℝ)^(-σ)≤1+b0 (Q:ℝ):=by
      calc ∑b∈Icc 1 Q,(J((b:ℤ) | Q):ℝ)*(b:ℝ)^(-σ)
          ≤ ∑b∈Icc 1 Q,(1:ℝ)/(b:ℝ):=sum_le_sum fun b hb=>
              d b (mem_Icc.mpr ⟨(mem_Icc.mp hb).1,(mem_Icc.mp hb).2.trans c.le⟩)
        _≤1+b0 (Q:ℝ):=harmonic_le_one_add_log Q i
    let S:ℕ→ℝ:=fun k=>∑j∈Icc (Q+1) k,(J((j:ℤ) | Q):ℝ)
    let w:ℕ→ℝ:=fun b=>(b:ℝ)^(-σ)
    have hS_bound:∀ k,S k≤(Q:ℝ):=fun k=>
      (le_abs_self _).trans (jacobiSym_partial_sum_bound hp hq t u v (Q+1) k)
    have m:∑b∈Icc (Q+1) M,(J((b:ℤ) | Q):ℝ)*w b=
        S M*w M+∑b∈Icc (Q+1) (M - 1),S b*(w b - w (b+1)):=by
      obtain ⟨k,rfl⟩:∃ k,M=Q+1+k:=⟨M - (Q+1),by omega⟩
      clear l e c d hS_bound
      induction k with
      | zero=>
        simp only [Nat.add_zero,Icc_self,sum_singleton]
        have f:Q+1 - 1=Q:=by omega
        rw [f,Icc_eq_empty (by omega:¬ Q+1≤Q),sum_empty,add_zero]
        simp [S]
      | succ k ih=>
        rw [show Q+1+(k+1)=(Q+1+k)+1 by omega,sum_Icc_succ_top (by omega),ih]
        rw [show Q+1+k+1 - 1=Q+1+k by omega]
        have E:S (Q+1+k+1)=S (Q+1+k)+(J(((Q+1+k+1:ℕ):ℤ) | Q):ℝ):=by
          dsimp only [S]
          rw [sum_Icc_succ_top (by omega)]
        rw [E]
        have g:Icc (Q+1) (Q+1+k)=
            insert (Q+1+k) (Icc (Q+1) (Q+1+k - 1)):=by
          ext b; simp only [mem_Icc,mem_insert]; omega
        rw [g,b74 (by simp)]
        ring
    have P:∑b∈Icc (Q+1) M,(J((b:ℤ) | Q):ℝ)*w b≤1:=by
      rw [m]
      have n:0≤w M:=b6 (b99 M) _
      have o:∀ b∈Icc (Q+1) (M - 1),0≤w b - w (b+1):=by
        intro b hb
        dsimp only [w]
        rw [sub_nonneg]
        have h:(0:ℝ)<b:=by
          have:1≤b:=by have:=(mem_Icc.mp hb).1; omega
          exact_mod_cast this
        rw [b34 h.le,b34 (by positivity)]
        exact inv_anti₀ (b4 h _)
          (b32 h.le (by push_cast; linarith) (by linarith))
      have h1:S M*w M+∑b∈Icc (Q+1) (M - 1),S b*(w b - w (b+1))≤
          (Q:ℝ)*w M+∑b∈Icc (Q+1) (M - 1),(Q:ℝ)*(w b - w (b+1)):=by
        refine add_le_add (mul_le_mul_of_nonneg_right (hS_bound M) n) ?_
        exact sum_le_sum fun b hb=>mul_le_mul_of_nonneg_right (hS_bound b) (o b hb)
      have F:(Q:ℝ)*w M+∑b∈Icc (Q+1) (M - 1),(Q:ℝ)*(w b - w (b+1))=
          (Q:ℝ)*w (Q+1):=by
        rw [←b53,←mul_add]
        congr 1
        obtain ⟨k,rfl⟩:∃ k,M=Q+1+k:=⟨M - (Q+1),by omega⟩
        clear h1 o n m l e c d hS_bound
        induction k with
        | zero=>
          simp only [Nat.add_zero]
          have f:Q+1 - 1=Q:=by omega
          rw [f,Icc_eq_empty (by omega:¬ Q+1≤Q),sum_empty,add_zero]
        | succ k ih=>
          rw [show Q+1+(k+1)=(Q+1+k)+1 by omega]
          rw [show Q+1+k+1 - 1=Q+1+k by omega]
          have g:Icc (Q+1) (Q+1+k)=
              insert (Q+1+k) (Icc (Q+1) (Q+1+k - 1)):=by
            ext b; simp only [mem_Icc,mem_insert]; omega
          rw [g,b74 (by simp)]
          linarith
      rw [F] at h1
      have T:(Q:ℝ)*w (Q+1)≤1:=by
        dsimp only [w]
        have G:(1:ℝ)≤(Q+1:ℕ):=by exact_mod_cast (by omega:1≤Q+1)
        have a:((Q+1:ℕ):ℝ)^(-σ)≤((Q+1:ℕ):ℝ)^(-1:ℝ):=
          b7 G (by linarith)
        rw [b40] at a
        have U:=mul_le_mul_of_nonneg_left a (b99 Q)
        have V:(Q:ℝ)*((Q+1:ℕ):ℝ)⁻¹≤1:=by
          rw [←div_eq_mul_inv,div_le_one (by positivity)]
          exact_mod_cast Nat.le_succ Q
        linarith
      linarith
    linarith
lemma rpow_sum_le_one_add_inv {η:ℝ} (hη:0<η) (N:ℕ):
    ∑a∈Icc 1 N,(a:ℝ)^(-(1+η))≤1+1/η:=by
  have c:∀ a∈Icc 2 N,(a:ℝ)^(-(1+η))≤
      (1/η)*(((a - 1:ℕ):ℝ)^(-η) - (a:ℝ)^(-η)):=by
    intro a ha
    have t:(2:ℝ)≤a:=by exact_mod_cast (mem_Icc.mp ha).1
    have b:(0:ℝ)<(a - 1:ℕ):=by
      have:1≤a - 1:=by have:=(mem_Icc.mp ha).1; omega
      exact_mod_cast this
    have f:((a - 1:ℕ):ℝ)=(a:ℝ) - 1:=by
      rw [b125 (by have:=(mem_Icc.mp ha).1; omega:1≤a)]; norm_num
    have g:(1:ℝ)/(a:ℝ)≤b0 ((a:ℝ)/((a - 1:ℕ):ℝ)):=by
      have h:=b12 (div_pos b (by linarith:(0:ℝ)<a))
      rw [b28 b.ne' (by linarith)] at h
      rw [b28 (by linarith) b.ne']
      have u:((a - 1:ℕ):ℝ)/(a:ℝ) - 1= -(1/(a:ℝ)):=by
        rw [f]; field_simp [(by linarith:(a:ℝ)≠0)]; ring
      linarith
    have i:1+η/(a:ℝ)≤((a:ℝ)/((a - 1:ℕ):ℝ))^η:=by
      rw [b25 (div_pos (by linarith) b)]
      have h1:η/(a:ℝ)≤b0 ((a:ℝ)/((a - 1:ℕ):ℝ))*η:=by
        rw [div_eq_mul_inv,mul_comm (b0 _)]
        exact mul_le_mul_of_nonneg_left (by simpa [one_div] using g) hη.le
      linarith [b13 (b0 ((a:ℝ)/((a - 1:ℕ):ℝ))*η)]
    have j:=mul_le_mul_of_nonneg_right i (b6 (by linarith:(0:ℝ)≤a) (-η))
    have l:(1+η/(a:ℝ))*(a:ℝ)^(-η)=(a:ℝ)^(-η)+η*(a:ℝ)^(-(1+η)):=by
      have m:(a:ℝ)^(-(1+η))=(a:ℝ)⁻¹*(a:ℝ)^(-η):=by
        rw [show -(1+η)=(-1:ℝ)+(-η) by ring,b20 (by linarith),b40]
      rw [m,div_eq_mul_inv]
      ring
    have n:((a:ℝ)/((a - 1:ℕ):ℝ))^η*(a:ℝ)^(-η)=((a - 1:ℕ):ℝ)^(-η):=by
      rw [Real.div_rpow (by linarith) b.le,div_mul_eq_mul_div,
        ←b20 (by linarith),add_neg_cancel,Real.rpow_zero,one_div,
        b34 b.le]
    rw [l,n] at j
    rw [one_div_mul_eq_div,le_div_iff₀ hη]
    linarith
  cases N with
  | zero=>simp; positivity
  | succ M=>
    cases M with
    | zero=>simp; positivity
    | succ K=>
      have d:∑a∈Icc 1 (K+2),(a:ℝ)^(-(1+η))=
          1+∑a∈Icc 2 (K+2),(a:ℝ)^(-(1+η)):=by
        have o:Disjoint ({1}:Finset ℕ) (Icc 2 (K+2)):=by
          rw [b73]; intro a h1 h2; simp only [mem_singleton,mem_Icc] at h1 h2; omega
        have p:({1}:Finset ℕ)∪Icc 2 (K+2)=Icc 1 (K+2):=by
          ext a; simp only [mem_union,mem_singleton,mem_Icc]; omega
        rw [←p,Finset.sum_union o,sum_singleton]
        simp
      rw [d]
      have e:=sum_le_sum c
      have q:∑a∈Icc 2 (K+2),
          (1/η)*(((a - 1:ℕ):ℝ)^(-η) - (a:ℝ)^(-η))=
          (1/η)*(1 - ((K+2:ℕ):ℝ)^(-η)):=by
        rw [←b53]
        congr 1
        clear c d e
        induction K with
        | zero=>simp
        | succ k ih=>
          rw [show k+1+2=(k+2)+1 by omega,sum_Icc_succ_top (by omega),ih]
          simp only [b145]
          ring
      rw [q] at e
      have v:(0:ℝ)≤((K+2:ℕ):ℝ)^(-η):=b6 (by positivity) _
      have w:(1/η)*(1 - ((K+2:ℕ):ℝ)^(-η))≤1/η:=by
        have:1 - ((K+2:ℕ):ℝ)^(-η)≤1:=by linarith
        nlinarith [div_pos (by norm_num:(0:ℝ)<1) hη]
      linarith
lemma sum_divisors_jacobiSym_mul (Q:ℕ) {a b:ℕ} (ha:a≠0) (hb:b≠0) (c:a.Coprime b):
    ∑d∈(a*b).divisors,J((d:ℤ) | Q)=
      (∑x∈a.divisors,J((x:ℤ) | Q))*(∑y∈b.divisors,J((y:ℤ) | Q)):=by
  rw [Finset.sum_mul_sum,←Finset.sum_product']
  symm
  refine b66 (fun xy _=>xy.1*xy.2) ?_ ?_ ?_ ?_
  · intro ⟨x,y⟩ hxy
    rw [mem_product,b111,b111] at hxy
    exact b111.mpr ⟨mul_dvd_mul hxy.1.1 hxy.2.1,mul_ne_zero ha hb⟩
  · intro ⟨x₁,y₁⟩ h₁ ⟨x₂,y₂⟩ h₂ hEq
    dsimp only at hEq
    rw [mem_product,b111,b111] at h₁ h₂
    have e:a.Coprime y₁:=c.coprime_dvd_right h₁.2.1
    have f:a.Coprime y₂:=c.coprime_dvd_right h₂.2.1
    have g:x₁=x₂:=by
      have g1:(x₁*y₁).gcd a=x₁:=by
        rw [e.symm.gcd_mul_right_cancel x₁,Nat.gcd_eq_left h₁.1.1]
      have g2:(x₂*y₂).gcd a=x₂:=by
        rw [f.symm.gcd_mul_right_cancel x₂,Nat.gcd_eq_left h₂.1.1]
      rw [←g1,hEq,g2]
    subst g
    have h:0<x₁:=b127 h₁.1.1 (b107 ha)
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left h hEq)
  · intro d hd
    obtain ⟨i,_⟩:=b111.mp hd
    obtain ⟨x,y,hx,hy,rfl⟩:=Nat.dvd_mul.mp i
    exact ⟨(x,y),mem_product.mpr ⟨b111.mpr ⟨hx,ha⟩,b111.mpr ⟨hy,hb⟩⟩,rfl⟩
  · intro ⟨x,y⟩ _; dsimp only; rw [b101,jacobiSym.mul_left]
lemma sum_divisors_jacobiSym_nonneg (Q:ℕ):
    ∀ n:ℕ,0≤∑d∈n.divisors,J((d:ℤ) | Q):=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    obtain ⟨p,hp,e⟩:=Nat.exists_prime_and_dvd hn1
    set k:=n.factorization p
    have f:0<k:=Nat.Prime.factorization_pos_of_dvd hp hn0 e
    set m:=n/p^k
    have g:p^k∣n:=b132 n p
    have c:p^k*m=n:=b119 g
    have l:0< m:=b107 fun h=>hn0 (by rw [←c,h,mul_zero])
    have o:Nat.Coprime (p^k) m:=by
      refine Nat.Coprime.pow_left k ?_
      rw [hp.coprime_iff_not_dvd]
      intro v
      have w:p^(k+1)∣n:=by
        rw [←c,pow_succ]
        exact mul_dvd_mul_left (p^k) v
      have G:k+1≤n.factorization p:=(hp.pow_dvd_iff_le_factorization hn0).mp w
      omega
    have q:m<n:=by
      have x:1<p^k:= one_lt_pow₀ hp.one_lt f.ne'
      calc m=1*m:=(one_mul m).symm
        _<p^k*m:=Nat.mul_lt_mul_of_pos_right x l
        _=n:=c
    have u:∑d∈n.divisors,J((d:ℤ) | Q)=
        (∑a∈(p^k).divisors,J((a:ℤ) | Q))*(∑b∈m.divisors,J((b:ℤ) | Q)):=by
      rw [←c]
      exact sum_divisors_jacobiSym_mul Q (pow_pos hp.pos k).ne' l.ne' o
    rw [u]
    have y:0≤∑a∈(p^k).divisors,J((a:ℤ) | Q):=by
      rw [Nat.divisors_prime_pow hp]
      rw [Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have z:∀ j:ℕ,J(((p^j:ℕ):ℤ) | Q)=(J((p:ℤ) | Q))^j:=by
        intro j; rw [b130,jacobiSym.pow_left]
      simp_rw [z]
      have A:J((p:ℤ) | Q)=0∨J((p:ℤ) | Q)=1∨J((p:ℤ) | Q)= -1:=by
        rcases eq_or_ne Q 0 with rfl | B
        · simp [jacobiSym]
        · have:NeZero Q:=⟨B⟩
          rcases eq_or_ne (J((p:ℤ) | Q)) 0 with h0 | hne
          · exact Or.inl h0
          · have E:((p:ℤ).gcd Q)=1:=by
              by_contra hc; exact hne (jacobiSym.eq_zero_iff_not_coprime.mpr hc)
            exact Or.inr (jacobiSym.eq_one_or_neg_one E)
      rcases A with h0 | h1 | hm1
      · rw [h0]
        refine b76 fun i _=>?_
        cases i<;>simp
      · rw [h1]; simp; positivity
      · rw [hm1]
        clear u c o q g e f hp
        induction k with
        | zero=>simp
        | succ t iht=>
          rcases Nat.even_or_odd t with ⟨r,rfl⟩ | ⟨r,rfl⟩
          · rw [show r+r+1+1=(r+r+1)+1 by omega,b63]
            have H:∑i∈range (r+r+1),(-1:ℤ)^i=1:=by
              clear iht
              induction r with
              | zero=>simp
              | succ s ihs=>
                rw [show s+1+(s+1)+1=(s+s+1)+2 by omega,
                  b63,b63,ihs]
                have h1:(-1:ℤ)^(s+s+1)= -1:=by
                  rw [show s+s+1=2*s+1 by omega,pow_succ,pow_mul]; norm_num
                have h2:(-1:ℤ)^(s+s+1+1)=1:=by
                  rw [show s+s+1+1=2*(s+1) by omega,pow_mul]; norm_num
                linarith
            have F:(-1:ℤ)^(r+r+1)= -1:=by
              rw [show r+r+1=2*r+1 by omega,pow_succ,pow_mul]; norm_num
            linarith
          · rw [show 2*r+1+1+1=(2*r+1+1)+1 by omega,b63]
            have F:(-1:ℤ)^(2*r+1+1)=1:=by
              rw [show 2*r+1+1=2*(r+1) by omega,pow_mul]; norm_num
            linarith
    exact mul_nonneg y (ih m q)
lemma sum_divisors_jacobiSym_prod_primes (Q:ℕ) (T:Finset ℕ) (hT:∀ p∈T,p.Prime):
    ∑d∈(∏p∈T,p).divisors,J((d:ℤ) | Q)=∏p∈T,(1+J((p:ℤ) | Q)):=by
  induction T using b70 with
  | empty=>simp
  | insert p s hps ih=>
    have hp:p.Prime:=hT p (mem_insert_self p s)
    have hs:∀ q∈s,q.Prime:=fun q hq=>hT q (mem_insert_of_mem hq)
    have a:Nat.Coprime p (∏q∈s,q):=by
      refine Nat.Coprime.prod_right fun q hq=>?_
      exact (b113 hp (hs q hq)).mpr (fun b=>hps (b ▸ hq))
    have c:0<∏q∈s,q:=b61 fun q hq=>(hs q hq).pos
    rw [b68 hps,b68 hps,
      sum_divisors_jacobiSym_mul Q hp.ne_zero c.ne' a,
      ih hs,hp.divisors,Finset.sum_pair hp.ne_one.symm]
    simp
lemma sum_one_add_jacobi_div_rpow_le {p q:ℕ} (hp:p.Prime) (hq:q.Prime)
    (o:p≠2) (t:q≠2) (u:p≠q) {η:ℝ} (hη:0<η) (z0:ℕ):
    ∑l∈b110 (z0+1),
        (1+(J((l:ℤ) | (p*q)):ℝ))*(l:ℝ)^(-(1+η))≤
      b0 ((1+1/η)*(2+b0 ((p*q:ℕ):ℝ)))+4:=by
  set Q:=p*q
  set σ:=1+η
  set P:=b110 (z0+1)
  set N:=∏l∈P,l
  have v:1≤N:=Finset.one_le_prod' fun l hl=>(b106.mp hl).2.pos
  have w:1≤Q:=b104 hp.pos hq.pos
  have x:∏l∈P,(1+(1+(J((l:ℤ) | Q):ℝ))*(l:ℝ)^(-σ))=
      ∑T∈P.powerset,((∑d∈(∏l∈T,l).divisors,J((d:ℤ) | Q):ℤ):ℝ)*
        ((∏l∈T,l:ℕ):ℝ)^(-σ):=by
    rw [b97]
    refine sum_congr rfl fun T hT=>?_
    have y:∀ l∈T,l.Prime:=fun l hl=>(b106.mp (mem_powerset.mp hT hl)).2
    rw [b86]
    congr 1
    · exact_mod_cast (sum_divisors_jacobiSym_prod_primes Q T y).symm
    · rw [b123,Real.finsetProd_rpow T (fun l:ℕ=>(l:ℝ)) (fun l _=>b99 l)]
  have z:Set.InjOn (fun T:Finset ℕ=>∏l∈T,l) ↑P.powerset:=by
    intro T₁ h₁ T₂ h₂ hEq
    dsimp only at hEq
    have h1:∀ l∈T₁,l.Prime:=fun l hl=>(b106.mp (mem_powerset.mp h₁ hl)).2
    have h2:∀ l∈T₂,l.Prime:=fun l hl=>(b106.mp (mem_powerset.mp h₂ hl)).2
    ext l
    by_cases hl:l.Prime
    · constructor<;>intro hm
      · have hd:l∣∏m∈T₂,m:=by rw [←hEq]; exact b82 _ hm
        obtain ⟨m,A,g⟩:=(hl.prime.dvd_finsetProd_iff _).mp hd
        rwa [(b147 hl (h2 m A)).mp g]
      · have hd:l∣∏m∈T₁,m:=by rw [hEq]; exact b82 _ hm
        obtain ⟨m,B,g⟩:=(hl.prime.dvd_finsetProd_iff _).mp hd
        rwa [(b147 hl (h1 m B)).mp g]
    · constructor<;>intro hm
      · exact absurd (h1 l hm) hl
      · exact absurd (h2 l hm) hl
  have E:∏l∈P,(1+(1+(J((l:ℤ) | Q):ℝ))*(l:ℝ)^(-σ))≤
      ∑n∈Icc 1 N,((∑d∈n.divisors,J((d:ℤ) | Q):ℤ):ℝ)*(n:ℝ)^(-σ):=by
    rw [x]
    rw [←b85 (f:=fun n:ℕ=>((∑d∈n.divisors,J((d:ℤ) | Q):ℤ):ℝ)*(n:ℝ)^(-σ)) z]
    refine b57 ?_ ?_
    · intro n hn
      obtain ⟨T,hT,rfl⟩:=mem_image.mp hn
      have j:=mem_powerset.mp hT
      have F:1≤∏l∈T,l:=Finset.one_le_prod' fun l hl=>
        (b106.mp (j hl)).2.pos
      have G:(∏l∈T,l)∣N:=by
        dsimp only [N]; rw [←Finset.prod_sdiff j]; exact dvd_mul_left _ _
      exact mem_Icc.mpr ⟨F,b109 v G⟩
    · intro n _ _
      exact mul_nonneg (by exact_mod_cast sum_divisors_jacobiSym_nonneg Q n)
        (b6 (b99 n) _)
  have H:∑n∈Icc 1 N,((∑d∈n.divisors,J((d:ℤ) | Q):ℤ):ℝ)*(n:ℝ)^(-σ)=
      ∑a∈Icc 1 N,(a:ℝ)^(-σ)*∑b∈Icc 1 (N/a),(J((b:ℤ) | Q):ℝ)*(b:ℝ)^(-σ):=by
    have hL:∑n∈Icc 1 N,((∑d∈n.divisors,J((d:ℤ) | Q):ℤ):ℝ)*(n:ℝ)^(-σ)=
        ∑p∈(Icc 1 N).sigma (fun n=>n.divisors),(J((p.2:ℤ) | Q):ℝ)*(p.1:ℝ)^(-σ):=by
      rw [Finset.sum_sigma]
      refine sum_congr rfl fun n _=>?_
      rw [Int.cast_sum,b87]
    have hR:∑a∈Icc 1 N,(a:ℝ)^(-σ)*∑b∈Icc 1 (N/a),(J((b:ℤ) | Q):ℝ)*(b:ℝ)^(-σ)=
        ∑p∈(Icc 1 N).sigma (fun a=>Icc 1 (N/a)),
          ((p.1:ℝ)^(-σ)*((J((p.2:ℤ) | Q):ℝ)*(p.2:ℝ)^(-σ))):=by
      rw [Finset.sum_sigma]
      refine sum_congr rfl fun a _=>b53 _ _ _
    rw [hL,hR]
    symm
    refine b66 (fun p _=>⟨p.1*p.2,p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨a,b⟩ c
      rw [mem_sigma,mem_Icc,mem_Icc] at c
      rw [mem_sigma,mem_Icc,b111]
      refine ⟨⟨b104 c.1.1 c.2.1,?_⟩,dvd_mul_left b a,(b104 c.1.1 c.2.1).ne'⟩
      calc a*b≤a*(N/a):=Nat.mul_le_mul_left a c.2.2
        _≤N:=Nat.mul_div_le N a
    · intro ⟨a₁,b₁⟩ h₁ ⟨a₂,b₂⟩ h₂ hEq
      have hb:b₁=b₂:=by simpa using congrArg Sigma.snd hEq
      subst hb
      have M:a₁*b₁=a₂*b₁:=by simpa using congrArg Sigma.fst hEq
      rw [mem_sigma,mem_Icc,mem_Icc] at h₁
      have ha:a₁=a₂:=Nat.eq_of_mul_eq_mul_right h₁.2.1 M
      subst ha; rfl
    · intro ⟨n,b⟩ hnb
      rw [mem_sigma,mem_Icc,b111] at hnb
      have S:0<b:=b127 hnb.2.1 hnb.1.1
      set a:=n/b
      have c:a*b=n:=b143 hnb.2.1
      have k:0<a:=b107 fun h=>by
        rw [h,zero_mul] at c
        have:1≤n:=hnb.1.1
        omega
      have U:a≤N:=(Nat.div_le_self n b).trans hnb.1.2
      have V:b≤N/a:=by
        rw [Nat.le_div_iff_mul_le k]
        rw [mul_comm,c]
        exact hnb.1.2
      refine ⟨⟨a,b⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨k,U⟩,mem_Icc.mpr ⟨S,V⟩⟩,?_⟩
      simp [c]
    · intro ⟨a,b⟩ c
      dsimp only
      rw [b101,b48 (b99 a) (b99 b)]
      ring
  have W:∑n∈Icc 1 N,((∑d∈n.divisors,J((d:ℤ) | Q):ℤ):ℝ)*(n:ℝ)^(-σ)≤
      (1+1/η)*(2+b0 (Q:ℝ)):=by
    rw [H]
    have h1:∑a∈Icc 1 N,(a:ℝ)^(-σ)*∑b∈Icc 1 (N/a),(J((b:ℤ) | Q):ℝ)*(b:ℝ)^(-σ)≤
        ∑a∈Icc 1 N,(a:ℝ)^(-σ)*(2+b0 (Q:ℝ)):=by
      refine sum_le_sum fun a _=>?_
      exact mul_le_mul_of_nonneg_left (abel_jacobi_sum_le hp hq o t u (by linarith) (N/a))
        (b6 (b99 a) _)
    rw [←b87] at h1
    have Y:0≤2+b0 (Q:ℝ):=by
      have:0≤b0 (Q:ℝ):=b16 (by exact_mod_cast w)
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (rpow_sum_le_one_add_inv hη N) Y)
  have e:∀ l∈P,0≤(1+(J((l:ℤ) | Q):ℝ))*(l:ℝ)^(-σ):=by
    intro l _
    have hJ:-1≤(J((l:ℤ) | Q):ℝ):=by
      have:NeZero Q:=⟨by omega⟩
      rcases eq_or_ne (J((l:ℤ) | Q)) 0 with h0 | hne
      · simp [h0]
      · have i:((l:ℤ).gcd Q)=1:=by
          by_contra hc; exact hne (jacobiSym.eq_zero_iff_not_coprime.mpr hc)
        rcases jacobiSym.eq_one_or_neg_one i with h1 | h1<;>norm_num [h1]
    exact mul_nonneg (by linarith) (b6 (b99 l) _)
  have za:0<∏l∈P,(1+(1+(J((l:ℤ) | Q):ℝ))*(l:ℝ)^(-σ)):=
    b61 fun l hl=>by linarith [e l hl]
  have zb:b0 (∏l∈P,(1+(1+(J((l:ℤ) | Q):ℝ))*(l:ℝ)^(-σ)))≤
      b0 ((1+1/η)*(2+b0 (Q:ℝ))):=
    b3 za (E.trans W)
  rw [Real.log_prod fun l hl=>by linarith [e l hl]] at zb
  have zc:∑l∈P,((1+(J((l:ℤ) | Q):ℝ))*(l:ℝ)^(-σ) -
        ((1+(J((l:ℤ) | Q):ℝ))*(l:ℝ)^(-σ))^2)≤
      ∑l∈P,b0 (1+(1+(J((l:ℤ) | Q):ℝ))*(l:ℝ)^(-σ)):=
    sum_le_sum fun l hl=>sub_sq_le_log_one_add (e l hl)
  rw [sum_sub_distrib] at zc
  have zj:∑l∈P,((1+(J((l:ℤ) | Q):ℝ))*(l:ℝ)^(-σ))^2≤4:=by
    calc ∑l∈P,((1+(J((l:ℤ) | Q):ℝ))*(l:ℝ)^(-σ))^2
        ≤ ∑l∈P,4*((1:ℝ)/((l:ℝ)^2)):=by
            refine sum_le_sum fun l hl=>?_
            have zk:(2:ℝ)≤l:=by exact_mod_cast (b106.mp hl).2.two_le
            have hJ:(J((l:ℤ) | Q):ℝ)≤1:=by
              have:NeZero Q:=⟨by omega⟩
              rcases eq_or_ne (J((l:ℤ) | Q)) 0 with h0 | hne
              · simp [h0]
              · have i:((l:ℤ).gcd Q)=1:=by
                  by_contra hc; exact hne (jacobiSym.eq_zero_iff_not_coprime.mpr hc)
                rcases jacobiSym.eq_one_or_neg_one i with h1 | h1<;>norm_num [h1]
            have zd:(l:ℝ)^(-σ)≤(1:ℝ)/(l:ℝ):=by
              have h1:=b7 (by linarith:(1:ℝ)≤l) (by linarith:-σ≤ -1)
              rwa [b40,←one_div] at h1
            have ze:(1+(J((l:ℤ) | Q):ℝ))*(l:ℝ)^(-σ)≤2*((1:ℝ)/(l:ℝ)):=by
              have zf:0≤(l:ℝ)^(-σ):=b6 (by linarith) _
              calc (1+(J((l:ℤ) | Q):ℝ))*(l:ℝ)^(-σ)
                  ≤ 2*(l:ℝ)^(-σ):=mul_le_mul_of_nonneg_right (by linarith) zf
                _≤2*((1:ℝ)/(l:ℝ)):=mul_le_mul_of_nonneg_left zd (by norm_num)
            have zg:=sq_le_sq' (by linarith [e l hl]) ze
            calc ((1+(J((l:ℤ) | Q):ℝ))*(l:ℝ)^(-σ))^2
                ≤ (2*((1:ℝ)/(l:ℝ)))^2:=zg
              _=4*((1:ℝ)/((l:ℝ)^2)):=by ring
      _=4*∑l∈P,(1:ℝ)/((l:ℝ)^2):=by rw [←b53]
      _≤4*∑n∈Icc 2 z0,(1:ℝ)/((n:ℝ)^2):=by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _=>by positivity)
            intro l hl
            have ⟨zh,zi⟩:=b106.mp hl
            exact mem_Icc.mpr ⟨zi.two_le,b133.mp zh⟩
      _≤4*1:=mul_le_mul_of_nonneg_left (inv_sq_sum_le_one z0) (by norm_num)
      _=4:=mul_one 4
  linarith
lemma jacobiSym_neg_mul_eq {p q l:ℕ} (a:p % 4=q % 4) (b:q % 4=1∨q % 4=3)
    (c:Odd l):
    J((-(p:ℤ)) | l)*J((-(q:ℤ)) | l)=J((l:ℤ) | (p*q)):=by
  have d:(p*q) % 4=1:=by
    rcases b with b|b <;> rw [Nat.mul_mod,a,b]
  calc J((-(p:ℤ)) | l)*J((-(q:ℤ)) | l)
      = J((-(p:ℤ))*(-(q:ℤ)) | l):=(jacobiSym.mul_left _ _ _).symm
    _=J(((p*q:ℕ):ℤ) | l):=by push_cast; ring_nf
    _=J((l:ℤ) | (p*q)):=jacobiSym.quadratic_reciprocity_one_mod_four d c
end BG6
namespace BG7
open Finset BigOperators Real
open scoped NumberTheorySymbols
def badPairs (p d:ℕ):Finset (ℕ×ℕ):=
  (range d×ˢ range d).filter (fun ab=>d∣ab.1^2+p^3*ab.2^2)
lemma dvd_quad_iff_mod_mem_badPairs (p:ℕ) {d:ℕ} (hd:0<d) (a b:ℕ):
    d∣a^2+p^3*b^2 ↔ (a % d,b % d)∈badPairs p d:=by
  unfold badPairs
  rw [mem_filter,mem_product,mem_range,mem_range]
  have c:(a^2+p^3*b^2) % d=((a % d)^2+p^3*(b % d)^2) % d:=by
    simp only [Nat.add_mod,Nat.mul_mod,Nat.pow_mod,Nat.mod_mod]
  constructor
  · intro h
    refine ⟨⟨b105 a hd,b105 b hd⟩,?_⟩
    exact Nat.dvd_of_mod_eq_zero (by rw [←c]; exact Nat.mod_eq_zero_of_dvd h)
  · rintro ⟨_,h⟩
    exact Nat.dvd_of_mod_eq_zero (by rw [c]; exact Nat.mod_eq_zero_of_dvd h)
lemma badPairs_card_prime {p l:ℕ} (hl:l.Prime) (F:l≠2) (k:¬ l∣p)
    (hJ:J((-(p:ℤ)) | l)=1):
    (badPairs p l).card=2*l - 1:=by
  have:Fact l.Prime:=⟨hl⟩
  let S:Finset (ZMod l×ZMod l):=
    b80.filter (fun ab=>ab.1^2+(p:ZMod l)^3*ab.2^2=0)
  have m:(badPairs p l).card=S.card:=by
    refine Finset.card_bij (fun ab _=>((ab.1:ZMod l),(ab.2:ZMod l))) ?_ ?_ ?_
    · intro ⟨a,b⟩ hab
      rw [badPairs,mem_filter,mem_product,mem_range,mem_range] at hab
      rw [mem_filter]
      refine ⟨mem_univ _,?_⟩
      have hz:((a^2+p^3*b^2:ℕ):ZMod l)=0:=
        (b165 _ l).mpr hab.2
      simpa [b124,b101,b130] using hz
    · intro ⟨a₁,b₁⟩ h₁ ⟨a₂,b₂⟩ h₂ hEq
      rw [badPairs,mem_filter,mem_product,mem_range,mem_range] at h₁ h₂
      obtain ⟨ha,hb⟩:=Prod.mk.inj hEq
      have e:=congrArg ZMod.val ha
      have c:=congrArg ZMod.val hb
      rw [b161 h₁.1.1,b161 h₂.1.1] at e
      rw [b161 h₁.1.2,b161 h₂.1.2] at c
      exact Prod.ext e c
    · intro ⟨x,y⟩ hxy
      rw [mem_filter] at hxy
      refine ⟨(x.val,y.val),?_,by simp⟩
      rw [badPairs,mem_filter,mem_product,mem_range,mem_range]
      refine ⟨⟨x.val_lt,y.val_lt⟩,?_⟩
      rw [←b165]
      simpa [b124,b101,b130,b167] using hxy.2
  rw [m]
  obtain ⟨r,hr⟩:=ZMod.isSquare_of_jacobiSym_eq_one hJ
  have n:r^2= -(p:ZMod l):=by
    rw [sq]; simpa using hr.symm
  set s:ZMod l:=r*(p:ZMod l)
  have d:s^2= -((p:ZMod l)^3):=by
    dsimp only [s]
    calc (r*(p:ZMod l))^2=r^2*(p:ZMod l)^2:=by ring
      _= -(p:ZMod l)*(p:ZMod l)^2:=by rw [n]
      _= -((p:ZMod l)^3):=by ring
  have o:(p:ZMod l)≠0:=fun h=>k ((b165 p l).mp h)
  have q:s≠0:=by
    intro h0
    rw [h0,zero_pow (by norm_num)] at d
    have h3:(p:ZMod l)^3=0:=by linear_combination d
    exact o (eq_zero_of_pow_eq_zero h3)
  have t:(2:ZMod l)≠0:=by
    intro h2
    have hd:l∣2:=(b165 2 l).mp (by simpa using h2)
    have G:l≤2:=b109 (by norm_num) hd
    have:=hl.two_le
    omega
  let Sp:Finset (ZMod l×ZMod l):=b80.image (fun b:ZMod l=>(s*b,b))
  let Sm:Finset (ZMod l×ZMod l):=b80.image (fun b:ZMod l=>(-(s*b),b))
  have hS_eq:S=Sp∪Sm:=by
    ext ⟨a,b⟩
    simp only [S,Sp,Sm,mem_filter,mem_univ,true_and,mem_union,mem_image]
    constructor
    · intro h
      have u:(a - s*b)*(a+s*b)=0:=by
        calc (a - s*b)*(a+s*b)=a^2 - s^2*b^2:=by ring
          _=a^2+(p:ZMod l)^3*b^2:=by rw [d]; ring
          _=0:=h
      rcases mul_eq_zero.mp u with h1 | h2
      · exact Or.inl ⟨b,Prod.ext (sub_eq_zero.mp h1).symm rfl⟩
      · exact Or.inr ⟨b,Prod.ext (eq_neg_of_add_eq_zero_left h2).symm rfl⟩
    · rintro (⟨b',c⟩ | ⟨b',c⟩)
      · obtain ⟨rfl,rfl⟩:=Prod.mk.inj c
        calc (s*b')^2+(p:ZMod l)^3*b'^2=(s^2+(p:ZMod l)^3)*b'^2:=by ring
          _=0:=by rw [d]; ring
      · obtain ⟨rfl,rfl⟩:=Prod.mk.inj c
        calc (-(s*b'))^2+(p:ZMod l)^3*b'^2=(s^2+(p:ZMod l)^3)*b'^2:=by ring
          _=0:=by rw [d]; ring
  have v:Sp.card=l:=by
    rw [Finset.card_image_of_injective _ (fun b₁ b₂ h=>(Prod.mk.inj h).2),Finset.card_univ,ZMod.card]
  have w:Sm.card=l:=by
    rw [Finset.card_image_of_injective _ (fun b₁ b₂ h=>(Prod.mk.inj h).2),Finset.card_univ,ZMod.card]
  have z:Sp∩Sm={(0,0)}:=by
    ext ⟨a,b⟩
    simp only [Sp,Sm,mem_inter,mem_image,mem_univ,true_and,mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨b₁,f,g⟩,⟨b₂,i,j⟩⟩
      rw [←g] at j
      rw [j] at i
      have A:(2:ZMod l)*s*b₁=0:=by
        have:s*b₁= -(s*b₁):=f.trans i.symm
        linear_combination this
      have B:b₁=0:=by
        rcases mul_eq_zero.mp A with E | hb
        · exact absurd E (mul_ne_zero t q)
        · exact hb
      subst B
      exact ⟨by simpa using f.symm,by simpa using g.symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
  have hadd:=Finset.card_union_add_card_inter Sp Sm
  rw [←hS_eq,v,w,z,card_singleton] at hadd
  omega
lemma badPairs_card_mul (p:ℕ) {m n:ℕ} (hm:0< m) (hn:0<n) (c:m.Coprime n):
    (badPairs p (m*n)).card=(badPairs p m).card*(badPairs p n).card:=by
  rw [←Finset.card_product]
  refine Finset.card_bij (fun ab _=>((ab.1 % m,ab.2 % m),(ab.1 % n,ab.2 % n))) ?_ ?_ ?_
  · intro ⟨a,b⟩ hab
    rw [badPairs,mem_filter,mem_product,mem_range,mem_range] at hab
    rw [mem_product]
    exact ⟨(dvd_quad_iff_mod_mem_badPairs p hm a b).mp ((dvd_mul_right m n).trans hab.2),
      (dvd_quad_iff_mod_mem_badPairs p hn a b).mp ((dvd_mul_left n m).trans hab.2)⟩
  · intro ⟨a₁,b₁⟩ h₁ ⟨a₂,b₂⟩ h₂ hEq
    rw [badPairs,mem_filter,mem_product,mem_range,mem_range] at h₁ h₂
    obtain ⟨i,j⟩:=Prod.mk.inj hEq
    obtain ⟨k,l⟩:=Prod.mk.inj i
    obtain ⟨o,q⟩:=Prod.mk.inj j
    have ha:a₁ ≡ a₂ [MOD m*n]:=(Nat.modEq_and_modEq_iff_modEq_mul c).mp ⟨k,o⟩
    have hb:b₁ ≡ b₂ [MOD m*n]:=(Nat.modEq_and_modEq_iff_modEq_mul c).mp ⟨l,q⟩
    rw [Nat.ModEq,b108 h₁.1.1,b108 h₂.1.1] at ha
    rw [Nat.ModEq,b108 h₁.1.2,b108 h₂.1.2] at hb
    exact Prod.ext ha hb
  · intro ⟨⟨a₁,b₁⟩,⟨a₂,b₂⟩⟩ h
    rw [mem_product] at h
    have h1:=h.1; have h2:=h.2
    rw [badPairs,mem_filter,mem_product,mem_range,mem_range] at h1 h2
    let ca:=Nat.chineseRemainder c a₁ a₂
    let cb:=Nat.chineseRemainder c b₁ b₂
    set a:=ca.1 % (m*n)
    set b:=cb.1 % (m*n)
    have d:a % m=a₁:=by
      dsimp only [a]; rw [b134,show ca.1 % m=a₁ % m from ca.2.1,b108 h1.1.1]
    have e:a % n=a₂:=by
      dsimp only [a]; rw [b138,show ca.1 % n=a₂ % n from ca.2.2,b108 h2.1.1]
    have f:b % m=b₁:=by
      dsimp only [b]; rw [b134,show cb.1 % m=b₁ % m from cb.2.1,b108 h1.1.2]
    have g:b % n=b₂:=by
      dsimp only [b]; rw [b138,show cb.1 % n=b₂ % n from cb.2.2,b108 h2.1.2]
    refine ⟨(a,b),?_,by simp [d,e,f,g]⟩
    rw [badPairs,mem_filter,mem_product,mem_range,mem_range]
    refine ⟨⟨b105 _ (b104 hm hn),b105 _ (b104 hm hn)⟩,?_⟩
    have t:m∣a^2+p^3*b^2:=
      (dvd_quad_iff_mod_mem_badPairs p hm a b).mpr (by rw [d,f]; exact h.1)
    have u:n∣a^2+p^3*b^2:=
      (dvd_quad_iff_mod_mem_badPairs p hn a b).mpr (by rw [e,g]; exact h.2)
    exact c.mul_dvd_of_dvd_of_dvd t u
lemma badPairs_card_sqfree {p:ℕ} {L:Finset ℕ}
    (hL:∀ l∈L,l.Prime∧3≤l∧¬ l∣p∧J((-(p:ℤ)) | l)=1)
    {d:ℕ} (e:Squarefree d) (f:d.primeFactors⊆L):
    ((badPairs p d).card:ℝ)=∏l∈d.primeFactors,(2*(l:ℝ) - 1):=by
  have g:=b140 e
  have h:∀ s⊆L,((badPairs p (∏l∈s,l)).card:ℝ)=∏l∈s,(2*(l:ℝ) - 1):=by
    intro s
    induction s using b70 with
    | empty=>
      intro _; simp [badPairs]
    | insert q t hqt ih=>
      intro c
      have i:=c (mem_insert_self q t)
      have ⟨a,u,j,k⟩:=hL q i
      have b:t⊆L:=fun x hx=>c (mem_insert_of_mem hx)
      have m:0<∏l∈t,l:=b61 fun l hl=>(hL l (b hl)).1.pos
      have n:q.Coprime (∏l∈t,l):=
        Nat.Coprime.prod_right fun l hl=>
          (b113 a (hL l (b hl)).1).mpr fun o=>hqt (o ▸ hl)
      rw [b68 hqt,b68 hqt,
        badPairs_card_mul p a.pos m n,b101,
        badPairs_card_prime a (by omega) j k,ih b]
      congr 1
      rw [b125 (by omega:1≤2*q)]
      push_cast; ring
  rw [←g]
  simpa [primeFactors_prod_primes d.primeFactors (fun l hl=>b103 hl)] using
    h d.primeFactors f
lemma rect_count_approx (p A B d:ℕ) (hd:0<d):
    let cnt:=((Icc 1 A×ˢ Icc 1 B).filter (fun ab=>d∣ab.1^2+p^3*ab.2^2)).card
    let ω:=(badPairs p d).card
    |(cnt:ℝ) - (A:ℝ)*(B:ℝ)*((ω:ℝ)/((d:ℝ)^2))|≤
      (ω:ℝ)*((A:ℝ)/(d:ℝ)+(B:ℝ)/(d:ℝ)+1):=by
  intro cnt ω
  have l:(A/d)*(B/d)*ω≤ cnt:=by
    have e:((range (A/d)×ˢ range (B/d))×ˢ badPairs p d).card=(A/d)*(B/d)*ω:=by
      rw [card_product,card_product,card_range,card_range]
    rw [←e]
    refine Finset.card_le_card_of_injOn
      (fun x=>(x.1.1*d+(if x.2.1=0 then d else x.2.1),
                 x.1.2*d+(if x.2.2=0 then d else x.2.2))) ?_ ?_
    · intro ⟨⟨k₁,k₂⟩,⟨r₁,r₂⟩⟩ hx
      rw [mem_coe,mem_product,mem_product,mem_range,mem_range] at hx
      obtain ⟨⟨m,n⟩,hr⟩:=hx
      have f:=hr
      rw [badPairs,mem_filter,mem_product,mem_range,mem_range] at f
      rw [mem_coe,mem_filter,mem_product,mem_Icc,mem_Icc]
      have o:k₁*d+(if r₁=0 then d else r₁)≤A:=by
        have q:=b137 A d
        have hk:(k₁+1)*d≤(A/d)*d:=Nat.mul_le_mul_right d m
        split_ifs<;>linarith
      have t:k₂*d+(if r₂=0 then d else r₂)≤B:=by
        have q:=b137 B d
        have hk:(k₂+1)*d≤(B/d)*d:=Nat.mul_le_mul_right d n
        split_ifs<;>linarith
      have u:1≤k₁*d+(if r₁=0 then d else r₁):=by split_ifs<;>omega
      have v:1≤k₂*d+(if r₂=0 then d else r₂):=by split_ifs<;>omega
      have g:(k₁*d+(if r₁=0 then d else r₁)) % d=r₁:=by
        split_ifs with h0
        · subst h0; rw [show k₁*d+d=d*(k₁+1) by ring,b141]
        · rw [mul_comm,b142,b108 f.1.1]
      have h:(k₂*d+(if r₂=0 then d else r₂)) % d=r₂:=by
        split_ifs with h0
        · subst h0; rw [show k₂*d+d=d*(k₂+1) by ring,b141]
        · rw [mul_comm,b142,b108 f.1.2]
      refine ⟨⟨⟨u,o⟩,⟨v,t⟩⟩,(dvd_quad_iff_mod_mem_badPairs p hd _ _).mpr ?_⟩
      rwa [g,h]
    · intro ⟨⟨k₁,k₂⟩,⟨r₁,r₂⟩⟩ h1 ⟨⟨k₁',k₂'⟩,⟨r₁',r₂'⟩⟩ h2 hEq
      dsimp only at hEq
      rw [mem_coe,mem_product,mem_product,mem_range,mem_range] at h1 h2
      have i:=h1.2; have j:=h2.2
      rw [badPairs,mem_filter,mem_product,mem_range,mem_range] at i j
      obtain ⟨w,z⟩:=Prod.mk.inj hEq
      have g:(k₁*d+(if r₁=0 then d else r₁)) % d=r₁:=by
        split_ifs with h0
        · subst h0; rw [show k₁*d+d=d*(k₁+1) by ring,b141]
        · rw [mul_comm,b142,b108 i.1.1]
      have E:(k₁'*d+(if r₁'=0 then d else r₁')) % d=r₁':=by
        split_ifs with h0
        · subst h0; rw [show k₁'*d+d=d*(k₁'+1) by ring,b141]
        · rw [mul_comm,b142,b108 j.1.1]
      have h:(k₂*d+(if r₂=0 then d else r₂)) % d=r₂:=by
        split_ifs with h0
        · subst h0; rw [show k₂*d+d=d*(k₂+1) by ring,b141]
        · rw [mul_comm,b142,b108 i.1.2]
      have F:(k₂'*d+(if r₂'=0 then d else r₂')) % d=r₂':=by
        split_ifs with h0
        · subst h0; rw [show k₂'*d+d=d*(k₂'+1) by ring,b141]
        · rw [mul_comm,b142,b108 j.1.2]
      have G:r₁=r₁':=by rw [←g,w,E]
      have H:r₂=r₂':=by rw [←h,z,F]
      subst G; subst H
      have J:k₁=k₁':=Nat.eq_of_mul_eq_mul_right hd (by omega)
      have M:k₂=k₂':=Nat.eq_of_mul_eq_mul_right hd (by omega)
      subst J; subst M; rfl
  have P:cnt≤(A/d+1)*(B/d+1)*ω:=by
    have e:((range (A/d+1)×ˢ range (B/d+1))×ˢ badPairs p d).card=
        (A/d+1)*(B/d+1)*ω:=by
      rw [card_product,card_product,card_range,card_range]
    rw [←e]
    refine Finset.card_le_card_of_injOn (fun ab=>((ab.1/d,ab.2/d),(ab.1 % d,ab.2 % d))) ?_ ?_
    · intro ⟨a,b⟩ hab
      rw [mem_coe,mem_filter,mem_product,mem_Icc,mem_Icc] at hab
      rw [mem_coe,mem_product,mem_product,mem_range,mem_range]
      exact ⟨⟨b126 (Nat.div_le_div_right hab.1.1.2),
        b126 (Nat.div_le_div_right hab.1.2.2)⟩,
        (dvd_quad_iff_mod_mem_badPairs p hd a b).mp hab.2⟩
    · intro ⟨a₁,b₁⟩ _ ⟨a₂,b₂⟩ _ hEq
      obtain ⟨S,T⟩:=Prod.mk.inj hEq
      obtain ⟨U,V⟩:=Prod.mk.inj S
      obtain ⟨W,Y⟩:=Prod.mk.inj T
      have ha:a₁=a₂:=by rw [←b129 a₁ d,←b129 a₂ d,U,W]
      have hb:b₁=b₂:=by rw [←b129 b₁ d,←b129 b₂ d,V,Y]
      exact Prod.ext ha hb
  have c:(0:ℝ)<d:=by exact_mod_cast hd
  set x:ℝ:=(A:ℝ)/d
  set x0:ℝ:=((A/d:ℕ):ℝ)
  set y:ℝ:=(B:ℝ)/d
  set y0:ℝ:=((B/d:ℕ):ℝ)
  have zb:0≤x0:=b99 _
  have zc:0≤y0:=b99 _
  have zd:0≤x:=by positivity
  have ze:0≤y:=by positivity
  have zf:x0≤x:=by
    dsimp only [x0,x]; rw [le_div_iff₀ c]; exact_mod_cast b137 A d
  have zg:y0≤y:=by
    dsimp only [y0,y]; rw [le_div_iff₀ c]; exact_mod_cast b137 B d
  have zh:x≤x0+1:=by
    dsimp only [x0,x]; rw [div_le_iff₀ c]
    have k:A≤(A/d+1)*d:=by
      have:=b129 A d; have:=b105 A hd; nlinarith
    have hR:(A:ℝ)≤((A/d+1:ℕ):ℝ)*d:=by exact_mod_cast k
    push_cast at hR; linarith
  have zi:y≤y0+1:=by
    dsimp only [y0,y]; rw [div_le_iff₀ c]
    have k:B≤(B/d+1)*d:=by
      have:=b129 B d; have:=b105 B hd; nlinarith
    have hR:(B:ℝ)≤((B/d+1:ℕ):ℝ)*d:=by exact_mod_cast k
    push_cast at hR; linarith
  have zj:x0*y0*(ω:ℝ)≤(cnt:ℝ):=by dsimp only [x0,y0]; exact_mod_cast l
  have zk:(cnt:ℝ)≤(x0+1)*(y0+1)*(ω:ℝ):=by
    dsimp only [x0,y0]
    have h1:(cnt:ℝ)≤(((A/d+1)*(B/d+1)*ω:ℕ):ℝ):=by exact_mod_cast P
    push_cast at h1; exact h1
  have za:(A:ℝ)*(B:ℝ)*((ω:ℝ)/((d:ℝ)^2))=x*y*(ω:ℝ):=by
    dsimp only [x,y]; field_simp [c.ne']
  rw [za,abs_le]
  have zl:(0:ℝ)≤ω:=b99 _
  have zm:x*y - x0*y0≤x+y+1:=by nlinarith
  have zn:(x0+1)*(y0+1) - x*y≤x+y+1:=by nlinarith
  constructor<;>nlinarith
lemma rect_sifted_upper {p:ℕ} {L:Finset ℕ}
    (hL:∀ l∈L,l.Prime∧3≤l∧¬ l∣p∧J((-(p:ℤ)) | l)=1)
    {A B D:ℕ} (hD:1≤D):
    let U:=(Icc 1 D).filter (fun d=>Squarefree d∧d.primeFactors⊆L)
    let SD:ℝ:=∑e∈U,gS e
    let sifted:=(Icc 1 A×ˢ Icc 1 B).filter (fun ab=>∀ l∈L,¬ l∣ab.1^2+p^3*ab.2^2)
    (sifted.card:ℝ)≤
      (A:ℝ)*(B:ℝ)/SD+
      ((D:ℝ)^2)*((D:ℝ)^4)*((A:ℝ)+(B:ℝ)+1):=by
  intro U SD sifted
  have x:∀ l∈L,3≤l:=fun l hl=>(hL l hl).2.1
  obtain ⟨zl,y,j,z⟩:=selberg_diag_and_lam x hD
  set lam:ℕ→ℝ:=fun d=>(muS d/(fS d*SD))*∑e∈U.filter (fun e=>d∣e),gS e
  have E:1∈U:=mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hD⟩,squarefree_one,by simp⟩
  have F:∀ ab∈Icc 1 A×ˢ Icc 1 B,
      (if ab∈sifted then (1:ℝ) else 0)≤
        (∑d∈U.filter (fun d=>d∣ab.1^2+p^3*ab.2^2),lam d)^2:=by
    intro ab hab
    by_cases hs:ab∈sifted
    · rw [if_pos hs]
      have G:U.filter (fun d=>d∣ab.1^2+p^3*ab.2^2)={1}:=by
        ext d
        simp only [mem_filter,mem_singleton]
        constructor
        · rintro ⟨k,H⟩
          by_contra M
          have P:0<d:=(mem_Icc.mp (mem_filter.mp k).1).1
          obtain ⟨l,S,n⟩:=Nat.exists_prime_and_dvd M
          have T:l∈d.primeFactors:=b115.mpr ⟨S,n,P.ne'⟩
          have V:l∈L:=(mem_filter.mp k).2.2 T
          exact (mem_filter.mp hs).2 l V (n.trans H)
        · rintro rfl; exact ⟨E,one_dvd _⟩
      rw [G,sum_singleton,y]; norm_num
    · rw [if_neg hs]; positivity
  have W:(sifted.card:ℝ)≤
      ∑ab∈Icc 1 A×ˢ Icc 1 B,
        (∑d∈U.filter (fun d=>d∣ab.1^2+p^3*ab.2^2),lam d)^2:=by
    have h1:(sifted.card:ℝ)=∑ab∈Icc 1 A×ˢ Icc 1 B,if ab∈sifted then (1:ℝ) else 0:=by
      rw [←b64]
      have:(Icc 1 A×ˢ Icc 1 B).filter (fun ab=>ab∈sifted)=sifted:=by
        ext ab; simp only [mem_filter,sifted]; tauto
      rw [this]; simp
    rw [h1]
    exact sum_le_sum F
  have Y:∑ab∈Icc 1 A×ˢ Icc 1 B,
        (∑d∈U.filter (fun d=>d∣ab.1^2+p^3*ab.2^2),lam d)^2=
      ∑d₁∈U,∑d₂∈U,lam d₁*lam d₂*
        (((Icc 1 A×ˢ Icc 1 B).filter (fun ab=>d₁.lcm d₂∣ab.1^2+p^3*ab.2^2)).card:ℝ):=by
    have za:∀ ab∈Icc 1 A×ˢ Icc 1 B,
        (∑d∈U.filter (fun d=>d∣ab.1^2+p^3*ab.2^2),lam d)^2=
        ∑d₁∈U,∑d₂∈U,
          if d₁.lcm d₂∣ab.1^2+p^3*ab.2^2 then lam d₁*lam d₂ else 0:=by
      intro ab _
      rw [sq,b87]
      conv_lhs=>rw [b64]
      refine sum_congr rfl fun d₁ _=>?_
      by_cases h1:d₁∣ab.1^2+p^3*ab.2^2
      · rw [if_pos h1,b53,b64]
        refine sum_congr rfl fun d₂ _=>?_
        by_cases h2:d₂∣ab.1^2+p^3*ab.2^2
        · rw [if_pos h2,if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_neg h2,if_neg (fun g=>h2 ((Nat.dvd_lcm_right d₁ d₂).trans g))]
      · rw [if_neg h1]
        symm
        refine b91 fun d₂ _=>?_
        rw [if_neg (fun g=>h1 ((Nat.dvd_lcm_left d₁ d₂).trans g))]
    rw [sum_congr rfl za,b79]
    refine sum_congr rfl fun d₁ _=>?_
    rw [b79]
    refine sum_congr rfl fun d₂ _=>?_
    rw [←b64,b59,nsmul_eq_mul,mul_comm]
  rw [Y] at W
  have zb:∑d₁∈U,∑d₂∈U,lam d₁*lam d₂*
        (((Icc 1 A×ˢ Icc 1 B).filter (fun ab=>d₁.lcm d₂∣ab.1^2+p^3*ab.2^2)).card:ℝ)≤
      (A:ℝ)*(B:ℝ)*(∑d₁∈U,∑d₂∈U,lam d₁*lam d₂*fS (d₁.lcm d₂))+
      ∑d₁∈U,∑d₂∈U,((D:ℝ)^4)*((A:ℝ)+(B:ℝ)+1):=by
    rw [b53,←b72]
    refine sum_le_sum fun d₁ hd₁=>?_
    rw [b53,←b72]
    refine sum_le_sum fun d₂ hd₂=>?_
    set m:=d₁.lcm d₂
    have o:=(mem_filter.mp hd₁).1
    have a:=(mem_filter.mp hd₁).2.1
    have zc:=(mem_filter.mp hd₁).2.2
    have t:=(mem_filter.mp hd₂).1
    have b:=(mem_filter.mp hd₂).2.1
    have zd:=(mem_filter.mp hd₂).2.2
    have i:0< m:=b107 (Nat.lcm_ne_zero a.ne_zero b.ne_zero)
    have u:Squarefree m:=by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq hq2
      have h1:¬ q^2∣d₁:=fun h=>hq.not_isUnit (a q (by rwa [sq] at h))
      have h2:¬ q^2∣d₂:=fun h=>hq.not_isUnit (b q (by rwa [sq] at h))
      have zm:d₁.factorization q<2:=by
        by_contra c; push Not at c
        exact h1 ((hq.pow_dvd_iff_le_factorization a.ne_zero).mpr c)
      have zn:d₂.factorization q<2:=by
        by_contra c; push Not at c
        exact h2 ((hq.pow_dvd_iff_le_factorization b.ne_zero).mpr c)
      have zo:2≤ m.factorization q:=
        (hq.pow_dvd_iff_le_factorization i.ne').mp (by rwa [sq])
      have zp:m.factorization q=max (d₁.factorization q) (d₂.factorization q):=by
        dsimp only [m]
        rw [Nat.factorization_lcm a.ne_zero b.ne_zero,Finsupp.sup_apply]
      omega
    have ze:m.primeFactors⊆L:=by
      dsimp only [m]
      rw [primeFactors_lcm a.ne_zero b.ne_zero]
      exact b98 zc zd
    have zf:((badPairs p m).card:ℝ)/((m:ℝ)^2)=fS m:=by
      rw [badPairs_card_sqfree hL u ze]
      have zg:(m:ℝ)=∏l∈m.primeFactors,(l:ℝ):=by
        rw [←b123,b140 u]
      unfold fS
      rw [b89,zg,Finset.prod_pow]
    have f:=rect_count_approx p A B m i
    dsimp only at f
    rw [zf] at f
    have zq:|lam d₁|≤1:=j d₁ hd₁
    have zr:|lam d₂|≤1:=j d₂ hd₂
    have zh:|lam d₁*lam d₂|≤1:=by
      rw [abs_mul]; nlinarith [abs_nonneg (lam d₁),abs_nonneg (lam d₂)]
    have zs:((badPairs p m).card:ℝ)≤(D:ℝ)^4:=by
      have h1:(badPairs p m).card≤ m*m:=by
        calc (badPairs p m).card≤(range m×ˢ range m).card:=Finset.card_filter_le _ _
          _=m*m:=by rw [card_product,card_range]
      have v:m≤D*D:=by
        have zi:m≤d₁*d₂:=b109 (b104 (mem_Icc.mp o).1 (mem_Icc.mp t).1)
          (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
        exact zi.trans (b146 (mem_Icc.mp o).2 (mem_Icc.mp t).2)
      have h2:m*m≤(D*D)*(D*D):=b146 v v
      have h3:((badPairs p m).card:ℝ)≤(((D*D)*(D*D):ℕ):ℝ):=by
        exact_mod_cast h1.trans h2
      push_cast at h3; linarith
    have w:(1:ℝ)≤ m:=by exact_mod_cast i
    have zt:((badPairs p m).card:ℝ)*((A:ℝ)/m+(B:ℝ)/m+1)≤
        ((D:ℝ)^4)*((A:ℝ)+(B:ℝ)+1):=by
      have hA:(A:ℝ)/m≤(A:ℝ):=div_le_self (b99 A) w
      have hB:(B:ℝ)/m≤(B:ℝ):=div_le_self (b99 B) w
      have zu:0≤(A:ℝ)/m+(B:ℝ)/m+1:=by positivity
      have zv:0≤((badPairs p m).card:ℝ):=b99 _
      nlinarith
    have zw:=(abs_le.mp f)
    have zj:|lam d₁*lam d₂*((((Icc 1 A×ˢ Icc 1 B).filter (fun ab=>m∣ab.1^2+p^3*ab.2^2)).card:ℝ) -
        (A:ℝ)*(B:ℝ)*fS m)|≤((D:ℝ)^4)*((A:ℝ)+(B:ℝ)+1):=by
      rw [abs_mul]
      calc |lam d₁*lam d₂| * |((((Icc 1 A×ˢ Icc 1 B).filter (fun ab=>m∣ab.1^2+p^3*ab.2^2)).card:ℝ) -
            (A:ℝ)*(B:ℝ)*fS m)|
          ≤ 1*(((badPairs p m).card:ℝ)*((A:ℝ)/m+(B:ℝ)/m+1)):=
              mul_le_mul zh f (abs_nonneg _) zero_le_one
        _≤((D:ℝ)^4)*((A:ℝ)+(B:ℝ)+1):=by linarith
    have zx:=(abs_le.mp zj).2
    linarith
  have zy:(U.card:ℝ)≤(D:ℝ):=by
    have h1:U.card≤(Icc 1 D).card:=Finset.card_filter_le _ _
    rw [b112] at h1
    have h2:U.card≤D:=by omega
    exact_mod_cast h2
  have zz:∑_d₁∈U,∑_d₂∈U,((D:ℝ)^4)*((A:ℝ)+(B:ℝ)+1)≤
      ((D:ℝ)^2)*((D:ℝ)^4)*((A:ℝ)+(B:ℝ)+1):=by
    simp only [b59,nsmul_eq_mul]
    have zA:0≤((D:ℝ)^4)*((A:ℝ)+(B:ℝ)+1):=by positivity
    have zB:(U.card:ℝ)*(U.card:ℝ)≤(D:ℝ)^2:=by
      have:(0:ℝ)≤U.card:=b99 _
      nlinarith
    have zk:(U.card:ℝ)*((U.card:ℝ)*(((D:ℝ)^4)*((A:ℝ)+(B:ℝ)+1)))=
        ((U.card:ℝ)*(U.card:ℝ))*(((D:ℝ)^4)*((A:ℝ)+(B:ℝ)+1)):=by ring
    rw [zk]
    nlinarith
  rw [z,←div_eq_mul_inv] at zb
  linarith
end BG7
namespace BG8
open Finset BigOperators Real
open scoped NumberTheorySymbols Classical
lemma sum_inv_sq_tail_le (L0 N:ℕ) (d:1≤L0):
    ∑g∈Icc (L0+1) N,(1:ℝ)/((g:ℝ)^2)≤1/(L0:ℝ):=by
  have a:∀ g∈Icc (L0+1) N,(1:ℝ)/((g:ℝ)^2)≤1/((g:ℝ) - 1) - 1/(g:ℝ):=by
    intro g hg
    have e:(2:ℝ)≤g:=by
      have:=(mem_Icc.mp hg).1; exact_mod_cast (by omega:2≤g)
    have h1:(0:ℝ)<(g:ℝ) - 1:=by linarith
    have h2:(0:ℝ)<(g:ℝ):=by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne',div_le_div_iff₀ (by positivity) (mul_pos h1 h2)]
    nlinarith
  calc ∑g∈Icc (L0+1) N,(1:ℝ)/((g:ℝ)^2)
      ≤ ∑g∈Icc (L0+1) N,(1/((g:ℝ) - 1) - 1/(g:ℝ)):=sum_le_sum a
    _≤1/(L0:ℝ):=by
      by_cases b:L0+1≤N
      · obtain ⟨k,rfl⟩:∃ k,N=L0+1+k:=⟨N - (L0+1),by omega⟩
        clear a b
        have c:∑g∈Icc (L0+1) (L0+1+k),(1/((g:ℝ) - 1) - 1/(g:ℝ))=
            1/(L0:ℝ) - 1/((L0+1+k:ℕ):ℝ):=by
          induction k with
          | zero=>
            simp only [Nat.add_zero,Icc_self,sum_singleton]
            push_cast; ring
          | succ k ih=>
            rw [show L0+1+(k+1)=(L0+1+k)+1 by omega,
              sum_Icc_succ_top (by omega),ih]
            push_cast; ring
        rw [c]
        have:(0:ℝ)≤1/((L0+1+k:ℕ):ℝ):=by positivity
        linarith
      · rw [Icc_eq_empty b,sum_empty]
        positivity
lemma sum_inv_sq_from_one_le_two (N:ℕ):
    ∑g∈Icc 1 N,(1:ℝ)/((g:ℝ)^2)≤2:=by
  cases N with
  | zero=>simp
  | succ k=>
    have a:Icc 1 (k+1)=insert 1 (Icc 2 (k+1)):=by
      ext g; simp only [mem_Icc,mem_insert]; omega
    rw [a,b74 (by simp)]
    have b:=sum_inv_sq_tail_le 1 (k+1) le_rfl
    norm_num at b⊢
    linarith
lemma sq_dvd_of_dvd_quad_nonsquare {q l u v:ℕ} (hl:l.Prime) (a:¬ l∣q)
    (hJ:J((-(q:ℤ)) | l)= -1) (b:l∣u^2+q^3*v^2):
    l^2∣u^2+q^3*v^2:=by
  have:Fact l.Prime:=⟨hl⟩
  have c:(l:ℤ)∣((u:ℤ)^2 - (-(q:ℤ))*((q*v:ℕ):ℤ)^2):=by
    have d:((u:ℤ)^2 - (-(q:ℤ))*((q*v:ℕ):ℤ)^2)=
        ((u^2+q^3*v^2:ℕ):ℤ):=by
      push_cast; ring
    rw [d]
    exact_mod_cast b
  obtain ⟨e,f⟩:=jacobiSym.prime_dvd_of_eq_neg_one hJ c
  have hu:l∣u:=b174.mp e
  have g:l∣q*v:=b174.mp f
  have hv:l∣v:=(hl.dvd_mul.mp g).resolve_left a
  obtain ⟨u0,rfl⟩:=hu
  obtain ⟨v0,rfl⟩:=hv
  refine ⟨u0^2+q^3*v0^2,?_⟩
  ring
lemma card_mod_sq_solutions_le_two {p l b:ℕ} (hl:l.Prime) (zb:l≠2)
    (o:¬ l∣p) (q:¬ l∣b):
    ((range (l^2)).filter (fun a=>l^2∣a^2+p^3*b^2)).card≤2:=by
  set S:=(range (l^2)).filter (fun a=>l^2∣a^2+p^3*b^2)
  rcases S.eq_empty_or_nonempty with hE | ⟨a₀,z⟩
  · rw [hE,card_empty]; omega
  have t:=mem_filter.mp z
  have zc:a₀<l^2:=mem_range.mp t.1
  have u:l^2∣a₀^2+p^3*b^2:=t.2
  have v:¬ l∣a₀:=by
    intro A
    have B:l∣a₀^2+p^3*b^2:=(dvd_pow_self l (by norm_num:2≠0)).trans u
    have E:l∣a₀^2:=A.trans (dvd_pow_self a₀ (by norm_num:2≠0))
    have F:l∣p^3*b^2:=(Nat.dvd_add_right E).mp B
    rcases hl.dvd_mul.mp F with c | hb2
    · exact o (hl.dvd_of_dvd_pow c)
    · exact q (hl.dvd_of_dvd_pow hb2)
  have G:S⊆{a₀,(l^2 - a₀) % l^2}:=by
    intro a ha
    have w:=mem_filter.mp ha
    have zd:a<l^2:=mem_range.mp w.1
    have x:l^2∣a^2+p^3*b^2:=w.2
    have d:((l^2:ℕ):ℤ)∣((a:ℤ) - (a₀:ℤ))*((a:ℤ)+(a₀:ℤ)):=by
      have h1:((l^2:ℕ):ℤ)∣((a^2+p^3*b^2:ℕ):ℤ):=by exact_mod_cast x
      have h2:((l^2:ℕ):ℤ)∣((a₀^2+p^3*b^2:ℕ):ℤ):=by exact_mod_cast u
      have h3:=dvd_sub h1 h2
      have e:((a^2+p^3*b^2:ℕ):ℤ) - ((a₀^2+p^3*b^2:ℕ):ℤ)=
          ((a:ℤ) - (a₀:ℤ))*((a:ℤ)+(a₀:ℤ)):=by push_cast; ring
      rwa [e] at h3
    have y:¬ ((l:ℤ)∣((a:ℤ) - (a₀:ℤ))∧(l:ℤ)∣((a:ℤ)+(a₀:ℤ))):=by
      rintro ⟨H,hadd1⟩
      have J:(l:ℤ)∣((a:ℤ)+(a₀:ℤ)) - ((a:ℤ) - (a₀:ℤ)):=dvd_sub hadd1 H
      have M:(l:ℤ)∣((2*a₀:ℕ):ℤ):=by
        convert J using 1; push_cast; ring
      have P:l∣2*a₀:=b174.mp M
      rcases hl.dvd_mul.mp P with h2 | ha'
      · have:=b109 (by norm_num) h2
        have:=hl.two_le
        omega
      · exact v ha'
    have f:Prime (l:ℤ):=Nat.prime_iff_prime_int.mp hl
    have T:((l^2:ℕ):ℤ)∣((a:ℤ) - (a₀:ℤ))∨
        ((l^2:ℕ):ℤ)∣((a:ℤ)+(a₀:ℤ)):=by
      have U:(l:ℤ)∣((a:ℤ) - (a₀:ℤ))*((a:ℤ)+(a₀:ℤ)):=
        (by exact_mod_cast dvd_pow_self l (by norm_num:2≠0):(l:ℤ)∣((l^2:ℕ):ℤ)).trans d
      rcases f.dvd_or_dvd U with h1 | h2
      · left
        have g:IsCoprime (l:ℤ) ((a:ℤ)+(a₀:ℤ)):=
          f.coprime_iff_not_dvd.mpr (fun h=>y ⟨h1,h⟩)
        have i:IsCoprime ((l:ℤ)^2) ((a:ℤ)+(a₀:ℤ)):=g.pow_left
        have j:(l:ℤ)^2∣((a:ℤ) - (a₀:ℤ))*((a:ℤ)+(a₀:ℤ)):=by
          simpa using d
        simpa using i.dvd_of_dvd_mul_right j
      · right
        have g:IsCoprime (l:ℤ) ((a:ℤ) - (a₀:ℤ)):=
          f.coprime_iff_not_dvd.mpr (fun h=>y ⟨h,h2⟩)
        have i:IsCoprime ((l:ℤ)^2) ((a:ℤ) - (a₀:ℤ)):=g.pow_left
        have j:(l:ℤ)^2∣((a:ℤ) - (a₀:ℤ))*((a:ℤ)+(a₀:ℤ)):=by
          simpa using d
        simpa using i.dvd_of_dvd_mul_left j
    rw [mem_insert,mem_singleton]
    rcases T with V | hadd2
    · left
      obtain ⟨k,hk⟩:=V
      have W:k=0:=by
        have m:-((l^2:ℕ):ℤ)<(a:ℤ) - (a₀:ℤ):=by omega
        have n:(a:ℤ) - (a₀:ℤ)<((l^2:ℕ):ℤ):=by omega
        rw [hk] at m n
        have Y:(0:ℤ)<((l^2:ℕ):ℤ):=by exact_mod_cast pow_pos hl.pos 2
        nlinarith
      rw [W,mul_zero] at hk
      omega
    · right
      obtain ⟨k,hk⟩:=hadd2
      have ze:0<a₀:=by
        by_contra h0; push Not at h0
        have:a₀=0:=by omega
        subst this; exact v (dvd_zero l)
      have zf:0<a:=by
        by_contra h0; push Not at h0
        have:a=0:=by omega
        subst this
        have h1:l∣p^3*b^2:=by
          have:=(dvd_pow_self l (by norm_num:2≠0)).trans x
          simpa using this
        rcases hl.dvd_mul.mp h1 with c | hb2
        · exact o (hl.dvd_of_dvd_pow c)
        · exact q (hl.dvd_of_dvd_pow hb2)
      have za:k=1:=by
        have m:(0:ℤ)<(a:ℤ)+(a₀:ℤ):=by omega
        have n:(a:ℤ)+(a₀:ℤ)<2*((l^2:ℕ):ℤ):=by omega
        rw [hk] at m n
        have Y:(0:ℤ)<((l^2:ℕ):ℤ):=by exact_mod_cast pow_pos hl.pos 2
        nlinarith
      rw [za,mul_one] at hk
      have e:a=l^2 - a₀:=by omega
      rw [e,b108 (by omega)]
  calc S.card≤({a₀,(l^2 - a₀) % l^2}:Finset ℕ).card:=b67 G
    _≤2:=Finset.card_le_two
lemma sq_divisor_pairs_card_le {p l A B:ℕ} (hl:l.Prime) (d:l≠2) (e:¬ l∣p):
    (((Icc 1 A×ˢ Icc 1 B).filter
        (fun ab=>ab.1.Coprime ab.2∧l^2∣ab.1^2+p^3*ab.2^2)).card:ℝ)≤
      2*(B:ℝ)*((A:ℝ)/((l:ℝ)^2)+1):=by
  set T:=(Icc 1 A×ˢ Icc 1 B).filter
    (fun ab=>ab.1.Coprime ab.2∧l^2∣ab.1^2+p^3*ab.2^2)
  have f:T.card=∑b∈Icc 1 B,
      ((Icc 1 A).filter (fun a=>a.Coprime b∧l^2∣a^2+p^3*b^2)).card:=by
    rw [Finset.card_eq_sum_ones]
    have g:∑b∈Icc 1 B,
        ((Icc 1 A).filter (fun a=>a.Coprime b∧l^2∣a^2+p^3*b^2)).card=
        ∑x∈(Icc 1 B).sigma (fun b=>(Icc 1 A).filter (fun a=>a.Coprime b∧l^2∣a^2+p^3*b^2)),1:=by
      simp
    rw [g]
    refine b66 (fun ab _=>⟨ab.2,ab.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨a,b⟩ hab
      rw [mem_filter,mem_product] at hab
      rw [mem_sigma,mem_filter]
      exact ⟨hab.1.2,hab.1.1,hab.2⟩
    · intro ⟨a₁,b₁⟩ _ ⟨a₂,b₂⟩ _ hEq
      have hb:b₁=b₂:=by simpa using congrArg Sigma.fst hEq
      subst hb
      have ha:a₁=a₂:=by simpa using congrArg Sigma.snd hEq
      subst ha; rfl
    · intro ⟨b,a⟩ hba
      rw [mem_sigma,mem_filter] at hba
      exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨hba.2.1,hba.1⟩,hba.2.2⟩,rfl⟩
    · intro _ _; rfl
  have h:∀ b∈Icc 1 B,
      (((Icc 1 A).filter (fun a=>a.Coprime b∧l^2∣a^2+p^3*b^2)).card:ℝ)≤
        2*((A:ℝ)/((l:ℝ)^2)+1):=by
    intro b _
    by_cases c:l∣b
    · have i:(Icc 1 A).filter (fun a=>a.Coprime b∧l^2∣a^2+p^3*b^2)=∅:=by
        ext a
        simp only [mem_filter,notMem_empty,iff_false,not_and]
        intro _ hcop hdvd
        have h1:l∣a^2+p^3*b^2:=(dvd_pow_self l (by norm_num:2≠0)).trans hdvd
        have h2:l∣p^3*b^2:=(c.trans (dvd_pow_self b (by norm_num:2≠0))).trans (dvd_mul_left _ _)
        have ha:l∣a:=hl.dvd_of_dvd_pow ((Nat.dvd_add_left h2).mp h1)
        have hg:l∣a.gcd b:=Nat.dvd_gcd ha c
        rw [hcop.gcd_eq_one] at hg
        exact hl.ne_one (Nat.dvd_one.mp hg)
      rw [i,card_empty,Nat.cast_zero]
      positivity
    · set R:=(range (l^2)).filter (fun r=>l^2∣r^2+p^3*b^2)
      have j:R.card≤2:=card_mod_sq_solutions_le_two hl d e c
      have k:0<l^2:=pow_pos hl.pos 2
      have m:((Icc 1 A).filter (fun a=>a.Coprime b∧l^2∣a^2+p^3*b^2)).card≤
          (A/l^2+1)*R.card:=by
        rw [←card_range (A/l^2+1),←card_product]
        refine Finset.card_le_card_of_injOn (fun a=>(a/l^2,a % l^2)) ?_ ?_
        · intro a ha
          rw [mem_coe,mem_filter,mem_Icc] at ha
          rw [mem_coe,mem_product,mem_range,mem_filter,mem_range]
          refine ⟨b126 (Nat.div_le_div_right ha.1.2),b105 a k,?_⟩
          have n:(a^2+p^3*b^2) % l^2=((a % l^2)^2+p^3*b^2) % l^2:=by
            simp only [Nat.add_mod,Nat.pow_mod,Nat.mod_mod]
          exact Nat.dvd_of_mod_eq_zero (by rw [←n]; exact Nat.mod_eq_zero_of_dvd ha.2.2)
        · intro a₁ _ a₂ _ hEq
          obtain ⟨hd,hm⟩:=Prod.mk.inj hEq
          rw [←b129 a₁ (l^2),←b129 a₂ (l^2),hd,hm]
      have q:(((Icc 1 A).filter (fun a=>a.Coprime b∧l^2∣a^2+p^3*b^2)).card:ℝ)≤
          (((A/l^2:ℕ):ℝ)+1)*(R.card:ℝ):=by
        have h1:(((Icc 1 A).filter (fun a=>a.Coprime b∧l^2∣a^2+p^3*b^2)).card:ℝ)≤
            (((A/l^2+1)*R.card:ℕ):ℝ):=by exact_mod_cast m
        push_cast at h1; exact h1
      have t:((A/l^2:ℕ):ℝ)≤(A:ℝ)/((l:ℝ)^2):=by
        have o:(0:ℝ)<(l:ℝ)^2:=by exact_mod_cast pow_pos hl.pos 2
        rw [le_div_iff₀ o]
        exact_mod_cast b137 A (l^2)
      have u:(R.card:ℝ)≤2:=by exact_mod_cast j
      have v:(0:ℝ)≤(R.card:ℝ):=b99 _
      nlinarith
  calc (T.card:ℝ)
      = ∑b∈Icc 1 B,(((Icc 1 A).filter (fun a=>a.Coprime b∧l^2∣a^2+p^3*b^2)).card:ℝ):=by
          rw [f,Nat.cast_sum]
    _≤∑_b∈Icc 1 B,(2*((A:ℝ)/((l:ℝ)^2)+1)):=sum_le_sum h
    _=(B:ℝ)*(2*((A:ℝ)/((l:ℝ)^2)+1)):=by
          rw [b59,b112,nsmul_eq_mul]
          simp
    _=2*(B:ℝ)*((A:ℝ)/((l:ℝ)^2)+1):=by ring
lemma pair_inter_three_way_bound {x:ℝ} (hx:1≤x) {p q L0:ℕ}
    (hp:0<p) (F:1≤L0)
    {L:Finset ℕ}
    (hL:∀ l∈L,l.Prime∧3≤l∧L0<l∧¬ l∣p∧¬ l∣q∧J((-(q:ℤ)) | l)= -1):
    let S (r:ℕ):=(Icc 1 (Nat.floor x)).filter fun n=>
      ∃ u v:ℕ,0<u∧0<v∧n=u^2+r^3*v^2
    let Ag (g:ℕ):=Nat.floor (b2 x/(g:ℝ))
    let Bg (g:ℕ):=Nat.floor (b2 (x/((p:ℝ)^3))/(g:ℝ))
    let sifted (g:ℕ):=(Icc 1 (Ag g)×ˢ Icc 1 (Bg g)).filter
      (fun ab=>∀ l∈L,¬ l∣ab.1^2+p^3*ab.2^2)
    (((S p∩S q).card:ℝ))≤
      (x/((p:ℝ)^((3:ℝ)/2)))*(1/(L0:ℝ))+
      (∑g∈Icc 1 L0,∑l∈L,(2*((Bg g:ℝ))*(((Ag g:ℝ))/((l:ℝ)^2)+1)))+
      (∑g∈Icc 1 L0,((sifted g).card:ℝ)):=by
  intro S Ag Bg sifted
  set Gmax:=Nat.floor (b2 x)
  have G:(0:ℝ)<p:=by exact_mod_cast hp
  have d:0≤x:=by linarith
  let f:ℕ×(ℕ×ℕ)→ℕ:=fun gab=>gab.1^2*(gab.2.1^2+p^3*gab.2.2^2)
  let T1:Finset (ℕ×(ℕ×ℕ)):=
    (Icc (L0+1) Gmax).biUnion fun g=>(Icc 1 (Ag g)×ˢ Icc 1 (Bg g)).image (fun ab=>(g,ab))
  let T2:Finset (ℕ×(ℕ×ℕ)):=
    (Icc 1 L0).biUnion fun g=>
      L.biUnion fun l=>
        ((Icc 1 (Ag g)×ˢ Icc 1 (Bg g)).filter
          (fun ab=>ab.1.Coprime ab.2∧l^2∣ab.1^2+p^3*ab.2^2)).image (fun ab=>(g,ab))
  let T3:Finset (ℕ×(ℕ×ℕ)):=
    (Icc 1 L0).biUnion fun g=>(sifted g).image (fun ab=>(g,ab))
  have H:S p∩S q⊆(T1∪T2∪T3).image f:=by
    intro n hn
    rw [mem_inter] at hn
    dsimp only [S] at hn
    obtain ⟨M,u,v,hu,hv,P⟩:=mem_filter.mp hn.1
    obtain ⟨_,u',v',_,_,B⟩:=mem_filter.mp hn.2
    have zh:(n:ℝ)≤x:=(b118 d).mp (mem_Icc.mp M).2
    set g:=u.gcd v
    have c:0<g:=Nat.gcd_pos_of_pos_left v hu
    set a:=u/g
    set b:=v/g
    have i:g*a=u:=b119 (Nat.gcd_dvd_left u v)
    have j:g*b=v:=b119 (Nat.gcd_dvd_right u v)
    have k:0<a:=b107 fun h=>by rw [h,mul_zero] at i; omega
    have m:0<b:=b107 fun h=>by rw [h,mul_zero] at j; omega
    have T:a.Coprime b:=Nat.coprime_div_gcd_div_gcd c
    have o:f (g,(a,b))=n:=by
      dsimp only [f]
      rw [P,←i,←j]; ring
    have zi:(u:ℝ)≤b2 x:=by
      rw [Real.le_sqrt (b99 u) d]
      have h1:(u^2:ℕ)≤n:=by omega
      have h2:((u:ℝ)^2)≤(n:ℝ):=by exact_mod_cast h1
      linarith
    have zj:(v:ℝ)≤b2 (x/((p:ℝ)^3)):=by
      rw [Real.le_sqrt (b99 v) (by positivity)]
      rw [le_div_iff₀ (by positivity)]
      have h1:p^3*v^2≤n:=by omega
      have h2:((p:ℝ)^3)*((v:ℝ)^2)≤(n:ℝ):=by exact_mod_cast h1
      linarith
    have U:g≤Gmax:=by
      rw [b118 (b18 x)]
      have:(g:ℝ)≤(u:ℝ):=by exact_mod_cast b109 hu (Nat.gcd_dvd_left u v)
      linarith
    have t:a≤Ag g:=by
      rw [b118 (by positivity)]
      rw [le_div_iff₀ (by exact_mod_cast c)]
      have:(a:ℝ)*(g:ℝ)=(u:ℝ):=by exact_mod_cast (mul_comm a g ▸ i)
      linarith
    have w:b≤Bg g:=by
      rw [b118 (by positivity)]
      rw [le_div_iff₀ (by exact_mod_cast c)]
      have:(b:ℝ)*(g:ℝ)=(v:ℝ):=by exact_mod_cast (mul_comm b g ▸ j)
      linarith
    rw [mem_image]
    refine ⟨(g,(a,b)),?_,o⟩
    rw [mem_union,mem_union]
    by_cases y:L0<g
    · left; left
      rw [mem_biUnion]
      refine ⟨g,mem_Icc.mpr ⟨by omega,U⟩,mem_image.mpr ⟨(a,b),?_,rfl⟩⟩
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨k,t⟩,mem_Icc.mpr ⟨m,w⟩⟩
    · push Not at y
      by_cases z:∃ l∈L,l∣a^2+p^3*b^2
      · left; right
        obtain ⟨l,E,V⟩:=z
        obtain ⟨e,_,zk,_,W,Y⟩:=hL l E
        have za:l∣u'^2+q^3*v'^2:=by
          rw [←B,←o]; exact V.trans (dvd_mul_left _ _)
        have zb:l^2∣g^2*(a^2+p^3*b^2):=by
          rw [show g^2*(a^2+p^3*b^2)=u'^2+q^3*v'^2 by rw [←B,←o]]
          exact sq_dvd_of_dvd_quad_nonsquare e W Y za
        have zc:l.Coprime g:=
          e.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt c (by omega))
        have zd:l^2∣a^2+p^3*b^2:=
          ((zc.pow_left 2).pow_right 2).dvd_of_dvd_mul_left zb
        rw [mem_biUnion]
        refine ⟨g,mem_Icc.mpr ⟨c,y⟩,mem_biUnion.mpr ⟨l,E,mem_image.mpr ⟨(a,b),?_,rfl⟩⟩⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨k,t⟩,mem_Icc.mpr ⟨m,w⟩⟩,
          T,zd⟩
      · right
        push Not at z
        rw [mem_biUnion]
        refine ⟨g,mem_Icc.mpr ⟨c,y⟩,mem_image.mpr ⟨(a,b),?_,rfl⟩⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨k,t⟩,mem_Icc.mpr ⟨m,w⟩⟩,z⟩
  have ze:(S p∩S q).card≤T1.card+T2.card+T3.card:=by
    calc (S p∩S q).card≤((T1∪T2∪T3).image f).card:=b67 H
      _≤(T1∪T2∪T3).card:=b71
      _≤(T1∪T2).card+T3.card:=b94 _ _
      _≤T1.card+T2.card+T3.card:=by linarith [b94 T1 T2]
  have zl:(T1.card:ℝ)≤(x/((p:ℝ)^((3:ℝ)/2)))*(1/(L0:ℝ)):=by
    have h1:T1.card≤∑g∈Icc (L0+1) Gmax,(Ag g)*(Bg g):=by
      calc T1.card≤∑g∈Icc (L0+1) Gmax,
              ((Icc 1 (Ag g)×ˢ Icc 1 (Bg g)).image (fun ab=>(g,ab))).card:=b81
        _≤∑g∈Icc (L0+1) Gmax,(Icc 1 (Ag g)×ˢ Icc 1 (Bg g)).card:=
              b54 fun _ _=>b71
        _=∑g∈Icc (L0+1) Gmax,(Ag g)*(Bg g):=by
              refine sum_congr rfl fun g _=>?_
              rw [card_product,b112,b112]
              simp
    have A:(T1.card:ℝ)≤∑g∈Icc (L0+1) Gmax,((Ag g:ℝ)*(Bg g:ℝ)):=by
      exact_mod_cast h1
    have zf:b2 x*b2 (x/((p:ℝ)^3))=x/((p:ℝ)^((3:ℝ)/2)):=by
      rw [b47 d,←mul_div_assoc,b42 d]
      congr 1
      rw [b29,←b17 (p:ℝ) 3,←b9 G.le]
      norm_num
    have h2:∑g∈Icc (L0+1) Gmax,((Ag g:ℝ)*(Bg g:ℝ))≤
        ∑g∈Icc (L0+1) Gmax,(x/((p:ℝ)^((3:ℝ)/2)))*((1:ℝ)/((g:ℝ)^2)):=by
      refine sum_le_sum fun g hg=>?_
      have zm:(0:ℝ)<g:=by
        have:=(mem_Icc.mp hg).1; exact_mod_cast (by omega:0<g)
      have hA:(Ag g:ℝ)≤b2 x/(g:ℝ):=b100 (by positivity)
      have hB:(Bg g:ℝ)≤b2 (x/((p:ℝ)^3))/(g:ℝ):=b100 (by positivity)
      calc (Ag g:ℝ)*(Bg g:ℝ)
          ≤ (b2 x/(g:ℝ))*(b2 (x/((p:ℝ)^3))/(g:ℝ)):=
              mul_le_mul hA hB (b99 _) (by positivity)
        _=(b2 x*b2 (x/((p:ℝ)^3)))*((1:ℝ)/((g:ℝ)^2)):=by ring
        _=(x/((p:ℝ)^((3:ℝ)/2)))*((1:ℝ)/((g:ℝ)^2)):=by rw [zf]
    rw [←b53] at h2
    calc (T1.card:ℝ)
        ≤ (x/((p:ℝ)^((3:ℝ)/2)))*∑g∈Icc (L0+1) Gmax,(1:ℝ)/((g:ℝ)^2):=A.trans h2
      _≤(x/((p:ℝ)^((3:ℝ)/2)))*(1/(L0:ℝ)):=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le L0 Gmax F) (by positivity)
  have zn:(T2.card:ℝ)≤
      ∑g∈Icc 1 L0,∑l∈L,(2*((Bg g:ℝ))*(((Ag g:ℝ))/((l:ℝ)^2)+1)):=by
    have h1:T2.card≤∑g∈Icc 1 L0,∑l∈L,
        ((Icc 1 (Ag g)×ˢ Icc 1 (Bg g)).filter
          (fun ab=>ab.1.Coprime ab.2∧l^2∣ab.1^2+p^3*ab.2^2)).card:=by
      calc T2.card≤∑g∈Icc 1 L0,(L.biUnion fun l=>
              ((Icc 1 (Ag g)×ˢ Icc 1 (Bg g)).filter
                (fun ab=>ab.1.Coprime ab.2∧l^2∣ab.1^2+p^3*ab.2^2)).image (fun ab=>(g,ab))).card:=
              b81
        _≤∑g∈Icc 1 L0,∑l∈L,
              (((Icc 1 (Ag g)×ˢ Icc 1 (Bg g)).filter
                (fun ab=>ab.1.Coprime ab.2∧l^2∣ab.1^2+p^3*ab.2^2)).image (fun ab=>(g,ab))).card:=
              b54 fun _ _=>b81
        _≤∑g∈Icc 1 L0,∑l∈L,
              ((Icc 1 (Ag g)×ˢ Icc 1 (Bg g)).filter
                (fun ab=>ab.1.Coprime ab.2∧l^2∣ab.1^2+p^3*ab.2^2)).card:=
              b54 fun _ _=>b54 fun _ _=>b71
    have A:(T2.card:ℝ)≤∑g∈Icc 1 L0,∑l∈L,
        (((Icc 1 (Ag g)×ˢ Icc 1 (Bg g)).filter
          (fun ab=>ab.1.Coprime ab.2∧l^2∣ab.1^2+p^3*ab.2^2)).card:ℝ):=by
      exact_mod_cast h1
    refine A.trans (sum_le_sum fun g _=>sum_le_sum fun l hl=>?_)
    obtain ⟨e,zo,_,zg,_,_⟩:=hL l hl
    exact sq_divisor_pairs_card_le e (by omega) zg
  have zp:(T3.card:ℝ)≤∑g∈Icc 1 L0,((sifted g).card:ℝ):=by
    have h1:T3.card≤∑g∈Icc 1 L0,(sifted g).card:=by
      calc T3.card≤∑g∈Icc 1 L0,((sifted g).image (fun ab=>(g,ab))).card:=b81
        _≤∑g∈Icc 1 L0,(sifted g).card:=b54 fun _ _=>b71
    exact_mod_cast h1
  have zq:((S p∩S q).card:ℝ)≤(T1.card:ℝ)+(T2.card:ℝ)+(T3.card:ℝ):=by
    exact_mod_cast ze
  linarith
end BG8
namespace BG9
open Finset BigOperators Real
open BG6 BG7 BG8
open scoped NumberTheorySymbols Classical
noncomputable def betaConst:ℝ:=(2:ℝ)^((2:ℝ)/3)*b0 2/3
lemma betaConst_bounds:0<betaConst∧betaConst<3/8:=by
  unfold betaConst
  have b:0<b0 2:=b8 (by norm_num)
  have c:b0 2<7/10:=b35.trans (by norm_num)
  have d:(0:ℝ)<(2:ℝ)^((2:ℝ)/3):=by positivity
  have e:(2:ℝ)^((2:ℝ)/3)<16/10:=by
    have h3:((2:ℝ)^((2:ℝ)/3))^(3:ℕ)<(16/10:ℝ)^(3:ℕ):=by
      rw [←b17 ((2:ℝ)^((2:ℝ)/3)) 3,←b9 (by norm_num)]
      norm_num
    by_contra a
    push Not at a
    have:(16/10:ℝ)^(3:ℕ)≤((2:ℝ)^((2:ℝ)/3))^(3:ℕ):=
      pow_le_pow_left₀ (by norm_num) a 3
    linarith
  exact ⟨by positivity,by nlinarith⟩
lemma alpha_plus_bound:Erdos1081.alpha+1/100<22/100:=by
  unfold Erdos1081.alpha
  have b:(79/100:ℝ)<(2:ℝ)^(-(1:ℝ)/3):=by
    have h3:(79/100:ℝ)^(3:ℕ)<((2:ℝ)^(-(1:ℝ)/3))^(3:ℕ):=by
      rw [←b17 ((2:ℝ)^(-(1:ℝ)/3)) 3,←b9 (by norm_num)]
      norm_num
    by_contra a
    push Not at a
    have:((2:ℝ)^(-(1:ℝ)/3))^(3:ℕ)≤(79/100:ℝ)^(3:ℕ):=
      pow_le_pow_left₀ (by positivity) a 3
    linarith
  linarith
lemma log_le_div_500 {t:ℝ} (ht:20000≤t):b0 t≤t/500:=by
  have h1:b0 (t/1000)≤t/1000 - 1:=
    b12 (by linarith)
  have h2:b0 1000≤7:=by
    have b:(1000:ℝ)≤(2:ℝ)^(10:ℕ):=by norm_num
    have a:=b3 (by norm_num) b
    rw [b24] at a
    push_cast at a
    linarith [b35]
  have c:b0 t=b0 (t/1000)+b0 1000:=by
    rw [←b31 (by linarith) (by norm_num)]
    congr 1; ring
  linarith
lemma exp_ge_pow4 {s:ℝ} (hs:0≤ s):s^4/24≤b1 s:=by
  have h1:=Real.sum_le_exp_of_nonneg hs 5
  simp [b63,Nat.factorial] at h1
  have h0:0≤1+s+s^2/2+s^3/6:=by positivity
  linarith
lemma exp_one_div_2000_le:b1 (1/2000)≤1001/1000:=by
  have h3:(1:ℝ) - 1/2000≤b1 (-(1/2000)):=by
    linarith [b13 (-(1/2000:ℝ))]
  rw [b39] at h3
  have h4:b1 (1/2000)≤(1 - 1/2000:ℝ)⁻¹:=
    (le_inv_comm₀ (by norm_num) (b5 _)).mp h3
  have h5:((1:ℝ) - 1/2000)⁻¹≤1001/1000:=by norm_num
  linarith
lemma basic_scale_bounds {x:ℝ} (hx:b1 (b1 20000)≤x):
    let u:=b0 x
    let t:=b0 u
    0<x∧1≤x∧0<u∧20000≤t∧(10^15:ℝ)≤u∧
    (10^11:ℝ)*t≤u∧u^betaConst≤u∧b0 t≤t/500:=by
  intro u t
  have g:0<x:=(b5 _).trans_le hx
  have i:1≤x:=(b33 (b26 _)).trans hx
  have b:b1 20000≤u:=by
    dsimp only [u]; rw [←b21 (b1 20000)]
    exact b3 (b5 _) hx
  have c:0<u:=(b5 _).trans_le b
  have a:20000≤t:=by
    dsimp only [t]; rw [←b21 20000]
    exact b3 (b5 _) b
  have d:t^4/24≤u:=by
    have h:=exp_ge_pow4 (by linarith:(0:ℝ)≤t)
    dsimp only [t] at h; rwa [b19 c] at h
  have e:(4*10^8:ℝ)≤t^2:=by nlinarith only [a]
  have j:(8*10^12:ℝ)≤t^3:=by
    have:t^3=t*t^2:=by ring
    nlinarith only [a,e,this]
  have k:(16*10^16:ℝ)≤t^4:=by
    have:t^4=t^2*t^2:=by ring
    nlinarith only [e,this]
  have f:(10^15:ℝ)≤u:=by linarith only [d,k]
  have l:(10^11:ℝ)*t≤u:=by
    have:t^4=t*t^3:=by ring
    nlinarith only [d,j,a,this]
  have m:=betaConst_bounds
  have n:u^betaConst≤u:=by
    conv_rhs=>rw [←b23 u]
    exact b7 (by linarith only [f]) (by linarith only [m.2])
  exact ⟨g,i,c,a,f,l,n,log_le_div_500 a⟩
lemma mertens_window_bounds {x:ℝ} (hx:b1 (b1 20000)≤x):
    let u:=b0 x
    let t:=b0 u
    let L0:=Nat.floor (u^2)
    let z0:=Nat.floor (b1 (u/(210*t)))
    100≤L0∧8*u^betaConst<(L0:ℝ)∧100≤z0∧L0<z0∧
    b0 (b0 (z0:ℝ))≤t∧
    (990/1000:ℝ)*t≤∑l∈(b110 (z0+1)).filter (fun l=>L0<l),(1:ℝ)/(l:ℝ):=by
  intro u t L0 z0
  obtain ⟨_,_,c,a,d,g,m,i⟩:=basic_scale_bounds hx
  change 0<u at c
  change 20000≤t at a
  change (10^15:ℝ)≤u at d
  change (10^11:ℝ)*t≤u at g
  change u^betaConst≤u at m
  change b0 t≤t/500 at i
  have e:0<t:=by linarith only [a]
  have v:100≤L0:=by
    rw [b118 (by positivity)]; push_cast; nlinarith only [d]
  have w:8*u^betaConst<(L0:ℝ):=by
    have j:u^2 - 1<(L0:ℝ):=b122 (u^2)
    nlinarith only [d,m,j]
  have n:(L0:ℝ)≤u^2:=b100 (by positivity)
  have y:1000≤u/(210*t):=by
    rw [le_div_iff₀ (by positivity)]; linarith only [g,e]
  have z:100≤z0:=by
    rw [b118 (b26 _)]; push_cast
    linarith only [b13 (u/(210*t)),y]
  have A:(z0:ℝ)≤b1 (u/(210*t)):=b100 (b26 _)
  have o:b1 (u/(211*t))≤(z0:ℝ):=by
    have j:b1 (u/(210*t)) - 1<(z0:ℝ):=b122 _
    have B:b1 (u/(210*t))=
        b1 (u/(211*t))*b1 (u/(210*211*t)):=by
      rw [←b14]; congr 1; ring
    have E:2≤b1 (u/(210*211*t)):=by
      have h1:1≤u/(210*211*t):=by
        rw [le_div_iff₀ (by positivity)]; linarith only [g,e]
      linarith only [b13 (u/(210*211*t)),h1]
    have F:1≤b1 (u/(211*t)):=b33 (by positivity)
    nlinarith only [j,B,E,F]
  have p:u/(211*t)≤b0 (z0:ℝ):=by
    rw [←b21 (u/(211*t))]
    exact b3 (b5 _) o
  have G:b0 (z0:ℝ)≤u/(210*t):=by
    rw [←b21 (u/(210*t))]
    exact b3 (by exact_mod_cast (by omega:0<z0)) A
  have H:(997/1000:ℝ)*t≤b0 (b0 (z0:ℝ)):=by
    have h1:b0 (u/(211*t))≤b0 (b0 (z0:ℝ)):=
      b3 (by positivity) p
    rw [b28 c.ne' (by positivity),b31 (by norm_num) e.ne'] at h1
    have J:b0 211≤6:=by
      have h:=b3 (by norm_num) (show (211:ℝ)≤(2:ℝ)^(8:ℕ) by norm_num)
      rw [b24] at h; push_cast at h; linarith only [h,b35]
    have M:b0 u=t:=rfl
    linarith only [h1,J,i,a,M]
  have P:b0 (b0 (z0:ℝ))≤t:=by
    have h1:b0 (z0:ℝ)≤u:=by
      have:u/(210*t)≤u:=div_le_self c.le (by linarith only [a])
      linarith only [G,this]
    exact b3 (lt_of_lt_of_le (by positivity) p) h1
  have S:b0 (b0 (L0:ℝ))≤t/400:=by
    have h1:b0 (L0:ℝ)≤2*t:=by
      have b:=b3 (by exact_mod_cast (by omega:0<L0)) n
      rw [b24] at b; push_cast at b; exact b
    have T:0<b0 (L0:ℝ):=b8 (by exact_mod_cast (by omega:1<L0))
    have h2:b0 (b0 (L0:ℝ))≤b0 (2*t):=b3 T h1
    rw [b31 (by norm_num) e.ne'] at h2
    linarith only [h2,i,a,b35]
  have U:L0<z0:=by
    have V:t^4/24≤u:=by
      have h:=exp_ge_pow4 (by linarith only [a]:(0:ℝ)≤t)
      dsimp only [t] at h; rwa [b19 c] at h
    have h4:(24*211^4:ℝ)*t^4<u^2:=by
      have q:0<t^4:=by positivity
      have W:(10^15:ℝ)*(t^4/24)≤u^2:=by
        have:u^2=u*u:=sq u
        nlinarith only [d,V,q,this]
      linarith only [W,q]
    have h5:u^2<(u/(211*t))^4/24:=by
      rw [div_pow,div_div,lt_div_iff₀ (by positivity)]
      have Y:(211*t)^4*24=(24*211^4)*t^4:=by ring
      have za:u^4=u^2*u^2:=by ring
      have zb:0<u^2:=by positivity
      rw [Y,za]; nlinarith only [h4,zb]
    have h3:(u/(211*t))^4/24≤b1 (u/(211*t)):=exp_ge_pow4 (by positivity)
    have h1:(L0:ℝ)<(z0:ℝ):=by linarith only [n,h5,h3,o]
    exact_mod_cast h1
  set Pz:=b110 (z0+1)
  set PL:=b110 (L0+1)
  set Pmid:=Pz.filter (fun l=>L0<l)
  have zc:Pz \ PL=Pmid:=by
    ext l
    simp only [Pmid,Pz,PL,mem_sdiff,mem_filter,b106]
    constructor
    · rintro ⟨⟨k,f⟩,zd⟩
      refine ⟨⟨k,f⟩,?_⟩
      by_contra b; push Not at b
      exact zd ⟨b126 b,f⟩
    · rintro ⟨⟨k,f⟩,zj⟩
      exact ⟨⟨k,f⟩,fun h=>by omega⟩
  have ze:PL⊆Pz:=fun l hl=>by
    rw [b106] at hl⊢; exact ⟨by omega,hl.2⟩
  have zf:(990/1000:ℝ)*t≤∑l∈Pmid,(1:ℝ)/(l:ℝ):=by
    have zg:=mertens_lower z0 (by omega)
    have zh:=mertens_upper L0 (by omega)
    have zi:∑l∈Pz,(1:ℝ)/(l:ℝ) - ∑l∈PL,(1:ℝ)/(l:ℝ)=
        ∑l∈Pmid,(1:ℝ)/(l:ℝ):=by
      rw [←zc,←b92 ze]; ring
    linarith only [zg,zh,zi,H,S,a]
  exact ⟨v,w,z,U,P,zf⟩
lemma exists_good_sifting_primes {x:ℝ} (hx:b1 (b1 20000)≤x)
    {p q:ℕ} (hp:p.Prime) (hq:q.Prime) (z:p % 4=q % 4) (ze:p≠2) (zf:q≠2) (za:p≠q)
    (B:(p:ℝ)≤8*b0 x^betaConst)
    (E:(q:ℝ)≤8*b0 x^betaConst):
    let u:=b0 x
    let t:=b0 u
    let L0:=Nat.floor (u^2)
    let z0:=Nat.floor (b1 (u/(210*t)))
    ∃ L:Finset ℕ,
      (∀ l∈L,l.Prime∧3≤l∧L0<l∧l≤z0)∧
      ((∀ l∈L,¬ l∣p∧¬ l∣q∧J((-(p:ℤ)) | l)=1∧J((-(q:ℤ)) | l)= -1)∨
       (∀ l∈L,¬ l∣q∧¬ l∣p∧J((-(q:ℤ)) | l)=1∧J((-(p:ℤ)) | l)= -1))∧
      (485/1000:ℝ)*t≤∑l∈L,(2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2)∧
      ∑l∈L,(2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2)≤(425/100:ℝ)*t:=by
  intro u t L0 z0
  obtain ⟨_,_,d,f,F,_,k,G⟩:=basic_scale_bounds hx
  obtain ⟨zb,m,zc,_,H,M⟩:=mertens_window_bounds hx
  change 0<u at d
  change 20000≤t at f
  change (10^15:ℝ)≤u at F
  change u^betaConst≤u at k
  change b0 t≤t/500 at G
  change 100≤L0 at zb
  change 8*u^betaConst<(L0:ℝ) at m
  change 100≤z0 at zc
  change b0 (b0 (z0:ℝ))≤t at H
  change (990/1000:ℝ)*t≤∑l∈(b110 (z0+1)).filter (fun l=>L0<l),(1:ℝ)/(l:ℝ) at M
  have g:0<t:=by linarith only [f]
  have zd:(z0:ℝ)≤b1 (u/(210*t)):=b100 (b26 _)
  set Pz:=b110 (z0+1)
  set Pmid:=Pz.filter (fun l=>L0<l)
  set η:ℝ:=1/(5*u)
  have n:0<η:=by positivity
  have A:q % 4=1∨q % 4=3:=by obtain ⟨k,hk⟩:=hq.odd_of_ne_two zf; omega
  have zg:=sum_one_add_jacobi_div_rpow_le hp hq ze zf za n z0
  have zh:∀ l∈Pz,(l:ℝ)^η≤1001/1000:=by
    intro l hl
    have j:(0:ℝ)<l:=by exact_mod_cast (b106.mp hl).2.pos
    have zi:(l:ℝ)≤b1 (u/(210*t)):=
      (by exact_mod_cast b133.mp (b106.mp hl).1:(l:ℝ)≤z0).trans zd
    have h1:(l:ℝ)^η≤(b1 (u/(210*t)))^η:=
      b32 j.le zi n.le
    rw [←Real.exp_mul] at h1
    have zj:u/(210*t)*η≤1/2000:=by
      dsimp only [η]
      have:u/(210*t)*(1/(5*u))=1/(1050*t):=by
        field_simp [d.ne',g.ne']; ring
      rw [this,div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [f]
    exact h1.trans ((b10.mpr zj).trans exp_one_div_2000_le)
  have zk:b0 ((1+1/η)*(2+b0 ((p*q:ℕ):ℝ)))+4≤(1005/1000:ℝ)*t:=by
    have zl:1+1/η≤6*u:=by
      dsimp only [η]; field_simp [d.ne']; linarith only [F]
    have k : 4*u^betaConst ≤ u := by
      have g1 := b7 (show 1 ≤ u by linarith only [F]) (show betaConst ≤ 1/2 by linarith [betaConst_bounds.2])
      rw [←Real.sqrt_eq_rpow] at g1
      nlinarith only [g1, F, b36 d.le]
    have zm:((p*q:ℕ):ℝ)≤4*u^2:=by
      push_cast
      have h1:(p:ℝ)≤2*u:=by linarith only [B,k]
      have h2:(q:ℝ)≤2*u:=by linarith only [E,k]
      nlinarith only [h1,h2,b99 (α:=ℝ) p,b99 (α:=ℝ) q]
    have zn:b0 ((p*q:ℕ):ℝ)≤2*t+2:=by
      have h1:=b3 (by exact_mod_cast b104 hp.pos hq.pos) zm
      rw [b31 (by norm_num) (pow_ne_zero 2 d.ne'),b24] at h1
      have h4:b0 4≤2:=by
        rw [show (4:ℝ)=2^2 by norm_num,b24]; norm_num; linarith only [b35]
      have zo:((2:ℕ):ℝ)=2:=by norm_num
      rw [zo] at h1
      change b0 ((p*q:ℕ):ℝ)≤2*b0 u+2
      linarith only [h1,h4]
    have P:0≤b0 ((p*q:ℕ):ℝ):=
      b16 (by exact_mod_cast b104 hp.pos hq.pos)
    have zp:(1+1/η)*(2+b0 ((p*q:ℕ):ℝ))≤18*u*t:=by
      have zq:2+b0 ((p*q:ℕ):ℝ)≤3*t:=by linarith only [zn,f]
      calc (1+1/η)*(2+b0 ((p*q:ℕ):ℝ))
          ≤ (6*u)*(3*t):=mul_le_mul zl zq (by linarith only [P]) (by linarith only [d])
        _=18*u*t:=by ring
    have zr:b0 ((1+1/η)*(2+b0 ((p*q:ℕ):ℝ)))≤
        b0 18+t+b0 t:=by
      have zs:0<(1+1/η)*(2+b0 ((p*q:ℕ):ℝ)):=
        mul_pos (by linarith only [div_pos (by norm_num:(0:ℝ)<1) n]) (by linarith only [P])
      have h1:=b3 zs zp
      rw [b31 (mul_ne_zero (by norm_num) d.ne') g.ne',
          b31 (by norm_num) d.ne'] at h1
      exact h1
    have zt:b0 18≤4:=by
      have h:=b3 (by norm_num) (show (18:ℝ)≤(2:ℝ)^(5:ℕ) by norm_num)
      rw [b24] at h; norm_num at h; linarith only [h,b35]
    linarith only [zr,zt,G,f]
  have zu:∑l∈Pmid,(1+(J((l:ℤ) | (p*q)):ℝ))/(l:ℝ)≤
      (1007/1000:ℝ)*t:=by
    have S:∀ l:ℕ,0≤1+(J((l:ℤ) | (p*q)):ℝ):=by
      intro l
      have:NeZero (p*q):=⟨(b104 hp.pos hq.pos).ne'⟩
      rcases eq_or_ne (J((l:ℤ) | (p*q))) 0 with h0 | hne
      · simp [h0]
      · have zv:((l:ℤ).gcd (p*q))=1:=by
          by_contra hc; exact hne (jacobiSym.eq_zero_iff_not_coprime.mpr hc)
        rcases jacobiSym.eq_one_or_neg_one zv with h1 | h1<;>norm_num [h1]
    calc ∑l∈Pmid,(1+(J((l:ℤ) | (p*q)):ℝ))/(l:ℝ)
        ≤ ∑l∈Pz,(1+(J((l:ℤ) | (p*q)):ℝ))/(l:ℝ):=
            b57 (b56 _ _)
              (fun l _ _=>div_nonneg (S l) (b99 l))
      _≤∑l∈Pz,(1001/1000:ℝ)*((1+(J((l:ℤ) | (p*q)):ℝ))*(l:ℝ)^(-(1+η))):=by
            refine sum_le_sum fun l hl=>?_
            have j:(0:ℝ)<l:=by exact_mod_cast (b106.mp hl).2.pos
            have zw:(1:ℝ)/(l:ℝ)=(l:ℝ)^η*(l:ℝ)^(-(1+η)):=by
              rw [←b20 j,show η+ -(1+η)= -1 by ring,b40,one_div]
            have zx:0≤(1+(J((l:ℤ) | (p*q)):ℝ))*(l:ℝ)^(-(1+η)):=
              mul_nonneg (S l) (b6 j.le _)
            calc (1+(J((l:ℤ) | (p*q)):ℝ))/(l:ℝ)
                = (l:ℝ)^η*((1+(J((l:ℤ) | (p*q)):ℝ))*(l:ℝ)^(-(1+η))):=by
                    rw [div_eq_mul_one_div,zw]; ring
              _≤(1001/1000:ℝ)*((1+(J((l:ℤ) | (p*q)):ℝ))*(l:ℝ)^(-(1+η))):=
                    mul_le_mul_of_nonneg_right (zh l hl) zx
      _=(1001/1000:ℝ)*∑l∈Pz,(1+(J((l:ℤ) | (p*q)):ℝ))*(l:ℝ)^(-(1+η)):=by
            rw [←b53]
      _≤(1001/1000:ℝ)*((1005/1000:ℝ)*t):=by linarith only [zg,zk]
      _≤(1007/1000:ℝ)*t:=by linarith only [g]
  have zy:(973/1000:ℝ)*t≤∑l∈Pmid,(1 - (J((l:ℤ) | (p*q)):ℝ))/(l:ℝ):=by
    have zz:∑l∈Pmid,(1 - (J((l:ℤ) | (p*q)):ℝ))/(l:ℝ)=
        2*(∑l∈Pmid,(1:ℝ)/(l:ℝ)) -
        ∑l∈Pmid,(1+(J((l:ℤ) | (p*q)):ℝ))/(l:ℝ):=by
      rw [b53,←Finset.sum_sub_distrib]
      refine sum_congr rfl fun l _=>by ring
    linarith only [zz,M,zu]
  set Lpm:=Pmid.filter (fun l=>J((-(p:ℤ)) | l)=1∧J((-(q:ℤ)) | l)= -1)
  set Lmp:=Pmid.filter (fun l=>J((-(q:ℤ)) | l)=1∧J((-(p:ℤ)) | l)= -1)
  have c:∀ l∈Pmid,l.Prime∧3≤l∧L0<l∧l≤z0∧¬ l∣p∧¬ l∣q:=by
    intro l hl
    obtain ⟨zA,o⟩:=mem_filter.mp hl
    obtain ⟨zB,e⟩:=b106.mp zA
    have T:(L0:ℝ)<(l:ℝ):=by exact_mod_cast o
    have zC:p<l:=by exact_mod_cast (by linarith only [B,m,T]:(p:ℝ)<l)
    have zD:q<l:=by exact_mod_cast (by linarith only [E,m,T]:(q:ℝ)<l)
    exact ⟨e,by omega,o,b133.mp zB,
      Nat.not_dvd_of_pos_of_lt hp.pos zC,Nat.not_dvd_of_pos_of_lt hq.pos zD⟩
  have zE:∑l∈Pmid,(1 - (J((l:ℤ) | (p*q)):ℝ))/(l:ℝ)=
      (∑l∈Lpm,(2:ℝ)/(l:ℝ))+(∑l∈Lmp,(2:ℝ)/(l:ℝ)):=by
    have zF:Disjoint Lpm Lmp:=by
      rw [b73]; intro l h1 h2
      have ha:=(mem_filter.mp h1).2.1; have hb:=(mem_filter.mp h2).2.2; omega
    rw [←Finset.sum_union zF]
    have U:Lpm∪Lmp⊆Pmid:=b98 (b56 _ _) (b56 _ _)
    rw [←b92 U]
    have zG:∑l∈Pmid \ (Lpm∪Lmp),(1 - (J((l:ℤ) | (p*q)):ℝ))/(l:ℝ)=0:=by
      refine b91 fun l hl=>?_
      rw [mem_sdiff] at hl
      obtain ⟨e,v,_,_,zH,zI⟩:=c l hl.1
      have i:=jacobiSym_neg_mul_eq z A (e.odd_of_ne_two (by omega))
      have zJ:((-(p:ℤ)).gcd l)=1:=by
        rw [Int.neg_gcd,Int.gcd_natCast_natCast]; exact (e.coprime_iff_not_dvd.mpr zH).symm
      have zK:((-(q:ℤ)).gcd l)=1:=by
        rw [Int.neg_gcd,Int.gcd_natCast_natCast]; exact (e.coprime_iff_not_dvd.mpr zI).symm
      rcases jacobiSym.eq_one_or_neg_one zJ with a | a<;>
        rcases jacobiSym.eq_one_or_neg_one zK with b | b
      · rw [←i,a,b]; norm_num
      · exfalso; exact hl.2 (mem_union_left _ (mem_filter.mpr ⟨hl.1,a,b⟩))
      · exfalso; exact hl.2 (mem_union_right _ (mem_filter.mpr ⟨hl.1,b,a⟩))
      · rw [←i,a,b]; norm_num
    rw [zG,zero_add]
    refine sum_congr rfl fun l hl=>?_
    obtain ⟨e,v,_,_,_,_⟩:=c l (U hl)
    have i:=jacobiSym_neg_mul_eq z A (e.odd_of_ne_two (by omega))
    rcases mem_union.mp hl with h1 | h2
    · obtain ⟨_,a,b⟩:=mem_filter.mp h1; rw [←i,a,b]; norm_num
    · obtain ⟨_,b,a⟩:=mem_filter.mp h2; rw [←i,a,b]; norm_num
  have V:∀ L⊆Pmid,
      ∑l∈L,(2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2)≤(425/100:ℝ)*t:=by
    intro L hLP
    have zL:∀ l∈L,(2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2)≤(21/10:ℝ)*((1:ℝ)/(l:ℝ)):=by
      intro l hl
      obtain ⟨_,_,o,_,_,_⟩:=c l (hLP hl)
      have w:(100:ℝ)≤l:=by exact_mod_cast (by omega:100≤l)
      rw [mul_one_div,div_le_div_iff₀ (by nlinarith only [w]) (by linarith only [w])]
      nlinarith only [w]
    have zM:∑l∈L,(1:ℝ)/(l:ℝ)≤(201/100:ℝ)*t:=by
      calc ∑l∈L,(1:ℝ)/(l:ℝ)
          ≤ ∑l∈Pz,(1:ℝ)/(l:ℝ):=
              b57 (hLP.trans (b56 _ _))
                (fun _ _ _=>by positivity)
        _≤2*b0 (b0 (z0:ℝ))+8:=mertens_upper z0 (by omega)
        _≤(201/100:ℝ)*t:=by linarith only [H,f]
    calc ∑l∈L,(2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2)
        ≤ ∑l∈L,(21/10:ℝ)*((1:ℝ)/(l:ℝ)):=sum_le_sum zL
      _=(21/10:ℝ)*∑l∈L,(1:ℝ)/(l:ℝ):=by rw [←b53]
      _≤(21/10:ℝ)*((201/100:ℝ)*t):=by linarith only [zM]
      _≤(425/100:ℝ)*t:=by linarith only [g]
  have W:∀ L⊆Pmid,
      ∑l∈L,(2:ℝ)/(l:ℝ)≤∑l∈L,(2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2):=by
    intro L hLP
    refine sum_le_sum fun l hl=>?_
    obtain ⟨_,v,_,_,_,_⟩:=c l (hLP hl)
    have y:(3:ℝ)≤l:=by exact_mod_cast v
    rw [div_le_div_iff₀ (by linarith only [y]) (by nlinarith only [y])]
    nlinarith only [y]
  by_cases Y:(485/1000:ℝ)*t≤∑l∈Lpm,(2:ℝ)/(l:ℝ)
  · refine ⟨Lpm,fun l hl=>?_,Or.inl fun l hl=>?_,
      Y.trans (W Lpm (b56 _ _)),
      V Lpm (b56 _ _)⟩
    · obtain ⟨h1,h2,h3,h4,_,_⟩:=c l (b56 _ _ hl); exact ⟨h1,h2,h3,h4⟩
    · obtain ⟨_,_,_,_,h5,h6⟩:=c l (b56 _ _ hl)
      exact ⟨h5,h6,(mem_filter.mp hl).2.1,(mem_filter.mp hl).2.2⟩
  · have zN:(485/1000:ℝ)*t≤∑l∈Lmp,(2:ℝ)/(l:ℝ):=by
      linarith only [Y,zy,zE,g]
    refine ⟨Lmp,fun l hl=>?_,Or.inr fun l hl=>?_,
      zN.trans (W Lmp (b56 _ _)),
      V Lmp (b56 _ _)⟩
    · obtain ⟨h1,h2,h3,h4,_,_⟩:=c l (b56 _ _ hl); exact ⟨h1,h2,h3,h4⟩
    · obtain ⟨_,_,_,_,h5,h6⟩:=c l (b56 _ _ hl)
      exact ⟨h6,h5,(mem_filter.mp hl).2.1,(mem_filter.mp hl).2.2⟩
lemma selberg_SD_lower_bound {x:ℝ} (hx:b1 (b1 20000)≤x)
    {L:Finset ℕ}
    (hL:∀ l∈L,l.Prime∧3≤l∧Nat.floor (b0 x^2)<l∧
      l≤Nat.floor (b1 (b0 x/(210*b0 (b0 x)))))
    (m:(485/1000:ℝ)*b0 (b0 x)≤
      ∑l∈L,(2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2))
    (n:∑l∈L,(2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2)≤
      (425/100:ℝ)*b0 (b0 x)):
    let u:=b0 x
    let D:=Nat.floor (b1 (u/20))
    let U:=(Icc 1 D).filter (fun d=>Squarefree d∧d.primeFactors⊆L)
    u^((48:ℝ)/100)≤∑e∈U,gS e:=by
  intro u D U
  set t:=b0 u
  set L0:=Nat.floor (u^2)
  set z0:=Nat.floor (b1 (u/(210*t)))
  set M:=Nat.floor (10*t)
  obtain ⟨_,_,o,b,f,_,_,_⟩:=basic_scale_bounds hx
  have p:0<t:=by linarith only [b]
  have q:100≤L0:=by
    rw [b118 (by positivity)]; push_cast; nlinarith only [f]
  have v:1≤z0:=by
    rw [b118 (b26 _),b121]
    exact b33 (by positivity)
  have w:(z0:ℝ)≤b1 (u/(210*t)):=b100 (b26 _)
  have y:z0^M≤D:=by
    have z:((z0^M:ℕ):ℝ)≤b1 (u/20) - 1:=by
      rw [b130]
      have h1:(z0:ℝ)^M≤(b1 (u/(210*t)))^M:=
        pow_le_pow_left₀ (b99 z0) w M
      rw [←b22] at h1
      have A:(M:ℝ)≤10*t:=b100 (by positivity)
      have B:(M:ℝ)*(u/(210*t))≤u/21:=by
        have:=mul_le_mul_of_nonneg_right A (by positivity:(0:ℝ)≤u/(210*t))
        have E:(10*t)*(u/(210*t))=u/21:=by field_simp [p.ne']; ring
        linarith only [this,E]
      have F:b1 (u/20)=b1 (u/21)*b1 (u/420):=by
        rw [←b14]; congr 1; ring
      have h3:2≤b1 (u/420):=by
        linarith only [b13 (u/420),f]
      have h4:1≤b1 (u/21):=b33 (by positivity)
      have h2:b1 (u/21)+1≤b1 (u/20):=by nlinarith only [F,h3,h4]
      exact h1.trans ((b10.mpr B).trans (by linarith only [h2]))
    have G:=b122 (b1 (u/20))
    have H:((z0^M:ℕ):ℝ)<(D:ℝ)+1:=by linarith only [z,G]
    have zi:z0^M<D+1:=by exact_mod_cast H
    omega
  let φ:ℕ→ℝ:=fun l=>(2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2)
  have h:=selberg_SD_chernoff_lower (fun l hl=>⟨(hL l hl).1,(hL l hl).2.1⟩)
    v (fun l hl=>(hL l hl).2.2.2) y
  change (∏l∈L,(1+φ l)) - ((1:ℝ)/2)^M*(∏l∈L,(1+2*φ l))≤∑e∈U,gS e at h
  have a:∀ l∈L,0≤φ l:=by
    intro l hl; dsimp only [φ]
    have J:(3:ℝ)≤l:=by exact_mod_cast (hL l hl).2.1
    have:(0:ℝ)<2*(l:ℝ) - 1:=by linarith only [J]
    positivity
  have i:∀ l∈L,φ l≤3/(l:ℝ):=by
    intro l hl; dsimp only [φ]
    have c:(100:ℝ)≤l:=by
      have:=(hL l hl).2.2.1; exact_mod_cast (by omega:100≤l)
    rw [div_le_div_iff₀ (by nlinarith only [c]) (by linarith only [c])]
    nlinarith only [c]
  have P:b1 ((∑l∈L,φ l) - 1)≤∏l∈L,(1+φ l):=by
    rw [←b19 (b61 fun l hl=>by linarith only [a l hl]),b10]
    rw [Real.log_prod fun l hl=>by linarith only [a l hl]]
    have h1:∑l∈L,(φ l - (φ l)^2)≤∑l∈L,b0 (1+φ l):=
      sum_le_sum fun l hl=>sub_sq_le_log_one_add (a l hl)
    rw [sum_sub_distrib] at h1
    have S:∑l∈L,(φ l)^2≤1:=by
      calc ∑l∈L,(φ l)^2
          ≤ ∑l∈L,9*((1:ℝ)/((l:ℝ)^2)):=by
              refine sum_le_sum fun l hl=>?_
              have T:=sq_le_sq' (by linarith only [a l hl,i l hl]) (i l hl)
              calc (φ l)^2≤(3/(l:ℝ))^2:=T
                _=9*((1:ℝ)/((l:ℝ)^2)):=by ring
        _=9*∑l∈L,(1:ℝ)/((l:ℝ)^2):=by rw [←b53]
        _≤9*∑g∈Icc (L0+1) z0,(1:ℝ)/((g:ℝ)^2):=by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              refine b57 ?_ (fun _ _ _=>by positivity)
              intro l hl
              exact mem_Icc.mpr ⟨by have:=(hL l hl).2.2.1; omega,(hL l hl).2.2.2⟩
        _≤9*(1/(L0:ℝ)):=mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le L0 z0 (by omega)) (by norm_num)
        _≤1:=by
              have j:(100:ℝ)≤L0:=by exact_mod_cast q
              rw [mul_one_div,div_le_one (by linarith only [j])]; linarith only [j]
    linarith only [h1,S]
  have V:((1:ℝ)/2)^M*(∏l∈L,(1+2*φ l))≤
      b1 (2*(∑l∈L,φ l) - (M:ℝ)*b0 2):=by
    have h1:∏l∈L,(1+2*φ l)≤∏l∈L,b1 (2*φ l):=
      b84 (fun l hl=>by linarith only [a l hl])
        (fun l _=>by linarith only [b13 (2*φ l)])
    rw [←Real.exp_sum,←b53] at h1
    have W:((1:ℝ)/2)^M=b1 (-((M:ℝ)*b0 2)):=by
      rw [b39,b22,b19 (by norm_num),one_div,inv_pow]
    rw [W,sub_eq_add_neg,b14,mul_comm (b1 (2*_))]
    exact mul_le_mul_of_nonneg_left h1 (b26 _)
  have Y:(10:ℝ)*t - 1≤(M:ℝ):=(b122 (10*t)).le
  have k:(1/2:ℝ)*b1 ((∑l∈L,φ l) - 1)=
      b1 ((∑l∈L,φ l) - 1 - b0 2):=by
    conv_rhs=>rw [Real.exp_sub,b19 (by norm_num)]
    ring
  have za:b1 (2*(∑l∈L,φ l) - (M:ℝ)*b0 2)≤
      (1/2:ℝ)*b1 ((∑l∈L,φ l) - 1):=by
    rw [k,b10]
    have zb:=Real.log_two_gt_d9
    have zc:=b35
    have zd:(69/10:ℝ)*t - 1≤(M:ℝ)*b0 2:=by
      nlinarith only [Y,zb,b]
    have ze:∑l∈L,φ l≤(425/100:ℝ)*t:=n
    linarith only [ze,zd,b,zc]
  have zf:u^((48:ℝ)/100)≤(1/2:ℝ)*b1 ((∑l∈L,φ l) - 1):=by
    rw [b25 o,k,b10]
    have zg:=b35
    have zh:(485/1000:ℝ)*t≤∑l∈L,φ l:=m
    change t*(48/100:ℝ)≤(∑l∈L,φ l) - 1 - b0 2
    linarith only [zh,zg,b]
  linarith only [h,P,V,za,zf]
lemma oriented_pair_inter_bound {x:ℝ} (hx:b1 (b1 20000)≤x)
    {p q:ℕ} (hp:p.Prime)
    (Y:b0 x^betaConst≤(p:ℝ))
    {L:Finset ℕ}
    (hL:∀ l∈L,l.Prime∧3≤l∧Nat.floor (b0 x^2)<l∧
      l≤Nat.floor (b1 (b0 x/(210*b0 (b0 x))))∧
      ¬ l∣p∧¬ l∣q∧J((-(p:ℤ)) | l)=1∧J((-(q:ℤ)) | l)= -1)
    (za:(485/1000:ℝ)*b0 (b0 x)≤
      ∑l∈L,(2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2))
    (zb:∑l∈L,(2*(l:ℝ) - 1)/(((l:ℝ) - 1)^2)≤
      (425/100:ℝ)*b0 (b0 x)):
    let y:=b0 x^betaConst
    let S (r:ℕ):=(Icc 1 (Nat.floor x)).filter fun n=>
      ∃ u v:ℕ,0<u∧0<v∧n=u^2+r^3*v^2
    (((S p∩S q).card:ℝ))≤
      6*x/(y^((3:ℝ)/2)*b0 x^((48:ℝ)/100)):=by
  intro y S
  set u:=b0 x
  set t:=b0 u
  set L0:=Nat.floor (u^2)
  set z0:=Nat.floor (b1 (u/(210*t)))
  set D:=Nat.floor (b1 (u/20))
  obtain ⟨b,A,a,i,c,_,B,_⟩:=basic_scale_bounds hx
  change 0<u at a
  change 20000≤t at i
  change (10^15:ℝ)≤u at c
  change y≤u at B
  have zP:0<t:=by linarith only [i]
  have E:0<y:=b4 a _
  have zc:y^((3:ℝ)/2)≤(p:ℝ)^((3:ℝ)/2):=
    b32 E.le Y (by norm_num)
  have zQ:100≤L0:=by
    rw [b118 (by positivity)]; push_cast; nlinarith only [c]
  have zd:u^2/2≤(L0:ℝ):=by
    have ze:=b122 (u^2); nlinarith only [c,ze]
  have F:(L0:ℝ)≤u^2:=b100 (by positivity)
  have zf:(z0:ℝ)≤b1 (u/(210*t)):=b100 (b26 _)
  have zg:1≤D:=by
    rw [b118 (b26 _),b121]
    exact b33 (by positivity)
  have zh:(D:ℝ)≤b1 (u/20):=b100 (b26 _)
  set U:=(Icc 1 D).filter (fun d=>Squarefree d∧d.primeFactors⊆L)
  set SD:ℝ:=∑e∈U,gS e
  have zi:u^((48:ℝ)/100)≤SD:=
    selberg_SD_lower_bound hx (fun l hl=>⟨(hL l hl).1,(hL l hl).2.1,(hL l hl).2.2.1,(hL l hl).2.2.2.1⟩)
      za zb
  have G:=pair_inter_three_way_bound A hp.pos (by omega:1≤L0)
    (fun l hl=>⟨(hL l hl).1,(hL l hl).2.1,(hL l hl).2.2.1,(hL l hl).2.2.2.2.1,
      (hL l hl).2.2.2.2.2.1,(hL l hl).2.2.2.2.2.2.2⟩)
  dsimp only at G
  set Ag:=fun g:ℕ=>Nat.floor (b2 x/(g:ℝ))
  set Bg:=fun g:ℕ=>Nat.floor (b2 (x/((p:ℝ)^3))/(g:ℝ))
  have zj:b2 x*b2 (x/((p:ℝ)^3))=x/((p:ℝ)^((3:ℝ)/2)):=by
    rw [b47 b.le,←mul_div_assoc,b42 b.le]
    congr 1
    rw [b29,←b17 (p:ℝ) 3,←b9 (b99 p)]
    norm_num
  have H:∑g∈Icc 1 L0,((Ag g:ℝ)*(Bg g:ℝ))≤2*(x/((p:ℝ)^((3:ℝ)/2))):=by
    have zk:∀ g∈Icc 1 L0,((Ag g:ℝ)*(Bg g:ℝ))≤
        (x/((p:ℝ)^((3:ℝ)/2)))*((1:ℝ)/((g:ℝ)^2)):=by
      intro g hg
      have zR:(0:ℝ)<g:=by exact_mod_cast (mem_Icc.mp hg).1
      have hA:(Ag g:ℝ)≤b2 x/(g:ℝ):=b100 (by positivity)
      have hB:(Bg g:ℝ)≤b2 (x/((p:ℝ)^3))/(g:ℝ):=b100 (by positivity)
      calc (Ag g:ℝ)*(Bg g:ℝ)
          ≤ (b2 x/(g:ℝ))*(b2 (x/((p:ℝ)^3))/(g:ℝ)):=
              mul_le_mul hA hB (b99 _) (by positivity)
        _=(b2 x*b2 (x/((p:ℝ)^3)))*((1:ℝ)/((g:ℝ)^2)):=by ring
        _=(x/((p:ℝ)^((3:ℝ)/2)))*((1:ℝ)/((g:ℝ)^2)):=by rw [zj]
    calc ∑g∈Icc 1 L0,((Ag g:ℝ)*(Bg g:ℝ))
        ≤ ∑g∈Icc 1 L0,(x/((p:ℝ)^((3:ℝ)/2)))*((1:ℝ)/((g:ℝ)^2)):=sum_le_sum zk
      _=(x/((p:ℝ)^((3:ℝ)/2)))*∑g∈Icc 1 L0,(1:ℝ)/((g:ℝ)^2):=by rw [←b53]
      _≤(x/((p:ℝ)^((3:ℝ)/2)))*2:=
            mul_le_mul_of_nonneg_left (sum_inv_sq_from_one_le_two L0) (by positivity)
      _=2*(x/((p:ℝ)^((3:ℝ)/2))):=by ring
  have j:x/((p:ℝ)^((3:ℝ)/2))≤x/(y^((3:ℝ)/2)):=
    div_le_div_of_nonneg_left b.le (by positivity) zc
  have M:u^((48:ℝ)/100)≤u:=by
    conv_rhs=>rw [←b23 u]
    exact b7 (by linarith only [c]) (by norm_num)
  have P:10*u^((48:ℝ)/100)≤(L0:ℝ):=by
    nlinarith only [M,zd,c]
  have zl:(x/((p:ℝ)^((3:ℝ)/2)))*(1/(L0:ℝ))≤
      x/(y^((3:ℝ)/2)*u^((48:ℝ)/100)):=by
    have k:1/(L0:ℝ)≤1/u^((48:ℝ)/100):=
      one_div_le_one_div_of_le (b4 a _) (by linarith only [P,b4 a ((48:ℝ)/100)])
    calc (x/((p:ℝ)^((3:ℝ)/2)))*(1/(L0:ℝ))
        ≤ (x/(y^((3:ℝ)/2)))*(1/u^((48:ℝ)/100)):=
            mul_le_mul j k (by positivity) (by positivity)
      _=x/(y^((3:ℝ)/2)*u^((48:ℝ)/100)):=by ring
  have T:(10:ℝ)*u^2*b1 ((81:ℝ)/100*u)≤
      x/(y^((3:ℝ)/2)*u^((48:ℝ)/100)):=by
    rw [le_div_iff₀ (by positivity)]
    have zm:y^((3:ℝ)/2)≤u^2:=by
      calc y^((3:ℝ)/2)≤u^((3:ℝ)/2):=b32 E.le B (by norm_num)
        _≤u^(2:ℝ):=b7 (by linarith only [c]) (by norm_num)
        _=u^2:=b49 u
    have zn:(10:ℝ)*u^2*(y^((3:ℝ)/2)*u^((48:ℝ)/100))≤b1 ((19:ℝ)/100*u):=by
      have h1:(10:ℝ)*u^2*(y^((3:ℝ)/2)*u^((48:ℝ)/100))≤10*u^5:=by
        have zo:=mul_le_mul zm M (b6 a.le _) (by positivity)
        have h2:=mul_le_mul_of_nonneg_left zo (by positivity:(0:ℝ)≤10*u^2)
        have m:(10:ℝ)*u^2*(u^2*u)=10*u^5:=by ring
        linarith only [h2,m]
      have h2:(10:ℝ)*u^5≤b1 ((19:ℝ)/100*u):=by
        have h7:=Real.sum_le_exp_of_nonneg (by positivity:(0:ℝ)≤(19:ℝ)/100*u) 7
        simp [b63,Nat.factorial] at h7
        have zp:(0:ℝ)≤1+19/100*u+(19/100*u)^2/2+
            (19/100*u)^3/6+(19/100*u)^4/24+(19/100*u)^5/120:=by positivity
        have hc:(10:ℝ)≤(19/100:ℝ)^6/720*u:=by linarith only [c]
        have h6:(10:ℝ)*u^5≤((19:ℝ)/100*u)^6/720:=by
          have m:((19:ℝ)/100*u)^6/720=((19/100:ℝ)^6/720*u)*u^5:=by ring
          rw [m]; exact mul_le_mul_of_nonneg_right hc (by positivity)
        linarith only [h7,zp,h6]
      linarith only [h1,h2]
    calc (10:ℝ)*u^2*b1 ((81:ℝ)/100*u)*(y^((3:ℝ)/2)*u^((48:ℝ)/100))
        = ((10:ℝ)*u^2*(y^((3:ℝ)/2)*u^((48:ℝ)/100)))*b1 ((81:ℝ)/100*u):=by ring
      _≤b1 ((19:ℝ)/100*u)*b1 ((81:ℝ)/100*u):=
            mul_le_mul_of_nonneg_right zn (b26 _)
      _=b1 u:=by rw [←b14]; congr 1; ring
      _=x:=b19 b
  have V:b2 x=b1 (u/2):=by
    rw [b29,b25 b]; congr 1; dsimp only [u]; ring
  have zq:∑g∈Icc 1 L0,∑l∈L,(2*((Bg g:ℝ))*(((Ag g:ℝ))/((l:ℝ)^2)+1))≤
      2*x/(y^((3:ℝ)/2)*u^((48:ℝ)/100)):=by
    have zr:∑g∈Icc 1 L0,∑l∈L,(2*((Bg g:ℝ))*(((Ag g:ℝ))/((l:ℝ)^2)+1))=
        2*(∑g∈Icc 1 L0,((Ag g:ℝ)*(Bg g:ℝ)))*(∑l∈L,(1:ℝ)/((l:ℝ)^2))+
        2*(L.card:ℝ)*(∑g∈Icc 1 L0,(Bg g:ℝ)):=by
      have h1:∀ g∈Icc 1 L0,
          ∑l∈L,(2*((Bg g:ℝ))*(((Ag g:ℝ))/((l:ℝ)^2)+1))=
          2*((Ag g:ℝ)*(Bg g:ℝ))*(∑l∈L,(1:ℝ)/((l:ℝ)^2))+
          2*(L.card:ℝ)*(Bg g:ℝ):=by
        intro g _
        have zs:∀ l∈L,2*((Bg g:ℝ))*(((Ag g:ℝ))/((l:ℝ)^2)+1)=
            (2*((Ag g:ℝ)*(Bg g:ℝ)))*((1:ℝ)/((l:ℝ)^2))+2*(Bg g:ℝ):=fun l _=>by ring
        rw [sum_congr rfl zs,sum_add_distrib,←b53,b59,nsmul_eq_mul]; ring
      rw [sum_congr rfl h1,sum_add_distrib,←b87,←b53,←b53]
    rw [zr]
    have zt:∑l∈L,(1:ℝ)/((l:ℝ)^2)≤1/(L0:ℝ):=by
      calc ∑l∈L,(1:ℝ)/((l:ℝ)^2)
          ≤ ∑g∈Icc (L0+1) z0,(1:ℝ)/((g:ℝ)^2):=by
              refine b57 ?_ (fun _ _ _=>by positivity)
              intro l hl; exact mem_Icc.mpr ⟨by have:=(hL l hl).2.2.1; omega,(hL l hl).2.2.2.1⟩
        _≤1/(L0:ℝ):=sum_inv_sq_tail_le L0 z0 (by omega)
    have zu:2*(∑g∈Icc 1 L0,((Ag g:ℝ)*(Bg g:ℝ)))*(∑l∈L,(1:ℝ)/((l:ℝ)^2))≤
        x/(y^((3:ℝ)/2)*u^((48:ℝ)/100)):=by
      have hA:2*(∑g∈Icc 1 L0,((Ag g:ℝ)*(Bg g:ℝ)))≤4*(x/(y^((3:ℝ)/2))):=by
        linarith only [H,j]
      have h1:=mul_le_mul hA zt (b76 fun _ _=>by positivity) (by positivity)
      have k:4*(1/(L0:ℝ))≤1/u^((48:ℝ)/100):=by
        rw [mul_one_div,div_le_div_iff₀ (by positivity) (b4 a _)]
        linarith only [P,b4 a ((48:ℝ)/100)]
      calc 2*(∑g∈Icc 1 L0,((Ag g:ℝ)*(Bg g:ℝ)))*(∑l∈L,(1:ℝ)/((l:ℝ)^2))
          ≤ (x/(y^((3:ℝ)/2)))*(4*(1/(L0:ℝ))):=by linarith only [h1]
        _≤(x/(y^((3:ℝ)/2)))*(1/u^((48:ℝ)/100)):=
            mul_le_mul_of_nonneg_left k (by positivity)
        _=x/(y^((3:ℝ)/2)*u^((48:ℝ)/100)):=by ring
    have zv:(L.card:ℝ)≤b1 (u/(210*t)):=by
      have zw:L⊆Icc 1 z0:=fun l hl=>mem_Icc.mpr ⟨(hL l hl).1.pos,(hL l hl).2.2.2.1⟩
      have zx:L.card≤z0:=by have:=b67 zw; rw [b112] at this; omega
      exact (by exact_mod_cast zx:(L.card:ℝ)≤z0).trans zf
    have zy:∑g∈Icc 1 L0,(Bg g:ℝ)≤(L0:ℝ)*b2 x:=by
      calc ∑g∈Icc 1 L0,(Bg g:ℝ)
          ≤ ∑_g∈Icc 1 L0,b2 x:=by
              refine sum_le_sum fun g hg=>?_
              have h:(1:ℝ)≤g:=by exact_mod_cast (mem_Icc.mp hg).1
              have o:(1:ℝ)≤(p:ℝ)^3:=by exact_mod_cast (one_le_pow₀ hp.pos)
              exact (b100 (by positivity)).trans
                ((div_le_self (b18 _) h).trans (b15 (div_le_self b.le o)))
        _=(L0:ℝ)*b2 x:=by rw [b59,b112,nsmul_eq_mul]; simp
    have zz:2*(L.card:ℝ)*(∑g∈Icc 1 L0,(Bg g:ℝ))≤
        x/(y^((3:ℝ)/2)*u^((48:ℝ)/100)):=by
      have zA:b1 (u/(210*t))*b2 x≤b1 ((81:ℝ)/100*u):=by
        rw [V,←b14,b10]
        have:u/(210*t)≤u/100:=by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          exact mul_le_mul_of_nonneg_left (by linarith only [i]) a.le
        linarith only [this,a]
      have zB:(L.card:ℝ)*(∑g∈Icc 1 L0,(Bg g:ℝ))≤
          b1 (u/(210*t))*((L0:ℝ)*b2 x):=
        mul_le_mul zv zy (b76 fun _ _=>b99 _) (b26 _)
      have zC:(L0:ℝ)*(b1 (u/(210*t))*b2 x)≤
          u^2*b1 ((81:ℝ)/100*u):=
        mul_le_mul F zA (by positivity) (by positivity)
      have zD:b1 (u/(210*t))*((L0:ℝ)*b2 x)=
          (L0:ℝ)*(b1 (u/(210*t))*b2 x):=by ring
      have w:(0:ℝ)≤u^2*b1 ((81:ℝ)/100*u):=by positivity
      linarith only [zB,zC,zD,T,w]
    have f:2*x/(y^((3:ℝ)/2)*u^((48:ℝ)/100))=
        2*(x/(y^((3:ℝ)/2)*u^((48:ℝ)/100))):=by ring
    linarith only [zu,zz,f]
  have zE:∑g∈Icc 1 L0,(((Icc 1 (Ag g)×ˢ Icc 1 (Bg g)).filter
        (fun ab=>∀ l∈L,¬ l∣ab.1^2+p^3*ab.2^2)).card:ℝ)≤
      3*x/(y^((3:ℝ)/2)*u^((48:ℝ)/100)):=by
    have zF:∀ l∈L,l.Prime∧3≤l∧¬ l∣p∧J((-(p:ℤ)) | l)=1:=
      fun l hl=>⟨(hL l hl).1,(hL l hl).2.1,(hL l hl).2.2.2.2.1,(hL l hl).2.2.2.2.2.2.1⟩
    have h1:∑g∈Icc 1 L0,(((Icc 1 (Ag g)×ˢ Icc 1 (Bg g)).filter
          (fun ab=>∀ l∈L,¬ l∣ab.1^2+p^3*ab.2^2)).card:ℝ)≤
        (∑g∈Icc 1 L0,((Ag g:ℝ)*(Bg g:ℝ)))/SD+
        ∑g∈Icc 1 L0,((D:ℝ)^2)*((D:ℝ)^4)*((Ag g:ℝ)+(Bg g:ℝ)+1):=by
      rw [Finset.sum_div,←b72]
      refine sum_le_sum fun g _=>rect_sifted_upper zF zg
    have zG:(∑g∈Icc 1 L0,((Ag g:ℝ)*(Bg g:ℝ)))/SD≤
        2*x/(y^((3:ℝ)/2)*u^((48:ℝ)/100)):=by
      calc (∑g∈Icc 1 L0,((Ag g:ℝ)*(Bg g:ℝ)))/SD
          ≤ (2*(x/(y^((3:ℝ)/2))))/u^((48:ℝ)/100):=
              div_le_div₀ (by positivity) (by linarith only [H,j])
                (b4 a _) zi
        _=2*x/(y^((3:ℝ)/2)*u^((48:ℝ)/100)):=by ring
    have zH:∑g∈Icc 1 L0,((D:ℝ)^2)*((D:ℝ)^4)*((Ag g:ℝ)+(Bg g:ℝ)+1)≤
        x/(y^((3:ℝ)/2)*u^((48:ℝ)/100)):=by
      have zI:((D:ℝ)^2)*((D:ℝ)^4)≤b1 ((3:ℝ)/10*u):=by
        have W:(D:ℝ)^6≤(b1 (u/20))^6:=pow_le_pow_left₀ (b99 D) zh 6
        rw [←b22] at W
        have zJ:((D:ℝ)^2)*((D:ℝ)^4)=(D:ℝ)^6:=by ring
        have zK:((6:ℕ):ℝ)*(u/20)=(3:ℝ)/10*u:=by norm_num; ring
        rw [zJ,←zK]; exact W
      have zL:∀ g∈Icc 1 L0,
          ((D:ℝ)^2)*((D:ℝ)^4)*((Ag g:ℝ)+(Bg g:ℝ)+1)≤
          3*b1 ((81:ℝ)/100*u):=by
        intro g hg
        have h:(1:ℝ)≤g:=by exact_mod_cast (mem_Icc.mp hg).1
        have o:(1:ℝ)≤(p:ℝ)^3:=by exact_mod_cast (one_le_pow₀ hp.pos)
        have hA:(Ag g:ℝ)≤b2 x:=
          (b100 (by positivity)).trans (div_le_self (b18 _) h)
        have hB:(Bg g:ℝ)≤b2 x:=
          (b100 (by positivity)).trans
            ((div_le_self (b18 _) h).trans (b15 (div_le_self b.le o)))
        have zM:(1:ℝ)≤b2 x:=by rw [Real.one_le_sqrt]; exact A
        have zN:(Ag g:ℝ)+(Bg g:ℝ)+1≤3*b1 (u/2):=by
          rw [←V]; linarith only [hA,hB,zM]
        calc ((D:ℝ)^2)*((D:ℝ)^4)*((Ag g:ℝ)+(Bg g:ℝ)+1)
            ≤ b1 ((3:ℝ)/10*u)*(3*b1 (u/2)):=
                mul_le_mul zI zN (by positivity) (b26 _)
          _=3*b1 ((8:ℝ)/10*u):=by
                rw [←mul_assoc,mul_comm _ 3,mul_assoc,←b14]; congr 2; ring
          _≤3*b1 ((81:ℝ)/100*u):=
                mul_le_mul_of_nonneg_left (b10.mpr (by linarith only [a])) (by norm_num)
      calc ∑g∈Icc 1 L0,((D:ℝ)^2)*((D:ℝ)^4)*((Ag g:ℝ)+(Bg g:ℝ)+1)
          ≤ ∑_g∈Icc 1 L0,(3*b1 ((81:ℝ)/100*u)):=sum_le_sum zL
        _=(L0:ℝ)*(3*b1 ((81:ℝ)/100*u)):=by
              rw [b59,b112,nsmul_eq_mul]; simp
        _≤u^2*(3*b1 ((81:ℝ)/100*u)):=
              mul_le_mul_of_nonneg_right F (by positivity)
        _≤10*u^2*b1 ((81:ℝ)/100*u):=by
              have w:(0:ℝ)≤u^2*b1 ((81:ℝ)/100*u):=by positivity
              linarith only [w]
        _≤x/(y^((3:ℝ)/2)*u^((48:ℝ)/100)):=T
    have f:2*x/(y^((3:ℝ)/2)*u^((48:ℝ)/100))=
        2*(x/(y^((3:ℝ)/2)*u^((48:ℝ)/100))):=by ring
    have z:3*x/(y^((3:ℝ)/2)*u^((48:ℝ)/100))=
        3*(x/(y^((3:ℝ)/2)*u^((48:ℝ)/100))):=by ring
    linarith only [h1,zG,zH,f,z]
  have f:2*x/(y^((3:ℝ)/2)*u^((48:ℝ)/100))=
      2*(x/(y^((3:ℝ)/2)*u^((48:ℝ)/100))):=by ring
  have z:3*x/(y^((3:ℝ)/2)*u^((48:ℝ)/100))=
      3*(x/(y^((3:ℝ)/2)*u^((48:ℝ)/100))):=by ring
  have zO:6*x/(y^((3:ℝ)/2)*u^((48:ℝ)/100))=
      6*(x/(y^((3:ℝ)/2)*u^((48:ℝ)/100))):=by ring
  change (((S p∩S q).card:ℝ))≤6*x/(y^((3:ℝ)/2)*u^((48:ℝ)/100))
  linarith only [G,zl,zq,zE,f,z,zO]
end BG9
theorem overlapBG:BG1.H2:=by
  unfold BG1.H2
  rw [Filter.eventually_atTop]
  refine ⟨b1 (b1 20000),fun x hx=>?_⟩
  intro y S r P hP
  obtain ⟨j,_,a,k,_,_,_,_⟩:=BG9.basic_scale_bounds hx
  have m:y=b0 x^BG9.betaConst:=rfl
  have f:0<y:=b4 a _
  have n:∀ p∈P,∀ q∈P.erase p,
      (((S p∩S q).card:ℝ))≤
        6*x/(y^((3:ℝ)/2)*b0 x^((48:ℝ)/100)):=by
    intro p hp q hq
    have o:q∈P:=Finset.mem_of_mem_erase hq
    have t:p≠q:=(Finset.ne_of_mem_erase hq).symm
    obtain ⟨c,u,hp2,v,e⟩:=hP p hp
    obtain ⟨g,w,hq2,z,A⟩:=hP q o
    obtain ⟨L,b,B,h,i⟩:=
      BG9.exists_good_sifting_primes hx c g (u.trans w.symm) hp2 hq2 t e A
    rcases B with d | hLmp
    · exact BG9.oriented_pair_inter_bound hx c v
        (fun l hl=>⟨(b l hl).1,(b l hl).2.1,(b l hl).2.2.1,(b l hl).2.2.2,
          (d l hl).1,(d l hl).2.1,(d l hl).2.2.1,(d l hl).2.2.2⟩)
        h i
    · rw [Finset.inter_comm]
      exact BG9.oriented_pair_inter_bound hx g z
        (fun l hl=>⟨(b l hl).1,(b l hl).2.1,(b l hl).2.2.1,(b l hl).2.2.2,
          (hLmp l hl).1,(hLmp l hl).2.1,(hLmp l hl).2.2.1,(hLmp l hl).2.2.2⟩)
        h i
  have E:(P.card:ℝ)≤8*y:=by
    have F:P⊆b50 1 (Nat.floor (8*y)):=by
      intro p hp
      obtain ⟨c,_,_,_,e⟩:=hP p hp
      exact b51.mpr ⟨c.pos,(b118 (by positivity)).mpr e⟩
    have G:P.card≤Nat.floor (8*y):=by
      have:=b67 F; rw [b112] at this; omega
    exact (by exact_mod_cast G:(P.card:ℝ)≤Nat.floor (8*y)).trans (b100 (by positivity))
  have H:(∑p∈P,∑q∈P.erase p,(((S p∩S q).card:ℝ)))≤
      (8*y)^2*(6*x/(y^((3:ℝ)/2)*b0 x^((48:ℝ)/100))):=by
    calc ∑p∈P,∑q∈P.erase p,(((S p∩S q).card:ℝ))
        ≤ ∑p∈P,∑_q∈P.erase p,(6*x/(y^((3:ℝ)/2)*b0 x^((48:ℝ)/100))):=
            b54 fun p hp=>b54 fun q hq=>n p hp q hq
      _≤∑_p∈P,(P.card:ℝ)*(6*x/(y^((3:ℝ)/2)*b0 x^((48:ℝ)/100))):=by
            refine b54 fun p _=>?_
            rw [b59,nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast b67 (Finset.erase_subset p P)
      _=(P.card:ℝ)^2*(6*x/(y^((3:ℝ)/2)*b0 x^((48:ℝ)/100))):=by
            rw [b59,nsmul_eq_mul]; ring
      _≤(8*y)^2*(6*x/(y^((3:ℝ)/2)*b0 x^((48:ℝ)/100))):=by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact pow_le_pow_left₀ (b99 _) E 2
  have J:(8*y)^2*(6*x/(y^((3:ℝ)/2)*b0 x^((48:ℝ)/100)))≤
      x/b0 x^(Erdos1081.alpha+1/100):=by
    have M:y^2/y^((3:ℝ)/2)=y^((1:ℝ)/2):=by
      rw [←b49 y,←Real.rpow_sub f]; norm_num
    have T:(8*y)^2*(6*x/(y^((3:ℝ)/2)*b0 x^((48:ℝ)/100)))=
        (384*x)/(b0 x^((48:ℝ)/100 - BG9.betaConst/2)):=by
      have U:y^((1:ℝ)/2)=b0 x^(BG9.betaConst/2):=by
        rw [m,←b9 a.le]; congr 1; ring
      have V:b0 x^((48:ℝ)/100 - BG9.betaConst/2)=
          b0 x^((48:ℝ)/100)/b0 x^(BG9.betaConst/2):=
        Real.rpow_sub a _ _
      rw [V,←U,←M]
      have W:y^((3:ℝ)/2)≠0:=(b4 f _).ne'
      have Y:b0 x^((48:ℝ)/100)≠0:=(b4 a _).ne'
      field_simp [W,Y]; ring
    rw [T,div_le_div_iff₀ (b4 a _) (b4 a _)]
    have za:=BG9.betaConst_bounds
    have zb:=BG9.alpha_plus_bound
    have zc:(7/100:ℝ)≤((48:ℝ)/100 - BG9.betaConst/2) - (Erdos1081.alpha+1/100):=by
      linarith only [za.2,zb]
    have zd:(384:ℝ)≤b0 x^(((48:ℝ)/100 - BG9.betaConst/2) - (Erdos1081.alpha+1/100)):=by
      have ze:(1:ℝ)≤b0 x:=by
        have:=(BG9.basic_scale_bounds hx).2.2.2.2.1; linarith only [this]
      have h1:b0 x^((7:ℝ)/100)≤
          b0 x^(((48:ℝ)/100 - BG9.betaConst/2) - (Erdos1081.alpha+1/100)):=
        b7 ze zc
      have h2:(384:ℝ)≤b0 x^((7:ℝ)/100):=by
        rw [b25 a]
        have:(384:ℝ)≤b0 (b0 x)*(7/100:ℝ)+1:=by linarith only [k]
        exact this.trans (b13 _)
      linarith only [h1,h2]
    have zf:(384:ℝ)*b0 x^(Erdos1081.alpha+1/100)≤
        b0 x^((48:ℝ)/100 - BG9.betaConst/2):=by
      have:=mul_le_mul_of_nonneg_right zd (b6 a.le (Erdos1081.alpha+1/100))
      rw [←b20 a,sub_add_cancel] at this
      exact this
    have zg:=mul_le_mul_of_nonneg_left zf j.le
    linarith only [zg]
  exact H.trans J
end
namespace Collision
open Finset
abbrev Rep := ℕ × ℕ × ℕ
abbrev Code := ℕ × ℕ × ℕ × ℕ × ℕ
def value (t : Rep) := t.2.1^2 + t.1^3 * t.2.2^2
def key (t : Rep) := (t.1,value t)
def decode : Code → Rep × Rep
  | (p,a,b,c,d) =>
    let U := a*c
    let V := p^3*(b*d)
    ((p,(U+V)/2,(a*d-b*c)/2),(p,((U-V)+(V-U))/2,(a*d+b*c)/2))

private lemma splitProd {P U V M N : ℕ} (hp : 0 < P)
    (hu : 0 < U) (hv : 0 < V) (hm : 0 < M) (hn : 0 < N)
    (hd : P ∣ V) (he : U * V = P * (M * N)) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
      U = a*c ∧ V = P*(b*d) ∧ M = a*d ∧ N = b*c := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [h] at hv)
  have h : k*U = M*N := by
    apply Nat.eq_of_mul_eq_mul_left hp
    rw [← he]; ring
  obtain ⟨d,b,⟨a,ha⟩,⟨c,hc⟩,hk'⟩ := exists_dvd_and_dvd_of_dvd_mul (show k ∣ M*N from ⟨U,h.symm⟩)
  have hu' : U = a*c := by
    apply Nat.eq_of_mul_eq_mul_left hk
    rw [h,ha,hc,hk']; ring
  rw [ha] at hm
  rw [hc] at hn
  refine ⟨a,b,c,d,?_,?_,?_,?_,hu',?_,?_,hc⟩
  · exact Nat.pos_of_mul_pos_left hm
  · exact Nat.pos_of_mul_pos_right hn
  · exact Nat.pos_of_mul_pos_left hn
  · exact Nat.pos_of_mul_pos_right hm
  · rw [hk',mul_comm d]
  · rw [ha,mul_comm d]

private lemma param {p x y z w : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hx : ¬p ∣ x) (hz : z < x) (he : x^2 + p^3*y^2 = z^2 + p^3*w^2) :
    ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    (a^2+p^3*b^2)*(c^2+p^3*d^2) = 4*(x^2+p^3*y^2) ∧
    decode (p,a,b,c,d) = ((p,x,y),(p,z,w)) := by
  have hy : y < w := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_left (p^3) (Nat.pow_le_pow_left h 2)]
  have hh : (x+z)*(x-z) = p^3*((w+y)*(w-y)) := by
    have e1 : (x+z)*(x-z) + z^2 = x^2 := by
      conv => rhs; rw [← Nat.sub_add_cancel hz.le]
      nlinarith [congrArg (fun t => (x-z)*t) (Nat.sub_add_cancel hz.le)]
    have e2 : (w+y)*(w-y) + y^2 = w^2 := by
      conv => rhs; rw [← Nat.sub_add_cancel hy.le]
      nlinarith [congrArg (fun t => (w-y)*t) (Nat.sub_add_cancel hy.le)]
    nlinarith [congrArg (fun t => p^3*t) e2]
  have hd : p^3 ∣ (x+z)*(x-z) := ⟨_,hh⟩
  have either : p^3 ∣ x-z ∨ p^3 ∣ x+z := by
    by_cases h : p ∣ x+z
    · right
      refine hp.prime.pow_dvd_of_dvd_mul_right 3 (fun h' => ?_) hd
      have ht := dvd_add h h'
      rw [show x+z+(x-z) = 2*x by omega] at ht
      exact hx ((hp.dvd_mul.mp ht).resolve_left (fun hf => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hf)))
    · exact Or.inl (hp.prime.pow_dvd_of_dvd_mul_left 3 h hd)
  have pp : 0 < p^3 := pow_pos hp.pos _
  have hprod (a b c d : ℕ) (h₁ : a*c+p^3*(b*d) = 2*x) (h₂ : a*d = w+y) (h₃ : b*c = w-y) :
      (a^2+p^3*b^2)*(c^2+p^3*d^2) = 4*(x^2+p^3*y^2) := by
    have h₄ : a*d = b*c + 2*y := by omega
    calc
      _ = (a*c+p^3*(b*d))^2 + p^3*(a*d)^2 + p^3*(b*c)^2 - 2*p^3*(a*d)*(b*c) := by
        refine (Nat.sub_eq_of_eq_add ?_).symm
        ring
      _ = _ := by rw [h₁,h₄]; apply Nat.sub_eq_of_eq_add; ring
  rcases either with h|h
  · obtain ⟨a,b,c,d,ha,hb,hc,hd,e,f,g,i⟩ :=
      splitProd pp (by omega) (by omega) (by omega) (by omega) h hh
    refine ⟨a,b,c,d,ha,hb,hc,hd,hprod a b c d (by omega) g.symm i.symm,?_⟩
    simp only [decode, Prod.mk.injEq, ← e, ← f, ← g, ← i]
    clear * - hz hy
    constructor <;> simp only [true_and, and_true, eq_self] <;> omega
  · rw [mul_comm (x+z)] at hh
    obtain ⟨a,b,c,d,ha,hb,hc,hd,e,f,g,i⟩ :=
      splitProd pp (by omega) (by omega) (by omega) (by omega) h hh
    refine ⟨a,b,c,d,ha,hb,hc,hd,hprod a b c d (by omega) g.symm i.symm,?_⟩
    simp only [decode, Prod.mk.injEq, ← e, ← f, ← g, ← i]
    clear * - hz hy
    constructor <;> simp only [true_and, and_true, eq_self] <;> omega
def Covers (B : Finset Rep) (C : Finset Code) : Prop :=
  ∀ p x y, (p,x,y) ∈ B → ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
    (a^2+p^3*b^2)*(c^2+p^3*d^2) = 4*(x^2+p^3*y^2) → (p,a,b,c,d) ∈ C

theorem collisions (B : Finset Rep) (C : Finset Code)
    (hb : ∀ p x y, (p,x,y) ∈ B → p.Prime ∧ p ≠ 2 ∧ ¬p ∣ x) (hc : Covers B C) :
    ((B ×ˢ B).filter fun w => key w.1 = key w.2).card ≤ B.card + 2*C.card := by
  let T := C.image decode
  have inc : ((B ×ˢ B).filter fun w => key w.1 = key w.2) ⊆
      B.image (fun t => (t,t)) ∪ (T ∪ T.image Prod.swap) := by
    rintro ⟨⟨p,x,y⟩,q,z,w⟩ h
    obtain ⟨hm,he⟩ := mem_filter.mp h
    obtain ⟨hx,hz⟩ := mem_product.mp hm
    change (p,x^2+p^3*y^2) = (q,z^2+q^3*w^2) at he
    obtain ⟨rfl,he⟩ := Prod.mk.inj he
    obtain ⟨hp,ho,hd⟩ := hb _ _ _ hx
    rcases lt_trichotomy z x with hl|hl|hl
    · obtain ⟨a,b,c,d,ha,hb',hc',hd',hprod,hdec⟩ := param hp ho hd hl he
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨_,hc _ _ _ hx a b c d ha hb' hc' hd' hprod,hdec⟩))
    · subst z
      have he' : y^2 = w^2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) (Nat.add_left_cancel he)
      have he'' : y = w := by nlinarith
      subst w
      exact mem_union_left _ (mem_image.mpr ⟨_,hx,rfl⟩)
    · obtain ⟨a,b,c,d,ha,hb',hc',hd',hprod,hdec⟩ := param hp ho (hb _ _ _ hz).2.2 hl he.symm
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨((p,z,w),(p,x,y)),mem_image.mpr ⟨_,hc _ _ _ hz a b c d ha hb' hc' hd' hprod,hdec⟩,rfl⟩))
  refine (card_le_card inc).trans ((card_union_le _ _).trans ?_)
  rw [two_mul]
  have ht : T.card ≤ C.card := card_image_le
  exact Nat.add_le_add card_image_le ((card_union_le _ _).trans (Nat.add_le_add ht (card_image_le.trans ht)))
end Collision
end

/-! 有限差分与筛法 -/
noncomputable section
namespace BGS
open Finset Real
def pol (L : Finset ℕ) (d c : ℕ → ℝ) := ∑ T ∈ L.powerset, c T.card * ∏ i ∈ T, d i
def diff (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | n+1 => fun k => diff f n (k+1) - diff f n k
def avg (L : Finset ℕ) (d f : ℕ → ℝ) := pol L d (fun n => diff f n 0)
def cut (f : ℕ → ℝ) (m n : ℕ) := if n < m then diff f n 0 else 0
def edge (m n : ℕ) : ℝ := if n = m then 2^n else 0

variable {L : Finset ℕ} {a : ℕ} {d f : ℕ → ℝ}

lemma pol_step (ha : a ∉ L) (d c : ℕ → ℝ) :
    pol (insert a L) d c = pol L d c + d a * pol L d (fun n => c (n+1)) := by
  unfold pol
  rw [sum_powerset_insert ha, mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have h : a ∉ T := fun e => ha (mem_powerset.mp hT e)
  rw [card_insert_of_notMem h, prod_insert h]; ring

lemma diff_shift (f : ℕ → ℝ) (n k : ℕ) :
    diff (fun i => f (i+1)) n k = diff f n (k+1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [diff, ih]

lemma avg_step (ha : a ∉ L) (d f : ℕ → ℝ) :
    avg (insert a L) d f = (1-d a)*avg L d f + d a * avg L d (fun i => f (i+1)) := by
  unfold avg
  rw [pol_step ha]
  simp only [pol, diff, diff_shift, sub_mul, sum_sub_distrib]
  ring

lemma avg_bound (hd : ∀ i ∈ L, 0 ≤ d i ∧ d i ≤ 1) {B : ℝ} (hf : ∀ i, |f i| ≤ B) :
    |avg L d f| ≤ B := by
  induction L using Finset.induction_on generalizing f with
  | empty => simpa [avg, pol, diff] using hf 0
  | @insert a s ha ih =>
    have e := hd a (mem_insert_self _ _)
    have h : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ 1 := fun i hi => hd i (mem_insert_of_mem hi)
    rw [avg_step ha]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul, abs_of_nonneg e.1, abs_of_nonneg (sub_nonneg.mpr e.2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih h hf) (sub_nonneg.mpr e.2))
      (mul_le_mul_of_nonneg_left (ih h (f:=fun i => f (i+1)) (fun i => hf _)) e.1)).trans (by nlinarith)

lemma diff_bound {B : ℝ} (hf : ∀ i, |f i| ≤ B) (n k : ℕ) :
    |diff f n k| ≤ B*2^n := by
  induction n generalizing k with
  | zero => simpa [diff] using hf k
  | succ n ih =>
    rw [diff, pow_succ]
    exact (abs_sub _ _).trans ((add_le_add (ih _) (ih _)).trans (by linarith))

lemma cutoff (hd : ∀ i ∈ L, 0 ≤ d i ∧ d i ≤ 1) {B : ℝ} (hf : ∀ i, |f i| ≤ B) (m : ℕ) :
    |avg L d f - pol L d (cut f m)| ≤ B * pol L d (edge m) := by
  induction L using Finset.induction_on generalizing f B m with
  | empty =>
    cases m
    · simpa [avg,pol,cut,edge,diff] using hf 0
    · simp [avg,pol,cut,edge,diff]
  | @insert a s ha ih =>
    have e := hd a (mem_insert_self _ _)
    have h : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ 1 := fun i hi => hd i (mem_insert_of_mem hi)
    cases m with
    | zero =>
      have eq : pol (insert a s) d (edge 0) = 1 := by
        unfold pol
        rw [sum_eq_single_of_mem ∅ (by simp)]
        · simp [edge]
        · intro T _ ht; simp [edge,ht]
      simpa [eq, show pol (insert a s) d (cut f 0) = 0 by simp [pol,cut]] using
        (show |avg (insert a s) d f| ≤ B * pol (insert a s) d (edge 0) by rw [eq,mul_one]; exact avg_bound hd hf)
    | succ m =>
      let g := fun i => f (i+1)-f i
      have hg : ∀ i, |g i| ≤ B*2 := fun i =>
        (abs_sub _ _).trans ((add_le_add (hf _) (hf i)).trans (by linarith))
      have eg : ∀ n k, diff g n k = diff f (n+1) k := by
        intro n; induction n with
        | zero => intro k; rfl
        | succ n ih => intro k; simp only [diff,ih]
      have E : avg (insert a s) d f = avg s d f + d a * avg s d g := by
        unfold avg; rw [pol_step ha]; simp only [eg]
      have F : (fun n => cut f (m+1) (n+1)) = cut g m := by
        funext n; simp [cut,eg]
      have G : pol s d (fun n => edge (m+1) (n+1)) = 2 * pol s d (edge m) := by
        unfold pol; rw [mul_sum]; refine sum_congr rfl fun T _ => ?_
        simp only [edge,Nat.succ.injEq, pow_succ]
        split <;> ring
      rw [E, pol_step ha, pol_step ha, F,G, add_sub_add_comm, ← mul_sub]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg e.1]
      exact (add_le_add (ih h hf _) (mul_le_mul_of_nonneg_left (ih h hg m) e.1)).trans (by apply le_of_eq; ring)

lemma binary_avg (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) (L : Finset ℕ) :
    avg L (fun i => if P i then 1 else 0) f = f (L.filter P).card := by
  induction L using Finset.induction_on generalizing f with
  | empty => simp [avg,pol,diff]
  | @insert a s ha ih =>
    have h : a ∉ s.filter P := fun e => ha (mem_filter.mp e).1
    by_cases e : P a <;> simp [avg_step ha,ih,filter_insert,e,h]

lemma power_avg (hd : ∀ i ∈ L, 0 ≤ d i ∧ d i ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    avg L d (fun i => r^i) ≤ exp ((r-1)*∑ i ∈ L, d i) := by
  have H : ∀ b : ℝ, 0 ≤ b → avg L d (fun i => b*r^i) ≤ b*exp ((r-1)*∑ i ∈ L, d i) := by
    induction L using Finset.induction_on with
    | empty => simp [avg,pol,diff]
    | @insert a s ha ih =>
      intro b hb
      have e := hd a (mem_insert_self _ _)
      have h : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ 1 := fun i hi => hd i (mem_insert_of_mem hi)
      rw [avg_step ha, sum_insert ha, mul_add, exp_add]
      simp_rw [pow_succ', ←mul_assoc b r]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih h b hb) (sub_nonneg.mpr e.2))
        (mul_le_mul_of_nonneg_left (ih h (b*r) (by positivity)) e.1)).trans ?_
      convert mul_le_mul_of_nonneg_left (add_one_le_exp ((r-1)*d a))
        (show 0 ≤ b*exp ((r-1)*∑ i ∈ s,d i) by positivity) using 1 <;> ring
  simpa using H 1 zero_le_one

lemma edge_le (hd : ∀ i ∈ L, 0 ≤ d i ∧ d i ≤ 1) (m : ℕ) :
    pol L d (edge m) ≤ exp (4*(∑ i ∈ L,d i) - m * log 2) := by
  rw [exp_sub,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2),le_div_iff₀ (by positivity)]
  calc
    _ ≤ ∏ i ∈ L, (1 + 4*d i) := by
      rw [prod_one_add, pol,sum_mul]
      refine sum_le_sum fun T ht => ?_
      rw [prod_mul_distrib,prod_const]
      have hp := prod_nonneg (s:=T) fun i hi => (hd i (mem_powerset.mp ht hi)).1
      unfold edge
      split
      · rename_i h
        rw [h,show (4:ℝ)=2*2 by norm_num,mul_pow]; exact le_of_eq (by ring)
      · simp only [zero_mul]; positivity
    _ ≤ _ := by
      rw [mul_sum,exp_sum]
      exact prod_le_prod (fun i hi => by linarith [(hd i hi).1])
        (fun i _ => by linarith [add_one_le_exp (4*d i)])

lemma pow_incr (u v : ℝ) (hv : 0 ≤ v) (n : ℕ) :
    max (u+v) 0 ^ (n+1) ≤ max u 0 ^ (n+1) + (n+1:ℝ)*v*max (u+v) 0 ^ n := by
  let x := max u 0
  let y := max (u+v) 0
  have hx : 0 ≤ x := le_max_right _ _
  have hy : 0 ≤ y := le_max_right _ _
  have h : x ≤ y := max_le_max (by linarith) le_rfl
  have h' : y ≤ x + v := max_le (by linarith [show u ≤ x from le_max_left _ _]) (by linarith)
  change y^(n+1) ≤ x^(n+1) + _*y^n
  induction n with
  | zero => simpa [add_comm] using h'
  | succ n ih =>
    rw [pow_succ y (n+1),pow_succ x (n+1)]
    have e := mul_le_mul_of_nonneg_left h' (pow_nonneg hy (n+1))
    have w := mul_le_mul_of_nonneg_right ih hx
    have z := mul_le_mul_of_nonneg_left h (show 0 ≤ ((n:ℝ)+1)*v*y^n by positivity)
    push_cast
    simp only [pow_succ] at e w ⊢
    nlinarith only [e,w,z]

def hit (k n : ℕ) : ℝ := if n = k then 1 else 0
lemma hit_lower {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (hd : ∀ i ∈ L, 0 ≤ d i ∧ d i ≤ δ) (k : ℕ) :
    exp (-((1+2*δ)*(∑ i ∈ L,d i))) *
      (max ((∑ i ∈ L,d i) - k*δ) 0)^k / k.factorial ≤ avg L d (hit k) := by
  induction L using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp [avg,pol,diff,hit]
    | succ k =>
      simp [avg,pol,diff,hit,sub_eq_add_neg,
        max_eq_right (show -(((k:ℝ)+1)*δ) ≤ 0 by exact neg_nonpos.mpr (by positivity))]
  | @insert a s ha ih =>
    have e := hd a (mem_insert_self _ _)
    have h : ∀ i ∈ s, 0 ≤ d i ∧ d i ≤ δ := fun i hi => hd i (mem_insert_of_mem hi)
    have hu : 0 ≤ 1-d a := by linarith
    have he : exp (-((1+2*δ)*d a)) ≤ 1-d a := by
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      have ha' := mul_le_mul_of_nonneg_right (add_one_le_exp ((1+2*δ)*d a)) hu
      have hh := mul_le_mul_of_nonneg_left e.2 e.1
      nlinarith only [ha',hh,mul_le_mul_of_nonneg_left hδ' (sq_nonneg (d a))]
    rw [avg_step ha,sum_insert ha, mul_add, neg_add,exp_add]
    cases k with
    | zero =>
      have z : avg s d (fun i => hit 0 (i+1)) = 0 := by
        have hh := avg_bound (d:=d) (L:=s) (fun i hi => ⟨(h i hi).1,by linarith [(h i hi).2]⟩)
          (B:=0) (f:=fun i => hit 0 (i+1)) (by simp [hit])
        exact abs_nonpos_iff.mp hh
      rw [z,mul_zero,add_zero]
      have t := ih h 0
      simp only [pow_zero, mul_one,Nat.factorial_zero,Nat.cast_one,div_one] at t ⊢
      exact mul_le_mul he t (exp_pos _).le hu
    | succ k =>
      have H : (fun i => hit (k+1) (i+1)) = hit k := by funext i; simp [hit]
      rw [H]
      refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (ih h (k+1)) hu)
        (mul_le_mul_of_nonneg_left (ih h k) e.1))
      let S := ∑ i ∈ s, d i
      let E := exp (-((1+2*δ)*S))
      let U := max (S-((k:ℝ)+1)*δ) 0
      let V := max (S-k*δ) 0
      let W := max (d a+S-((k:ℝ)+1)*δ) 0
      have ew : W^(k+1) ≤ U^(k+1) + (k+1:ℝ)*d a*V^k := by
        have h1 := pow_incr (S-((k:ℝ)+1)*δ) (d a) e.1 k
        rw [show S-((k:ℝ)+1)*δ+d a=d a+S-((k:ℝ)+1)*δ by ring] at h1
        refine h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
          (max_le_max (by linarith) le_rfl) _) (mul_nonneg (by positivity) e.1)))
      rw [Nat.factorial_succ]; push_cast
      have hu' : 0 ≤ U := le_max_right _ _
      have hv' : 0 ≤ V := le_max_right _ _
      have hw' : 0 ≤ W := le_max_right _ _
      have hE : 0 < E := exp_pos _
      have hf : 0 < (k.factorial:ℝ) := by positivity
      change _*E*W^(k+1)/_ ≤ (1-d a)*(E*U^(k+1)/_) + d a*(E*V^k/_)
      have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ E*U^(k+1) by positivity)
      have hi := mul_le_mul_of_nonneg_right (he.trans (show 1-d a ≤ 1 by linarith))
        (show 0 ≤ E*((k+1:ℝ)*d a*V^k) from mul_nonneg hE.le
          (mul_nonneg (mul_nonneg (by positivity) e.1) (by positivity)))
      have hj := mul_le_mul_of_nonneg_left ew (mul_nonneg (exp_pos (-((1+2*δ)*d a))).le hE.le)
      field_simp
      apply le_of_mul_le_mul_left _ hE
      linarith only [hh,hi,hj]
end BGS
end

noncomputable section
namespace BGS
open Finset Real BG5 BG7
def rho (q : ℕ) : ℝ := (2*(q:ℝ)-1)/(q:ℝ)^2
def splits (p : ℕ) (L : Finset ℕ) : Prop :=
  ∀ l ∈ L, l.Prime ∧ 3 ≤ l ∧ ¬ l ∣ p ∧ jacobiSym (-(p:ℤ)) l = 1
def rect (A B : ℕ) := Icc 1 A ×ˢ Icc 1 B
def form (p : ℕ) (u : ℕ × ℕ) := u.1^2+p^3*u.2^2
def cnt (L : Finset ℕ) (n : ℕ) := (L.filter (· ∣ n)).card
def testD (n i : ℕ) : ℝ := if i ∣ n then 1 else 0
variable {p A B m : ℕ} {L : Finset ℕ} {D : ℝ}
lemma test_prod {T : Finset ℕ} (ht : ∀ q ∈ T, q.Prime) (n : ℕ) :
    ∏ q ∈ T, testD n q = testD n (∏ q ∈ T,q) := by
  induction T using Finset.induction_on with
  | empty => simp [testD]
  | @insert a s ha ih =>
    have hp := ht a (mem_insert_self _ _)
    have h : ∀ q ∈ s, q.Prime := fun i hi => ht i (mem_insert_of_mem hi)
    have co := hp.coprime_iff_not_dvd.mpr (mt (prime_dvd_prod_primes_iff h hp).mp ha)
    rw [prod_insert ha, prod_insert ha,ih h]
    have iff : a*(∏ q ∈ s,q) ∣ n ↔ a ∣ n ∧ (∏ q ∈ s,q) ∣ n :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,fun h => co.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [testD,iff,ite_mul,one_mul,zero_mul,ite_and]
lemma local_err {T : Finset ℕ} (hL : splits p L) (hs : T ⊆ L)
    (hD : ((∏ q ∈ T,q : ℕ) : ℝ) ≤ D) (A B : ℕ) :
    |(∑ u ∈ rect A B, ∏ q ∈ T, testD (form p u) q) -
      (A:ℝ)*B*∏ q ∈ T, rho q| ≤ D^2*(A+B+1:ℝ) := by
  have ht : ∀ q ∈ T, q.Prime := fun q hq => (hL q (hs hq)).1
  let d := ∏ q ∈ T,q
  have hp : 0 < d := prod_pos fun q hq => (ht q hq).pos
  have hf : d.primeFactors = T := primeFactors_prod_primes _ ht
  have hc := badPairs_card_sqfree hL (squarefree_prod_primes _ ht) (hf ▸ hs : d.primeFactors ⊆ L)
  change ((badPairs p d).card:ℝ) = ∏ l ∈ d.primeFactors, _ at hc
  rw [hf] at hc
  have he : ∏ q ∈ T, rho q = ((badPairs p d).card:ℝ)/(d:ℝ)^2 := by
    simp only [rho,prod_div_distrib,prod_pow, hc,d,Nat.cast_prod]
  simp_rw [test_prod ht]
  rw [he]
  unfold testD
  rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one]
  refine (rect_count_approx p A B d hp).trans ?_
  have h1 : (1:ℝ) ≤ d := by exact_mod_cast hp
  have h2 : ((badPairs p d).card:ℝ) ≤ D^2 := by
    have h : (badPairs p d).card ≤ d^2 := (card_filter_le _ _).trans (by simp [sq])
    exact (show ((badPairs p d).card:ℝ) ≤ (d:ℝ)^2 by exact_mod_cast h).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg d) hD 2)
  exact mul_le_mul h2 (add_le_add (add_le_add (div_le_self (Nat.cast_nonneg A) h1)
    (div_le_self (Nat.cast_nonneg B) h1)) le_rfl) (by positivity) (by positivity)

lemma pol_err (hL : splits p L) (hD : 1 ≤ D)
    (hs : ∀ T ⊆ L, T.card ≤ m → ((∏ q ∈ T,q : ℕ) : ℝ) ≤ D)
    (A B : ℕ) {c : ℕ → ℝ} (hc : ∀ n, |c n| ≤ (2:ℝ)^n) (hz : ∀ n, m < n → c n = 0) :
    |(∑ u ∈ rect A B, pol L (testD (form p u)) c) - (A:ℝ)*B*pol L rho c| ≤
      D^4*(A+B+1:ℝ) := by
  let S := L.powerset.filter fun T => T.card ≤ m
  have ht : ∀ T ∈ S, ∀ q ∈ T, q.Prime :=
    fun T h q hq => (hL q (mem_powerset.mp (mem_filter.mp h).1 hq)).1
  have hd : ∀ T ∈ S, ((∏ q ∈ T,q : ℕ) : ℝ) ≤ D :=
    fun T h => hs T (mem_powerset.mp (mem_filter.mp h).1) (mem_filter.mp h).2
  have hcard : (S.card:ℝ) ≤ D := by
    have hh : S.card ≤ (Icc 1 ⌊D⌋₊).card := by
      refine card_le_card_of_injOn (fun T => ∏ q ∈ T,q) ?_ ?_
      · intro T h
        exact mem_Icc.mpr ⟨Finset.one_le_prod' fun q hq => (ht T h q hq).pos, Nat.le_floor (hd T h)⟩
      · intro T h U hu he
        exact (primeFactors_prod_primes T (ht T h)).symm.trans
          ((congrArg Nat.primeFactors he).trans (primeFactors_prod_primes U (ht U hu)))
    rw [Nat.card_Icc] at hh
    exact (show (S.card:ℝ) ≤ ⌊D⌋₊ by exact_mod_cast (show S.card ≤ ⌊D⌋₊ by omega)).trans
      (Nat.floor_le (by linarith))
  have e (d : ℕ → ℝ) : pol L d c = ∑ T ∈ S, c T.card * ∏ q ∈ T,d q := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro T h k
    have := hz T.card (by by_contra! h'; exact k (mem_filter.mpr ⟨h,h'⟩))
    rw [this,zero_mul]
  simp_rw [e]
  rw [sum_comm,mul_sum,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (D*(D^2*(A+B+1:ℝ))) ?_).trans ?_)
  · intro T h
    rw [←mul_sum,mul_left_comm ((A:ℝ)*B), ←mul_sub, abs_mul]
    have hl : |c T.card| ≤ D := by
      refine (hc _).trans (le_trans ?_ (hd T h))
      rw [Nat.cast_prod, ←prod_const]
      exact prod_le_prod (by intros; norm_num) (fun q hq => by exact_mod_cast (ht T h q hq).two_le)
    exact mul_le_mul hl (local_err hL (mem_powerset.mp (mem_filter.mp h).1) (hd T h) A B)
      (abs_nonneg _) (by linarith)
  · rw [nsmul_eq_mul]
    have hpos : 0 < D := by linarith
    exact (mul_le_mul_of_nonneg_right hcard (show 0 ≤ D*(D^2*(A+B+1:ℝ)) by positivity)).trans
      (le_of_eq (by ring))

lemma rect_err (hL : splits p L) (hD : 1 ≤ D)
    (hs : ∀ T ⊆ L, T.card ≤ m → ((∏ q ∈ T,q : ℕ) : ℝ) ≤ D)
    (hd : ∀ i ∈ L, 0 ≤ rho i ∧ rho i ≤ 1)
    (A B : ℕ) {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    |(∑ u ∈ rect A B, f (cnt L (form p u))) - (A:ℝ)*B*avg L rho f| ≤
    2*(D^4*(A+B+1:ℝ)) + 2*((A:ℝ)*B)*exp (4*(∑ i ∈ L, rho i) - m * log 2) := by
  have he := pol_err hL hD hs A B (c:=edge m) (by
    intro n; unfold edge; split <;> simp [abs_of_nonneg,show (0:ℝ) ≤ 2^n by positivity])
    (fun n hn => by simp [edge,hn.ne'])
  have hc := pol_err hL hD hs A B (c:=cut f m) (by
    intro n; unfold cut; split
    · simpa using diff_bound hf n 0
    · simp)
    (fun n hn => by simp [cut,not_lt.mpr hn.le])
  have hh : |(∑ u ∈ rect A B, f (cnt L (form p u))) -
      (∑ u ∈ rect A B, pol L (testD (form p u)) (cut f m))| ≤
      ∑ u ∈ rect A B, pol L (testD (form p u)) (edge m) := by
    rw [←sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
    have h : ∀ i ∈ L, 0 ≤ testD (form p u) i ∧ testD (form p u) i ≤ 1 := by
      intro i _; unfold testD; split <;> norm_num
    have z := cutoff h hf m
    rw [one_mul] at z
    unfold testD at *
    rw [binary_avg (fun i => i ∣ form p u)] at z
    exact z
  have hi := cutoff hd hf m
  rw [one_mul] at hi
  have hj := mul_le_mul_of_nonneg_left (edge_le hd m) (show 0 ≤ (A:ℝ)*B by positivity)
  have hk := mul_le_mul_of_nonneg_left (abs_le.mp hi).1 (show 0 ≤ (A:ℝ)*B by positivity)
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hi).2 (show 0 ≤ (A:ℝ)*B by positivity)
  rw [abs_le] at he hc hh ⊢
  constructor <;> linarith only [he,hc,hh,hk,hl,hj]
end BGS
end

section
open Real renaming log → b0, exp → b1, sqrt → b2, log_le_log → b3, rpow_pos_of_pos → b4, exp_pos → b5, rpow_nonneg → b6, rpow_le_rpow_of_exponent_le → b7, log_pos → b8, rpow_mul → b9, exp_le_exp → b10, norm_eq_abs → b11, log_le_sub_one_of_pos → b12, add_one_le_exp → b13, exp_add → b14, sqrt_le_sqrt → b15, log_nonneg → b16, rpow_natCast → b17, sqrt_nonneg → b18, exp_log → b19, rpow_add → b20, log_exp → b21, exp_nat_mul → b22, rpow_one → b23, log_pow → b24, rpow_def_of_pos → b25, exp_nonneg → b26, tendsto_log_atTop → b27, log_div → b28, sqrt_eq_rpow → b29, sqrt_sq → b30, log_mul → b31, rpow_le_rpow → b32, one_le_exp → b33, rpow_neg → b34, log_two_lt_d9 → b35, sq_sqrt → b36, sqrt_pos → b37, log_rpow → b38, exp_neg → b39, rpow_neg_one → b40, sqrt_sq_eq_abs → b41, mul_self_sqrt → b42, exp_one_lt_d9 → b43, rpow_le_rpow_of_nonpos → b44, log_inv → b45, exp_one_gt_d9 → b46, sqrt_div → b47, mul_rpow → b48, rpow_two → b49
open Finset renaming Icc → b50, mem_Icc → b51, mem_filter → b52, mul_sum → b53, sum_le_sum → b54, sum_congr → b55, filter_subset → b56, sum_le_sum_of_subset_of_nonneg → b57, mem_product → b58, sum_const → b59, Ico → b60, prod_pos → b61, mem_image → b62, sum_range_succ → b63, sum_filter → b64, prod_congr → b65, sum_bij → b66, card_le_card → b67, prod_insert → b68, mem_range → b69, induction_on → b70, card_image_le → b71, sum_add_distrib → b72, disjoint_left → b73, sum_insert → b74, mem_sdiff → b75, sum_nonneg → b76, prod_const → b77, mem_powerset → b78, sum_comm → b79, univ → b80, card_biUnion_le → b81, dvd_prod_of_mem → b82, mem_insert_of_mem → b83, prod_le_prod → b84, sum_image → b85, prod_mul_distrib → b86, sum_mul → b87, prod_nonneg → b88, prod_div_distrib → b89, mem_univ → b90, sum_eq_zero → b91, sum_sdiff → b92, mem_Ico → b93, card_union_le → b94, mem_insert_self → b95, sum_filter_add_sum_filter_not → b96, prod_one_add → b97, union_subset → b98
open Nat renaming cast_nonneg → b99, floor_le → b100, cast_mul → b101, le_floor → b102, prime_of_mem_primeFactors → b103, mul_pos → b104, mod_lt → b105, mem_primesBelow → b106, pos_of_ne_zero → b107, mod_eq_of_lt → b108, le_of_dvd → b109, primesBelow → b110, mem_divisors → b111, card_Icc → b112, coprime_primes → b113, cast_pos → b114, mem_primeFactors → b115, dvd_of_mem_primeFactors → b116, support_factorization → b117, le_floor_iff → b118, mul_div_cancel' → b119, cast_le → b120, cast_one → b121, sub_one_lt_floor → b122, cast_prod → b123, cast_add → b124, cast_sub → b125, lt_succ_of_le → b126, pos_of_dvd_of_pos → b127, isCoprime_iff_coprime → b128, div_add_mod → b129, cast_pow → b130, cast_ne_zero → b131, ordProj_dvd → b132, lt_succ_iff → b133, mod_mul_right_mod → b134, log → b135, prod_factorization_pow_eq_self → b136, div_mul_le_self → b137, mod_mul_left_mod → b138, primeFactors_mono → b139, prod_primeFactors_of_squarefree → b140, mul_mod_right → b141, mul_add_mod → b142, div_mul_cancel → b143, minFac_prime → b144, add_sub_cancel → b145, mul_le_mul → b146, prime_dvd_prime_iff_eq → b147, squarefree_mul → b148, primeFactors_mul → b149, succ_pos → b150
open Complex renaming abs_re_le_norm → b151, ofReal_re → b152, continuous_re → b153, real_smul → b154, ofReal_div → b155, ofReal_cpow → b156, ext → b157
open ArithmeticFunction renaming vonMangoldt → b158, vonMangoldt_nonneg → b159
open DirichletCharacter renaming LFunction → b160
open ZMod renaming val_natCast_of_lt → b161, χ₄ → b162, χ₄_nat_mod_four → b163, natCast_mod → b164, natCast_eq_zero_iff → b165, χ₈ → b166, natCast_zmod_val → b167, χ₈_nat_mod_eight → b168
open Set renaming mem_ofPred_eq → b169, ncard_le_ncard → b170, uIcc → b171, uIcc_of_le → b172
open Int renaming natCast_emod → b173, natCast_dvd_natCast → b174, gcd → b175, natAbs_natCast → b176, le_ceil → b177, cast_natCast → b178, natCast_natAbs → b179, cast_abs → b180

noncomputable section
namespace BGS
open BG10 BG11 Real Finset Filter Topology
def approxL {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (s : ℝ) : ℂ :=
  ∑ k ∈ range N, χ (((k+1:ℕ):ZMod q))*((k+1:ℕ):ℂ)^(-(s:ℂ))
lemma Ltrunc {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q)
    (hχ:χ≠1) {σ:ℝ} (H:1≤σ) (M : ℕ) :
    ‖b160 χ (σ:ℂ) - approxL χ M σ‖ ≤ 2*(q:ℝ)/((M+1:ℕ):ℝ) := by
  have hB:∀ n,‖BG12.charPartialSum χ n‖≤(q:ℝ):=norm_charPartialSum_le_mod χ hχ
  have g:(0:ℝ)<(q:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hEq:b160 χ (σ:ℂ)=BG12.LAbel χ (σ:ℂ):=
    (BG12.LAbel_eq_LFunction χ hχ hB (b99 q) (by simp; linarith)).symm
  rw [hEq]; unfold BG12.LAbel
  have h:=BG12.LAbel_summable χ hB (b99 q) (s:=(σ:ℂ)) (by simp; linarith)
  rw [←h.sum_add_tsum_nat_add M]
  have o:∀ N:ℕ,
      ∑n∈Finset.range N,BG12.charPartialSum χ (n+1)*
        (((n+1:ℕ):ℂ)^(-(σ:ℂ)) - ((n+2:ℕ):ℂ)^(-(σ:ℂ)))=
      (∑k∈Finset.range N,χ (((k+1:ℕ):ZMod q))*((k+1:ℕ):ℂ)^(-(σ:ℂ))) -
      BG12.charPartialSum χ N*((N+1:ℕ):ℂ)^(-(σ:ℂ)):=by
    intro N
    induction N with
    | zero=>simp [BG12.charPartialSum]
    | succ k ih=>
      rw [b63,ih,b63]
      have hS:BG12.charPartialSum χ (k+1)=
          BG12.charPartialSum χ k+χ (((k+1:ℕ):ZMod q)):=by
        unfold BG12.charPartialSum; rw [b63]
      rw [hS]; ring
  have y:‖∑' n:ℕ,BG12.charPartialSum χ (n+M+1)*
      (((n+M+1:ℕ):ℂ)^(-(σ:ℂ)) - ((n+M+2:ℕ):ℂ)^(-(σ:ℂ)))‖≤(q:ℝ)/((M+1:ℕ):ℝ):=by
    have f:HasSum (fun n:ℕ=>((n+M+1:ℕ):ℝ)^(-σ) - ((n+M+2:ℕ):ℝ)^(-σ))
        (((M+1:ℕ):ℝ)^(-σ)):=by
      have z:∀ N:ℕ,
          ∑n∈Finset.range N,(((n+M+1:ℕ):ℝ)^(-σ) - ((n+M+2:ℕ):ℝ)^(-σ))=
          ((M+1:ℕ):ℝ)^(-σ) - ((N+M+1:ℕ):ℝ)^(-σ):=by
        intro N; induction N with
        | zero=>simp
        | succ k ih=>rw [b63,ih]; ring
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · simp_rw [z]
        have A:Tendsto (fun N:ℕ=>((N+M+1:ℕ):ℝ)^(-σ)) atTop (𝓝 0):=by
          have h1:Tendsto (fun N:ℕ=>((N+M+1:ℕ):ℝ)) atTop atTop:=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (M+1))
          exact (tendsto_rpow_neg_atTop (by linarith:0<σ)).comp h1
        simpa using tendsto_const_nhds.sub A
      · intro n; rw [sub_nonneg]
        exact b44 (by positivity) (by push_cast; linarith) (by linarith)
    have c:Summable (fun n:ℕ=>(q:ℝ)*(((n+M+1:ℕ):ℝ)^(-σ) - ((n+M+2:ℕ):ℝ)^(-σ))):=
      f.summable.mul_left _
    have d:∀ n:ℕ,‖BG12.charPartialSum χ (n+M+1)*
        (((n+M+1:ℕ):ℂ)^(-(σ:ℂ)) - ((n+M+2:ℕ):ℂ)^(-(σ:ℂ)))‖≤
        (q:ℝ)*(((n+M+1:ℕ):ℝ)^(-σ) - ((n+M+2:ℕ):ℝ)^(-σ)):=by
      intro n
      rw [norm_mul]
      have B:((n+M+1:ℕ):ℂ)^(-(σ:ℂ))=((((n+M+1:ℕ):ℝ)^(-σ):ℝ):ℂ):=by
        rw [show ((n+M+1:ℕ):ℂ)=(((n+M+1:ℕ):ℝ):ℂ) by simp,
            ←Complex.ofReal_neg,b156 (by positivity)]
      have E:((n+M+2:ℕ):ℂ)^(-(σ:ℂ))=((((n+M+2:ℕ):ℝ)^(-σ):ℝ):ℂ):=by
        rw [show ((n+M+2:ℕ):ℂ)=(((n+M+2:ℕ):ℝ):ℂ) by simp,
            ←Complex.ofReal_neg,b156 (by positivity)]
      rw [B,E,←Complex.ofReal_sub,Complex.norm_real,b11,
          abs_of_nonneg (sub_nonneg.mpr (b44 (by positivity) (by push_cast; linarith) (by linarith)))]
      exact mul_le_mul_of_nonneg_right (hB _) (sub_nonneg.mpr (b44 (by positivity) (by push_cast; linarith) (by linarith)))
    calc ‖∑' n:ℕ,BG12.charPartialSum χ (n+M+1)*
            (((n+M+1:ℕ):ℂ)^(-(σ:ℂ)) - ((n+M+2:ℕ):ℂ)^(-(σ:ℂ)))‖
        ≤ ∑' n:ℕ,‖BG12.charPartialSum χ (n+M+1)*
            (((n+M+1:ℕ):ℂ)^(-(σ:ℂ)) - ((n+M+2:ℕ):ℂ)^(-(σ:ℂ)))‖:=
          norm_tsum_le_tsum_norm (c.of_norm_bounded fun n=>by simpa [norm_norm] using d n)
      _≤∑' n:ℕ,(q:ℝ)*(((n+M+1:ℕ):ℝ)^(-σ) - ((n+M+2:ℕ):ℝ)^(-σ)):=
          Summable.tsum_le_tsum d (c.of_norm_bounded fun n=>by simpa [norm_norm] using d n) c
      _=(q:ℝ)*((M+1:ℕ):ℝ)^(-σ):=by rw [tsum_mul_left,f.tsum_eq]
      _≤(q:ℝ)*((M+1:ℕ):ℝ)^(-(1:ℝ)):=by
          have F:(1:ℝ)≤((M+1:ℕ):ℝ):=by exact_mod_cast (by omega:1≤M+1)
          exact mul_le_mul_of_nonneg_left (b7 F (by linarith)) g.le
      _=(q:ℝ)/((M+1:ℕ):ℝ):=by rw [b40,div_eq_mul_inv]
  have he : ‖BG12.charPartialSum χ M*((M+1:ℕ):ℂ)^(-(σ:ℂ))‖ ≤ (q:ℝ)/((M+1:ℕ):ℝ) := by
    rw [norm_mul,show ((M+1:ℕ):ℂ)=(((M+1:ℕ):ℝ):ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),Complex.neg_re,b152,div_eq_mul_inv,←b40]
    exact mul_le_mul (hB _) (b7 (by exact_mod_cast Nat.succ_pos M) (by linarith)) (by positivity) g.le
  unfold approxL
  rw [o M]
  rw [show ∀ a b c : ℂ, a-b+c-a=c-b by intros; ring]
  exact (norm_sub_le _ _).trans ((add_le_add y he).trans (by exact le_of_eq (by ring)))

lemma Lmove {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ≠1)
    {N:ℕ} (hN:1≤N) {r : ℝ} (hr : 0 ≤ r) :
    |(b160 χ ((1+r:ℝ):ℂ)).re - (approxL χ N 1).re| ≤
      2*(q:ℝ)/((N+1:ℕ):ℝ) + log N * r * (1+log N) := by
  have hlog : 0 ≤ log N := log_nonneg (by exact_mod_cast hN)
  rw [←Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (approxL χ N (1+r)) _).trans
    (add_le_add (Ltrunc χ hχ (by linarith) N) ?_)
  unfold approxL
  rw [←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ range N, log N*r*(1/((k+1:ℕ):ℝ)) := by
      refine sum_le_sum fun k hk => ?_
      let y : ℝ := ((k+1:ℕ):ℝ)
      have hy : 1 ≤ y := by unfold y; exact_mod_cast (show 1 ≤ k+1 by omega)
      have yp : 0 < y := by linarith
      have hl : log y ≤ log N := log_le_log yp (by unfold y; exact_mod_cast (show k+1 ≤ N from mem_range.mp hk))
      have eq (s : ℝ) : ((k+1:ℕ):ℂ)^(-(s:ℂ)) = ((y^(-s):ℝ):ℂ) := by
        rw [Complex.ofReal_cpow yp.le, Complex.ofReal_neg]; simp [y]
      rw [←mul_sub, norm_mul,eq,eq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)).trans ?_
      rw [show -(1+r) = -1 + -r by ring,rpow_add yp,rpow_neg_one,
        rpow_def_of_pos yp, show log y * -r = -(log y*r) by ring,abs_of_nonpos]
      · change -(_ - y⁻¹) ≤ _ * (1/y)
        rw [one_div]
        have hh := mul_le_mul_of_nonneg_right
          (show 1-exp (-(log y*r)) ≤ log N*r by
            linarith [add_one_le_exp (-(log y*r)),mul_le_mul_of_nonneg_right hl hr]) (inv_nonneg.mpr yp.le)
        linarith
      · exact sub_nonpos.mpr (mul_le_of_le_one_right (inv_nonneg.mpr yp.le)
          (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (log_nonneg hy) hr))))
    _ ≤ _ := by
      rw [←mul_sum]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ (BG5.harmonic_le_one_add_log N hN)) (by positivity)
      apply le_of_eq
      refine sum_bij (fun i _ => i+1) (by simp) (by intros; omega) ?_ (by simp)
      intro y hy
      rw [mem_Icc] at hy
      exact ⟨y-1,mem_range.mpr (by omega),by omega⟩
end BGS
end
end

noncomputable section
namespace BGS
open BG10 BG11 Real Finset Filter
structure Big (t : ℝ) : Prop where
  t0 : 100000 ≤ t
  l : 1000 ≤ log t
  tl : 1000000 * log t ≤ t
variable {t : ℝ}
lemma Big.pos (b : Big t) : 0 < t := by linarith [b.t0]
lemma Big.large (b : Big t) : 100000*t ≤ exp t := by
  have h : 100000 ≤ exp (2*log t) := by
    have e := Real.add_one_le_exp (log t)
    rw [two_mul,exp_add]
    nlinarith [b.l]
  calc
    _ ≤ exp (2*log t)*exp (log t) := mul_le_mul h (exp_log b.pos).symm.le b.pos.le (by positivity)
    _ ≤ _ := by rw [←exp_add,exp_le_exp]; linarith [b.tl,b.l]
lemma const_exp {x c : ℝ} (h : c ≤ x+1) : c ≤ exp x := h.trans (add_one_le_exp _)
lemma scale_exp {x y c : ℝ} (h : c ≤ y-x+1) : c*exp x ≤ exp y := by
  rw [←le_div_iff₀ (exp_pos _), ←exp_sub]; exact const_exp h
lemma down {x : ℝ} (h : 2 ≤ x) :
    exp (x-1) ≤ (⌊exp x⌋₊:ℝ) ∧ (⌊exp x⌋₊:ℝ) ≤ exp x := by
  refine ⟨?_, Nat.floor_le (exp_pos _).le⟩
  have e : 2*exp (x-1) ≤ exp x := scale_exp (by linarith)
  linarith [one_le_exp (show 0 ≤ x-1 by linarith), Nat.sub_one_lt_floor (exp x)]

def zbase (t : ℝ) := ⌊exp (exp (40*log t))⌋₊
def ps (z : ℕ) := (Icc 1 z).filter Nat.Prime
def cs (p z : ℕ) := ∑ l ∈ ps z,(chiNegDInt p l:ℝ)/l
def nice (t : ℝ) (p : ℕ) := -24*log t ≤ cs p (zbase t)
lemma baseLog (b : Big t) : exp (39*log t) ≤ log (zbase t) ∧ log (zbase t) ≤ exp (40*log t) ∧
    exp 20 ≤ (zbase t:ℝ) := by
  have hl := b.l
  have hh : 21 ≤ exp (40*log t) := const_exp (by linarith)
  obtain ⟨e,g⟩ := down (by linarith : 2 ≤ exp (40*log t))
  have z : exp 20 ≤ (zbase t:ℝ) := (exp_le_exp.mpr (by linarith)).trans e
  refine ⟨?_,(log_le_log ((exp_pos _).trans_le z) g).trans (log_exp _).le,z⟩
  have h := log_le_log (exp_pos _) e
  rw [log_exp] at h
  change exp (39*log t) ≤ log (⌊exp (exp (40*log t))⌋₊:ℝ)
  linarith [scale_exp (x:=39*log t) (y:=40*log t) (c:=2) (by linarith)]

lemma Lnear (b : Big t) {q:ℕ} [NeZero q] (χ:DirichletCharacter ℂ q) (hχ:χ≠1)
    (hq : (q:ℝ) ≤ exp (3*t)) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ exp (-39*log t)) :
    |(DirichletCharacter.LFunction χ ((1+r:ℝ):ℂ)).re - (approxL χ ⌊exp (10*t)⌋₊ 1).re| ≤
      exp (-30*log t) := by
  have ht := b.t0
  have hl := b.l
  let N := ⌊exp (10*t)⌋₊
  have hn : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_exp (by linarith))
  have ln : 0 ≤ log N := log_nonneg (by exact_mod_cast hn)
  have lN : log N ≤ 10*t := (log_le_log (by exact_mod_cast hn : 0 < (N:ℝ))
    (Nat.floor_le (exp_pos _).le)).trans (log_exp _).le
  refine (Lmove χ hχ hn hr).trans ?_
  have e : 2*(q:ℝ)/((N+1:ℕ):ℝ) ≤ exp (-31*log t) := by
    rw [div_le_iff₀ (by positivity)]
    have g : exp (10*t) ≤ ((N+1:ℕ):ℝ) := by
      push_cast; unfold N; linarith [Nat.sub_one_lt_floor (exp (10*t))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left g (exp_pos _).le)
    rw [←exp_add]
    exact (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ)≤2)).trans (scale_exp (by linarith [b.tl]))
  have g : 1+log N ≤ exp (3*log t) := by
    have h := scale_exp (x:=log t) (y:=3*log t) (c:=11) (by linarith)
    rw [exp_log b.pos] at h; linarith
  have a : log N*r*(1+log N) ≤ exp (-31*log t) := by
    refine (mul_le_mul (mul_le_mul (show log N ≤ exp (3*log t) by linarith) hu hr (exp_pos _).le)
      g (by positivity) (by positivity)).trans ?_
    rw [←exp_add,←exp_add,exp_le_exp]; linarith
  exact (add_le_add e a).trans (by rw [←two_mul]; exact scale_exp (by linarith))

lemma charEstimate (b : Big t) {p z : ℕ} (hp : p.Prime) (h : (p:ℝ) ≤ exp (2*t))
    (hg : nice t p) (hz : exp (39*log t) ≤ log z) (hz' : exp 20 ≤ (z:ℝ)) :
    -28*log t ≤ cs p z ∧ cs p z ≤ 4*log t := by
  have hl := b.l
  have ht := b.t0
  haveI : NeZero (condD p) := ⟨(condD_pos hp.pos).ne'⟩
  let χ := chiNegD p hp.squarefree hp.pos
  have hχ : χ ≠ 1 := chiNegD_ne_one hp.squarefree hp.pos
  have hq : (condD p:ℝ) ≤ exp (3*t) := calc
    _ ≤ 4*(p:ℝ) := by exact_mod_cast condD_le p
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4)).trans (scale_exp (by linarith))
  let A := (approxL χ ⌊exp (10*t)⌋₊ 1).re
  have bounds (n : ℕ) (hn : exp (39*log t) ≤ log n) (hn' : exp 20 ≤ (n:ℝ)) :
      ∃ G : ℝ, |G - cs p n| ≤ 9 ∧ |exp G - A| ≤ exp (-30*log t) ∧ exp G ≤ 3*t+3 := by
    let f := fun l : ℕ => (χ (l:ZMod (condD p))).re
    have hf : ∀ l, |f l| ≤ 1 := fun l => (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
    have eq : f = fun l => (chiNegDInt p l : ℝ) := by
      funext l; dsimp [f,χ]; rw [chiNegD_natCast]; simp
    have hn0 := (exp_pos _).trans_le hn
    let r : ℝ := 1/log n
    have hr : 0 < r := by unfold r; positivity
    have hu : r ≤ exp (-39*log t) := by
      rw [neg_mul,exp_neg,←one_div]; exact one_div_le_one_div_of_le (exp_pos _) hn
    refine ⟨Gfn f (1+r),?_,?_⟩
    · have t1 := Gfn_approx_prime_sum hf hn'
      dsimp only at t1
      rw [eq] at t1 ⊢
      exact t1
    have ht1 : (DirichletCharacter.LFunction χ ((1+r:ℝ):ℂ)).re = exp (Gfn f (1+r)) :=
      LFunction_real_eq_exp_Gfn χ hχ (fun i => (chiNegD_real hp.squarefree hp.pos i).1) (by linarith)
    rw [←ht1]
    refine ⟨Lnear b χ hχ hq hr.le hu,?_⟩
    have k := three_le_condD hp.pos
    refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      ((LFunction_real_re_upper χ (by omega) hχ (by linarith)).trans ?_))
    have hm := log_le_log (by exact_mod_cast condD_pos hp.pos : 0 < (condD p:ℝ)) hq
    rw [log_exp] at hm; linarith
  obtain ⟨G,ha,hb,hc⟩ := bounds z hz hz'
  obtain ⟨F,hd,he,-⟩ := bounds _ (baseLog b).1 (baseLog b).2.2
  unfold nice at hg
  rw [abs_le] at ha hb hd he
  have hf : exp (-25*log t) ≤ exp F := exp_le_exp.mpr (by linarith)
  have w : exp (-26*log t) ≤ exp G := by
    linarith [scale_exp (x:=-26*log t) (y:=-25*log t) (c:=3) (by linarith),
      exp_le_exp.mpr (show -30*log t ≤ -26*log t by linarith)]
  have w' : exp G ≤ exp (2*log t) := by
    have v := scale_exp (x:=log t) (y:=2*log t) (c:=4) (by linarith)
    rw [exp_log b.pos] at v; linarith
  rw [exp_le_exp] at w w'
  constructor <;> linarith
end BGS
end

noncomputable section
namespace BGS
open Finset Real BG10 BG6
open scoped NumberTheorySymbols
variable {t:ℝ} {p q:ℕ}
lemma chi_abs (p l : ℕ) : -1 ≤ (chiNegDInt p l:ℝ) ∧ (chiNegDInt p l:ℝ) ≤ 1 := by
  rcases chiNegDInt_values p l with h|h|h <;> norm_num [h]
lemma either_nice (b : Big t) (hp : p.Prime) (hq : q.Prime) (op : p ≠ 2) (oq : q ≠ 2)
    (hm : p%4=q%4) (hne : p≠q) (hp' : (p:ℝ) ≤ exp (2*t)) (hq' : (q:ℝ) ≤ exp (2*t)) :
    nice t p ∨ nice t q := by
  have ht := b.t0
  have hl := b.l
  let z := zbase t
  let η := exp (-41*log t)
  have hη : 0 < η := exp_pos _
  have h := sum_one_add_jacobi_div_rpow_le hp hq op oq hne hη z
  have eq : Nat.primesBelow (z+1) = ps z := by
    ext i
    simp only [ps,Nat.mem_primesBelow,mem_filter,mem_Icc]
    constructor
    · intro e; exact ⟨⟨e.2.pos, Nat.lt_succ_iff.mp e.1⟩,e.2⟩
    · intro e; exact ⟨Nat.lt_succ_iff.mpr e.1.2,e.2⟩
  rw [eq] at h
  have upper : log ((1+1/η)*(2+log ((p*q:ℕ):ℝ))) + 4 ≤ 45*log t := by
    have hpq : (1:ℝ) ≤ ((p*q:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hp.pos hq.pos
    have hu : ((p*q:ℕ):ℝ) ≤ exp (4*t) := by
      rw [Nat.cast_mul, show 4*t=2*t+2*t by ring,exp_add]
      gcongr
    have he := log_le_log (by linarith : 0 < ((p*q:ℕ):ℝ)) hu
    rw [log_exp] at he
    have hn := log_nonneg hpq
    have h1 : 1+1/η ≤ exp (42*log t) := by
      unfold η
      rw [neg_mul,exp_neg,one_div,inv_inv]
      linarith [one_le_exp (by linarith : 0 ≤ 41*log t),
        scale_exp (x:=41*log t) (y:=42*log t) (c:=2) (by linarith)]
    have h2 : 2+log ((p*q:ℕ):ℝ) ≤ exp (2*log t) := by
      have v := scale_exp (x:=log t) (y:=2*log t) (c:=5) (by linarith)
      rw [exp_log b.pos] at v; linarith
    have v := log_le_log (by positivity) (mul_le_mul h1 h2 (by positivity) (exp_pos _).le)
    rw [←exp_add,log_exp] at v; linarith
  have w (l : ℕ) (e : l ∈ ps z) :
      -((chiNegDInt p l:ℝ)/l+(chiNegDInt q l:ℝ)/l) ≤
      (101/100:ℝ)*((1+(J((l:ℤ) | (p*q)):ℝ))*(l:ℝ)^(-(1+η))) +
      (if l=2 then 1 else 0) := by
    have hlp : l.Prime := (mem_filter.mp e).2
    have hl0 : (0:ℝ)<l := by exact_mod_cast hlp.pos
    haveI : NeZero (p*q) := ⟨(Nat.mul_pos hp.pos hq.pos).ne'⟩
    have hJ : 0 ≤ 1+(J((l:ℤ) | (p*q)):ℝ) := by
      rcases eq_or_ne (J((l:ℤ) | (p*q))) 0 with he|he
      · simp [he]
      have hcop : (l:ℤ).gcd (p*q)=1 := by
        by_contra E; exact he (jacobiSym.eq_zero_iff_not_coprime.mpr E)
      rcases jacobiSym.eq_one_or_neg_one hcop with hh|hh <;> norm_num [hh]
    by_cases h2 : l=2
    · subst l
      rw [if_pos rfl]
      have h0 := mul_nonneg (show (0:ℝ) ≤ 101/100 by norm_num)
        (mul_nonneg hJ (rpow_nonneg (by positivity : (0:ℝ) ≤ (2:ℕ)) (-(1+η))))
      push_cast at *
      linarith [(chi_abs p 2).1,(chi_abs q 2).1]
    rw [if_neg h2,add_zero,←add_div,←neg_div]
    have ho := hlp.odd_of_ne_two h2
    have hu : -((chiNegDInt p l:ℝ)+(chiNegDInt q l:ℝ)) ≤ 1+(J((l:ℤ) | (p*q)):ℝ) := by
      have hv : q%4=1∨q%4=3 := by obtain ⟨i,hi⟩ := hq.odd_of_ne_two oq; omega
      rw [←jacobiSym_neg_mul_eq hm hv ho,←chiNegDInt_eq_jacobiSym_neg hp.squarefree ho,
        ←chiNegDInt_eq_jacobiSym_neg hq.squarefree ho,Int.cast_mul]
      nlinarith only [mul_nonneg (show 0 ≤ 1+(chiNegDInt p l:ℝ) by linarith [(chi_abs p l).1])
        (show 0 ≤ 1+(chiNegDInt q l:ℝ) by linarith [(chi_abs q l).1])]
    refine (div_le_div_of_nonneg_right hu hl0.le).trans ?_
    have bound : (l:ℝ)^η ≤ 101/100 := by
      rw [rpow_def_of_pos hl0]
      have hm' := (log_le_log hl0 (by exact_mod_cast (mem_Icc.mp (mem_filter.mp e).1).2 : (l:ℝ) ≤ z)).trans
        (baseLog b).2.1
      have hk := mul_le_mul_of_nonneg_right hm' hη.le
      unfold η at hk ⊢
      rw [←exp_add,show 40*log t + -41*log t = -log t by ring,exp_neg,exp_log b.pos] at hk
      have ht' : t⁻¹ ≤ 1/2000 := by rw [←one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact (exp_le_exp.mpr (hk.trans ht')).trans (BG9.exp_one_div_2000_le.trans (by norm_num))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right bound (mul_nonneg hJ (by positivity)))
    rw [mul_left_comm, ←rpow_add hl0, show η + -(1+η) = -1 by ring,rpow_neg_one,div_eq_mul_inv]
  have hh := sum_le_sum w
  rw [sum_neg_distrib,sum_add_distrib,sum_add_distrib,←mul_sum] at hh
  have hi : (∑ l ∈ ps z, if l=2 then (1:ℝ) else 0) ≤ 1 := by simp; split <;> norm_num
  change - (cs p (zbase t) + cs q (zbase t)) ≤ _ at hh
  unfold nice
  by_contra! hc
  linarith only [h,upper,hh,hi,hc,hl]
end BGS
end

noncomputable section
namespace BGS
open Finset Real BG10 BG11
variable {p z n : ℕ} {t h : ℝ}
def win (t : ℝ) (p z : ℕ) :=
  (ps z).filter fun q : ℕ => exp (3*t) < (q:ℝ) ∧ chiNegDInt p q = 1
def primesAt (t : ℝ) (p : ℕ) (h : ℝ) := win t p ⌊exp (h / t^2)⌋₊
structure Good (t : ℝ) (p : ℕ) : Prop where
  hp : p.Prime
  odd : p ≠ 2
  low : exp (BG9.betaConst*t) ≤ (p:ℝ)
  high : (p:ℝ) ≤ 8*exp (BG9.betaConst*t)
  hg : nice t p
lemma Good.hi (g : Good t p) (b : Big t) : (p:ℝ) ≤ exp (2*t) :=
  g.high.trans (scale_exp (by nlinarith [b.t0,BG9.betaConst_bounds.2]))
lemma win_info (b : Big t) (g : Good t p) (z : ℕ) : splits p (win t p z) ∧
    ∀ q ∈ win t p z, exp (3*t) < (q:ℝ) ∧ 0 ≤ rho q ∧ rho q ≤ 1/t := by
  have ht := b.t0
  have hw (q : ℕ) (hq : q ∈ win t p z) : exp (3*t)<(q:ℝ) ∧ 3 ≤ q ∧ 2*t ≤ (q:ℝ) := by
    have h := (mem_filter.mp hq).2.1
    have k := add_one_le_exp (3*t)
    exact ⟨h,by exact_mod_cast (show (3:ℝ) ≤ q by linarith),by linarith⟩
  constructor
  · intro q hq
    obtain ⟨e,_,hc⟩ := mem_filter.mp hq
    have hp := (mem_filter.mp e).2
    obtain ⟨ha,hb,-⟩ := hw q hq
    have hlt := (g.hi b).trans_lt ((exp_le_exp.mpr (by linarith : 2*t ≤ 3*t)).trans_lt ha)
    exact ⟨hp,hb,Nat.not_dvd_of_pos_of_lt g.hp.pos (by exact_mod_cast hlt),
      (chiNegDInt_eq_jacobiSym_neg g.hp.squarefree (hp.odd_of_ne_two (by omega))).symm.trans hc⟩
  · intro q hq
    obtain ⟨a,_,c⟩ := hw q hq
    have hq0 : (0:ℝ)<q := by linarith
    refine ⟨a, div_nonneg (by linarith) (sq_nonneg _),?_⟩
    rw [rho,div_le_div_iff₀ (by positivity) b.pos]
    nlinarith

lemma win_sum (b : Big t) (g : Good t p) (hz : exp (39*log t) ≤ log z) (hz' : exp 20 ≤ (z:ℝ)) :
    log (log z) - 40*log t ≤ ∑ q ∈ win t p z,rho q ∧
    ∑ q ∈ win t p z,rho q ≤ log (log z) + 6*log t := by
  let L := win t p z
  let f := fun q : ℕ => (1:ℝ)/q + (chiNegDInt p q:ℝ)/q
  have ht := b.t0
  have hl := b.l
  have hf (q : ℕ) : 0 ≤ f q ∧ f q ≤ 2*(1/(q:ℝ)) := by
    unfold f; rw [←add_div, mul_one_div]
    exact ⟨div_nonneg (by linarith [(chi_abs p q).1]) (Nat.cast_nonneg _),
      div_le_div_of_nonneg_right (by linarith [(chi_abs p q).2]) (Nat.cast_nonneg _)⟩
  have hu : L ⊆ ps z := filter_subset _ _
  have he : ∑ q ∈ L, rho q = ∑ q ∈ L,f q - ∑ q ∈ L,1/(q:ℝ)^2 := by
    rw [←sum_sub_distrib]; refine sum_congr rfl fun q hq => ?_
    have hq0 : (0:ℝ)<q := by exact_mod_cast (mem_filter.mp (hu hq)).2.pos
    unfold f rho
    rw [(mem_filter.mp hq).2.2,Int.cast_one]; field_simp; ring
  have hsq : ∑ q ∈ L,1/(q:ℝ)^2 ≤ 1 := by
    refine le_trans ?_ (BG5.inv_sq_sum_le_one z)
    refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
    intro q hq
    obtain ⟨i,j⟩ := mem_filter.mp (hu hq)
    exact mem_Icc.mpr ⟨j.two_le,(mem_Icc.mp i).2⟩
  have hmm : log (log z) - 2 - 28*log t ≤ ∑ q ∈ ps z,f q ∧
      ∑ q ∈ ps z,f q ≤ log (log z)+90+4*log t := by
    have h2 : 2 ≤ z := by exact_mod_cast (show (2:ℝ) ≤ z from (const_exp (by norm_num)).trans hz')
    have a := charEstimate b g.hp (g.hi b) g.hg hz hz'
    unfold f; rw [sum_add_distrib]
    exact ⟨add_le_add (BG7.mertens_lower_Icc _ h2) (by simpa [cs,neg_mul] using a.1),add_le_add (mertens_upper_exact hz') a.2⟩
  have hsmall : ∑ q ∈ ps z \ L,f q ≤ 6*log t := by
    let m := ⌊exp (3*t)⌋₊
    have hm : exp 20 ≤ (m:ℝ) := (exp_le_exp.mpr (show 20 ≤ 3*t-1 by linarith)).trans
      (down (by linarith : 2 ≤ 3*t)).1
    have e : ∑ q ∈ ps z \ L,f q ≤ ∑ q ∈ ps m, f q := by
      let U := (ps z \ L).filter (fun q : ℕ => (q:ℝ) ≤ exp (3*t))
      have e0 : ∑ q ∈ U, f q = ∑ q ∈ ps z \ L, f q := by
        refine sum_subset (filter_subset _ _) ?_
        intro q hq heq
        have hh : exp (3*t) < (q:ℝ) := lt_of_not_ge fun e => heq (mem_filter.mpr ⟨hq,e⟩)
        obtain ⟨hi,hj⟩ := mem_sdiff.mp hq
        have hqp := (mem_filter.mp hi).2
        have hq2 : q ≠ 2 := by intro h2; rw [h2] at hh; norm_num at hh; linarith [add_one_le_exp (3*t)]
        have hd : ¬ q ∣ p := Nat.not_dvd_of_pos_of_lt g.hp.pos (by
          exact_mod_cast (g.hi b).trans_lt ((exp_le_exp.mpr (by linarith : 2*t ≤ 3*t)).trans_lt hh))
        have co : (-(p:ℤ)).gcd q = 1 := by
          rw [Int.neg_gcd, Int.gcd_natCast_natCast]; exact (hqp.coprime_iff_not_dvd.mpr hd).symm
        have hχ := chiNegDInt_eq_jacobiSym_neg g.hp.squarefree (hqp.odd_of_ne_two hq2)
        rcases jacobiSym.eq_one_or_neg_one co with e|e
        · exact (hj (mem_filter.mpr ⟨hi,hh,hχ.trans e⟩)).elim
        · simp [f,hχ,e,neg_div]
      rw [←e0]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => (hf q).1)
      intro q hq
      obtain ⟨hi,hj⟩ := mem_filter.mp hq
      have hp := (mem_filter.mp (mem_sdiff.mp hi).1).2
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor hj⟩,hp⟩
    have e' : ∑ q ∈ ps m, f q ≤ 2* (log (log m) + 90) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mertens_upper_exact hm) (by norm_num : (0:ℝ) ≤ 2))
      rw [mul_sum]; exact sum_le_sum fun q _ => (hf q).2
    have hn := log_le_log (exp_pos _) hm
    rw [log_exp] at hn
    have h' := log_le_log ((exp_pos _).trans_le hm) (Nat.floor_le (exp_pos _).le)
    rw [log_exp] at h'
    have h'' := log_le_log (by linarith : 0 < log m) h'
    rw [log_mul (by norm_num) b.pos.ne'] at h''
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
  have es := sum_sdiff (f:=f) hu
  have ha := sum_nonneg (s:=ps z \ L) fun q _ => (hf q).1
  have hb : 0 ≤ ∑ q ∈ L,1/(q:ℝ)^2 := sum_nonneg (by intros; positivity)
  change _ ≤ ∑ q ∈ L,rho q ∧ ∑ q ∈ L,rho q ≤ _
  constructor <;> linarith only [es,ha,hb,hmm,hsq,hsmall,he,hl]
end BGS
end

noncomputable section
namespace BGS
open Finset Real
def a : ℝ := 2^(-(1:ℝ)/3)
def r : ℝ := a/2
def w : ℝ := a*log 2
lemma numeric :
    1/2 < a ∧ a < 1 ∧ 0 < w ∧ w < 1 ∧ 0 < r ∧ r < 1 ∧
    log a = -log 2/3 ∧ log r = -4*log 2/3 ∧ BG9.betaConst = 2*w/3 := by
  have ha : 1/2 < a := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) (show (-1:ℝ)< -1/3 by norm_num)
    rwa [rpow_neg_one,←one_div] at h
  have hu : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hl : log a = -log 2/3 := by unfold a; rw [log_rpow (by norm_num)]; ring
  have l := log_pos (show (1:ℝ)<2 by norm_num)
  have he : BG9.betaConst = 2*w/3 := by
    unfold BG9.betaConst w a
    rw [show (2:ℝ)/3 = -1/3+1 by norm_num,rpow_add (by norm_num : (0:ℝ)<2),rpow_one]; ring
  refine ⟨ha,hu,?_,?_,?_,?_,hl,?_,he⟩
  · unfold w; exact mul_pos (by linarith) l
  · unfold w; nlinarith [log_two_lt_d9]
  · unfold r; linarith
  · unfold r; linarith
  · unfold r; rw [log_div (by linarith : a ≠ 0) (by norm_num),hl]; ring
lemma bw : 1/4 < w ∧ w < 1 := by
  have hh := numeric.1
  unfold w; constructor
  · nlinarith [Real.log_two_gt_d9]
  · exact numeric.2.2.2.1
lemma br : 1/4 < r ∧ r < 1 := by unfold r; constructor <;> linarith [numeric.1,numeric.2.1]
def side (x : ℝ) := ⌊exp x⌋₊
def box (t h : ℝ) := rect (side (h/2)) (side (h/2-w*t))
def vol (t h : ℝ) : ℝ := (side (h/2):ℝ)*side (h/2-w*t)
def huge (t : ℝ) := exp (50*log t)
variable {t h : ℝ} {p n : ℕ} {L : Finset ℕ}
lemma huge_le (b : Big t) : 2*huge t ≤ exp t := scale_exp (by linarith [b.l,b.tl])
lemma of_huge (b : Big t) (hh : huge t ≤ h) : 10000*t ≤ h := by
  have h1 : 10000 * exp (log t) ≤ huge t := scale_exp (by linarith [b.l])
  rw [exp_log b.pos] at h1; exact h1.trans hh
lemma box_card (t h : ℝ) : ((box t h).card:ℝ) = vol t h := by
  simp [box,rect,vol,Nat.card_Icc]
lemma vol_upper (t h : ℝ) : vol t h ≤ exp (h-w*t) := by
  refine (mul_le_mul (Nat.floor_le (exp_pos (h/2)).le)
    (Nat.floor_le (exp_pos (h/2-w*t)).le) (Nat.cast_nonneg _) (exp_pos _).le).trans ?_
  rw [←exp_add]; exact le_of_eq (by congr 1; ring)
lemma vol_lower (b : Big t) (hh : huge t ≤ h) : exp (h-w*t-2) ≤ vol t h := by
  have ht := b.t0
  have hu := of_huge b hh
  have hw := mul_le_mul_of_nonneg_right bw.2.le b.pos.le
  refine le_trans ?_ (mul_le_mul (down (by linarith : 2 ≤ h/2)).1
    (down (by linarith : 2 ≤ h/2-w*t)).1 (exp_pos _).le (Nat.cast_nonneg _))
  rw [←exp_add]; exact le_of_eq (by congr 1; ring)

lemma scale_sum (b : Big t) (g : Good t p) (hh : huge t ≤ h) (hh' : h ≤ 2*exp t) :
    log h - 45*log t ≤ ∑ q ∈ primesAt t p h,rho q ∧
    ∑ q ∈ primesAt t p h,rho q ≤ t + 7*log t := by
  have ht := b.t0
  have hl := b.l
  have hp : 0 < h := (exp_pos _).trans_le hh
  let z := ⌊exp (h/t^2)⌋₊
  have h1 : exp (48*log t) ≤ h/t^2 := by
    rw [le_div_iff₀ (pow_pos b.pos 2)]
    have eq : t^2 = exp (2*log t) := by rw [two_mul,exp_add,exp_log b.pos,sq]
    rw [eq,←exp_add,show 48*log t+2*log t = 50*log t by ring]
    exact hh
  have h2 : 100 ≤ h/t^2 := (const_exp (by linarith)).trans h1
  obtain ⟨e,f⟩ := down (show 2 ≤ h/t^2 by linarith)
  have hz' : exp 20 ≤ (z:ℝ) := (exp_le_exp.mpr (by linarith)).trans e
  have h3 := log_le_log (exp_pos _) e
  have h4 := log_le_log ((exp_pos _).trans_le hz') f
  rw [log_exp] at h3 h4
  change h/t^2-1 ≤ log (z:ℝ) at h3
  have hz : exp (39*log t) ≤ log (z:ℝ) := by
    linarith [scale_exp (x:=39*log t) (y:=48*log t) (c:=2) (by linarith)]
  have hu := win_sum b g hz hz'
  have h5 := log_le_log (by have := b.pos; positivity : 0 < h/t^2/2) (show h/t^2/2 ≤ log (z:ℝ) by linarith)
  have h6 := log_le_log ((exp_pos _).trans_le hz) h4
  have ht' := b.pos
  rw [log_div (by positivity) (by norm_num),log_div hp.ne' (by positivity),log_pow] at h5
  rw [log_div hp.ne' (by positivity),log_pow] at h6
  have h7 := log_le_log hp hh'
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h7
  norm_num at h5 h6
  change _ ≤ ∑ q ∈ win t p z,rho q ∧ ∑ q ∈ win t p z,rho q ≤ _
  constructor <;> linarith only [hu,h5,h6,h7,hl,log_two_lt_d9]

lemma remove_loss (b : Big t) (g : Good t p) (h : ℝ) (hn : 0 < n)
    (hn' : (n:ℝ) ≤ exp (2*exp t)) :
    (∑ i ∈ primesAt t p h,rho i) - 1 ≤
    ∑ i ∈ (primesAt t p h).filter (fun i => ¬ i ∣ n),rho i := by
  let S := primesAt t p h
  let T := S.filter (· ∣ n)
  have ht := b.t0
  have hinfo : ∀ q ∈ S, exp (3*t) < (q:ℝ) := fun q e => ((win_info b g _).2 q e).1
  have hcard : (T.card:ℝ) ≤ 4*exp t := by
    have sub : T ⊆ n.primeFactors := by
      intro q hq
      obtain ⟨i,j⟩ := mem_filter.mp hq
      exact Nat.mem_primeFactors.mpr ⟨((win_info b g _).1 q i).1,j,hn.ne'⟩
    have he : (2:ℝ)^n.primeFactors.card ≤ (n:ℝ) := by
      exact_mod_cast (show 2^n.primeFactors.card ≤ n by
        rw [←prod_const]; exact (prod_le_prod' (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)).trans
          (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)))
    have h1 := log_le_log (by positivity) (he.trans hn')
    rw [log_pow,log_exp] at h1
    have h2 : (T.card:ℝ) ≤ n.primeFactors.card := by exact_mod_cast card_le_card sub
    nlinarith [log_two_gt_d9,Nat.cast_nonneg (α:=ℝ) n.primeFactors.card]
  have h0 : ∑ i ∈ T,rho i ≤ 1 := by
    refine (sum_le_card_nsmul _ _ (2/exp (3*t)) ?_).trans ?_
    · intro i hi
      have h1 := hinfo i (mem_filter.mp hi).1
      have h2 := (exp_pos _).trans h1
      refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (exp_pos _) h1.le)
      rw [rho,div_le_div_iff₀ (by positivity) h2]; nlinarith
    · rw [nsmul_eq_mul,←mul_div_assoc,div_le_iff₀ (exp_pos _)]
      linarith [scale_exp (x:=t) (y:=3*t) (c:=8) (by linarith)]
  have he := sum_filter_add_sum_filter_not S (fun i => i ∣ n) rho
  unfold T S at *
  linarith
end BGS
end

noncomputable section
namespace BGS
open Finset Real
variable {t h : ℝ} {p n : ℕ} {L : Finset ℕ}
lemma info (b : Big t) (g : Good t p) (sub : L ⊆ primesAt t p h) :
    splits p L ∧ ∀ i ∈ L, 0 ≤ rho i ∧ rho i ≤ 1/t :=
  ⟨fun i hi => (win_info b g _).1 i (sub hi),fun i hi => ((win_info b g _).2 i (sub hi)).2⟩

lemma mean (b : Big t) (g : Good t p) (hh : huge t ≤ h) (hh' : h ≤ 2*exp t)
    (sub : L ⊆ primesAt t p h) {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    |(∑ u ∈ box t h, f (cnt L (form p u))) - vol t h * avg L rho f| ≤
    vol t h * exp (-10*t) := by
  let D := exp (h/20)
  let m := ⌊100*t⌋₊
  have ht := b.t0
  have hl := b.l
  have h0 := of_huge b hh
  have tp := b.pos
  have hp : 0 < h := by linarith
  have hm : (m:ℝ) ≤ 100*t := Nat.floor_le (by positivity)
  have hm' : 99*t ≤ (m:ℝ) := by unfold m; linarith [Nat.sub_one_lt_floor (100*t)]
  have hd : 1 ≤ D := one_le_exp (by positivity)
  have hs : ∀ T ⊆ L, T.card ≤ m → ((∏ q ∈ T,q : ℕ) : ℝ) ≤ D := by
    intro T he hc
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _q ∈ T, exp (h/t^2) := by
        refine prod_le_prod (by intros; positivity) fun q hq => ?_
        have hw := (mem_Icc.mp (mem_filter.mp (mem_filter.mp (sub (he hq))).1).1).2
        exact (Nat.le_floor_iff (exp_pos _).le).mp hw
      _ ≤ D := by
        unfold D; rw [prod_const,←exp_nat_mul,exp_le_exp,←mul_div_assoc,div_le_iff₀ (by positivity)]
        have h1 := (show (T.card:ℝ) ≤ m by exact_mod_cast hc).trans hm
        nlinarith only [mul_le_mul_of_nonneg_right h1 hp.le,
          mul_le_mul_of_nonneg_left (show 2000*t ≤ t^2 by nlinarith) hp.le]
  obtain ⟨hi,hj⟩ := info b g sub
  have hw : ∀ i ∈ L, 0 ≤ rho i ∧ rho i ≤ 1 :=
    fun i e => ⟨(hj i e).1,(hj i e).2.trans ((div_le_one tp).mpr (by linarith))⟩
  refine (rect_err hi hd hs hw (side (h/2)) (side (h/2-w*t)) hf).trans ?_
  have hv := vol_lower b hh
  have hv' := (exp_pos _).trans_le hv
  have hsum : ∑ i ∈ L, rho i ≤ 2*t := by
    refine (sum_le_sum_of_subset_of_nonneg sub (fun i e _ => ((win_info b g _).2 i e).2.1)).trans ?_
    linarith [(scale_sum b g hh hh').2,b.tl]
  have h1 : (side (h/2):ℝ) + side (h/2-w*t) + 1 ≤ 3*exp (h/2) := by
    have hu : (side (h/2):ℝ) ≤ exp (h/2) := Nat.floor_le (exp_pos _).le
    have hl' : (side (h/2-w*t):ℝ) ≤ exp (h/2) := (Nat.floor_le (exp_pos _).le).trans
      (exp_le_exp.mpr (sub_le_self _ (mul_nonneg (by linarith [bw.1]) tp.le)))
    linarith [one_le_exp (show 0 ≤ h/2 by positivity)]
  have h2 : 2*(D^4*((side (h/2):ℝ) + side (h/2-w*t) + 1)) ≤ vol t h*exp (-11*t) := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (exp_pos _).le)
    rw [show 2*(D^4*(3*exp (h/2)))=6*(D^4*exp (h/2)) by ring]
    unfold D
    rw [←exp_nat_mul,←exp_add,←exp_add]
    apply scale_exp
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right bw.2.le tp.le]
  have h3 : 2*vol t h * exp (4*(∑ i ∈ L,rho i) - m * log 2) ≤ vol t h*exp (-11*t) := by
    rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (scale_exp (by nlinarith [log_two_gt_d9])) hv'.le
  refine (add_le_add h2 h3).trans ?_
  rw [←mul_add,←two_mul]; exact mul_le_mul_of_nonneg_left (scale_exp (by linarith)) hv'.le

def avoid (L : Finset ℕ) (n : ℕ) := L.filter (fun i => ¬i ∣ n)
def weight (t : ℝ) (p n : ℕ) (h : ℝ) (u : ℕ × ℕ) :=
  r ^ cnt (avoid (primesAt t p h) n) (form p u)
lemma box_weight (b : Big t) (g : Good t p) (hh : 1 ≤ h) (hh' : h ≤ 2*exp t)
    (hn : 0 < n) (hn' : (n:ℝ) ≤ exp (2*exp t)) :
    ∑ u ∈ box t h, weight t p n h u ≤ exp (h-w*t + (r-1)*log h + 60*log t) := by
  have ht := b.t0
  have hl := b.l
  have hr : 0 < r := by linarith [br.1]
  have hr' := br.2
  have hlog := log_nonneg hh
  have hlog' := log_le_log (by linarith : 0 < h) hh'
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hlog'
  have hf : ∀ k : ℕ, |r^k| ≤ 1 := fun k => by
    rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ hr.le hr'.le
  by_cases he : huge t ≤ h
  · let S := avoid (primesAt t p h) n
    have sub : S ⊆ primesAt t p h := filter_subset _ _
    have hm := (abs_le.mp (mean b g he hh' sub hf)).2
    have hρ := (info b g sub).2
    have ha := power_avg (d:=rho) (L:=S) (fun i hi => ⟨(hρ i hi).1,
      (hρ i hi).2.trans ((div_le_one b.pos).mpr (by linarith))⟩) hr.le
    have hb : log h - 46*log t ≤ ∑ i ∈ S,rho i := by
      unfold S avoid
      linarith only [(scale_sum b g he hh').1,remove_loss b g h hn hn',hl]
    have hd : (r-1)*(∑ i ∈ S,rho i) ≤ (r-1)*log h+50*log t := by
      nlinarith only [mul_le_mul_of_nonpos_left hb (show r-1 ≤ 0 by linarith),mul_pos hr (show 0 < log t by linarith),hl]
    have hu : -10*t ≤ (r-1)*log h+50*log t := by nlinarith [log_two_lt_d9]
    let E := exp ((r-1)*log h+50*log t)
    have hv : 0 ≤ vol t h := by unfold vol; positivity
    have h1 := mul_le_mul_of_nonneg_left (ha.trans (exp_le_exp.mpr hd)) hv
    have h2 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu) hv
    change (∑ u ∈ box t h, r^cnt S (form p u)) ≤ _
    refine le_trans (b:=2*(vol t h*E)) (by unfold E; linarith only [hm,h1,h2]) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (vol_upper t h)
      (show 0 ≤ E by unfold E; positivity)) (by norm_num : (0:ℝ) ≤ 2)) ?_
    unfold E; rw [←exp_add]; exact scale_exp (by linarith)
  · have he' := log_le_log (by linarith : 0 < h) (not_le.mp he).le
    unfold huge at he'; rw [log_exp] at he'
    refine (sum_le_card_nsmul _ _ (1:ℝ) (fun u _ => pow_le_one₀ hr.le hr'.le)).trans ?_
    rw [nsmul_eq_mul,mul_one,box_card]
    exact (vol_upper t h).trans (exp_le_exp.mpr (by nlinarith))
end BGS
end

noncomputable section
namespace BGS
open Finset Real
variable {t h : ℝ} {p n : ℕ} {L : Finset ℕ}
def rate : ℝ := -1+a+w/3
def K (t : ℝ) := ⌊a*(t-100*log t)⌋₊
lemma rate_low : -(1:ℝ)/10 < rate ∧ 1/3 < BG9.betaConst := by
  have h : 3/4 < a := by
    have e : a^3 = 1/2 := by
      unfold a; rw [←rpow_natCast,←rpow_mul (by norm_num)]
      norm_num
    by_contra! h
    have hh := pow_le_pow_left₀ (show 0 ≤ a by linarith [numeric.1]) h 3
    linarith
  have k : 1/2 < w := by unfold w; nlinarith [log_two_gt_d9]
  unfold rate; constructor <;> linarith [numeric.2.2.2.2.2.2.2.2]
lemma kb (b : Big t) : 1 ≤ K t ∧ (K t:ℝ) ≤ a*t ∧ (K t:ℝ) ≤ t ∧
    a*t-101*log t ≤ (K t:ℝ) ∧ (K t:ℝ) ≤ a*(t-100*log t) := by
  have ha := numeric.1
  have hu := numeric.2.1
  have hl := b.l
  have ht := b.tl
  have h1 : 1 ≤ a*(t-100*log t) := by nlinarith
  have h2 : (K t:ℝ) ≤ a*(t-100*log t) := Nat.floor_le (by linarith)
  have h3 : a*(t-100*log t)-1 < (K t:ℝ) := Nat.sub_one_lt_floor _
  exact ⟨Nat.le_floor (by rw [Nat.cast_one]; exact h1),by nlinarith,by nlinarith,by nlinarith,h2⟩
lemma stir {k : ℕ} (hk : 1 ≤ k) :
    log (k.factorial:ℝ) ≤ 1 + log k + k*(log k-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le n)
  change log (Stirling.stirlingSeq (n+1)) ≤ log (Stirling.stirlingSeq 1) at h
  have h0 : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h1 : (0:ℝ)<((n+1:ℕ):ℝ) := by linarith
  rw [Stirling.log_stirlingSeq_formula,Stirling.log_stirlingSeq_formula,
    log_mul (by norm_num) h1.ne',log_div h1.ne' (exp_pos _).ne',log_exp] at h
  simp only [Nat.factorial_one,Nat.cast_one,log_one,mul_one,one_div,log_inv,log_exp] at h
  linarith [log_nonneg h0]
lemma hit_main (b : Big t) (g : Good t p) (hh : huge t ≤ h)
    (hh' : h ≤ 2*exp t) (hl' : t-1 ≤ log h) :
    exp (rate*t-300*log t) ≤ avg (primesAt t p h) rho (hit (K t)) := by
  let L := primesAt t p h
  let S := ∑ i ∈ L,rho i
  let k := K t
  have hl := b.l
  have ht := b.t0
  have hp := b.pos
  have ha := numeric.1
  have hu := numeric.2.1
  have ha' : 0 < a := by linarith
  have hw := numeric.2.2.2.2.2.2.1
  have hla : -1 ≤ log a ∧ log a ≤ 0 := by constructor <;> linarith [log_two_lt_d9,log_two_gt_d9]
  obtain ⟨h1,h2,h3,h4,h5⟩ := kb b
  have hk : (0:ℝ)< k := by exact_mod_cast (show 0 < k from h1)
  obtain ⟨h6,h7⟩ := scale_sum b g hh hh'
  change log h-45*log t ≤ S at h6
  change S ≤ t+7*log t at h7
  have h8 : (k:ℝ)*(1/t) ≤ 1 := by rw [mul_one_div,div_le_one hp]; exact h3
  have h9 : (k:ℝ)/a ≤ S-(k:ℝ)*(1/t) := by
    refine le_trans ?_ (show t-100*log t ≤ S-(k:ℝ)*(1/t) by linarith)
    rw [div_le_iff₀ ha',mul_comm]; exact h5
  have h10 : (1+2*(1/t))*S ≤ t+8*log t := by
    have h11 : S ≤ 2*t := by linarith [b.tl]
    rw [add_mul,one_mul, mul_assoc,one_div,←div_eq_inv_mul]
    linarith [(div_le_iff₀ hp).mpr (show S ≤ 2*t from h11)]
  refine le_trans ?_ (hit_lower (by positivity : 0 ≤ 1/t)
    (one_div_le_one_div_of_le (by norm_num) (by linarith)) (info b g (h:=h) (L:=L) (Subset.refl _)).2 k)
  let W := max (S - k*(1/t)) 0
  have hw1 : (k:ℝ)/a ≤ W := h9.trans (le_max_left _ _)
  have hw2 := (div_pos hk ha').trans_le hw1
  change _ ≤ exp (-((1+2*(1/t))*S))*W^k/(k.factorial:ℝ)
  rw [←le_log_iff_exp_le (by positivity),log_div (by positivity) (by positivity),
    log_mul (exp_pos _).ne' (by positivity),log_exp, log_pow]
  have h12 := log_le_log (div_pos hk ha') hw1
  rw [log_div hk.ne' ha'.ne'] at h12
  have h13 := mul_le_mul_of_nonneg_left h12 hk.le
  have h14 := log_le_log hk h3
  have h15 : (1-log a)*(a*t-101*log t) ≤ (1-log a)*k :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  have h16 : a*log a = -w/3 := by rw [hw]; unfold w; ring
  have h17 := mul_le_mul_of_nonneg_right hla.1 (show 0 ≤ log t by linarith)
  unfold rate
  linarith only [h10,h13,h14,h15,congrArg (fun y:ℝ => y*t) h16,h17,hl,stir (k:=k) h1]

def selected (t : ℝ) (p : ℕ) :=
  let h := exp t-10
  (box t h).filter fun u => cnt (primesAt t p h) (form p u) = K t ∧ ¬p ∣ u.1
lemma selected_card (b : Big t) (g : Good t p) :
    exp (exp t-(Erdos1081.alpha+BG9.betaConst)*t-310*log t) ≤ ((selected t p).card:ℝ) := by
  let h := exp t-10
  let L := primesAt t p h
  have ht := b.t0
  have hl := b.l
  have hh : huge t ≤ h := by unfold h; linarith [huge_le b,b.large]
  have hh' : h ≤ 2*exp t := by unfold h; linarith [b.large]
  have hlog : t-1 ≤ log h := by
    have he : exp (t-1) ≤ h := by
      unfold h; linarith [scale_exp (x:=t-1) (y:=t) (c:=2) (by linarith),b.large]
    exact (log_exp _).symm.le.trans (log_le_log (exp_pos _) he)
  have hm := (abs_le.mp (mean b g hh hh' (L:=L) (Subset.refl _)
    (f:=hit (K t)) (fun k => by unfold hit; split <;> norm_num))).1
  have hv := vol_lower b hh
  have hv0 := (exp_pos _).trans_le hv
  have hmain := mul_le_mul_of_nonneg_left (hit_main b g hh hh' hlog) hv0.le
  let S := (box t h).filter fun u => cnt L (form p u) = K t
  have hcard : (∑ u ∈ box t h,hit (K t) (cnt L (form p u))) = (S.card:ℝ) := by
    unfold hit S; rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [hcard] at hm
  let A := side (h/2)
  let B := side (h/2-w*t)
  let T := Icc 1 (A/p) ×ˢ Icc 1 B
  have hsub : S ⊆ selected t p ∪ T.image (fun u => (u.1*p,u.2)) := by
    intro u hu
    obtain ⟨hi,hk⟩ := mem_filter.mp hu
    by_cases hd : p ∣ u.1
    · refine mem_union_right _ (mem_image.mpr ⟨(u.1/p,u.2),?_,Prod.ext (Nat.div_mul_cancel hd) rfl⟩)
      obtain ⟨h₁,h₂⟩ := mem_product.mp hi
      obtain ⟨ha,hb⟩ := mem_Icc.mp h₁
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hd) g.hp.pos,
        Nat.div_le_div_right hb⟩,h₂⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hk,hd⟩)
  have he : (S.card:ℝ) ≤ (selected t p).card+(T.card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_image_le) _))
  have he' : (T.card:ℝ) ≤ vol t h*exp (-(BG9.betaConst*t)) := by
    have hT : T.card*p ≤ A*B := by
      simp only [T,card_product,Nat.card_Icc,Nat.add_sub_cancel]
      rw [mul_right_comm]; exact Nat.mul_le_mul_right B (Nat.div_mul_le_self _ _)
    rw [exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left g.low (Nat.cast_nonneg T.card)).trans
      (by change _ ≤ (A:ℝ)*B; exact_mod_cast hT)
  let R := rate*t-300*log t
  have e1 : 4*exp (-10*t) ≤ exp R := scale_exp (by unfold R; nlinarith [b.tl,rate_low.1])
  have e2 : 4*exp (-(BG9.betaConst*t)) ≤ exp R := scale_exp (by unfold R; nlinarith [b.tl,rate_low.1,rate_low.2])
  have e3 : vol t h * exp R ≤ 2 * ((selected t p).card:ℝ) := by
    change vol t h * exp R ≤ vol t h * avg L rho (hit (K t)) at hmain
    linarith only [hm,hmain,he,he',mul_le_mul_of_nonneg_left e1 hv0.le,mul_le_mul_of_nonneg_left e2 hv0.le]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hv (exp_pos R).le).trans e3)
  rw [←exp_add]
  have hb := numeric.2.2.2.2.2.2.2.2
  change 2*exp (exp t-(1-a+BG9.betaConst)*t-310*log t) ≤ _
  apply scale_exp
  unfold R rate h; rw [hb]; linarith
end BGS
end

noncomputable section
namespace BGS
open Finset Real
abbrev Pt := ℕ × ℕ
variable {t h : ℝ} {p n : ℕ} {u v : Pt}
lemma form_bounds (g : Good t p) (hu : u ∈ box t h) :
    0 < u.1 ∧ 0 < u.2 ∧ 0 < form p u ∧ (form p u:ℝ) ≤ 513*exp h := by
  obtain ⟨ha,hb⟩ := mem_product.mp hu
  obtain ⟨a₁,a₂⟩ := mem_Icc.mp ha
  obtain ⟨b₁,b₂⟩ := mem_Icc.mp hb
  have aa : (u.1:ℝ) ≤ exp (h/2) := (Nat.le_floor_iff (exp_pos _).le).mp a₂
  have bb : (u.2:ℝ) ≤ exp (h/2-w*t) := (Nat.le_floor_iff (exp_pos _).le).mp b₂
  refine ⟨a₁,b₁, Nat.add_pos_left (pow_pos a₁ _) _,?_⟩
  unfold form; push_cast
  have he := g.high
  calc
    _ ≤ (exp (h/2))^2 + (8*exp (BG9.betaConst*t))^3*(exp (h/2-w*t))^2 := by gcongr
    _ = 513*exp h := by
      rw [numeric.2.2.2.2.2.2.2.2,mul_pow,←exp_nat_mul,←exp_nat_mul,←exp_nat_mul,mul_assoc,←exp_add]
      norm_num
      rw [show 2*(h/2)=h by ring,show 3*(2*w/3*t)+2*(h/2-w*t)=h by ring]; ring

lemma form_box (g : Good t p) (ha : 0 < u.1) (hb : 0 < u.2) (hu : (form p u:ℝ) ≤ exp h) :
    u ∈ box t h := by
  unfold form at hu; push_cast at hu
  have h1 : exp (h/2)^2 = exp h := by rw [←exp_nat_mul]; norm_num; ring
  have h2 : exp (BG9.betaConst*t)^3 * exp (h/2-w*t)^2 = exp h := by
    rw [numeric.2.2.2.2.2.2.2.2,←exp_nat_mul,←exp_nat_mul,←exp_add]
    norm_num; congr 1; ring
  refine mem_product.mpr ⟨mem_Icc.mpr ⟨ha,Nat.le_floor ?_⟩,mem_Icc.mpr ⟨hb,Nat.le_floor ?_⟩⟩
  · nlinarith only [hu,h1,exp_pos (h/2),show (0:ℝ) ≤ (p:ℝ)^3*(u.2:ℝ)^2 by positivity,Nat.cast_nonneg (α:=ℝ) u.1]
  · by_contra! e
    have h3 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ e (exp_pos _).le (by decide : 2 ≠ 0))
      (show 0 < exp (BG9.betaConst*t)^3 by positivity)
    have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le g.low 3)
      (sq_nonneg (u.2:ℝ))
    linarith only [hu,h2,h3,h4,sq_nonneg (u.1:ℝ)]

lemma upper_box (b : Big t) (g : Good t p) (hh : h ≤ exp t) (hu : u ∈ box t h) :
    (form p u:ℝ) ≤ exp (2*exp t) :=
  (form_bounds g hu).2.2.2.trans (scale_exp (by linarith [b.large,b.t0]))
lemma selected_bound (b : Big t) (g : Good t p) (hu : u ∈ selected t p) :
    0 < u.1 ∧ 0 < u.2 ∧ 0 < form p u ∧ 4*(form p u:ℝ) ≤ exp (exp t) := by
  obtain ⟨e,f,h,k⟩ := form_bounds g (mem_filter.mp hu).1
  refine ⟨e,f,h,(mul_le_mul_of_nonneg_left k (by norm_num : (0:ℝ) ≤ 4)).trans ?_⟩
  rw [←mul_assoc,show exp t-10 = exp t + -10 by ring,exp_add,exp_neg]
  have he : (2052:ℝ) ≤ exp 10 := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2)
      (show 5/2 ≤ exp 1 by linarith [exp_one_gt_d9]) 10
    rw [←exp_nat_mul] at h1; norm_num at h1; linarith
  rw [←mul_assoc,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  nlinarith only [mul_le_mul_of_nonneg_left he (exp_pos (exp t)).le]

def slab (t : ℝ) (p j : ℕ) : Finset (Pt × Pt) :=
  let H := (j:ℝ)+1
  let J := exp t-j
  (box t H ×ˢ box t J).filter fun z =>
    cnt (avoid (primesAt t p H) 1) (form p z.1) +
    cnt (avoid (primesAt t p J) (form p z.1)) (form p z.2) ≤ K t

lemma slab_est (b : Big t) (g : Good t p) (j : ℕ) (hj : (j:ℝ) ≤ exp t/2) :
    r^(K t)*((slab t p j).card:ℝ) ≤
      exp (exp t-2*w*t + (r-1)*t + 125*log t) * exp ((r-1)*log ((j:ℝ)+1)) := by
  let H := (j:ℝ)+1
  let J := exp t-j
  let F := weight t p 1 H
  let G := fun u => weight t p (form p u) J
  let E := fun h => exp (h-w*t+(r-1)*log h+60*log t)
  have ht := b.t0
  have hl := b.l
  have hx := b.large
  have hr : 0 < r := by linarith [br.1]
  have h1 : 1 ≤ H := by unfold H; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have h2 : 1 ≤ J := by unfold J; linarith
  have h3 : H ≤ exp t := by unfold H; linarith
  have h4 : J ≤ 2*exp t := by unfold J; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have h5 : t-1 ≤ log J := by
    have e := scale_exp (x:=t-1) (y:=t) (c:=2) (by linarith)
    have h : exp (t-1) ≤ J := by unfold J; linarith
    exact (log_exp _).symm.le.trans (log_le_log (exp_pos _) h)
  calc
    _ = ∑ _z ∈ slab t p j,r^(K t) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ z ∈ slab t p j,F z.1*G z.1 z.2 := by
      refine sum_le_sum fun z hz => ?_
      unfold F G weight
      rw [←pow_add]
      exact pow_le_pow_of_le_one hr.le br.2.le (mem_filter.mp hz).2
    _ ≤ ∑ z ∈ box t H ×ˢ box t J,F z.1*G z.1 z.2 := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
      intro z _ _; unfold F G weight; positivity
    _ ≤ ∑ u ∈ box t H,F u*E J := by
      rw [sum_product]
      refine sum_le_sum fun u hu => ?_
      dsimp only; rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (box_weight b g h2 h4 (form_bounds g hu).2.2.1
        (upper_box b g h3 hu)) (by unfold F weight; positivity)
    _ ≤ E H * E J := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (box_weight b g h1 (by linarith) one_pos
        (by rw [Nat.cast_one]; exact one_le_exp (by positivity))) (exp_pos _).le
    _ ≤ _ := by
      unfold E; rw [←exp_add,←exp_add,exp_le_exp]
      have he := mul_le_mul_of_nonpos_left h5 (show r-1 ≤ 0 by linarith [br.2])
      unfold H J at *
      linarith [br.1]
end BGS
end

noncomputable section
namespace BGS
open Finset Real
lemma telescope (N : ℕ) :
    r*(∑ j ∈ range N, exp ((r-1)*log ((j:ℝ)+1))) ≤ (N:ℝ)^r := by
  have hr : 0 < r := by linarith [br.1]
  induction N with
  | zero => simp [zero_rpow hr.ne']
  | succ j ih =>
    rw [sum_range_succ,mul_add,Nat.cast_succ]
    refine (add_le_add ih le_rfl).trans ?_
    let y := (j:ℝ)+1
    have hy : 1 ≤ y := by unfold y; simp
    have hy' : 0 < y := by linarith
    have hs : -1 ≤ -1/y := (le_div_iff₀ hy').mpr (by linarith)
    have he := rpow_one_add_le_one_add_mul_self hs hr.le br.2.le
    have eq : 1 + -1/y = (j:ℝ)/y := by field_simp; unfold y; ring
    rw [eq,div_rpow (by positivity) hy'.le,div_le_iff₀ (rpow_pos_of_pos hy' r)] at he
    rw [mul_comm (r-1), ←rpow_def_of_pos hy',rpow_sub_one hy'.ne']
    change _ ≤ y^r
    exact (add_le_add he le_rfl).trans (le_of_eq (by ring))

def bands (t : ℝ) := range (⌊exp t/2⌋₊+1)
def prodSet (t : ℝ) (p : ℕ) := (bands t).biUnion (slab t p)
def target (t : ℝ) := exp t - (Erdos1081.alpha + BG9.betaConst)*t
variable {p : ℕ} {t : ℝ}
lemma prod_bound (b : Big t) (g : Good t p) :
    ((prodSet t p).card:ℝ) ≤ exp (target t + 130*log t) := by
  let N := ⌊exp t/2⌋₊+1
  have ht := b.t0
  have hl := b.l
  have hr : 0 < r := by linarith [br.1]
  have hr' := br.2
  have hn : (N:ℝ) ≤ exp t := by
    unfold N; rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (by positivity : 0 ≤ exp t/2),b.large]
  let M := exp (exp t-2*w*t + (r-1)*t + 125*log t)
  have hM : 0 < M := exp_pos _
  have hbound : r^K t*((prodSet t p).card:ℝ) ≤ M*(4*exp (r*t)) := by
    calc
      _ ≤ r^K t * ∑ j ∈ bands t, ((slab t p j).card:ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast (card_biUnion_le (s:=bands t) (t:=slab t p))
      _ ≤ ∑ j ∈ bands t, M*exp ((r-1)*log ((j:ℝ)+1)) := by
        rw [mul_sum]
        refine sum_le_sum fun j hj => slab_est b g j ?_
        exact (Nat.le_floor_iff (by positivity : 0 ≤ exp t/2)).mp (Nat.lt_succ_iff.mp (mem_range.mp hj))
      _ ≤ _ := by
        rw [←mul_sum]; refine mul_le_mul_of_nonneg_left ?_ hM.le
        have e := (telescope N).trans (rpow_le_rpow (Nat.cast_nonneg _) hn hr.le)
        rw [←exp_mul,mul_comm t r] at e
        apply le_of_mul_le_mul_left _ hr
        exact e.trans (by nlinarith [br.1,exp_pos (r*t)])
  apply le_of_mul_le_mul_left _ (pow_pos hr (K t))
  refine hbound.trans ?_
  have hk := (kb b).2.1
  have hr0 := log_nonpos hr.le hr'.le
  have h1 := mul_le_mul_of_nonpos_right hk hr0
  have h2 : a*log r = -4*w/3 := by rw [numeric.2.2.2.2.2.2.2.1]; unfold w; ring
  have hh : 2*r = a := by unfold r; ring
  have hb := numeric.2.2.2.2.2.2.2.2
  unfold M target
  have er : r^K t = exp ((K t:ℝ)*log r) := by rw [exp_nat_mul,exp_log hr]
  rw [mul_left_comm,←exp_add,er]
  rw [←exp_add]
  apply scale_exp
  change 4 ≤ _ + 1
  unfold Erdos1081.alpha
  change 4 ≤ ((K t:ℝ)*log r+(exp t-(1-a+BG9.betaConst)*t+130*log t)) -
    (exp t-2*w*t + (r-1)*t + 125*log t + r*t)+1
  rw [hb]
  linarith only [h1,congrArg (fun y:ℝ => y*t) h2,congrArg (fun y:ℝ => y*t) hh,hl]
end BGS
end

noncomputable section
namespace BGS
open Finset Real Collision
variable {t h : ℝ} {p n m : ℕ} {u v y : Pt}
lemma mono_primes {h H : ℝ} (le : h ≤ H) : primesAt t p h ⊆ primesAt t p H := by
  intro q hq
  obtain ⟨hq,e⟩ := mem_filter.mp hq
  obtain ⟨i,f⟩ := mem_filter.mp hq
  obtain ⟨a,c⟩ := mem_Icc.mp i
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨a,c.trans
    (Nat.floor_mono (exp_le_exp.mpr (div_le_div_of_nonneg_right le (sq_nonneg _))))⟩,f⟩,e⟩
lemma count_join (b : Big t) (g : Good t p) {H J : ℝ} (hH : H ≤ h) (hJ : J ≤ h)
    {d:ℕ} (eq : n*m=4*d) :
    cnt (avoid (primesAt t p H) 1) n + cnt (avoid (primesAt t p J) n) m ≤
      cnt (primesAt t p h) d := by
  let U := (avoid (primesAt t p H) 1).filter (· ∣ n)
  let V := (avoid (primesAt t p J) n).filter (· ∣ m)
  have dis : Disjoint U V := by
    refine disjoint_left.mpr fun q hq hq' => ?_
    exact (mem_filter.mp (mem_filter.mp hq').1).2 (mem_filter.mp hq).2
  change U.card+V.card ≤ _
  rw [←card_union_of_disjoint dis]
  refine card_le_card fun q hq => ?_
  have e : q ∈ primesAt t p h ∧ q ∣ n*m := by
    rcases mem_union.mp hq with hu|hv
    · obtain ⟨i,j⟩ := mem_filter.mp hu
      exact ⟨mono_primes hH (mem_filter.mp i).1,dvd_mul_of_dvd_left j _⟩
    · obtain ⟨i,j⟩ := mem_filter.mp hv
      exact ⟨mono_primes hJ (mem_filter.mp i).1,dvd_mul_of_dvd_right j _⟩
  have hq' := ((win_info b g _).1 q e.1).1
  have hq4 : ¬q ∣ 4 := by
    have hh := ((win_info b g _).2 q e.1).1
    have h1 : 4 < q := by exact_mod_cast (show (4:ℝ) < q by linarith [b.t0,add_one_le_exp (3*t)])
    exact Nat.not_dvd_of_pos_of_lt (by decide) h1
  exact mem_filter.mpr ⟨e.1,(hq'.dvd_mul.mp (eq ▸ e.2 : q ∣ 4*d)).resolve_left hq4⟩

lemma enter_band (b : Big t) (g : Good t p) (hy : y ∈ selected t p)
    (hu : 0 < u.1) (hu' : 0 < u.2) (hv : 0 < v.1) (hv' : 0 < v.2)
    (eq : form p u * form p v = 4 * form p y) (hle : form p u ≤ form p v) :
    (u,v) ∈ prodSet t p := by
  let X := (form p u:ℝ)
  let Y := (form p v:ℝ)
  have ht := b.t0
  have hb := b.large
  have hx : 0 < X := by unfold X form; positivity
  have hY : 0 < Y := by unfold Y form; positivity
  have hxy : X*Y ≤ exp (exp t) := by
    unfold X Y; rw [←Nat.cast_mul,eq,Nat.cast_mul,Nat.cast_ofNat]
    exact (selected_bound b g hy).2.2.2
  have hl : log X+log Y ≤ exp t := by
    have e := log_le_log (mul_pos hx hY) hxy
    rwa [log_mul hx.ne' hY.ne',log_exp] at e
  have hmin : 10 ≤ log X := by
    have hpp : exp 10 ≤ (p:ℝ) := (exp_le_exp.mpr (by nlinarith [rate_low.2])).trans g.low
    have hpu : p ≤ form p u := by
      exact (Nat.le_self_pow (by decide : 3 ≠ 0) p).trans
        ((Nat.le_mul_of_pos_right _ (pow_pos hu' 2)).trans (Nat.le_add_left _ _))
    exact (log_exp _).symm.le.trans (log_le_log (exp_pos _) (hpp.trans (by unfold X; exact_mod_cast hpu)))
  have hmax := log_le_log hx (by unfold X Y; exact_mod_cast hle : X ≤ Y)
  let j := ⌊log X⌋₊
  have hj : (j:ℝ) ≤ log X := Nat.floor_le (by linarith)
  have hj' : log X-1 < (j:ℝ) := Nat.sub_one_lt_floor _
  have hj0 : (10:ℝ) ≤ j := by
    exact_mod_cast (show 10 ≤ j from Nat.le_floor (by norm_num; exact hmin))
  have hj1 : (j:ℝ) ≤ exp t/2 := by linarith
  have hj2 : (j:ℝ)+1 ≤ exp t-10 := by linarith
  have hj3 : exp t-j ≤ exp t-10 := by linarith
  refine mem_biUnion.mpr ⟨j, mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hj1)), ?_⟩
  refine mem_filter.mpr ⟨mem_product.mpr ⟨form_box g hu hu' ?_,form_box g hv hv' ?_⟩,?_⟩
  · exact (exp_log hx).symm.le.trans (exp_le_exp.mpr (by linarith))
  · exact (exp_log hY).symm.le.trans (exp_le_exp.mpr (by linarith))
  · exact (count_join b g hj2 hj3 eq).trans (mem_filter.mp hy).2.1.le

def reps (t : ℝ) (p : ℕ) := (selected t p).image (Prod.mk p)
def enc (p : ℕ) (z : Pt × Pt) : Code := (p,z.1.1,z.1.2,z.2.1,z.2.2)
def codes (t : ℝ) (p : ℕ) :=
  ((prodSet t p) ∪ (prodSet t p).image Prod.swap).image (enc p)
lemma covers (b : Big t) (g : Good t p) : Covers (reps t p) (codes t p) := by
  intro q i j h a b' c d ha hb hc hd eq
  obtain ⟨y,hy,he⟩ := mem_image.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  let u : Pt := (a,b')
  let v : Pt := (c,d)
  change form p u * form p v = 4*form p (i,j) at eq
  refine mem_image.mpr ⟨(u,v),?_,rfl⟩
  rcases le_total (form p u) (form p v) with le|le
  · exact mem_union_left _ (enter_band b g hy ha hb hc hd eq le)
  · rw [mul_comm] at eq
    exact mem_union_right _ (mem_image.mpr ⟨(v,u),enter_band b g hy hc hd ha hb eq le,rfl⟩)

lemma count_reps (b : Big t) (g : Good t p) :
    exp (target t - 760*log t) ≤ (((reps t p).image key).card:ℝ) := by
  let B := reps t p
  let C := codes t p
  let I := B.image key
  have ht := b.l
  have hB : exp (target t-310*log t) ≤ (B.card:ℝ) := by
    unfold B reps
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    exact selected_card b g
  have hC : (C.card:ℝ) ≤ 2*exp (target t+130*log t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (prod_bound b g) (by norm_num : (0:ℝ) ≤ 2))
    rw [two_mul]
    exact_mod_cast (show C.card ≤ (prodSet t p).card+(prodSet t p).card from
      card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)))
  have hP : ∀ q i j, (q,i,j) ∈ B → q.Prime ∧ q ≠ 2 ∧ ¬q ∣ i := by
    intro q i j hij
    obtain ⟨u,hu,he⟩ := mem_image.mp hij
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨g.hp,g.odd,(mem_filter.mp hu).2.2⟩
  have hcs : (B.card:ℝ)^2 ≤ (I.card:ℝ)*(B.card+2*(C.card:ℝ)) := by
    exact_mod_cast (BG0.square_card_le_card_image_mul_equal_pairs B key).trans
      (Nat.mul_le_mul_left _ (collisions B C hP (covers b g)))
  have h1 : 2*(C.card:ℝ) ≤ (B.card:ℝ)*exp (445*log t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (exp_pos _).le)
    rw [←exp_add]
    linarith only [hC,scale_exp (x:=target t+130*log t) (y:=target t-310*log t+445*log t) (c:=4) (by linarith)]
  have h2 : (B.card:ℝ)+2*(C.card:ℝ) ≤ (B.card:ℝ)*exp (450*log t) := by
    have h := scale_exp (x:=445*log t) (y:=450*log t) (c:=2) (by linarith)
    have e := one_le_exp (show 0 ≤ 445*log t by linarith)
    linarith only [h1,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg B.card),
      mul_le_mul_of_nonneg_left e (Nat.cast_nonneg B.card)]
  have h3 : (B.card:ℝ) ≤ (I.card:ℝ)*exp (450*log t) := by
    apply le_of_mul_le_mul_left _ ((exp_pos _).trans_le hB)
    rw [←sq,mul_left_comm]
    exact hcs.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_right _ (exp_pos (450*log t))
  rw [←exp_add,show target t-760*log t+450*log t = target t-310*log t by ring]
  exact hB.trans h3
end BGS
end

noncomputable section
namespace BGS
open Finset Real Chebyshev
variable {t : ℝ}
lemma theta_gap (b : Big t) :
    let y := exp (BG9.betaConst*t)
    y ≤ theta (8*y) - theta y ∧ 100*t ≤ y ∧ log (8*y) ≤ 2*t := by
  intro y
  have ht := b.t0
  have hl := b.l
  have hb := b.tl
  have hb1 := rate_low.2
  have hb2 := BG9.betaConst_bounds.2
  have hy : 10000*t^2 ≤ y := by
    have ht' : t^2 = exp (2*log t) := by rw [two_mul,exp_add,exp_log b.pos,sq]
    rw [ht']; unfold y; apply scale_exp; nlinarith
  have h1 : 100*t ≤ y := by nlinarith
  have h2 : 1 ≤ 8*y := by linarith
  have h3 : 0 < y := exp_pos _
  have e : 10*y ≤ exp (2*t) := scale_exp (by nlinarith)
  have h4 := log_le_log (show 0 < 8*y by linarith) (show 8*y ≤ exp (2*t) by linarith)
  have h5 := log_le_log (show 0 < 8*y+2 by linarith) (show 8*y+2 ≤ exp (2*t) by linarith)
  rw [log_exp] at h4 h5
  have hs := sq_sqrt (show 0 ≤ 8*y by linarith)
  have hp := sqrt_nonneg (8*y)
  have hlower : 100*t ≤ √(8*y) := by nlinarith
  have hk : 2*√(8*y)*log (8*y) ≤ y := by
    nlinarith only [hs,mul_le_mul_of_nonneg_left h4 hp,mul_le_mul_of_nonneg_left hlower hp,
      sq_nonneg (√(8*y))]
  have hu := theta_le_log4_mul_x h3.le
  rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)] at hu
  refine ⟨?_,h1,h4⟩
  nlinarith only [theta_ge' h2,hu,hk,h1,h5,ht,log_two_gt_d9,log_two_lt_d9,
    mul_le_mul_of_nonneg_right log_two_gt_d9.le h3.le]

lemma many (b : Big t) :
    ∃ (d : ℕ) (P : Finset ℕ), (∀ p ∈ P, p%4=d ∧ Good t p) ∧
      exp (BG9.betaConst*t - 2*log t) ≤ (P.card:ℝ) := by
  classical
  let y := exp (BG9.betaConst*t)
  let U := Nat.primesLE ⌊8*y⌋₊
  let V := Nat.primesLE ⌊y⌋₊
  let S := U \ V
  have hy : 0 < y := exp_pos _
  have ht := b.t0
  have tp := b.pos
  obtain ⟨e,h1,h2⟩ := theta_gap b
  change y ≤ theta (8*y) - theta y at e
  change 100*t ≤ y at h1
  change log (8*y) ≤ 2*t at h2
  have sub : V ⊆ U := by
    intro i hi
    obtain ⟨u,h⟩ := Nat.mem_primesLE.mp hi
    exact Nat.mem_primesLE.mpr ⟨u.trans (Nat.floor_mono (by linarith)),h⟩
  have prop (p : ℕ) (hp : p ∈ S) :
      p.Prime ∧ p ≠ 2 ∧ y ≤ (p:ℝ) ∧ (p:ℝ) ≤ 8*y ∧ (p:ℝ) ≤ exp (2*t) := by
    obtain ⟨a,c⟩ := mem_sdiff.mp hp
    obtain ⟨i,j⟩ := Nat.mem_primesLE.mp a
    have h : y < (p:ℝ) := lt_of_not_ge (fun z => c (Nat.mem_primesLE.mpr ⟨Nat.le_floor z,j⟩))
    have h' : (p:ℝ) ≤ 8*y := (Nat.le_floor_iff (by positivity)).mp i
    have h'' : 8*y ≤ exp (2*t) := (log_le_iff_le_exp (by positivity)).mp h2
    exact ⟨j,by intro hp2; rw [hp2] at h; norm_num at h; linarith,h.le,h',h'.trans h''⟩
  have hcard : y ≤ (S.card:ℝ)*(2*t) := by
    have eq := sum_sdiff (f:=fun i:ℕ => log (i:ℝ)) sub
    rw [theta_eq_sum_primesLE,theta_eq_sum_primesLE] at e
    have hh : y ≤ ∑ p ∈ S,log (p:ℝ) := by unfold S U V at *; linarith only [eq,e]
    refine hh.trans ?_
    rw [←nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p hp =>
      (log_le_log (by exact_mod_cast (prop p hp).1.pos : (0:ℝ)<p) (prop p hp).2.2.2.1).trans h2
  obtain ⟨d,T,hT,hd,he⟩ : ∃ (d : ℕ) (T : Finset ℕ), T ⊆ S ∧ (∀ p ∈ T, p%4=d) ∧
      S.card ≤ 2*T.card := by
    have eq := card_filter_add_card_filter_not (s:=S) (p:=fun p => p%4=1)
    by_cases h : S.card ≤ 2*(S.filter (fun p => p%4=1)).card
    · exact ⟨1,_,filter_subset _ _,fun p hp => (mem_filter.mp hp).2,h⟩
    refine ⟨3,S.filter (fun p => ¬p%4=1),filter_subset _ _,?_,by omega⟩
    intro p hp
    obtain ⟨hi,hj⟩ := mem_filter.mp hp
    obtain ⟨k,hk⟩ := (prop p hi).1.odd_of_ne_two (prop p hi).2.1
    omega
  let P := T.filter (nice t)
  have eh : (T.filter (fun p => ¬nice t p)).card ≤ 1 := by
    rw [card_le_one]
    intro p hp q hq
    obtain ⟨hi,hj⟩ := mem_filter.mp hp
    obtain ⟨hi',hj'⟩ := mem_filter.mp hq
    obtain ⟨a,c,_,_,f⟩ := prop p (hT hi)
    obtain ⟨a',c',_,_,f'⟩ := prop q (hT hi')
    by_contra e
    exact (either_nice b a a' c c' ((hd _ hi).trans (hd _ hi').symm) e f f').elim hj hj'
  refine ⟨d,P,?_,?_⟩
  · intro p hp
    obtain ⟨hi,hj⟩ := mem_filter.mp hp
    obtain ⟨a,c,i,j,_⟩ := prop p (hT hi)
    exact ⟨hd p hi,a,c,i,j,hj⟩
  have eq := card_filter_add_card_filter_not (s:=T) (p:=nice t)
  have es : (S.card:ℝ) ≤ 2*((P.card:ℝ)+1) := by
    exact_mod_cast (show S.card ≤ 2*(P.card+1) by unfold P; omega)
  have hge : y ≤ 8*(P.card:ℝ)*t := by nlinarith only [hcard,h1,tp,mul_le_mul_of_nonneg_right es tp.le]
  rw [exp_sub,two_mul,exp_add,exp_log tp,div_le_iff₀ (by positivity)]
  change y ≤ _
  exact hge.trans (by linarith only [mul_le_mul_of_nonneg_left (show 8*t ≤ t*t by nlinarith) (Nat.cast_nonneg (α:=ℝ) P.card)])
end BGS
end

noncomputable section
namespace BGS
open Finset Real Filter Collision
open scoped Classical
lemma big_eventually : ∀ᶠ t : ℝ in atTop, Big t := by
  have e := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1)).bound
    (show (0:ℝ)<1/1000000 by norm_num)
  filter_upwards [e,eventually_ge_atTop (100000:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (1000:ℝ))] with t h ht hl
  refine ⟨ht,hl,?_⟩
  simp only [rpow_one, Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ t),
    abs_of_nonneg (by linarith : 0 ≤ log t)] at h
  linarith

lemma lower : BG1.H1 := by
  refine ⟨762,by norm_num,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), (tendsto_log_atTop.comp tendsto_log_atTop).eventually
    big_eventually] with x hx b
  let t := log (log x)
  change Big t at b
  intro y S
  have hp := log_pos hx
  have hx0 : 0 < x := by linarith
  have he : exp t = log x := exp_log hp
  have hy : y = exp (BG9.betaConst*t) := by
    change log x ^ BG9.betaConst = _
    rw [rpow_def_of_pos hp,mul_comm]
  obtain ⟨d,P,hP,hc⟩ := many b
  refine ⟨d,P,fun p hi => ?_,?_⟩
  · obtain ⟨h,g⟩ := hP p hi
    rw [hy]
    exact ⟨g.hp,h,g.odd,g.low,g.high⟩
  have hs (p : ℕ) (hi : p ∈ P) : exp (target t-760*log t) ≤ ((S p).card:ℝ) := by
    have g := (hP p hi).2
    refine (count_reps b g).trans ?_
    have h : (reps t p).image key ⊆ (S p).image (Prod.mk p) := by
      intro z hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      obtain ⟨ha,hb,hn,he'⟩ := selected_bound b g hv
      rw [he,exp_log hx0] at he'
      refine mem_image.mpr ⟨form p v,?_,rfl⟩
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,Nat.le_floor ?_⟩,v.1,v.2,ha,hb,rfl⟩
      linarith [Nat.cast_nonneg (α:=ℝ) (form p v)]
    exact_mod_cast (card_le_card h).trans card_image_le
  refine le_trans ?_ (sum_le_sum hs)
  rw [sum_const,nsmul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
  change x/(log x)^Erdos1081.alpha/t^(762:ℝ) ≤ _
  rw [rpow_def_of_pos hp,rpow_def_of_pos b.pos,←exp_add]
  conv_lhs => lhs; lhs; rw [←exp_log hx0]
  rw [←exp_sub,←exp_sub,exp_le_exp]
  unfold target
  rw [he]
  change log x-t*Erdos1081.alpha-log t*762 ≤ _
  exact le_of_eq (by ring)
end BGS
end

theorem OMA.solution : type_of% @Erdos1081.erdos_1081.variants.blomer_granville :=
  BG4.main (BG1.main BGS.lower overlapBG) upperBG
