import FormalConjectures.Wikipedia.ChowlaLiouvilleConjecture
import Mathlib

/-! 从素数指数和与 Liouville 的距离下界出发，先处理主弧和次弧，
再把短区间的频谱估计转成移位相关的平均界。分块部分沿用
open-math-agents 中本题 R1 的有限求和引理。 -/
namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R3
open Finset Filter
open scoped Classical ComplexConjugate Topology
open Real (sqrt)
open scoped Real
theorem sum_range_le_of_blocks (f : ℕ → ℝ) (H m : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hm : 0 < m) (hbounded : ∀ i < H, f i ≤ 1)
    (hblock : ∀ b, b + m ≤ H → (∑ i ∈ range m, f (b + i)) ≤ m * e) :
    (∑ i ∈ range H, f i) ≤ H * e + m := by
  have hfull : ∀ q : ℕ, q * m ≤ H → (∑ i ∈ range (q * m), f i) ≤ (q * m : ℕ) * e := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro hq
      rw [Nat.succ_mul] at hq ⊢
      rw [sum_range_add, Nat.cast_add, add_mul]
      exact add_le_add (ih (by omega)) (hblock (q * m) hq)
  let q := H / m
  let r := H % m
  have hsplit : q * m + r = H := by
    dsimp [q, r]
    simpa only [Nat.mul_comm (H / m) m] using Nat.div_add_mod H m
  have hq : q * m ≤ H := by omega
  have htail : (∑ i ∈ range r, f (q * m + i)) ≤ r := by
    calc
      _ ≤ ∑ _i ∈ range r, (1 : ℝ) := sum_le_sum fun i hi =>
        hbounded _ (by have := mem_range.mp hi; omega)
      _ = _ := by simp
  have hqm : ((q * m : ℕ) : ℝ) * e ≤ (H : ℝ) * e := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq) he
  have hr : (r : ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt H hm).le
  calc
    (∑ i ∈ range H, f i) = (∑ i ∈ range (q * m), f i) + ∑ i ∈ range r, f (q * m + i) := by
      rw [← hsplit, sum_range_add]
    _ ≤ _ := add_le_add ((hfull q hq).trans hqm) (htail.trans hr)

theorem average_tendsto_of_short_blocks (f : ℕ → ℕ → ℝ) (H : ℕ → ℕ)
    (hH : Tendsto H atTop atTop) (hHN : ∀ᶠ N in atTop, H N ≤ N)
    (hf : ∀ N i, 0 ≤ f N i ∧ f N i ≤ 1)
    (hblock : ∀ e : ℝ, 0 < e → ∃ M : ℕ, ∀ᶠ N in atTop,
      ∀ m : ℕ, M ≤ m → m * m ≤ N → ∀ b, b + m ≤ N →
        (∑ i ∈ range m, f N (b + i)) ≤ m * e) :
    Tendsto (fun N => (∑ i ∈ range (H N), f N i) / (H N : ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨M, hsmall⟩ := hblock (e / 2) (by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (max (2 / e) 1)
  let L := max M K
  have hbig : ∀ᶠ N in atTop, L * L ≤ H N := hH.eventually_ge_atTop _
  filter_upwards [hbig, hHN, hsmall] with N hN hle hb
  let m := (H N).sqrt
  have hLm : L ≤ m := Nat.le_sqrt.mpr hN
  have hKpos : (0 : ℝ) < K := (zero_lt_one.trans_le (le_max_right _ _)).trans hK
  have hKle : K ≤ m := (le_max_right _ _).trans hLm
  have hm : 0 < m := (by exact_mod_cast hKpos : 0 < K).trans_le hKle
  have hmsq : m * m ≤ H N := Nat.sqrt_le _
  have hNat : 0 < H N := (Nat.mul_pos hm hm).trans_le hmsq
  have hhR : (0 : ℝ) < H N := by exact_mod_cast hNat
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hbound := sum_range_le_of_blocks (f N) (H N) m (by positivity : 0 ≤ e / 2) hm
    (fun i _ => (hf N i).2) (fun b h => hb m ((le_max_left _ _).trans hLm)
      (hmsq.trans hle) b (h.trans hle))
  have herr : (m : ℝ) / (H N : ℝ) < e / 2 := by
    have hKm : (K : ℝ) ≤ m := by exact_mod_cast hKle
    have hm₂ : 2 / e < (m : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hK).trans_le hKm
    have hsqR : (m : ℝ) * m ≤ H N := by exact_mod_cast hmsq
    calc
      (m : ℝ) / (H N : ℝ) ≤ (m : ℝ) / ((m : ℝ) * m) :=
        div_le_div_of_nonneg_left hmR.le (by positivity) hsqR
      _ = 1 / (m : ℝ) := by field_simp
      _ < e / 2 := by
        have hh := (div_lt_iff₀ he).mp hm₂
        apply (div_lt_iff₀ hmR).mpr
        linarith
  have havg := div_le_div_of_nonneg_right hbound hhR.le
  have hmain : (H N : ℝ) * (e / 2) / (H N : ℝ) = e / 2 := by field_simp
  rw [add_div, hmain] at havg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    (sum_nonneg fun i _ => (hf N i).1) hhR.le)]
  linarith

private theorem abs_liouville_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]
    norm_cast
    simp

private theorem sum_Icc_one_eq_range (n : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ Icc 1 n, f i) = ∑ i ∈ range n, f (i + 1) := by
  rw [show Icc 1 n = Ico 1 (n + 1) by ext i; simp, Finset.sum_Ico_eq_sum_range]
  simp [add_comm]

def H1 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let d (f:ℕ→ℂ) (X q:ℕ) (χ:DirichletCharacter ℂ q) (t:ℝ):=
    ∑ p ∈ (range (X+1)).filter Nat.Prime,(1-(f p*conj (χ (p:ZMod q)*Complex.exp ((t*L p:ℝ)*Complex.I))).re)/(p:ℝ)
  (∃ C B:ℝ,0< C ∧ ∀ x y:ℝ,B≤ x→1≤ x→2≤ y→∀ P:Finset ℕ,(∀ p∈P,p.Prime ∧ y≤ p ∧ (p:ℝ)≤2*y)→
  ∀ (a:ℕ→ℂ) (S:Finset ℝ),(∀ t∈S,|t|≤ E x)→(∀ t∈S,∀ s∈S,t≠s→1≤|t-s|)→
  (∑ t∈S,‖∑ p∈P,a p*Complex.exp ((-L p*t:ℝ)*Complex.I)‖^2)≤
  C*(y+S.card*y*E (-L y/x^(3/4:ℝ))*x^2)*∑ p∈P,‖a p‖^2/L p) ∧ (∀ᶠ X:ℕ in atTop,∀ u:ℝ,(L X)^20≤|u|→|u|≤2*X→
  (1/10:ℝ)*L (L X)≤∑ p∈(range (X+1)).filter Nat.Prime,(1-|Real.cos (u*L p/2)|)/(p:ℝ)) ∧ (∃ K:ℝ,0≤ K ∧ ∀ᶠ X:ℕ in atTop,∀ q:ℕ,0< q→(q:ℝ)≤(L X)^(1/125:ℝ)→
  ∀ (χ:DirichletCharacter ℂ q) (t:ℝ),|t|≤ X→ (1/10:ℝ)*L (L X)-K≤ d (fun n=> ArithmeticFunction.liouville n) X q χ t) ∧ ((∃ C B:ℝ,0< C ∧ 1< B ∧ ∀ (x H:ℝ) (P:Finset ℕ),B≤ H→
  (∀ p∈P,p.Prime ∧ x<(p:ℝ) ∧ (p:ℝ)≤ x+H)→(P.card:ℝ)≤ C*H/L H) ∧ (∃ c C:ℝ,0< c ∧ 0≤ C ∧ ∀ x:ℝ,2≤ x→|(∑ n∈Icc 0 ⌊x⌋₊,if n.Prime then L n else 0)-x|≤ C*x*E (-c*Real.sqrt (L x))))

def H2 : Prop :=
  let Z:=Complex.exp
  let L:=Real.log
  let E:=Real.exp
  let A (f:ℕ→ℂ):=∀n:ℕ,0< n→‖f n‖≤1
  let l (P Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j)*(L Q)^(j-1)*L P)
  let u (Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j+2)*(L Q)^j)
  let S (y:ℝ):=(Iic ⌊y⌋₊).filter Nat.Prime
  let F (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ) (n:ℕ):=if ∀j∈Icc 1 J,∃p∈S (u Q j)\S (l P Q j),p∣n then f n else 0
  ((∃C B:ℝ,0< C∧1< B∧∀(x H:ℝ) (P:Finset ℕ),B≤ H→
  (∀p∈P,p.Prime∧x<(p:ℝ)∧(p:ℝ)≤ x+H)→(P.card:ℝ)≤ C*H/L H)∧(∃c C:ℝ,0< c∧0≤ C∧∀x:ℝ,2≤ x→|(∑n∈Icc 0 ⌊x⌋₊,if n.Prime then L n else 0)-x|≤ C*x*E (-c*sqrt (L x))))→(∃C B:ℝ,0< C∧∀x y:ℝ,B≤ x→1≤ x→2≤ y→∀P:Finset ℕ,(∀p∈P,p.Prime∧y≤ p∧(p:ℝ)≤2*y)→
  ∀(a:ℕ→ℂ) (S:Finset ℝ),(∀t∈S,|t|≤ E x)→(∀t∈S,∀s∈S,t≠s→1≤|t-s|)→
  (∑t∈S,‖∑p∈P,a p*Z ((-L p*t:ℝ)*Complex.I)‖^2)≤
  C*(y+S.card*y*E (-L y/x^(3/4:ℝ))*x^2)*∑p∈P,‖a p‖^2/L p)→(∀ᶠ X:ℕ in atTop,∀u:ℝ,(L X)^20≤|u|→|u|≤2*X→
  (1/10:ℝ)*L (L X)≤∑p∈(range (X+1)).filter Nat.Prime,(1-|Real.cos (u*L p/2)|)/(p:ℝ))→
  ∃C:ℝ,0< C∧∃b:ℝ,∃z:ℕ,∀X H:ℕ,z≤ X→10≤ H→H≤ X→1≤ L H→1≤ L (L H)→∀M:ℝ,0≤ M→
  let W:=min ((L H)^5) (min ((L X)^(1/125:ℝ)) (E (M/3)))
  let w:=sqrt (W^(2/5:ℝ))
  let h:=if H≤ E w then H else ⌊E (w/2)⌋₊
  let P:=W^500000
  let Q:=(h:ℝ)/W^3
  b≤ W→∀Y:ℕ,X≤ Y→Y+h≤2*X→∀J:ℕ,1≤ J→
  (∀n:ℕ,⌈sqrt X⌉₊≤ n→n≤2*X→200*L (L n)+1≤ L (l P Q J)∧∀j∈Icc 1 J,u Q j≤ E (sqrt (L n)))→
  ∀f:ℕ→ℂ,f 1=1→((∀m n:ℕ,0< m→0< n→m.Coprime n→f (m*n)=f m*f n))→A f→(∀q:ℕ,0< q→(q:ℝ)≤ min ((L X)^(1/125:ℝ)) ((L H)^5)→
    ∀(χ:DirichletCharacter ℂ q) (t:ℝ),|t|≤ X→M≤∑p ∈ (range (X+1)).filter Nat.Prime,(1-(f p*conj (χ (p:ZMod q)*Z ((t*L p:ℝ)*Complex.I))).re)/(p:ℝ))→∀r:ℤ,∀q:ℕ,0< q→(q:ℝ)≤ W→∀a:ℝ,|a|≤ W/((h:ℝ)*q)→
  (∫y in (0:ℝ)..Y,‖∑n∈Icc (⌊y⌋₊+1) ⌊y+h⌋₊,F P Q J f n*Z ((2*π*((r:ℝ)/q+a)*n:ℝ)*Complex.I)‖)≤ C*Y*h*(E (-M/20)+(L (L H)/L H+(L X)^(-1/700:ℝ)))

def H3 : Prop :=
  let L:=Real.log
  let E:=Real.exp
  let d (f:ℕ→ℂ) (X q:ℕ) (χ:DirichletCharacter ℂ q) (t:ℝ):=
    ∑ p ∈ (range (X+1)).filter Nat.Prime,(1-(f p*conj (χ (p:ZMod q)*Complex.exp ((t*L p:ℝ)*Complex.I))).re)/(p:ℝ)
  let B (f:ℕ→ℂ):=(∀ m n:ℕ,0< m→0< n→m.Coprime n→f (m*n)=f m*f n)
  let A (f:ℕ→ℂ):=∀ n:ℕ,0< n→‖f n‖≤1
  let D (f:ℕ→ℂ) (X H:ℕ) (M:ℝ):=∀ q:ℕ,0< q→(q:ℝ)≤ min ((L X)^(1/125:ℝ)) ((L H)^5)→
    ∀ (χ:DirichletCharacter ℂ q) (t:ℝ),|t|≤ X→M≤ d f X q χ t
  let I (f:ℕ→ℂ) (X H:ℕ) (a:ℝ):=∫ y in (0:ℝ)..X,‖∑ n∈Icc (⌊y⌋₊+1) ⌊y+H⌋₊,f n*Complex.exp ((2*Real.pi*a*n:ℝ)*Complex.I)‖
  let R (X H:ℕ):=L (L H)/L H+(L X)^(-1/700:ℝ)
  let l (P Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j)*(L Q)^(j-1)*L P)
  let u (Q:ℝ) (j:ℕ):=E ((j:ℝ)^(4*j+2)*(L Q)^j)
  let S (y:ℝ):=(Iic ⌊y⌋₊).filter Nat.Prime
  let F (P Q:ℝ) (J:ℕ) (f:ℕ→ℂ) (n:ℕ):=if ∀ j∈Icc 1 J,∃ p∈S (u Q j) \ S (l P Q j),p∣n then f n else 0
  (∃ C:ℝ,0< C ∧ ∃ b:ℝ,∃ z:ℕ,∀ X H:ℕ,z≤ X→10≤ H→H≤ X→1≤ L H→1≤ L (L H)→∀ M:ℝ,0≤ M→
  let W:=min ((L H)^5) (min ((L X)^(1/125:ℝ)) (E (M/3)))
  let w:=Real.sqrt (W^(2/5:ℝ))
  let h:=if H≤ E w then H else ⌊E (w/2)⌋₊
  let P:=W^500000
  let Q:=(h:ℝ)/W^3
  b≤ W→∀ Y:ℕ,X≤ Y→Y+h≤2*X→∀ J:ℕ,1≤ J→
  (∀ n:ℕ,⌈Real.sqrt X⌉₊≤ n→n≤2*X→200*L (L n)+1≤ L (l P Q J) ∧ ∀ j∈Icc 1 J,u Q j≤ E (Real.sqrt (L n)))→
  ∀ f:ℕ→ℂ,f 1=1→B f→A f→D f X H M→∀ r:ℤ,∀ q:ℕ,0< q→(q:ℝ)≤ W→∀ a:ℝ,|a|≤ W/((h:ℝ)*q)→
  I (F P Q J f) Y h ((r:ℝ)/q+a)≤ C*Y*h*(E (-M/20)+R X H))→(∃ K:ℝ,0≤ K ∧ ∀ᶠ X:ℕ in atTop,∀ q:ℕ,0< q→(q:ℝ)≤(L X)^(1/125:ℝ)→
  ∀ (χ:DirichletCharacter ℂ q) (t:ℝ),|t|≤ X→ (1/10:ℝ)*L (L X)-K≤ d (fun n=> ArithmeticFunction.liouville n) X q χ t)→
  ∀ e:ℝ,0< e→∃ M:ℕ,∀ᶠ N:ℕ in atTop,∀ m:ℕ,M≤ m→m*m≤ N→∀ b:ℕ,b+m≤ N→
  (∑ i∈range m,|∑ x∈range N,(ArithmeticFunction.liouville (x+1):ℝ)*ArithmeticFunction.liouville (x+(b+i)+2)|/(N:ℝ))≤ m*e

theorem main : H1 → H2 → H3 →
    type_of% @ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform := by
  intro primes major assemble H hH hHN
  let g (i : ℕ) : ℝ := ArithmeticFunction.liouville i
  let f (N i : ℕ) : ℝ :=
    |∑ x ∈ range N, g (x+1) * g (x+i+2)| / (N : ℝ)
  have hg : ∀ i, |g i| ≤ 1 := abs_liouville_le_one
  have hf (N i : ℕ) : 0 ≤ f N i ∧ f N i ≤ 1 := by
    refine ⟨div_nonneg (abs_nonneg _) (by positivity), ?_⟩
    by_cases hN : N = 0
    · simp [hN, f]
    have hNR : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    apply (div_le_one hNR).mpr
    calc
      _ ≤ ∑ x ∈ range N, |g (x+1) * g (x+i+2)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ range N, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [abs_mul]
        exact mul_le_one₀ (hg _) (abs_nonneg _) (hg _)
      _ = _ := by simp
  have hblock := assemble (major primes.2.2.2 primes.1 primes.2.1) primes.2.2.1
  have ht := average_tendsto_of_short_blocks f H hH hHN hf hblock
  convert ht using 1
  ext N
  simp only [sum_Icc_one_eq_range]
  simp [f, g, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_uniform_R3
